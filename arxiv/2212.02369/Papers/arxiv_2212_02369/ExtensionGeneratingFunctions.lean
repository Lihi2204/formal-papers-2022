module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wael Baalbaki, Thomas Garrity, "Generating
   New Partition Identities via a Generalized Continued Fraction Algorithm", arXiv:2212.02369,
   https://arxiv.org/abs/2212.02369, DOI: https://doi.org/10.37236/12178. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02369.DistinctExtensions
public import Papers.arxiv_2212_02369.OddExtensions
public import Papers.arxiv_2212_02369.GeneratingFunctions

/-!
# Extended Distinctness and Oddness Generating Functions

Completes Section 6 of `main.tex` (lines 1117–1123 and 1139–1151):
unit-disk generating-function expansions (`|q| < 1`) and `n + 2`-shifted series for
$\mathcal{E}_0$, $\mathcal{E}_1$, $\mathcal{E}_D$, $\mathcal{F}_0$, and $\mathcal{F}_1$, formal
power series (`PowerSeries.WithPiTopology`) and analytic unit-disk identities for the distinct-part
and odd-part extension theorems, and compiling disproofs of all five source discrepancies.

## Main declarations

- **Extended distinctness**: `subsetGenEval_extDistinct0_eq_tsum`,
  `tsum_add_two_extDistinct0_eq_tsum`, `multipliable_one_add_pow_shift`,
  `subsetGenEval_extDistinct1_eq_tsum`, `tsum_add_two_extDistinct1_eq_tsum`,
  `subsetGenEval_extDistinctD_eq_tsum`, `tsum_add_two_extDistinctD_eq_tsum`.
- **Extended oddness**: `subsetGenEval_extOdd0_eq_tsum`, `tsum_add_two_extOdd0_eq_tsum`,
  `subsetGenEval_extOdd1_eq_tsum`, `tsum_add_two_extOdd1_eq_tsum`.
- **Extension theorem generating functions**: `subsetGenSeries_distincts_eq_extDistinct`,
  `subsetGenEval_distincts_eq_extDistinct_closed`, `subsetGenEval_distincts_eq_extDistinct`,
  `subsetGenSeries_odds_eq_extOdd`, `subsetGenSeries_odds_eq_extOdd_tsum`,
  `summable_odd_lambert_geom`, `tsum_add_one_card_odds_eq_extOdd`.
- **Errata disproofs**: `extDistinct0_unrepaired_genfun_erratum`,
  `extDistinct1_unrepaired_genfun_erratum`, `extDistinct1_ne_extDistinctD_genfun_erratum`,
  `extOdd0_ne_extOdd1_genfun_erratum`, `interior_geom_missing_base_erratum`,
  `secondImage_prod_from_one_erratum`.

## Source correspondence

Formalized under standard Lean axioms from `arXiv:2212.02369v1`,
`main.tex` (Section 6, lines 1067–1151).

## Formalization Notes

1. Missing `- 1` on $\mathcal{E}_0$ (`main.tex` line 1117):
   `extDistinct0_unrepaired_genfun_erratum`.
2. Missing `- 1` and index typo on $\mathcal{E}_1$ (`main.tex` line 1118):
   `extDistinct1_unrepaired_genfun_erratum`.
3. Misprinted LHS $p_{\mathcal{E}_1}$ on $\mathcal{E}_D$ (`main.tex` line 1119):
   `extDistinct1_ne_extDistinctD_genfun_erratum`.
4. Misprinted LHS $p_{\mathcal{F}_0}$ on $\mathcal{F}_1$ (`main.tex` line 1122):
   `extOdd0_ne_extOdd1_genfun_erratum`.
5. Misprinted second $p_{\mathcal{F}_0}$ (`main.tex` line 1149):
   `extOdd0_ne_extOdd1_genfun_erratum`.
6. Missing base $q$ in $1 - \lambda_i$ (`main.tex` lines 1067–1092) and off-by-one product lower
   bound $\prod_{i=1}$ (`main.tex` lines 1100, 1104, 1108, 1112):
   `interior_geom_missing_base_erratum`, `secondImage_prod_from_one_erratum`.
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2212_02369

open Nat.Partition

/-! ### Private Combinatorial and Summability Helpers -/

private theorem sigma_subtype_ext {S : ∀ n : ℕ, Finset n.Partition}
    {a b : ℕ} {p : ↥(S a)} {q : ↥(S b)} (hparts : p.1.parts = q.1.parts) :
    (⟨a, p⟩ : Σ n : ℕ, ↥(S n)) = ⟨b, q⟩ := by
  have hab : a = b := by rw [← p.1.parts_sum, ← q.1.parts_sum, hparts]
  subst hab; exact congrArg (Sigma.mk _) (Subtype.ext (Nat.Partition.ext hparts))

private theorem finset_fin_heq {m₁ m₂ : ℕ} (hm : m₁ = m₂) (S₁ : Finset (Fin m₁))
    (S₂ : Finset (Fin m₂))
    (h : ∀ (j₁ : Fin m₁) (j₂ : Fin m₂), j₁.1 = j₂.1 → (j₁ ∈ S₁ ↔ j₂ ∈ S₂)) : S₁ ≍ S₂ := by
  subst hm; exact heq_of_eq (Finset.ext fun j ↦ h j j rfl)

private theorem nonempty_finset_fin_heq {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (S₁ : {A : Finset (Fin (m₁ + 1)) // A.Nonempty})
    (S₂ : {A : Finset (Fin (m₂ + 1)) // A.Nonempty})
    (h : ∀ (j₁ : Fin (m₁ + 1)) (j₂ : Fin (m₂ + 1)), j₁.1 = j₂.1 → (j₁ ∈ S₁.1 ↔ j₂ ∈ S₂.1)) :
    S₁ ≍ S₂ := by
  subst hm; exact heq_of_eq (Subtype.ext (Finset.ext fun j ↦ h j j rfl))

private theorem summable_norm_sigma_subset (S : ∀ n : ℕ, Finset n.Partition)
    {q : ℝ} (hq : |q| < 1) : Summable fun x : Σ n : ℕ, ↥(S n) ↦ |q| ^ x.1 := by
  rw [summable_sigma_of_nonneg fun _ ↦ pow_nonneg (abs_nonneg q) _]
  refine ⟨fun _ ↦ Summable.of_finite, (summable_subsetGenEval S
    (by rwa [abs_abs] : |(|q|)| < 1)).congr fun n ↦ ?_⟩
  rw [tsum_fintype]; dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

private theorem subsetGenEval_eq_tsum_subtype {S : ∀ n : ℕ, Finset n.Partition}
    {q : ℝ} (hq : |q| < 1) : subsetGenEval S q = ∑' x : Σ n : ℕ, ↥(S n), q ^ x.1 := by
  have hs : Summable fun x : Σ n : ℕ, ↥(S n) ↦ q ^ x.1 :=
    (summable_norm_sigma_subset S hq).of_norm_bounded fun x ↦ by rw [Real.norm_eq_abs, abs_pow]
  rw [subsetGenEval_def, hs.tsum_sigma]; refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype]; dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

private theorem summable_and_tsum_of_sigmaEquiv {S : ∀ n : ℕ, Finset n.Partition}
    {ι : Type*} {β : ι → Type*} (e : (Σ i : ι, β i) ≃ Σ n : ℕ, ↥(S n))
    {q : ℝ} (hq : |q| < 1) {f : ι → ℝ} (hf : ∀ i : ι, (∑' b : β i, q ^ (e ⟨i, b⟩).1) = f i) :
    Summable f ∧ subsetGenEval S q = ∑' i : ι, f i := by
  have hs : Summable fun y : Σ i : ι, β i ↦ q ^ (e y).1 :=
    (e.summable_iff.mpr (summable_norm_sigma_subset S hq)).of_norm_bounded fun y ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact le_rfl
  refine ⟨hs.sigma.congr hf, ?_⟩
  rw [subsetGenEval_eq_tsum_subtype hq, ← e.tsum_eq, hs.tsum_sigma]; exact tsum_congr hf

private def finShiftEmb (a m : ℕ) : Fin m ↪ ℕ :=
  ⟨fun j ↦ a + j.1, fun _ _ h ↦ Fin.ext (by dsimp at h; omega)⟩

@[simp] private theorem finShiftEmb_apply (a m : ℕ) (j : Fin m) : finShiftEmb a m j = a + j.1 := rfl

private theorem count_of_nodup {α : Type*} [DecidableEq α] {M : Multiset α} (hnd : M.Nodup)
    (a : α) : M.count a = if a ∈ M then 1 else 0 := by
  by_cases ha : a ∈ M
  · rw [ite_eq_left ha]
    exact Nat.le_antisymm (Multiset.nodup_iff_count_le_one.mp hnd a) (Multiset.count_pos.mpr ha)
  · rw [ite_eq_right ha, Multiset.count_eq_zero.mpr ha]

private theorem count_replicate_two_add_finset_val (c : ℕ) (S : Finset ℕ) (a : ℕ) :
    (Multiset.replicate 2 c + S.val).count a =
      (if a = c then 2 else 0) + if a ∈ S then 1 else 0 := by
  rw [Multiset.count_add, Multiset.count_replicate, count_of_nodup S.nodup]; congr 1
  by_cases h : a = c
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private theorem exists_partAt_ne_zero {n : ℕ} {p : n.Partition} {a : ℕ}
    (ha : a ∈ p.parts) (hne : a ≠ p.largestPart) :
    ∃ i : Fin p.numDistinctParts, i.1 ≠ 0 ∧ partAt p i = a := by
  obtain ⟨i, rfl⟩ := mem_parts_iff_exists_partAt.mp ha; refine ⟨i, fun h0 ↦ hne ?_, rfl⟩
  rw [← partAt_zero_eq_largestPart p (Nat.pos_of_ne_zero (Fin.pos i).ne')]
  exact congrArg (partAt p) (Fin.ext h0)

private theorem exists_partAt_lt_last {n : ℕ} {p : n.Partition} {a : ℕ}
    (ha : a ∈ p.parts) (hne : a ≠ p.smallestPart) :
    ∃ i : Fin p.numDistinctParts, i.1 + 1 < p.numDistinctParts ∧ partAt p i = a := by
  obtain ⟨i, rfl⟩ := mem_parts_iff_exists_partAt.mp ha
  have hilt := i.isLt; refine ⟨i, ?_, rfl⟩; by_contra hnot
  have hieq : i = ⟨p.numDistinctParts - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  exact hne (hieq ▸ partAt_last_eq_smallestPart p (by omega))

private theorem endpoint_eq_of_replicate_two {n b : ℕ} {p : n.Partition} {R : Multiset ℕ}
    (hb : 0 < b) (hp : p.parts = Multiset.replicate 2 b + R) :
    ((∀ x ∈ R, x ≤ b) → p.largestPart = b) ∧ ((∀ x ∈ R, b ≤ x) → p.smallestPart = b) := by
  have hmem : b ∈ p.parts :=
    hp ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  refine ⟨fun hR ↦ (largestPart_eq_iff hb).mpr ⟨hmem, fun a ha ↦ ?_⟩,
    fun hR ↦ (smallestPart_eq_iff hb).mpr ⟨hmem, fun a ha ↦ ?_⟩⟩
  · rcases Multiset.mem_add.mp (hp ▸ ha) with h | h
    · rw [(Multiset.mem_replicate.mp h).2]
    · exact hR a h
  · rcases Multiset.mem_add.mp (hp ▸ ha) with h | h
    · rw [(Multiset.mem_replicate.mp h).2]
    · exact hR a h

private theorem prod_one_add_fin_eq_sum {m : ℕ} (f : Fin m → ℝ) :
    (∏ j : Fin m, (1 + f j)) = ∑ A : Finset (Fin m), ∏ j ∈ A, f j := by
  rw [Finset.prod_one_add (Finset.univ : Finset (Fin m)), ← Finset.sum_coe_sort]
  exact Fintype.sum_equiv
    (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)) _ _ fun _ ↦ rfl

private theorem prod_one_add_sub_one_eq_sum_nonempty {m : ℕ} (q : ℝ) :
    (∏ j ∈ Finset.range m, (1 + q ^ (j + 1))) - 1 =
      ∑ A : {A : Finset (Fin m) // A.Nonempty}, q ^ (∑ j ∈ A.1, (j.1 + 1)) := by
  rw [← Fin.prod_univ_eq_prod_range (fun j ↦ 1 + q ^ (j + 1)) m, prod_one_add_fin_eq_sum]
  have huniv : (Finset.univ : Finset (Finset (Fin m))) =
      insert ∅ (Finset.univ.filter Finset.Nonempty) := by
    ext A; simp [Finset.nonempty_iff_ne_empty]; tauto
  rw [huniv, Finset.sum_insert (by simp), Finset.prod_empty, add_sub_cancel_left,
    ← Finset.sum_coe_sort]
  let e : ↥(Finset.univ.filter (Finset.Nonempty : Finset (Fin m) → Prop)) ≃
      {A : Finset (Fin m) // A.Nonempty} :=
    Equiv.subtypeEquivRight fun A ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Fintype.sum_equiv e (fun A ↦ ∏ j ∈ A.1, q ^ (j.1 + 1))
    (fun A ↦ ∏ j ∈ A.1, q ^ (j.1 + 1)) fun _ ↦ rfl).trans
    (Finset.sum_congr rfl fun A _ ↦ Finset.prod_pow_eq_pow_sum _ _ _)

/-! ### Extended Distinctness Generating Functions (`main.tex` lines 1117–1119) -/

private theorem val_sum_eq_sum (S : Finset ℕ) : S.val.sum = ∑ x ∈ S, x := by
  rw [Finset.sum, Multiset.map_id']

private def extDistinct0Part {m : ℕ} (A : {A : Finset (Fin (m + 1)) // A.Nonempty}) :
    (2 * (m + 2) + ∑ j ∈ A.1, (j.1 + 1)).Partition where
  parts := Multiset.replicate 2 (m + 2) + (A.1.map (finShiftEmb 1 (m + 1))).val
  parts_pos ha := by
    rcases Multiset.mem_add.mp ha with ha | ha
    · rw [(Multiset.mem_replicate.mp ha).2]; omega
    · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp ha; dsimp; omega
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, val_sum_eq_sum, Finset.sum_map]
    exact congrArg (2 * (m + 2) + ·) (Finset.sum_congr rfl fun _ _ ↦ Nat.add_comm _ _)

private theorem extDistinct0Part_largestPart {m : ℕ}
    (A : {A : Finset (Fin (m + 1)) // A.Nonempty}) : (extDistinct0Part A).largestPart = m + 2 :=
  (endpoint_eq_of_replicate_two (by omega) rfl).1 fun _ hx ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx; dsimp; omega

private theorem extDistinct0Part_mem {m : ℕ} (A : {A : Finset (Fin (m + 1)) // A.Nonempty}) :
    extDistinct0Part A ∈ extDistinct0 (2 * (m + 2) + ∑ j ∈ A.1, (j.1 + 1)) := by
  let S := A.1.map (finShiftEmb 1 (m + 1))
  have hS_lt : ∀ x ∈ S, x < m + 2 := fun x hx ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx; dsimp; omega
  have hlp := extDistinct0Part_largestPart A; obtain ⟨j₀, hj₀⟩ := A.2
  have hp2 : 2 ≤ (extDistinct0Part A).numDistinctParts := by
    rw [two_le_numDistinctParts_iff_smallestPart_lt_largestPart, hlp]
    exact (smallestPart_le_of_mem (Multiset.mem_add.mpr
      (Or.inr (Finset.mem_map.mpr ⟨j₀, hj₀, rfl⟩)))).trans_lt (by dsimp; omega)
  have h0 : partAt (extDistinct0Part A) ⟨0, by omega⟩ = m + 2 :=
    (partAt_zero_eq_largestPart _ (by omega)).trans hlp
  have hcount := count_replicate_two_add_finset_val (m + 2) S
  rw [mem_extDistinct0]; refine ⟨hp2, ?_, fun i hi ↦ ?_⟩
  · change (Multiset.replicate 2 (m + 2) + S.val).count (extDistinct0Part A).largestPart = 2
    rw [hlp, hcount (m + 2), ite_eq_left rfl, ite_eq_right fun hm ↦ (hS_lt _ hm).ne rfl]
  · have hpi_ne : partAt (extDistinct0Part A) i ≠ m + 2 := fun heq ↦
      (strictAnti_partAt _ (Fin.mk_lt_mk.mpr (by omega) :
        (⟨0, by omega⟩ : Fin (extDistinct0Part A).numDistinctParts) < i)).ne (heq.trans h0.symm)
    change (Multiset.replicate 2 (m + 2) + S.val).count (partAt (extDistinct0Part A) i) = 1
    rw [hcount, ite_eq_right hpi_ne, zero_add, ite_eq_left]
    rcases Multiset.mem_add.mp (partAt_mem_parts (extDistinct0Part A) i) with h | h
    · exact absurd (Multiset.mem_replicate.mp h).2 hpi_ne
    · exact h

private def extDistinct0Equiv :
    (Σ m : ℕ, {A : Finset (Fin (m + 1)) // A.Nonempty}) ≃ Σ n : ℕ, ↥(extDistinct0 n) where
  toFun y :=
    ⟨2 * (y.1 + 2) + ∑ j ∈ y.2.1, (j.1 + 1), ⟨extDistinct0Part y.2, extDistinct0Part_mem y.2⟩⟩
  invFun x :=
    let hp2 := two_le_numDistinctParts_of_mem_extDistinct0 x.2.2
    let hn := pos_of_two_le_numDistinctParts hp2; have hsm_pos := smallestPart_pos hn x.2.1
    have hsm_lt := (two_le_numDistinctParts_iff_smallestPart_lt_largestPart x.2.1).mp hp2
    let m := x.2.1.largestPart - 2
    ⟨m, ⟨Finset.univ.filter fun j : Fin (m + 1) ↦ 1 + j.1 ∈ x.2.1.parts,
      ⟨⟨x.2.1.smallestPart - 1, by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show 1 + (x.2.1.smallestPart - 1) = x.2.1.smallestPart by omega]
        exact smallestPart_mem_parts hn x.2.1⟩⟩⟩
  left_inv := fun ⟨m, ⟨A, hAne⟩⟩ ↦ by
    have hm : (extDistinct0Part ⟨A, hAne⟩).largestPart - 2 = m := by
      rw [extDistinct0Part_largestPart]; omega
    refine Sigma.ext hm (nonempty_finset_fin_heq hm _ _ fun b₁ b₂ hb12 ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change 1 + b₁.1 ∈ Multiset.replicate 2 (m + 2) + (A.map (finShiftEmb 1 (m + 1))).val ↔ b₂ ∈ A
    rw [Multiset.mem_add, Multiset.mem_replicate]
    simp only [Finset.mem_val, Finset.mem_map, finShiftEmb_apply]
    refine ⟨?_, fun hb ↦ Or.inr ⟨b₂, hb, by omega⟩⟩
    rintro (⟨_, h⟩ | ⟨j, hj, heq⟩); · omega
    · exact (Fin.ext (by omega) : b₂ = j) ▸ hj
  right_inv := fun ⟨n, ⟨p, hp⟩⟩ ↦ by
    have hp2 := two_le_numDistinctParts_of_mem_extDistinct0 hp
    have hn := pos_of_two_le_numDistinctParts hp2
    have hlp2 : 2 ≤ p.largestPart := by
      have := (two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mp hp2
      have := smallestPart_pos hn p; omega
    refine sigma_subtype_ext ?_
    change Multiset.replicate 2 (p.largestPart - 2 + 2) +
      ((Finset.univ.filter fun j : Fin (p.largestPart - 2 + 1) ↦ 1 + j.1 ∈ p.parts).map
        (finShiftEmb 1 (p.largestPart - 2 + 1))).val = p.parts
    rw [show p.largestPart - 2 + 2 = p.largestPart by omega]; ext a
    rw [count_replicate_two_add_finset_val]
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, finShiftEmb_apply]
    by_cases ha_lp : a = p.largestPart
    · subst ha_lp; rw [ite_eq_left rfl, ← largestMult_def, (mem_extDistinct0.mp hp).2.1,
        ite_eq_right fun ⟨_, _, hj⟩ ↦ by omega]
    · rw [ite_eq_right ha_lp, zero_add]
      by_cases ha_mem : a ∈ p.parts
      · have ha_pos := p.parts_pos ha_mem
        have ha_lt := lt_of_le_of_ne (le_largestPart_of_mem ha_mem) ha_lp
        rw [ite_eq_left ⟨⟨a - 1, by omega⟩, by rwa [Nat.add_sub_cancel' ha_pos],
          Nat.add_sub_cancel' ha_pos⟩]
        obtain ⟨i, hi0, rfl⟩ := exists_partAt_ne_zero ha_mem ha_lp
        rw [← multAt_def, (mem_extDistinct0.mp hp).2.2 i hi0]
      · rw [ite_eq_right fun ⟨_, hj, heq⟩ ↦ ha_mem (heq ▸ hj), Multiset.count_eq_zero.mpr ha_mem]

/-- Generating-function expansion for $\mathcal{E}_0$ (`|q| < 1`). -/
theorem subsetGenEval_extDistinct0_eq_tsum {q : ℝ} (hq : |q| < 1) :
    (Summable fun m : ℕ ↦
      ((∏ j ∈ Finset.range (m + 1), (1 + q ^ (j + 1))) - 1) * q ^ (2 * (m + 2))) ∧
    subsetGenEval extDistinct0 q =
      ∑' m : ℕ, ((∏ j ∈ Finset.range (m + 1), (1 + q ^ (j + 1))) - 1) * q ^ (2 * (m + 2)) := by
  refine summable_and_tsum_of_sigmaEquiv extDistinct0Equiv hq fun m ↦ ?_
  rw [tsum_fintype]; change (∑ A : {A : Finset (Fin (m + 1)) // A.Nonempty},
    q ^ (2 * (m + 2) + ∑ j ∈ A.1, (j.1 + 1))) = _
  simp_rw [pow_add (a := q) (2 * (m + 2)), mul_comm (q ^ (2 * (m + 2)))]
  rw [← Finset.sum_mul, prod_one_add_sub_one_eq_sum_nonempty]

/-- Shifted $n \ge 2$ generating-function expansion for $\mathcal{E}_0$ (`|q| < 1`). -/
theorem tsum_add_two_extDistinct0_eq_tsum {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((extDistinct0 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      ∑' m : ℕ, ((∏ j ∈ Finset.range (m + 1), (1 + q ^ (j + 1))) - 1) * q ^ (2 * (m + 2)) := by
  rw [← subsetGenEval_eq_tsum_add_two_of_subset (S := extDistinct0)
    (fun _ ↦ Finset.filter_subset _ _) hq, (subsetGenEval_extDistinct0_eq_tsum hq).2]

/-- Multipliability of the shifted product $\prod_{m=0}^\infty (1 + q^{k + 2 + m})$ on `|q| < 1`. -/
theorem multipliable_one_add_pow_shift (k : ℕ) {q : ℝ} (hq : |q| < 1) :
    Multipliable fun m : ℕ ↦ 1 + q ^ (k + 2 + m) :=
  multipliable_one_add_of_summable <|
    ((summable_geometric_of_lt_one (abs_nonneg q) hq).mul_left (|q| ^ (k + 2))).congr fun m ↦ by
      rw [Real.norm_eq_abs, abs_pow, pow_add (a := |q|) (k + 2) m]

private abbrev DistinctGe (k : ℕ) : Type :=
  {y : Σ r : ℕ, ↥(distincts r) // ∀ x ∈ y.2.1.parts, k + 2 ≤ x}

private abbrev DistinctGePos (k : ℕ) : Type :=
  {y : Σ r : ℕ, ↥(distincts r) // 0 < y.1 ∧ ∀ x ∈ y.2.1.parts, k + 2 ≤ x}

private def distinctsSplitEquiv (k : ℕ) :
    Finset (Fin (k + 1)) × DistinctGe k ≃ Σ n : ℕ, ↥(distincts n) where
  toFun z :=
    let S := z.1.map (finShiftEmb 1 (k + 1))
    ⟨S.val.sum + z.2.1.1, ⟨⟨S.val + z.2.1.2.1.parts, fun ha ↦ by
      rcases Multiset.mem_add.mp ha with ha | ha
      · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp ha; dsimp; omega
      · exact z.2.1.2.1.parts_pos ha, by rw [Multiset.sum_add, z.2.1.2.1.parts_sum]⟩, by
      rw [distincts, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Multiset.nodup_add.mpr
        ⟨S.nodup, (Finset.mem_filter.mp z.2.1.2.2).2, Multiset.disjoint_left.mpr fun haS hb ↦ ?_⟩⟩
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp haS; have := z.2.2 _ hb; dsimp at *; omega⟩⟩
  invFun x :=
    let Mhi := x.2.1.parts.filter (fun a ↦ k + 2 ≤ a)
    (Finset.univ.filter fun j : Fin (k + 1) ↦ 1 + j.1 ∈ x.2.1.parts,
      ⟨⟨Mhi.sum, ⟨⟨Mhi, fun ha ↦ x.2.1.parts_pos (Multiset.mem_filter.mp ha).1, rfl⟩,
        by rw [distincts, Finset.mem_filter]
           exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2.2).2.filter _⟩⟩⟩,
        fun _ ha ↦ (Multiset.mem_filter.mp ha).2⟩)
  left_inv := fun ⟨A, ⟨⟨r, ⟨q, hqd⟩⟩, hge⟩⟩ ↦ by
    let S := A.map (finShiftEmb 1 (k + 1))
    refine Prod.ext ?_ (Subtype.ext (sigma_subtype_ext ?_))
    · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_add,
        Finset.mem_val, Finset.mem_map, finShiftEmb_apply]
      refine ⟨?_, fun hj ↦ Or.inl ⟨j, hj, rfl⟩⟩
      rintro (⟨j', hj', heq⟩ | hq_mem)
      · exact (Fin.ext (by omega) : j = j') ▸ hj'
      · have := hge _ hq_mem; omega
    · change (S.val + q.parts).filter (fun a ↦ k + 2 ≤ a) = q.parts
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr, zero_add,
        Multiset.filter_eq_self.mpr hge]
      intro a ha; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp ha; dsimp; omega
  right_inv := fun ⟨n, ⟨p, hpd⟩⟩ ↦ by
    refine sigma_subtype_ext ?_
    change ((Finset.univ.filter fun j : Fin (k + 1) ↦ 1 + j.1 ∈ p.parts).map
      (finShiftEmb 1 (k + 1))).val + p.parts.filter (fun a ↦ k + 2 ≤ a) = p.parts
    ext a; rw [Multiset.count_add, count_of_nodup (Finset.nodup _), Multiset.count_filter]
    simp only [Finset.mem_val, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      finShiftEmb_apply]
    by_cases ha : a ∈ p.parts
    · have ha_pos := p.parts_pos ha
      have hcnt := count_of_nodup (Finset.mem_filter.mp hpd).2 a; rw [ite_eq_left ha] at hcnt
      by_cases hge : k + 2 ≤ a
      · rw [ite_eq_right fun ⟨_, _, heq⟩ ↦ by omega, ite_eq_left hge, zero_add, hcnt]
      · rw [ite_eq_left ⟨⟨a - 1, by omega⟩, by rwa [Nat.add_sub_cancel' ha_pos],
          Nat.add_sub_cancel' ha_pos⟩, ite_eq_right hge, add_zero, hcnt]
    · rw [ite_eq_right fun ⟨_, hx, heq⟩ ↦ ha (heq ▸ hx), Multiset.count_eq_zero.mpr ha]; simp

private theorem tsum_distinctGe_eq_tprod (k : ℕ) {q : ℝ} (hq : |q| < 1) :
    (Summable fun y : DistinctGe k ↦ q ^ y.1.1) ∧
    (∑' y : DistinctGe k, q ^ y.1.1) = ∏' m : ℕ, (1 + q ^ (k + 2 + m)) := by
  have hnorm_y : Summable fun y : DistinctGe k ↦ ‖q ^ y.1.1‖ :=
    ((summable_norm_sigma_subset distincts hq).comp_injective
      (Subtype.val_injective (p := fun y : Σ r : ℕ, ↥(distincts r) ↦
        ∀ x ∈ y.2.1.parts, k + 2 ≤ x))).congr fun y ↦ by dsimp; rw [abs_pow]
  refine ⟨hnorm_y.of_norm, ?_⟩
  have hprod_ne : (∏ j ∈ Finset.range (k + 1), (1 + q ^ (j + 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ ne_of_gt <| by
      have habs : |q ^ (j + 1)| < 1 := by
        rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero j)
      linarith [(abs_lt.mp habs).1]
  have htot := subsetGenEval_distincts_eq_tprod hq
  rw [subsetGenEval_eq_tsum_subtype hq, ← (distinctsSplitEquiv k).tsum_eq] at htot
  have hcongr : (fun z : Finset (Fin (k + 1)) × DistinctGe k ↦
      q ^ (distinctsSplitEquiv k z).1) = fun z ↦ (q ^ ∑ j ∈ z.1, (j.1 + 1)) * q ^ z.2.1.1 := by
    ext ⟨A, y⟩
    have hfst : (distinctsSplitEquiv k (A, y)).1 = (∑ j ∈ A, (j.1 + 1)) + y.1.1 := by
      change (A.map (finShiftEmb 1 (k + 1))).val.sum + y.1.1 = _
      rw [val_sum_eq_sum, Finset.sum_map]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ Nat.add_comm _ _
    rw [hfst, pow_add]
  rw [hcongr, ← tsum_mul_tsum_of_summable_norm
      (f := fun A : Finset (Fin (k + 1)) ↦ q ^ ∑ j ∈ A, (j.1 + 1))
      (g := fun y : DistinctGe k ↦ q ^ y.1.1) Summable.of_finite hnorm_y, tsum_fintype] at htot
  have hm1 : Multipliable fun j : ℕ ↦ 1 + q ^ (j + 1) :=
    multipliable_one_add_of_summable <|
      ((summable_geometric_of_lt_one (abs_nonneg q) hq).mul_left |q|).congr fun j ↦ by
        rw [Real.norm_eq_abs, abs_pow, pow_succ']
  have hsplit : (∏' j : ℕ, (1 + q ^ (j + 1))) =
      (∏ j ∈ Finset.range (k + 1), (1 + q ^ (j + 1))) * ∏' m : ℕ, (1 + q ^ (k + 2 + m)) := by
    have ht1 : Filter.Tendsto
        (fun n ↦ ∏ j ∈ Finset.range (n + (k + 1)), (1 + q ^ (j + 1))) Filter.atTop
        (nhds (∏' j : ℕ, (1 + q ^ (j + 1)))) :=
      (Filter.tendsto_add_atTop_iff_nat (k + 1)).mpr hm1.hasProd.tendsto_prod_nat
    have ht2 : Filter.Tendsto
        (fun n ↦ (∏ j ∈ Finset.range (k + 1), (1 + q ^ (j + 1))) *
          ∏ m ∈ Finset.range n, (1 + q ^ (k + 2 + m))) Filter.atTop
        (nhds ((∏ j ∈ Finset.range (k + 1), (1 + q ^ (j + 1))) *
          ∏' m : ℕ, (1 + q ^ (k + 2 + m)))) :=
      (multipliable_one_add_pow_shift k hq).hasProd.tendsto_prod_nat.const_mul _
    refine tendsto_nhds_unique ht1 (ht2.congr' (Filter.Eventually.of_forall fun n ↦ ?_))
    dsimp only
    rw [Nat.add_comm n (k + 1), Finset.prod_range_add (fun j ↦ 1 + q ^ (j + 1)) (k + 1) n]
    exact (congrArg ((∏ j ∈ Finset.range (k + 1), (1 + q ^ (j + 1))) * ·)
      (Finset.prod_congr rfl fun m _ ↦ by congr 2; omega)).symm
  have hfin : (∑ b : Finset (Fin (k + 1)), q ^ ∑ j ∈ b, (j.1 + 1)) =
      ∏ j ∈ Finset.range (k + 1), (1 + q ^ (j + 1)) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j ↦ 1 + q ^ (j + 1)) (k + 1), prod_one_add_fin_eq_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.prod_pow_eq_pow_sum _ _ _).symm
  rw [hfin, hsplit] at htot; exact mul_left_cancel₀ hprod_ne htot

private theorem tsum_distinctGePos_eq_tprod_sub_one (k : ℕ) {q : ℝ} (hq : |q| < 1) :
    (∑' y : DistinctGePos k, q ^ y.1.1) = (∏' m : ℕ, (1 + q ^ (k + 2 + m))) - 1 := by
  obtain ⟨hs_y, hts_y⟩ := tsum_distinctGe_eq_tprod k hq
  let y0 : DistinctGe k := ⟨⟨0, ⟨⟨0, by simp, Multiset.sum_zero⟩,
    by rw [distincts, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Multiset.nodup_zero⟩⟩⟩, by simp⟩
  have hy0_uniq : ∀ y : DistinctGe k, y.1.1 = 0 ↔ y = y0 := fun y ↦
    ⟨fun h0 ↦ Subtype.ext (sigma_subtype_ext <| by
      by_contra hne; obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
      have := y.1.2.1.parts_pos ha; have hle := Multiset.le_sum_of_mem ha
      rw [y.1.2.1.parts_sum, h0] at hle; omega), fun h ↦ h ▸ rfl⟩
  let ePos : {y : DistinctGe k // y ≠ y0} ≃ DistinctGePos k :=
    { toFun := fun y ↦ ⟨y.1.1, Nat.pos_of_ne_zero fun h0 ↦ y.2 ((hy0_uniq y.1).mp h0), y.1.2⟩
      invFun := fun y ↦
        ⟨⟨y.1, y.2.2⟩, fun h ↦ y.2.1.ne' (congrArg (fun z : DistinctGe k ↦ z.1.1) h)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← ePos.tsum_eq, eq_sub_iff_add_eq, add_comm, ← hts_y, hs_y.tsum_eq_add_tsum_ite y0,
    show q ^ y0.1.1 = 1 from pow_zero q]; congr 1
  have hind : (fun y : DistinctGe k ↦ if y = y0 then 0 else q ^ y.1.1) =
      {y : DistinctGe k | y ≠ y0}.indicator (fun y ↦ q ^ y.1.1) := by
    ext y; by_cases hy : y = y0 <;> simp [hy]
  change (∑' x : {y : DistinctGe k | y ≠ y0}, q ^ x.1.1.1) = _
  rw [hind, tsum_subtype {y : DistinctGe k | y ≠ y0} (fun y ↦ q ^ y.1.1)]

private def extDistinct1Part (k : ℕ) (y : DistinctGePos k) : (2 * (k + 1) + y.1.1).Partition where
  parts := Multiset.replicate 2 (k + 1) + y.1.2.1.parts
  parts_pos ha := by
    rcases Multiset.mem_add.mp ha with ha | ha
    · rw [(Multiset.mem_replicate.mp ha).2]; omega
    · exact y.1.2.1.parts_pos ha
  parts_sum := by rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, y.1.2.1.parts_sum]

private theorem extDistinct1Part_smallestPart (k : ℕ) (y : DistinctGePos k) :
    (extDistinct1Part k y).smallestPart = k + 1 :=
  (endpoint_eq_of_replicate_two (by omega) rfl).2 fun a ha ↦ by have := y.2.2 a ha; omega

private theorem extDistinct1Part_mem (k : ℕ) (y : DistinctGePos k) :
    extDistinct1Part k y ∈ extDistinct1 (2 * (k + 1) + y.1.1) := by
  have hsm := extDistinct1Part_smallestPart k y
  have hy_ne : y.1.2.1.parts ≠ 0 := fun hempty ↦ by
    have hs := y.1.2.1.parts_sum; rw [hempty, Multiset.sum_zero] at hs; have := y.2.1; omega
  obtain ⟨a₀, ha₀⟩ := Multiset.exists_mem_of_ne_zero hy_ne
  have hp2 : 2 ≤ (extDistinct1Part k y).numDistinctParts := by
    rw [two_le_numDistinctParts_iff_smallestPart_lt_largestPart, hsm]
    exact lt_of_lt_of_le (by have := y.2.2 a₀ ha₀; omega)
      (le_largestPart_of_mem (Multiset.mem_add.mpr (Or.inr ha₀)))
  have hlast : partAt (extDistinct1Part k y)
      ⟨(extDistinct1Part k y).numDistinctParts - 1, by omega⟩ = k + 1 :=
    (partAt_last_eq_smallestPart _ (by omega)).trans hsm
  have hcount : ∀ a, (extDistinct1Part k y).parts.count a =
      (if a = k + 1 then 2 else 0) + if a ∈ y.1.2.1.parts then 1 else 0 := fun a ↦ by
    change (Multiset.replicate 2 (k + 1) + y.1.2.1.parts).count a = _
    rw [Multiset.count_add, Multiset.count_replicate,
      count_of_nodup (Finset.mem_filter.mp y.1.2.2).2]
    congr 1; by_cases h : a = k + 1 <;> simp [h, eq_comm]
  rw [mem_extDistinct1]; refine ⟨hp2, ?_, fun i hi ↦ ?_⟩
  · rw [smallestMult_def, hsm, hcount (k + 1), ite_eq_left rfl,
      ite_eq_right fun hm ↦ by have := y.2.2 _ hm; omega]
  · have hpi_ne : partAt (extDistinct1Part k y) i ≠ k + 1 := fun heq ↦
      (strictAnti_partAt _ (Fin.mk_lt_mk.mpr (by omega) :
        i < ⟨(extDistinct1Part k y).numDistinctParts - 1, by omega⟩)).ne' (heq.trans hlast.symm)
    rw [multAt_def, hcount, ite_eq_right hpi_ne, zero_add, ite_eq_left]
    rcases Multiset.mem_add.mp (partAt_mem_parts (extDistinct1Part k y) i) with h | h
    · exact absurd (Multiset.mem_replicate.mp h).2 hpi_ne
    · exact h

private def extDistinct1Equiv :
    (Σ k : ℕ, DistinctGePos k) ≃ Σ n : ℕ, ↥(extDistinct1 n) where
  toFun z := ⟨2 * (z.1 + 1) + z.2.1.1, ⟨extDistinct1Part z.1 z.2, extDistinct1Part_mem z.1 z.2⟩⟩
  invFun x :=
    let hp := x.2.2; let hp2 := two_le_numDistinctParts_of_mem_extDistinct1 hp
    let hn := pos_of_two_le_numDistinctParts hp2; have hsm_pos := smallestPart_pos hn x.2.1
    let k := x.2.1.smallestPart - 1; let Mhi := x.2.1.parts.filter (fun a ↦ k + 2 ≤ a)
    have hlp_ge : k + 2 ≤ x.2.1.largestPart := by
      have := (two_le_numDistinctParts_iff_smallestPart_lt_largestPart x.2.1).mp hp2; omega
    ⟨k, ⟨⟨Mhi.sum, ⟨⟨Mhi, fun ha ↦ x.2.1.parts_pos (Multiset.mem_filter.mp ha).1, rfl⟩, by
      rw [distincts, Finset.mem_filter, Multiset.nodup_iff_count_le_one]
      refine ⟨Finset.mem_univ _, fun a ↦ ?_⟩
      by_cases ha : a ∈ Mhi
      · obtain ⟨ha_mem, hge⟩ := Multiset.mem_filter.mp ha
        obtain ⟨i, hilast, rfl⟩ := exists_partAt_lt_last ha_mem (by omega)
        change Mhi.count (partAt x.2.1 i) ≤ 1
        rw [Multiset.count_filter_of_pos hge, ← multAt_def, (mem_extDistinct1.mp hp).2.2 i hilast]
      · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le 1⟩⟩,
      lt_of_lt_of_le (by omega) (Multiset.le_sum_of_mem
        (Multiset.mem_filter.mpr ⟨largestPart_mem_parts hn x.2.1, hlp_ge⟩)),
      fun _ ha ↦ (Multiset.mem_filter.mp ha).2⟩⟩
  left_inv := fun ⟨k, y⟩ ↦ by
    have hk : (extDistinct1Part k y).smallestPart - 1 = k := by
      rw [extDistinct1Part_smallestPart]; omega
    refine Sigma.ext hk
      ((Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hk]).mpr (sigma_subtype_ext ?_))
    change ((extDistinct1Part k y).parts.filter
      (fun a ↦ (extDistinct1Part k y).smallestPart - 1 + 2 ≤ a)) = y.1.2.1.parts
    rw [hk]; change (Multiset.replicate 2 (k + 1) + y.1.2.1.parts).filter (fun a ↦ k + 2 ≤ a) = _
    rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr, zero_add,
      Multiset.filter_eq_self.mpr y.2.2]
    intro a ha; rw [(Multiset.mem_replicate.mp ha).2]; omega
  right_inv := fun ⟨n, ⟨p, hp⟩⟩ ↦ by
    have hp2 := two_le_numDistinctParts_of_mem_extDistinct1 hp
    have hn := pos_of_two_le_numDistinctParts hp2; have hsm_pos := smallestPart_pos hn p
    refine sigma_subtype_ext ?_
    change Multiset.replicate 2 (p.smallestPart - 1 + 1) +
      p.parts.filter (fun a ↦ p.smallestPart - 1 + 2 ≤ a) = p.parts
    rw [show p.smallestPart - 1 + 1 = p.smallestPart by omega,
      show p.smallestPart - 1 + 2 = p.smallestPart + 1 by omega]; ext a
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
    by_cases ha_sm : p.smallestPart = a
    · subst ha_sm; rw [ite_eq_left rfl, ← smallestMult_def, (mem_extDistinct1.mp hp).2.1,
        ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right ha_sm, zero_add]
      by_cases ha_mem : a ∈ p.parts
      · have ha_gt : p.smallestPart + 1 ≤ a := by have := smallestPart_le_of_mem ha_mem; omega
        rw [ite_eq_left ha_gt]
      · by_cases hgt : p.smallestPart + 1 ≤ a <;> simp [ha_mem, hgt]

/-- Generating-function expansion for $\mathcal{E}_1$ (`|q| < 1`). -/
theorem subsetGenEval_extDistinct1_eq_tsum {q : ℝ} (hq : |q| < 1) :
    (Summable fun k : ℕ ↦ q ^ (2 * (k + 1)) * ((∏' m : ℕ, (1 + q ^ (k + 2 + m))) - 1)) ∧
    subsetGenEval extDistinct1 q =
      ∑' k : ℕ, q ^ (2 * (k + 1)) * ((∏' m : ℕ, (1 + q ^ (k + 2 + m))) - 1) := by
  refine summable_and_tsum_of_sigmaEquiv extDistinct1Equiv hq fun k ↦ ?_
  change (∑' y : DistinctGePos k, q ^ (2 * (k + 1) + y.1.1)) = _
  simp_rw [pow_add (a := q) (2 * (k + 1))]
  rw [tsum_mul_left, tsum_distinctGePos_eq_tprod_sub_one k hq]

/-- Shifted $n \ge 2$ generating-function expansion for $\mathcal{E}_1$ (`|q| < 1`). -/
theorem tsum_add_two_extDistinct1_eq_tsum {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((extDistinct1 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      ∑' k : ℕ, q ^ (2 * (k + 1)) * ((∏' m : ℕ, (1 + q ^ (k + 2 + m))) - 1) := by
  rw [← subsetGenEval_eq_tsum_add_two_of_subset (S := extDistinct1)
    (fun _ ↦ Finset.filter_subset _ _) hq, (subsetGenEval_extDistinct1_eq_tsum hq).2]

private abbrev AbPair : Type := {ab : ℕ × ℕ // 1 ≤ ab.1 ∧ ab.1 < ab.2}

private def extDistinctDPart (ab : AbPair) (A : Finset (Fin (ab.1.2 - ab.1.1 - 1))) :
    (2 * ab.1.1 + (∑ j ∈ A, (ab.1.1 + 1 + j.1)) + 2 * ab.1.2).Partition where
  parts := Multiset.replicate 2 ab.1.2 +
    (A.map (finShiftEmb (ab.1.1 + 1) (ab.1.2 - ab.1.1 - 1))).val +
    Multiset.replicate 2 ab.1.1
  parts_pos ha := by
    have := ab.2.1; have := ab.2.2
    rcases Multiset.mem_add.mp ha with ha | ha
    · rcases Multiset.mem_add.mp ha with ha | ha
      · rw [(Multiset.mem_replicate.mp ha).2]; omega
      · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp ha; dsimp; omega
    · rw [(Multiset.mem_replicate.mp ha).2]; omega
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
      smul_eq_mul, smul_eq_mul, val_sum_eq_sum, Finset.sum_map]
    simp only [finShiftEmb_apply]; omega

private theorem extDistinctDPart_endpoints (ab : AbPair)
    (A : Finset (Fin (ab.1.2 - ab.1.1 - 1))) :
    (extDistinctDPart ab A).largestPart = ab.1.2 ∧
      (extDistinctDPart ab A).smallestPart = ab.1.1 := by
  have ha1 := ab.2.1; have hab := ab.2.2
  have hparts_sm : (extDistinctDPart ab A).parts =
      Multiset.replicate 2 ab.1.1 + (Multiset.replicate 2 ab.1.2 +
        (A.map (finShiftEmb (ab.1.1 + 1) (ab.1.2 - ab.1.1 - 1))).val) :=
    Multiset.add_comm _ _
  refine ⟨(endpoint_eq_of_replicate_two (by omega)
      (add_assoc (Multiset.replicate 2 ab.1.2) _ _)).1 fun x hx ↦ ?_,
    (endpoint_eq_of_replicate_two (by omega) hparts_sm).2 fun x hx ↦ ?_⟩
  · rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx; have := j.isLt; dsimp; omega
    · rw [(Multiset.mem_replicate.mp hx).2]; omega
  · rcases Multiset.mem_add.mp hx with hx | hx
    · rw [(Multiset.mem_replicate.mp hx).2]; omega
    · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx; dsimp; omega

private theorem extDistinctDPart_mem (ab : AbPair) (A : Finset (Fin (ab.1.2 - ab.1.1 - 1))) :
    extDistinctDPart ab A ∈
      extDistinctD (2 * ab.1.1 + (∑ j ∈ A, (ab.1.1 + 1 + j.1)) + 2 * ab.1.2) := by
  have ha1 := ab.2.1; have hab := ab.2.2
  let S := A.map (finShiftEmb (ab.1.1 + 1) (ab.1.2 - ab.1.1 - 1))
  have hS_bnd : ∀ x ∈ S, ab.1.1 < x ∧ x < ab.1.2 := fun x hx ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx; have := j.isLt; dsimp; omega
  obtain ⟨hlp, hsm⟩ := extDistinctDPart_endpoints ab A
  have hp2 : 2 ≤ (extDistinctDPart ab A).numDistinctParts := by
    rw [two_le_numDistinctParts_iff_smallestPart_lt_largestPart, hsm, hlp]; exact hab
  have h0 : partAt (extDistinctDPart ab A) ⟨0, by omega⟩ = ab.1.2 :=
    (partAt_zero_eq_largestPart _ (by omega)).trans hlp
  have hlast : partAt (extDistinctDPart ab A)
      ⟨(extDistinctDPart ab A).numDistinctParts - 1, by omega⟩ = ab.1.1 :=
    (partAt_last_eq_smallestPart _ (by omega)).trans hsm
  have hcount : ∀ x, (extDistinctDPart ab A).parts.count x =
      (if x = ab.1.2 then 2 else 0) + (if x ∈ S then 1 else 0) +
        if x = ab.1.1 then 2 else 0 := fun x ↦ by
    change (Multiset.replicate 2 ab.1.2 + S.val + Multiset.replicate 2 ab.1.1).count x = _
    rw [Multiset.count_add, Multiset.count_replicate, count_replicate_two_add_finset_val]
    congr 1; by_cases h : x = ab.1.1 <;> simp [h, eq_comm]
  rw [mem_extDistinctD]; refine ⟨hp2, ?_, ?_, fun i hi0 hilast ↦ ?_⟩
  · rw [largestMult_def, hlp, hcount ab.1.2, ite_eq_left rfl,
      ite_eq_right fun hm ↦ (hS_bnd _ hm).2.ne rfl, ite_eq_right (by omega)]
  · rw [smallestMult_def, hsm, hcount ab.1.1, ite_eq_right (by omega),
      ite_eq_right fun hm ↦ (hS_bnd _ hm).1.ne' rfl, ite_eq_left rfl]
  · have hpi_ne_b : partAt (extDistinctDPart ab A) i ≠ ab.1.2 := fun heq ↦
      (strictAnti_partAt _ (Fin.mk_lt_mk.mpr hi0 :
        (⟨0, by omega⟩ : Fin (extDistinctDPart ab A).numDistinctParts) < i)).ne (heq.trans h0.symm)
    have hpi_ne_a : partAt (extDistinctDPart ab A) i ≠ ab.1.1 := fun heq ↦
      (strictAnti_partAt _ (Fin.mk_lt_mk.mpr (by omega) :
        i < ⟨(extDistinctDPart ab A).numDistinctParts - 1, by omega⟩)).ne' (heq.trans hlast.symm)
    rw [multAt_def, hcount, ite_eq_right hpi_ne_b, ite_eq_right hpi_ne_a, zero_add, add_zero,
      ite_eq_left]
    rcases Multiset.mem_add.mp (partAt_mem_parts (extDistinctDPart ab A) i) with h | h
    · rcases Multiset.mem_add.mp h with h | h
      · exact absurd (Multiset.mem_replicate.mp h).2 hpi_ne_b
      · exact h
    · exact absurd (Multiset.mem_replicate.mp h).2 hpi_ne_a

private def extDistinctDEquiv :
    (Σ ab : AbPair, Finset (Fin (ab.1.2 - ab.1.1 - 1))) ≃ Σ n : ℕ, ↥(extDistinctD n) where
  toFun z := ⟨2 * z.1.1.1 + (∑ j ∈ z.2, (z.1.1.1 + 1 + j.1)) + 2 * z.1.1.2,
    ⟨extDistinctDPart z.1 z.2, extDistinctDPart_mem z.1 z.2⟩⟩
  invFun x :=
    let hp2 := two_le_numDistinctParts_of_mem_extDistinctD x.2.2
    let hn := pos_of_two_le_numDistinctParts hp2
    let ab : AbPair := ⟨(x.2.1.smallestPart, x.2.1.largestPart), smallestPart_pos hn x.2.1,
      (two_le_numDistinctParts_iff_smallestPart_lt_largestPart x.2.1).mp hp2⟩
    ⟨ab, Finset.univ.filter fun j ↦ ab.1.1 + 1 + j.1 ∈ x.2.1.parts⟩
  left_inv := fun ⟨ab, A⟩ ↦ by
    have ha1 := ab.2.1; have hab := ab.2.2
    obtain ⟨hlp, hsm⟩ := extDistinctDPart_endpoints ab A
    have hab_eq : (⟨((extDistinctDPart ab A).smallestPart, (extDistinctDPart ab A).largestPart),
        smallestPart_pos (by omega) _,
        (two_le_numDistinctParts_iff_smallestPart_lt_largestPart _).mp
          (two_le_numDistinctParts_of_mem_extDistinctD (extDistinctDPart_mem ab A))⟩ : AbPair) =
        ab := Subtype.ext (Prod.ext hsm hlp)
    refine Sigma.ext hab_eq
      (finset_fin_heq (congrArg (fun z : AbPair ↦ z.1.2 - z.1.1 - 1) hab_eq) _ _
        fun j₁ j₂ hj12 ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (extDistinctDPart ab A).smallestPart + 1 + j₁.1 ∈ (extDistinctDPart ab A).parts ↔ j₂ ∈ A
    nth_rw 1 [hsm]
    change ab.1.1 + 1 + j₁.1 ∈ Multiset.replicate 2 ab.1.2 +
      (A.map (finShiftEmb (ab.1.1 + 1) (ab.1.2 - ab.1.1 - 1))).val +
      Multiset.replicate 2 ab.1.1 ↔ j₂ ∈ A
    rw [Multiset.mem_add, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate]
    simp only [Finset.mem_val, Finset.mem_map, finShiftEmb_apply]; have hjlt := j₁.isLt
    refine ⟨?_, fun hj ↦ Or.inl (Or.inr ⟨j₂, hj, by omega⟩)⟩
    rintro ((⟨_, _⟩ | ⟨j', hj', heq⟩) | ⟨_, _⟩); · omega
    · exact (Fin.ext (by omega) : j₂ = j') ▸ hj'
    · omega
  right_inv := fun ⟨n, ⟨p, hp⟩⟩ ↦ by
    have hp2 := two_le_numDistinctParts_of_mem_extDistinctD hp
    have hn := pos_of_two_le_numDistinctParts hp2; have hsm_pos := smallestPart_pos hn p
    have hsm_lt := (two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mp hp2
    refine sigma_subtype_ext ?_
    change Multiset.replicate 2 p.largestPart +
      ((Finset.univ.filter fun j : Fin (p.largestPart - p.smallestPart - 1) ↦
        p.smallestPart + 1 + j.1 ∈ p.parts).map
          (finShiftEmb (p.smallestPart + 1) (p.largestPart - p.smallestPart - 1))).val +
      Multiset.replicate 2 p.smallestPart = p.parts
    ext y; rw [Multiset.count_add, Multiset.count_replicate, count_replicate_two_add_finset_val]
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, finShiftEmb_apply]
    by_cases hy_lp : y = p.largestPart
    · subst hy_lp; rw [ite_eq_left rfl, ← largestMult_def, (mem_extDistinctD.mp hp).2.1,
        ite_eq_right fun ⟨j, _, _⟩ ↦ by have := j.isLt; omega, ite_eq_right (by omega),
        add_zero, add_zero]
    · rw [ite_eq_right hy_lp, zero_add]
      by_cases hy_sm : p.smallestPart = y
      · subst hy_sm; rw [ite_eq_left rfl, ← smallestMult_def, (mem_extDistinctD.mp hp).2.2.1,
          ite_eq_right fun ⟨_, _, hj⟩ ↦ by omega, zero_add]
      · rw [ite_eq_right hy_sm, add_zero]
        by_cases hy_mem : y ∈ p.parts
        · have hy_gt := lt_of_le_of_ne (smallestPart_le_of_mem hy_mem) hy_sm
          have hy_lt := lt_of_le_of_ne (le_largestPart_of_mem hy_mem) hy_lp
          rw [ite_eq_left ⟨⟨y - (p.smallestPart + 1), by omega⟩,
            by rwa [Nat.add_sub_cancel' (by omega)], Nat.add_sub_cancel' (by omega)⟩]
          obtain ⟨i, hi0, rfl⟩ := exists_partAt_ne_zero hy_mem hy_lp
          obtain ⟨i', hilast, hpi'⟩ := exists_partAt_lt_last hy_mem (Ne.symm hy_sm)
          have hi'_eq : i' = i := (strictAnti_partAt p).injective hpi'
          rw [← hpi', ← multAt_def,
            (mem_extDistinctD.mp hp).2.2.2 i' (Nat.pos_of_ne_zero (hi'_eq ▸ hi0)) hilast]
        · rw [ite_eq_right fun ⟨_, hj, heq⟩ ↦ hy_mem (heq ▸ hj),
            Multiset.count_eq_zero.mpr hy_mem]

/-- Generating-function expansion for $\mathcal{E}_D$ (`|q| < 1`). -/
theorem subsetGenEval_extDistinctD_eq_tsum {q : ℝ} (hq : |q| < 1) :
    (Summable fun ab : {ab : ℕ × ℕ // 1 ≤ ab.1 ∧ ab.1 < ab.2} ↦
      q ^ (2 * ab.1.1) * (∏ x ∈ Finset.Icc (ab.1.1 + 1) (ab.1.2 - 1), (1 + q ^ x)) *
        q ^ (2 * ab.1.2)) ∧
    subsetGenEval extDistinctD q =
      ∑' ab : {ab : ℕ × ℕ // 1 ≤ ab.1 ∧ ab.1 < ab.2},
        q ^ (2 * ab.1.1) * (∏ x ∈ Finset.Icc (ab.1.1 + 1) (ab.1.2 - 1), (1 + q ^ x)) *
          q ^ (2 * ab.1.2) := by
  refine summable_and_tsum_of_sigmaEquiv extDistinctDEquiv hq fun ⟨⟨a, b⟩, ha1, hab⟩ ↦ ?_
  rw [tsum_fintype]
  change (∑ A : Finset (Fin (b - a - 1)), q ^ (2 * a + (∑ j ∈ A, (a + 1 + j.1)) + 2 * b)) = _
  simp_rw [pow_add (a := q) (2 * a + _), pow_add (a := q) (2 * a), mul_assoc]
  rw [← Finset.mul_sum]; congr 1; rw [← Finset.sum_mul]; congr 1
  simp_rw [← Finset.prod_pow_eq_pow_sum]; rw [← prod_one_add_fin_eq_sum]
  refine Finset.prod_bij (fun (j : Fin (b - a - 1)) _ ↦ a + 1 + j.1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
  exact ⟨⟨x - (a + 1), by omega⟩, Finset.mem_univ _, Nat.add_sub_cancel' (by omega)⟩

/-- Shifted $n \ge 2$ generating-function expansion for $\mathcal{E}_D$ (`|q| < 1`). -/
theorem tsum_add_two_extDistinctD_eq_tsum {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((extDistinctD (n + 2)).card : ℝ) * q ^ (n + 2)) =
      ∑' ab : {ab : ℕ × ℕ // 1 ≤ ab.1 ∧ ab.1 < ab.2},
        q ^ (2 * ab.1.1) * (∏ x ∈ Finset.Icc (ab.1.1 + 1) (ab.1.2 - 1), (1 + q ^ x)) *
          q ^ (2 * ab.1.2) := by
  rw [← subsetGenEval_eq_tsum_add_two_of_subset (S := extDistinctD)
    (fun _ ↦ Finset.filter_subset _ _) hq, (subsetGenEval_extDistinctD_eq_tsum hq).2]

/-! ### Extended Oddness Generating Functions (`main.tex` lines 1121–1122) -/

/-- Generating-function expansion for $\mathcal{F}_0$ (`|q| < 1`). -/
theorem subsetGenEval_extOdd0_eq_tsum {q : ℝ} (hq : |q| < 1) :
    (Summable fun k : ℕ ↦
      ∑' pv : {pv : StrictlyDecPosTuple (k + 2) //
        Even (pv.1 (Fin.last (k + 1))) ∧ ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → Odd (pv.1 i)},
      ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.2 < km.1},
        q ^ (km.1.1 * pv.1.1 0) *
          (∏ j : Fin k,
            (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
          q ^ (km.1.2 * pv.1.1 (Fin.last (k + 1)))) ∧
    subsetGenEval extOdd0 q =
      ∑' k : ℕ,
        ∑' pv : {pv : StrictlyDecPosTuple (k + 2) //
          Even (pv.1 (Fin.last (k + 1))) ∧ ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → Odd (pv.1 i)},
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.2 < km.1},
          q ^ (km.1.1 * pv.1.1 0) *
            (∏ j : Fin k,
              (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1.1 (Fin.last (k + 1))) := by
  refine subsetGenEval_eq_tsum_endpoint_two extOdd0
    (fun k pv ↦ Even (pv.1 (Fin.last (k + 1))) ∧
      ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → Odd (pv.1 i))
    (fun km ↦ km.2 < km.1) (fun _ _ hp ↦ two_le_numDistinctParts_of_mem_extOdd0 hp)
    (fun k pv mv ↦ ?_) hq
  rw [mem_extOdd0, smallestPart_partitionOfTuple (by omega),
    smallestMult_partitionOfTuple (by omega), largestMult_partitionOfTuple (by omega)]
  have hlast : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
  have hfl : (Fin.last (k + 1)).1 = k + 1 := Fin.val_last (k + 1)
  have hnd := numDistinctParts_partitionOfTuple pv mv; rw [hlast]
  refine ⟨fun ⟨_, hev, hodd, hmult⟩ ↦ ⟨⟨hev, fun i hi ↦ ?_⟩, hmult⟩,
    fun ⟨⟨hev, hodd⟩, hmult⟩ ↦ ⟨by omega, hev, fun i hi ↦ ?_, hmult⟩⟩
  · have hilt : i.1 + 1 < k + 2 := by
      have := i.isLt; have hne : i.1 ≠ k + 1 := fun h ↦ hi (Fin.ext (by omega)); omega
    simpa [partAt_eq_of_parts_sum pv.1 mv.1 pv.2.1 mv.2 (parts_partitionOfTuple pv mv)
      (Fin.cast hnd.symm i)] using hodd (Fin.cast hnd.symm i) (by rw [Fin.val_cast]; omega)
  · rw [partAt_eq_of_parts_sum pv.1 mv.1 pv.2.1 mv.2 (parts_partitionOfTuple pv mv) i]
    exact hodd (Fin.cast hnd i) fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_cast, Fin.val_last] at hv; omega

/-- Shifted $n \ge 2$ generating-function expansion for $\mathcal{F}_0$ (`|q| < 1`). -/
theorem tsum_add_two_extOdd0_eq_tsum {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((extOdd0 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      ∑' k : ℕ,
        ∑' pv : {pv : StrictlyDecPosTuple (k + 2) //
          Even (pv.1 (Fin.last (k + 1))) ∧ ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → Odd (pv.1 i)},
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.2 < km.1},
          q ^ (km.1.1 * pv.1.1 0) *
            (∏ j : Fin k,
              (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1.1 (Fin.last (k + 1))) := by
  rw [← subsetGenEval_eq_tsum_add_two_of_subset (S := extOdd0)
    (fun _ ↦ Finset.filter_subset _ _) hq, (subsetGenEval_extOdd0_eq_tsum hq).2]

/-- Generating-function expansion for $\mathcal{F}_1$ (`|q| < 1`, repairing LHS $p_{\mathcal{F}_0}$
in `main.tex` line 1122). -/
theorem subsetGenEval_extOdd1_eq_tsum {q : ℝ} (hq : |q| < 1) :
    (Summable fun k : ℕ ↦
      ∑' pv : {pv : StrictlyDecPosTuple (k + 2) //
        Even (pv.1 0) ∧ ∀ i : Fin (k + 2), i ≠ 0 → Odd (pv.1 i)},
      ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.1 < km.2},
        q ^ (km.1.1 * pv.1.1 0) *
          (∏ j : Fin k,
            (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
          q ^ (km.1.2 * pv.1.1 (Fin.last (k + 1)))) ∧
    subsetGenEval extOdd1 q =
      ∑' k : ℕ,
        ∑' pv : {pv : StrictlyDecPosTuple (k + 2) //
          Even (pv.1 0) ∧ ∀ i : Fin (k + 2), i ≠ 0 → Odd (pv.1 i)},
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.1 < km.2},
          q ^ (km.1.1 * pv.1.1 0) *
            (∏ j : Fin k,
              (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1.1 (Fin.last (k + 1))) := by
  refine subsetGenEval_eq_tsum_endpoint_two extOdd1
    (fun k pv ↦ Even (pv.1 0) ∧ ∀ i : Fin (k + 2), i ≠ 0 → Odd (pv.1 i))
    (fun km ↦ km.1 < km.2) (fun _ _ hp ↦ two_le_numDistinctParts_of_mem_extOdd1 hp)
    (fun k pv mv ↦ ?_) hq
  rw [mem_extOdd1, largestPart_partitionOfTuple (by omega),
    smallestMult_partitionOfTuple (by omega), largestMult_partitionOfTuple (by omega)]
  have hlast : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
  have hnd := numDistinctParts_partitionOfTuple pv mv; rw [hlast]
  refine ⟨fun ⟨_, hev, hodd, hmult⟩ ↦ ⟨⟨hev, fun i hi ↦ ?_⟩, hmult⟩,
    fun ⟨⟨hev, hodd⟩, hmult⟩ ↦ ⟨by omega, hev, fun i hi ↦ ?_, hmult⟩⟩
  · simpa [partAt_eq_of_parts_sum pv.1 mv.1 pv.2.1 mv.2 (parts_partitionOfTuple pv mv)
      (Fin.cast hnd.symm i)] using
      hodd (Fin.cast hnd.symm i)
        (by rw [Fin.val_cast]; exact Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h))
  · rw [partAt_eq_of_parts_sum pv.1 mv.1 pv.2.1 mv.2 (parts_partitionOfTuple pv mv) i]
    exact hodd (Fin.cast hnd i) fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_cast, Fin.val_zero] at hv; omega

/-- Shifted $n \ge 2$ generating-function expansion for $\mathcal{F}_1$ (`|q| < 1`). -/
theorem tsum_add_two_extOdd1_eq_tsum {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((extOdd1 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      ∑' k : ℕ,
        ∑' pv : {pv : StrictlyDecPosTuple (k + 2) //
          Even (pv.1 0) ∧ ∀ i : Fin (k + 2), i ≠ 0 → Odd (pv.1 i)},
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.1 < km.2},
          q ^ (km.1.1 * pv.1.1 0) *
            (∏ j : Fin k,
              (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1.1 (Fin.last (k + 1))) := by
  rw [← subsetGenEval_eq_tsum_add_two_of_subset (S := extOdd1)
    (fun _ ↦ Finset.filter_subset _ _) hq, (subsetGenEval_extOdd1_eq_tsum hq).2]

/-! ### Generating-Function Versions of Main Extension Theorems (`main.tex` lines 1141 & 1149) -/

private theorem card_distincts_zero : (distincts 0).card = 1 := by
  have h0 : distincts 0 = {default} := by
    ext p; rw [Subsingleton.elim p default, distincts, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨Finset.mem_univ _, Multiset.nodup_zero⟩⟩
  rw [h0, Finset.card_singleton]

private theorem card_odds_zero : (odds 0).card = 1 := by
  have h0 : odds 0 = {default} := by
    ext p
    rw [Subsingleton.elim p default, odds, restricted, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨Finset.mem_univ _, by intro x hx; simp at hx⟩⟩
  rw [h0, Finset.card_singleton]

private theorem monomial_one_eq_X_pow (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.monomial n (1 : R) = (PowerSeries.X : R⟦X⟧) ^ n := by
  ext k; simp [PowerSeries.coeff_monomial, PowerSeries.coeff_X_pow, eq_comm]

private theorem tsum_X_pow_mul_succ (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R]
    (d : ℕ) (hd : 0 < d) :
    (∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ (d * (j + 1))) =
      PowerSeries.mk fun n ↦ if 0 < n ∧ d ∣ n then (1 : R) else 0 := by
  let f : PowerSeries R := PowerSeries.mk fun n ↦ if 0 < n ∧ d ∣ n then (1 : R) else 0
  have hinj : Function.Injective (fun j : ℕ ↦ d * (j + 1)) := fun a b h ↦ by
    have := Nat.eq_of_mul_eq_mul_left hd h; omega
  have hsum := (hinj.hasSum_iff (f := fun n : ℕ ↦ PowerSeries.monomial n (PowerSeries.coeff n f))
    fun n hn ↦ ?_).mpr (PowerSeries.hasSum_of_monomials_self f)
  · refine (tsum_congr fun j ↦ ?_).trans hsum.tsum_eq
    have hdvd : 0 < d * (j + 1) ∧ d ∣ d * (j + 1) :=
      ⟨Nat.mul_pos hd (Nat.succ_pos j), dvd_mul_right d (j + 1)⟩
    simp only [Function.comp_apply, f, PowerSeries.coeff_mk, ite_eq_left hdvd,
      monomial_one_eq_X_pow]
  · have hnot : ¬ (0 < n ∧ d ∣ n) := by
      rintro ⟨hpos, k, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hpos
      · apply hn ⟨k - 1, ?_⟩; dsimp only; rw [Nat.sub_add_cancel hk]
    simp [f, hnot]

/-- Formal power-series version of the distinct-part extension theorem (`main.tex` line 1141). -/
theorem subsetGenSeries_distincts_eq_extDistinct (R : Type*) [Semiring R]
    [TopologicalSpace R] [T2Space R] :
    subsetGenSeries R distincts =
      (∑' n : ℕ, (PowerSeries.X : R⟦X⟧) ^ n) +
        subsetGenSeries R extDistinct0 +
        subsetGenSeries R extDistinct1 +
        subsetGenSeries R extDistinctD +
        (∑' k : ℕ, (PowerSeries.X : R⟦X⟧) ^ (3 * (k + 1))) := by
  have h1 : (∑' n : ℕ, (PowerSeries.X : R⟦X⟧) ^ n) = PowerSeries.mk fun _ ↦ (1 : R) :=
    (tsum_congr fun n ↦ by simp [monomial_one_eq_X_pow]).trans
      (PowerSeries.hasSum_of_monomials_self (PowerSeries.mk fun _ ↦ (1 : R))).tsum_eq
  rw [h1, tsum_X_pow_mul_succ R 3 (by omega)]
  ext (_ | n)
  · simp [card_distincts_zero]
  · simp only [map_add, coeff_subsetGenSeries, PowerSeries.coeff_mk]
    rw [card_distincts_eq_one_add_extDistinct (Nat.succ_pos n)]; push_cast
    by_cases h3 : 3 ∣ n + 1 <;> simp [h3, add_assoc]

private theorem geom_cube_tsum {q : ℝ} (hq : |q| < 1) :
    (∑' k : ℕ, q ^ (3 * (k + 1))) = q ^ 3 / (1 - q ^ 3) := by
  have hq3 : |q ^ 3| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by omega)
  have hmul : (fun k : ℕ ↦ q ^ (3 * (k + 1))) = fun k ↦ q ^ 3 * (q ^ 3) ^ k := funext fun k ↦ by
    rw [← pow_mul, ← pow_add, show 3 + 3 * k = 3 * (k + 1) by omega]
  rw [hmul, tsum_mul_left, tsum_geometric_of_abs_lt_one hq3, div_eq_mul_inv]

/-- Closed-form analytic generating-function identity for distinct-part extensions on `|q| < 1`. -/
theorem subsetGenEval_distincts_eq_extDistinct_closed {q : ℝ} (hq : |q| < 1) :
    subsetGenEval distincts q =
      (1 - q)⁻¹ + subsetGenEval extDistinct0 q + subsetGenEval extDistinct1 q +
        subsetGenEval extDistinctD q + q ^ 3 / (1 - q ^ 3) := by
  have hgeom0 : (1 - q)⁻¹ = ∑' n : ℕ, q ^ n := (tsum_geometric_of_abs_lt_one hq).symm
  have h3_sum : (∑' n : ℕ, if 3 ∣ n + 1 then q ^ (n + 1) else 0) =
      ∑' k : ℕ, q ^ (3 * (k + 1)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ 3 * k + 2) := fun _ _ h ↦ by dsimp at h; omega
    refine (hinj.tsum_eq fun n hn ↦ ?_).symm.trans (tsum_congr fun k ↦ ?_)
    · have hdiv : 3 ∣ n + 1 := by by_contra hndiv; simp [hndiv] at hn
      obtain ⟨k, hk⟩ := hdiv; refine ⟨k - 1, ?_⟩; dsimp only; omega
    · rw [ite_eq_left ⟨k + 1, by omega⟩]; congr 1
  have hs_ind_abs : Summable fun n : ℕ ↦ if 3 ∣ n + 1 then |q| ^ (n + 1) else 0 :=
    ((summable_geometric_of_abs_lt_one (by rwa [abs_abs] : |(|q|)| < 1)).comp_injective
      (add_left_injective 1)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> simp)
  have hs_ind : Summable fun n : ℕ ↦ if 3 ∣ n + 1 then q ^ (n + 1) else 0 :=
    hs_ind_abs.of_norm_bounded fun n ↦ by split_ifs <;> simp
  have h0_e0 := eq_empty_of_subset_distinctPartSizesGe_two (n := 0) (by omega)
    (Finset.filter_subset _ _ : extDistinct0 0 ⊆ distinctPartSizesGe 0 2)
  have h0_e1 := eq_empty_of_subset_distinctPartSizesGe_two (n := 0) (by omega)
    (Finset.filter_subset _ _ : extDistinct1 0 ⊆ distinctPartSizesGe 0 2)
  have h0_eD := eq_empty_of_subset_distinctPartSizesGe_two (n := 0) (by omega)
    (Finset.filter_subset _ _ : extDistinctD 0 ⊆ distinctPartSizesGe 0 2)
  rw [subsetGenEval_def, (summable_subsetGenEval distincts hq).tsum_eq_zero_add,
    card_distincts_zero, Nat.cast_one, pow_zero, mul_one, hgeom0,
    (summable_geometric_of_abs_lt_one hq).tsum_eq_zero_add, pow_zero,
    subsetGenEval_eq_tsum_add_one h0_e0 hq, subsetGenEval_eq_tsum_add_one h0_e1 hq,
    subsetGenEval_eq_tsum_add_one h0_eD hq, ← geom_cube_tsum hq, ← h3_sum]
  have hs_g : Summable fun n : ℕ ↦ q ^ (n + 1) :=
    (summable_geometric_of_abs_lt_one hq).comp_injective (add_left_injective 1)
  have hs0 := (summable_nat_add_iff 1).mpr (summable_subsetGenEval extDistinct0 hq)
  have hs1 := (summable_nat_add_iff 1).mpr (summable_subsetGenEval extDistinct1 hq)
  have hsD := (summable_nat_add_iff 1).mpr (summable_subsetGenEval extDistinctD hq)
  simp only [add_assoc]
  rw [← hsD.tsum_add hs_ind, ← hs1.tsum_add (hsD.add hs_ind),
    ← hs0.tsum_add (hs1.add (hsD.add hs_ind)),
    ← hs_g.tsum_add (hs0.add (hs1.add (hsD.add hs_ind)))]
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [card_distincts_eq_one_add_extDistinct (Nat.succ_pos n)]; push_cast; split_ifs <;> ring

/-- Shifted series version of the distinct-part extension theorem (`main.tex` line 1141). -/
theorem subsetGenEval_distincts_eq_extDistinct {q : ℝ} (hq : |q| < 1) :
    subsetGenEval distincts q =
      (∑' n : ℕ, q ^ n) +
        (∑' n : ℕ, ((extDistinct0 (n + 2)).card : ℝ) * q ^ (n + 2)) +
        (∑' n : ℕ, ((extDistinct1 (n + 2)).card : ℝ) * q ^ (n + 2)) +
        (∑' n : ℕ, ((extDistinctD (n + 2)).card : ℝ) * q ^ (n + 2)) +
        (∑' k : ℕ, q ^ (3 * (k + 1))) := by
  have hsub0 : ∀ n, extDistinct0 n ⊆ distinctPartSizesGe n 2 := fun _ ↦ Finset.filter_subset _ _
  have hsub1 : ∀ n, extDistinct1 n ⊆ distinctPartSizesGe n 2 := fun _ ↦ Finset.filter_subset _ _
  have hsubD : ∀ n, extDistinctD n ⊆ distinctPartSizesGe n 2 := fun _ ↦ Finset.filter_subset _ _
  rw [subsetGenEval_distincts_eq_extDistinct_closed hq, tsum_geometric_of_abs_lt_one hq,
    geom_cube_tsum hq, subsetGenEval_eq_tsum_add_two_of_subset hsub0 hq,
    subsetGenEval_eq_tsum_add_two_of_subset hsub1 hq,
    subsetGenEval_eq_tsum_add_two_of_subset hsubD hq]

/-- Formal power-series version of the odd-part extension theorem (`main.tex` line 1149, repairing
the second $p_{\mathcal{F}_0}$ to $p_{\mathcal{F}_1}$) in terms of `PowerSeries.lambertSeries`. -/
theorem subsetGenSeries_odds_eq_extOdd (R : Type*) [Semiring R] :
    subsetGenSeries R odds =
      1 + PaperLib.PowerSeries.lambertSeries (fun m ↦ if Odd m then (1 : R) else 0) +
        subsetGenSeries R extOdd0 + subsetGenSeries R extOdd1 := by
  ext (_ | n)
  · simp [card_odds_zero, PaperLib.PowerSeries.constantCoeff_lambertSeries]
  · simp only [map_add, PowerSeries.coeff_one, coeff_subsetGenSeries,
      PaperLib.PowerSeries.coeff_lambertSeries]
    rw [card_odds_eq_oddDivisors_add_extOdd (Nat.succ_pos n)]; push_cast
    simp [Finset.sum_boole]

/-- Double-sum formal power-series version of the odd-part extension theorem
(`main.tex` line 1149). -/
theorem subsetGenSeries_odds_eq_extOdd_tsum (R : Type*) [Semiring R]
    [TopologicalSpace R] [T2Space R] :
    subsetGenSeries R odds =
      1 + (∑' k : ℕ, ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((2 * k + 1) * (j + 1))) +
        subsetGenSeries R extOdd0 + subsetGenSeries R extOdd1 := by
  rw [subsetGenSeries_odds_eq_extOdd R]; congr 2; congr 1
  rw [← PaperLib.PowerSeries.tsum_lambertSeries (R := R)
    (a := fun m ↦ if Odd m then (1 : R) else 0)]
  have hinj : Function.Injective fun k : ℕ ↦ 2 * k := fun _ _ h ↦ by dsimp at h; omega
  let f : ℕ → R⟦X⟧ := fun m ↦
    PaperLib.PowerSeries.lambertTerm (R := R)
      (if Odd (m + 1) then (1 : R) else 0) (m + 1) (m + 1)
  refine (hinj.tsum_eq (f := f) fun m hm ↦ ?_).symm.trans
    (tsum_congr fun k ↦ ?_)
  · by_contra hm_not
    apply hm
    have hnot : ¬ Odd (m + 1) := by rintro ⟨k, hk⟩; exact hm_not ⟨k, by dsimp; omega⟩
    have hval : (if Odd (m + 1) then (1 : R) else 0) = 0 := ite_eq_right hnot
    change PaperLib.PowerSeries.lambertTerm
      (if Odd (m + 1) then (1 : R) else 0) (m + 1) (m + 1) = 0
    rw [hval, PaperLib.PowerSeries.lambertTerm_zero_left]
  · dsimp only [f]; rw [ite_eq_left ⟨k, rfl⟩, tsum_X_pow_mul_succ R (2 * k + 1) (by omega)]
    ext n; rw [PaperLib.PowerSeries.lambertTerm_def]
    simp only [map_one, one_mul, PowerSeries.coeff_X_pow_mul',
      PaperLib.PowerSeries.coeff_invOneSubXPow, PowerSeries.coeff_mk]
    by_cases hle : 2 * k + 1 ≤ n
    · rw [ite_eq_left hle]
      have hdvd : (2 * k + 1) ∣ n - (2 * k + 1) ↔ (2 * k + 1) ∣ n := by
        rw [← Nat.dvd_add_self_right, Nat.sub_add_cancel hle]
      simp [show 0 < n by omega, hdvd]
    · rw [ite_eq_right hle, ite_eq_right]
      rintro ⟨hpos, hdvd⟩; exact hle (Nat.le_of_dvd hpos hdvd)

/-- Summability of the odd-part Lambert series $\sum_{k=0}^\infty q^{2k+1} / (1 - q^{2k+1})$ on
`|q| < 1`. -/
theorem summable_odd_lambert_geom {q : ℝ} (hq : |q| < 1) :
    Summable fun k : ℕ ↦ q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) :=
  (summable_lambert_geom hq).comp_injective fun _ _ h ↦ by omega

private theorem tsum_odd_geom_row {r : ℝ} (hr : |r| < 1) (k : ℕ) :
    (∑' j : ℕ, r ^ ((2 * k + 1) * (j + 1))) = r ^ (2 * k + 1) / (1 - r ^ (2 * k + 1)) := by
  have hrk : |r ^ (2 * k + 1)| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg r) hr (by omega)
  have hmul : (fun j : ℕ ↦ r ^ ((2 * k + 1) * (j + 1))) =
      fun j ↦ r ^ (2 * k + 1) * (r ^ (2 * k + 1)) ^ j := funext fun j ↦ by
    rw [← pow_mul, ← pow_add, show 2 * k + 1 + (2 * k + 1) * j = (2 * k + 1) * (j + 1) by ring]
  rw [hmul, tsum_mul_left, tsum_geometric_of_abs_lt_one hrk, div_eq_mul_inv]

private theorem tsum_odd_lambert_geom_eq_divisors {q : ℝ} (hq : |q| < 1) :
    (∑' k : ℕ, q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1))) =
      ∑' n : ℕ, (((n + 1).divisors.filter Odd).card : ℝ) * q ^ (n + 1) := by
  let g : ℕ × ℕ → ℝ := fun kj ↦ q ^ ((2 * kj.1 + 1) * (kj.2 + 1))
  have hqabs : |(|q|)| < 1 := by rwa [abs_abs]
  have hg_abs : Summable fun kj : ℕ × ℕ ↦ |q| ^ ((2 * kj.1 + 1) * (kj.2 + 1)) := by
    refine (summable_prod_of_nonneg fun _ ↦ pow_nonneg (abs_nonneg q) _).mpr ⟨fun k ↦ ?_, ?_⟩
    · have hqk : |q| ^ (2 * k + 1) < 1 := pow_lt_one₀ (abs_nonneg q) hq (by omega)
      exact ((summable_geometric_of_lt_one (pow_nonneg (abs_nonneg q) _) hqk).mul_left
        (|q| ^ (2 * k + 1))).congr fun j ↦ by rw [← pow_mul, ← pow_add]; ring_nf
    · exact (summable_odd_lambert_geom hqabs).congr fun k ↦ (tsum_odd_geom_row hqabs k).symm
  have hg : Summable g := hg_abs.of_norm_bounded fun kj ↦ by
    dsimp only [g]; rw [Real.norm_eq_abs, abs_pow]
  simp_rw [← tsum_odd_geom_row hq]
  rw [← hg.tsum_prod' fun k ↦ hg.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2]
  let e : (ℕ × ℕ) ≃ Σ n : ℕ, ↥((n + 1).divisors.filter Odd) :=
    { toFun := fun kj ↦ ⟨(2 * kj.1 + 1) * (kj.2 + 1) - 1,
        ⟨2 * kj.1 + 1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨⟨kj.2 + 1, by rw [Nat.sub_add_cancel (Nat.mul_pos (by omega) (Nat.succ_pos _))]⟩,
            by omega⟩, ⟨kj.1, rfl⟩⟩⟩⟩
      invFun := fun y ↦ (y.2.1 / 2, (y.1 + 1) / y.2.1 - 1)
      left_inv := fun ⟨k, j⟩ ↦ by
        have hpos : 1 ≤ (2 * k + 1) * (j + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
        dsimp; rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel_left _ (by omega : 0 < 2 * k + 1)]
        exact Prod.ext (by omega) (by omega)
      right_inv := fun ⟨n, ⟨d, hd⟩⟩ ↦ by
        obtain ⟨hdvd, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hd
        obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hdvd
        have hq_pos : 1 ≤ (n + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdn) (by omega)
        have hd_eq : 2 * (d / 2) + 1 = d := by omega
        have hmul_eq : d * ((n + 1) / d - 1 + 1) = n + 1 := by
          rw [Nat.sub_add_cancel hq_pos]; exact Nat.mul_div_cancel' hdn
        refine Sigma.ext (by dsimp; rw [hd_eq, hmul_eq]; omega) ?_
        exact Subtype.heq_iff_coe_eq (fun _ ↦ by
          dsimp; rw [hd_eq, hmul_eq, Nat.add_sub_cancel]) |>.mpr (by dsimp; omega) }
  have he_eq : (∑' kj : ℕ × ℕ, g kj) =
      ∑' y : Σ n : ℕ, ↥((n + 1).divisors.filter Odd), (g ∘ e.symm) y := by
    rw [← e.tsum_eq (g ∘ e.symm)]; exact tsum_congr fun kj ↦ by simp
  rw [he_eq, (hg.comp_injective e.symm.injective).tsum_sigma]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype]
  have hterm : ∀ y : ↥((n + 1).divisors.filter Odd), (g ∘ e.symm) ⟨n, y⟩ = q ^ (n + 1) := fun y ↦ by
    dsimp [Function.comp_apply, g, e]
    obtain ⟨hdvd, ⟨r, hr⟩⟩ := Finset.mem_filter.mp y.2
    obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hdvd
    have hy_pos : 0 < y.1 := Nat.pos_of_dvd_of_pos hdn (Nat.succ_pos n)
    have hq_pos : 1 ≤ (n + 1) / y.1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdn) hy_pos
    have hd_eq : 2 * (y.1 / 2) + 1 = y.1 := by omega
    rw [hd_eq, Nat.sub_add_cancel hq_pos, Nat.mul_div_cancel' hdn]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- Analytic unit-disk version of the odd-part extension theorem (`main.tex` line 1149, repairing
the second $p_{\mathcal{F}_0}$ to $p_{\mathcal{F}_1}$) on `|q| < 1`. -/
theorem tsum_add_one_card_odds_eq_extOdd {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((odds (n + 1)).card : ℝ) * q ^ (n + 1)) =
      (∑' k : ℕ, q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1))) +
        (∑' n : ℕ, ((extOdd0 (n + 2)).card : ℝ) * q ^ (n + 2)) +
        (∑' n : ℕ, ((extOdd1 (n + 2)).card : ℝ) * q ^ (n + 2)) := by
  have hs_div : Summable fun n : ℕ ↦ (((n + 1).divisors.filter Odd).card : ℝ) * q ^ (n + 1) :=
    ((summable_nat_add_iff 1).mpr
      (summable_subsetGenEval odds (by rwa [abs_abs] : |(|q|)| < 1))).of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
      have hle : ((n + 1).divisors.filter Odd).card ≤ (odds (n + 1)).card := by
        rw [card_odds_eq_oddDivisors_add_extOdd (by omega)]; omega
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (pow_nonneg (abs_nonneg q) _)
  have h0_f0 := eq_empty_of_subset_distinctPartSizesGe_two (n := 0) (by omega)
    (Finset.filter_subset _ _ : extOdd0 0 ⊆ distinctPartSizesGe 0 2)
  have h0_f1 := eq_empty_of_subset_distinctPartSizesGe_two (n := 0) (by omega)
    (Finset.filter_subset _ _ : extOdd1 0 ⊆ distinctPartSizesGe 0 2)
  rw [tsum_odd_lambert_geom_eq_divisors hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset (S := extOdd0) (fun _ ↦ Finset.filter_subset _ _) hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset (S := extOdd1) (fun _ ↦ Finset.filter_subset _ _) hq,
    subsetGenEval_eq_tsum_add_one h0_f0 hq, subsetGenEval_eq_tsum_add_one h0_f1 hq]
  have hs0 := (summable_nat_add_iff 1).mpr (summable_subsetGenEval extOdd0 hq)
  have hs1 := (summable_nat_add_iff 1).mpr (summable_subsetGenEval extOdd1 hq)
  rw [← hs_div.tsum_add hs0, ← (hs_div.add hs0).tsum_add hs1]
  exact tsum_congr fun n ↦ by
    rw [card_odds_eq_oddDivisors_add_extOdd (by omega)]; push_cast; ring

/-! ### Compiling Errata Disproofs (`main.tex` lines 1117, 1118, 1119, 1122, 1149) -/

private theorem card_distincts_le_two_pow (n : ℕ) : (distincts n).card ≤ 2 ^ n := by
  let f : ↥(distincts n) → Finset (Fin n) :=
    fun p ↦ Finset.univ.filter fun j : Fin n ↦ j.1 + 1 ∈ p.1.parts
  have hinj : Function.Injective f := fun p q hpq ↦ Subtype.ext (Nat.Partition.ext <| by
    have hnd_p : p.1.parts.Nodup := (Finset.mem_filter.mp p.2).2
    have hnd_q : q.1.parts.Nodup := (Finset.mem_filter.mp q.2).2
    have hmem : ∀ a : ℕ, a ∈ p.1.parts ↔ a ∈ q.1.parts := fun a ↦ by
      by_cases hb : 1 ≤ a ∧ a ≤ n
      · have hja := congrArg (fun S : Finset (Fin n) ↦ (⟨a - 1, by omega⟩ : Fin n) ∈ S) hpq
        simpa [f, Nat.sub_add_cancel hb.1] using hja
      · exact ⟨fun ha ↦ absurd ⟨p.1.parts_pos ha, p.1.le_of_mem_parts ha⟩ hb,
          fun ha ↦ absurd ⟨q.1.parts_pos ha, q.1.le_of_mem_parts ha⟩ hb⟩
    ext a; rw [count_of_nodup hnd_p, count_of_nodup hnd_q]; simp only [hmem a])
  simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

private theorem two_mul_add_le_of_counts {n : ℕ} {p : n.Partition} {a b k : ℕ}
    (hab : a ≠ b) (ha : p.parts.count a = 2) (hb : k ≤ p.parts.count b) :
    2 * a + k * b ≤ n := by
  have hle : Multiset.replicate 2 a + Multiset.replicate k b ≤ p.parts := by
    rw [Multiset.le_iff_count]; intro x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases h1 : x = a
    · subst h1; rw [ite_eq_left rfl, ite_eq_right (Ne.symm hab), add_zero, ha]
    · rw [ite_eq_right (Ne.symm h1), zero_add]
      by_cases h2 : x = b
      · subst h2; rw [ite_eq_left rfl]; exact hb
      · rw [ite_eq_right (Ne.symm h2)]; exact Nat.zero_le _
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hle
  have hsum := congrArg Multiset.sum hr
  rw [p.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate,
    Multiset.sum_replicate, smul_eq_mul, smul_eq_mul] at hsum; omega

private theorem extDistinctD_eq_empty_of_lt_six {n : ℕ} (hn : n < 6) : extDistinctD n = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨hp2, hlm, hsm, _⟩ := mem_extDistinctD.mp hp
  have hsm_pos := smallestPart_pos (pos_of_two_le_numDistinctParts hp2) p
  have hlt := (two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mp hp2
  have hbound := two_mul_add_le_of_counts (a := p.largestPart) (b := p.smallestPart) (k := 2)
    (by omega) (by simpa [largestMult_def] using hlm) (by simpa [smallestMult_def] using hsm.ge)
  omega

private theorem tsum_shifted_le_geom_eighth (S : ∀ n : ℕ, Finset n.Partition) (k : ℕ)
    (hvan : ∀ n < k, S n = ∅) (hcard : ∀ m : ℕ, (S (m + k)).card ≤ 2 ^ (m + k)) :
    subsetGenEval S (1 / 16) ≤ (1 / 8 : ℝ) ^ k / (1 - 1 / 8) := by
  have hq : |(1 / 16 : ℝ)| < 1 := by norm_num
  have hq8 : |(1 / 8 : ℝ)| < 1 := by norm_num
  have hshift : subsetGenEval S (1 / 16) =
      ∑' m : ℕ, ((S (m + k)).card : ℝ) * (1 / 16 : ℝ) ^ (m + k) := by
    rw [subsetGenEval_def]
    refine ((add_left_injective k).tsum_eq fun n hn ↦ ?_).symm
    have hge : k ≤ n := by by_contra hlt; have hemp := hvan n (by omega); simp [hemp] at hn
    exact ⟨n - k, Nat.sub_add_cancel hge⟩
  rw [hshift]
  refine (((summable_nat_add_iff k).mpr (summable_subsetGenEval S hq)).tsum_le_tsum
    (fun m ↦ ?_) ((summable_geometric_of_abs_lt_one hq8).comp_injective
      (add_left_injective k))).trans_eq ?_
  · have hc : ((S (m + k)).card : ℝ) ≤ (2 : ℝ) ^ (m + k) := by exact_mod_cast hcard m
    calc ((S (m + k)).card : ℝ) * (1 / 16 : ℝ) ^ (m + k)
        ≤ (2 : ℝ) ^ (m + k) * (1 / 16 : ℝ) ^ (m + k) := by gcongr
      _ = (1 / 8 : ℝ) ^ (m + k) := by rw [← mul_pow]; norm_num
  · have hmul : (fun m : ℕ ↦ (1 / 8 : ℝ) ^ (m + k)) = fun m ↦ (1 / 8 : ℝ) ^ k * (1 / 8 : ℝ) ^ m :=
      funext fun m ↦ by rw [pow_add (a := (1 / 8 : ℝ)) m k, mul_comm]
    simp_rw [Function.comp_apply, hmul]
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hq8, ← div_eq_mul_inv]

private theorem summable_half_pow_two_mul_add (c : ℕ) :
    Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (2 * (m + c)) :=
  (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).comp_injective
    (fun a b h ↦ by dsimp at h; omega : Function.Injective fun m : ℕ ↦ 2 * (m + c))

/-- Disproof of the unrepaired $\mathcal{E}_0$ generating function (`main.tex` line 1117). -/
theorem extDistinct0_unrepaired_genfun_erratum :
    extDistinct0 4 = ∅ ∧ |(1 / 2 : ℝ)| < 1 ∧
    subsetGenEval extDistinct0 (1 / 2) <
      ∑' m : ℕ, (∏ j ∈ Finset.range (m + 1), (1 + (1 / 2 : ℝ) ^ (j + 1))) *
        (1 / 2 : ℝ) ^ (2 * (m + 2)) := by
  have hq : |(1 / 2 : ℝ)| < 1 := by norm_num
  have h4 : extDistinct0 4 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    obtain ⟨hp2, hlm, _⟩ := mem_extDistinct0.mp hp
    have hpos := pos_of_two_le_numDistinctParts hp2; have hsm_pos := smallestPart_pos hpos p
    have hlt := (two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mp hp2
    have hbound := two_mul_add_le_of_counts (a := p.largestPart) (b := p.smallestPart) (k := 1)
      (by omega) (by simpa [largestMult_def] using hlm)
      (Multiset.count_pos.mpr (smallestPart_mem_parts hpos p)); omega
  obtain ⟨hs_rep, heq_rep⟩ := subsetGenEval_extDistinct0_eq_tsum hq
  refine ⟨h4, hq, heq_rep ▸ hs_rep.tsum_lt_tsum (fun m ↦ ?_) (i := 0) (by norm_num)
    ((hs_rep.add (summable_half_pow_two_mul_add 2)).congr fun _ ↦ by ring)⟩
  have hqp : 0 ≤ (1 / 2 : ℝ) ^ (2 * (m + 2)) := by positivity
  nlinarith

/-- Disproof of the unrepaired $\mathcal{E}_1$ generating function (`main.tex` line 1118). -/
theorem extDistinct1_unrepaired_genfun_erratum :
    extDistinct1 2 = ∅ ∧ |(1 / 2 : ℝ)| < 1 ∧
    subsetGenEval extDistinct1 (1 / 2) <
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * (k + 1)) * ∏' m : ℕ, (1 + (1 / 2 : ℝ) ^ (k + 2 + m)) := by
  have hq : |(1 / 2 : ℝ)| < 1 := by norm_num
  have h2 : extDistinct1 2 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
    obtain ⟨hp2, hsm, _⟩ := mem_extDistinct1.mp hp
    have hpos := pos_of_two_le_numDistinctParts hp2; have hsm_pos := smallestPart_pos hpos p
    have hlt := (two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mp hp2
    have hbound := two_mul_add_le_of_counts (a := p.smallestPart) (b := p.largestPart) (k := 1)
      (by omega) (by simpa [smallestMult_def] using hsm)
      (Multiset.count_pos.mpr (largestPart_mem_parts hpos p)); omega
  obtain ⟨hs_rep, heq_rep⟩ := subsetGenEval_extDistinct1_eq_tsum hq
  refine ⟨h2, hq, heq_rep ▸ hs_rep.tsum_lt_tsum (fun k ↦ ?_) (i := 0) (by norm_num)
    ((hs_rep.add (summable_half_pow_two_mul_add 1)).congr fun _ ↦ by ring)⟩
  have hqp : 0 ≤ (1 / 2 : ℝ) ^ (2 * (k + 1)) := by positivity
  nlinarith

private theorem exists_witness_four :
    ∃ p : (4 : ℕ).Partition, p ∈ extDistinct1 4 ∧ p ∈ extOdd1 4 := by
  let p := ofSums 4 {2, 1, 1} (by decide)
  have hp : p.parts = {2, 1, 1} := rfl
  have hlp : p.largestPart = 2 := (largestPart_eq_iff (by omega)).mpr
    ⟨by rw [hp]; decide, fun x hx ↦ by
      rw [hp] at hx; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hx; omega⟩
  have hsm : p.smallestPart = 1 := (smallestPart_eq_iff (by omega)).mpr
    ⟨by rw [hp]; decide, fun x hx ↦ by
      rw [hp] at hx; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at hx; omega⟩
  have hp2 : 2 ≤ p.numDistinctParts :=
    (two_le_numDistinctParts_iff_smallestPart_lt_largestPart p).mpr (by omega)
  have hnd : p.numDistinctParts = 2 := by rw [numDistinctParts_def, hp]; decide
  have hlm : largestMult p = 1 := by rw [largestMult_def, hlp, hp]; decide
  have hsmm : smallestMult p = 2 := by rw [smallestMult_def, hsm, hp]; decide
  refine ⟨p, mem_extDistinct1.mpr ⟨hp2, hsmm, fun i hi ↦ ?_⟩,
    mem_extOdd1.mpr ⟨hp2, by rw [hlp]; decide, fun i hi ↦ ?_, by omega⟩⟩
  · have hi0 : i = ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hp2⟩ := by
      refine Fin.ext ?_; dsimp only; omega
    have h0eq : partAt p i = 2 := hi0 ▸ (partAt_zero_eq_largestPart p (by omega)).trans hlp
    rw [multAt_def, h0eq, hp]; decide
  · have hmem : partAt p i ∈ ({2, 1, 1} : Multiset ℕ) := hp ▸ partAt_mem_parts p i
    have hne2 : partAt p i ≠ 2 := fun h2 ↦
      (strictAnti_partAt p (Fin.mk_lt_mk.mpr hi :
        (⟨0, by omega⟩ : Fin p.numDistinctParts) < i)).ne
        (h2.trans ((partAt_zero_eq_largestPart p (by omega)).trans hlp).symm)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    have h1eq : partAt p i = 1 := by rcases hmem with h1 | h2 | h3 <;> omega
    rw [h1eq]; decide

private theorem erratum_lower_bound_sixteenth (S : ∀ n : ℕ, Finset n.Partition)
    (hc : 1 ≤ (S 4).card) : (1 / 16 : ℝ) ^ 4 ≤ subsetGenEval S (1 / 16) := by
  have : (1 : ℝ) ≤ ((S 4).card : ℝ) := by exact_mod_cast hc
  calc (1 / 16 : ℝ) ^ 4 ≤ ((S 4).card : ℝ) * (1 / 16 : ℝ) ^ 4 := by nlinarith
    _ ≤ subsetGenEval S (1 / 16) :=
        (summable_subsetGenEval S (by norm_num)).le_tsum 4 fun _ _ ↦ by positivity

/-- Disproof of the misprinted LHS $p_{\mathcal{E}_1}$ in `main.tex` line 1119. -/
theorem extDistinct1_ne_extDistinctD_genfun_erratum :
    1 ≤ (extDistinct1 4).card ∧ (extDistinctD 4).card = 0 ∧
    (subsetGenSeries ℤ extDistinct1).coeff 4 ≠ (subsetGenSeries ℤ extDistinctD).coeff 4 ∧
    |(1 / 16 : ℝ)| < 1 ∧
    subsetGenEval extDistinctD (1 / 16) < subsetGenEval extDistinct1 (1 / 16) := by
  have hq : |(1 / 16 : ℝ)| < 1 := by norm_num
  obtain ⟨p, hp1, _⟩ := exists_witness_four
  have hc1 : 1 ≤ (extDistinct1 4).card := Finset.card_pos.mpr ⟨p, hp1⟩
  have hcD : (extDistinctD 4).card = 0 := by
    rw [extDistinctD_eq_empty_of_lt_six (by omega), Finset.card_empty]
  have hcoeff : (subsetGenSeries ℤ extDistinct1).coeff 4 ≠
      (subsetGenSeries ℤ extDistinctD).coeff 4 := by simp only [coeff_subsetGenSeries]; omega
  have hlow := erratum_lower_bound_sixteenth extDistinct1 hc1
  have hup := tsum_shifted_le_geom_eighth extDistinctD 6
    (fun _ h ↦ extDistinctD_eq_empty_of_lt_six h) fun m ↦ by
      rw [← card_distincts_inter_triangleD_ge_three_eq_card_extDistinctD]
      exact (Finset.card_le_card
        (Finset.inter_subset_left.trans Finset.inter_subset_left)).trans
        (card_distincts_le_two_pow _)
  have hnum : (1 / 8 : ℝ) ^ 6 / (1 - 1 / 8) < (1 / 16 : ℝ) ^ 4 := by norm_num
  exact ⟨hc1, hcD, hcoeff, hq, by linarith⟩

/-- Disproof of the misprinted $p_{\mathcal{F}_0}$ in `main.tex` lines 1122 and 1149. -/
theorem extOdd0_ne_extOdd1_genfun_erratum :
    (extOdd0 4).card = 0 ∧ 1 ≤ (extOdd1 4).card ∧
    (subsetGenSeries ℤ extOdd0).coeff 4 ≠ (subsetGenSeries ℤ extOdd1).coeff 4 ∧
    |(1 / 16 : ℝ)| < 1 ∧ subsetGenEval extOdd0 (1 / 16) < subsetGenEval extOdd1 (1 / 16) ∧
    (∑' n : ℕ, ((odds (n + 1)).card : ℝ) * (1 / 16 : ℝ) ^ (n + 1)) ≠
      (∑' k : ℕ, (1 / 16 : ℝ) ^ (2 * k + 1) / (1 - (1 / 16 : ℝ) ^ (2 * k + 1))) +
        (∑' n : ℕ, ((extOdd0 (n + 2)).card : ℝ) * (1 / 16 : ℝ) ^ (n + 2)) +
        (∑' n : ℕ, ((extOdd0 (n + 2)).card : ℝ) * (1 / 16 : ℝ) ^ (n + 2)) := by
  have hq : |(1 / 16 : ℝ)| < 1 := by norm_num
  have h0_lt8 : ∀ n < 8, extOdd0 n = ∅ := fun _ hn ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by have := eight_le_of_mem_extOdd0 hp; omega
  have hc0 : (extOdd0 4).card = 0 := by rw [h0_lt8 4 (by omega), Finset.card_empty]
  obtain ⟨p, _, hp1⟩ := exists_witness_four
  have hc1 : 1 ≤ (extOdd1 4).card := Finset.card_pos.mpr ⟨p, hp1⟩
  have hcoeff : (subsetGenSeries ℤ extOdd0).coeff 4 ≠ (subsetGenSeries ℤ extOdd1).coeff 4 := by
    simp only [coeff_subsetGenSeries]; omega
  have hlow := erratum_lower_bound_sixteenth extOdd1 hc1
  have hup := tsum_shifted_le_geom_eighth extOdd0 8 h0_lt8 fun m ↦ by
    rw [← card_odds_inter_triangle0_eq_card_extOdd0]
    exact (Finset.card_le_card Finset.inter_subset_left).trans
      ((euler_partition_identity (m + 8)).symm ▸ card_distincts_le_two_pow _)
  have hnum : (1 / 8 : ℝ) ^ 8 / (1 - 1 / 8) < (1 / 16 : ℝ) ^ 4 := by norm_num
  have hlt : subsetGenEval extOdd0 (1 / 16) < subsetGenEval extOdd1 (1 / 16) := by linarith
  have hne_1149 : (∑' n : ℕ, ((odds (n + 1)).card : ℝ) * (1 / 16 : ℝ) ^ (n + 1)) ≠
      (∑' k : ℕ, (1 / 16 : ℝ) ^ (2 * k + 1) / (1 - (1 / 16 : ℝ) ^ (2 * k + 1))) +
        (∑' n : ℕ, ((extOdd0 (n + 2)).card : ℝ) * (1 / 16 : ℝ) ^ (n + 2)) +
        (∑' n : ℕ, ((extOdd0 (n + 2)).card : ℝ) * (1 / 16 : ℝ) ^ (n + 2)) := by
    rw [tsum_add_one_card_odds_eq_extOdd hq,
      ← subsetGenEval_eq_tsum_add_two_of_subset (S := extOdd0)
        (fun _ ↦ Finset.filter_subset _ _) hq,
      ← subsetGenEval_eq_tsum_add_two_of_subset (S := extOdd1)
        (fun _ ↦ Finset.filter_subset _ _) hq]; linarith
  exact ⟨hc0, hc1, hcoeff, hq, hlt, hne_1149⟩

/-- Disproof of writing $1 - \lambda_i$ in place of $1 - q^{\lambda_i}$ in the interior geometric
factors (`main.tex` lines 1067–1092): on the interior part $\lambda_2 = 2$ of
$(\lambda_1, \lambda_2, \lambda_3) = (3, 2, 1) \in \mathrm{StrictlyDecPosTuple}\; 3$ at
`q = 1 / 2` (`|1 / 2| < 1`), the collapsed sum over positive multiplicities `mv : PosMultTuple 1`
equals `(1 / 2) ^ 2 / (1 - (1 / 2) ^ 2) = 1 / 3 > 0`, whereas `(1 / 2) ^ 2 / (1 - 2) = -1 / 4`. -/
theorem interior_geom_missing_base_erratum :
    ∃ pv : StrictlyDecPosTuple 3,
      pv.1 = ![3, 2, 1] ∧ |(1 / 2 : ℝ)| < 1 ∧
      (∑' mv : PosMultTuple 1, (1 / 2 : ℝ) ^ ∑ i : Fin 1, mv.1 i * pv.1 ⟨i.1 + 1, by omega⟩) =
        1 / 3 ∧
      (1 / 2 : ℝ) ^ pv.1 1 / (1 - (pv.1 1 : ℝ)) = -1 / 4 ∧
      (∑' mv : PosMultTuple 1, (1 / 2 : ℝ) ^ ∑ i : Fin 1, mv.1 i * pv.1 ⟨i.1 + 1, by omega⟩) ≠
        (1 / 2 : ℝ) ^ pv.1 1 / (1 - (pv.1 1 : ℝ)) := by
  let pv : StrictlyDecPosTuple 3 := ⟨![3, 2, 1], by decide, by decide⟩
  have hq : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hts := tsum_posMultTuple_pow (fun i : Fin 1 ↦ pv.1 ⟨i.1 + 1, by omega⟩)
    (fun i ↦ pv.2.2 _) hq
  rw [Fin.prod_univ_one] at hts
  have hpv1 : pv.1 1 = 2 := rfl
  have hval : (1 / 2 : ℝ) ^ pv.1 ⟨(0 : Fin 1).1 + 1, by omega⟩ /
      (1 - (1 / 2 : ℝ) ^ pv.1 ⟨(0 : Fin 1).1 + 1, by omega⟩) = 1 / 3 := by
    change (1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) = 1 / 3; norm_num
  have hbad : (1 / 2 : ℝ) ^ pv.1 1 / (1 - (pv.1 1 : ℝ)) = -1 / 4 := by
    rw [hpv1]; norm_num
  exact ⟨pv, rfl, hq, hts.trans hval, hbad, by rw [hts, hval, hbad]; norm_num⟩

/-- Disproof of starting the collapsed interior geometric product at `i = 1` instead of `i = 2` in
the second-iterate generating functions (`main.tex` lines 1100, 1104, 1108, 1112): at `m = 3` on
`pv = (3, 2, 1) : StrictlyDecPosTuple 3` and `q = 1 / 2` (`|1 / 2| < 1`),
1. For `secondImage00` (`(k₁, k₂, k₃) = (3, 1, 2)`) and `secondImage10` (`(2, 2, 1)`), all three
   multiplicities are fixed so the `i = 2..m-2` interior product is `1`, whereas `∏_{i=1}^{1}`
   multiplies by `(1 / 2) ^ 3 / (1 - (1 / 2) ^ 3) = 1 / 7 ≠ 1`.
2. For `secondImage01` (`(k₁, k₃) = (2, 3)`) and `secondImage11` (`(1, 3)`), summing over `k₂ > 0`
   yields `∏_{i=2}^{2} = 1 / 3`, whereas `∏_{i=1}^{2}` gives `(1 / 7) * (1 / 3) = 1 / 21 ≠ 1 / 3`.
-/
theorem secondImage_prod_from_one_erratum :
    ∃ pv : StrictlyDecPosTuple 3,
      pv.1 = ![3, 2, 1] ∧ |(1 / 2 : ℝ)| < 1 ∧
      (∏ j : Fin 0,
        ((1 / 2 : ℝ) ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - (1 / 2 : ℝ) ^ pv.1 ⟨j.1 + 1, by omega⟩))) ≠
      (∏ j : Fin 1,
        ((1 / 2 : ℝ) ^ pv.1 ⟨j.1, by omega⟩ / (1 - (1 / 2 : ℝ) ^ pv.1 ⟨j.1, by omega⟩))) ∧
      (∑' mv : PosMultTuple 1, (1 / 2 : ℝ) ^ ∑ i : Fin 1, mv.1 i * pv.1 ⟨i.1 + 1, by omega⟩) ≠
      (∏ j : Fin 2,
        ((1 / 2 : ℝ) ^ pv.1 ⟨j.1, by omega⟩ / (1 - (1 / 2 : ℝ) ^ pv.1 ⟨j.1, by omega⟩))) := by
  let pv : StrictlyDecPosTuple 3 := ⟨![3, 2, 1], by decide, by decide⟩
  have hq : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hts := tsum_posMultTuple_pow (fun i : Fin 1 ↦ pv.1 ⟨i.1 + 1, by omega⟩)
    (fun i ↦ pv.2.2 _) hq
  refine ⟨pv, rfl, hq, ?_, ?_⟩
  · rw [Fin.prod_univ_zero, Fin.prod_univ_one]
    change (1 : ℝ) ≠ (1 / 2 : ℝ) ^ 3 / (1 - (1 / 2 : ℝ) ^ 3)
    norm_num
  · rw [hts, Fin.prod_univ_one, Fin.prod_univ_two]
    change (1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) ≠
      ((1 / 2 : ℝ) ^ 3 / (1 - (1 / 2 : ℝ) ^ 3)) * ((1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2))
    norm_num

end Papers.arxiv_2212_02369
