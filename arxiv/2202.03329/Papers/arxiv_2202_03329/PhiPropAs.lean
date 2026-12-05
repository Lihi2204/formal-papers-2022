module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Hannah E. Burson,
   Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen, "Mock theta functions and related
   combinatorics", arXiv:2202.03329, https://arxiv.org/abs/2202.03329. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03329.PhiPsiMap

/-!
# Proposition 5.2 and Corollary 5.3 for $\phi(q)$

This module formalizes in Lean under standard Lean axioms the Section 5.2 combinatorial proof of
$2 F_3(q) - F_2(q) \succeq_S 0$ (`seriesNonnegExcept_two_mul_phiF3PS_sub_phiF2PS`,
`four_le_coeff_two_mul_phiF3PS_sub_phiF2PS`) and Corollary 5.3
(`seriesNonnegExcept_two_mul_phiF3PS_sub_phiF2PS_mul_squaresSumPS`) for `arXiv:2202.03329v1`.

## Formalization Notes

In lines 792, 818, 825 of `main.tex`, subcase
$\xi_1 = \xi_2 = c - 1, \xi_3 = c - 3$ at $c \in \{8, 10\}$ overlaps $\mu(3c - 4)$ and witness
tuples at $(n, k) = (45, 5), (46, 4)$ repeat a part; placing $c \le 10$ in $\mathcal{E}(n)$,
running the injection for $n \ge 56$, and checking $n < 56$ directly proves the stated bounds.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology
namespace Papers.arxiv_2202_03329
open Finset (Icc card_attach card_bij card_eq_sum_card_fiberwise card_eq_sum_ones card_filter
  card_filter_add_card_filter_not card_image_of_injOn card_le_card_of_injOn card_le_one
  card_singleton coe_insert coe_singleton disjoint_left eq_empty_iff_forall_notMem
  filter_eq_empty_iff filter_eq_self filter_subset inter_eq_right inter_subset_right mem_Icc
  mem_biUnion mem_coe mem_filter mem_image mem_product mem_range mem_sdiff mem_sigma mem_union
  mem_union_left mem_union_right mem_univ nonempty_iff_ne_empty notMem_empty prod_range_succ
  prod_range_zero sum_add_distrib sum_bij sum_comm sum_congr sum_const
  sum_eq_card_fixedPoints_of_signReversing sum_eq_zero sum_fiberwise_of_maps_to sum_filter
  sum_filter_add_sum_filter_not sum_ite_mem sum_le_sum sum_le_sum_of_subset
  sum_le_sum_of_subset_of_nonneg sum_mul sum_product sum_product' sum_range_succ sum_sdiff
  sum_sub_distrib)
open Multiset (add_cons card_cons card_erase_of_mem coe_sort cons_add cons_coe cons_erase
  cons_swap count_eq_zero count_filter count_pos eq_zero_iff_forall_notMem erase_cons_head
  erase_cons_tail filter_cons_of_neg filter_cons_of_pos filter_zero insert_eq_cons le_sum_of_mem
  length_sort mem_add mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_of_mem_erase mem_sort
  mem_toFinset nodup_iff_count_le_one nodup_zero pairwise_sort singleton_add sort_eq sum_singleton
  sum_zero toFinset_card_of_nodup)
open List (filter_cons foldl_append foldl_cons foldl_nil getD_cons_succ getD_cons_zero
  getD_eq_getElem getElem_mem length_attach map_append map_cons mem_flatMap mem_map
  mergeSort_eq_self nodup_attach nodup_flatMap not_mem_nil pairwise_cons pairwise_singleton
  range_add range_succ range_zero replicate sum_append)
open PowerSeries (X mk coeff coeff_X_pow coeff_X_pow_mul' coeff_mk coeff_mul coeff_one invOfUnit
  mul_invOfUnit)
open PowerSeries.WithPiTopology (continuous_coeff tendsto_iff_coeff_tendsto)
private abbrev PS := PowerSeries ℤ
private abbrev Ap := Σ k : ℕ, k.Partition × ℕ
private abbrev Ut := Σ m : ℕ, m.Partition × ℕ × ℕ
private abbrev iteL := @ite_eq_left
private abbrev iteR := @ite_eq_right
private abbrev Fr := Finset.range
private abbrev dOP := distinctOddPartitions
private noncomputable abbrev oDP := oddDistinctProdPS

/-! ### Truncated Series Computation for Small Indices -/

private lemma list_sum_map_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Fr n, f i := by
  induction n with
  | zero => simp
  | succ k ih => rw [range_succ, map_append, sum_append, ih, sum_range_succ]; simp
private def stepOdd (a : ℕ) (v : List ℤ) : List ℤ :=
  (List.range 66).map fun d ↦ v.getD d 0 + if a ≤ d then v.getD (d - a) 0 else 0
private def oddProdVecAt (M : ℕ) : List ℤ :=
  (List.range M).foldl (fun v m ↦ stepOdd (2 * m + 1) v) (1 :: replicate 65 0)
private lemma getD_replicate_zero (k i : ℕ) : (replicate k (0 : ℤ)).getD i 0 = 0 := by
  by_cases hi : i < k
  · simp [hi]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, iteR (fun h ↦ absurd h hi)]; rfl
private lemma getD_oddProdVecAt (M d : ℕ) (hd : d < 66) : (oddProdVecAt M).getD d 0 =
    coeff d (∏ m ∈ Fr M, (1 + (X : PS) ^ (2 * m + 1))) := by
  induction M generalizing d with
  | zero =>
    rw [oddProdVecAt, range_zero, foldl_nil, prod_range_zero, coeff_one]
    rcases d with _ | d' <;>
      [simp; rw [iteR (Nat.succ_ne_zero d'), getD_cons_succ, getD_replicate_zero]]
  | succ m ih =>
    have hstep (a : ℕ) (v : List ℤ) :
        (stepOdd a v).getD d 0 = v.getD d 0 + if a ≤ d then v.getD (d - a) 0 else 0 := by
      have hlen : d < (stepOdd a v).length := by simp [stepOdd, hd]
      rw [getD_eq_getElem _ _ hlen]; simp [stepOdd]
    rw [oddProdVecAt, range_succ, foldl_append, foldl_cons, foldl_nil, ← oddProdVecAt, hstep,
      prod_range_succ, mul_add, mul_one, mul_comm _ ((X : PS) ^ (2 * m + 1)), map_add,
      coeff_X_pow_mul', ih d hd]
    by_cases hm : 2 * m + 1 ≤ d
    · rw [iteL hm, iteL hm, ih (d - (2 * m + 1)) (by omega)]
    · simp [hm]
private lemma coeff_oddProd_eq_vec {d : ℕ} (hd : d < 66) :
    coeff d oDP = (oddProdVecAt 33).getD d 0 := by
  rw [getD_oddProdVecAt 33 d hd, coeff_oddDistinctProdPS]; have hstab : ∀ M ≥ 33,
      coeff d (∏ m ∈ Fr M, (1 + (X : PS) ^ (2 * m + 1))) =
      coeff d (∏ m ∈ Fr 33, (1 + (X : PS) ^ (2 * m + 1))) := by
    intro M hM; induction M, hM using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [prod_range_succ, mul_add, mul_one, mul_comm _ ((X : PS) ^ (2 * k + 1)), map_add,
        coeff_X_pow_mul', iteR (by omega), _root_.add_zero, ih]
  have ht1 := ((tendsto_iff_coeff_tendsto ..).mp hasProd_oddDistinctProdPS d).comp
    Filter.tendsto_finset_range
  rw [coeff_mk] at ht1; exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr'
    (Filter.eventually_atTop.mpr ⟨33, fun M hM ↦ (hstab M hM).symm⟩))
private def oddProdLit33 : List ℤ :=
  [1,1,0,1,1,1,1,1,2,2,2,2,3,3,3,4,5,5,5,6,7,8,8,9,11,12,12,14,16,17,18,20,23,25,26,29,33,
   35,37,41,46,49,52,57,63,68,72,78,87,93,98,107,117,125,133,144,157,168,178,192,209,223,236,
   255,276,294]
private lemma oddProdVecAt_33_eq_lit : oddProdVecAt 33 = oddProdLit33 := by
  let v6 : List ℤ := [1,1,0,1,1,1,1,1,2,2,2,2,3,2,2,3,3,3,2,3,3,3,2,2,3,2,2,2,2,1,1,1,1,1,0,
    1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let v12 : List ℤ := [1,1,0,1,1,1,1,1,2,2,2,2,3,3,3,4,5,5,5,6,7,8,8,9,11,11,11,13,14,15,15,
    17,19,20,20,22,25,25,26,28,31,31,32,34,37,38,38,40,44,44,44,47,49,50,50,53,55,56,55,58,60,
    60,59,62,64,63]
  let v18 : List ℤ := [1,1,0,1,1,1,1,1,2,2,2,2,3,3,3,4,5,5,5,6,7,8,8,9,11,12,12,14,16,17,18,
    20,23,25,26,29,33,34,36,40,44,47,49,54,59,63,66,71,79,83,87,94,102,107,113,121,131,138,144,
    154,166,174,181,194,207,217]
  let v25 : List ℤ := [1,1,0,1,1,1,1,1,2,2,2,2,3,3,3,4,5,5,5,6,7,8,8,9,11,12,12,14,16,17,18,
    20,23,25,26,29,33,35,37,41,46,49,52,57,63,68,72,78,87,93,98,106,116,124,131,142,154,165,
    174,187,203,216,228,245,265,281]
  have hs (a b : ℕ) : List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := range_add
  have h6 : oddProdVecAt 6 = v6 := by decide
  have h12 : oddProdVecAt 12 = v12 := by
    rw [oddProdVecAt, show (12 : ℕ) = 6 + 6 from rfl, hs, foldl_append, ← oddProdVecAt, h6];
      decide
  have h18 : oddProdVecAt 18 = v18 := by
    rw [oddProdVecAt, show (18 : ℕ) = 12 + 6 from rfl, hs, foldl_append, ← oddProdVecAt, h12];
      decide
  have h25 : oddProdVecAt 25 = v25 := by
    rw [oddProdVecAt, show (25 : ℕ) = 18 + 7 from rfl, hs, foldl_append, ← oddProdVecAt, h18];
      decide
  rw [oddProdVecAt, show (33 : ℕ) = 25 + 8 from rfl, hs, foldl_append, ← oddProdVecAt, h25];
    decide
private def altGeomSumList (b r : ℕ) : ℤ :=
  ((List.range r).map fun m ↦ if r % (2 * m + b) = 0 ∧ 1 ≤ r / (2 * m + b) then
    if (r / (2 * m + b) - 1) % 2 = 0 then (1 : ℤ) else -1 else 0).sum
private lemma coeff_tsum_altGeom_eq_list (b : ℕ) (hb : 1 ≤ b) (r : ℕ) :
    coeff r (∑' m : ℕ, (X : PS) ^ (2 * m + b) * invOfUnit (1 + X ^ (2 * m + b)) 1) =
      altGeomSumList b r := by
  have hsum := (summable_X_pow_mul_invOfUnit 2 b (by omega)).congr fun m ↦
    altGeomPS_mul (c := 2 * m + b) (by omega)
  rw [tsum_congr (fun m ↦ altGeomPS_mul (c := 2 * m + b) (by omega)),
    hsum.map_tsum _ (continuous_coeff ℤ r), tsum_eq_sum (s := Fr r) fun m hm ↦ by
      rw [mem_range] at hm; rw [altGeomPS_def, coeff_mk, ite_eq_right_iff]; rintro ⟨_, hq⟩
      have hle := (Nat.le_mul_of_pos_right (2 * m + b) hq).trans (Nat.mul_div_le r (2 * m + b))
      omega,
    altGeomSumList, list_sum_map_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [altGeomPS_def, coeff_mk]; by_cases hcond : (2 * m + b) ∣ r ∧ 1 ≤ r / (2 * m + b)
  · have hcond' : r % (2 * m + b) = 0 ∧ 1 ≤ r / (2 * m + b) := ⟨Nat.mod_eq_zero_of_dvd hcond.1,
      hcond.2⟩
    rw [iteL hcond, iteL hcond']; set e := r / (2 * m + b) - 1
    rcases Nat.even_or_odd e with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [iteL (by omega : e % 2 = 0), show e = 2 * t by omega, pow_mul]; norm_num
    · rw [iteR (by omega), ht, pow_add, pow_mul]; norm_num
  · have hcond' : ¬ (r % (2 * m + b) = 0 ∧ 1 ≤ r / (2 * m + b)) :=
      fun ⟨h1, h2⟩ ↦ hcond ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
    rw [iteR hcond, iteR hcond']
private def twoAltSubLit : List ℤ :=
  [0,-1,3,-2,1,-2,6,-2,-1,-3,6,-2,2,-2,6,-4,-3,-2,9,-2,2,-4,6,-2,-2,-3,6,-4,2,-2,12,-2,-5,
   -4,6,-4,3,-2,6,-4,-2,-2,12,-2,2,-6,6,-2,-6,-3,9,-4,2,-2,12,-4,-2,-4,6,-2,4,-2,6,-6,-7,-4]
private def twoF3SubF2Lit : List ℤ :=
  [0,-1,2,1,-2,1,4,5,-4,0,8,6,0,3,14,10,-2,3,24,16,6,14,32,29,8,18,48,42,24,39,72,70,34,59,
   104,95,68,95,146,145,104,137,212,205,168,216,294,294,240,293,412,407,366,433,564,574,512,
   606,770,780,736,845,1040,1069,1006,1148]
private lemma coeff_twoF3SubF2_eq_lit {n : ℕ} (hn : n < 66) :
    coeff n (2 * phiF3PS - phiF2PS) = twoF3SubF2Lit.getD n 0 := by
  have hsub : ∀ r < 66, 2 * altGeomSumList 2 r - altGeomSumList 1 r = twoAltSubLit.getD r 0 := by
    decide
  have hmul : ∀ d < 66, ((List.range (d + 1)).map fun j ↦
      oddProdLit33.getD j 0 * twoAltSubLit.getD (d - j) 0).sum = twoF3SubF2Lit.getD d 0 := by
    decide
  rw [← hmul n hn, list_sum_map_range, map_sub, show (2 : PS) * phiF3PS = phiF3PS + phiF3PS from
      two_mul phiF3PS, map_add, phiF3PS_def, phiF2PS_def, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i oDP * coeff j _) n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i oDP * coeff j _) n,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj66 : j < 66 := by rw [mem_range] at hj; omega
  rw [coeff_oddProd_eq_vec hj66, oddProdVecAt_33_eq_lit, coeff_tsum_altGeom_eq_list 2 (by omega),
    coeff_tsum_altGeom_eq_list 1 (by omega), ← hsub (n - j) (by omega)]; ring
private lemma small_twoF3SubF2_checks :
    (∀ n < 56, n ∉ ([0, 1, 2, 3, 4, 5, 8, 9, 12, 13, 16, 17] : List ℕ) →
      4 ≤ twoF3SubF2Lit.getD n 0) ∧
    (∀ n < 56, n ∉ ([1, 4, 8, 16] : List ℕ) → 0 ≤ twoF3SubF2Lit.getD n 0) ∧
    (∀ k ∈ ([1, 4, 8, 16] : List ℕ), -4 ≤ twoF3SubF2Lit.getD k 0) ∧
    (∀ n < 66, n ∉ ([2, 5, 9, 13, 17] : List ℕ) →
      0 ≤ (((List.range 9).filter fun m ↦ 1 ≤ m ∧ m ^ 2 ≤ n).map
        fun m ↦ twoF3SubF2Lit.getD (n - m ^ 2) 0).sum) := by decide

/-! ### Combinatorial Map $\psi : A(n) \to U(n)$ and Fiber Bounds -/
/-! ### Exceptional Set $\mathcal{E}(n)$, Repair Map $S$, Extra Witnesses, and Main Positivity -/

private lemma sum_pair_ms (a b : ℕ) : ({a, b} : Multiset ℕ).sum = a + b := by
  simp [insert_eq_cons]
private lemma sum_triple_ms (a b c : ℕ) : ({a, b, c} : Multiset ℕ).sum = a + b + c := by
  simp [insert_eq_cons]; omega
private lemma mem_pair_ms {a b z : ℕ} : z ∈ ({a, b} : Multiset ℕ) ↔ z = a ∨ z = b := by
  simp [insert_eq_cons]
private lemma mem_triple_ms {a b c z : ℕ} :
    z ∈ ({a, b, c} : Multiset ℕ) ↔ z = a ∨ z = b ∨ z = c := by simp [insert_eq_cons]
private lemma dupShape_unpack {ξ : Multiset ℕ} {a b : ℕ} (hnd : ¬ ξ.Nodup) (hdup : DupShape a b ξ)
    (hne : ξ ≠ 0) :
    a ∈ ξ ∧ a ∈ ξ.erase a ∧ ξ = a ::ₘ a ::ₘ (ξ.erase a).erase a ∧
      ((ξ.erase a).erase a).Nodup ∧ ∀ z ∈ (ξ.erase a).erase a, z ≤ b := by
  rw [dupShape_def] at hdup; obtain ⟨_, hm0, hm1, hnd_er, hle_r⟩ := hdup
  have ha_mem : a ∈ ξ := hm0 ▸ pa0_mem hne
  have her_ne : ξ.erase a ≠ 0 := fun h0 ↦ hnd (by rw [← cons_erase ha_mem, h0]; simp)
  have h1 := pa_er0 hne 0; rw [hm0, hm1] at h1
  have ha_er : a ∈ ξ.erase a := by have hm := pa0_mem her_ne; rwa [h1] at hm
  exact ⟨ha_mem, ha_er, by conv_lhs => rw [← cons_erase ha_mem, ← cons_erase ha_er],
    (Multiset.nodup_cons.mp (cons_erase ha_er ▸ hnd_er)).2, hle_r⟩
private lemma mkMuAdd_props {M c d n : ℕ} {rest ξ' : Multiset ℕ} (hξ' : ξ' = phiMuParts M + rest)
    (hM_ev : Even M) (hM4 : 4 ≤ M) (hc_ev : Even c) (hc2 : 2 ≤ c) (hd_odd : Odd d)
    (hdiff : muT M - muB M ≤ c) (hr_nd : rest.Nodup) (hr_odd : ∀ z ∈ rest, Odd z)
    (hr_pos : ∀ z ∈ rest, 0 < z) (hr_lt : ∀ z ∈ rest, z < muB M)
    (hsum : M + rest.sum + c * d = n) (hnmu : M ≠ c ∨ rest ≠ 0) :
    ∃ hs : ∀ z ∈ ξ', 0 < z, mkU ξ' hs c d ∈ phiBSet n ∧ PA ξ' 0 = muT M ∧
      PA ξ' 1 = muB M ∧ (ξ'.erase (muT M)).erase (muB M) = rest := by
  have hM := mu_props hM_ev hM4
  have hξ_cons : muT M ::ₘ muB M ::ₘ rest = ξ' := by rw [hξ', muP_cons, cons_add, singleton_add]
  subst hξ_cons
  have hsum' : muT M + muB M + rest.sum + c * d = n := by have := hM.2.2.2.2.1; omega
  obtain ⟨hs, hyB, h0, h1⟩ := mkDescTwo_props (a := muT M) (b := muB M) (c := c) (d := d)
    (rest := rest) hc_ev hc2 hd_odd hM.1 hM.2.1 hM.2.2.2.1 hdiff hr_nd hr_odd hr_pos hr_lt hsum'
    (hnmu.imp (fun h ↦ by omega) id)
  exact ⟨hs, hyB, h0, h1, by rw [erase_cons_head, erase_cons_head]⟩
private def inEB (y : Ut) : Bool :=
  let ξ := y.2.1.parts; let c := y.2.2.1; let d := y.2.2.2
  (4 ≤ c && decide (ξ = phiMuParts c) && d == 1) ||
    (4 ≤ c && decide (ξ = {c - 1, 1, 1}) && d ≤ 3) ||
    (4 ≤ c && c ≤ 10 && decide (1 ∈ ξ) && !decide ξ.Nodup &&
      decide (ξ ≠ {c - 1, 1, 1}) && decide (c - 3 ∈ ξ)) || (c == 2)
private lemma inEB_eq_false_iff {y : Ut} : inEB y = false ↔
    (4 ≤ y.2.2.1 ∧ y.2.1.parts = phiMuParts y.2.2.1 → y.2.2.2 ≠ 1) ∧
    (4 ≤ y.2.2.1 ∧ y.2.1.parts = {y.2.2.1 - 1, 1, 1} → ¬ y.2.2.2 ≤ 3) ∧
    (4 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 10 ∧ 1 ∈ y.2.1.parts ∧ ¬ y.2.1.parts.Nodup ∧
      y.2.1.parts ≠ {y.2.2.1 - 1, 1, 1} → y.2.2.1 - 3 ∉ y.2.1.parts) ∧ y.2.2.1 ≠ 2 := by
  simp only [inEB, Bool.or_eq_false_iff, Bool.and_eq_false_imp, Bool.and_eq_true,
    decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, and_assoc]
private lemma nodup_sub_odd7 {r : Multiset ℕ} (hnd : r.Nodup)
    (ho : ∀ z ∈ r, z = 1 ∨ z = 3 ∨ z = 5 ∨ z = 7) :
    r = (7 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0 : Multiset ℕ).filter (· ∈ r) ∧
      r.sum = (if 7 ∈ r then 7 else 0) + (if 5 ∈ r then 5 else 0) +
        (if 3 ∈ r then 3 else 0) + (if 1 ∈ r then 1 else 0) := by
  have hnd7 : (7 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0 : Multiset ℕ).Nodup := by decide
  have hfilt : r = (7 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0 : Multiset ℕ).filter (· ∈ r) := by
    ext x
    have hc1 : r.count x = if x ∈ r then 1 else 0 := by
      split_ifs with hx
      · exact le_antisymm (nodup_iff_count_le_one.mp hnd x) (count_pos.mpr hx)
      · exact count_eq_zero.mpr hx
    rw [hc1, count_filter]; by_cases hx : x ∈ r
    · have hmem : x ∈ (7 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0 : Multiset ℕ) := by
        rcases ho x hx with rfl | rfl | rfl | rfl <;> decide
      have hc7 : (7 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0 : Multiset ℕ).count x = 1 :=
        le_antisymm (nodup_iff_count_le_one.mp hnd7 x) (count_pos.mpr hmem)
      rw [iteL hx, iteL hx]; exact hc7.symm
    · simp [hx]
  have hf1 (a : ℕ) (s : Multiset ℕ) : (Multiset.filter (· ∈ r) (a ::ₘ s)).sum =
      (if a ∈ r then a else 0) + (Multiset.filter (· ∈ r) s).sum :=
        by by_cases h : a ∈ r <;> simp [h]
  refine ⟨hfilt, ?_⟩; conv_lhs => rw [hfilt, hf1, hf1, hf1, hf1, filter_zero, sum_zero]
  ring
private lemma sum_le_four_subsets {α : Type*} [DecidableEq α] {E A B C D : Finset α}
    (hcov : E ⊆ A ∪ B ∪ C ∪ D) (f : α → ℕ) :
    ∑ y ∈ E, f y ≤ (∑ y ∈ A, f y) + (∑ y ∈ B, f y) + (∑ y ∈ C, f y) + ∑ y ∈ D, f y := by
  have h1 : ∑ y ∈ E, f y ≤ ∑ y ∈ E, ((if y ∈ A then f y else 0) +
      (if y ∈ B then f y else 0) + (if y ∈ C then f y else 0) + if y ∈ D then f y else 0) := by
    refine sum_le_sum fun y hy ↦ ?_
    have hm := hcov hy; simp only [mem_union] at hm
    rcases hm with ((h | h) | h) | h <;> simp [h] <;> omega
  refine h1.trans ?_; simp only [sum_add_distrib, sum_ite_mem]
  exact add_le_add (add_le_add (add_le_add (sum_le_sum_of_subset inter_subset_right)
    (sum_le_sum_of_subset inter_subset_right)) (sum_le_sum_of_subset inter_subset_right))
    (sum_le_sum_of_subset inter_subset_right)
private lemma bC_elem_info {n : ℕ} (hn2 : 2 ≤ n) {y : Ut} (hyU : y ∈ phiUSet n)
    (hyB : y ∈ phiBadSet hn2) (hc4 : 4 ≤ y.2.2.1) (hc10 : y.2.2.1 ≤ 10)
    (h1 : 1 ∈ y.2.1.parts) (hnd : ¬ y.2.1.parts.Nodup) (hne3 : y.2.1.parts ≠ {y.2.2.1 - 1, 1, 1})
    (hcm3 : y.2.2.1 - 3 ∈ y.2.1.parts) :
    (fib hn2 y).card = 1 ∧
      ∃ u3 u5 u7 : ℕ, u3 ≤ 1 ∧ u5 ≤ 1 ∧ u7 ≤ 1 ∧
        y.2.1.parts = (y.2.2.1 - 1) ::ₘ (y.2.2.1 - 1) ::ₘ
          ((7 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0 : Multiset ℕ).filter fun z ↦
            z = 1 ∨ (z = 3 ∧ u3 = 1) ∨ (z = 5 ∧ u5 = 1) ∨ (z = 7 ∧ u7 = 1)) ∧
        ((y.2.2.1 = 4 ∧ u3 = 0 ∧ u5 = 0 ∧ u7 = 0 ∧ n % 4 = 3) ∨
         (y.2.2.1 = 6 ∧ u3 = 1 ∧ u5 = 0 ∧ u7 = 0 ∧ n % 4 = 0) ∨
         (y.2.2.1 = 8 ∧ u5 = 1 ∧ u7 = 0 ∧ ((u3 = 0 ∧ n % 4 = 0) ∨ (u3 = 1 ∧ n % 4 = 3))) ∨
         (y.2.2.1 = 10 ∧ u7 = 1 ∧
           ((u3 = 0 ∧ u5 = 0 ∧ n % 4 = 0 ∧ n % 10 = 6) ∨
            (u3 = 1 ∧ u5 = 0 ∧ n % 4 = 3 ∧ n % 10 = 9) ∨
            (u3 = 0 ∧ u5 = 1 ∧ n % 4 = 1 ∧ n % 10 = 1) ∨
            (u3 = 1 ∧ u5 = 1 ∧ n % 4 = 0 ∧ n % 10 = 4)))) := by
  obtain ⟨hc_ev, _, hd_odd, hsum, ho_y, _⟩ := mem_phiUSet.mp hyU
  rcases bad_classification hn2 hyB with ⟨_, _, hnd', _⟩ | ⟨_, h3', _, _⟩ |
      ⟨_, _, _, _, hdup, hfib⟩ | ⟨_, hno1, _⟩
  · exact absurd hnd' hnd
  · exact absurd h3' hne3
  · refine ⟨hfib, ?_⟩
    set c := y.2.2.1; set ξ := y.2.1.parts; set d := y.2.2.2
    have hξ0 : ξ ≠ 0 := fun h0 ↦ by simp [h0] at h1
    obtain ⟨_, _, hξ_eq, hr_nd, hle_r⟩ := dupShape_unpack hnd hdup hξ0
    set r := (ξ.erase (c - 1)).erase (c - 1)
    have h1_r : 1 ∈ r := (mem_erase_of_ne (by omega)).mpr ((mem_erase_of_ne (by omega)).mpr h1)
    have hcm3_r : c - 3 ∈ r := by
      by_cases heq : c - 3 = 1
      · exact heq ▸ h1_r
      · exact (mem_erase_of_ne (by omega)).mpr ((mem_erase_of_ne (by omega)).mpr hcm3)
    have hr_odd : ∀ z ∈ r, z = 1 ∨ z = 3 ∨ z = 5 ∨ z = 7 := fun z hz ↦ by
      obtain ⟨mz, hmz⟩ := ho_y z (mem_of_mem_erase (mem_of_mem_erase hz))
      have := hle_r z hz; omega
    obtain ⟨hr_filt, hr_sum⟩ := nodup_sub_odd7 hr_nd hr_odd
    have hsum_r : r.sum + 2 * (c - 1) + c * d = n := by
      have := congrArg Multiset.sum hξ_eq; rw [Multiset.sum_cons, Multiset.sum_cons,
          y.2.1.parts_sum] at this; omega
    let u3 := if 3 ∈ r then 1 else 0; let u5 := if 5 ∈ r then 1 else 0; let u7 :=
      if 7 ∈ r then 1 else 0
    have hr_u : r = (7 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0 : Multiset ℕ).filter fun z ↦
        z = 1 ∨ (z = 3 ∧ u3 = 1) ∨ (z = 5 ∧ u5 = 1) ∨ (z = 7 ∧ u7 = 1) := by
      rw [hr_filt]; refine Multiset.filter_congr fun z hz ↦ ?_
      have h7531 : z = 7 ∨ z = 5 ∨ z = 3 ∨ z = 1 := by
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz; exact hz
      rcases h7531 with rfl | rfl | rfl | rfl <;> simp [u3, u5, u7, h1_r]
    have hr_sum_u : r.sum = 1 + 3 * u3 + 5 * u5 + 7 * u7 := by
      rw [hr_sum, iteL h1_r]; dsimp [u3, u5, u7]; split_ifs <;> omega
    have hu3 : u3 ≤ 1 := by dsimp [u3]; split_ifs <;> omega
    have hu5 : u5 ≤ 1 := by dsimp [u5]; split_ifs <;> omega
    have hu7 : u7 ≤ 1 := by dsimp [u7]; split_ifs <;> omega
    have h3_imp : 3 ∈ r → 6 ≤ c := fun hm ↦ by have := hle_r 3 hm; omega
    have h5_imp : 5 ∈ r → 8 ≤ c := fun hm ↦ by have := hle_r 5 hm; omega
    have h7_imp : 7 ∈ r → 10 ≤ c := fun hm ↦ by have := hle_r 7 hm; omega
    refine ⟨u3, u5, u7, hu3, hu5, hu7, hr_u ▸ hξ_eq, ?_⟩
    obtain ⟨tc, htc⟩ := hc_ev; obtain ⟨td, htd⟩ := hd_odd
    have h70 : c < 10 → u7 = 0 := fun hlt ↦ iteR fun hm ↦ by have := h7_imp hm; omega
    have h50 : c < 8 → u5 = 0 := fun hlt ↦ iteR fun hm ↦ by have := h5_imp hm; omega
    have h30 : c < 6 → u3 = 0 := fun hlt ↦ iteR fun hm ↦ by have := h3_imp hm; omega
    have hcc : c = 4 ∨ c = 6 ∨ c = 8 ∨ c = 10 := by omega
    rcases hcc with hc | hc | hc | hc <;> rw [hc, hr_sum_u, htd] at hsum_r
    · have ha := h30 (by omega); have hb := h50 (by omega); have hc' := h70 (by omega)
      rw [ha, hb, hc'] at hsum_r; left; exact ⟨hc, ha, hb, hc', by omega⟩
    · have h3r : 3 ∈ r := by rw [hc] at hcm3_r; exact hcm3_r
      have ha : u3 = 1 := iteL h3r; have hb := h50 (by omega); have hc' := h70 (by omega)
      rw [ha, hb, hc'] at hsum_r; right; left; exact ⟨hc, ha, hb, hc', by omega⟩
    · have h5r : 5 ∈ r := by rw [hc] at hcm3_r; exact hcm3_r
      have hb : u5 = 1 := iteL h5r; have hc' := h70 (by omega)
      rw [hb, hc'] at hsum_r; right; right; left; refine ⟨hc, hb, hc', ?_⟩
      rcases (by omega : u3 = 0 ∨ u3 = 1) with h0 | h1u <;> [left; right] <;>
        exact ⟨‹_›, by rw [‹u3 = _›] at hsum_r; omega⟩
    · have h7r : 7 ∈ r := by rw [hc] at hcm3_r; exact hcm3_r
      have hu7' : u7 = 1 := iteL h7r; right; right; right; refine ⟨hc, hu7', ?_⟩
      rcases (by omega : u3 = 0 ∨ u3 = 1) with h3z | h3o <;>
        rcases (by omega : u5 = 0 ∨ u5 = 1) with h5z | h5o
      · left; exact ⟨h3z, h5z, by rw [h3z, h5z, hu7'] at hsum_r; omega,
          by rw [h3z, h5z, hu7'] at hsum_r; omega⟩
      · right; right; left; exact ⟨h3z, h5o, by rw [h3z, h5o, hu7'] at hsum_r; omega,
          by rw [h3z, h5o, hu7'] at hsum_r; omega⟩
      · right; left; exact ⟨h3o, h5z, by rw [h3o, h5z, hu7'] at hsum_r; omega,
          by rw [h3o, h5z, hu7'] at hsum_r; omega⟩
      · right; right; right; exact ⟨h3o, h5o, by rw [h3o, h5o, hu7'] at hsum_r; omega,
          by rw [h3o, h5o, hu7'] at hsum_r; omega⟩
  · exact absurd h1 hno1
private lemma badE_weight_le {n : ℕ} (hn : 10 ≤ n) :
    ∑ y ∈ (phiBadSet (by omega : 2 ≤ n)).filter (fun y ↦ inEB y = true),
      (fib (by omega : 2 ≤ n) y).card ≤
      if n % 4 = 0 then 6 else if n % 4 = 1 then 3 else if n % 4 = 2 then 0 else 3 := by
  have hn2 : 2 ≤ n := by omega
  set B := phiBadSet hn2; set E := B.filter (fun y ↦ inEB y = true)
  let bA := E.filter fun y ↦ 4 ≤ y.2.2.1 ∧ y.2.1.parts = phiMuParts y.2.2.1 ∧ y.2.2.2 = 1
  let bB := E.filter fun y ↦ 4 ≤ y.2.2.1 ∧ y.2.1.parts = {y.2.2.1 - 1, 1, 1} ∧ y.2.2.2 ≤ 3
  let bC := E.filter fun y ↦ 4 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 10 ∧ 1 ∈ y.2.1.parts ∧
    ¬ y.2.1.parts.Nodup ∧ y.2.1.parts ≠ {y.2.2.1 - 1, 1, 1} ∧ y.2.2.1 - 3 ∈ y.2.1.parts
  let bD := E.filter fun y ↦ y.2.2.1 = 2
  have hcov : E ⊆ bA ∪ bB ∪ bC ∪ bD := fun y hy ↦ by
    have hin := (mem_filter.mp hy).2
    simp only [inEB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hin
    rcases hin with (((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩) | h4)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy, h1, h2,
        h3⟩)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy, h1, h2,
        h3⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy, h1, h2, h3, h4, h5, h6⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hy, h4⟩)
  have hle_sum := sum_le_four_subsets hcov (fun y ↦ (fib hn2 y).card)
  have hU_of_E : ∀ y ∈ E, y ∈ phiUSet n ∧ y ∈ B := fun y hy ↦ by
    have hyB : y ∈ phiBadSet hn2 := (mem_filter.mp hy).1
    rw [phiBadSet_def] at hyB
    exact ⟨(mem_sdiff.mp (mem_filter.mp hyB).1).1, (mem_filter.mp hy).1⟩
  have hwA : ∑ y ∈ bA, (fib hn2 y).card ≤ if n % 4 = 0 then 2 else 0 := by
    have hcard : bA.card ≤ if n % 4 = 0 then 1 else 0 := by
      split_ifs with h4
      · refine card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
        obtain ⟨hy₁E, hc₁, hmu₁, hd₁⟩ := mem_filter.mp hy₁
        obtain ⟨hy₂E, hc₂, hmu₂, hd₂⟩ := mem_filter.mp hy₂
        obtain ⟨hc₁_ev, _, _, hsum₁, _, _⟩ := mem_phiUSet.mp (hU_of_E y₁ hy₁E).1
        obtain ⟨hc₂_ev, _, _, hsum₂, _, _⟩ := mem_phiUSet.mp (hU_of_E y₂ hy₂E).1
        have hs₁ := y₁.2.1.parts_sum
        rw [hmu₁, muP_cons, Multiset.sum_cons, sum_singleton,
          (mu_props hc₁_ev hc₁).2.2.2.2.1] at hs₁
        have hs₂ := y₂.2.1.parts_sum
        rw [hmu₂, muP_cons, Multiset.sum_cons, sum_singleton,
          (mu_props hc₂_ev hc₂).2.2.2.2.1] at hs₂
        rw [hd₁, mul_one] at hsum₁; rw [hd₂, mul_one] at hsum₂
        exact uTriple_ext (by rw [hmu₁, hmu₂, show y₁.2.2.1 =
          y₂.2.2.1 by omega]) (by omega) (by omega)
      · rw [Nat.le_zero, Finset.card_eq_zero, eq_empty_iff_forall_notMem]; intro y hy
        obtain ⟨hyE, hc4, hmu, hd1⟩ := mem_filter.mp hy
        obtain ⟨⟨mc, hmc⟩, _, _, hsum, _, _⟩ := mem_phiUSet.mp (hU_of_E y hyE).1
        have hsm := y.2.1.parts_sum
        rw [hmu, muP_cons, Multiset.sum_cons, sum_singleton, (mu_props ⟨mc,
          hmc⟩ hc4).2.2.2.2.1] at hsm
        rw [hd1, mul_one] at hsum; omega
    have hle2 : ∀ y ∈ bA, (fib hn2 y).card ≤ 2 := fun y hy ↦ by
      obtain ⟨hyE, _⟩ := mem_filter.mp hy
      have hfib_eq : fib hn2 y =
          (phiASet n).attach.filter (fun x ↦ phiPsi hn2 x = ⟨y, (hU_of_E y hyE).1⟩) := by
        ext x; simp [fib_def, Subtype.ext_iff]
      rw [hfib_eq]; exact card_filter_phiPsi_eq_le_two hn2 ⟨y, (hU_of_E y hyE).1⟩
    calc ∑ y ∈ bA, (fib hn2 y).card ≤ ∑ _y ∈ bA, 2 := sum_le_sum hle2
      _ = bA.card * 2 := by simp
      _ ≤ (if n % 4 = 0 then 1 else 0) * 2 := Nat.mul_le_mul_right 2 hcard
      _ = if n % 4 = 0 then 2 else 0 := by split_ifs <;> rfl
  have hwB : ∑ y ∈ bB, (fib hn2 y).card ≤ if n % 4 = 1 then 2 else 0 := by
    have h1 : ∀ y ∈ bB, (fib hn2 y).card = 1 := fun y hy ↦ by
      have hyB := (hU_of_E y (mem_filter.mp hy).1).2; have h3 := (mem_filter.mp hy).2.2.1
      rcases bad_classification hn2 hyB with ⟨_, hmu, _⟩ | ⟨_, _, _, hf⟩ | ⟨_, _, _, hne3,
        _⟩ | ⟨_, hno1, _⟩
      · exfalso; rw [hmu, muP_cons] at h3; have := congrArg Multiset.card h3; simp at this
      · exact hf
      · exact absurd h3 hne3
      · exfalso; exact hno1 (by rw [h3]; exact mem_triple_ms.mpr (Or.inr (Or.inl rfl)))
    rw [sum_congr rfl h1]; simp only [sum_const, smul_eq_mul, mul_one]; split_ifs with h41
    · refine (card_le_card_of_injOn (fun y ↦ y.2.2.2) (t := ({1, 3} : Finset ℕ))
        (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)).trans (by decide)
      · obtain ⟨hyE, _, _, hd3⟩ := mem_filter.mp hy
        obtain ⟨_, _, ⟨t, ht⟩, _⟩ := mem_phiUSet.mp (hU_of_E y hyE).1
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      · obtain ⟨hy₁E, _, h3₁, _⟩ := mem_filter.mp hy₁; obtain ⟨hy₂E, _, h3₂, _⟩ :=
          mem_filter.mp hy₂
        obtain ⟨_, _, _, hsum₁, _⟩ := mem_phiUSet.mp (hU_of_E y₁ hy₁E).1
        obtain ⟨_, _, _, hsum₂, _⟩ := mem_phiUSet.mp (hU_of_E y₂ hy₂E).1
        have hs₁ := y₁.2.1.parts_sum; rw [h3₁, sum_triple_ms] at hs₁
        have hs₂ := y₂.2.1.parts_sum; rw [h3₂, sum_triple_ms] at hs₂; dsimp at heq
        have hc_eq : y₁.2.2.1 = y₂.2.2.1 := by
          have : y₁.2.2.1 * (y₁.2.2.2 + 1) = y₂.2.2.1 * (y₂.2.2.2 + 1) := by
            rw [Nat.mul_succ, Nat.mul_succ]; omega
          rw [heq] at this; exact Nat.mul_right_cancel (by omega) this
        exact uTriple_ext (by rw [h3₁, h3₂, hc_eq]) hc_eq heq
    · rw [Nat.le_zero, Finset.card_eq_zero, eq_empty_iff_forall_notMem]; intro y hy
      obtain ⟨hyE, _, h3, _⟩ := mem_filter.mp hy
      obtain ⟨⟨mc, hmc⟩, _, ⟨t, ht⟩, hsum, _, _⟩ := mem_phiUSet.mp (hU_of_E y hyE).1
      have hsm := y.2.1.parts_sum; rw [h3, sum_triple_ms] at hsm; rw [hmc] at hsum hsm;
          rw [ht] at hsum
      have hmul : (mc + mc) * (2 * t + 1) + (mc + mc - 1 + 1 + 1) = 4 * (mc * (t + 1)) + 1 := by
        have h1' : mc + mc - 1 + 1 + 1 = mc + mc + 1 := by omega
        rw [h1']; ring
      omega
  have hwC : ∑ y ∈ bC, (fib hn2 y).card ≤
      if n % 4 = 0 then 3 else if n % 4 = 1 then 1 else if n % 4 = 2 then 0 else 3 := by
    have hCp : ∀ y ∈ bC, (fib hn2 y).card = 1 ∧ ∃ u3 u5 u7 : ℕ, u3 ≤ 1 ∧ u5 ≤ 1 ∧ u7 ≤ 1 ∧
        y.2.1.parts = (y.2.2.1 - 1) ::ₘ (y.2.2.1 - 1) ::ₘ
          ((7 ::ₘ 5 ::ₘ 3 ::ₘ 1 ::ₘ 0 : Multiset ℕ).filter fun z ↦
            z = 1 ∨ (z = 3 ∧ u3 = 1) ∨ (z = 5 ∧ u5 = 1) ∨ (z = 7 ∧ u7 = 1)) ∧
        ((y.2.2.1 = 4 ∧ u3 = 0 ∧ u5 = 0 ∧ u7 = 0 ∧ n % 4 = 3) ∨
         (y.2.2.1 = 6 ∧ u3 = 1 ∧ u5 = 0 ∧ u7 = 0 ∧ n % 4 = 0) ∨
         (y.2.2.1 = 8 ∧ u5 = 1 ∧ u7 = 0 ∧ ((u3 = 0 ∧ n % 4 = 0) ∨ (u3 = 1 ∧ n % 4 = 3))) ∨
         (y.2.2.1 = 10 ∧ u7 = 1 ∧ ((u3 = 0 ∧ u5 = 0 ∧ n % 4 = 0 ∧ n % 10 = 6) ∨
            (u3 = 1 ∧ u5 = 0 ∧ n % 4 = 3 ∧ n % 10 = 9) ∨
            (u3 = 0 ∧ u5 = 1 ∧ n % 4 = 1 ∧ n % 10 = 1) ∨
            (u3 = 1 ∧ u5 = 1 ∧ n % 4 = 0 ∧ n % 10 = 4)))) := fun y hy ↦ by
      obtain ⟨hyE, hc4, hc10, h1, hnd, hne3, hcm3⟩ := mem_filter.mp hy
      obtain ⟨hyU, hyB⟩ := hU_of_E y hyE
      exact bC_elem_info hn2 hyU hyB hc4 hc10 h1 hnd hne3 hcm3
    rw [sum_congr rfl fun y hy ↦ (hCp y hy).1]; simp only [sum_const, smul_eq_mul, mul_one]
    have hinjC : Set.InjOn (fun y : Ut ↦ y.2.2.1) bC := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      obtain ⟨_, a1, b1, c1, _, _, _, hξ1, hi1⟩ := hCp y₁ (mem_coe.mp hy₁)
      obtain ⟨_, a2, b2, c2, _, _, _, hξ2, hi2⟩ := hCp y₂ (mem_coe.mp hy₂)
      obtain ⟨_, _, _, hsum₁, _⟩ :=
        mem_phiUSet.mp (hU_of_E y₁ (mem_filter.mp (mem_coe.mp hy₁)).1).1
      obtain ⟨_, _, _, hsum₂, _⟩ :=
        mem_phiUSet.mp (hU_of_E y₂ (mem_filter.mp (mem_coe.mp hy₂)).1).1
      dsimp at heq
      have hcpos : 0 < y₁.2.2.1 := by rcases hi1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hξ_eq : y₁.2.1.parts = y₂.2.1.parts := by
        have hu : a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
          rcases hi1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _, hs1⟩ | ⟨h, _, hs1⟩ <;>
            rcases hi2 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _, _, hs2⟩ | ⟨h', _, hs2⟩ <;> omega
        rw [hξ1, hξ2, heq, hu.1, hu.2.1, hu.2.2]
      have hd_eq : y₁.2.2.2 = y₂.2.2.2 := by
        have : y₁.1 = y₂.1 := by rw [← y₁.2.1.parts_sum, ← y₂.2.1.parts_sum, hξ_eq]
        exact Nat.mul_left_cancel hcpos (by rw [← heq] at hsum₂; omega)
      exact uTriple_ext hξ_eq heq hd_eq
    split_ifs with h0 h1 h2
    · refine (card_le_card_of_injOn (fun y ↦ y.2.2.1) (t := ({6, 8, 10} : Finset ℕ))
        (fun y hy ↦ ?_) hinjC).trans (by decide)
      rcases (hCp y hy).2.choose_spec.choose_spec.choose_spec.2.2.2.2 with
        ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _, _, hs⟩ | ⟨hc, _⟩ <;>
        [omega; simp [hc]; (rcases hs with ⟨_, hm⟩ | ⟨_, hm⟩ <;> [simp [hc]; omega]); simp [hc]]
    · refine (card_le_card_of_injOn (fun y ↦ y.2.2.1) (t := ({10} : Finset ℕ))
        (fun y hy ↦ ?_) hinjC).trans (by decide)
      rcases (hCp y hy).2.choose_spec.choose_spec.choose_spec.2.2.2.2 with
        ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _, _, hs⟩ | ⟨hc, _⟩ <;>
        [omega; omega; (rcases hs with ⟨_, hm⟩ | ⟨_, hm⟩ <;> omega); simp [hc]]
    · rw [Nat.le_zero, Finset.card_eq_zero, eq_empty_iff_forall_notMem]; intro y hy
      rcases (hCp y hy).2.choose_spec.choose_spec.choose_spec.2.2.2.2 with
        ⟨_, _, _, _, hm⟩ | ⟨_, _, _, _, hm⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, hs⟩ <;> omega
    · refine (card_le_card_of_injOn (fun y ↦ y.2.2.1) (t := ({4, 8, 10} : Finset ℕ))
        (fun y hy ↦ ?_) hinjC).trans (by decide)
      rcases (hCp y hy).2.choose_spec.choose_spec.choose_spec.2.2.2.2 with
        ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _, _, hs⟩ | ⟨hc, _, hs⟩
      · simp [hc]
      · omega
      · rcases hs with ⟨_, hm⟩ | ⟨_, hm⟩ <;> [omega; simp [hc]]
      · rcases hs with ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩ <;>
          [omega; simp [hc]; omega; omega]
  have hwD : ∑ y ∈ bD, (fib hn2 y).card ≤ if n % 4 = 0 then 1 else 0 := by
    have hDp : ∀ y ∈ bD, (fib hn2 y).card = 1 ∧ y.2.1.parts = {3, 3} ∧ n % 4 = 0 := fun y hy ↦ by
      obtain ⟨hyE, hc2⟩ := mem_filter.mp hy; obtain ⟨hyU, hyB⟩ := hU_of_E y hyE
      obtain ⟨_, _, hd_odd, hsum, ho_y, _⟩ := mem_phiUSet.mp hyU
      rcases bad_classification hn2 hyB with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hno1, hnd, hdup, hfib⟩
      · omega
      · omega
      · omega
      · have hξ0 : y.2.1.parts ≠ 0 := fun h0 ↦ hnd (h0 ▸ nodup_zero)
        rw [hc2] at hdup; obtain ⟨_, _, hξ_eq, _, hle⟩ := dupShape_unpack hnd hdup hξ0
        have her2 : (y.2.1.parts.erase 3).erase 3 = 0 := eq_zero_iff_forall_notMem.mpr fun z hz ↦
            by
          have hzm := mem_of_mem_erase (mem_of_mem_erase hz)
          obtain ⟨mz, hmz⟩ := ho_y z hzm; have := hle z hz; have := y.2.1.parts_pos hzm
          exact hno1 ((by omega : z = 1) ▸ hzm)
        have h33 : y.2.1.parts = {3, 3} := by rw [hξ_eq, her2]; rfl
        have hsm := y.2.1.parts_sum; rw [h33, sum_pair_ms] at hsm
        obtain ⟨t, ht⟩ := hd_odd; refine ⟨hfib, h33, by rw [hc2, ht] at hsum; omega⟩
    rw [sum_congr rfl fun y hy ↦ (hDp y hy).1]; simp only [sum_const, smul_eq_mul, mul_one]
    split_ifs with h4
    · refine card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
      have hc₁ := (mem_filter.mp hy₁).2; have hc₂ := (mem_filter.mp hy₂).2
      have hξ₁ := (hDp y₁ hy₁).2.1; have hξ₂ := (hDp y₂ hy₂).2.1
      obtain ⟨_, _, _, hsum₁, _, _⟩ := mem_phiUSet.mp (hU_of_E y₁ (mem_filter.mp hy₁).1).1
      obtain ⟨_, _, _, hsum₂, _, _⟩ := mem_phiUSet.mp (hU_of_E y₂ (mem_filter.mp hy₂).1).1
      have hs₁ := y₁.2.1.parts_sum; rw [hξ₁, sum_pair_ms] at hs₁
      have hs₂ := y₂.2.1.parts_sum; rw [hξ₂, sum_pair_ms] at hs₂
      rw [hc₁] at hsum₁; rw [hc₂] at hsum₂; exact uTriple_ext (by rw [hξ₁,
        hξ₂]) (by omega) (by omega)
    · rw [Nat.le_zero, Finset.card_eq_zero, eq_empty_iff_forall_notMem]; intro y hy
      exact absurd (hDp y hy).2.2 h4
  split_ifs at hwA hwB hwC hwD ⊢ <;> omega

private def sMapRaw (ξ : Multiset ℕ) (c d : ℕ) : Multiset ℕ × ℕ × ℕ :=
  if 4 ≤ c ∧ ξ = phiMuParts c then (phiMuParts (3 * c), c, d - 2)
  else if 4 ≤ c ∧ ξ = {c - 1, 1, 1} then (1 ::ₘ phiMuParts (5 * c), c, d - 4)
  else if 1 ∈ ξ ∧ c - 3 ∉ ξ then (phiMuParts (2 * c - 2) + (ξ.erase (c - 1)).erase (c - 1), c, d)
  else if 1 ∈ ξ then
    (phiMuParts (3 * c - 4) + (((ξ.erase (c - 1)).erase (c - 1)).erase (c - 3)).erase 1, c, d)
  else if c - 1 ∉ ξ then (phiMuParts (2 * c + 2) + (ξ.erase (c + 1)).erase (c + 1), c, d)
  else (1 ::ₘ phiMuParts (3 * c) + ((ξ.erase (c + 1)).erase (c + 1)).erase (c - 1), c, d)
private def decodeSMap (ξ : Multiset ℕ) (c d : ℕ) : Multiset ℕ × ℕ × ℕ :=
  let top2 := PA ξ 0 + PA ξ 1; let rem := (ξ.erase (PA ξ 0)).erase (PA ξ 1)
  if 1 ∉ ξ then
    if top2 = 3 * c then (phiMuParts c, c, d + 2)
    else if top2 = 3 * c - 4 ∧ 12 ≤ c then ((c - 1) ::ₘ (c - 1) ::ₘ (c - 3) ::ₘ 1 ::ₘ rem, c, d)
    else ((c + 1) ::ₘ (c + 1) ::ₘ rem, c, d)
  else
    if top2 = 5 * c then ({c - 1, 1, 1}, c, d + 4)
    else if top2 = 2 * c - 2 then ((c - 1) ::ₘ (c - 1) ::ₘ rem, c, d)
    else ((c + 1) ::ₘ (c + 1) ::ₘ (c - 1) ::ₘ rem.erase 1, c, d)
private lemma muP_no1_three_mul {c : ℕ} (hc_ev : Even c) (hc4 : 4 ≤ c) :
    1 ∉ phiMuParts (3 * c) := by
  have hbot : 5 ≤ muB (3 * c) := by obtain ⟨mc, hmc⟩ := hc_ev; rw [muB_def]; split_ifs <;> omega
  have hlt := (mu_props ⟨3 * (c / 2), by obtain ⟨mc, hmc⟩ := hc_ev; omega⟩ (by omega : 4 ≤ 3 *
      c)).2.2.2.1
  rw [muP_cons, Multiset.mem_cons, Multiset.mem_singleton]; omega
private lemma mkMuAdd_fiber_le1 {n M c d : ℕ} (hn : 2 ≤ n) {rest ξ' : Multiset ℕ}
    (hξ' : ξ' = phiMuParts M + rest) (hM_ev : Even M) (hM4 : 4 ≤ M) (hc_ev : Even c)
    (hc2 : 2 ≤ c) (hd_odd : Odd d) (hdiff : muT M - muB M ≤ c) (hr_nd : rest.Nodup)
    (hr_odd : ∀ z ∈ rest, Odd z) (hr_pos : ∀ z ∈ rest, 0 < z) (hr_lt : ∀ z ∈ rest, z < muB M)
    (hsum : M + rest.sum + c * d = n) (hnmu : M ≠ c ∨ rest ≠ 0) (h0_pos : 0 < muT M)
    (h0_gt : c - 3 < muT M) (hno1 : 1 ∈ ξ' → c - 1 ∉ ξ')
    (hno2 : 1 ∉ ξ' → c + 1 ∉ ξ' ∨ c < PA (1 ::ₘ ξ'.erase (c + 1)) 0 - PA (1 ::ₘ ξ'.erase (c +
      1)) 1) :
    ∃ hs : ∀ z ∈ ξ', 0 < z, mkU ξ' hs c d ∈ phiBSet n ∧ (fib hn (mkU ξ' hs c d)).card ≤ 1 ∧
      PA ξ' 0 = muT M ∧ PA ξ' 1 = muB M ∧ (ξ'.erase (muT M)).erase (muB M) = rest := by
  obtain ⟨hs, hy'B, h0, h1m, her⟩ := mkMuAdd_props hξ' hM_ev hM4 hc_ev hc2 hd_odd hdiff hr_nd
    hr_odd hr_pos hr_lt hsum hnmu
  have hfib' : (fib hn (mkU ξ' hs c d)).card ≤ 1 := card_fiber_le_one_of_no_odd hn
    (by rw [mkU_parts, h0]; exact h0_pos) (by rw [mkU_parts, mkU_c, h0]; exact h0_gt)
    (fun h1 ↦ Or.inr (by rw [mkU_parts] at h1; rw [mkU_parts, mkU_c]; exact hno1 h1))
    (fun h1 ↦ by rw [mkU_parts] at h1; rw [mkU_parts, mkU_c]; exact hno2 h1)
  exact ⟨hs, hy'B, hfib', h0, h1m, her⟩
private lemma dup_rem_prep {ξ : Multiset ℕ} {a b c d n : ℕ} (hnd : ¬ ξ.Nodup)
    (hdup : DupShape a b ξ) (hξ0 : ξ ≠ 0) (ho : ∀ z ∈ ξ, Odd z) (hpos : ∀ z ∈ ξ, 0 < z)
    (hsum : ξ.sum + c * d = n) :
    let rem := (ξ.erase a).erase a
    ξ = a ::ₘ a ::ₘ rem ∧ rem.Nodup ∧ (∀ z ∈ rem, z ≤ b) ∧ (∀ z ∈ rem, z ∈ ξ) ∧
      (∀ z ∈ rem, Odd z) ∧ (∀ z ∈ rem, 0 < z) ∧ rem.sum + 2 * a + c * d = n := by
  obtain ⟨_, _, hξ_eq, hrem_nd, hle_r⟩ := dupShape_unpack hnd hdup hξ0
  refine ⟨hξ_eq, hrem_nd, hle_r, fun z hz ↦ mem_of_mem_erase (mem_of_mem_erase hz),
    fun z hz ↦ ho z (mem_of_mem_erase (mem_of_mem_erase hz)),
    fun z hz ↦ hpos z (mem_of_mem_erase (mem_of_mem_erase hz)), ?_⟩
  have := congrArg Multiset.sum hξ_eq; rw [Multiset.sum_cons, Multiset.sum_cons] at this; omega
private lemma sMap_spec {n : ℕ} (hn : 2 ≤ n) {y : Ut}
    (hy : y ∈ (phiBadSet hn).filter (fun y ↦ inEB y = false)) :
    let raw := sMapRaw y.2.1.parts y.2.2.1 y.2.2.2
    ∃ hs : ∀ z ∈ raw.1, 0 < z,
      let y' := mkU raw.1 hs raw.2.1 raw.2.2
      y' ∈ phiBSet n ∧ (fib hn y').card ≤ 1 ∧
      decodeSMap raw.1 raw.2.1 raw.2.2 = (y.2.1.parts, y.2.2.1, y.2.2.2) ∧
      4 ≤ raw.2.1 ∧ (fib hn y).card = 1 ∧
      (raw.1.card = 2 ∨ (raw.1.card = 3 ∧ 1 ∈ raw.1) ∨
        (1 ∈ raw.1 ∧ PA raw.1 0 + PA raw.1 1 ≤ 3 * raw.2.1) ∨
        (1 ∉ raw.1 ∧ (PA raw.1 0 + PA raw.1 1 ≤ 2 * raw.2.1 + 2 ∨ 12 ≤ raw.2.1))) := by
  obtain ⟨hyB, hnotE⟩ := mem_filter.mp hy
  obtain ⟨hyU, _⟩ := mem_sdiff.mp (mem_filter.mp (phiBadSet_def hn ▸ hyB)).1
  obtain ⟨hc_ev, hc2, hd_odd, hsum, ho_y, _⟩ := mem_phiUSet.mp hyU
  obtain ⟨hE1, hE2, hE3, hc_ne2⟩ := inEB_eq_false_iff.mp hnotE
  set ξ := y.2.1.parts; set c := y.2.2.1; set d := y.2.2.2
  have hc4 : 4 ≤ c := by obtain ⟨mc, hmc⟩ := hc_ev; omega
  have hpos_y : ∀ z ∈ ξ, 0 < z := fun z hz ↦ y.2.1.parts_pos hz
  have hnot_mu : ¬ ξ.Nodup → ξ ≠ phiMuParts c := fun hnd heq ↦ hnd (by
    have := (mem_distinctOddPartitions_iff.mp (phiMu_mem_distinctOddPartitions c hc_ev hc4)).1
    simpa [← heq] using this)
  rcases bad_classification hn hyB with ⟨_, hmu, hnd, hfib_imp⟩ | ⟨_, h3, hnd, hfib⟩ |
      ⟨_, h1, hnd, hne3, hdup, hfib⟩ | ⟨_, hno1, hnd, hdup, hfib⟩
  · have hd1 : d ≠ 1 := fun hd ↦ hE1 ⟨hc4, hmu⟩ hd
    have hd3 : 3 ≤ d := by obtain ⟨t, ht⟩ := hd_odd; omega
    have hM_ev : Even (3 * c) := ⟨3 * (c / 2), by obtain ⟨mc, hmc⟩ := hc_ev; omega⟩
    have hmu3 := mu_props hM_ev (by omega : 4 ≤ 3 * c)
    have hraw : sMapRaw ξ c d = (phiMuParts (3 * c), c, d - 2) := by rw [sMapRaw, iteL ⟨hc4, hmu⟩]
    have hsm := y.2.1.parts_sum; rw [hmu, muP_cons, Multiset.sum_cons, sum_singleton,
      (mu_props hc_ev hc4).2.2.2.2.1] at hsm
    have hsum' : 3 * c + (0 : Multiset ℕ).sum + c * (d - 2) = n := by
      have : c * (d - 2) + 2 * c = c * d := by zify [show 2 ≤ d by omega]; ring
      rw [sum_zero]; omega
    have hno1' := muP_no1_three_mul hc_ev hc4
    have hbot3_le : muB (3 * c) ≤ 3 * c / 2 - 1 := by
      obtain ⟨mc, hmc⟩ := hc_ev; rw [muB_def]; split_ifs <;> omega
    obtain ⟨hs, hy'B, hfib', h0, h1m, _⟩ := mkMuAdd_fiber_le1 hn (M := 3 * c) (c := c)
      (d := d - 2) (rest := 0) (ξ' := phiMuParts (3 * c)) (by simp) hM_ev (by omega) hc_ev hc2
      (by obtain ⟨t, ht⟩ := hd_odd; exact ⟨t - 1, by omega⟩) (by omega) nodup_zero (by simp)
      (by simp) (by simp) hsum' (Or.inl (by omega)) (by omega) (by omega) (fun hm ↦ absurd hm hno1')
      fun _ ↦ by
        by_cases hc8 : 8 ≤ c
        · left; obtain ⟨mc, hmc⟩ := hc_ev; rw [muP_cons, Multiset.mem_cons,
            Multiset.mem_singleton,
            muT_def, muB_def]; split_ifs <;> omega
        · right; rcases (by obtain ⟨mc, hmc⟩ := hc_ev; omega : c = 4 ∨ c = 6) with h4 | h6
          · rw [h4, show phiMuParts (3 * 4) = {7, 5} by rw [phiMuParts_def, iteL (by decide)],
              show (1 ::ₘ ({7, 5} : Multiset ℕ).erase 5) = 7 ::ₘ 1 ::ₘ 0 by decide]
            have hm := pa_two_cons (a := 7) (b := 1) (s := 0) (by omega) (by simp)
            rw [hm.1, hm.2.1]; omega
          · rw [h6, show phiMuParts (3 * 6) = {11, 7} by rw [phiMuParts_def, iteR (by decide)],
              show (1 ::ₘ ({11, 7} : Multiset ℕ).erase 7) = 11 ::ₘ 1 ::ₘ 0 by decide]
            have hm := pa_two_cons (a := 11) (b := 1) (s := 0) (by omega) (by simp)
            rw [hm.1, hm.2.1]; omega
    have hdec : decodeSMap (phiMuParts (3 * c)) c (d - 2) = (ξ, c, d) := by
      rw [decodeSMap, iteL hno1', h0, h1m, hmu3.2.2.2.2.1, iteL rfl, ← hmu, show d - 2 + 2 =
        d by omega]
    rw [hraw]; refine ⟨hs, hy'B, hfib', hdec, hc4, hfib_imp hd1, Or.inl ?_⟩
    rw [muP_cons, card_cons, Multiset.card_singleton]
  · have hd5 : 5 ≤ d := by obtain ⟨t, ht⟩ := hd_odd; have := hE2 ⟨hc4, h3⟩; omega
    have hM_ev : Even (5 * c) := ⟨5 * (c / 2), by obtain ⟨mc, hmc⟩ := hc_ev; omega⟩
    have hmu5 := mu_props hM_ev (by omega : 4 ≤ 5 * c)
    have hraw : sMapRaw ξ c d = (1 ::ₘ phiMuParts (5 * c), c, d - 4) := by
      rw [sMapRaw, iteR (fun h ↦ hnot_mu hnd h.2), iteL ⟨hc4, h3⟩]
    have hsm := y.2.1.parts_sum; rw [h3, sum_triple_ms] at hsm
    have hsum' : 5 * c + ({1} : Multiset ℕ).sum + c * (d - 4) = n := by
      have : c * (d - 4) + 4 * c = c * d := by zify [show 4 ≤ d by omega]; ring
      rw [sum_singleton]; omega
    have hbot5 : c + 2 ≤ muB (5 * c) := by
      obtain ⟨mc, hmc⟩ := hc_ev; rw [muB_def]; split_ifs <;> omega
    have h1' : 1 ∈ 1 ::ₘ phiMuParts (5 * c) := mem_cons_self 1 _
    obtain ⟨hs, hy'B, hfib', h0, h1m, _⟩ := mkMuAdd_fiber_le1 hn (M := 5 * c) (c := c) (d := d -
      4)
      (rest := {1}) (ξ' := 1 ::ₘ phiMuParts (5 * c)) (by rw [add_comm, singleton_add]) hM_ev
      (by omega) hc_ev hc2 (by obtain ⟨t, ht⟩ := hd_odd; exact ⟨t - 2, by omega⟩) (by omega)
      (Multiset.nodup_singleton 1) (fun z hz ↦ by
        rw [Multiset.mem_singleton.mp hz]; exact ⟨0, rfl⟩)
      (fun z hz ↦ by rw [Multiset.mem_singleton.mp hz]; omega)
      (fun z hz ↦ by rw [Multiset.mem_singleton.mp hz]; omega)
      hsum' (Or.inl (by omega)) (by omega)
      (by omega) (fun _ ↦ by
        rw [Multiset.mem_cons, muP_cons, Multiset.mem_cons, Multiset.mem_singleton]
        rintro (heq | heq | heq) <;> omega) (fun h ↦ absurd h1' h)
    have hdec : decodeSMap (1 ::ₘ phiMuParts (5 * c)) c (d - 4) = (ξ, c, d) := by
      rw [decodeSMap, iteR (not_not.mpr h1'), h0, h1m, hmu5.2.2.2.2.1, iteL rfl, ← h3,
        show d - 4 + 4 = d by omega]
    rw [hraw]; refine ⟨hs, hy'B, hfib', hdec, hc4, hfib, Or.inr (Or.inl ⟨?_, h1'⟩)⟩
    rw [card_cons, muP_cons, card_cons, Multiset.card_singleton]
  · have hξ0 : ξ ≠ 0 := fun h0 ↦ absurd ((show y.2.1.parts = 0 from h0) ▸ h1) (by decide)
    obtain ⟨hξ_eq, hrem_nd, hle_r, hrem_mem, hrem_odd, hrem_pos, hsum_rem⟩ :=
      dup_rem_prep hnd hdup hξ0 ho_y hpos_y (by simpa only [y.2.1.parts_sum] using hsum)
    set rem := (ξ.erase (c - 1)).erase (c - 1)
    have h1_rem : 1 ∈ rem :=
        (mem_erase_of_ne (by omega)).mpr ((mem_erase_of_ne (by omega)).mpr h1)
    by_cases hcm3 : c - 3 ∉ ξ
    · have hc6 : 6 ≤ c := by
        by_contra hlt
        exact hcm3 (by rw [show c = 4 by obtain ⟨mc, hmc⟩ := hc_ev; omega]; exact h1)
      have hraw : sMapRaw ξ c d = (phiMuParts (2 * c - 2) + rem, c, d) := by
        rw [sMapRaw, iteR (fun h ↦ hnot_mu hnd h.2), iteR (fun h ↦ hne3 h.2), iteL ⟨h1, hcm3⟩]
      have hM_ev : Even (2 * c - 2) := ⟨c - 1, by omega⟩
      have hmu_p := mu_props hM_ev (by omega : 4 ≤ 2 * c - 2)
      have hbot_ge : c - 3 ≤ muB (2 * c - 2) := by
        obtain ⟨mc, hmc⟩ := hc_ev; rw [muB_def]; split_ifs <;> omega
      have htop_ge : c ≤ muT (2 * c - 2) := by
        obtain ⟨mc, hmc⟩ := hc_ev; rw [muT_def]; split_ifs <;> omega
      have hrem_lt : ∀ z ∈ rem, z < muB (2 * c - 2) := fun z hz ↦ by
        have := hle_r z hz; have : z ≠ c - 3 := fun heq ↦ hcm3 (heq ▸ hrem_mem z hz)
        obtain ⟨mz, hmz⟩ := hrem_odd z hz; obtain ⟨mc, hmc⟩ := hc_ev; omega
      have h1' : 1 ∈ phiMuParts (2 * c - 2) + rem := mem_add.mpr (Or.inr h1_rem)
      obtain ⟨hs, hy'B, hfib', h0, h1m, her_rem⟩ := mkMuAdd_fiber_le1 hn (M := 2 * c - 2) (c := c)
        (d := d) (rest := rem) (ξ' := phiMuParts (2 * c - 2) + rem) rfl hM_ev (by omega) hc_ev hc2
        hd_odd (by omega) hrem_nd hrem_odd hrem_pos hrem_lt (by omega) (Or.inl (by omega)) (by
          omega)
        (by omega) (fun _ ↦ by
          rw [mem_add, muP_cons, Multiset.mem_cons, Multiset.mem_singleton]
          rintro ((heq | heq) | hm)
          · obtain ⟨mc, hmc⟩ := hc_ev; rw [muT_def] at heq; split_ifs at heq <;> omega
          · obtain ⟨mc, hmc⟩ := hc_ev; rw [muB_def] at heq; split_ifs at heq <;> omega
          · exact absurd (hle_r _ hm) (by omega)) (fun h ↦ absurd h1' h)
      have hdec : decodeSMap (phiMuParts (2 * c - 2) + rem) c d = (ξ, c, d) := by
        rw [decodeSMap, iteR (not_not.mpr h1'), h0, h1m, hmu_p.2.2.2.2.1,
          iteR (by omega : 2 * c - 2 ≠ 5 * c), iteL rfl, her_rem, ← hξ_eq]
      rw [hraw]; refine ⟨hs, hy'B, hfib', hdec, hc4, hfib, Or.inr (Or.inr (Or.inl ⟨h1', ?_⟩))⟩
      rw [h0, h1m, hmu_p.2.2.2.2.1]; dsimp only; omega
    · push Not at hcm3
      have hc12 : 12 ≤ c := by
        obtain ⟨mc, hmc⟩ := hc_ev
        by_contra hlt; exact hE3 ⟨hc4, show y.2.2.1 ≤ 10 by omega, h1, hnd, hne3⟩ hcm3
      set rem' := (rem.erase (c - 3)).erase 1
      have hraw : sMapRaw ξ c d = (phiMuParts (3 * c - 4) + rem', c, d) := by
        rw [sMapRaw, iteR (fun h ↦ hnot_mu hnd h.2), iteR (fun h ↦ hne3 h.2),
          iteR (fun h ↦ h.2 hcm3), iteL h1]
      have hcm3_rem : c - 3 ∈ rem :=
          (mem_erase_of_ne (by omega)).mpr ((mem_erase_of_ne (by omega)).mpr hcm3)
      have h1_in_er : 1 ∈ rem.erase (c - 3) := (mem_erase_of_ne (by omega)).mpr h1_rem
      have hnd_er1 := Multiset.nodup_cons.mp (cons_erase h1_in_er ▸
        (Multiset.nodup_cons.mp (cons_erase hcm3_rem ▸ hrem_nd)).2)
      have hrem'_mem : ∀ z ∈ rem', z ∈ rem := fun z hz ↦ mem_of_mem_erase (mem_of_mem_erase hz)
      have hM_ev : Even (3 * c - 4) := ⟨3 * (c / 2) - 2, by obtain ⟨mc, hmc⟩ := hc_ev; omega⟩
      have hmu_p := mu_props hM_ev (by omega : 4 ≤ 3 * c - 4)
      have hbot_ge : c + 2 ≤ muB (3 * c - 4) := by
        obtain ⟨mc, hmc⟩ := hc_ev; rw [muB_def]; split_ifs <;> omega
      have hsum_rem' : rem'.sum + (c - 3) + 1 = rem.sum := by
        have h1' := congrArg Multiset.sum (cons_erase hcm3_rem)
        have h2' := congrArg Multiset.sum (cons_erase h1_in_er)
        rw [Multiset.sum_cons] at h1' h2'; dsimp [rem']; omega
      have h1' : 1 ∉ phiMuParts (3 * c - 4) + rem' := by
        rw [mem_add, muP_cons, Multiset.mem_cons, Multiset.mem_singleton]
        rintro ((heq | heq) | hm) <;> [omega; omega; exact hnd_er1.1 hm]
      obtain ⟨hs, hy'B, hfib', h0, h1m, her_rem⟩ := mkMuAdd_fiber_le1 hn (M := 3 * c - 4) (c := c)
        (d := d) (rest := rem') (ξ' := phiMuParts (3 * c - 4) +
          rem') rfl hM_ev (by omega) hc_ev hc2
        hd_odd (by omega) hnd_er1.2 (fun z hz ↦ hrem_odd z (hrem'_mem z hz))
        (fun z hz ↦ hrem_pos z (hrem'_mem z hz))
        (fun z hz ↦ by have := hle_r z (hrem'_mem z hz); omega) (by omega) (Or.inl (by omega))
        (by omega) (by omega) (fun h ↦ absurd h h1') (fun _ ↦ Or.inl (by
          rw [mem_add, muP_cons, Multiset.mem_cons, Multiset.mem_singleton]
          rintro ((heq | heq) | hm) <;> [omega; omega;
            exact absurd (hle_r _ (hrem'_mem _ hm)) (by omega)]))
      have hdec : decodeSMap (phiMuParts (3 * c - 4) + rem') c d = (ξ, c, d) := by
        rw [decodeSMap, iteL h1', h0, h1m, hmu_p.2.2.2.2.1, iteR (by omega : 3 * c - 4 ≠ 3 * c),
          iteL ⟨rfl, hc12⟩, her_rem, cons_erase h1_in_er, cons_erase hcm3_rem, ← hξ_eq]
      rw [hraw]; exact ⟨hs, hy'B, hfib', hdec, hc4, hfib, Or.inr (Or.inr (Or.inr ⟨h1',
        Or.inr hc12⟩))⟩
  · have hne3 : ξ ≠ {c - 1, 1, 1} := fun heq ↦ hno1 (by
      have hm : 1 ∈ ({c - 1, 1, 1} : Multiset ℕ) := mem_triple_ms.mpr (Or.inr (Or.inl rfl))
      exact show 1 ∈ y.2.1.parts from (show y.2.1.parts = {c - 1, 1, 1} from heq) ▸ hm)
    have hξ0 : ξ ≠ 0 := fun h0 ↦ hnd ((show y.2.1.parts = 0 from h0) ▸ nodup_zero)
    obtain ⟨hξ_eq, hrem_nd, hle_r, hrem_mem, hrem_odd, hrem_pos, hsum_rem⟩ :=
      dup_rem_prep hnd hdup hξ0 ho_y hpos_y (by simpa only [y.2.1.parts_sum] using hsum)
    set rem := (ξ.erase (c + 1)).erase (c + 1); have h1_not_rem : 1 ∉ rem := fun hm ↦
      hno1 (hrem_mem 1 hm)
    by_cases hcm1 : c - 1 ∉ ξ
    · have hraw : sMapRaw ξ c d = (phiMuParts (2 * c + 2) + rem, c, d) := by
        rw [sMapRaw, iteR (fun h ↦ hnot_mu hnd h.2), iteR (fun h ↦ hne3 h.2),
          iteR (fun h ↦ hno1 h.1), iteR hno1, iteL hcm1]
      have hM_ev : Even (2 * c + 2) := ⟨c + 1, by omega⟩
      have hmu_p := mu_props hM_ev (by omega : 4 ≤ 2 * c + 2)
      have hbot_ge : c - 1 ≤ muB (2 * c + 2) := by
        obtain ⟨mc, hmc⟩ := hc_ev; rw [muB_def]; split_ifs <;> omega
      have hrem_lt : ∀ z ∈ rem, z < muB (2 * c + 2) := fun z hz ↦ by
        have := hle_r z hz; have : z ≠ c - 1 := fun heq ↦ hcm1 (heq ▸ hrem_mem z hz)
        obtain ⟨mz, hmz⟩ := hrem_odd z hz; obtain ⟨mc, hmc⟩ := hc_ev; omega
      have h1' : 1 ∉ phiMuParts (2 * c + 2) + rem := by
        rw [mem_add, muP_cons, Multiset.mem_cons, Multiset.mem_singleton]
        rintro ((heq | heq) | hm) <;> [omega; omega; exact h1_not_rem hm]
      obtain ⟨hs, hy'B, hfib', h0, h1m, her_rem⟩ := mkMuAdd_fiber_le1 hn (M := 2 * c + 2) (c := c)
        (d := d) (rest := rem) (ξ' := phiMuParts (2 * c + 2) + rem) rfl hM_ev (by omega) hc_ev hc2
        hd_odd (by omega) hrem_nd hrem_odd hrem_pos hrem_lt (by omega) (Or.inl (by omega)) (by
          omega)
        (by omega) (fun h ↦ absurd h h1') (fun _ ↦ Or.inl (by
          rw [mem_add, muP_cons, Multiset.mem_cons, Multiset.mem_singleton]
          rintro ((heq | heq) | hm)
          · obtain ⟨mc, hmc⟩ := hc_ev; rw [muT_def] at heq; split_ifs at heq <;> omega
          · obtain ⟨mc, hmc⟩ := hc_ev; rw [muB_def] at heq; split_ifs at heq <;> omega
          · exact absurd (hle_r _ hm) (by omega)))
      have hdec : decodeSMap (phiMuParts (2 * c + 2) + rem) c d = (ξ, c, d) := by
        rw [decodeSMap, iteL h1', h0, h1m, hmu_p.2.2.2.2.1, iteR (by omega : 2 * c + 2 ≠ 3 * c),
          iteR (fun h : 2 * c + 2 = 3 * c - 4 ∧ 12 ≤ c ↦ by omega), her_rem, ← hξ_eq]
      rw [hraw]; refine ⟨hs, hy'B, hfib', hdec, hc4, hfib, Or.inr (Or.inr (Or.inr ⟨h1',
        Or.inl ?_⟩))⟩
      rw [h0, h1m, hmu_p.2.2.2.2.1]
    · push Not at hcm1; set rem' := rem.erase (c - 1)
      have hraw : sMapRaw ξ c d = (1 ::ₘ phiMuParts (3 * c) + rem', c, d) := by
        rw [sMapRaw, iteR (fun h ↦ hnot_mu hnd h.2), iteR (fun h ↦ hne3 h.2),
          iteR (fun h ↦ hno1 h.1), iteR hno1, iteR (not_not.mpr hcm1)]
      have hcm1_rem : c - 1 ∈ rem :=
          (mem_erase_of_ne (by omega)).mpr ((mem_erase_of_ne (by omega)).mpr hcm1)
      have hnd_er := Multiset.nodup_cons.mp (cons_erase hcm1_rem ▸ hrem_nd)
      have hrem'_mem : ∀ z ∈ rem', z ∈ rem := fun z hz ↦ mem_of_mem_erase hz
      have h1_not_rem' : 1 ∉ rem' := fun hm ↦ h1_not_rem (hrem'_mem 1 hm)
      have hM_ev : Even (3 * c) := ⟨3 * (c / 2), by obtain ⟨mc, hmc⟩ := hc_ev; omega⟩
      have hmu_p := mu_props hM_ev (by omega : 4 ≤ 3 * c)
      have hbot_ge : c + 1 ≤ muB (3 * c) := by
        obtain ⟨mc, hmc⟩ := hc_ev; rw [muB_def]; split_ifs <;> omega
      have hsum_rem' : rem'.sum + (c - 1) = rem.sum := by
        have := congrArg Multiset.sum (cons_erase hcm1_rem)
        rw [Multiset.sum_cons] at this; dsimp [rem']; omega
      have h1' : 1 ∈ 1 ::ₘ phiMuParts (3 * c) + rem' := cons_add 1 (phiMuParts (3 * c)) rem' ▸
          mem_cons_self 1 _
      obtain ⟨hs, hy'B, hfib', h0, h1m, her_rem⟩ := mkMuAdd_fiber_le1 hn (M := 3 * c) (c := c)
        (d := d) (rest := 1 ::ₘ rem') (ξ' := 1 ::ₘ phiMuParts (3 * c) + rem')
        (by rw [cons_add, add_cons]) hM_ev (by omega) hc_ev hc2 hd_odd (by omega)
        (Multiset.nodup_cons.mpr ⟨h1_not_rem', hnd_er.2⟩)
        (fun z hz ↦ by
          rcases Multiset.mem_cons.mp hz with rfl | hzr
          · exact ⟨0, rfl⟩
          · exact hrem_odd z (hrem'_mem z hzr))
        (fun z hz ↦ by
          rcases Multiset.mem_cons.mp hz with rfl | hzr
          · omega
          · exact hrem_pos z (hrem'_mem z hzr))
        (fun z hz ↦ by
          rcases Multiset.mem_cons.mp hz with rfl | hzr
          · omega
          · have := hle_r z (hrem'_mem z hzr); omega)
        (by rw [Multiset.sum_cons]; omega) (Or.inl (by omega)) (by omega) (by omega)
        (fun _ ↦ by rw [cons_add, Multiset.mem_cons, mem_add, muP_cons, Multiset.mem_cons,
          Multiset.mem_singleton]
                    rintro (heq | (heq | heq) | hm) <;> [omega; omega; omega; exact hnd_er.1 hm])
        (fun h ↦ absurd h1' h)
      have hdec : decodeSMap (1 ::ₘ phiMuParts (3 * c) + rem') c d = (ξ, c, d) := by
        rw [decodeSMap, iteR (not_not.mpr h1'), h0, h1m, hmu_p.2.2.2.2.1,
          iteR (by omega : 3 * c ≠ 5 * c), iteR (by omega : 3 * c ≠ 2 * c - 2),
          her_rem, erase_cons_head, cons_erase hcm1_rem, ← hξ_eq]
      rw [hraw]; refine ⟨hs, hy'B, hfib', hdec, hc4, hfib, Or.inr (Or.inr (Or.inl ⟨h1', ?_⟩))⟩
      rw [h0, h1m, hmu_p.2.2.2.2.1]
private def sMap {n : ℕ} (hn : 2 ≤ n) (y : Ut) : Ut :=
  if hy : y ∈ (phiBadSet hn).filter (fun y ↦ inEB y = false) then
    let r := sMapRaw y.2.1.parts y.2.2.1 y.2.2.2; mkU r.1 (sMap_spec hn hy).choose r.2.1 r.2.2
  else y
private lemma sMap_eq_of_mem {n : ℕ} {hn : 2 ≤ n} {y : Ut}
    (hy : y ∈ (phiBadSet hn).filter (fun y ↦ inEB y = false)) :
    let r := sMapRaw y.2.1.parts y.2.2.1 y.2.2.2; sMap hn y =
      mkU r.1 (sMap_spec hn hy).choose r.2.1 r.2.2 := by
  dsimp only; rw [sMap]; exact dite_eq_left_of_eq_true (eq_true hy)
private lemma sMap_inj {n : ℕ} (hn : 2 ≤ n) :
    Set.InjOn (sMap hn) ((phiBadSet hn).filter (fun y ↦ inEB y = false)) :=
      fun y₁ hy₁ y₂ hy₂ heq ↦ by
  have hy₁' := mem_coe.mp hy₁; have hy₂' := mem_coe.mp hy₂
  have h1 := (sMap_spec hn hy₁').choose_spec.2.2.1; have h2 :=
      (sMap_spec hn hy₂').choose_spec.2.2.1
  have hsm1 := sMap_eq_of_mem hy₁'; have hsm2 := sMap_eq_of_mem hy₂'
  have hp : (sMapRaw y₁.2.1.parts y₁.2.2.1 y₁.2.2.2).1 =
      (sMapRaw y₂.2.1.parts y₂.2.2.1 y₂.2.2.2).1 := by
    have := congrArg (fun u ↦ u.2.1.parts) heq; rwa [hsm1, hsm2, mkU_parts, mkU_parts] at this
  have hc : (sMapRaw y₁.2.1.parts y₁.2.2.1 y₁.2.2.2).2.1 =
      (sMapRaw y₂.2.1.parts y₂.2.2.1 y₂.2.2.2).2.1 := by
    have := congrArg (fun u ↦ u.2.2.1) heq; rwa [hsm1, hsm2, mkU_c, mkU_c] at this
  have hd : (sMapRaw y₁.2.1.parts y₁.2.2.1 y₁.2.2.2).2.2 =
      (sMapRaw y₂.2.1.parts y₂.2.2.1 y₂.2.2.2).2.2 := by
    have := congrArg (fun u ↦ u.2.2.2) heq; rwa [hsm1, hsm2, mkU_d, mkU_d] at this
  have hdec : (y₁.2.1.parts, y₁.2.2.1, y₁.2.2.2) = (y₂.2.1.parts, y₂.2.2.1, y₂.2.2.2) := by
    rw [← h1, hp, hc, hd, h2]
  exact uTriple_ext (congrArg Prod.fst hdec) (congrArg (fun u ↦ u.2.1) hdec) (congrArg (fun u ↦
    u.2.2) hdec)
private def extraRawList (n : ℕ) : List (Multiset ℕ × ℕ × ℕ) :=
  if Even n then [2, 3, 4].flatMap fun k ↦
      [(1 ::ₘ (2 * k + 1) ::ₘ phiMuParts (n - 4 * k - 2), 2 * k, 1),
       ((2 * k + 3) ::ₘ (2 * k - 1) ::ₘ phiMuParts (n - 6 * k - 2), 2 * k, 1)]
  else if n % 4 = 3 then [1, 2, 3, 4, 5].map fun k ↦ (5 ::ₘ 3 ::ₘ 1 ::ₘ phiMuParts (n - 4 * k -
    7), 2, 2 * k - 1)
  else [1, 2, 3, 4, 5].map fun k ↦ (7 ::ₘ 3 ::ₘ 1 ::ₘ phiMuParts (n - 4 * k - 9), 2, 2 * k - 1)
private lemma extra_witness_ok {n m c d : ℕ} (hn2 : 2 ≤ n) {ξ rest : Multiset ℕ}
    (hξ : ξ = phiMuParts m + rest) (hm_ev : Even m) (hm4 : 4 ≤ m) (hc_ev : Even c) (hc2 : 2 ≤ c)
    (hd_odd : Odd d) (hdiff : muT m - muB m ≤ c) (hr_nd : rest.Nodup)
    (hr_odd : ∀ z ∈ rest, Odd z) (hr_pos : ∀ z ∈ rest, 0 < z) (hr_lt : ∀ z ∈ rest, z < muB m)
    (hsum : m + rest.sum + c * d = n) (hne_mc : m ≠ c)
    (hno_odd1 : 1 ∈ ξ → c < 4 ∨ c - 1 ∉ ξ) (hno_odd2 : 1 ∉ ξ → c + 1 ∉ ξ)
    (hno_ev : (1 ∈ ξ ∧ c + 1 ∈ ξ ∧ c + 1 < PA ξ 0) ∨ (1 ∉ ξ ∧ c - 1 ∈ ξ ∧ c - 1 < PA ξ 0))
    (hsep : c < 4 ∨ (ξ.card = 4 ∧ ((1 ∈ ξ ∧ 3 * c < PA ξ 0 + PA ξ 1) ∨
      (1 ∉ ξ ∧ c < 12 ∧ 2 * c + 2 < PA ξ 0 + PA ξ 1)))) :
    ∃ hs : ∀ z ∈ ξ, 0 < z, let y := mkU ξ hs c d
      y ∈ phiBSet n ∧ (fib hn2 y).card = 0 ∧
      y ∉ ((phiBadSet hn2).filter (fun y ↦ inEB y = false)).image (sMap hn2) := by
  obtain ⟨hs, hyB, h0, _, _⟩ := mkMuAdd_props hξ hm_ev hm4 hc_ev hc2 hd_odd hdiff hr_nd hr_odd
    hr_pos hr_lt hsum (Or.inl hne_mc)
  have hfib0 : (fib hn2 (mkU ξ hs c d)).card = 0 :=
    card_fiber_eq_zero_of_forbidden hn2 (by rw [mkU_parts, h0]; omega)
      (fun h1 ↦ by rw [mkU_parts] at h1; rw [mkU_parts, mkU_c]; exact hno_odd1 h1)
      (fun h1 ↦ by rw [mkU_parts] at h1; rw [mkU_parts, mkU_c]; exact hno_odd2 h1)
      (by simpa only [mkU_parts, mkU_c] using hno_ev)
  refine ⟨hs, hyB, hfib0, fun hmem ↦ ?_⟩; rw [mem_image] at hmem; obtain ⟨y, hy, heq⟩ := hmem
  obtain ⟨hs_r, _, _, _, hc4, _, hcases⟩ := sMap_spec hn2 hy; rw [sMap_eq_of_mem hy] at heq
  have hp := congrArg (fun u ↦ u.2.1.parts) heq; have hc := congrArg (fun u ↦ u.2.2.1) heq
  simp only [mkU_parts, mkU_c] at hp hc
  rcases hsep with hlt4 | ⟨hcard4, ⟨h1, htop1⟩ | ⟨hno1, hlt12, htop2⟩⟩
  · omega
  · rcases hcases with h2 | ⟨h3, _⟩ | ⟨_, hle⟩ | ⟨hno1, _⟩ <;>
      first | (rw [← hp, h2] at hcard4; omega) | (rw [← hp, h3] at hcard4; omega) |
        (rw [← hp, ← hc] at htop1; omega) | (rw [← hp] at h1; exact hno1 h1)
  · rcases hcases with h2 | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨_, hle | h12⟩ <;>
      first | (rw [← hp, h2] at hcard4; omega) | (rw [← hp] at hno1; exact hno1 h1) |
        (rw [← hp, ← hc] at htop2; omega)
private lemma extraRawList_spec {n : ℕ} (hn : 56 ≤ n)
    (t : Multiset ℕ × ℕ × ℕ) (ht : t ∈ extraRawList n) :
    ∃ hs : ∀ z ∈ t.1, 0 < z, let y := mkU t.1 hs t.2.1 t.2.2
      y ∈ phiBSet n ∧ (fib (by omega : 2 ≤ n) y).card = 0 ∧
      y ∉ ((phiBadSet (by omega : 2 ≤ n)).filter
        (fun y ↦ inEB y = false)).image (sMap (by omega : 2 ≤ n)) := by
  have hn2 : 2 ≤ n := by omega
  by_cases hn_ev : Even n
  · rw [extraRawList, iteL hn_ev, mem_flatMap] at ht; obtain ⟨k, hk_mem, ht_mem⟩ := ht
    have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by
      simp only [List.mem_cons, not_mem_nil, or_false] at hk_mem; exact hk_mem
    simp only [List.mem_cons, not_mem_nil, or_false] at ht_mem; rcases ht_mem with rfl | rfl
    · set m := n - 4 * k - 2
      have hm_ev : Even m := by obtain ⟨mn, rfl⟩ := hn_ev; exact ⟨mn - 2 * k - 1, by omega⟩
      have hmu_p := mu_props hm_ev (by omega : 4 ≤ m)
      have hbot_gt : 2 * k + 1 < muB m := by
        obtain ⟨mm, hmm⟩ := hm_ev; rw [muB_def]; split_ifs <;> omega
      have hξ_eq : 1 ::ₘ (2 * k + 1) ::ₘ phiMuParts m = phiMuParts m + {2 * k + 1, 1} := by
        rw [show ({2 * k + 1, 1} : Multiset ℕ) = (2 * k + 1) ::ₘ 1 ::ₘ 0 from rfl, add_cons,
          add_cons,
          Multiset.add_zero]; exact cons_swap 1 (2 * k + 1) (phiMuParts m)
      have h1w : 1 ∈ 1 ::ₘ (2 * k + 1) ::ₘ phiMuParts m := mem_cons_self 1 _
      have hm_ms := pa_two_cons (a := muT m) (b := muB m) (s := {2 * k + 1, 1}) (by omega)
        (fun z hz ↦ by rcases mem_pair_ms.mp hz with rfl | rfl <;> omega)
      have hms_eq : muT m ::ₘ muB m ::ₘ {2 * k + 1, 1} = 1 ::ₘ (2 * k + 1) ::ₘ phiMuParts m := by
        rw [hξ_eq, muP_cons, cons_add, singleton_add]
      have htop_ge : 2 * k + 1 < PA (1 ::ₘ (2 * k + 1) ::ₘ phiMuParts m) 0 := by
        rw [← hms_eq, hm_ms.1]; omega
      have hbot_ge : 3 * (2 * k) < PA (1 ::ₘ (2 * k + 1) ::ₘ phiMuParts m) 0 +
          PA (1 ::ₘ (2 * k + 1) ::ₘ phiMuParts m) 1 := by
        rw [← hms_eq, hm_ms.1, hm_ms.2.1, hmu_p.2.2.2.2.1]; dsimp [m]; omega
      have hcard4 : (1 ::ₘ (2 * k + 1) ::ₘ phiMuParts m).card = 4 := by rw [← hms_eq]; simp
      refine extra_witness_ok (c := 2 * k) (d := 1) hn2 hξ_eq hm_ev (by omega) ⟨k,
        by omega⟩ (by omega)
        ⟨0, rfl⟩ (by omega) (Multiset.nodup_cons.mpr ⟨by rw [Multiset.mem_singleton]; omega,
          Multiset.nodup_singleton 1⟩)
        (fun z hz ↦ by rcases mem_pair_ms.mp hz with rfl | rfl <;> [exact ⟨k, rfl⟩; exact ⟨0,
          rfl⟩])
        (fun z hz ↦ by rcases mem_pair_ms.mp hz with rfl | rfl <;> omega)
        (fun z hz ↦ by rcases mem_pair_ms.mp hz with rfl | rfl <;> omega)
        (by rw [sum_pair_ms]; dsimp [m]; omega) (by dsimp [m]; omega)
        (fun _ ↦ Or.inr (by dsimp only; rw [Multiset.mem_cons, Multiset.mem_cons, muP_cons,
          Multiset.mem_cons, Multiset.mem_singleton]; omega))
        (fun h ↦ absurd h1w h) (Or.inl ⟨h1w, mem_cons_of_mem (mem_cons_self _ _), htop_ge⟩)
        (Or.inr ⟨hcard4, Or.inl ⟨h1w, hbot_ge⟩⟩)
    · set m := n - 6 * k - 2
      have hm_ev : Even m := by obtain ⟨mn, rfl⟩ := hn_ev; exact ⟨mn - 3 * k - 1, by omega⟩
      have hmu_p := mu_props hm_ev (by omega : 4 ≤ m)
      have hbot_gt : 2 * k + 3 < muB m := by
        obtain ⟨mm, hmm⟩ := hm_ev; rw [muB_def]; split_ifs <;> omega
      have hξ_eq : (2 * k + 3) ::ₘ (2 * k - 1) ::ₘ phiMuParts m = phiMuParts m + {2 * k + 3, 2 *
          k - 1} := by
        rw [show ({2 * k + 3, 2 * k - 1} : Multiset ℕ) = (2 * k + 3) ::ₘ (2 * k -
          1) ::ₘ 0 from rfl,
          add_cons, add_cons, Multiset.add_zero]
      have h1n : 1 ∉ (2 * k + 3) ::ₘ (2 * k - 1) ::ₘ phiMuParts m := by
        rw [Multiset.mem_cons, Multiset.mem_cons, muP_cons, Multiset.mem_cons,
          Multiset.mem_singleton]; omega
      have hm_ms := pa_two_cons (a := muT m) (b := muB m) (s := {2 * k + 3, 2 * k - 1}) (by omega)
        (fun z hz ↦ by rcases mem_pair_ms.mp hz with rfl | rfl <;> omega)
      have hms_eq : muT m ::ₘ muB m ::ₘ {2 * k + 3, 2 * k - 1} = (2 * k + 3) ::ₘ (2 * k -
          1) ::ₘ phiMuParts m := by
        rw [hξ_eq, muP_cons, cons_add, singleton_add]
      have htop_ge : 2 * k - 1 < PA ((2 * k + 3) ::ₘ (2 * k - 1) ::ₘ phiMuParts m) 0 := by
        rw [← hms_eq, hm_ms.1]; omega
      have hbot_ge : 2 * (2 * k) + 2 < PA ((2 * k + 3) ::ₘ (2 * k - 1) ::ₘ phiMuParts m) 0 +
          PA ((2 * k + 3) ::ₘ (2 * k - 1) ::ₘ phiMuParts m) 1 := by
        rw [← hms_eq, hm_ms.1, hm_ms.2.1, hmu_p.2.2.2.2.1]; dsimp [m]; omega
      have hcard4 : ((2 * k + 3) ::ₘ (2 * k - 1) ::ₘ phiMuParts m).card = 4 := by
        rw [← hms_eq]; simp
      refine extra_witness_ok (c := 2 * k) (d := 1) hn2 hξ_eq hm_ev (by omega) ⟨k,
        by omega⟩ (by omega)
        ⟨0, rfl⟩ (by omega) (Multiset.nodup_cons.mpr ⟨by rw [Multiset.mem_singleton]; omega,
          Multiset.nodup_singleton _⟩)
        (fun z hz ↦ by rcases mem_pair_ms.mp hz with rfl | rfl <;> [exact ⟨k + 1, by omega⟩;
          exact ⟨k - 1, by omega⟩])
        (fun z hz ↦ by rcases mem_pair_ms.mp hz with rfl | rfl <;> omega)
        (fun z hz ↦ by rcases mem_pair_ms.mp hz with rfl | rfl <;> omega)
        (by rw [sum_pair_ms]; dsimp [m]; omega) (by dsimp [m]; omega) (fun h ↦ absurd h h1n)
        (fun _ ↦ by dsimp only; rw [Multiset.mem_cons, Multiset.mem_cons, muP_cons,
          Multiset.mem_cons, Multiset.mem_singleton]; omega)
        (Or.inr ⟨h1n, mem_cons_of_mem (mem_cons_self _ _), htop_ge⟩)
        (Or.inr ⟨hcard4, Or.inr ⟨h1n, by omega, hbot_ge⟩⟩)
  · have hn_odd : Odd n := Nat.not_even_iff_odd.mp hn_ev
    have h_odd_ok (p0 k : ℕ) (hp0 : p0 = 5 ∨ p0 = 7) (hk : 1 ≤ k ∧ k ≤ 5)
        (hm4_div : (n - 4 * k - (p0 + 2)) % 4 = 0) : let m := n - 4 * k - (p0 + 2)
        ∃ hs : ∀ z ∈ p0 ::ₘ 3 ::ₘ 1 ::ₘ phiMuParts m, 0 < z,
          let y := mkU (p0 ::ₘ 3 ::ₘ 1 ::ₘ phiMuParts m) hs 2 (2 * k - 1)
          y ∈ phiBSet n ∧ (fib hn2 y).card = 0 ∧
          y ∉ ((phiBadSet hn2).filter (fun y ↦ inEB y = false)).image (sMap hn2) := by
      set m := n - 4 * k - (p0 + 2); have hm_ev : Even m := ⟨m / 2, by omega⟩
      have hmu_p := mu_props hm_ev (by omega : 4 ≤ m)
      have hdiff2 : muT m - muB m ≤ 2 := by rw [muT_def, muB_def, iteL hm4_div, iteL hm4_div]; omega
      have hbot_gt : p0 < muB m := by obtain ⟨mm, hmm⟩ := hm_ev; rw [muB_def, iteL hm4_div]; omega
      have hξ_eq : p0 ::ₘ 3 ::ₘ 1 ::ₘ phiMuParts m = phiMuParts m + {p0, 3, 1} := by
        rw [show ({p0, 3, 1} : Multiset ℕ) = p0 ::ₘ 3 ::ₘ 1 ::ₘ 0 from rfl, add_cons, add_cons,
          add_cons,
          Multiset.add_zero]
      have hm_ms := pa_two_cons (a := muT m) (b := muB m) (s := {p0, 3, 1}) (by omega)
        (fun z hz ↦ by rcases mem_triple_ms.mp hz with rfl | rfl | rfl <;> omega)
      have hms_eq : muT m ::ₘ muB m ::ₘ {p0, 3, 1} = p0 ::ₘ 3 ::ₘ 1 ::ₘ phiMuParts m := by
        rw [hξ_eq, muP_cons, cons_add, singleton_add]
      have h1w : 1 ∈ p0 ::ₘ 3 ::ₘ 1 ::ₘ phiMuParts m := by simp
      refine extra_witness_ok hn2 hξ_eq hm_ev (by omega) ⟨1, rfl⟩ (by omega) ⟨k - 1, by omega⟩
        hdiff2 (Multiset.nodup_cons.mpr ⟨by simp; omega, by decide⟩)
        (fun z hz ↦ by rcases mem_triple_ms.mp hz with rfl | rfl | rfl <;>
          [rcases hp0 with rfl | rfl <;> [exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]; exact ⟨1, rfl⟩;
            exact ⟨0, rfl⟩])
        (fun z hz ↦ by rcases mem_triple_ms.mp hz with rfl | rfl | rfl <;> omega)
        (fun z hz ↦ by rcases mem_triple_ms.mp hz with rfl | rfl | rfl <;> omega)
        (by rw [sum_triple_ms]; omega) (by omega) (fun _ ↦ Or.inl (by omega)) (fun h ↦
          absurd h1w h)
        (Or.inl ⟨h1w, mem_cons_of_mem (mem_cons_self _ _), by rw [← hms_eq, hm_ms.1]; omega⟩)
        (Or.inl (by omega))
    by_cases hmod3 : n % 4 = 3
    · rw [extraRawList, iteR hn_ev, iteL hmod3, mem_map] at ht; obtain ⟨k, hk_mem, rfl⟩ := ht
      have hk : 1 ≤ k ∧ k ≤ 5 := by
        simp only [List.mem_cons, not_mem_nil, or_false] at hk_mem; omega
      exact h_odd_ok 5 k (Or.inl rfl) hk (by omega)
    · have hmod1 : n % 4 = 1 := by obtain ⟨t, rfl⟩ := hn_odd; omega
      rw [extraRawList, iteR hn_ev, iteR hmod3, mem_map] at ht; obtain ⟨k, hk_mem, rfl⟩ := ht
      have hk : 1 ≤ k ∧ k ≤ 5 := by
        simp only [List.mem_cons, not_mem_nil, or_false] at hk_mem; omega
      exact h_odd_ok 7 k (Or.inr rfl) hk (by omega)
private lemma extraRawList_nodup {n : ℕ} (hn : 56 ≤ n) : (extraRawList n).Nodup := by
  by_cases hn_ev : Even n
  · rw [extraRawList, iteL hn_ev, nodup_flatMap]; refine ⟨fun k hk ↦ ?_, ?_⟩
    · have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by
        simp only [List.mem_cons, not_mem_nil, or_false] at hk; exact hk
      have hm_ev : Even (n - 6 * k - 2) := by
        obtain ⟨mn, rfl⟩ := hn_ev; exact ⟨mn - 3 * k - 1, by omega⟩
      have hlt := (mu_props hm_ev (by omega : 4 ≤ n - 6 * k - 2)).2.2.2.1
      have hbot := (mu_props hm_ev (by omega : 4 ≤ n - 6 * k - 2)).2.2.1
      rw [List.nodup_cons, List.mem_singleton, Prod.mk.injEq]; refine ⟨fun ⟨hp, _⟩ ↦ ?_,
        List.nodup_singleton _⟩
      have h1 : 1 ∈ 1 ::ₘ (2 * k + 1) ::ₘ phiMuParts (n - 4 * k - 2) := mem_cons_self 1 _
      rw [hp, Multiset.mem_cons, Multiset.mem_cons, muP_cons, Multiset.mem_cons,
        Multiset.mem_singleton] at h1
      obtain ⟨mm, hmm⟩ := hm_ev
      rcases h1 with heq | heq | heq | heq
      · omega
      · omega
      · rw [muT_def] at heq; split_ifs at heq <;> omega
      · rw [muB_def] at heq; split_ifs at heq <;> omega
    · refine (by decide : ([2, 3, 4] : List ℕ).Pairwise (· ≠ ·)).imp fun {a b} hab x hx₁ hx₂ ↦ ?_
      simp only [List.mem_cons, not_mem_nil, or_false] at hx₁ hx₂; apply hab
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with heq | heq <;>
        exact (by have := congrArg (fun u ↦ u.2.1) heq; dsimp at this; omega)
  · by_cases hmod3 : n % 4 = 3
    · rw [extraRawList, iteR hn_ev, iteL hmod3]
      exact (by decide : ([1, 2, 3, 4, 5] : List ℕ).Nodup).map_on fun a ha b hb h ↦ by
        simp only [List.mem_cons, not_mem_nil, or_false] at ha hb
        have := congrArg (fun u ↦ u.2.2) h; dsimp at this; omega
    · rw [extraRawList, iteR hn_ev, iteR hmod3]
      exact (by decide : ([1, 2, 3, 4, 5] : List ℕ).Nodup).map_on fun a ha b hb h ↦ by
        simp only [List.mem_cons, not_mem_nil, or_false] at ha hb
        have := congrArg (fun u ↦ u.2.2) h; dsimp at this; omega
private lemma card_two_mul_phiBSet_ge_phiASet_add_six {n : ℕ} (hn : 56 ≤ n) :
    (phiASet n).card + 6 ≤ 2 * (phiBSet n).card := by
  have hn2 : 2 ≤ n := by omega
  have hfib_sum : (phiASet n).card = ∑ y ∈ phiUSet n, (fib hn2 y).card := by
    rw [← card_attach (s := phiASet n), card_eq_sum_card_fiberwise
      (f := fun x ↦ (phiPsi hn2 x).1) (t := phiUSet n) (fun x _ ↦ (phiPsi hn2 x).2)]
    simp_rw [← fib_def]
  have hsplit_U : ∑ y ∈ phiUSet n, (fib hn2 y).card =
      (∑ y ∈ phiBSet n, (fib hn2 y).card) + ∑ y ∈ phiUSet n \ phiBSet n, (fib hn2 y).card := by
    rw [← sum_sdiff (phiBSet_subset_phiUSet n)]; exact add_comm _ _
  have hbad_eq : ∑ y ∈ phiUSet n \ phiBSet n, (fib hn2 y).card = ∑ y ∈ phiBadSet hn2,
      (fib hn2 y).card := by
    rw [phiBadSet_def, sum_filter]; exact sum_congr rfl fun y _ ↦ by
      split_ifs with hpos <;> [exact rfl; exact Nat.eq_zero_of_not_pos hpos]
  have hbad_split : ∑ y ∈ phiBadSet hn2, (fib hn2 y).card =
      (∑ y ∈ (phiBadSet hn2).filter (fun y ↦ inEB y = false), (fib hn2 y).card) +
      ∑ y ∈ (phiBadSet hn2).filter (fun y ↦ inEB y = true), (fib hn2 y).card := by
    have hnot : (fun y ↦ ¬ (inEB y = false)) = (fun y ↦ inEB y = true) := funext fun y ↦
        by cases inEB y <;> simp
    simpa [hnot] using (sum_filter_add_sum_filter_not (phiBadSet hn2)
      (fun y ↦ inEB y = false) (fun y ↦ (fib hn2 y).card)).symm
  set Sbad := (phiBadSet hn2).filter (fun y ↦ inEB y = false); set Simg := Sbad.image (sMap hn2)
  have hSbad_sum : ∑ y ∈ Sbad, (fib hn2 y).card = Simg.card := by
    rw [card_image_of_injOn (sMap_inj hn2), sum_congr rfl fun y hy ↦
      (sMap_spec hn2 hy).choose_spec.2.2.2.2.1]; simp
  have hSimg_sub : Simg ⊆ phiBSet n := fun y' hy' ↦ by
    rw [mem_image] at hy'; obtain ⟨y, hy, rfl⟩ := hy'
    rw [sMap_eq_of_mem hy]; exact (sMap_spec hn2 hy).choose_spec.1
  have hSimg_fib : ∀ y' ∈ Simg, (fib hn2 y').card ≤ 1 := fun y' hy' ↦ by
    rw [mem_image] at hy'; obtain ⟨y, hy, rfl⟩ := hy'
    rw [sMap_eq_of_mem hy]; exact (sMap_spec hn2 hy).choose_spec.2.1
  let extW : Finset Ut := (extraRawList n).attach.toFinset.image fun t ↦
    mkU t.1.1 (extraRawList_spec hn t.1 t.2).choose t.1.2.1 t.1.2.2
  have hext_card : extW.card = (extraRawList n).length := by
    rw [card_image_of_injOn,
      List.toFinset_card_of_nodup (nodup_attach.mpr (extraRawList_nodup hn)), length_attach]
    intro t₁ _ t₂ _ heq; apply Subtype.ext
    have hp := congrArg (fun u ↦ u.2.1.parts) heq; have hc := congrArg (fun u ↦ u.2.2.1) heq
    have hd := congrArg (fun u ↦ u.2.2.2) heq; simp only [mkU_parts, mkU_c, mkU_d] at hp hc hd
    exact Prod.ext hp (Prod.ext hc hd)
  have hext_sub : extW ⊆ phiBSet n := fun w hw ↦ by
    rw [mem_image] at hw; obtain ⟨t, _, rfl⟩ := hw;
      exact (extraRawList_spec hn t.1 t.2).choose_spec.1
  have hext_fib : ∀ w ∈ extW, (fib hn2 w).card = 0 := fun w hw ↦ by
    rw [mem_image] at hw; obtain ⟨t, _, rfl⟩ := hw;
      exact (extraRawList_spec hn t.1 t.2).choose_spec.2.1
  have hext_disj : Disjoint extW Simg := disjoint_left.mpr fun w hw hws ↦ by
    rw [mem_image] at hw; obtain ⟨t, _, rfl⟩ := hw;
      exact (extraRawList_spec hn t.1 t.2).choose_spec.2.2 hws
  have hB_gap : (∑ y ∈ phiBSet n, (fib hn2 y).card) + Simg.card + 2 * extW.card ≤ 2 *
      (phiBSet n).card := by
    have h2B : 2 * (phiBSet n).card = ∑ _y ∈ phiBSet n, (2 : ℕ) := by simp [sum_const, mul_comm]
    have hsum_add : (∑ y ∈ phiBSet n, (fib hn2 y).card) + Simg.card + 2 * extW.card =
        ∑ y ∈ phiBSet n, ((fib hn2 y).card + (if y ∈ Simg then 1 else 0) +
          if y ∈ extW then 2 else 0) := by
      simp_rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hSimg_sub,
        inter_eq_right.mpr hext_sub, sum_const, smul_eq_mul, mul_one, mul_comm extW.card 2]
    rw [h2B, hsum_add]; refine sum_le_sum fun y hy ↦ ?_; by_cases hw : y ∈ extW
    · have hns : y ∉ Simg := fun hs ↦ disjoint_left.mp hext_disj hw hs
      rw [iteR hns, iteL hw, hext_fib y hw]
    · rw [iteR hw, _root_.add_zero]; by_cases hs : y ∈ Simg
      · rw [iteL hs]; have := hSimg_fib y hs; omega
      · rw [iteR hs, _root_.add_zero]
        have hfib_eq : fib hn2 y = (phiASet n).attach.filter
            (fun x ↦ phiPsi hn2 x = ⟨y, phiBSet_subset_phiUSet n hy⟩) := by
          ext x; simp [fib_def, Subtype.ext_iff]
        rw [hfib_eq]; exact card_filter_phiPsi_eq_le_two hn2 ⟨y, phiBSet_subset_phiUSet n hy⟩
  have hE_bound := badE_weight_le (by omega : 10 ≤ n)
  have hext_bound : (if n % 4 = 0 then 6 else if n % 4 = 1 then 3 else
      if n % 4 = 2 then 0 else 3) + 6 ≤ 2 * (extraRawList n).length := by
    by_cases hn_ev : Even n
    · have hlen : (extraRawList n).length = 6 := by rw [extraRawList, iteL hn_ev]; rfl
      rw [hlen]; split_ifs <;> omega
    · by_cases hmod3 : n % 4 = 3
      · have hlen : (extraRawList n).length = 5 := by
          rw [extraRawList, iteR hn_ev, iteL hmod3]; rfl
        rw [hlen]; split_ifs <;> omega
      · have hlen : (extraRawList n).length = 5 := by
          rw [extraRawList, iteR hn_ev, iteR hmod3]; rfl
        rw [hlen]; obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp hn_ev; split_ifs <;> omega
  rw [hfib_sum, hsplit_U, hbad_eq, hbad_split, hSbad_sum]; omega

/-- Every coefficient `[q^n] (2 F_3(q) - F_2(q))` with `1 ≤ n` and `n ∉ {1, 2, 3, 4, 5, 8, 9,
12, 13, 16, 17}` is at least `4`. -/
theorem four_le_coeff_two_mul_phiF3PS_sub_phiF2PS :
    ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 2, 3, 4, 5, 8, 9, 12, 13, 16, 17} : Set ℕ) →
      4 ≤ PowerSeries.coeff n (2 * phiF3PS - phiF2PS) := by
  intro n hn1 hnU; by_cases hn56 : n < 56
  · rw [coeff_twoF3SubF2_eq_lit (by omega)]; refine small_twoF3SubF2_checks.1 n hn56 fun hmem ↦ ?_
    simp only [List.mem_cons, not_mem_nil, or_false] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnU; omega
  · push Not at hn56; have hcomb := card_two_mul_phiBSet_ge_phiASet_add_six hn56
    rw [map_sub, show (2 : PS) * phiF3PS = phiF3PS + phiF3PS from two_mul phiF3PS,
      map_add, coeff_phiF3PS_eq_card_phiBSet_sub hn1, coeff_phiF2PS_eq_card_phiASet]
    split_ifs <;> omega

/-- Partial non-negativity $2 F_3(q) - F_2(q) \succeq_{\{1, 4, 8, 16\}} 0$. -/
theorem seriesNonnegExcept_two_mul_phiF3PS_sub_phiF2PS :
    SeriesNonnegExcept ({1, 4, 8, 16} : Set ℕ) (2 * phiF3PS - phiF2PS) := by
  rw [seriesNonnegExcept_iff]; intro n hnS; rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp [coeff_twoF3SubF2_eq_lit (n := 0) (by omega), twoF3SubF2Lit]
  · by_cases hn56 : n < 56
    · rw [coeff_twoF3SubF2_eq_lit (by omega)]
      refine small_twoF3SubF2_checks.2.1 n hn56 fun hmem ↦ ?_
      simp only [List.mem_cons, not_mem_nil, or_false] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnS; exact hnS hmem
    · push Not at hn56
      exact le_trans (by norm_num) (four_le_coeff_two_mul_phiF3PS_sub_phiF2PS n hn1
        fun hnU ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnU; omega)

/-- Partial non-negativity
$(2 F_3(q) - F_2(q)) \sum_{n=1}^\infty q^{n^2} \succeq_{\{2, 5, 9, 13, 17\}} 0$. -/
theorem seriesNonnegExcept_two_mul_phiF3PS_sub_phiF2PS_mul_squaresSumPS :
    SeriesNonnegExcept ({2, 5, 9, 13, 17} : Set ℕ)
      ((2 * phiF3PS - phiF2PS) * squaresSumPS) := by
  rw [seriesNonnegExcept_iff]; intro n hnT; rw [coeff_mul_squaresSumPS]; by_cases hn66 : n < 66
  · have hfilt : ((Icc 1 n).filter fun m ↦ m ^ 2 ≤ n) = (Fr 9).filter fun m ↦ 1 ≤ m ∧ m ^ 2 ≤ n :=
      by
      ext m; simp only [mem_filter, mem_Icc, mem_range]
      refine ⟨fun ⟨⟨h1, _⟩, hsq⟩ ↦ ⟨?_, h1, hsq⟩, fun ⟨_, h1, hsq⟩ ↦ ⟨⟨h1, ?_⟩, hsq⟩⟩
      · by_contra h9; push Not at h9; have : 9 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h9 2; omega
      · exact (Nat.le_self_pow two_ne_zero m).trans hsq
    rw [hfilt, sum_congr rfl fun m hm ↦ coeff_twoF3SubF2_eq_lit (by
      have := (mem_filter.mp hm).2.2; omega)]
    have hchk := small_twoF3SubF2_checks.2.2.2 n hn66 fun hmem ↦ by
      simp only [List.mem_cons, not_mem_nil, or_false] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnT; exact hnT hmem
    rw [sum_filter, ← list_sum_map_range (fun m ↦ if 1 ≤ m ∧ m ^ 2 ≤
      n then twoF3SubF2Lit.getD (n - m ^ 2) 0 else 0)]
    have heq_sum : ((List.range 9).map fun m ↦ if 1 ≤ m ∧ m ^ 2 ≤ n then twoF3SubF2Lit.getD (n -
        m ^ 2) 0 else 0).sum =
        (((List.range 9).filter fun m ↦ 1 ≤ m ∧ m ^ 2 ≤ n).map fun m ↦ twoF3SubF2Lit.getD (n -
          m ^ 2) 0).sum := by
      have hgen (l : List ℕ) : (l.map fun m ↦ if 1 ≤ m ∧ m ^ 2 ≤ n then twoF3SubF2Lit.getD (n -
          m ^ 2) 0 else 0).sum =
          ((l.filter fun m ↦ 1 ≤ m ∧ m ^ 2 ≤ n).map fun m ↦ twoF3SubF2Lit.getD (n -
            m ^ 2) 0).sum := by
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [map_cons, filter_cons]; by_cases ha : 1 ≤ a ∧ a ^ 2 ≤ n
          · rw [iteL ha, iteL (decide_eq_true ha), map_cons, List.sum_cons, List.sum_cons, ih]
          · rw [iteR ha, iteR (fun h ↦ ha (of_decide_eq_true h)), List.sum_cons, zero_add, ih]
      exact hgen (List.range 9)
    rwa [heq_sum]
  · push Not at hn66; let Sfin : Finset ℕ := {1, 4, 8, 16}
    let M := (Icc 1 n).filter fun m ↦ m ^ 2 ≤ n; let Mneg := M.filter fun m ↦ n - m ^ 2 ∈ Sfin
    let Mpos := M.filter fun m ↦ n - m ^ 2 ∉ Sfin
    rw [← sum_filter_add_sum_filter_not M (fun m ↦ n - m ^ 2 ∈ Sfin)]
    change 0 ≤ (∑ m ∈ Mneg, coeff (n - m ^ 2) (2 * phiF3PS - phiF2PS)) +
      (∑ m ∈ Mpos, coeff (n - m ^ 2) (2 * phiF3PS - phiF2PS))
    have hneg_ge : (-4 : ℤ) * (Mneg.card : ℤ) ≤ ∑ m ∈ Mneg, coeff (n - m ^ 2) (2 * phiF3PS -
        phiF2PS) := by
      calc (-4 : ℤ) * (Mneg.card : ℤ) = ∑ _m ∈ Mneg, (-4 : ℤ) := by simp [sum_const, mul_comm]
        _ ≤ ∑ m ∈ Mneg, coeff (n - m ^ 2) (2 * phiF3PS - phiF2PS) := sum_le_sum fun m hm ↦ by
            have hmL : n - m ^ 2 ∈ ([1, 4, 8, 16] : List ℕ) := by
              simpa [Sfin] using (mem_filter.mp hm).2
            have hlt : n - m ^ 2 < 66 := by
              simp only [List.mem_cons, not_mem_nil, or_false] at hmL; omega
            rw [coeff_twoF3SubF2_eq_lit hlt]
            exact small_twoF3SubF2_checks.2.2.1 (n - m ^ 2) hmL
    have hm_pair_info : ∀ m ∈ Mneg, 8 ≤ m ∧ 1 ≤ m - 1 ∧ (m - 1) ^ 2 ≤ n ∧
        (m - 1) ^ 2 + (2 * m - 1) = m ^ 2 ∧ 18 ≤ n - (m - 1) ^ 2 := fun m hm ↦ by
      obtain ⟨hmM, hmS⟩ := mem_filter.mp hm; have hsq := (mem_filter.mp hmM).2
      have hm_cases : n - m ^ 2 = 1 ∨ n - m ^ 2 = 4 ∨ n - m ^ 2 = 8 ∨ n - m ^ 2 = 16 := by
        simpa [Sfin] using hmS
      have hm8 : 8 ≤ m := by
        by_contra h8; push Not at h8
        have : m ^ 2 ≤ 7 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
      have hm9 : n - m ^ 2 = 1 → 9 ≤ m := fun h1 ↦ by
        by_contra h9; push Not at h9
        have : m ^ 2 ≤ 8 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
      have hsq_m1 : (m - 1) ^ 2 + (2 * m - 1) = m ^ 2 := by
        zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega]; ring
      have hdiff18 : 18 ≤ n - (m - 1) ^ 2 := by
        rcases hm_cases with h1 | h4 | h8 | h16
        · have := hm9 h1; omega
        · omega
        · omega
        · omega
      exact ⟨hm8, by omega, by omega, hsq_m1, hdiff18⟩
    let Mpair := Mneg.image fun m ↦ m - 1
    have hinj : Set.InjOn (fun m : ℕ ↦ m - 1) Mneg := fun a ha b hb heq ↦ by
      have ha8 := (hm_pair_info a (mem_coe.mp ha)).1; have hb8 :=
          (hm_pair_info b (mem_coe.mp hb)).1
      dsimp at heq; omega
    have hpair_sub : Mpair ⊆ Mpos := fun m' hm' ↦ by
      rw [mem_image] at hm'; obtain ⟨m, hm, rfl⟩ := hm'; obtain ⟨_, hm1, hsq1, _, h18⟩ :=
        hm_pair_info m hm
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, (Nat.le_self_pow two_ne_zero (m -
        1)).trans hsq1⟩, hsq1⟩, ?_⟩
      simp [Sfin]; omega
    have hpos_ge : (4 : ℤ) * (Mneg.card : ℤ) ≤ ∑ m ∈ Mpos, coeff (n - m ^ 2) (2 * phiF3PS -
        phiF2PS) := by
      have hnonneg : ∀ m ∈ Mpos, 0 ≤ coeff (n - m ^ 2) (2 * phiF3PS - phiF2PS) := fun m hm ↦
        seriesNonnegExcept_iff.mp seriesNonnegExcept_two_mul_phiF3PS_sub_phiF2PS
          (n - m ^ 2) (by simpa [Sfin] using (mem_filter.mp hm).2)
      have hpair_4 : ∀ m' ∈ Mpair, 4 ≤ coeff (n - m' ^ 2) (2 * phiF3PS - phiF2PS) := fun m' hm' ↦
          by
        rw [mem_image] at hm'; obtain ⟨m, hm, rfl⟩ := hm'; have h18 := (hm_pair_info m hm).2.2.2.2
        refine four_le_coeff_two_mul_phiF3PS_sub_phiF2PS (n - (m - 1) ^ 2) (by omega) fun hU ↦ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU; omega
      calc (4 : ℤ) * (Mneg.card : ℤ) = (4 : ℤ) * (Mpair.card : ℤ) :=
          (by rw [card_image_of_injOn hinj])
        _ = ∑ _m' ∈ Mpair, (4 : ℤ) := by simp [sum_const, mul_comm]
        _ ≤ ∑ m' ∈ Mpair, coeff (n - m' ^ 2) (2 * phiF3PS - phiF2PS) := sum_le_sum hpair_4
        _ ≤ ∑ m ∈ Mpos, coeff (n - m ^ 2) (2 * phiF3PS - phiF2PS) :=
          sum_le_sum_of_subset_of_nonneg hpair_sub fun m hm _ ↦ hnonneg m hm
    linarith

end Papers.arxiv_2202_03329
