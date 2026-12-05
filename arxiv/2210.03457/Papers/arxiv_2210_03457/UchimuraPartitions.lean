module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, "Bressoud-Subbarao type weighted partition identities for a
   generalized divisor function", arXiv:2210.03457, https://arxiv.org/abs/2210.03457. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Papers.arxiv_2210_03457.CompleteBell
public import Papers.arxiv_2210_03457.UchimuraBell
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series

import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Papers.arxiv_2210_03457.BressoudSubbarao
import Papers.arxiv_2210_03457.WeightedPartitions

/-!
# Uchimura Partition Expansions, Dilcher Divisor Formulas, and Two-Part-Size Partitions

This module builds on `Papers.arxiv_2210_03457.UchimuraBell`,
`Papers.arxiv_2210_03457.BressoudSubbarao`, and `Papers.arxiv_2210_03457.WeightedPartitions` to
formalize under standard Lean axioms the partition expansion of $M_{m,c}(q)$, the formal
power-series bridge to Dilcher's divisor-convolution identities for $C_1(n), C_2(n), C_3(n),
C_4(n)$, the divisor-convolution formula for $p^{(2)}(n)$, and a counterexample to the stray
$c^{s(\pi)}$ factor in the displayed formula for $C_m(n)$ from `arXiv:2210.03457v1`:

- **Distinct-parts partition expansion**: Proves `uchimuraM_eq_tsum_distincts` expanding
  $M_{m,c}(q)$ as a power series over `Nat.Partition.distincts (n + 1)` for $\lVert q \rVert < 1$
  and $\lVert c q \rVert < 1$.
- **Formal $q$-series bridge**: Defines `formalUchimuraM` in `PowerSeries ℚ`, proves
  `formalUchimuraM_eq_completeBellPoly`, and exhibits `uchimura_coeff_extra_param_counterexample`.
- **Dilcher formulas and $p^{(2)}(n)$**: Proves `coeff_formalUchimuraM_one` ($C_1(n) = d(n)$),
  `sum_distincts_smallestPart_sq_eq_sigma_add_conv` ($C_2(n)$),
  `sum_distincts_smallestPart_cube_eq` ($C_3(n)$),
  `sum_distincts_smallestPart_fourth_eq` ($C_4(n)$), and the $p^{(2)}(n)$ divisor-convolution
  identities `two_mul_card_distinctPartSizes_two_eq`,
  `card_distinctPartSizes_two_eq_half_divisor_conv`, and `card_distinctPartSizes_two_six`.

## Main declarations

- `Papers.arxiv_2210_03457.uchimuraM_eq_tsum_distincts`
- `Papers.arxiv_2210_03457.formalUchimuraM`,
  `Papers.arxiv_2210_03457.formalUchimuraM_def`,
  `Papers.arxiv_2210_03457.coeff_formalUchimuraM`,
  `Papers.arxiv_2210_03457.constantCoeff_formalUchimuraM`,
  `Papers.arxiv_2210_03457.formalUchimuraM_eq_completeBellPoly`,
  `Papers.arxiv_2210_03457.uchimura_coeff_extra_param_counterexample`
- `Papers.arxiv_2210_03457.coeff_formalUchimuraM_one`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_sq_eq_sigma_add_conv`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_cube_eq`,
  `Papers.arxiv_2210_03457.sum_distincts_smallestPart_fourth_eq`,
  `Papers.arxiv_2210_03457.two_mul_card_distinctPartSizes_two_eq`,
  `Papers.arxiv_2210_03457.card_distinctPartSizes_two_eq_half_divisor_conv`,
  `Papers.arxiv_2210_03457.card_distinctPartSizes_two_six`

## Source correspondence

Source file: `main.tex` (`arXiv:2210.03457v1`):

- , : `uchimuraM_eq_tsum_distincts`,
  `formalUchimuraM`, `formalUchimuraM_eq_completeBellPoly`.
-  (including $C_1(n), C_2(n), C_3(n), C_4(n)$ and ):
  `coeff_formalUchimuraM_one`, `sum_distincts_smallestPart_sq_eq_sigma_add_conv`,
  `sum_distincts_smallestPart_cube_eq`, `sum_distincts_smallestPart_fourth_eq`,
  `uchimura_coeff_extra_param_counterexample`.
- , :
  `two_mul_card_distinctPartSizes_two_eq`, `card_distinctPartSizes_two_eq_half_divisor_conv`,
  `card_distinctPartSizes_two_six`.

## Formalization Notes

Statement discrepancies and formalization notes:

- In the displayed partition formula for the coefficient $C_m(n)$ of $q^n$ in Uchimura's
  parameter-free series $M_m(q)$ (`main.tex:223`), an unbound factor $c^{s(\pi)}$ appears on the
  right-hand side; at $c = 2, m = 1, n = 1$ this expression equals $2 \ne 1 = d(1)$
  (`uchimura_coeff_extra_param_counterexample`). The coefficient of $q^n$ in $M_m(q)$ has $c = 1$
  (`formalUchimuraM`), whereas the $c$-weighted sum is the coefficient of $q^n$ in $M_{m,c}(q)$
  (`uchimuraM_eq_tsum_distincts`).
-/

public section

namespace Papers.arxiv_2210_03457

open scoped Finset PowerSeries
open Nat.Partition

/-! ### Section 1: Distinct-Parts Partition Expansion of `uchimuraM` -/

private def shiftEmb (k : ℕ) : ℕ ↪ ℕ :=
  ⟨fun j ↦ k + 2 + j, fun ⦃a b⦄ (h : k + 2 + a = k + 2 + b) ↦ by omega⟩

@[simp]
private lemma shiftEmb_apply (k j : ℕ) : shiftEmb k j = k + 2 + j := rfl

private def mkDistinctSet (k : ℕ) (s : Finset ℕ) : Finset ℕ :=
  insert (k + 1) (s.map (shiftEmb k))

private def distinctFinsets (m : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 m).powerset.filter fun S ↦ ∑ x ∈ S, x = m

private lemma mkDistinctSet_mem (k : ℕ) (s : Finset ℕ) :
    mkDistinctSet k s ∈ distinctFinsets (k + ∑ j ∈ s, (k + 2 + j) + 1) := by
  have hnot : k + 1 ∉ s.map (shiftEmb k) := by simp; omega
  have hsum : ∑ x ∈ mkDistinctSet k s, x = k + ∑ j ∈ s, (k + 2 + j) + 1 := by
    rw [mkDistinctSet, Finset.sum_insert hnot, Finset.sum_map]
    change (k + 1) + ∑ j ∈ s, (k + 2 + j) = _; omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩,
    hsum⟩
  · rcases Finset.mem_insert.mp hx with rfl | hxm
    · omega
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hxm; rw [shiftEmb_apply]; omega
  · rw [← hsum]
    exact Finset.single_le_sum (f := fun y ↦ y) (fun _ _ ↦ Nat.zero_le _) hx

private lemma mkDistinctSet_min (k : ℕ) (s : Finset ℕ) :
    (mkDistinctSet k s).min.getD 0 = k + 1 := by
  have hne : (mkDistinctSet k s).Nonempty := Finset.insert_nonempty _ _
  have hmin' : (mkDistinctSet k s).min' hne = k + 1 := by
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
      (Finset.le_min' _ _ _ fun a ha ↦ ?_)
    rcases Finset.mem_insert.mp ha with rfl | ham
    · exact le_rfl
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ham; rw [shiftEmb_apply]; omega
  rw [← Finset.coe_min' hne, hmin']; rfl

private def pairToDistinctFinsetEquiv :
    (ℕ × Finset ℕ) ≃ Σ n : ℕ, ↥(distinctFinsets (n + 1)) where
  toFun ks := ⟨ks.1 + ∑ j ∈ ks.2, (ks.1 + 2 + j), ⟨mkDistinctSet ks.1 ks.2, mkDistinctSet_mem _ _⟩⟩
  invFun nS :=
    let m₀ := nS.2.1.min.getD 0
    let k := m₀ - 1
    (k, (nS.2.1.erase m₀).image fun x ↦ x - (k + 2))
  left_inv := fun ⟨k, s⟩ ↦ by
    have hmin := mkDistinctSet_min k s
    have hnot : k + 1 ∉ s.map (shiftEmb k) := by simp; omega
    ext1
    · dsimp; rw [hmin]; omega
    · dsimp; rw [hmin, Nat.add_sub_cancel, mkDistinctSet, Finset.erase_insert hnot]
      ext j; simp only [Finset.mem_image, Finset.mem_map, shiftEmb_apply]
      refine ⟨?_, fun hj ↦ ⟨k + 2 + j, ⟨j, hj, rfl⟩, by omega⟩⟩
      rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
      rw [show k + 2 + a - (k + 2) = a by omega] at h; exact h ▸ ha
  right_inv := fun ⟨n, S, hS⟩ ↦ by
    obtain ⟨hsub, hsum⟩ := Finset.mem_filter.mp hS
    have hsub' := Finset.mem_powerset.mp hsub
    have hne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum
      omega
    have hm₀_eq : S.min.getD 0 = S.min' hne := by rw [← Finset.coe_min' hne]; rfl
    set m₀ := S.min.getD 0
    have hm₀_mem : m₀ ∈ S := hm₀_eq ▸ Finset.min'_mem S hne
    have hm₀_pos : 1 ≤ m₀ := (Finset.mem_Icc.mp (hsub' hm₀_mem)).1
    set k := m₀ - 1
    have hk1 : k + 1 = m₀ := Nat.sub_add_cancel hm₀_pos
    set s : Finset ℕ := (S.erase m₀).image fun x ↦ x - (k + 2)
    have hmap_eq : s.map (shiftEmb k) = S.erase m₀ := by
      ext y; simp only [s, Finset.mem_map, Finset.mem_image, Finset.mem_erase, shiftEmb_apply]
      refine ⟨?_, fun ⟨hy_ne, hy_mem⟩ ↦ ?_⟩
      · rintro ⟨_, ⟨x, ⟨hx_ne, hx_mem⟩, rfl⟩, rfl⟩
        have hle : m₀ ≤ x := hm₀_eq ▸ Finset.min'_le S x hx_mem
        rw [Nat.add_sub_of_le (by omega)]; exact ⟨hx_ne, hx_mem⟩
      · have hle : m₀ ≤ y := hm₀_eq ▸ Finset.min'_le S y hy_mem
        exact ⟨y - (k + 2), ⟨y, ⟨hy_ne, hy_mem⟩, rfl⟩, by omega⟩
    have hS_eq : mkDistinctSet k s = S := by
      rw [mkDistinctSet, hk1, hmap_eq, Finset.insert_erase hm₀_mem]
    have hnot : k + 1 ∉ s.map (shiftEmb k) := by simp; omega
    have hn_eq : k + ∑ j ∈ s, (k + 2 + j) = n := by
      have h1 : ∑ x ∈ mkDistinctSet k s, x = (k + 1) + ∑ j ∈ s, (k + 2 + j) := by
        rw [mkDistinctSet, Finset.sum_insert hnot, Finset.sum_map]; rfl
      rw [hS_eq, hsum] at h1; omega
    exact Sigma.subtype_ext hn_eq hS_eq

private lemma sum_distinctFinsets_eq_sum_distincts (n m : ℕ) (c : ℂ) :
    (∑ S ∈ distinctFinsets (n + 1),
        (-1 : ℂ) ^ (S.card - 1) * ((S.min.getD 0 : ℕ) : ℂ) ^ m * c ^ (S.min.getD 0)) =
      ∑ p ∈ distincts (n + 1),
        (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ m * c ^ p.smallestPart := by
  symm
  refine Finset.sum_bij (fun p _ ↦ p.parts.toFinset) ?_ ?_ ?_ ?_
  · intro p hp
    have hnodup := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha ↦ ?_, ?_⟩
    · have ham := Multiset.mem_toFinset.mp ha
      exact Finset.mem_Icc.mpr ⟨p.parts_pos ham, p.le_of_mem_parts ham⟩
    · rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
        Multiset.map_id', p.parts_sum]
  · intro p₁ hp₁ p₂ hp₂ heq
    apply Nat.Partition.ext
    have hval := congrArg Finset.val heq
    rwa [Multiset.toFinset_val, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (Finset.mem_filter.mp hp₁).2,
      Multiset.dedup_eq_self.mpr (Finset.mem_filter.mp hp₂).2] at hval
  · intro S hS
    obtain ⟨hsub, hsum⟩ := Finset.mem_filter.mp hS
    have hsub' := Finset.mem_powerset.mp hsub
    let p : (n + 1).Partition :=
      { parts := S.val
        parts_pos := fun ha ↦ (Finset.mem_Icc.mp (hsub' ha)).1
        parts_sum := by rwa [Finset.sum_eq_multiset_sum, Multiset.map_id'] at hsum }
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.nodup⟩, S.val_toFinset⟩
  · intro p hp
    rw [Multiset.toFinset_card_of_nodup (Finset.mem_filter.mp hp).2, smallestPart_def]

private lemma qPochhammerInf_eq_tsum_finset {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    TauCeti.qPochhammerInf (q ^ (k + 2)) q =
      ∑' s : Finset ℕ, (-1 : ℂ) ^ s.card * q ^ (∑ j ∈ s, (k + 2 + j)) := by
  let fk : ℕ → ℂ := fun j ↦ -(q ^ (k + 2 + j))
  have hsfk_norm : Summable fun j : ℕ ↦ ‖fk j‖ :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ ^ (k + 2))).congr
      fun j ↦ by simp [fk, pow_add]
  have hs_prod : Summable fun s : Finset ℕ ↦ ∏ j ∈ s, fk j :=
    (summable_finsetProd_of_summable_nonneg (fun _ ↦ norm_nonneg _) hsfk_norm).of_norm_bounded
      fun s ↦ Finset.norm_prod_le s fk
  have hterm : ∀ s : Finset ℕ, (∏ j ∈ s, fk j) = (-1 : ℂ) ^ s.card * q ^ (∑ j ∈ s, (k + 2 + j)) :=
    fun s ↦ by
      rw [show (∏ j ∈ s, fk j) = ∏ j ∈ s, ((-1 : ℂ) * q ^ (k + 2 + j)) from
        Finset.prod_congr rfl fun j _ ↦ by simp [fk], Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_pow_eq_pow_sum]
  have hlim2 : Filter.Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, (1 + fk j))
      Filter.atTop (nhds (∑' s : Finset ℕ, ∏ j ∈ s, fk j)) :=
    (hasProd_one_add_of_hasSum_prod hs_prod.hasSum).tendsto_prod_nat
  have hlim1 : Filter.Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, (1 + fk j))
      Filter.atTop (nhds (TauCeti.qPochhammerInf (q ^ (k + 2)) q)) := by
    have hpoch : ∀ N : ℕ, (∏ j ∈ Finset.range N, (1 + fk j)) =
        TauCeti.qPochhammer (q ^ (k + 2)) q N := fun N ↦ by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [fk, sub_eq_add_neg, pow_add, mul_assoc]
    simp_rw [hpoch]
    exact TauCeti.tendsto_qPochhammer hq (q ^ (k + 2))
  rw [tendsto_nhds_unique hlim1 hlim2]
  exact tsum_congr hterm

private lemma summable_norm_uchimura_finset_double (m : ℕ) {c q : ℂ} (hq : ‖q‖ < 1)
    (hcq : ‖c * q‖ < 1) :
    Summable fun ks : ℕ × Finset ℕ ↦
      ‖((ks.1 + 1 : ℕ) : ℂ) ^ m * c ^ (ks.1 + 1) * q ^ (ks.1 + 1) *
        ((-1 : ℂ) ^ ks.2.card * q ^ (∑ j ∈ ks.2, (ks.1 + 2 + j)))‖ := by
  let fk : ℕ → ℕ → ℝ := fun k j ↦ ‖q‖ ^ (k + 2 + j)
  have hsfk : ∀ k : ℕ, Summable (fk k) := fun k ↦
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ ^ (k + 2))).congr
      fun j ↦ by simp [fk, pow_add]
  have hΦ_eq : ∀ (k : ℕ) (s : Finset ℕ),
      ‖((k + 1 : ℕ) : ℂ) ^ m * c ^ (k + 1) * q ^ (k + 1) *
          ((-1 : ℂ) ^ s.card * q ^ (∑ j ∈ s, (k + 2 + j)))‖ =
        (((k + 1 : ℕ) : ℝ) ^ m * ‖c * q‖ ^ (k + 1)) * ∏ j ∈ s, fk k j := fun k s ↦ by
    dsimp only [fk]
    rw [mul_assoc (((k + 1 : ℕ) : ℂ) ^ m), norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
      ← mul_pow, norm_pow, norm_mul, norm_mul, norm_pow (-1 : ℂ), norm_neg, norm_one, one_pow,
      one_mul, norm_pow, ← Finset.prod_pow_eq_pow_sum]
  refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun k ↦ ?_, ?_⟩
  · exact ((summable_finsetProd_of_summable_nonneg (fun _ ↦ by positivity)
      (hsfk k)).mul_left _).congr fun s ↦ (hΦ_eq k s).symm
  · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((((summable_pow_mul_geometric_of_norm_lt_one m (r := ‖c * q‖)
        (by simpa using hcq)).comp_injective Nat.succ_injective)).mul_left
        (Real.exp (1 / (1 - ‖q‖))))
    simp_rw [hΦ_eq k]; rw [tsum_mul_left]
    have hs_sub := summable_finsetProd_of_summable_nonneg (fun _ ↦ by positivity) (hsfk k)
    have htsum_fk : (∑' j : ℕ, fk k j) ≤ 1 / (1 - ‖q‖) := by
      simp_rw [show ∀ j : ℕ, fk k j = ‖q‖ ^ (k + 2) * ‖q‖ ^ j from fun _ ↦ by simp [fk, pow_add]]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg q) hq.le) (sub_pos.mpr hq).le
    have hprod_le : (∑' s : Finset ℕ, ∏ j ∈ s, fk k j) ≤ Real.exp (1 / (1 - ‖q‖)) := by
      refine (Summable.tsum_le_of_sum_le hs_sub fun T ↦ ?_).trans (Real.exp_le_exp.mpr htsum_fk)
      calc ∑ s ∈ T, ∏ j ∈ s, fk k j
          ≤ ∑ s ∈ (T.biUnion id).powerset, ∏ j ∈ s, fk k j :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun s hs ↦ Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem id hs))
              (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
        _ = ∏ j ∈ T.biUnion id, (1 + fk k j) := (Finset.prod_one_add _).symm
        _ ≤ Real.exp (∑ j ∈ T.biUnion id, fk k j) :=
            Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity
        _ ≤ Real.exp (∑' j : ℕ, fk k j) :=
            Real.exp_le_exp.mpr ((hsfk k).sum_le_tsum _ fun _ _ ↦ by positivity)
    calc (((k + 1 : ℕ) : ℝ) ^ m * ‖c * q‖ ^ (k + 1)) * ∑' s : Finset ℕ, ∏ j ∈ s, fk k j
        ≤ (((k + 1 : ℕ) : ℝ) ^ m * ‖c * q‖ ^ (k + 1)) * Real.exp (1 / (1 - ‖q‖)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = Real.exp (1 / (1 - ‖q‖)) * (((k + 1 : ℕ) : ℝ) ^ m * ‖c * q‖ ^ (k + 1)) := mul_comm _ _

private lemma uchimuraM_distincts_summable_and_eq (m : ℕ) (c : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hcq : ‖c * q‖ < 1) :
    (Summable fun n : ℕ ↦
      ‖(∑ p ∈ distincts (n + 1),
          (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ m * c ^ p.smallestPart) *
          q ^ (n + 1)‖) ∧
      uchimuraM m c q =
        ∑' n : ℕ,
          (∑ p ∈ distincts (n + 1),
            (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ m * c ^ p.smallestPart) *
            q ^ (n + 1) := by
  let Φ : ℕ × Finset ℕ → ℂ := fun ks ↦
    ((ks.1 + 1 : ℕ) : ℂ) ^ m * c ^ (ks.1 + 1) * q ^ (ks.1 + 1) *
      ((-1 : ℂ) ^ ks.2.card * q ^ (∑ j ∈ ks.2, (ks.1 + 2 + j)))
  have hsΦ_norm : Summable fun ks : ℕ × Finset ℕ ↦ ‖Φ ks‖ :=
    summable_norm_uchimura_finset_double m hq hcq
  let Ψ : (Σ n : ℕ, ↥(distinctFinsets (n + 1))) → ℂ :=
    fun nS ↦ (-1 : ℂ) ^ (nS.2.1.card - 1) * ((nS.2.1.min.getD 0 : ℕ) : ℂ) ^ m *
      c ^ (nS.2.1.min.getD 0) * q ^ (nS.1 + 1)
  have hΨ_comp : ∀ ks : ℕ × Finset ℕ, Ψ (pairToDistinctFinsetEquiv ks) = Φ ks := fun ⟨k, s⟩ ↦ by
    have hnot : k + 1 ∉ s.map (shiftEmb k) := by simp; omega
    have hcard : (mkDistinctSet k s).card - 1 = s.card := by
      rw [mkDistinctSet, Finset.card_insert_of_notMem hnot, Finset.card_map, Nat.add_sub_cancel]
    change (-1 : ℂ) ^ ((mkDistinctSet k s).card - 1) *
        (((mkDistinctSet k s).min.getD 0 : ℕ) : ℂ) ^ m *
        c ^ ((mkDistinctSet k s).min.getD 0) * q ^ (k + ∑ j ∈ s, (k + 2 + j) + 1) = _
    dsimp only [Φ]
    rw [hcard, mkDistinctSet_min,
      show k + (∑ j ∈ s, (k + 2 + j)) + 1 = (k + 1) + ∑ j ∈ s, (k + 2 + j) by omega, pow_add q]
    ring
  have hsΨ_norm : Summable fun nS ↦ ‖Ψ nS‖ :=
    pairToDistinctFinsetEquiv.summable_iff.mp
      (hsΦ_norm.congr fun ks ↦ congrArg norm (hΨ_comp ks).symm)
  have hfiber : ∀ n : ℕ,
      (∑' S : ↥(distinctFinsets (n + 1)), Ψ ⟨n, S⟩) =
        (∑ p ∈ distincts (n + 1),
          (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ m * c ^ p.smallestPart) *
          q ^ (n + 1) := fun n ↦ by
    rw [← sum_distinctFinsets_eq_sum_distincts, Finset.sum_mul, tsum_fintype,
      Finset.univ_eq_attach]
    exact Finset.sum_attach (distinctFinsets (n + 1)) fun S ↦
      (-1 : ℂ) ^ (S.card - 1) * ((S.min.getD 0 : ℕ) : ℂ) ^ m *
        c ^ (S.min.getD 0) * q ^ (n + 1)
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsΨ_norm.sigma
    rw [← hfiber n]
    exact norm_tsum_le_tsum_norm (hsΨ_norm.sigma_factor n)
  · have hM : uchimuraM m c q = ∑' ks : ℕ × Finset ℕ, Φ ks := by
      rw [hsΦ_norm.of_norm.tsum_prod, uchimuraM_def]
      refine tsum_congr fun k ↦ ?_
      rw [qPochhammerInf_eq_tsum_finset hq k, ← tsum_mul_left]
    have hcov : (∑' ks : ℕ × Finset ℕ, Φ ks) = ∑' nS, Ψ nS := by
      rw [← pairToDistinctFinsetEquiv.tsum_eq Ψ]; exact tsum_congr fun ks ↦ (hΨ_comp ks).symm
    rw [hM, hcov, hsΨ_norm.of_norm.tsum_sigma]
    exact tsum_congr hfiber

/-- Distinct-parts partition generating-function expansion of `uchimuraM m c q` for `‖q‖ < 1` and
`‖c * q‖ < 1`:
$$M_{m,c}(q) = \sum_{n=1}^\infty
  \left(\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^m c^{s(\pi)}\right) q^n.$$ -/
theorem uchimuraM_eq_tsum_distincts (m : ℕ) (c : ℂ) {q : ℂ} (hq : ‖q‖ < 1)
    (hcq : ‖c * q‖ < 1) :
    uchimuraM m c q =
      ∑' n : ℕ,
        (∑ p ∈ distincts (n + 1),
          (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ m * c ^ p.smallestPart) *
          q ^ (n + 1) :=
  (uchimuraM_distincts_summable_and_eq m c hq hcq).2

/-! ### Section 2: Formal $q$-Series Bridge and $C_m(n)$ Erratum Witness -/

/-- Formal $q$-series $M_m(X) \in \mathbb{Q}⟦X⟧$ whose $n$-th coefficient (for $n \ge 1$) is
$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^m$, and whose constant term is `0`. -/
noncomputable def formalUchimuraM (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0
    else ∑ p ∈ distincts n, (-1 : ℚ) ^ (p.parts.card - 1) * (p.smallestPart : ℚ) ^ m

/-- Definitional unfolding of `formalUchimuraM`. -/
theorem formalUchimuraM_def (m : ℕ) :
    formalUchimuraM m =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else ∑ p ∈ distincts n, (-1 : ℚ) ^ (p.parts.card - 1) * (p.smallestPart : ℚ) ^ m := by
  rfl

/-- Coefficient extraction for `formalUchimuraM`. -/
@[simp, grind =]
theorem coeff_formalUchimuraM (m n : ℕ) :
    PowerSeries.coeff n (formalUchimuraM m) =
      if n = 0 then 0
      else ∑ p ∈ distincts n, (-1 : ℚ) ^ (p.parts.card - 1) * (p.smallestPart : ℚ) ^ m := by
  rw [formalUchimuraM_def, PowerSeries.coeff_mk]

/-- Constant coefficient of `formalUchimuraM`. -/
@[simp, grind =]
theorem constantCoeff_formalUchimuraM (m : ℕ) :
    PowerSeries.constantCoeff (formalUchimuraM m) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalUchimuraM, ite_eq_left rfl]

section DiskBridge

private def OnDisk (P : PowerSeries ℚ) : Prop :=
  ∀ ⦃q : ℂ⦄, ‖q‖ < 1 → Summable fun n : ℕ ↦ ‖((PowerSeries.coeff (R := ℚ) n P) : ℂ) * q ^ n‖

private noncomputable def diskSum (q : ℂ) (P : PowerSeries ℚ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff (R := ℚ) n P) : ℂ) * q ^ n

private lemma onDisk_C (r : ℚ) : OnDisk (PowerSeries.C r) := fun _ _ ↦
  summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    rw [Finset.mem_singleton] at hn
    rw [PowerSeries.coeff_C, ite_eq_right hn, Rat.cast_zero, zero_mul, norm_zero]

private lemma diskSum_C (q : ℂ) (r : ℚ) : diskSum q (PowerSeries.C r) = (r : ℂ) := by
  rw [diskSum, tsum_eq_single 0]
  · simp
  · intro n hn; rw [PowerSeries.coeff_C, ite_eq_right hn, Rat.cast_zero, zero_mul]

private noncomputable def diskSubalgebra : Subalgebra ℚ (PowerSeries ℚ) where
  carrier := {P | OnDisk P}
  algebraMap_mem' r := onDisk_C r
  add_mem' {P Q} hP hQ _ hq :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [map_add, Rat.cast_add, add_mul]; exact norm_add_le _ _) ((hP hq).add (hQ hq))
  mul_mem' {P Q} hP hQ _ hq := by
    refine (summable_norm_sum_mul_antidiagonal_of_summable_norm (hP hq) (hQ hq)).congr fun n ↦ ?_
    congr 1; rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ij hij ↦ by
      rw [Rat.cast_mul, ← Finset.mem_antidiagonal.mp hij, pow_add]; ring

private noncomputable def diskEvalAlgHom {q : ℂ} (hq : ‖q‖ < 1) : diskSubalgebra →ₐ[ℚ] ℂ where
  toFun P := diskSum q P.1
  map_one' := by
    change diskSum q 1 = 1
    rw [← map_one PowerSeries.C, diskSum_C, Rat.cast_one]
  map_zero' := by
    change diskSum q 0 = 0
    rw [← map_zero PowerSeries.C, diskSum_C, Rat.cast_zero]
  map_add' P Q := by
    change diskSum q (P.1 + Q.1) = diskSum q P.1 + diskSum q Q.1
    dsimp only [diskSum]; simp_rw [map_add, Rat.cast_add, add_mul]
    exact (P.2 hq).of_norm.tsum_add (Q.2 hq).of_norm
  map_mul' P Q := by
    change diskSum q (P.1 * Q.1) = diskSum q P.1 * diskSum q Q.1
    dsimp only [diskSum]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (P.2 hq) (Q.2 hq)]
    refine tsum_congr fun n ↦ ?_
    rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ij hij ↦ by
      rw [Rat.cast_mul, ← Finset.mem_antidiagonal.mp hij, pow_add]; ring
  commutes' r := diskSum_C q r

private lemma eq_zero_of_diskSum_eq_zero {D : PowerSeries ℚ} (hD : OnDisk D)
    (hz : ∀ ⦃q : ℂ⦄, ‖q‖ < 1 → diskSum q D = 0) : D = 0 := by
  ext n; rw [map_zero]
  suffices hc : ∀ k : ℕ, ((PowerSeries.coeff (R := ℚ) k D) : ℂ) = 0 from
    (Rat.cast_eq_zero (α := ℂ)).mp (hc n)
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    set c : ℕ → ℂ := fun m ↦ (PowerSeries.coeff (R := ℚ) m D : ℂ)
    have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    have hs_half : Summable fun j : ℕ ↦ ‖c (j + (k + 1))‖ * (1 / 2 : ℝ) ^ j := by
      refine (((summable_nat_add_iff (k + 1)).mpr (hD hhalf)).mul_right
        ((2 : ℝ) ^ (k + 1))).congr fun j ↦ ?_
      change ‖c (j + (k + 1)) * (1 / 2 : ℂ) ^ (j + (k + 1))‖ * (2 : ℝ) ^ (k + 1) = _
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_add,
        mul_assoc, mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
    set B : ℝ := ∑' j : ℕ, ‖c (j + (k + 1))‖ * (1 / 2 : ℝ) ^ j
    have hbound : ∀ {q : ℂ}, q ≠ 0 → ‖q‖ ≤ 1 / 2 → ‖c k‖ ≤ ‖q‖ * B := fun {q} hq0 hq2 ↦ by
      have hq1 : ‖q‖ < 1 := hq2.trans_lt (by norm_num)
      have hsum0 := hz hq1
      rw [diskSum, ← (hD hq1).of_norm.sum_add_tsum_nat_add (k + 1), Finset.sum_range_succ,
        Finset.sum_eq_zero (fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul]),
        zero_add] at hsum0
      have htail : (∑' j : ℕ, c (j + (k + 1)) * q ^ (j + (k + 1))) =
          q ^ k * (q * ∑' j : ℕ, c (j + (k + 1)) * q ^ j) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        exact tsum_congr fun j ↦ by rw [pow_add q j (k + 1), pow_succ q k]; ring
      rw [htail] at hsum0
      have hcancel : c k = -(q * ∑' j : ℕ, c (j + (k + 1)) * q ^ j) :=
        mul_right_cancel₀ (pow_ne_zero k hq0) (by linear_combination hsum0)
      have hle : ∀ j : ℕ, ‖c (j + (k + 1)) * q ^ j‖ ≤ ‖c (j + (k + 1))‖ * (1 / 2 : ℝ) ^ j :=
        fun j ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) hq2 j) (norm_nonneg _)
      have hs_t := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hs_half
      rw [hcancel, norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_tsum_le_tsum_norm hs_t).trans (hs_t.tsum_le_tsum hle hs_half)) (norm_nonneg q)
    by_contra hne
    have hpos : 0 < ‖c k‖ := norm_pos_iff.mpr hne
    obtain ⟨N, hN⟩ := exists_nat_gt (B / ‖c k‖)
    let q : ℂ := ((N + 2 : ℕ) : ℂ)⁻¹
    have hq0 : q ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (N + 1)))
    have hq_norm : ‖q‖ = 1 / ((N + 2 : ℕ) : ℝ) := by
      simp only [q, norm_inv, Complex.norm_natCast, one_div]
    have hq2 : ‖q‖ ≤ 1 / 2 := by
      rw [hq_norm]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.le_add_left 2 N)
    have hb := hbound hq0 hq2
    rw [hq_norm] at hb
    have hN2_pos : (0 : ℝ) < (N + 2 : ℕ) := by positivity
    have hmul1 : ((N + 2 : ℕ) : ℝ) * ‖c k‖ ≤ B := by
      have := mul_le_mul_of_nonneg_left hb hN2_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hN2_pos.ne', one_mul] at this
    have hmul2 : B < (N : ℝ) * ‖c k‖ := (div_lt_iff₀ hpos).mp hN
    have hN_lt : (N : ℝ) < ((N + 2 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith

/-- Formal Bell-polynomial identity for `formalUchimuraM`: for every `1 ≤ m`, `formalUchimuraM m`
equals the $m$-th complete exponential Bell polynomial evaluated at the divisor-sum power series
`s_0, s_1, ..., s_{m-1}` in `PowerSeries ℚ`. -/
theorem formalUchimuraM_eq_completeBellPoly {m : ℕ} (hm : 1 ≤ m) :
    formalUchimuraM m =
      MvPolynomial.aeval (fun i : Fin m ↦ (TauCeti.divisorSumSeries i.val : PowerSeries ℚ))
        (completeBellMvPoly m) := by
  have hs_div : ∀ k : ℕ, OnDisk (TauCeti.divisorSumSeries k : PowerSeries ℚ) := fun k q hq ↦ by
    rw [← summable_nat_add_iff 1]
    refine (summable_uchimuraK_term k hq (c := 1) (by simpa using hq)).norm.congr fun n ↦ ?_
    rw [TauCeti.coeff_divisorSumSeries, Rat.cast_natCast, generalizedDivisorSum_natCast_one]
  have hev_div : ∀ (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1),
      diskSum q (TauCeti.divisorSumSeries k : PowerSeries ℚ) = uchimuraK (k + 1) 1 q :=
    fun k q hq ↦ by
      rw [diskSum, (hs_div k hq).of_norm.tsum_eq_zero_add, TauCeti.coeff_divisorSumSeries,
        ArithmeticFunction.map_zero, Nat.cast_zero, Rat.cast_zero, zero_mul, zero_add,
        uchimuraK_succ]
      exact tsum_congr fun n ↦ by
        rw [TauCeti.coeff_divisorSumSeries, Rat.cast_natCast, generalizedDivisorSum_natCast_one]
  have hs_M : OnDisk (formalUchimuraM m) := fun q hq ↦ by
    rw [← summable_nat_add_iff 1]
    refine (uchimuraM_distincts_summable_and_eq m 1 hq (by simpa using hq)).1.congr
      fun n ↦ ?_
    congr 2; rw [coeff_formalUchimuraM, ite_eq_right (Nat.succ_ne_zero n)]; push_cast; simp
  have hev_M : ∀ {q : ℂ} (hq : ‖q‖ < 1),
      diskSum q (formalUchimuraM m) = uchimuraM m 1 q := fun {q} hq ↦ by
    rw [diskSum, (hs_M hq).of_norm.tsum_eq_zero_add, coeff_formalUchimuraM, ite_eq_left rfl,
      Rat.cast_zero, zero_mul, zero_add,
      uchimuraM_eq_tsum_distincts m 1 hq (by simpa using hq)]
    refine tsum_congr fun n ↦ ?_
    congr 1; rw [coeff_formalUchimuraM, ite_eq_right (Nat.succ_ne_zero n)]; push_cast; simp
  let sDisk : ℕ → diskSubalgebra := fun k ↦ ⟨TauCeti.divisorSumSeries k, hs_div k⟩
  let BDisk : diskSubalgebra :=
    MvPolynomial.aeval (fun i : Fin m ↦ sDisk i.val) (completeBellMvPoly m)
  have hBDisk_val : BDisk.1 =
      MvPolynomial.aeval (fun i : Fin m ↦ (TauCeti.divisorSumSeries i.val : PowerSeries ℚ))
        (completeBellMvPoly m) :=
    MvPolynomial.comp_aeval_apply (f := fun i : Fin m ↦ sDisk i.val)
      diskSubalgebra.val (completeBellMvPoly m)
  have hdiff_zero : ∀ ⦃q : ℂ⦄, ‖q‖ < 1 → diskSum q (formalUchimuraM m - BDisk.1) = 0 := by
    intro q hq
    have hsub : diskSum q (formalUchimuraM m - BDisk.1) =
        diskSum q (formalUchimuraM m) - (diskEvalAlgHom hq) BDisk :=
      map_sub (diskEvalAlgHom hq) ⟨formalUchimuraM m, hs_M⟩ BDisk
    have hev_B : (diskEvalAlgHom hq) BDisk = uchimuraM m 1 q := by
      rw [MvPolynomial.comp_aeval_apply (f := fun i : Fin m ↦ sDisk i.val) (diskEvalAlgHom hq),
        uchimuraM_one_eq_completeBellPoly hm hq]
      congr 1; ext i; simp only [MvPolynomial.aeval_X]; exact hev_div i.val hq
    rw [hsub, hev_M hq, hev_B, sub_self]
  rw [← hBDisk_val]
  exact sub_eq_zero.mp (eq_zero_of_diskSum_eq_zero (diskSubalgebra.sub_mem hs_M BDisk.2) hdiff_zero)

end DiskBridge

/-- Counterexample showing that the extra $c^{s(\pi)}$ factor in the displayed formula for the
coefficient $C_m(n)$ of $q^n$ in Uchimura's parameter-free series $M_m(q)$ disagrees with
$C_1(1) = d(1) = 1$ at $c = 2, m = 1, n = 1$. -/
theorem uchimura_coeff_extra_param_counterexample :
    (∑ p ∈ distincts 1,
        (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ 1 *
          (2 : ℂ) ^ p.smallestPart = 2) ∧
      (((1 : ℕ).divisors.card : ℂ) = 1) ∧
      (∑ p ∈ distincts 1,
          (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ 1 *
            (2 : ℂ) ^ p.smallestPart ≠ ((1 : ℕ).divisors.card : ℂ)) := by
  have hdist : distincts 1 = {indiscrete 1} := by
    ext p; simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim p (indiscrete 1), fun h ↦ by
      rw [h, indiscrete_parts one_ne_zero]; exact Multiset.nodup_singleton 1⟩
  have hlhs : ∑ p ∈ distincts 1,
      (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ 1 * (2 : ℂ) ^ p.smallestPart = 2 := by
    rw [hdist, Finset.sum_singleton, indiscrete_parts one_ne_zero, Multiset.card_singleton,
      smallestPart_indiscrete]; norm_num
  exact ⟨hlhs, by simp, by rw [hlhs]; simp⟩

/-! ### Section 3: Dilcher's $C_1, C_2, C_3, C_4$ Formulas and $p^{(2)}(n)$ -/

private lemma coeff_mul_of_constantCoeff_zero {R : Type*} [CommSemiring R] {f₁ f₂ : PowerSeries R}
    (h₁ : PowerSeries.constantCoeff f₁ = 0) (h₂ : PowerSeries.constantCoeff f₂ = 0) (n : ℕ) :
    PowerSeries.coeff n (f₁ * f₂) =
      ∑ j ∈ Finset.Icc 1 (n - 1), PowerSeries.coeff j f₁ * PowerSeries.coeff (n - j) f₂ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h₁ h₂
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases n with _ | _ | m
  · simp [h₁]
  · simp [Finset.sum_range_succ, h₁, h₂]
  · symm
    refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_Icc.mp hj).2; omega)) fun j hj hnot ↦ ?_
    rw [Finset.mem_range] at hj; rw [Finset.mem_Icc, not_and_or] at hnot
    rcases hnot with hj0 | hjm
    · obtain rfl : j = 0 := by omega
      simp [h₁]
    · rw [show m + 2 - j = 0 by omega, h₂, mul_zero]

private lemma coeff_finProd_eq_antidiagonalTuple {R : Type*} [CommSemiring R] :
    ∀ (r : ℕ) (F : Fin r → PowerSeries R) (n : ℕ),
      PowerSeries.coeff n (∏ i : Fin r, F i) =
        ∑ j ∈ Finset.Nat.antidiagonalTuple r n, ∏ i : Fin r, PowerSeries.coeff (j i) (F i)
  | 0, _, 0 => by simp
  | 0, _, _ + 1 => by simp
  | r + 1, F, n => by
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul]
    simp_rw [coeff_finProd_eq_antidiagonalTuple r (fun i ↦ F i.succ), Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun xy _ ↦ Fin.cons xy.1.1 xy.2) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, y⟩ hxy
      obtain ⟨hab, hy⟩ := Finset.mem_sigma.mp hxy
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [Finset.Nat.mem_antidiagonalTuple.mp hy, Finset.mem_antidiagonal.mp hab]
    · rintro ⟨⟨a₁, b₁⟩, y₁⟩ h₁ ⟨⟨a₂, b₂⟩, y₂⟩ h₂ heq
      obtain ⟨_, hy₁⟩ := Finset.mem_sigma.mp h₁
      obtain ⟨_, hy₂⟩ := Finset.mem_sigma.mp h₂
      have ha : a₁ = a₂ := by simpa using congrFun heq 0
      have hy : y₁ = y₂ := funext fun i ↦ by simpa using congrFun heq i.succ
      subst ha hy
      have hb : b₁ = b₂ := by
        dsimp only at hy₁ hy₂
        rw [← Finset.Nat.mem_antidiagonalTuple.mp hy₁, ← Finset.Nat.mem_antidiagonalTuple.mp hy₂]
      subst hb; rfl
    · intro j hj
      have hj_sum := Finset.Nat.mem_antidiagonalTuple.mp hj
      rw [Fin.sum_univ_succ] at hj_sum
      exact ⟨⟨(j 0, ∑ i : Fin r, j i.succ), Fin.tail j⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_antidiagonal.mpr hj_sum, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩,
        Fin.cons_self_tail j⟩
    · rintro ⟨⟨a, b⟩, y⟩ _; rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]

private lemma coeff_finProd_of_constantCoeff_zero {R : Type*} [CommSemiring R] {r : ℕ}
    (F : Fin r → PowerSeries R) (hF : ∀ i, PowerSeries.constantCoeff (F i) = 0) (n : ℕ) :
    PowerSeries.coeff n (∏ i : Fin r, F i) =
      ∑ j ∈ (Finset.Nat.antidiagonalTuple r n).filter (fun j ↦ ∀ i, 1 ≤ j i),
        ∏ i : Fin r, PowerSeries.coeff (j i) (F i) := by
  rw [coeff_finProd_eq_antidiagonalTuple]; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
  rw [Finset.mem_filter, not_and] at hnot
  have hex : ∃ i : Fin r, j i = 0 := by
    by_contra! hall; exact hnot hj fun i ↦ Nat.pos_of_ne_zero (hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i₀)
    (by rw [hi₀, PowerSeries.coeff_zero_eq_constantCoeff_apply, hF i₀])

/-- Dilcher's $C_1(n)$ identity at the formal power-series level: for every natural number `n`,
the coefficient of $X^n$ in `formalUchimuraM 1` equals $d(n)$. -/
theorem coeff_formalUchimuraM_one (n : ℕ) :
    PowerSeries.coeff n (formalUchimuraM 1) = (n.divisors.card : ℚ) := by
  have hps := congrArg (PowerSeries.coeff n)
    (formalUchimuraM_eq_completeBellPoly (m := 1) (by omega))
  rw [hps, completeBellMvPoly_one, MvPolynomial.aeval_X, Fin.val_zero,
    TauCeti.coeff_divisorSumSeries, ArithmeticFunction.sigma_zero_apply]

/-- Dilcher's $C_2(n)$ identity: for every natural number `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^2
  = \sigma_1(n) + \sum_{j=1}^{n-1} d(j) d(n - j).$$ -/
theorem sum_distincts_smallestPart_sq_eq_sigma_add_conv (n : ℕ) :
    ∑ p ∈ distincts n, (-1 : ℤ) ^ (p.parts.card - 1) * (p.smallestPart : ℤ) ^ 2 =
      (ArithmeticFunction.sigma 1 n : ℤ) +
        ∑ j ∈ Finset.Icc 1 (n - 1), (j.divisors.card : ℤ) * ((n - j).divisors.card : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · apply Int.cast_injective (α := ℚ)
    have hps := congrArg (PowerSeries.coeff n)
      (formalUchimuraM_eq_completeBellPoly (m := 2) (by omega))
    rw [coeff_formalUchimuraM, ite_eq_right hn.ne', completeBellMvPoly_two] at hps
    simp only [map_add, map_pow, MvPolynomial.aeval_X, Fin.val_zero, Fin.val_one] at hps
    rw [sq, coeff_mul_of_constantCoeff_zero (TauCeti.constantCoeff_divisorSumSeries 0)
      (TauCeti.constantCoeff_divisorSumSeries 0), TauCeti.coeff_divisorSumSeries] at hps
    simp only [TauCeti.coeff_divisorSumSeries, ArithmeticFunction.sigma_zero_apply] at hps
    push_cast; exact hps

/-- Dilcher's $C_3(n)$ identity: for every natural number `n`,
$$\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^3
  = \sigma_2(n) + 3 \sum_{j=1}^{n-1} d(j) \sigma_1(n - j)
    + \sum_{\substack{j_0 + j_1 + j_2 = n \\ j_0, j_1, j_2 \ge 1}} d(j_0) d(j_1) d(j_2).$$ -/
theorem sum_distincts_smallestPart_cube_eq (n : ℕ) :
    ∑ p ∈ distincts n, (-1 : ℤ) ^ (p.parts.card - 1) * (p.smallestPart : ℤ) ^ 3 =
      (ArithmeticFunction.sigma 2 n : ℤ) +
        3 * (∑ j ∈ Finset.Icc 1 (n - 1),
          (j.divisors.card : ℤ) * (ArithmeticFunction.sigma 1 (n - j) : ℤ)) +
        ∑ j ∈ (Finset.Nat.antidiagonalTuple 3 n).filter (fun j ↦ ∀ i, 1 ≤ j i),
          ∏ i : Fin 3, ((j i).divisors.card : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : (Finset.Nat.antidiagonalTuple 3 0).filter (fun j ↦ ∀ i, 1 ≤ j i) = ∅ := by
      rw [Finset.Nat.antidiagonalTuple_zero_right, Finset.filter_singleton,
        ite_eq_right (fun h ↦ by have := h 0; simp at this)]
    simp [hemp]
  · apply Int.cast_injective (α := ℚ)
    have hps := congrArg (PowerSeries.coeff n)
      (formalUchimuraM_eq_completeBellPoly (m := 3) (by omega))
    rw [coeff_formalUchimuraM, ite_eq_right hn.ne', completeBellMvPoly_three] at hps
    simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, Fin.val_zero,
      Fin.val_one, Fin.val_two] at hps
    have h3 : (TauCeti.divisorSumSeries 0 : PowerSeries ℚ) ^ 3 =
        ∏ _ : Fin 3, (TauCeti.divisorSumSeries 0 : PowerSeries ℚ) := by simp
    have hmul2 : (3 : PowerSeries ℚ) * TauCeti.divisorSumSeries 0 * TauCeti.divisorSumSeries 1 =
        PowerSeries.C 3 * (TauCeti.divisorSumSeries 0 * TauCeti.divisorSumSeries 1) := by
      rw [← map_ofNat PowerSeries.C 3, mul_assoc]
    rw [hmul2, PowerSeries.coeff_C_mul, coeff_mul_of_constantCoeff_zero
      (TauCeti.constantCoeff_divisorSumSeries 0) (TauCeti.constantCoeff_divisorSumSeries 1),
      h3, coeff_finProd_of_constantCoeff_zero _
        (fun _ ↦ TauCeti.constantCoeff_divisorSumSeries 0)] at hps
    simp only [TauCeti.coeff_divisorSumSeries, ArithmeticFunction.sigma_zero_apply] at hps
    push_cast; exact hps

/-- Dilcher's $C_4(n)$ identity: for every natural number `n`,
$$\begin{aligned}
\sum_{\pi \in \mathcal{D}(n)} (-1)^{\#(\pi) - 1} s(\pi)^4
  &= \sigma_3(n) + 3 \sum_{j=1}^{n-1} \sigma_1(j) \sigma_1(n - j)
     + 4 \sum_{j=1}^{n-1} d(j) \sigma_2(n - j) \\
  &\quad + 6 \sum_{\substack{j_0 + j_1 + j_2 = n \\ j_0, j_1, j_2 \ge 1}}
     d(j_0) d(j_1) \sigma_1(j_2)
     + \sum_{\substack{j_0 + \dots + j_3 = n \\ j_0, \dots, j_3 \ge 1}}
       \prod_{i=0}^3 d(j_i).
\end{aligned}$$ -/
theorem sum_distincts_smallestPart_fourth_eq (n : ℕ) :
    ∑ p ∈ distincts n, (-1 : ℤ) ^ (p.parts.card - 1) * (p.smallestPart : ℤ) ^ 4 =
      (ArithmeticFunction.sigma 3 n : ℤ) +
        3 * (∑ j ∈ Finset.Icc 1 (n - 1),
          (ArithmeticFunction.sigma 1 j : ℤ) * (ArithmeticFunction.sigma 1 (n - j) : ℤ)) +
        4 * (∑ j ∈ Finset.Icc 1 (n - 1),
          (j.divisors.card : ℤ) * (ArithmeticFunction.sigma 2 (n - j) : ℤ)) +
        6 * (∑ j ∈ (Finset.Nat.antidiagonalTuple 3 n).filter (fun j ↦ ∀ i, 1 ≤ j i),
          ((j 0).divisors.card : ℤ) * ((j 1).divisors.card : ℤ) *
            (ArithmeticFunction.sigma 1 (j 2) : ℤ)) +
        ∑ j ∈ (Finset.Nat.antidiagonalTuple 4 n).filter (fun j ↦ ∀ i, 1 ≤ j i),
          ∏ i : Fin 4, ((j i).divisors.card : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp3 : (Finset.Nat.antidiagonalTuple 3 0).filter (fun j ↦ ∀ i, 1 ≤ j i) = ∅ := by
      rw [Finset.Nat.antidiagonalTuple_zero_right, Finset.filter_singleton,
        ite_eq_right (fun h ↦ by have := h 0; simp at this)]
    have hemp4 : (Finset.Nat.antidiagonalTuple 4 0).filter (fun j ↦ ∀ i, 1 ≤ j i) = ∅ := by
      rw [Finset.Nat.antidiagonalTuple_zero_right, Finset.filter_singleton,
        ite_eq_right (fun h ↦ by have := h 0; simp at this)]
    simp [hemp3, hemp4]
  · apply Int.cast_injective (α := ℚ)
    have hps := congrArg (PowerSeries.coeff n)
      (formalUchimuraM_eq_completeBellPoly (m := 4) (by omega))
    rw [coeff_formalUchimuraM, ite_eq_right hn.ne', completeBellMvPoly_four] at hps
    simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, Fin.val_zero,
      Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl] at hps
    have ht1 : (3 : PowerSeries ℚ) * (TauCeti.divisorSumSeries 1) ^ 2 =
        PowerSeries.C 3 * (TauCeti.divisorSumSeries 1 * TauCeti.divisorSumSeries 1) := by
      rw [← map_ofNat PowerSeries.C 3, sq]
    have ht2 : (4 : PowerSeries ℚ) * TauCeti.divisorSumSeries 0 * TauCeti.divisorSumSeries 2 =
        PowerSeries.C 4 * (TauCeti.divisorSumSeries 0 * TauCeti.divisorSumSeries 2) := by
      rw [← map_ofNat PowerSeries.C 4, mul_assoc]
    let F3 : Fin 3 → PowerSeries ℚ :=
      ![TauCeti.divisorSumSeries 0, TauCeti.divisorSumSeries 0, TauCeti.divisorSumSeries 1]
    have ht3 :
        (6 : PowerSeries ℚ) * (TauCeti.divisorSumSeries 0) ^ 2 * TauCeti.divisorSumSeries 1 =
          PowerSeries.C 6 * ∏ i : Fin 3, F3 i := by
      rw [← map_ofNat PowerSeries.C 6, Fin.prod_univ_three]; dsimp [F3]; rw [sq]; ring
    have ht4 : (TauCeti.divisorSumSeries 0 : PowerSeries ℚ) ^ 4 =
        ∏ _ : Fin 4, (TauCeti.divisorSumSeries 0 : PowerSeries ℚ) := by simp
    have hF3_zero : ∀ i : Fin 3, PowerSeries.constantCoeff (F3 i) = 0 := fun i ↦ by
      fin_cases i <;> simp [F3, TauCeti.constantCoeff_divisorSumSeries]
    rw [ht1, ht2, ht3, ht4, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul,
      coeff_mul_of_constantCoeff_zero (TauCeti.constantCoeff_divisorSumSeries 1)
        (TauCeti.constantCoeff_divisorSumSeries 1),
      coeff_mul_of_constantCoeff_zero (TauCeti.constantCoeff_divisorSumSeries 0)
        (TauCeti.constantCoeff_divisorSumSeries 2),
      coeff_finProd_of_constantCoeff_zero F3 hF3_zero,
      coeff_finProd_of_constantCoeff_zero _
        (fun _ ↦ TauCeti.constantCoeff_divisorSumSeries 0)] at hps
    have hF3_eval : ∀ j : Fin 3 → ℕ, (∏ i : Fin 3, PowerSeries.coeff (j i) (F3 i)) =
        ((j 0).divisors.card : ℚ) * ((j 1).divisors.card : ℚ) *
          (ArithmeticFunction.sigma 1 (j 2) : ℚ) := fun j ↦ by
      rw [Fin.prod_univ_three]; dsimp [F3]
      simp [ArithmeticFunction.sigma_zero_apply, mul_assoc]
    simp_rw [hF3_eval] at hps
    simp only [TauCeti.coeff_divisorSumSeries, ArithmeticFunction.sigma_zero_apply] at hps
    push_cast; exact hps

/-- Division-free `ℤ` identity for twice the number of partitions of `n` with exactly two distinct
part sizes:
$$2 p^{(2)}(n) = \sum_{j=1}^{n-1} d(j) d(n - j) + d(n) - \sigma_1(n).$$ -/
theorem two_mul_card_distinctPartSizes_two_eq (n : ℕ) :
    2 * ((distinctPartSizes n 2).card : ℤ) =
      (∑ j ∈ Finset.Icc 1 (n - 1),
          (j.divisors.card : ℤ) * ((n - j).divisors.card : ℤ)) +
        (n.divisors.card : ℤ) - (ArithmeticFunction.sigma 1 n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : distinctPartSizes 0 2 = ∅ := by ext p; simp [distinctPartSizes_def]
    simp [hemp]
  · linarith [sum_distincts_smallestPart_sq_eq hn,
      sum_distincts_smallestPart_sq_eq_sigma_add_conv n]

/-- Divisor-convolution formula for the number $p^{(2)}(n)$ of partitions of `n` with exactly two
distinct part sizes over `ℚ`:
$$p^{(2)}(n) = \frac{1}{2}\left(\sum_{j=1}^{n-1} d(j) d(n - j) + d(n) - \sigma_1(n)\right).$$ -/
theorem card_distinctPartSizes_two_eq_half_divisor_conv (n : ℕ) :
    ((distinctPartSizes n 2).card : ℚ) =
      (1 / 2 : ℚ) *
        ((∑ j ∈ Finset.Icc 1 (n - 1),
            (j.divisors.card : ℚ) * ((n - j).divisors.card : ℚ)) +
          (n.divisors.card : ℚ) - (ArithmeticFunction.sigma 1 n : ℚ)) := by
  have h := congrArg (Int.cast (R := ℚ)) (two_mul_card_distinctPartSizes_two_eq n)
  push_cast at h; linarith

/-- Concrete evaluation witness at $n = 6$: there are $6$ partitions of $6$ with exactly two
distinct part sizes ($5+1$, $4+2$, $4+1+1$, $3+1+1+1$, $2+2+1+1$, $2+1+1+1+1$). -/
theorem card_distinctPartSizes_two_six : (distinctPartSizes 6 2).card = 6 := by
  have h := two_mul_card_distinctPartSizes_two_eq 6
  have hrhs :
      (∑ j ∈ Finset.Icc 1 (6 - 1), (j.divisors.card : ℤ) * ((6 - j).divisors.card : ℤ)) +
        ((6 : ℕ).divisors.card : ℤ) - (ArithmeticFunction.sigma 1 6 : ℤ) = 12 := by
    rw [ArithmeticFunction.sigma_apply]; decide
  rw [hrhs] at h; omega

end Papers.arxiv_2210_03457
