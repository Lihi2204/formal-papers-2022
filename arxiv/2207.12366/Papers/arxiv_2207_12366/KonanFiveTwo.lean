module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Papers.arxiv_2207_12366.Basic
public import Papers.arxiv_2207_12366.OverpartitionBridge
public import Papers.arxiv_2207_12366.BivariateSeries
public import Papers.arxiv_2207_12366.AlladiAndrewsBerkovichDefs
public import Papers.arxiv_2207_12366.AlladiAndrewsBerkovichCode
public import Papers.arxiv_2207_12366.AlladiAndrewsBerkovich
public import Papers.arxiv_2207_12366.KonanFiveTwoDefs
public import Papers.arxiv_2207_12366.KonanFiveTwoPeel
public import Papers.arxiv_2207_12366.KonanFiveTwoForward
public import Papers.arxiv_2207_12366.KonanFiveTwoTriples

/-!
# Konan's `(5, 2)` Companion Overpartition Identity (Theorem 5.4)

Complete unconditional formalization of Section 5 (Theorem 5.4, lines 441–456) of Isaac Konan,
*The arithmetical combinatorics of $k,l$-regular partitions*, `arXiv:2207.12366`
(`main.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_12366.codeEquivKonan`: explicit bijection between `IsAABCode n` and
  `konanFiveTwoOverpartitions n`.
- `Papers.arxiv_2207_12366.aabEquivKonanFiveTwo`: explicit cut-insertion bijection between
  repaired Alladi–Andrews–Berkovich pairs `aabPairs n` and `konanFiveTwoOverpartitions n`.
- `Papers.arxiv_2207_12366.konanFiveTwoSeries`: ordinary generating series of
  `konanFiveTwoOverpartitions n` over any semiring `R`.
- `Papers.arxiv_2207_12366.card_regularPartitions_five_two_eq_konan`: repaired Theorem 5.4
  equinumerosity `(regularPartitions n 5 2).card = (konanFiveTwoOverpartitions n).card`.
- `Papers.arxiv_2207_12366.regularPartitionsSeries_five_two_eq_konanFiveTwoSeries`:
  generating-series equality `regularPartitionsSeries R 5 2 = konanFiveTwoSeries R`.
- `Papers.arxiv_2207_12366.konan_five_two_witness_ten`,
  `Papers.arxiv_2207_12366.konan_five_two_witness_fifteen`: explicit non-vacuity and
  cut-insertion evaluation witnesses at `n = 10` and `n = 15`.

## Source correspondence

- Section 5 (`lines 439–456`): Theorem 5.4 companion identity to `\label{theo:AAB}` via the
  cut-insertion bijection between `(μ, ν) ∈ aabPairs n` and `konanFiveTwoOverpartitions n`.

## Formalization Notes

See `README.md#formalization-notes` and `KonanFiveTwoDefs`: the verbatim statement without
head-triggering on lines 446–451 fails at `n = 10` (`konan_five_two_verbatim_false_at_ten`).
-/

public section

namespace Papers.arxiv_2207_12366

open Nat (Partition)
open Nat.Partition
open PowerSeries (X)
open scoped PowerSeries

/-! ### Backward & Roundtrip Equivalence `IsAABCode n ≃ konanFiveTwoOverpartitions n` -/

private theorem mem_mergeTier_left {a : ℕ × Fin 10} :
    ∀ {l₁ : List (ℕ × Fin 10)} {l₂ : List ℕ}, a ∈ l₁ → a ∈ mergeTier l₁ l₂
  | [], _, ha => by cases ha
  | x :: xs, [], ha => by rw [mergeTier_nil_right]; exact ha
  | x :: xs, d :: ds, ha => by
    rw [mergeTier_cons_cons]; split_ifs
    · exact (List.mem_cons.mp ha).elim (· ▸ List.mem_cons_self)
        fun ha' ↦ List.mem_cons_of_mem x (mem_mergeTier_left ha')
    · exact List.mem_append_right _ (mem_mergeTier_left ha)
termination_by l₁ l₂ => l₁.length + l₂.length

private theorem takeWhile_zeros_append (l₁ : List ℕ) (hz : ∀ z ∈ l₁, z = 0)
    {l₂ : List ℕ} (hpos : ∀ d ∈ l₂, 1 ≤ d) :
    (l₁ ++ l₂).takeWhile (· == 0) = l₁ := by
  induction l₁ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons d _ =>
      have hd1 : d ≠ 0 := by have := hpos d List.mem_cons_self; omega
      simp [beq_false_of_ne hd1]
  | cons z zs ih =>
    have hz0 := hz z List.mem_cons_self
    simp only [List.cons_append, List.takeWhile, hz0, BEq.rfl]
    exact congrArg (0 :: ·) (ih fun u hu ↦ hz u (List.mem_cons_of_mem z hu))

private theorem dropWhile_zeros_append (l₁ : List ℕ) (hz : ∀ z ∈ l₁, z = 0)
    {l₂ : List ℕ} (hpos : ∀ d ∈ l₂, 1 ≤ d) :
    (l₁ ++ l₂).dropWhile (· == 0) = l₂ := by
  induction l₁ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons d _ =>
      have hd1 : d ≠ 0 := by have := hpos d List.mem_cons_self; omega
      simp [beq_false_of_ne hd1]
  | cons z zs ih =>
    have hz0 := hz z List.mem_cons_self
    simp only [List.cons_append, List.dropWhile, hz0, BEq.rfl]
    exact ih fun u hu ↦ hz u (List.mem_cons_of_mem z hu)

private theorem konanToCodeList_props {n : ℕ}
    (x : {x : Partition n × Finset ℕ // IsDistinctOverpartition x})
    (hx : IsKonanFiveTwoOverpartition x.1) :
    let kt := (distinctOverpartEquivList n x).1.map toAABLevelColor
    let km := konanKtToMs 1 kt
    IsAABCode n (konanToCodeList km) ∧ codeToKonanList (konanToCodeList km) = km := by
  intro kt km
  have hkt_prop := (isKonanFiveTwoOverpartition_iff_distinct_levelStep x).mp hx
  have hkt_val : ∀ u ∈ kt, if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1 := fun u hu ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    exact (ofAABLevelColor_toAABLevelColor ((distinctOverpartEquivList n x).2.2.1 a ha)
      (hkt_prop.1 a ha)).1
  have hkt_inv : ∀ u ∈ kt, 1 ≤ u.1 ∧ ((u.2.1 = 0 ∨ u.2.1 = 1) → 2 ≤ u.1) := fun u hu ↦ by
    have hv := hkt_val u hu
    refine ⟨by split_ifs at hv <;> omega, fun h01 ↦ ?_⟩
    have hnp : aabIsPrimary u.2 = false := by
      rcases u with ⟨_, ⟨ut, _⟩⟩; dsimp only at h01 ⊢
      rcases h01 with rfl | rfl <;> simp [aabIsPrimary_def]
    simpa only [hnp, Bool.false_eq_true, ↓reduceIte] using hv
  have hkm_ch : km.IsChain konanMsStep := konanKtToMs_isChain 1 hkt_prop.2.1 hkt_inv
  have hkm_pos : ∀ a ∈ km, (a.2.1 = 0 ∨ a.2.1 = 1) → 1 ≤ a.1 :=
    konanKtToMs_small_col_ge_one 1 hkt_prop.2.1 hkt_inv
  have hkm_head : match km.head? with
      | some a => a.1 = 0 → aabIsPrimary a.2 = true | none => True := by
    cases hkt : kt with
    | nil => simp [km, hkt, konanKtToMs_nil]
    | cons u rest =>
      have hu := hkt_val u (hkt ▸ List.mem_cons_self)
      simp only [km, hkt, konanKtToMs_cons, List.head?_cons]
      intro hu0; split_ifs at hu with hp
      · exact hp
      · omega
  have hkm_kt : konanMsToKt 1 km = kt := konanMsToKt_ktToMs 1 hkt_prop.2.1 hkt_inv
  have hkm_sum_n : msWt km + 5 * tri km.length = n := by
    have hsm := sum_ofAABLevelColor_konanMsToKt 0 km hkm_pos
    have hpl_back : kt.map ofAABLevelColor = (distinctOverpartEquivList n x).1 := by
      dsimp only [kt]; rw [List.map_map]
      conv_rhs => rw [← List.map_id (distinctOverpartEquivList n x).1]
      exact List.map_congr_left fun a ha ↦
        (ofAABLevelColor_toAABLevelColor ((distinctOverpartEquivList n x).2.2.1 a ha)
          (hkt_prop.1 a ha)).2
    have hpl_sum : ((distinctOverpartEquivList n x).1.map Prod.fst).sum = n :=
      (distinctOverpartEquivList n x).2.2.2
    rw [← hpl_back, ← hkm_kt, List.map_map] at hpl_sum
    dsimp only [Function.comp_def] at hpl_sum
    simpa only [mul_zero, zero_mul, add_zero] using hsm.symm.trans hpl_sum
  have hkt_no := toAABLevelColor_triple_mem x hkt_prop.1 hkt_prop.2.2.1 hkt_prop.2.2.2.1
    hkt_prop.2.2.2.2
  cases hkm : km with
  | nil =>
    rw [hkm] at hkm_sum_n
    simp only [konanToCodeList_nil, codeToKonanList_def, List.takeWhile_nil, List.dropWhile_nil,
      ↓reduceIte, mergeTier_nil_left, List.flatMap_nil]
    refine ⟨(isAABCode_def n ([], [])).mpr
      ⟨.nil, trivial, .nil, (fun _ _ hx ↦ by cases hx), ?_⟩, trivial⟩
    simpa [pairLen_def, dsLen_def, pairWt_def, dsWt_def, add_comm] using hkm_sum_n
  | cons a rest =>
    by_cases ha3 : a.1 = 0 ∧ a.2.1 = 3
    · have ha_eq : a = (0, ⟨3, by decide⟩) := Prod.ext ha3.1 (Fin.ext ha3.2)
      have hc_al : ((0, ⟨3, by decide⟩) :: rest).IsChain konanMsStep := ha_eq ▸ hkm ▸ hkm_ch
      obtain ⟨hz0, hrest_eq, hzr_drop, hzr_ch, hzr_03, hzr_ne2, hzr_ne42⟩ :=
        peelZeroBlocks_chain_props rest (0, ⟨3, by decide⟩) (Or.inl rfl) hc_al
      let zr := peelZeroBlocks rest
      have hdrop_km : zr.2 = km.drop (1 + 2 * zr.1.length) := by
        rw [hkm, show 1 + 2 * zr.1.length = (2 * zr.1.length) + 1 by omega, List.drop_succ_cons]
        exact hzr_drop
      have hzr_pos : ∀ b ∈ zr.2, (b.2.1 = 0 ∨ b.2.1 = 1) → 1 ≤ b.1 :=
        fun b hb ↦ hkm_pos b (List.mem_of_mem_drop (hdrop_km ▸ hb))
      obtain ⟨hzr_89, hzr_342⟩ := kt_avoid_drop (1 + 2 * zr.1.length) km kt
        hkm_kt.symm zr.2 hdrop_km hkt_no.1 hkt_no.2.1 hkt_no.2.2
      have hzr_no042 := no_zero42_of_chain zr.2 hzr_ch hzr_pos hzr_ne2 hzr_ne42
        fun j hj ⟨h3, h4, h2⟩ ↦ hzr_342 j hj
          ⟨by omega, h3, by rw [h4], by rw [h4], by rw [h2], by rw [h2]⟩
      have hzr_nbt : NoBadTriple zr.2 := noBadTriple_of_conditions zr.2 hzr_no042 hzr_89
        fun j hj ⟨_, h3, h1b, h2b, h1c, h2c⟩ ↦ hzr_342 j hj ⟨by omega, h3, h1b, h2b, h1c, h2c⟩
      obtain ⟨hpr1, hpr2, hpr_pos, _, hpr_mt⟩ := peelRest_props hzr_ch hzr_nbt
      let pr := peelRest zr.2
      have hcode_eq : konanToCodeList (a :: rest) = (a :: pr.1, zr.1 ++ pr.2) := by
        rw [konanToCodeList_cons, ite_eq_left ha3]
      rw [hcode_eq]
      have hms_03 : ∀ b ∈ pr.1, msStep (0, ⟨3, by decide⟩) b := fun b hb ↦ by
        have hmem_mt : b ∈ mergeTier pr.1 pr.2 := mem_mergeTier_left hb
        rw [hpr_mt] at hmem_mt
        exact msStep_03_of_zr2 zr.2 hzr_ch hzr_no042 hzr_03 b hmem_mt
      have hms_pw : (a :: pr.1).Pairwise msStep :=
        List.pairwise_cons.mpr ⟨fun b hb ↦ ha_eq ▸ hms_03 b hb, hpr1⟩
      have hds_pw : (zr.1 ++ pr.2).Pairwise (· ≤ ·) :=
        List.pairwise_append.mpr ⟨List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦ by
          rw [hz0 _ (List.getElem_mem hi), hz0 _ (List.getElem_mem hj)], hpr2,
          fun z hz _ _ ↦ by rw [hz0 z hz]; exact Nat.zero_le _⟩
      have hds_sum0 : zr.1.sum = 0 := List.sum_eq_zero_iff.mpr hz0
      have ⟨hlen_z, hwt_z⟩ := len_wt_zeros_flatMap_blockOf zr.1 hz0
      have hlen_km : km.length = pairLen (a :: pr.1, zr.1 ++ pr.2) := by
        rw [hkm, List.length_cons, hrest_eq, List.length_append, hlen_z, ← hpr_mt, mergeTier_length]
        simp only [pairLen_def, dsLen_def, List.length_cons, List.length_append]; ring
      have hwt_km : msWt km = pairWt (a :: pr.1, zr.1 ++ pr.2) := by
        rw [hkm, msWt_cons, hrest_eq, msWt_append, hwt_z, zero_add, ← hpr_mt, msWt_mergeTier]
        simp only [pairWt_def, dsWt_def, msWt_cons, List.sum_append, hds_sum0, zero_add]; ring
      refine ⟨(isAABCode_def n _).mpr ⟨hms_pw, by simp [ha_eq, aabIsPrimary_def], hds_pw,
        fun hne ↦ absurd (by simp [ha_eq]) hne, by rw [← hlen_km, ← hwt_km, add_comm, hkm_sum_n]⟩,
        ?_⟩
      have htw : (zr.1 ++ pr.2).takeWhile (· == 0) = zr.1 :=
        takeWhile_zeros_append zr.1 hz0 hpr_pos
      have hdw : (zr.1 ++ pr.2).dropWhile (· == 0) = pr.2 :=
        dropWhile_zeros_append zr.1 hz0 hpr_pos
      rw [codeToKonanList_def]; dsimp only; rw [htw, hdw]
      by_cases hznil : zr.1 = []
      · rw [ite_eq_left hznil]
        have hmt_step : mergeTier (a :: pr.1) pr.2 = a :: mergeTier pr.1 pr.2 := by
          cases hpr2 : pr.2 with
          | nil => simp [mergeTier_nil_right]
          | cons d _ =>
            have hd1 := hpr_pos d (hpr2 ▸ List.mem_cons_self)
            have hlt : atomRank a < dsRank d := by
              rw [ha_eq, atomRank_def, dsRank_def]; dsimp; omega
            rw [mergeTier_cons_cons, ite_eq_left hlt]
        rw [hmt_step, hpr_mt]
        refine congrArg (a :: ·) ?_
        conv_rhs => rw [hrest_eq]
        rw [hznil, List.flatMap_nil, List.nil_append]
      · rw [ite_eq_right hznil, hpr_mt]
        exact congrArg (a :: ·) hrest_eq.symm
    · have ha_head : a.1 = 0 → aabIsPrimary a.2 = true := by
        have := hkm_head; rw [hkm, List.head?_cons] at this; exact this
      have ha_ne4 : a ≠ (0, ⟨4, by decide⟩) := fun h4 ↦ by
        have := ha_head (congrArg Prod.fst h4); rw [h4] at this; simp [aabIsPrimary_def] at this
      have hrest_drop : rest = km.drop 1 := by simp [hkm]
      have hrest_ch : rest.IsChain konanMsStep := by
        cases rest with
        | nil => exact .nil
        | cons _ _ => exact (List.isChain_cons_cons.mp (hkm ▸ hkm_ch)).2
      have hrest_pos : ∀ b ∈ rest, (b.2.1 = 0 ∨ b.2.1 = 1) → 1 ≤ b.1 :=
        fun b hb ↦ hkm_pos b (hkm ▸ List.mem_cons_of_mem a hb)
      have hrest_ne24 : ∀ c t', rest = c :: t' →
          c ≠ (0, ⟨2, by decide⟩) ∧ c ≠ (0, ⟨4, by decide⟩) := by
        intro c t' hct
        have hstep : konanMsStep a c := (List.isChain_cons_cons.mp (hct ▸ hkm ▸ hkm_ch)).1
        have hnot (c0 : Fin 10) (hc0 : c0.1 = 2 ∨ c0.1 = 4) : c ≠ (0, c0) := fun heq ↦ by
          rw [heq, konanMsStep_def] at hstep
          rcases hstep with hs | ⟨_, _, h7⟩ | ⟨heq1, h4, _⟩
          · rw [msStep_def] at hs
            rcases hs with hlt | ⟨hfst, hcol⟩
            · dsimp at hlt; omega
            · have hp := ha_head hfst
              simp only [hp, ↓reduceIte, Fin.le_def] at hcol
              have hne3 : a.2.1 ≠ 3 := fun h3 ↦ ha3 ⟨hfst, h3⟩
              rcases a with ⟨_, ⟨at', _⟩⟩; dsimp only at hp hcol hne3 hc0
              interval_cases at' <;> simp [aabIsPrimary_def] at hp <;> omega
          · dsimp at h7; omega
          · exact ha_ne4 (Prod.ext heq1 (Fin.ext h4))
        exact ⟨hnot ⟨2, by decide⟩ (Or.inl rfl), hnot ⟨4, by decide⟩ (Or.inr rfl)⟩
      have hrest_ne2 : ∀ t, rest ≠ (0, ⟨2, by decide⟩) :: t := fun t heq ↦
        (hrest_ne24 _ t heq).1 rfl
      have hrest_ne42 : ∀ t, rest ≠ (0, ⟨4, by decide⟩) :: (0, ⟨2, by decide⟩) :: t :=
        fun t heq ↦ (hrest_ne24 _ _ heq).2 rfl
      obtain ⟨hrest_89, hrest_342⟩ := kt_avoid_drop 1 km kt hkm_kt.symm rest hrest_drop
        hkt_no.1 hkt_no.2.1 hkt_no.2.2
      have hrest_no042 := no_zero42_of_chain rest hrest_ch hrest_pos hrest_ne2 hrest_ne42
        fun j hj ⟨h3, h4, h2⟩ ↦ hrest_342 j hj
          ⟨by omega, h3, by rw [h4], by rw [h4], by rw [h2], by rw [h2]⟩
      have hkm_no042 : ∀ j, ∀ hj : j + 1 < km.length,
          ¬ (km[j]'(by omega) = (0, ⟨4, by decide⟩) ∧ km[j + 1]'hj = (0, ⟨2, by decide⟩)) := by
        intro j hj ⟨h0, h1⟩
        cases j with
        | zero => simp only [hkm, List.getElem_cons_zero] at h0; exact ha_ne4 h0
        | succ j' =>
          simp only [hkm, List.length_cons, List.getElem_cons_succ] at hj h0 h1
          exact hrest_no042 j' (by omega) ⟨h0, h1⟩
      obtain ⟨hkm_89, hkm_342⟩ := kt_avoid_drop 0 km kt hkm_kt.symm km rfl
        hkt_no.1 hkt_no.2.1 hkt_no.2.2
      have hkm_nbt : NoBadTriple km := noBadTriple_of_conditions km hkm_no042 hkm_89
        fun j hj ⟨h1, h3, h1b, h2b, h1c, h2c⟩ ↦ hkm_342 j hj ⟨by omega, h3, h1b, h2b, h1c, h2c⟩
      obtain ⟨hpr1, hpr2, hpr_pos, hpr_bnd, hpr_mt⟩ := peelRest_props hkm_ch hkm_nbt
      have hcode_eq : konanToCodeList (a :: rest) = peelRest (a :: rest) := by
        rw [konanToCodeList_cons, ite_eq_right ha3]
      rw [hcode_eq, show peelRest (a :: rest) = peelRest km by rw [← hkm]]
      let pr := peelRest km
      have hhead_pr : match pr.1.head? with
          | some x => x.1 = 0 → aabIsPrimary x.2 = true | none => True := by
        cases hbh : isBlockHead km with
        | some d =>
          rw [hbh] at hpr_bnd
          cases hpr1_eq : pr.1 with
          | nil => trivial
          | cons x _ =>
            intro hx0
            have hd1 : 1 ≤ d := by
              rw [hkm] at hbh
              cases rest with
              | nil => rw [isBlockHead_singleton] at hbh; cases hbh
              | cons v _ =>
                rw [isBlockHead_cons_cons] at hbh; split_ifs at hbh
                · obtain rfl := Option.some.inj hbh; omega
                · obtain rfl := Option.some.inj hbh; omega
            have hlt := hpr_bnd.1 x (hpr1_eq ▸ List.mem_cons_self)
            rw [dsRank_def, atomRank_def] at hlt
            have hle8 : 8 ≤ x.2.1 := by
              by_contra hlt8; split_ifs at hlt <;> omega
            rcases x with ⟨_, ⟨xt, _⟩⟩; dsimp only at hle8 ⊢
            interval_cases xt <;> first | omega | simp [aabIsPrimary_def]
        | none =>
          rw [hbh, hkm, List.head?_cons] at hpr_bnd
          cases hpr1_eq : pr.1 with
          | nil => trivial
          | cons x _ =>
            have hxa : x = a := by
              have := hpr_bnd.1
              rw [show (peelRest (a :: rest)).1 = pr.1 by rw [← hkm], hpr1_eq,
                List.head?_cons] at this
              exact Option.some.inj this
            exact hxa ▸ ha_head
      have hlen_km : km.length = pairLen pr := by
        rw [← hpr_mt, mergeTier_length]; rfl
      have hwt_km : msWt km = pairWt pr := by
        rw [← hpr_mt, msWt_mergeTier]; rfl
      refine ⟨(isAABCode_def n pr).mpr ⟨hpr1, hhead_pr, hpr2, fun _ ↦ hpr_pos,
        by rw [← hlen_km, ← hwt_km, add_comm, hkm_sum_n]⟩, ?_⟩
      have htw0 : pr.2.takeWhile (· == 0) = [] := by
        cases hpr2_eq : pr.2 with
        | nil => simp
        | cons d _ =>
          have hd1 : d ≠ 0 := by have := hpr_pos d (hpr2_eq ▸ List.mem_cons_self); omega
          simp [beq_false_of_ne hd1]
      have hdw0 : pr.2.dropWhile (· == 0) = pr.2 := by
        cases hpr2_eq : pr.2 with
        | nil => simp
        | cons d _ =>
          have hd1 : d ≠ 0 := by have := hpr_pos d (hpr2_eq ▸ List.mem_cons_self); omega
          simp [beq_false_of_ne hd1]
      rw [codeToKonanList_def]; dsimp only; rw [htw0, ite_eq_left rfl, hdw0, hpr_mt, hkm]

private theorem peelZeroBlocks_zeros_append (zeros : List ℕ) (hz : ∀ z ∈ zeros, z = 0)
    (tail : List (ℕ × Fin 10)) (hp : peelZeroBlocks tail = ([], tail)) :
    peelZeroBlocks (zeros.flatMap blockOf ++ tail) = (zeros, tail) := by
  induction zeros with
  | nil => simpa using hp
  | cons z zs ih =>
    have hz0 := hz z List.mem_cons_self
    have ih' := ih fun u hu ↦ hz u (List.mem_cons_of_mem z hu)
    rw [List.flatMap_cons, hz0, blockOf_def]
    simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, List.cons_append, List.nil_append]
    rw [peelZeroBlocks_cons_cons, ite_eq_left ⟨rfl, rfl, rfl, rfl⟩, ih']

private theorem konanToCodeList_codeToKonanList {n : ℕ} {ms : List (ℕ × Fin 10)} {ds : List ℕ}
    (hc : IsAABCode n (ms, ds)) : konanToCodeList (codeToKonanList (ms, ds)) = (ms, ds) := by
  obtain ⟨hms, _, hds, hdpos, _⟩ := (isAABCode_def n (ms, ds)).mp hc
  obtain ⟨hsp, hz0, hdpos_pw, hdpos_ge⟩ := takeWhile_zero_props ds hds
  have hpeel_mt (ms' : List (ℕ × Fin 10)) (hms' : ms'.Pairwise msStep) :
      peelZeroBlocks (mergeTier ms' (ds.dropWhile (· == 0))) =
        ([], mergeTier ms' (ds.dropWhile (· == 0))) := by
    cases hmt : mergeTier ms' (ds.dropWhile (· == 0)) with
    | nil => rw [peelZeroBlocks_nil]
    | cons x t =>
      cases t with
      | nil => rw [peelZeroBlocks_singleton]
      | cons y t' =>
        rw [peelZeroBlocks_cons_cons]
        refine ite_eq_right fun ⟨h1, h2, h3, h4⟩ ↦ ?_
        have hx0 : (mergeTier ms' (ds.dropWhile (· == 0)))[0]'(by rw [hmt]; simp) = x := by
          simp [hmt]
        have hy1 : (mergeTier ms' (ds.dropWhile (· == 0)))[1]'(by rw [hmt]; simp) = y := by
          simp [hmt]
        exact not_zero42_in_mergeTier_aux _ ms' (ds.dropWhile (· == 0)) 0 le_rfl hms' hdpos_ge
          (by rw [hmt]; simp)
          ⟨hx0.trans (Prod.ext h1 (Fin.ext h2)), hy1.trans (Prod.ext h3 (Fin.ext h4))⟩
  rw [codeToKonanList_def]; dsimp only
  by_cases hz : ds.takeWhile (· == 0) = []
  · rw [ite_eq_left hz]
    have hdp : ds.dropWhile (· == 0) = ds := by simpa [hz] using hsp
    rw [hdp]
    have hd1 : ∀ d ∈ ds, 1 ≤ d := fun d hd ↦ hdpos_ge d (hdp.symm ▸ hd)
    by_cases hms3 : ms.head? = some (0, ⟨3, by decide⟩)
    · cases ms with
      | nil => simp at hms3
      | cons a msTail =>
        simp only [List.head?_cons, Option.some.injEq] at hms3; subst hms3
        have hmt_eq : mergeTier ((0, ⟨3, by decide⟩) :: msTail) ds =
            (0, ⟨3, by decide⟩) :: mergeTier msTail ds := by
          cases hds_eq : ds with
          | nil => simp [mergeTier_nil_right]
          | cons d _ =>
            have hd' := hd1 d (hds_eq ▸ List.mem_cons_self)
            have hlt : atomRank (0, ⟨3, by decide⟩) < dsRank d := by
              rw [atomRank_def, dsRank_def]; dsimp; omega
            rw [mergeTier_cons_cons, ite_eq_left hlt]
        have hms_t := (List.pairwise_cons.mp hms).2
        have hds_pw' : ds.Pairwise (· ≤ ·) := hdp ▸ hdpos_pw
        have hpm := hpeel_mt msTail hms_t
        rw [hdp] at hpm
        rw [hmt_eq, konanToCodeList_cons, ite_eq_left ⟨rfl, rfl⟩, hpm]
        dsimp only
        rw [peelRest_mergeTier hms_t hds_pw' hd1]
        simp
    · have hmt_ne3 : ∀ t, mergeTier ms ds ≠ (0, ⟨3, by decide⟩) :: t := fun t heq ↦ by
        rcases mem_mergeTier (heq ▸ List.mem_cons_self) with hm | ⟨d, hd, hb⟩
        · cases ms with
          | nil => cases hm
          | cons a msTail =>
            cases ds with
            | nil =>
              rw [mergeTier_nil_right] at heq; exact hms3 (by rw [(List.cons.inj heq).1]; rfl)
            | cons d' ds' =>
              rw [mergeTier_cons_cons] at heq; split_ifs at heq
              · exact hms3 (by rw [(List.cons.inj heq).1]; rfl)
              · rw [blockOf_eq_cons] at heq
                rcases blockHead_colors d' with hc | hc <;>
                  have := congrArg (fun x : ℕ × Fin 10 ↦ x.2.1) (List.cons.inj heq).1 <;>
                  dsimp at this <;> omega
        · have hd' := hd1 d hd
          rw [blockOf_def] at hb; split_ifs at hb <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;>
            rcases hb with hb' | hb' <;>
            have := congrArg (fun x : ℕ × Fin 10 ↦ x.2.1) hb' <;> simp at this
      cases hmt : mergeTier ms ds with
      | nil =>
        have hlen := mergeTier_length ms ds; rw [hmt] at hlen
        have hms_n : ms = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
        have hds_n : ds = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
        rw [hms_n, hds_n, konanToCodeList_nil]
      | cons x t =>
        have hne3 : ¬ (x.1 = 0 ∧ x.2.1 = 3) := fun ⟨h1, h2⟩ ↦
          hmt_ne3 t (hmt ▸ congrArg (· :: t) (Prod.ext h1 (Fin.ext h2)))
        rw [konanToCodeList_cons, ite_eq_right hne3, ← hmt, peelRest_mergeTier hms hds hd1]
  · rw [ite_eq_right hz]
    have hms3 : ms.head? = some (0, ⟨3, by decide⟩) := by
      by_contra hne; exact absurd (hdpos hne 0 (exists_zero_of_takeWhile_ne hds hz)) (by decide)
    cases ms with
    | nil => simp at hms3
    | cons a msTail =>
      simp only [List.head?_cons, Option.some.injEq] at hms3; subst hms3
      have hms_t := (List.pairwise_cons.mp hms).2
      rw [konanToCodeList_cons, ite_eq_left ⟨rfl, rfl⟩,
        peelZeroBlocks_zeros_append _ hz0 _ (hpeel_mt msTail hms_t)]
      dsimp only
      rw [peelRest_mergeTier hms_t hdpos_pw hdpos_ge]
      simp [hsp]

private theorem triple_avoid_pl_of_kt
    (pl : List (ℕ × Bool)) (kt : List (ℕ × Fin 10))
    (hkt_val : ∀ u ∈ kt, if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1)
    (hpl_eq : pl = kt.map ofAABLevelColor)
    (hkt1 : ∀ i, 1 ≤ i → ¬ ((i, ⟨9, by decide⟩) ∈ kt ∧ (i + 2, ⟨0, by decide⟩) ∈ kt ∧
      (i + 2, ⟨7, by decide⟩) ∈ kt))
    (hkt2 : ∀ i, 1 ≤ i → ¬ ((i, ⟨8, by decide⟩) ∈ kt ∧ (i + 2, ⟨0, by decide⟩) ∈ kt ∧
      (i + 2, ⟨7, by decide⟩) ∈ kt))
    (hkt3 : ∀ i, 2 ≤ i → ¬ ((i, ⟨3, by decide⟩) ∈ kt ∧ (i + 1, ⟨4, by decide⟩) ∈ kt ∧
      (i + 2, ⟨2, by decide⟩) ∈ kt)) :
    (∀ i, 1 ≤ i → ¬ ((5 * i - 1, false) ∈ pl ∧ (5 * i + 3, true) ∈ pl ∧
      (5 * i + 7, true) ∈ pl)) ∧
    (∀ i, 1 ≤ i → ¬ ((5 * i - 2, false) ∈ pl ∧ (5 * i + 3, true) ∈ pl ∧
      (5 * i + 7, true) ∈ pl)) ∧
    (∀ i, 2 ≤ i → ¬ ((5 * i - 4, false) ∈ pl ∧ (5 * i, true) ∈ pl ∧
      (5 * i + 5, false) ∈ pl)) := by
  have hmem_kt {p : ℕ} {b : Bool} (hm : (p, b) ∈ pl) : toAABLevelColor (p, b) ∈ kt := by
    rw [hpl_eq, List.mem_map] at hm; obtain ⟨u, hu, hue⟩ := hm
    have hto := (toAABLevelColor_ofAABLevelColor (hkt_val u hu)).2.2
    rw [hue] at hto; exact hto ▸ hu
  refine ⟨fun i hi ⟨m1, m2, m3⟩ ↦ hkt1 i hi ⟨?_, ?_, ?_⟩,
    fun i hi ⟨m1, m2, m3⟩ ↦ hkt2 i hi ⟨?_, ?_, ?_⟩,
    fun i hi ⟨m1, m2, m3⟩ ↦ hkt3 i hi ⟨?_, ?_, ?_⟩⟩
  · simpa [toAABLevelColor_def, show (5 * i - 1) % 5 = 4 by omega,
      show (5 * i - 1 + 1) / 5 = i by omega] using hmem_kt m1
  · simpa [toAABLevelColor_def, show (5 * i + 3) % 5 = 3 by omega,
      show (5 * i + 3 + 7) / 5 = i + 2 by omega] using hmem_kt m2
  · simpa [toAABLevelColor_def, show (5 * i + 7) % 5 = 2 by omega,
      show (5 * i + 7 + 3) / 5 = i + 2 by omega] using hmem_kt m3
  · simpa [toAABLevelColor_def, show (5 * i - 2) % 5 = 3 by omega,
      show (5 * i - 2 + 2) / 5 = i by omega] using hmem_kt m1
  · simpa [toAABLevelColor_def, show (5 * i + 3) % 5 = 3 by omega,
      show (5 * i + 3 + 7) / 5 = i + 2 by omega] using hmem_kt m2
  · simpa [toAABLevelColor_def, show (5 * i + 7) % 5 = 2 by omega,
      show (5 * i + 7 + 3) / 5 = i + 2 by omega] using hmem_kt m3
  · simpa [toAABLevelColor_def, show (5 * i - 4) % 5 = 1 by omega,
      show (5 * i - 4 + 4) / 5 = i by omega] using hmem_kt m1
  · simpa [toAABLevelColor_def, show (5 * i) % 5 = 0 by omega,
      show 5 * i / 5 + 1 = i + 1 by omega] using hmem_kt m2
  · simpa [toAABLevelColor_def, show (5 * i + 5) % 5 = 0 by omega,
      show (5 * i + 5) / 5 + 1 = i + 2 by omega] using hmem_kt m3

private def codeToKonan (n : ℕ) (p : {p // IsAABCode n p}) :
    {x // x ∈ konanFiveTwoOverpartitions n} := by
  rcases p with ⟨⟨ms, ds⟩, hp⟩
  let km := codeToKonanList (ms, ds)
  let kt := konanMsToKt 1 km
  let pl := kt.map ofAABLevelColor
  have hkm_pos : ∀ a ∈ km, (a.2.1 = 0 ∨ a.2.1 = 1) → 1 ≤ a.1 := codeToKonanList_small_col_ge_one hp
  have hkt_ch : kt.IsChain konanLevelStep := konanMsToKt_isChain 1 (codeToKonanList_isChain hp)
  have hkt_val : ∀ u ∈ kt, if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1 :=
    konanMsToKt_valid 1 le_rfl km (fun _ ↦ codeToKonanList_head hp)
  have hkt_pw : kt.Pairwise konanLevelStep :=
    (isChain_iff_pairwise_of_trans konanLevelStep konanLevelStep_trans _).mp hkt_ch
  have hpl_pw : pl.Pairwise (fun a b ↦ a.1 < b.1) :=
    List.pairwise_map.mpr (hkt_pw.imp_of_mem fun {u v} hu _ huv ↦
      fst_ofAABLevelColor_lt_of_konanLevelStep (hkt_val u hu) huv)
  have hpl_pos : ∀ a ∈ pl, 0 < a.1 := fun a ha ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    exact (toAABLevelColor_ofAABLevelColor (hkt_val u hu)).1
  have hpl_sum : (pl.map Prod.fst).sum = n := by
    obtain ⟨hlen, hwt⟩ := codeToKonanList_len_wt hp
    have hsum0 := sum_ofAABLevelColor_konanMsToKt 0 km hkm_pos
    have hsum_code := ((isAABCode_def n (ms, ds)).mp hp).2.2.2.2
    dsimp only [pl, kt]; rw [List.map_map]; dsimp only [Function.comp_def]
    rw [show 1 + 0 = 1 from rfl, mul_zero, zero_mul, add_zero] at hsum0
    rw [hsum0, hlen, hwt, add_comm, hsum_code]
  let x_do : {x : Partition n × Finset ℕ // IsDistinctOverpartition x} :=
    (distinctOverpartEquivList n).symm ⟨pl, hpl_pw, hpl_pos, hpl_sum⟩
  have hpl_back : (distinctOverpartEquivList n x_do).1 = pl :=
    congrArg Subtype.val ((distinctOverpartEquivList n).apply_symm_apply
      ⟨pl, hpl_pw, hpl_pos, hpl_sum⟩)
  have hkt_back : (distinctOverpartEquivList n x_do).1.map toAABLevelColor = kt := by
    rw [hpl_back]; dsimp only [pl]; rw [List.map_map]
    conv_rhs => rw [← List.map_id kt]
    exact List.map_congr_left fun u hu ↦ (toAABLevelColor_ofAABLevelColor (hkt_val u hu)).2.2
  have hno_kt := codeToKonanList_no_triples hp
  obtain ⟨hpl1, hpl2, hpl3⟩ := triple_avoid_pl_of_kt pl kt hkt_val rfl
    hno_kt.1 hno_kt.2.1 hno_kt.2.2
  have hk_ov : IsKonanFiveTwoOverpartition x_do.1 :=
    (isKonanFiveTwoOverpartition_iff_distinct_levelStep x_do).mpr
      ⟨fun a ha ↦ by
          rw [hpl_back] at ha; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
          exact (toAABLevelColor_ofAABLevelColor (hkt_val u hu)).2.1,
        by rw [hkt_back]; exact hkt_ch,
        by rw [hpl_back]; exact hpl1,
        by rw [hpl_back]; exact hpl2,
        by rw [hpl_back]; exact hpl3⟩
  exact ⟨x_do.1, mem_konanFiveTwoOverpartitions.mpr
    ⟨(isDistinctOverpartition_iff.mp x_do.2).1, hk_ov⟩⟩

private def konanToCode (n : ℕ) (x : {x // x ∈ konanFiveTwoOverpartitions n}) :
    {p // IsAABCode n p} :=
  have hx : IsKonanFiveTwoOverpartition x.1 := (mem_konanFiveTwoOverpartitions.mp x.2).2
  let x_do : {x : Partition n × Finset ℕ // IsDistinctOverpartition x} :=
    ⟨x.1, hx.isDistinctOverpartition⟩
  let km := konanKtToMs 1 ((distinctOverpartEquivList n x_do).1.map toAABLevelColor)
  ⟨konanToCodeList km, (konanToCodeList_props x_do hx).1⟩

/-- Explicit equivalence between valid AAB code pairs `IsAABCode n` and Konan's companion
overpartitions `konanFiveTwoOverpartitions n`. -/
def codeEquivKonan (n : ℕ) : {p // IsAABCode n p} ≃ {x // x ∈ konanFiveTwoOverpartitions n} where
  toFun := codeToKonan n
  invFun := konanToCode n
  left_inv p := by
    rcases p with ⟨⟨ms, ds⟩, hp⟩
    dsimp only [konanToCode, codeToKonan]
    refine Subtype.ext ?_
    dsimp only
    let km := codeToKonanList (ms, ds)
    let kt := konanMsToKt 1 km
    let pl := kt.map ofAABLevelColor
    have hkt_ch : kt.IsChain konanLevelStep := konanMsToKt_isChain 1 (codeToKonanList_isChain hp)
    have hkt_val : ∀ u ∈ kt, if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1 :=
      konanMsToKt_valid 1 le_rfl km (fun _ ↦ codeToKonanList_head hp)
    have hkt_pw : kt.Pairwise konanLevelStep :=
      (isChain_iff_pairwise_of_trans konanLevelStep konanLevelStep_trans _).mp hkt_ch
    have hpl_pw : pl.Pairwise (fun a b ↦ a.1 < b.1) :=
      List.pairwise_map.mpr (hkt_pw.imp_of_mem fun {u v} hu _ huv ↦
        fst_ofAABLevelColor_lt_of_konanLevelStep (hkt_val u hu) huv)
    have hpl_pos : ∀ a ∈ pl, 0 < a.1 := fun a ha ↦ by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      exact (toAABLevelColor_ofAABLevelColor (hkt_val u hu)).1
    have hpl_sum : (pl.map Prod.fst).sum = n := by
      obtain ⟨hlen, hwt⟩ := codeToKonanList_len_wt hp
      have hsum0 := sum_ofAABLevelColor_konanMsToKt 0 km (codeToKonanList_small_col_ge_one hp)
      have hsum_code := ((isAABCode_def n (ms, ds)).mp hp).2.2.2.2
      dsimp only [pl, kt]; rw [List.map_map]; dsimp only [Function.comp_def]
      rw [show 1 + 0 = 1 from rfl, mul_zero, zero_mul, add_zero] at hsum0
      rw [hsum0, hlen, hwt, add_comm, hsum_code]
    have hpl_sub :
        (distinctOverpartEquivList n
          ((distinctOverpartEquivList n).symm ⟨pl, hpl_pw, hpl_pos, hpl_sum⟩)).1 = pl :=
      congrArg Subtype.val ((distinctOverpartEquivList n).apply_symm_apply _)
    have hkt_back : pl.map toAABLevelColor = kt := by
      dsimp only [pl]; rw [List.map_map]; conv_rhs => rw [← List.map_id kt]
      exact List.map_congr_left fun u hu ↦ (toAABLevelColor_ofAABLevelColor (hkt_val u hu)).2.2
    have hpl_cast : ∀ (hx' : IsDistinctOverpartition
        ((distinctOverpartEquivList n).symm ⟨pl, hpl_pw, hpl_pos, hpl_sum⟩).1),
        (distinctOverpartEquivList n ⟨_, hx'⟩).1 = pl := fun _ ↦ hpl_sub
    rw [hpl_cast _, hkt_back, konanKtToMs_msToKt, konanToCodeList_codeToKonanList hp]
  right_inv x := by
    rcases x with ⟨x, hx⟩
    have hkov := (mem_konanFiveTwoOverpartitions.mp hx).2
    let x_do : {y : Partition n × Finset ℕ // IsDistinctOverpartition y} :=
      ⟨x, hkov.isDistinctOverpartition⟩
    let pl := (distinctOverpartEquivList n x_do).1
    let kt := pl.map toAABLevelColor
    let km := konanKtToMs 1 kt
    have hkt_prop := (isKonanFiveTwoOverpartition_iff_distinct_levelStep x_do).mp hkov
    have hkt_val : ∀ u ∈ kt, if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1 := fun u hu ↦ by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      exact (ofAABLevelColor_toAABLevelColor ((distinctOverpartEquivList n x_do).2.2.1 a ha)
        (hkt_prop.1 a ha)).1
    have hkt_inv : ∀ u ∈ kt, 1 ≤ u.1 ∧ ((u.2.1 = 0 ∨ u.2.1 = 1) → 2 ≤ u.1) := fun u hu ↦ by
      have hv := hkt_val u hu
      refine ⟨by split_ifs at hv <;> omega, fun h01 ↦ ?_⟩
      have hnp : aabIsPrimary u.2 = false := by
        rcases u with ⟨_, ⟨ut, _⟩⟩; dsimp only at h01 ⊢
        rcases h01 with rfl | rfl <;> simp [aabIsPrimary_def]
      simpa only [hnp, Bool.false_eq_true, ↓reduceIte] using hv
    have hback_code : codeToKonanList (konanToCodeList km) = km :=
      (konanToCodeList_props x_do hkov).2
    have hkm_kt : konanMsToKt 1 km = kt := konanMsToKt_ktToMs 1 hkt_prop.2.1 hkt_inv
    have hpl_back : kt.map ofAABLevelColor = pl := by
      dsimp only [kt]; rw [List.map_map]; conv_rhs => rw [← List.map_id pl]
      exact List.map_congr_left fun a ha ↦
        (ofAABLevelColor_toAABLevelColor ((distinctOverpartEquivList n x_do).2.2.1 a ha)
          (hkt_prop.1 a ha)).2
    have hback_x : ((distinctOverpartEquivList n).symm
        ⟨pl, (distinctOverpartEquivList n x_do).2⟩).1 = x := by
      change ((distinctOverpartEquivList n).symm (distinctOverpartEquivList n x_do)).1 = x
      exact congrArg Subtype.val ((distinctOverpartEquivList n).left_inv x_do)
    refine Subtype.ext ?_
    dsimp only [codeToKonan, konanToCode]
    have hsub :
        (konanMsToKt 1 (codeToKonanList (konanToCodeList km))).map ofAABLevelColor = pl := by
      rw [hback_code, hkm_kt, hpl_back]
    refine Eq.trans (congrArg (fun z ↦ ((distinctOverpartEquivList n).symm z).1)
      (Subtype.ext hsub)) hback_x

/-- Direct cut-insertion bijection between repaired Alladi–Andrews–Berkovich pairs `aabPairs n`
(Theorem 5.3) and Konan's companion overpartitions `konanFiveTwoOverpartitions n` (Theorem 5.4). -/
def aabEquivKonanFiveTwo (n : ℕ) :
    {x // x ∈ aabPairs n} ≃ {x // x ∈ konanFiveTwoOverpartitions n} :=
  (aabCodeEquivPair n).symm.trans (codeEquivKonan n)

/-! ### Generating Series, Theorem 5.4 Equinumerosity, and Witnesses -/

/-- Ordinary generating series `∑_{n ≥ 0} #(konanFiveTwoOverpartitions n) X^n` over `R`. -/
@[expose] noncomputable def konanFiveTwoSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((konanFiveTwoOverpartitions n).card : R)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.konanFiveTwoSeries`. -/
theorem konanFiveTwoSeries_def (R : Type*) [Semiring R] :
    konanFiveTwoSeries R =
      PowerSeries.mk fun n ↦ ((konanFiveTwoOverpartitions n).card : R) := rfl

@[simp, grind =]
theorem coeff_konanFiveTwoSeries (R : Type*) [Semiring R] (n : ℕ) :
    (konanFiveTwoSeries R).coeff n = ((konanFiveTwoOverpartitions n).card : R) :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_konanFiveTwoSeries (R : Type*) [Semiring R] :
    PowerSeries.constantCoeff (konanFiveTwoSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_konanFiveTwoSeries]
  have h0 : konanFiveTwoOverpartitions 0 = {default} := by
    ext x
    simp only [mem_konanFiveTwoOverpartitions, Finset.mem_singleton]
    constructor
    · intro ⟨hm, _⟩
      have hs := isOverpartition_iff.mp (mem_overpartitions.mp hm)
      have hx1 : x.1 = default := Subsingleton.elim x.1 default
      have hx2 : x.2 = ∅ :=
        Finset.subset_empty.mp (by simpa [hx1, partition_zero_parts] using hs)
      exact Prod.ext hx1 hx2
    · rintro rfl
      have hd2 : (default : Partition 0 × Finset ℕ).2 = ∅ := rfl
      refine ⟨mem_overpartitions.mpr (by simp [isOverpartition_iff, hd2]),
        (isKonanFiveTwoOverpartition_def default).mpr ?_⟩
      refine ⟨mem_overpartitions.mpr (by simp [isOverpartition_iff, hd2]),
        fun i _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2],
        ⟨by simp [barredFreq_def, hd2], by simp [barredFreq_def, hd2]⟩,
        fun i _ _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2],
        fun i _ _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2],
        fun i _ _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2],
        fun i _ _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2],
        fun i _ _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2],
        fun i _ _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2],
        fun i _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2],
        fun i _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2],
        fun i _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2]⟩
  rw [h0, Finset.card_singleton, Nat.cast_one]

@[simp]
theorem map_konanFiveTwoSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (konanFiveTwoSeries R) = konanFiveTwoSeries S := by
  ext n; simp

/-- **Theorem 5.4 (Konan `(5, 2)` companion identity, repaired)**: for every weight `n : ℕ`, the
number of `(5, 2)`-regular partitions of `n` equals `(konanFiveTwoOverpartitions n).card`. -/
theorem card_regularPartitions_five_two_eq_konan (n : ℕ) :
    (regularPartitions n 5 2).card = (konanFiveTwoOverpartitions n).card := by
  rw [card_regularPartitions_five_two_eq_aab n, ← Fintype.card_coe (aabPairs n),
    ← Fintype.card_coe (konanFiveTwoOverpartitions n)]
  exact Fintype.card_congr (aabEquivKonanFiveTwo n)

/-- Generating-series equality `regularPartitionsSeries R 5 2 = konanFiveTwoSeries R` for repaired
Theorem 5.4 over any semiring `R`. -/
theorem regularPartitionsSeries_five_two_eq_konanFiveTwoSeries (R : Type*) [Semiring R] :
    regularPartitionsSeries R 5 2 = konanFiveTwoSeries R := by
  ext n; simp [card_regularPartitions_five_two_eq_konan n]

private theorem ofOverpartList_eq_of_list_eq {n : ℕ} {l₁ l₂ : List (ℕ × Bool)}
    (h : l₁ = l₂) (hl₁ : ∀ a ∈ l₁, 0 < a.1) (hs₁ : (l₁.map Prod.fst).sum = n)
    (hl₂ : ∀ a ∈ l₂, 0 < a.1) (hs₂ : (l₂.map Prod.fst).sum = n) :
    ofOverpartList n l₁ hl₁ hs₁ = ofOverpartList n l₂ hl₂ hs₂ := by
  subst h; rfl

private theorem isKonan_of_proof_irrel {n : ℕ} {l : List (ℕ × Bool)}
    {hl₁ hl₂ : ∀ a ∈ l, 0 < a.1} {hs₁ hs₂ : (l.map Prod.fst).sum = n}
    (hk : IsKonanFiveTwoOverpartition (ofOverpartList n l hl₁ hs₁)) :
    IsKonanFiveTwoOverpartition (ofOverpartList n l hl₂ hs₂) := by
  have heq : ofOverpartList n l hl₂ hs₂ = ofOverpartList n l hl₁ hs₁ := rfl
  rw [heq]; exact hk

/-- Non-vacuity witness at `n = 10`: `3 + 7 ∈ regularPartitions 10 5 2`,
`\overline{3} + \overline{7} ∈ konanFiveTwoOverpartitions 10`, and both `Finset`s have card `7`. -/
theorem konan_five_two_witness_ten :
    ofNatList 10 [3, 7] (by decide) rfl ∈ regularPartitions 10 5 2 ∧
      ofOverpartList 10 [(3, true), (7, true)] (by decide) rfl ∈ konanFiveTwoOverpartitions 10 ∧
      (regularPartitions 10 5 2).card = 7 ∧ (konanFiveTwoOverpartitions 10).card = 7 := by
  refine ⟨?_, ?_, card_regularPartitions_ten_five_two,
    konan_five_two_repaired_ten_count_and_counterexample.1⟩
  · rw [mem_regularPartitions, isRegularPartition_iff]
    intro i hi
    have hparts : (ofNatList 10 [3, 7] (by decide) rfl).parts = ([3, 7] : Multiset ℕ) := rfl
    rw [hparts, Multiset.mem_coe] at hi
    rcases List.mem_cons.mp hi with rfl | hi2
    · decide
    · rw [List.mem_singleton.mp hi2]; decide
  · rw [mem_konanFiveTwoOverpartitions, mem_overpartitions, isOverpartition_iff]
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · rw [Multiset.mem_toFinset]
      have h1 : a ∈ (([(3, true), (7, true)] : List (ℕ × Bool)).filter Prod.snd).map Prod.fst :=
        List.mem_toFinset.mp ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h1
      exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨b, (List.mem_filter.mp hb).1, rfl⟩)
    · have hk := konan_five_two_repaired_ten_count_and_counterexample.2.1
      change IsKonanFiveTwoOverpartition (ofOverpartList 10 [(3, true), (7, true)] _ _) at hk
      exact isKonan_of_proof_irrel hk

private theorem konan_mem_and {n : ℕ} (x : {y // y ∈ konanFiveTwoOverpartitions n}) :
    IsOverpartition x.1.1 x.1.2 ∧ IsKonanFiveTwoOverpartition x.1 := by
  have hx := mem_konanFiveTwoOverpartitions.mp x.2
  exact ⟨mem_overpartitions.mp hx.1, hx.2⟩

private theorem witness_fifteen_aux
    (hlt : 0 < 15 + 1)
    (hl0 : ∀ a ∈ ([] : List (ℕ × Bool)), 0 < a.1)
    (hs0 : (([] : List (ℕ × Bool)).map Prod.fst).sum = 0)
    (hl15 : ∀ a ∈ ([15] : List ℕ), 0 < a)
    (hs15 : ([15] : List ℕ).sum = 15 - 0)
    (hl15o : ∀ a ∈ ([(5, true), (10, false)] : List (ℕ × Bool)), 0 < a.1)
    (hs15o : (([(5, true), (10, false)] : List (ℕ × Bool)).map Prod.fst).sum = 15) :
    ∃ (hx : (⟨⟨0, hlt⟩,
        (ofOverpartList 0 [] hl0 hs0, ofNatList 15 [15] hl15 hs15)⟩ :
          Σ m : Fin (15 + 1), (Partition m.1 × Finset ℕ) × Partition (15 - m.1)) ∈ aabPairs 15),
      (aabEquivKonanFiveTwo 15 ⟨_, hx⟩).1 =
        ofOverpartList 15 [(5, true), (10, false)] hl15o hs15o ∧
      ofOverpartList 15 [(5, true), (10, false)] hl15o hs15o ∈
        konanFiveTwoOverpartitions 15 := by
  have hx15 : (⟨⟨0, hlt⟩,
      (ofOverpartList 0 [] hl0 hs0, ofNatList 15 [15] hl15 hs15)⟩ :
        Σ m : Fin (15 + 1), (Partition m.1 × Finset ℕ) × Partition (15 - m.1)) ∈ aabPairs 15 := by
    rw [mem_aabPairs, isAABPair_iff_parts]
    have hμ0 : IsAABMuOverpartition (ofOverpartList 0 [] hl0 hs0) := by
      have h2 : (ofOverpartList 0 [] hl0 hs0).2 = ∅ :=
        (ofOverpartList_snd 0 [] hl0 hs0).trans (by simp)
      rw [isAABMuOverpartition_def]
      refine ⟨mem_overpartitions_ofOverpartList 0 [] hl0 hs0,
        ⟨by simp [barredFreq_def], by simp [barredFreq_def]⟩,
        fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def],
        fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def],
        fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def],
        fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def],
        fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def]⟩
    have hν15 : (ofNatList 15 [15] hl15 hs15 : Partition (15 - 0)).parts =
        ({15} : Multiset ℕ) := rfl
    dsimp only
    refine ⟨hμ0, ⟨fun a ha ↦ by
          rw [hν15] at ha; rw [Multiset.mem_singleton.mp ha, hν15]; simp,
        fun a ha b hb hab ↦ by
          rw [hν15, Multiset.mem_singleton] at ha hb; omega⟩,
      fun p hp ↦ by
        rw [hν15, Multiset.mem_singleton] at hp; subst hp; simp⟩
  have hval : (aabEquivKonanFiveTwo 15 ⟨_, hx15⟩).1 =
      ofOverpartList 15 [(5, true), (10, false)] hl15o hs15o := by
    have hcode : ((aabCodeEquivPair 15).symm ⟨_, hx15⟩).1 = ([], [2]) :=
      aabCodeEquivPair_symm_nil_singleton 15 2 ⟨_, hx15⟩ rfl rfl
    have hlist : (konanMsToKt 1 (codeToKonanList ([], [2]))).map ofAABLevelColor =
        [(5, true), (10, false)] := by
      rw [codeToKonanList_def]
      simp [mergeTier_nil_left, blockOf_def, konanMsToKt_cons, konanMsToKt_nil,
        ofAABLevelColor_def]
    have hc2 : IsAABCode 15 ([], [2]) := hcode ▸ ((aabCodeEquivPair 15).symm ⟨_, hx15⟩).2
    have hstep : ((aabCodeEquivPair 15).symm ⟨_, hx15⟩) = ⟨([], [2]), hc2⟩ :=
      Subtype.ext hcode
    dsimp only [aabEquivKonanFiveTwo, Equiv.trans_apply]
    rw [hstep]
    dsimp only [codeEquivKonan, Equiv.coe_fn_mk, codeToKonan]
    rw [distinctOverpartEquivList_symm_apply]
    exact ofOverpartList_eq_of_list_eq hlist _ _ _ _
  refine ⟨hx15, hval, ?_⟩
  rw [mem_konanFiveTwoOverpartitions, mem_overpartitions, ← hval]
  exact konan_mem_and (aabEquivKonanFiveTwo 15 ⟨_, hx15⟩)

/-- Non-degenerate cut-insertion witness at `n = 15`: `(0, (∅, [15])) ∈ aabPairs 15` maps via
the `(0, [2])` AAB code to `\overline{5} + 10 ∈ konanFiveTwoOverpartitions 15`. -/
theorem konan_five_two_witness_fifteen :
    ∃ (hx : (⟨⟨0, by decide⟩,
        (ofOverpartList 0 [] (fun _ h ↦ by cases h) rfl,
          ofNatList 15 [15] (fun a ha ↦ by simp at ha; omega) (by decide))⟩ :
          Σ m : Fin 16, (Partition m.1 × Finset ℕ) × Partition (15 - m.1)) ∈ aabPairs 15),
      (aabEquivKonanFiveTwo 15 ⟨_, hx⟩).1 =
        ofOverpartList 15 [(5, true), (10, false)] (by decide) rfl ∧
      ofOverpartList 15 [(5, true), (10, false)] (by decide) rfl ∈
        konanFiveTwoOverpartitions 15 :=
  witness_fifteen_aux _ _ _ _ _ _ _

end Papers.arxiv_2207_12366
