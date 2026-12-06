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
public import Papers.arxiv_2207_12366.KonanFiveTwoDefs
public import Papers.arxiv_2207_12366.KonanFiveTwoPeel
public import Papers.arxiv_2207_12366.KonanFiveTwoForward

/-!
# Triple-Avoidance & Zero-Block Peeling Invariants for Konan's `(5, 2)` Identity

Forward triple avoidance for `codeToKonanList`, backward `(0, 4), (0, 2)`-block avoidance for
`konanMsStep`-chains, `peelZeroBlocks` decomposition invariants, and offset-drop triple-avoidance
transfer for Section 5 (`lines 441–456`) of Isaac Konan, *The arithmetical combinatorics of
$k,l$-regular partitions*, `arXiv:2207.12366`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2207_12366

open Nat (Partition)

private theorem getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {i : ℕ} (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h; rfl

/-! ### Indexed Level-Shift Lookup & Forward Triple Avoidance -/

/-- Exact formula for the `idx`-th element of `konanMsToKt off km`. -/
theorem getElem_konanMsToKt :
    ∀ (off : ℕ) (km : List (ℕ × Fin 10)) (idx : ℕ) (h : idx < km.length),
      (konanMsToKt off km)[idx]'(by rw [konanMsToKt_length]; exact h) =
        (km[idx].1 + off + idx, km[idx].2)
  | _, [], _, h => by simp at h
  | _, _ :: _, 0, _ => by simp
  | off, _ :: t, idx + 1, h => by
    simp only [konanMsToKt_cons, List.getElem_cons_succ]
    rw [getElem_konanMsToKt (off + 1) t idx (Nat.succ_lt_succ_iff.mp h)]
    exact Prod.ext (by omega) rfl

private theorem kt_pair_lt_of_konanLevelStep {kt : List (ℕ × Fin 10)}
    (hc : kt.IsChain konanLevelStep)
    (hval : ∀ u ∈ kt, if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1)
    {i j : ℕ} (hi : i < kt.length) (hj : j < kt.length) (hij : i < j) :
    (ofAABLevelColor kt[i]).1 < (ofAABLevelColor kt[j]).1 := by
  have hpw := (isChain_iff_pairwise_of_trans konanLevelStep konanLevelStep_trans kt).mp hc
  exact fst_ofAABLevelColor_lt_of_konanLevelStep (hval _ (List.getElem_mem hi))
    (List.pairwise_iff_getElem.mp hpw i j hi hj hij)

private theorem idx_succ_of_07 {kt : List (ℕ × Fin 10)} (hc : kt.IsChain konanLevelStep)
    (hval : ∀ u ∈ kt, if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1)
    {j₂ j₃ k : ℕ} (hj₂ : j₂ < kt.length) (hj₃ : j₃ < kt.length)
    (h2 : kt[j₂] = (k, ⟨0, by decide⟩)) (h3 : kt[j₃] = (k, ⟨7, by decide⟩)) :
    j₃ = j₂ + 1 := by
  have hjlt : j₂ < j₃ := by
    by_contra hge
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | h32
    · rw [h2] at h3; simp at h3
    · have := kt_pair_lt_of_konanLevelStep hc hval hj₃ hj₂ h32
      rw [h2, h3] at this; simp [ofAABLevelColor_def] at this; omega
  by_contra hne
  have hlt1 : j₂ + 1 < j₃ := by omega
  have hpw := (isChain_iff_pairwise_of_trans konanLevelStep konanLevelStep_trans kt).mp hc
  have hs1 := List.pairwise_iff_getElem.mp hpw j₂ (j₂ + 1) hj₂ (by omega) (Nat.lt_succ_self j₂)
  have hs2 := List.pairwise_iff_getElem.mp hpw (j₂ + 1) j₃ (by omega) hj₃ hlt1
  have hltp := kt_pair_lt_of_konanLevelStep hc hval (by omega : j₂ + 1 < kt.length) hj₃ hlt1
  rw [h2] at hs1; rw [h3] at hs2 hltp
  rw [konanLevelStep_def, aabLevelStep_def] at hs1 hs2
  rcases hs1 with (ha | ⟨hm, _⟩) | ⟨hm, _, hcol⟩ | ⟨_, h4, _⟩
  · rcases hs2 with (hb | ⟨_, _⟩) | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases hs2 with (hb | ⟨_, _⟩) | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · have hm7 : kt[j₂ + 1] = (k, ⟨7, by decide⟩) := Prod.ext hm (Fin.ext hcol)
    rw [hm7] at hltp; exact Nat.lt_irrefl _ hltp
  · simp at h4

private theorem idx_succ_of_42 {kt : List (ℕ × Fin 10)} (hc : kt.IsChain konanLevelStep)
    (hval : ∀ u ∈ kt, if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1)
    {j₂ j₃ k : ℕ} (hj₂ : j₂ < kt.length) (hj₃ : j₃ < kt.length)
    (h2 : kt[j₂] = (k, ⟨4, by decide⟩)) (h3 : kt[j₃] = (k + 1, ⟨2, by decide⟩)) :
    j₃ = j₂ + 1 := by
  have hjlt : j₂ < j₃ := by
    by_contra hge
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | h32
    · rw [h2] at h3; simp at h3
    · have := kt_pair_lt_of_konanLevelStep hc hval hj₃ hj₂ h32
      rw [h2, h3] at this; simp [ofAABLevelColor_def] at this; omega
  by_contra hne
  have hlt1 : j₂ + 1 < j₃ := by omega
  have hpw := (isChain_iff_pairwise_of_trans konanLevelStep konanLevelStep_trans kt).mp hc
  have hs1 := List.pairwise_iff_getElem.mp hpw j₂ (j₂ + 1) hj₂ (by omega) (Nat.lt_succ_self j₂)
  have hs2 := List.pairwise_iff_getElem.mp hpw (j₂ + 1) j₃ (by omega) hj₃ hlt1
  have hltp := kt_pair_lt_of_konanLevelStep hc hval (by omega : j₂ + 1 < kt.length) hj₃ hlt1
  rw [h2] at hs1; rw [h3] at hs2 hltp
  rw [konanLevelStep_def, aabLevelStep_def] at hs1 hs2
  have hnp4 : aabIsPrimary (⟨4, by decide⟩ : Fin 10) = false := by decide
  rcases hs1 with (ha | ⟨hm, hcol⟩) | ⟨_, h0, _⟩ | ⟨hm, _, hcol⟩
  · rcases hs2 with (hb | ⟨_, _⟩) | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · simp only [hnp4, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol
    rcases hs2 with (hb | ⟨hm', _⟩) | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · simp at h0
  · have hm2 : kt[j₂ + 1] = (k + 1, ⟨2, by decide⟩) := Prod.ext hm (Fin.ext hcol)
    rw [hm2] at hltp; exact Nat.lt_irrefl _ hltp

private theorem codeToKonanList_split_mergeTier {n : ℕ} {ms : List (ℕ × Fin 10)} {ds : List ℕ}
    (hc : IsAABCode n (ms, ds)) :
    ∃ (pref ms' : List (ℕ × Fin 10)),
      let dsPos := ds.dropWhile (· == 0)
      codeToKonanList (ms, ds) = pref ++ mergeTier ms' dsPos ∧
        ms'.Pairwise msStep ∧ dsPos.Pairwise (· ≤ ·) ∧ (∀ d ∈ dsPos, 1 ≤ d) ∧
        (∀ x ∈ pref, x = (0, ⟨3, by decide⟩) ∨ x = (0, ⟨4, by decide⟩) ∨
          x = (0, ⟨2, by decide⟩)) ∧
        (∀ idx, ∀ hidx : idx < pref.length,
          pref[idx]'hidx = (0, ⟨3, by decide⟩) → idx = 0) := by
  obtain ⟨hms, _, hds, hdpos, _⟩ := (isAABCode_def n (ms, ds)).mp hc
  obtain ⟨_, hz0, hdpos_pw, hdpos_ge⟩ := takeWhile_zero_props ds hds
  rw [codeToKonanList_def]; dsimp only
  by_cases hz : ds.takeWhile (· == 0) = []
  · refine ⟨[], ms, by simp [hz], hms, hdpos_pw, hdpos_ge, by simp, fun _ h ↦ by simp at h⟩
  · have hms3 : ms.head? = some (0, ⟨3, by decide⟩) := by
      by_contra hne; exact absurd (hdpos hne 0 (exists_zero_of_takeWhile_ne hds hz)) (by decide)
    cases ms with
    | nil => simp at hms3
    | cons a msTail =>
      simp only [List.head?_cons, Option.some.injEq] at hms3; subst hms3
      refine ⟨(0, ⟨3, by decide⟩) :: (ds.takeWhile (· == 0)).flatMap blockOf, msTail,
        by simp [hz], (List.pairwise_cons.mp hms).2, hdpos_pw, hdpos_ge, fun x hx ↦ ?_,
        fun idx hidx heq ↦ ?_⟩
      · exact (List.mem_cons.mp hx).elim (Or.inl ·)
          (fun hx' ↦ Or.inr (mem_zeros_flatMap_blockOf _ hz0 x hx'))
      · cases idx with
        | zero => rfl
        | succ idx' =>
          simp only [List.getElem_cons_succ] at heq
          have hmem := List.getElem_mem (Nat.succ_lt_succ_iff.mp hidx)
          rcases mem_zeros_flatMap_blockOf _ hz0 _ hmem with h4 | h2
          · rw [heq] at h4; simp at h4
          · rw [heq] at h2; simp at h2

/-- Shifted image `konanMsToKt 1 (codeToKonanList (ms, ds))` avoids all three forbidden triples
`(i, 9)/(i+2, 0)/(i+2, 7)`, `(i, 8)/(i+2, 0)/(i+2, 7)`, and `(i, 3)/(i+1, 4)/(i+2, 2)`. -/
theorem codeToKonanList_no_triples {n : ℕ} {ms : List (ℕ × Fin 10)} {ds : List ℕ}
    (hc : IsAABCode n (ms, ds)) :
    let km := codeToKonanList (ms, ds)
    let kt := konanMsToKt 1 km
    (∀ i, 1 ≤ i → ¬ ((i, ⟨9, by decide⟩) ∈ kt ∧ (i + 2, ⟨0, by decide⟩) ∈ kt ∧
      (i + 2, ⟨7, by decide⟩) ∈ kt)) ∧
    (∀ i, 1 ≤ i → ¬ ((i, ⟨8, by decide⟩) ∈ kt ∧ (i + 2, ⟨0, by decide⟩) ∈ kt ∧
      (i + 2, ⟨7, by decide⟩) ∈ kt)) ∧
    (∀ i, 2 ≤ i → ¬ ((i, ⟨3, by decide⟩) ∈ kt ∧ (i + 1, ⟨4, by decide⟩) ∈ kt ∧
      (i + 2, ⟨2, by decide⟩) ∈ kt)) := by
  intro km kt
  have hkt_ch : kt.IsChain konanLevelStep := konanMsToKt_isChain 1 (codeToKonanList_isChain hc)
  have hkt_val : ∀ u ∈ kt, if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1 :=
    konanMsToKt_valid 1 le_rfl km (fun _ ↦ codeToKonanList_head hc)
  obtain ⟨pref, ms', hkm_eq, hms', hds', hdpos', hpref_mem, hpref3⟩ :=
    codeToKonanList_split_mergeTier hc
  let mt := mergeTier ms' (ds.dropWhile (· == 0))
  have hkm_app : km = pref ++ mt := hkm_eq
  have hlen_mt : km.length = pref.length + mt.length := by
    rw [hkm_app, List.length_append]
  have hlen_app : (pref ++ mt).length = km.length := by rw [← hkm_app]
  have hab89 (t₁ : Fin 10) (ht₁ : t₁.1 = 8 ∨ t₁.1 = 9) :
      ∀ i, 1 ≤ i → ¬ ((i, t₁) ∈ kt ∧ (i + 2, ⟨0, by decide⟩) ∈ kt ∧
        (i + 2, ⟨7, by decide⟩) ∈ kt) := by
    rintro i _ ⟨hm1, hm2, hm3⟩
    obtain ⟨j₁, hj₁, hkt1⟩ := List.getElem_of_mem hm1
    obtain ⟨j₂, hj₂, hkt2⟩ := List.getElem_of_mem hm2
    obtain ⟨j₃, hj₃, hkt3⟩ := List.getElem_of_mem hm3
    have hjlt12 : j₁ < j₂ := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | h21
      · rw [hkt1] at hkt2; have := congrArg (fun x : ℕ × Fin 10 ↦ x.2.1) hkt2
        dsimp at this; rcases ht₁ with h | h <;> omega
      · have := kt_pair_lt_of_konanLevelStep hkt_ch hkt_val hj₂ hj₁ h21
        rw [hkt1, hkt2] at this
        rcases t₁ with ⟨t₁', _⟩; dsimp at ht₁
        rcases ht₁ with rfl | rfl <;> simp [ofAABLevelColor_def] at this <;> omega
    have hj3_eq : j₃ = j₂ + 1 := idx_succ_of_07 hkt_ch hkt_val hj₂ hj₃ hkt2 hkt3
    subst hj3_eq
    have hj₁_km : j₁ < km.length := by rwa [konanMsToKt_length] at hj₁
    have hj₂_km : j₂ + 1 < km.length := by rwa [konanMsToKt_length] at hj₃
    have hk1 := (getElem_konanMsToKt 1 km j₁ hj₁_km).symm.trans hkt1
    have hk2 := (getElem_konanMsToKt 1 km j₂ (by omega)).symm.trans hkt2
    have hk3 := (getElem_konanMsToKt 1 km (j₂ + 1) hj₂_km).symm.trans hkt3
    have hpref_le : pref.length ≤ j₁ := by
      by_contra hltp; push Not at hltp
      have hkm1 : km[j₁] = pref[j₁] :=
        (getElem_eq_of_list_eq hkm_app hj₁_km (by omega)).trans (List.getElem_append_left hltp)
      have hc1 : km[j₁].2.1 = t₁.1 := congrArg (fun x : ℕ × Fin 10 ↦ x.2.1) hk1
      rcases hpref_mem _ (List.getElem_mem hltp) with h3 | h4 | h2 <;>
        rw [hkm1] at hc1 <;> [rw [h3] at hc1; rw [h4] at hc1; rw [h2] at hc1] <;>
        dsimp at hc1 <;> rcases ht₁ with h8 | h9 <;> omega
    let k₁ := j₁ - pref.length; let k₂ := j₂ - pref.length
    have hmt_idx (k : ℕ) (hk : pref.length + k < km.length) :
        mt[k]'(by omega) = km[pref.length + k] := by
      have hk_app : pref.length + k < (pref ++ mt).length := by omega
      have h1 := getElem_eq_of_list_eq hkm_app.symm hk_app hk
      have h2 : (pref ++ mt)[pref.length + k]'hk_app =
          mt[(pref.length + k) - pref.length]'(by omega) :=
        List.getElem_append_right le_self_add
      simp only [Nat.add_sub_cancel_left] at h2
      exact h2.symm.trans h1
    have hmt1 : mt[k₁]'(by omega) = km[j₁] := by
      simpa only [show pref.length + k₁ = j₁ by omega] using hmt_idx k₁ (by omega)
    have hmt2 : mt[k₂]'(by omega) = km[j₂] := by
      simpa only [show pref.length + k₂ = j₂ by omega] using hmt_idx k₂ (by omega)
    have hmt3 : mt[k₂ + 1]'(by omega) = km[j₂ + 1] := by
      simpa only [show pref.length + (k₂ + 1) = j₂ + 1 by omega] using
        hmt_idx (k₂ + 1) (by omega)
    let q := km[j₂ + 1].1
    have hq_eq : q + 1 + (j₂ + 1) = i + 2 := congrArg Prod.fst hk3
    have hkm2_fst : km[j₂].1 = q + 1 := by have := congrArg Prod.fst hk2; dsimp at this hq_eq; omega
    have hbh : mt[k₂]'(by omega) = blockHead (2 * q + 1) := by
      rw [hmt2, blockHead_def, ite_eq_right (by omega)]
      exact Prod.ext (by omega) (Fin.ext (congrArg (fun x ↦ x.2.1) hk2))
    have hbt : mt[k₂ + 1]'(by omega) = blockTail (2 * q + 1) := by
      rw [hmt3, blockTail_def, ite_eq_right (by omega)]
      exact Prod.ext (by dsimp [q]; omega) (Fin.ext (congrArg (fun x ↦ x.2.1) hk3))
    have hcol1 : mt[k₁].2.1 = 3 ∨ mt[k₁].2.1 = 8 ∨ mt[k₁].2.1 = 9 := by
      rw [hmt1]; have := congrArg (fun x : ℕ × Fin 10 ↦ x.2.1) hk1
      dsimp at this; rcases ht₁ with h8 | h9 <;> omega
    have hrank := mergeTier_block_rank_aux _ ms' (ds.dropWhile (· == 0)) k₁ k₂ (2 * q + 1)
      le_rfl hms' hds' (by omega) (by change k₂ + 1 < mt.length; omega) hcol1 hbh hbt
    have hkm1_fst : km[j₁].1 + 1 + j₁ = i := congrArg Prod.fst hk1
    have hkm1_snd : km[j₁].2.1 = t₁.1 := congrArg (fun x ↦ x.2.1) hk1
    rw [hmt1, atomRank_def, dsRank_def, hkm1_snd] at hrank
    rw [ite_eq_right (by rcases ht₁ with h8 | h9 <;> omega),
      ite_eq_right (by rcases ht₁ with h8 | h9 <;> omega)] at hrank
    omega
  refine ⟨hab89 ⟨9, by decide⟩ (Or.inr rfl), hab89 ⟨8, by decide⟩ (Or.inl rfl), ?_⟩
  rintro i hi ⟨hm1, hm2, hm3⟩
  obtain ⟨j₁, hj₁, hkt1⟩ := List.getElem_of_mem hm1
  obtain ⟨j₂, hj₂, hkt2⟩ := List.getElem_of_mem hm2
  obtain ⟨j₃, hj₃, hkt3⟩ := List.getElem_of_mem hm3
  have hjlt12 : j₁ < j₂ := by
    by_contra hge
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | h21
    · rw [hkt1] at hkt2; simp at hkt2
    · have := kt_pair_lt_of_konanLevelStep hkt_ch hkt_val hj₂ hj₁ h21
      rw [hkt1, hkt2] at this; simp [ofAABLevelColor_def] at this; omega
  have hj3_eq : j₃ = j₂ + 1 := idx_succ_of_42 hkt_ch hkt_val hj₂ hj₃ hkt2 hkt3
  subst hj3_eq
  have hj₁_km : j₁ < km.length := by rwa [konanMsToKt_length] at hj₁
  have hj₂_km : j₂ + 1 < km.length := by rwa [konanMsToKt_length] at hj₃
  have hk1 := (getElem_konanMsToKt 1 km j₁ hj₁_km).symm.trans hkt1
  have hk2 := (getElem_konanMsToKt 1 km j₂ (by omega)).symm.trans hkt2
  have hk3 := (getElem_konanMsToKt 1 km (j₂ + 1) hj₂_km).symm.trans hkt3
  have hpref_le : pref.length ≤ j₁ := by
    by_contra hltp; push Not at hltp
    have hkm1 : km[j₁] = pref[j₁] :=
      (getElem_eq_of_list_eq hkm_app hj₁_km (by omega)).trans (List.getElem_append_left hltp)
    have hc1 : km[j₁].2.1 = 3 := congrArg (fun x ↦ x.2.1) hk1
    rcases hpref_mem _ (List.getElem_mem hltp) with h3 | h4 | h2
    · have hj1_0 : j₁ = 0 := hpref3 j₁ hltp (hkm1.symm ▸ h3)
      have hfst1 : km[j₁].1 + 1 + j₁ = i := congrArg Prod.fst hk1
      have hfst0 : km[j₁].1 = 0 := by rw [hkm1, h3]
      omega
    · rw [hkm1, h4] at hc1; simp at hc1
    · rw [hkm1, h2] at hc1; simp at hc1
  let k₁ := j₁ - pref.length; let k₂ := j₂ - pref.length
  have hmt_idx (k : ℕ) (hk : pref.length + k < km.length) :
      mt[k]'(by omega) = km[pref.length + k] := by
    have hk_app : pref.length + k < (pref ++ mt).length := by omega
    have h1 := getElem_eq_of_list_eq hkm_app.symm hk_app hk
    have h2 : (pref ++ mt)[pref.length + k]'hk_app =
        mt[(pref.length + k) - pref.length]'(by omega) :=
      List.getElem_append_right le_self_add
    simp only [Nat.add_sub_cancel_left] at h2
    exact h2.symm.trans h1
  have hmt1 : mt[k₁]'(by omega) = km[j₁] := by
    simpa only [show pref.length + k₁ = j₁ by omega] using hmt_idx k₁ (by omega)
  have hmt2 : mt[k₂]'(by omega) = km[j₂] := by
    simpa only [show pref.length + k₂ = j₂ by omega] using hmt_idx k₂ (by omega)
  have hmt3 : mt[k₂ + 1]'(by omega) = km[j₂ + 1] := by
    simpa only [show pref.length + (k₂ + 1) = j₂ + 1 by omega] using
      hmt_idx (k₂ + 1) (by omega)
  let m := km[j₂ + 1].1
  have hm_eq : m + 1 + (j₂ + 1) = i + 2 := congrArg Prod.fst hk3
  have hkm2_fst : km[j₂].1 = m := by have := congrArg Prod.fst hk2; dsimp at this hm_eq; omega
  have hkm2_snd : km[j₂].2 = ⟨4, by decide⟩ := Fin.ext (congrArg (fun x ↦ x.2.1) hk2)
  have hkm3_snd : km[j₂ + 1].2 = ⟨2, by decide⟩ := Fin.ext (congrArg (fun x ↦ x.2.1) hk3)
  have hm_pos : 1 ≤ m := by
    by_contra hm0; have hm0' : m = 0 := by omega
    exact not_zero42_in_mergeTier_aux _ ms' (ds.dropWhile (· == 0)) k₂ le_rfl hms' hdpos'
      (by change k₂ + 1 < mt.length; omega)
      ⟨by rw [hmt2]; exact Prod.ext (by omega) hkm2_snd,
       by rw [hmt3]; exact Prod.ext hm0' hkm3_snd⟩
  have hbh : mt[k₂]'(by omega) = blockHead (2 * m) := by
    rw [hmt2, blockHead_def, ite_eq_left (by omega)]
    exact Prod.ext (by omega) hkm2_snd
  have hbt : mt[k₂ + 1]'(by omega) = blockTail (2 * m) := by
    rw [hmt3, blockTail_def, ite_eq_left (by omega)]
    exact Prod.ext (by dsimp [m]; omega) hkm3_snd
  have hcol1 : mt[k₁].2.1 = 3 ∨ mt[k₁].2.1 = 8 ∨ mt[k₁].2.1 = 9 := by
    rw [hmt1]; exact Or.inl (congrArg (fun x ↦ x.2.1) hk1)
  have hrank := mergeTier_block_rank_aux _ ms' (ds.dropWhile (· == 0)) k₁ k₂ (2 * m)
    le_rfl hms' hds' (by omega) (by change k₂ + 1 < mt.length; omega) hcol1 hbh hbt
  have hkm1_fst : km[j₁].1 + 1 + j₁ = i := congrArg Prod.fst hk1
  have hkm1_snd : km[j₁].2.1 = 3 := congrArg (fun x ↦ x.2.1) hk1
  rw [hmt1, atomRank_def, dsRank_def, hkm1_snd] at hrank
  rw [ite_eq_right (by decide), ite_eq_left (by decide)] at hrank
  omega

/-! ### Backward `no_zero42_of_chain` and `peelZeroBlocks` / Drop Transfer -/

/-- Any `konanMsStep`-chain starting without `(0, 2)` or `(0, 4) :: (0, 2)` and avoiding
`(m, 3) :: (m, 4) :: (m, 2)` avoids adjacent `(0, 4), (0, 2)` throughout. -/
theorem no_zero42_of_chain :
    ∀ l : List (ℕ × Fin 10), l.IsChain konanMsStep →
      (∀ a ∈ l, (a.2.1 = 0 ∨ a.2.1 = 1) → 1 ≤ a.1) →
      (∀ t, l ≠ (0, ⟨2, by decide⟩) :: t) →
      (∀ t, l ≠ (0, ⟨4, by decide⟩) :: (0, ⟨2, by decide⟩) :: t) →
      (∀ j, ∀ hj : j + 2 < l.length,
        ¬ ((l[j]'(by omega)).2.1 = 3 ∧
          l[j + 1]'(by omega) = ((l[j]'(by omega)).1, ⟨4, by decide⟩) ∧
          l[j + 2]'hj = ((l[j]'(by omega)).1, ⟨2, by decide⟩))) →
      ∀ j, ∀ hj : j + 1 < l.length,
        ¬ (l[j]'(by omega) = (0, ⟨4, by decide⟩) ∧ l[j + 1]'hj = (0, ⟨2, by decide⟩))
  | [], _, _, _, _, _, _, hj => by simp at hj
  | [_], _, _, _, _, _, _, hj => by simp at hj
  | a :: b :: t, hc, hpos01, hne2, hne42, hno342, j, hj => by
    rcases j with _ | j'
    · intro ⟨ha, hb⟩
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at ha hb
      exact hne42 t (by rw [ha, hb])
    · have hc_bt : (b :: t).IsChain konanMsStep := (List.isChain_cons_cons.mp hc).2
      have hc_ab : konanMsStep a b := (List.isChain_cons_cons.mp hc).1
      have hpos_bt : ∀ x ∈ b :: t, (x.2.1 = 0 ∨ x.2.1 = 1) → 1 ≤ x.1 :=
        fun x hx ↦ hpos01 x (List.mem_cons_of_mem a hx)
      have hb_ne2 : ∀ t', b :: t ≠ (0, ⟨2, by decide⟩) :: t' := by
        intro t' hbt
        have hb2 : b = (0, ⟨2, by decide⟩) := (List.cons.inj hbt).1
        rw [hb2, konanMsStep_def] at hc_ab
        rcases hc_ab with hs | ⟨_, _, h7⟩ | ⟨heq, h4, _⟩
        · rw [msStep_def] at hs
          rcases hs with h1 | ⟨_, h2⟩
          · dsimp at h1; omega
          · by_cases hp : aabIsPrimary a.2
            · simp only [hp, ↓reduceIte, Fin.le_def] at h2
              rcases a with ⟨_, ⟨at', hat'⟩⟩; dsimp only at h2 hp
              interval_cases at' <;> simp [aabIsPrimary_def] at hp
            · have hnp : aabIsPrimary a.2 = false := Bool.eq_false_iff.mpr hp
              simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at h2
              have ha01 : a.2.1 = 0 ∨ a.2.1 = 1 := by omega
              have := hpos01 a List.mem_cons_self ha01; omega
        · simp at h7
        · have ha4 : a = (0, ⟨4, by decide⟩) := Prod.ext heq (Fin.ext h4)
          exact hne42 t (by rw [ha4, hb2])
      have hb_ne42 : ∀ t', b :: t ≠ (0, ⟨4, by decide⟩) :: (0, ⟨2, by decide⟩) :: t' := by
        intro t' hbt
        obtain ⟨hb4, ht_eq⟩ := List.cons.inj hbt
        rw [hb4, konanMsStep_def] at hc_ab
        rcases hc_ab with hs | ⟨_, _, h7⟩ | ⟨_, _, h2⟩
        · rw [msStep_def] at hs
          rcases hs with h1 | ⟨h1, h2⟩
          · dsimp at h1; omega
          · by_cases hp : aabIsPrimary a.2
            · simp only [hp, ↓reduceIte, Fin.le_def] at h2
              rcases a with ⟨af, ⟨at', hat'⟩⟩; dsimp only at h1 h2 hp
              interval_cases at' <;> simp [aabIsPrimary_def] at hp
              refine hno342 0 (by simp [ht_eq]) ⟨rfl, ?_, ?_⟩
              · rw [List.getElem_cons_succ, List.getElem_cons_zero, hb4]; exact Prod.ext h1.symm rfl
              · rw [List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_cons_zero]
                simp [ht_eq, h1]
            · have hnp : aabIsPrimary a.2 = false := Bool.eq_false_iff.mpr hp
              simp only [hnp, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at h2
              rcases a with ⟨af, ⟨at', hat'⟩⟩; dsimp only at h1 h2 hp
              interval_cases at' <;> simp [aabIsPrimary_def] at hp
              · have := hpos01 (af, ⟨0, hat'⟩) List.mem_cons_self (Or.inl rfl); omega
              · have := hpos01 (af, ⟨1, hat'⟩) List.mem_cons_self (Or.inr rfl); omega
              · exact hne2 (b :: t) (by rw [h1])
        · simp at h7
        · simp at h2
      have hno_bt : ∀ k, ∀ hk : k + 2 < (b :: t).length,
          ¬ (((b :: t)[k]'(by omega)).2.1 = 3 ∧
            (b :: t)[k + 1]'(by omega) = (((b :: t)[k]'(by omega)).1, ⟨4, by decide⟩) ∧
            (b :: t)[k + 2]'hk = (((b :: t)[k]'(by omega)).1, ⟨2, by decide⟩)) := by
        intro k hk
        exact hno342 (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
      exact no_zero42_of_chain (b :: t) hc_bt hpos_bt hb_ne2 hb_ne42 hno_bt j'
        (by simp only [List.length_cons] at hj ⊢; omega)

/-- Construct `NoBadTriple l` from indexed `(0, 4), (0, 2)` and triple-avoidance hypotheses. -/
theorem noBadTriple_of_conditions :
    ∀ l : List (ℕ × Fin 10),
      (∀ j, ∀ hj : j + 1 < l.length,
        ¬ (l[j]'(by omega) = (0, ⟨4, by decide⟩) ∧ l[j + 1]'hj = (0, ⟨2, by decide⟩))) →
      (∀ j, ∀ hj : j + 2 < l.length,
        ¬ (((l[j]'(by omega)).2.1 = 8 ∨ (l[j]'(by omega)).2.1 = 9) ∧
          (l[j + 1]'(by omega)).1 = (l[j]'(by omega)).1 + 1 ∧
          (l[j + 1]'(by omega)).2.1 = 0 ∧
          (l[j + 2]'hj).1 = (l[j]'(by omega)).1 ∧ (l[j + 2]'hj).2.1 = 7)) →
      (∀ j, ∀ hj : j + 2 < l.length,
        ¬ (1 ≤ (l[j]'(by omega)).1 ∧ (l[j]'(by omega)).2.1 = 3 ∧
          (l[j + 1]'(by omega)).1 = (l[j]'(by omega)).1 ∧ (l[j + 1]'(by omega)).2.1 = 4 ∧
          (l[j + 2]'hj).1 = (l[j]'(by omega)).1 ∧ (l[j + 2]'hj).2.1 = 2)) →
      NoBadTriple l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | a :: b :: t, h042, h89, h342 => by
    have h042' : ∀ j, ∀ hj : j + 1 < (b :: t).length,
        ¬ ((b :: t)[j]'(by omega) = (0, ⟨4, by decide⟩) ∧
          (b :: t)[j + 1]'hj = (0, ⟨2, by decide⟩)) :=
      fun j hj ↦ h042 (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
    have h89' : ∀ j, ∀ hj : j + 2 < (b :: t).length,
        ¬ ((((b :: t)[j]'(by omega)).2.1 = 8 ∨ ((b :: t)[j]'(by omega)).2.1 = 9) ∧
          ((b :: t)[j + 1]'(by omega)).1 = ((b :: t)[j]'(by omega)).1 + 1 ∧
          ((b :: t)[j + 1]'(by omega)).2.1 = 0 ∧
          ((b :: t)[j + 2]'hj).1 = ((b :: t)[j]'(by omega)).1 ∧
          ((b :: t)[j + 2]'hj).2.1 = 7) :=
      fun j hj ↦ h89 (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
    have h342' : ∀ j, ∀ hj : j + 2 < (b :: t).length,
        ¬ (1 ≤ ((b :: t)[j]'(by omega)).1 ∧ ((b :: t)[j]'(by omega)).2.1 = 3 ∧
          ((b :: t)[j + 1]'(by omega)).1 = ((b :: t)[j]'(by omega)).1 ∧
          ((b :: t)[j + 1]'(by omega)).2.1 = 4 ∧
          ((b :: t)[j + 2]'hj).1 = ((b :: t)[j]'(by omega)).1 ∧
          ((b :: t)[j + 2]'hj).2.1 = 2) :=
      fun j hj ↦ h342 (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
    refine ⟨h042 0 (by simp), ?_, noBadTriple_of_conditions (b :: t) h042' h89' h342'⟩
    cases t with
    | nil => trivial
    | cons c t' => exact ⟨h89 0 (by simp), h342 0 (by simp)⟩

private theorem msStep_03_of_msStep_02 {a : ℕ × Fin 10}
    (h : msStep (0, ⟨2, by decide⟩) a) : msStep (0, ⟨3, by decide⟩) a := by
  rw [msStep_def] at h ⊢
  rcases h with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h1, ?_⟩
    have hnp2 : aabIsPrimary (⟨2, by decide⟩ : Fin 10) = false := by decide
    have hp3 : aabIsPrimary (⟨3, by decide⟩ : Fin 10) = true := by decide
    simp only [hnp2, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at h2
    simp only [hp3, ↓reduceIte, Fin.le_def]
    omega

/-- Exact invariants of `peelZeroBlocks l` when `a :: l` is a `konanMsStep`-chain with
`a ∈ {(0, 3), (0, 2)}`. -/
theorem peelZeroBlocks_chain_props :
    ∀ l : List (ℕ × Fin 10), ∀ a : ℕ × Fin 10,
      (a = (0, ⟨3, by decide⟩) ∨ a = (0, ⟨2, by decide⟩)) →
      (a :: l).IsChain konanMsStep →
      let zr := peelZeroBlocks l
      (∀ z ∈ zr.1, z = 0) ∧ l = zr.1.flatMap blockOf ++ zr.2 ∧
        zr.2 = l.drop (2 * zr.1.length) ∧ zr.2.IsChain konanMsStep ∧
        (∀ h ∈ zr.2.head?, msStep (0, ⟨3, by decide⟩) h) ∧
        (∀ t, zr.2 ≠ (0, ⟨2, by decide⟩) :: t) ∧
        (∀ t, zr.2 ≠ (0, ⟨4, by decide⟩) :: (0, ⟨2, by decide⟩) :: t)
  | l, a, ha, hc => by
    have hnot_02 : ∀ t, l ≠ (0, ⟨2, by decide⟩) :: t := by
      intro t hl; rw [hl, List.isChain_cons_cons, konanMsStep_def] at hc
      rcases hc.1 with hs | ⟨_, _, h7⟩ | ⟨_, h4, _⟩
      · rw [msStep_def] at hs
        rcases hs with h1 | ⟨_, hcol⟩
        · rcases ha with rfl | rfl <;> dsimp at h1 <;> omega
        · rcases ha with rfl | rfl
          · have hp3 : aabIsPrimary (⟨3, by decide⟩ : Fin 10) = true := by decide
            simp only [hp3, ↓reduceIte, Fin.le_def] at hcol; exact absurd hcol (by decide)
          · have hnp2 : aabIsPrimary (⟨2, by decide⟩ : Fin 10) = false := by decide
            simp only [hnp2, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hcol
            exact absurd hcol (by decide)
      · simp at h7
      · rcases ha with rfl | rfl <;> simp at h4
    have hstep03 : ∀ h ∈ l.head?, msStep (0, ⟨3, by decide⟩) h := by
      intro h hh
      cases l with
      | nil => simp at hh
      | cons h' t' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh; subst hh
        rw [List.isChain_cons_cons, konanMsStep_def] at hc
        rcases hc.1 with hs | ⟨h1, _, _⟩ | ⟨_, h4, _⟩
        · exact ha.elim (fun heq ↦ heq ▸ hs) (fun heq ↦ msStep_03_of_msStep_02 (heq ▸ hs))
        · rcases ha with rfl | rfl <;> dsimp at h1 <;> omega
        · rcases ha with rfl | rfl <;> simp at h4
    have hc_l : l.IsChain konanMsStep := by
      cases l with | nil => exact .nil | cons _ _ => exact (List.isChain_cons_cons.mp hc).2
    cases l with
    | nil =>
      refine ⟨by simp [peelZeroBlocks_nil], by simp [peelZeroBlocks_nil],
        by simp [peelZeroBlocks_nil], hc_l, hstep03, hnot_02,
        fun t h ↦ by simp [peelZeroBlocks_nil] at h⟩
    | cons x l1 =>
      cases l1 with
      | nil =>
        refine ⟨by simp [peelZeroBlocks_singleton], by simp [peelZeroBlocks_singleton],
          by simp [peelZeroBlocks_singleton], hc_l, hstep03, hnot_02,
          fun t h ↦ by simp [peelZeroBlocks_singleton] at h⟩
      | cons y t =>
        by_cases h042 : x.1 = 0 ∧ x.2.1 = 4 ∧ y.1 = 0 ∧ y.2.1 = 2
        · have hx_eq : x = (0, ⟨4, by decide⟩) := Prod.ext h042.1 (Fin.ext h042.2.1)
          have hy_eq : y = (0, ⟨2, by decide⟩) := Prod.ext h042.2.2.1 (Fin.ext h042.2.2.2)
          have hc_yt : ((0, ⟨2, by decide⟩) :: t).IsChain konanMsStep :=
            hy_eq ▸ (List.isChain_cons_cons.mp hc_l).2
          obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7⟩ :=
            peelZeroBlocks_chain_props t (0, ⟨2, by decide⟩) (Or.inr rfl) hc_yt
          have hpeel : peelZeroBlocks (x :: y :: t) =
              (0 :: (peelZeroBlocks t).1, (peelZeroBlocks t).2) := by
            rw [peelZeroBlocks_cons_cons, ite_eq_left h042]
          rw [hpeel]
          refine ⟨fun z hz ↦ (List.mem_cons.mp hz).elim id (ih1 z), ?_, ?_, ih4, ih5, ih6, ih7⟩
          · rw [List.flatMap_cons, hx_eq, hy_eq, blockOf_def]
            simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, List.cons_append, List.nil_append]
            exact congrArg ((0, ⟨4, by decide⟩) :: (0, ⟨2, by decide⟩) :: ·) ih2
          · rw [List.length_cons, show 2 * ((peelZeroBlocks t).1.length + 1) =
              (2 * (peelZeroBlocks t).1.length + 1) + 1 by omega,
              List.drop_succ_cons, List.drop_succ_cons]
            exact ih3
        · have hne42 : ∀ t', x :: y :: t ≠ (0, ⟨4, by decide⟩) :: (0, ⟨2, by decide⟩) :: t' :=
            fun _ heq ↦ by
              obtain ⟨rfl, rfl, _⟩ := List.cons.inj heq
              exact h042 ⟨rfl, rfl, rfl, rfl⟩
          have hpeel : peelZeroBlocks (x :: y :: t) = ([], x :: y :: t) := by
            rw [peelZeroBlocks_cons_cons, ite_eq_right h042]
          rw [hpeel]; exact ⟨by simp, by simp, by simp, hc_l, hstep03, hnot_02, hne42⟩
termination_by l => l.length

/-- Every element of a `(0, 4), (0, 2)`-free `konanMsStep`-chain `l` whose head steps from
`(0, 3)` satisfies `msStep (0, 3) x`. -/
theorem msStep_03_of_zr2 :
    ∀ l : List (ℕ × Fin 10), l.IsChain konanMsStep →
      (∀ j, ∀ hj : j + 1 < l.length,
        ¬ (l[j]'(by omega) = (0, ⟨4, by decide⟩) ∧ l[j + 1]'hj = (0, ⟨2, by decide⟩))) →
      (∀ h ∈ l.head?, msStep (0, ⟨3, by decide⟩) h) →
      ∀ x ∈ l, msStep (0, ⟨3, by decide⟩) x
  | [], _, _, _, _, hx => by cases hx
  | a :: t, hc, hno, hhd, x, hx => by
    have ha3 : msStep (0, ⟨3, by decide⟩) a := hhd a rfl
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha3
    · cases t with
      | nil => cases hx'
      | cons b t' =>
        have hstep : konanMsStep a b := (List.isChain_cons_cons.mp hc).1
        have hb3 : msStep (0, ⟨3, by decide⟩) b := by
          rw [konanMsStep_def] at hstep
          rcases hstep with hs | ⟨_, _, h7⟩ | ⟨heq, h4, h2⟩
          · exact msStep_trans ha3 hs
          · by_cases hb0 : b.1 = 0
            · rw [msStep_def]; refine Or.inr ⟨hb0.symm, ?_⟩
              have hp3 : aabIsPrimary (3 : Fin 10) = true := by decide
              simp [hp3, Fin.le_def, h7]
            · exact Or.inl (by omega)
          · by_cases ha0 : a.1 = 0
            · exfalso
              have hbad := hno 0 (by simp)
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hbad
              exact hbad ⟨Prod.ext ha0 (Fin.ext h4), Prod.ext (by omega) (Fin.ext h2)⟩
            · exact Or.inl (by omega)
        have hc_bt : (b :: t').IsChain konanMsStep := (List.isChain_cons_cons.mp hc).2
        have hno_bt : ∀ j, ∀ hj : j + 1 < (b :: t').length,
            ¬ ((b :: t')[j]'(by omega) = (0, ⟨4, by decide⟩) ∧
              (b :: t')[j + 1]'hj = (0, ⟨2, by decide⟩)) :=
          fun j hj ↦ hno (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
        exact msStep_03_of_zr2 (b :: t') hc_bt hno_bt (fun h hh ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh; exact hh ▸ hb3)
          x hx'

/-- Translate the three forbidden-triple conditions from `pl : List (ℕ × Bool)` to
`kt = pl.map toAABLevelColor`. -/
theorem toAABLevelColor_triple_mem {n : ℕ}
    (x : {μ : Partition n × Finset ℕ // IsDistinctOverpartition μ}) :
    let pl := (distinctOverpartEquivList n x).1
    let kt := pl.map toAABLevelColor
    (∀ a ∈ pl, ¬ (a.2 = true ∧ (a.1 = 1 ∨ a.1 = 2))) →
    (∀ i, 1 ≤ i → ¬ ((5 * i - 1, false) ∈ pl ∧ (5 * i + 3, true) ∈ pl ∧
      (5 * i + 7, true) ∈ pl)) →
    (∀ i, 1 ≤ i → ¬ ((5 * i - 2, false) ∈ pl ∧ (5 * i + 3, true) ∈ pl ∧
      (5 * i + 7, true) ∈ pl)) →
    (∀ i, 2 ≤ i → ¬ ((5 * i - 4, false) ∈ pl ∧ (5 * i, true) ∈ pl ∧
      (5 * i + 5, false) ∈ pl)) →
    (∀ i, 1 ≤ i → ¬ ((i, ⟨9, by decide⟩) ∈ kt ∧ (i + 2, ⟨0, by decide⟩) ∈ kt ∧
      (i + 2, ⟨7, by decide⟩) ∈ kt)) ∧
    (∀ i, 1 ≤ i → ¬ ((i, ⟨8, by decide⟩) ∈ kt ∧ (i + 2, ⟨0, by decide⟩) ∈ kt ∧
      (i + 2, ⟨7, by decide⟩) ∈ kt)) ∧
    (∀ i, 2 ≤ i → ¬ ((i, ⟨3, by decide⟩) ∈ kt ∧ (i + 1, ⟨4, by decide⟩) ∈ kt ∧
      (i + 2, ⟨2, by decide⟩) ∈ kt)) := by
  intro pl kt hvalid h1 h2 h3
  have hback {k : ℕ} {t : Fin 10} (hkt : (k, t) ∈ kt) : ofAABLevelColor (k, t) ∈ pl := by
    obtain ⟨a, ha, hae⟩ := List.mem_map.mp hkt
    have hpos := (distinctOverpartEquivList n x).2.2.1 a ha
    have heq := (ofAABLevelColor_toAABLevelColor hpos (hvalid a ha)).2
    rw [hae] at heq; exact heq ▸ ha
  refine ⟨fun i hi ⟨m1, m2, m3⟩ ↦ h1 i hi ⟨?_, ?_, ?_⟩,
    fun i hi ⟨m1, m2, m3⟩ ↦ h2 i hi ⟨?_, ?_, ?_⟩,
    fun i hi ⟨m1, m2, m3⟩ ↦ h3 i hi ⟨?_, ?_, ?_⟩⟩ <;>
    simpa [ofAABLevelColor_def] using
      (by first | exact hback m1 | exact hback m2 | exact hback m3)

/-- Transfer `kt`-level triple avoidance down to `l = km.drop off`. -/
theorem kt_avoid_drop (off : ℕ) (km kt : List (ℕ × Fin 10)) (hkt_eq : kt = konanMsToKt 1 km)
    (l : List (ℕ × Fin 10)) (hl_drop : l = km.drop off)
    (h1 : ∀ i, 1 ≤ i → ¬ ((i, ⟨9, by decide⟩) ∈ kt ∧ (i + 2, ⟨0, by decide⟩) ∈ kt ∧
      (i + 2, ⟨7, by decide⟩) ∈ kt))
    (h2 : ∀ i, 1 ≤ i → ¬ ((i, ⟨8, by decide⟩) ∈ kt ∧ (i + 2, ⟨0, by decide⟩) ∈ kt ∧
      (i + 2, ⟨7, by decide⟩) ∈ kt))
    (h3 : ∀ i, 2 ≤ i → ¬ ((i, ⟨3, by decide⟩) ∈ kt ∧ (i + 1, ⟨4, by decide⟩) ∈ kt ∧
      (i + 2, ⟨2, by decide⟩) ∈ kt)) :
    (∀ j, ∀ hj : j + 2 < l.length,
      ¬ (((l[j]'(by omega)).2.1 = 8 ∨ (l[j]'(by omega)).2.1 = 9) ∧
        (l[j + 1]'(by omega)).1 = (l[j]'(by omega)).1 + 1 ∧ (l[j + 1]'(by omega)).2.1 = 0 ∧
        (l[j + 2]'hj).1 = (l[j]'(by omega)).1 ∧ (l[j + 2]'hj).2.1 = 7)) ∧
    (∀ j, ∀ hj : j + 2 < l.length,
      ¬ (2 ≤ (l[j]'(by omega)).1 + 1 + (off + j) ∧ (l[j]'(by omega)).2.1 = 3 ∧
        (l[j + 1]'(by omega)).1 = (l[j]'(by omega)).1 ∧ (l[j + 1]'(by omega)).2.1 = 4 ∧
        (l[j + 2]'hj).1 = (l[j]'(by omega)).1 ∧ (l[j + 2]'hj).2.1 = 2)) := by
  have hmem_kt {j : ℕ} (hj : j < l.length) : (l[j].1 + 1 + (off + j), l[j].2) ∈ kt := by
    have hj_km : off + j < km.length := by
      have hlen : l.length = km.length - off := by rw [hl_drop, List.length_drop]
      omega
    have heq := getElem_konanMsToKt 1 km (off + j) hj_km
    have hmem : (konanMsToKt 1 km)[off + j]'(by rw [konanMsToKt_length]; exact hj_km) ∈
        konanMsToKt 1 km := List.getElem_mem _
    rw [heq] at hmem
    have hl : l[j] = km[off + j] := by simp [hl_drop]
    rw [← hkt_eq, ← hl] at hmem
    exact hmem
  refine ⟨fun j hj ⟨hc89, h1b, h2b, h1c, h2c⟩ ↦ ?_,
    fun j hj ⟨hi2, h3a, h1b, h2b, h1c, h2c⟩ ↦ ?_⟩
  · let i := l[j].1 + 1 + (off + j)
    have hm2 : (i + 2, ⟨0, by decide⟩) ∈ kt := by
      have hm := hmem_kt (by omega : j + 1 < l.length)
      rwa [show (l[j + 1].1 + 1 + (off + (j + 1)), l[j + 1].2) = (i + 2, ⟨0, by decide⟩) from
        Prod.ext (by dsimp [i]; omega) (Fin.ext h2b)] at hm
    have hm3 : (i + 2, ⟨7, by decide⟩) ∈ kt := by
      have hm := hmem_kt (by omega : j + 2 < l.length)
      rwa [show (l[j + 2].1 + 1 + (off + (j + 2)), l[j + 2].2) = (i + 2, ⟨7, by decide⟩) from
        Prod.ext (by dsimp [i]; omega) (Fin.ext h2c)] at hm
    rcases hc89 with h8 | h9
    · have hm1 : (i, ⟨8, by decide⟩) ∈ kt := by
        have hm := hmem_kt (by omega : j < l.length)
        rwa [show (l[j].1 + 1 + (off + j), l[j].2) = (i, ⟨8, by decide⟩) from
          Prod.ext rfl (Fin.ext h8)] at hm
      exact h2 i (by omega) ⟨hm1, hm2, hm3⟩
    · have hm1 : (i, ⟨9, by decide⟩) ∈ kt := by
        have hm := hmem_kt (by omega : j < l.length)
        rwa [show (l[j].1 + 1 + (off + j), l[j].2) = (i, ⟨9, by decide⟩) from
          Prod.ext rfl (Fin.ext h9)] at hm
      exact h1 i (by omega) ⟨hm1, hm2, hm3⟩
  · let i := l[j].1 + 1 + (off + j)
    have hm1 : (i, ⟨3, by decide⟩) ∈ kt := by
      have hm := hmem_kt (by omega : j < l.length)
      rwa [show (l[j].1 + 1 + (off + j), l[j].2) = (i, ⟨3, by decide⟩) from
        Prod.ext rfl (Fin.ext h3a)] at hm
    have hm2 : (i + 1, ⟨4, by decide⟩) ∈ kt := by
      have hm := hmem_kt (by omega : j + 1 < l.length)
      rwa [show (l[j + 1].1 + 1 + (off + (j + 1)), l[j + 1].2) = (i + 1, ⟨4, by decide⟩) from
        Prod.ext (by dsimp [i]; omega) (Fin.ext h2b)] at hm
    have hm3 : (i + 2, ⟨2, by decide⟩) ∈ kt := by
      have hm := hmem_kt (by omega : j + 2 < l.length)
      rwa [show (l[j + 2].1 + 1 + (off + (j + 2)), l[j + 2].2) = (i + 2, ⟨2, by decide⟩) from
        Prod.ext (by dsimp [i]; omega) (Fin.ext h2c)] at hm
    exact h3 i hi2 ⟨hm1, hm2, hm3⟩

end Papers.arxiv_2207_12366
