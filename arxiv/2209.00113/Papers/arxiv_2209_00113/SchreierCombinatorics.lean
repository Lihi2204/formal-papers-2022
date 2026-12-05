module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Maślany, "Isometries of
   combinatorial Tsirelson spaces", arXiv:2209.00113, https://arxiv.org/abs/2209.00113, DOI:
   https://doi.org/10.1090/proc/16465. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.SchreierFamily

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Combinatorial Lemmas for Schreier Families $\mathcal{S}_\alpha$ ($\alpha \ge 2$)

This module isolates the finite-set combinatorics on regular families and countable Schreier
families $\mathcal{S}_\alpha$ ($2 \le \alpha < \omega_1$) used in Section 4 of Natalia Maślany,
*Isometries of combinatorial Tsirelson spaces* (`arXiv:2209.00113v1`).

## Main declarations

* `Papers.arxiv_2209_00113.not_insert_lt_of_union_maximal_schreierSucc`:
  if $B_1 < \dots < B_n$ are maximal $\mathcal{F}$-sets ($\mathcal{F}$ regular) and
  $a \le n$ satisfies $a < \min B_1$, then $\{a\} \cup \bigcup_{s=1}^n B_s \notin \mathcal{F}[1]$.
* `Papers.arxiv_2209_00113.exists_intermediate_schreier_ordinal`:
  for $2 \le \alpha < \omega_1$ and $1 \le j \le n$, produces an intermediate countable ordinal
  $1 \le \gamma < \omega_1$ and threshold $k_{\mathrm{ord}} \le n + 1$ bridging $\mathcal{S}_\alpha$
  and $\mathcal{S}_\gamma[1]$.
* `Papers.arxiv_2209_00113.bmin_image_mem_schreierSucc`:
  regroups the $(m + 1)$ block minima above $(n + 1)$ into an $\mathcal{F}_\gamma[1]$-admissible
  family when $j_0, \dots, j_{m-1}$ is partitioned into $n$ maximal $\mathcal{F}_\gamma$-blocks.
-/

public section

namespace Papers.arxiv_2209_00113

open PaperLib
open CombinatorialTsirelson
open scoped BigOperators Ordinal

private lemma isRegular_not_insert_lt_min_of_isMaximal {ℱ : Set (Finset ℕ+)} (hreg : IsRegular ℱ)
    {B : Finset ℕ+} (hB_ne : B.Nonempty) (hB_max : IsMaximal ℱ B)
    {a : ℕ+} (ha : a < B.min' hB_ne) :
    insert a B ∉ ℱ := by
  intro hins
  let m : ℕ := B.card
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr hB_ne
  let e : Fin m ↪o ℕ+ := B.orderEmbOfFin rfl
  let top : ℕ+ := B.max' hB_ne + 1
  have htop_gt : ∀ r : Fin m, e r < top := fun r ↦
    lt_of_le_of_lt (Finset.le_max' B _ (Finset.orderEmbOfFin_mem B rfl r)) (PNat.lt_succ_self _)
  let f : Fin (m + 1) → ℕ+ := fun i ↦
    if hi : i.val = 0 then a else e ⟨i.val - 1, by omega⟩
  let g : Fin (m + 1) → ℕ+ := fun i ↦
    if hi : i.val < m then e ⟨i.val, hi⟩ else top
  have hf_mono : StrictMono f := by
    intro i j hij
    dsimp only [f]
    by_cases hi : i.val = 0
    · rw [dite_eq_left hi, dite_eq_right (by omega : ¬ j.val = 0)]
      exact lt_of_lt_of_le ha (Finset.min'_le B _ (Finset.orderEmbOfFin_mem B rfl _))
    · rw [dite_eq_right hi, dite_eq_right (by omega : ¬ j.val = 0)]
      exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hg_mono : StrictMono g := by
    intro i j hij
    dsimp only [g]
    by_cases hj : j.val < m
    · rw [dite_eq_left (by omega : i.val < m), dite_eq_left hj]
      exact e.strictMono (Fin.mk_lt_mk.mpr hij)
    · rw [dite_eq_left (by omega : i.val < m), dite_eq_right hj]
      exact htop_gt _
  have hfg : ∀ i : Fin (m + 1), f i ≤ g i := by
    intro i
    dsimp only [f, g]
    by_cases hi0 : i.val = 0
    · rw [dite_eq_left hi0, dite_eq_left (by omega : i.val < m)]
      exact le_of_lt (lt_of_lt_of_le ha (Finset.min'_le B _ (Finset.orderEmbOfFin_mem B rfl _)))
    · rw [dite_eq_right hi0]
      split_ifs with him
      · exact e.monotone (Fin.mk_le_mk.mpr (by omega))
      · exact le_of_lt (htop_gt _)
  have himg_f : Finset.univ.image f = insert a B := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [f]
      split_ifs with hi0
      · exact Or.inl rfl
      · exact Or.inr (Finset.orderEmbOfFin_mem B rfl _)
    · rintro (rfl | hxB)
      · exact ⟨⟨0, Nat.succ_pos m⟩, by simp [f]⟩
      · have hx_rng : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxB
        rcases hx_rng with ⟨r, rfl⟩
        exact ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, by simp [f]⟩
  have himg_g : Finset.univ.image g = insert top B := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [g]
      split_ifs with him
      · exact Or.inr (Finset.orderEmbOfFin_mem B rfl _)
      · exact Or.inl rfl
    · rintro (rfl | hxB)
      · exact ⟨⟨m, Nat.lt_succ_self m⟩, by simp [g]⟩
      · have hx_rng : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxB
        rcases hx_rng with ⟨r, rfl⟩
        exact ⟨⟨r.val, Nat.lt_succ_of_lt r.isLt⟩, by simp [g, r.isLt]⟩
  have htop_mem : insert top B ∈ ℱ :=
    himg_g ▸ hreg.spreading.image_of_strictMono hf_mono hg_mono hfg (himg_f ▸ hins)
  have hB_lt_top : ∀ b ∈ B, b < top := fun b hb ↦
    lt_of_le_of_lt (Finset.le_max' B b hb) (PNat.lt_succ_self _)
  exact (isMaximal_iff.mp hB_max).2 top hB_lt_top htop_mem

/-- If $B_0 < \dots < B_{n-1}$ are maximal sets in a regular family $\mathcal{F}$ and
$a \le n$ satisfies $a < \min B_0$, then
$\{a\} \cup \bigcup_{s=0}^{n-1} B_s \notin \mathcal{F}[1]$. -/
theorem not_insert_lt_of_union_maximal_schreierSucc {ℱ : Set (Finset ℕ+)}
    (hreg : IsRegular ℱ) {n : ℕ} (hn : 1 ≤ n) {B : Fin n → Finset ℕ+}
    (hB_ne : ∀ s, (B s).Nonempty)
    (hB_max : ∀ s, IsMaximal ℱ (B s))
    (hB_lt : ∀ {s₁ s₂ : Fin n}, s₁ < s₂ → FinsetLt (B s₁) (B s₂))
    {a : ℕ+} (ha_le : (a : ℕ) ≤ n) (ha_lt : a < (B ⟨0, hn⟩).min' (hB_ne ⟨0, hn⟩)) :
    insert a (Finset.univ.biUnion B) ∉ schreierSucc ℱ := by
  intro hmem
  rw [mem_schreierSucc_iff] at hmem
  rcases hmem with hemp | ⟨d, C, hd1, hC_ne, hC_mem, hC_low, hC_lt, hU⟩
  · exact Finset.insert_ne_empty a _ hemp
  · have ha_mem : a ∈ Finset.univ.biUnion C := hU ▸ Finset.mem_insert_self a _
    obtain ⟨r_init, _, har_init⟩ := Finset.mem_biUnion.mp ha_mem
    have hd_le_a : d ≤ (a : ℕ) := by
      rcases eq_or_ne r_init ⟨0, hd1⟩ with rfl | hne
      · exact hC_low a har_init
      · have hpos : ⟨0, hd1⟩ < r_init :=
          Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne))
        have hlt : (((C ⟨0, hd1⟩).min' (hC_ne ⟨0, hd1⟩)) : ℕ) < (a : ℕ) :=
          (finsetLt_iff.mp (hC_lt hpos)) _ (Finset.min'_mem _ (hC_ne ⟨0, hd1⟩)) a har_init
        have hlow := hC_low _ (Finset.min'_mem _ (hC_ne ⟨0, hd1⟩))
        omega
    have hr_ex : ∀ s : Fin n, ∃ i : Fin d, (B s).min' (hB_ne s) ∈ C i := by
      intro s
      have hm : (B s).min' (hB_ne s) ∈ Finset.univ.biUnion C :=
        hU ▸ Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.min'_mem _ _⟩)
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
      exact ⟨i, hi⟩
    let r : Fin n → Fin d := fun s ↦ Classical.choose (hr_ex s)
    have hr_mem : ∀ s : Fin n, (B s).min' (hB_ne s) ∈ C (r s) :=
      fun s ↦ Classical.choose_spec (hr_ex s)
    have hr_mono : StrictMono r := by
      intro s₁ s₂ hs
      rcases lt_trichotomy (r s₁) (r s₂) with hlt | heq | hgt
      · exact hlt
      · exfalso
        have hnot_sub : ¬ (insert ((B s₂).min' (hB_ne s₂)) (B s₁) ⊆ C (r s₁)) := by
          intro hsub
          have hins_mem : insert ((B s₂).min' (hB_ne s₂)) (B s₁) ∈ ℱ :=
            isHereditary_iff.mp hreg.hereditary (hC_mem (r s₁)) hsub
          have hBs1_lt : ∀ b ∈ B s₁, b < (B s₂).min' (hB_ne s₂) := fun b hb ↦
            finsetLt_iff.mp (hB_lt hs) b hb _ (Finset.min'_mem _ _)
          exact (isMaximal_iff.mp (hB_max s₁)).2 _ hBs1_lt hins_mem
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨y, hy_ins, hy_not_C⟩ := hnot_sub
        have hyB1 : y ∈ B s₁ := by
          rcases Finset.mem_insert.mp hy_ins with rfl | hyB1
          · exact absurd (heq ▸ hr_mem s₂) hy_not_C
          · exact hyB1
        have hy_mem : y ∈ Finset.univ.biUnion C :=
          hU ▸ Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨s₁, Finset.mem_univ _, hyB1⟩)
        obtain ⟨r', _, hyr'⟩ := Finset.mem_biUnion.mp hy_mem
        rcases lt_trichotomy r' (r s₁) with hlt' | rfl | hgt'
        · have h1 : (y : ℕ) < (((B s₁).min' (hB_ne s₁)) : ℕ) :=
            (finsetLt_iff.mp (hC_lt hlt')) y hyr' _ (hr_mem s₁)
          have h2 : (((B s₁).min' (hB_ne s₁)) : ℕ) ≤ (y : ℕ) :=
            Finset.min'_le (B s₁) y hyB1
          omega
        · exact hy_not_C hyr'
        · have h1 : (((B s₂).min' (hB_ne s₂)) : ℕ) < (y : ℕ) :=
            (finsetLt_iff.mp (hC_lt hgt')) _ (heq ▸ hr_mem s₂) y hyr'
          have h2 : (y : ℕ) < (((B s₂).min' (hB_ne s₂)) : ℕ) :=
            (finsetLt_iff.mp (hB_lt hs)) y hyB1 _ (Finset.min'_mem _ _)
          omega
      · exfalso
        have h1 : (((B s₂).min' (hB_ne s₂)) : ℕ) < (((B s₁).min' (hB_ne s₁)) : ℕ) :=
          (finsetLt_iff.mp (hC_lt hgt)) _ (hr_mem s₂) _ (hr_mem s₁)
        have h2 : (((B s₁).min' (hB_ne s₁)) : ℕ) < (((B s₂).min' (hB_ne s₂)) : ℕ) :=
          finsetLt_iff.mp (hB_lt hs) _ (Finset.min'_mem _ _) _ (Finset.min'_mem _ _)
        omega
    have hr0_le : r_init ≤ r ⟨0, hn⟩ := by
      by_contra hnot
      have hlt_a := (finsetLt_iff.mp (hC_lt (not_le.mp hnot))) _ (hr_mem ⟨0, hn⟩) a har_init
      exact not_lt_of_gt ha_lt hlt_a
    have hcard_le : n + 1 ≤ d := by
      rcases lt_or_eq_of_le hr0_le with hr0_gt | heq
      · let f_inj : Fin (n + 1) → Fin d := fun k ↦
          if hk : k.val = 0 then r_init else r ⟨k.val - 1, by omega⟩
        have hf_mono : StrictMono f_inj := by
          intro i j hij
          dsimp only [f_inj]
          by_cases hi : i.val = 0
          · rw [dite_eq_left hi, dite_eq_right (by omega : ¬ j.val = 0)]
            exact lt_of_lt_of_le hr0_gt (hr_mono.monotone (Fin.mk_le_mk.mpr (by omega)))
          · rw [dite_eq_right hi, dite_eq_right (by omega : ¬ j.val = 0)]
            exact hr_mono (Fin.mk_lt_mk.mpr (by omega))
        have hc := Fintype.card_le_of_injective f_inj hf_mono.injective
        simpa using hc
      · have hind : ∀ k : ℕ, ∀ (s : Fin n) (xs : ℕ+),
            n - 1 - s.val = k → xs < (B s).min' (hB_ne s) → xs ∈ C (r s) →
            n - s.val + 1 ≤ d - (r s).val := by
          intro k
          refine Nat.strongRecOn k fun k ih s xs _ hxs_lt hxs_mem ↦ ?_
          have hnot_sub : ¬ (insert xs (B s) ⊆ C (r s)) := by
            intro hsub
            have hins_mem : insert xs (B s) ∈ ℱ :=
              isHereditary_iff.mp hreg.hereditary (hC_mem (r s)) hsub
            exact isRegular_not_insert_lt_min_of_isMaximal hreg (hB_ne s) (hB_max s) hxs_lt hins_mem
          rw [Finset.not_subset] at hnot_sub
          obtain ⟨y, hy_ins, hy_not_C⟩ := hnot_sub
          have hyBs : y ∈ B s := by
            rcases Finset.mem_insert.mp hy_ins with rfl | hyBs
            · exact absurd hxs_mem hy_not_C
            · exact hyBs
          have hy_mem : y ∈ Finset.univ.biUnion C :=
            hU ▸ Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hyBs⟩)
          obtain ⟨r', _, hyr'⟩ := Finset.mem_biUnion.mp hy_mem
          have hrs_lt_r' : r s < r' := by
            rcases lt_trichotomy r' (r s) with hlt' | rfl | hgt'
            · have h1 : (y : ℕ) < (((B s).min' (hB_ne s)) : ℕ) :=
                (finsetLt_iff.mp (hC_lt hlt')) y hyr' _ (hr_mem s)
              have h2 : (((B s).min' (hB_ne s)) : ℕ) ≤ (y : ℕ) :=
                Finset.min'_le (B s) y hyBs
              omega
            · exact absurd hyr' hy_not_C
            · exact hgt'
          by_cases hs_last : s.val + 1 = n
          · have h1 : (r s).val < r'.val := hrs_lt_r'
            have h2 : r'.val < d := r'.isLt
            omega
          · let t : Fin n := ⟨s.val + 1, by omega⟩
            have hy_lt_Bt : y < (B t).min' (hB_ne t) :=
              finsetLt_iff.mp (hB_lt (Fin.mk_lt_mk.mpr (by omega)))
                y hyBs _ (Finset.min'_mem _ _)
            have hr'_le_rt : r' ≤ r t := by
              by_contra hnot
              have h1 : (((B t).min' (hB_ne t)) : ℕ) < (y : ℕ) :=
                (finsetLt_iff.mp (hC_lt (not_le.mp hnot))) _ (hr_mem t) y hyr'
              have h2 : (y : ℕ) < (((B t).min' (hB_ne t)) : ℕ) := hy_lt_Bt
              omega
            rcases lt_or_eq_of_le hr'_le_rt with hr'_lt_rt | hr'_eq_rt
            · let rem : ℕ := n - s.val
              let f_inj : Fin (rem + 1) → Fin d := fun idx ↦
                if h0 : idx.val = 0 then r s
                else if h1 : idx.val = 1 then r'
                else r ⟨s.val + (idx.val - 1), by dsimp only [rem] at *; omega⟩
              have hf_mono : StrictMono f_inj := by
                intro i j hij
                have hij' : i.val < j.val := hij
                have hj_lt : j.val < rem + 1 := j.isLt
                dsimp only [rem] at hj_lt
                dsimp only [f_inj]
                by_cases hi0 : i.val = 0
                · rw [dite_eq_left hi0, dite_eq_right (by omega : ¬ j.val = 0)]
                  by_cases hj1 : j.val = 1
                  · rw [dite_eq_left hj1]; exact hrs_lt_r'
                  · rw [dite_eq_right hj1]
                    exact lt_trans hrs_lt_r'
                      (lt_of_lt_of_le hr'_lt_rt
                        (hr_mono.monotone (Fin.mk_le_mk.mpr (by omega))))
                · rw [dite_eq_right hi0, dite_eq_right (by omega : ¬ j.val = 0)]
                  by_cases hi1 : i.val = 1
                  · rw [dite_eq_left hi1, dite_eq_right (by omega : ¬ j.val = 1)]
                    exact lt_of_lt_of_le hr'_lt_rt
                      (hr_mono.monotone (Fin.mk_le_mk.mpr (by omega)))
                  · rw [dite_eq_right hi1, dite_eq_right (by omega : ¬ j.val = 1)]
                    exact hr_mono (Fin.mk_lt_mk.mpr (by omega))
              have hstep : ∀ idx : ℕ, (hidx : idx < rem + 1) →
                  (r s).val + idx ≤ (f_inj ⟨idx, hidx⟩).val := by
                intro idx; induction idx with
                | zero => intro _; dsimp only [f_inj]; rw [dite_eq_left rfl]; omega
                | succ idx ihidx =>
                  intro hidx
                  have h1 := ihidx (by omega)
                  have h2 : (f_inj ⟨idx, by omega⟩).val < (f_inj ⟨idx + 1, hidx⟩).val :=
                    hf_mono (Fin.mk_lt_mk.mpr (by omega))
                  omega
              have htop := hstep rem (Nat.lt_succ_self rem)
              have hlt_d := (f_inj ⟨rem, Nat.lt_succ_self rem⟩).isLt
              dsimp only [rem] at htop
              omega
            · rw [hr'_eq_rt] at hyr'
              have hrec := ih (n - 1 - t.val) (by dsimp only [t]; omega)
                t y rfl hy_lt_Bt hyr'
              have hrs_lt_rt : (r s).val < (r t).val :=
                hr_mono (Fin.mk_lt_mk.mpr (by omega))
              have hrt_lt_d : (r t).val < d := (r t).isLt
              dsimp only [t] at hrs_lt_rt hrec hrt_lt_d
              omega
        have h0 := hind (n - 1) ⟨0, hn⟩ a (by simp) ha_lt (heq ▸ har_init)
        have hr0_lt_d : (r ⟨0, hn⟩).val < d := (r ⟨0, hn⟩).isLt
        simp only [Nat.sub_zero] at h0
        omega
    omega

/-- For $2 \le \alpha < \omega_1$ and $1 \le j \le n$, there exist $1 \le \gamma < \omega_1$
and $k_{\mathrm{ord}} \le n + 1$ such that $\mathcal{S}_\gamma[1]$ subsets bounded below by
$k_{\mathrm{ord}}$ lie in $\mathcal{S}_\alpha$, while $\mathcal{S}_\alpha$-sets containing $j$
lie in $\mathcal{S}_\gamma[1]$. -/
theorem exists_intermediate_schreier_ordinal
    {sys : Ordinal.{0} → ℕ+ → Ordinal.{0}} (hsys : IsNestedFundamentalSeqSystem sys)
    {α : Ordinal.{0}} (hα2 : 2 ≤ α) (hα : α < ω₁) (n j : ℕ+) (hjn : j ≤ n) :
    ∃ (γ : Ordinal.{0}) (k_ord : ℕ+),
      1 ≤ γ ∧ γ < ω₁ ∧ k_ord ≤ ⟨(n : ℕ) + 1, Nat.succ_pos _⟩ ∧
      (∀ S ∈ schreierSucc (schreierFamily sys γ), (∀ a ∈ S, k_ord ≤ a) →
        S ∈ schreierFamily sys α) ∧
      (∀ A ∈ schreierFamily sys α, j ∈ A → A ∈ schreierSucc (schreierFamily sys γ)) := by
  have hfs := hsys.isFundamentalSeqSystem
  refine Ordinal.limitRecOn α (motive := fun α ↦ 2 ≤ α → α < ω₁ →
      ∃ (γ : Ordinal.{0}) (k_ord : ℕ+),
        1 ≤ γ ∧ γ < ω₁ ∧ k_ord ≤ ⟨(n : ℕ) + 1, Nat.succ_pos _⟩ ∧
        (∀ S ∈ schreierSucc (schreierFamily sys γ), (∀ a ∈ S, k_ord ≤ a) →
          S ∈ schreierFamily sys α) ∧
        (∀ A ∈ schreierFamily sys α, j ∈ A → A ∈ schreierSucc (schreierFamily sys γ)))
    (fun h2 _ ↦ (not_le_of_gt (by norm_num : (0 : Ordinal.{0}) < 2) h2).elim)
    (fun β _ h2 hlt ↦ ?_)
    (fun α hlim _ _ hlt ↦ ?_)
    hα2 hα
  · refine ⟨β, 1, ?_, (lt_add_one β).trans hlt, (by change (1 : ℕ) ≤ (n : ℕ) + 1; omega), ?_, ?_⟩
    · by_cases hβ0 : β = 0
      · subst hβ0
        exact False.elim (not_le_of_gt (by norm_num : (0 : Ordinal.{0}) + 1 < 2) h2)
      · exact Order.one_le_iff_pos.mpr (lt_of_le_of_ne bot_le (Ne.symm hβ0))
    · intro S hS _
      rwa [schreierFamily_add_one]
    · intro A hA _
      rwa [schreierFamily_add_one] at hA
  · let k_ord : ℕ+ := ⟨max (n : ℕ) 2, by omega⟩
    let γ : Ordinal.{0} := Ordinal.pred (sys α k_ord)
    have hpred : γ + 1 = sys α k_ord := hfs.pred_add_one_eq hlim hlt k_ord
    have hγ_lt : γ < ω₁ :=
      lt_of_le_of_lt (le_self_add.trans_eq hpred) (hfs.lt_omega_one hlim hlt k_ord)
    have h1_lt_k : (1 : ℕ+) < k_ord := by
      change 1 < max (n : ℕ) 2
      omega
    have hγ1 : 1 ≤ γ := by
      have h1_le : (1 : Ordinal.{0}) ≤ sys α 1 := hfs.one_le hlim hlt 1
      have hlt' : sys α 1 < γ + 1 := hpred ▸ hfs.strictMono hlim hlt h1_lt_k
      by_cases h0 : γ = 0
      · rw [h0, zero_add] at hlt'
        exact False.elim (not_lt_of_ge h1_le hlt')
      · exact Order.one_le_iff_pos.mpr (lt_of_le_of_ne bot_le (Ne.symm h0))
    have hk_le_n1 : k_ord ≤ ⟨(n : ℕ) + 1, Nat.succ_pos _⟩ := by
      change max (n : ℕ) 2 ≤ (n : ℕ) + 1
      exact max_le (Nat.le_succ _) (by have := n.pos; omega)
    refine ⟨γ, k_ord, hγ1, hγ_lt, hk_le_n1, ?_, ?_⟩
    · intro S hS hS_low
      rw [← schreierFamily_add_one, hpred] at hS
      rw [schreierFamily_limit hfs hlim hlt, mem_schreierLimit_iff]
      refine Or.inr ⟨k_ord, hS, ?_⟩
      rw [natLeFinset_iff]
      intro x hx
      exact hS_low x hx
    · intro A hA hjA
      rw [schreierFamily_limit hfs hlim hlt, mem_schreierLimit_iff] at hA
      rcases hA with rfl | ⟨r, hr_mem, hr_low⟩
      · exact empty_mem_schreierSucc _
      · have hr_le_k : r ≤ k_ord := by
          have h1 : (r : ℕ) ≤ (j : ℕ) := natLeFinset_iff.mp hr_low j hjA
          have h2 : (j : ℕ) ≤ (n : ℕ) := hjn
          change (r : ℕ) ≤ max (n : ℕ) 2
          omega
        rw [← schreierFamily_add_one, hpred]
        exact schreierFamily_seq_mono_of_isNested hsys hlim hlt hr_le_k hr_mem

/-- Regroups the $(m + 1)$ block minima `bmin` above $(n + 1)$ into an
$\mathcal{F}_\gamma[1]$-set when `jseq 0, ..., jseq (m - 1)` is partitioned into $n$ maximal
consecutive $\mathcal{F}_\gamma$-sets `B 0, ..., B (n - 1)`. -/
theorem bmin_image_mem_schreierSucc {ℱγ : Set (Finset ℕ+)} (hregγ : IsRegular ℱγ)
    (hS1γ : schreierOne ⊆ ℱγ) {n : ℕ} (hn : 1 ≤ n)
    {blkStart : ℕ → ℕ} {blkLen : ℕ → ℕ+}
    (hblkStart_zero : blkStart 0 = 0)
    (hblkStart_succ : ∀ s, blkStart (s + 1) = blkStart s + (blkLen s : ℕ))
    (hblkStart_mono : Monotone blkStart)
    {jseq : ℕ → ℕ+} (hj_mono : StrictMono jseq)
    {B : Fin n → Finset ℕ+}
    (hB_def : ∀ s : Fin n,
      B s = (Finset.Iic (blkLen s.val)).image fun r : ℕ+ ↦ jseq (blkStart s.val + (r : ℕ) - 1))
    (hB_max : ∀ s : Fin n, IsMaximal ℱγ (B s))
    {m : ℕ} (hm_def : m = blkStart n) (hm_ge : n + 1 ≤ m)
    {bmin : Fin (m + 1) → ℕ+} (hbmin_mono : StrictMono bmin)
    (hbmin_low : ∀ r : Fin (m + 1), n + 1 ≤ (bmin r : ℕ))
    (hj_lt_bmin : ∀ k : ℕ, (hk : k + 1 < m) → jseq k < bmin ⟨k + 1 + 1, by omega⟩) :
    Finset.univ.image bmin ∈ schreierSucc ℱγ := by
  rw [mem_schreierSucc_iff]
  let n₀ : ℕ := n - 1
  have hn₀_succ : n₀ + 1 = n := Nat.sub_add_cancel hn
  let lastLen : ℕ := (blkLen n₀ : ℕ)
  have hlastLen_pos : 1 ≤ lastLen := (blkLen n₀).pos
  have hm_eq_n₀ : m = blkStart n₀ + lastLen := by
    dsimp only [lastLen]
    rw [hm_def, ← hn₀_succ, hblkStart_succ]
  let S0 : Finset ℕ+ := {bmin ⟨0, Nat.succ_pos m⟩, bmin ⟨1, by omega⟩}
  have hS0_mem : S0 ∈ ℱγ := by
    apply hS1γ
    rw [mem_schreierOne_iff]
    refine Or.inr fun a ha ↦ ?_
    have hcard2 : S0.card ≤ 2 := Finset.card_insert_le _ _
    rcases Finset.mem_insert.mp ha with rfl | ha1
    · have := hbmin_low ⟨0, Nat.succ_pos m⟩; omega
    · rw [Finset.mem_singleton.mp ha1]
      have := hbmin_low ⟨1, by omega⟩; omega
  let Smid : Fin n₀ → Finset ℕ+ := fun s ↦
    (Finset.Ico (blkStart s.val + 1) (blkStart (s.val + 1) + 1)).image
      fun k ↦ bmin ⟨min (k + 1) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hSmid_ne : ∀ s : Fin n₀, (Smid s).Nonempty := fun s ↦
    ⟨bmin ⟨min (blkStart s.val + 1 + 1) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
      Finset.mem_image.mpr ⟨blkStart s.val + 1, Finset.mem_Ico.mpr ⟨le_rfl, by
        rw [hblkStart_succ]
        have := (blkLen s.val).pos
        omega⟩, rfl⟩⟩
  have hSmid_mem : ∀ s : Fin n₀, Smid s ∈ ℱγ := by
    intro s
    have hst_le : blkStart (s.val + 1) ≤ blkStart n₀ := hblkStart_mono (Nat.succ_le_of_lt s.isLt)
    have hsucc : blkStart (s.val + 1) = blkStart s.val + (blkLen s.val : ℕ) :=
      hblkStart_succ s.val
    let len_s : ℕ := (blkLen s.val : ℕ)
    let f_lo : Fin len_s → ℕ+ := fun i ↦ jseq (blkStart s.val + i.val)
    let f_hi : Fin len_s → ℕ+ := fun i ↦
      bmin ⟨blkStart s.val + i.val + 1 + 1, by
        have hi_lt : i.val < len_s := i.isLt
        dsimp only [len_s] at hi_lt
        omega⟩
    have hf_lo_mono : StrictMono f_lo := fun a b hab ↦ hj_mono (by
      have hab' : a.val < b.val := hab; omega)
    have hf_hi_mono : StrictMono f_hi := fun a b hab ↦ hbmin_mono (Fin.mk_lt_mk.mpr (by
      have hab' : a.val < b.val := hab; omega))
    have hfg : ∀ i : Fin len_s, f_lo i ≤ f_hi i := fun i ↦
      le_of_lt (hj_lt_bmin (blkStart s.val + i.val) (by
        have hi_lt : i.val < len_s := i.isLt
        dsimp only [len_s] at hi_lt
        omega))
    have himg_lo :
        Finset.univ.image f_lo = B ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _)⟩ := by
      ext z
      rw [hB_def]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f_lo, Finset.mem_Iic]
      constructor
      · rintro ⟨i, rfl⟩
        have hi_lt : i.val < len_s := i.isLt
        dsimp only [len_s] at hi_lt
        refine ⟨⟨i.val + 1, Nat.succ_pos i.val⟩, ?_, ?_⟩
        · change i.val + 1 ≤ (blkLen s.val : ℕ); omega
        · congr 1
      · rintro ⟨r, hr, rfl⟩
        have hr_pos : 1 ≤ (r : ℕ) := r.pos
        have hr_le : (r : ℕ) ≤ len_s := hr
        refine ⟨⟨(r : ℕ) - 1, by omega⟩, ?_⟩
        congr 1; dsimp only; omega
    have himg_hi : Finset.univ.image f_hi = Smid s := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f_hi, Smid, Finset.mem_Ico]
      constructor
      · rintro ⟨i, rfl⟩
        have hi_lt : i.val < len_s := i.isLt
        dsimp only [len_s] at hi_lt
        refine ⟨blkStart s.val + i.val + 1, ⟨by omega, by omega⟩, ?_⟩
        congr 1; ext; dsimp only; omega
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        refine ⟨⟨k - (blkStart s.val + 1), by omega⟩, ?_⟩
        congr 1; ext; dsimp only; omega
    rw [← himg_hi]
    exact hregγ.spreading.image_of_strictMono hf_lo_mono hf_hi_mono hfg
      (himg_lo ▸ (isMaximal_iff.mp
        (hB_max ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _)⟩)).1)
  by_cases hlast1 : lastLen = 1
  · have hm1 : m = blkStart n₀ + 1 := by linarith [hm_eq_n₀, hlast1]
    refine Or.inr ⟨n, fun q ↦
        if hq : q.val = 0 then S0 else Smid ⟨q.val - 1, by omega⟩,
      hn, ?_, ?_, ?_, ?_, ?_⟩
    · intro q; dsimp only; split_ifs
      · exact ⟨bmin ⟨0, Nat.succ_pos m⟩, Finset.mem_insert_self _ _⟩
      · exact hSmid_ne _
    · intro q; dsimp only; split_ifs
      · exact hS0_mem
      · exact hSmid_mem _
    · intro a ha
      dsimp only at ha
      rw [dite_eq_left rfl] at ha
      rcases Finset.mem_insert.mp ha with rfl | ha1
      · have := hbmin_low ⟨0, Nat.succ_pos m⟩; omega
      · rw [Finset.mem_singleton.mp ha1]
        have := hbmin_low ⟨1, by omega⟩; omega
    · intro q₁ q₂ hq
      have hqlt : q₁.val < q₂.val := hq
      have hq₂_lt : q₂.val < n := q₂.isLt
      rw [finsetLt_iff]
      intro a ha b hb
      dsimp only at ha hb
      rw [dite_eq_right (by omega : ¬ q₂.val = 0)] at hb
      rcases Finset.mem_image.mp hb with ⟨k₂, hk₂, rfl⟩
      rw [Finset.mem_Ico] at hk₂
      by_cases hq₁0 : q₁.val = 0
      · rw [dite_eq_left hq₁0] at ha
        have ha_le1 : a ≤ bmin ⟨1, by omega⟩ := by
          rcases Finset.mem_insert.mp ha with rfl | ha1
          · exact hbmin_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          · rw [Finset.mem_singleton.mp ha1]
        exact lt_of_le_of_lt ha_le1 (hbmin_mono (Fin.mk_lt_mk.mpr (by omega)))
      · rw [dite_eq_right hq₁0] at ha
        rcases Finset.mem_image.mp ha with ⟨k₁, hk₁, rfl⟩
        rw [Finset.mem_Ico] at hk₁
        dsimp only at hk₁ hk₂
        have hst_le : blkStart (q₁.val - 1 + 1) ≤ blkStart (q₂.val - 1) :=
          hblkStart_mono (by omega)
        have hst_n₀ : blkStart (q₂.val - 1 + 1) ≤ blkStart n₀ :=
          hblkStart_mono (by omega)
        simp only [Nat.min_eq_left (by omega : k₂ + 1 ≤ m)]
        exact hbmin_mono (Fin.mk_lt_mk.mpr (by omega))
    · ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨r, rfl⟩
        have hr_lt : r.val < m + 1 := r.isLt
        rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
        · refine ⟨⟨0, hn⟩, ?_⟩
          have hr_eq : r = ⟨0, Nat.succ_pos m⟩ := Fin.ext hr0
          rw [hr_eq]; simp [S0]
        · rcases eq_or_ne r.val 1 with hr1 | hrne1
          · refine ⟨⟨0, hn⟩, ?_⟩
            have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hr1
            rw [hr_eq]; simp [S0]
          · let k : ℕ := r.val - 1
            have hk_lt_n₀ : k < blkStart n₀ + 1 := by dsimp only [k]; omega
            have hex_s : ∃ s : ℕ, s < n₀ ∧ blkStart s + 1 ≤ k ∧ k < blkStart (s + 1) + 1 := by
              have hrec : ∀ N : ℕ, k < blkStart N + 1 →
                  ∃ s : ℕ, s < N ∧ blkStart s + 1 ≤ k ∧ k < blkStart (s + 1) + 1 := by
                intro N; induction N with
                | zero => rw [hblkStart_zero]; omega
                | succ N ihN =>
                  intro hkN
                  by_cases hkN' : k < blkStart N + 1
                  · obtain ⟨s, hsN, hs1, hs2⟩ := ihN hkN'
                    exact ⟨s, Nat.lt_succ_of_lt hsN, hs1, hs2⟩
                  · exact ⟨N, Nat.lt_succ_self N, not_lt.mp hkN', hkN⟩
              exact hrec n₀ (by omega)
            obtain ⟨s, hs_lt, hs1, hs2⟩ := hex_s
            refine ⟨⟨s + 1, by omega⟩, ?_⟩
            dsimp only
            rw [dite_eq_right (by omega : ¬ s + 1 = 0)]
            refine Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hs1, hs2⟩, ?_⟩
            congr 1; ext; dsimp only [k]; omega
      · rintro ⟨q, hzq⟩
        split_ifs at hzq
        · rcases Finset.mem_insert.mp hzq with rfl | hzq1
          · exact ⟨_, rfl⟩
          · rw [Finset.mem_singleton.mp hzq1]; exact ⟨_, rfl⟩
        · rcases Finset.mem_image.mp hzq with ⟨k, _, rfl⟩
          exact ⟨_, rfl⟩
  · have hlast2 : 2 ≤ lastLen := by omega
    let Slast : Finset ℕ+ :=
      (Finset.Ico (blkStart n₀ + 1) m).image fun k ↦
        bmin ⟨min (k + 1) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    have hSlast_ne : Slast.Nonempty :=
      ⟨bmin ⟨min (blkStart n₀ + 1 + 1) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
        Finset.mem_image.mpr ⟨blkStart n₀ + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩
    have hSlast_mem : Slast ∈ ℱγ := by
      let len_l : ℕ := lastLen - 1
      let f_lo : Fin len_l → ℕ+ := fun i ↦ jseq (blkStart n₀ + i.val)
      let f_hi : Fin len_l → ℕ+ := fun i ↦ bmin ⟨blkStart n₀ + i.val + 1 + 1, by
        have hi_lt : i.val < len_l := i.isLt; dsimp only [len_l] at hi_lt; omega⟩
      have hf_lo_mono : StrictMono f_lo := fun a b hab ↦ hj_mono (by
        have hab' : a.val < b.val := hab; omega)
      have hf_hi_mono : StrictMono f_hi := fun a b hab ↦ hbmin_mono (Fin.mk_lt_mk.mpr (by
        have hab' : a.val < b.val := hab; omega))
      have hfg : ∀ i : Fin len_l, f_lo i ≤ f_hi i := fun i ↦
        le_of_lt (hj_lt_bmin (blkStart n₀ + i.val) (by
          have hi_lt : i.val < len_l := i.isLt; dsimp only [len_l] at hi_lt; omega))
      have himg_lo_sub : Finset.univ.image f_lo ⊆ B ⟨n₀, by omega⟩ := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
        have hi_lt : i.val < len_l := i.isLt
        dsimp only [len_l] at hi_lt
        let r : ℕ+ := ⟨i.val + 1, Nat.succ_pos i.val⟩
        rw [hB_def]
        refine Finset.mem_image.mpr ⟨r, Finset.mem_Iic.mpr ?_, ?_⟩
        · change i.val + 1 ≤ lastLen; omega
        · congr 1
      have himg_hi : Finset.univ.image f_hi = Slast := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, f_hi, Slast, Finset.mem_Ico]
        constructor
        · rintro ⟨i, rfl⟩
          have hi_lt : i.val < len_l := i.isLt
          dsimp only [len_l] at hi_lt
          refine ⟨blkStart n₀ + i.val + 1, ⟨by omega, by omega⟩, ?_⟩
          congr 1; ext; dsimp only; omega
        · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
          refine ⟨⟨k - (blkStart n₀ + 1), by dsimp only [len_l]; omega⟩, ?_⟩
          congr 1; ext; dsimp only; omega
      rw [← himg_hi]
      exact hregγ.spreading.image_of_strictMono hf_lo_mono hf_hi_mono hfg
        (isHereditary_iff.mp hregγ.hereditary
          (isMaximal_iff.mp (hB_max ⟨n₀, by omega⟩)).1 himg_lo_sub)
    refine Or.inr ⟨n + 1, fun q ↦
        if hq0 : q.val = 0 then S0
        else if hqn : q.val < n then Smid ⟨q.val - 1, by omega⟩
        else Slast,
      Nat.succ_pos _, ?_, ?_, ?_, ?_, ?_⟩
    · intro q; dsimp only; split_ifs
      · exact ⟨bmin ⟨0, Nat.succ_pos m⟩, Finset.mem_insert_self _ _⟩
      · exact hSmid_ne _
      · exact hSlast_ne
    · intro q; dsimp only; split_ifs
      · exact hS0_mem
      · exact hSmid_mem _
      · exact hSlast_mem
    · intro a ha
      dsimp only at ha
      rw [dite_eq_left rfl] at ha
      rcases Finset.mem_insert.mp ha with rfl | ha1
      · have := hbmin_low ⟨0, Nat.succ_pos m⟩; omega
      · rw [Finset.mem_singleton.mp ha1]
        have := hbmin_low ⟨1, by omega⟩; omega
    · intro q₁ q₂ hq
      have hqlt : q₁.val < q₂.val := hq
      have hq₂_lt : q₂.val < n + 1 := q₂.isLt
      rw [finsetLt_iff]
      intro a ha b hb
      dsimp only at ha hb
      by_cases hq₁0 : q₁.val = 0
      · rw [dite_eq_left hq₁0] at ha
        have ha_le1 : a ≤ bmin ⟨1, by omega⟩ := by
          rcases Finset.mem_insert.mp ha with rfl | ha1
          · exact hbmin_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          · rw [Finset.mem_singleton.mp ha1]
        rw [dite_eq_right (by omega : ¬ q₂.val = 0)] at hb
        by_cases hq₂n : q₂.val < n
        · rw [dite_eq_left hq₂n] at hb
          rcases Finset.mem_image.mp hb with ⟨k₂, hk₂, rfl⟩
          rw [Finset.mem_Ico] at hk₂
          dsimp only at hk₂
          exact lt_of_le_of_lt ha_le1 (hbmin_mono (Fin.mk_lt_mk.mpr (by omega)))
        · rw [dite_eq_right hq₂n] at hb
          rcases Finset.mem_image.mp hb with ⟨k₂, hk₂, rfl⟩
          rw [Finset.mem_Ico] at hk₂
          simp only [Nat.min_eq_left (by omega : k₂ + 1 ≤ m)]
          exact lt_of_le_of_lt ha_le1 (hbmin_mono (Fin.mk_lt_mk.mpr (by omega)))
      · rw [dite_eq_right hq₁0, dite_eq_left (by omega : q₁.val < n)] at ha
        rcases Finset.mem_image.mp ha with ⟨k₁, hk₁, rfl⟩
        rw [Finset.mem_Ico] at hk₁
        dsimp only at hk₁
        rw [dite_eq_right (by omega : ¬ q₂.val = 0)] at hb
        by_cases hq₂n : q₂.val < n
        · rw [dite_eq_left hq₂n] at hb
          rcases Finset.mem_image.mp hb with ⟨k₂, hk₂, rfl⟩
          rw [Finset.mem_Ico] at hk₂
          dsimp only at hk₂
          have hst_le : blkStart (q₁.val - 1 + 1) ≤ blkStart (q₂.val - 1) :=
            hblkStart_mono (by omega)
          have hst_n₀ : blkStart (q₂.val - 1 + 1) ≤ blkStart n₀ :=
            hblkStart_mono (by omega)
          simp only [Nat.min_eq_left (by omega : k₂ + 1 ≤ m)]
          exact hbmin_mono (Fin.mk_lt_mk.mpr (by omega))
        · rw [dite_eq_right hq₂n] at hb
          rcases Finset.mem_image.mp hb with ⟨k₂, hk₂, rfl⟩
          rw [Finset.mem_Ico] at hk₂
          have hst_le : blkStart (q₁.val - 1 + 1) ≤ blkStart n₀ :=
            hblkStart_mono (by omega)
          simp only [Nat.min_eq_left (by omega : k₂ + 1 ≤ m)]
          exact hbmin_mono (Fin.mk_lt_mk.mpr (by omega))
    · ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨r, rfl⟩
        have hr_lt : r.val < m + 1 := r.isLt
        rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
        · refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
          have hr_eq : r = ⟨0, Nat.succ_pos m⟩ := Fin.ext hr0
          rw [hr_eq]; simp [S0]
        · rcases eq_or_ne r.val 1 with hr1 | hrne1
          · refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
            have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hr1
            rw [hr_eq]; simp [S0]
          · let k : ℕ := r.val - 1
            by_cases hk_n₀ : k < blkStart n₀ + 1
            · have hex_s : ∃ s : ℕ, s < n₀ ∧ blkStart s + 1 ≤ k ∧ k < blkStart (s + 1) + 1 := by
                have hrec : ∀ N : ℕ, k < blkStart N + 1 →
                    ∃ s : ℕ, s < N ∧ blkStart s + 1 ≤ k ∧ k < blkStart (s + 1) + 1 := by
                  intro N; induction N with
                  | zero => rw [hblkStart_zero]; omega
                  | succ N ihN =>
                    intro hkN
                    by_cases hkN' : k < blkStart N + 1
                    · obtain ⟨s, hsN, hs1, hs2⟩ := ihN hkN'
                      exact ⟨s, Nat.lt_succ_of_lt hsN, hs1, hs2⟩
                    · exact ⟨N, Nat.lt_succ_self N, not_lt.mp hkN', hkN⟩
                exact hrec n₀ hk_n₀
              obtain ⟨s, hs_lt, hs1, hs2⟩ := hex_s
              refine ⟨⟨s + 1, by omega⟩, ?_⟩
              dsimp only
              rw [dite_eq_right (by omega : ¬ s + 1 = 0), dite_eq_left (by omega : s + 1 < n)]
              refine Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hs1, hs2⟩, ?_⟩
              congr 1; ext; dsimp only [k]; omega
            · refine ⟨⟨n, Nat.lt_succ_self _⟩, ?_⟩
              dsimp only
              rw [dite_eq_right (by omega : ¬ n = 0), dite_eq_right (by omega : ¬ n < n)]
              refine Finset.mem_image.mpr
                ⟨k, Finset.mem_Ico.mpr ⟨by dsimp only [k]; omega, by dsimp only [k]; omega⟩, ?_⟩
              congr 1; ext; dsimp only [k]; omega
      · rintro ⟨q, hzq⟩
        split_ifs at hzq
        · rcases Finset.mem_insert.mp hzq with rfl | hzq1
          · exact ⟨_, rfl⟩
          · rw [Finset.mem_singleton.mp hzq1]; exact ⟨_, rfl⟩
        · rcases Finset.mem_image.mp hzq with ⟨k, _, rfl⟩
          exact ⟨_, rfl⟩
        · rcases Finset.mem_image.mp hzq with ⟨k, _, rfl⟩
          exact ⟨_, rfl⟩

end Papers.arxiv_2209_00113
