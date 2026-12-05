module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.NiceClassGrid

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Class-Wise Bin Pruning for Nice Solutions (`arXiv:2202.10904v1`, Lemma 1)

Implements the greedy class-by-class bin deletion loop used in the proof of Lemma 1
(`exists_nice_solution`) to cap huge-class item counts below `CertPowerGrid` thresholds while
deleting at most a `(3/8) * ε` fraction of bins and preserving unit-item singleton invariants.

## Main declarations

- `prune_classes_loop`: class-wise bin pruning across all huge classes `ψ ∈ Fin (hugeClassCount k)`.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 3.2, proof of Lemma 1 (lines 186–190).
-/

public section

namespace Papers.arxiv_2202_10904

section NicePruning

private theorem exists_pruned_subset {n : ℕ} (w score : Finset (Fin n) → ℕ) (cap : ℕ) :
    ∀ R : Finset (Finset (Fin n)), ∃ R' ⊆ R,
      (∑ B ∈ R', w B ≤ cap) ∧
      (∑ B ∈ R, w B ≤ cap → R' = R) ∧
      (cap < ∑ B ∈ R, w B →
        (R \ R').Nonempty ∧ (∀ B ∈ R \ R', 0 < w B) ∧
        ∃ B₀ ∈ R \ R', (∀ B ∈ R \ R', score B₀ ≤ score B) ∧
          (∀ B ∈ R', 0 < w B → score B ≤ score B₀) ∧ cap < ∑ B ∈ R', w B + w B₀) := by
  classical
  intro R
  induction hcard : R.card using Nat.strongRecOn generalizing R with
  | ind m ih =>
    by_cases hsum : ∑ B ∈ R, w B ≤ cap
    · exact ⟨R, Finset.Subset.rfl, hsum, fun _ ↦ rfl, fun hlt ↦ absurd hsum (not_le.mpr hlt)⟩
    · rw [not_le] at hsum
      let Rpos := R.filter fun B ↦ 0 < w B
      have hRpos_ne : Rpos.Nonempty := by
        by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
        have hz : ∑ B ∈ R, w B = 0 := Finset.sum_eq_zero fun B hB ↦ by
          by_contra hw
          have hmem : B ∈ Rpos := Finset.mem_filter.mpr ⟨hB, Nat.pos_of_ne_zero hw⟩
          rw [hmt] at hmem; exact Finset.notMem_empty _ hmem
        omega
      obtain ⟨Bmax, hBmax_pos, hBmax_max⟩ := Finset.exists_max_image Rpos score hRpos_ne
      have hBmax_R : Bmax ∈ R := (Finset.mem_filter.mp hBmax_pos).1
      have hBmax_w : 0 < w Bmax := (Finset.mem_filter.mp hBmax_pos).2
      let R₁ := R.erase Bmax
      by_cases hsum1 : ∑ B ∈ R₁, w B ≤ cap
      · refine ⟨R₁, Finset.erase_subset _ _, hsum1, fun hle ↦ absurd hle (not_le.mpr hsum),
          fun _ ↦ ?_⟩
        have hsdiff : R \ R₁ = {Bmax} := by
          ext B; simp only [R₁, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
          exact ⟨fun ⟨hBR, hn⟩ ↦ by by_contra hne; exact hn ⟨hne, hBR⟩,
            by rintro rfl; exact ⟨hBmax_R, fun h ↦ h.1 rfl⟩⟩
        rw [hsdiff]
        refine ⟨⟨Bmax, Finset.mem_singleton_self _⟩, fun B hB ↦ by
            rw [Finset.mem_singleton.mp hB]; exact hBmax_w,
          Bmax, Finset.mem_singleton_self _, fun B hB ↦ by rw [Finset.mem_singleton.mp hB],
          fun B hB1 hwB ↦
            hBmax_max B (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hB1, hwB⟩), ?_⟩
        rw [← Finset.sum_erase_add R w hBmax_R] at hsum; exact hsum
      · rw [not_le] at hsum1
        obtain ⟨R', hR'sub, hR'cap, _, hR'rec⟩ :=
          ih R₁.card (hcard ▸ Finset.card_erase_lt_of_mem hBmax_R) R₁ rfl
        obtain ⟨_, hpos1, B₀, hB0_mem, hB0_min, hB0_max, hB0_cap⟩ := hR'rec hsum1
        have hsdiff : R \ R' = insert Bmax (R₁ \ R') := by
          ext B; simp only [Finset.mem_sdiff, Finset.mem_insert, R₁, Finset.mem_erase]
          exact ⟨fun ⟨hBR, hn⟩ ↦ if heq : B = Bmax then Or.inl heq else Or.inr ⟨⟨heq, hBR⟩, hn⟩,
            fun h ↦ h.elim
              (fun heq ↦ heq ▸ ⟨hBmax_R, fun hr ↦ Finset.ne_of_mem_erase (hR'sub hr) rfl⟩)
              fun ⟨⟨_, hBR⟩, hn⟩ ↦ ⟨hBR, hn⟩⟩
        have hB0_Rpos : B₀ ∈ Rpos := Finset.mem_filter.mpr
          ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hB0_mem).1, hpos1 B₀ hB0_mem⟩
        refine ⟨R', hR'sub.trans (Finset.erase_subset _ _), hR'cap,
          fun hle ↦ absurd hle (not_le.mpr hsum), fun _ ↦ ⟨?_, ?_, B₀, ?_, ?_, hB0_max, hB0_cap⟩⟩
        · rw [hsdiff]; exact Finset.insert_nonempty _ _
        · intro B hB; rw [hsdiff, Finset.mem_insert] at hB
          exact hB.elim (· ▸ hBmax_w) (hpos1 B)
        · rw [hsdiff]; exact Finset.mem_insert_of_mem hB0_mem
        · intro B hB; rw [hsdiff, Finset.mem_insert] at hB
          exact hB.elim (· ▸ hBmax_max B₀ hB0_Rpos) (hB0_min B)

private theorem prune_step_bound {n : ℕ} (w score : Finset (Fin n) → ℕ)
    (hscore : ∀ A B, score A ≤ score B → w A ≤ w B)
    {ε δ : ℝ} (hedpos : 0 < ε * δ ^ 3) (hedle : ε * δ ^ 3 ≤ 1 / 2)
    {R_init R_cur R_next : Finset (Finset (Fin n))} (hRsub : R_cur ⊆ R_init)
    (hRnext_sub : R_next ⊆ R_cur) (cap : ℕ)
    (hcap_spec : cap ≤ ∑ B ∈ R_init, w B ∧ CertPowerGrid ε δ cap ∧
      ∀ x ≤ ∑ B ∈ R_init, w B, CertPowerGrid ε δ x → x ≤ cap)
    (hrec : cap < ∑ B ∈ R_cur, w B →
      (R_cur \ R_next).Nonempty ∧ (∀ B ∈ R_cur \ R_next, 0 < w B) ∧
      ∃ B₀ ∈ R_cur \ R_next, (∀ B ∈ R_cur \ R_next, score B₀ ≤ score B) ∧
        (∀ B ∈ R_next, 0 < w B → score B ≤ score B₀) ∧ cap < ∑ B ∈ R_next, w B + w B₀)
    (hcut : cap < ∑ B ∈ R_cur, w B) :
    let vhat := ∑ B ∈ R_init, w B
    let mcnt := (R_init.filter (fun B ↦ 0 < w B)).card
    ((R_cur \ R_next).card : ℝ) ≤
      (ε * δ ^ 3 / (1 - ε * δ ^ 3)) * (mcnt : ℝ) + ε * δ ^ 3 * (vhat : ℝ) := by
  classical
  set vhat := ∑ B ∈ R_init, w B
  set mcnt := (R_init.filter (fun B ↦ 0 < w B)).card
  obtain ⟨hne_d, hpos_d, B₀, hB0_mem, hB0_min, hB0_max, hB0_cap⟩ := hrec hcut
  have hsum_le_vhat : ∑ B ∈ R_cur, w B ≤ vhat := Finset.sum_le_sum_of_subset hRsub
  have hbounds := largest_certPowerGrid_lt_bounds hedpos (lt_of_lt_of_le hcut hsum_le_vhat)
    hcap_spec.2.1 hcap_spec.2.2
  let d := (R_cur \ R_next).card
  let q := (R_cur.filter (fun B ↦ 0 < w B)).card
  have hq_le_mcnt : q ≤ mcnt := Finset.card_le_card (Finset.filter_subset_filter _ hRsub)
  have hdel_lo : (d - 1) * w B₀ ≤ ∑ B ∈ R_cur, w B - (cap + 1) := by
    have hs1 := Finset.sum_sdiff hRnext_sub (f := w)
    have hs2 := Finset.add_sum_erase (R_cur \ R_next) w hB0_mem
    have hlo : (d - 1) * w B₀ ≤ ∑ B ∈ (R_cur \ R_next).erase B₀, w B := by
      calc (d - 1) * w B₀ = ((R_cur \ R_next).erase B₀).card * w B₀ := by
            rw [Finset.card_erase_of_mem hB0_mem]
        _ = ∑ _B ∈ (R_cur \ R_next).erase B₀, w B₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ B ∈ (R_cur \ R_next).erase B₀, w B :=
            Finset.sum_le_sum fun B hB ↦ hscore B₀ B (hB0_min B (Finset.mem_of_mem_erase hB))
    omega
  have hq_hi : cap + 1 ≤ q * w B₀ := by
    let Rpos := R_cur.filter (fun B ↦ 0 < w B)
    let Rrem := insert B₀ (R_next.filter (fun B ↦ 0 < w B))
    have hRrem_sub : Rrem ⊆ Rpos := fun B hB ↦ by
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hB0_mem).1, hpos_d _ hB0_mem⟩
      · exact Finset.mem_filter.mpr
          ⟨hRnext_sub (Finset.mem_filter.mp hB).1, (Finset.mem_filter.mp hB).2⟩
    have hsum_next : ∑ B ∈ R_next, w B = ∑ B ∈ R_next.filter (fun B ↦ 0 < w B), w B := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun B hBn hnot ↦ ?_
      rw [Finset.mem_filter] at hnot; push Not at hnot; exact Nat.eq_zero_of_le_zero (hnot hBn)
    have hsum_rem : ∑ B ∈ R_next, w B + w B₀ = ∑ B ∈ Rrem, w B := by
      have hnot : B₀ ∉ R_next.filter (fun B ↦ 0 < w B) :=
        fun h ↦ (Finset.mem_sdiff.mp hB0_mem).2 (Finset.mem_filter.mp h).1
      rw [hsum_next, Finset.sum_insert hnot]; ring
    have hsum_le_rem : ∑ B ∈ Rrem, w B ≤ Rrem.card * w B₀ := by
      calc ∑ B ∈ Rrem, w B
          ≤ ∑ _B ∈ Rrem, w B₀ := Finset.sum_le_sum fun B hB ↦ by
            rcases Finset.mem_insert.mp hB with rfl | hB
            · exact le_rfl
            · exact hscore B B₀ (hB0_max B (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2)
        _ = Rrem.card * w B₀ := by rw [Finset.sum_const, smul_eq_mul]
    exact le_trans hB0_cap (hsum_rem ▸ hsum_le_rem.trans
      (Nat.mul_le_mul_right _ (Finset.card_le_card hRrem_sub)))
  have h1m_pos : 0 < 1 - ε * δ ^ 3 := by linarith
  have hcap_lo : (1 - ε * δ ^ 3) * (vhat : ℝ) < (cap : ℝ) + 1 := by linarith [hbounds.2.2]
  have hdel_loR : ((d - 1 : ℕ) : ℝ) * (w B₀ : ℝ) ≤ ε * δ ^ 3 * (vhat : ℝ) := by
    have hnat : (d - 1) * w B₀ ≤ vhat - (cap + 1) :=
      hdel_lo.trans (Nat.sub_le_sub_right hsum_le_vhat _)
    have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
    rw [Nat.cast_mul, Nat.cast_sub (by omega : cap + 1 ≤ vhat)] at hcast
    push_cast at hcast; linarith [hbounds.2.2]
  have hq_hiR : (cap : ℝ) + 1 ≤ (mcnt : ℝ) * (w B₀ : ℝ) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr (hq_hi.trans (Nat.mul_le_mul_right _ hq_le_mcnt))
    push_cast at hcast; exact hcast
  have hw0_pos : (0 : ℝ) < (w B₀ : ℝ) := by exact_mod_cast hpos_d B₀ hB0_mem
  have hvhat_pos : (0 : ℝ) < (vhat : ℝ) := by exact_mod_cast (by omega : 0 < vhat)
  have hd1_le : ((d - 1 : ℕ) : ℝ) ≤ (ε * δ ^ 3 / (1 - ε * δ ^ 3)) * (mcnt : ℝ) := by
    have hle2 : (1 - ε * δ ^ 3) * (vhat : ℝ) ≤ (mcnt : ℝ) * (w B₀ : ℝ) :=
      le_trans hcap_lo.le hq_hiR
    have h1 : ((d - 1 : ℕ) : ℝ) * (w B₀ : ℝ) * ((1 - ε * δ ^ 3) * (vhat : ℝ)) ≤
        (ε * δ ^ 3 * (vhat : ℝ)) * ((mcnt : ℝ) * (w B₀ : ℝ)) :=
      mul_le_mul hdel_loR hle2 (by positivity) (by positivity)
    have h2 : ((d - 1 : ℕ) : ℝ) * ((1 - ε * δ ^ 3) * (vhat : ℝ)) ≤
        ε * δ ^ 3 * (vhat : ℝ) * (mcnt : ℝ) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1m_pos]; nlinarith
  have hd_cast : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
    have hd_pos : 1 ≤ d := Finset.card_pos.mpr hne_d
    rw [show d = d - 1 + 1 from (Nat.sub_add_cancel hd_pos).symm]; push_cast; ring
  rw [hd_cast]; linarith [hbounds.2.1]

/-- Class-wise greedy pruning loop for Lemma 1 (`GRBC_arxiv.tex` lines 186–190): prunes bins of
`R_init` across all huge classes so each class total is at most `cap ψ` while losing at most
`(3 / 8) * ε * R_init.card` bins. -/
theorem prune_classes_loop {k n : ℕ} (hk : 4 ≤ k)
    {ε : ℝ} (hεpos : 0 < ε) (hεle : ε ≤ 1 / 12)
    {s : Fin n → ℝ} (hs : IsValidSizes s)
    (R_init : Finset (Finset (Fin n)))
    (hsize : ∀ B ∈ R_init, binSize s B < 2)
    (hunit_sing : ∀ B ∈ R_init, (∃ j ∈ B, s j = 1) → ∃ j, B = {j} ∧ s j = 1) :
    let δ := 1 / (k : ℝ)
    let cap : Fin (hugeClassCount k) → ℕ := fun ψ ↦
      (exists_largest_certPowerGrid_le (by positivity : 0 < ε * δ ^ 3)
        (∑ B ∈ R_init, (B ∩ hugeClassFinset k s ψ).card)).choose
    ∃ R_final ⊆ R_init,
      (∀ ψ, ∑ B ∈ R_final, (B ∩ hugeClassFinset k s ψ).card ≤ cap ψ) ∧
      ((R_init \ R_final).card : ℝ) ≤ (3 / 8 : ℝ) * ε * (R_init.card : ℝ) ∧
      ((∃ B ∈ R_init \ R_final, ∃ j ∈ B, s j = 1) →
        1 ≤ (1 / 8 : ℝ) * ε * (R_init.card : ℝ) ∧
        (∀ B ∈ R_final, (B ∩ hugeClassFinset k s (hugeClassIdx k 1)).Nonempty →
          ∃ j, B = {j} ∧ s j = 1) ∧
        ∃ B ∈ R_final, ∃ j, B = {j} ∧ s j = 1) := by
  classical
  let δ : ℝ := 1 / (k : ℝ)
  have hδpos : 0 < δ := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδq : δ ≤ 1 / 4 := by dsimp only [δ]; rw [div_le_div_iff₀ hkpos (by positivity)]; linarith
  have hedpos : 0 < ε * δ ^ 3 := by positivity
  have hedle : ε * δ ^ 3 ≤ 1 / 2 := by
    have : δ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hδpos.le hδq 3; nlinarith
  let w : Fin (hugeClassCount k) → Finset (Fin n) → ℕ :=
    fun ψ B ↦ (B ∩ hugeClassFinset k s ψ).card
  let score : Fin (hugeClassCount k) → Finset (Fin n) → ℕ :=
    fun ψ B ↦ 2 * w ψ B + if ∃ j ∈ B, s j = 1 then 0 else 1
  let vhat : Fin (hugeClassCount k) → ℕ := fun ψ ↦ ∑ B ∈ R_init, w ψ B
  let mcnt : Fin (hugeClassCount k) → ℕ := fun ψ ↦ (R_init.filter (fun B ↦ 0 < w ψ B)).card
  let cap : Fin (hugeClassCount k) → ℕ := fun ψ ↦
    (exists_largest_certPowerGrid_le hedpos (vhat ψ)).choose
  let ψtop : Fin (hugeClassCount k) := hugeClassIdx k 1
  let rhs : Fin (hugeClassCount k) → ℝ := fun ψ ↦
    (ε * δ ^ 3 / (1 - ε * δ ^ 3)) * (mcnt ψ : ℝ) + ε * δ ^ 3 * (vhat ψ : ℝ)
  have h1m_pos : 0 < 1 - ε * δ ^ 3 := by linarith
  have hrhs_nonneg : ∀ ψ, 0 ≤ rhs ψ := fun ψ ↦ by dsimp only [rhs]; positivity
  have hw_score : ∀ ψ A B, score ψ A ≤ score ψ B → w ψ A ≤ w ψ B := by
    intro ψ A B hsc; dsimp only [score] at hsc; split_ifs at hsc <;> omega
  have hunit_top : ∀ j : Fin n, s j = 1 → j ∈ hugeClassFinset k s ψtop := fun j hsj ↦ by
    rw [mem_hugeClassFinset_iff]
    exact ⟨isHuge_iff.mpr (by rw [hsj, div_le_one hkpos]; exact_mod_cast (by omega : 1 ≤ k)),
      by rw [hsj]⟩
  have hB_huge_lt : ∀ B ∈ R_init, (B ∩ hugeFinset k s).card < 2 * k := fun B hB ↦ by
    have hsz : binSize s (B ∩ hugeFinset k s) < 1 + (1 : ℝ) := by
      have := binSize_mono (fun j ↦ (isValidSizes_iff.mp hs j).1.le)
        (Finset.inter_subset_left : B ∩ hugeFinset k s ⊆ B)
      linarith [hsize B hB]
    exact card_huge_lt_two_mul (by omega) le_rfl hsz fun j hj ↦
      isHuge_iff.mp (mem_hugeFinset_iff.mp (Finset.mem_inter.mp hj).2)
  have hw_lt_2k : ∀ B ∈ R_init, ∀ ψ, w ψ B < 2 * k := fun B hB ψ ↦
    lt_of_le_of_lt (Finset.card_le_card
      (Finset.inter_subset_inter_left (hugeClassFinset_subset_hugeFinset k s ψ)))
      (hB_huge_lt B hB)
  have hk2 : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hcap_ge_2k : cap ψtop < vhat ψtop → 2 * k ≤ cap ψtop := fun hlt ↦ by
    have hspec := (exists_largest_certPowerGrid_le hedpos (vhat ψtop)).choose_spec
    have hbounds := largest_certPowerGrid_lt_bounds hedpos hlt hspec.2.1 hspec.2.2
    have hkd : 2 * (k : ℝ) * (ε * δ ^ 3) = 2 * ε / (k : ℝ) ^ 2 := by dsimp only [δ]; field_simp
    have hk_le : 2 * (k : ℝ) * (ε * δ ^ 3) ≤ 1 / 2 := by
      rw [hkd, div_le_iff₀ (by positivity)]; nlinarith [hk2]
    have h2k_le : 2 * (k : ℝ) ≤ (1 - ε * δ ^ 3) / (ε * δ ^ 3) :=
      (le_div_iff₀ hedpos).mpr (le_trans hk_le (by linarith))
    have h1 : 1 / (ε * δ ^ 3) < (vhat ψtop : ℝ) :=
      (div_lt_iff₀ hedpos).mpr (by linarith [hbounds.2.1])
    have h1mul : (1 - ε * δ ^ 3) / (ε * δ ^ 3) < (1 - ε * δ ^ 3) * (vhat ψtop : ℝ) := by
      rw [div_eq_mul_one_div]; exact mul_lt_mul_of_pos_left h1 h1m_pos
    exact_mod_cast (lt_of_le_of_lt h2k_le (by linarith [hbounds.2.2] :
      (1 - ε * δ ^ 3) / (ε * δ ^ 3) < (cap ψtop : ℝ))).le
  have hstep_ind : ∀ m : ℕ, m ≤ hugeClassCount k →
      ∃ R_cur ⊆ R_init,
        (∀ ψ : Fin (hugeClassCount k), ψ.1 < m → ∑ B ∈ R_cur, w ψ B ≤ cap ψ) ∧
        ((R_init \ R_cur).card : ℝ) ≤
          ∑ ψ : Fin (hugeClassCount k), (if ψ.1 < m then rhs ψ else 0) ∧
        ((∃ B ∈ R_init \ R_cur, ∃ j ∈ B, s j = 1) →
          cap ψtop < vhat ψtop ∧
          (∀ B ∈ R_cur, 0 < w ψtop B → ∃ j, B = {j} ∧ s j = 1) ∧
          0 < ∑ B ∈ R_cur, w ψtop B) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨R_init, Finset.Subset.rfl, fun _ h ↦ by omega, by simp,
        fun ⟨_, hB, _⟩ ↦ by simp at hB⟩
    | succ m ih =>
      obtain ⟨R_cur, hRsub, hRcap, hRcard, hRunit⟩ := ih (Nat.le_of_succ_le hm)
      let ψ : Fin (hugeClassCount k) := ⟨m, hm⟩
      obtain ⟨R_next, hRnext_sub, hRnext_cap, hRnext_eq, hRnext_rec⟩ :=
        exists_pruned_subset (w ψ) (score ψ) (cap ψ) R_cur
      refine ⟨R_next, hRnext_sub.trans hRsub, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact (Finset.sum_le_sum_of_subset hRnext_sub).trans (hRcap i hlt)
        · convert hRnext_cap
      · have hsdiff_union : R_init \ R_next = (R_init \ R_cur) ∪ (R_cur \ R_next) := by
          ext B; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨hi, hn⟩ ↦ if hc : B ∈ R_cur then Or.inr ⟨hc, hn⟩ else Or.inl ⟨hi, hc⟩,
            fun h ↦ h.elim (fun ⟨hi, hc⟩ ↦ ⟨hi, fun hn ↦ hc (hRnext_sub hn)⟩)
              (fun ⟨hc, hn⟩ ↦ ⟨hRsub hc, hn⟩)⟩
        have hsdiff_disj : Disjoint (R_init \ R_cur) (R_cur \ R_next) :=
          Finset.disjoint_left.mpr fun B h1 h2 ↦
            (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
        rw [hsdiff_union, Finset.card_union_of_disjoint hsdiff_disj, Nat.cast_add]
        have hsum_step : (∑ i : Fin (hugeClassCount k), if i.1 < m + 1 then rhs i else 0) =
            (∑ i : Fin (hugeClassCount k), if i.1 < m then rhs i else 0) + rhs ψ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ψ)]
          simp only [show ψ.1 < m + 1 from Nat.lt_succ_self m, ↓reduceIte, add_comm]
          congr 1
          rw [← Finset.sum_erase_add Finset.univ (fun i ↦ if i.1 < m then rhs i else 0)
            (Finset.mem_univ ψ)]
          simp only [show ¬ ψ.1 < m from Nat.lt_irrefl m, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          split_ifs <;> first | rfl | omega
        rw [hsum_step]
        refine add_le_add hRcard ?_
        by_cases hcut : cap ψ < ∑ B ∈ R_cur, w ψ B
        · exact prune_step_bound (w ψ) (score ψ) (hw_score ψ) hedpos hedle hRsub hRnext_sub
            (cap ψ) (exists_largest_certPowerGrid_le hedpos (vhat ψ)).choose_spec hRnext_rec hcut
        · rw [not_lt] at hcut
          rw [hRnext_eq hcut, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
          exact hrhs_nonneg ψ
      · rintro ⟨B, hB, j, hjB, hsj⟩
        by_cases hBc : B ∈ R_cur
        · have hB_diff : B ∈ R_cur \ R_next :=
            Finset.mem_sdiff.mpr ⟨hBc, (Finset.mem_sdiff.mp hB).2⟩
          have hcut : cap ψ < ∑ B' ∈ R_cur, w ψ B' := by
            by_contra hle; rw [not_lt] at hle
            rw [hRnext_eq hle, Finset.sdiff_self] at hB_diff; exact Finset.notMem_empty _ hB_diff
          obtain ⟨j', rfl, hsj'⟩ := hunit_sing B (hRsub hBc) ⟨j, hjB, hsj⟩
          have hψ_eq : ψ = ψtop := by
            obtain ⟨_, hpos_d, _⟩ := hRnext_rec hcut
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (hpos_d {j'} hB_diff)
            rw [Finset.mem_inter, Finset.mem_singleton] at hx
            rcases hx with ⟨rfl, hx_ψ⟩
            by_contra hne
            exact (Finset.disjoint_left.mp (hugeClassFinset_pairwiseDisjoint k s
              (Set.mem_univ _) (Set.mem_univ _) hne)) hx_ψ (hunit_top x hsj')
          rw [hψ_eq] at hcut hRnext_rec
          obtain ⟨_, _, B₀, hB0_mem, hB0_min, hB0_max, hB0_cap⟩ := hRnext_rec hcut
          have hcap_lt : cap ψtop < vhat ψtop :=
            lt_of_lt_of_le hcut (Finset.sum_le_sum_of_subset hRsub)
          have hsc_j' : score ψtop {j'} = 2 := by
            simp [score, w, Finset.singleton_inter_of_mem (hunit_top j' hsj'), hsj']
          have hsc_B0 : score ψtop B₀ ≤ 2 := hsc_j' ▸ hB0_min {j'} hB_diff
          have hunit_next : ∀ B' ∈ R_next, 0 < w ψtop B' → ∃ j, B' = {j} ∧ s j = 1 := by
            intro B' hB' hw'
            have hsc' : score ψtop B' ≤ 2 := le_trans (hB0_max B' hB' hw') hsc_B0
            have hex' : ∃ j ∈ B', s j = 1 := by
              by_contra hn; dsimp only [score] at hsc'
              rw [ite_eq_right hn] at hsc'; omega
            exact hunit_sing B' (hRsub (hRnext_sub hB')) hex'
          have h2k := hcap_ge_2k hcap_lt
          have hB0_lt := hw_lt_2k B₀ (hRsub (Finset.mem_sdiff.mp hB0_mem).1) ψtop
          exact ⟨hcap_lt, hunit_next, by omega⟩
        · obtain ⟨hcap_lt, hunit_cur, hsum_cur_pos⟩ :=
            hRunit ⟨B, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hB).1, hBc⟩, j, hjB, hsj⟩
          refine ⟨hcap_lt, fun B' hB' hw' ↦ hunit_cur B' (hRnext_sub hB') hw', ?_⟩
          by_cases hψ_top : ψ = ψtop
          · rw [hψ_top] at hRnext_eq hRnext_rec
            by_cases hcut : cap ψtop < ∑ B' ∈ R_cur, w ψtop B'
            · obtain ⟨_, _, B₀, hB0_mem, _, _, hB0_cap⟩ := hRnext_rec hcut
              have h2k := hcap_ge_2k hcap_lt
              have hB0_lt := hw_lt_2k B₀ (hRsub (Finset.mem_sdiff.mp hB0_mem).1) ψtop
              omega
            · rw [not_lt] at hcut; rw [hRnext_eq hcut]; exact hsum_cur_pos
          · have hsub_keep : R_cur.filter (fun B' ↦ 0 < w ψtop B') ⊆ R_next := by
              intro B' hB'; rw [Finset.mem_filter] at hB'
              obtain ⟨x, rfl, hsx⟩ := hunit_cur B' hB'.1 hB'.2
              by_contra hn
              have hB'_diff : ({x} : Finset (Fin n)) ∈ R_cur \ R_next :=
                Finset.mem_sdiff.mpr ⟨hB'.1, hn⟩
              have hcut : cap ψ < ∑ B'' ∈ R_cur, w ψ B'' := by
                by_contra hle; rw [not_lt] at hle
                rw [hRnext_eq hle, Finset.sdiff_self] at hB'_diff
                exact Finset.notMem_empty _ hB'_diff
              obtain ⟨_, hpos_d, _⟩ := hRnext_rec hcut
              obtain ⟨y, hy⟩ := Finset.card_pos.mp (hpos_d {x} hB'_diff)
              rw [Finset.mem_inter, Finset.mem_singleton] at hy; rcases hy with ⟨rfl, hy_ψ⟩
              exact (Finset.disjoint_left.mp (hugeClassFinset_pairwiseDisjoint k s
                (Set.mem_univ _) (Set.mem_univ _) hψ_top)) hy_ψ (hunit_top y hsx)
            have hle_sum := Finset.sum_le_sum_of_subset (f := w ψtop) hsub_keep
            have hsum_eq : ∑ B' ∈ R_cur, w ψtop B' =
                ∑ B' ∈ R_cur.filter (fun B' ↦ 0 < w ψtop B'), w ψtop B' := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun B' hBc' hn ↦ ?_
              rw [Finset.mem_filter] at hn; push Not at hn; exact Nat.eq_zero_of_le_zero (hn hBc')
            omega
  obtain ⟨R_final, hRsub, hRcap, hRcard, hRunit⟩ := hstep_ind (hugeClassCount k) le_rfl
  have hvhat_sum : (∑ ψ : Fin (hugeClassCount k), vhat ψ : ℕ) ≤ 2 * k * R_init.card := by
    calc ∑ ψ : Fin (hugeClassCount k), ∑ B ∈ R_init, w ψ B
        = ∑ B ∈ R_init, ∑ ψ : Fin (hugeClassCount k), (B ∩ hugeClassFinset k s ψ).card :=
            Finset.sum_comm
      _ ≤ ∑ B ∈ R_init, (2 * k) := Finset.sum_le_sum fun B hB ↦ by
            have hsum_eq : (∑ ψ : Fin (hugeClassCount k), (B ∩ hugeClassFinset k s ψ).card) =
                (B ∩ hugeFinset k s).card := by
              have hdisj : (Set.univ : Set (Fin (hugeClassCount k))).PairwiseDisjoint
                  (fun ψ ↦ B ∩ hugeClassFinset k s ψ) := fun ψ₁ _ ψ₂ _ hne ↦
                Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
                  (hugeClassFinset_pairwiseDisjoint k s (Set.mem_univ _) (Set.mem_univ _) hne)
              rw [← Finset.card_biUnion (fun ψ₁ _ ψ₂ _ hne ↦
                hdisj (Set.mem_univ _) (Set.mem_univ _) hne)]
              congr 1; ext j
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
                mem_hugeFinset_iff, mem_hugeClassFinset_iff]
              exact ⟨fun ⟨_, hjB, hjH, _⟩ ↦ ⟨hjB, hjH⟩,
                fun ⟨hjB, hjH⟩ ↦ ⟨hugeClassIdx k (s j), hjB, hjH, rfl⟩⟩
            exact hsum_eq ▸ (hB_huge_lt B hB).le
      _ = 2 * k * R_init.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hmcnt_le : ∀ ψ, mcnt ψ ≤ vhat ψ := fun ψ ↦ by
    calc mcnt ψ = ∑ _B ∈ R_init.filter (fun B ↦ 0 < w ψ B), 1 := by simp [mcnt]
      _ ≤ ∑ B ∈ R_init.filter (fun B ↦ 0 < w ψ B), w ψ B :=
            Finset.sum_le_sum fun B hB ↦ (Finset.mem_filter.mp hB).2
      _ ≤ ∑ B ∈ R_init, w ψ B := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  refine ⟨R_final, hRsub, fun ψ ↦ hRcap ψ ψ.2, ?_, ?_⟩
  · have hsum_rhs : (∑ ψ : Fin (hugeClassCount k), if ψ.1 < hugeClassCount k then rhs ψ else 0) =
        ∑ ψ : Fin (hugeClassCount k), rhs ψ := Finset.sum_congr rfl fun ψ _ ↦ by simp [ψ.2]
    rw [hsum_rhs] at hRcard
    have hcoeff : ε * δ ^ 3 / (1 - ε * δ ^ 3) + ε * δ ^ 3 ≤ 3 * ε * δ ^ 3 := by
      have : ε * δ ^ 3 / (1 - ε * δ ^ 3) ≤ 2 * (ε * δ ^ 3) := by rw [div_le_iff₀ h1m_pos]; nlinarith
      linarith
    have hsum_bound : ∑ ψ : Fin (hugeClassCount k), rhs ψ ≤
        (3 * ε * δ ^ 3) * (2 * (k : ℝ) * (R_init.card : ℝ)) := by
      calc ∑ ψ : Fin (hugeClassCount k), rhs ψ
          = (ε * δ ^ 3 / (1 - ε * δ ^ 3)) * (∑ ψ, (mcnt ψ : ℝ)) +
              ε * δ ^ 3 * (∑ ψ, (vhat ψ : ℝ)) := by
                simp only [rhs, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (ε * δ ^ 3 / (1 - ε * δ ^ 3)) * (∑ ψ, (vhat ψ : ℝ)) +
              ε * δ ^ 3 * (∑ ψ, (vhat ψ : ℝ)) :=
                add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ ↦
                  show (mcnt ψ : ℝ) ≤ (vhat ψ : ℝ) from Nat.cast_le.mpr (hmcnt_le ψ))
                  (div_nonneg hedpos.le h1m_pos.le)) le_rfl
        _ = (ε * δ ^ 3 / (1 - ε * δ ^ 3) + ε * δ ^ 3) * (∑ ψ, (vhat ψ : ℝ)) := by ring
        _ ≤ (3 * ε * δ ^ 3) * (2 * (k : ℝ) * (R_init.card : ℝ)) :=
              mul_le_mul hcoeff (by exact_mod_cast hvhat_sum)
                (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
    have hδ_alg : (3 * ε * δ ^ 3) * (2 * (k : ℝ)) ≤ (3 / 8 : ℝ) * ε := by
      have hkd : 3 * ε * δ ^ 3 * (2 * (k : ℝ)) = 6 * ε / (k : ℝ) ^ 2 := by
        dsimp only [δ]; field_simp; ring
      rw [hkd, div_le_iff₀ (by positivity)]; nlinarith [hk2]
    calc ((R_init \ R_final).card : ℝ)
        ≤ ((3 * ε * δ ^ 3) * (2 * (k : ℝ))) * (R_init.card : ℝ) := by
            linarith [hRcard.trans hsum_bound]
      _ ≤ ((3 / 8 : ℝ) * ε) * (R_init.card : ℝ) :=
            mul_le_mul_of_nonneg_right hδ_alg (Nat.cast_nonneg _)
  · intro hex
    obtain ⟨hcap_lt, hunit_cur, hsum_pos⟩ := hRunit hex
    have hspec := (exists_largest_certPowerGrid_le hedpos (vhat ψtop)).choose_spec
    have hbounds := largest_certPowerGrid_lt_bounds hedpos hcap_lt hspec.2.1 hspec.2.2
    have hvhat_le : (vhat ψtop : ℝ) ≤ 2 * (k : ℝ) * (R_init.card : ℝ) := by
      exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ ψtop)).trans hvhat_sum
    have hδ_alg : ε * δ ^ 3 * (2 * (k : ℝ)) ≤ (1 / 8 : ℝ) * ε := by
      have hkd : ε * δ ^ 3 * (2 * (k : ℝ)) = 2 * ε / (k : ℝ) ^ 2 := by dsimp only [δ]; field_simp
      rw [hkd, div_le_iff₀ (by positivity)]; nlinarith [hk2]
    have h1_lt : (1 : ℝ) ≤ (1 / 8 : ℝ) * ε * (R_init.card : ℝ) := by
      have h1 : (1 : ℝ) < (ε * δ ^ 3 * (2 * (k : ℝ))) * (R_init.card : ℝ) := by
        linarith [lt_of_lt_of_le hbounds.2.1 (mul_le_mul_of_nonneg_left hvhat_le hedpos.le)]
      calc (1 : ℝ) ≤ (ε * δ ^ 3 * (2 * (k : ℝ))) * (R_init.card : ℝ) := h1.le
        _ ≤ ((1 / 8 : ℝ) * ε) * (R_init.card : ℝ) :=
              mul_le_mul_of_nonneg_right hδ_alg (Nat.cast_nonneg _)
        _ = (1 / 8 : ℝ) * ε * (R_init.card : ℝ) := by ring
    obtain ⟨B, hBR, hwB⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum_pos)
    obtain ⟨j, rfl, hsj⟩ := hunit_cur B hBR (Nat.pos_of_ne_zero hwB)
    exact ⟨h1_lt, fun B' hB' hne ↦ hunit_cur B' hB' (Finset.card_pos.mpr hne),
      ⟨{j}, hBR, j, rfl, hsj⟩⟩

end NicePruning

end Papers.arxiv_2202_10904
