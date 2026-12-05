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

public import Papers.arxiv_2202_10904.NiceDecomp

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Observation 1 Unit-Item Erratum (`arXiv:2202.10904v1`, lines 214–216)

Formalizes an explicit counterexample (`observation1_unit_item_counterexample`) showing that
Observation 1 (`opt-nice = opt₁ + opt₂`) fails on valid inputs when unit-size items (`s j = 1`)
are allowed.

## Main declarations

- `observation1_unit_item_counterexample`: for every `0 < Δ ≤ 1` and `0 < ε ≤ 1 / 12`, constructs
  a grid value `g ≥ 4` with `g ∈ CertPowerGrid`, `g - 1, g + 1 ∉ CertPowerGrid` such that on
  `g + 1` items of size `1`, every optimal nice solution satisfies `(cert _).1 = 0`,
  `(cert _).2 = g`, and reward `g - 1`, whereas `opt1 Δ k s cert + opt2 k s cert = 0 + g = g`.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 3.3, Observation 1 (lines 211–216).
-/

public section

namespace Papers.arxiv_2202_10904

section Observation1UnitCounterexample

/-- **Unit-item counterexample to Observation 1 (`GRBC_arxiv.tex` lines 214–216)**:
when `s j = 1` items are allowed (`IsValidSizes s` without `IsStrictUnitSizes`), for every
`0 < Δ ≤ 1` and `0 < ε ≤ 1/12` there is a power-grid value `g ≥ 4` such that on `g + 1`
unit-size items, every optimal nice solution has `(cert _).1 = 0`, `(cert _).2 = g`, and
reward `g - 1`, whereas `opt₁ + opt₂ = 0 + g = g ≠ g - 1`. -/
theorem observation1_unit_item_counterexample {Δ ε : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    (hεpos : 0 < ε) (hεle : ε ≤ 1 / 12) :
    let k := invDeltaNat Δ
    let δ := afptasDelta Δ
    ∃ (g : ℕ), 4 ≤ g ∧
      CertPowerGrid ε δ g ∧ ¬ CertPowerGrid ε δ (g - 1) ∧ ¬ CertPowerGrid ε δ (g + 1) ∧
      let s : Fin (g + 1) → ℝ := fun _ ↦ 1
      IsValidSizes s ∧
      (∃ cert₀ P₀, IsNiceSolution Δ ε s cert₀ P₀ ∧ nebcReward Δ s P₀ = g - 1) ∧
      (∀ cert P, IsNiceSolution Δ ε s cert P → nebcReward Δ s P ≤ g - 1) ∧
      (∀ cert P, IsNiceSolution Δ ε s cert P →
        (∀ cert' P', IsNiceSolution Δ ε s cert' P' → nebcReward Δ s P' ≤ nebcReward Δ s P) →
          (cert (hugeClassIdx k 1)).1 = 0 ∧
          (cert (hugeClassIdx k 1)).2 = g ∧
          nebcReward Δ s P = g - 1 ∧
          opt1 Δ k s cert + opt2 k s cert = g ∧
          nebcReward Δ s P ≠ opt1 Δ k s cert + opt2 k s cert) := by
  classical
  intro k δ
  have hk4 : 4 ≤ k := four_le_invDeltaNat hΔpos hΔle
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hδdef : δ = 1 / (k : ℝ) := afptasDelta_def Δ
  have hδpos : 0 < δ := afptasDelta_pos hΔpos hΔle
  have hδq : δ ≤ 1 / 4 := afptasDelta_le_quarter hΔpos hΔle
  have hedpos : 0 < ε * δ ^ 3 := by positivity
  have hedle : ε * δ ^ 3 ≤ 1 / 768 := by
    have : δ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hδpos.le hδq 3
    nlinarith
  set r : ℝ := 1 + ε * δ ^ 3
  have hr1 : 1 < r := by linarith
  have hr32 : r ≤ 3 / 2 := by linarith
  let t₀ : ℕ := Nat.ceil (max (3 / (ε * δ ^ 3) / (r - 1)) 1)
  have ht0_pos : 1 ≤ t₀ := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_one]
    exact (le_max_right (3 / (ε * δ ^ 3) / (r - 1)) 1).trans (Nat.le_ceil _)
  have hpow_ge : 3 / (ε * δ ^ 3) ≤ r ^ t₀ := by
    have hbern : 1 + (t₀ : ℝ) * (r - 1) ≤ r ^ t₀ := by
      simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) t₀
    have h1 : 3 / (ε * δ ^ 3) / (r - 1) ≤ (t₀ : ℝ) :=
      (le_max_left _ _).trans (Nat.le_ceil _)
    have h2 : 3 / (ε * δ ^ 3) ≤ (t₀ : ℝ) * (r - 1) := (div_le_iff₀ (by linarith)).mp h1
    linarith
  let g : ℕ := Nat.floor (r ^ t₀)
  have hg_ge : 2304 ≤ g := by
    refine Nat.le_floor ?_
    have hlow : (2304 : ℝ) ≤ 3 / (ε * δ ^ 3) := by
      rw [le_div_iff₀ hedpos]; nlinarith
    exact_mod_cast hlow.trans hpow_ge
  have hg4 : 4 ≤ g := by omega
  have hg_grid : CertPowerGrid ε δ g := by
    rw [certPowerGrid_iff]
    exact ⟨(t₀ : ℤ), by simp [g, r]⟩
  have hgap_up : r ^ t₀ + 3 ≤ r ^ (t₀ + 1) := by
    have hmul : 3 ≤ (ε * δ ^ 3) * r ^ t₀ := by
      calc (3 : ℝ) = (ε * δ ^ 3) * (3 / (ε * δ ^ 3)) := by field_simp
        _ ≤ (ε * δ ^ 3) * r ^ t₀ := mul_le_mul_of_nonneg_left hpow_ge hedpos.le
    have hid : r ^ (t₀ + 1) - r ^ t₀ = (ε * δ ^ 3) * r ^ t₀ := by rw [pow_succ]; ring
    linarith
  have hgap_down : r ^ (t₀ - 1) + 2 ≤ r ^ t₀ := by
    have hpow_eq : r ^ t₀ = r * r ^ (t₀ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht0_pos, pow_succ']
    have hmul : 2 * r ≤ (ε * δ ^ 3) * r ^ t₀ := by
      calc 2 * r ≤ 2 * (3 / 2) := by linarith
        _ = (ε * δ ^ 3) * (3 / (ε * δ ^ 3)) := by field_simp
        _ ≤ (ε * δ ^ 3) * r ^ t₀ := mul_le_mul_of_nonneg_left hpow_ge hedpos.le
    have hmul2 : 2 ≤ (ε * δ ^ 3) * r ^ (t₀ - 1) := by
      rw [hpow_eq] at hmul
      nlinarith
    have hid : r ^ t₀ - r ^ (t₀ - 1) = (ε * δ ^ 3) * r ^ (t₀ - 1) := by
      rw [hpow_eq]; ring
    linarith
  have hg_succ_not : ¬ CertPowerGrid ε δ (g + 1) := by
    intro hgrid
    rcases certPowerGrid_iff.mp hgrid with ⟨t, ht⟩
    rcases le_or_gt t (t₀ : ℤ) with hle | _hgt
    · have hfl_le : Nat.floor (r ^ t) ≤ g := Nat.floor_mono (zpow_le_zpow_right₀ hr1.le hle)
      have heq : Nat.floor (r ^ t) = g + 1 := by simpa [r] using ht.symm
      omega
    · have hge1 : ((t₀ + 1 : ℕ) : ℤ) ≤ t := by omega
      have hpow_le : r ^ (t₀ + 1) ≤ r ^ t := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ hr1.le hge1
      have hg_le : (g : ℝ) ≤ r ^ t₀ := Nat.floor_le (by positivity)
      have hfl_ge : g + 3 ≤ Nat.floor (r ^ t) := by
        refine Nat.le_floor ?_
        push_cast; linarith
      have heq : Nat.floor (r ^ t) = g + 1 := by simpa [r] using ht.symm
      omega
  have hg_pred_not : ¬ CertPowerGrid ε δ (g - 1) := by
    intro hgrid
    rcases certPowerGrid_iff.mp hgrid with ⟨t, ht⟩
    rcases le_or_gt t ((t₀ - 1 : ℕ) : ℤ) with hle | _hgt
    · have hpow_le : r ^ t ≤ r ^ (t₀ - 1) := by
        simpa using zpow_le_zpow_right₀ hr1.le hle
      have hpow_lt : r ^ t₀ < (g : ℝ) + 1 := Nat.lt_floor_add_one (r ^ t₀)
      have hpow_lt_pred : r ^ (t₀ - 1) < ((g - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]; linarith
      have hfl_lt : Nat.floor (r ^ t) < g - 1 :=
        (Nat.floor_lt (by positivity)).mpr (lt_of_le_of_lt hpow_le hpow_lt_pred)
      have heq : Nat.floor (r ^ t) = g - 1 := by simpa [r] using ht.symm
      omega
    · have hge0 : (t₀ : ℤ) ≤ t := by omega
      have hfl_ge : g ≤ Nat.floor (r ^ t) := by
        have h1 : r ^ (t₀ : ℤ) ≤ r ^ t := zpow_le_zpow_right₀ hr1.le hge0
        exact Nat.floor_mono (by simpa using h1)
      have heq : Nat.floor (r ^ t) = g - 1 := by simpa [r] using ht.symm
      omega
  let s : Fin (g + 1) → ℝ := fun _ ↦ 1
  have hs_valid : IsValidSizes s := isValidSizes_iff.mpr fun _ ↦ ⟨zero_lt_one, le_rfl⟩
  let ψ₀ : Fin (hugeClassCount k) := hugeClassIdx k 1
  have h1_huge : 1 / (k : ℝ) ≤ (1 : ℝ) :=
    (div_le_one hk_pos).mpr (by exact_mod_cast (by omega : 1 ≤ k))
  have hH_psi0 : hugeClassFinset k s ψ₀ = Finset.univ := by
    ext j
    rw [mem_hugeClassFinset_iff, isHuge_iff]
    exact ⟨fun _ ↦ Finset.mem_univ j, fun _ ↦ ⟨h1_huge, rfl⟩⟩
  have hH_ne : ∀ ψ, ψ ≠ ψ₀ → hugeClassFinset k s ψ = ∅ := fun ψ hne ↦ by
    ext j; simp only [mem_hugeClassFinset_iff, isHuge_iff, s, Finset.notMem_empty, iff_false,
      not_and]
    intro _ heq; exact hne heq.symm
  have hnh_empty : nonHugeFinset k s = ∅ := by
    ext j
    rw [mem_nonHugeFinset_iff, isHuge_iff]
    exact ⟨fun h ↦ absurd h1_huge h, fun h ↦ absurd h (Finset.notMem_empty _)⟩
  have hnice_struct : ∀ cert P, IsNiceSolution Δ ε s cert P →
      (cert ψ₀).1 = 0 ∧ (cert ψ₀).2 ≤ g ∧ nebcReward Δ s P ≤ g - 1 ∧
      ((cert ψ₀).2 < g → nebcReward Δ s P ≤ g - 2) := fun cert P hP ↦ by
    rcases isNiceSolution_iff.mp hP with
      ⟨T₁, T₂, _hTdisj, hTunion, hT1_good, hT2_good, _, _, hT2_first, hvalid, hT1_cov, _⟩
    have hT2_parts : T₂ ⊆ P.parts := fun B hB ↦
      (Finset.mem_filter.mp (hTunion ▸ Finset.mem_union_right _ hB)).1
    have hT1_empty : T₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro B hB
      have hBg := isGoodBinI1_iff.mp (hT1_good B hB)
      have hBsz : binSize s B = (B.card : ℝ) := by
        rw [binSize_def, Finset.sum_congr rfl (fun _ _ ↦ rfl), Finset.sum_const, nsmul_eq_mul,
          mul_one]
      rw [hBsz] at hBg
      have hgt1 : 1 < B.card := by exact_mod_cast (by linarith [hBg.1] : (1 : ℝ) < B.card)
      have hlt2 : B.card < 2 := by exact_mod_cast (by linarith [hBg.2] : (B.card : ℝ) < 2)
      omega
    have hv0 : (cert ψ₀).1 = 0 := by
      have hcov := hT1_cov ψ₀
      rw [hT1_empty, Finset.sum_empty, Nat.cast_zero] at hcov
      have h0 : ((cert ψ₀).1 : ℝ) ≤ 0 := by linarith
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast h0)
    have hcert_psi0 := isValidCert_iff.mp hvalid ψ₀
    rw [hH_psi0, Finset.card_univ, Fintype.card_fin] at hcert_psi0
    have hu_le : (cert ψ₀).2 ≤ g := by
      have hle_n : (cert ψ₀).2 ≤ g + 1 := by omega
      rcases eq_or_lt_of_le hle_n with heq | hlt
      · exact absurd (heq ▸ hcert_psi0.2.2) hg_succ_not
      · omega
    have hT2_sing : ∀ B ∈ T₂, ∃ j ∈ firstItems k s ψ₀ (cert ψ₀).2, B = {j} := fun B hB ↦ by
      have hBg := isGoodBinI2_iff.mp (hT2_good B hB)
      have hBsz : binSize s B = (B.card : ℝ) := by
        rw [binSize_def, Finset.sum_congr rfl (fun _ _ ↦ rfl), Finset.sum_const, nsmul_eq_mul,
          mul_one]
      rw [hBsz] at hBg
      have h1 : 1 ≤ B.card := by exact_mod_cast hBg.1
      have h2 : B.card < 2 := by
        have : afptasDelta Δ ≤ 1 / 4 := hδq
        exact_mod_cast (by linarith [hBg.2] : (B.card : ℝ) < 2)
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (by omega : B.card = 1)
      have hjB : j ∈ B := hj ▸ Finset.mem_singleton_self j
      exact ⟨j, hT2_first ψ₀ B hB j hjB (hH_psi0 ▸ Finset.mem_univ j), hj⟩
    have hT2_le_u : T₂.card ≤ (cert ψ₀).2 := by
      have hsub : T₂ ⊆ (firstItems k s ψ₀ (cert ψ₀).2).image fun j ↦ ({j} : Finset (Fin (g + 1))) :=
        fun B hB ↦ by
          obtain ⟨j, hj, rfl⟩ := hT2_sing B hB
          exact Finset.mem_image_of_mem _ hj
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans card_firstItems_le)
    have hrew_eq : nebcReward Δ s P = T₂.card := by
      rw [nebcReward_def, partitionReward_def]
      have hfilt : @Finset.filter (Finset (Fin (g + 1))) (IsNearExactBin Δ s)
          (Classical.decPred _) P.parts = P.parts.filter (IsNearExactBin Δ s) := by ext; simp
      rw [hfilt, ← hTunion, hT1_empty, Finset.empty_union]
    have hT2_le_pred : T₂.card ≤ g - 1 := by
      rcases eq_or_lt_of_le hu_le with heq | _hlt
      · have hcardF : (firstItems k s ψ₀ g).card = g :=
          card_firstItems_eq (by rw [hH_psi0, Finset.card_univ, Fintype.card_fin]; omega)
        have hex_out : ∃ j_out : Fin (g + 1), j_out ∉ firstItems k s ψ₀ g := by
          by_contra hall
          push Not at hall
          have huniv : Finset.univ = firstItems k s ψ₀ g :=
            (Finset.eq_univ_iff_forall.mpr hall).symm
          have := congrArg Finset.card huniv
          rw [Finset.card_univ, Fintype.card_fin, hcardF] at this
          omega
        obtain ⟨j_out, hj_out⟩ := hex_out
        let B₀ := P.part j_out
        have hB0_mem : B₀ ∈ P.parts := P.part_mem.mpr (Finset.mem_univ j_out)
        have hB0_notT2 : B₀ ∉ T₂ := fun hB0T2 ↦ by
          obtain ⟨j, hjF, heqB⟩ := hT2_sing B₀ hB0T2
          have hj_mem : j_out ∈ ({j} : Finset (Fin (g + 1))) :=
            heqB ▸ P.mem_part (Finset.mem_univ j_out)
          rw [← Finset.mem_singleton.mp hj_mem, heq] at hjF
          exact hj_out hjF
        have hB0_notNE : ¬ IsNearExactBin Δ s B₀ := fun hne ↦ by
          have : B₀ ∈ P.parts.filter (IsNearExactBin Δ s) := Finset.mem_filter.mpr ⟨hB0_mem, hne⟩
          rw [← hTunion, hT1_empty, Finset.empty_union] at this
          exact hB0_notT2 this
        have hB0_card2 : 2 ≤ B₀.card := by
          have hB0_ne : 1 ≤ B₀.card := Finset.card_pos.mpr
            (Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hB0_mem))
          have hBsz : binSize s B₀ = (B₀.card : ℝ) := by
            rw [binSize_def, Finset.sum_congr rfl (fun _ _ ↦ rfl), Finset.sum_const, nsmul_eq_mul,
              mul_one]
          rw [isNearExactBin_iff, hBsz] at hB0_notNE
          by_contra hlt2
          have hcard1 : B₀.card = 1 := by omega
          apply hB0_notNE
          rw [hcard1, Nat.cast_one]
          exact ⟨le_rfl, by linarith⟩
        have hB0_mem_j : j_out ∈ B₀ := P.mem_part (Finset.mem_univ j_out)
        have hB0_erase : (B₀.erase j_out).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hB0_mem_j]; omega)
        obtain ⟨j_in, hj_in⟩ := hB0_erase
        have hj_in_ne : j_in ≠ j_out := (Finset.mem_erase.mp hj_in).1
        have hj_in_B0 : j_in ∈ B₀ := (Finset.mem_erase.mp hj_in).2
        have hj_in_F : j_in ∈ firstItems k s ψ₀ g := by
          by_contra hj_not
          have hsub : insert j_out (firstItems k s ψ₀ g) ⊆ Finset.univ := Finset.subset_univ _
          have hcard_ins : (insert j_out (firstItems k s ψ₀ g)).card = g + 1 := by
            rw [Finset.card_insert_of_notMem hj_out, hcardF]
          have huniv : insert j_out (firstItems k s ψ₀ g) = Finset.univ :=
            Finset.eq_of_subset_of_card_le hsub (by simp [hcard_ins])
          have hmem : j_in ∈ insert j_out (firstItems k s ψ₀ g) := huniv ▸ Finset.mem_univ j_in
          rcases Finset.mem_insert.mp hmem with heq' | hinF
          · exact hj_in_ne heq'
          · exact hj_not hinF
        have hj_in_notT2 : ({j_in} : Finset (Fin (g + 1))) ∉ T₂ := fun hmem ↦ by
          have h1 := P.part_eq_of_mem hB0_mem hj_in_B0
          have h2 := P.part_eq_of_mem (hT2_parts hmem) (Finset.mem_singleton_self j_in)
          exact hB0_notT2 ((h2.symm.trans h1) ▸ hmem)
        have hsub : T₂ ⊆ ((firstItems k s ψ₀ g).erase j_in).image
            fun j ↦ ({j} : Finset (Fin (g + 1))) := fun B hB ↦ by
          obtain ⟨j, hjF, rfl⟩ := hT2_sing B hB
          rw [heq] at hjF
          refine Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨?_, hjF⟩)
          rintro rfl; exact hj_in_notT2 hB
        calc T₂.card
            ≤ (((firstItems k s ψ₀ g).erase j_in).image _).card := Finset.card_le_card hsub
          _ ≤ ((firstItems k s ψ₀ g).erase j_in).card := Finset.card_image_le
          _ = g - 1 := by rw [Finset.card_erase_of_mem hj_in_F, hcardF]
      · have hle2 : (cert ψ₀).2 ≤ g - 2 := by
          by_contra hgt2
          have heq1 : (cert ψ₀).2 = g - 1 := by omega
          exact hg_pred_not (heq1 ▸ hcert_psi0.2.2)
        omega
    refine ⟨hv0, hu_le, hrew_eq ▸ hT2_le_pred, fun _hlt ↦ ?_⟩
    have hle2 : (cert ψ₀).2 ≤ g - 2 := by
      by_contra hgt2
      have heq1 : (cert ψ₀).2 = g - 1 := by omega
      exact hg_pred_not (heq1 ▸ hcert_psi0.2.2)
    omega
  let F := firstItems k s ψ₀ g
  have hF_card : F.card = g :=
    card_firstItems_eq (by rw [hH_psi0, Finset.card_univ, Fintype.card_fin]; omega)
  have hex_out : ∃ j_out : Fin (g + 1), j_out ∉ F := by
    by_contra hall; push Not at hall
    have := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
    rw [Finset.card_univ, Fintype.card_fin, hF_card] at this; omega
  obtain ⟨j_out, hj_out⟩ := hex_out
  obtain ⟨j₁, hj1F⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have hj_ne : j_out ≠ j₁ := fun heq ↦ hj_out (heq ▸ hj1F)
  let col₀ : Fin (g + 1) → Option (Fin (g + 1)) := fun j ↦
    if j = j_out ∨ j = j₁ then none else some j
  let P₀ : Finpartition (Finset.univ : Finset (Fin (g + 1))) := partitionOfColoring col₀
  let cert₀ : CertificateVec k := fun ψ ↦ if ψ = ψ₀ then (0, g) else (0, 0)
  let T₂₀ : Finset (Finset (Fin (g + 1))) := (F.erase j₁).image fun j ↦ {j}
  have hsing_mem : ∀ j ∈ F.erase j₁, ({j} : Finset (Fin (g + 1))) ∈ P₀.parts := fun j hj ↦ by
    have _hj_ne1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
    have _hj_neo : j ≠ j_out := fun heq ↦ hj_out (heq ▸ (Finset.mem_erase.mp hj).2)
    rw [mem_parts_partitionOfColoring_iff]
    refine ⟨⟨j, Finset.mem_singleton_self j⟩, some j, fun x ↦ ?_⟩
    simp only [col₀, Finset.mem_singleton]
    split_ifs with hx
    · exact ⟨fun h ↦ by subst h; tauto, fun h ↦ (nomatch h)⟩
    · simp only [Option.some.injEq, eq_comm]
  have hP0_cases : ∀ B ∈ P₀.parts, B = {j_out, j₁} ∨ B ∈ T₂₀ := fun B hB ↦ by
    rw [mem_parts_partitionOfColoring_iff] at hB
    rcases hB with ⟨⟨x, hx⟩, k₀, hk⟩
    have hxcol := (hk x).mp hx
    cases k₀ with
    | none =>
      left; ext z; rw [hk z, Finset.mem_insert, Finset.mem_singleton]
      dsimp only [col₀]; split_ifs with hz <;> simp [hz]
    | some y =>
      right
      have hy_not : ¬ (y = j_out ∨ y = j₁) := by
        by_cases h : x = j_out ∨ x = j₁
        · dsimp only [col₀] at hxcol; rw [ite_eq_left h] at hxcol; cases hxcol
        · dsimp only [col₀] at hxcol; rw [ite_eq_right h, Option.some.injEq] at hxcol
          subst hxcol; exact h
      have hBeq : B = {y} := by
        ext z; rw [hk z, Finset.mem_singleton]
        dsimp only [col₀]; split_ifs with hz
        · exact ⟨fun h ↦ (nomatch h), fun h ↦ by subst h; exact absurd hz hy_not⟩
        · simp [eq_comm]
      have hyF : y ∈ F := by
        have hsub : insert j_out F = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_insert_of_notMem hj_out, hF_card, Finset.card_univ,
              Fintype.card_fin])
        have hym : y ∈ insert j_out F := hsub ▸ Finset.mem_univ y
        exact (Finset.mem_insert.mp hym).resolve_left (fun h ↦ hy_not (Or.inl h))
      rw [hBeq]
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨fun h ↦ hy_not (Or.inr h), hyF⟩)
  have hT20_union : ∅ ∪ T₂₀ = P₀.parts.filter (IsNearExactBin Δ s) := by
    rw [Finset.empty_union]; ext B; simp only [Finset.mem_filter]
    constructor
    · intro hB
      rcases Finset.mem_image.mp hB with ⟨j, hj, rfl⟩
      refine ⟨hsing_mem j hj, isNearExactBin_iff.mpr ?_⟩
      rw [binSize_singleton]; exact ⟨le_rfl, by linarith⟩
    · rintro ⟨hBP, hBne⟩
      rcases hP0_cases B hBP with rfl | hB2
      · exfalso
        rw [isNearExactBin_iff, binSize_insert _ (Finset.notMem_singleton.mpr hj_ne),
          binSize_singleton] at hBne
        norm_num [s] at hBne; linarith
      · exact hB2
  have hnice0 : IsNiceSolution Δ ε s cert₀ P₀ := by
    rw [isNiceSolution_iff]
    refine ⟨∅, T₂₀, Finset.disjoint_empty_left _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert hT20_union using 2
    · intro B hB; exact absurd hB (Finset.notMem_empty _)
    · intro B hB
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      rw [isGoodBinI2_iff, binSize_singleton]; exact ⟨le_rfl, by linarith⟩
    · intro B hB; exact absurd hB (Finset.notMem_empty _)
    · intro ψ B hB; exact absurd hB (Finset.notMem_empty _)
    · intro ψ B hB j hj hjH
      have hψ : ψ = ψ₀ := by
        by_contra hne; rw [hH_ne ψ hne] at hjH; exact Finset.notMem_empty _ hjH
      subst hψ
      rcases Finset.mem_image.mp hB with ⟨x, hx, rfl⟩
      rw [Finset.mem_singleton.mp hj]
      simpa [cert₀] using (Finset.mem_erase.mp hx).2
    · rw [isValidCert_iff]; intro ψ
      by_cases hψ : ψ = ψ₀
      · subst hψ
        have hHu : hugeClassFinset (invDeltaNat Δ) s ψ₀ = Finset.univ := hH_psi0
        simp only [cert₀, ↓reduceIte]
        rw [hHu, Finset.card_univ, Fintype.card_fin]
        exact ⟨by omega, zero_mem_certPowerGrid hedpos, hg_grid⟩
      · simp only [cert₀, ite_eq_right hψ, add_zero, Nat.zero_le, true_and]
        exact ⟨zero_mem_certPowerGrid hedpos, zero_mem_certPowerGrid hedpos⟩
    · intro ψ; by_cases hψ : ψ = ψ₀ <;> simp [cert₀, hψ]
    · intro ψ
      by_cases hψ : ψ = ψ₀
      · subst hψ
        have hHu : hugeClassFinset (invDeltaNat Δ) s ψ₀ = Finset.univ := hH_psi0
        simp only [cert₀, ↓reduceIte]
        have hsum : ∑ B ∈ T₂₀, (B ∩ hugeClassFinset (invDeltaNat Δ) s ψ₀).card = g - 1 := by
          simp only [hHu, Finset.inter_univ]
          dsimp only [T₂₀]
          rw [Finset.sum_image (fun x _ y _ h ↦ Finset.singleton_injective h)]
          simp only [Finset.card_singleton, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem hj1F, hF_card]
        rw [hsum, Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
        have hg_r : (4 : ℝ) ≤ g := by exact_mod_cast hg4
        linarith
      · simp only [cert₀, ite_eq_right hψ, Nat.cast_zero, zero_div]
        exact Nat.cast_nonneg _
  have hrew0 : nebcReward Δ s P₀ = g - 1 := by
    rw [nebcReward_def, partitionReward_def]
    have hfilt : @Finset.filter (Finset (Fin (g + 1))) (IsNearExactBin Δ s)
        (Classical.decPred _) P₀.parts = P₀.parts.filter (IsNearExactBin Δ s) := by ext; simp
    rw [hfilt, ← hT20_union, Finset.empty_union]
    rw [Finset.card_image_of_injective _ (fun x y h ↦ Finset.singleton_injective h),
      Finset.card_erase_of_mem hj1F, hF_card]
  refine ⟨g, hg4, hg_grid, hg_pred_not, hg_succ_not, hs_valid,
    ⟨cert₀, P₀, hnice0, hrew0⟩, fun cert P hP ↦ (hnice_struct cert P hP).2.2.1, ?_⟩
  intro cert P hP hopt
  obtain ⟨hv0, hu_le, hrew_le, hrew_lt⟩ := hnice_struct cert P hP
  have hopt_ge : g - 1 ≤ nebcReward Δ s P := hrew0 ▸ hopt cert₀ P₀ hnice0
  have hrew_eq : nebcReward Δ s P = g - 1 := le_antisymm hrew_le hopt_ge
  have hu_eq : (cert ψ₀).2 = g := by
    by_contra hne
    have := hrew_lt (lt_of_le_of_ne hu_le hne)
    omega
  have hI1_empty : subproblemI1Set k s cert = ∅ := by
    ext j; simp only [mem_subproblemI1Set_iff, Finset.notMem_empty, iff_false, not_exists]
    intro ψ hj
    have hcv := (isValidCert_iff.mp
      ((isNiceSolution_iff.mp hP).choose_spec.choose_spec.2.2.2.2.2.2.2.1) ψ).1
    by_cases hψ : ψ = ψ₀
    · subst hψ; rw [hv0] at hj
      have hle0 := card_lastItems_le (k := k) (s := s) (ψ := ψ₀) (v := 0)
      have hpos0 : 0 < (lastItems k s ψ₀ 0).card := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    · rw [hH_ne ψ hψ, Finset.card_empty] at hcv
      have hjH := lastItems_subset hj
      rw [hH_ne ψ hψ] at hjH
      exact Finset.notMem_empty _ hjH
  have hopt1_zero : opt1 Δ k s cert = 0 := by
    rw [opt1_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun P₁ _ ↦ ?_)
    rw [rewardI1_eq_card_filter]
    have hP1_mt : P₁.parts = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro B hB
      have hsub := hI1_empty ▸ P₁.le hB
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr (P₁.ne_bot hB)
      exact Finset.notMem_empty _ (hsub hj)
    simp [hP1_mt]
  have hI2_eq : subproblemI2Set k s cert = F := by
    ext j
    simp only [mem_subproblemI2Set_iff, hnh_empty, Finset.notMem_empty, false_or]
    constructor
    · rintro ⟨ψ, hj⟩
      by_cases hψ : ψ = ψ₀
      · subst hψ; rwa [hu_eq] at hj
      · exfalso; have hjH := firstItems_subset hj; rw [hH_ne ψ hψ] at hjH
        exact Finset.notMem_empty _ hjH
    · intro hj
      exact ⟨ψ₀, by rw [hu_eq]; exact hj⟩
  have hopt2_eq : opt2 k s cert = g := by
    refine le_antisymm ?_ ?_
    · rw [opt2_def]
      refine Finset.sup_le fun P₂ _ ↦ ?_
      rw [rewardI2_eq_card_filter]
      have hsub : (P₂.parts.filter (IsGoodBinI2 (1 / (k : ℝ)) s)).card ≤ P₂.parts.card :=
        Finset.card_filter_le _ _
      have hP2_card : P₂.parts.card ≤ (subproblemI2Set k s cert).card := by
        calc P₂.parts.card = ∑ _B ∈ P₂.parts, 1 := by simp
          _ ≤ ∑ B ∈ P₂.parts, B.card := Finset.sum_le_sum fun B hB ↦
              Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (P₂.ne_bot hB))
          _ = (subproblemI2Set k s cert).card := P₂.sum_card_parts
      have hle_F : (subproblemI2Set k s cert).card ≤ g := by rw [hI2_eq, hF_card]
      exact hsub.trans (hP2_card.trans hle_F)
    · let P₂ : Finpartition (subproblemI2Set k s cert) := ⊥
      have hP2_half : HasCertHalfI2 k s cert P₂ := by
        rw [hasCertHalfI2_iff]; intro ψ
        by_cases hψ : ψ = ψ₀
        · subst hψ
          have hfilt : P₂.parts.filter (IsGoodBinI2 (1 / (k : ℝ)) s) = P₂.parts := by
            ext B; simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hB
            obtain ⟨j, _, rfl⟩ := Finpartition.mem_bot_iff.mp hB
            rw [isGoodBinI2_iff, binSize_singleton]; exact ⟨le_rfl, by linarith [hδdef ▸ hδpos]⟩
          rw [hfilt, hu_eq]
          have hsum : ∑ B ∈ P₂.parts, ((B ∩ hugeClassFinset k s ψ₀).card : ℝ) = g := by
            norm_cast
            calc ∑ B ∈ P₂.parts, (B ∩ hugeClassFinset k s ψ₀).card
              _ = ∑ B ∈ P₂.parts, B.card := Finset.sum_congr rfl fun B _ ↦ by
                  rw [hH_psi0, Finset.inter_univ]
              _ = (subproblemI2Set k s cert).card := P₂.sum_card_parts
              _ = g := by rw [hI2_eq, hF_card]
          rw [hsum]
          have : (4 : ℝ) ≤ g := by exact_mod_cast hg4
          linarith
        · have hcv := (isValidCert_iff.mp
            ((isNiceSolution_iff.mp hP).choose_spec.choose_spec.2.2.2.2.2.2.2.1) ψ).1
          rw [hH_ne ψ hψ, Finset.card_empty] at hcv
          have h0 : (cert ψ).2 = 0 := by omega
          rw [h0, Nat.cast_zero, zero_div]
          exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hP2_rew : rewardI2 k s P₂ = g := by
        rw [rewardI2_eq_card_filter]
        have hfilt : P₂.parts.filter (IsGoodBinI2 (1 / (k : ℝ)) s) = P₂.parts := by
          ext B; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hB
          obtain ⟨j, _, rfl⟩ := Finpartition.mem_bot_iff.mp hB
          rw [isGoodBinI2_iff, binSize_singleton]; exact ⟨le_rfl, by linarith [hδdef ▸ hδpos]⟩
        rw [hfilt, Finpartition.card_bot, hI2_eq, hF_card]
      exact hP2_rew.symm.le.trans (rewardI2_le_opt2 hP2_half)
  have hsum_opt : opt1 Δ k s cert + opt2 k s cert = g := by
    rw [hopt1_zero, hopt2_eq, zero_add]
  dsimp only [s] at hsum_opt hrew_eq
  refine ⟨hv0, hu_eq, hrew_eq, hsum_opt, ?_⟩
  rw [hsum_opt, hrew_eq]
  omega

end Observation1UnitCounterexample

end Papers.arxiv_2202_10904
