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
public import Papers.arxiv_2202_10904.NicePruning
public import Papers.arxiv_2202_10904.NiceRepack

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of Near-Optimal Nice Solutions (`arXiv:2202.10904v1`, §3 Lemma 1)

Formalizes Lemma 1 of Section 3 (`exists_nice_solution`): every feasible partition `sol` can be
transformed into a nice solution `soln` with certificate vector `cert` and reward at least
`(1 - 2 * ε) * nebcReward Δ s sol`.

## Main declarations

- `exists_nice_solution`: Lemma 1 (`GRBC_arxiv.tex`, lines 178–198).

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 3.2, Lemma 1 (lines 178–198).
-/

public section

namespace Papers.arxiv_2202_10904

section Lemma1Proof

/-- **Lemma 1** (`GRBC_arxiv.tex`, lines 178–198): Every feasible partition `sol` can be
transformed into a nice solution `soln` with some certificate `cert` and reward at least
`(1 - 2 * ε) * nebcReward Δ s sol`. -/
theorem exists_nice_solution {n : ℕ} {Δ ε : ℝ} (hΔpos : 0 < Δ) (hΔle : Δ ≤ 1)
    (hεpos : 0 < ε) (hεle : ε ≤ 1 / 12) {s : Fin n → ℝ} (hs : IsValidSizes s)
    (sol : Finpartition (Finset.univ : Finset (Fin n))) :
    ∃ (cert : CertificateVec (invDeltaNat Δ))
      (soln : Finpartition (Finset.univ : Finset (Fin n))),
      IsNiceSolution Δ ε s cert soln ∧
      (1 - 2 * ε) * (nebcReward Δ s sol : ℝ) ≤ (nebcReward Δ s soln : ℝ) := by
  classical
  let k := invDeltaNat Δ
  let δ := afptasDelta Δ
  have hk4 : 4 ≤ k := four_le_invDeltaNat hΔpos hΔle
  have hδpos : 0 < δ := afptasDelta_pos hΔpos hΔle
  have hδq : δ ≤ 1 / 4 := afptasDelta_le_quarter hΔpos hΔle
  have hδ4 : δ ≤ Δ / 4 := afptasDelta_le_div_four hΔpos hΔle
  have hδdef : δ = 1 / (k : ℝ) := afptasDelta_def Δ
  have hedpos : 0 < ε * δ ^ 3 := by positivity
  have hedle : ε * δ ^ 3 ≤ 1 / 2 := by
    have : δ ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hδpos.le hδq 3; nlinarith
  obtain ⟨sol', T₁', T₂', hTdisj', hTunion', hrew', hT1', hT2', hunit_T2', _⟩ :=
    step1_initial_partition hΔpos hΔle hs sol
  have hT1_sz : ∀ B ∈ T₁', binSize s B < 2 := fun B hB ↦ by linarith [(hT1' B hB).2.1]
  have hT1_unit : ∀ B ∈ T₁', (∃ j ∈ B, s j = 1) → ∃ j, B = {j} ∧ s j = 1 :=
    fun B hB ⟨j, hjB, hsj⟩ ↦ by
      exfalso
      have h1 := (Finset.mem_filter.mp (hTunion' ▸ Finset.mem_union_left _ hB)).1
      have h2 := (Finset.mem_filter.mp (hTunion' ▸ Finset.mem_union_right _ (hunit_T2' j hsj))).1
      have heq : B = {j} := (sol'.part_eq_of_mem h1 hjB).symm.trans
        (sol'.part_eq_of_mem h2 (Finset.mem_singleton_self j))
      exact Finset.disjoint_left.mp hTdisj' hB (heq ▸ hunit_T2' j hsj)
  have hT2_sz : ∀ B ∈ T₂', binSize s B < 2 := fun B hB ↦ by linarith [(hT2' B hB).2]
  have hT2_unit : ∀ B ∈ T₂', (∃ j ∈ B, s j = 1) → ∃ j, B = {j} ∧ s j = 1 :=
    fun B hB ⟨j, hjB, hsj⟩ ↦ by
      have h1 := (Finset.mem_filter.mp (hTunion' ▸ Finset.mem_union_right _ hB)).1
      have h2 := (Finset.mem_filter.mp (hTunion' ▸ Finset.mem_union_right _ (hunit_T2' j hsj))).1
      exact ⟨j, (sol'.part_eq_of_mem h1 hjB).symm.trans
        (sol'.part_eq_of_mem h2 (Finset.mem_singleton_self j)), hsj⟩
  obtain ⟨R₁, hR1sub, hR1cap, hR1card, _⟩ :=
    prune_classes_loop hk4 hεpos hεle hs T₁' hT1_sz hT1_unit
  obtain ⟨R₂, hR2sub, hR2cap, hR2card, hR2unit⟩ :=
    prune_classes_loop hk4 hεpos hεle hs T₂' hT2_sz hT2_unit
  let U_del := (unitSizeSubset s).filter fun j ↦ {j} ∈ T₂' \ R₂
  have hT2_choice : ∃ T₂'' ⊆ R₂, ∃ U_pairs ⊆ unitSizeSubset s,
      ((T₂' \ T₂'').card : ℝ) ≤ (1 / 2 : ℝ) * ε * (T₂'.card : ℝ) ∧
      U_pairs.card % 2 = 0 ∧
      (∀ j : Fin n, s j = 1 → ({j} ∈ T₂'' ↔ j ∉ U_pairs)) ∧
      (U_pairs.Nonempty → ∃ B ∈ T₂' \ R₂, ∃ j ∈ B, s j = 1) := by
    by_cases heven : U_del.card % 2 = 0
    · refine ⟨R₂, Finset.Subset.rfl, U_del, Finset.filter_subset _ _, ?_, heven, ?_, ?_⟩
      · have h0 : (0 : ℝ) ≤ ε * (T₂'.card : ℝ) := by positivity
        linarith [hR2card]
      · intro j hsj; have hj_in := hunit_T2' j hsj
        exact ⟨fun hR h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).2).2 hR, fun hn ↦ by
          by_contra hnr
          exact hn (Finset.mem_filter.mpr ⟨mem_unitSizeSubset_iff.mpr hsj,
            Finset.mem_sdiff.mpr ⟨hj_in, hnr⟩⟩)⟩
      · rintro ⟨j, hj⟩; rw [Finset.mem_filter, mem_unitSizeSubset_iff] at hj
        exact ⟨{j}, hj.2, j, Finset.mem_singleton_self j, hj.1⟩
    · obtain ⟨j_d, hjd⟩ := Finset.card_pos.mp (by omega : 0 < U_del.card)
      rw [Finset.mem_filter, mem_unitSizeSubset_iff] at hjd
      have hex_del : ∃ B ∈ T₂' \ R₂, ∃ j ∈ B, s j = 1 :=
        ⟨{j_d}, hjd.2, j_d, Finset.mem_singleton_self j_d, hjd.1⟩
      obtain ⟨h1_le, _, _, hB0_R2, j₀, rfl, hsj0⟩ := hR2unit hex_del
      let T₂'' := R₂.erase {j₀}; let U_pairs := insert j₀ U_del
      have hj0_not : j₀ ∉ U_del := fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).2).2 hB0_R2
      have hdiff_eq : T₂' \ T₂'' = insert {j₀} (T₂' \ R₂) := by
        ext B; simp only [T₂'', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        refine ⟨fun ⟨hT, hn⟩ ↦ if heq : B = {j₀} then Or.inl heq else
            Or.inr ⟨hT, fun hr ↦ hn ⟨heq, hr⟩⟩, ?_⟩
        rintro (rfl | ⟨hT, hr⟩)
        · exact ⟨hR2sub hB0_R2, fun h ↦ h.1 rfl⟩
        · exact ⟨hT, fun h ↦ hr h.2⟩
      have hj0_ndiff : ({j₀} : Finset (Fin n)) ∉ T₂' \ R₂ := fun h ↦
        (Finset.mem_sdiff.mp h).2 hB0_R2
      refine ⟨T₂'', Finset.erase_subset _ _, U_pairs, Finset.insert_subset_iff.mpr
        ⟨mem_unitSizeSubset_iff.mpr hsj0, Finset.filter_subset _ _⟩, ?_, ?_, ?_, fun _ ↦ hex_del⟩
      · rw [hdiff_eq, Finset.card_insert_of_notMem hj0_ndiff, Nat.cast_add, Nat.cast_one]; linarith
      · rw [Finset.card_insert_of_notMem hj0_not]; omega
      · intro j hsj; have hj_in := hunit_T2' j hsj
        by_cases hjj0 : j = j₀
        · subst hjj0
          exact ⟨fun h ↦ absurd rfl (Finset.mem_erase.mp h).1,
            fun h ↦ absurd (Finset.mem_insert_self _ _) h⟩
        · have hne : ({j} : Finset (Fin n)) ≠ {j₀} := fun h ↦ hjj0 (Finset.singleton_injective h)
          rw [Finset.mem_erase, and_iff_right hne, Finset.mem_insert,
            not_or, and_iff_right hjj0]
          exact ⟨fun hR h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).2).2 hR, fun hn ↦ by
            by_contra hnr
            exact hn (Finset.mem_filter.mpr ⟨mem_unitSizeSubset_iff.mpr hsj,
              Finset.mem_sdiff.mpr ⟨hj_in, hnr⟩⟩)⟩
  obtain ⟨T₂'', hT2sub, U_pairs, hUp_sub, hT2''card, hUp_even, hUp_iff, hUp_del⟩ := hT2_choice
  let T₁'' := R₁
  let halfU := U_pairs.card / 2
  have hUp_card : U_pairs.card = 2 * halfU := by omega
  let eU : ↥U_pairs ≃ Fin (2 * halfU) :=
    U_pairs.equivFin.trans (Equiv.cast (congrArg Fin hUp_card))
  let c_sol'' : Fin n → Sum (Finset (Fin n)) (Sum (Fin halfU) (Fin n)) := fun j ↦
    if sol'.part j ∈ T₁'' ∪ T₂'' then Sum.inl (sol'.part j)
    else if hj : j ∈ U_pairs then
      Sum.inr (Sum.inl ⟨(eU ⟨j, hj⟩).1 / 2, Nat.div_lt_of_lt_mul (eU ⟨j, hj⟩).2⟩)
    else Sum.inr (Sum.inr j)
  let sol'' : Finpartition (Finset.univ : Finset (Fin n)) := partitionOfColoring c_sol''
  have hc_inl : ∀ j B, c_sol'' j = Sum.inl B ↔
      sol'.part j ∈ T₁'' ∪ T₂'' ∧ sol'.part j = B := fun j B ↦ by
    dsimp only [c_sol'']; by_cases hp : sol'.part j ∈ T₁'' ∪ T₂''
    · rw [ite_eq_left hp, Sum.inl.injEq]; exact ⟨fun h ↦ ⟨hp, h⟩, (·.2)⟩
    · rw [ite_eq_right hp]
      split_ifs <;> exact ⟨fun h ↦ (nomatch h), fun h ↦ absurd h.1 hp⟩
  have hc_up : ∀ j p, c_sol'' j = Sum.inr (Sum.inl p) ↔
      sol'.part j ∉ T₁'' ∪ T₂'' ∧ ∃ hj : j ∈ U_pairs, (eU ⟨j, hj⟩).1 / 2 = p.1 := fun j p ↦ by
    dsimp only [c_sol'']; by_cases hp : sol'.part j ∈ T₁'' ∪ T₂''
    · rw [ite_eq_left hp]; exact ⟨fun h ↦ (nomatch h), fun h ↦ absurd hp h.1⟩
    · rw [ite_eq_right hp]; by_cases hj : j ∈ U_pairs
      · rw [dite_eq_left hj, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]
        exact ⟨fun h ↦ ⟨hp, hj, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
      · rw [dite_eq_right hj]; exact ⟨fun h ↦ (nomatch h), fun ⟨_, hj', _⟩ ↦ absurd hj' hj⟩
  have hc_sing : ∀ j x, c_sol'' j = Sum.inr (Sum.inr x) ↔
      sol'.part j ∉ T₁'' ∪ T₂'' ∧ j ∉ U_pairs ∧ j = x := fun j x ↦ by
    dsimp only [c_sol'']; by_cases hp : sol'.part j ∈ T₁'' ∪ T₂''
    · rw [ite_eq_left hp]; exact ⟨fun h ↦ (nomatch h), fun h ↦ absurd hp h.1⟩
    · rw [ite_eq_right hp]; by_cases hj : j ∈ U_pairs
      · rw [dite_eq_left hj]; exact ⟨fun h ↦ (nomatch h), fun h ↦ absurd hj h.2.1⟩
      · rw [dite_eq_right hj, Sum.inr.injEq, Sum.inr.injEq]
        exact ⟨fun h ↦ ⟨hp, hj, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  have hT_sub_sol' : T₁'' ∪ T₂'' ⊆ sol'.parts := fun B hB ↦ by
    rcases Finset.mem_union.mp hB with hB1 | hB2
    · exact (Finset.mem_filter.mp (hTunion' ▸ Finset.mem_union_left _ (hR1sub hB1))).1
    · exact (Finset.mem_filter.mp (hTunion' ▸ Finset.mem_union_right _ (hR2sub (hT2sub hB2)))).1
  have hT_parts'' : ∀ B ∈ T₁'' ∪ T₂'', B ∈ sol''.parts := fun B hB ↦ by
    have hBs := hT_sub_sol' hB
    rw [mem_parts_partitionOfColoring_iff]
    refine ⟨Finset.nonempty_iff_ne_empty.mpr (sol'.ne_bot hBs), Sum.inl B, fun j ↦ ?_⟩
    rw [hc_inl]
    exact ⟨fun hj ↦ ⟨(sol'.part_eq_of_mem hBs hj).symm ▸ hB, sol'.part_eq_of_mem hBs hj⟩,
      fun ⟨_, heq⟩ ↦ heq ▸ sol'.mem_part (Finset.mem_univ j)⟩
  have hsol''_cases : ∀ B ∈ sol''.parts, B ∈ T₁'' ∪ T₂'' ∨
      (∃ x y : Fin n, x ≠ y ∧ x ∈ U_pairs ∧ y ∈ U_pairs ∧ B = {x, y}) ∨
      (∃ j : Fin n, s j < 1 ∧ B = {j}) := by
    intro B hB; rw [mem_parts_partitionOfColoring_iff] at hB
    rcases hB with ⟨⟨j₀, hj0⟩, B₀ | (p | j₁), hk⟩
    · obtain ⟨hp0, rfl⟩ := (hc_inl j₀ B₀).mp ((hk j₀).mp hj0)
      have hBeq : B = sol'.part j₀ := by
        ext j; rw [hk j, hc_inl]
        exact ⟨fun ⟨_, heq⟩ ↦ heq ▸ sol'.mem_part (Finset.mem_univ j), fun hj ↦
          ⟨(sol'.part_eq_of_mem (sol'.part_mem.mpr (Finset.mem_univ j₀)) hj).symm ▸ hp0,
            sol'.part_eq_of_mem (sol'.part_mem.mpr (Finset.mem_univ j₀)) hj⟩⟩
      exact Or.inl (hBeq ▸ hp0)
    · obtain ⟨_, hj0_up, _⟩ := (hc_up j₀ p).mp ((hk j₀).mp hj0)
      let i₁ : Fin (2 * halfU) := ⟨2 * p.1, by omega⟩
      let i₂ : Fin (2 * halfU) := ⟨2 * p.1 + 1, by omega⟩
      let x := (eU.symm i₁).1; let y := (eU.symm i₂).1
      have hxy_ne : x ≠ y := fun h ↦ by
        have := congrArg Fin.val (eU.symm.injective (Subtype.ext h))
        dsimp only [i₁, i₂] at this; omega
      have hmem_up : ∀ z (hz : z ∈ U_pairs), sol'.part z ∉ T₁'' ∪ T₂'' := fun z hz hmem ↦ by
        have hsz : s z = 1 := mem_unitSizeSubset_iff.mp (hUp_sub hz)
        have hz2 : {z} ∈ T₂' := hunit_T2' z hsz
        have hpart : sol'.part z = {z} := sol'.part_eq_of_mem
          ((Finset.mem_filter.mp (hTunion' ▸ Finset.mem_union_right _ hz2)).1)
          (Finset.mem_singleton_self z)
        rw [hpart] at hmem
        exact (Finset.mem_union.mp hmem).elim
          (fun h1 ↦ Finset.disjoint_left.mp hTdisj' (hR1sub h1) hz2)
          (fun h2 ↦ (hUp_iff z hsz).mp h2 hz)
      have hBeq : B = {x, y} := by
        ext z; rw [hk z, hc_up, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨_, hz_up, hdiv⟩ ↦ ?_, ?_⟩
        · have hcases : (eU ⟨z, hz_up⟩).1 = 2 * p.1 ∨ (eU ⟨z, hz_up⟩).1 = 2 * p.1 + 1 := by omega
          exact hcases.elim
            (fun h ↦ Or.inl (congrArg Subtype.val
              ((Equiv.eq_symm_apply eU).mpr (show eU ⟨z, hz_up⟩ = i₁ from Fin.ext h))))
            (fun h ↦ Or.inr (congrArg Subtype.val
              ((Equiv.eq_symm_apply eU).mpr (show eU ⟨z, hz_up⟩ = i₂ from Fin.ext h))))
        · rintro (rfl | rfl)
          · refine ⟨hmem_up _ (eU.symm i₁).2, (eU.symm i₁).2, ?_⟩
            rw [Subtype.coe_eta, eU.apply_symm_apply]; simp [i₁]
          · refine ⟨hmem_up _ (eU.symm i₂).2, (eU.symm i₂).2, ?_⟩
            rw [Subtype.coe_eta, eU.apply_symm_apply]; dsimp only [i₂]; omega
      exact Or.inr (Or.inl ⟨x, y, hxy_ne, (eU.symm i₁).2, (eU.symm i₂).2, hBeq⟩)
    · obtain ⟨hj0_np, hj0_nup, rfl⟩ := (hc_sing j₀ j₁).mp ((hk j₀).mp hj0)
      have hsj0_lt : s j₀ < 1 := lt_of_le_of_ne (isValidSizes_iff.mp hs j₀).2 fun hsj ↦ by
        have hpart : sol'.part j₀ = {j₀} := sol'.part_eq_of_mem
          ((Finset.mem_filter.mp (hTunion' ▸ Finset.mem_union_right _ (hunit_T2' j₀ hsj))).1)
          (Finset.mem_singleton_self j₀)
        exact hj0_np (Finset.mem_union_right _ (hpart ▸ (hUp_iff j₀ hsj).mpr hj0_nup))
      have hBeq : B = {j₀} := by
        ext z; rw [hk z, hc_sing, Finset.mem_singleton]
        exact ⟨(·.2.2), by rintro rfl; exact ⟨hj0_np, hj0_nup, rfl⟩⟩
      exact Or.inr (Or.inr ⟨j₀, hsj0_lt, hBeq⟩)
  let c₁ : Fin (hugeClassCount k) → ℕ := fun ψ ↦ ∑ B ∈ T₁'', (B ∩ hugeClassFinset k s ψ).card
  let c₂ : Fin (hugeClassCount k) → ℕ := fun ψ ↦ ∑ B ∈ T₂'', (B ∩ hugeClassFinset k s ψ).card
  let v_fn : Fin (hugeClassCount k) → ℕ :=
    fun ψ ↦ (exists_smallest_certPowerGrid_ge hedpos (c₁ ψ)).choose
  let u_fn : Fin (hugeClassCount k) → ℕ :=
    fun ψ ↦ (exists_smallest_certPowerGrid_ge hedpos (c₂ ψ)).choose
  let cert : CertificateVec k := fun ψ ↦ (v_fn ψ, u_fn ψ)
  have hcert_v := fun ψ ↦ (exists_smallest_certPowerGrid_ge hedpos (c₁ ψ)).choose_spec
  have hcert_u := fun ψ ↦ (exists_smallest_certPowerGrid_ge hedpos (c₂ ψ)).choose_spec
  have hcert_valid : IsValidCert Δ ε s cert := isValidCert_iff.mpr fun ψ ↦ by
    have hc1_le_cap : c₁ ψ ≤ (exists_largest_certPowerGrid_le hedpos
        (∑ B ∈ T₁', (B ∩ hugeClassFinset k s ψ).card)).choose := by
      simpa [c₁, T₁'', hδdef] using hR1cap ψ
    have hc2_le_cap : c₂ ψ ≤ (exists_largest_certPowerGrid_le hedpos
        (∑ B ∈ T₂', (B ∩ hugeClassFinset k s ψ).card)).choose :=
      (Finset.sum_le_sum_of_subset hT2sub).trans (by simpa [hδdef] using hR2cap ψ)
    have hcap1_spec := (exists_largest_certPowerGrid_le hedpos
      (∑ B ∈ T₁', (B ∩ hugeClassFinset k s ψ).card)).choose_spec
    have hcap2_spec := (exists_largest_certPowerGrid_le hedpos
      (∑ B ∈ T₂', (B ∩ hugeClassFinset k s ψ).card)).choose_spec
    have hv_le : v_fn ψ ≤ ∑ B ∈ T₁', (B ∩ hugeClassFinset k s ψ).card :=
      ((hcert_v ψ).2.2 _ hc1_le_cap hcap1_spec.2.1).trans hcap1_spec.1
    have hu_le : u_fn ψ ≤ ∑ B ∈ T₂', (B ∩ hugeClassFinset k s ψ).card :=
      ((hcert_u ψ).2.2 _ hc2_le_cap hcap2_spec.2.1).trans hcap2_spec.1
    have hsum_T12 : ∑ B ∈ T₁', (B ∩ hugeClassFinset k s ψ).card +
        ∑ B ∈ T₂', (B ∩ hugeClassFinset k s ψ).card ≤ (hugeClassFinset k s ψ).card := by
      have hsub1 : T₁' ⊆ sol'.parts := fun B hB ↦
        (Finset.mem_filter.mp (hTunion' ▸ Finset.mem_union_left _ hB)).1
      have hsub2 : T₂' ⊆ sol'.parts := fun B hB ↦
        (Finset.mem_filter.mp (hTunion' ▸ Finset.mem_union_right _ hB)).1
      rw [← Finset.sum_union hTdisj']
      have hpd : Set.PairwiseDisjoint ((T₁' ∪ T₂' : Finset (Finset (Fin n))) : Set (Finset (Fin n)))
          (fun B ↦ B ∩ hugeClassFinset k s ψ) := fun A hA B hB hne ↦
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          (sol'.disjoint ((Finset.mem_union.mp hA).elim (hsub1 ·) (hsub2 ·))
            ((Finset.mem_union.mp hB).elim (hsub1 ·) (hsub2 ·)) hne)
      rw [← Finset.card_biUnion (fun A hA B hB hne ↦ hpd hA hB hne)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun B _ ↦ Finset.inter_subset_right)
    have hvu : u_fn ψ + v_fn ψ ≤ (hugeClassFinset k s ψ).card := by omega
    dsimp only [cert, k] at hvu ⊢
    exact ⟨hvu, (hcert_v ψ).2.1, (hcert_u ψ).2.1⟩
  have hc1_eq : ∀ ψ, (T₁''.biUnion id ∩ hugeClassFinset k s ψ).card = c₁ ψ := fun ψ ↦ by
    have hpd : Set.PairwiseDisjoint (T₁'' : Set (Finset (Fin n)))
        (fun B ↦ B ∩ hugeClassFinset k s ψ) := fun A hA B hB hne ↦
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (sol'.disjoint (hT_sub_sol' (Finset.mem_union_left _ hA))
          (hT_sub_sol' (Finset.mem_union_left _ hB)) hne)
    rw [Finset.biUnion_inter]; simp only [id_eq]
    rw [Finset.card_biUnion (fun A hA B hB hne ↦ hpd hA hB hne)]
  have hc2_eq : ∀ ψ, (T₂''.biUnion id ∩ hugeClassFinset k s ψ).card = c₂ ψ := fun ψ ↦ by
    have hpd : Set.PairwiseDisjoint (T₂'' : Set (Finset (Fin n)))
        (fun B ↦ B ∩ hugeClassFinset k s ψ) := fun A hA B hB hne ↦
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (sol'.disjoint (hT_sub_sol' (Finset.mem_union_right _ hA))
          (hT_sub_sol' (Finset.mem_union_right _ hB)) hne)
    rw [Finset.biUnion_inter]; simp only [id_eq]
    rw [Finset.card_biUnion (fun A hA B hB hne ↦ hpd hA hB hne)]
  have hex_tau : ∀ ψ : Fin (hugeClassCount k),
      ∃ τ : Equiv.Perm (Fin n),
        (∀ j ∉ hugeClassFinset k s ψ, τ j = j) ∧
        (∀ j ∈ hugeClassFinset k s ψ, τ j ∈ hugeClassFinset k s ψ) ∧
        (∀ j ∈ T₁''.biUnion id ∩ hugeClassFinset k s ψ,
          τ j ∈ lastItems k s ψ (cert ψ).1 ∧ s (τ j) ≤ s j) ∧
        (∀ j ∈ T₂''.biUnion id ∩ hugeClassFinset k s ψ,
          τ j ∈ firstItems k s ψ (cert ψ).2 ∧ s j ≤ s (τ j)) ∧
        (∀ j : Fin n, s (τ j) = 1 ↔ s j = 1) := by
    intro ψ
    let H := hugeClassFinset k s ψ
    let U₁ := T₁''.biUnion id ∩ H; let U₂ := T₂''.biUnion id ∩ H
    let S₁ := lastItems k s ψ (cert ψ).1; let S₂ := firstItems k s ψ (cert ψ).2
    have hvalid := isValidCert_iff.mp hcert_valid ψ; dsimp only [cert, k] at hvalid ⊢
    have hv_leH : (cert ψ).1 ≤ H.card := by dsimp only [cert, k, H]; omega
    have hu_leH : (cert ψ).2 ≤ H.card := by dsimp only [cert, k, H]; omega
    have hdjU : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      rw [Finset.mem_inter, Finset.mem_biUnion] at hj1 hj2
      rcases hj1.1 with ⟨B₁, hB1, hjB1⟩; rcases hj2.1 with ⟨B₂, hB2, hjB2⟩
      have hBeq := (sol'.part_eq_of_mem (hT_sub_sol' (Finset.mem_union_left _ hB1)) hjB1).symm.trans
        (sol'.part_eq_of_mem (hT_sub_sol' (Finset.mem_union_right _ hB2)) hjB2)
      exact Finset.disjoint_left.mp hTdisj' (hR1sub hB1) (hBeq ▸ hR2sub (hT2sub hB2))
    refine exists_perm_on_finset H U₁ U₂ S₁ S₂ (fun _ hj ↦ (isValidSizes_iff.mp hs _).2)
      Finset.inter_subset_right Finset.inter_subset_right lastItems_subset firstItems_subset
      hdjU (disjoint_firstItems_lastItems hvalid.1).symm
      (by rw [hc1_eq, card_lastItems_eq hv_leH]; exact (hcert_v ψ).1)
      (by rw [hc2_eq, card_firstItems_eq hu_leH]; exact (hcert_u ψ).1)
      (fun x hx y hy ↦ size_le_of_mem_lastItems hx (Finset.mem_sdiff.mp hy).1
        (Finset.mem_sdiff.mp hy).2)
      (fun x hx y hy ↦ size_le_of_mem_firstItems hx (Finset.mem_sdiff.mp hy).1
        (Finset.mem_sdiff.mp hy).2)
      (fun j hj ↦ by
        rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hj).1 with ⟨B, hB, hjB⟩
        exact lt_of_le_of_ne (isValidSizes_iff.mp hs j).2 fun hsj ↦ by
          have h1 := (Finset.mem_filter.mp (hTunion' ▸ Finset.mem_union_left _ (hR1sub hB))).1
          have h2 := (Finset.mem_filter.mp (hTunion' ▸ Finset.mem_union_right _
            (hunit_T2' j hsj))).1
          have heq := (sol'.part_eq_of_mem h1 hjB).symm.trans
            (sol'.part_eq_of_mem h2 (Finset.mem_singleton_self j))
          exact Finset.disjoint_left.mp hTdisj' (hR1sub hB) (heq ▸ hunit_T2' j hsj))
      (fun ⟨w, hw, hsw⟩ j hj2 ↦ by
        have hwH := (Finset.mem_sdiff.mp hw).1; have hw_notin := (Finset.mem_sdiff.mp hw).2
        have hw_top : ψ = hugeClassIdx k 1 := by
          have hw2 : w ∈ hugeClassFinset k s (hugeClassIdx k 1) := by
            rw [mem_hugeClassFinset_iff]
            exact ⟨isHuge_iff.mpr (by
              rw [hsw, div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ k)),
              by rw [hsw]⟩
          by_contra hne
          exact (Finset.disjoint_left.mp (hugeClassFinset_pairwiseDisjoint k s
            (Set.mem_univ _) (Set.mem_univ _) hne)) hwH hw2
        have hw_up : w ∈ U_pairs := by
          by_contra hnu
          exact hw_notin (Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨{w}, (hUp_iff w hsw).mpr hnu, Finset.mem_singleton_self w⟩,
              hwH⟩))
        obtain ⟨B_d, hBd_diff, x_d, hxd_B, hsxd⟩ := hUp_del ⟨w, hw_up⟩
        obtain ⟨_, hR2_top, _⟩ := hR2unit ⟨B_d, hBd_diff, x_d, hxd_B, hsxd⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hj2).1 with ⟨B, hB, hjB⟩
        obtain ⟨z, rfl, hsz⟩ := hR2_top B (hT2sub hB)
          ⟨j, Finset.mem_inter.mpr ⟨hjB, hw_top ▸ (Finset.mem_inter.mp hj2).2⟩⟩
        rw [Finset.mem_singleton.mp hjB]; exact hsz)
  let τ : Fin (hugeClassCount k) → Equiv.Perm (Fin n) := fun ψ ↦ (hex_tau ψ).choose
  have hτ_spec := fun ψ ↦ (hex_tau ψ).choose_spec
  let σfun : Fin n → Fin n := fun j ↦
    if isHuge δ s j then τ (hugeClassIdx k (s j)) j else j
  let σinv : Fin n → Fin n := fun j ↦
    if isHuge δ s j then (τ (hugeClassIdx k (s j))).symm j else j
  have hσ_memH : ∀ j ψ, j ∈ hugeClassFinset k s ψ →
      σfun j = τ ψ j ∧ σfun j ∈ hugeClassFinset k s ψ := fun j ψ hj ↦ by
    have hjH : isHuge δ s j := hδdef ▸ (mem_hugeClassFinset_iff.mp hj).1
    have hidx : hugeClassIdx k (s j) = ψ := (mem_hugeClassFinset_iff.mp hj).2
    have h1 : σfun j = τ ψ j := by dsimp only [σfun]; rw [ite_eq_left hjH, hidx]
    exact ⟨h1, h1 ▸ (hτ_spec ψ).2.1 j hj⟩
  have hσ_inv1 : ∀ j, σinv (σfun j) = j := fun j ↦ by
    by_cases hj : isHuge δ s j
    · let ψ := hugeClassIdx k (s j)
      obtain ⟨h1, h2⟩ := hσ_memH j ψ (mem_hugeClassFinset_iff.mpr ⟨hδdef ▸ hj, rfl⟩)
      have h2_huge : isHuge δ s (σfun j) := hδdef ▸ (mem_hugeClassFinset_iff.mp h2).1
      have h2_idx : hugeClassIdx k (s (σfun j)) = ψ := (mem_hugeClassFinset_iff.mp h2).2
      dsimp only [σinv]
      rw [ite_eq_left h2_huge, h2_idx, h1, Equiv.symm_apply_apply]
    · dsimp only [σfun, σinv]; rw [ite_eq_right hj, ite_eq_right hj]
  have hσ_inv2 : ∀ j, σfun (σinv j) = j := fun j ↦ by
    by_cases hj : isHuge δ s j
    · let ψ := hugeClassIdx k (s j)
      have hjH : j ∈ hugeClassFinset k s ψ := mem_hugeClassFinset_iff.mpr ⟨hδdef ▸ hj, rfl⟩
      have hsymm_H : (τ ψ).symm j ∈ hugeClassFinset k s ψ := by
        by_contra hn
        have hfix := (hτ_spec ψ).1 ((τ ψ).symm j) hn
        rw [Equiv.apply_symm_apply] at hfix; exact hn (hfix ▸ hjH)
      have h1 : σinv j = (τ ψ).symm j := by dsimp only [σinv]; rw [ite_eq_left hj]
      obtain ⟨h2, _⟩ := hσ_memH ((τ ψ).symm j) ψ hsymm_H
      rw [h1, h2, Equiv.apply_symm_apply]
    · dsimp only [σfun, σinv]; rw [ite_eq_right hj, ite_eq_right hj]
  let σ : Equiv.Perm (Fin n) := ⟨σfun, σinv, hσ_inv1, hσ_inv2⟩
  have hσ_apply : ∀ j, σ j = σfun j := fun _ ↦ rfl
  have hσ_class_iff : ∀ j ψ, σ j ∈ hugeClassFinset k s ψ ↔ j ∈ hugeClassFinset k s ψ :=
    fun j ψ ↦ ⟨fun hσH ↦ by
      by_cases hjh : isHuge δ s j
      · let ψ' := hugeClassIdx k (s j)
        have hj' : j ∈ hugeClassFinset k s ψ' := mem_hugeClassFinset_iff.mpr ⟨hδdef ▸ hjh, rfl⟩
        have heq : ψ' = ψ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hugeClassFinset_pairwiseDisjoint k s
            (Set.mem_univ _) (Set.mem_univ _) hne) (hσ_memH j ψ' hj').2 hσH
        exact heq ▸ hj'
      · have hfix : σ j = j := by
          rw [hσ_apply]; dsimp only [σfun]; rw [ite_eq_right hjh]
        exact absurd (hδdef ▸ (mem_hugeClassFinset_iff.mp (hfix ▸ hσH)).1) hjh,
      fun hj ↦ (hσ_memH j ψ hj).2⟩
  have hσ_unit : ∀ j : Fin n, s (σ j) = 1 ↔ s j = 1 := fun j ↦ by
    rw [hσ_apply]; by_cases hj : isHuge δ s j
    · dsimp only [σfun]; rw [ite_eq_left hj]; exact (hτ_spec _).2.2.2.2 j
    · dsimp only [σfun]; rw [ite_eq_right hj]
  let soln : Finpartition (Finset.univ : Finset (Fin n)) :=
    partitionOfColoring fun j ↦ sol''.part (σ.symm j)
  let T₁ := T₁''.image (Finset.image σ); let T₂ := T₂''.image (Finset.image σ)
  have himg_inj : Function.Injective (Finset.image (σ : Fin n → Fin n)) :=
    Finset.image_injective σ.injective
  have hparts_soln : ∀ B₀ ∈ sol''.parts, B₀.image σ ∈ soln.parts := fun B₀ hB0 ↦ by
    obtain ⟨j₀, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr (sol''.ne_bot hB0)
    rw [mem_parts_partitionOfColoring_iff]
    refine ⟨⟨σ j₀, Finset.mem_image_of_mem σ hj0⟩, B₀, fun j ↦ ?_⟩
    simp only [Finset.mem_image]
    exact ⟨fun ⟨x, hx, heq⟩ ↦
        heq ▸ (by rw [Equiv.symm_apply_apply]; exact sol''.part_eq_of_mem hB0 hx),
      fun hj ↦ ⟨σ.symm j, hj ▸ sol''.mem_part (Finset.mem_univ _), Equiv.apply_symm_apply σ j⟩⟩
  have hsoln_cases : ∀ B ∈ soln.parts, ∃ B₀ ∈ sol''.parts, B = B₀.image σ := fun B hB ↦ by
    rw [mem_parts_partitionOfColoring_iff] at hB
    rcases hB with ⟨⟨j₀, hj0⟩, B₀, hk⟩
    refine ⟨sol''.part (σ.symm j₀), sol''.part_mem.mpr (Finset.mem_univ _), ?_⟩
    ext j; rw [hk j, ← (hk j₀).mp hj0, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨σ.symm j, hj ▸ sol''.mem_part (Finset.mem_univ _), Equiv.apply_symm_apply _ _⟩,
      fun ⟨x, hx, heq⟩ ↦ heq ▸ (by
        rw [Equiv.symm_apply_apply]; exact sol''.part_eq_of_mem
          (sol''.part_mem.mpr (Finset.mem_univ _)) hx)⟩
  have hT1_good : ∀ B₀ ∈ T₁'', IsGoodBinI1 Δ δ s (B₀.image σ) ∧
      ∀ j ∈ B₀.image σ, isHuge δ s j := fun B₀ hB0 ↦ by
    have hT1'_B0 := hT1' B₀ (hR1sub hB0)
    have hsum_le : binSize s (B₀.image σ) ≤ binSize s B₀ := by
      rw [binSize_def, binSize_def, Finset.sum_image (fun x _ y _ h ↦ σ.injective h)]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjH : j ∈ hugeClassFinset k s (hugeClassIdx k (s j)) :=
        mem_hugeClassFinset_iff.mpr ⟨hδdef ▸ hT1'_B0.2.2 j hj, rfl⟩
      rw [hσ_apply, (hσ_memH j _ hjH).1]
      exact ((hτ_spec _).2.2.1 j (Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨B₀, hB0, hj⟩, hjH⟩)).2
    have hsum_ge : 1 + δ ≤ binSize s (B₀.image σ) := by
      have hcard_lt : B₀.card < 2 * k := card_huge_lt_two_mul (by omega) hΔle hT1'_B0.2.1
        fun j hj ↦ hδdef ▸ isHuge_iff.mp (hT1'_B0.2.2 j hj)
      have hdiff_lt : binSize s B₀ - binSize s (B₀.image σ) < δ := by
        rw [binSize_def, binSize_def, Finset.sum_image (fun x _ y _ h ↦ σ.injective h),
          ← Finset.sum_sub_distrib]
        have hlt_each : ∀ j ∈ B₀, s j - s (σ j) < 1 / (k : ℝ) ^ 3 := fun j hj ↦ by
          have hjH : j ∈ hugeClassFinset k s (hugeClassIdx k (s j)) :=
            mem_hugeClassFinset_iff.mpr ⟨hδdef ▸ hT1'_B0.2.2 j hj, rfl⟩
          exact (abs_lt.mp (hugeClassFinset_size_diff_lt (by omega) hs hjH
            ((hσ_class_iff j _).mpr hjH))).2
        have hB0_ne : B₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr
          (sol'.ne_bot (hT_sub_sol' (Finset.mem_union_left _ hB0)))
        have hsum_lt : ∑ j ∈ B₀, (s j - s (σ j)) < (B₀.card : ℝ) * (1 / (k : ℝ) ^ 3) := by
          calc ∑ j ∈ B₀, (s j - s (σ j))
              < ∑ _j ∈ B₀, (1 / (k : ℝ) ^ 3) := Finset.sum_lt_sum_of_nonempty hB0_ne hlt_each
            _ = (B₀.card : ℝ) * (1 / (k : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
        have h2k_bound : (B₀.card : ℝ) * (1 / (k : ℝ) ^ 3) ≤ 2 * δ ^ 2 := by
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          calc (B₀.card : ℝ) * (1 / (k : ℝ) ^ 3) ≤ 2 * (k : ℝ) * (1 / (k : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lt.le) (by positivity)
            _ = 2 * δ ^ 2 := by rw [hδdef]; field_simp
        have h2d2_lt : 2 * δ ^ 2 < δ := by nlinarith
        linarith
      linarith [hT1'_B0.1]
    refine ⟨isGoodBinI1_iff.mpr ⟨hsum_ge, lt_of_le_of_lt hsum_le hT1'_B0.2.1⟩, fun y hy ↦ ?_⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hjH : j ∈ hugeClassFinset k s (hugeClassIdx k (s j)) :=
      mem_hugeClassFinset_iff.mpr ⟨hδdef ▸ hT1'_B0.2.2 j hj, rfl⟩
    exact hδdef ▸ (mem_hugeClassFinset_iff.mp ((hσ_class_iff j _).mpr hjH)).1
  have hT2_good : ∀ B₀ ∈ T₂'', IsGoodBinI2 δ s (B₀.image σ) := fun B₀ hB0 ↦ by
    have hT2'_B0 := hT2' B₀ (hR2sub (hT2sub hB0))
    have hge : binSize s B₀ ≤ binSize s (B₀.image σ) := by
      rw [binSize_def, binSize_def, Finset.sum_image (fun x _ y _ h ↦ σ.injective h)]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      by_cases hjh : isHuge δ s j
      · have hjH : j ∈ hugeClassFinset k s (hugeClassIdx k (s j)) :=
          mem_hugeClassFinset_iff.mpr ⟨hδdef ▸ hjh, rfl⟩
        rw [hσ_apply, (hσ_memH j _ hjH).1]
        exact ((hτ_spec _).2.2.2.1 j (Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨B₀, hB0, hj⟩, hjH⟩)).2
      · rw [hσ_apply]; dsimp only [σfun]; rw [ite_eq_right hjh]
    have hlt : binSize s (B₀.image σ) < 1 + 3 * δ := by
      let Bh := B₀.filter fun j ↦ isHuge δ s j
      have hinc : binSize s (B₀.image σ) - binSize s B₀ = ∑ j ∈ Bh, (s (σ j) - s j) := by
        rw [binSize_def, binSize_def, Finset.sum_image (fun x _ y _ h ↦ σ.injective h),
          ← Finset.sum_sub_distrib]
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hjB hn ↦ ?_
        have hjnh : ¬ isHuge δ s j := fun hh ↦ hn (Finset.mem_filter.mpr ⟨hjB, hh⟩)
        have hfix : σ j = j := by
          rw [hσ_apply]; dsimp only [σfun]; rw [ite_eq_right hjnh]
        rw [hfix, sub_self]
      have hBh_card : Bh.card < 2 * k := by
        have hsz : binSize s Bh < 1 + 1 := by
          have := binSize_mono (fun j ↦ (isValidSizes_iff.mp hs j).1.le)
            (Finset.filter_subset (fun j ↦ isHuge δ s j) B₀)
          linarith [hT2'_B0.2]
        exact card_huge_lt_two_mul (by omega) le_rfl hsz fun j hj ↦
          hδdef ▸ isHuge_iff.mp (Finset.mem_filter.mp hj).2
      have hsum_lt_d : ∑ j ∈ Bh, (s (σ j) - s j) < δ := by
        by_cases hne : Bh.Nonempty
        · have hlt_each : ∀ j ∈ Bh, s (σ j) - s j < 1 / (k : ℝ) ^ 3 := fun j hj ↦ by
            have hjH : j ∈ hugeClassFinset k s (hugeClassIdx k (s j)) :=
              mem_hugeClassFinset_iff.mpr ⟨hδdef ▸ (Finset.mem_filter.mp hj).2, rfl⟩
            exact (abs_lt.mp (hugeClassFinset_size_diff_lt (by omega) hs
              ((hσ_class_iff j _).mpr hjH) hjH)).2
          have hsum_lt : ∑ j ∈ Bh, (s (σ j) - s j) < (Bh.card : ℝ) * (1 / (k : ℝ) ^ 3) := by
            calc ∑ j ∈ Bh, (s (σ j) - s j)
                < ∑ _j ∈ Bh, (1 / (k : ℝ) ^ 3) := Finset.sum_lt_sum_of_nonempty hne hlt_each
              _ = (Bh.card : ℝ) * (1 / (k : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
          have h2k_bound : (Bh.card : ℝ) * (1 / (k : ℝ) ^ 3) ≤ 2 * δ ^ 2 := by
            have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            calc (Bh.card : ℝ) * (1 / (k : ℝ) ^ 3) ≤ 2 * (k : ℝ) * (1 / (k : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hBh_card.le) (by positivity)
              _ = 2 * δ ^ 2 := by rw [hδdef]; field_simp
          nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact hδpos
      linarith [hT2'_B0.2]
    exact isGoodBinI2_iff.mpr ⟨le_trans hT2'_B0.1 hge, hlt⟩
  have hTdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun B h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨B₁, hB1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨B₂, hB2, heq⟩
    exact Finset.disjoint_left.mp hTdisj' (hR1sub hB1) (himg_inj heq.symm ▸ hR2sub (hT2sub hB2))
  have hTunion : T₁ ∪ T₂ = soln.parts.filter (IsNearExactBin Δ s) := by
    ext B; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (h | h) <;> rcases Finset.mem_image.mp h with ⟨B₀, hB0, rfl⟩
      · exact ⟨hparts_soln B₀ (hT_parts'' B₀ (Finset.mem_union_left _ hB0)),
          (hT1_good B₀ hB0).1.isNearExactBin hδpos.le⟩
      · exact ⟨hparts_soln B₀ (hT_parts'' B₀ (Finset.mem_union_right _ hB0)),
          (hT2_good B₀ hB0).isNearExactBin (by linarith)⟩
    · rintro ⟨hB, hne⟩; obtain ⟨B₀, hB0, rfl⟩ := hsoln_cases B hB
      rcases hsol''_cases B₀ hB0 with h | ⟨x, y, hxy, hx, hy, rfl⟩ | ⟨j, hsj, rfl⟩
      · exact (Finset.mem_union.mp h).elim
          (fun h1 ↦ Or.inl (Finset.mem_image_of_mem _ h1))
          (fun h2 ↦ Or.inr (Finset.mem_image_of_mem _ h2))
      · exfalso
        have hne_σ : σ x ≠ σ y := fun h ↦ hxy (σ.injective h)
        have hsx : s (σ x) = 1 := (hσ_unit x).mpr (mem_unitSizeSubset_iff.mp (hUp_sub hx))
        have hsy : s (σ y) = 1 := (hσ_unit y).mpr (mem_unitSizeSubset_iff.mp (hUp_sub hy))
        have hsz : binSize s (Finset.image σ {x, y}) = 2 := by
          rw [Finset.image_insert, Finset.image_singleton, binSize_insert _
            (by simp [hne_σ]), binSize_singleton, hsx, hsy]; norm_num
        linarith [(isNearExactBin_iff.mp hne).2]
      · exfalso
        have hsj_lt : s (σ j) < 1 := lt_of_le_of_ne (isValidSizes_iff.mp hs (σ j)).2
          fun h ↦ absurd ((hσ_unit j).mp h) (ne_of_lt hsj)
        rw [Finset.image_singleton, isNearExactBin_iff, binSize_singleton] at hne
        linarith [hne.1]
  have himg_inter : ∀ B₀ ψ, (B₀.image σ ∩ hugeClassFinset k s ψ).card =
      (B₀ ∩ hugeClassFinset k s ψ).card := fun B₀ ψ ↦ by
    refine Finset.card_bij (fun y _ ↦ σ.symm y) ?_ (fun a _ b _ h ↦ σ.symm.injective h) ?_
    · intro y hy; rw [Finset.mem_inter, Finset.mem_image] at hy
      rcases hy.1 with ⟨j, hj, rfl⟩; rw [Equiv.symm_apply_apply]
      exact Finset.mem_inter.mpr ⟨hj, (hσ_class_iff j ψ).mp hy.2⟩
    · intro j hj; rw [Finset.mem_inter] at hj
      exact ⟨σ j, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hj.1,
        (hσ_class_iff j ψ).mpr hj.2⟩, Equiv.symm_apply_apply σ j⟩
  have hnice : IsNiceSolution Δ ε s cert soln := by
    rw [isNiceSolution_iff]
    refine ⟨T₁, T₂, hTdisj, hTunion, ?_, ?_, ?_, ?_, ?_, hcert_valid, ?_, ?_⟩
    · intro B hB; rcases Finset.mem_image.mp hB with ⟨B₀, hB0, rfl⟩; exact (hT1_good B₀ hB0).1
    · intro B hB; rcases Finset.mem_image.mp hB with ⟨B₀, hB0, rfl⟩; exact hT2_good B₀ hB0
    · intro B hB; rcases Finset.mem_image.mp hB with ⟨B₀, hB0, rfl⟩; exact (hT1_good B₀ hB0).2
    · intro ψ B hB y hy hyH
      rcases Finset.mem_image.mp hB with ⟨B₀, hB0, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      have hjH := (hσ_class_iff j ψ).mp hyH
      rw [hσ_apply, (hσ_memH j ψ hjH).1]
      exact ((hτ_spec ψ).2.2.1 j (Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨B₀, hB0, hj⟩, hjH⟩)).1
    · intro ψ B hB y hy hyH
      rcases Finset.mem_image.mp hB with ⟨B₀, hB0, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      have hjH := (hσ_class_iff j ψ).mp hyH
      rw [hσ_apply, (hσ_memH j ψ hjH).1]
      exact ((hτ_spec ψ).2.2.2.1 j (Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨B₀, hB0, hj⟩, hjH⟩)).1
    · intro ψ
      have hcard_eq : ∑ B ∈ T₁, (B ∩ hugeClassFinset k s ψ).card = c₁ ψ := by
        rw [Finset.sum_image (fun A _ B _ h ↦ himg_inj h)]
        exact Finset.sum_congr rfl fun B₀ _ ↦ himg_inter B₀ ψ
      rw [hcard_eq]
      exact smallest_certPowerGrid_ge_div_two_le hedpos hedle (hcert_v ψ).1 (hcert_v ψ).2.1
        (hcert_v ψ).2.2
    · intro ψ
      have hcard_eq : ∑ B ∈ T₂, (B ∩ hugeClassFinset k s ψ).card = c₂ ψ := by
        rw [Finset.sum_image (fun A _ B _ h ↦ himg_inj h)]
        exact Finset.sum_congr rfl fun B₀ _ ↦ himg_inter B₀ ψ
      rw [hcard_eq]
      exact smallest_certPowerGrid_ge_div_two_le hedpos hedle (hcert_u ψ).1 (hcert_u ψ).2.1
        (hcert_u ψ).2.2
  have hreward : (1 - 2 * ε) * (nebcReward Δ s sol : ℝ) ≤ (nebcReward Δ s soln : ℝ) := by
    rw [nebcReward_def Δ s soln, partitionReward_def]
    have hfilt : @Finset.filter (Finset (Fin n)) (IsNearExactBin Δ s)
        (Classical.decPred _) soln.parts = soln.parts.filter (IsNearExactBin Δ s) := by
      ext; simp
    rw [hfilt, ← hTunion, Finset.card_union_of_disjoint hTdisj,
      Finset.card_image_of_injective _ himg_inj, Finset.card_image_of_injective _ himg_inj]
    have hc1 : (T₁'.card : ℝ) = ((T₁' \ R₁).card : ℝ) + (T₁''.card : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card hR1sub).symm
    have hc2 : (T₂'.card : ℝ) = ((T₂' \ T₂'').card : ℝ) + (T₂''.card : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card (hT2sub.trans hR2sub)).symm
    have hT1_ge : (1 - (3 / 8 : ℝ) * ε) * (T₁'.card : ℝ) ≤ (T₁''.card : ℝ) := by linarith [hR1card]
    have hT2_ge : (1 - (1 / 2 : ℝ) * ε) * (T₂'.card : ℝ) ≤ (T₂''.card : ℝ) := by
      linarith [hT2''card]
    have hT12_ge : (1 - 2 * ε) * ((T₁'.card : ℝ) + (T₂'.card : ℝ)) ≤
        (T₁''.card : ℝ) + (T₂''.card : ℝ) := by
      have h1 : 0 ≤ (T₁'.card : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (T₂'.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsol_le : (nebcReward Δ s sol : ℝ) ≤ (T₁'.card : ℝ) + (T₂'.card : ℝ) := by
      exact_mod_cast hrew'
    have h1m_nonneg : 0 ≤ 1 - 2 * ε := by linarith
    rw [Nat.cast_add]
    nlinarith
  exact ⟨cert, soln, hnice, hreward⟩

end Lemma1Proof

end Papers.arxiv_2202_10904
