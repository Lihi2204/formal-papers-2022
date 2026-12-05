module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Amigó, Angel Giménez, "A simplified
   algorithm for the topological entropy of multimodal maps", arXiv:2204.05722 (v1),
   https://arxiv.org/abs/2204.05722, DOI: https://doi.org/10.3390/e16020627. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05722.LapCountingBase

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Order.IntermediateValue

/-!
# General Lap-Counting Identity `(sinu2)` and Theorem 2

Re-exports `Papers.arxiv_2204_05722.LapCountingBase` (the lap-number recursion `(ln-main)` and
intrinsic binary boundary defects `leftBoundaryDefect`, `rightBoundaryDefect`) and formalizes the
remaining Section 3 results of Amigó and Giménez, *"A simplified algorithm for the topological
entropy of multimodal maps"*, `arXiv:2204.05722v1`:

- Exact general lap-counting identity `(sinu2)` (`transversalCount_eq_sinu2`) and its general
  unanchored bounds (`transversalCount_add_badContribution_le_lapNumber`,
  `lapNumber_le_transversalCount_add_badContribution_add_two`,
  `sumTransversal_add_sumBadContribution_bounds`).
- Theorem 2 `(sinu)` (`theorem2_sinu`, `theorem2_sinu_sub`, `theorem2_sinu_int`), `(account)`
  (`sumTransversal_add_sumBadContribution_eq_of_isBoundaryAnchored`), and `(account3)`
  (`lapNumber_mul_eq_of_isBoundaryAnchored`, `lapNumber_eq_div_of_isBoundaryAnchored`).

## Source correspondence

- `SIMPLIFIEDALGOarXiv2022.tex:455-458` (`ln-main`): re-exported from `LapCountingBase`.
- `SIMPLIFIEDALGOarXiv2022.tex:526-535` (`sinu2`): `transversalCount_eq_sinu2`,
  `transversalCount_add_badContribution_le_lapNumber`,
  `lapNumber_le_transversalCount_add_badContribution_add_two`,
  `sumTransversal_add_sumBadContribution_bounds`.
- `SIMPLIFIEDALGOarXiv2022.tex:516-535` (Theorem 2, `sinu`), `545` (`account`), `552`
  (`account3`): `theorem2_sinu`, `sumTransversal_add_sumBadContribution_eq_of_isBoundaryAnchored`,
  `lapNumber_mul_eq_of_isBoundaryAnchored`, `lapNumber_eq_div_of_isBoundaryAnchored`.

## Formalization Notes

None for these results.
-/

public section

namespace Papers.arxiv_2204_05722

open Set Filter Topology

/-! ### General Lap-Counting Identity `(sinu2)` and Bounds -/

section Sinu2AndBounds

private lemma ncard_fiber_Ioo_eq_of_strictMonoOn {g : ℝ → ℝ} {u v y : ℝ} (huv : u < v)
    (hcont : ContinuousOn g (Icc u v)) (hmono : StrictMonoOn g (Icc u v)) :
    {x ∈ Ioo u v | g x = y}.ncard = if g u < y ∧ y < g v then 1 else 0 := by
  classical
  have hsub : {x ∈ Ioo u v | g x = y}.Subsingleton := fun x₁ hx₁ x₂ hx₂ ↦
    hmono.injOn (Ioo_subset_Icc_self hx₁.1) (Ioo_subset_Icc_self hx₂.1)
      (hx₁.2.trans hx₂.2.symm)
  by_cases hhit : g u < y ∧ y < g v
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hhit h]
    obtain ⟨x, hx_icc, hgx⟩ := intermediate_value_Icc huv.le hcont ⟨hhit.1.le, hhit.2.le⟩
    have hxu : x ≠ u := fun h ↦ hhit.1.ne ((congrArg g h).symm.trans hgx)
    have hxv : x ≠ v := fun h ↦ hhit.2.ne (hgx.symm.trans (congrArg g h))
    rw [hsub.eq_singleton_of_mem ⟨⟨lt_of_le_of_ne hx_icc.1 hxu.symm,
      lt_of_le_of_ne hx_icc.2 hxv⟩, hgx⟩, Set.ncard_singleton]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hhit]
    have hemp : {x ∈ Ioo u v | g x = y} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hx hgx
      exact hhit ⟨hgx ▸ hmono ⟨le_rfl, huv.le⟩ (Ioo_subset_Icc_self hx) hx.1,
        hgx ▸ hmono (Ioo_subset_Icc_self hx) ⟨huv.le, le_rfl⟩ hx.2⟩
    rw [hemp, Set.ncard_empty]

private lemma ncard_fiber_Ioo_eq {g : ℝ → ℝ} {u v y : ℝ} (huv : u < v)
    (hcont : ContinuousOn g (Icc u v))
    (hdir : StrictMonoOn g (Icc u v) ∨ StrictAntiOn g (Icc u v)) :
    {x ∈ Ioo u v | g x = y}.ncard =
      if (g u < y ∧ y < g v) ∨ (g v < y ∧ y < g u) then 1 else 0 := by
  classical
  have hu_mem : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
  have hv_mem : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
  rcases hdir with hmono | hanti
  · have hlt : g u < g v := hmono hu_mem hv_mem huv
    rw [ncard_fiber_Ioo_eq_of_strictMonoOn huv hcont hmono]
    split_ifs with h1 h2 h2 <;> first | rfl | exfalso; exact h2 (Or.inl h1) |
      exfalso; rcases h2 with h | ⟨_, _⟩ <;> [exact h1 h; linarith]
  · have hlt : g v < g u := hanti hu_mem hv_mem huv
    have hm : StrictMonoOn (-g) (Icc u v) := fun _ hx _ hy hxy ↦ neg_lt_neg (hanti hx hy hxy)
    have hset : {x ∈ Ioo u v | g x = y} = {x ∈ Ioo u v | (-g) x = -y} := by
      ext x; simp only [mem_ofPred_eq, Pi.neg_apply, neg_inj]
    rw [hset, ncard_fiber_Ioo_eq_of_strictMonoOn huv hcont.neg hm]
    simp only [Pi.neg_apply, neg_lt_neg_iff]
    split_ifs with h1 h2 h2 <;> first | rfl | exfalso; exact h2 (Or.inr ⟨h1.2, h1.1⟩) |
      exfalso; rcases h2 with ⟨_, _⟩ | ⟨h2a, h2b⟩ <;> [linarith; exact h1 ⟨h2b, h2a⟩]

private lemma cell_hit_add_fail {u v y : ℝ} (hne : u ≠ v) :
    (if (u < y ∧ y < v) ∨ (v < y ∧ y < u) then 1 else 0) +
      (if u < v then if y ≤ u then 1 else 0 else if u ≤ y then 1 else 0) +
      (if u < v then if v ≤ y then 1 else 0 else if y ≤ v then 1 else 0) = 1 := by
  rcases lt_or_gt_of_ne hne with h | h <;> split_ifs with h1 <;>
    first
    | omega
    | (exfalso; rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)
    | (exfalso; exact h1 (Or.inl ⟨by linarith, by linarith⟩))
    | (exfalso; exact h1 (Or.inr ⟨by linarith, by linarith⟩))

private lemma cellFail_pair_peak {u m v y : ℝ} (hum : u < m) (hvm : v < m) :
    (if u < m then if m ≤ y then 1 else 0 else if y ≤ m then 1 else 0) +
      (if m < v then if y ≤ m then 1 else 0 else if m ≤ y then 1 else 0) =
      if m ≤ y then 2 else 0 := by
  split_ifs <;> first | omega | (exfalso; linarith)

private lemma cellFail_pair_trough {u m v y : ℝ} (hmu : m < u) (hmv : m < v) :
    (if u < m then if m ≤ y then 1 else 0 else if y ≤ m then 1 else 0) +
      (if m < v then if y ≤ m then 1 else 0 else if m ≤ y then 1 else 0) =
      if y ≤ m then 2 else 0 := by
  split_ifs <;> first | omega | (exfalso; linarith)

private lemma sum_add_boundary_shift {L : ℕ} (hL : 1 ≤ L) (a b : Fin L → ℕ) :
    ∑ r : Fin L, (a r + b r) =
      a ⟨0, hL⟩ + b ⟨L - 1, by omega⟩ +
        ∑ j : Fin (L - 1), (b ⟨j.1, by omega⟩ + a ⟨j.1 + 1, by omega⟩) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, L = M + 1 := ⟨L - 1, by omega⟩
  subst hM
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  change a ⟨0, hL⟩ + ∑ j : Fin M, a ⟨j.1 + 1, by omega⟩ +
      (∑ j : Fin M, b ⟨j.1, by omega⟩ + b ⟨M, by omega⟩) =
    a ⟨0, hL⟩ + b ⟨M, by omega⟩ +
      ∑ j : Fin M, (b ⟨j.1, by omega⟩ + a ⟨j.1 + 1, by omega⟩)
  rw [Finset.sum_add_distrib]
  omega

private lemma isLocalMaxOn_of_strictMonoOn_strictAntiOn {g : ℝ → ℝ} {a b u x v : ℝ}
    (hux : u < x) (hxv : x < v)
    (hmono : StrictMonoOn g (Icc u x)) (hanti : StrictAntiOn g (Icc x v)) :
    IsLocalMaxOn g (Icc a b) x := by
  rw [IsLocalMaxOn, IsMaxFilter]
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hux hxv)] with y hy
  rcases le_or_gt y x with hyx | hxy
  · exact hmono.monotoneOn ⟨hy.1.le, hyx⟩ ⟨hux.le, le_rfl⟩ hyx
  · exact hanti.antitoneOn ⟨le_rfl, hxv.le⟩ ⟨hxy.le, hy.2.le⟩ hxy.le

private lemma isLocalMinOn_of_strictAntiOn_strictMonoOn {g : ℝ → ℝ} {a b u x v : ℝ}
    (hux : u < x) (hxv : x < v)
    (hanti : StrictAntiOn g (Icc u x)) (hmono : StrictMonoOn g (Icc x v)) :
    IsLocalMinOn g (Icc a b) x := by
  rw [IsLocalMinOn, IsMinFilter]
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hux hxv)] with y hy
  rcases le_or_gt y x with hyx | hxy
  · exact hanti.antitoneOn ⟨hy.1.le, hyx⟩ ⟨hux.le, le_rfl⟩ hyx
  · exact hmono.monotoneOn ⟨le_rfl, hxv.le⟩ ⟨hxy.le, hy.2.le⟩ hxy.le

private lemma interior_nodes_bij {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {ν L : ℕ} {p : Fin (L + 1) → ℝ}
    (hp_sub : Order.IsStrictIntervalSubdivision p a b)
    (hp_crit : {p r | (r : Fin (L + 1)) (_ : 0 < r.1 ∧ r.1 < L)} = critPts f a b c ν) :
    Function.Injective (fun j : Fin (L - 1) ↦ p ⟨j.1 + 1, by omega⟩) ∧
      Set.range (fun j : Fin (L - 1) ↦ p ⟨j.1 + 1, by omega⟩) = critPts f a b c ν := by
  refine ⟨fun j₁ j₂ h ↦ ?_, ?_⟩
  · have := congrArg Fin.val (hp_sub.strictMono.injective h)
    exact Fin.ext (by simp at this; omega)
  · rw [← hp_crit]
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.1 + 1, by omega⟩, ⟨by simp, by simp; omega⟩, rfl⟩
    · rintro ⟨s, ⟨hs0, hsL⟩, rfl⟩
      exact ⟨⟨s.1 - 1, by omega⟩, congrArg p (Fin.ext (by simp; omega))⟩

private lemma ncard_biUnion_badIndexSet {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) (i : Fin l) (ν : ℕ) :
    2 * (⋃ q ∈ badIndexSet f a b c i ν, transversalPts f a b c q.1 (ν - q.2)).ncard =
      badContribution f a b c i ν := by
  have hdisj : (badIndexSet f a b c i ν : Set (Fin l × ℕ)).PairwiseDisjoint
      fun q : Fin l × ℕ ↦ transversalPts f a b c q.1 (ν - q.2) := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.mem_coe, mem_badIndexSet_iff] at hq₁ hq₂
    refine transversalPts_disjoint hf fun heq ↦ hne ?_
    exact Prod.ext (congrArg Prod.snd heq) (by have := congrArg Prod.fst heq; omega)
  change 2 * (⋃ q ∈ (badIndexSet f a b c i ν : Set (Fin l × ℕ)),
      transversalPts f a b c q.1 (ν - q.2)).ncard = _
  rw [badContribution_def, Set.Finite.ncard_biUnion (badIndexSet f a b c i ν).finite_toSet
    (fun q _ ↦ hf.finite_transversalPts q.1 (ν - q.2)) hdisj,
    finsum_mem_coe_finset (fun q : Fin l × ℕ ↦ (transversalPts f a b c q.1 (ν - q.2)).ncard)]
  exact congrArg (2 * ·) (Finset.sum_congr rfl fun q _ ↦
    (transversalCount_def f a b c q.1 (ν - q.2)).symm)

private lemma transversalCount_eq_sum_lapHit {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) (i : Fin l) {ν L : ℕ}
    {p : Fin (L + 1) → ℝ} (hp_sub : Order.IsStrictIntervalSubdivision p a b)
    (hp_crit : {p r | (r : Fin (L + 1)) (_ : 0 < r.1 ∧ r.1 < L)} = critPts f a b c ν)
    (hcell_dir : ∀ r : Fin L, StrictMonoOn (f^[ν]) (Icc (p r.castSucc) (p r.succ)) ∨
      StrictAntiOn (f^[ν]) (Icc (p r.castSucc) (p r.succ))) :
    transversalCount f a b c i ν = ∑ r : Fin L,
      if (f^[ν] (p r.castSucc) < c i ∧ c i < f^[ν] (p r.succ)) ∨
          (f^[ν] (p r.succ) < c i ∧ c i < f^[ν] (p r.castSucc)) then 1 else 0 := by
  let g := f^[ν]
  have hU : transversalPts f a b c i ν =
      ⋃ r : Fin L, {x ∈ Ioo (p r.castSucc) (p r.succ) | g x = c i} := by
    ext x
    simp only [mem_transversalPts_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨hx_ioo, hgx, hno⟩
      obtain ⟨r, hr_ico, -⟩ :=
        hp_sub.isIntervalSubdivision.existsUnique_mem_Ico ⟨hx_ioo.1.le, hx_ioo.2⟩
      have hne : x ≠ p r.castSucc := by
        intro hxp
        rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
        · have hr0' : r.castSucc = 0 := Fin.ext hr0
          rw [hr0', hp_sub.isIntervalSubdivision.apply_zero] at hxp
          exact hx_ioo.1.ne' hxp
        · have hcrit : p r.castSucc ∈ critPts f a b c ν := by
            rw [← hp_crit]
            exact ⟨r.castSucc, ⟨by simp [hrpos], by simp⟩, rfl⟩
          obtain ⟨_, μ, hμ, k, hfk⟩ := mem_critPts_iff.mp hcrit
          exact hno μ hμ k (hxp ▸ hfk)
      exact ⟨r, ⟨lt_of_le_of_ne hr_ico.1 hne.symm, hr_ico.2⟩, hgx⟩
    · rintro ⟨r, hx_ioo, hgx⟩
      have hx_ab : x ∈ Ioo a b :=
        ⟨(hp_sub.isIntervalSubdivision.mem_Icc r.castSucc).1.trans_lt hx_ioo.1,
          hx_ioo.2.trans_le (hp_sub.isIntervalSubdivision.mem_Icc r.succ).2⟩
      refine ⟨hx_ab, hgx, fun μ hμ k hfk ↦ ?_⟩
      have hcrit : x ∈ critPts f a b c ν := mem_critPts_iff.mpr ⟨hx_ab, μ, hμ, k, hfk⟩
      rw [← hp_crit] at hcrit
      obtain ⟨s, _, rfl⟩ := hcrit
      have h1 : r.1 < s.1 := hp_sub.strictMono.lt_iff_lt.mp hx_ioo.1
      have h2 : s.1 < r.1 + 1 := hp_sub.strictMono.lt_iff_lt.mp hx_ioo.2
      omega
  have hdisj : Pairwise fun r₁ r₂ : Fin L ↦
      Disjoint {x ∈ Ioo (p r₁.castSucc) (p r₁.succ) | g x = c i}
        {x ∈ Ioo (p r₂.castSucc) (p r₂.succ) | g x = c i} :=
    fun _ _ hne ↦ (Order.pairwiseDisjoint_Ioo_castSucc_succ
      hp_sub.isIntervalSubdivision.monotone trivial trivial hne).mono
      (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)
  have hfin : ∀ r : Fin L, ({x ∈ Ioo (p r.castSucc) (p r.succ) | g x = c i}).Finite := fun r ↦
    Set.Subsingleton.finite fun x₁ hx₁ x₂ hx₂ ↦ (hcell_dir r).elim
      (fun hm ↦ hm.injOn (Ioo_subset_Icc_self hx₁.1) (Ioo_subset_Icc_self hx₂.1)
        (hx₁.2.trans hx₂.2.symm))
      (fun ha ↦ ha.injOn (Ioo_subset_Icc_self hx₁.1) (Ioo_subset_Icc_self hx₂.1)
        (hx₁.2.trans hx₂.2.symm))
  rw [transversalCount_def, hU, Set.ncard_iUnion_of_finite hfin hdisj, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun r _ ↦ ncard_fiber_Ioo_eq (hp_sub.apply_castSucc_lt_succ r)
    ((hf.continuousOn_iterate ν).mono fun _ hx ↦
      ⟨(hp_sub.isIntervalSubdivision.mem_Icc r.castSucc).1.trans hx.1,
        hx.2.trans (hp_sub.isIntervalSubdivision.mem_Icc r.succ).2⟩) (hcell_dir r)

/-- General lap-counting formula `(sinu2)` valid for all $l$-modal maps (without boundary
anchoring): $s_\nu^i + S_\nu^i + \alpha_\nu^i + \beta_\nu^i = 1 + \sum_{\mu=0}^{\nu-1} s_\mu$. -/
theorem transversalCount_eq_sinu2 {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) (i : Fin l) (ν : ℕ) :
    transversalCount f a b c i ν + badContribution f a b c i ν +
        leftBoundaryDefect f a b c i ν + rightBoundaryDefect f a b c i ν =
      1 + ∑ μ ∈ Finset.range ν, sumTransversal f a b c μ := by
  classical
  obtain ⟨L, p, hL, hp_sub, hp_crit, hp_alt⟩ := hf.exists_strict_lapSubdivision_iterate ν
  let g : ℝ → ℝ := f^[ν]
  obtain ⟨hnode_inj, hnode_range⟩ := interior_nodes_bij hp_sub hp_crit
  let node : Fin (L - 1) → ℝ := fun j ↦ p ⟨j.1 + 1, by omega⟩
  have hL_eq : L = 1 + ∑ μ ∈ Finset.range ν, sumTransversal f a b c μ := by
    have hcard : (critPts f a b c ν).ncard = L - 1 := by
      rw [← hnode_range, Set.ncard_range_of_injective hnode_inj, Nat.card_fin]
    rw [ncard_critPts_eq hf ν] at hcard
    omega
  have hcell_dir : ∀ r : Fin L,
      StrictMonoOn g (Icc (p r.castSucc) (p r.succ)) ∨
        StrictAntiOn g (Icc (p r.castSucc) (p r.succ)) := fun r ↦ by
    rcases hp_alt with h | h <;> have hr := h r <;> split_ifs at hr <;>
      [exact Or.inl hr; exact Or.inr hr; exact Or.inr hr; exact Or.inl hr]
  let lapHit : Fin L → ℕ := fun r ↦
    if (g (p r.castSucc) < c i ∧ c i < g (p r.succ)) ∨
        (g (p r.succ) < c i ∧ c i < g (p r.castSucc)) then 1 else 0
  let leftFail : Fin L → ℕ := fun r ↦
    if g (p r.castSucc) < g (p r.succ) then if c i ≤ g (p r.castSucc) then 1 else 0
    else if g (p r.castSucc) ≤ c i then 1 else 0
  let rightFail : Fin L → ℕ := fun r ↦
    if g (p r.castSucc) < g (p r.succ) then if g (p r.succ) ≤ c i then 1 else 0
    else if c i ≤ g (p r.succ) then 1 else 0
  have hsum_L : ∑ r : Fin L, lapHit r + ∑ r : Fin L, (leftFail r + rightFail r) = L := by
    have hcell_sum : ∀ r : Fin L, lapHit r + (leftFail r + rightFail r) = 1 := fun r ↦ by
      have hlt := hp_sub.apply_castSucc_lt_succ r
      have hne : g (p r.castSucc) ≠ g (p r.succ) := (hcell_dir r).elim
        (fun hm ↦ (hm ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).ne)
        (fun ha ↦ (ha ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).ne')
      rw [← add_assoc]
      exact cell_hit_add_fail hne
    rw [← Finset.sum_add_distrib]
    calc ∑ r : Fin L, (lapHit r + (leftFail r + rightFail r)) = ∑ _r : Fin L, 1 :=
          Finset.sum_congr rfl fun r _ ↦ hcell_sum r
      _ = L := by simp
  have htrans_eq : transversalCount f a b c i ν = ∑ r : Fin L, lapHit r :=
    transversalCount_eq_sum_lapHit hf i hp_sub hp_crit hcell_dir
  let r0 : Fin L := ⟨0, hL⟩
  let rL : Fin L := ⟨L - 1, by omega⟩
  have hleft_eq : leftFail r0 = leftBoundaryDefect f a b c i ν := by
    have h0_eq : p r0.castSucc = a := hp_sub.isIntervalSubdivision.apply_zero
    have hv_mem : p r0.succ ∈ Ioc a b :=
      ⟨h0_eq ▸ hp_sub.apply_castSucc_lt_succ r0, (hp_sub.isIntervalSubdivision.mem_Icc _).2⟩
    have hlt := hp_sub.apply_castSucc_lt_succ r0
    dsimp only [leftFail]
    rcases hcell_dir r0 with hmono | hanti
    · have hup := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
      rw [ite_eq_left_iff.mpr fun h ↦ (h hup).elim, h0_eq]
      rw [h0_eq] at hmono
      exact (leftBoundaryDefect_eq_of_strictMonoOn i ν hv_mem hmono).symm
    · have hdn := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
      rw [ite_eq_right_iff.mpr fun h ↦ (hdn.not_gt h).elim, h0_eq]
      rw [h0_eq] at hanti
      exact (leftBoundaryDefect_eq_of_strictAntiOn i ν hv_mem hanti).symm
  have hright_eq : rightFail rL = rightBoundaryDefect f a b c i ν := by
    have hL_succ : rL.succ = Fin.last L := Fin.ext (by simp [rL]; omega)
    have hlast_eq : p rL.succ = b := by rw [hL_succ, hp_sub.isIntervalSubdivision.apply_last]
    have hu_mem : p rL.castSucc ∈ Ico a b :=
      ⟨(hp_sub.isIntervalSubdivision.mem_Icc _).1, hlast_eq ▸ hp_sub.apply_castSucc_lt_succ rL⟩
    have hlt := hp_sub.apply_castSucc_lt_succ rL
    dsimp only [rightFail]
    rcases hcell_dir rL with hmono | hanti
    · have hup := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
      rw [ite_eq_left_iff.mpr fun h ↦ (h hup).elim, hlast_eq]
      rw [hlast_eq] at hmono
      exact (rightBoundaryDefect_eq_of_strictMonoOn i ν hu_mem hmono).symm
    · have hdn := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
      rw [ite_eq_right_iff.mpr fun h ↦ (hdn.not_gt h).elim, hlast_eq]
      rw [hlast_eq] at hanti
      exact (rightBoundaryDefect_eq_of_strictAntiOn i ν hu_mem hanti).symm
  let badCritPts : Set ℝ :=
    ⋃ q ∈ badIndexSet f a b c i ν, transversalPts f a b c q.1 (ν - q.2)
  have hbad_ncard : 2 * badCritPts.ncard = badContribution f a b c i ν :=
    ncard_biUnion_badIndexSet hf i ν
  have hbad_sub : badCritPts ⊆ critPts f a b c ν := by
    intro x hx
    simp only [badCritPts, mem_iUnion, mem_badIndexSet_iff, exists_prop] at hx
    obtain ⟨⟨k, κ⟩, ⟨hκ1, hκν, _⟩, hx_trans⟩ := hx
    rw [critPts_eq_biUnion_transversalPts]
    exact mem_iUnion.mpr ⟨ν - κ, mem_iUnion.mpr ⟨by omega, mem_iUnion.mpr ⟨k, hx_trans⟩⟩⟩
  have hinterior_term : ∀ j : Fin (L - 1),
      rightFail ⟨j.1, by omega⟩ + leftFail ⟨j.1 + 1, by omega⟩ =
        if node j ∈ badCritPts then 2 else 0 := by
    intro j
    let r1 : Fin L := ⟨j.1, by omega⟩
    let r2 : Fin L := ⟨j.1 + 1, by omega⟩
    have hr_succ : p r1.succ = node j := rfl
    have hr_cast : p r2.castSucc = node j := rfl
    have hx_crit : node j ∈ critPts f a b c ν := hnode_range ▸ mem_range_self j
    rw [critPts_eq_biUnion_transversalPts] at hx_crit
    obtain ⟨μ, hμ_lt, k, hx_trans⟩ := by
      simpa only [mem_iUnion, exists_prop] using hx_crit
    have hμ : μ < ν := hμ_lt
    have hgx_eq : f^[ν - μ] (c k) = g (node j) := by
      have hfc : f^[μ] (node j) = c k := (mem_transversalPts_iff.mp hx_trans).2.1
      rw [← hfc, ← Function.iterate_add_apply, Nat.sub_add_cancel hμ.le]
    have hmem_iff : node j ∈ badCritPts ↔ minMaxSeq f a b c k (ν - μ) ∈ badSyms i := by
      simp only [badCritPts, mem_iUnion, mem_badIndexSet_iff, exists_prop]
      constructor
      · rintro ⟨⟨k', κ⟩, ⟨hκ1, hκν, hbad⟩, hx'⟩
        dsimp only at hbad hx'
        have heq : (μ, k) = (ν - κ, k') := by
          by_contra hne
          exact Set.disjoint_left.mp (transversalPts_disjoint hf hne) hx_trans hx'
        have h1 : μ = ν - κ := congrArg Prod.fst heq
        have h2 : k = k' := congrArg Prod.snd heq
        have hκ_eq : κ = ν - μ := by omega
        rw [← h2, hκ_eq] at hbad
        exact hbad
      · intro hbad
        refine ⟨(k, ν - μ), ⟨by omega, Nat.sub_le ν μ, hbad⟩, ?_⟩
        dsimp only
        rwa [Nat.sub_sub_self hμ.le]
    have hux : p r1.castSucc < node j := hr_succ ▸ hp_sub.apply_castSucc_lt_succ r1
    have hxv : node j < p r2.succ := hr_cast ▸ hp_sub.apply_castSucc_lt_succ r2
    have h_alt_pair : (StrictMonoOn g (Icc (p r1.castSucc) (node j)) ∧
          StrictAntiOn g (Icc (node j) (p r2.succ))) ∨
        (StrictAntiOn g (Icc (p r1.castSucc) (node j)) ∧
          StrictMonoOn g (Icc (node j) (p r2.succ))) := by
      rcases hp_alt with h | h <;> have h1 := h r1 <;> have h2 := h r2 <;>
        by_cases hev : Even j.1
      · have hodd : ¬ Even (j.1 + 1) := by simpa [Nat.even_add_one] using hev
        simp only [r1, r2, hev, hodd, ↓reduceIte, hr_succ, hr_cast] at h1 h2
        exact Or.inl ⟨h1, h2⟩
      · have hev1 : Even (j.1 + 1) := by simpa [Nat.even_add_one] using hev
        simp only [r1, r2, hev, hev1, ↓reduceIte, hr_succ, hr_cast] at h1 h2
        exact Or.inr ⟨h1, h2⟩
      · have hodd : ¬ Even (j.1 + 1) := by simpa [Nat.even_add_one] using hev
        simp only [r1, r2, hev, hodd, ↓reduceIte, hr_succ, hr_cast] at h1 h2
        exact Or.inr ⟨h1, h2⟩
      · have hev1 : Even (j.1 + 1) := by simpa [Nat.even_add_one] using hev
        simp only [r1, r2, hev, hev1, ↓reduceIte, hr_succ, hr_cast] at h1 h2
        exact Or.inl ⟨h1, h2⟩
    have hextr := hf.transversalPts_isLocalExtr hμ hx_trans
    change rightFail r1 + leftFail r2 = _
    dsimp only [rightFail, leftFail]
    rw [hr_succ, hr_cast]
    rcases h_alt_pair with ⟨hmono, hanti⟩ | ⟨hanti, hmono⟩
    · have hmax : IsLocalMaxOn g (Icc a b) (node j) :=
        isLocalMaxOn_of_strictMonoOn_strictAntiOn hux hxv hmono hanti
      have hbad_iff : node j ∈ badCritPts ↔ g (node j) ≤ c i := by
        rw [hmem_iff, badSym_max_iff hf i k (hextr.2.mp hmax), hgx_eq]
      rw [cellFail_pair_peak (hmono ⟨le_rfl, hux.le⟩ ⟨hux.le, le_rfl⟩ hux)
        (hanti ⟨le_rfl, hxv.le⟩ ⟨hxv.le, le_rfl⟩ hxv)]
      simp only [← hbad_iff]
    · have hmin : IsLocalMinOn g (Icc a b) (node j) :=
        isLocalMinOn_of_strictAntiOn_strictMonoOn hux hxv hanti hmono
      have hbad_iff : node j ∈ badCritPts ↔ c i ≤ g (node j) := by
        rw [hmem_iff, badSym_min_iff hf i k (hextr.1.mp hmin), hgx_eq]
      rw [cellFail_pair_trough (hanti ⟨le_rfl, hux.le⟩ ⟨hux.le, le_rfl⟩ hux)
        (hmono ⟨le_rfl, hxv.le⟩ ⟨hxv.le, le_rfl⟩ hxv)]
      simp only [← hbad_iff]
  have hsum_interior : ∑ j : Fin (L - 1), (rightFail ⟨j.1, by omega⟩ +
      leftFail ⟨j.1 + 1, by omega⟩) = badContribution f a b c i ν := by
    have hfilt_eq : node '' {j : Fin (L - 1) | node j ∈ badCritPts} = badCritPts := by
      ext x
      simp only [mem_image, mem_ofPred_eq]
      refine ⟨fun ⟨_, hj, h⟩ ↦ h ▸ hj, fun hx ↦ ?_⟩
      obtain ⟨j, rfl⟩ := hnode_range ▸ hbad_sub hx
      exact ⟨j, hx, rfl⟩
    have hcard_eq : (Finset.univ.filter fun j : Fin (L - 1) ↦ node j ∈ badCritPts).card =
        badCritPts.ncard := by
      have hset : ((Finset.univ.filter fun j : Fin (L - 1) ↦ node j ∈ badCritPts :
          Finset (Fin (L - 1))) : Set (Fin (L - 1))) =
          {j : Fin (L - 1) | node j ∈ badCritPts} := by
        ext j; simp
      rw [← Set.ncard_coe_finset, hset, ← Set.ncard_image_of_injective _ hnode_inj, hfilt_eq]
    calc ∑ j : Fin (L - 1), (rightFail ⟨j.1, by omega⟩ + leftFail ⟨j.1 + 1, by omega⟩)
        = ∑ j : Fin (L - 1), (if node j ∈ badCritPts then 2 else 0) :=
          Finset.sum_congr rfl fun j _ ↦ hinterior_term j
      _ = 2 * (Finset.univ.filter fun j : Fin (L - 1) ↦ node j ∈ badCritPts).card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            mul_comm]
      _ = badContribution f a b c i ν := by rw [hcard_eq, hbad_ncard]
  have hshift := sum_add_boundary_shift hL leftFail rightFail
  rw [hleft_eq, hright_eq, hsum_interior] at hshift
  omega

/-- General lap-number identity relating `transversalCount`, `badContribution`, and the binary
boundary defects to `Dynamics.lapNumber (f^[ν]) a b`. -/
theorem transversalCount_add_badContribution_add_defects_eq_lapNumber
    {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) (i : Fin l) (ν : ℕ) :
    transversalCount f a b c i ν + badContribution f a b c i ν +
        leftBoundaryDefect f a b c i ν + rightBoundaryDefect f a b c i ν =
      Dynamics.lapNumber (f^[ν]) a b := by
  rw [transversalCount_eq_sinu2 hf i ν, ← lapNumber_iterate_eq hf ν]

/-- Upper bound $s_\nu^i + S_\nu^i \le \ell_\nu$ valid for all $l$-modal maps. -/
theorem transversalCount_add_badContribution_le_lapNumber
    {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) (i : Fin l) (ν : ℕ) :
    transversalCount f a b c i ν + badContribution f a b c i ν ≤
      Dynamics.lapNumber (f^[ν]) a b := by
  have h := transversalCount_add_badContribution_add_defects_eq_lapNumber hf i ν
  omega

/-- Lower bound $\ell_\nu \le s_\nu^i + S_\nu^i + 2$ valid for all $l$-modal maps. -/
theorem lapNumber_le_transversalCount_add_badContribution_add_two
    {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) (i : Fin l) (ν : ℕ) :
    Dynamics.lapNumber (f^[ν]) a b ≤
      transversalCount f a b c i ν + badContribution f a b c i ν + 2 := by
  have h := transversalCount_add_badContribution_add_defects_eq_lapNumber hf i ν
  have hα := leftBoundaryDefect_le_one f a b c i ν
  have hβ := rightBoundaryDefect_le_one f a b c i ν
  omega

/-- Summed general bounds $l \ell_\nu \le s_\nu + S_\nu + 2 l$ and
$s_\nu + S_\nu \le l \ell_\nu$ valid for all $l$-modal maps (without boundary anchoring, stated
without saturating `ℕ` subtraction so the lower bound holds for all $\nu \ge 0$). -/
theorem sumTransversal_add_sumBadContribution_bounds
    {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) (ν : ℕ) :
    l * Dynamics.lapNumber (f^[ν]) a b ≤
        sumTransversal f a b c ν + sumBadContribution f a b c ν + 2 * l ∧
      sumTransversal f a b c ν + sumBadContribution f a b c ν ≤
        l * Dynamics.lapNumber (f^[ν]) a b := by
  have hsum : sumTransversal f a b c ν + sumBadContribution f a b c ν =
      ∑ i : Fin l, (transversalCount f a b c i ν + badContribution f a b c i ν) := by
    rw [sumTransversal_def, sumBadContribution_def, Finset.sum_add_distrib]
  have hlo : l * Dynamics.lapNumber (f^[ν]) a b ≤
      sumTransversal f a b c ν + sumBadContribution f a b c ν + 2 * l := by
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      lapNumber_le_transversalCount_add_badContribution_add_two hf i ν
    rw [Finset.sum_add_distrib, ← hsum] at hs
    simpa [Finset.sum_const, smul_eq_mul, mul_comm 2 l] using hs
  have hhi : sumTransversal f a b c ν + sumBadContribution f a b c ν ≤
      l * Dynamics.lapNumber (f^[ν]) a b := by
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      transversalCount_add_badContribution_le_lapNumber hf i ν
    rw [← hsum] at hs
    simpa [Finset.sum_const, smul_eq_mul] using hs
  exact ⟨hlo, hhi⟩

end Sinu2AndBounds

/-! ### Theorem 2 `(sinu)`, `(account)`, and `(account3)` -/

section Theorem2

variable {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}

/-- Theorem 2 `(sinu)`: for a boundary-anchored $l$-modal map,
$s_\nu^i + S_\nu^i = 1 + \sum_{\mu=0}^{\nu-1} s_\mu$. -/
theorem theorem2_sinu (hf : IsMultimodal f a b l c posShape) (hba : IsBoundaryAnchored f a b)
    (i : Fin l) (ν : ℕ) :
    transversalCount f a b c i ν + badContribution f a b c i ν =
      1 + ∑ μ ∈ Finset.range ν, sumTransversal f a b c μ := by
  have h := transversalCount_eq_sinu2 hf i ν
  rw [leftBoundaryDefect_eq_zero_of_isBoundaryAnchored hf hba i ν,
    rightBoundaryDefect_eq_zero_of_isBoundaryAnchored hf hba i ν] at h
  omega

/-- Subtraction form of Theorem 2 `(sinu)` in `ℕ`:
$s_\nu^i = \left(1 + \sum_{\mu=0}^{\nu-1} s_\mu\right) - S_\nu^i$. -/
theorem theorem2_sinu_sub (hf : IsMultimodal f a b l c posShape)
    (hba : IsBoundaryAnchored f a b) (i : Fin l) (ν : ℕ) :
    transversalCount f a b c i ν =
      1 + ∑ μ ∈ Finset.range ν, sumTransversal f a b c μ - badContribution f a b c i ν := by
  have h := theorem2_sinu hf hba i ν
  omega

/-- Integer-cast form of Theorem 2 `(sinu)`:
$(s_\nu^i : \mathbb{Z}) = 1 + \sum_{\mu=0}^{\nu-1} (s_\mu : \mathbb{Z}) - (S_\nu^i : \mathbb{Z})$.
-/
theorem theorem2_sinu_int (hf : IsMultimodal f a b l c posShape)
    (hba : IsBoundaryAnchored f a b) (i : Fin l) (ν : ℕ) :
    (transversalCount f a b c i ν : ℤ) =
      1 + ∑ μ ∈ Finset.range ν, (sumTransversal f a b c μ : ℤ) -
        (badContribution f a b c i ν : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (theorem2_sinu hf hba i ν)
  push_cast at h
  omega

/-- Equation `(account)`: for a boundary-anchored $l$-modal map,
$s_\nu + S_\nu = l \left(1 + \sum_{\mu=0}^{\nu-1} s_\mu\right)$. -/
theorem sumTransversal_add_sumBadContribution_eq_of_isBoundaryAnchored
    (hf : IsMultimodal f a b l c posShape) (hba : IsBoundaryAnchored f a b) (ν : ℕ) :
    sumTransversal f a b c ν + sumBadContribution f a b c ν =
      l * (1 + ∑ μ ∈ Finset.range ν, sumTransversal f a b c μ) := by
  rw [sumTransversal_def, sumBadContribution_def, ← Finset.sum_add_distrib]
  calc ∑ i : Fin l, (transversalCount f a b c i ν + badContribution f a b c i ν)
      = ∑ _i : Fin l, (1 + ∑ μ ∈ Finset.range ν, sumTransversal f a b c μ) :=
        Finset.sum_congr rfl fun i _ ↦ theorem2_sinu hf hba i ν
    _ = l * (1 + ∑ μ ∈ Finset.range ν, sumTransversal f a b c μ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Multiplicative form of `(account3)` in `ℕ`: for a boundary-anchored $l$-modal map,
$\ell_\nu \cdot l = s_\nu + S_\nu$. -/
theorem lapNumber_mul_eq_of_isBoundaryAnchored
    (hf : IsMultimodal f a b l c posShape) (hba : IsBoundaryAnchored f a b) (ν : ℕ) :
    Dynamics.lapNumber (f^[ν]) a b * l =
      sumTransversal f a b c ν + sumBadContribution f a b c ν := by
  rw [lapNumber_iterate_eq hf ν, mul_comm,
    sumTransversal_add_sumBadContribution_eq_of_isBoundaryAnchored hf hba ν]

/-- Equation `(account3)` over `ℝ`: for a boundary-anchored $l$-modal map,
$\ell_\nu = \frac{1}{l}(s_\nu + S_\nu)$. -/
theorem lapNumber_eq_div_of_isBoundaryAnchored
    (hf : IsMultimodal f a b l c posShape) (hba : IsBoundaryAnchored f a b) (ν : ℕ) :
    (Dynamics.lapNumber (f^[ν]) a b : ℝ) =
      ((sumTransversal f a b c ν + sumBadContribution f a b c ν : ℕ) : ℝ) / (l : ℝ) := by
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf.hl_pos.ne'
  have hnat := congrArg (Nat.cast : ℕ → ℝ) (lapNumber_mul_eq_of_isBoundaryAnchored hf hba ν)
  rw [Nat.cast_mul] at hnat
  exact (eq_div_iff hl_ne).mpr hnat

end Theorem2

end Papers.arxiv_2204_05722
