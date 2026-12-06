module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Barria, Carlos Martinez-Ranero,
   "Autohomeomorphisms of the finite powers of the double arrow", arXiv:2208.00509,
   https://arxiv.org/abs/2208.00509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00509.Defs
public import Papers.arxiv_2208_00509.OrderedSimplex

import Papers.arxiv_2208_00509.ClopenBoxHelpers
import Papers.arxiv_2208_00509.DoubleArrowMonotone

/-!
# Non-Homogeneity of the Symmetric Products $\mathcal{F}_m(\mathbb{A})$

This module formalizes Section 3 and Theorem 1.3 of Barría and Martínez-Ranero (`arXiv:2208.00509`),
proving that the $m$-th symmetric product $\mathcal{F}_m(\mathbb{A})$ of Alexandroff's double arrow
space $\mathbb{A}$ is not topologically homogeneous for any $m \ge 2$.

## Main declarations

- `Papers.arxiv_2208_00509.proposition_3_1_ganea_doubleArrow`: Ganea's quotient homeomorphism
  $\Delta_m(\mathbb{A})/\!\sim \;\simeq_t \mathcal{F}_m(\mathbb{A})$ (`Proposition 3.1`).
- `Papers.arxiv_2208_00509.proposition_3_2_clopen_homeomorph`: every nonempty clopen subset
  $V \subseteq {}^m\mathbb{A}$ is homeomorphic to ${}^m\mathbb{A}$ (`Proposition 3.2`).
- `Papers.arxiv_2208_00509.lemma_3_3_homeomorph_of_homogeneous`: if $\mathcal{F}_m(\mathbb{A})$ is
  homogeneous ($m \ge 1$), then $\mathcal{F}_m(\mathbb{A}) \simeq_t {}^m\mathbb{A}$ (`Lemma 3.3`).
- `Papers.arxiv_2208_00509.claim_3_4_countable_fiber_jump`: a strictly monotone or strictly
  antitone function on a clopen subinterval of $\mathbb{A}$ separates first coordinates of
  $\langle t, 0\rangle$ and $\langle t, 1\rangle$ at most countably often (`Claim` in
  `Theorem 3.4`).
- `Papers.arxiv_2208_00509.theorem_3_4_not_homogeneous`: $\mathcal{F}_m(\mathbb{A})$ is not
  homogeneous for every $m \ge 2$ (`Theorem 1.3` / `Theorem 3.4`).

## Source correspondence

- `main.tex` Section 1 (`line 103`, `Theorem 1.3`): `theorem_3_4_not_homogeneous`.
- `main.tex` Section 3 (`lines 246–307`): `proposition_3_1_ganea_doubleArrow`,
  `proposition_3_2_clopen_homeomorph`, `lemma_3_3_homeomorph_of_homogeneous`,
  `claim_3_4_countable_fiber_jump`, `theorem_3_4_not_homogeneous`.

## Formalization Notes

None (the tacit `V.Nonempty` hypothesis in `Proposition 3.2` and minor proof-notation typos
in `main.tex` lines 291–301 are noted in `Papers/arxiv_2208_00509/README.md`).
-/

public section

namespace Papers.arxiv_2208_00509

open Filter Set Topology TopologicalSpace

/-! ### Ganea's Quotient and Clopen Subsets of ${}^m\mathbb{A}$ (`Propositions 3.1–3.2`) -/

section ClopenPowers

/-- `Proposition 3.1`: for every $m \ge 1$, the quotient
$\Delta_m(\mathbb{A})/\!\sim$ is homeomorphic to $\mathcal{F}_m(\mathbb{A})$. -/
theorem proposition_3_1_ganea_doubleArrow {m : ℕ} (hm : 1 ≤ m) :
    Nonempty
      (Quotient (Setoid.ker (orderedSimplexToFiniteSubsets (X := DoubleArrow) hm)) ≃ₜ
        FiniteSubsets DoubleArrow m) :=
  ⟨ganeaHomeomorphOfCompactT2 hm⟩

private lemma exists_box_subset_of_mem_nhds {m : ℕ} {x : Fin m → DoubleArrow}
    {V : Set (Fin m → DoubleArrow)} (hV : V ∈ 𝓝 x) :
    ∃ B : ClopenBox m,
      (∀ j, x j ∈ (B j).toSet) ∧ Set.pi Set.univ (fun j ↦ (B j).toSet) ⊆ V := by
  obtain ⟨U, hUV, hUopen, hxU⟩ := mem_nhds_iff.mp hV
  obtain ⟨lo, hi, hlo, hlohi, hhi, hxB, hBU⟩ := exists_clopenBox_mem_subset hUopen hxU
  exact ⟨fun j ↦ ⟨lo j, hi j, hlo j, hlohi j, hhi j⟩, fun j ↦ hxB j trivial, hBU.trans hUV⟩

private lemma exists_clopenPartition_refining (E : Finset ℝ) :
    ∃ (n : ℕ) (P : Fin n → ClopenSeg),
      1 ≤ n ∧
      (Pairwise fun i j ↦ Disjoint (P i).toSet (P j).toSet) ∧
      (⋃ i, (P i).toSet) = Set.univ ∧
      ∀ c ∈ E, ∀ i, c ≤ (P i).a ∨ (P i).b ≤ c := by
  classical
  let S : Finset ℝ := {0, 1} ∪ E.filter fun r ↦ 0 ≤ r ∧ r ≤ 1
  have hS0 : (0 : ℝ) ∈ S := Finset.mem_union_left _ (by simp)
  have hS1 : (1 : ℝ) ∈ S := Finset.mem_union_left _ (by simp)
  have hS_bounds : ∀ r ∈ S, 0 ≤ r ∧ r ≤ 1 := fun r hr ↦ by
    rcases Finset.mem_union.mp hr with h01 | hE
    · rcases Finset.mem_insert.mp h01 with rfl | h1
      · exact ⟨le_rfl, zero_le_one⟩
      · rw [Finset.mem_singleton] at h1; subst h1; exact ⟨zero_le_one, le_rfl⟩
    · exact (Finset.mem_filter.mp hE).2
  let S_lo : Finset ℝ := S.filter fun r ↦ r < 1
  let nextS : S_lo → ℝ := fun x ↦
    (S.filter fun y ↦ x.1 < y).min' ⟨1, Finset.mem_filter.mpr ⟨hS1, (Finset.mem_filter.mp x.2).2⟩⟩
  have hnext_mem : ∀ x : S_lo, nextS x ∈ S := fun x ↦
    (Finset.mem_filter.mp (Finset.min'_mem (S.filter fun y ↦ x.1 < y) _)).1
  have hnext_gt : ∀ x : S_lo, x.1 < nextS x := fun x ↦
    (Finset.mem_filter.mp (Finset.min'_mem (S.filter fun y ↦ x.1 < y) _)).2
  have hnext_le1 : ∀ x : S_lo, nextS x ≤ 1 := fun x ↦
    Finset.min'_le _ 1 (Finset.mem_filter.mpr ⟨hS1, (Finset.mem_filter.mp x.2).2⟩)
  let e : Fin (Fintype.card S_lo) ≃ S_lo := (Fintype.equivFin S_lo).symm
  let P : Fin (Fintype.card S_lo) → ClopenSeg := fun i ↦
    ⟨(e i).1, nextS (e i), (hS_bounds _ (Finset.mem_filter.mp (e i).2).1).1,
      hnext_gt (e i), hnext_le1 (e i)⟩
  refine ⟨Fintype.card S_lo, P, Fintype.card_coe S_lo ▸ Finset.card_pos.mpr
    ⟨0, Finset.mem_filter.mpr ⟨hS0, zero_lt_one⟩⟩, ?_, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (Subtype.ext_iff.ne.mp (e.injective.ne hij)) with hlt | hgt
    · exact disjoint_clopenInterval_of_le _ _ _ _ _ _
        (Finset.min'_le _ (e j).1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (e j).2).1, hlt⟩))
    · exact (disjoint_clopenInterval_of_le _ _ _ _ _ _ (Finset.min'_le _ (e i).1
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (e i).2).1, hgt⟩))).symm
  · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let Cand : Finset ℝ := S_lo.filter fun r ↦
      ∃ (hr0 : 0 ≤ r) (hr1 : r < 1), DoubleArrow.mkRight ⟨r, hr0, hr1⟩ ≤ z
    have hCand_ne : Cand.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hS0, zero_lt_one⟩, le_rfl, zero_lt_one, DoubleArrow.bot_eq_mkRight ▸ bot_le⟩⟩
    let x₀ := Cand.max' hCand_ne
    obtain ⟨hx₀_lo, hx₀_0, hx₀_1, hle_z⟩ := Finset.mem_filter.mp (Finset.max'_mem Cand hCand_ne)
    let x : S_lo := ⟨x₀, hx₀_lo⟩
    refine ⟨e.symm x, ?_, ?_⟩
    · have heq : (P (e.symm x)).a = x₀ := by simp [P, x]
      convert hle_z using 2; exact Subtype.ext heq
    · by_contra hnot_le
      have hlt_z : DoubleArrow.mkLeft ⟨(P (e.symm x)).b, (P (e.symm x)).ha.trans_lt
          (P (e.symm x)).hab, (P (e.symm x)).hb⟩ < z := lt_of_not_ge hnot_le
      have hnx_eq : (P (e.symm x)).b = nextS x := by simp [P]
      have hnx_lt1 : nextS x < 1 := by
        refine lt_of_le_of_ne (hnext_le1 x) fun h1 ↦ not_le_of_gt hlt_z ?_
        have htop : DoubleArrow.mkLeft ⟨(P (e.symm x)).b, (P (e.symm x)).ha.trans_lt
            (P (e.symm x)).hab, (P (e.symm x)).hb⟩ = ⊤ := by
          rw [DoubleArrow.top_eq_mkLeft]; congr 1; exact Subtype.ext (hnx_eq.trans h1)
        rw [htop]; exact le_top
      have hnx_pos : 0 < nextS x := hx₀_0.trans_lt (hnext_gt x)
      have hnx_le_z : DoubleArrow.mkRight ⟨nextS x, hnx_pos.le, hnx_lt1⟩ ≤ z :=
        mkLeft_lt_implies_mkRight_le (t := ⟨nextS x, hnx_pos, hnx_lt1⟩)
          (by convert hlt_z using 2; exact Subtype.ext hnx_eq.symm)
      exact not_lt_of_ge (Finset.le_max' Cand (nextS x) (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hnext_mem x, hnx_lt1⟩, hnx_pos.le, hnx_lt1, hnx_le_z⟩))
        (hnext_gt x)
  · intro c hc i
    by_cases hc01 : 0 ≤ c ∧ c ≤ 1
    · by_cases hle : c ≤ (P i).a
      · exact Or.inl hle
      · push Not at hle
        exact Or.inr (Finset.min'_le _ c (Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, hc01⟩), hle⟩))
    · push Not at hc01
      by_cases hc0 : c < 0
      · exact Or.inl (hc0.le.trans (P i).ha)
      · push Not at hc0; exact Or.inr ((P i).hb.trans (hc01 hc0).le)

private lemma clopenSeg_subset_or_disjoint (P : ClopenSeg) (B : ClopenSeg)
    (hlo : B.a ≤ P.a ∨ P.b ≤ B.a) (hhi : B.b ≤ P.a ∨ P.b ≤ B.b) :
    P.toSet ⊆ B.toSet ∨ Disjoint P.toSet B.toSet := by
  rcases hlo with h1 | h1
  · rcases hhi with h2 | h2
    · exact Or.inr (disjoint_clopenInterval_of_le B.ha B.hab B.hb P.ha P.hab P.hb h2).symm
    · left; intro z hz
      refine ⟨le_trans (DoubleArrow.le_iff.mpr ?_) hz.1, le_trans hz.2 (DoubleArrow.le_iff.mpr ?_)⟩
      · rcases lt_or_eq_of_le h1 with hlt | heq
        · refine .inl ?_; exact hlt
        · exact .inr ⟨Subtype.ext heq, le_rfl⟩
      · rcases lt_or_eq_of_le h2 with hlt | heq
        · refine .inl ?_; exact hlt
        · exact .inr ⟨Subtype.ext heq, le_rfl⟩
  · exact Or.inr (disjoint_clopenInterval_of_le P.ha P.hab P.hb B.ha B.hab B.hb h1)

private noncomputable def sigmaProdHomeomorph (ι : Type*) [Fintype ι] [TopologicalSpace ι]
    [DiscreteTopology ι] (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (Σ _ : ι, X) ≃ₜ (ι × X) :=
  Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fun s ↦ (s.1, s.2), invFun := fun p ↦ ⟨p.1, p.2⟩,
            left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl })
    (continuous_sigma_iff.mpr fun _ ↦ continuous_const.prodMk continuous_id)

private noncomputable def sigmaHomeomorphOfClopenPartition {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] {V : Set X} {p : ℕ} (W : Fin p → Set X)
    (hW_closed : ∀ k, IsClosed (W k)) (hW_disj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (hW_union : (⋃ k, W k) = V) :
    (Σ k : Fin p, W k) ≃ₜ V := by
  have : ∀ k, CompactSpace (W k) := fun k ↦ isCompact_iff_compactSpace.mp (hW_closed k).isCompact
  let eqv : (Σ k : Fin p, W k) ≃ V :=
    { toFun := fun s ↦ ⟨s.2.1, hW_union ▸ Set.mem_iUnion.mpr ⟨s.1, s.2.2⟩⟩
      invFun := fun y ↦
        let hk : ∃ k, y.1 ∈ W k := Set.mem_iUnion.mp (by rw [hW_union]; exact y.2)
        ⟨hk.choose, ⟨y.1, hk.choose_spec⟩⟩
      left_inv := fun s ↦ by
        ext
        · dsimp only
          have hk : ∃ k, s.2.1 ∈ W k := Set.mem_iUnion.mp
            (by rw [hW_union]; exact hW_union ▸ Set.mem_iUnion.mpr ⟨s.1, s.2.2⟩)
          by_contra hne
          exact Set.disjoint_left.mp (hW_disj (fun h ↦ hne (congrArg Fin.val h)))
            hk.choose_spec s.2.2
        · rfl
      right_inv := fun _ ↦ rfl }
  exact Continuous.homeoOfEquivCompactToT2 (f := eqv)
    (continuous_sigma_iff.mpr fun _ ↦ Continuous.subtype_mk continuous_subtype_val _)

private noncomputable def finProdDoubleArrowHomeomorph {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (Fin p × (Fin m → DoubleArrow)) ≃ₜ (Fin m → DoubleArrow) := by
  cases m with
  | zero => omega
  | succ m' =>
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    let J : Fin p → ClopenSeg := fun k ↦
      ⟨(k.1 : ℝ) / p, ((k.1 + 1 : ℕ) : ℝ) / p,
        div_nonneg (Nat.cast_nonneg _) hp_pos.le,
        div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k.1) hp_pos,
        (div_le_one hp_pos).mpr (by exact_mod_cast k.2)⟩
    have hJ_disj : Pairwise fun i j ↦ Disjoint (J i).toSet (J j).toSet := by
      intro k₁ k₂ hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact disjoint_clopenInterval_of_le _ _ _ _ _ _
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hp_pos.le)
      · exact (disjoint_clopenInterval_of_le _ _ _ _ _ _
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hp_pos.le)).symm
    have hJ_union : (⋃ k, (J k).toSet) = Set.univ := by
      ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      let Cand : Finset (Fin p) := Finset.univ.filter fun k ↦
        DoubleArrow.mkRight ⟨(J k).a, (J k).ha, (J k).hab.trans_le (J k).hb⟩ ≤ z
      have hCand_ne : Cand.Nonempty := ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h0 : DoubleArrow.mkRight ⟨(J ⟨0, hp⟩).a, (J ⟨0, hp⟩).ha,
            (J ⟨0, hp⟩).hab.trans_le (J ⟨0, hp⟩).hb⟩ = ⊥ := by
          rw [DoubleArrow.bot_eq_mkRight]; congr 1; exact Subtype.ext (by simp [J])
        rw [h0]; exact bot_le⟩⟩
      let k := Cand.max' hCand_ne
      refine ⟨k, (Finset.mem_filter.mp (Finset.max'_mem Cand hCand_ne)).2, ?_⟩
      by_contra hnot_le
      have hlt_z : DoubleArrow.mkLeft ⟨(J k).b, (J k).ha.trans_lt (J k).hab,
          (J k).hb⟩ < z := lt_of_not_ge hnot_le
      have hk1_lt : k.1 + 1 < p := by
        refine lt_of_le_of_ne k.2 fun h1 ↦ not_le_of_gt hlt_z ?_
        have htop : DoubleArrow.mkLeft ⟨(J k).b, (J k).ha.trans_lt (J k).hab,
            (J k).hb⟩ = ⊤ := by
          rw [DoubleArrow.top_eq_mkLeft]; congr 1
          exact Subtype.ext (by dsimp [J]; rw [h1, div_self hp_pos.ne'])
        rw [htop]; exact le_top
      let k' : Fin p := ⟨k.1 + 1, hk1_lt⟩
      exact not_lt_of_ge (Finset.le_max' Cand k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mkLeft_lt_implies_mkRight_le (t := ⟨(J k').a, div_pos (by positivity) hp_pos,
          (div_lt_one hp_pos).mpr (by exact_mod_cast hk1_lt)⟩) hlt_z⟩)) (Nat.lt_succ_self k.1)
    have : ∀ k, CompactSpace (J k).toSet := fun k ↦
      isCompact_iff_compactSpace.mp (J k).isClopen.1.isCompact
    let e_sig : (Σ _ : Fin p, DoubleArrow) ≃ₜ Σ k : Fin p, (J k).toSet :=
      Continuous.homeoOfEquivCompactToT2
        (f := { toFun := fun ⟨k, z⟩ ↦ ⟨k, (DoubleArrow.homeomorphClopenInterval (J k).ha
                  (J k).hab (J k).hb).symm z⟩
                invFun := fun ⟨k, z⟩ ↦ ⟨k, DoubleArrow.homeomorphClopenInterval (J k).ha
                  (J k).hab (J k).hb z⟩
                left_inv := fun ⟨k, z⟩ ↦ Sigma.ext rfl (heq_of_eq
                  ((DoubleArrow.homeomorphClopenInterval _ _ _).apply_symm_apply z))
                right_inv := fun ⟨k, z⟩ ↦ Sigma.ext rfl (heq_of_eq
                  ((DoubleArrow.homeomorphClopenInterval _ _ _).symm_apply_apply z)) })
        (continuous_sigma_iff.mpr fun k ↦ continuous_sigmaMk.comp
          (DoubleArrow.homeomorphClopenInterval (J k).ha (J k).hab (J k).hb).symm.continuous)
    let e₁ : (Fin p × DoubleArrow) ≃ₜ DoubleArrow :=
      (sigmaProdHomeomorph (Fin p) DoubleArrow).symm.trans
        (e_sig.trans ((sigmaHomeomorphOfClopenPartition (fun k ↦ (J k).toSet)
          (fun k ↦ (J k).isClopen.1) hJ_disj hJ_union).trans (Homeomorph.Set.univ DoubleArrow)))
    let e₂ : (Fin (m' + 1) → DoubleArrow) ≃ₜ DoubleArrow × (Fin m' → DoubleArrow) :=
      Continuous.homeoOfEquivCompactToT2
        (f := { toFun := fun f ↦ (f 0, fun i ↦ f i.succ), invFun := fun ⟨x, g⟩ ↦ Fin.cases x g,
                left_inv := fun f ↦ funext fun i ↦ by cases i using Fin.cases <;> rfl,
                right_inv := fun ⟨_, _⟩ ↦ rfl })
        ((continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ))
    exact (Homeomorph.prodCongr (Homeomorph.refl (Fin p)) e₂).trans
      ((Homeomorph.prodAssoc (Fin p) DoubleArrow (Fin m' → DoubleArrow)).symm.trans
        ((Homeomorph.prodCongr e₁ (Homeomorph.refl (Fin m' → DoubleArrow))).trans e₂.symm))

/-- `Proposition 3.2`: every nonempty clopen subset $V \subseteq {}^m\mathbb{A}$ is homeomorphic
to ${}^m\mathbb{A}$. -/
theorem proposition_3_2_clopen_homeomorph (m : ℕ) {V : Set (Fin m → DoubleArrow)}
    (hV : IsClopen V) (hne : V.Nonempty) :
    Nonempty (V ≃ₜ (Fin m → DoubleArrow)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨(Homeomorph.setCongr hne.eq_univ).trans (Homeomorph.Set.univ _)⟩
  · have hcover := fun x : V ↦ exists_box_subset_of_mem_nhds (hV.2.mem_nhds x.2)
    choose B hB_mem hB_sub using hcover
    classical
    obtain ⟨F, hFV, hF_cov⟩ := hV.1.isCompact.elim_nhds_subcover
      (fun x : Fin m → DoubleArrow ↦
        if hx : x ∈ V then Set.pi Set.univ (fun j ↦ (B ⟨x, hx⟩ j).toSet) else ∅)
      (fun x hxV ↦ by
        simp only [hxV, ↓reduceDIte]
        exact (isOpen_set_pi Set.finite_univ fun j _ ↦ (B ⟨x, hxV⟩ j).isClopen.2).mem_nhds
          fun j _ ↦ hB_mem ⟨x, hxV⟩ j)
    let FV : Finset V := F.subtype (· ∈ V)
    let E : Fin m → Finset ℝ := fun j ↦ FV.biUnion fun x ↦ {(B x j).a, (B x j).b}
    choose n P hn_pos hP_disj hP_union hP_cut using fun j ↦ exists_clopenPartition_refining (E j)
    let Idx := ∀ j : Fin m, Fin (n j)
    let Cell : Idx → Set (Fin m → DoubleArrow) := fun idx ↦
      Set.pi Set.univ fun j ↦ (P j (idx j)).toSet
    have hCell_closed : ∀ idx, IsClosed (Cell idx) := fun idx ↦
      isClosed_set_pi fun j _ ↦ (P j (idx j)).isClopen.1
    have hCell_disj : Pairwise fun i₁ i₂ ↦ Disjoint (Cell i₁) (Cell i₂) := by
      intro i₁ i₂ hne_idx; obtain ⟨j, hj⟩ := Function.ne_iff.mp hne_idx
      exact Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦
        Set.disjoint_left.mp (hP_disj j hj) (hy₁ j trivial) (hy₂ j trivial)
    have hCell_union : (⋃ idx, Cell idx) = Set.univ := by
      ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      choose idx hidx using fun j : Fin m ↦
        Set.mem_iUnion.mp ((hP_union j).symm ▸ Set.mem_univ (y j))
      exact ⟨idx, fun j _ ↦ hidx j⟩
    have hCell_dichot : ∀ idx : Idx, Cell idx ⊆ V ∨ Disjoint (Cell idx) V := by
      intro idx
      by_cases hex : ∃ x ∈ FV, ∀ j : Fin m, (P j (idx j)).toSet ⊆ (B x j).toSet
      · obtain ⟨x, _, hx⟩ := hex; exact Or.inl fun y hy ↦ hB_sub x fun j _ ↦ hx j (hy j trivial)
      · right; push Not at hex; rw [Set.disjoint_left]; intro y hyCell hyV
        obtain ⟨x, hxF, hyU⟩ := Set.mem_iUnion₂.mp (hF_cov hyV)
        have hxV : x ∈ V := hFV x hxF; simp only [hxV, ↓reduceDIte] at hyU
        obtain ⟨j, hj_nsub⟩ := hex ⟨x, hxV⟩ (Finset.mem_subtype.mpr hxF)
        rcases clopenSeg_subset_or_disjoint (P j (idx j)) (B ⟨x, hxV⟩ j)
            (hP_cut j _ (Finset.mem_biUnion.mpr ⟨⟨x, hxV⟩, Finset.mem_subtype.mpr hxF, by simp⟩)
              (idx j))
            (hP_cut j _ (Finset.mem_biUnion.mpr ⟨⟨x, hxV⟩, Finset.mem_subtype.mpr hxF, by simp⟩)
              (idx j)) with hsub | hdisj
        · exact hj_nsub hsub
        · exact Set.disjoint_left.mp hdisj (hyCell j trivial) (hyU j trivial)
    let S : Finset Idx := Finset.univ.filter fun idx ↦ Cell idx ⊆ V
    have hV_cov : ∀ y ∈ V, ∃ idx ∈ S, y ∈ Cell idx := fun y hyV ↦ by
      obtain ⟨idx, hyCell⟩ := Set.mem_iUnion.mp (hCell_union.symm ▸ Set.mem_univ y)
      rcases hCell_dichot idx with hsub | hdisj
      · exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, hyCell⟩
      · exact absurd hyV (Set.disjoint_left.mp hdisj hyCell)
    have hS_union : (⋃ idx ∈ S, Cell idx) = V := by
      ext y; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨idx, hS, hy⟩ ↦ (Finset.mem_filter.mp hS).2 hy, hV_cov y⟩
    have hS_ne : S.Nonempty := let ⟨y, hyV⟩ := hne; let ⟨idx, hS, _⟩ := hV_cov y hyV; ⟨idx, hS⟩
    have hp : 1 ≤ Fintype.card S := Fintype.card_coe S ▸ Finset.card_pos.mpr hS_ne
    let eS : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
    let W : Fin (Fintype.card S) → Set (Fin m → DoubleArrow) := fun k ↦ Cell (eS k).1
    have hW_union : (⋃ k, W k) = V := by
      rw [← hS_union]; ext y; simp only [W, Set.mem_iUnion]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨(eS k).1, (eS k).2, hk⟩,
        fun ⟨idx, hidx, hy⟩ ↦ ⟨eS.symm ⟨idx, hidx⟩, by simpa using hy⟩⟩
    have : ∀ k, CompactSpace (W k) := fun k ↦
      isCompact_iff_compactSpace.mp (hCell_closed _).isCompact
    have hpiece : ∀ k : Fin (Fintype.card S), W k ≃ₜ (Fin m → DoubleArrow) := fun k ↦
      Continuous.homeoOfEquivCompactToT2
        (f := { toFun := fun y j ↦ (DoubleArrow.homeomorphClopenInterval
                  (P j ((eS k).1 j)).ha (P j ((eS k).1 j)).hab
                  (P j ((eS k).1 j)).hb) ⟨y.1 j, y.2 j trivial⟩
                invFun := fun z ↦
                  ⟨fun j ↦ ((DoubleArrow.homeomorphClopenInterval (P j ((eS k).1 j)).ha
                    (P j ((eS k).1 j)).hab (P j ((eS k).1 j)).hb).symm (z j)).1,
                    fun j _ ↦ ((DoubleArrow.homeomorphClopenInterval (P j ((eS k).1 j)).ha
                      (P j ((eS k).1 j)).hab (P j ((eS k).1 j)).hb).symm (z j)).2⟩
                left_inv := fun y ↦ Subtype.ext (funext fun j ↦ by
                  dsimp only; rw [(DoubleArrow.homeomorphClopenInterval _ _ _).symm_apply_apply])
                right_inv := fun z ↦ funext fun j ↦
                  (DoubleArrow.homeomorphClopenInterval _ _ _).apply_symm_apply (z j) })
        (continuous_pi fun j ↦ (DoubleArrow.homeomorphClopenInterval _ _ _).continuous.comp
          (((continuous_apply j).comp continuous_subtype_val).subtype_mk _))
    let e_sig_piece :
        (Σ k : Fin (Fintype.card S), W k) ≃ₜ (Σ _ : Fin (Fintype.card S), (Fin m → DoubleArrow)) :=
      Continuous.homeoOfEquivCompactToT2
        (f := { toFun := fun ⟨k, y⟩ ↦ ⟨k, hpiece k y⟩,
                invFun := fun ⟨k, z⟩ ↦ ⟨k, (hpiece k).symm z⟩,
                left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp })
        (continuous_sigma_iff.mpr fun k ↦ continuous_sigmaMk.comp (hpiece k).continuous)
    exact ⟨(sigmaHomeomorphOfClopenPartition W (fun k ↦ hCell_closed _)
        (fun i j hij ↦ hCell_disj (Subtype.ext_iff.ne.mp (eS.injective.ne hij)))
        hW_union).symm.trans
      (e_sig_piece.trans ((sigmaProdHomeomorph (Fin (Fintype.card S))
        (Fin m → DoubleArrow)).trans (finProdDoubleArrowHomeomorph hp hm)))⟩

end ClopenPowers

/-! ### Homogeneity Implies Homeomorphism to ${}^m\mathbb{A}$ (`Lemma 3.3`) -/

section Lemma33

/-- `Lemma 3.3`: for every $m \ge 1$, if $\mathcal{F}_m(\mathbb{A})$ is homogeneous, then
$\mathcal{F}_m(\mathbb{A})$ is homeomorphic to ${}^m\mathbb{A}$. -/
theorem lemma_3_3_homeomorph_of_homogeneous {m : ℕ} (hm : 1 ≤ m)
    (hhom : IsTopologicallyHomogeneous (FiniteSubsets DoubleArrow m)) :
    Nonempty (FiniteSubsets DoubleArrow m ≃ₜ (Fin m → DoubleArrow)) := by
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  let x₀ : OrderedSimplex DoubleArrow m :=
    { toFun := fun i ↦ DoubleArrow.mkLeft ⟨(i.1 + 1 : ℝ) / (m + 1 : ℝ),
        div_pos (by positivity) hm1_pos,
        (div_le_one hm1_pos).mpr (by
          have hi : (i.1 : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.2
          linarith)⟩
      monotone' := fun i j hij ↦ by
        rcases lt_or_eq_of_le hij with hlt | rfl
        · refine (DoubleArrow.lt_iff.mpr (.inl ?_)).le
          exact div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hlt) hm1_pos
        · exact le_rfl }
  let botSimplex : OrderedSimplex DoubleArrow m := ⟨fun _ ↦ ⊥, monotone_const⟩
  obtain ⟨h, hh⟩ := hhom.exists_homeomorph_apply_eq
    (orderedSimplexToFiniteSubsets hm botSimplex) (orderedSimplexToFiniteSubsets hm x₀)
  have hden_pos : (0 : ℝ) < 2 * (m + 1 : ℝ) := by positivity
  let J : Fin m → ClopenSeg := fun i ↦
    ⟨(2 * (i.1 : ℝ) + 1) / (2 * (m + 1 : ℝ)), (2 * (i.1 : ℝ) + 3) / (2 * (m + 1 : ℝ)),
      div_nonneg (by positivity) hden_pos.le, div_lt_div_of_pos_right (by linarith) hden_pos,
      (div_le_one hden_pos).mpr (by
        have hi : (i.1 : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.2
        linarith)⟩
  have hJ_disj : Pairwise fun i j ↦ Disjoint (J i).toSet (J j).toSet := fun i j hij ↦ by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · refine disjoint_clopenInterval_of_le _ _ _ _ _ _ (div_le_div_of_nonneg_right ?_ hden_pos.le)
      have hij' : (i.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · refine (disjoint_clopenInterval_of_le _ _ _ _ _ _
        (div_le_div_of_nonneg_right ?_ hden_pos.le)).symm
      have hij' : (j.1 : ℝ) + 1 ≤ i.1 := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  have hx₀_mem : ∀ i : Fin m, x₀.toFun i ∈ (J i).toSet := fun i ↦ by
    refine ⟨mkRight_le_of_lt ?_, le_mkLeft_of_lt ?_⟩
    · change (2 * (i.1 : ℝ) + 1) / (2 * (m + 1 : ℝ)) < (i.1 + 1 : ℝ) / (m + 1 : ℝ)
      rw [div_lt_div_iff₀ hden_pos hm1_pos]; nlinarith
    · change (i.1 + 1 : ℝ) / (m + 1 : ℝ) < (2 * (i.1 : ℝ) + 3) / (2 * (m + 1 : ℝ))
      rw [div_lt_div_iff₀ hm1_pos hden_pos]; nlinarith
  let Box : Set (Fin m → DoubleArrow) := Set.pi Set.univ fun i ↦ (J i).toSet
  have hBox_clopen : IsClopen Box :=
    ⟨isClosed_set_pi fun i _ ↦ (J i).isClopen.1,
      isOpen_set_pi Set.finite_univ fun i _ ↦ (J i).isClopen.2⟩
  have hBox_mono : ∀ z ∈ Box, Monotone z := fun z hz i j hij ↦ by
    rcases lt_or_eq_of_le hij with hlt | rfl
    · have hhi_lo : (J i).b ≤ (J j).a := by
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        have hlt' : (i.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      exact (hz i trivial).2.trans ((mkLeft_le_mkRight_of_le
        (b₁ := ⟨(J i).b, (J i).ha.trans_lt (J i).hab, (J i).hb⟩)
        (a₂ := ⟨(J j).a, (J j).ha, (J j).hab.trans_le (J j).hb⟩) hhi_lo).trans
        (hz j trivial).1)
    · exact le_rfl
  let φ : Box → FiniteSubsets DoubleArrow m := fun z ↦
    orderedSimplexToFiniteSubsets hm ⟨z.1, hBox_mono z.1 z.2⟩
  have hφ_range : Set.range φ = FiniteSubsets.vietorisBasic (n := m) fun i ↦ (J i).toSet := by
    ext A; rw [FiniteSubsets.mem_vietorisBasic_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact ⟨by rintro _ ⟨i, rfl⟩; exact Set.mem_iUnion.mpr ⟨i, z.2 i trivial⟩,
        fun j ↦ ⟨z.1 j, ⟨j, rfl⟩, z.2 j trivial⟩⟩
    · rintro ⟨_, hinter⟩
      choose z hzA hzJ using hinter
      have hz_inj : Function.Injective z := fun i j hij ↦ by
        by_contra hne; exact Set.disjoint_left.mp (hJ_disj hne) (hzJ i) (hij ▸ hzJ j)
      have hrange_eq : Set.range z = (A : Set DoubleArrow) := by
        refine Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hzA) ?_ A.finite
        rw [Set.ncard_range_of_injective hz_inj, Nat.card_fin]; exact A.ncard_le
      exact ⟨⟨z, fun i _ ↦ hzJ i⟩, FiniteSubsets.ext hrange_eq⟩
  have hφ_inj : Function.Injective φ := fun z₁ z₂ heq ↦ by
    have hset : Set.range z₁.1 = Set.range z₂.1 := congrArg SetLike.coe heq
    apply Subtype.ext; funext i
    obtain ⟨k, hk⟩ : z₁.1 i ∈ Set.range z₂.1 := hset ▸ Set.mem_range_self i
    have hki : k = i := by
      by_contra hne; exact Set.disjoint_left.mp (hJ_disj hne) (hk ▸ z₂.2 k trivial) (z₁.2 i trivial)
    exact (hki ▸ hk).symm
  have hφ_cont : Continuous φ :=
    (continuous_orderedSimplexToFiniteSubsets hm).comp
      ((OrderedSimplex.isEmbedding_toFun (X := DoubleArrow) m).continuous_iff.mpr
        continuous_subtype_val)
  have : CompactSpace Box := isCompact_iff_compactSpace.mp hBox_clopen.1.isCompact
  let eφ : Box ≃ₜ Set.range φ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective φ hφ_inj) (hφ_cont.subtype_mk _)
  let V_open : Set (FiniteSubsets DoubleArrow m) :=
    h ⁻¹' FiniteSubsets.vietorisBasic (n := m) fun i ↦ (J i).toSet
  have hx₀_V : orderedSimplexToFiniteSubsets hm botSimplex ∈ V_open := by
    simp only [V_open, Set.mem_preimage, hh, ← hφ_range]
    exact ⟨⟨x₀.toFun, fun i _ ↦ hx₀_mem i⟩, rfl⟩
  obtain ⟨W_prod, hW_prod_open, hW_prod_pre⟩ := isOpen_induced_iff.mp
    (((FiniteSubsets.isOpen_vietorisBasic fun i ↦ (J i).isClopen.2).preimage h.continuous).preimage
      (continuous_orderedSimplexToFiniteSubsets hm))
  obtain ⟨B_bot, hB_bot_mem, hB_bot_sub⟩ := exists_box_subset_of_mem_nhds
    (hW_prod_open.mem_nhds (by rw [← Set.mem_preimage, hW_prod_pre]; exact hx₀_V))
  have hbot_lo0 : ∀ i : Fin m, (B_bot i).a = 0 := fun i ↦ by
    rcases DoubleArrow.le_iff.mp (hB_bot_mem i).1 with hlt | ⟨heq, _⟩
    · exfalso; change (B_bot i).a < (0 : ℝ) at hlt; linarith [(B_bot i).ha]
    · exact congrArg Subtype.val heq
  let i₀ : Fin m := ⟨0, hm⟩
  have hFin_ne : Nonempty (Fin m) := ⟨i₀⟩
  let ε₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ (B_bot i).b
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ by
    rw [← hbot_lo0 i]; exact (B_bot i).hab
  have hε₀_le : ε₀ ≤ 1 := (Finset.inf'_le _ (Finset.mem_univ i₀)).trans (B_bot i₀).hb
  let C₀ : Set DoubleArrow := DoubleArrow.clopenInterval 0 ε₀ le_rfl hε₀_pos hε₀_le
  have hC₀_sub : ∀ i : Fin m, C₀ ⊆ (B_bot i).toSet := fun i z hz ↦ by
    refine ⟨?_, hz.2.trans (DoubleArrow.le_iff.mpr ?_)⟩
    · have h0 : DoubleArrow.mkRight ⟨0, le_rfl, zero_lt_one⟩ =
          DoubleArrow.mkRight ⟨(B_bot i).a, (B_bot i).ha, (B_bot i).hab.trans_le (B_bot i).hb⟩ := by
        ext <;> simp only [hbot_lo0 i]
      exact h0 ▸ hz.1
    · rcases lt_or_eq_of_le (Finset.inf'_le (fun j ↦ (B_bot j).b) (Finset.mem_univ i)) with
        hlt | heq
      · refine .inl ?_; exact hlt
      · exact .inr ⟨Subtype.ext heq, le_rfl⟩
  have : CompactSpace (DoubleArrow.clopenInterval 0 ε₀ le_rfl hε₀_pos hε₀_le) :=
    isCompact_iff_compactSpace.mp
      (DoubleArrow.isClopen_clopenInterval le_rfl hε₀_pos hε₀_le).1.isCompact
  let ι : C₀ → DoubleArrow := Subtype.val
  let C_sim : Set (FiniteSubsets DoubleArrow m) := Set.range (FiniteSubsets.map (n := m) ι)
  have : CompactSpace (FiniteSubsets DoubleArrow m) :=
    (surjective_orderedSimplexToFiniteSubsets hm).compactSpace
      (continuous_orderedSimplexToFiniteSubsets hm)
  have : T2Space C_sim := Topology.IsEmbedding.subtypeVal.t2Space
  let eMap := FiniteSubsets.mapHomeomorph (n := m)
    (DoubleArrow.homeomorphClopenInterval le_rfl hε₀_pos hε₀_le)
  have : CompactSpace (FiniteSubsets (DoubleArrow.clopenInterval 0 ε₀ le_rfl hε₀_pos hε₀_le) m) :=
    eMap.symm.compactSpace
  let eC : FiniteSubsets DoubleArrow m ≃ₜ C_sim :=
    eMap.symm.trans
      (Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofInjective _
          (FiniteSubsets.isEmbedding_map Topology.IsEmbedding.subtypeVal).injective)
        ((FiniteSubsets.isEmbedding_map Topology.IsEmbedding.subtypeVal).continuous.subtype_mk _))
  have : CompactSpace C_sim := eC.compactSpace
  have hC_sim_eq : C_sim = FiniteSubsets.vietorisBasic (n := m) (fun _ : Fin 1 ↦ C₀) := by
    ext A; rw [FiniteSubsets.mem_vietorisBasic_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨B, rfl⟩
      exact ⟨by rintro _ ⟨b, _, rfl⟩; exact Set.mem_iUnion.mpr ⟨0, b.2⟩,
        fun _ ↦ let ⟨b, hb⟩ := B.nonempty; ⟨b.1, ⟨b, hb, rfl⟩, b.2⟩⟩
    · rintro ⟨hsub, _⟩
      have hsub' : (A : Set DoubleArrow) ⊆ C₀ := fun z hz ↦ by simpa using hsub hz
      have hsub_range : (A : Set DoubleArrow) ⊆ Set.range ι := fun z hz ↦ ⟨⟨z, hsub' hz⟩, rfl⟩
      have hι_inj : Function.Injective ι := Subtype.val_injective
      have hcard_le : (ι ⁻¹' (A : Set DoubleArrow)).ncard ≤ m := by
        have himg : ι '' (ι ⁻¹' (A : Set DoubleArrow)) = (A : Set DoubleArrow) :=
          Set.image_preimage_eq_of_subset hsub_range
        calc (ι ⁻¹' (A : Set DoubleArrow)).ncard
            = (ι '' (ι ⁻¹' (A : Set DoubleArrow))).ncard :=
              (Set.ncard_image_of_injective _ hι_inj).symm
          _ = (A : Set DoubleArrow).ncard := congrArg Set.ncard himg
          _ ≤ m := A.ncard_le
      refine ⟨⟨ι ⁻¹' (A : Set DoubleArrow), A.finite.preimage Subtype.val_injective.injOn,
        let ⟨a, ha⟩ := A.nonempty; ⟨⟨a, hsub' ha⟩, ha⟩, hcard_le⟩,
        FiniteSubsets.ext (Set.image_preimage_eq_of_subset hsub_range)⟩
  have hC_clopen : IsClopen C_sim :=
    ⟨(isCompact_iff_compactSpace.mpr inferInstance).isClosed,
      hC_sim_eq ▸ FiniteSubsets.isOpen_vietorisBasic fun _ ↦
        (DoubleArrow.isClopen_clopenInterval le_rfl hε₀_pos hε₀_le).2⟩
  have hC_ne : C_sim.Nonempty := ⟨orderedSimplexToFiniteSubsets hm botSimplex, by
    rw [hC_sim_eq, FiniteSubsets.mem_vietorisBasic_iff]
    refine ⟨by rintro _ ⟨_, rfl⟩; exact Set.mem_iUnion.mpr ⟨0, ⟨le_rfl,
      (DoubleArrow.mkRight_lt_mkLeft le_rfl hε₀_pos hε₀_le).le⟩⟩,
      fun _ ↦ ⟨⊥, ⟨i₀, rfl⟩, ⟨le_rfl, (DoubleArrow.mkRight_lt_mkLeft le_rfl hε₀_pos hε₀_le).le⟩⟩⟩⟩
  have hC_img_sub : h '' C_sim ⊆ Set.range φ := by
    rintro _ ⟨A, hAC, rfl⟩
    obtain ⟨y, rfl⟩ := surjective_orderedSimplexToFiniteSubsets hm A
    rw [hφ_range]
    have hyW : y.toFun ∈ W_prod := hB_bot_sub fun i _ ↦ hC₀_sub i (by
      rw [hC_sim_eq, FiniteSubsets.mem_vietorisBasic_iff] at hAC
      simpa using hAC.1 (Set.mem_range_self i))
    rw [← Set.mem_preimage, hW_prod_pre] at hyW; exact hyW
  let W_sub : Set (Set.range φ) := Subtype.val ⁻¹' (h '' C_sim)
  have hW_sub_clopen : IsClopen W_sub :=
    ⟨(h.isClosedMap _ hC_clopen.1).preimage continuous_subtype_val,
      (h.isOpenMap _ hC_clopen.2).preimage continuous_subtype_val⟩
  let V₀ : Set (Fin m → DoubleArrow) := Subtype.val '' (eφ ⁻¹' W_sub)
  have hV₀_clopen : IsClopen V₀ :=
    ⟨hBox_clopen.1.isClosedMap_subtype_val _ (hW_sub_clopen.1.preimage eφ.continuous),
      hBox_clopen.2.isOpenMap_subtype_val _ (hW_sub_clopen.2.preimage eφ.continuous)⟩
  have hV₀_ne : V₀.Nonempty :=
    let ⟨A, hAC⟩ := hC_ne
    let w : Set.range φ := ⟨h A, hC_img_sub ⟨A, hAC, rfl⟩⟩
    ⟨(eφ.symm w).1, ⟨eφ.symm w, by simp [W_sub, w, hAC], rfl⟩⟩
  obtain ⟨eV⟩ := proposition_3_2_clopen_homeomorph m hV₀_clopen hV₀_ne
  let toV₀ : C_sim → V₀ := fun A ↦
    let w : Set.range φ := ⟨h A.1, hC_img_sub ⟨A.1, A.2, rfl⟩⟩
    ⟨(eφ.symm w).1, ⟨eφ.symm w, by simp [W_sub, w, A.2], rfl⟩⟩
  have htoV₀_inj : Function.Injective toV₀ := fun A₁ A₂ heq ↦ by
    have h1 : (eφ.symm ⟨h A₁.1, hC_img_sub ⟨A₁.1, A₁.2, rfl⟩⟩ : Box) =
        eφ.symm ⟨h A₂.1, hC_img_sub ⟨A₂.1, A₂.2, rfl⟩⟩ :=
      Subtype.ext (congrArg (fun u : V₀ ↦ u.1) heq)
    have h2 : (⟨h A₁.1, hC_img_sub ⟨A₁.1, A₁.2, rfl⟩⟩ : Set.range φ) =
        ⟨h A₂.1, hC_img_sub ⟨A₂.1, A₂.2, rfl⟩⟩ := eφ.symm.injective h1
    exact Subtype.ext (h.injective (congrArg (fun u : Set.range φ ↦ u.1) h2))
  have htoV₀_surj : Function.Surjective toV₀ := by
    rintro ⟨v, z, hzW, rfl⟩
    rcases hzW with ⟨A, hAC, hA⟩
    refine ⟨⟨A, hAC⟩, Subtype.ext (congrArg (fun u : Box ↦ u.1) ?_)⟩
    have hw : (⟨h A, hC_img_sub ⟨A, hAC, rfl⟩⟩ : Set.range φ) = eφ z := Subtype.ext hA
    simp [hw]
  have htoV₀_cont : Continuous toV₀ :=
    (continuous_subtype_val.comp (eφ.symm.continuous.comp
      ((h.continuous.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
  let e_all : C_sim ≃ₜ V₀ := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toV₀ ⟨htoV₀_inj, htoV₀_surj⟩) htoV₀_cont
  exact ⟨eC.trans (e_all.trans eV)⟩

end Lemma33

/-! ### Countable Fiber Jump and Non-Homogeneity (`Claim 3.4`, `Theorem 1.3` / `Theorem 3.4`) -/

section NonHomogeneity

/-- `Claim` in `Theorem 3.4`: if $f : \mathbb{A} \to \mathbb{A}$ is strictly monotone or
strictly antitone on $[\langle a, 1\rangle, \langle b, 0\rangle]$, then the set of $t \in (a, b)$
where $\pi(f(\langle t, 0\rangle)) \neq \pi(f(\langle t, 1\rangle))$ is countable. -/
theorem claim_3_4_countable_fiber_jump {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (f : DoubleArrow → DoubleArrow)
    (hf : StrictMonoOn f (DoubleArrow.clopenInterval a b ha hab hb) ∨
      StrictAntiOn f (DoubleArrow.clopenInterval a b ha hab hb)) :
    {t : Set.Ioo a b |
      (f (DoubleArrow.mkLeft ⟨t.1, ha.trans_lt t.2.1, (t.2.2.trans_le hb).le⟩)).pi ≠
      (f (DoubleArrow.mkRight ⟨t.1, ha.trans t.2.1.le, t.2.2.trans_le hb⟩)).pi}.Countable := by
  let S := {t : Set.Ioo a b |
    (f (DoubleArrow.mkLeft ⟨t.1, ha.trans_lt t.2.1, (t.2.2.trans_le hb).le⟩)).pi ≠
    (f (DoubleArrow.mkRight ⟨t.1, ha.trans t.2.1.le, t.2.2.trans_le hb⟩)).pi}
  change S.Countable
  have hmemL : ∀ t : Set.Ioo a b,
      DoubleArrow.mkLeft ⟨t.1, ha.trans_lt t.2.1, (t.2.2.trans_le hb).le⟩ ∈
        DoubleArrow.clopenInterval a b ha hab hb := fun t ↦
    ⟨mkRight_le_of_lt t.2.1, le_mkLeft_of_lt t.2.2⟩
  have hmemR : ∀ t : Set.Ioo a b,
      DoubleArrow.mkRight ⟨t.1, ha.trans t.2.1.le, t.2.2.trans_le hb⟩ ∈
        DoubleArrow.clopenInterval a b ha hab hb := fun t ↦
    ⟨mkRight_le_of_lt t.2.1, le_mkLeft_of_lt t.2.2⟩
  have hLR : ∀ t : Set.Ioo a b,
      DoubleArrow.mkLeft ⟨t.1, ha.trans_lt t.2.1, (t.2.2.trans_le hb).le⟩ <
      DoubleArrow.mkRight ⟨t.1, ha.trans t.2.1.le, t.2.2.trans_le hb⟩ := fun _ ↦
    DoubleArrow.lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩)
  let loV : S → ℝ := fun t ↦ min
    ((f (DoubleArrow.mkLeft ⟨t.1.1, ha.trans_lt t.1.2.1, (t.1.2.2.trans_le hb).le⟩)).pi : ℝ)
    ((f (DoubleArrow.mkRight ⟨t.1.1, ha.trans t.1.2.1.le, t.1.2.2.trans_le hb⟩)).pi : ℝ)
  let hiV : S → ℝ := fun t ↦ max
    ((f (DoubleArrow.mkLeft ⟨t.1.1, ha.trans_lt t.1.2.1, (t.1.2.2.trans_le hb).le⟩)).pi : ℝ)
    ((f (DoubleArrow.mkRight ⟨t.1.1, ha.trans t.1.2.1.le, t.1.2.2.trans_le hb⟩)).pi : ℝ)
  have hrat : ∀ t : S, ∃ q : ℚ, loV t < q ∧ (q : ℝ) < hiV t := fun t ↦
    exists_rat_btwn (min_lt_max.mpr (Subtype.ext_iff.ne.mp t.2))
  choose q hq1 hq2 using hrat
  have hq_inj : Function.Injective q := fun t₁ t₂ heq ↦ by
    by_contra hne
    have hsep : ∀ {u v : S}, (u.1 : ℝ) < (v.1 : ℝ) → hiV u ≤ loV v ∨ hiV v ≤ loV u := by
      intro u v huv
      have hRL : DoubleArrow.mkRight ⟨u.1.1, ha.trans u.1.2.1.le, u.1.2.2.trans_le hb⟩ <
          DoubleArrow.mkLeft ⟨v.1.1, ha.trans_lt v.1.2.1, (v.1.2.2.trans_le hb).le⟩ := by
        refine DoubleArrow.lt_iff.mpr (.inl ?_); exact huv
      rcases hf with hm | ha_f
      · have h1 := pi_le_of_le (hm (hmemL u.1) (hmemR u.1) (hLR u.1)).le
        have h2 := pi_le_of_le (hm (hmemR u.1) (hmemL v.1) hRL).le
        have h3 := pi_le_of_le (hm (hmemL v.1) (hmemR v.1) (hLR v.1)).le
        exact .inl (max_le (le_min (h1.trans h2) (h1.trans (h2.trans h3)))
          (le_min h2 (h2.trans h3)))
      · have h1 := pi_le_of_le (ha_f (hmemL u.1) (hmemR u.1) (hLR u.1)).le
        have h2 := pi_le_of_le (ha_f (hmemR u.1) (hmemL v.1) hRL).le
        have h3 := pi_le_of_le (ha_f (hmemL v.1) (hmemR v.1) (hLR v.1)).le
        exact .inr (max_le (le_min (h2.trans h1) h2)
          (le_min (h3.trans (h2.trans h1)) (h3.trans h2)))
    have hdisj : ∀ {u v : S}, (u.1 : ℝ) < (v.1 : ℝ) → q u ≠ q v := fun {u v} huv hq ↦ by
      rcases hsep huv with h | h
      · have hlt : (q u : ℝ) < (q v : ℝ) := (hq2 u).trans_le (h.trans (hq1 v).le)
        rw [hq] at hlt; exact lt_irrefl _ hlt
      · have hlt : (q v : ℝ) < (q u : ℝ) := (hq2 v).trans_le (h.trans (hq1 u).le)
        rw [hq] at hlt; exact lt_irrefl _ hlt
    rcases lt_or_gt_of_ne (Subtype.ext_iff.ne.mp (Subtype.ext_iff.ne.mp hne)) with h12 | h21
    · exact hdisj h12 heq
    · exact hdisj h21 heq.symm
  exact (Function.Injective.countable hq_inj).to_set

private noncomputable def diagSimplex (m : ℕ) (x : DoubleArrow) : OrderedSimplex DoubleArrow m :=
  ⟨fun _ ↦ x, monotone_const⟩

private lemma continuous_diagSimplex (m : ℕ) : Continuous (diagSimplex m) :=
  (OrderedSimplex.isEmbedding_toFun (X := DoubleArrow) m).continuous_iff.mpr
    (continuous_pi fun _ ↦ continuous_id)

private lemma not_isGδ_image_diagSimplex {m : ℕ} (hm : 2 ≤ m)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ¬ IsGδ (diagSimplex m '' DoubleArrow.clopenInterval a b ha hab hb) := by
  intro hgδ
  set J := DoubleArrow.clopenInterval a b ha hab hb
  obtain ⟨U, hUopen, hUeq⟩ := isGδ_iff_eq_iInter_nat.mp hgδ
  have hcomp : IsCompact (diagSimplex m '' J) :=
    (DoubleArrow.isClopen_clopenInterval ha hab hb).1.isCompact.image (continuous_diagSimplex m)
  let i₀ : Fin m := ⟨0, by omega⟩
  have hcover : ∀ n : ℕ, ∃ (F : Finset DoubleArrow) (B : DoubleArrow → Fin m → ClopenSeg),
      (∀ x ∈ F, ∀ y : OrderedSimplex DoubleArrow m, (∀ j, y.toFun j ∈ (B x j).toSet) → y ∈ U n) ∧
      ∀ w ∈ J, ∃ x ∈ F, ∀ j, w ∈ (B x j).toSet := by
    intro n; classical
    obtain ⟨W, hWopen, hWpre⟩ := isOpen_induced_iff.mp (hUopen n)
    have hpt : ∀ w : DoubleArrow, ∃ B : Fin m → ClopenSeg,
        w ∈ J → (∀ j, w ∈ (B j).toSet) ∧ Set.pi Set.univ (fun j ↦ (B j).toSet) ⊆ W := by
      intro w
      by_cases hw : w ∈ J
      · have hwU : diagSimplex m w ∈ U n := (Set.mem_iInter.mp (hUeq ▸ ⟨w, hw, rfl⟩)) n
        rw [← hWpre] at hwU
        obtain ⟨B, hBmem, hBsub⟩ := exists_box_subset_of_mem_nhds (hWopen.mem_nhds hwU)
        exact ⟨B, fun _ ↦ ⟨hBmem, hBsub⟩⟩
      · exact ⟨fun _ ↦ ⟨0, 1, le_rfl, zero_lt_one, le_rfl⟩, fun h' ↦ absurd h' hw⟩
    choose B hBspec using hpt
    let Box : OrderedSimplex DoubleArrow m → Set (OrderedSimplex DoubleArrow m) := fun y ↦
      {z | ∀ j, z.toFun j ∈ (B (y.toFun i₀) j).toSet}
    have hBoxOpen : ∀ y ∈ diagSimplex m '' J, IsOpen (Box y) := fun y _ ↦ by
      have hpre : OrderedSimplex.toFun ⁻¹'
          (Set.pi Set.univ fun j ↦ (B (y.toFun i₀) j).toSet) = Box y := by
        ext z; simp [Box]
      rw [← hpre]
      exact (isOpen_set_pi Set.finite_univ fun j _ ↦ (B (y.toFun i₀) j).isClopen.2).preimage
        (OrderedSimplex.isEmbedding_toFun m).continuous
    obtain ⟨Fset, hFJ, hFfin, hFcov⟩ := hcomp.elim_finite_subcover_image hBoxOpen fun _ hy ↦ by
      rcases hy with ⟨w, hw, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨diagSimplex m w, ⟨w, hw, rfl⟩, fun j ↦ (hBspec w hw).1 j⟩
    let F : Finset DoubleArrow := hFfin.toFinset.image fun y ↦ y.toFun i₀
    refine ⟨F, B, ?_, ?_⟩
    · intro x hxF z hzB
      obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp hxF
      obtain ⟨w, hwJ, hw_eq⟩ := hFJ (hFfin.mem_toFinset.mp hyF)
      have hwi : y.toFun i₀ = w := by rw [← hw_eq]; rfl
      rw [← hWpre]
      exact (hBspec w hwJ).2 fun j _ ↦ by rw [← hwi]; exact hzB j
    · intro w hwJ'
      obtain ⟨y, hyFset, hyBox⟩ := Set.mem_iUnion₂.mp (hFcov ⟨w, hwJ', rfl⟩)
      refine ⟨y.toFun i₀, Finset.mem_image_of_mem _ (hFfin.mem_toFinset.mpr hyFset), fun j ↦ ?_⟩
      exact hyBox j
  choose F B hFU hFcov using hcover
  let E : Set ℝ := ({a, b} : Set ℝ) ∪
    ⋃ (n : ℕ), ⋃ x ∈ F n, ⋃ j : Fin m, {(B n x j).a, (B n x j).b}
  have hE_cnt : E.Countable := by
    refine (Set.toFinite _).countable.union (Set.countable_iUnion fun n ↦ ?_)
    refine (F n).countable_toSet.biUnion fun x _ ↦ ?_
    exact Set.countable_iUnion fun j ↦ (Set.toFinite _).countable
  have hex_t : ∃ t : ℝ, t ∈ Set.Ioo a b ∧ t ∉ E := by
    by_contra hall
    push Not at hall
    exact not_countable_Ioo_real hab (hE_cnt.mono hall)
  obtain ⟨t, ht, htE⟩ := hex_t
  have ht0 : 0 < t := ha.trans_lt ht.1
  have ht1 : t < 1 := ht.2.trans_le hb
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let pL : DoubleArrow := DoubleArrow.mkLeft ⟨t, ht0, ht1.le⟩
  let pR : DoubleArrow := DoubleArrow.mkRight ⟨t, ht0.le, ht1⟩
  have hpLR_lt : pL < pR := DoubleArrow.lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩)
  have hpL_J : pL ∈ J := ⟨mkRight_le_of_lt ht.1, le_mkLeft_of_lt ht.2⟩
  let z : OrderedSimplex DoubleArrow m :=
    { toFun := fun j ↦ if j = i₀ then pL else pR
      monotone' := fun j k hjk ↦ by
        dsimp only
        split_ifs with hj hk hk
        · exact le_rfl
        · exact hpLR_lt.le
        · exfalso; apply hj; ext
          have hj0 : j.1 ≤ k.1 := hjk
          have hk0 : k.1 = 0 := congrArg Fin.val hk
          omega
        · exact le_rfl }
  have hz_in : ∀ n : ℕ, z ∈ U n := by
    intro n
    obtain ⟨x, hxF, hxpL⟩ := hFcov n pL hpL_J
    refine hFU n x hxF z fun j ↦ ?_
    dsimp only [z]
    split_ifs with hj
    · exact hxpL j
    · have hlo_le : (B n x j).a ≤ t := pi_le_of_le (hxpL j).1
      have hhi_ge : t ≤ (B n x j).b := pi_le_of_le (hxpL j).2
      have hlo_ne : t ≠ (B n x j).a := fun heq ↦
        htE (Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨x, hxF,
          Set.mem_iUnion.mpr ⟨j, Or.inl heq⟩⟩⟩))
      have hhi_ne : t ≠ (B n x j).b := fun heq ↦
        htE (Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨x, hxF,
          Set.mem_iUnion.mpr ⟨j, Or.inr heq⟩⟩⟩))
      exact ⟨mkRight_le_of_lt (lt_of_le_of_ne hlo_le hlo_ne.symm),
        le_mkLeft_of_lt (lt_of_le_of_ne hhi_ge hhi_ne)⟩
  have hz_range : z ∈ diagSimplex m '' J := hUeq ▸ Set.mem_iInter.mpr hz_in
  obtain ⟨w, _, hwz⟩ := hz_range
  have h0 : z.toFun i₀ = w := congrArg (fun s : OrderedSimplex DoubleArrow m ↦ s.toFun i₀) hwz.symm
  have h1 : z.toFun i₁ = w := congrArg (fun s : OrderedSimplex DoubleArrow m ↦ s.toFun i₁) hwz.symm
  simp only [z, ↓reduceIte, hi_ne.symm] at h0 h1
  exact hpLR_lt.ne (h0.trans h1.symm)

private lemma isGδ_of_isClosed_doubleArrow {K : Set DoubleArrow} (hK : IsClosed K) : IsGδ K := by
  let K₀ : Set (Set.Icc (0 : ℝ) 1) := DoubleArrow.pi '' K
  have hK₀_closed : IsClosed K₀ :=
    (hK.isCompact.image DoubleArrow.continuous_pi).isClosed
  have hK₀_gδ : IsGδ K₀ := by
    let U : ℕ → Set (Set.Icc (0 : ℝ) 1) := fun n ↦
      {x | ∃ y ∈ K₀, |(x : ℝ) - (y : ℝ)| < 1 / ((n : ℝ) + 1)}
    have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨y, hyK, hxy⟩
      let δ : ℝ := 1 / ((n : ℝ) + 1) - |(x : ℝ) - (y : ℝ)|
      have hδ : 0 < δ := sub_pos.mpr hxy
      refine Filter.mem_of_superset
        (((isOpen_Ioo (a := (x : ℝ) - δ) (b := (x : ℝ) + δ)).preimage
          continuous_subtype_val).mem_nhds ⟨by linarith, by linarith⟩) fun z hz ↦ ⟨y, hyK, ?_⟩
      have hzx : |(z : ℝ) - (x : ℝ)| < δ := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have htri := abs_sub_le (z : ℝ) (x : ℝ) (y : ℝ)
      dsimp only [δ] at hzx; linarith
    have heq : K₀ = ⋂ n : ℕ, U n := by
      ext x
      simp only [Set.mem_iInter, U, Set.mem_ofPred_eq]
      refine ⟨fun hx n ↦ ⟨x, hx, by rw [sub_self, abs_zero]; positivity⟩, fun hx ↦ ?_⟩
      have hsub_cl : IsClosed ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) '' K₀) :=
        isClosed_Icc.isClosedEmbedding_subtypeVal.isClosedMap _ hK₀_closed
      have hx_cl : (x : ℝ) ∈ closure ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) '' K₀) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨y, hyK, hxy⟩ := hx n
        exact ⟨y, ⟨y, hyK, rfl⟩, by rw [Real.dist_eq]; exact hxy.trans hn⟩
      obtain ⟨y, hyK, hyx⟩ := hsub_cl.closure_eq ▸ hx_cl
      exact Subtype.ext hyx ▸ hyK
    rw [heq]
    exact IsGδ.iInter_of_isOpen hU_open
  let M : Set DoubleArrow := DoubleArrow.pi ⁻¹' K₀
  let D : Set DoubleArrow := M \ K
  have hD_info : ∀ x : D, ∃ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (q : ℚ),
      DoubleArrow.clopenInterval a b ha hab hb ⊆ Kᶜ ∧
      a < (q : ℝ) ∧ (q : ℝ) < b ∧
      (if x.1.side then (x.1.pi : ℝ) = a else (x.1.pi : ℝ) = b) := by
    intro x
    obtain ⟨a, b, ha, hab, hb, hxI, hsub⟩ :=
      exists_rat_clopenInterval_mem_subset hK.isOpen_compl x.2.2
    obtain ⟨y, hyK, hyx⟩ := x.2.1
    have hy_notI : y ∉ DoubleArrow.clopenInterval a b ha hab hb := fun hyI ↦ hsub hyI hyK
    obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
    refine ⟨a, b, ha, hab, hb, q, hsub, hqa, hqb, ?_⟩
    have hy_pi : (y.pi : ℝ) = (x.1.pi : ℝ) := congrArg Subtype.val hyx
    have hx_bounds : a ≤ (x.1.pi : ℝ) ∧ (x.1.pi : ℝ) ≤ b := ⟨pi_le_of_le hxI.1, pi_le_of_le hxI.2⟩
    cases hxs : x.1.side
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_contra hne_b
      have hy_lt : (y.pi : ℝ) < b := hy_pi ▸ lt_of_le_of_ne hx_bounds.2 hne_b
      have hy_gt : a < (y.pi : ℝ) := by
        rw [hy_pi]; refine lt_of_le_of_ne hx_bounds.1 fun heq_a ↦ ?_
        rcases DoubleArrow.le_iff.mp hxI.1 with h1 | ⟨_, hs1⟩
        · have : a < (x.1.pi : ℝ) := h1; linarith
        · change true ≤ x.1.side at hs1; rw [hxs] at hs1; exact absurd hs1 (by decide)
      exact hy_notI ⟨mkRight_le_of_lt hy_gt, le_mkLeft_of_lt hy_lt⟩
    · simp only [↓reduceIte]
      by_contra hne_a
      have hy_gt : a < (y.pi : ℝ) := hy_pi ▸ lt_of_le_of_ne hx_bounds.1 (Ne.symm hne_a)
      have hy_lt : (y.pi : ℝ) < b := by
        rw [hy_pi]; refine lt_of_le_of_ne hx_bounds.2 fun heq_b ↦ ?_
        rcases DoubleArrow.le_iff.mp hxI.2 with h1 | ⟨_, hs2⟩
        · have : (x.1.pi : ℝ) < b := h1; linarith
        · change x.1.side ≤ false at hs2; rw [hxs] at hs2; exact absurd hs2 (by decide)
      exact hy_notI ⟨mkRight_le_of_lt hy_gt, le_mkLeft_of_lt hy_lt⟩
  choose a_of b_of ha_of hab_of hb_of q_of hsub_of hqa_of hqb_of hside_of using hD_info
  have hD_cnt : D.Countable := by
    refine Set.countable_coe_iff.mp (Function.Injective.countable
      (f := fun x : D ↦ (x.1.side, q_of x)) ?_)
    intro x₁ x₂ heq
    have hside_eq : x₁.1.side = x₂.1.side := (Prod.mk.injEq _ _ _ _).mp heq |>.1
    have hq_eq : (q_of x₁ : ℝ) = (q_of x₂ : ℝ) :=
      congrArg Rat.cast ((Prod.mk.injEq _ _ _ _).mp heq |>.2)
    have hnotK₀ : ∀ x : D, ∀ s ∈ Set.Ioo (a_of x) (b_of x), ¬ ∃ z ∈ K, (z.pi : ℝ) = s :=
      fun x s hs ⟨z, hzK, hzs⟩ ↦
        hsub_of x ⟨mkRight_le_of_lt (hzs.symm ▸ hs.1), le_mkLeft_of_lt (hzs.symm ▸ hs.2)⟩ hzK
    have hpi_eq : (x₁.1.pi : ℝ) = (x₂.1.pi : ℝ) := by
      by_contra hne
      obtain ⟨z₁, hz₁K, hz₁pi⟩ := x₁.2.1; obtain ⟨z₂, hz₂K, hz₂pi⟩ := x₂.2.1
      cases hs1 : x₁.1.side
      · have hs2 : x₂.1.side = false := hside_eq.symm.trans hs1
        have hb1 : (x₁.1.pi : ℝ) = b_of x₁ := by simpa [hs1] using hside_of x₁
        have hb2 : (x₂.1.pi : ℝ) = b_of x₂ := by simpa [hs2] using hside_of x₂
        rcases lt_or_gt_of_ne hne with h12 | h21
        · exact hnotK₀ x₂ (x₁.1.pi : ℝ)
            ⟨(hqa_of x₂).trans (hq_eq ▸ (hqb_of x₁).trans_eq hb1.symm), hb2 ▸ h12⟩
            ⟨z₁, hz₁K, congrArg Subtype.val hz₁pi⟩
        · exact hnotK₀ x₁ (x₂.1.pi : ℝ)
            ⟨(hqa_of x₁).trans (hq_eq.symm ▸ (hqb_of x₂).trans_eq hb2.symm), hb1 ▸ h21⟩
            ⟨z₂, hz₂K, congrArg Subtype.val hz₂pi⟩
      · have hs2 : x₂.1.side = true := hside_eq.symm.trans hs1
        have ha1 : (x₁.1.pi : ℝ) = a_of x₁ := by simpa [hs1] using hside_of x₁
        have ha2 : (x₂.1.pi : ℝ) = a_of x₂ := by simpa [hs2] using hside_of x₂
        rcases lt_or_gt_of_ne hne with h12 | h21
        · exact hnotK₀ x₁ (x₂.1.pi : ℝ)
            ⟨ha1 ▸ h12, ha2.trans_lt ((hqa_of x₂).trans (hq_eq ▸ hqb_of x₁))⟩
            ⟨z₂, hz₂K, congrArg Subtype.val hz₂pi⟩
        · exact hnotK₀ x₂ (x₁.1.pi : ℝ)
            ⟨ha2 ▸ h21, ha1.trans_lt ((hqa_of x₁).trans (hq_eq.symm ▸ hqb_of x₂))⟩
            ⟨z₁, hz₁K, congrArg Subtype.val hz₁pi⟩
    exact Subtype.ext (DoubleArrow.ext_pi_side (Subtype.ext hpi_eq) hside_eq)
  have hK_eq : K = M ∩ Dᶜ := by
    ext x
    simp only [M, D, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun hxK ↦ ⟨⟨x, hxK, rfl⟩, fun _ ↦ hxK⟩, fun ⟨hxM, hMK⟩ ↦ hMK hxM⟩
  rw [hK_eq]
  exact (hK₀_gδ.preimage DoubleArrow.continuous_pi).inter hD_cnt.isGδ_compl

private lemma not_isGδ_image_of_homeomorph {m : ℕ} (hm : 2 ≤ m)
    (e : FiniteSubsets DoubleArrow m ≃ₜ (Fin m → DoubleArrow))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ¬ IsGδ ((fun x ↦ e (orderedSimplexToFiniteSubsets (le_trans (by decide : 1 ≤ 2) hm)
      (diagSimplex m x))) '' DoubleArrow.clopenInterval a b ha hab hb) := by
  intro hgδ
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm
  let ρ := orderedSimplexToFiniteSubsets (X := DoubleArrow) hm1
  set J := DoubleArrow.clopenInterval a b ha hab hb
  have hpre_e : e ⁻¹' ((fun x ↦ e (ρ (diagSimplex m x))) '' J) =
      ρ '' (diagSimplex m '' J) := by
    ext A
    simp only [Set.mem_preimage, Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨x, hx, hA⟩ ↦ ⟨x, hx, e.injective hA⟩, fun ⟨x, hx, hA⟩ ↦ ⟨x, hx, congrArg e hA⟩⟩
  have hpre_ρ : ρ ⁻¹' (ρ '' (diagSimplex m '' J)) = diagSimplex m '' J := by
    ext y
    refine ⟨?_, fun hy ↦ Set.mem_image_of_mem ρ hy⟩
    rintro ⟨_, ⟨x, hxJ, rfl⟩, hyρ⟩
    have hset : Set.range y.toFun = Set.range (diagSimplex m x).toFun :=
      (congrArg SetLike.coe hyρ).symm
    have hy_eq : y = diagSimplex m x := by
      refine OrderedSimplex.ext (funext fun j ↦ ?_)
      have hj : y.toFun j ∈ Set.range (diagSimplex m x).toFun := hset ▸ Set.mem_range_self j
      rcases hj with ⟨_, rfl⟩; rfl
    exact ⟨x, hxJ, hy_eq.symm⟩
  have hgδ_diag : IsGδ (diagSimplex m '' J) := by
    rw [← hpre_ρ]
    refine IsGδ.preimage (continuous_orderedSimplexToFiniteSubsets hm1) ?_
    rw [← hpre_e]
    exact hgδ.preimage e.continuous
  exact not_isGδ_image_diagSimplex hm ha hab hb hgδ_diag

private lemma exists_two_strictMono_coords {m : ℕ} (hm : 2 ≤ m)
    (e : FiniteSubsets DoubleArrow m ≃ₜ (Fin m → DoubleArrow)) :
    ∃ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (i₀ i₁ : Fin m),
      i₀ ≠ i₁ ∧
      (StrictMonoOn (fun x ↦ e (orderedSimplexToFiniteSubsets (le_trans (by decide : 1 ≤ 2) hm)
          (diagSimplex m x)) i₀) (DoubleArrow.clopenInterval a b ha hab hb) ∨
        StrictAntiOn (fun x ↦ e (orderedSimplexToFiniteSubsets (le_trans (by decide : 1 ≤ 2) hm)
          (diagSimplex m x)) i₀) (DoubleArrow.clopenInterval a b ha hab hb)) ∧
      (StrictMonoOn (fun x ↦ e (orderedSimplexToFiniteSubsets (le_trans (by decide : 1 ≤ 2) hm)
          (diagSimplex m x)) i₁) (DoubleArrow.clopenInterval a b ha hab hb) ∨
        StrictAntiOn (fun x ↦ e (orderedSimplexToFiniteSubsets (le_trans (by decide : 1 ≤ 2) hm)
          (diagSimplex m x)) i₁) (DoubleArrow.clopenInterval a b ha hab hb)) := by
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm
  let α : DoubleArrow → (Fin m → DoubleArrow) := fun x ↦
    e (orderedSimplexToFiniteSubsets hm1 (diagSimplex m x))
  have hα_cont : Continuous α := e.continuous.comp
    ((continuous_orderedSimplexToFiniteSubsets hm1).comp (continuous_diagSimplex m))
  have hα_inj : Function.Injective α := fun x y hxy ↦ by
    have hset : Set.range (diagSimplex m x).toFun = Set.range (diagSimplex m y).toFun :=
      congrArg SetLike.coe (e.injective hxy)
    have hx : x ∈ Set.range (diagSimplex m y).toFun := hset ▸ ⟨⟨0, hm1⟩, rfl⟩
    rcases hx with ⟨_, rfl⟩; rfl
  have hstep : ∀ k ≤ m, ∃ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1),
      ∀ j : Fin m, j.1 < k →
        (∃ c : DoubleArrow, ∀ x ∈ DoubleArrow.clopenInterval a b ha hab hb, α x j = c) ∨
        StrictMonoOn (fun x ↦ α x j) (DoubleArrow.clopenInterval a b ha hab hb) ∨
        StrictAntiOn (fun x ↦ α x j) (DoubleArrow.clopenInterval a b ha hab hb) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨0, 1, le_rfl, zero_lt_one, le_rfl, fun j hj ↦ by omega⟩
    | succ k ih =>
      intro hkm
      obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hprop₁⟩ := ih (Nat.le_of_succ_le hkm)
      let jk : Fin m := ⟨k, hkm⟩
      obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, hsub₂, hprop₂⟩ :=
        exists_clopenInterval_const_or_strictMono (fun x ↦ α x jk)
          ((continuous_apply jk).comp hα_cont) ha₁ hab₁ hb₁
      refine ⟨a₂, b₂, ha₂, hab₂, hb₂, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rcases hprop₁ j hlt with ⟨c, hc⟩ | hsm | hsa
        · exact Or.inl ⟨c, fun x hx ↦ hc x (hsub₂ hx)⟩
        · exact Or.inr (Or.inl (hsm.mono hsub₂))
        · exact Or.inr (Or.inr (hsa.mono hsub₂))
      · have hj_eq : j = jk := Fin.ext heq; subst hj_eq; exact hprop₂
  obtain ⟨a, b, ha, hab, hb, hcoord⟩ := hstep m le_rfl
  set J := DoubleArrow.clopenInterval a b ha hab hb
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m,
      StrictMonoOn (fun x ↦ α x i₀) J ∨ StrictAntiOn (fun x ↦ α x i₀) J := by
    by_contra hall_const; push Not at hall_const
    choose c hc using fun j : Fin m ↦ (hcoord j j.2).resolve_right (not_or.mpr (hall_const j))
    let pL := DoubleArrow.mkRight ⟨a, ha, hab.trans_le hb⟩
    let pR := DoubleArrow.mkLeft ⟨b, ha.trans_lt hab, hb⟩
    have hpL : pL ∈ J := Set.left_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft ha hab hb).le
    have hpR : pR ∈ J := Set.right_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft ha hab hb).le
    exact (DoubleArrow.mkRight_lt_mkLeft ha hab hb).ne
      (hα_inj (funext fun j ↦ (hc j pL hpL).trans (hc j pR hpR).symm))
  obtain ⟨i₁, hi₁_ne, hi₁⟩ : ∃ i₁ : Fin m, i₁ ≠ i₀ ∧
      (StrictMonoOn (fun x ↦ α x i₁) J ∨ StrictAntiOn (fun x ↦ α x i₁) J) := by
    by_contra hall_other_const; push Not at hall_other_const
    choose c hc using fun j : {j : Fin m // j ≠ i₀} ↦
      (hcoord j.1 j.1.2).resolve_right (not_or.mpr (hall_other_const j.1 j.2))
    let I₀ : Set DoubleArrow := (fun x ↦ α x i₀) '' J
    have hI₀_closed : IsClosed I₀ :=
      ((DoubleArrow.isClopen_clopenInterval ha hab hb).1.isCompact.image
        ((continuous_apply i₀).comp hα_cont)).isClosed
    have himg_eq : α '' J =
        ((fun y : Fin m → DoubleArrow ↦ y i₀) ⁻¹' I₀) ∩
        ⋂ (j : {j : Fin m // j ≠ i₀}), (fun y : Fin m → DoubleArrow ↦ y j.1) ⁻¹' {c j} := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hxJ, rfl⟩; exact ⟨⟨x, hxJ, rfl⟩, fun j ↦ hc j x hxJ⟩
      · rintro ⟨⟨x, hxJ, hxi₀⟩, hrest⟩
        refine ⟨x, hxJ, funext fun j ↦ ?_⟩
        by_cases hj : j = i₀
        · subst hj; exact hxi₀
        · exact (hc ⟨j, hj⟩ x hxJ).trans (hrest ⟨j, hj⟩).symm
    exact not_isGδ_image_of_homeomorph hm e ha hab hb
      (himg_eq ▸ ((isGδ_of_isClosed_doubleArrow hI₀_closed).preimage (continuous_apply i₀)).inter
        (IsGδ.iInter fun j ↦ (IsGδ.singleton (c j)).preimage (continuous_apply j.1)))
  exact ⟨a, b, ha, hab, hb, i₀, i₁, hi₁_ne.symm, hi₀, hi₁⟩

private lemma exists_subseq_of_frequently {P : ℕ → Prop} (hfreq : ∃ᶠ k in atTop, P k)
    (hnext : ∀ n₀ : ℕ, P n₀ → ∃ n₁ : ℕ, n₀ < n₁ ∧ P n₁) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ k : ℕ, P (χ k) := by
  classical
  let h0 := Filter.frequently_atTop.mp hfreq 0
  let χ : ℕ → ℕ := Nat.rec h0.choose fun _ n₀ ↦ if h : P n₀ then (hnext n₀ h).choose else n₀
  have hχ : ∀ k : ℕ, P (χ k) ∧ χ k < χ (k + 1) := by
    intro k
    induction k with
    | zero =>
      have hp0 : P (χ 0) := h0.choose_spec.2
      have hs0 : χ (0 + 1) = (hnext (χ 0) hp0).choose := by
        change (if h : P (χ 0) then (hnext (χ 0) h).choose else χ 0) = _
        simp only [hp0, ↓reduceDIte]
      rw [hs0]; exact ⟨hp0, (hnext (χ 0) hp0).choose_spec.1⟩
    | succ k ih =>
      have hpk1 : P (χ (k + 1)) := by
        have heq1 : χ (k + 1) = (hnext (χ k) ih.1).choose := by
          change (if h : P (χ k) then (hnext (χ k) h).choose else χ k) = _
          simp only [ih.1, ↓reduceDIte]
        rw [heq1]; exact (hnext (χ k) ih.1).choose_spec.2
      have hs1 : χ (k + 2) = (hnext (χ (k + 1)) hpk1).choose := by
        change (if h : P (χ (k + 1)) then (hnext (χ (k + 1)) h).choose else χ (k + 1)) = _
        simp only [hpk1, ↓reduceDIte]
      rw [hs1]; exact ⟨hpk1, (hnext (χ (k + 1)) hpk1).choose_spec.1⟩
  exact ⟨χ, strictMono_nat_of_lt_succ fun k ↦ (hχ k).2, fun k ↦ (hχ k).1⟩

private lemma exists_monotone_tendsto_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (u : ℕ → ℝ) (hu_inj : Function.Injective u) (hu_mem : ∀ k, u k ∈ Set.Ioo a b) :
    ∃ (ψ : ℕ → ℕ) (pStar : DoubleArrow),
      Tendsto (fun k ↦ DoubleArrow.mkLeft
        ⟨u (ψ k), ha.trans_lt (hu_mem (ψ k)).1, ((hu_mem (ψ k)).2.trans_le hb).le⟩)
        atTop (𝓝 pStar) ∧
      Tendsto (fun k ↦ DoubleArrow.mkRight
        ⟨u (ψ k), ha.trans (hu_mem (ψ k)).1.le, (hu_mem (ψ k)).2.trans_le hb⟩)
        atTop (𝓝 pStar) := by
  obtain ⟨tStar, htStar_mem, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun k ↦ ⟨(hu_mem k).1.le, (hu_mem k).2.le⟩)
  let v : ℕ → ℝ := u ∘ φ
  have hv_inj : Function.Injective v := hu_inj.comp hφ_mono.injective
  by_cases hfreq_lt : ∃ᶠ k in atTop, v k < tStar
  · obtain ⟨χ, hχ_mono, hχ_lt⟩ := exists_subseq_of_frequently hfreq_lt fun n₀ _ ↦
      let ⟨n₁, hn₁, hvn₁⟩ := Filter.frequently_atTop.mp hfreq_lt (n₀ + 1)
      ⟨n₁, Nat.lt_of_succ_le hn₁, hvn₁⟩
    let ψ : ℕ → ℕ := φ ∘ χ
    let pStar := DoubleArrow.mkLeft
      ⟨tStar, (ha.trans_lt (hu_mem (ψ 0)).1).trans (hχ_lt 0), htStar_mem.2.trans hb⟩
    have hlim_sub : Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 tStar) := hφ_lim.comp hχ_mono.tendsto_atTop
    have hconv : ∀ (g : ℕ → DoubleArrow), (∀ k, (g k).pi.1 = u (ψ k)) →
        Tendsto g atTop (𝓝 pStar) := fun g hg ↦
      tendsto_order.mpr ⟨fun w hw ↦ by
        have hwpi : (w.pi : ℝ) < tStar := by
          rcases DoubleArrow.lt_iff.mp hw with h1 | ⟨_, hs⟩
          · exact h1
          · cases hws : w.side <;> rw [hws] at hs <;> cases hs
        filter_upwards [hlim_sub.eventually (Ioi_mem_nhds hwpi)] with k hk
        exact DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ((hg k).symm ▸ hk))),
        fun w hw ↦ Eventually.of_forall fun k ↦ lt_trans
          (DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ((hg k).symm ▸ hχ_lt k)))) hw⟩
    exact ⟨ψ, pStar, hconv _ fun _ ↦ rfl, hconv _ fun _ ↦ rfl⟩
  · rw [Filter.not_frequently] at hfreq_lt
    have hfreq_gt : ∃ᶠ k in atTop, tStar < v k := by
      rw [Filter.frequently_atTop]; intro N
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hfreq_lt
      let K := max N M
      by_cases heq : v K = tStar
      · refine ⟨K + 1, le_trans (le_max_left N M) (Nat.le_succ K), ?_⟩
        have hge := not_lt.mp (hM (K + 1) (le_trans (le_max_right N M) (Nat.le_succ K)))
        exact lt_of_le_of_ne hge fun h ↦ by
          have : K + 1 = K := hv_inj (h.symm.trans heq.symm); omega
      · exact ⟨K, le_max_left N M,
          lt_of_le_of_ne (not_lt.mp (hM K (le_max_right N M))) (Ne.symm heq)⟩
    obtain ⟨χ, hχ_mono, hχ_gt⟩ := exists_subseq_of_frequently hfreq_gt fun n₀ _ ↦
      let ⟨n₁, hn₁, hvn₁⟩ := Filter.frequently_atTop.mp hfreq_gt (n₀ + 1)
      ⟨n₁, Nat.lt_of_succ_le hn₁, hvn₁⟩
    let ψ : ℕ → ℕ := φ ∘ χ
    let pStar := DoubleArrow.mkRight
      ⟨tStar, ha.trans htStar_mem.1, (hχ_gt 0).trans ((hu_mem (ψ 0)).2.trans_le hb)⟩
    have hlim_sub : Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 tStar) := hφ_lim.comp hχ_mono.tendsto_atTop
    have hconv : ∀ (g : ℕ → DoubleArrow), (∀ k, (g k).pi.1 = u (ψ k)) →
        Tendsto g atTop (𝓝 pStar) := fun g hg ↦
      tendsto_order.mpr ⟨fun w hw ↦ Eventually.of_forall fun k ↦ hw.trans
        (DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ((hg k).symm ▸ hχ_gt k)))),
        fun w hw ↦ by
        have hwpi : tStar < (w.pi : ℝ) := by
          rcases DoubleArrow.lt_iff.mp hw with h1 | ⟨_, hs⟩
          · exact h1
          · cases hws : w.side <;> rw [hws] at hs <;> cases hs
        filter_upwards [hlim_sub.eventually (Iio_mem_nhds hwpi)] with k hk
        exact DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ((hg k).symm ▸ hk)))⟩
    exact ⟨ψ, pStar, hconv _ fun _ ↦ rfl, hconv _ fun _ ↦ rfl⟩

private lemma isClosed_subset_finiteSubsets_of_isClopen {m : ℕ} {I : Set DoubleArrow}
    (hI : IsClopen I) :
    IsClosed {F : FiniteSubsets DoubleArrow m | (F : Set DoubleArrow) ⊆ I} := by
  have hcompl : ({F : FiniteSubsets DoubleArrow m | (F : Set DoubleArrow) ⊆ I})ᶜ =
      FiniteSubsets.vietorisBasic (n := m) ![Set.univ, Iᶜ] := by
    ext F
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, FiniteSubsets.mem_vietorisBasic_iff,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨fun hnsub ↦ ?_, fun ⟨_, _, ⟨z, hzF, hzI⟩⟩ hsub ↦ hzI (hsub hzF)⟩
    obtain ⟨z, hzF, hzI⟩ := Set.not_subset.mp hnsub
    exact ⟨fun _ _ ↦ Set.mem_iUnion.mpr ⟨0, trivial⟩, ⟨z, hzF, trivial⟩, ⟨z, hzF, hzI⟩⟩
  rw [← isOpen_compl_iff, hcompl]
  exact FiniteSubsets.isOpen_vietorisBasic fun j ↦ by
    fin_cases j; exacts [isOpen_univ, hI.1.isOpen_compl]

private lemma isClosed_inter_nonempty_finiteSubsets_of_isClopen {m : ℕ} {I : Set DoubleArrow}
    (hI : IsClopen I) :
    IsClosed {F : FiniteSubsets DoubleArrow m | ((F : Set DoubleArrow) ∩ I).Nonempty} := by
  have hcompl : ({F : FiniteSubsets DoubleArrow m | ((F : Set DoubleArrow) ∩ I).Nonempty})ᶜ =
      FiniteSubsets.vietorisBasic (n := m) (fun _ : Fin 1 ↦ Iᶜ) := by
    ext F
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, FiniteSubsets.mem_vietorisBasic_iff]
    refine ⟨fun hnot ↦ ?_, fun ⟨hsub, _⟩ ⟨z, hzF, hzI⟩ ↦ (by simpa using hsub hzF : z ∈ Iᶜ) hzI⟩
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    refine ⟨fun z hzF ↦ Set.mem_iUnion.mpr ⟨0, fun hzI ↦ ?_⟩, fun _ ↦ ?_⟩
    · have hmem : z ∈ (F : Set DoubleArrow) ∩ I := ⟨hzF, hzI⟩; rw [hnot] at hmem; cases hmem
    · obtain ⟨z, hzF⟩ := F.nonempty
      refine ⟨z, hzF, fun hzI ↦ ?_⟩
      have hmem : z ∈ (F : Set DoubleArrow) ∩ I := ⟨hzF, hzI⟩; rw [hnot] at hmem; cases hmem
  rw [← isOpen_compl_iff, hcompl]
  exact FiniteSubsets.isOpen_vietorisBasic fun _ ↦ hI.1.isOpen_compl

/-- `Theorem 1.3` / `Theorem 3.4` (`main.tex` lines 103–105, 286–307): for every $m \ge 2$,
the symmetric product $\mathcal{F}_m(\mathbb{A})$ is not topologically homogeneous. -/
theorem theorem_3_4_not_homogeneous {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsTopologicallyHomogeneous (FiniteSubsets DoubleArrow m) := by
  intro hhom
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm
  obtain ⟨e⟩ := lemma_3_3_homeomorph_of_homogeneous hm1 hhom
  obtain ⟨a, b, ha, hab, hb, i₀, i₁, hi_ne, hmono₀, hmono₁⟩ :=
    exists_two_strictMono_coords hm e
  let α : DoubleArrow → (Fin m → DoubleArrow) := fun x ↦
    e (orderedSimplexToFiniteSubsets hm1 (diagSimplex m x))
  have hα_cont : Continuous α := e.continuous.comp
    ((continuous_orderedSimplexToFiniteSubsets hm1).comp (continuous_diagSimplex m))
  set J := DoubleArrow.clopenInterval a b ha hab hb
  let ptL : Set.Ioo a b → DoubleArrow := fun t ↦
    DoubleArrow.mkLeft ⟨t.1, ha.trans_lt t.2.1, (t.2.2.trans_le hb).le⟩
  let ptR : Set.Ioo a b → DoubleArrow := fun t ↦
    DoubleArrow.mkRight ⟨t.1, ha.trans t.2.1.le, t.2.2.trans_le hb⟩
  have hptL_J : ∀ t : Set.Ioo a b, ptL t ∈ J := fun t ↦
    ⟨mkRight_le_of_lt t.2.1, le_mkLeft_of_lt t.2.2⟩
  have hptR_J : ∀ t : Set.Ioo a b, ptR t ∈ J := fun t ↦
    ⟨mkRight_le_of_lt t.2.1, le_mkLeft_of_lt t.2.2⟩
  have hptLR_ne : ∀ t : Set.Ioo a b, ptL t ≠ ptR t := fun _ h ↦ by
    have hs := congrArg DoubleArrow.side h; simp [ptL, ptR] at hs
  let C₀ : Set (Set.Ioo a b) := {t : Set.Ioo a b | (α (ptL t) i₀).pi ≠ (α (ptR t) i₀).pi}
  let C₁ : Set (Set.Ioo a b) := {t : Set.Ioo a b | (α (ptL t) i₁).pi ≠ (α (ptR t) i₁).pi}
  have hC₀_cnt : C₀.Countable := claim_3_4_countable_fiber_jump ha hab hb (fun x ↦ α x i₀) hmono₀
  have hC₁_cnt : C₁.Countable := claim_3_4_countable_fiber_jump ha hab hb (fun x ↦ α x i₁) hmono₁
  let A : Set (Set.Ioo a b) := (C₀ ∪ C₁)ᶜ
  have hA_ncnt : ¬ A.Countable := fun hAcnt ↦
    not_countable_Ioo_real hab (Set.countable_univ_iff.mp
      ((Set.union_compl_self (C₀ ∪ C₁)) ▸ (hC₀_cnt.union hC₁_cnt).union hAcnt))
  let P_minus : Set.Ioo a b → (Fin m → DoubleArrow) := fun t ↦ α (ptL t)
  let P_plus : Set.Ioo a b → (Fin m → DoubleArrow) := fun t ↦
    Function.update (α (ptL t)) i₀ (α (ptR t) i₀)
  let R_plus : Set.Ioo a b → (Fin m → DoubleArrow) := fun t ↦
    Function.update (α (ptL t)) i₁ (α (ptR t) i₁)
  let Q_plus : Set.Ioo a b → (Fin m → DoubleArrow) := fun t ↦ α (ptR t)
  have h_esymm_diag : ∀ x : DoubleArrow, (e.symm (α x) : Set DoubleArrow) = {x} := fun x ↦ by
    rw [e.symm_apply_apply, coe_orderedSimplexToFiniteSubsets]
    ext z; refine ⟨?_, fun hz ↦ ⟨⟨0, hm1⟩, hz.symm⟩⟩; rintro ⟨_, rfl⟩; rfl
  have h_four_ne : ∀ t : Set.Ioo a b,
      P_minus t ≠ P_plus t ∧ P_minus t ≠ R_plus t ∧ P_minus t ≠ Q_plus t ∧
      P_plus t ≠ R_plus t ∧ P_plus t ≠ Q_plus t ∧ R_plus t ≠ Q_plus t := by
    intro t
    have hi₀_ne : α (ptL t) i₀ ≠ α (ptR t) i₀ := fun h ↦
      hptLR_ne t ((hmono₀.elim StrictMonoOn.injOn StrictAntiOn.injOn) (hptL_J t) (hptR_J t) h)
    have hi₁_ne : α (ptL t) i₁ ≠ α (ptR t) i₁ := fun h ↦
      hptLR_ne t ((hmono₁.elim StrictMonoOn.injOn StrictAntiOn.injOn) (hptL_J t) (hptR_J t) h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hi₀_ne (by simpa [P_minus, P_plus] using congrArg (fun f ↦ f i₀) h)
    · intro h; exact hi₁_ne (by simpa [P_minus, R_plus] using congrArg (fun f ↦ f i₁) h)
    · intro h; exact hi₀_ne (congrArg (fun f ↦ f i₀) h)
    · intro h; have h0 := congrArg (fun f ↦ f i₀) h
      simp only [P_plus, R_plus, Function.update_self, Function.update_of_ne hi_ne] at h0
      exact hi₀_ne.symm h0
    · intro h; have h1 := congrArg (fun f ↦ f i₁) h
      simp only [P_plus, Q_plus, Function.update_of_ne hi_ne.symm] at h1; exact hi₁_ne h1
    · intro h; have h0 := congrArg (fun f ↦ f i₀) h
      simp only [R_plus, Q_plus, Function.update_of_ne hi_ne] at h0; exact hi₀_ne h0
  have hex_z : ∀ t : A, ∃ (b_case : Bool) (z : DoubleArrow),
      z ∈ (e.symm (if b_case then R_plus t.1 else P_plus t.1) : Set DoubleArrow) ∧
      (z.pi : ℝ) ≠ t.1.1 := by
    intro t
    have hnot_both : ¬ ((e.symm (P_plus t.1) : Set DoubleArrow) ⊆ {ptL t.1, ptR t.1} ∧
        (e.symm (R_plus t.1) : Set DoubleArrow) ⊆ {ptL t.1, ptR t.1}) := by
      rintro ⟨hP_sub, hR_sub⟩
      obtain ⟨h1, h2, _, h4, h5, h6⟩ := h_four_ne t.1
      have h_eq_pair : ∀ (W : Fin m → DoubleArrow),
          W ≠ P_minus t.1 → W ≠ Q_plus t.1 →
          (e.symm W : Set DoubleArrow) ⊆ {ptL t.1, ptR t.1} →
          (e.symm W : Set DoubleArrow) = {ptL t.1, ptR t.1} := by
        intro W hWP hWQ hWsub
        have hnot_sub_singleton : ∀ {p : DoubleArrow},
            W ≠ α p → ¬ ((e.symm W : Set DoubleArrow) ⊆ {p}) := fun {p} hWp hsubp ↦ by
          obtain ⟨w, hw⟩ := (e.symm W).nonempty
          have heq : (e.symm W : Set DoubleArrow) = {p} :=
            Set.Subset.antisymm hsubp (Set.singleton_subset_iff.mpr
              ((Set.mem_singleton_iff.mp (hsubp hw)) ▸ hw))
          exact hWp (e.symm.injective (FiniteSubsets.ext (heq.trans (h_esymm_diag p).symm)))
        apply Set.Subset.antisymm hWsub
        rintro z (rfl | rfl)
        · by_contra hnotL
          exact hnot_sub_singleton hWQ fun w hw ↦
            (hWsub hw).elim (fun hL ↦ absurd (hL ▸ hw) hnotL) id
        · by_contra hnotR
          exact hnot_sub_singleton hWP fun w hw ↦
            (hWsub hw).elim id (fun hR ↦ absurd (hR ▸ hw) hnotR)
      exact h4 (e.symm.injective (FiniteSubsets.ext
        ((h_eq_pair (P_plus t.1) h1.symm h5 hP_sub).trans
          (h_eq_pair (R_plus t.1) h2.symm h6 hR_sub).symm)))
    have extract_of_nsub : ∀ (W : Fin m → DoubleArrow),
        ¬ ((e.symm W : Set DoubleArrow) ⊆ {ptL t.1, ptR t.1}) →
        ∃ z ∈ (e.symm W : Set DoubleArrow), (z.pi : ℝ) ≠ t.1.1 := by
      intro W hnsub
      obtain ⟨z, hzW, hz_not⟩ := Set.not_subset.mp hnsub
      refine ⟨z, hzW, fun hpi ↦ hz_not ?_⟩
      have hpi_eq : z.pi = ⟨t.1.1, ha.trans t.1.2.1.le, (t.1.2.2.trans_le hb).le⟩ := Subtype.ext hpi
      cases hzs : z.side
      · exact Or.inl (DoubleArrow.ext_pi_side hpi_eq hzs)
      · exact Or.inr (DoubleArrow.ext_pi_side hpi_eq hzs)
    by_cases hP_sub : (e.symm (P_plus t.1) : Set DoubleArrow) ⊆ {ptL t.1, ptR t.1}
    · obtain ⟨z, hzW, hz_ne⟩ := extract_of_nsub (R_plus t.1) fun hR ↦ hnot_both ⟨hP_sub, hR⟩
      exact ⟨true, z, hzW, hz_ne⟩
    · obtain ⟨z, hzW, hz_ne⟩ := extract_of_nsub (P_plus t.1) hP_sub
      exact ⟨false, z, hzW, hz_ne⟩
  choose b_case z_of hz_mem hz_pi_ne using hex_z
  have hex_rat : ∀ t : A, ∃ (b_side : Bool) (q : ℚ),
      if b_side then t.1.1 < (q : ℝ) ∧ (q : ℝ) < ((z_of t).pi : ℝ)
      else ((z_of t).pi : ℝ) < (q : ℝ) ∧ (q : ℝ) < t.1.1 := fun t ↦ by
    rcases lt_or_gt_of_ne (hz_pi_ne t) with hlt | hgt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt; exact ⟨false, q, hq1, hq2⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt; exact ⟨true, q, hq1, hq2⟩
  choose b_side q_of hq_btwn using hex_rat
  let κ : A → Bool × Bool × ℚ := fun t ↦ (b_case t, b_side t, q_of t)
  have hex_fiber : ∃ p : Bool × Bool × ℚ, ¬ (κ ⁻¹' {p}).Countable := by
    by_contra hall_cnt; push Not at hall_cnt
    have huniv_A : (Set.univ : Set A) = ⋃ p : Bool × Bool × ℚ, κ ⁻¹' {p} := by ext t; simp
    exact hA_ncnt (Set.countable_coe_iff.mp
      (Set.countable_univ_iff.mp (huniv_A ▸ Set.countable_iUnion hall_cnt)))
  obtain ⟨⟨b_case₀, b_side₀, q₀⟩, hB_ncnt⟩ := hex_fiber
  let B : Set A := κ ⁻¹' {(b_case₀, b_side₀, q₀)}
  have hB_inf : B.Infinite := fun hfin ↦ hB_ncnt hfin.countable
  have hB_fiber : ∀ t ∈ B, b_case t = b_case₀ ∧ b_side t = b_side₀ ∧ q_of t = q₀ := by
    intro t htB
    have hmem : κ t ∈ ({(b_case₀, b_side₀, q₀)} : Set (Bool × Bool × ℚ)) := htB
    rw [Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq] at hmem
    exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩
  obtain ⟨t₀, ht₀B⟩ := hB_inf.nonempty
  have hq₀_bounds : 0 < (q₀ : ℝ) ∧ (q₀ : ℝ) < 1 := by
    have hbt := hq_btwn t₀
    obtain ⟨_, h2, h3⟩ := hB_fiber t₀ ht₀B; rw [h2, h3] at hbt
    cases hb₀ : b_side₀ <;> rw [hb₀] at hbt
    · exact ⟨(z_of t₀).pi.2.1.trans_lt hbt.1, hbt.2.trans (t₀.1.2.2.trans_le hb)⟩
    · exact ⟨(ha.trans_lt t₀.1.2.1).trans hbt.1, hbt.2.trans_le (z_of t₀).pi.2.2⟩
  let I_lo := DoubleArrow.clopenInterval 0 q₀ le_rfl hq₀_bounds.1 hq₀_bounds.2.le
  let I_hi := DoubleArrow.clopenInterval q₀ 1 hq₀_bounds.1.le hq₀_bounds.2 le_rfl
  have hI_disj : Disjoint I_lo I_hi :=
    disjoint_clopenInterval_of_le le_rfl hq₀_bounds.1 hq₀_bounds.2.le
      hq₀_bounds.1.le hq₀_bounds.2 le_rfl le_rfl
  let I_P : Set DoubleArrow := if b_side₀ then I_lo else I_hi
  let I_W : Set DoubleArrow := if b_side₀ then I_hi else I_lo
  have hI_P_clopen : IsClopen I_P := by
    dsimp only [I_P]; split_ifs
    exacts [DoubleArrow.isClopen_clopenInterval le_rfl hq₀_bounds.1 hq₀_bounds.2.le,
      DoubleArrow.isClopen_clopenInterval hq₀_bounds.1.le hq₀_bounds.2 le_rfl]
  have hI_W_clopen : IsClopen I_W := by
    dsimp only [I_W]; split_ifs
    exacts [DoubleArrow.isClopen_clopenInterval hq₀_bounds.1.le hq₀_bounds.2 le_rfl,
      DoubleArrow.isClopen_clopenInterval le_rfl hq₀_bounds.1 hq₀_bounds.2.le]
  have hIW_disj : Disjoint I_P I_W := by
    dsimp only [I_P, I_W]; split_ifs; exacts [hI_disj, hI_disj.symm]
  let F₁ : Set (FiniteSubsets DoubleArrow m) := {F | (F : Set DoubleArrow) ⊆ I_P}
  let F₂ : Set (FiniteSubsets DoubleArrow m) := {F | ((F : Set DoubleArrow) ∩ I_W).Nonempty}
  have hF₁_closed : IsClosed F₁ := isClosed_subset_finiteSubsets_of_isClopen hI_P_clopen
  have hF₂_closed : IsClosed F₂ := isClosed_inter_nonempty_finiteSubsets_of_isClopen hI_W_clopen
  have hF_disj : Disjoint F₁ F₂ := by
    rw [Set.disjoint_left]; intro _ hF1; rintro ⟨_, hzF, hzI⟩
    exact Set.disjoint_left.mp hIW_disj (hF1 hzF) hzI
  have hB_in_F : ∀ t ∈ B,
      P_minus t.1 ∈ e '' F₁ ∧ (if b_case₀ then R_plus t.1 else P_plus t.1) ∈ e '' F₂ := by
    intro t htB
    obtain ⟨h1, h2, h3⟩ := hB_fiber t htB
    have hbt := hq_btwn t; rw [h2, h3] at hbt
    have hz_in_W :
        z_of t ∈ (e.symm (if b_case₀ then R_plus t.1 else P_plus t.1) : Set DoubleArrow) := by
      have hz0 := hz_mem t; rw [h1] at hz0; exact hz0
    refine ⟨⟨e.symm (P_minus t.1), ?_, e.apply_symm_apply _⟩,
      ⟨e.symm (if b_case₀ then R_plus t.1 else P_plus t.1), ?_, e.apply_symm_apply _⟩⟩
    · have hsub_P : (e.symm (P_minus t.1) : Set DoubleArrow) = {ptL t.1} := h_esymm_diag (ptL t.1)
      dsimp only [F₁, Set.mem_ofPred_eq]; rw [hsub_P]
      intro x hx; rw [Set.mem_singleton_iff.mp hx]
      dsimp only [I_P]; split_ifs with hbs
      · simp only [hbs, ↓reduceIte] at hbt; exact ⟨(ptL t.1).bottom_le, le_mkLeft_of_lt hbt.1⟩
      · simp only [hbs, Bool.false_eq_true, ↓reduceIte] at hbt
        exact ⟨mkRight_le_of_lt hbt.2, (ptL t.1).le_top⟩
    · refine ⟨z_of t, hz_in_W, ?_⟩
      dsimp only [I_W]; split_ifs with hbs
      · simp only [hbs, ↓reduceIte] at hbt; exact ⟨mkRight_le_of_lt hbt.2, (z_of t).le_top⟩
      · simp only [hbs, Bool.false_eq_true, ↓reduceIte] at hbt
        exact ⟨(z_of t).bottom_le, le_mkLeft_of_lt hbt.1⟩
  have : Infinite B := hB_inf.to_subtype
  let g : ℕ → B := Infinite.natEmbedding B
  have hg_inj : Function.Injective g := (Infinite.natEmbedding B).injective
  let u : ℕ → ℝ := fun k ↦ (g k).1.1.1
  have hu_inj : Function.Injective u := fun j k hjk ↦
    hg_inj (Subtype.ext (Subtype.ext (Subtype.ext hjk)))
  obtain ⟨ψ, pStar, hlimL, hlimR⟩ :=
    exists_monotone_tendsto_Ioo ha hb u hu_inj fun k ↦ (g k).1.1.2
  let τ : ℕ → B := fun k ↦ g (ψ k)
  have hlim_P : Tendsto (fun k ↦ P_minus (τ k).1.1) atTop (𝓝 (α pStar)) := by
    change Tendsto (fun k ↦ α (DoubleArrow.mkLeft ⟨u (ψ k), _⟩)) atTop (𝓝 (α pStar))
    exact (hα_cont.tendsto pStar).comp hlimL
  let iStar : Fin m := if b_case₀ then i₁ else i₀
  have hW_eq : ∀ k : ℕ, (if b_case₀ then R_plus (τ k).1.1 else P_plus (τ k).1.1) =
      Function.update (α (ptL (τ k).1.1)) iStar (α (ptR (τ k).1.1) iStar) := fun k ↦ by
    dsimp only [iStar]; split_ifs <;> rfl
  have hlim_W : Tendsto (fun k ↦ if b_case₀ then R_plus (τ k).1.1 else P_plus (τ k).1.1)
      atTop (𝓝 (α pStar)) := by
    simp_rw [hW_eq]; rw [tendsto_pi_nhds]; intro j
    by_cases hj : j = iStar
    · subst hj; simp only [Function.update_self]
      change Tendsto (fun k ↦ α (DoubleArrow.mkRight ⟨u (ψ k), _⟩) iStar)
        atTop (𝓝 (α pStar iStar))
      exact (((continuous_apply iStar).comp hα_cont).tendsto pStar).comp hlimR
    · simp only [Function.update_of_ne hj]
      change Tendsto (fun k ↦ α (DoubleArrow.mkLeft ⟨u (ψ k), _⟩) j) atTop (𝓝 (α pStar j))
      exact (((continuous_apply j).comp hα_cont).tendsto pStar).comp hlimL
  exact Set.disjoint_left.mp
    (Set.disjoint_left.mpr (by
      rintro _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, heq⟩
      exact Set.disjoint_left.mp hF_disj hA₁ (e.injective heq ▸ hA₂)))
    ((e.isClosedMap _ hF₁_closed).mem_of_tendsto hlim_P
      (Eventually.of_forall fun k ↦ (hB_in_F (τ k).1 (τ k).2).1))
    ((e.isClosedMap _ hF₂_closed).mem_of_tendsto hlim_W
      (Eventually.of_forall fun k ↦ (hB_in_F (τ k).1 (τ k).2).2))

end NonHomogeneity

end Papers.arxiv_2208_00509
