module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi and Samir Kabbaj,
   "Functions with a maximal number of finite invariant or internally-1-quasi-invariant sets or
   supersets", arXiv:2210.11412v2, https://arxiv.org/abs/2210.11412 (2023). Original paper
   copyright (c) 2023 Nizar El Idrissi and Samir Kabbaj, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_11412.Basic

/-!
# Self-Maps Making Every Nonempty Finite Subset Internally-1-Quasi-Invariant

This module formalizes Section 5.1 of El Idrissi and Kabbaj (2023), characterizing pairs `(β, w)`
with `β : I → I` and `w : NonemptyFinset I → I` satisfying `w s ∈ s.1` and
`Set.MapsTo β ((s.1 : Set I) \ {w s}) s.1` for every `s : NonemptyFinset I` when
`3 ≤ ENat.card I`:

1. **Classification and characterization**: every such `(β, w)` falls into one of two mutually
   exclusive 3-parameter families: `IsFinsetQuasiInvariantCase1` (`a ↦ b ↦ c`, fixing points
   outside `{a, b}`, with repaired selector clauses) or `IsFinsetQuasiInvariantCase2` (a 3-cycle
   on distinct `a, b, c`, fixing all other points, with six selector clauses).
2. **Fixed points and non-exclusion of `β (w s)`**: for `3 ≤ ENat.card I`, one cannot require
   `∀ s, β (w s) ∉ s.1` (`exists_apply_w_mem_of_forall_intOneQuasiInvariant_finset`), and for
   `4 ≤ ENat.card I`, `β` always has a fixed point (sharp at `Fin 3`).
3. **Literal Case 1 `w` erratum counterexample and `ℕ` witnesses**: `(finThreeChain,
   finThreeChainWitness)` on `Fin 3` refutes the literal Case 1 `w` formula on `Finset.univ`, and
   `natChainMap` / `natThreeCycleMap` realize both cases on `ℕ`.

## Main declarations

- `IsFinsetQuasiInvariantCase1`, `IsFinsetQuasiInvariantCase2`,
  `not_isFinsetQuasiInvariantCase1_and_case2`: the two mutually exclusive 3-parameter families.
- `forall_intOneQuasiInvariant_finset_map_cases`, `forall_intOneQuasiInvariant_finset_iff`,
  `forall_isIntOneQuasiInvariant_finset_iff`: map classification and full `(β, w)` equivalence.
- `finite_nonFixedPts_of_forall_intOneQuasiInvariant_finset`,
  `exists_fixedPt_of_forall_intOneQuasiInvariant_finset`,
  `exists_apply_w_mem_of_forall_intOneQuasiInvariant_finset`,
  `not_forall_apply_w_notMem_of_forall_intOneQuasiInvariant_finset`,
  `exists_fixedPointFree_intOneQuasiInvariant_finThree`: fixed-point bounds and non-exclusion.
- `finThreeChain`, `finThreeChainWitness`, `prop5_1_case1_w_counterexample`, `natChainMap`,
  `natThreeCycleMap`: `Fin 3` erratum counterexample and infinite-carrier witnesses on `ℕ`.

## Source correspondence

Corresponds to `article.tex`, Section 5.1 (lines 477–520):

- Introductory remark (lines 482–484):
  `finite_nonFixedPts_of_forall_intOneQuasiInvariant_finset`,
  `exists_fixedPt_of_forall_intOneQuasiInvariant_finset`,
  `exists_apply_w_mem_of_forall_intOneQuasiInvariant_finset`,
  `not_forall_apply_w_notMem_of_forall_intOneQuasiInvariant_finset`,
  `exists_fixedPointFree_intOneQuasiInvariant_finThree`.
- Proposition 5.1 (`article.tex:485–520`):
  `IsFinsetQuasiInvariantCase1`, `IsFinsetQuasiInvariantCase2`,
  `not_isFinsetQuasiInvariantCase1_and_case2`, `forall_intOneQuasiInvariant_finset_map_cases`,
  `forall_intOneQuasiInvariant_finset_iff`, `forall_isIntOneQuasiInvariant_finset_iff`.
-/

public section

namespace Papers.arxiv_2210_11412

open Dynamics

section CasePredicates

/-- Two-step chain family for internally-`1`-quasi-invariant finite subsets: `β` maps
`a ↦ b ↦ c` and fixes every point outside `{a, b}`, while `w s ∈ s.1` selects `a` whenever
`a ∈ s.1` and `b ∉ s.1`, and selects `b` whenever `b ∈ s.1` and `c ∉ s.1`. -/
def IsFinsetQuasiInvariantCase1 {I : Type*} (β : I → I) (w : NonemptyFinset I → I) : Prop :=
  ∃ a b c : I,
    β a = b ∧ β b = c ∧ (∀ x : I, x ≠ a → x ≠ b → β x = x) ∧
    ∀ s : NonemptyFinset I, w s ∈ s.1 ∧
      (a ∈ s.1 → b ∉ s.1 → w s = a) ∧
      (b ∈ s.1 → c ∉ s.1 → w s = b)

/-- Definitional unfolding of `IsFinsetQuasiInvariantCase1`. -/
lemma isFinsetQuasiInvariantCase1_def {I : Type*} (β : I → I) (w : NonemptyFinset I → I) :
    IsFinsetQuasiInvariantCase1 β w =
      (∃ a b c : I,
        β a = b ∧ β b = c ∧ (∀ x : I, x ≠ a → x ≠ b → β x = x) ∧
        ∀ s : NonemptyFinset I, w s ∈ s.1 ∧
          (a ∈ s.1 → b ∉ s.1 → w s = a) ∧
          (b ∈ s.1 → c ∉ s.1 → w s = b)) := by rfl

/-- Characterization of `IsFinsetQuasiInvariantCase1`. -/
@[simp, grind =]
lemma isFinsetQuasiInvariantCase1_iff {I : Type*} {β : I → I} {w : NonemptyFinset I → I} :
    IsFinsetQuasiInvariantCase1 β w ↔
      ∃ a b c : I,
        β a = b ∧ β b = c ∧ (∀ x : I, x ≠ a → x ≠ b → β x = x) ∧
        ∀ s : NonemptyFinset I, w s ∈ s.1 ∧
          (a ∈ s.1 → b ∉ s.1 → w s = a) ∧
          (b ∈ s.1 → c ∉ s.1 → w s = b) := by rfl

/-- Three-cycle family for internally-`1`-quasi-invariant finite subsets: `β` acts as a 3-cycle
on distinct points `a, b, c` (`a ↦ b ↦ c ↦ a`) and fixes every other point, while `w s ∈ s.1`
satisfies the six partial-intersection constraints on `{a, b, c}`. -/
def IsFinsetQuasiInvariantCase2 {I : Type*} (β : I → I) (w : NonemptyFinset I → I) : Prop :=
  ∃ a b c : I,
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    β a = b ∧ β b = c ∧ β c = a ∧
    (∀ x : I, x ≠ a → x ≠ b → x ≠ c → β x = x) ∧
    ∀ s : NonemptyFinset I, w s ∈ s.1 ∧
      (a ∈ s.1 → b ∉ s.1 → c ∉ s.1 → w s = a) ∧
      (b ∈ s.1 → a ∉ s.1 → c ∉ s.1 → w s = b) ∧
      (c ∈ s.1 → a ∉ s.1 → b ∉ s.1 → w s = c) ∧
      (a ∈ s.1 → b ∈ s.1 → c ∉ s.1 → w s = b) ∧
      (a ∈ s.1 → c ∈ s.1 → b ∉ s.1 → w s = a) ∧
      (b ∈ s.1 → c ∈ s.1 → a ∉ s.1 → w s = c)

/-- Definitional unfolding of `IsFinsetQuasiInvariantCase2`. -/
lemma isFinsetQuasiInvariantCase2_def {I : Type*} (β : I → I) (w : NonemptyFinset I → I) :
    IsFinsetQuasiInvariantCase2 β w =
      (∃ a b c : I,
        a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        β a = b ∧ β b = c ∧ β c = a ∧
        (∀ x : I, x ≠ a → x ≠ b → x ≠ c → β x = x) ∧
        ∀ s : NonemptyFinset I, w s ∈ s.1 ∧
          (a ∈ s.1 → b ∉ s.1 → c ∉ s.1 → w s = a) ∧
          (b ∈ s.1 → a ∉ s.1 → c ∉ s.1 → w s = b) ∧
          (c ∈ s.1 → a ∉ s.1 → b ∉ s.1 → w s = c) ∧
          (a ∈ s.1 → b ∈ s.1 → c ∉ s.1 → w s = b) ∧
          (a ∈ s.1 → c ∈ s.1 → b ∉ s.1 → w s = a) ∧
          (b ∈ s.1 → c ∈ s.1 → a ∉ s.1 → w s = c)) := by rfl

/-- Characterization of `IsFinsetQuasiInvariantCase2`. -/
@[simp, grind =]
lemma isFinsetQuasiInvariantCase2_iff {I : Type*} {β : I → I} {w : NonemptyFinset I → I} :
    IsFinsetQuasiInvariantCase2 β w ↔
      ∃ a b c : I,
        a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        β a = b ∧ β b = c ∧ β c = a ∧
        (∀ x : I, x ≠ a → x ≠ b → x ≠ c → β x = x) ∧
        ∀ s : NonemptyFinset I, w s ∈ s.1 ∧
          (a ∈ s.1 → b ∉ s.1 → c ∉ s.1 → w s = a) ∧
          (b ∈ s.1 → a ∉ s.1 → c ∉ s.1 → w s = b) ∧
          (c ∈ s.1 → a ∉ s.1 → b ∉ s.1 → w s = c) ∧
          (a ∈ s.1 → b ∈ s.1 → c ∉ s.1 → w s = b) ∧
          (a ∈ s.1 → c ∈ s.1 → b ∉ s.1 → w s = a) ∧
          (b ∈ s.1 → c ∈ s.1 → a ∉ s.1 → w s = c) := by rfl

/-- Case 1 and Case 2 are mutually exclusive, since Case 1 has at most two non-fixed points
whereas Case 2 has three distinct non-fixed points. -/
theorem not_isFinsetQuasiInvariantCase1_and_case2 {I : Type*} {β : I → I}
    {w : NonemptyFinset I → I} :
    ¬ (IsFinsetQuasiInvariantCase1 β w ∧ IsFinsetQuasiInvariantCase2 β w) := by
  rintro ⟨h1, h2⟩
  rcases (isFinsetQuasiInvariantCase1_iff.mp h1) with ⟨a₁, b₁, _, _, _, hfix₁, _⟩
  rcases (isFinsetQuasiInvariantCase2_iff.mp h2) with
    ⟨a₂, b₂, c₂, hab₂, hbc₂, hca₂, hβa₂, hβb₂, hβc₂, _, _⟩
  by_cases ha : a₂ = a₁ ∨ a₂ = b₁
  · by_cases hb : b₂ = a₁ ∨ b₂ = b₁
    · have hc : c₂ ≠ a₁ ∧ c₂ ≠ b₁ := by
        rcases ha with rfl | rfl <;> rcases hb with hb_eq | hb_eq
        · exact (hab₂ hb_eq.symm).elim
        · exact ⟨fun h ↦ hca₂ h, fun h ↦ hbc₂ (hb_eq.trans h.symm)⟩
        · exact ⟨fun h ↦ hbc₂ (hb_eq.trans h.symm), fun h ↦ hca₂ h⟩
        · exact (hab₂ hb_eq.symm).elim
      exact hca₂.symm (hβc₂.symm.trans (hfix₁ c₂ hc.1 hc.2))
    · push Not at hb; exact hbc₂.symm (hβb₂.symm.trans (hfix₁ b₂ hb.1 hb.2))
  · push Not at ha; exact hab₂.symm (hβa₂.symm.trans (hfix₁ a₂ ha.1 ha.2))

end CasePredicates

section Characterization

private lemma pair_comm {I : Type*} (x y : I) :
    NonemptyFinset.pair x y = NonemptyFinset.pair y x :=
  NonemptyFinset.ext fun _ ↦ by simp only [NonemptyFinset.mem_pair_iff]; exact or_comm

private lemma pair_apply_mem_of_w_ne {I : Type*} {β : I → I} {w : NonemptyFinset I → I}
    (h : ∀ s : NonemptyFinset I, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set I) \ {w s}) s.1)
    {x y : I} (hxy : x ≠ y) (hw : w (NonemptyFinset.pair x y) ≠ x) :
    w (NonemptyFinset.pair x y) = y ∧ (β x = x ∨ β x = y) := by
  obtain ⟨hw_mem, hmaps⟩ := h (NonemptyFinset.pair x y)
  have hwy : w (NonemptyFinset.pair x y) = y :=
    (NonemptyFinset.mem_pair_iff.mp hw_mem).resolve_left hw
  have hx_sdiff : x ∈ ((NonemptyFinset.pair x y).1 : Set I) \ {w (NonemptyFinset.pair x y)} :=
    ⟨by simp [NonemptyFinset.coe_pair], by simp [hwy, hxy]⟩
  exact ⟨hwy, by simpa [NonemptyFinset.coe_pair] using hmaps hx_sdiff⟩

private lemma pair_apply_or_of_ne_apply {I : Type*} {β : I → I} {w : NonemptyFinset I → I}
    (h : ∀ s : NonemptyFinset I, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set I) \ {w s}) s.1)
    {u m n : I} (hu : β u ≠ u) (hmu : m ≠ u) (hnu : n ≠ u) (hmn : m ≠ n) :
    (β m = u ∨ β m = m) ∨ (β n = u ∨ β n = n) := by
  by_cases hwm : w (NonemptyFinset.pair u m) = m
  · by_cases hwn : w (NonemptyFinset.pair u n) = n
    · have hm_eq : β u = m :=
        (pair_apply_mem_of_w_ne h hmu.symm (by rw [hwm]; exact hmu)).2.resolve_left hu
      have hn_eq : β u = n :=
        (pair_apply_mem_of_w_ne h hnu.symm (by rw [hwn]; exact hnu)).2.resolve_left hu
      exact (hmn (hm_eq.symm.trans hn_eq)).elim
    · rw [pair_comm u n] at hwn
      exact Or.inr (pair_apply_mem_of_w_ne h hnu hwn).2.symm
  · rw [pair_comm u m] at hwm
    exact Or.inl (pair_apply_mem_of_w_ne h hmu hwm).2.symm

private lemma apply_eq_or_self_of_ne_apply {I : Type*} {β : I → I} {w : NonemptyFinset I → I}
    (h : ∀ s : NonemptyFinset I, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set I) \ {w s}) s.1)
    {q n : I} (hq : β q ≠ q) (hnq : n ≠ q) (hnβq : n ≠ β q) :
    β n = q ∨ β n = n := by
  have hwn : w (NonemptyFinset.pair n q) ≠ n := by
    rw [pair_comm n q]
    intro hwn_eq
    have hβq := (pair_apply_mem_of_w_ne h hnq.symm (by rw [hwn_eq]; exact hnq)).2.resolve_left hq
    exact hnβq hβq.symm
  exact (pair_apply_mem_of_w_ne h hnq hwn).2.symm

/-- Classification of self-maps `β : I → I` admitting a selector `w : NonemptyFinset I → I`
such that `3 ≤ ENat.card I` and `(β, w)` preserves every nonempty finite subset of `I` up to
removing `w s`: `β` belongs either to the two-step chain/collapse family or to the three-cycle
family. -/
theorem forall_intOneQuasiInvariant_finset_map_cases {I : Type*} {β : I → I}
    {w : NonemptyFinset I → I} (hI : 3 ≤ ENat.card I)
    (h : ∀ s : NonemptyFinset I, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set I) \ {w s}) s.1) :
    (∃ a b c : I, β a = b ∧ β b = c ∧ ∀ x : I, x ≠ a → x ≠ b → β x = x) ∨
      (∃ a b c : I, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ β a = b ∧ β b = c ∧ β c = a ∧
        ∀ x : I, x ≠ a → x ≠ b → x ≠ c → β x = x) := by
  obtain ⟨x₀⟩ := (ENat.card_pos_iff_nonempty I).mp (lt_of_lt_of_le (by simp) hI)
  by_cases hid : β = id
  · exact Or.inl ⟨x₀, x₀, x₀, by simp [hid], by simp [hid], fun x _ _ ↦ by simp [hid]⟩
  · have hne : ∃ p : I, β p ≠ p := by by_contra hfix; push Not at hfix; exact hid (funext hfix)
    obtain ⟨p, hp⟩ := hne
    by_cases hp_only : ∀ x : I, x ≠ p → β x = x
    · exact Or.inl ⟨p, β p, β p, rfl, hp_only (β p) hp, fun x hxp _ ↦ hp_only x hxp⟩
    · push Not at hp_only
      obtain ⟨q, hqp, hq⟩ := hp_only
      by_cases hthird : ∃ r : I, r ≠ p ∧ r ≠ q ∧ r ≠ β q ∧ β r ≠ r
      · obtain ⟨r, hrp, hrq, hrβq, hr⟩ := hthird
        have hβr : β r = q := (apply_eq_or_self_of_ne_apply h hq hrq hrβq).resolve_right hr
        have hm_all : ∀ m : I, m ≠ p → m ≠ r → β m = p ∨ β m = m := by
          intro m hmp hmr
          rcases pair_apply_or_of_ne_apply h hp hmp hrp hmr with hm | (hrp_eq | hrr_eq)
          · exact hm
          · exact (hqp (hβr.symm.trans hrp_eq)).elim
          · exact (hr hrr_eq).elim
        have hβq : β q = p := (hm_all q hqp hrq.symm).resolve_right hq
        have hrest : ∀ n : I, n ≠ p → n ≠ r → n ≠ q → β n = n := by
          intro n hnp hnr hnq
          rcases pair_apply_or_of_ne_apply h hr hnr hrq.symm hnq with
            (hnr_eq | hnn_eq) | (hqr | hqq)
          · rcases hm_all n hnp hnr with hnp_eq | hnn_eq
            · exact (hrp (hnr_eq.symm.trans hnp_eq)).elim
            · exact hnn_eq
          · exact hnn_eq
          · exact (hrp (hqr.symm.trans hβq)).elim
          · exact (hqp (hqq.symm.trans hβq)).elim
        have hβp : β p = r := by
          rcases pair_apply_or_of_ne_apply h hr hrp.symm hrq.symm hqp.symm with
            hp_mem | (hqr | hqq)
          · exact hp_mem.resolve_right hp
          · exact (hrp (hqr.symm.trans hβq)).elim
          · exact (hqp (hqq.symm.trans hβq)).elim
        exact Or.inr ⟨p, r, q, hrp.symm, hrq, hqp, hβp, hβr, hβq, hrest⟩
      · push Not at hthird
        by_cases hqp_eq : β q = p
        · exact Or.inl ⟨q, p, β p, hqp_eq, rfl,
            fun x hxq hxp ↦ hthird x hxp hxq (hqp_eq ▸ hxp)⟩
        · have hβp : β p = q := by
            by_cases hwp : w (NonemptyFinset.pair p q) = p
            · rcases (pair_apply_mem_of_w_ne h hqp
                (by rw [pair_comm q p, hwp]; exact hqp.symm)).2 with hqq | hqp'
              · exact (hq hqq).elim
              · exact (hqp_eq hqp').elim
            · exact (pair_apply_mem_of_w_ne h hqp.symm hwp).2.resolve_left hp
          rcases pair_apply_or_of_ne_apply h hp hqp hqp_eq hq.symm with
            (hqp' | hqq) | (h1 | h2)
          · exact (hqp_eq hqp').elim
          · exact (hq hqq).elim
          · exact Or.inr ⟨p, q, β q, hqp.symm, hq.symm, hqp_eq, hβp, rfl, h1, hthird⟩
          · refine Or.inl ⟨p, q, β q, hβp, rfl, fun x hxp hxq ↦ ?_⟩
            by_cases hxβq : x = β q
            · exact hxβq ▸ h2
            · exact hthird x hxp hxq hxβq

private lemma forall_intOneQuasiInvariant_finset_iff_of_mapCase1 {I : Type*} {β : I → I}
    {w : NonemptyFinset I → I} {a b c : I} (hβa : β a = b) (hβb : β b = c)
    (hfix : ∀ x : I, x ≠ a → x ≠ b → β x = x) :
    (∀ s : NonemptyFinset I, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set I) \ {w s}) s.1) ↔
      ∀ s : NonemptyFinset I, w s ∈ s.1 ∧
        (a ∈ s.1 → b ∉ s.1 → w s = a) ∧ (b ∈ s.1 → c ∉ s.1 → w s = b) := by
  refine forall_congr' fun s ↦ and_congr_right fun _ ↦
    ⟨fun hmaps ↦ ⟨fun ha hb ↦ ?_, fun hb hc ↦ ?_⟩, ?_⟩
  · by_contra hwa
    exact hb (Finset.mem_coe.mp (hβa ▸ hmaps ⟨Finset.mem_coe.mpr ha, fun h ↦ hwa h.symm⟩))
  · by_contra hwb
    exact hc (Finset.mem_coe.mp (hβb ▸ hmaps ⟨Finset.mem_coe.mpr hb, fun h ↦ hwb h.symm⟩))
  · rintro ⟨ha, hb⟩ x ⟨hx_s, hx_w⟩
    have hx_mem : x ∈ s.1 := Finset.mem_coe.mp hx_s
    change x ≠ w s at hx_w
    by_cases hxa : x = a
    · subst hxa; rw [hβa]; by_contra hnb; exact hx_w (ha hx_mem hnb).symm
    · by_cases hxb : x = b
      · subst hxb; rw [hβb]; by_contra hnc; exact hx_w (hb hx_mem hnc).symm
      · rw [hfix x hxa hxb]; exact hx_s

private lemma forall_intOneQuasiInvariant_finset_iff_of_mapCase2 {I : Type*} {β : I → I}
    {w : NonemptyFinset I → I} {a b c : I} (hβa : β a = b) (hβb : β b = c) (hβc : β c = a)
    (hfix : ∀ x : I, x ≠ a → x ≠ b → x ≠ c → β x = x) :
    (∀ s : NonemptyFinset I, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set I) \ {w s}) s.1) ↔
      ∀ s : NonemptyFinset I, w s ∈ s.1 ∧
        (a ∈ s.1 → b ∉ s.1 → c ∉ s.1 → w s = a) ∧
        (b ∈ s.1 → a ∉ s.1 → c ∉ s.1 → w s = b) ∧
        (c ∈ s.1 → a ∉ s.1 → b ∉ s.1 → w s = c) ∧
        (a ∈ s.1 → b ∈ s.1 → c ∉ s.1 → w s = b) ∧
        (a ∈ s.1 → c ∈ s.1 → b ∉ s.1 → w s = a) ∧
        (b ∈ s.1 → c ∈ s.1 → a ∉ s.1 → w s = c) := by
  refine forall_congr' fun s ↦ and_congr_right fun _ ↦ ⟨fun hmaps ↦ ?_, ?_⟩
  · refine ⟨fun ha hb _ ↦ ?_, fun hb _ hc ↦ ?_, fun hc ha _ ↦ ?_,
      fun _ hb hc ↦ ?_, fun ha _ hb ↦ ?_, fun _ hc ha ↦ ?_⟩
    · by_contra hwa
      exact hb (Finset.mem_coe.mp (hβa ▸ hmaps ⟨Finset.mem_coe.mpr ha, fun h ↦ hwa h.symm⟩))
    · by_contra hwb
      exact hc (Finset.mem_coe.mp (hβb ▸ hmaps ⟨Finset.mem_coe.mpr hb, fun h ↦ hwb h.symm⟩))
    · by_contra hwc
      exact ha (Finset.mem_coe.mp (hβc ▸ hmaps ⟨Finset.mem_coe.mpr hc, fun h ↦ hwc h.symm⟩))
    · by_contra hwb
      exact hc (Finset.mem_coe.mp (hβb ▸ hmaps ⟨Finset.mem_coe.mpr hb, fun h ↦ hwb h.symm⟩))
    · by_contra hwa
      exact hb (Finset.mem_coe.mp (hβa ▸ hmaps ⟨Finset.mem_coe.mpr ha, fun h ↦ hwa h.symm⟩))
    · by_contra hwc
      exact ha (Finset.mem_coe.mp (hβc ▸ hmaps ⟨Finset.mem_coe.mpr hc, fun h ↦ hwc h.symm⟩))
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ x ⟨hx_s, hx_w⟩
    have hx_mem : x ∈ s.1 := Finset.mem_coe.mp hx_s
    change x ≠ w s at hx_w
    by_cases hxa : x = a
    · subst hxa; rw [hβa]; by_contra hnb
      exact hx_w (by by_cases hc : c ∈ s.1 <;> [exact (h5 hx_mem hc hnb).symm;
        exact (h1 hx_mem hnb hc).symm])
    · by_cases hxb : x = b
      · subst hxb; rw [hβb]; by_contra hnc
        exact hx_w (by by_cases ha : a ∈ s.1 <;> [exact (h4 ha hx_mem hnc).symm;
          exact (h2 hx_mem ha hnc).symm])
      · by_cases hxc : x = c
        · subst hxc; rw [hβc]; by_contra hna
          exact hx_w (by by_cases hb : b ∈ s.1 <;> [exact (h6 hb hx_mem hna).symm;
            exact (h3 hx_mem hna hb).symm])
        · rw [hfix x hxa hxb hxc]; exact hx_s

private lemma case1_selector_clauses {I : Type*} [DecidableEq I]
    (a b c : I) (d : NonemptyFinset I → I) (hd : ∀ s : NonemptyFinset I, d s ∈ s.1) :
    let w : NonemptyFinset I → I := fun s ↦
      if a ∈ s.1 ∧ b ∉ s.1 then a else if b ∈ s.1 ∧ c ∉ s.1 then b else d s
    ∀ s : NonemptyFinset I,
      w s ∈ s.1 ∧ (a ∈ s.1 → b ∉ s.1 → w s = a) ∧ (b ∈ s.1 → c ∉ s.1 → w s = b) := by
  intro w s
  refine ⟨?_, fun ha hb ↦ ite_eq_left_iff.mpr fun h ↦ (h ⟨ha, hb⟩).elim, fun hb hc ↦ ?_⟩
  · dsimp only [w]
    split_ifs with h1 h2
    · exact h1.1
    · exact h2.1
    · exact hd s
  · dsimp only [w]
    rw [ite_eq_right_iff.mpr fun h ↦ (h.2 hb).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hb, hc⟩).elim]

private lemma case2_selector_clauses {I : Type*} [DecidableEq I]
    (a b c : I) (d : NonemptyFinset I → I) (hd : ∀ s : NonemptyFinset I, d s ∈ s.1) :
    let w : NonemptyFinset I → I := fun s ↦
      if a ∈ s.1 ∧ b ∉ s.1 then a else if b ∈ s.1 ∧ c ∉ s.1 then b
        else if c ∈ s.1 ∧ a ∉ s.1 then c else d s
    ∀ s : NonemptyFinset I, w s ∈ s.1 ∧
      (a ∈ s.1 → b ∉ s.1 → c ∉ s.1 → w s = a) ∧
      (b ∈ s.1 → a ∉ s.1 → c ∉ s.1 → w s = b) ∧
      (c ∈ s.1 → a ∉ s.1 → b ∉ s.1 → w s = c) ∧
      (a ∈ s.1 → b ∈ s.1 → c ∉ s.1 → w s = b) ∧
      (a ∈ s.1 → c ∈ s.1 → b ∉ s.1 → w s = a) ∧
      (b ∈ s.1 → c ∈ s.1 → a ∉ s.1 → w s = c) := by
  intro w s
  refine ⟨?_, fun ha hb _ ↦ ?_, fun hb _ hc ↦ ?_, fun hc ha _ ↦ ?_,
    fun _ hb hc ↦ ?_, fun ha _ hb ↦ ?_, fun _ hc ha ↦ ?_⟩
  · dsimp only [w]
    split_ifs with h1 h2 h3
    · exact h1.1
    · exact h2.1
    · exact h3.1
    · exact hd s
  · exact ite_eq_left_iff.mpr fun h ↦ (h ⟨ha, hb⟩).elim
  · dsimp only [w]
    rw [ite_eq_right_iff.mpr fun h ↦ (h.2 hb).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hb, hc⟩).elim]
  · dsimp only [w]
    rw [ite_eq_right_iff.mpr fun h ↦ (ha h.1).elim,
      ite_eq_right_iff.mpr fun h ↦ (h.2 hc).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hc, ha⟩).elim]
  · dsimp only [w]
    rw [ite_eq_right_iff.mpr fun h ↦ (h.2 hb).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hb, hc⟩).elim]
  · exact ite_eq_left_iff.mpr fun h ↦ (h ⟨ha, hb⟩).elim
  · dsimp only [w]
    rw [ite_eq_right_iff.mpr fun h ↦ (ha h.1).elim,
      ite_eq_right_iff.mpr fun h ↦ (h.2 hc).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hc, ha⟩).elim]

/-- Full necessary-and-sufficient characterization of pairs `(β, w)` making every nonempty finite
subset of `I` internally `1`-quasi-invariant when `3 ≤ ENat.card I`: `(β, w)` satisfies either
`IsFinsetQuasiInvariantCase1` or `IsFinsetQuasiInvariantCase2`. -/
theorem forall_intOneQuasiInvariant_finset_iff {I : Type*} {β : I → I}
    {w : NonemptyFinset I → I} (hI : 3 ≤ ENat.card I) :
    (∀ s : NonemptyFinset I, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set I) \ {w s}) s.1) ↔
      IsFinsetQuasiInvariantCase1 β w ∨ IsFinsetQuasiInvariantCase2 β w := by
  constructor
  · intro h
    rcases forall_intOneQuasiInvariant_finset_map_cases hI h with
      ⟨a, b, c, hβa, hβb, hfix⟩ | ⟨a, b, c, hab, hbc, hca, hβa, hβb, hβc, hfix⟩
    · exact Or.inl ((isFinsetQuasiInvariantCase1_iff).mpr
        ⟨a, b, c, hβa, hβb, hfix,
          (forall_intOneQuasiInvariant_finset_iff_of_mapCase1 hβa hβb hfix).mp h⟩)
    · exact Or.inr ((isFinsetQuasiInvariantCase2_iff).mpr
        ⟨a, b, c, hab, hbc, hca, hβa, hβb, hβc, hfix,
          (forall_intOneQuasiInvariant_finset_iff_of_mapCase2 hβa hβb hβc hfix).mp h⟩)
  · rintro (h1 | h2)
    · rcases (isFinsetQuasiInvariantCase1_iff.mp h1) with ⟨a, b, c, hβa, hβb, hfix, hw⟩
      exact (forall_intOneQuasiInvariant_finset_iff_of_mapCase1 hβa hβb hfix).mpr hw
    · rcases (isFinsetQuasiInvariantCase2_iff.mp h2) with
        ⟨a, b, c, _, _, _, hβa, hβb, hβc, hfix, hw⟩
      exact (forall_intOneQuasiInvariant_finset_iff_of_mapCase2 hβa hβb hβc hfix).mpr hw

/-- Equivalence between `IsIntOneQuasiInvariant β (s.1 : Set I)` for all `s : NonemptyFinset I`
and existence of a selector `w : NonemptyFinset I → I` witnessing quasi-invariance. -/
theorem forall_isIntOneQuasiInvariant_finset_iff_exists_w {I : Type*} {β : I → I} :
    (∀ s : NonemptyFinset I, IsIntOneQuasiInvariant β (s.1 : Set I)) ↔
      ∃ w : NonemptyFinset I → I,
        ∀ s : NonemptyFinset I, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set I) \ {w s}) s.1 := by
  constructor
  · intro h
    simp only [isIntOneQuasiInvariant_iff] at h
    choose w hw_mem hw_img using h
    exact ⟨w, fun s ↦ ⟨Finset.mem_coe.mp (hw_mem s), Set.mapsTo_iff_image_subset.mpr (hw_img s)⟩⟩
  · rintro ⟨w, hw⟩ s
    exact isIntOneQuasiInvariant_iff.mpr
      ⟨w s, Finset.mem_coe.mpr (hw s).1, Set.mapsTo_iff_image_subset.mp (hw s).2⟩

/-- Characterization of self-maps `β : I → I` for which every `s : NonemptyFinset I` is
internally `1`-quasi-invariant when `3 ≤ ENat.card I`. -/
theorem forall_isIntOneQuasiInvariant_finset_iff {I : Type*} {β : I → I}
    (hI : 3 ≤ ENat.card I) :
    (∀ s : NonemptyFinset I, IsIntOneQuasiInvariant β (s.1 : Set I)) ↔
      (∃ a b c : I, β a = b ∧ β b = c ∧ ∀ x : I, x ≠ a → x ≠ b → β x = x) ∨
        (∃ a b c : I, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ β a = b ∧ β b = c ∧ β c = a ∧
          ∀ x : I, x ≠ a → x ≠ b → x ≠ c → β x = x) := by
  classical
  rw [forall_isIntOneQuasiInvariant_finset_iff_exists_w]
  refine ⟨fun ⟨_, hw⟩ ↦ forall_intOneQuasiInvariant_finset_map_cases hI hw, ?_⟩
  rintro (⟨a, b, c, hβa, hβb, hfix⟩ | ⟨a, b, c, hab, hbc, hca, hβa, hβb, hβc, hfix⟩)
  · refine ⟨fun s ↦ if a ∈ s.1 ∧ b ∉ s.1 then a else if b ∈ s.1 ∧ c ∉ s.1 then b
      else s.2.choose, (forall_intOneQuasiInvariant_finset_iff_of_mapCase1 hβa hβb hfix).mpr ?_⟩
    exact case1_selector_clauses a b c (fun s ↦ s.2.choose) (fun s ↦ s.2.choose_spec)
  · refine ⟨fun s ↦ if a ∈ s.1 ∧ b ∉ s.1 then a else if b ∈ s.1 ∧ c ∉ s.1 then b
      else if c ∈ s.1 ∧ a ∉ s.1 then c else s.2.choose,
      (forall_intOneQuasiInvariant_finset_iff_of_mapCase2 hβa hβb hβc hfix).mpr ?_⟩
    exact case2_selector_clauses a b c (fun s ↦ s.2.choose) (fun s ↦ s.2.choose_spec)

end Characterization

section IntroductoryRemark

private lemma exists_ne_three_of_four_le_encard {I : Type*} (hI : 4 ≤ ENat.card I) (a b c : I) :
    ∃ x : I, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  by_contra hnone
  push Not at hnone
  have huniv : (Set.univ : Set I) ⊆ ({a, b, c} : Set I) := by
    intro x _
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr (hnone x hxa hxb)))
  have hcard_univ : ENat.card I ≤ ({a, b, c} : Set I).encard := by
    rw [← Set.encard_univ]
    exact Set.encard_le_encard huniv
  have hcard_three : ({a, b, c} : Set I).encard ≤ 3 :=
    (Set.encard_insert_le _ a).trans
      ((add_le_add_left (Set.encard_insert_le _ b) 1).trans_eq
        (by rw [Set.encard_singleton]; norm_num))
  exact (by decide : ¬ (4 : ℕ∞) ≤ 3) (hI.trans (hcard_univ.trans hcard_three))

/-- Under `3 ≤ ENat.card I`, any self-map `β : I → I` admitting a selector `w` preserving every
nonempty finite subset up to `w s` has at most three non-fixed points, so `{x | β x ≠ x}` is
finite with `encard ≤ 3`. -/
theorem finite_nonFixedPts_of_forall_intOneQuasiInvariant_finset {I : Type*} {β : I → I}
    {w : NonemptyFinset I → I} (hI : 3 ≤ ENat.card I)
    (h : ∀ s : NonemptyFinset I, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set I) \ {w s}) s.1) :
    {x : I | β x ≠ x}.Finite ∧ {x : I | β x ≠ x}.encard ≤ 3 := by
  rcases forall_intOneQuasiInvariant_finset_map_cases hI h with
    ⟨a, b, _, _, _, hfix⟩ | ⟨a, b, c, _, _, _, _, _, _, hfix⟩
  · have hsub : {x : I | β x ≠ x} ⊆ ({a, b} : Set I) := fun x hx ↦ by
      by_contra hxab
      exact hx (hfix x (fun hxa ↦ hxab (Or.inl hxa)) (fun hxb ↦ hxab (Or.inr hxb)))
    exact ⟨((Set.finite_singleton b).insert a).subset hsub,
      (Set.encard_le_encard hsub).trans
        ((Set.encard_insert_le _ a).trans (by rw [Set.encard_singleton]; norm_num))⟩
  · have hsub : {x : I | β x ≠ x} ⊆ ({a, b, c} : Set I) := fun x hx ↦ by
      by_contra hxabc
      exact hx (hfix x (fun hxa ↦ hxabc (Or.inl hxa)) (fun hxb ↦ hxabc (Or.inr (Or.inl hxb)))
        (fun hxc ↦ hxabc (Or.inr (Or.inr hxc))))
    exact ⟨(((Set.finite_singleton c).insert b).insert a).subset hsub,
      (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ a).trans
        ((add_le_add_left (Set.encard_insert_le _ b) 1).trans_eq
          (by rw [Set.encard_singleton]; norm_num)))⟩

/-- Whenever `4 ≤ ENat.card I`, every pair `(β, w)` making every nonempty finite subset of `I`
internally `1`-quasi-invariant admits a fixed point `x` of `β`. -/
theorem exists_fixedPt_of_forall_intOneQuasiInvariant_finset {I : Type*} {β : I → I}
    {w : NonemptyFinset I → I} (hI : 4 ≤ ENat.card I)
    (h : ∀ s : NonemptyFinset I, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set I) \ {w s}) s.1) :
    ∃ x : I, β x = x := by
  have hI3 : 3 ≤ ENat.card I := le_trans (by decide : (3 : ℕ∞) ≤ 4) hI
  rcases forall_intOneQuasiInvariant_finset_map_cases hI3 h with
    ⟨a, b, _, _, _, hfix⟩ | ⟨a, b, c, _, _, _, _, _, _, hfix⟩
  · obtain ⟨x, hxa, hxb, _⟩ := exists_ne_three_of_four_le_encard hI a b a
    exact ⟨x, hfix x hxa hxb⟩
  · obtain ⟨x, hxa, hxb, hxc⟩ := exists_ne_three_of_four_le_encard hI a b c
    exact ⟨x, hfix x hxa hxb hxc⟩

/-- When `3 ≤ ENat.card I`, every pair `(β, w)` making every nonempty finite subset of `I`
internally `1`-quasi-invariant admits a nonempty finite subset `s` with `β (w s) ∈ s.1` (since
`{a, b, c}` is always `β`-invariant). -/
theorem exists_apply_w_mem_of_forall_intOneQuasiInvariant_finset {I : Type*} {β : I → I}
    {w : NonemptyFinset I → I} (hI : 3 ≤ ENat.card I)
    (h : ∀ s : NonemptyFinset I, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set I) \ {w s}) s.1) :
    ∃ s : NonemptyFinset I, β (w s) ∈ s.1 := by
  classical
  rcases forall_intOneQuasiInvariant_finset_map_cases hI h with
    ⟨a, b, c, hβa, hβb, hfix⟩ | ⟨a, b, c, _, _, _, hβa, hβb, hβc, _⟩
  · let s : NonemptyFinset I := ⟨{a, b, c}, ⟨a, Finset.mem_insert_self a {b, c}⟩⟩
    refine ⟨s, ?_⟩
    rcases Finset.mem_insert.mp (h s).1 with hwa | hwb_c
    · simp [s, hwa, hβa]
    · rcases Finset.mem_insert.mp hwb_c with hwb | hwc
      · simp [s, hwb, hβb]
      · rw [Finset.mem_singleton.mp hwc]
        by_cases hca : c = a
        · simp [s, hca, hβa]
        · by_cases hcb : c = b
          · simp [s, hcb, hβb]
          · simp [s, hfix c hca hcb]
  · let s : NonemptyFinset I := ⟨{a, b, c}, ⟨a, Finset.mem_insert_self a {b, c}⟩⟩
    refine ⟨s, ?_⟩
    rcases Finset.mem_insert.mp (h s).1 with hwa | hwb_c
    · simp [s, hwa, hβa]
    · rcases Finset.mem_insert.mp hwb_c with hwb | hwc
      · simp [s, hwb, hβb]
      · simp [s, Finset.mem_singleton.mp hwc, hβc]

/-- When `3 ≤ ENat.card I`, one cannot require `∀ s : NonemptyFinset I, β (w s) ∉ s.1` alongside
internal `1`-quasi-invariance of all nonempty finite subsets. -/
theorem not_forall_apply_w_notMem_of_forall_intOneQuasiInvariant_finset {I : Type*} {β : I → I}
    {w : NonemptyFinset I → I} (hI : 3 ≤ ENat.card I)
    (h : ∀ s : NonemptyFinset I, w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set I) \ {w s}) s.1) :
    ¬ ∀ s : NonemptyFinset I, β (w s) ∉ s.1 := by
  intro hnot
  obtain ⟨s, hs⟩ := exists_apply_w_mem_of_forall_intOneQuasiInvariant_finset hI h
  exact hnot s hs

/-- Sharpness of `4 ≤ ENat.card I` for fixed-point existence: on `Fin 3`, a 3-cycle admits a
selector `w` making every nonempty finite subset internally `1`-quasi-invariant without any fixed
points. -/
theorem exists_fixedPointFree_intOneQuasiInvariant_finThree :
    ∃ (β : Fin 3 → Fin 3) (w : NonemptyFinset (Fin 3) → Fin 3),
      (∀ s : NonemptyFinset (Fin 3),
        w s ∈ s.1 ∧ Set.MapsTo β ((s.1 : Set (Fin 3)) \ {w s}) s.1) ∧
      ∀ x : Fin 3, β x ≠ x := by
  let β : Fin 3 → Fin 3 := fun x ↦ x + 1
  let w : NonemptyFinset (Fin 3) → Fin 3 := fun s ↦
    if 0 ∈ s.1 ∧ 1 ∉ s.1 then 0 else if 1 ∈ s.1 ∧ 2 ∉ s.1 then 1
      else if 2 ∈ s.1 ∧ 0 ∉ s.1 then 2 else s.1.min' s.2
  refine ⟨β, w, ?_, fun x ↦ by fin_cases x <;> decide⟩
  have hI : 3 ≤ ENat.card (Fin 3) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; exact le_rfl
  refine (forall_intOneQuasiInvariant_finset_iff hI).mpr
    (Or.inr (isFinsetQuasiInvariantCase2_iff.mpr
      ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
        fun x hx0 hx1 hx2 ↦ by fin_cases x <;> simp_all,
        case2_selector_clauses 0 1 2 (fun s ↦ s.1.min' s.2) (fun s ↦ s.1.min'_mem s.2)⟩))

end IntroductoryRemark

section ErratumCounterexample

/-- Non-identity self-map on `Fin 3` sending `0 ↦ 1`, `1 ↦ 2`, and `2 ↦ 2`. -/
def finThreeChain (x : Fin 3) : Fin 3 :=
  if x = 0 then 1 else 2

/-- Definitional unfolding of `finThreeChain`. -/
lemma finThreeChain_def (x : Fin 3) : finThreeChain x = if x = 0 then 1 else 2 := by rfl

/-- Evaluation of `finThreeChain` at `0`. -/
@[simp, grind =]
lemma finThreeChain_zero : finThreeChain 0 = 1 := by rfl

/-- Evaluation of `finThreeChain` at `1`. -/
@[simp, grind =]
lemma finThreeChain_one : finThreeChain 1 = 2 := by rfl

/-- Evaluation of `finThreeChain` at `2`. -/
@[simp, grind =]
lemma finThreeChain_two : finThreeChain 2 = 2 := by rfl

/-- `finThreeChain` is distinct from `id`. -/
lemma finThreeChain_ne_id : finThreeChain ≠ id := by
  intro h
  have h0 : finThreeChain 0 = id 0 := congrFun h 0
  rw [finThreeChain_zero, id_eq] at h0
  exact one_ne_zero h0

/-- Selector `NonemptyFinset (Fin 3) → Fin 3` for `finThreeChain` choosing `0` on `Finset.univ`,
`1` when `1 ∈ s.1 ∧ 2 ∉ s.1`, `0` when `0 ∈ s.1 ∧ 1 ∉ s.1`, and `s.1.min' s.2` otherwise. -/
def finThreeChainWitness (s : NonemptyFinset (Fin 3)) : Fin 3 :=
  if s.1 = Finset.univ then 0
  else if 1 ∈ s.1 ∧ 2 ∉ s.1 then 1
  else if 0 ∈ s.1 ∧ 1 ∉ s.1 then 0
  else s.1.min' s.2

/-- Definitional unfolding of `finThreeChainWitness`. -/
lemma finThreeChainWitness_def (s : NonemptyFinset (Fin 3)) :
    finThreeChainWitness s =
      if s.1 = Finset.univ then 0
      else if 1 ∈ s.1 ∧ 2 ∉ s.1 then 1
      else if 0 ∈ s.1 ∧ 1 ∉ s.1 then 0
      else s.1.min' s.2 := by rfl

/-- Evaluation of `finThreeChainWitness` when `s.1 = Finset.univ`. -/
lemma finThreeChainWitness_of_eq_univ (s : NonemptyFinset (Fin 3)) (hs : s.1 = Finset.univ) :
    finThreeChainWitness s = 0 := by
  rw [finThreeChainWitness_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hs).elim

/-- `(finThreeChain, finThreeChainWitness)` satisfies the repaired Case 1 predicate. -/
theorem isFinsetQuasiInvariantCase1_finThreeChain :
    IsFinsetQuasiInvariantCase1 finThreeChain finThreeChainWitness := by
  rw [isFinsetQuasiInvariantCase1_iff]
  refine ⟨0, 1, 2, finThreeChain_zero, finThreeChain_one, fun x hx0 hx1 ↦ ?_, fun s ↦ ?_⟩
  · fin_cases x
    · exact (hx0 rfl).elim
    · exact (hx1 rfl).elim
    · exact finThreeChain_two
  · rw [finThreeChainWitness_def]
    refine ⟨?_, fun h0 h1 ↦ ?_, fun h1 h2 ↦ ?_⟩
    · split_ifs with c1 c2 c3
      · exact c1 ▸ Finset.mem_univ 0
      · exact c2.1
      · exact c3.1
      · exact s.1.min'_mem s.2
    · have huniv : s.1 ≠ Finset.univ := fun hu ↦ h1 (hu ▸ Finset.mem_univ 1)
      rw [ite_eq_right_iff.mpr fun h ↦ (huniv h).elim,
        ite_eq_right_iff.mpr fun h ↦ (h1 h.1).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨h0, h1⟩).elim]
    · have huniv : s.1 ≠ Finset.univ := fun hu ↦ h2 (hu ▸ Finset.mem_univ 2)
      rw [ite_eq_right_iff.mpr fun h ↦ (huniv h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨h1, h2⟩).elim]

/-- Counterexample showing the `c ∉ s.1` guard is necessary in Case 1: `(finThreeChain,
finThreeChainWitness)` makes every nonempty subset of `Fin 3` internally `1`-quasi-invariant with
`finThreeChain ≠ id`, yet for every Case 1 parametrization `(a, b, c)` of `finThreeChain` there
exists `s` containing `{a, b}` with `finThreeChainWitness s ≠ b` (namely `s = Finset.univ`), and
`IsFinsetQuasiInvariantCase2` fails. -/
theorem prop5_1_case1_w_counterexample :
    3 ≤ ENat.card (Fin 3) ∧
    (∀ s : NonemptyFinset (Fin 3),
      finThreeChainWitness s ∈ s.1 ∧
        Set.MapsTo finThreeChain ((s.1 : Set (Fin 3)) \ {finThreeChainWitness s}) s.1) ∧
    finThreeChain ≠ id ∧
    (∀ a b c : Fin 3, finThreeChain a = b → finThreeChain b = c →
      (∀ x : Fin 3, x ≠ a → x ≠ b → finThreeChain x = x) →
      ∃ s : NonemptyFinset (Fin 3), a ∈ s.1 ∧ b ∈ s.1 ∧ finThreeChainWitness s ≠ b) ∧
    ¬ IsFinsetQuasiInvariantCase2 finThreeChain finThreeChainWitness := by
  have hI : 3 ≤ ENat.card (Fin 3) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; exact le_rfl
  refine ⟨hI, (forall_intOneQuasiInvariant_finset_iff hI).mpr
    (Or.inl isFinsetQuasiInvariantCase1_finThreeChain), finThreeChain_ne_id, ?_, fun hcase2 ↦
      not_isFinsetQuasiInvariantCase1_and_case2
        ⟨isFinsetQuasiInvariantCase1_finThreeChain, hcase2⟩⟩
  intro a b _ hβa _ hfix
  fin_cases a
  · have hb : b = 1 := hβa.symm.trans finThreeChain_zero
    subst hb
    refine ⟨⟨Finset.univ, Finset.univ_nonempty⟩, Finset.mem_univ 0, Finset.mem_univ 1, ?_⟩
    rw [finThreeChainWitness_of_eq_univ _ rfl]
    decide
  · have h0 : finThreeChain 0 = 0 := hfix 0 (by decide) (by rw [← hβa]; decide)
    rw [finThreeChain_zero] at h0; exact (one_ne_zero h0).elim
  · have h0 : finThreeChain 0 = 0 := hfix 0 (by decide) (by rw [← hβa]; decide)
    rw [finThreeChain_zero] at h0; exact (one_ne_zero h0).elim

end ErratumCounterexample

section NatWitnesses

/-- Concrete Case 1 self-map on `ℕ`: `0 ↦ 1`, `1 ↦ 2`, and `n + 2 ↦ n + 2`. -/
def natChainMap : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => n + 2

/-- Definitional unfolding of `natChainMap`. -/
lemma natChainMap_def (n : ℕ) :
    natChainMap n = match n with | 0 => 1 | 1 => 2 | m + 2 => m + 2 := by rfl

/-- Evaluation of `natChainMap` at `0`. -/
@[simp, grind =]
lemma natChainMap_zero : natChainMap 0 = 1 := by rfl

/-- Evaluation of `natChainMap` at `1`. -/
@[simp, grind =]
lemma natChainMap_one : natChainMap 1 = 2 := by rfl

/-- Evaluation of `natChainMap` on `n + 2`. -/
@[simp, grind =]
lemma natChainMap_add_two (n : ℕ) : natChainMap (n + 2) = n + 2 := by rfl

/-- Evaluation of `natChainMap` for `2 ≤ n`. -/
lemma natChainMap_of_two_le {n : ℕ} (hn : 2 ≤ n) : natChainMap n = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact natChainMap_add_two m

/-- `natChainMap` is distinct from `id`. -/
lemma natChainMap_ne_id : natChainMap ≠ id := by
  intro h
  have h0 : natChainMap 0 = id 0 := congrFun h 0
  rw [natChainMap_zero, id_eq] at h0
  exact one_ne_zero h0

/-- Explicit selector `NonemptyFinset ℕ → ℕ` for `natChainMap`. -/
def natChainWitness (s : NonemptyFinset ℕ) : ℕ :=
  if 0 ∈ s.1 ∧ 1 ∉ s.1 then 0 else if 1 ∈ s.1 ∧ 2 ∉ s.1 then 1 else s.1.min' s.2

/-- Definitional unfolding of `natChainWitness`. -/
lemma natChainWitness_def (s : NonemptyFinset ℕ) :
    natChainWitness s =
      if 0 ∈ s.1 ∧ 1 ∉ s.1 then 0
      else if 1 ∈ s.1 ∧ 2 ∉ s.1 then 1
      else s.1.min' s.2 := by rfl

/-- `(natChainMap, natChainWitness)` satisfies `IsFinsetQuasiInvariantCase1` on `ℕ`. -/
theorem isFinsetQuasiInvariantCase1_natChain :
    IsFinsetQuasiInvariantCase1 natChainMap natChainWitness := by
  rw [isFinsetQuasiInvariantCase1_iff]
  refine ⟨0, 1, 2, natChainMap_zero, natChainMap_one, fun x hx0 hx1 ↦
    natChainMap_of_two_le (by omega), fun s ↦ ?_⟩
  rw [natChainWitness_def]
  exact case1_selector_clauses 0 1 2 (fun t ↦ t.1.min' t.2) (fun t ↦ t.1.min'_mem t.2) s

/-- `(natChainMap, natChainWitness)` witnesses Case 1 on the infinite carrier `ℕ` while failing
Case 2. -/
theorem forall_intOneQuasiInvariant_finset_natChain :
    3 ≤ ENat.card ℕ ∧
    (∀ s : NonemptyFinset ℕ,
      natChainWitness s ∈ s.1 ∧
        Set.MapsTo natChainMap ((s.1 : Set ℕ) \ {natChainWitness s}) s.1) ∧
    natChainMap ≠ id ∧
    IsFinsetQuasiInvariantCase1 natChainMap natChainWitness ∧
    ¬ IsFinsetQuasiInvariantCase2 natChainMap natChainWitness := by
  have hI : 3 ≤ ENat.card ℕ := by rw [ENat.card_eq_top_of_infinite]; exact le_top
  exact ⟨hI, (forall_intOneQuasiInvariant_finset_iff hI).mpr
    (Or.inl isFinsetQuasiInvariantCase1_natChain), natChainMap_ne_id,
    isFinsetQuasiInvariantCase1_natChain, fun hcase2 ↦
      not_isFinsetQuasiInvariantCase1_and_case2 ⟨isFinsetQuasiInvariantCase1_natChain, hcase2⟩⟩

/-- Concrete Case 2 self-map on `ℕ`: `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0`, and `n + 3 ↦ n + 3`. -/
def natThreeCycleMap : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | n + 3 => n + 3

/-- Definitional unfolding of `natThreeCycleMap`. -/
lemma natThreeCycleMap_def (n : ℕ) :
    natThreeCycleMap n = match n with | 0 => 1 | 1 => 2 | 2 => 0 | m + 3 => m + 3 := by rfl

/-- Evaluation of `natThreeCycleMap` at `0`. -/
@[simp, grind =]
lemma natThreeCycleMap_zero : natThreeCycleMap 0 = 1 := by rfl

/-- Evaluation of `natThreeCycleMap` at `1`. -/
@[simp, grind =]
lemma natThreeCycleMap_one : natThreeCycleMap 1 = 2 := by rfl

/-- Evaluation of `natThreeCycleMap` at `2`. -/
@[simp, grind =]
lemma natThreeCycleMap_two : natThreeCycleMap 2 = 0 := by rfl

/-- Evaluation of `natThreeCycleMap` on `n + 3`. -/
@[simp, grind =]
lemma natThreeCycleMap_add_three (n : ℕ) : natThreeCycleMap (n + 3) = n + 3 := by rfl

/-- Evaluation of `natThreeCycleMap` for `3 ≤ n`. -/
lemma natThreeCycleMap_of_three_le {n : ℕ} (hn : 3 ≤ n) : natThreeCycleMap n = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact natThreeCycleMap_add_three m

/-- `natThreeCycleMap` is distinct from `id`. -/
lemma natThreeCycleMap_ne_id : natThreeCycleMap ≠ id := by
  intro h
  have h0 : natThreeCycleMap 0 = id 0 := congrFun h 0
  rw [natThreeCycleMap_zero, id_eq] at h0
  exact one_ne_zero h0

/-- Explicit selector `NonemptyFinset ℕ → ℕ` for `natThreeCycleMap`. -/
def natThreeCycleWitness (s : NonemptyFinset ℕ) : ℕ :=
  if 0 ∈ s.1 ∧ 1 ∉ s.1 then 0 else if 1 ∈ s.1 ∧ 2 ∉ s.1 then 1
    else if 2 ∈ s.1 ∧ 0 ∉ s.1 then 2 else s.1.min' s.2

/-- Definitional unfolding of `natThreeCycleWitness`. -/
lemma natThreeCycleWitness_def (s : NonemptyFinset ℕ) :
    natThreeCycleWitness s =
      if 0 ∈ s.1 ∧ 1 ∉ s.1 then 0
      else if 1 ∈ s.1 ∧ 2 ∉ s.1 then 1
      else if 2 ∈ s.1 ∧ 0 ∉ s.1 then 2
      else s.1.min' s.2 := by rfl

/-- `(natThreeCycleMap, natThreeCycleWitness)` satisfies `IsFinsetQuasiInvariantCase2` on `ℕ`. -/
theorem isFinsetQuasiInvariantCase2_natThreeCycle :
    IsFinsetQuasiInvariantCase2 natThreeCycleMap natThreeCycleWitness := by
  rw [isFinsetQuasiInvariantCase2_iff]
  refine ⟨0, 1, 2, by omega, by omega, by omega,
    natThreeCycleMap_zero, natThreeCycleMap_one, natThreeCycleMap_two,
    fun x hx0 hx1 hx2 ↦ natThreeCycleMap_of_three_le (by omega), fun s ↦ ?_⟩
  rw [natThreeCycleWitness_def]
  exact case2_selector_clauses 0 1 2 (fun t ↦ t.1.min' t.2) (fun t ↦ t.1.min'_mem t.2) s

/-- `(natThreeCycleMap, natThreeCycleWitness)` witnesses Case 2 on the infinite carrier `ℕ` while
failing Case 1. -/
theorem forall_intOneQuasiInvariant_finset_natThreeCycle :
    3 ≤ ENat.card ℕ ∧
    (∀ s : NonemptyFinset ℕ,
      natThreeCycleWitness s ∈ s.1 ∧
        Set.MapsTo natThreeCycleMap ((s.1 : Set ℕ) \ {natThreeCycleWitness s}) s.1) ∧
    natThreeCycleMap ≠ id ∧
    IsFinsetQuasiInvariantCase2 natThreeCycleMap natThreeCycleWitness ∧
    ¬ IsFinsetQuasiInvariantCase1 natThreeCycleMap natThreeCycleWitness := by
  have hI : 3 ≤ ENat.card ℕ := by rw [ENat.card_eq_top_of_infinite]; exact le_top
  exact ⟨hI, (forall_intOneQuasiInvariant_finset_iff hI).mpr
    (Or.inr isFinsetQuasiInvariantCase2_natThreeCycle), natThreeCycleMap_ne_id,
    isFinsetQuasiInvariantCase2_natThreeCycle, fun hcase1 ↦
      not_isFinsetQuasiInvariantCase1_and_case2
        ⟨hcase1, isFinsetQuasiInvariantCase2_natThreeCycle⟩⟩

end NatWitnesses

end Papers.arxiv_2210_11412
