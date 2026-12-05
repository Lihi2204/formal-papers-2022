module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi and Samir Kabbaj,
   "Functions with a maximal number of finite invariant or internally-1-quasi-invariant sets or
   supersets", arXiv:2210.11412, https://arxiv.org/abs/2210.11412 (2023). Original paper
   copyright (c) 2023 Nizar El Idrissi and Samir Kabbaj, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_11412.Basic

/-!
# Self-Maps Preserving Large Finite Subsets and Closed Intervals in `ℕ`

This module formalizes the characterizations of self-maps that preserve all finite subsets of
cardinality at least `k`, and of self-maps on `ℕ` that preserve all closed intervals of cardinality
at least `k`:

1. **Preservation of all finite subsets of size `≥ k`**: when `1 ≤ k` and `(k : ℕ∞) < ENat.card I`,
   a self-map `α : I → I` maps every `s : Finset I` with `k ≤ s.card` into itself if and only if
   `α = id`; when `(k : ℕ∞) = ENat.card I`, `Finset.univ` is the unique finite subset of size at
   least `k` and every `α : I → I` preserves it. Both regimes are witnessed concretely on `Fin 3`
   at `k = 2` versus `k = 3` via `finThreeZeroToOne`.
2. **Preservation of all finite closed intervals of size `≥ k` in `ℕ`**: for every `k ≥ 1`, a
   self-map `α : ℕ → ℕ` preserves every closed interval `[a, b]` (`a ≤ b`) of cardinality at least
   `k` if and only if `x ≤ α x ≤ max x (k - 1)` for all `x : ℕ` (equivalently, `x ≤ α x ≤ k - 1`
   on the left-boundary region `x < k - 1` and `α x = x` for all `x ≥ k - 1`), formulated both on
   `Finset.Icc a b` and on `NatInterval`. At `k = 1` this forces `α = id`, whereas for
   every `k ≥ 2` the non-identity map `leftShiftZero` (`0 ↦ 1`, `n + 1 ↦ n + 1`) preserves
   all closed intervals of cardinality at least `k`.

## Main declarations

- `eq_id_of_forall_mapsTo_finset_card_ge`,
  `forall_mapsTo_finset_card_ge_iff_eq_id`: preserving all `Finset I` of size `≥ k` when
  `1 ≤ k` and `(k : ℕ∞) < ENat.card I` characterizes `α = id`.
- `forall_mapsTo_finset_of_card_eq`: when `(k : ℕ∞) = ENat.card I`, every `α : I → I`
  preserves all `Finset I` of size `≥ k`.
- `finThreeZeroToOne`, `forall_mapsTo_finset_card_ge_three_finThreeZeroToOne`,
  `forall_mapsTo_finset_card_ge_two_finThree_iff`,
  `not_forall_mapsTo_finset_card_ge_two_finThreeZeroToOne`: concrete `Fin 3` witnesses for
  both cardinality regimes (`k = 3` vs. `k = 2`).
- `forall_mapsTo_Icc_card_ge_iff`,
  `forall_mapsTo_Icc_card_ge_iff_lt_and_ge`,
  `forall_mapsTo_natInterval_card_ge_iff`: sharp characterization of maps `α : ℕ → ℕ`
  preserving all closed intervals of size `≥ k` (`1 ≤ k`).
- `eq_id_of_forall_mapsTo_Icc_card_ge_one`,
  `forall_mapsTo_natInterval_card_ge_one_iff_eq_id`: specialization to `k = 1` forcing
  `α = id`.
- `leftShiftZero`, `forall_mapsTo_Icc_card_ge_leftShiftZero`,
  `forall_mapsTo_Icc_card_ge_two_leftShiftZero`, `prop4_2_counterexample`,
  `prop4_2_counterexample_natInterval`: left-boundary counterexamples on `ℕ` for all
  `k ≥ 2`.

## Source correspondence

Corresponds to `article.tex`, Section 4 (lines 433–470):

- `\label{propCharMapPreservingSets}` (lines 441–453):
  `eq_id_of_forall_mapsTo_finset_card_ge`,
  `forall_mapsTo_finset_card_ge_iff_eq_id`,
  `forall_mapsTo_finset_of_card_eq`,
  `finThreeZeroToOne`,
  `forall_mapsTo_finset_card_ge_three_finThreeZeroToOne`,
  `forall_mapsTo_finset_card_ge_two_finThree_iff`,
  `not_forall_mapsTo_finset_card_ge_two_finThreeZeroToOne`.
- `\label{propCharMapPreservingInt}` (lines 459–468):
  `forall_mapsTo_Icc_card_ge_iff`,
  `forall_mapsTo_Icc_card_ge_iff_lt_and_ge`,
  `forall_mapsTo_natInterval_card_ge_iff`,
  `eq_id_of_forall_mapsTo_Icc_card_ge_one`,
  `forall_mapsTo_natInterval_card_ge_one_iff_eq_id`,
  `leftShiftZero`,
  `forall_mapsTo_Icc_card_ge_leftShiftZero`,
  `forall_mapsTo_Icc_card_ge_two_leftShiftZero`,
  `prop4_2_counterexample`,
  `prop4_2_counterexample_natInterval`.
-/

@[expose] public section

namespace Papers.arxiv_2210_11412

open Dynamics

section PreservingFinsets

/-- If `1 ≤ k`, `(k : ℕ∞) < ENat.card I`, and `α : I → I` maps every finite subset of `I` of
cardinality at least `k` into itself, then `α = id`. -/
theorem eq_id_of_forall_mapsTo_finset_card_ge {I : Type*} {α : I → I} {k : ℕ}
    (hk1 : 1 ≤ k) (hkI : (k : ℕ∞) < ENat.card I)
    (h : ∀ s : Finset I, k ≤ s.card → Set.MapsTo α s s) : α = id := by
  classical
  funext a
  dsimp only [id]
  by_contra hne
  have hex : ∃ t : Finset I, a ∉ t ∧ α a ∉ t ∧ t.card = k - 1 := by
    rcases finite_or_infinite I with hfin | hinf
    · let _inst : Fintype I := Fintype.ofFinite I
      have hk_lt : k < Fintype.card I :=
        Nat.cast_lt.mp (hkI.trans_eq ENat.card_eq_coe_fintype_card)
      let u : Finset I := (Finset.univ.erase a).erase (α a)
      have ha_mem : a ∈ (Finset.univ : Finset I) := Finset.mem_univ a
      have hαa_mem : α a ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (α a)⟩
      have hu_card : k - 1 ≤ u.card := by
        have hc1 : (Finset.univ.erase a).card = Fintype.card I - 1 :=
          Finset.card_erase_of_mem ha_mem
        have hc2 : u.card = (Finset.univ.erase a).card - 1 :=
          Finset.card_erase_of_mem hαa_mem
        omega
      obtain ⟨t, htu, ht_card⟩ := Finset.exists_subset_card_eq hu_card
      refine ⟨t, fun hat ↦ ?_, fun hαat ↦ Finset.notMem_erase (α a) _ (htu hαat), ht_card⟩
      have hau : a ∈ u := htu hat
      exact Finset.notMem_erase a _ (Finset.mem_of_mem_erase hau)
    · let J := ↥(Set.univ \ ({a, α a} : Set I))
      have hJ_inf : (Set.univ \ ({a, α a} : Set I)).Infinite :=
        Set.infinite_univ.sdiff ((Set.finite_singleton (α a)).insert a)
      let _instJ : Infinite J := hJ_inf.to_subtype
      obtain ⟨t₀, ht₀_card⟩ := Infinite.exists_subset_card_eq J (k - 1)
      let t : Finset I := t₀.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨t, ?_, ?_, (Finset.card_map _).trans ht₀_card⟩
      · rintro hat
        rcases Finset.mem_map.mp hat with ⟨⟨x, _, hx_not⟩, _, hxa⟩
        dsimp only [Function.Embedding.coeFn_mk] at hxa
        exact hx_not (Or.inl hxa)
      · rintro hαat
        rcases Finset.mem_map.mp hαat with ⟨⟨x, _, hx_not⟩, _, hxa⟩
        dsimp only [Function.Embedding.coeFn_mk] at hxa
        exact hx_not (Or.inr (Set.mem_singleton_iff.mpr hxa))
  obtain ⟨t, hat, hαat, ht_card⟩ := hex
  let s : Finset I := insert a t
  have hs_card : k ≤ s.card := by
    rw [Finset.card_insert_of_notMem hat, ht_card, Nat.sub_add_cancel hk1]
  have hαa_s : α a ∈ s :=
    Finset.mem_coe.mp (h s hs_card (Finset.mem_coe.mpr (Finset.mem_insert_self a t)))
  rcases Finset.mem_insert.mp hαa_s with heq | hmem
  · exact hne heq
  · exact hαat hmem

/-- Under `1 ≤ k` and `(k : ℕ∞) < ENat.card I`, a self-map `α : I → I` preserves every finite
subset of cardinality at least `k` if and only if `α = id`. -/
theorem forall_mapsTo_finset_card_ge_iff_eq_id {I : Type*} {α : I → I} {k : ℕ}
    (hk1 : 1 ≤ k) (hkI : (k : ℕ∞) < ENat.card I) :
    (∀ s : Finset I, k ≤ s.card → Set.MapsTo α s s) ↔ α = id :=
  ⟨eq_id_of_forall_mapsTo_finset_card_ge hk1 hkI, fun h s _ ↦ h ▸ Set.mapsTo_id (s : Set I)⟩

/-- If `(k : ℕ∞) = ENat.card I`, then every self-map `α : I → I` preserves every finite subset of
`I` of cardinality at least `k`. -/
theorem forall_mapsTo_finset_of_card_eq {I : Type*} (α : I → I) {k : ℕ}
    (hkI : (k : ℕ∞) = ENat.card I) :
    ∀ s : Finset I, k ≤ s.card → Set.MapsTo α s s := by
  have hfin : Finite I := ENat.card_lt_top.mp (hkI ▸ ENat.natCast_lt_top k)
  let _inst : Fintype I := Fintype.ofFinite I
  have hk_eq : k = Fintype.card I :=
    Nat.cast_injective (R := ℕ∞) (hkI.trans ENat.card_eq_coe_fintype_card)
  intro s hs
  have hs_univ : s = Finset.univ :=
    Finset.eq_univ_of_card s (le_antisymm (Finset.card_le_univ s) (hk_eq ▸ hs))
  rw [hs_univ]
  intro x _
  exact Finset.mem_coe.mpr (Finset.mem_univ (α x))

/-- The self-map on `Fin 3` sending `0` to `1` and fixing `1` and `2`. -/
def finThreeZeroToOne (x : Fin 3) : Fin 3 :=
  if x = 0 then 1 else x

/-- Definitional unfolding of `finThreeZeroToOne`. -/
lemma finThreeZeroToOne_def (x : Fin 3) :
    finThreeZeroToOne x = if x = 0 then 1 else x :=
  rfl

/-- Evaluation of `finThreeZeroToOne` at `0`. -/
@[simp, grind =]
lemma finThreeZeroToOne_zero : finThreeZeroToOne 0 = 1 :=
  rfl

/-- Evaluation of `finThreeZeroToOne` away from `0`. -/
@[simp, grind =]
lemma finThreeZeroToOne_of_ne_zero {x : Fin 3} (hx : x ≠ 0) :
    finThreeZeroToOne x = x :=
  ite_eq_right_iff.mpr fun h ↦ (hx h).elim

/-- `finThreeZeroToOne` is distinct from `id`. -/
lemma finThreeZeroToOne_ne_id : finThreeZeroToOne ≠ id := by
  intro h
  have h0 : finThreeZeroToOne 0 = id 0 := congrFun h 0
  rw [finThreeZeroToOne_zero, id_eq] at h0
  exact one_ne_zero h0

/-- On `Fin 3`, the non-identity map `finThreeZeroToOne` preserves every finite subset of
cardinality at least `3 = |Fin 3|`. -/
theorem forall_mapsTo_finset_card_ge_three_finThreeZeroToOne :
    (∀ s : Finset (Fin 3), 3 ≤ s.card → Set.MapsTo finThreeZeroToOne s s) ∧
      finThreeZeroToOne ≠ id :=
  ⟨forall_mapsTo_finset_of_card_eq finThreeZeroToOne
    (by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]), finThreeZeroToOne_ne_id⟩

/-- On `Fin 3`, preserving every finite subset of cardinality at least `2 < |Fin 3|` characterizes
the identity map. -/
theorem forall_mapsTo_finset_card_ge_two_finThree_iff (α : Fin 3 → Fin 3) :
    (∀ s : Finset (Fin 3), 2 ≤ s.card → Set.MapsTo α s s) ↔ α = id :=
  forall_mapsTo_finset_card_ge_iff_eq_id (by omega) (by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact Nat.cast_lt.mpr (by omega))

/-- `finThreeZeroToOne` does not preserve every size-`2` subset of `Fin 3`. -/
theorem not_forall_mapsTo_finset_card_ge_two_finThreeZeroToOne :
    ¬ ∀ s : Finset (Fin 3), 2 ≤ s.card → Set.MapsTo finThreeZeroToOne s s := by
  rw [forall_mapsTo_finset_card_ge_two_finThree_iff]
  exact finThreeZeroToOne_ne_id

end PreservingFinsets

section PreservingNatIntervals

/-- For `1 ≤ k`, a self-map `α : ℕ → ℕ` preserves every closed interval `Finset.Icc a b` (`a ≤ b`)
of cardinality at least `k` if and only if `x ≤ α x ≤ max x (k - 1)` for every `x : ℕ`. -/
theorem forall_mapsTo_Icc_card_ge_iff {α : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    (∀ a b : ℕ, a ≤ b → k ≤ (Finset.Icc a b).card →
      Set.MapsTo α (Finset.Icc a b) (Finset.Icc a b)) ↔
      ∀ x : ℕ, x ≤ α x ∧ α x ≤ max x (k - 1) := by
  constructor
  · intro h x
    refine ⟨?_, ?_⟩
    · have hcard : k ≤ (Finset.Icc x (x + (k - 1))).card := by
        rw [Nat.card_Icc]
        omega
      have hx_mem : x ∈ (Finset.Icc x (x + (k - 1)) : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right x (k - 1)⟩)
      exact (Finset.mem_Icc.mp (Finset.mem_coe.mp
        (h x (x + (k - 1)) (Nat.le_add_right x (k - 1)) hcard hx_mem))).1
    · let m : ℕ := max x (k - 1)
      have hm_le : m - (k - 1) ≤ m := Nat.sub_le m (k - 1)
      have hcard : k ≤ (Finset.Icc (m - (k - 1)) m).card := by
        rw [Nat.card_Icc]
        have hkm : k - 1 ≤ m := le_max_right x (k - 1)
        omega
      have hx_mem : x ∈ (Finset.Icc (m - (k - 1)) m : Set ℕ) := by
        refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, le_max_left x (k - 1)⟩)
        have hxm : x ≤ m := le_max_left x (k - 1)
        have hkm : k - 1 ≤ m := le_max_right x (k - 1)
        rcases le_total x (k - 1) with hxk | hkx
        · have hm_eq : m = k - 1 := max_eq_right hxk
          omega
        · have hm_eq : m = x := max_eq_left hkx
          omega
      exact (Finset.mem_Icc.mp (Finset.mem_coe.mp
        (h (m - (k - 1)) m hm_le hcard hx_mem))).2
  · intro h a b hab hcard x hx
    rw [Nat.card_Icc] at hcard
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hx)
    obtain ⟨hα1, hα2⟩ := h x
    refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hx1.trans hα1, hα2.trans ?_⟩)
    exact max_le hx2 (by omega)

/-- Equivalent boundary-versus-interior formulation: for `1 ≤ k`, `α : ℕ → ℕ` preserves every
closed interval `Finset.Icc a b` (`a ≤ b`) of cardinality at least `k` if and only if
`x ≤ α x ≤ k - 1` for all `x < k - 1` and `α x = x` for all `x ≥ k - 1`. -/
theorem forall_mapsTo_Icc_card_ge_iff_lt_and_ge {α : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    (∀ a b : ℕ, a ≤ b → k ≤ (Finset.Icc a b).card →
      Set.MapsTo α (Finset.Icc a b) (Finset.Icc a b)) ↔
      (∀ x < k - 1, x ≤ α x ∧ α x ≤ k - 1) ∧ ∀ x ≥ k - 1, α x = x := by
  rw [forall_mapsTo_Icc_card_ge_iff hk]
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := h x
      exact ⟨h1, h2.trans_eq (max_eq_right hx.le)⟩
    · obtain ⟨h1, h2⟩ := h x
      exact le_antisymm (h2.trans_eq (max_eq_left hx)) h1
  · rintro ⟨hlt, hge⟩ x
    by_cases hx : x < k - 1
    · obtain ⟨h1, h2⟩ := hlt x hx
      exact ⟨h1, h2.trans (le_max_right x (k - 1))⟩
    · have heq : α x = x := hge x (Nat.le_of_not_lt hx)
      exact ⟨heq.ge, heq.le.trans (le_max_left x (k - 1))⟩

/-- Characterization on `NatInterval`: for `1 ≤ k`, a self-map `α : ℕ → ℕ` preserves every
`s : NatInterval` of cardinality at least `k` if and only if `x ≤ α x ≤ max x (k - 1)` for
every `x : ℕ`. -/
theorem forall_mapsTo_natInterval_card_ge_iff {α : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) :
    (∀ s : NatInterval, k ≤ s.1.card → Set.MapsTo α s.1 s.1) ↔
      ∀ x : ℕ, x ≤ α x ∧ α x ≤ max x (k - 1) := by
  rw [← forall_mapsTo_Icc_card_ge_iff hk]
  constructor
  · intro hs a b hab hcard
    simpa only [NatInterval.icc_val] using hs (NatInterval.icc a b hab) hcard
  · intro hab s hcard
    rw [NatInterval.eq_icc_min_max s, NatInterval.icc_val] at hcard ⊢
    exact hab _ _ (Finset.min'_le _ _ (s.1.max'_mem s.nonempty)) hcard

/-- At `k = 1`, a self-map `α : ℕ → ℕ` preserves every closed interval `Finset.Icc a b` (`a ≤ b`)
of cardinality at least `1` if and only if `α = id`. -/
theorem eq_id_of_forall_mapsTo_Icc_card_ge_one {α : ℕ → ℕ} :
    (∀ a b : ℕ, a ≤ b → 1 ≤ (Finset.Icc a b).card →
      Set.MapsTo α (Finset.Icc a b) (Finset.Icc a b)) ↔ α = id := by
  rw [forall_mapsTo_Icc_card_ge_iff le_rfl, funext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [Nat.sub_self, max_eq_left (Nat.zero_le x), id_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- At `k = 1`, a self-map `α : ℕ → ℕ` preserves every `s : NatInterval` of cardinality at
least `1` if and only if `α = id`. -/
theorem forall_mapsTo_natInterval_card_ge_one_iff_eq_id {α : ℕ → ℕ} :
    (∀ s : NatInterval, 1 ≤ s.1.card → Set.MapsTo α s.1 s.1) ↔ α = id := by
  rw [forall_mapsTo_natInterval_card_ge_iff le_rfl,
    ← forall_mapsTo_Icc_card_ge_iff le_rfl, eq_id_of_forall_mapsTo_Icc_card_ge_one]

/-- Self-map on `ℕ` sending `0` to `1` and fixing every positive natural number `n + 1`. -/
def leftShiftZero : ℕ → ℕ
  | 0 => 1
  | n + 1 => n + 1

/-- Definitional unfolding of `leftShiftZero`. -/
lemma leftShiftZero_def (n : ℕ) :
    leftShiftZero n = match n with | 0 => 1 | m + 1 => m + 1 :=
  rfl

/-- Evaluation of `leftShiftZero` at `0`. -/
@[simp, grind =]
lemma leftShiftZero_zero : leftShiftZero 0 = 1 :=
  rfl

/-- Evaluation of `leftShiftZero` on `n + 1`. -/
@[simp, grind =]
lemma leftShiftZero_succ (n : ℕ) : leftShiftZero (n + 1) = n + 1 :=
  rfl

/-- `leftShiftZero` is distinct from `id`. -/
lemma leftShiftZero_ne_id : leftShiftZero ≠ id := by
  intro h
  have h0 : leftShiftZero 0 = id 0 := congrFun h 0
  rw [leftShiftZero_zero, id_eq] at h0
  exact one_ne_zero h0

/-- For every `k ≥ 2`, `leftShiftZero` preserves every closed interval `Finset.Icc a b`
(`a ≤ b`) of cardinality at least `k`. -/
theorem forall_mapsTo_Icc_card_ge_leftShiftZero {k : ℕ} (hk : 2 ≤ k) :
    ∀ a b : ℕ, a ≤ b → k ≤ (Finset.Icc a b).card →
      Set.MapsTo leftShiftZero (Finset.Icc a b) (Finset.Icc a b) := by
  rw [forall_mapsTo_Icc_card_ge_iff (by omega)]
  intro x
  cases x with
  | zero =>
    rw [leftShiftZero_zero, max_eq_right (Nat.zero_le (k - 1))]
    omega
  | succ n =>
    rw [leftShiftZero_succ]
    exact ⟨le_rfl, le_max_left (n + 1) (k - 1)⟩

/-- Concrete `k = 2` boundary witness: `leftShiftZero` preserves every closed interval
`Finset.Icc a b` (`a ≤ b`) of cardinality at least `2`, yet `leftShiftZero ≠ id`. -/
theorem forall_mapsTo_Icc_card_ge_two_leftShiftZero :
    (∀ a b : ℕ, a ≤ b → 2 ≤ (Finset.Icc a b).card →
      Set.MapsTo leftShiftZero (Finset.Icc a b) (Finset.Icc a b)) ∧
      leftShiftZero ≠ id :=
  ⟨forall_mapsTo_Icc_card_ge_leftShiftZero le_rfl, leftShiftZero_ne_id⟩

/-- For every `k ≥ 2`, there exists a non-identity map `α : ℕ → ℕ` that preserves every closed
interval `Finset.Icc a b` (`a ≤ b`) of cardinality at least `k`. -/
theorem prop4_2_counterexample (k : ℕ) (hk : 2 ≤ k) :
    ∃ α : ℕ → ℕ,
      (∀ a b : ℕ, a ≤ b → k ≤ (Finset.Icc a b).card →
        Set.MapsTo α (Finset.Icc a b) (Finset.Icc a b)) ∧ α ≠ id :=
  ⟨leftShiftZero, forall_mapsTo_Icc_card_ge_leftShiftZero hk, leftShiftZero_ne_id⟩

/-- `NatInterval` formulation of the `k ≥ 2` boundary counterexample: for every `k ≥ 2`,
there exists `α : ℕ → ℕ` with `α ≠ id` preserving every `s : NatInterval` of cardinality
at least `k`. -/
theorem prop4_2_counterexample_natInterval (k : ℕ) (hk : 2 ≤ k) :
    ∃ α : ℕ → ℕ,
      (∀ s : NatInterval, k ≤ s.1.card → Set.MapsTo α s.1 s.1) ∧ α ≠ id := by
  refine ⟨leftShiftZero, ?_, leftShiftZero_ne_id⟩
  rw [forall_mapsTo_natInterval_card_ge_iff (by omega),
    ← forall_mapsTo_Icc_card_ge_iff (by omega)]
  exact forall_mapsTo_Icc_card_ge_leftShiftZero hk

end PreservingNatIntervals

end Papers.arxiv_2210_11412
