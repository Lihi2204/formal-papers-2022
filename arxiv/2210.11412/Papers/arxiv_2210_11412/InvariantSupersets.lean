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

public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2210_11412.Basic

/-!
# Functions with a Maximal Number of Finite Invariant Supersets

This module characterizes self-maps admitting finite forward-invariant supersets for every nonempty
finite subset:

1. **General characterization on an arbitrary set `I`**: a pair `(α, G)` with `α : I → I` and
   `G : NonemptyFinset I → NonemptyFinset I` satisfies `s ⊆ G s` and `α(G s) ⊆ G s` for every
   nonempty finite set `s` if and only if all forward orbits of `α` are finite and `G s` is a
   union of forward orbits over `s ∪ H s` (`forall_invariant_superset_iff`).
2. **Maximum-element constraint on `ℕ`**: requiring additionally that `max(G s) ∈ α '' s` forces
   `α(α n) = α n ≥ n` (`alpha_idempotent_ge_self_of_max`) and infinitely many fixed
   points (`infinite_fixedPoints_of_forall_invariant_superset_max`), yielding a complete
   structural equivalence in terms of the strictly increasing fixed-point enumeration
   `Nat.nth (fun x ↦ α x = x)` (`forall_invariant_superset_max_iff`).
3. **Injective and bijective collapse and interval requirement for `P_2`**: any injective (in
   particular bijective) solution `(α, G)` equals `id`
   (`eq_id_of_injective_of_forall_invariant_superset_max`,
   `eq_id_of_bijective_of_forall_invariant_superset_max`), while the auxiliary `P_2`
   reduction holds on interval-valued `G` (`forall_interval_P2_succ_comp_of_injective`)
   and fails for general `NonemptyFinset`-valued `G`
   (`remark6_1_not_P2_counterexample`).
4. **Interval-superset characterization on `ℕ`**: restricting `G` to closed intervals
   `NatInterval` pins down `α` above its least fixed point `b 0`, enforces antitonicity of
   `j` on `[0, b 0)`, and bounds the lower endpoint `u s` between `u*(s)` and `min s`
   (`forall_interval_invariant_superset_max_iff`), witnessed on a concrete non-identity
   system with `b 0 = 2 > 0` (`exists_nontrivial_interval_invariant_superset_max`).

## Main declarations

- `forall_invariant_superset_iff`: characterization of pairs `(α, G)` assigning a finite
  `α`-invariant superset `G s` to every `s : NonemptyFinset I`.
- `alpha_idempotent_ge_self_of_max`,
  `infinite_fixedPoints_of_forall_invariant_superset_max`,
  `isLeast_sInf_lt_nth_fixedPoints`,
  `forall_invariant_superset_max_iff`: idempotence `α(α n) = α n ≥ n`, infinitude of fixed
  points, exactness of `r(a) = sInf {n | a < b n}`, and full characterization under
  `max(G s) ∈ α '' s` on `ℕ`.
- `eq_id_of_injective_of_forall_invariant_superset_max`,
  `eq_id_of_bijective_of_forall_invariant_superset_max`,
  `remark6_1_not_P2_counterexample`,
  `forall_interval_P2_succ_comp_of_injective`: collapse of injective/bijective `α` to
  `id`, counterexample to `P_2(Nat.succ ∘ α, G, u)` without the interval hypothesis, and validity
  of `P_2(Nat.succ ∘ α, G, u)` when `G` takes values in `NatInterval`.
- `isLeast_sInf_le_nth_zero_maxAlpha`,
  `forall_interval_invariant_superset_max_iff`,
  `nontrivialIntervalMaxMap`, `nontrivialIntervalMaxSuperset`,
  `exists_nontrivial_interval_invariant_superset_max`: exactness of `u*(s)`, full
  characterization for `G : NonemptyFinset ℕ → NatInterval`, and concrete non-trivial witness with
  positive least fixed point.

## Source correspondence

Corresponds to `article.tex`, Section 6 (lines 618–724):

- `\label{propCharMapPreservingSupersets}` (lines 623–638):
  `forall_invariant_superset_iff`.
- `\label{eq0}` (lines 660–665): `alpha_idempotent_ge_self_of_max`.
- `\label{propCharMapPreservingSupersetsWithMaxCondition}` (lines 644–676):
  `infinite_fixedPoints_of_forall_invariant_superset_max`,
  `isLeast_sInf_lt_nth_fixedPoints`,
  `forall_invariant_superset_max_iff`.
- Unlabelled remark in Section 6.2 (lines 678–683, and line 666):
  `eq_id_of_injective_of_forall_invariant_superset_max`,
  `eq_id_of_bijective_of_forall_invariant_superset_max`,
  `remark6_1_not_P2_counterexample`,
  `forall_interval_P2_succ_comp_of_injective`.
- `\label{propCharMapPreservingSupersetsWithMaxCondition2}` (lines 687–723):
  `isLeast_sInf_le_nth_zero_maxAlpha`,
  `forall_interval_invariant_superset_max_iff`,
  `nontrivialIntervalMaxMap`, `nontrivialIntervalMaxSuperset`,
  `exists_nontrivial_interval_invariant_superset_max`.
-/

@[expose] public section

namespace Papers.arxiv_2210_11412

open Dynamics

section GeneralInvariantSupersets

private lemma forwardOrbit_subset_of_mapsTo {I : Type*} {α : I → I} {S : Set I}
    (hmaps : Set.MapsTo α S S) {a : I} (ha : a ∈ S) :
    forwardOrbit α a ⊆ S := by
  intro y hy
  rcases mem_forwardOrbit_iff.mp hy with ⟨k, rfl⟩
  exact hmaps.iterate k ha

/-- A self-map `α : I → I` and assignment `G : NonemptyFinset I → NonemptyFinset I` satisfy
`s ⊆ G s` and `Set.MapsTo α (G s) (G s)` for every nonempty finite subset `s` of `I` if and only if
every forward orbit of `α` is finite and there exists `H : NonemptyFinset I → Finset I` expressing
each `G s` as the union of `forwardOrbit α a` over `a ∈ s ∪ H s`. -/
theorem forall_invariant_superset_iff {I : Type*} (α : I → I)
    (G : NonemptyFinset I → NonemptyFinset I) :
    (∀ s : NonemptyFinset I, s.1 ⊆ (G s).1 ∧ Set.MapsTo α (G s).1 (G s).1) ↔
      (∀ a : I, (forwardOrbit α a).Finite) ∧
        ∃ H : NonemptyFinset I → Finset I,
          ∀ s : NonemptyFinset I,
            ((G s).1 : Set I) = ⋃ a ∈ ((s.1 : Set I) ∪ H s), forwardOrbit α a := by
  constructor
  · intro h
    refine ⟨fun a ↦ ?_, fun s ↦ (G s).1, fun s ↦ ?_⟩
    · let sa : NonemptyFinset I := NonemptyFinset.singleton a
      have ha_mem : a ∈ ((G sa).1 : Set I) := by
        have hsub := (h sa).1
        rw [NonemptyFinset.singleton_val] at hsub
        exact Finset.mem_coe.mpr (hsub (Finset.mem_singleton_self a))
      exact (G sa).1.finite_toSet.subset (forwardOrbit_subset_of_mapsTo (h sa).2 ha_mem)
    · have hunion : ((s.1 : Set I) ∪ (G s).1) = ((G s).1 : Set I) :=
        Set.union_eq_right.mpr (Finset.coe_subset.mpr (h s).1)
      rw [hunion]
      apply Set.Subset.antisymm
      · intro x hx
        exact Set.mem_biUnion hx (mem_forwardOrbit_self α x)
      · exact Set.iUnion₂_subset fun a ha ↦ forwardOrbit_subset_of_mapsTo (h s).2 ha
  · intro h
    rcases h.2 with ⟨H, hH⟩
    intro s
    refine ⟨?_, ?_⟩
    · rw [← Finset.coe_subset, hH s]
      intro x hx
      exact Set.mem_biUnion (Or.inl hx) (mem_forwardOrbit_self α x)
    · intro x hx
      rw [hH s] at hx ⊢
      rcases Set.mem_iUnion₂.mp hx with ⟨a, ha, hxa⟩
      exact Set.mem_biUnion ha (mapsTo_forwardOrbit α a hxa)

end GeneralInvariantSupersets

section NatMaxInvariantSupersets

/-- If `α : ℕ → ℕ` and `G : NonemptyFinset ℕ → NonemptyFinset ℕ` satisfy `s ⊆ G s`,
`Set.MapsTo α (G s) (G s)`, and `max(G s) ∈ α '' s` for every `s : NonemptyFinset ℕ`, then `α` is
idempotent and extensive: `α (α n) = α n` and `n ≤ α n` for all `n : ℕ`. -/
theorem alpha_idempotent_ge_self_of_max {α : ℕ → ℕ}
    {G : NonemptyFinset ℕ → NonemptyFinset ℕ}
    (h : ∀ s : NonemptyFinset ℕ,
      s.1 ⊆ (G s).1 ∧ Set.MapsTo α (G s).1 (G s).1 ∧ (G s).1.max' (G s).2 ∈ α '' s.1) :
    ∀ n : ℕ, α (α n) = α n ∧ n ≤ α n := by
  have hmax_sing : ∀ m : ℕ,
      (G (NonemptyFinset.singleton m)).1.max' (G (NonemptyFinset.singleton m)).2 = α m := by
    intro m
    have hmem := (h (NonemptyFinset.singleton m)).2.2
    rw [NonemptyFinset.singleton_val, Finset.coe_singleton, Set.image_singleton,
      Set.mem_singleton_iff] at hmem
    exact hmem
  have hge : ∀ m : ℕ, m ≤ α m := by
    intro m
    let sm := NonemptyFinset.singleton m
    have hm_in : m ∈ (G sm).1 := by
      have hsub := (h sm).1
      rw [NonemptyFinset.singleton_val] at hsub
      exact hsub (Finset.mem_singleton_self m)
    rw [← hmax_sing m]
    exact Finset.le_max' (G sm).1 m hm_in
  intro n
  refine ⟨le_antisymm ?_ (hge (α n)), hge n⟩
  let sn := NonemptyFinset.singleton n
  have hαn_in : α n ∈ (G sn).1 := hmax_sing n ▸ Finset.max'_mem (G sn).1 (G sn).2
  have hααn_in : α (α n) ∈ (G sn).1 := (h sn).2.1 hαn_in
  exact (Finset.le_max' (G sn).1 (α (α n)) hααn_in).trans_eq (hmax_sing n)

/-- Under the hypotheses `s ⊆ G s`, `Set.MapsTo α (G s) (G s)`, and `max(G s) ∈ α '' s` for all
`s : NonemptyFinset ℕ`, the set `{x : ℕ | α x = x}` of fixed points of `α` is infinite. -/
theorem infinite_fixedPoints_of_forall_invariant_superset_max {α : ℕ → ℕ}
    {G : NonemptyFinset ℕ → NonemptyFinset ℕ}
    (h : ∀ s : NonemptyFinset ℕ,
      s.1 ⊆ (G s).1 ∧ Set.MapsTo α (G s).1 (G s).1 ∧ (G s).1.max' (G s).2 ∈ α '' s.1) :
    {x : ℕ | α x = x}.Infinite := by
  have hidem := alpha_idempotent_ge_self_of_max h
  intro hfin
  let N : ℕ := hfin.toFinset.sup id + 1
  have hfix : α N ∈ hfin.toFinset := hfin.mem_toFinset.mpr (hidem N).1
  have hle : α N ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hfix
  have hge : N ≤ α N := (hidem N).2
  omega

/-- When `{x : ℕ | α x = x}` is infinite and `b = Nat.nth (fun x ↦ α x = x)`, for every `a : ℕ`
the set `{n : ℕ | a < b n}` is nonempty with least element `sInf {n : ℕ | a < b n}`, which equals
`Nat.count (fun x ↦ α x = x) (a + 1)`. -/
theorem isLeast_sInf_lt_nth_fixedPoints {α : ℕ → ℕ} (hinf : {x : ℕ | α x = x}.Infinite)
    (a : ℕ) :
    IsLeast {n : ℕ | a < Nat.nth (fun x ↦ α x = x) n}
      (sInf {n : ℕ | a < Nat.nth (fun x ↦ α x = x) n}) ∧
      sInf {n : ℕ | a < Nat.nth (fun x ↦ α x = x) n} =
        Nat.count (fun x ↦ α x = x) (a + 1) := by
  let p : ℕ → Prop := fun x ↦ α x = x
  have hleast : IsLeast {n : ℕ | a < Nat.nth p n} (Nat.count p (a + 1)) := by
    refine ⟨?_, fun n hn ↦ ?_⟩
    · exact Nat.lt_of_succ_le (Nat.le_nth_count hinf (a + 1))
    · exact (Nat.count_le_iff_le_nth hinf).mpr (Nat.succ_le_of_lt hn)
  have heq : sInf {n : ℕ | a < Nat.nth p n} = Nat.count p (a + 1) := hleast.csInf_eq
  exact ⟨heq.symm ▸ hleast, heq⟩

/-- Characterization of pairs `(α, G)` with `α : ℕ → ℕ` and
`G : NonemptyFinset ℕ → NonemptyFinset ℕ` satisfying `s ⊆ G s`, `Set.MapsTo α (G s) (G s)`, and
`max(G s) ∈ α '' s` for every `s : NonemptyFinset ℕ`, in terms of the strictly increasing
enumeration `b = Nat.nth (fun x ↦ α x = x)` of fixed points of `α`, an index map `j : ℕ → ℕ`, and
an auxiliary finite-set family `H : NonemptyFinset ℕ → Finset ℕ`. -/
theorem forall_invariant_superset_max_iff (α : ℕ → ℕ)
    (G : NonemptyFinset ℕ → NonemptyFinset ℕ) :
    (∀ s : NonemptyFinset ℕ,
      s.1 ⊆ (G s).1 ∧ Set.MapsTo α (G s).1 (G s).1 ∧ (G s).1.max' (G s).2 ∈ α '' s.1) ↔
      {x : ℕ | α x = x}.Infinite ∧
        let b : ℕ → ℕ := Nat.nth (fun x ↦ α x = x)
        let r : ℕ → ℕ := fun a ↦ sInf {n : ℕ | a < b n}
        ∃ j : ℕ → ℕ,
          (∀ a : ℕ, α a = b (j a)) ∧
          (∀ n : ℕ, j (b n) = n) ∧
          (∀ a : ℕ, α a ≠ a → r a ≤ j a) ∧
          ∃ H : NonemptyFinset ℕ → Finset ℕ,
            (∀ s : NonemptyFinset ℕ, (G s).1 = (s.1 ∪ H s).biUnion (fun a ↦ {a, α a})) ∧
            (∀ s : NonemptyFinset ℕ, ∃ a ∈ s.1, ∀ x ∈ H s, j x ≤ j a) := by
  let p : ℕ → Prop := fun x ↦ α x = x
  constructor
  · intro h
    have hidem := alpha_idempotent_ge_self_of_max h
    have hinf : {x : ℕ | α x = x}.Infinite :=
      infinite_fixedPoints_of_forall_invariant_superset_max h
    refine ⟨hinf, ?_⟩
    dsimp only
    let b : ℕ → ℕ := Nat.nth (fun x ↦ α x = x)
    let r : ℕ → ℕ := fun a ↦ sInf {n : ℕ | a < b n}
    let j : ℕ → ℕ := fun a ↦ Nat.count (fun x ↦ α x = x) (α a)
    have hα : ∀ a : ℕ, α a = b (j a) :=
      fun a ↦ (Nat.nth_count (p := fun x ↦ α x = x) (hidem a).1).symm
    have hjb : ∀ n : ℕ, j (b n) = n := by
      intro n
      have hbfix : α (b n) = b n := Nat.nth_mem_of_infinite hinf n
      change Nat.count (fun x ↦ α x = x) (α (b n)) = n
      rw [hbfix]
      exact Nat.count_nth_of_infinite hinf n
    have hjr : ∀ a : ℕ, α a ≠ a → r a ≤ j a := by
      intro a hne
      have hlt : a < b (j a) := by
        rw [← hα a]
        exact lt_of_le_of_ne (hidem a).2 hne.symm
      exact Nat.sInf_le hlt
    refine ⟨j, hα, hjb, hjr, fun s ↦ (G s).1, fun s ↦ ?_, fun s ↦ ?_⟩
    · have hunion : s.1 ∪ (G s).1 = (G s).1 := Finset.union_eq_right.mpr (h s).1
      rw [hunion]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        exact ⟨x, hx, Or.inl rfl⟩
      · rintro ⟨a, ha, rfl | rfl⟩
        · exact ha
        · exact (h s).2.1 ha
    · rcases (h s).2.2 with ⟨a, ha_mem, ha_eq⟩
      refine ⟨a, Finset.mem_coe.mp ha_mem, fun x hx ↦ ?_⟩
      have hαx_le : α x ≤ α a := by
        rw [ha_eq]
        exact Finset.le_max' (G s).1 (α x) ((h s).2.1 hx)
      rw [hα x, hα a] at hαx_le
      exact (Nat.nth_le_nth hinf).mp hαx_le
  · rintro ⟨hinf, hrest⟩
    dsimp only at hrest
    rcases hrest with ⟨j, hα, _hjb, hjr, H, hG, hH⟩
    let b : ℕ → ℕ := Nat.nth p
    have hb_fix : ∀ n : ℕ, α (b n) = b n := fun n ↦ Nat.nth_mem_of_infinite hinf n
    have hb_mono : Monotone b := Nat.nth_monotone hinf
    have hidem : ∀ x : ℕ, α (α x) = α x := by
      intro x
      rw [hα x, hb_fix (j x)]
    have hge : ∀ x : ℕ, x ≤ α x := by
      intro x
      by_cases hfix : α x = x
      · exact hfix.ge
      · have hr_mem : x < b (sInf {n : ℕ | x < b n}) :=
          (isLeast_sInf_lt_nth_fixedPoints hinf x).1.1
        have hle : b (sInf {n : ℕ | x < b n}) ≤ b (j x) := hb_mono (hjr x hfix)
        rw [hα x]
        exact (hr_mem.trans_le hle).le
    intro s
    have hsub : s.1 ⊆ (G s).1 := by
      intro x hx
      rw [hG s, Finset.mem_biUnion]
      exact ⟨x, Finset.mem_union_left _ hx, Finset.mem_insert_self x {α x}⟩
    have hmaps : Set.MapsTo α (G s).1 (G s).1 := by
      intro y hy
      rw [Finset.mem_coe, hG s, Finset.mem_biUnion] at hy ⊢
      rcases hy with ⟨a, ha, hy_pair⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_pair
      refine ⟨a, ha, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hy_pair with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr (hidem a)
    refine ⟨hsub, hmaps, ?_⟩
    rcases hH s with ⟨a₀, ha₀_mem, ha₀_bound⟩
    let jMax : ℕ := (s.1.image j).max' (s.2.image j)
    have hjMax_mem : jMax ∈ s.1.image j := Finset.max'_mem _ (s.2.image j)
    rcases Finset.mem_image.mp hjMax_mem with ⟨aStar, haStar_mem, haStar_eq⟩
    have hj_le_s : ∀ z ∈ s.1, j z ≤ j aStar := by
      intro z hz
      rw [haStar_eq]
      exact Finset.le_max' (s.1.image j) (j z) (Finset.mem_image_of_mem j hz)
    have hj_le_all : ∀ w ∈ s.1 ∪ H s, j w ≤ j aStar := by
      intro w hw
      rcases Finset.mem_union.mp hw with hws | hwH
      · exact hj_le_s w hws
      · exact (ha₀_bound w hwH).trans (hj_le_s a₀ ha₀_mem)
    have hmax_eq : (G s).1.max' (G s).2 = α aStar := by
      apply le_antisymm
      · refine (Finset.max'_le_iff (G s).1 (G s).2).mpr fun y hy ↦ ?_
        rw [hG s, Finset.mem_biUnion] at hy
        rcases hy with ⟨w, hw, hy_pair⟩
        have hαw_le : α w ≤ α aStar := by
          rw [hα w, hα aStar]
          exact hb_mono (hj_le_all w hw)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_pair
        rcases hy_pair with hyw | hyw
        · rw [hyw]
          exact (hge w).trans hαw_le
        · rw [hyw]
          exact hαw_le
      · exact Finset.le_max' (G s).1 (α aStar) (hmaps (hsub haStar_mem))
    rw [hmax_eq]
    exact ⟨aStar, haStar_mem, rfl⟩

end NatMaxInvariantSupersets

section BijectiveCollapseAndCounterexample

/-- If `α : ℕ → ℕ` is injective and `(α, G)` satisfies `s ⊆ G s`, `Set.MapsTo α (G s) (G s)`, and
`max(G s) ∈ α '' s` for every `s : NonemptyFinset ℕ`, then `α = id`. -/
theorem eq_id_of_injective_of_forall_invariant_superset_max {α : ℕ → ℕ}
    {G : NonemptyFinset ℕ → NonemptyFinset ℕ}
    (h : ∀ s : NonemptyFinset ℕ,
      s.1 ⊆ (G s).1 ∧ Set.MapsTo α (G s).1 (G s).1 ∧ (G s).1.max' (G s).2 ∈ α '' s.1)
    (hinj : Function.Injective α) :
    α = id := by
  ext n
  exact hinj ((alpha_idempotent_ge_self_of_max h n).1)

/-- If `α : ℕ → ℕ` is bijective and `(α, G)` satisfies `s ⊆ G s`, `Set.MapsTo α (G s) (G s)`, and
`max(G s) ∈ α '' s` for every `s : NonemptyFinset ℕ`, then `α = id`. -/
theorem eq_id_of_bijective_of_forall_invariant_superset_max {α : ℕ → ℕ}
    {G : NonemptyFinset ℕ → NonemptyFinset ℕ}
    (h : ∀ s : NonemptyFinset ℕ,
      s.1 ⊆ (G s).1 ∧ Set.MapsTo α (G s).1 (G s).1 ∧ (G s).1.max' (G s).2 ∈ α '' s.1)
    (hbij : Function.Bijective α) :
    α = id :=
  eq_id_of_injective_of_forall_invariant_superset_max h hbij.injective

private lemma nat_succ_iterate_apply (a k : ℕ) : (Nat.succ^[k]) a = a + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    omega

/-- Explicit witness `α = id`, `G = id`, and `u s = s.1.max' s.2` showing that `α` is bijective,
`(α, G)` satisfies all max-superset hypotheses, `u s ∈ s.1` satisfies `α (u s) = max(G s)`, and
every `G s` contains an element with infinite `Nat.succ`-orbit, yet `(Nat.succ ∘ α)` fails to map
`(G s) \ {u s}` into `G s` (refuted at `s = {0, 2}`). -/
theorem remark6_1_not_P2_counterexample :
    let α : ℕ → ℕ := id
    let G : NonemptyFinset ℕ → NonemptyFinset ℕ := id
    let u : NonemptyFinset ℕ → ℕ := fun s ↦ s.1.max' s.2
    Function.Bijective α ∧
      (∀ s : NonemptyFinset ℕ,
        s.1 ⊆ (G s).1 ∧ Set.MapsTo α (G s).1 (G s).1 ∧ (G s).1.max' (G s).2 ∈ α '' s.1) ∧
      (∀ s : NonemptyFinset ℕ, u s ∈ s.1 ∧ α (u s) = (G s).1.max' (G s).2) ∧
      (∀ s : NonemptyFinset ℕ, ∃ a ∈ (G s).1, (forwardOrbit Nat.succ a).Infinite) ∧
      ¬ ∀ s : NonemptyFinset ℕ,
        u s ∈ s.1 ∧ s.1 ⊆ (G s).1 ∧
          Set.MapsTo (Nat.succ ∘ α) (((G s).1 : Set ℕ) \ {u s}) (G s).1 := by
  dsimp only
  refine ⟨Function.bijective_id, ?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨Finset.Subset.refl _, fun _ hx ↦ hx, ?_⟩
    exact ⟨s.1.max' s.2, Finset.max'_mem s.1 s.2, rfl⟩
  · intro s
    exact ⟨Finset.max'_mem s.1 s.2, rfl⟩
  · intro s
    rcases s.2 with ⟨a, ha⟩
    refine ⟨a, ha, (forwardOrbit_infinite_iff_injective Nat.succ a).mpr ?_⟩
    intro m n hmn
    dsimp only at hmn
    rw [nat_succ_iterate_apply, nat_succ_iterate_apply] at hmn
    omega
  · intro hP2
    let s02 : NonemptyFinset ℕ := NonemptyFinset.pair 0 2
    have hmaps := (hP2 s02).2.2
    have hmax_s02 : s02.1.max' s02.2 = 2 := by
      apply le_antisymm
      · refine (Finset.max'_le_iff s02.1 s02.2).mpr fun x hx ↦ ?_
        rcases NonemptyFinset.mem_pair_iff.mp hx with rfl | rfl <;> omega
      · exact Finset.le_max' s02.1 2 (NonemptyFinset.mem_pair_iff.mpr (Or.inr rfl))
    have h0_mem : (0 : ℕ) ∈ (s02.1 : Set ℕ) \ {s02.1.max' s02.2} := by
      rw [hmax_s02, NonemptyFinset.coe_pair]
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, true_and]
      omega
    have h1_mem : (Nat.succ ∘ (id : ℕ → ℕ)) 0 ∈ (s02.1 : Set ℕ) := hmaps h0_mem
    rw [NonemptyFinset.coe_pair] at h1_mem
    simp only [Function.comp_apply, id_eq, Nat.succ_eq_add_one, Nat.zero_add,
      Set.mem_insert_iff, Set.mem_singleton_iff] at h1_mem
    omega

/-- When `G : NonemptyFinset ℕ → NatInterval` is interval-valued and `α : ℕ → ℕ` is injective, any
`(α, G)` satisfying the max-superset hypotheses and any `u : NonemptyFinset ℕ → ℕ` with `u s ∈ s.1`
and `α (u s) = max(G s)` satisfy `(Nat.succ ∘ α)((G s) \ {u s}) ⊆ G s`. -/
theorem forall_interval_P2_succ_comp_of_injective {α : ℕ → ℕ}
    {G : NonemptyFinset ℕ → NatInterval}
    (h : ∀ s : NonemptyFinset ℕ,
      s.1 ⊆ (G s).1 ∧ Set.MapsTo α (G s).1 (G s).1 ∧ (G s).1.max' (G s).nonempty ∈ α '' s.1)
    (hinj : Function.Injective α) {u : NonemptyFinset ℕ → ℕ}
    (hu : ∀ s : NonemptyFinset ℕ, u s ∈ s.1 ∧ α (u s) = (G s).1.max' (G s).nonempty) :
    ∀ s : NonemptyFinset ℕ,
      u s ∈ s.1 ∧ s.1 ⊆ (G s).1 ∧
        Set.MapsTo (Nat.succ ∘ α) (((G s).1 : Set ℕ) \ {u s}) (G s).1 := by
  have hα_id : α = id :=
    eq_id_of_injective_of_forall_invariant_superset_max
      (G := fun s ↦ (G s).toNonemptyFinset) h hinj
  subst hα_id
  intro s
  refine ⟨(hu s).1, (h s).1, ?_⟩
  rintro x ⟨hxG, hxu⟩
  have hGs_eq : (G s).1 =
      Finset.Icc ((G s).1.min' (G s).nonempty) ((G s).1.max' (G s).nonempty) := by
    have heq := congrArg Subtype.val (NatInterval.eq_icc_min_max (G s))
    rwa [NatInterval.icc_val] at heq
  rw [Finset.mem_coe, hGs_eq, Finset.mem_Icc] at hxG ⊢
  have hu_eq : u s = (G s).1.max' (G s).nonempty := (hu s).2
  rw [Set.mem_singleton_iff, hu_eq] at hxu
  simp only [Function.comp_apply, id_eq, Nat.succ_eq_add_one]
  omega

end BijectiveCollapseAndCounterexample

section NatIntervalMaxInvariantSupersets

/-- When `{x : ℕ | α x = x}` is infinite and `Nat.nth (fun x ↦ α x = x) 0 ≤ α a` for all `a : ℕ`,
for every `s : NonemptyFinset ℕ` the set `{n : ℕ | n ≤ b 0 ∧ α n ≤ maxAlpha s}` is nonempty (it
contains `b 0`) and attains its least element at `sInf {n : ℕ | n ≤ b 0 ∧ α n ≤ maxAlpha s}`. -/
theorem isLeast_sInf_le_nth_zero_maxAlpha {α : ℕ → ℕ}
    (hinf : {x : ℕ | α x = x}.Infinite)
    (hge : ∀ a : ℕ, Nat.nth (fun x ↦ α x = x) 0 ≤ α a) (s : NonemptyFinset ℕ) :
    let b0 := Nat.nth (fun x ↦ α x = x) 0
    let maxAlpha := (s.1.image α).max' (s.2.image α)
    ({n : ℕ | n ≤ b0 ∧ α n ≤ maxAlpha}).Nonempty ∧
      IsLeast {n : ℕ | n ≤ b0 ∧ α n ≤ maxAlpha}
        (sInf {n : ℕ | n ≤ b0 ∧ α n ≤ maxAlpha}) := by
  dsimp only
  let b0 := Nat.nth (fun x ↦ α x = x) 0
  let maxAlpha := (s.1.image α).max' (s.2.image α)
  rcases s.2 with ⟨a, ha⟩
  have hb0_fix : α b0 = b0 := Nat.nth_mem_of_infinite hinf 0
  have hb0_le : b0 ≤ maxAlpha :=
    (hge a).trans (Finset.le_max' (s.1.image α) (α a) (Finset.mem_image_of_mem α ha))
  have hne : ({n : ℕ | n ≤ b0 ∧ α n ≤ maxAlpha}).Nonempty :=
    ⟨b0, le_rfl, hb0_fix.symm ▸ hb0_le⟩
  exact ⟨hne, Nat.sInf_mem hne, fun k hk ↦ Nat.sInf_le hk⟩

/-- Characterization of pairs `(α, G)` with `α : ℕ → ℕ` and
`G : NonemptyFinset ℕ → NatInterval` satisfying `s ⊆ G s`, `Set.MapsTo α (G s) (G s)`, and
`max(G s) ∈ α '' s` for every `s : NonemptyFinset ℕ`. -/
theorem forall_interval_invariant_superset_max_iff (α : ℕ → ℕ)
    (G : NonemptyFinset ℕ → NatInterval) :
    (∀ s : NonemptyFinset ℕ,
      s.1 ⊆ (G s).1 ∧ Set.MapsTo α (G s).1 (G s).1 ∧
        (G s).1.max' (G s).nonempty ∈ α '' s.1) ↔
      {x : ℕ | α x = x}.Infinite ∧
        let b : ℕ → ℕ := Nat.nth (fun x ↦ α x = x)
        let r : ℕ → ℕ := fun a ↦ sInf {n : ℕ | a < b n}
        let maxAlpha : NonemptyFinset ℕ → ℕ := fun s ↦ (s.1.image α).max' (s.2.image α)
        let uStar : NonemptyFinset ℕ → ℕ :=
          fun s ↦ sInf {n : ℕ | n ≤ b 0 ∧ α n ≤ maxAlpha s}
        ∃ j : ℕ → ℕ,
          (∀ a : ℕ, α a = b (j a)) ∧
          (∀ n : ℕ, j (b n) = n) ∧
          (∀ a : ℕ, b 0 < a → α a ≠ a → j a = r a) ∧
          AntitoneOn j (Set.Iio (b 0)) ∧
          ∃ u : NonemptyFinset ℕ → ℕ,
            ∀ s : NonemptyFinset ℕ,
              (G s).1 = Finset.Icc (u s) (maxAlpha s) ∧
                uStar s ≤ u s ∧ u s ≤ s.1.min' s.2 := by
  let p : ℕ → Prop := fun x ↦ α x = x
  constructor
  · intro h
    have hG' : ∀ s : NonemptyFinset ℕ,
        s.1 ⊆ ((G s).toNonemptyFinset).1 ∧
          Set.MapsTo α ((G s).toNonemptyFinset).1 ((G s).toNonemptyFinset).1 ∧
          ((G s).toNonemptyFinset).1.max' ((G s).toNonemptyFinset).2 ∈ α '' s.1 := h
    have hidem := alpha_idempotent_ge_self_of_max hG'
    have hinf : {x : ℕ | α x = x}.Infinite :=
      infinite_fixedPoints_of_forall_invariant_superset_max hG'
    refine ⟨hinf, ?_⟩
    dsimp only
    let b : ℕ → ℕ := Nat.nth (fun x ↦ α x = x)
    let r : ℕ → ℕ := fun a ↦ sInf {n : ℕ | a < b n}
    let maxAlpha : NonemptyFinset ℕ → ℕ := fun s ↦ (s.1.image α).max' (s.2.image α)
    let uStar : NonemptyFinset ℕ → ℕ := fun s ↦ sInf {n : ℕ | n ≤ b 0 ∧ α n ≤ maxAlpha s}
    let j : ℕ → ℕ := fun a ↦ Nat.count (fun x ↦ α x = x) (α a)
    let u : NonemptyFinset ℕ → ℕ := fun s ↦ (G s).1.min' (G s).nonempty
    have hb_fix : ∀ n : ℕ, α (b n) = b n := fun n ↦ Nat.nth_mem_of_infinite hinf n
    have hb_mono : Monotone b := Nat.nth_monotone hinf
    have hα : ∀ a : ℕ, α a = b (j a) :=
      fun a ↦ (Nat.nth_count (p := fun x ↦ α x = x) (hidem a).1).symm
    have hjb : ∀ n : ℕ, j (b n) = n := by
      intro n
      change Nat.count (fun x ↦ α x = x) (α (b n)) = n
      rw [hb_fix n]
      exact Nat.count_nth_of_infinite hinf n
    have hge_b0 : ∀ a : ℕ, b 0 ≤ α a := by
      intro a
      rw [hα a]
      exact hb_mono (Nat.zero_le (j a))
    have hGs_max : ∀ s : NonemptyFinset ℕ, (G s).1.max' (G s).nonempty = maxAlpha s := by
      intro s
      apply le_antisymm
      · rcases (h s).2.2 with ⟨a, ha_mem, ha_eq⟩
        rw [← ha_eq]
        exact Finset.le_max' (s.1.image α) (α a)
          (Finset.mem_image_of_mem α (Finset.mem_coe.mp ha_mem))
      · refine (Finset.max'_le_iff (s.1.image α) (s.2.image α)).mpr fun y hy ↦ ?_
        rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
        exact Finset.le_max' (G s).1 (α a) ((h s).2.1 ((h s).1 ha))
    have hGs_icc : ∀ s : NonemptyFinset ℕ, (G s).1 = Finset.Icc (u s) (maxAlpha s) := by
      intro s
      have heq := congrArg Subtype.val (NatInterval.eq_icc_min_max (G s))
      rw [NatInterval.icc_val, hGs_max s] at heq
      exact heq
    have hu_hi : ∀ s : NonemptyFinset ℕ, u s ≤ s.1.min' s.2 := by
      intro s
      exact Finset.min'_le (G s).1 (s.1.min' s.2) ((h s).1 (Finset.min'_mem s.1 s.2))
    have hu_lo : ∀ s : NonemptyFinset ℕ, uStar s ≤ u s := by
      intro s
      by_cases hus_le : u s ≤ b 0
      · have hu_mem : u s ∈ (G s).1 := Finset.min'_mem (G s).1 (G s).nonempty
        have hαu_mem : α (u s) ∈ (G s).1 := (h s).2.1 hu_mem
        rw [hGs_icc s, Finset.mem_Icc] at hαu_mem
        exact Nat.sInf_le ⟨hus_le, hαu_mem.2⟩
      · rcases s.2 with ⟨a, ha⟩
        have hb0_mem : b 0 ∈ {n : ℕ | n ≤ b 0 ∧ α n ≤ maxAlpha s} :=
          ⟨le_rfl, (hb_fix 0).trans_le
            ((hge_b0 a).trans (Finset.le_max' (s.1.image α) (α a) (Finset.mem_image_of_mem α ha)))⟩
        exact (Nat.sInf_le hb0_mem).trans (Nat.le_of_not_le hus_le)
    refine ⟨j, hα, hjb, ?_, ?_, u, fun s ↦ ⟨hGs_icc s, hu_lo s, hu_hi s⟩⟩
    · intro a ha_gt hne
      have hr_least := (isLeast_sInf_lt_nth_fixedPoints hinf a).1
      have hr_lt : a < b (r a) := hr_least.1
      have hr_le_j : r a ≤ j a := by
        refine hr_least.2 ?_
        change a < b (j a)
        rw [← hα a]
        exact lt_of_le_of_ne (hidem a).2 hne.symm
      have hr_ne_zero : r a ≠ 0 := by
        intro hr0
        have hb0_gt : a < b 0 := hr0 ▸ hr_lt
        exact (lt_irrefl (b 0)) (ha_gt.trans hb0_gt)
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hr_ne_zero
      have hbn_le : b n ≤ a := by
        by_contra! hlt
        have hn_ge : r a ≤ n := hr_least.2 hlt
        omega
      let sp : NonemptyFinset ℕ := NonemptyFinset.pair (b n) (b (n + 1))
      have hmax_sp : maxAlpha sp = b (n + 1) := by
        apply le_antisymm
        · refine (Finset.max'_le_iff (sp.1.image α) (sp.2.image α)).mpr fun y hy ↦ ?_
          rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
          rcases NonemptyFinset.mem_pair_iff.mp hz with rfl | rfl
          · rw [hb_fix n]
            exact hb_mono (Nat.le_succ n)
          · rw [hb_fix (n + 1)]
        · refine Finset.le_max' (sp.1.image α) (b (n + 1)) ?_
          rw [← hb_fix (n + 1)]
          exact Finset.mem_image_of_mem α (NonemptyFinset.mem_pair_iff.mpr (Or.inr rfl))
      have hu_sp_le : u sp ≤ b n :=
        (hu_hi sp).trans
          (Finset.min'_le sp.1 (b n) (NonemptyFinset.mem_pair_iff.mpr (Or.inl rfl)))
      have ha_in_sp : a ∈ (G sp).1 := by
        rw [hGs_icc sp, hmax_sp, Finset.mem_Icc]
        exact ⟨hu_sp_le.trans hbn_le, (hn ▸ hr_lt).le⟩
      have hαa_in_sp : α a ∈ (G sp).1 := (h sp).2.1 ha_in_sp
      rw [hGs_icc sp, hmax_sp, Finset.mem_Icc] at hαa_in_sp
      have hj_le_succ : j a ≤ n + 1 := by
        have hble : b (j a) ≤ b (n + 1) := hα a ▸ hαa_in_sp.2
        exact (Nat.nth_le_nth hinf).mp hble
      change j a = r a
      rw [hn]
      exact le_antisymm hj_le_succ (hn ▸ hr_le_j)
    · intro x hx y hy hxy
      rw [Set.mem_Iio] at hx hy
      let sx : NonemptyFinset ℕ := NonemptyFinset.singleton x
      have hmax_sx : maxAlpha sx = α x := by
        change (sx.1.image α).max' (sx.2.image α) = α x
        simp only [sx, NonemptyFinset.singleton_val, Finset.image_singleton, Finset.max'_singleton]
      have hu_sx_le : u sx ≤ x := by
        refine (hu_hi sx).trans ?_
        simp only [sx, NonemptyFinset.singleton_val, Finset.min'_singleton, le_rfl]
      have hy_in_sx : y ∈ (G sx).1 := by
        rw [hGs_icc sx, hmax_sx, Finset.mem_Icc]
        exact ⟨hu_sx_le.trans hxy, hy.le.trans (hge_b0 x)⟩
      have hαy_in_sx : α y ∈ (G sx).1 := (h sx).2.1 hy_in_sx
      rw [hGs_icc sx, hmax_sx, Finset.mem_Icc, hα y, hα x] at hαy_in_sx
      exact (Nat.nth_le_nth hinf).mp hαy_in_sx.2
  · rintro ⟨hinf, hrest⟩
    dsimp only at hrest
    rcases hrest with ⟨j, hα, _hjb, hjr, hanti, u, hu⟩
    let b : ℕ → ℕ := Nat.nth p
    let maxAlpha : NonemptyFinset ℕ → ℕ := fun s ↦ (s.1.image α).max' (s.2.image α)
    let uStar : NonemptyFinset ℕ → ℕ := fun s ↦ sInf {n : ℕ | n ≤ b 0 ∧ α n ≤ maxAlpha s}
    have hb_fix : ∀ n : ℕ, α (b n) = b n := fun n ↦ Nat.nth_mem_of_infinite hinf n
    have hb_mono : Monotone b := Nat.nth_monotone hinf
    have hge_b0 : ∀ a : ℕ, b 0 ≤ α a := by
      intro a
      rw [hα a]
      exact hb_mono (Nat.zero_le (j a))
    have hge : ∀ x : ℕ, x ≤ α x := by
      intro x
      by_cases hle : x ≤ b 0
      · exact hle.trans (hge_b0 x)
      · by_cases hfix : α x = x
        · exact hfix.ge
        · have hgt : b 0 < x := Nat.lt_of_not_le hle
          have hjx : j x = sInf {n : ℕ | x < b n} := hjr x hgt hfix
          have hr_lt : x < b (sInf {n : ℕ | x < b n}) :=
            (isLeast_sInf_lt_nth_fixedPoints hinf x).1.1
          rw [hα x, hjx]
          exact hr_lt.le
    intro s
    obtain ⟨hGs_icc, hu_lo, hu_hi⟩ := hu s
    have hsub : s.1 ⊆ (G s).1 := by
      intro x hx
      rw [hGs_icc, Finset.mem_Icc]
      exact ⟨(hu_hi.trans (Finset.min'_le s.1 x hx)),
        (hge x).trans (Finset.le_max' (s.1.image α) (α x) (Finset.mem_image_of_mem α hx))⟩
    have hu_le_max : u s ≤ maxAlpha s := by
      rcases s.2 with ⟨a, ha⟩
      have haG := hsub ha
      rw [hGs_icc, Finset.mem_Icc] at haG
      exact haG.1.trans haG.2
    have hmax_mem_img : maxAlpha s ∈ s.1.image α :=
      Finset.max'_mem (s.1.image α) (s.2.image α)
    rcases Finset.mem_image.mp hmax_mem_img with ⟨a₀, ha₀_mem, ha₀_eq⟩
    have hmax_Gs : (G s).1.max' (G s).nonempty ∈ α '' s.1 := by
      have hmax_eq : (G s).1.max' (G s).nonempty = maxAlpha s := by
        apply le_antisymm
        · refine (Finset.max'_le_iff (G s).1 (G s).nonempty).mpr fun x hx ↦ ?_
          rw [hGs_icc, Finset.mem_Icc] at hx
          exact hx.2
        · refine Finset.le_max' (G s).1 (maxAlpha s) ?_
          rw [hGs_icc, Finset.mem_Icc]
          exact ⟨hu_le_max, le_rfl⟩
      rw [hmax_eq, ← ha₀_eq]
      exact ⟨a₀, ha₀_mem, rfl⟩
    refine ⟨hsub, ?_, hmax_Gs⟩
    intro x hx
    rw [Finset.mem_coe, hGs_icc, Finset.mem_Icc] at hx ⊢
    refine ⟨hx.1.trans (hge x), ?_⟩
    by_cases hxb0 : b 0 ≤ x
    · by_cases hfix : α x = x
      · exact hfix.symm ▸ hx.2
      · have hne_b0 : x ≠ b 0 := by
          intro heq
          exact hfix (heq ▸ hb_fix 0)
        have hgt_b0 : b 0 < x := lt_of_le_of_ne hxb0 hne_b0.symm
        have hjx : j x = sInf {n : ℕ | x < b n} := hjr x hgt_b0 hfix
        have hmax_fix : α (maxAlpha s) = maxAlpha s := by
          rw [← ha₀_eq, hα a₀, hb_fix (j a₀)]
        have hx_ne_max : x ≠ maxAlpha s := by
          intro heq
          exact hfix (heq ▸ hmax_fix)
        have hx_lt_b : x < b (j a₀) := by
          have hlt : x < maxAlpha s := lt_of_le_of_ne hx.2 hx_ne_max
          rwa [← ha₀_eq, hα a₀] at hlt
        have hjx_le : j x ≤ j a₀ := hjx ▸ Nat.sInf_le hx_lt_b
        change α x ≤ maxAlpha s
        rw [hα x, ← ha₀_eq, hα a₀]
        exact hb_mono hjx_le
    · have hlt_b0 : x < b 0 := Nat.lt_of_not_le hxb0
      have huStar_least := (isLeast_sInf_le_nth_zero_maxAlpha hinf hge_b0 s).2
      have huStar_α : α (uStar s) ≤ maxAlpha s := huStar_least.1.2
      have huStar_le_x : uStar s ≤ x := hu_lo.trans hx.1
      have huStar_lt_b0 : uStar s < b 0 := lt_of_le_of_lt huStar_le_x hlt_b0
      have hj_le : j x ≤ j (uStar s) := hanti huStar_lt_b0 hlt_b0 huStar_le_x
      have hα_le : α x ≤ α (uStar s) := by
        rw [hα x, hα (uStar s)]
        exact hb_mono hj_le
      exact hα_le.trans huStar_α

/-- Concrete non-identity map on `ℕ` sending `0 ↦ 4`, `1 ↦ 2`, `2 ↦ 2`, `3 ↦ 4`, and fixing every
`n ≥ 4`, whose least fixed point is `2 > 0` and which moves `3 > 2`. -/
def nontrivialIntervalMaxMap : ℕ → ℕ
  | 0 => 4
  | 1 => 2
  | 2 => 2
  | 3 => 4
  | n + 4 => n + 4

/-- Definitional unfolding of `nontrivialIntervalMaxMap`. -/
lemma nontrivialIntervalMaxMap_def (k : ℕ) :
    nontrivialIntervalMaxMap k =
      match k with
      | 0 => 4
      | 1 => 2
      | 2 => 2
      | 3 => 4
      | n + 4 => n + 4 :=
  rfl

/-- Evaluation of `nontrivialIntervalMaxMap` at `0`. -/
@[simp, grind =]
lemma nontrivialIntervalMaxMap_zero : nontrivialIntervalMaxMap 0 = 4 := rfl

/-- Evaluation of `nontrivialIntervalMaxMap` at `1`. -/
@[simp, grind =]
lemma nontrivialIntervalMaxMap_one : nontrivialIntervalMaxMap 1 = 2 := rfl

/-- Evaluation of `nontrivialIntervalMaxMap` at `2`. -/
@[simp, grind =]
lemma nontrivialIntervalMaxMap_two : nontrivialIntervalMaxMap 2 = 2 := rfl

/-- Evaluation of `nontrivialIntervalMaxMap` at `3`. -/
@[simp, grind =]
lemma nontrivialIntervalMaxMap_three : nontrivialIntervalMaxMap 3 = 4 := rfl

/-- Evaluation of `nontrivialIntervalMaxMap` on `n + 4`. -/
@[simp, grind =]
lemma nontrivialIntervalMaxMap_add_four (n : ℕ) : nontrivialIntervalMaxMap (n + 4) = n + 4 := rfl

private lemma two_le_nontrivialIntervalMaxMap (k : ℕ) : 2 ≤ nontrivialIntervalMaxMap k := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | n + 4 =>
    rw [nontrivialIntervalMaxMap_add_four]
    omega

private lemma nontrivialIntervalMaxMap_ne_three (k : ℕ) : nontrivialIntervalMaxMap k ≠ 3 := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | n + 4 =>
    rw [nontrivialIntervalMaxMap_add_four]
    omega

private lemma le_nontrivialIntervalMaxMap (k : ℕ) : k ≤ nontrivialIntervalMaxMap k := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | n + 4 =>
    rw [nontrivialIntervalMaxMap_add_four]

/-- Endpoint ordering `u*(s) ≤ max α(s)` for `nontrivialIntervalMaxMap`. -/
lemma nontrivialIntervalMaxSuperset_le (s : NonemptyFinset ℕ) :
    (if (s.1.image nontrivialIntervalMaxMap).max' (s.2.image nontrivialIntervalMaxMap) = 2
      then 1 else 0) ≤
      (s.1.image nontrivialIntervalMaxMap).max' (s.2.image nontrivialIntervalMaxMap) := by
  rcases s.2 with ⟨a, ha⟩
  have h2 : 2 ≤ (s.1.image nontrivialIntervalMaxMap).max' (s.2.image nontrivialIntervalMaxMap) :=
    (two_le_nontrivialIntervalMaxMap a).trans
      (Finset.le_max' _ _ (Finset.mem_image_of_mem nontrivialIntervalMaxMap ha))
  split_ifs <;> omega

/-- Canonical minimal interval-superset assignment `[u*(s), max α(s)]` associated with
`nontrivialIntervalMaxMap`. -/
def nontrivialIntervalMaxSuperset (s : NonemptyFinset ℕ) : NatInterval :=
  NatInterval.icc
    (if (s.1.image nontrivialIntervalMaxMap).max' (s.2.image nontrivialIntervalMaxMap) = 2
      then 1 else 0)
    ((s.1.image nontrivialIntervalMaxMap).max' (s.2.image nontrivialIntervalMaxMap))
    (nontrivialIntervalMaxSuperset_le s)

/-- Definitional unfolding of `nontrivialIntervalMaxSuperset`. -/
lemma nontrivialIntervalMaxSuperset_def (s : NonemptyFinset ℕ) :
    nontrivialIntervalMaxSuperset s =
      NatInterval.icc
        (if (s.1.image nontrivialIntervalMaxMap).max' (s.2.image nontrivialIntervalMaxMap) = 2
          then 1 else 0)
        ((s.1.image nontrivialIntervalMaxMap).max' (s.2.image nontrivialIntervalMaxMap))
        (nontrivialIntervalMaxSuperset_le s) :=
  rfl

/-- Underlying `Finset ℕ` of `nontrivialIntervalMaxSuperset`. -/
@[simp, grind =]
lemma nontrivialIntervalMaxSuperset_val (s : NonemptyFinset ℕ) :
    (nontrivialIntervalMaxSuperset s).1 =
      Finset.Icc
        (if (s.1.image nontrivialIntervalMaxMap).max' (s.2.image nontrivialIntervalMaxMap) = 2
          then 1 else 0)
        ((s.1.image nontrivialIntervalMaxMap).max' (s.2.image nontrivialIntervalMaxMap)) :=
  rfl

/-- Concrete non-vacuity witness for the interval max-superset characterization:
`nontrivialIntervalMaxMap` and `nontrivialIntervalMaxSuperset` satisfy all
interval max-superset conditions with least fixed point `b 0 = 2 > 0`, strict antitonicity below
`b 0`, and a non-fixed point `3 > b 0`. -/
theorem exists_nontrivial_interval_invariant_superset_max :
    Nat.nth (fun x ↦ nontrivialIntervalMaxMap x = x) 0 = 2 ∧
      nontrivialIntervalMaxMap 1 < nontrivialIntervalMaxMap 0 ∧
      nontrivialIntervalMaxMap 3 ≠ 3 ∧
      ∀ s : NonemptyFinset ℕ,
        s.1 ⊆ (nontrivialIntervalMaxSuperset s).1 ∧
          Set.MapsTo nontrivialIntervalMaxMap
            (nontrivialIntervalMaxSuperset s).1 (nontrivialIntervalMaxSuperset s).1 ∧
          (nontrivialIntervalMaxSuperset s).1.max'
            (nontrivialIntervalMaxSuperset s).nonempty ∈ nontrivialIntervalMaxMap '' s.1 := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · rw [Nat.nth_zero]
    have hleast : IsLeast {x : ℕ | nontrivialIntervalMaxMap x = x} 2 := by
      refine ⟨by decide, fun x hx ↦ ?_⟩
      change nontrivialIntervalMaxMap x = x at hx
      match x with
      | 0 => exact absurd hx (by decide)
      | 1 => exact absurd hx (by decide)
      | n + 2 => omega
    exact hleast.csInf_eq
  · intro s
    let M : ℕ := (s.1.image nontrivialIntervalMaxMap).max' (s.2.image nontrivialIntervalMaxMap)
    have hM_mem : M ∈ s.1.image nontrivialIntervalMaxMap :=
      Finset.max'_mem _ (s.2.image nontrivialIntervalMaxMap)
    rcases Finset.mem_image.mp hM_mem with ⟨a₀, ha₀_mem, ha₀_eq⟩
    have hM_ge2 : 2 ≤ M := ha₀_eq ▸ two_le_nontrivialIntervalMaxMap a₀
    have hM_ne3 : M ≠ 3 := ha₀_eq ▸ nontrivialIntervalMaxMap_ne_three a₀
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [nontrivialIntervalMaxSuperset_val, Finset.mem_Icc]
      refine ⟨?_, (le_nontrivialIntervalMaxMap x).trans
        (Finset.le_max' _ _ (Finset.mem_image_of_mem nontrivialIntervalMaxMap hx))⟩
      change (if M = 2 then 1 else 0) ≤ x
      split_ifs with hM2
      · by_contra! hx0
        have hx_eq0 : x = 0 := by omega
        subst hx_eq0
        have h4_le : 4 ≤ M :=
          Finset.le_max' _ _ (Finset.mem_image_of_mem nontrivialIntervalMaxMap hx)
        omega
      · exact Nat.zero_le x
    · intro x hx
      rw [Finset.mem_coe, nontrivialIntervalMaxSuperset_val, Finset.mem_Icc] at hx ⊢
      change (if M = 2 then 1 else 0) ≤ x ∧ x ≤ M at hx
      change (if M = 2 then 1 else 0) ≤ nontrivialIntervalMaxMap x ∧
        nontrivialIntervalMaxMap x ≤ M
      refine ⟨?_, ?_⟩
      · have h2x := two_le_nontrivialIntervalMaxMap x
        split_ifs <;> omega
      · match x with
        | 0 =>
          rw [nontrivialIntervalMaxMap_zero]
          split_ifs at hx with hM2 <;> omega
        | 1 =>
          rw [nontrivialIntervalMaxMap_one]
          omega
        | 2 =>
          rw [nontrivialIntervalMaxMap_two]
          omega
        | 3 =>
          rw [nontrivialIntervalMaxMap_three]
          omega
        | n + 4 =>
          rw [nontrivialIntervalMaxMap_add_four]
          exact hx.2
    · have hmax_eq :
          (nontrivialIntervalMaxSuperset s).1.max' (nontrivialIntervalMaxSuperset s).nonempty =
            M :=
        NatInterval.max'_icc (nontrivialIntervalMaxSuperset_le s)
      rw [hmax_eq, ← ha₀_eq]
      exact ⟨a₀, ha₀_mem, rfl⟩

end NatIntervalMaxInvariantSupersets

end Papers.arxiv_2210_11412
