module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaorong He, Zhongqiang Yang, Dongsheng
   Zhao, "Quasiexact posets and the moderate meet-continuity", arXiv:2211.14707v2,
   https://arxiv.org/abs/2211.14707, DOI: https://doi.org/10.46298/entics.10383. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14707.ExampleDefs
public import Papers.arxiv_2211_14707.WfTopology

/-!
# Counterexample for Lemma 4.9 Without `IsQuasiexact` or `F.Finite` (`arXiv:2211.14707v2`)

This module proves that `Lemma49CounterexamplePoset` (defined in
`Papers.arxiv_2211_14707.ExampleDefs`) admits the canonical `wf` topological basis
(`lemma49_hasWfTopology`) and is moderately meet continuous (`lemma49_isModeratelyMeetContinuous`),
while failing to be quasiexact (`lemma49_not_isQuasiexact`) and failing the conclusion of Lemma 4.9
for the infinite upper set `F = Set.range Lemma49CounterexamplePoset.fn`
(`erratum_lemma_4_9_counterexample`, `erratum_lemma_4_9_disproof`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_14707

open Set Order PaperLib PaperLib.Order
open scoped Topology

namespace Lemma49CounterexamplePoset

private lemma not_g_le_h (j : ℕ) : ¬ (Lemma49CounterexamplePoset.g ≤ .h j) :=
  fun h ↦ h

private lemma not_fn_le_h (f : ℕ → ℤ) (j : ℕ) :
    ¬ (Lemma49CounterexamplePoset.fn f ≤ .h j) :=
  fun h ↦ h

private lemma not_fn_le_g (f : ℕ → ℤ) : ¬ (Lemma49CounterexamplePoset.fn f ≤ .g) :=
  fun h ↦ h

private lemma h_zero_le (p : Lemma49CounterexamplePoset) :
    Lemma49CounterexamplePoset.h 0 ≤ p := by
  cases p with
  | h j => exact Nat.zero_le j
  | g => trivial
  | fn _ => trivial

private lemma ici_h_zero_eq_univ :
    Set.Ici (Lemma49CounterexamplePoset.h 0) = Set.univ :=
  Set.eq_univ_iff_forall.mpr h_zero_le

private lemma directedOn_range_h :
    DirectedOn (· ≤ ·) (Set.range Lemma49CounterexamplePoset.h) := by
  rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
  exact ⟨.h (max j₁ j₂), ⟨max j₁ j₂, rfl⟩,
    h_le_h_iff.mpr (le_max_left j₁ j₂), h_le_h_iff.mpr (le_max_right j₁ j₂)⟩

private lemma isLUB_range_h :
    IsLUB (Set.range Lemma49CounterexamplePoset.h) .g := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact h_le_g j
  · cases u with
    | h j =>
      have hle : Lemma49CounterexamplePoset.h (j + 1) ≤ .h j := hu ⟨j + 1, rfl⟩
      rw [h_le_h_iff] at hle
      omega
    | g => exact le_rfl
    | fn f => exact g_le_fn f

private lemma weakWayBelow_h_iff (j : ℕ) (p : Lemma49CounterexamplePoset) :
    Order.WeakWayBelow (.h j) p ↔ .h j ≤ p := by
  refine ⟨fun h ↦ h.le, fun hjp D hDne _ hDlub ↦ ?_⟩
  by_contra! hall
  have hub : Lemma49CounterexamplePoset.h j ∈ upperBounds D := by
    intro d hdD
    cases d with
    | h k =>
      have hnot : ¬ (j ≤ k) := fun h ↦ hall (.h k) hdD (h_le_h_iff.mpr h)
      exact h_le_h_iff.mpr (by omega)
    | g => exact False.elim (hall .g hdD (h_le_g j))
    | fn f => exact False.elim (hall (.fn f) hdD (h_le_fn j f))
  obtain rfl : p = .h j := le_antisymm (hDlub.2 hub) hjp
  cases j with
  | zero =>
    obtain ⟨d, hdD⟩ := hDne
    exact hall d hdD (h_zero_le d)
  | succ m =>
    have hub_m : Lemma49CounterexamplePoset.h m ∈ upperBounds D := by
      intro d hdD
      have hdm : d ≤ .h (m + 1) := hDlub.1 hdD
      cases d with
      | h k =>
        have hkm : k ≤ m + 1 := h_le_h_iff.mp hdm
        have hnot : ¬ (m + 1 ≤ k) := fun h ↦ hall (.h k) hdD (h_le_h_iff.mpr h)
        exact h_le_h_iff.mpr (by omega)
      | g => exact False.elim (not_g_le_h (m + 1) hdm)
      | fn f => exact False.elim (not_fn_le_h f (m + 1) hdm)
    have hle : Lemma49CounterexamplePoset.h (m + 1) ≤ .h m := hDlub.2 hub_m
    rw [h_le_h_iff] at hle
    omega

private lemma not_weakWayBelow_g_g :
    ¬ Order.WeakWayBelow Lemma49CounterexamplePoset.g .g := by
  intro h
  obtain ⟨_, ⟨j, rfl⟩, hle⟩ :=
    h (Set.range_nonempty Lemma49CounterexamplePoset.h) directedOn_range_h isLUB_range_h
  exact not_g_le_h j hle

private lemma weakWayBelow_g_fn (f : ℕ → ℤ) :
    Order.WeakWayBelow Lemma49CounterexamplePoset.g (.fn f) := by
  intro D _ _ hDlub
  by_contra! hall
  have hub : Lemma49CounterexamplePoset.g ∈ upperBounds D := by
    intro d hdD
    cases d with
    | h j => exact h_le_g j
    | g => exact False.elim (hall .g hdD le_rfl)
    | fn f' => exact False.elim (hall (.fn f') hdD (g_le_fn f'))
  exact not_fn_le_g f (hDlub.2 hub)

private lemma not_weakWayBelowSet_fn {F : Set Lemma49CounterexamplePoset}
    (hFfin : F.Finite) (hFsub : F ⊆ Set.range Lemma49CounterexamplePoset.fn) (f : ℕ → ℤ) :
    ¬ WeakWayBelowSet F {.fn f} := by
  classical
  intro hwb
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · obtain ⟨_, _, hd⟩ := hwb (singleton_nonempty (fn f)) (directedOn_singleton (fn f))
      (fn f) (mem_singleton _) isLUB_singleton
    obtain ⟨x, hx, _⟩ := mem_upperClosure.mp hd
    exact hx
  · let F₀ : Finset Lemma49CounterexamplePoset := hFfin.toFinset
    have hF₀ne : F₀.Nonempty := hFfin.toFinset_nonempty.mpr hFne
    let gOf : Lemma49CounterexamplePoset → ℕ → ℤ := fun x ↦
      if hx : x ∈ F then (hFsub hx).choose else 0
    have hgOf_eq : ∀ {x : Lemma49CounterexamplePoset} (hx : x ∈ F), fn (gOf x) = x := by
      intro x hx
      dsimp only [gOf]
      split_ifs
      exact (hFsub hx).choose_spec
    let b : ℕ → ℤ := fun n ↦ min (f n) (F₀.inf' hF₀ne (fun x ↦ gOf x n) - 1)
    have hb_le : ∀ n : ℕ, b n ≤ f n := fun n ↦ min_le_left _ _
    have hb_lt : ∀ {x : Lemma49CounterexamplePoset}, x ∈ F →
        ∀ {g : ℕ → ℤ}, fn g = x → ∀ n : ℕ, b n < g n := by
      intro x hxF g hgx n
      have hxF₀ : x ∈ F₀ := hFfin.mem_toFinset.mpr hxF
      have hinf : F₀.inf' hF₀ne (fun y ↦ gOf y n) ≤ gOf x n :=
        Finset.inf'_le (fun y ↦ gOf y n) hxF₀
      have hgeq : gOf x = g := Lemma49CounterexamplePoset.fn.inj ((hgOf_eq hxF).trans hgx.symm)
      rw [hgeq] at hinf
      have h1 : b n ≤ F₀.inf' hF₀ne (fun y ↦ gOf y n) - 1 := min_le_right _ _
      omega
    let k : Finset ℕ → ℕ → ℤ := fun A n ↦ if n ∈ A then f n else b n
    let D : Set Lemma49CounterexamplePoset :=
      Set.range fun A : Finset ℕ ↦ Lemma49CounterexamplePoset.fn (k A)
    have hDne : D.Nonempty := ⟨.fn (k ∅), ∅, rfl⟩
    have hDdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨A₁, rfl⟩ _ ⟨A₂, rfl⟩
      refine ⟨.fn (k (A₁ ∪ A₂)), ⟨A₁ ∪ A₂, rfl⟩, ?_, ?_⟩
      · dsimp only
        rw [fn_le_fn_iff]
        intro n
        dsimp only [k]
        split_ifs with h₁ h₁₂ h₁₂
        · exact le_rfl
        · exact False.elim (h₁₂ (Finset.mem_union_left A₂ h₁))
        · exact hb_le n
        · exact le_rfl
      · dsimp only
        rw [fn_le_fn_iff]
        intro n
        dsimp only [k]
        split_ifs with h₂ h₁₂ h₁₂
        · exact le_rfl
        · exact False.elim (h₁₂ (Finset.mem_union_right A₁ h₂))
        · exact hb_le n
        · exact le_rfl
    have hDlub : IsLUB D (.fn f) := by
      refine ⟨?_, fun u hu ↦ ?_⟩
      · rintro _ ⟨A, rfl⟩
        rw [fn_le_fn_iff]
        intro n
        dsimp only [k]
        split_ifs
        · exact le_rfl
        · exact hb_le n
      · cases u with
        | h j => exact False.elim (not_fn_le_h (k ∅) j (hu ⟨∅, rfl⟩))
        | g => exact False.elim (not_fn_le_g (k ∅) (hu ⟨∅, rfl⟩))
        | fn f' =>
          rw [fn_le_fn_iff]
          intro n
          have hle : Lemma49CounterexamplePoset.fn (k {n}) ≤ .fn f' := hu ⟨{n}, rfl⟩
          rw [fn_le_fn_iff] at hle
          have hn := hle n
          dsimp only [k] at hn
          split_ifs at hn with hmem
          · exact hn
          · exact False.elim (hmem (Finset.mem_singleton_self n))
    obtain ⟨_, ⟨A, rfl⟩, hdF⟩ := hwb hDne hDdir (.fn f) (mem_singleton _) hDlub
    obtain ⟨x, hxF, hxk⟩ := mem_upperClosure.mp hdF
    obtain ⟨g, hgx⟩ := hFsub hxF
    subst hgx
    rw [fn_le_fn_iff] at hxk
    obtain ⟨n, hnA⟩ := Infinite.exists_notMem_finset A
    have hgn : g n ≤ k A n := hxk n
    dsimp only [k] at hgn
    split_ifs at hgn
    exact (hb_lt hxF rfl n).not_ge hgn

private lemma weakWayBelowSetIoi_of_h_mem {F : Set Lemma49CounterexamplePoset}
    (j₀ : ℕ) (hj₀_mem : Lemma49CounterexamplePoset.h j₀ ∈ F)
    (hj₀_min : ∀ k : ℕ, Lemma49CounterexamplePoset.h k ∈ F → j₀ ≤ k) :
    weakWayBelowSetIoi F = Set.Ici (.h j₀) := by
  ext p
  rw [mem_weakWayBelowSetIoi_iff, mem_Ici]
  refine ⟨fun hp ↦ ?_, fun hj₀p ↦ ?_⟩
  · obtain ⟨x, hxF, hxp⟩ := mem_upperClosure.mp hp.mem_upperClosure_of_singleton
    cases x with
    | h k => exact (h_le_h_iff.mpr (hj₀_min k hxF)).trans hxp
    | g => exact (h_le_g j₀).trans hxp
    | fn f => exact (h_le_fn j₀ f).trans hxp
  · have hwb : WeakWayBelowSet ({Lemma49CounterexamplePoset.h j₀} :
        Set Lemma49CounterexamplePoset) {p} :=
      weakWayBelowSet_singleton_iff.mpr ((weakWayBelow_h_iff j₀ p).mpr hj₀p)
    exact hwb.mono_left (singleton_subset_iff.mpr hj₀_mem)

private lemma weakWayBelowSetIoi_of_g_mem {F : Set Lemma49CounterexamplePoset}
    (hNoH : ¬ ∃ j : ℕ, Lemma49CounterexamplePoset.h j ∈ F)
    (hgF : Lemma49CounterexamplePoset.g ∈ F) :
    weakWayBelowSetIoi F = Set.range Lemma49CounterexamplePoset.fn := by
  ext p
  rw [mem_weakWayBelowSetIoi_iff]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · cases p with
    | h k =>
      obtain ⟨x, hxF, hxk⟩ := mem_upperClosure.mp hp.mem_upperClosure_of_singleton
      cases x with
      | h j => exact False.elim (hNoH ⟨j, hxF⟩)
      | g => exact False.elim (not_g_le_h k hxk)
      | fn f => exact False.elim (not_fn_le_h f k hxk)
    | g =>
      obtain ⟨_, ⟨k, rfl⟩, hkF⟩ := hp (Set.range_nonempty Lemma49CounterexamplePoset.h)
        directedOn_range_h .g (mem_singleton _) isLUB_range_h
      obtain ⟨x, hxF, hxk⟩ := mem_upperClosure.mp hkF
      cases x with
      | h j => exact False.elim (hNoH ⟨j, hxF⟩)
      | g => exact False.elim (not_g_le_h k hxk)
      | fn f => exact False.elim (not_fn_le_h f k hxk)
    | fn f => exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    have hwb : WeakWayBelowSet ({Lemma49CounterexamplePoset.g} :
        Set Lemma49CounterexamplePoset) {.fn f} :=
      weakWayBelowSet_singleton_iff.mpr (weakWayBelow_g_fn f)
    exact hwb.mono_left (singleton_subset_iff.mpr hgF)

private lemma weakWayBelowSetIoi_of_subset_range_fn {F : Set Lemma49CounterexamplePoset}
    (hFfin : F.Finite) (hFsub : F ⊆ Set.range Lemma49CounterexamplePoset.fn) :
    weakWayBelowSetIoi F = ∅ := by
  ext p
  simp only [mem_weakWayBelowSetIoi_iff, mem_empty_iff_false, iff_false]
  intro hp
  cases p with
  | h k =>
    obtain ⟨x, hxF, hxk⟩ := mem_upperClosure.mp hp.mem_upperClosure_of_singleton
    obtain ⟨f, rfl⟩ := hFsub hxF
    exact not_fn_le_h f k hxk
  | g =>
    obtain ⟨x, hxF, hxg⟩ := mem_upperClosure.mp hp.mem_upperClosure_of_singleton
    obtain ⟨f, rfl⟩ := hFsub hxF
    exact not_fn_le_g f hxg
  | fn f => exact not_weakWayBelowSet_fn hFfin hFsub f hp

private lemma range_fn_eq_weakWayBelowSetIoi_g :
    Set.range Lemma49CounterexamplePoset.fn = weakWayBelowSetIoi {.g} := by
  refine (weakWayBelowSetIoi_of_g_mem ?_ (mem_singleton _)).symm
  rintro ⟨j, hj⟩
  cases hj

private lemma ici_h_eq_weakWayBelowSetIoi_h (j : ℕ) :
    Set.Ici (Lemma49CounterexamplePoset.h j) = weakWayBelowSetIoi {.h j} := by
  refine (weakWayBelowSetIoi_of_h_mem j (mem_singleton _) fun k hk ↦ ?_).symm
  exact le_of_eq (Lemma49CounterexamplePoset.h.inj (mem_singleton_iff.mp hk)).symm

private lemma mem_wfBasis_iff_cases {U : Set Lemma49CounterexamplePoset} :
    U ∈ wfBasis Lemma49CounterexamplePoset ↔
      U = ∅ ∨ U = Set.range Lemma49CounterexamplePoset.fn ∨ ∃ j : ℕ, U = Set.Ici (.h j) := by
  classical
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · obtain ⟨F, hFfin, rfl⟩ := mem_wfBasis_iff.mp hU
    by_cases hH : ∃ j : ℕ, Lemma49CounterexamplePoset.h j ∈ F
    · exact Or.inr (Or.inr ⟨Nat.find hH,
        weakWayBelowSetIoi_of_h_mem (Nat.find hH) (Nat.find_spec hH)
          (fun k hk ↦ Nat.find_min' hH hk)⟩)
    · by_cases hg : Lemma49CounterexamplePoset.g ∈ F
      · exact Or.inr (Or.inl (weakWayBelowSetIoi_of_g_mem hH hg))
      · have hsub : F ⊆ Set.range Lemma49CounterexamplePoset.fn := by
          intro x hxF
          cases x with
          | h j => exact False.elim (hH ⟨j, hxF⟩)
          | g => exact False.elim (hg hxF)
          | fn f => exact ⟨f, rfl⟩
        exact Or.inl (weakWayBelowSetIoi_of_subset_range_fn hFfin hsub)
  · rcases hU with rfl | rfl | ⟨j, rfl⟩
    · refine mem_wfBasis_iff.mpr ⟨∅, finite_empty, ?_⟩
      exact (weakWayBelowSetIoi_of_subset_range_fn finite_empty (empty_subset _)).symm
    · exact mem_wfBasis_iff.mpr
        ⟨({g} : Set Lemma49CounterexamplePoset), finite_singleton g,
          range_fn_eq_weakWayBelowSetIoi_g⟩
    · exact mem_wfBasis_iff.mpr
        ⟨({h j} : Set Lemma49CounterexamplePoset), finite_singleton (h j),
          ici_h_eq_weakWayBelowSetIoi_h j⟩

end Lemma49CounterexamplePoset

/-- The collection `wfBasis Lemma49CounterexamplePoset` forms a topological basis for
`wf Lemma49CounterexamplePoset`. -/
theorem lemma49_hasWfTopology : HasWfTopology Lemma49CounterexamplePoset := by
  rw [hasWfTopology_iff]
  refine @TopologicalSpace.IsTopologicalBasis.mk Lemma49CounterexamplePoset
    (wf Lemma49CounterexamplePoset) (wfBasis Lemma49CounterexamplePoset) ?_ ?_
    (wf_def Lemma49CounterexamplePoset)
  · intro t₁ ht₁ t₂ ht₂ x hx
    refine ⟨t₁ ∩ t₂, ?_, hx, Subset.rfl⟩
    rw [Lemma49CounterexamplePoset.mem_wfBasis_iff_cases] at ht₁ ht₂ ⊢
    rcases ht₁ with rfl | rfl | ⟨j₁, rfl⟩
    · simp only [empty_inter, true_or]
    · rcases ht₂ with rfl | rfl | ⟨j₂, rfl⟩
      · simp only [inter_empty, true_or]
      · simp only [inter_self, or_true, true_or]
      · right; left
        ext p
        simp only [mem_inter_iff, mem_range, mem_Ici, and_iff_left_iff_imp]
        rintro ⟨f, rfl⟩
        exact Lemma49CounterexamplePoset.h_le_fn j₂ f
    · rcases ht₂ with rfl | rfl | ⟨j₂, rfl⟩
      · simp only [inter_empty, true_or]
      · right; left
        ext p
        simp only [mem_inter_iff, mem_range, mem_Ici, and_iff_right_iff_imp]
        rintro ⟨f, rfl⟩
        exact Lemma49CounterexamplePoset.h_le_fn j₁ f
      · right; right; refine ⟨max j₁ j₂, ?_⟩
        ext p
        simp only [mem_inter_iff, mem_Ici]
        cases p with
        | h k => simp only [Lemma49CounterexamplePoset.h_le_h_iff, max_le_iff]
        | g => simp only [Lemma49CounterexamplePoset.h_le_g, and_self]
        | fn f => simp only [Lemma49CounterexamplePoset.h_le_fn, and_self]
  · refine Set.sUnion_eq_univ_iff.mpr fun x ↦ ⟨Set.univ, ?_, mem_univ x⟩
    rw [← Lemma49CounterexamplePoset.ici_h_zero_eq_univ,
      Lemma49CounterexamplePoset.mem_wfBasis_iff_cases]
    exact Or.inr (Or.inr ⟨0, rfl⟩)

/-- `Lemma49CounterexamplePoset` is moderately meet continuous. -/
theorem lemma49_isModeratelyMeetContinuous :
    IsModeratelyMeetContinuous Lemma49CounterexamplePoset := by
  refine isModeratelyMeetContinuous_iff.mpr ⟨lemma49_hasWfTopology, ?_⟩
  intro x u D hDne _ hDlub hxu
  rw [@mem_closure_iff Lemma49CounterexamplePoset (wf Lemma49CounterexamplePoset)]
  intro U hUopen hxU
  obtain ⟨B, hB, hxB, hBU⟩ :=
    (@TopologicalSpace.IsTopologicalBasis.isOpen_iff Lemma49CounterexamplePoset
      (wf Lemma49CounterexamplePoset) U (wfBasis Lemma49CounterexamplePoset)
      lemma49_hasWfTopology).mp hUopen x hxU
  rcases Lemma49CounterexamplePoset.mem_wfBasis_iff_cases.mp hB with
    rfl | rfl | ⟨j, rfl⟩
  · exact False.elim hxB
  · obtain ⟨f, rfl⟩ := hxB
    cases u with
    | h j => exact False.elim (Lemma49CounterexamplePoset.not_fn_le_h f j hxu)
    | g => exact False.elim (Lemma49CounterexamplePoset.not_fn_le_g f hxu)
    | fn f' =>
      have hnot_ub : ¬ (Lemma49CounterexamplePoset.g ∈ upperBounds D) := fun hub ↦
        Lemma49CounterexamplePoset.not_fn_le_g f' (hDlub.2 hub)
      simp only [upperBounds, mem_ofPred_eq, not_forall] at hnot_ub
      obtain ⟨d, hdD, hdg⟩ := hnot_ub
      cases d with
      | h j => exact False.elim (hdg (Lemma49CounterexamplePoset.h_le_g j))
      | g => exact False.elim (hdg le_rfl)
      | fn g =>
        let y : Lemma49CounterexamplePoset := .fn (fun n ↦ min (f n) (g n))
        refine ⟨y, hBU ⟨fun n ↦ min (f n) (g n), rfl⟩, ?_, ?_⟩
        · exact Lemma49CounterexamplePoset.fn_le_fn_iff.mpr fun n ↦ min_le_left _ _
        · exact mem_lowerClosure.mpr ⟨.fn g, hdD,
            Lemma49CounterexamplePoset.fn_le_fn_iff.mpr fun n ↦ min_le_right _ _⟩
  · have hjx : Lemma49CounterexamplePoset.h j ≤ x := hxB
    have hju : Lemma49CounterexamplePoset.h j ≤ u := hjx.trans hxu
    have hwb : Order.WeakWayBelow (Lemma49CounterexamplePoset.h j) u :=
      (Lemma49CounterexamplePoset.weakWayBelow_h_iff j u).mpr hju
    obtain ⟨d, hdD, hjd⟩ := hwb hDne ‹DirectedOn (· ≤ ·) D› hDlub
    exact ⟨.h j, hBU (mem_Ici.mpr le_rfl), hjx, mem_lowerClosure.mpr ⟨d, hdD, hjd⟩⟩

/-- `Lemma49CounterexamplePoset` is not quasiexact. -/
theorem lemma49_not_isQuasiexact : ¬ IsQuasiexact Lemma49CounterexamplePoset := by
  intro hQ
  have hinter := (isQuasiexact_iff.mp hQ (.fn 0)).2.2
  let y : Lemma49CounterexamplePoset := .fn (fun _ ↦ (-1 : ℤ))
  have hy : y ∈ Set.Ici (Lemma49CounterexamplePoset.fn 0) := by
    rw [← hinter]
    simp only [mem_iInter]
    intro F hF
    rw [mem_finWeakWayBelow_iff] at hF
    have hnot_sub : ¬ (F ⊆ Set.range Lemma49CounterexamplePoset.fn) := fun hsub ↦
      Lemma49CounterexamplePoset.not_weakWayBelowSet_fn hF.1 hsub 0 hF.2
    rw [not_subset] at hnot_sub
    obtain ⟨p, hpF, hp_not⟩ := hnot_sub
    cases p with
    | h j => exact mem_upperClosure.mpr ⟨.h j, hpF, Lemma49CounterexamplePoset.h_le_fn j _⟩
    | g => exact mem_upperClosure.mpr ⟨.g, hpF, Lemma49CounterexamplePoset.g_le_fn _⟩
    | fn f => exact False.elim (hp_not ⟨f, rfl⟩)
  have hle : (0 : ℕ → ℤ) ≤ fun _ ↦ (-1 : ℤ) :=
    Lemma49CounterexamplePoset.fn_le_fn_iff.mp hy
  have h0 : (0 : ℤ) ≤ -1 := hle 0
  omega

/-- For every `f : ℕ → ℤ`, the upper weak way-below cone of `Lemma49CounterexamplePoset.fn f` is
empty. -/
theorem lemma49_weakWayBelowIoi_fn (f : ℕ → ℤ) :
    Order.weakWayBelowIoi (Lemma49CounterexamplePoset.fn f) = ∅ := by
  ext p
  simp only [Order.mem_weakWayBelowIoi_iff, mem_empty_iff_false, iff_false]
  intro h
  cases p with
  | h j => exact Lemma49CounterexamplePoset.not_fn_le_h f j h.le
  | g => exact Lemma49CounterexamplePoset.not_fn_le_g f h.le
  | fn f' =>
    exact Lemma49CounterexamplePoset.not_weakWayBelowSet_fn
      (finite_singleton (.fn f)) (singleton_subset_iff.mpr ⟨f, rfl⟩) f'
      (weakWayBelowSet_singleton_iff.mpr h)

/-- Counterexample showing that without `IsQuasiexact` or `F.Finite`, a moderately meet-continuous
poset can admit a nonempty subset `F` whose upward closure has `wf`-interior strictly larger
than `⋃ x ∈ F, Order.weakWayBelowIoi x`. -/
theorem erratum_lemma_4_9_counterexample :
    let F : Set Lemma49CounterexamplePoset := Set.range Lemma49CounterexamplePoset.fn
    IsModeratelyMeetContinuous Lemma49CounterexamplePoset ∧ F.Nonempty ∧
      @interior Lemma49CounterexamplePoset (wf _) (upperClosure F : Set _) = F ∧
      (⋃ x ∈ F, Order.weakWayBelowIoi x) = ∅ ∧
      ¬ (@interior Lemma49CounterexamplePoset (wf _) (upperClosure F : Set _) ⊆
        ⋃ x ∈ F, Order.weakWayBelowIoi x) := by
  intro F
  have hFne : F.Nonempty := Set.range_nonempty Lemma49CounterexamplePoset.fn
  have hFup : IsUpperSet F := by
    rintro _ y hxy ⟨f, rfl⟩
    cases y with
    | h j => exact False.elim (Lemma49CounterexamplePoset.not_fn_le_h f j hxy)
    | g => exact False.elim (Lemma49CounterexamplePoset.not_fn_le_g f hxy)
    | fn f' => exact ⟨f', rfl⟩
  have hFopen : IsOpen[wf Lemma49CounterexamplePoset] F := by
    dsimp only [F]
    rw [Lemma49CounterexamplePoset.range_fn_eq_weakWayBelowSetIoi_g]
    exact isOpen_weakWayBelowSetIoi_of_finite (finite_singleton Lemma49CounterexamplePoset.g)
  have hint : @interior Lemma49CounterexamplePoset (wf _) (upperClosure F : Set _) = F := by
    rw [hFup.upperClosure]
    exact @IsOpen.interior_eq Lemma49CounterexamplePoset (wf _) F hFopen
  have hunion : (⋃ x ∈ F, Order.weakWayBelowIoi x) = ∅ := by
    ext p
    simp only [mem_iUnion, exists_prop, mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro _ ⟨f, rfl⟩ hp
    rw [lemma49_weakWayBelowIoi_fn f] at hp
    exact hp
  refine ⟨lemma49_isModeratelyMeetContinuous, hFne, hint, hunion, ?_⟩
  rw [hint, hunion]
  intro hsub
  obtain ⟨x, hxF⟩ := hFne
  exact hsub hxF

/-- Refutation of the un-finitized statement of Lemma 4.9 across arbitrary (non-quasiexact)
moderately meet-continuous partial orders. -/
theorem erratum_lemma_4_9_disproof :
    ¬ (∀ (P : Type) [PartialOrder P], IsModeratelyMeetContinuous P →
      ∀ F : Set P, F.Nonempty →
        @interior P (wf P) (upperClosure F : Set P) ⊆
          ⋃ x ∈ F, Order.weakWayBelowIoi x) := by
  intro h
  obtain ⟨hMMC, hFne, _, _, hnot⟩ := erratum_lemma_4_9_counterexample
  exact hnot (h Lemma49CounterexamplePoset hMMC _ hFne)

end Papers.arxiv_2211_14707
