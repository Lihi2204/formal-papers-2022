/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Bożyk, Oscar Defrain, Karolina
   Okrasa, Michał Pilipczuk, "On digraphs without onion star immersions", arXiv:2211.15477 (v1),
   https://arxiv.org/abs/2211.15477v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15477.Defs
import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Tactic.Positivity

/-!
# Well-Crossing Pairs, Safe Crossings, and Trimming Subclaims

Formalization of well-crossing pair reversal symmetry, safe and dangerous crossing monotonicity,
cut-point decomposition along an incoming path, and the two Kővári–Sós–Turán trimming subclaims
(`cla:same-paths` and repaired `cla:paths`) under standard Lean axioms:

1. **Well-crossing pair reversal and witnesses**: `isWellCrossingPair_reverse_iff` and
   `exists_isWellCrossingPair_and_not`.
2. **Safe and dangerous crossings**: `IsSafeCrossing.mono_arcLt`,
   `IsDangerousCrossing.anti_arcLt`, and `exists_isSafeCrossing_and_isDangerousCrossing`.
3. **Threshold inequalities and cut-point lemma**: `eight_le_singleOutAux`,
   `two_mul_le_singleOutThird`, `one_le_singleOutThird`, `six_mul_le_singleOutBound`,
   `three_le_singleOutBound`, and `exists_cut_arc_of_isWellCrossingPair`.
4. **Safe-crossing trimming (`cla:same-paths`)**: `exists_wellCrossing_trimmed_safe`, extracting
   a balanced well-crossing pair `(Sbar', R')` of size `singleOutAux n` disjoint from the cut
   path `q`.
5. **Pair-trimmed well-crossing (`cla:paths`)**: `exists_pair_trimmed_wellCrossing`, finding
   distinct `p₁, p₂ ∈ Sbar'` and well-crossing subfamilies `(P₀, R₀)` of size `2 * n` with `R₀`
   trimmed after the last crossing with `p₁` or `p₂`.
-/

public section

namespace Papers.arxiv_2211_15477

open TauCeti SimpleGraph Finset

universe u v

/-! ### 1. Well-Crossing Pair Reversal and Witnesses -/

section WellCrossingPair

variable {V : Type u} {Q : V → V → Type v}

/-- Reversing all arrows swaps and reverses the two families of a well-crossing pair. -/
@[simp]
theorem isWellCrossingPair_reverse_iff {x : V}
    (P : Finset (Σ t : V, ArrowWalk Q x t)) (R : Finset (Σ s : V, ArrowWalk Q s x)) :
    IsWellCrossingPair (ReverseHom Q) x
        (R.map (reverseInPath Q x).toEmbedding)
        (P.map (reverseOutPath Q x).toEmbedding) ↔ IsWellCrossingPair Q x P R := by
  have hout : ∀ p : Σ t : V, ArrowWalk Q x t,
      (reverseOutPath Q x).toEmbedding p = ⟨p.1, p.2.reverse⟩ :=
    fun p ↦ reverseOutPath_apply Q x p
  have hin : ∀ q : Σ s : V, ArrowWalk Q s x,
      (reverseInPath Q x).toEmbedding q = ⟨q.1, q.2.reverse⟩ :=
    fun q ↦ reverseInPath_apply Q x q
  rw [isWellCrossingPair_iff, isWellCrossingPair_iff]
  constructor
  · rintro ⟨hR, hP, hRdisj, hPdisj, hcross⟩
    refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_,
      fun q₁ hq₁ q₂ hq₂ hne ↦ ?_, fun p hp q hq ↦ ?_⟩
    · have hp' := hP _ (mem_map.2 ⟨p, hp, rfl⟩)
      rw [hout] at hp'
      exact (ArrowWalk.isPath_reverse _).1 hp'
    · have hq' := hR _ (mem_map.2 ⟨q, hq, rfl⟩)
      rw [hin] at hq'
      exact (ArrowWalk.isPath_reverse _).1 hq'
    · have hd := hPdisj (mem_coe.2 (mem_map.2 ⟨p₁, hp₁, rfl⟩))
        (mem_coe.2 (mem_map.2 ⟨p₂, hp₂, rfl⟩))
        fun heq ↦ hne ((reverseOutPath Q x).injective heq)
      rw [hout, hout] at hd
      exact (ArrowWalk.disjoint_arrows_reverse_iff _ _).1 hd
    · have hd := hRdisj (mem_coe.2 (mem_map.2 ⟨q₁, hq₁, rfl⟩))
        (mem_coe.2 (mem_map.2 ⟨q₂, hq₂, rfl⟩))
        fun heq ↦ hne ((reverseInPath Q x).injective heq)
      rw [hin, hin] at hd
      exact (ArrowWalk.disjoint_arrows_reverse_iff _ _).1 hd
    · have hc := hcross _ (mem_map.2 ⟨q, hq, rfl⟩) _ (mem_map.2 ⟨p, hp, rfl⟩)
      rw [hin, hout] at hc
      rw [← ArrowWalk.disjoint_arrows_reverse_iff]
      exact mt List.Disjoint.symm hc
  · rintro ⟨hP, hR, hPdisj, hRdisj, hcross⟩
    refine ⟨fun _ hq ↦ ?_, fun _ hp ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne ↦ ?_,
      fun p₁ hp₁ p₂ hp₂ hne ↦ ?_, fun q hq p hp ↦ ?_⟩
    · rcases mem_map.1 hq with ⟨q₀, hq₀, rfl⟩
      rw [hin]
      exact (ArrowWalk.isPath_reverse _).2 (hR q₀ hq₀)
    · rcases mem_map.1 hp with ⟨p₀, hp₀, rfl⟩
      rw [hout]
      exact (ArrowWalk.isPath_reverse _).2 (hP p₀ hp₀)
    · rcases mem_map.1 (mem_coe.1 hq₁) with ⟨q₁₀, hq₁₀, rfl⟩
      rcases mem_map.1 (mem_coe.1 hq₂) with ⟨q₂₀, hq₂₀, rfl⟩
      rw [hin, hin, ArrowWalk.disjoint_arrows_reverse_iff]
      exact hRdisj hq₁₀ hq₂₀ fun heq ↦ hne (by rw [heq])
    · rcases mem_map.1 (mem_coe.1 hp₁) with ⟨p₁₀, hp₁₀, rfl⟩
      rcases mem_map.1 (mem_coe.1 hp₂) with ⟨p₂₀, hp₂₀, rfl⟩
      rw [hout, hout, ArrowWalk.disjoint_arrows_reverse_iff]
      exact hPdisj hp₁₀ hp₂₀ fun heq ↦ hne (by rw [heq])
    · rcases mem_map.1 hq with ⟨q₀, hq₀, rfl⟩
      rcases mem_map.1 hp with ⟨p₀, hp₀, rfl⟩
      rw [hin, hout, ArrowWalk.disjoint_arrows_reverse_iff]
      exact mt List.Disjoint.symm (hcross p₀ hp₀ q₀ hq₀)

private abbrev WcCycleFin3 (u w : Fin 3) : Type :=
  PLift ((u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 0))

private instance instFintypeWcCycleFin3 (u w : Fin 3) : Fintype (WcCycleFin3 u w) :=
  inferInstanceAs (Fintype (PLift _))

/-- Nontrivial positive and negative witnesses for `IsWellCrossingPair` on the directed 3-cycle:
`{0 → 1 → 2}` and `{1 → 2 → 0}` form a well-crossing pair rooted at `0`, whereas `{0 → 1}` and
`{1 → 2 → 0}` fail to cross. -/
theorem exists_isWellCrossingPair_and_not :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (Q : V → V → Type)
      (_ : ∀ u w, Fintype (Q u w)) (x : V)
      (P₁ P₂ : Finset (Σ t : V, ArrowWalk Q x t)) (R₁ R₂ : Finset (Σ s : V, ArrowWalk Q s x)),
      IsLoopless Q ∧ P₁.Nonempty ∧ R₁.Nonempty ∧ IsWellCrossingPair Q x P₁ R₁ ∧
      P₂.Nonempty ∧ R₂.Nonempty ∧ ¬ IsWellCrossingPair Q x P₂ R₂ := by
  let e01 : WcCycleFin3 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let e12 : WcCycleFin3 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  let e20 : WcCycleFin3 2 0 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  let p₁ : ArrowWalk WcCycleFin3 0 2 := ((ArrowWalk.nil 0).cons e01).cons e12
  let p₂ : ArrowWalk WcCycleFin3 0 1 := (ArrowWalk.nil 0).cons e01
  let q : ArrowWalk WcCycleFin3 1 0 := ((ArrowWalk.nil 1).cons e12).cons e20
  refine ⟨Fin 3, inferInstance, inferInstance, WcCycleFin3, inferInstance, 0,
    {⟨2, p₁⟩}, {⟨1, p₂⟩}, {⟨1, q⟩}, {⟨1, q⟩},
    (isLoopless_iff _).2 fun w ↦ ⟨fun ⟨h⟩ ↦ by fin_cases w <;> simp at h⟩,
    singleton_nonempty _, singleton_nonempty _, ?_,
    singleton_nonempty _, singleton_nonempty _, ?_⟩
  · rw [isWellCrossingPair_iff]
    refine ⟨by simp [p₁, ArrowWalk.isPath_def], by simp [q, ArrowWalk.isPath_def],
      by simp, by simp, fun a ha b hb hdisj ↦ ?_⟩
    rw [mem_singleton.1 ha, mem_singleton.1 hb] at hdisj
    exact hdisj (a := ⟨1, 2, e12⟩) (by simp [p₁, ArrowWalk.arrows_cons])
      (by simp [q, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil])
  · intro hwc; rw [isWellCrossingPair_iff] at hwc
    apply hwc.2.2.2.2 ⟨1, p₂⟩ (mem_singleton_self _) ⟨1, q⟩ (mem_singleton_self _)
    intro a ha₁ ha₂
    simp only [p₂, q, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
      List.mem_append, List.mem_singleton] at ha₁ ha₂
    subst ha₁; rcases ha₂ with ha₂ | ha₂ <;> simp at ha₂

end WellCrossingPair

/-! ### 2. Safe and Dangerous Crossings -/

section SafeAndDangerous

variable {V : Type u} {Q : V → V → Type v} {x : V}

/-- Along a trail `p`, safety is upward-closed under `p.ArcLt` among crossings with `q`. -/
theorem IsSafeCrossing.mono_arcLt {R : Finset (Σ s : V, ArrowWalk Q s x)}
    {t : V} {p : ArrowWalk Q x t} (hp : p.IsTrail) {q : Σ s : V, ArrowWalk Q s x}
    {e₁ e₂ : Σ u w, Q u w} (h : IsSafeCrossing R p q e₁) (hlt : p.ArcLt e₁ e₂)
    (he₂ : e₂ ∈ q.2.arrows) : IsSafeCrossing R p q e₂ := by
  obtain ⟨-, -, R', hR', hcard, hr⟩ := (isSafeCrossing_iff _ _ _ _).1 h
  refine (isSafeCrossing_iff _ _ _ _).2 ⟨hlt.mem_right, he₂, R', hR', hcard, fun r hr' ↦ ?_⟩
  obtain ⟨hne, a, ha, hae₁⟩ := hr r hr'
  exact ⟨hne, a, ha, hp.arcLt_trans hae₁ hlt⟩

/-- Along a trail `p`, dangerousness is downward-closed under `p.ArcLt` among crossings with `q`.
-/
theorem IsDangerousCrossing.anti_arcLt {R : Finset (Σ s : V, ArrowWalk Q s x)}
    {t : V} {p : ArrowWalk Q x t} (hp : p.IsTrail) {q : Σ s : V, ArrowWalk Q s x}
    {e₁ e₂ : Σ u w, Q u w} (h : IsDangerousCrossing R p q e₂) (hlt : p.ArcLt e₁ e₂)
    (he₁ : e₁ ∈ q.2.arrows) : IsDangerousCrossing R p q e₁ := by
  obtain ⟨-, he₂q, hnsafe⟩ := (isDangerousCrossing_iff _ _ _ _).1 h
  exact (isDangerousCrossing_iff _ _ _ _).2
    ⟨hlt.mem_left, he₁, fun hsafe ↦ hnsafe (hsafe.mono_arcLt hp hlt he₂q)⟩

private abbrev SafeWitnessFin4 (u w : Fin 4) : Type :=
  PLift ((u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 3) ∨ (u = 2 ∧ w = 0) ∨ (u = 3 ∧ w = 0))

private instance instFintypeSafeWitnessFin4 (u w : Fin 4) : Fintype (SafeWitnessFin4 u w) :=
  inferInstanceAs (Fintype (PLift _))

/-- Nontrivial witness separating `IsSafeCrossing` and `IsDangerousCrossing` on a 4-vertex
loopless finite multidigraph: for `p = 0 → 1 → 2 → 3` and `R = {1 → 2 → 0, 2 → 3 → 0}`, the first
crossing `1 → 2` is dangerous whereas the second crossing `2 → 3` is safe. -/
theorem exists_isSafeCrossing_and_isDangerousCrossing :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (Q : V → V → Type)
      (_ : ∀ u w, Fintype (Q u w)) (x : V) (R : Finset (Σ s : V, ArrowWalk Q s x))
      (t : V) (p : ArrowWalk Q x t) (q₁ q₂ : Σ s : V, ArrowWalk Q s x) (e₁ e₂ : Σ u w, Q u w),
      IsLoopless Q ∧ IsWellCrossingPair Q x {⟨t, p⟩} R ∧
      q₁ ∈ R ∧ q₂ ∈ R ∧ IsDangerousCrossing R p q₁ e₁ ∧ IsSafeCrossing R p q₂ e₂ := by
  classical
  let a01 : SafeWitnessFin4 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let a12 : SafeWitnessFin4 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  let a23 : SafeWitnessFin4 2 3 := ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  let a20 : SafeWitnessFin4 2 0 := ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  let a30 : SafeWitnessFin4 3 0 := ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
  let p : ArrowWalk SafeWitnessFin4 0 3 := (((ArrowWalk.nil 0).cons a01).cons a12).cons a23
  let q₁ : Σ s : Fin 4, ArrowWalk SafeWitnessFin4 s 0 := ⟨1, ((ArrowWalk.nil 1).cons a12).cons a20⟩
  let q₂ : Σ s : Fin 4, ArrowWalk SafeWitnessFin4 s 0 := ⟨2, ((ArrowWalk.nil 2).cons a23).cons a30⟩
  let e₁ : Σ u w, SafeWitnessFin4 u w := ⟨1, 2, a12⟩
  let e₂ : Σ u w, SafeWitnessFin4 u w := ⟨2, 3, a23⟩
  let R : Finset (Σ s : Fin 4, ArrowWalk SafeWitnessFin4 s 0) := {q₁, q₂}
  have hq₁₂ : q₁ ≠ q₂ := fun h ↦ by have hfst := congrArg Sigma.fst h; simp [q₁, q₂] at hfst
  have hq_disj : q₁.2.arrows.Disjoint q₂.2.arrows := by
    intro a ha₁ ha₂
    simp only [q₁, q₂, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
      List.mem_append, List.mem_singleton] at ha₁ ha₂
    rcases ha₁ with rfl | rfl <;> rcases ha₂ with h | h <;> simp at h
  have hp_arrows : p.arrows = [⟨0, 1, a01⟩, e₁, e₂] := by simp [p, e₁, e₂, ArrowWalk.arrows_cons]
  have he₁_p : e₁ ∈ p.arrows := by rw [hp_arrows]; simp
  have he₂_p : e₂ ∈ p.arrows := by rw [hp_arrows]; simp
  have he₁_q₁ : e₁ ∈ q₁.2.arrows := by simp [q₁, e₁, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
  have he₂_q₂ : e₂ ∈ q₂.2.arrows := by simp [q₂, e₂, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
  have hwc : IsWellCrossingPair SafeWitnessFin4 0 {⟨3, p⟩} R := by
    rw [isWellCrossingPair_iff]
    refine ⟨by simp [p, ArrowWalk.isPath_def], fun q hq ↦ ?_, by simp,
      fun a ha b hb hab ↦ ?_, fun a ha b hb hdisj ↦ ?_⟩
    · rcases mem_insert.1 hq with rfl | hq
      · simp [q₁, ArrowWalk.isPath_def]
      · rw [mem_singleton.1 hq]; simp [q₂, ArrowWalk.isPath_def]
    · rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb
      · exact (hab rfl).elim
      · exact mem_singleton.1 hb ▸ hq_disj
      · exact mem_singleton.1 ha ▸ hq_disj.symm
      · exact (hab ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm)).elim
    · rw [mem_singleton.1 ha] at hdisj
      exact (mem_insert.1 hb).elim (fun h ↦ hdisj he₁_p (h ▸ he₁_q₁))
        (fun h ↦ hdisj he₂_p (mem_singleton.1 h ▸ he₂_q₂))
  have hR_card : R.card = 2 := card_pair hq₁₂
  refine ⟨Fin 4, inferInstance, inferInstance, SafeWitnessFin4, inferInstance, 0,
    R, 3, p, q₁, q₂, e₁, e₂, (isLoopless_iff _).2 fun w ↦ ⟨fun ⟨h⟩ ↦ by fin_cases w <;> simp at h⟩,
    hwc, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _), ?_, ?_⟩
  · rw [isDangerousCrossing_iff]
    refine ⟨he₁_p, he₁_q₁, fun hsafe ↦ ?_⟩
    obtain ⟨_, _, R', hR', hcard, hr⟩ := (isSafeCrossing_iff _ _ _ _).1 hsafe
    have hR'_empty : R' = ∅ := eq_empty_iff_forall_notMem.2 fun r hr' ↦ by
      obtain ⟨-, a, ha_r, ha_lt⟩ := hr r hr'
      obtain ⟨i, j, hi, hj, hij, hget_i, hget_j⟩ := (ArrowWalk.arcLt_iff _ _ _).1 ha_lt
      have hget_j' : p.arrows[j]? = some e₁ := by rw [List.getElem?_eq_getElem hj, hget_j]
      have hj1 : j = 1 := by
        rw [hp_arrows] at hget_j'; rcases j with _ | _ | _ | j <;> simp [e₁, e₂] at hget_j' ⊢
      have hi0 : i = 0 := by omega
      have hget_i' : p.arrows[i]? = some a := by rw [List.getElem?_eq_getElem hi, hget_i]
      have ha01 : a = ⟨0, 1, a01⟩ := by
        rw [hp_arrows, hi0] at hget_i'; simp at hget_i'; exact hget_i'.symm
      rw [ha01] at ha_r
      rcases mem_insert.1 (hR' hr') with rfl | hr₂
      · simp [q₁, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil] at ha_r
      · rw [mem_singleton.1 hr₂] at ha_r
        simp [q₂, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil] at ha_r
    rw [hR'_empty, card_empty, hR_card] at hcard; omega
  · rw [isSafeCrossing_iff]
    refine ⟨he₂_p, he₂_q₂, {q₁}, singleton_subset_iff.2 (mem_insert_self _ _),
      by rw [hR_card, card_singleton]; omega, fun r hr ↦ ?_⟩
    rw [mem_singleton.1 hr]
    exact ⟨hq₁₂, e₁, he₁_q₁, (ArrowWalk.arcLt_iff _ _ _).2 ⟨1, 2, by simp [hp_arrows],
      by simp [hp_arrows], by decide, by simp [hp_arrows], by simp [hp_arrows]⟩⟩

end SafeAndDangerous

/-! ### 3. Threshold Inequalities and Cut-Point Lemma -/

section ThresholdsAndCutPoint

/-- The auxiliary threshold is always at least `8`. -/
theorem eight_le_singleOutAux (n : ℕ) : 8 ≤ singleOutAux n := by
  rw [singleOutAux_def]; exact le_max_left _ _

/-- The one-third threshold is at least `2 * n`. -/
theorem two_mul_le_singleOutThird (n : ℕ) : 2 * n ≤ singleOutThird n := by
  rw [singleOutThird_def]; exact le_max_left _ _

/-- The one-third threshold is always at least `1`. -/
theorem one_le_singleOutThird (n : ℕ) : 1 ≤ singleOutThird n := by
  rw [singleOutThird_def]; exact le_trans (Nat.le_add_left 1 _) (le_max_right _ _)

/-- The single-onion bound is at least `6 * n`. -/
theorem six_mul_le_singleOutBound (n : ℕ) : 6 * n ≤ singleOutBound n := by
  rw [singleOutBound_def]; have := two_mul_le_singleOutThird n; omega

/-- The single-onion bound is always at least `3`. -/
theorem three_le_singleOutBound (n : ℕ) : 3 ≤ singleOutBound n := by
  rw [singleOutBound_def]; have := one_le_singleOutThird n; omega

private lemma list_append_cons_right_inj_of_nodup {α : Type*}
    {l₁ l₂ r₁ r₂ : List α} {a : α}
    (hnd : (l₁ ++ a :: r₁).Nodup) (heq : l₁ ++ a :: r₁ = l₂ ++ a :: r₂) : r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact (List.cons.inj heq).2
    | cons _ _ =>
      obtain ⟨rfl, hr⟩ := List.cons.inj heq
      exact ((List.nodup_cons.1 hnd).1 (hr ▸ List.mem_append_right _ (List.mem_cons_self ..))).elim
  | cons _ l₁ ih =>
    cases l₂ with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj heq
      exact ((List.nodup_cons.1 hnd).1 (List.mem_append_right _ (List.mem_cons_self ..))).elim
    | cons _ l₂ => exact ih (List.nodup_cons.1 hnd).2 (List.cons.inj heq).2

private lemma list_exists_cut_of_step_le_one {α : Type*} (f : List α → ℕ) (hf_nil : f [] = 0)
    (hf_mono : ∀ (a : α) (l : List α), f l ≤ f (a :: l) ∧ f (a :: l) ≤ f l + 1) {M : ℕ} :
    ∀ (l : List α), M < f l →
      ∃ (l₁ l₂ : List α) (a : α), l = l₁ ++ a :: l₂ ∧ f l₂ = M ∧ f (a :: l₂) = M + 1
  | [], h => by rw [hf_nil] at h; omega
  | a :: t, h => by
    by_cases hM : M < f t
    · obtain ⟨l₁, l₂, b, ht, hm, hm'⟩ := list_exists_cut_of_step_le_one f hf_nil hf_mono t hM
      exact ⟨a :: l₁, l₂, b, by rw [ht]; rfl, hm, hm'⟩
    · have ⟨hle, hstep⟩ := hf_mono a t; exact ⟨[], t, a, rfl, by omega, by omega⟩

/-- **Cut-point lemma**: for a well-crossing pair `(P, R)` with `P.card = 3 * M` (`1 ≤ M`) and
`q ∈ R`, there exists an arc `e` on `q` such that the suffix of `q` strictly after `e` crosses
exactly `M` paths of `P` and the suffix from `e` crosses `M + 1` paths of `P`. -/
theorem exists_cut_arc_of_isWellCrossingPair {V : Type u} {Q : V → V → Type v} {x : V}
    {P : Finset (Σ t : V, ArrowWalk Q x t)} {R : Finset (Σ s : V, ArrowWalk Q s x)}
    (h : IsWellCrossingPair Q x P R) {M : ℕ} (hM : 1 ≤ M) (hP : P.card = 3 * M)
    {q : Σ s : V, ArrowWalk Q s x} (hq : q ∈ R) :
    ∃ (e : Σ u w, Q u w) (he : e ∈ q.2.arrows)
      (P_after P_from : Finset (Σ t : V, ArrowWalk Q x t)),
      P_after ⊆ P ∧ P_from ⊆ P ∧ P_after.card = M ∧ P_from.card = M + 1 ∧
      (∀ p ∈ P, p ∈ P_after ↔ ¬ p.2.arrows.Disjoint (q.2.suffixAfter he).arrows) ∧
      (∀ p ∈ P, p ∈ P_from ↔ ¬ p.2.arrows.Disjoint (q.2.suffixFrom he).arrows) := by
  classical
  obtain ⟨_, hR_path, hP_disj, _, hcross⟩ := (isWellCrossingPair_iff _ _ _ _).1 h
  let crossCount : List (Σ u w, Q u w) → ℕ := fun l ↦ #(P.filter fun p ↦ ¬ p.2.arrows.Disjoint l)
  have hstep : ∀ (a : Σ u w, Q u w) (l : List (Σ u w, Q u w)),
      crossCount l ≤ crossCount (a :: l) ∧ crossCount (a :: l) ≤ crossCount l + 1 := by
    intro a l
    let S₁ := P.filter fun p ↦ ¬ p.2.arrows.Disjoint l
    let S₂ := P.filter fun p ↦ ¬ p.2.arrows.Disjoint (a :: l)
    have hsub : S₁ ⊆ S₂ := fun p hp ↦ mem_filter.2 ⟨(mem_filter.1 hp).1, fun hdisj ↦
      (mem_filter.1 hp).2 fun b hb₁ hb₂ ↦ hdisj hb₁ (List.mem_cons_of_mem a hb₂)⟩
    have hdiff : (S₂ \ S₁).card ≤ 1 := by
      rw [card_le_one]; intro p₁ hp₁ p₂ hp₂
      rw [mem_sdiff, mem_filter, mem_filter] at hp₁ hp₂
      have mem_a : ∀ {p}, p ∈ P → ¬ p.2.arrows.Disjoint (a :: l) →
          ¬ (p ∈ P ∧ ¬ p.2.arrows.Disjoint l) → a ∈ p.2.arrows := fun hp h₂ h₁ ↦ by
        by_contra hna; apply h₂; intro b hb₁ hb₂
        rcases List.mem_cons.1 hb₂ with rfl | hb₂
        · exact hna hb₁
        · exact Classical.not_not.1 (fun hnd ↦ h₁ ⟨hp, hnd⟩) hb₁ hb₂
      by_contra hne
      exact hP_disj hp₁.1.1 hp₂.1.1 hne
        (mem_a hp₁.1.1 hp₁.1.2 hp₁.2) (mem_a hp₂.1.1 hp₂.1.2 hp₂.2)
    have hcard_eq := card_sdiff_add_card_inter S₂ S₁
    rw [inter_eq_right.2 hsub] at hcard_eq
    change S₁.card ≤ S₂.card ∧ S₂.card ≤ S₁.card + 1
    exact ⟨card_le_card hsub, by omega⟩
  have hfull : crossCount q.2.arrows = 3 * M := by
    have hfilt : (P.filter fun p ↦ ¬ p.2.arrows.Disjoint q.2.arrows) = P :=
      filter_eq_self.2 fun p hp ↦ hcross p hp q hq
    dsimp only [crossCount]; rw [hfilt, hP]
  obtain ⟨l₁, l₂, e, heq_list, hl₂, hal₂⟩ :=
    list_exists_cut_of_step_le_one (M := M) crossCount (by simp [crossCount]) hstep q.2.arrows
      (by rw [hfull]; omega)
  have he : e ∈ q.2.arrows := by rw [heq_list]; simp
  have hnd : (l₁ ++ e :: l₂).Nodup := heq_list ▸ (ArrowWalk.isTrail_iff _).1 (hR_path q hq).isTrail
  have hsuf_after : (q.2.suffixAfter he).arrows = l₂ := (list_append_cons_right_inj_of_nodup hnd
    (heq_list.symm.trans (ArrowWalk.arrows_eq_prefixBefore_cons_suffixAfter q.2 he))).symm
  have hsuf_from : (q.2.suffixFrom he).arrows = e :: l₂ := by
    rw [ArrowWalk.arrows_suffixFrom, hsuf_after]
  refine ⟨e, he, P.filter fun p ↦ ¬ p.2.arrows.Disjoint (q.2.suffixAfter he).arrows,
    P.filter fun p ↦ ¬ p.2.arrows.Disjoint (q.2.suffixFrom he).arrows,
    filter_subset _ _, filter_subset _ _, ?_, ?_, fun p hp ↦ by simp [hp], fun p hp ↦ by simp [hp]⟩
  · simpa [crossCount, hsuf_after] using hl₂
  · simpa [crossCount, hsuf_from] using hal₂

end ThresholdsAndCutPoint

/-! ### 4. Safe-Crossing Trimming (`cla:same-paths`) -/

section SafeTrimming

/-- Two non-disjoint lists share at least one common element. -/
theorem exists_mem_of_not_disjoint {α : Type*} {l₁ l₂ : List α} (h : ¬ l₁.Disjoint l₂) :
    ∃ a, a ∈ l₁ ∧ a ∈ l₂ := by
  by_contra hnone; apply h; intro a ha₁ ha₂; exact hnone ⟨a, ha₁, ha₂⟩

/-- If `ep` is the `<_p`-earliest arrow of a trail `p` lying in `F`, then the prefix of `p`
strictly before `ep` is arrow-disjoint from `F`. -/
theorem prefixBefore_disjoint_of_min {V : Type u} {Q : V → V → Type v} {s t : V}
    {p : ArrowWalk Q s t} (hp : p.IsTrail) {F : List (Σ u w, Q u w)}
    {ep : Σ u w, Q u w} (hep : ep ∈ p.arrows)
    (hmin : ∀ a ∈ p.arrows, a ∈ F → a ≠ ep → p.ArcLt ep a) :
    (p.prefixBefore hep).arrows.Disjoint F := fun a ha₁ ha₂ ↦
  let hlt := (hp.mem_arrows_prefixBefore_iff hep).1 ha₁
  hp.arcLt_asymm hlt (hmin a hlt.mem_left ha₂ (hp.arcLt_ne hlt))

private lemma exists_complete_bipartite_of_rel_card_gt {α β : Type*}
    (R : α → β → Prop) [DecidableRel R] (A : Finset α) (B : Finset β) {k : ℕ} (hk : 1 ≤ k)
    (hcard :
      ((k : ℝ) - 1) ^ ((1 : ℝ) / (k : ℝ)) * (A.card : ℝ) *
        (B.card : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) + ((k : ℝ) - 1) * (B.card : ℝ) <
        (#((A ×ˢ B).filter fun p ↦ R p.1 p.2) : ℝ)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, A'.card = k ∧ B'.card = k ∧ ∀ a ∈ A', ∀ b ∈ B', R a b := by
  classical
  let G : SimpleGraph (↥A ⊕ ↥B) := {
    Adj x y := match x, y with
      | Sum.inl a, Sum.inr b | Sum.inr b, Sum.inl a => R a.1 b.1
      | _, _ => False
    symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
    loopless := ⟨by rintro (a | b) h <;> exact h⟩
  }
  have hG : G ≤ completeBipartiteGraph ↥A ↥B := by
    rintro (a | b) (a' | b') h <;> simp [G, completeBipartiteGraph_adj] at h ⊢
  have hedge_card : #G.edgeFinset = #((A ×ˢ B).filter fun p ↦ R p.1 p.2) := by
    symm
    refine Finset.card_bij
      (fun p hp ↦ s(Sum.inl ⟨p.1, (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1⟩,
        Sum.inr ⟨p.2, (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2⟩))
      (fun p hp ↦ by simpa [G] using (Finset.mem_filter.1 hp).2)
      (fun _ _ _ _ heq ↦ ?_) (fun e he ↦ ?_)
    · rcases Sym2.eq_iff.1 heq with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
      · exact Prod.ext (congrArg Subtype.val (Sum.inl.inj h₁))
          (congrArg Subtype.val (Sum.inr.inj h₂))
      · exact (Sum.inl_ne_inr h₁).elim
    · rcases e with ⟨x, y⟩; rw [mem_edgeFinset] at he
      rcases x with a | b <;> rcases y with a' | b'
      · exact False.elim he
      · exact ⟨(a.1, b'.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a.2, b'.2⟩, he⟩, rfl⟩
      · exact ⟨(a'.1, b.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a'.2, b.2⟩, he⟩,
          Sym2.eq_swap⟩
      · exact False.elim he
  have hcont : completeBipartiteGraph (Fin k) (Fin k) ⊑ G := by
    by_contra hfree
    have hle := card_edgeFinset_le_of_free_completeBipartiteGraph hk hk hG hfree
    rw [hedge_card, Fintype.card_coe, Fintype.card_coe] at hle; exact not_lt_of_ge hle hcard
  obtain ⟨L, S, hLcard, hScard, hcomp⟩ := completeBipartiteGraph_isContained_iff.1 hcont
  simp only [Fintype.card_fin] at hLcard hScard
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
  have hextract : ∀ (X Y : Finset (↥A ⊕ ↥B)), X.card = k → Y.card = k → G.IsCompleteBetween X Y →
      (∀ x ∈ X, ∃ a : ↥A, x = Sum.inl a) → (∀ y ∈ Y, ∃ b : ↥B, y = Sum.inr b) →
      ∃ A' ⊆ A, ∃ B' ⊆ B, A'.card = k ∧ B'.card = k ∧ ∀ a ∈ A', ∀ b ∈ B', R a b := by
    intro X Y hXc hYc hXY hX hY
    let A₀ : Finset ↥A := X.preimage Sum.inl fun _ _ _ _ h ↦ Sum.inl_injective h
    let B₀ : Finset ↥B := Y.preimage Sum.inr fun _ _ _ _ h ↦ Sum.inr_injective h
    have hA₀ : A₀.map ⟨Sum.inl, Sum.inl_injective⟩ = X := by
      ext z; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, ha, hz⟩ ↦ hz ▸ Finset.mem_preimage.1 ha,
        fun hz ↦ let ⟨a, ha⟩ := hX z hz; ⟨a, Finset.mem_preimage.2 (ha ▸ hz), ha.symm⟩⟩
    have hB₀ : B₀.map ⟨Sum.inr, Sum.inr_injective⟩ = Y := by
      ext z; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨b, hb, hz⟩ ↦ hz ▸ Finset.mem_preimage.1 hb,
        fun hz ↦ let ⟨b, hb⟩ := hY z hz; ⟨b, Finset.mem_preimage.2 (hb ▸ hz), hb.symm⟩⟩
    refine ⟨A₀.map ⟨Subtype.val, Subtype.val_injective⟩,
      fun _ ha ↦ let ⟨⟨_, ha'⟩, _, heq⟩ := Finset.mem_map.1 ha; heq ▸ ha',
      B₀.map ⟨Subtype.val, Subtype.val_injective⟩,
      fun _ hb ↦ let ⟨⟨_, hb'⟩, _, heq⟩ := Finset.mem_map.1 hb; heq ▸ hb',
      by rw [Finset.card_map, ← Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩, hA₀, hXc],
      by rw [Finset.card_map, ← Finset.card_map ⟨Sum.inr, Sum.inr_injective⟩, hB₀, hYc],
      fun _ ha _ hb ↦ ?_⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha; obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
    exact hXY (Finset.mem_preimage.1 ha') (Finset.mem_preimage.1 hb')
  have hside_inr : ∀ {a : ↥A} {y : ↥A ⊕ ↥B}, G.Adj (Sum.inl a) y → ∃ b : ↥B, y = Sum.inr b := by
    rintro a (a' | b) h; · exact False.elim h
    exact ⟨b, rfl⟩
  have hside_inl : ∀ {b : ↥B} {x : ↥A ⊕ ↥B}, G.Adj (Sum.inr b) x → ∃ a : ↥A, x = Sum.inl a := by
    rintro b (a | b') h; · exact ⟨a, rfl⟩
    exact False.elim h
  rcases hx₀' : x₀ with a₀ | b₀
  · have hS : ∀ y ∈ S, ∃ b : ↥B, y = Sum.inr b := fun y hy ↦ hside_inr (hx₀' ▸ hcomp hx₀ hy)
    obtain ⟨b₀, hb₀⟩ := hS y₀ hy₀
    exact hextract L S hLcard hScard hcomp
      (fun x hx ↦ hside_inl (hb₀ ▸ (hcomp hx hy₀).symm)) hS
  · have hS : ∀ y ∈ S, ∃ a : ↥A, y = Sum.inl a := fun y hy ↦ hside_inl (hx₀' ▸ hcomp hx₀ hy)
    obtain ⟨a₀, ha₀⟩ := hS y₀ hy₀
    exact hextract S L hScard hLcard (fun _ hy _ hx ↦ (hcomp hx hy).symm) hS
      (fun x hx ↦ hside_inr (ha₀ ▸ (hcomp hx hy₀).symm))

private lemma kst_density_ineq {k : ℕ} (hk : 1 ≤ k) {A B c d : ℕ}
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hB : B ≤ c * A) (hA : (2 * d * c * k) ^ k + 1 ≤ A) :
    ((k : ℝ) - 1) ^ ((1 : ℝ) / (k : ℝ)) * (A : ℝ) * (B : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) +
      ((k : ℝ) - 1) * (B : ℝ) < (A : ℝ) ^ 2 / (d : ℝ) := by
  have hk_r : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hc_r : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hbase_ge : 1 ≤ 2 * d * c * k := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hd) hc) hk
  have hpow_ge : 1 ≤ (2 * d * c * k) ^ k := Nat.one_le_pow _ _ hbase_ge
  have hA_r : (1 : ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
  have hA_pos : (0 : ℝ) < A := lt_of_lt_of_le zero_lt_one hA_r
  have hinv_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hinv_le : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by positivity)]; exact hk_r
  have hcoeff : ((k : ℝ) - 1) ^ ((1 : ℝ) / k) ≤ k :=
    (Real.rpow_le_rpow (by linarith) (by linarith) hinv_pos.le).trans
      ((Real.rpow_le_rpow_of_exponent_le hk_r hinv_le).trans (Real.rpow_one _).le)
  have hexp_nn : 0 ≤ 1 - (1 : ℝ) / k := by linarith
  have hexp_le : 1 - (1 : ℝ) / k ≤ 1 := by linarith
  have hB_le : (B : ℝ) ≤ c * A := by exact_mod_cast hB
  have hBrpow : (B : ℝ) ^ (1 - (1 : ℝ) / k) ≤ c * (A : ℝ) ^ (1 - (1 : ℝ) / k) := by
    calc (B : ℝ) ^ (1 - (1 : ℝ) / k)
      _ ≤ ((c : ℝ) * A) ^ (1 - (1 : ℝ) / k) := Real.rpow_le_rpow (Nat.cast_nonneg B) hB_le hexp_nn
      _ = (c : ℝ) ^ (1 - (1 : ℝ) / k) * (A : ℝ) ^ (1 - (1 : ℝ) / k) :=
          Real.mul_rpow (Nat.cast_nonneg c) (Nat.cast_nonneg A)
      _ ≤ (c : ℝ) ^ (1 : ℝ) * (A : ℝ) ^ (1 - (1 : ℝ) / k) := by gcongr
      _ = (c : ℝ) * (A : ℝ) ^ (1 - (1 : ℝ) / k) := by rw [Real.rpow_one]
  have hApow : (A : ℝ) * (A : ℝ) ^ (1 - (1 : ℝ) / k) = (A : ℝ) ^ (2 - (1 : ℝ) / k) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (A : ℝ)]
    rw [← Real.rpow_add hA_pos]; ring_nf
  have hA_le_pow : (A : ℝ) ≤ (A : ℝ) ^ (2 - (1 : ℝ) / k) := by
    conv_lhs => rw [← Real.rpow_one (A : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hA_r (by linarith)
  have hpow_pos : (0 : ℝ) < (A : ℝ) ^ (2 - (1 : ℝ) / k) := Real.rpow_pos_of_pos hA_pos _
  have hterm1 : ((k : ℝ) - 1) ^ ((1 : ℝ) / k) * A * (B : ℝ) ^ (1 - (1 : ℝ) / k) ≤
      ((c : ℝ) * k) * (A : ℝ) ^ (2 - (1 : ℝ) / k) := by
    calc ((k : ℝ) - 1) ^ ((1 : ℝ) / k) * A * (B : ℝ) ^ (1 - (1 : ℝ) / k)
      _ ≤ (k : ℝ) * A * ((c : ℝ) * (A : ℝ) ^ (1 - (1 : ℝ) / k)) := by gcongr
      _ = ((c : ℝ) * k) * (A : ℝ) ^ (2 - (1 : ℝ) / k) := by rw [← hApow]; ring
  have hterm2 : ((k : ℝ) - 1) * B ≤ ((c : ℝ) * k) * (A : ℝ) ^ (2 - (1 : ℝ) / k) := by
    calc ((k : ℝ) - 1) * B ≤ (k : ℝ) * ((c : ℝ) * A) := by gcongr; linarith
      _ = ((c : ℝ) * k) * A := by ring
      _ ≤ ((c : ℝ) * k) * (A : ℝ) ^ (2 - (1 : ℝ) / k) := by gcongr
  have hlt_pow : ((2 * d * c * k : ℕ) : ℝ) < (A : ℝ) ^ ((1 : ℝ) / k) := by
    have hlt_nat : ((2 * d * c * k : ℕ) : ℝ) ^ k < A := by
      exact_mod_cast (by omega : (2 * d * c * k) ^ k < A)
    have hbase_pos : (0 : ℝ) < ((2 * d * c * k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * d * c * k)
    have hpow_lt := Real.rpow_lt_rpow (by positivity)
      (by rwa [Real.rpow_natCast] : ((2 * d * c * k : ℕ) : ℝ) ^ (k : ℝ) < A) hinv_pos
    rwa [← Real.rpow_mul hbase_pos.le, mul_one_div_cancel (by positivity),
      Real.rpow_one] at hpow_lt
  have hApow_sq : (A : ℝ) ^ ((1 : ℝ) / k) * (A : ℝ) ^ (2 - (1 : ℝ) / k) = (A : ℝ) ^ 2 := by
    rw [← Real.rpow_add hA_pos,
      show (1 : ℝ) / k + (2 - 1 / (k : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcoeff_lt : 2 * (c : ℝ) * k < (A : ℝ) ^ ((1 : ℝ) / k) / d := by
    rw [lt_div_iff₀ (by positivity)]
    calc (2 * (c : ℝ) * k) * d = ((2 * d * c * k : ℕ) : ℝ) := by push_cast; ring
      _ < (A : ℝ) ^ ((1 : ℝ) / k) := hlt_pow
  have hstrict : (2 * (c : ℝ) * k) * (A : ℝ) ^ (2 - (1 : ℝ) / k) < (A : ℝ) ^ 2 / d := by
    calc (2 * (c : ℝ) * k) * (A : ℝ) ^ (2 - (1 : ℝ) / k)
      _ < ((A : ℝ) ^ ((1 : ℝ) / k) / d) * (A : ℝ) ^ (2 - (1 : ℝ) / k) :=
          mul_lt_mul_of_pos_right hcoeff_lt hpow_pos
      _ = (A : ℝ) ^ 2 / d := by rw [div_mul_eq_mul_div, hApow_sq]
  linarith

/-- **Claim `cla:same-paths`**: given a well-crossing pair `(P, R)` rooted at `x` with
`|R| = singleOutBound n`, a path `q ∈ R`, an arc `e` on `q`, and a subfamily `S ⊆ P` of at least
`singleOutThird n` paths whose crossings with `q[e →)` are all safe, trimming each path of `S`
just before its earliest crossing with `q[e →)` yields a balanced well-crossing pair
`(Sbar', R')` of size `singleOutAux n` with `R' ⊆ R`, `q ∉ R'`, and each `pBar ∈ Sbar'` linked to
its parent `p ∈ S` and cut arc `ep`. -/
theorem exists_wellCrossing_trimmed_safe {V : Type u} {Q : V → V → Type v} {x : V} {n : ℕ}
    {P : Finset (Σ t : V, ArrowWalk Q x t)} {R : Finset (Σ s : V, ArrowWalk Q s x)}
    (h : IsWellCrossingPair Q x P R) (hR : R.card = singleOutBound n)
    {q : Σ s : V, ArrowWalk Q s x} (hq : q ∈ R) {e : Σ u w, Q u w} (he : e ∈ q.2.arrows)
    {S : Finset (Σ t : V, ArrowWalk Q x t)} (hSP : S ⊆ P) (hS_card : singleOutThird n ≤ S.card)
    (hS_safe : ∀ p ∈ S, (∃ a ∈ p.2.arrows, a ∈ (q.2.suffixFrom he).arrows) ∧
      ∀ b ∈ p.2.arrows, b ∈ (q.2.suffixFrom he).arrows → IsSafeCrossing R p.2 q b) :
    ∃ (Sbar' : Finset (Σ t : V, ArrowWalk Q x t)) (R' : Finset (Σ s : V, ArrowWalk Q s x)),
      R' ⊆ R ∧ q ∉ R' ∧ IsWellCrossingPair Q x Sbar' R' ∧
      Sbar'.card = singleOutAux n ∧ R'.card = singleOutAux n ∧
      ∀ pBar ∈ Sbar', ∃ p ∈ S, ∃ (ep : Σ u w, Q u w) (hep : ep ∈ p.2.arrows),
        ep ∈ (q.2.suffixFrom he).arrows ∧
        (∀ a ∈ p.2.arrows, a ∈ (q.2.suffixFrom he).arrows → a ≠ ep → p.2.ArcLt ep a) ∧
        pBar = ⟨ep.1, p.2.prefixBefore hep⟩ := by
  classical
  obtain ⟨hP_path, hR_path, hP_disj, hR_disj, _⟩ := (isWellCrossingPair_iff _ _ _ _).1 h
  set M := singleOutThird n; set k := singleOutAux n
  obtain ⟨S₀, hS₀S, hS₀_card⟩ := exists_subset_card_eq hS_card
  have hmin : ∀ p ∈ S, ∃ ep ∈ p.2.arrows, ep ∈ (q.2.suffixFrom he).arrows ∧
      ∀ a ∈ p.2.arrows, a ∈ (q.2.suffixFrom he).arrows → a ≠ ep → p.2.ArcLt ep a := fun p hp ↦ by
    obtain ⟨a₀, ha₀p, ha₀q⟩ := (hS_safe p hp).1
    obtain ⟨ep, ⟨hepI, hep_min⟩, -⟩ := (hP_path p (hSP hp)).isTrail.existsUnique_min_arcLt
      ⟨a₀, mem_filter.2 ⟨List.mem_toFinset.2 ha₀p, ha₀q⟩⟩
      fun a ha ↦ List.mem_toFinset.1 (mem_filter.1 ha).1
    rw [mem_filter, List.mem_toFinset] at hepI
    exact ⟨ep, hepI.1, hepI.2, fun a hap haq hne ↦
      hep_min a (mem_filter.2 ⟨List.mem_toFinset.2 hap, haq⟩) hne⟩
  let trimMap (p : Σ t : V, ArrowWalk Q x t) : Σ t : V, ArrowWalk Q x t :=
    if hp : p ∈ S then ⟨(hmin p hp).choose.1, p.2.prefixBefore (hmin p hp).choose_spec.1⟩ else p
  have htrim_spec : ∀ p (hp : p ∈ S),
      trimMap p = ⟨(hmin p hp).choose.1, p.2.prefixBefore (hmin p hp).choose_spec.1⟩ :=
    fun p hp ↦ by simp only [trimMap, hp, ↓reduceDIte]
  have hinj : Set.InjOn trimMap S₀ := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have h₁S := hS₀S hp₁; have h₂S := hS₀S hp₂
    have hne_x : x ≠ (hmin p₁ h₁S).choose.1 := ((hR_path q hq).fst_ne_of_mem_arrows
      (ArrowWalk.arrows_suffixFrom_subset q.2 he (hmin p₁ h₁S).choose_spec.2.1)).symm
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (ArrowWalk.arrows_ne_nil _ hne_x)
    have har : (trimMap p₁).2.arrows = (trimMap p₂).2.arrows := by rw [heq]
    have ha₂ : a ∈ (p₂.2.prefixBefore (hmin p₂ h₂S).choose_spec.1).arrows := by
      have ha₁ : a ∈ (trimMap p₁).2.arrows := by rwa [htrim_spec p₁ h₁S]
      have ha₁' := har ▸ ha₁; rwa [htrim_spec p₂ h₂S] at ha₁'
    by_contra hne
    exact hP_disj (hSP h₁S) (hSP h₂S) hne
      (ArrowWalk.arrows_prefixBefore_subset _ _ ha) (ArrowWalk.arrows_prefixBefore_subset _ _ ha₂)
  let Sbar := S₀.image trimMap
  have hSbar_card : Sbar.card = M := (card_image_of_injOn hinj).trans hS₀_card
  let rel (pBar : Σ t : V, ArrowWalk Q x t) (r : Σ s : V, ArrowWalk Q s x) : Prop :=
    ¬ pBar.2.arrows.Disjoint r.2.arrows
  have hdeg : ∀ pBar ∈ Sbar, M ≤ #((R.erase q).filter (rel pBar)) := fun pBar hpBar ↦ by
    obtain ⟨p, hp₀, rfl⟩ := mem_image.1 hpBar; have hpS := hS₀S hp₀
    obtain ⟨-, -, R_p, hR_p, hcard_p, hr_p⟩ := (isSafeCrossing_iff _ _ _ _).1 ((hS_safe p hpS).2
      (hmin p hpS).choose (hmin p hpS).choose_spec.1 (hmin p hpS).choose_spec.2.1)
    refine (by rw [hR, singleOutBound_def] at hcard_p; omega : M ≤ R_p.card).trans
      (card_le_card fun r hr ↦ ?_)
    obtain ⟨hr_ne, a, ha_r, ha_lt⟩ := hr_p r hr
    refine mem_filter.2 ⟨mem_erase.2 ⟨hr_ne, hR_p hr⟩, fun hdisj ↦ hdisj ?_ ha_r⟩
    rw [htrim_spec p hpS]
    exact ((hP_path p (hSP hpS)).isTrail.mem_arrows_prefixBefore_iff _).2 ha_lt
  have hrel_count : M * M ≤ #((Sbar ×ˢ R.erase q).filter fun z ↦ rel z.1 z.2) := by
    rw [Finset.card_filter, Finset.sum_product]; simp_rw [← Finset.card_filter]
    calc M * M = ∑ _pBar ∈ Sbar, M := by rw [Finset.sum_const, hSbar_card, smul_eq_mul]
      _ ≤ ∑ pBar ∈ Sbar, #((R.erase q).filter (rel pBar)) := Finset.sum_le_sum hdeg
  have hB_le : (R.erase q).card ≤ 3 * M := by
    rw [card_erase_of_mem hq, hR, singleOutBound_def]; omega
  have hM_bound : (2 * 1 * 3 * k) ^ k + 1 ≤ M := by
    dsimp only [M, k]
    rw [singleOutThird_def, show 2 * 1 * 3 * singleOutAux n = 6 * singleOutAux n by ring]
    exact le_max_right _ _
  have hk_pos : 1 ≤ k := by have := eight_le_singleOutAux n; omega
  have hcard_lt : ((k : ℝ) - 1) ^ ((1 : ℝ) / k) * Sbar.card *
      ((R.erase q).card : ℝ) ^ (1 - (1 : ℝ) / k) + ((k : ℝ) - 1) * (R.erase q).card <
      (#((Sbar ×ˢ R.erase q).filter fun z ↦ rel z.1 z.2) : ℝ) := by
    rw [hSbar_card]
    have hkst := kst_density_ineq hk_pos (by decide : 1 ≤ 3) (by decide : 1 ≤ 1) hB_le hM_bound
    have hcast : (M : ℝ) ^ 2 / (1 : ℕ) ≤
        (#((Sbar ×ˢ R.erase q).filter fun z ↦ rel z.1 z.2) : ℝ) := by
      simp only [Nat.cast_one, div_one]
      exact_mod_cast (by simpa [sq] using hrel_count : M ^ 2 ≤ _)
    exact hkst.trans_le hcast
  obtain ⟨Sbar', hSbar'_sub, R', hR'_sub, hSbar'_card, hR'_card, hcomp⟩ :=
    exists_complete_bipartite_of_rel_card_gt rel Sbar (R.erase q) hk_pos hcard_lt
  have horigin : ∀ pBar ∈ Sbar', ∃ p ∈ S, ∃ (ep : Σ u w, Q u w) (hep : ep ∈ p.2.arrows),
      ep ∈ (q.2.suffixFrom he).arrows ∧
      (∀ a ∈ p.2.arrows, a ∈ (q.2.suffixFrom he).arrows → a ≠ ep → p.2.ArcLt ep a) ∧
      pBar = ⟨ep.1, p.2.prefixBefore hep⟩ := fun pBar hpBar ↦ by
    obtain ⟨p, hp₀, rfl⟩ := mem_image.1 (hSbar'_sub hpBar); have hpS := hS₀S hp₀
    exact ⟨p, hpS, (hmin p hpS).choose, (hmin p hpS).choose_spec.1,
      (hmin p hpS).choose_spec.2.1, (hmin p hpS).choose_spec.2.2, htrim_spec p hpS⟩
  have hwc : IsWellCrossingPair Q x Sbar' R' := by
    rw [isWellCrossingPair_iff]
    refine ⟨fun pBar hpBar ↦ ?_, fun r hr ↦ hR_path r (erase_subset _ _ (hR'_sub hr)), ?_,
      hR_disj.mono fun r hr ↦ erase_subset _ _ (hR'_sub hr), hcomp⟩
    · obtain ⟨p, hpS, ep, hep, -, -, rfl⟩ := horigin pBar hpBar
      exact (hP_path p (hSP hpS)).prefixBefore hep
    · intro p₁ hp₁ p₂ hp₂ hne
      obtain ⟨p₁₀, hp₁₀, heq₁⟩ := mem_image.1 (hSbar'_sub hp₁)
      obtain ⟨p₂₀, hp₂₀, heq₂⟩ := mem_image.1 (hSbar'_sub hp₂)
      have hp₁₂ : p₁₀ ≠ p₂₀ := by rintro rfl; exact hne (heq₁.symm.trans heq₂)
      have hdisj := hP_disj (hSP (hS₀S hp₁₀)) (hSP (hS₀S hp₂₀)) hp₁₂
      have hs₁ : p₁.2.arrows ⊆ p₁₀.2.arrows := by
        rw [← heq₁, htrim_spec p₁₀ (hS₀S hp₁₀)]; exact ArrowWalk.arrows_prefixBefore_subset _ _
      have hs₂ : p₂.2.arrows ⊆ p₂₀.2.arrows := by
        rw [← heq₂, htrim_spec p₂₀ (hS₀S hp₂₀)]; exact ArrowWalk.arrows_prefixBefore_subset _ _
      exact fun a ha₁ ha₂ ↦ hdisj (hs₁ ha₁) (hs₂ ha₂)
  exact ⟨Sbar', R', hR'_sub.trans (erase_subset _ _), fun hqR' ↦ notMem_erase q R (hR'_sub hqR'),
    hwc, hSbar'_card, hR'_card, horigin⟩

end SafeTrimming

/-! ### 5. Pair-Trimmed Well-Crossing Subfamilies (`cla:paths`) -/

section PairTrimming

private lemma exists_max_crossing {V : Type u} {Q : V → V → Type v} {x : V}
    {r : Σ s : V, ArrowWalk Q s x} (hr : r.2.IsTrail)
    {u : Finset (Σ t : V, ArrowWalk Q x t)} (hu : u.Nonempty)
    (hcross : ∀ p ∈ u, ¬ p.2.arrows.Disjoint r.2.arrows) :
    ∃ a ∈ r.2.arrows, (∃ p ∈ u, a ∈ p.2.arrows) ∧
      ∀ b ∈ r.2.arrows, (∃ p ∈ u, b ∈ p.2.arrows) → b ≠ a → r.2.ArcLt b a := by
  classical
  obtain ⟨p₀, hp₀⟩ := hu
  obtain ⟨a₀, ha₀p, ha₀r⟩ := exists_mem_of_not_disjoint (hcross p₀ hp₀)
  let I := r.2.arrows.toFinset.filter (fun a ↦ ∃ p ∈ u, a ∈ p.2.arrows)
  have hIne : I.Nonempty := ⟨a₀, mem_filter.2 ⟨List.mem_toFinset.2 ha₀r, p₀, hp₀, ha₀p⟩⟩
  obtain ⟨m, ⟨hmI, hm_max⟩, -⟩ := hr.existsUnique_max_arcLt hIne
    fun a ha ↦ List.mem_toFinset.1 (mem_filter.1 ha).1
  rw [mem_filter, List.mem_toFinset] at hmI
  exact ⟨m, hmI.1, hmI.2, fun b hbr hbu hne ↦
    hm_max b (mem_filter.2 ⟨List.mem_toFinset.2 hbr, hbu⟩) hne⟩

private lemma pairTrim_doubleCount {V : Type u} {Q : V → V → Type v} {x : V} {k : ℕ}
    (hk8 : 8 ≤ k) {Sbar' : Finset (Σ t : V, ArrowWalk Q x t)}
    {R' : Finset (Σ s : V, ArrowWalk Q s x)}
    (h : IsWellCrossingPair Q x Sbar' R') (hS : Sbar'.card = k) (hR : R'.card = k)
    (trimR : Finset (Σ t : V, ArrowWalk Q x t) → (Σ s : V, ArrowWalk Q s x) →
      Σ s : V, ArrowWalk Q s x)
    (htrim_ex : ∀ u, u ⊆ Sbar' → u.Nonempty → ∀ r ∈ R',
      ∃ a ∈ r.2.arrows, (∃ p ∈ u, a ∈ p.2.arrows) ∧
        (∀ b ∈ r.2.arrows, (∃ p ∈ u, b ∈ p.2.arrows) → b ≠ a → r.2.ArcLt b a) ∧
        ∀ {c}, r.2.ArcLt a c → c ∈ (trimR u r).2.arrows) :
    ∃ u ∈ Sbar'.powersetCard 2, ∃ E ⊆ Sbar' ×ˢ R',
      (∀ z ∈ E, ¬ z.1.2.arrows.Disjoint (trimR u z.2).2.arrows) ∧ k ^ 2 ≤ 4 * E.card := by
  classical
  obtain ⟨_, hR_path, hP_disj, _, hcross⟩ := (isWellCrossingPair_iff _ _ _ _).1 h
  have hsingle : ∀ r ∈ R', ∀ p ∈ Sbar', ∃ a ∈ r.2.arrows, a ∈ p.2.arrows ∧
      ∀ b ∈ r.2.arrows, b ∈ p.2.arrows → b ≠ a → r.2.ArcLt b a := fun r hr p hp ↦ by
    obtain ⟨a, har, ⟨_, hp', hap'⟩, hmax, -⟩ :=
      htrim_ex {p} (singleton_subset_iff.2 hp) (singleton_nonempty p) r hr
    rw [mem_singleton.1 hp'] at hap'
    exact ⟨a, har, hap', fun b hbr hbp hne ↦ hmax b hbr ⟨p, mem_singleton_self p, hbp⟩ hne⟩
  have hsingle_def : ∀ r ∈ R', ∃ a, a ∈ r.2.arrows := fun r hr ↦ by
    obtain ⟨p₀, hp₀⟩ := card_pos.1 (by omega : 0 < Sbar'.card)
    obtain ⟨a, _, har⟩ := exists_mem_of_not_disjoint (hcross p₀ hp₀ r hr)
    exact ⟨a, har⟩
  have hr_bound : ∀ r ∈ R', Nat.choose k 3 ≤ #(((Sbar'.powersetCard 2) ×ˢ Sbar').filter
      fun z ↦ ¬ z.2.2.arrows.Disjoint (trimR z.1 r).2.arrows) := fun r hr ↦ by
    let singleArc (p : Σ t : V, ArrowWalk Q x t) : Σ u w, Q u w :=
      if hp : p ∈ Sbar' then (hsingle r hr p hp).choose else (hsingle_def r hr).choose
    have hsingleArc_spec : ∀ p (hp : p ∈ Sbar'), singleArc p = (hsingle r hr p hp).choose :=
      fun p hp ↦ by simp only [singleArc, hp, ↓reduceDIte]
    have hT_ex : ∀ T ∈ Sbar'.powersetCard 3,
        ∃ p₃ ∈ T, ∀ p ∈ T, p ≠ p₃ → r.2.ArcLt (singleArc p) (singleArc p₃) := by
      intro T hT; obtain ⟨hTS, hT3⟩ := mem_powersetCard.1 hT
      have hTne : T.Nonempty := card_pos.1 (by omega)
      obtain ⟨m, ⟨hmA, hm_max⟩, -⟩ :=
        (hR_path r hr).isTrail.existsUnique_max_arcLt (hTne.image singleArc) fun a ha ↦ by
          obtain ⟨p, hpT, rfl⟩ := mem_image.1 ha; rw [hsingleArc_spec p (hTS hpT)]
          exact (hsingle r hr p (hTS hpT)).choose_spec.1
      obtain ⟨p₃, hp₃T, rfl⟩ := mem_image.1 hmA
      refine ⟨p₃, hp₃T, fun p hpT hpne ↦ hm_max _ (mem_image_of_mem singleArc hpT) ?_⟩
      rw [hsingleArc_spec p (hTS hpT), hsingleArc_spec p₃ (hTS hp₃T)]
      intro heq; exact hP_disj (hTS hpT) (hTS hp₃T) hpne
        (hsingle r hr p (hTS hpT)).choose_spec.2.1
        (heq ▸ (hsingle r hr p₃ (hTS hp₃T)).choose_spec.2.1)
    obtain ⟨p_def⟩ := card_pos.1 (by omega : 0 < Sbar'.card)
    let pickP₃ (T : Finset (Σ t : V, ArrowWalk Q x t)) :=
      if hT : T ∈ Sbar'.powersetCard 3 then (hT_ex T hT).choose else p_def
    have hpick_spec : ∀ T (hT : T ∈ Sbar'.powersetCard 3), pickP₃ T = (hT_ex T hT).choose :=
      fun T hT ↦ by simp only [pickP₃, hT, ↓reduceDIte]
    let mapT (T : Finset (Σ t : V, ArrowWalk Q x t)) := (T.erase (pickP₃ T), pickP₃ T)
    have hmaps : Set.MapsTo mapT (Sbar'.powersetCard 3 : Set _)
        (((Sbar'.powersetCard 2) ×ˢ Sbar').filter
          fun z ↦ ¬ z.2.2.arrows.Disjoint (trimR z.1 r).2.arrows : Set _) := by
      intro T hT; have hT' : T ∈ Sbar'.powersetCard 3 := hT
      obtain ⟨hTS, hT3⟩ := mem_powersetCard.1 hT'
      have hp₃T : pickP₃ T ∈ T := by rw [hpick_spec T hT']; exact (hT_ex T hT').choose_spec.1
      let u := T.erase (pickP₃ T)
      have huS : u ⊆ Sbar' := (erase_subset _ _).trans hTS
      have hu_card : u.card = 2 := by rw [card_erase_of_mem hp₃T, hT3]
      have hune : u.Nonempty := card_pos.1 (by omega)
      obtain ⟨a_u, ha_u_r, ⟨p, hpu, hap⟩, hmax_u, hsuf_u⟩ := htrim_ex u huS hune r hr
      have hpT : p ∈ T := erase_subset _ _ hpu
      have hpne : p ≠ pickP₃ T := ne_of_mem_erase (by simpa [u] using hpu)
      have hlt_p_p₃ : r.2.ArcLt (singleArc p) (singleArc (pickP₃ T)) := by
        have hpne' : p ≠ (hT_ex T hT').choose := by rwa [← hpick_spec T hT']
        rw [hpick_spec T hT']; exact (hT_ex T hT').choose_spec.2 p hpT hpne'
      have hle_au_p : a_u = singleArc p ∨ r.2.ArcLt a_u (singleArc p) := by
        by_cases heq : a_u = singleArc p
        · exact Or.inl heq
        · refine Or.inr ?_; rw [hsingleArc_spec p (hTS hpT)]
          exact (hsingle r hr p (hTS hpT)).choose_spec.2.2 a_u ha_u_r hap
            (by rwa [← hsingleArc_spec p (hTS hpT)])
      have hlt_au_p₃ : r.2.ArcLt a_u (singleArc (pickP₃ T)) := hle_au_p.elim
        (fun heq ↦ heq ▸ hlt_p_p₃) fun hlt ↦ (hR_path r hr).isTrail.arcLt_trans hlt hlt_p_p₃
      have hp₃_in : singleArc (pickP₃ T) ∈ (pickP₃ T).2.arrows := by
        rw [hsingleArc_spec (pickP₃ T) (hTS hp₃T)]
        exact (hsingle r hr (pickP₃ T) (hTS hp₃T)).choose_spec.2.1
      exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_powersetCard.2 ⟨huS, hu_card⟩, hTS hp₃T⟩,
        fun hdisj ↦ hdisj hp₃_in (hsuf_u hlt_au_p₃)⟩)
    have hinjT : (Sbar'.powersetCard 3 : Set _).InjOn mapT := by
      intro T₁ hT₁ T₂ hT₂ heq
      have hp₁ : pickP₃ T₁ ∈ T₁ := by
        rw [hpick_spec T₁ hT₁]; exact (hT_ex T₁ hT₁).choose_spec.1
      have hp₂ : pickP₃ T₂ ∈ T₂ := by
        rw [hpick_spec T₂ hT₂]; exact (hT_ex T₂ hT₂).choose_spec.1
      have her : T₁.erase (pickP₃ T₁) = T₂.erase (pickP₃ T₂) := (Prod.ext_iff.1 heq).1
      have hpk : pickP₃ T₁ = pickP₃ T₂ := (Prod.ext_iff.1 heq).2
      calc T₁ = insert (pickP₃ T₁) (T₁.erase (pickP₃ T₁)) := (insert_erase hp₁).symm
        _ = insert (pickP₃ T₂) (T₂.erase (pickP₃ T₂)) := by rw [her, hpk]
        _ = T₂ := insert_erase hp₂
    have hcard_le := Finset.card_le_card_of_injOn mapT hmaps hinjT
    rwa [card_powersetCard, hS] at hcard_le
  let count (u : Finset (Σ t : V, ArrowWalk Q x t)) : ℕ :=
    #((Sbar' ×ˢ R').filter fun q ↦ ¬ q.1.2.arrows.Disjoint (trimR u q.2).2.arrows)
  have hdouble : k * Nat.choose k 3 ≤ ∑ u ∈ Sbar'.powersetCard 2, count u := by
    calc k * Nat.choose k 3 = ∑ _r ∈ R', Nat.choose k 3 := by rw [Finset.sum_const, hR, smul_eq_mul]
      _ ≤ ∑ r ∈ R', #(((Sbar'.powersetCard 2) ×ˢ Sbar').filter
          fun z ↦ ¬ z.2.2.arrows.Disjoint (trimR z.1 r).2.arrows) := Finset.sum_le_sum hr_bound
      _ = ∑ u ∈ Sbar'.powersetCard 2, count u := by
          dsimp only [count]; simp_rw [Finset.card_filter, Finset.sum_product]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
  have hne_pair : (Sbar'.powersetCard 2).Nonempty := by
    rw [← Finset.card_pos, card_powersetCard, hS]; exact Nat.choose_pos (by omega)
  have hex_u : ∃ u ∈ Sbar'.powersetCard 2, k * Nat.choose k 3 ≤ Nat.choose k 2 * count u := by
    by_contra hall; push Not at hall
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne_pair hall
    rw [← Finset.mul_sum, Finset.sum_const, card_powersetCard, hS, smul_eq_mul] at hsum_lt
    have := Nat.mul_le_mul_left (Nat.choose k 2) hdouble; omega
  obtain ⟨u, hu_mem, hu_bound⟩ := hex_u
  have h3count : k * (k - 2) ≤ 3 * count u := by
    have hmul3 : Nat.choose k 2 * (k * (k - 2)) ≤ Nat.choose k 2 * (3 * count u) := by
      calc Nat.choose k 2 * (k * (k - 2)) = k * (Nat.choose k 2 * (k - 2)) := by ring
        _ = k * (Nat.choose k 3 * 3) := by rw [Nat.choose_succ_right_eq k 2]
        _ = 3 * (k * Nat.choose k 3) := by ring
        _ ≤ 3 * (Nat.choose k 2 * count u) := Nat.mul_le_mul_left 3 hu_bound
        _ = Nat.choose k 2 * (3 * count u) := by ring
    exact Nat.le_of_mul_le_mul_left hmul3 (Nat.choose_pos (by omega))
  refine ⟨u, hu_mem, (Sbar' ×ˢ R').filter fun q ↦ ¬ q.1.2.arrows.Disjoint (trimR u q.2).2.arrows,
    filter_subset _ _, fun z hz ↦ (mem_filter.1 hz).2, ?_⟩
  have h3le : 3 * k ≤ 4 * (k - 2) := by omega
  have hmul_k : 3 * k ^ 2 ≤ 3 * (4 * count u) := by
    calc 3 * k ^ 2 = k * (3 * k) := by ring
      _ ≤ k * (4 * (k - 2)) := Nat.mul_le_mul_left k h3le
      _ = 4 * (k * (k - 2)) := by ring
      _ ≤ 4 * (3 * count u) := Nat.mul_le_mul_left 4 h3count
      _ = 3 * (4 * count u) := by ring
  change k ^ 2 ≤ 4 * count u
  omega

/-- **Claim `cla:paths` (repaired)**: given any well-crossing pair `(Sbar', R')` rooted at `x`
with `|Sbar'| = |R'| = singleOutAux n`, there exist distinct `p₁, p₂ ∈ Sbar'` and subfamilies
`P₀ ⊆ Sbar'`, `R₀` (each `r₀ ∈ R₀` equal to `⟨a.2.1, r.2.suffixAfter ha⟩` for a path `r ∈ R'`
and its `<_r`-maximum crossing `a` with `p₁` or `p₂`) of size `2 * n` forming a well-crossing
pair `(P₀, R₀)` such that every `r₀ ∈ R₀` is arc-disjoint from `p₁` and `p₂`. -/
theorem exists_pair_trimmed_wellCrossing {V : Type u} {Q : V → V → Type v} {x : V} {n : ℕ}
    {Sbar' : Finset (Σ t : V, ArrowWalk Q x t)} {R' : Finset (Σ s : V, ArrowWalk Q s x)}
    (h : IsWellCrossingPair Q x Sbar' R')
    (hS : Sbar'.card = singleOutAux n) (hR : R'.card = singleOutAux n) :
    ∃ (p₁ p₂ : Σ t : V, ArrowWalk Q x t)
      (P₀ : Finset (Σ t : V, ArrowWalk Q x t)) (R₀ : Finset (Σ s : V, ArrowWalk Q s x)),
      p₁ ∈ Sbar' ∧ p₂ ∈ Sbar' ∧ p₁ ≠ p₂ ∧ P₀ ⊆ Sbar' ∧ IsWellCrossingPair Q x P₀ R₀ ∧
      P₀.card = 2 * n ∧ R₀.card = 2 * n ∧
      (∀ r₀ ∈ R₀, r₀.2.arrows.Disjoint p₁.2.arrows ∧ r₀.2.arrows.Disjoint p₂.2.arrows ∧
        ∃ r ∈ R', ∃ (a : Σ u w, Q u w) (ha : a ∈ r.2.arrows),
          (a ∈ p₁.2.arrows ∨ a ∈ p₂.2.arrows) ∧
          (∀ b ∈ r.2.arrows, (b ∈ p₁.2.arrows ∨ b ∈ p₂.2.arrows) → b ≠ a → r.2.ArcLt b a) ∧
          r₀ = ⟨a.2.1, r.2.suffixAfter ha⟩ ∧ r₀.2.arrows ⊆ r.2.arrows) := by
  classical
  obtain ⟨hP_path, hR_path, hP_disj, hR_disj, hcross⟩ := (isWellCrossingPair_iff _ _ _ _).1 h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ :=
      Finset.one_lt_card.1 (by have := eight_le_singleOutAux 0; omega : 1 < Sbar'.card)
    refine ⟨p₁, p₂, ∅, ∅, hp₁, hp₂, hp₁₂, empty_subset _, ?_, by simp, by simp,
      fun _ hr ↦ by simp at hr⟩
    rw [isWellCrossingPair_iff]; exact ⟨by simp, by simp, by simp, by simp, by simp⟩
  set k := singleOutAux n
  have hpair_ex : ∀ u, u ⊆ Sbar' → u.Nonempty → ∀ r, r ∈ R' →
      ∃ a ∈ r.2.arrows, (∃ p ∈ u, a ∈ p.2.arrows) ∧
        ∀ b ∈ r.2.arrows, (∃ p ∈ u, b ∈ p.2.arrows) → b ≠ a → r.2.ArcLt b a :=
    fun u huS hune r hr ↦ exists_max_crossing (hR_path r hr).isTrail hune
      fun p hp ↦ hcross p (huS hp) r hr
  let trimR (u : Finset (Σ t : V, ArrowWalk Q x t)) (r : Σ s : V, ArrowWalk Q s x) :
      Σ s : V, ArrowWalk Q s x :=
    if hc : u ⊆ Sbar' ∧ u.Nonempty ∧ r ∈ R' then
      let hex := hpair_ex u hc.1 hc.2.1 r hc.2.2
      ⟨hex.choose.2.1, r.2.suffixAfter hex.choose_spec.1⟩
    else r
  have htrimR_spec : ∀ {u r} (huS : u ⊆ Sbar') (hune : u.Nonempty) (hr : r ∈ R'),
      trimR u r = ⟨(hpair_ex u huS hune r hr).choose.2.1,
        r.2.suffixAfter (hpair_ex u huS hune r hr).choose_spec.1⟩ := fun huS hune hr ↦ by
    simp only [trimR, huS, hune, hr, and_self, ↓reduceDIte]
  have htrimR_sub : ∀ {u r}, u ⊆ Sbar' → u.Nonempty → r ∈ R' → (trimR u r).2.arrows ⊆ r.2.arrows :=
    fun huS hune hr ↦ by rw [htrimR_spec huS hune hr]; exact ArrowWalk.arrows_suffixAfter_subset _ _
  have htrim_ex : ∀ u, u ⊆ Sbar' → u.Nonempty → ∀ r ∈ R',
      ∃ a ∈ r.2.arrows, (∃ p ∈ u, a ∈ p.2.arrows) ∧
        (∀ b ∈ r.2.arrows, (∃ p ∈ u, b ∈ p.2.arrows) → b ≠ a → r.2.ArcLt b a) ∧
        ∀ {c}, r.2.ArcLt a c → c ∈ (trimR u r).2.arrows := fun u huS hune r hr ↦ by
    set hex := hpair_ex u huS hune r hr
    refine ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2, fun hlt ↦ ?_⟩
    rw [htrimR_spec huS hune hr]
    exact ((hR_path r hr).isTrail.mem_arrows_suffixAfter_iff hex.choose_spec.1).2 hlt
  obtain ⟨u, hu_mem, E, hES, hEcross, hk_sq_le⟩ :=
    pairTrim_doubleCount (eight_le_singleOutAux n) h hS hR trimR htrim_ex
  obtain ⟨huS, hu2⟩ := mem_powersetCard.1 hu_mem
  have hune : u.Nonempty := card_pos.1 (by omega)
  obtain ⟨p₁, p₂, hp₁₂, rfl⟩ := Finset.card_eq_two.1 hu2
  let trimmedR' := R'.image (trimR {p₁, p₂})
  have hinjR : Set.InjOn (trimR {p₁, p₂}) R' := by
    intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨p, hp, hap⟩ := (hpair_ex {p₁, p₂} huS hune r₁ hr₁).choose_spec.2.1
    have hne₁ : (trimR {p₁, p₂} r₁).2.arrows ≠ [] := by
      rw [htrimR_spec huS hune hr₁]
      exact ArrowWalk.arrows_ne_nil _ ((hP_path p (huS hp)).snd_ne_source_of_mem_arrows hap)
    obtain ⟨a, ha₁⟩ := List.exists_mem_of_ne_nil _ hne₁
    have har : (trimR {p₁, p₂} r₁).2.arrows = (trimR {p₁, p₂} r₂).2.arrows := by rw [heq]
    by_contra hne
    exact hR_disj hr₁ hr₂ hne (htrimR_sub huS hune hr₁ ha₁) (htrimR_sub huS hune hr₂ (har ▸ ha₁))
  have htrimmed_card : trimmedR'.card = k := (card_image_of_injOn hinjR).trans hR
  let rel (p : Σ t : V, ArrowWalk Q x t) (r₀ : Σ s : V, ArrowWalk Q s x) : Prop :=
    ¬ p.2.arrows.Disjoint r₀.2.arrows
  have hcount_eq : E.card ≤ #((Sbar' ×ˢ trimmedR').filter fun z ↦ rel z.1 z.2) := by
    refine Finset.card_le_card_of_injOn (fun z ↦ (z.1, trimR {p₁, p₂} z.2))
      (fun z hz ↦ by
        have hzp := mem_product.1 (hES hz)
        exact mem_coe.2 (mem_filter.2 ⟨mem_product.2
          ⟨hzp.1, mem_image_of_mem _ hzp.2⟩, hEcross z hz⟩))
      (fun z₁ hz₁ z₂ hz₂ heq ↦ Prod.ext (Prod.ext_iff.1 heq).1
        (hinjR (mem_product.1 (hES hz₁)).2
          (mem_product.1 (hES hz₂)).2 (Prod.ext_iff.1 heq).2))
  have hm_pos : 1 ≤ 2 * n := by omega
  have hk_bound : (2 * 4 * 1 * (2 * n)) ^ (2 * n) + 1 ≤ k := by
    dsimp only [k]; rw [singleOutAux_def, show 2 * 4 * 1 * (2 * n) = 16 * n by ring]
    exact le_max_right _ _
  have hcard_lt : ((2 * n : ℕ) - 1 : ℝ) ^ ((1 : ℝ) / ((2 * n : ℕ) : ℝ)) * Sbar'.card *
      (trimmedR'.card : ℝ) ^ (1 - (1 : ℝ) / ((2 * n : ℕ) : ℝ)) +
      (((2 * n : ℕ) : ℝ) - 1) * trimmedR'.card <
      (#((Sbar' ×ˢ trimmedR').filter fun z ↦ rel z.1 z.2) : ℝ) := by
    rw [hS, htrimmed_card]
    have hkst := kst_density_ineq hm_pos (by decide : 1 ≤ 1) (by decide : 1 ≤ 4)
      (by omega : k ≤ 1 * k) hk_bound
    have hcast : (k : ℝ) ^ 2 / ((4 : ℕ) : ℝ) ≤
        (#((Sbar' ×ˢ trimmedR').filter fun z ↦ rel z.1 z.2) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have hsq : k ^ 2 ≤ 4 * E.card := hk_sq_le
      exact_mod_cast (by omega : k ^ 2 ≤ (#((Sbar' ×ˢ trimmedR').filter fun z ↦ rel z.1 z.2)) * 4)
    exact hkst.trans_le hcast
  obtain ⟨P₀, hP₀_sub, R₀, hR₀_sub, hP₀_card, hR₀_card, hcomp⟩ :=
    exists_complete_bipartite_of_rel_card_gt rel Sbar' trimmedR' hm_pos hcard_lt
  have htrimR_disj : ∀ r ∈ R', ∀ p ∈ ({p₁, p₂} : Finset _),
      (trimR {p₁, p₂} r).2.arrows.Disjoint p.2.arrows := by
    intro r hr p hp a ha_suf ha_p; rw [htrimR_spec huS hune hr] at ha_suf
    set hex := hpair_ex {p₁, p₂} huS hune r hr
    have ha_lt := ((hR_path r hr).isTrail.mem_arrows_suffixAfter_iff hex.choose_spec.1).1 ha_suf
    have ha_ne := ((hR_path r hr).isTrail.arcLt_ne ha_lt).symm
    exact (hR_path r hr).isTrail.arcLt_asymm ha_lt
      (hex.choose_spec.2.2 a (ArrowWalk.arrows_suffixAfter_subset _ _ ha_suf) ⟨p, hp, ha_p⟩ ha_ne)
  have hwc : IsWellCrossingPair Q x P₀ R₀ := by
    rw [isWellCrossingPair_iff]
    refine ⟨fun p hp ↦ hP_path p (hP₀_sub hp), fun r₀ hr₀ ↦ ?_, hP_disj.mono hP₀_sub, ?_, hcomp⟩
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 (hR₀_sub hr₀)
      rw [htrimR_spec huS hune hr]; exact (hR_path r hr).suffixAfter _
    · intro r₀₁ hr₀₁ r₀₂ hr₀₂ hne
      obtain ⟨r₁, hr₁, heq₁⟩ := mem_image.1 (hR₀_sub hr₀₁)
      obtain ⟨r₂, hr₂, heq₂⟩ := mem_image.1 (hR₀_sub hr₀₂)
      have hr₁₂ : r₁ ≠ r₂ := by rintro rfl; exact hne (heq₁.symm.trans heq₂)
      have hs₁ : r₀₁.2.arrows ⊆ r₁.2.arrows := by rw [← heq₁]; exact htrimR_sub huS hune hr₁
      have hs₂ : r₀₂.2.arrows ⊆ r₂.2.arrows := by rw [← heq₂]; exact htrimR_sub huS hune hr₂
      exact fun a ha₁ ha₂ ↦ hR_disj hr₁ hr₂ hr₁₂ (hs₁ ha₁) (hs₂ ha₂)
  refine ⟨p₁, p₂, P₀, R₀, huS (mem_insert_self _ _),
    huS (mem_insert_of_mem (mem_singleton_self _)), hp₁₂, hP₀_sub, hwc, hP₀_card, hR₀_card,
    fun r₀ hr₀ ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := mem_image.1 (hR₀_sub hr₀)
  set hex := hpair_ex {p₁, p₂} huS hune r hr
  have hmp : ∀ {a}, (∃ p ∈ ({p₁, p₂} : Finset _), a ∈ p.2.arrows) ↔
      a ∈ p₁.2.arrows ∨ a ∈ p₂.2.arrows := by simp
  exact ⟨htrimR_disj r hr p₁ (mem_insert_self _ _),
    htrimR_disj r hr p₂ (mem_insert_of_mem (mem_singleton_self _)),
    r, hr, hex.choose, hex.choose_spec.1, hmp.1 hex.choose_spec.2.1,
    fun b hb hb_mem ↦ hex.choose_spec.2.2 b hb (hmp.2 hb_mem),
    htrimR_spec huS hune hr, htrimR_sub huS hune hr⟩

end PairTrimming

end Papers.arxiv_2211_15477
