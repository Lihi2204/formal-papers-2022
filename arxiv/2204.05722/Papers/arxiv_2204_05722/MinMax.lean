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

public import Papers.arxiv_2204_05722.MinMaxBase

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inductive Lap Structure, Critical-Orbit Points, and Transversal Extrema

Re-exports `Papers.arxiv_2204_05722.MinMaxBase` (non-degeneracy, Theorem 1, transition rules,
and recursive equivalence) and formalizes the inductive lap and turning-point structure of
iterates $f^n$ for Amigó and Giménez, *"A simplified algorithm for the topological entropy of
multimodal maps"*, `arXiv:2204.05722v1`:

- Pre-critical points `critPts` and pairwise disjoint decomposition into `transversalPts`.
- Finiteness of `critPts` (`IsMultimodal.finite_critPts`) and `transversalPts`
  (`IsMultimodal.finite_transversalPts`).
- Inductive strict lap subdivision of $f^n$ (`IsMultimodal.exists_strict_lapSubdivision_iterate`)
  with alternating strict monotonicity across every closed lap.
- Lap-number formula `IsMultimodal.lapNumber_iterate_eq_one_add_ncard_critPts`.
- Exact correspondence between local extrema of $f^n$ at `transversalPts f a b c k μ` and the
  min-max symbol base `(minMaxSeq f a b c k (n - μ)).base`
  (`IsMultimodal.transversalPts_isLocalExtr`).

## Source correspondence

- `SIMPLIFIEDALGOarXiv2022.tex:249-300`, `354-408`: re-exported from `MinMaxBase`.
- `SIMPLIFIEDALGOarXiv2022.tex:435-458`: `critPts`, `critPts_eq_biUnion_transversalPts`,
  `IsMultimodal.exists_strict_lapSubdivision_iterate`,
  `IsMultimodal.lapNumber_iterate_eq_one_add_ncard_critPts`,
  `IsMultimodal.transversalPts_isLocalExtr`.

## Formalization Notes

None for these results.
-/

public section

namespace Papers.arxiv_2204_05722

open Set Filter Topology

/-! ### Critical-Orbit Points and Transversal Crossing Decomposition -/

section CriticalOrbit

/-- Set of interior points $x \in (a, b)$ whose $\mu$-th iterate hits a critical point for some
$\mu < n$. -/
def critPts (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (n : ℕ) : Set ℝ :=
  {x ∈ Ioo a b | ∃ μ < n, ∃ k : Fin l, f^[μ] x = c k}

/-- Definitional expansion of `critPts`. -/
theorem critPts_def (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (n : ℕ) :
    critPts f a b c n = {x ∈ Ioo a b | ∃ μ < n, ∃ k : Fin l, f^[μ] x = c k} := by
  unfold critPts; rfl

@[simp]
theorem mem_critPts_iff {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {n : ℕ} {x : ℝ} :
    x ∈ critPts f a b c n ↔ x ∈ Ioo a b ∧ ∃ μ < n, ∃ k : Fin l, f^[μ] x = c k := by
  unfold critPts; rfl

@[simp]
theorem critPts_zero (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) :
    critPts f a b c 0 = ∅ := by
  ext x; simp

theorem critPts_succ (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (n : ℕ) :
    critPts f a b c (n + 1) =
      critPts f a b c n ∪ {x ∈ Ioo a b | ∃ k : Fin l, f^[n] x = c k} := by
  ext x
  simp only [mem_critPts_iff, mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, μ, hμ, k, hfx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hμ with hlt | rfl
    · exact Or.inl ⟨hx, μ, hlt, k, hfx⟩
    · exact Or.inr ⟨hx, k, hfx⟩
  · rintro (⟨hx, μ, hμ, k, hfx⟩ | ⟨hx, k, hfx⟩)
    · exact ⟨hx, μ, Nat.lt_succ_of_lt hμ, k, hfx⟩
    · exact ⟨hx, n, Nat.lt_succ_self n, k, hfx⟩

theorem critPts_subset_Ioo (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (n : ℕ) :
    critPts f a b c n ⊆ Ioo a b := fun _ hx ↦ (mem_critPts_iff.mp hx).1

theorem critPts_mono (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) {m n : ℕ} (h : m ≤ n) :
    critPts f a b c m ⊆ critPts f a b c n := by
  intro x hx
  obtain ⟨hx_ioo, μ, hμ, k, hfx⟩ := mem_critPts_iff.mp hx
  exact mem_critPts_iff.mpr ⟨hx_ioo, μ, hμ.trans_le h, k, hfx⟩

/-- Transversal crossing sets are pairwise disjoint across distinct `(μ, k)`. -/
theorem transversalPts_disjoint {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) {k₁ k₂ : Fin l} {μ₁ μ₂ : ℕ}
    (hne : (μ₁, k₁) ≠ (μ₂, k₂)) :
    Disjoint (transversalPts f a b c k₁ μ₁) (transversalPts f a b c k₂ μ₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_transversalPts_iff] at hx1 hx2
  rcases lt_trichotomy μ₁ μ₂ with hlt | rfl | hgt
  · exact hx2.2.2 μ₁ hlt k₁ hx1.2.1
  · exact hne (Prod.ext rfl (hf.hc_strict.injective (hx1.2.1.symm.trans hx2.2.1)))
  · exact hx1.2.2 μ₂ hgt k₂ hx2.2.1

/-- `transversalPts` indexed by `ℕ × Fin l` are pairwise disjoint. -/
theorem transversalPts_pairwiseDisjoint {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) :
    (univ : Set (ℕ × Fin l)).PairwiseDisjoint
      fun p : ℕ × Fin l ↦ transversalPts f a b c p.2 p.1 :=
  fun _ _ _ _ hne ↦ transversalPts_disjoint hf hne

/-- Partition of `critPts f a b c n` into pairwise disjoint transversal crossing sets
`transversalPts f a b c k μ` for `μ < n` and `k : Fin l`. -/
theorem critPts_eq_biUnion_transversalPts (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ)
    (n : ℕ) :
    critPts f a b c n = ⋃ μ < n, ⋃ k : Fin l, transversalPts f a b c k μ := by
  classical
  ext x
  simp only [mem_critPts_iff, mem_iUnion, mem_transversalPts_iff, exists_prop]
  constructor
  · rintro ⟨hx, μ, hμ, k, hfx⟩
    have hex : ∃ m : ℕ, ∃ k' : Fin l, f^[m] x = c k' := ⟨μ, k, hfx⟩
    let μ₀ := Nat.find hex
    obtain ⟨k₀, hfx₀⟩ := Nat.find_spec hex
    refine ⟨μ₀, lt_of_le_of_lt (Nat.find_min' hex ⟨k, hfx⟩) hμ, k₀, hx, hfx₀,
      fun m hm k' ↦ ?_⟩
    exact not_exists.mp (Nat.find_min hex hm) k'
  · rintro ⟨μ, hμ, k, hx, hfx, _⟩
    exact ⟨hx, μ, hμ, k, hfx⟩

end CriticalOrbit

/-! ### Inductive Strict-Lap Subdivision and Lap Number of Iterates -/

section IteratedLaps

variable {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}

private lemma strictMonoOn_or_strictAntiOn_of_disjoint_critPts
    (hf : IsMultimodal f a b l c posShape) {n : ℕ} {u v : ℝ}
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b)
    (hdisj : Disjoint (Ioo u v) (critPts f a b c n)) :
    StrictMonoOn (f^[n]) (Icc u v) ∨ StrictAntiOn (f^[n]) (Icc u v) := by
  have hsub : Icc u v ⊆ Icc a b := fun _ hx ↦ ⟨hau.trans hx.1, hx.2.trans hvb⟩
  induction n with
  | zero => exact Or.inl fun _ _ _ _ hxy ↦ hxy
  | succ n ih =>
    have hdisj_n : Disjoint (Ioo u v) (critPts f a b c n) :=
      hdisj.mono_right (critPts_mono f a b c (Nat.le_succ n))
    have hdir := ih hdisj_n
    have hcont : ContinuousOn (f^[n]) (Icc u v) := (hf.continuousOn_iterate n).mono hsub
    have hu_mem : u ∈ Icc a b := hsub ⟨le_rfl, huv.le⟩
    have hv_mem : v ∈ Icc a b := hsub ⟨huv.le, le_rfl⟩
    have hne : f^[n] u ≠ f^[n] v :=
      hdir.elim (fun hm ↦ (hm ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv).ne)
        (fun ha ↦ (ha ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv).ne')
    let y₁ := min (f^[n] u) (f^[n] v)
    let y₂ := max (f^[n] u) (f^[n] v)
    have hy₁_ge : a ≤ y₁ := le_min (hf.mapsTo_iterate n hu_mem).1 (hf.mapsTo_iterate n hv_mem).1
    have hy₁₂ : y₁ < y₂ := min_lt_max.mpr hne
    have hy₂_le : y₂ ≤ b := max_le (hf.mapsTo_iterate n hu_mem).2 (hf.mapsTo_iterate n hv_mem).2
    have hno_c : ∀ k : Fin l, ¬ (y₁ < c k ∧ c k < y₂) := by
      rintro k ⟨hk1, hk2⟩
      have himg : Icc y₁ y₂ ⊆ (f^[n]) '' Icc u v := by
        rcases le_total (f^[n] u) (f^[n] v) with hle | hle
        · rw [show y₁ = f^[n] u from min_eq_left hle, show y₂ = f^[n] v from max_eq_right hle]
          exact intermediate_value_Icc huv.le hcont
        · rw [show y₁ = f^[n] v from min_eq_right hle, show y₂ = f^[n] u from max_eq_left hle]
          exact intermediate_value_Icc' huv.le hcont
      obtain ⟨x, hxuv, hfx⟩ := himg ⟨hk1.le, hk2.le⟩
      have hx_ne_u : x ≠ u := by
        intro hxu
        rw [hxu] at hfx
        rcases le_total (f^[n] u) (f^[n] v) with hle | hle
        · exact (hfx ▸ hk1).ne (min_eq_left hle)
        · exact (hfx ▸ hk2).ne (max_eq_left hle).symm
      have hx_ne_v : x ≠ v := by
        intro hxv
        rw [hxv] at hfx
        rcases le_total (f^[n] u) (f^[n] v) with hle | hle
        · exact (hfx ▸ hk2).ne (max_eq_right hle).symm
        · exact (hfx ▸ hk1).ne (min_eq_right hle)
      have hx_ioo : x ∈ Ioo u v :=
        ⟨lt_of_le_of_ne hxuv.1 hx_ne_u.symm, lt_of_le_of_ne hxuv.2 hx_ne_v⟩
      have hx_ab : x ∈ Ioo a b := ⟨hau.trans_lt hx_ioo.1, hx_ioo.2.trans_le hvb⟩
      exact Set.disjoint_left.mp hdisj hx_ioo
        (mem_critPts_iff.mpr ⟨hx_ab, n, Nat.lt_succ_self n, k, hfx⟩)
    obtain ⟨j, hj_mem, -⟩ :=
      hf.bp_isIntervalSubdivision.existsUnique_mem_Ico ⟨hy₁_ge, hy₁₂.trans_le hy₂_le⟩
    have hy₂_le_bp : y₂ ≤ bp a b c j.succ := by
      by_contra! hgt
      have hj_lt_l : j.1 < l := by
        by_contra! hge
        have hj_eq : j = Fin.last l := Fin.ext (by simp only [Fin.val_last]; omega)
        have hbp : bp a b c j.succ = b := by
          rw [hj_eq, Fin.succ_last, bp_last]
        linarith
      have hbp_eq : bp a b c j.succ = c ⟨j.1, hj_lt_l⟩ := bp_succ_eq_c a b c hj_lt_l
      exact hno_c ⟨j.1, hj_lt_l⟩ ⟨hj_mem.2.trans_eq hbp_eq, hbp_eq ▸ hgt⟩
    have himg_lap : MapsTo (f^[n]) (Icc u v) (Icc (bp a b c j.castSucc) (bp a b c j.succ)) := by
      intro x hx
      have hbd : f^[n] x ∈ Icc y₁ y₂ := by
        rcases hdir with hm | ha
        · have hu_le := hm.monotoneOn ⟨le_rfl, huv.le⟩ hx hx.1
          have hx_le := hm.monotoneOn hx ⟨huv.le, le_rfl⟩ hx.2
          exact ⟨(min_le_left _ _).trans hu_le, hx_le.trans (le_max_right _ _)⟩
        · have hx_le := ha.antitoneOn ⟨le_rfl, huv.le⟩ hx hx.1
          have hu_le := ha.antitoneOn hx ⟨huv.le, le_rfl⟩ hx.2
          exact ⟨(min_le_right _ _).trans hu_le, hx_le.trans (le_max_left _ _)⟩
      exact ⟨hj_mem.1.trans hbd.1, hbd.2.trans hy₂_le_bp⟩
    rcases hf.strictMonoOn_or_strictAntiOn_lap j with ⟨_, hfj⟩ | ⟨_, hfj⟩
    · rcases hdir with hm | ha
      · left; simpa only [Function.iterate_succ'] using hfj.comp hm himg_lap
      · right; simpa only [Function.iterate_succ'] using hfj.comp_strictAntiOn ha himg_lap
    · rcases hdir with hm | ha
      · right; simpa only [Function.iterate_succ'] using hfj.comp_strictMonoOn hm himg_lap
      · left; simpa only [Function.iterate_succ'] using hfj.comp ha himg_lap

private lemma exists_strictIntervalSubdivision_of_finite_Ioo {a b : ℝ} (hab : a < b)
    {S : Set ℝ} (hS_fin : S.Finite) (hS_sub : S ⊆ Ioo a b) :
    ∃ (L : ℕ) (p : Fin (L + 1) → ℝ), 1 ≤ L ∧ Order.IsStrictIntervalSubdivision p a b ∧
      {p r | (r : Fin (L + 1)) (_ : 0 < r.1 ∧ r.1 < L)} = S ∧
      ∀ r : Fin L, Disjoint (Ioo (p r.castSucc) (p r.succ)) S := by
  classical
  let F : Finset ℝ := insert a (insert b hS_fin.toFinset)
  have haF : a ∈ (F : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  have hbF : b ∈ (F : Set ℝ) :=
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hF_card : 2 ≤ F.card := by
    have hsub : ({a, b} : Finset ℝ) ⊆ F := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact haF
      · exact hbF
    calc 2 = ({a, b} : Finset ℝ).card := (Finset.card_pair hab.ne).symm
      _ ≤ F.card := Finset.card_le_card hsub
  let L := F.card - 1
  have hL : 1 ≤ L := by omega
  have hcard : F.card = L + 1 := by omega
  let e : Fin (L + 1) ↪o ℝ := F.orderEmbOfFin hcard
  have hrange : Set.range e = (F : Set ℝ) := F.range_orderEmbOfFin hcard
  have hp_mem : ∀ r : Fin (L + 1), e r ∈ F := fun r ↦ F.orderEmbOfFin_mem hcard r
  have hp_Icc : ∀ x ∈ F, x ∈ Icc a b := by
    intro x hx
    simp only [F, Finset.mem_insert, Set.Finite.mem_toFinset] at hx
    rcases hx with rfl | rfl | hxS
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact Ioo_subset_Icc_self (hS_sub hxS)
  have hp0 : e 0 = a := by
    have ha_range : a ∈ Set.range e := hrange.symm ▸ haF
    obtain ⟨r, hr⟩ := ha_range
    exact le_antisymm ((e.monotone (Fin.zero_le r)).trans_eq hr) (hp_Icc _ (hp_mem 0)).1
  have hpL : e (Fin.last L) = b := by
    have hb_range : b ∈ Set.range e := hrange.symm ▸ hbF
    obtain ⟨r, hr⟩ := hb_range
    exact le_antisymm (hp_Icc _ (hp_mem _)).2 (hr ▸ e.monotone (Fin.le_last r))
  have hsubdiv : Order.IsStrictIntervalSubdivision e a b :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨e.strictMono, hp0, hpL⟩
  refine ⟨L, e, hL, hsubdiv, ?_, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, ⟨hr0, hrL⟩, rfl⟩
      have hlt0 : a < e r := hp0 ▸ e.strictMono (Fin.lt_def.mpr hr0)
      have hltL : e r < b := hpL ▸ e.strictMono (Fin.lt_def.mpr hrL)
      have hmem := hp_mem r
      simp only [F, Finset.mem_insert, Set.Finite.mem_toFinset] at hmem
      rcases hmem with h1 | h2 | hS
      · exact absurd h1 hlt0.ne'
      · exact absurd h2 hltL.ne
      · exact hS
    · intro hxS
      have hxF : x ∈ (F : Set ℝ) := by simp [F, hxS]
      have hx_range : x ∈ Set.range e := hrange.symm ▸ hxF
      obtain ⟨r, hr⟩ := hx_range
      have hxIoo := hS_sub hxS
      have hlt0 : e 0 < e r := by rw [hp0, hr]; exact hxIoo.1
      have hltL : e r < e (Fin.last L) := by rw [hpL, hr]; exact hxIoo.2
      have hr0 : 0 < r.1 := e.strictMono.lt_iff_lt.mp hlt0
      have hrL : r.1 < L := e.strictMono.lt_iff_lt.mp hltL
      exact ⟨r, ⟨hr0, hrL⟩, hr⟩
  · intro r
    rw [Set.disjoint_left]
    intro x hx_ioo hxS
    have hxF : x ∈ (F : Set ℝ) := by simp [F, hxS]
    have hx_range : x ∈ Set.range e := hrange.symm ▸ hxF
    obtain ⟨s, rfl⟩ := hx_range
    have h1 : r.1 < s.1 := e.strictMono.lt_iff_lt.mp hx_ioo.1
    have h2 : s.1 < r.1 + 1 := e.strictMono.lt_iff_lt.mp hx_ioo.2
    omega

/-- For every `n`, the critical-orbit point set `critPts f a b c n` is finite. -/
theorem IsMultimodal.finite_critPts (hf : IsMultimodal f a b l c posShape) (n : ℕ) :
    (critPts f a b c n).Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [critPts_succ]
    refine ih.union ?_
    obtain ⟨L, p, hL, hp_sub, _, hp_disj⟩ := exists_strictIntervalSubdivision_of_finite_Ioo
      hf.hab ih (critPts_subset_Ioo f a b c n)
    have hstrict : ∀ r : Fin L, StrictMonoOn (f^[n]) (Icc (p r.castSucc) (p r.succ)) ∨
        StrictAntiOn (f^[n]) (Icc (p r.castSucc) (p r.succ)) := fun r ↦
      strictMonoOn_or_strictAntiOn_of_disjoint_critPts hf
        (hp_sub.isIntervalSubdivision.mem_Icc r.castSucc).1
        (hp_sub.apply_castSucc_lt_succ r)
        (hp_sub.isIntervalSubdivision.mem_Icc r.succ).2 (hp_disj r)
    have hsub : {x ∈ Ioo a b | ∃ k : Fin l, f^[n] x = c k} ⊆
        ⋃ k : Fin l, Icc a b ∩ (f^[n]) ⁻¹' {c k} := by
      rintro x ⟨hx, k, hfx⟩
      exact mem_iUnion.mpr ⟨k, Ioo_subset_Icc_self hx, hfx⟩
    refine (Set.Finite.subset ?_ hsub)
    exact Set.finite_iUnion fun k ↦
      Dynamics.finite_fiber_inter_Icc_of_strict_laps hL hp_sub.isIntervalSubdivision hstrict (c k)

/-- Every transversal crossing set `transversalPts f a b c k μ` is finite. -/
theorem IsMultimodal.finite_transversalPts (hf : IsMultimodal f a b l c posShape)
    (k : Fin l) (μ : ℕ) : (transversalPts f a b c k μ).Finite := by
  refine (hf.finite_critPts (μ + 1)).subset fun x hx ↦ ?_
  rw [mem_transversalPts_iff] at hx
  exact mem_critPts_iff.mpr ⟨hx.1, μ, Nat.lt_succ_self μ, k, hx.2.1⟩

private lemma not_isLocalMinOn_of_strictMonoOn_left (n : ℕ) {a b u x : ℝ}
    (hau : a ≤ u) (hux : u < x) (hxb : x ≤ b) (hmono : StrictMonoOn (f^[n]) (Icc u x)) :
    ¬ IsLocalMinOn (f^[n]) (Icc a b) x := by
  intro hmin
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
  obtain ⟨δ, hδ_pos, hball⟩ := hmin
  let y := max u (x - δ / 2)
  have hy_u : u ≤ y := le_max_left _ _
  have hy_lt : y < x := max_lt hux (by linarith)
  have hy_ab : y ∈ Icc a b := ⟨hau.trans hy_u, hy_lt.le.trans hxb⟩
  have hy_ball : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : x - δ / 2 ≤ y := le_max_right _ _
    constructor <;> linarith
  have hle : f^[n] x ≤ f^[n] y := hball hy_ball hy_ab
  have hlt : f^[n] y < f^[n] x := hmono ⟨hy_u, hy_lt.le⟩ ⟨hux.le, le_rfl⟩ hy_lt
  linarith

private lemma not_isLocalMaxOn_of_strictAntiOn_left (n : ℕ) {a b u x : ℝ}
    (hau : a ≤ u) (hux : u < x) (hxb : x ≤ b) (hanti : StrictAntiOn (f^[n]) (Icc u x)) :
    ¬ IsLocalMaxOn (f^[n]) (Icc a b) x := by
  intro hmax
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
  obtain ⟨δ, hδ_pos, hball⟩ := hmax
  let y := max u (x - δ / 2)
  have hy_u : u ≤ y := le_max_left _ _
  have hy_lt : y < x := max_lt hux (by linarith)
  have hy_ab : y ∈ Icc a b := ⟨hau.trans hy_u, hy_lt.le.trans hxb⟩
  have hy_ball : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : x - δ / 2 ≤ y := le_max_right _ _
    constructor <;> linarith
  have hle : f^[n] y ≤ f^[n] x := hball hy_ball hy_ab
  have hlt : f^[n] x < f^[n] y := hanti ⟨hy_u, hy_lt.le⟩ ⟨hux.le, le_rfl⟩ hy_lt
  linarith

private lemma not_isLocalMinOn_of_strictAntiOn_right (n : ℕ) {a b x v : ℝ}
    (hax : a ≤ x) (hxv : x < v) (hvb : v ≤ b) (hanti : StrictAntiOn (f^[n]) (Icc x v)) :
    ¬ IsLocalMinOn (f^[n]) (Icc a b) x := by
  intro hmin
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
  obtain ⟨δ, hδ_pos, hball⟩ := hmin
  let y := min v (x + δ / 2)
  have hy_v : y ≤ v := min_le_left _ _
  have hx_lt : x < y := lt_min hxv (by linarith)
  have hy_ab : y ∈ Icc a b := ⟨hax.trans hx_lt.le, hy_v.trans hvb⟩
  have hy_ball : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h2 : y ≤ x + δ / 2 := min_le_right _ _
    constructor <;> linarith
  have hle : f^[n] x ≤ f^[n] y := hball hy_ball hy_ab
  have hlt : f^[n] y < f^[n] x := hanti ⟨le_rfl, hxv.le⟩ ⟨hx_lt.le, hy_v⟩ hx_lt
  linarith

private lemma not_isLocalMaxOn_of_strictMonoOn_right (n : ℕ) {a b x v : ℝ}
    (hax : a ≤ x) (hxv : x < v) (hvb : v ≤ b) (hmono : StrictMonoOn (f^[n]) (Icc x v)) :
    ¬ IsLocalMaxOn (f^[n]) (Icc a b) x := by
  intro hmax
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
  obtain ⟨δ, hδ_pos, hball⟩ := hmax
  let y := min v (x + δ / 2)
  have hy_v : y ≤ v := min_le_left _ _
  have hx_lt : x < y := lt_min hxv (by linarith)
  have hy_ab : y ∈ Icc a b := ⟨hax.trans hx_lt.le, hy_v.trans hvb⟩
  have hy_ball : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h2 : y ≤ x + δ / 2 := min_le_right _ _
    constructor <;> linarith
  have hle : f^[n] y ≤ f^[n] x := hball hy_ball hy_ab
  have hlt : f^[n] x < f^[n] y := hmono ⟨le_rfl, hxv.le⟩ ⟨hx_lt.le, hy_v⟩ hx_lt
  linarith

/-- For every iterate $f^n$ ($n \ge 0$), $[a, b]$ admits a strict interval subdivision whose
interior breakpoints are precisely `critPts f a b c n`, such that $f^n$ alternates between
`StrictMonoOn` and `StrictAntiOn` on consecutive closed laps. -/
theorem IsMultimodal.exists_strict_lapSubdivision_iterate
    (hf : IsMultimodal f a b l c posShape) (n : ℕ) :
    ∃ (L : ℕ) (p : Fin (L + 1) → ℝ), 1 ≤ L ∧ Order.IsStrictIntervalSubdivision p a b ∧
      {p r | (r : Fin (L + 1)) (_ : 0 < r.1 ∧ r.1 < L)} = critPts f a b c n ∧
      ((∀ r : Fin L,
          if Even r.1 then StrictMonoOn (f^[n]) (Icc (p r.castSucc) (p r.succ))
          else StrictAntiOn (f^[n]) (Icc (p r.castSucc) (p r.succ))) ∨
        (∀ r : Fin L,
          if Even r.1 then StrictAntiOn (f^[n]) (Icc (p r.castSucc) (p r.succ))
          else StrictMonoOn (f^[n]) (Icc (p r.castSucc) (p r.succ)))) := by
  obtain ⟨L, p, hL, hp_sub, hp_crit, hp_disj⟩ := exists_strictIntervalSubdivision_of_finite_Ioo
    hf.hab (hf.finite_critPts n) (critPts_subset_Ioo f a b c n)
  have hcell : ∀ r : Fin L, StrictMonoOn (f^[n]) (Icc (p r.castSucc) (p r.succ)) ∨
      StrictAntiOn (f^[n]) (Icc (p r.castSucc) (p r.succ)) := fun r ↦
    strictMonoOn_or_strictAntiOn_of_disjoint_critPts hf
      (hp_sub.isIntervalSubdivision.mem_Icc r.castSucc).1
      (hp_sub.apply_castSucc_lt_succ r)
      (hp_sub.isIntervalSubdivision.mem_Icc r.succ).2 (hp_disj r)
  have hextr_step : ∀ (r r' : Fin L), r'.1 = r.1 + 1 →
      ((StrictMonoOn (f^[n]) (Icc (p r.castSucc) (p r.succ)) →
          StrictAntiOn (f^[n]) (Icc (p r'.castSucc) (p r'.succ))) ∧
        (StrictAntiOn (f^[n]) (Icc (p r.castSucc) (p r.succ)) →
          StrictMonoOn (f^[n]) (Icc (p r'.castSucc) (p r'.succ)))) := by
    intro r r' hrr'
    have hr_succ : p r'.castSucc = p r.succ := congrArg p (Fin.ext hrr')
    have hx_mem : p r.succ ∈ critPts f a b c n := by
      rw [← hp_crit]
      refine ⟨r.succ, ⟨by rw [Fin.val_succ]; omega, by rw [Fin.val_succ]; omega⟩, rfl⟩
    obtain ⟨hx_ioo, μ, hμ, k, hfx⟩ := mem_critPts_iff.mp hx_mem
    have hextr := hf.isLocalExtr_iterate_of_hit hx_ioo hμ hfx
    have ha1 := (hp_sub.isIntervalSubdivision.mem_Icc r.castSucc).1
    have hlt1 := hp_sub.apply_castSucc_lt_succ r
    have hxb := (hp_sub.isIntervalSubdivision.mem_Icc r.succ).2
    have hax := (hp_sub.isIntervalSubdivision.mem_Icc r.succ).1
    have hlt2 := hp_sub.apply_castSucc_lt_succ r'
    have hb2 := (hp_sub.isIntervalSubdivision.mem_Icc r'.succ).2
    rw [hr_succ] at hlt2
    constructor
    · intro hmono_l
      have hnmin := not_isLocalMinOn_of_strictMonoOn_left n ha1 hlt1 hxb hmono_l
      have hmax := hextr.resolve_left hnmin
      rcases hcell r' with hmono_r | hanti_r
      · rw [hr_succ] at hmono_r
        exact absurd hmax (not_isLocalMaxOn_of_strictMonoOn_right n hax hlt2 hb2 hmono_r)
      · exact hanti_r
    · intro hanti_l
      have hnmax := not_isLocalMaxOn_of_strictAntiOn_left n ha1 hlt1 hxb hanti_l
      have hmin := hextr.resolve_right hnmax
      rcases hcell r' with hmono_r | hanti_r
      · exact hmono_r
      · rw [hr_succ] at hanti_r
        exact absurd hmin (not_isLocalMinOn_of_strictAntiOn_right n hax hlt2 hb2 hanti_r)
  refine ⟨L, p, hL, hp_sub, hp_crit, ?_⟩
  rcases hcell ⟨0, hL⟩ with h0 | h0
  · left
    have hrec : ∀ i (hi : i < L),
        if Even i then
          StrictMonoOn (f^[n]) (Icc (p (⟨i, hi⟩ : Fin L).castSucc) (p (⟨i, hi⟩ : Fin L).succ))
        else
          StrictAntiOn (f^[n])
            (Icc (p (⟨i, hi⟩ : Fin L).castSucc) (p (⟨i, hi⟩ : Fin L).succ)) := by
      intro i
      induction i with
      | zero => intro _; simp only [Even.zero, ↓reduceIte]; exact h0
      | succ i ih =>
        intro hi
        have hi' := ih (by omega)
        have hst := hextr_step ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
        by_cases hev : Even i
        · have hodd : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using hev
          simp only [hev, ↓reduceIte] at hi'
          simp only [hodd, ↓reduceIte]
          exact hst.1 hi'
        · have hev1 : Even (i + 1) := by simpa [Nat.even_add_one] using hev
          simp only [hev, ↓reduceIte] at hi'
          simp only [hev1, ↓reduceIte]
          exact hst.2 hi'
    exact fun r ↦ hrec r.1 r.2
  · right
    have hrec : ∀ i (hi : i < L),
        if Even i then
          StrictAntiOn (f^[n]) (Icc (p (⟨i, hi⟩ : Fin L).castSucc) (p (⟨i, hi⟩ : Fin L).succ))
        else
          StrictMonoOn (f^[n])
            (Icc (p (⟨i, hi⟩ : Fin L).castSucc) (p (⟨i, hi⟩ : Fin L).succ)) := by
      intro i
      induction i with
      | zero => intro _; simp only [Even.zero, ↓reduceIte]; exact h0
      | succ i ih =>
        intro hi
        have hi' := ih (by omega)
        have hst := hextr_step ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
        by_cases hev : Even i
        · have hodd : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using hev
          simp only [hev, ↓reduceIte] at hi'
          simp only [hodd, ↓reduceIte]
          exact hst.2 hi'
        · have hev1 : Even (i + 1) := by simpa [Nat.even_add_one] using hev
          simp only [hev, ↓reduceIte] at hi'
          simp only [hev1, ↓reduceIte]
          exact hst.1 hi'
    exact fun r ↦ hrec r.1 r.2

/-- Fundamental lap-number formula for iterates: $\ell(f^n) = 1 + |\mathrm{critPts}_n|$. -/
theorem IsMultimodal.lapNumber_iterate_eq_one_add_ncard_critPts
    (hf : IsMultimodal f a b l c posShape) (n : ℕ) :
    Dynamics.lapNumber (f^[n]) a b = 1 + (critPts f a b c n).ncard := by
  obtain ⟨L, p, hL, hp_sub, hp_crit, hp_alt⟩ := hf.exists_strict_lapSubdivision_iterate n
  let g : Fin (L - 1) → ℝ := fun r ↦ p ⟨r.1 + 1, by have := r.2; omega⟩
  have hg_inj : Function.Injective g := fun r₁ r₂ h ↦ by
    have := hp_sub.strictMono.injective h
    exact Fin.ext (by have := congrArg Fin.val this; simp at this; omega)
  have hg_range : Set.range g = critPts f a b c n := by
    rw [← hp_crit]
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq, g]
    constructor
    · rintro ⟨r, rfl⟩
      have hr2 := r.2
      exact ⟨⟨r.1 + 1, by omega⟩, ⟨by simp, by simp; omega⟩, rfl⟩
    · rintro ⟨r, ⟨hr0, hrL⟩, rfl⟩
      exact ⟨⟨r.1 - 1, by omega⟩, congrArg p (Fin.ext (by simp; omega))⟩
  have hncard : (critPts f a b c n).ncard = L - 1 := by
    rw [← hg_range, Set.ncard_range_of_injective hg_inj, Nat.card_fin]
  have hL_eq : L = 1 + (critPts f a b c n).ncard := by omega
  have hlap_sub : Dynamics.IsLapSubdivision (f^[n]) a b p := by
    refine ⟨hp_sub.isIntervalSubdivision, fun r ↦ ?_⟩
    rcases hp_alt with h | h <;> have hr := h r <;> split_ifs at hr
    · exact Or.inl hr.monotoneOn
    · exact Or.inr hr.antitoneOn
    · exact Or.inr hr.antitoneOn
    · exact Or.inl hr.monotoneOn
  have hpm : Dynamics.IsPiecewiseMonotoneOnIcc (f^[n]) a b := ⟨L, hL, p, hlap_sub⟩
  have hle : Dynamics.lapNumber (f^[n]) a b ≤ L :=
    Dynamics.lapNumber_le_of_isLapSubdivision hL hlap_sub
  have hge : L ≤ Dynamics.lapNumber (f^[n]) a b := by
    refine Dynamics.le_lapNumber_of_strictMono_alternating hpm hL hp_sub.strictMono
      hp_sub.isIntervalSubdivision.apply_zero.symm.le
      hp_sub.isIntervalSubdivision.apply_last.le ?_
    rcases hp_alt with h | h
    · left
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · have h1 := h r
        simp only [hr, ↓reduceIte] at h1
        exact h1 ⟨le_rfl, (hp_sub.apply_castSucc_lt_succ r).le⟩
          ⟨(hp_sub.apply_castSucc_lt_succ r).le, le_rfl⟩ (hp_sub.apply_castSucc_lt_succ r)
      · have h1 := h r
        simp only [Nat.not_even_iff_odd.mpr hr, ↓reduceIte] at h1
        exact h1 ⟨le_rfl, (hp_sub.apply_castSucc_lt_succ r).le⟩
          ⟨(hp_sub.apply_castSucc_lt_succ r).le, le_rfl⟩ (hp_sub.apply_castSucc_lt_succ r)
    · right
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · have h1 := h r
        simp only [hr, ↓reduceIte] at h1
        exact h1 ⟨le_rfl, (hp_sub.apply_castSucc_lt_succ r).le⟩
          ⟨(hp_sub.apply_castSucc_lt_succ r).le, le_rfl⟩ (hp_sub.apply_castSucc_lt_succ r)
      · have h1 := h r
        simp only [Nat.not_even_iff_odd.mpr hr, ↓reduceIte] at h1
        exact h1 ⟨le_rfl, (hp_sub.apply_castSucc_lt_succ r).le⟩
          ⟨(hp_sub.apply_castSucc_lt_succ r).le, le_rfl⟩ (hp_sub.apply_castSucc_lt_succ r)
  omega

/-- Local extremum type at a transversal crossing point `x ∈ transversalPts f a b c k μ` for
`μ < n` matches `(minMaxSeq f a b c k (n - μ)).base`. -/
theorem IsMultimodal.transversalPts_isLocalExtr
    (hf : IsMultimodal f a b l c posShape) {n μ : ℕ} (hμ : μ < n) {k : Fin l} {x : ℝ}
    (hx : x ∈ transversalPts f a b c k μ) :
    (IsLocalMinOn (f^[n]) (Icc a b) x ↔ (minMaxSeq f a b c k (n - μ)).base = .min) ∧
      (IsLocalMaxOn (f^[n]) (Icc a b) x ↔ (minMaxSeq f a b c k (n - μ)).base = .max) := by
  rw [mem_transversalPts_iff] at hx
  obtain ⟨hx_ioo, hfx, _⟩ := hx
  have hx_ab : x ∈ Icc a b := Ioo_subset_Icc_self hx_ioo
  have hm : 1 ≤ n - μ := by omega
  have hcomp : f^[n] = f^[n - μ] ∘ f^[μ] := by
    rw [← Function.iterate_add, Nat.sub_add_cancel hμ.le]
  have htend : Tendsto (f^[μ]) (𝓝[Icc a b] x) (𝓝[Icc a b] (c k)) :=
    hfx ▸ hf.tendsto_iterate_nhdsWithin_Icc μ hx_ab
  have hpull_min : IsLocalMinOn (f^[n - μ]) (Icc a b) (c k) →
      IsLocalMinOn (f^[n]) (Icc a b) x := by
    intro hmin
    rw [hcomp, IsLocalMinOn, IsMinFilter, Filter.Eventually, Function.comp_apply, hfx]
    exact htend hmin
  have hpull_max : IsLocalMaxOn (f^[n - μ]) (Icc a b) (c k) →
      IsLocalMaxOn (f^[n]) (Icc a b) x := by
    intro hmax
    rw [hcomp, IsLocalMaxOn, IsMaxFilter, Filter.Eventually, Function.comp_apply, hfx]
    exact htend hmax
  have hextr_m := hf.isLocalExtr_iterate_c k hm
  have hmin_iff := minMaxSeq_base_eq_min_iff f a b c k (n - μ)
  have hmax_iff := minMaxSeq_base_eq_max_iff_isLocalMaxOn hf k hm
  constructor
  · constructor
    · intro hmin_x
      rw [hmin_iff]
      rcases hextr_m with hmin_m | hmax_m
      · exact hmin_m
      · exact absurd ⟨hmin_x, hpull_max hmax_m⟩ (hf.not_isLocalMinOn_and_isLocalMaxOn n hx_ab)
    · intro hbase
      exact hpull_min (hmin_iff.mp hbase)
  · constructor
    · intro hmax_x
      rw [hmax_iff]
      rcases hextr_m with hmin_m | hmax_m
      · exact absurd ⟨hpull_min hmin_m, hmax_x⟩ (hf.not_isLocalMinOn_and_isLocalMaxOn n hx_ab)
      · exact hmax_m
    · intro hbase
      exact hpull_max (hmax_iff.mp hbase)

end IteratedLaps

end Papers.arxiv_2204_05722
