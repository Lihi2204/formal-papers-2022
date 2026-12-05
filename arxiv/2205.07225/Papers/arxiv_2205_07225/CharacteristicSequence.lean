module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Wang, "On an existence problem of
   periodic points in intervals whose images cover themselves", arXiv:2205.07225v1,
   https://arxiv.org/abs/2205.07225. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07225.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Permutation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Sequences, Permutation Digraphs, and Discrete Covering Equivalence

This module develops the combinatorial and piecewise-linear theory of characteristic sequences of
transitive permutations in `arXiv:2205.07225v1` (`main.tex`),
formalized under standard Lean axioms:

1. Discrete covering from characteristic sequences
   (`discreteCoveringConjecture_of_characteristicSequenceConjecture`).
2. Directed-graph walk and simple-cycle characterizations of characteristic numbers.
3. Piecewise-linear extension `plExt` and full equivalence with the discrete covering conjecture.
4. Sharpness remarks (`remark36_swapZeroTwo`, `fourCycle36`, `remark36_fourCycleWithoutHull`),
   concrete families (`finRotate`, `stefanPerm`), and exhaustive verification for $n \le 5$.

## Main declarations

- `Papers.arxiv_2205_07225.discreteCoveringConjecture_of_characteristicSequenceConjecture`
- `Papers.arxiv_2205_07225.IsPermGraphWalk`, `IsPermGraphClosedWalk`, `IsPermGraphSimpleCycle`
- `Papers.arxiv_2205_07225.adjPair_subset_iterate_convPerm_iff_exists_walk`,
  `charNumber_eq_iff_min_closedWalk`, `charNumber_eq_iff_min_simpleCycle`
- `Papers.arxiv_2205_07225.characteristicSequenceConjecture_iff_discreteCoveringConjecture`
- `Papers.arxiv_2205_07225.remark36_swapZeroTwo`, `fourCycle36`,
  `remark36_fourCycleWithoutHull`
- `Papers.arxiv_2205_07225.isTransitivePerm_finRotate`, `charNumber_finRotate`,
  `charSeq_finRotate`
- `Papers.arxiv_2205_07225.stefanPerm`, `isTransitivePerm_stefanPerm`, `charNumber_stefanPerm`,
  `charSeq_stefanPerm`, `charSeq_stefanPerm_le`
- `Papers.arxiv_2205_07225.characteristicSequence_le_of_le_five`

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  Sec. 3, Prop. 3.4 (`discreteCoveringConjecture_of_characteristicSequenceConjecture`);
  Sec. 3, Prop. 3.5 (`IsPermGraphWalk`, `IsPermGraphClosedWalk`, `IsPermGraphSimpleCycle`,
  `adjPair_subset_iterate_convPerm_iff_exists_walk`, `charNumber_eq_iff_min_closedWalk`,
  `charNumber_eq_iff_min_simpleCycle`);
  Sec. 1, Thm. 1.8 (`characteristicSequenceConjecture_iff_discreteCoveringConjecture`);
  Sec. 3, Rem. 3.6(1)-(2) (`remark36_swapZeroTwo`, `fourCycle36`, `remark36_fourCycleWithoutHull`);
  Sec. 3, Ex. 3.7(1)-(3) (`finRotate`, `stefanPerm`, `characteristicSequence_le_of_le_five`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

/-! ### 1. Characteristic sequence conjecture implies discrete covering conjecture -/

private lemma iterate_convPerm_singleton {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) (m : ℕ) :
    (convPerm σ)^[m] {x} = {(σ^[m]) x} := by
  induction m with | zero => simp | succ m ih =>
    rw [Function.iterate_succ_apply', ih, convPerm_eq_discreteHull_image, Finset.image_singleton,
      discreteHull_singleton, Function.iterate_succ_apply']

private lemma discreteCovering_of_transitivePerm {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hchar : CharacteristicSequenceConjecture) (σ : Equiv.Perm (Fin m))
    (hσ : IsTransitivePerm σ) (P : Fin k → Finset (Fin m)) (hP : IsContiguousPartition P) :
    ∃ j : Fin k, ∃ r ∈ P j, ∃ s ∈ P j, ∃ l,
      1 ≤ l ∧ l ≤ k ∧ ({r, s} : Finset (Fin m)) ⊆ (convPerm σ)^[l] {r, s} := by
  have hle_m : k ≤ m := (hP.le_of_nonempty hm).2
  by_cases hkm : k = m
  · rcases hP.1 ⟨0, hk⟩ with ⟨r, hr⟩
    refine ⟨⟨0, hk⟩, r, hr, r, hr, m, hm, hkm ▸ le_rfl, ?_⟩
    rw [Finset.pair_eq_singleton, iterate_convPerm_singleton, hσ.iterate_self_eq r]
  · have hk_lt : k < m := lt_of_le_of_ne hle_m hkm; let idx : Fin (m - 1) := ⟨k - 1, by omega⟩
    have hseq := (characteristicSequenceConjecture_iff.mp hchar) hm σ hσ idx
    let T := Finset.univ.filter (fun t : Fin (m - 1) ↦ charNumber σ t ≤ k)
    have hcard_T : k ≤ T.card := by
      have hle_k : charSeq σ idx ≤ k := hseq.trans (by dsimp [idx]; omega)
      simpa [idx, Nat.sub_add_cancel hk] using (charSeq_le_iff_card_le σ idx k).mp hle_k
    rcases (isContiguousPartition_iff_exists_bounds hm hk).mp hP with ⟨b, hb, hb0, hbm, rfl⟩
    have hcut_lt : ∀ c : Fin (k - 1), b ⟨c.1 + 1, by omega⟩ - 1 < m - 1 := fun c ↦ by
      have h0 : 0 < b ⟨c.1 + 1, by omega⟩ := hb0 ▸ hb (Fin.lt_def.mpr (Nat.succ_pos _))
      have h1 : b ⟨c.1 + 1, by omega⟩ < m := hbm ▸ hb (Fin.lt_def.mpr (by dsimp; omega)); omega
    let cuts : Finset (Fin (m - 1)) :=
      Finset.univ.image (fun c : Fin (k - 1) ↦ ⟨b ⟨c.1 + 1, by omega⟩ - 1, hcut_lt c⟩)
    have hcuts_lt : cuts.card < T.card :=
      (Finset.card_image_le.trans_eq (Finset.card_fin (k - 1))).trans_lt
        (lt_of_lt_of_le (by omega) hcard_T)
    rcases Finset.exists_mem_notMem_of_card_lt_card hcuts_lt with ⟨t, htT, ht_not⟩
    dsimp only [cuts] at ht_not
    have ht_lt : t.1 < m - 1 := t.isLt
    have hx_univ : (⟨t.1, by omega⟩ : Fin m) ∈
        Finset.univ.biUnion (partitionOfBounds (n := m) b) := by
      rw [(isContiguousPartition_partitionOfBounds hb hb0 hbm).2.2.2]; exact Finset.mem_univ _
    rcases Finset.mem_biUnion.mp hx_univ with ⟨j, _, hj⟩
    have hj' := mem_partitionOfBounds_iff.mp hj
    have hlo_le : b j.castSucc ≤ t.1 := hj'.1; have hlt_b : t.1 < b j.succ := hj'.2
    have ht1_lt : t.1 + 1 < b j.succ := by
      by_cases hj_last : j.1 + 1 < k
      · have hne : t.1 + 1 ≠ b j.succ := fun heq ↦ ht_not (Finset.mem_image.mpr
          ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by
            have hsucc : (⟨j.1 + 1, by omega⟩ : Fin (k + 1)) = j.succ := by ext; simp [Fin.val_succ]
            change b ⟨j.1 + 1, by omega⟩ - 1 = t.1; rw [hsucc, ← heq]; omega)⟩)
        omega
      · rw [(by ext; simp [Fin.val_succ]; omega : j.succ = Fin.last k), hbm]; omega
    refine ⟨j, ⟨t.1, by omega⟩, hj, ⟨t.1 + 1, by omega⟩,
      mem_partitionOfBounds_iff.mpr ⟨by change b j.castSucc ≤ t.1 + 1; omega, ht1_lt⟩,
      charNumber σ t, charNumber_pos σ t, (Finset.mem_filter.mp htT).2, ?_⟩
    simpa [adjPair_def] using charNumber_spec σ t

private lemma exists_cycle_of_discreteSurjective {n : ℕ} (hn : 1 ≤ n)
    {F : Fin n → Finset (Fin n)} (hF : IsDiscreteSurjective F) :
    ∃ (m : ℕ), 1 ≤ m ∧ ∃ (σ : Equiv.Perm (Fin m)) (ι : Fin m ↪o Fin n),
      IsTransitivePerm σ ∧ ∀ u : Fin m, ι (σ u) ∈ F (ι u) := by
  classical
  choose g hg using isDiscreteSurjective_iff.mp hF; let z₀ : Fin n := ⟨0, hn⟩
  have hnotinj : ¬ Function.Injective (fun t : Fin (n + 1) ↦ (g^[t.1]) z₀) := fun hinj ↦ by
    have hle := Fintype.card_le_of_injective _ hinj; simp only [Fintype.card_fin] at hle; omega
  rw [Function.Injective] at hnotinj; push Not at hnotinj; rcases hnotinj with ⟨a, b, hab, hne⟩
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let z : Fin n := (g^[a.1]) z₀
  have hper_sub : Function.IsPeriodicPt g (b.1 - a.1) z := by
    change (g^[b.1 - a.1]) ((g^[a.1]) z₀) = (g^[a.1]) z₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab.symm
  let m := Function.minimalPeriod g z; have hm_pos : 1 ≤ m := hper_sub.minimalPeriod_pos (by omega)
  have hm_eq : (g^[m]) z = z := (Function.isPeriodicPt_minimalPeriod g z).eq
  have horb_inj : Function.Injective (fun t : Fin m ↦ (g^[t.1]) z) := fun t₁ t₂ ht ↦ by
    wlog hlt' : t₁ < t₂ generalizing t₁ t₂
    · exact (eq_or_lt_of_le (not_lt.mp hlt')).elim (fun h ↦ h.symm)
        fun hgt ↦ (this t₂ t₁ ht.symm hgt).symm
    have hper_diff : Function.IsPeriodicPt g (m - (t₂.1 - t₁.1)) z := by
      change (g^[m - (t₂.1 - t₁.1)]) z = z
      dsimp at ht
      rw [show m - (t₂.1 - t₁.1) = (m - t₂.1) + t₁.1 by omega, Function.iterate_add_apply, ht,
        ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt t₂.isLt), hm_eq]
    have := hper_diff.minimalPeriod_le (by omega); omega
  let C : Finset (Fin n) := Finset.univ.image (fun t : Fin m ↦ (g^[t.1]) z)
  have hC_card : C.card = m := by rw [Finset.card_image_of_injective _ horb_inj, Finset.card_fin]
  have hC_map : ∀ c ∈ C, g c ∈ C := fun c hc ↦ by
    rcases Finset.mem_image.mp hc with ⟨t, _, rfl⟩
    by_cases ht1 : t.1 + 1 < m
    · exact Finset.mem_image.mpr
        ⟨⟨t.1 + 1, ht1⟩, Finset.mem_univ _, Function.iterate_succ_apply' g t.1 z⟩
    · refine Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, ?_⟩
      change z = g ((g^[t.1]) z)
      rw [← Function.iterate_succ_apply' g t.1 z, show t.1.succ = m by omega, hm_eq]
  let gC_fun : C → C := fun c ↦ ⟨g c.1, hC_map c.1 c.2⟩
  have hgC_inj : Function.Injective gC_fun := fun c₁ c₂ hc ↦ by
    rcases Finset.mem_image.mp c₁.2 with ⟨t₁, _, ht₁⟩
    rcases Finset.mem_image.mp c₂.2 with ⟨t₂, _, ht₂⟩
    have hiter := congrArg (g^[m - 1]) (by
      rw [Function.iterate_succ_apply' g, Function.iterate_succ_apply' g, ht₁, ht₂]
      exact congrArg Subtype.val hc : (g^[t₁.1 + 1]) z = (g^[t₂.1 + 1]) z)
    have hm1 : ∀ t : Fin m, (g^[m - 1]) ((g^[t.1 + 1]) z) = (g^[t.1]) z := fun t ↦ by
      rw [← Function.iterate_add_apply, show (m - 1) + (t.1 + 1) = t.1 + m by omega,
        Function.iterate_add_apply, hm_eq]
    rw [hm1 t₁, hm1 t₂] at hiter; exact Subtype.ext (by rw [← ht₁, ← ht₂, hiter])
  let gC : Equiv.Perm C :=
    Equiv.ofBijective gC_fun ((Fintype.bijective_iff_injective_and_card gC_fun).mpr ⟨hgC_inj, rfl⟩)
  let e : Fin m ≃o C := C.orderIsoOfFin hC_card
  let σ : Equiv.Perm (Fin m) := e.toEquiv.trans (gC.symm.trans e.toEquiv.symm)
  let ι : Fin m ↪o Fin n := C.orderEmbOfFin hC_card
  have hσ_trans : IsTransitivePerm σ := by
    rw [isTransitivePerm_iff]
    let zC : C := ⟨z, Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, rfl⟩⟩
    have hgC_iter : ∀ t : ℕ, ((gC^[t]) zC).1 = (g^[t]) z := fun t ↦ by
      induction t with | zero => rfl | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change g ((gC^[t]) zC).1 = g ((g^[t]) z); rw [ih]
    have hgC_trans : ∀ x y : C, ∃ k : ℕ, (gC^[k]) y = x := fun x y ↦ by
      rcases Finset.mem_image.mp x.2 with ⟨tx, _, htx⟩
      rcases Finset.mem_image.mp y.2 with ⟨ty, _, hty⟩
      refine ⟨m - ty.1 + tx.1, Subtype.ext ?_⟩
      rw [(Subtype.ext (by rw [hgC_iter, hty]) : y = (gC^[ty.1]) zC), ← Function.iterate_add_apply,
        hgC_iter, show (m - ty.1 + tx.1) + ty.1 = tx.1 + m by omega,
        Function.iterate_add_apply, hm_eq, htx]
    intro u v; rcases hgC_trans (e u) (e v) with ⟨k, hk⟩
    have hconj : ∀ t : ℕ, (σ^[t]) u = e.symm (((gC.symm)^[t]) (e u)) := fun t ↦ by
      induction t with | zero => simp | succ t ih =>
        rw [Function.iterate_succ_apply', ih]; simp only [σ, Equiv.trans_apply]
        have he_id : e.toEquiv (e.symm ((gC.symm)^[t] (e u))) = (gC.symm)^[t] (e u) :=
          e.apply_symm_apply _
        rw [he_id, (Function.iterate_succ_apply' (⇑gC.symm) t (e u)).symm]; rfl
    have hinv : ∀ (t : ℕ) (w : C), ((gC.symm)^[t]) ((gC^[t]) w) = w := fun t ↦ by
      induction t with | zero => intro w; simp | succ t ih =>
        intro w; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
          Equiv.symm_apply_apply, ih]
    exact ⟨k, by rw [hconj k, ← hk, hinv k (e v), e.symm_apply_apply]⟩
  refine ⟨m, hm_pos, σ, ι, hσ_trans, fun u ↦ ?_⟩
  have hgu : g (ι (σ u)) = ι u := by
    change (gC (e (σ u))).1 = (e u).1; rw [show e (σ u) = gC.symm (e u) by simp [σ],
      gC.apply_symm_apply]
  simpa [hgu] using hg (ι (σ u))

private lemma iterate_convPerm_image_subset_convStep {m n : ℕ} {σ : Equiv.Perm (Fin m)}
    {F : Fin n → Finset (Fin n)} {ι : Fin m ↪o Fin n} (hι : ∀ u : Fin m, ι (σ u) ∈ F (ι u))
    (S : Finset (Fin m)) (l : ℕ) :
    ((convPerm σ)^[l] S).image ι ⊆ (convStep F)^[l] (S.image ι) := by
  induction l with | zero => simp | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [convPerm_eq_discreteHull_image, mem_discreteHull_iff] at hx
    rcases hx with ⟨a', ha', b', hb', hax, hxb⟩
    rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
    rw [convStep_def, mem_discreteHull_iff]
    exact ⟨ι (σ a), Finset.mem_biUnion.mpr ⟨ι a, ih (Finset.mem_image_of_mem ι ha), hι a⟩,
      ι (σ b), Finset.mem_biUnion.mpr ⟨ι b, ih (Finset.mem_image_of_mem ι hb), hι b⟩,
      ι.monotone hax, ι.monotone hxb⟩

/-- If the characteristic sequence conjecture holds for every transitive permutation, then the
discrete covering conjecture holds for every discrete surjective map and contiguous partition. -/
theorem discreteCoveringConjecture_of_characteristicSequenceConjecture
    (hchar : CharacteristicSequenceConjecture) : DiscreteCoveringConjecture := by
  rw [discreteCoveringConjecture_iff]; intro n k hn hk F P hF hP
  rcases exists_cycle_of_discreteSurjective hn hF with ⟨m, hm, σ, ι, hσ, hι⟩
  let J : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ ∃ u : Fin m, ι u ∈ P j)
  have hJ_ne : J.Nonempty := by
    rcases Finset.mem_biUnion.mp (hP.2.2.2 ▸ Finset.mem_univ (ι ⟨0, hm⟩)) with ⟨j, _, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨0, hm⟩, hj⟩⟩
  let eJ : Fin J.card ≃o J := J.orderIsoOfFin rfl
  let Q : Fin J.card → Finset (Fin m) := fun r ↦ Finset.univ.filter (fun u ↦ ι u ∈ P (eJ r).1)
  have hQ : IsContiguousPartition Q := by
    rw [isContiguousPartition_iff]; refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r₁ r₂ hr u hu v hv ↦ ?_, ?_⟩
    · rcases (Finset.mem_filter.mp (eJ r).2).2 with ⟨u, hu⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    · refine Finset.Subset.antisymm (fun u hu ↦ ?_) (subset_discreteHull _)
      rcases mem_discreteHull_iff.mp hu with ⟨a, ha, b, hb, hau, hub⟩
      rw [Finset.mem_filter] at ha hb ⊢
      exact ⟨Finset.mem_univ u, hP.mem_of_le_of_le ha.2 hb.2 (ι.monotone hau) (ι.monotone hub)⟩
    · rw [Finset.mem_filter] at hu hv
      exact ι.lt_iff_lt.mp (hP.2.2.1 (eJ.strictMono hr) (ι u) hu.2 (ι v) hv.2)
    · ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      rcases Finset.mem_biUnion.mp (hP.2.2.2 ▸ Finset.mem_univ (ι u)) with ⟨j, _, hj⟩
      exact ⟨eJ.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, u, hj⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simpa using hj⟩⟩
  rcases discreteCovering_of_transitivePerm hm (Finset.one_le_card.mpr hJ_ne) hchar σ hσ Q hQ with
    ⟨r₀, a, ha, b, hb, l, hl1, hlk', hsub⟩
  rw [Finset.mem_filter] at ha hb
  refine ⟨(eJ r₀).1, ι a, ha.2, ι b, hb.2, l, hl1,
    hlk'.trans ((Finset.card_le_univ J).trans_eq (Finset.card_fin k)), ?_⟩
  rw [show ({ι a, ι b} : Finset (Fin n)) = ({a, b} : Finset (Fin m)).image ι by ext; simp]
  exact (Finset.image_subset_image hsub).trans (iterate_convPerm_image_subset_convStep hι {a, b} l)

/-! ### 2. Directed-graph characterization of characteristic numbers -/

/-- A directed walk of length $m$ in `PermGraphAdj σ`. -/
def IsPermGraphWalk {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) (w : Fin (m + 1) → Fin (n - 1)) :
    Prop := ∀ t : Fin m, PermGraphAdj σ (w t.castSucc) (w t.succ)
lemma isPermGraphWalk_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) (w : Fin (m + 1) → Fin (n - 1)) :
    IsPermGraphWalk σ m w = (∀ t : Fin m, PermGraphAdj σ (w t.castSucc) (w t.succ)) := rfl
@[simp, grind =] lemma isPermGraphWalk_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {m : ℕ}
    {w : Fin (m + 1) → Fin (n - 1)} :
    IsPermGraphWalk σ m w ↔ ∀ t : Fin m, PermGraphAdj σ (w t.castSucc) (w t.succ) := Iff.rfl

/-- A closed directed walk of length $m \ge 1$ at $i$ in `PermGraphAdj σ`. -/
def IsPermGraphClosedWalk {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (m : ℕ)
    (w : Fin (m + 1) → Fin (n - 1)) : Prop :=
  1 ≤ m ∧ w 0 = i ∧ w (Fin.last m) = i ∧ IsPermGraphWalk σ m w
lemma isPermGraphClosedWalk_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (m : ℕ)
    (w : Fin (m + 1) → Fin (n - 1)) : IsPermGraphClosedWalk σ i m w =
      (1 ≤ m ∧ w 0 = i ∧ w (Fin.last m) = i ∧ IsPermGraphWalk σ m w) := rfl
@[simp, grind =] lemma isPermGraphClosedWalk_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    {m : ℕ} {w : Fin (m + 1) → Fin (n - 1)} : IsPermGraphClosedWalk σ i m w ↔
      1 ≤ m ∧ w 0 = i ∧ w (Fin.last m) = i ∧ IsPermGraphWalk σ m w := Iff.rfl

/-- A simple directed cycle of length $m \ge 1$ at $i$ in `PermGraphAdj σ`. -/
def IsPermGraphSimpleCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (m : ℕ)
    (w : Fin (m + 1) → Fin (n - 1)) : Prop :=
  IsPermGraphClosedWalk σ i m w ∧ Function.Injective (fun t : Fin m ↦ w t.castSucc)
lemma isPermGraphSimpleCycle_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (m : ℕ)
    (w : Fin (m + 1) → Fin (n - 1)) : IsPermGraphSimpleCycle σ i m w =
      (IsPermGraphClosedWalk σ i m w ∧ Function.Injective (fun t : Fin m ↦ w t.castSucc)) := rfl
@[simp, grind =] lemma isPermGraphSimpleCycle_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    {m : ℕ} {w : Fin (m + 1) → Fin (n - 1)} : IsPermGraphSimpleCycle σ i m w ↔
      IsPermGraphClosedWalk σ i m w ∧ Function.Injective (fun t : Fin m ↦ w t.castSucc) := Iff.rfl

private lemma iterate_convPerm_adjPair_nonempty {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin (n - 1)) (m : ℕ) : ((convPerm σ)^[m] (adjPair i)).Nonempty := by
  induction m with | zero => exact adjPair_nonempty i | succ m ih =>
    rw [Function.iterate_succ_apply', convPerm_eq_discreteHull_image, nonempty_discreteHull_iff]
    exact ih.image σ

private lemma iterate_convPerm_adjPair_eq_Icc {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin (n - 1)) (m : ℕ) :
    ∃ u v : Fin n, u ≤ v ∧ (convPerm σ)^[m] (adjPair i) = Finset.Icc u v := by
  cases m with
  | zero =>
    have hi : i.1 < n - 1 := i.isLt
    refine ⟨⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩, Fin.le_def.mpr (by dsimp; omega), ?_⟩
    ext x; simp only [Function.iterate_zero_apply, mem_adjPair_iff, Finset.mem_Icc, Fin.le_def,
      Fin.ext_iff]; omega
  | succ m =>
    have himg : (((convPerm σ)^[m] (adjPair i)).image σ).Nonempty :=
      (iterate_convPerm_adjPair_nonempty σ i m).image σ
    rw [Function.iterate_succ_apply', convPerm_eq_discreteHull_image, discreteHull_of_nonempty himg]
    exact ⟨_, _, Finset.min'_le _ _ (Finset.max'_mem _ himg), rfl⟩

private lemma exists_adj_transition {n : ℕ} (P : Fin n → Prop)
    {a b : Fin n} (hab : a < b) (ha : P a) (hb : ¬ P b) :
    ∃ t : Fin (n - 1),
      a.1 ≤ t.1 ∧ t.1 + 1 ≤ b.1 ∧ P ⟨t.1, by omega⟩ ∧ ¬ P ⟨t.1 + 1, by omega⟩ := by
  classical
  let S := (Finset.Icc a b).filter (fun x : Fin n ↦ ¬ P x)
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hab.le, le_rfl⟩, hb⟩
  let t₁ := S.min' ⟨b, hbS⟩; have ht₁_mem := S.min'_mem ⟨b, hbS⟩
  have ht₁_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht₁_mem).1
  have ht₁_prop : ¬ P t₁ := (Finset.mem_filter.mp ht₁_mem).2
  have ha_lt_val : a.1 < t₁.1 := Fin.lt_def.mp (lt_of_le_of_ne ht₁_icc.1 fun h ↦ ht₁_prop (h ▸ ha))
  have ht₁_le_b : t₁.1 ≤ b.1 := Fin.le_def.mp ht₁_icc.2; have hb_lt_n : b.1 < n := b.isLt
  let t : Fin (n - 1) := ⟨t₁.1 - 1, by omega⟩
  have ht_P : P ⟨t.1, by omega⟩ := by
    by_contra hnot
    have hle : t₁.1 ≤ t.1 := Fin.le_def.mp (S.min'_le _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by dsimp [t]; omega),
        Fin.le_def.mpr (by dsimp [t]; omega)⟩, hnot⟩))
    dsimp [t] at hle; omega
  exact ⟨t, by dsimp [t]; omega, by dsimp [t]; omega, ht_P,
    (by ext; dsimp [t]; omega : (⟨t.1 + 1, by omega⟩ : Fin n) = t₁) ▸ ht₁_prop⟩

private lemma exists_adjPair_subset_Icc_of_adjPair_subset_convPerm {n : ℕ}
    {σ : Equiv.Perm (Fin n)} {u v : Fin n} {j : Fin (n - 1)}
    (hsub : adjPair j ⊆ convPerm σ (Finset.Icc u v)) :
    ∃ j' : Fin (n - 1), adjPair j' ⊆ Finset.Icc u v ∧ PermGraphAdj σ j' j := by
  have hj : j.1 < n - 1 := j.isLt
  have hlo := hsub (mem_adjPair_iff.mpr (Or.inl rfl))
  have hhi := hsub (mem_adjPair_iff.mpr (Or.inr rfl))
  rw [convPerm_eq_discreteHull_image, mem_discreteHull_iff] at hlo hhi
  rcases hlo with ⟨sa, hsa, _, _, hsal, _⟩; rcases Finset.mem_image.mp hsa with ⟨a, ha, rfl⟩
  rcases hhi with ⟨_, _, sb, hsb, _, hhsb⟩; rcases Finset.mem_image.mp hsb with ⟨b, hb, rfl⟩
  rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at ha hb
  have hsal' : (σ a).1 ≤ j.1 := Fin.le_def.mp hsal
  have hhsb' : j.1 + 1 ≤ (σ b).1 := Fin.le_def.mp hhsb
  have htrans : ∃ t : Fin (n - 1), u.1 ≤ t.1 ∧ t.1 + 1 ≤ v.1 ∧
      (((σ ⟨t.1, by omega⟩).1 ≤ j.1 ∧ j.1 + 1 ≤ (σ ⟨t.1 + 1, by omega⟩).1) ∨
       (j.1 + 1 ≤ (σ ⟨t.1, by omega⟩).1 ∧ (σ ⟨t.1 + 1, by omega⟩).1 ≤ j.1)) := by
    rcases lt_or_gt_of_ne (fun heq ↦ by subst heq; omega : a ≠ b) with hlt | hgt
    · rcases exists_adj_transition (fun x ↦ (σ x).1 ≤ j.1) hlt hsal' (by omega) with
        ⟨t, h1, h2, hP, _⟩
      exact ⟨t, ha.1.trans h1, h2.trans hb.2, Or.inl ⟨hP, by omega⟩⟩
    · rcases exists_adj_transition (fun x ↦ j.1 + 1 ≤ (σ x).1) hgt hhsb' (by omega) with
        ⟨t, h1, h2, hP, _⟩
      exact ⟨t, hb.1.trans h1, h2.trans ha.2, Or.inr ⟨hP, by omega⟩⟩
  rcases htrans with ⟨t, hu_t, ht_v, hside⟩
  refine ⟨t, fun x hx ↦ ?_, ?_⟩
  · rw [mem_adjPair_iff] at hx; rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
    rcases hx with rfl | rfl <;> exact ⟨by dsimp; omega, by dsimp; omega⟩
  · rw [permGraphAdj_iff, convPerm_eq_discreteHull_image]; intro x hx
    rw [mem_adjPair_iff] at hx; rw [mem_discreteHull_iff]
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [refine ⟨σ ⟨t.1, by omega⟩, Finset.mem_image_of_mem σ (mem_adjPair_iff.mpr (Or.inl rfl)),
        σ ⟨t.1 + 1, by omega⟩, Finset.mem_image_of_mem σ (mem_adjPair_iff.mpr (Or.inr rfl)),
        ?_, ?_⟩;
       refine ⟨σ ⟨t.1 + 1, by omega⟩, Finset.mem_image_of_mem σ (mem_adjPair_iff.mpr (Or.inr rfl)),
        σ ⟨t.1, by omega⟩, Finset.mem_image_of_mem σ (mem_adjPair_iff.mpr (Or.inl rfl)),
        ?_, ?_⟩] <;>
      (rcases hx with rfl | rfl <;> exact Fin.le_def.mpr (by dsimp; omega))

/-- For any permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$, any $m \ge 1$, and any
$i, j \in \mathrm{Fin}(n - 1)$, `adjPair j ⊆ (convPerm σ)^[m] (adjPair i)` holds if and only if
there exists a directed walk of length $m$ from $i$ to $j$ in `PermGraphAdj σ`. -/
theorem adjPair_subset_iterate_convPerm_iff_exists_walk {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : Fin (n - 1)) {m : ℕ} (hm : 1 ≤ m) :
    adjPair j ⊆ (convPerm σ)^[m] (adjPair i) ↔
      ∃ w : Fin (m + 1) → Fin (n - 1),
        w 0 = i ∧ w (Fin.last m) = j ∧ IsPermGraphWalk σ m w := by
  induction m, hm using Nat.le_induction generalizing j with
  | base =>
    rw [Function.iterate_one, ← permGraphAdj_iff]
    refine ⟨fun hadj ↦ ⟨fun t ↦ if t.1 = 0 then i else j, rfl, by simp, fun t ↦ ?_⟩, ?_⟩
    · fin_cases t; simpa using hadj
    · rintro ⟨w, hw0, hw1, hwalk⟩
      have h0 := hwalk 0; change PermGraphAdj σ (w 0) (w (Fin.last 1)) at h0; rwa [hw0, hw1] at h0
  | succ m hm ih =>
    constructor
    · intro hsub; rcases iterate_convPerm_adjPair_eq_Icc σ i m with ⟨u, v, _, heq⟩
      rw [Function.iterate_succ_apply', heq] at hsub
      rcases exists_adjPair_subset_Icc_of_adjPair_subset_convPerm hsub with ⟨j', hj'sub, hadj⟩
      rw [← heq] at hj'sub; rcases (ih j').mp hj'sub with ⟨w, hw0, hwm, hwalk⟩
      let w' : Fin (m + 2) → Fin (n - 1) := fun t ↦ if ht : t.1 < m + 1 then w ⟨t.1, ht⟩ else j
      refine ⟨w', by simp [w', hw0], by simp [w'], fun t ↦ ?_⟩
      simp only [w', Fin.val_castSucc, Fin.val_succ]
      by_cases ht : t.1 < m
      · rw [dite_eq_left (by omega), dite_eq_left (by omega)]; exact hwalk ⟨t.1, ht⟩
      · have hlast : (⟨t.1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp; omega
        rw [dite_eq_left (by omega), dite_eq_right (by omega), hlast, hwm]; exact hadj
    · rintro ⟨w, hw0, hw_last, hwalk⟩
      have hw₀_sub : adjPair (w (Fin.last m).castSucc) ⊆ (convPerm σ)^[m] (adjPair i) :=
        (ih (w (Fin.last m).castSucc)).mpr
          ⟨fun t ↦ w t.castSucc, hw0, rfl, fun t ↦ hwalk t.castSucc⟩
      have hadj : PermGraphAdj σ (w (Fin.last m).castSucc) j := hw_last ▸ hwalk (Fin.last m)
      rw [permGraphAdj_iff] at hadj; rw [Function.iterate_succ_apply']
      exact hadj.trans (convStep_mono hw₀_sub)

/-- Directed-graph closed-walk characterization of `charNumber`: `charNumber σ i = m` if and
only if there exists a closed directed walk of length $m \ge 1$ at $i$ in `PermGraphAdj σ`, and
no strictly shorter closed directed walk exists at $i$. -/
theorem charNumber_eq_iff_min_closedWalk {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    (m : ℕ) :
    charNumber σ i = m ↔
      (∃ w : Fin (m + 1) → Fin (n - 1), IsPermGraphClosedWalk σ i m w) ∧
        ∀ l < m, ¬ ∃ w : Fin (l + 1) → Fin (n - 1), IsPermGraphClosedWalk σ i l w := by
  have hex_iff : ∀ k : ℕ, (1 ≤ k ∧ adjPair i ⊆ (convPerm σ)^[k] (adjPair i)) ↔
      ∃ w : Fin (k + 1) → Fin (n - 1), IsPermGraphClosedWalk σ i k w := fun k ↦
    ⟨fun ⟨hk1, hsub⟩ ↦ let ⟨w, hw0, hwk, hwalk⟩ :=
        (adjPair_subset_iterate_convPerm_iff_exists_walk σ i i hk1).mp hsub
      ⟨w, hk1, hw0, hwk, hwalk⟩,
     fun ⟨w, hk1, hw0, hwk, hwalk⟩ ↦ ⟨hk1,
      (adjPair_subset_iterate_convPerm_iff_exists_walk σ i i hk1).mpr ⟨w, hw0, hwk, hwalk⟩⟩⟩
  rw [charNumber_eq_iff]
  exact ⟨fun ⟨hm1, hsub, hmin⟩ ↦ ⟨(hex_iff m).mp ⟨hm1, hsub⟩,
      fun l hlm ⟨w, hw⟩ ↦ hmin l hw.1 hlm ((hex_iff l).mpr ⟨w, hw⟩).2⟩,
    fun ⟨hm, hmin⟩ ↦ let ⟨hm1, hsub⟩ := (hex_iff m).mpr hm
      ⟨hm1, hsub, fun l hl1 hlm hsub_l ↦ hmin l hlm ((hex_iff l).mp ⟨hl1, hsub_l⟩)⟩⟩

private lemma splice_closedWalk {n m : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    {w : Fin (m + 1) → Fin (n - 1)} (hw : IsPermGraphClosedWalk σ i m w)
    (hninj : ¬ Function.Injective (fun t : Fin m ↦ w t.castSucc)) :
    ∃ m' < m, ∃ w' : Fin (m' + 1) → Fin (n - 1), IsPermGraphClosedWalk σ i m' w' := by
  rw [Function.Injective] at hninj; push Not at hninj; rcases hninj with ⟨p, q, hpq, hne⟩
  wlog hlt : p < q generalizing p q
  · exact this q p hpq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hqm : q.1 < m := q.isLt; have hpm : p.1 < m := p.isLt
  have hpq_lt : p.1 < q.1 := Fin.lt_def.mp hlt
  let d := q.1 - p.1; let m' := m - d; have hm' : m' + d = m := by dsimp [m', d]; omega
  let w' : Fin (m' + 1) → Fin (n - 1) := fun t ↦
    if ht : t.1 ≤ p.1 then w ⟨t.1, by have := t.isLt; omega⟩
    else w ⟨t.1 + d, by have := t.isLt; omega⟩
  refine ⟨m', by omega, w', by omega, by simp [w', hw.2.1], ?_, fun t ↦ ?_⟩
  · simp only [w', Fin.val_last]; rw [dite_eq_right (by omega : ¬ m' ≤ p.1)]
    exact (by ext; simp [hm'] : (⟨m' + d, by omega⟩ : Fin (m + 1)) = Fin.last m) ▸ hw.2.2.1
  · simp only [w', Fin.val_castSucc, Fin.val_succ]
    by_cases h1 : t.1 + 1 ≤ p.1
    · rw [dite_eq_left (by omega), dite_eq_left h1]; exact hw.2.2.2 ⟨t.1, by omega⟩
    · by_cases h0 : t.1 ≤ p.1
      · rw [dite_eq_left h0, dite_eq_right h1,
          show (⟨t.1, by omega⟩ : Fin (m + 1)) = p.castSucc from
            Fin.ext (by change t.1 = p.1; omega),
          hpq, show (⟨t.1 + 1 + d, by omega⟩ : Fin (m + 1)) = q.succ from
            Fin.ext (by change t.1 + 1 + d = q.1 + 1; omega)]
        exact hw.2.2.2 q
      · rw [dite_eq_right h0, dite_eq_right h1]
        convert hw.2.2.2 ⟨t.1 + d, by omega⟩ using 2
        · ext; rfl
        · ext; change t.1 + 1 + d = t.1 + d + 1; omega

/-- Directed-graph simple-cycle characterization of `charNumber`: `charNumber σ i = m` if and
only if there exists a simple directed cycle of length $m \ge 1$ at $i$ in `PermGraphAdj σ`, and
no strictly shorter simple directed cycle exists at $i$. -/
theorem charNumber_eq_iff_min_simpleCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    (m : ℕ) :
    charNumber σ i = m ↔
      (∃ w : Fin (m + 1) → Fin (n - 1), IsPermGraphSimpleCycle σ i m w) ∧
        ∀ l < m, ¬ ∃ w : Fin (l + 1) → Fin (n - 1), IsPermGraphSimpleCycle σ i l w := by
  have hchar_simple : ∀ k, charNumber σ i = k →
      (∃ w : Fin (k + 1) → Fin (n - 1), IsPermGraphSimpleCycle σ i k w) ∧
        ∀ l < k, ¬ ∃ w : Fin (l + 1) → Fin (n - 1), IsPermGraphSimpleCycle σ i l w := fun k hk ↦ by
    rcases (charNumber_eq_iff_min_closedWalk σ i k).mp hk with ⟨⟨w, hw⟩, hmin⟩
    refine ⟨⟨w, hw, ?_⟩, fun l hlk ⟨wl, hwl⟩ ↦ hmin l hlk ⟨wl, hwl.1⟩⟩
    by_contra hninj; rcases splice_closedWalk hw hninj with ⟨m', hm', w', hw'⟩
    exact hmin m' hm' ⟨w', hw'⟩
  refine ⟨hchar_simple m, fun ⟨⟨w, hw⟩, hmin⟩ ↦ ?_⟩; set c := charNumber σ i
  have hle : c ≤ m := by
    by_contra hnot
    exact ((charNumber_eq_iff_min_closedWalk σ i c).mp rfl).2 m (not_le.mp hnot) ⟨w, hw.1⟩
  rcases hchar_simple c rfl with ⟨⟨wc, hwc⟩, _⟩
  by_contra hne; exact hmin c (lt_of_le_of_ne hle hne) ⟨wc, hwc⟩

/-! ### 3. Equivalence of the characteristic sequence and discrete covering conjectures -/

private noncomputable def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)
private lemma clamp01_continuous : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma clamp01_of_nonpos {u : ℝ} (hu : u ≤ 0) : clamp01 u = 0 := by
  simp [clamp01, hu, min_eq_right (hu.trans zero_le_one)]
private lemma clamp01_of_one_le {u : ℝ} (hu : 1 ≤ u) : clamp01 u = 1 := by
  simp [clamp01, min_eq_left hu]
private lemma clamp01_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : clamp01 u = u := by
  simp [clamp01, min_eq_right hu1, max_eq_right hu0]

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def plExt {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (x : ℝ) : ℝ :=
  ((σ ⟨0, hn⟩).1 : ℝ) + ∑ t : Fin (n - 1),
    (((σ ⟨t.1 + 1, by omega⟩).1 : ℝ) - ((σ ⟨t.1, by omega⟩).1 : ℝ)) * clamp01 (x - t.1)

private lemma plExt_continuous {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Continuous (plExt hn σ) := continuous_const.add (continuous_sum_finset Finset.univ _ fun _ _ ↦
  continuous_const.mul (clamp01_continuous.comp (continuous_id.sub continuous_const)))

private lemma plExt_step_diff {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (t : Fin (n - 1))
    {x : ℝ} (hx0 : (t.1 : ℝ) ≤ x) (hx1 : x ≤ t.1 + 1) :
    plExt hn σ x - plExt hn σ (t.1 : ℝ) =
      (((σ ⟨t.1 + 1, by omega⟩).1 : ℝ) - ((σ ⟨t.1, by omega⟩).1 : ℝ)) * (x - t.1) := by
  simp only [plExt, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  have hother : ∀ s ∈ (Finset.univ : Finset (Fin (n - 1))), s ≠ t →
      (((σ ⟨s.1 + 1, by omega⟩).1 : ℝ) - ((σ ⟨s.1, by omega⟩).1 : ℝ)) *
        (clamp01 (x - s.1) - clamp01 ((t.1 : ℝ) - s.1)) = 0 := fun s _ hs ↦ by
    rcases lt_or_gt_of_ne (fun heq ↦ hs (Fin.ext heq)) with hlt | hgt
    · have hs1 : (s.1 : ℝ) + 1 ≤ t.1 := by exact_mod_cast hlt
      rw [clamp01_of_one_le (by linarith), clamp01_of_one_le (by linarith), sub_self, mul_zero]
    · have hs1 : (t.1 : ℝ) + 1 ≤ s.1 := by exact_mod_cast hgt
      rw [clamp01_of_nonpos (by linarith), clamp01_of_nonpos (by linarith), sub_self, mul_zero]
  rw [Finset.sum_eq_single t hother (by simp),
    clamp01_of_mem_Icc (by linarith) (by linarith), clamp01_of_nonpos (by simp), sub_zero]

private lemma plExt_nat {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    plExt hn σ (k : ℝ) = ((σ ⟨k, hk⟩).1 : ℝ) := by
  induction k with
  | zero => dsimp [plExt]; rw [Finset.sum_eq_zero (fun t _ ↦ by
      rw [clamp01_of_nonpos (by simp), mul_zero]), add_zero]
  | succ k ih =>
    have hdiff := plExt_step_diff hn σ ⟨k, by omega⟩
      (by push_cast; linarith : ((k : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
      (by push_cast; linarith : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1)
    have ihk := ih (by omega); dsimp at hdiff; push_cast at hdiff ⊢; linarith

private lemma plExt_eq_on_Icc {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (t : Fin (n - 1))
    {x : ℝ} (hx0 : (t.1 : ℝ) ≤ x) (hx1 : x ≤ t.1 + 1) :
    plExt hn σ x = (1 - (x - t.1)) * ((σ ⟨t.1, by omega⟩).1 : ℝ) +
      (x - t.1) * ((σ ⟨t.1 + 1, by omega⟩).1 : ℝ) := by
  have hdiff := plExt_step_diff hn σ t hx0 hx1
  rw [plExt_nat hn σ (by omega : t.1 < n)] at hdiff; linarith

private lemma plExt_mem_Icc {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (x : ℝ) :
    plExt (by omega) σ x ∈ Set.Icc (0 : ℝ) ((n - 1 : ℕ) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  by_cases hx0 : x ≤ 0
  · dsimp [plExt]; rw [Finset.sum_eq_zero (fun t _ ↦ by
      rw [clamp01_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) t.1]), mul_zero]), add_zero]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (by omega : (σ ⟨0, hn1⟩).1 ≤ n - 1)⟩
  · push Not at hx0; by_cases hxn : ((n - 1 : ℕ) : ℝ) ≤ x
    · have heq : plExt hn1 σ x = plExt hn1 σ ((n - 1 : ℕ) : ℝ) := by
        simp only [plExt]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
        have ht : (t.1 : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast t.isLt
        rw [clamp01_of_one_le (by linarith), clamp01_of_one_le (by linarith)]
      rw [heq, plExt_nat hn1 σ (by omega)]
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast (by omega : (σ ⟨n - 1, by omega⟩).1 ≤ n - 1)⟩
    · push Not at hxn; let t : Fin (n - 1) := ⟨Nat.floor x, Nat.floor_lt hx0.le |>.mpr hxn⟩
      rw [plExt_eq_on_Icc hn1 σ t (Nat.floor_le hx0.le) (Nat.lt_floor_add_one x).le]
      have hθ0 : 0 ≤ x - t.1 := by dsimp [t]; linarith [Nat.floor_le hx0.le]
      have hθ1 : x - t.1 ≤ 1 := by dsimp [t]; linarith [(Nat.lt_floor_add_one x).le]
      have ha1 : ((σ ⟨t.1, by omega⟩).1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (σ ⟨t.1, by omega⟩).1 ≤ n - 1)
      have hb1 : ((σ ⟨t.1 + 1, by omega⟩).1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (σ ⟨t.1 + 1, by omega⟩).1 ≤ n - 1)
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (σ ⟨t.1, by omega⟩).1,
          Nat.cast_nonneg (α := ℝ) (σ ⟨t.1 + 1, by omega⟩).1], by nlinarith⟩

private lemma iterate_convPerm_nonempty {n : ℕ} (σ : Equiv.Perm (Fin n)) {B : Finset (Fin n)}
    (hB : B.Nonempty) (m : ℕ) : ((convPerm σ)^[m] B).Nonempty := by
  induction m with | zero => exact hB | succ m ih =>
    rw [Function.iterate_succ_apply', convPerm_eq_discreteHull_image, nonempty_discreteHull_iff]
    exact ih.image σ

private lemma plExt_Icc_convPerm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    {B : Finset (Fin n)} (hB : B.Nonempty) :
    Set.Icc ((((convPerm σ B).min' (iterate_convPerm_nonempty σ hB 1)).1 : ℕ) : ℝ)
      ((((convPerm σ B).max' (iterate_convPerm_nonempty σ hB 1)).1 : ℕ) : ℝ) ⊆
      plExt hn σ '' Set.Icc ((B.min' hB).1 : ℝ) ((B.max' hB).1 : ℝ) := by
  have hne : (convPerm σ B).Nonempty := by
    rw [convPerm_eq_discreteHull_image, nonempty_discreteHull_iff]; exact hB.image σ
  have hm1 : (convPerm σ B).min' hne ∈ discreteHull (B.image σ) :=
    convPerm_eq_discreteHull_image σ B ▸ Finset.min'_mem _ hne
  have hm2 : (convPerm σ B).max' hne ∈ discreteHull (B.image σ) :=
    convPerm_eq_discreteHull_image σ B ▸ Finset.max'_mem _ hne
  rw [mem_discreteHull_iff] at hm1 hm2
  rcases hm1 with ⟨sa, hsa, _, _, hsal, _⟩; rcases Finset.mem_image.mp hsa with ⟨a, ha, rfl⟩
  rcases hm2 with ⟨_, _, sb, hsb, _, hhsb⟩; rcases Finset.mem_image.mp hsb with ⟨b, hb, rfl⟩
  have hv1 : (((convPerm σ B).min' (iterate_convPerm_nonempty σ hB 1)).1 : ℝ) = (σ a).1 := by
    congr 1; exact congrArg Fin.val (le_antisymm (Finset.min'_le _ _ (by
      rw [convPerm_eq_discreteHull_image]
      exact subset_discreteHull _ (Finset.mem_image_of_mem σ ha))) hsal)
  have hv2 : (((convPerm σ B).max' (iterate_convPerm_nonempty σ hB 1)).1 : ℝ) = (σ b).1 := by
    congr 1; exact congrArg Fin.val (le_antisymm hhsb (Finset.le_max' _ _ (by
      rw [convPerm_eq_discreteHull_image]
      exact subset_discreteHull _ (Finset.mem_image_of_mem σ hb))))
  rw [hv1, hv2]
  have ha_icc : (a.1 : ℝ) ∈ Set.Icc ((B.min' hB).1 : ℝ) ((B.max' hB).1 : ℝ) :=
    ⟨by exact_mod_cast B.min'_le a ha, by exact_mod_cast B.le_max' a ha⟩
  have hb_icc : (b.1 : ℝ) ∈ Set.Icc ((B.min' hB).1 : ℝ) ((B.max' hB).1 : ℝ) :=
    ⟨by exact_mod_cast B.min'_le b hb, by exact_mod_cast B.le_max' b hb⟩
  have hcont : ContinuousOn (plExt hn σ) Set.univ := (plExt_continuous hn σ).continuousOn
  rcases le_total a b with hab | hba
  · have hivt := intermediate_value_Icc (by exact_mod_cast hab : (a.1 : ℝ) ≤ b.1)
      (hcont.mono (Set.subset_univ _))
    rw [plExt_nat hn σ a.isLt, plExt_nat hn σ b.isLt] at hivt
    exact hivt.trans (Set.image_mono (Set.Icc_subset_Icc ha_icc.1 hb_icc.2))
  · have hivt := intermediate_value_Icc' (by exact_mod_cast hba : (b.1 : ℝ) ≤ a.1)
      (hcont.mono (Set.subset_univ _))
    rw [plExt_nat hn σ a.isLt, plExt_nat hn σ b.isLt] at hivt
    exact hivt.trans (Set.image_mono (Set.Icc_subset_Icc hb_icc.1 ha_icc.2))

private lemma iterate_plExt_Icc_convPerm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    {B : Finset (Fin n)} (hB : B.Nonempty) (m : ℕ) :
    Set.Icc ((((convPerm σ)^[m] B).min' (iterate_convPerm_nonempty σ hB m)).1 : ℝ)
      ((((convPerm σ)^[m] B).max' (iterate_convPerm_nonempty σ hB m)).1 : ℝ) ⊆
      (plExt hn σ)^[m] '' Set.Icc ((B.min' hB).1 : ℝ) ((B.max' hB).1 : ℝ) := by
  induction m with | zero => simp | succ m ih =>
    rw [show (plExt hn σ)^[m + 1] '' Set.Icc ((B.min' hB).1 : ℝ) ((B.max' hB).1 : ℝ) =
      plExt hn σ '' ((plExt hn σ)^[m] '' Set.Icc ((B.min' hB).1 : ℝ) ((B.max' hB).1 : ℝ)) by
        rw [Function.iterate_succ']; exact Set.image_comp _ _ _]
    have hstep := plExt_Icc_convPerm hn σ (iterate_convPerm_nonempty σ hB m)
    have hmin_eq : (((convPerm σ)^[m + 1] B).min' (iterate_convPerm_nonempty σ hB (m + 1))).1 =
        ((convPerm σ ((convPerm σ)^[m] B)).min'
          (iterate_convPerm_nonempty σ (iterate_convPerm_nonempty σ hB m) 1)).1 := by
      congr 2; exact Function.iterate_succ_apply' _ _ _
    have hmax_eq : (((convPerm σ)^[m + 1] B).max' (iterate_convPerm_nonempty σ hB (m + 1))).1 =
        ((convPerm σ ((convPerm σ)^[m] B)).max'
          (iterate_convPerm_nonempty σ (iterate_convPerm_nonempty σ hB m) 1)).1 := by
      congr 2; exact Function.iterate_succ_apply' _ _ _
    rw [hmin_eq, hmax_eq]; exact hstep.trans (Set.image_mono ih)

private lemma exists_charNumber_eq_one {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : IsTransitivePerm σ) : ∃ i : Fin (n - 1), charNumber σ i = 1 := by
  let T := Finset.univ.filter (fun x : Fin n ↦ (σ x).1 < x.1)
  have hlast_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hlt := (σ ⟨n - 1, by omega⟩).isLt
    have hne : (σ ⟨n - 1, by omega⟩).1 ≠ n - 1 := fun h ↦
      hσ.iterate_ne_self (l := 1) le_rfl hn (Fin.ext h)
    dsimp; omega⟩
  let x₀ := T.min' ⟨_, hlast_mem⟩
  have hx₀_lt : (σ x₀).1 < x₀.1 := (Finset.mem_filter.mp (T.min'_mem ⟨_, hlast_mem⟩)).2
  let i : Fin (n - 1) := ⟨x₀.1 - 1, by omega⟩
  have hi_ge : i.1 + 1 ≤ (σ ⟨i.1, by omega⟩).1 := by
    have hle : i.1 ≤ (σ ⟨i.1, by omega⟩).1 := by
      by_contra hnot
      have hmem : (⟨i.1, by omega⟩ : Fin n) ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp; omega⟩
      have := Fin.le_def.mp (T.min'_le _ hmem); dsimp [i] at this; omega
    have hne : (σ ⟨i.1, by omega⟩).1 ≠ i.1 := fun h ↦
      hσ.iterate_ne_self (l := 1) le_rfl hn (Fin.ext h)
    omega
  have hx₀_eq : (⟨i.1 + 1, by omega⟩ : Fin n) = x₀ := by ext; dsimp [i]; omega
  have hx₀_le : (σ x₀).1 ≤ i.1 := by dsimp [i]; omega
  refine ⟨i, (charNumber_eq_iff).mpr ⟨le_rfl, ?_, fun l hl1 hlt ↦ by omega⟩⟩
  rw [Function.iterate_one, convPerm_eq_discreteHull_image]; intro x hx
  rw [mem_adjPair_iff] at hx; rw [mem_discreteHull_iff]
  refine ⟨σ x₀, Finset.mem_image_of_mem σ (hx₀_eq ▸ mem_adjPair_iff.mpr (Or.inr rfl)),
    σ ⟨i.1, by omega⟩, Finset.mem_image_of_mem σ (mem_adjPair_iff.mpr (Or.inl rfl)), ?_, ?_⟩ <;>
    (rcases hx with rfl | rfl <;> exact Fin.le_def.mpr (by dsimp; omega))

private lemma permGraphAdj_of_plExt_Ioo {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    {t t' : Fin (n - 1)} {y : ℝ} (hy : y ∈ Set.Ioo (t.1 : ℝ) (t.1 + 1))
    (hfy : plExt hn σ y ∈ Set.Ioo (t'.1 : ℝ) (t'.1 + 1)) : PermGraphAdj σ t t' := by
  rw [plExt_eq_on_Icc hn σ t hy.1.le hy.2.le] at hfy
  have hθ0 : 0 < y - t.1 := sub_pos.mpr hy.1; have hθ1 : 0 < 1 - (y - t.1) := by linarith [hy.2]
  let a := (σ ⟨t.1, by omega⟩).1; let b := (σ ⟨t.1 + 1, by omega⟩).1
  have hab_ne : a ≠ b := fun heq ↦ by
    have : t.1 = t.1 + 1 := congrArg Fin.val (σ.injective (Fin.ext heq)); omega
  have hmin_lt : ((min a b : ℕ) : ℝ) < (1 - (y - t.1)) * a + (y - t.1) * b := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · rw [min_eq_left hlt.le]; nlinarith [(by exact_mod_cast hlt : (a : ℝ) < b)]
    · rw [min_eq_right hgt.le]; nlinarith [(by exact_mod_cast hgt : (b : ℝ) < a)]
  have hlt_max : (1 - (y - t.1)) * a + (y - t.1) * b < ((max a b : ℕ) : ℝ) := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · rw [max_eq_right hlt.le]; nlinarith [(by exact_mod_cast hlt : (a : ℝ) < b)]
    · rw [max_eq_left hgt.le]; nlinarith [(by exact_mod_cast hgt : (b : ℝ) < a)]
  have ha_le : min a b ≤ t'.1 :=
    Nat.lt_succ_iff.mp (by exact_mod_cast hmin_lt.trans hfy.2 : min a b < t'.1 + 1)
  have hb_ge : t'.1 + 1 ≤ max a b :=
    Nat.succ_le_of_lt (by exact_mod_cast hfy.1.trans hlt_max : t'.1 < max a b)
  rw [permGraphAdj_iff, convPerm_eq_discreteHull_image]; intro x hx
  rw [mem_adjPair_iff] at hx; rw [mem_discreteHull_iff]
  rcases le_total a b with hle | hge
  · rw [min_eq_left hle] at ha_le; rw [max_eq_right hle] at hb_ge
    refine ⟨σ ⟨t.1, by omega⟩, Finset.mem_image_of_mem σ (mem_adjPair_iff.mpr (Or.inl rfl)),
      σ ⟨t.1 + 1, by omega⟩, Finset.mem_image_of_mem σ (mem_adjPair_iff.mpr (Or.inr rfl)),
      ?_, ?_⟩ <;> (rcases hx with rfl | rfl <;> exact Fin.le_def.mpr (by dsimp; omega))
  · rw [min_eq_right hge] at ha_le; rw [max_eq_left hge] at hb_ge
    refine ⟨σ ⟨t.1 + 1, by omega⟩, Finset.mem_image_of_mem σ (mem_adjPair_iff.mpr (Or.inr rfl)),
      σ ⟨t.1, by omega⟩, Finset.mem_image_of_mem σ (mem_adjPair_iff.mpr (Or.inl rfl)),
      ?_, ?_⟩ <;> (rcases hx with rfl | rfl <;> exact Fin.le_def.mpr (by dsimp; omega))

private lemma characteristicSequenceConjecture_of_discreteCoveringConjecture
    (hdisc : DiscreteCoveringConjecture) : CharacteristicSequenceConjecture := by
  rw [characteristicSequenceConjecture_iff]; intro n hn σ hσ idx
  by_cases hn2 : n < 2
  · exact absurd idx.isLt (by omega)
  have hn2' : 2 ≤ n := by omega
  by_contra hnot
  let U := Finset.univ.filter (fun i : Fin (n - 1) ↦ i.1 + 2 ≤ charSeq σ i)
  have hU_ne : U.Nonempty := ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  let k₀ := U.min' hU_ne
  have hk₀_ge : k₀.1 + 2 ≤ charSeq σ k₀ := (Finset.mem_filter.mp (U.min'_mem hU_ne)).2
  have hk₀_pos : 1 ≤ k₀.1 := by
    by_contra h0; rcases exists_charNumber_eq_one hn2' hσ with ⟨i₁, hi₁⟩
    have hseq0 := (charSeq_le_iff_card_le σ ⟨0, by omega⟩ 1).mpr
      (Finset.one_le_card.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁.le⟩⟩)
    rw [(Fin.ext (by dsimp; omega) : k₀ = ⟨0, by omega⟩)] at hk₀_ge; omega
  let k := k₀.1 + 1; have hkn : k ≤ n - 1 := by omega
  let S := Finset.univ.filter (fun i : Fin (n - 1) ↦ charNumber σ i ≤ k)
  have hS_lt : S.card < k := by
    by_contra hge; have hle : k₀.1 + 1 ≤ S.card := by dsimp [k] at hge; omega
    have hseq_le := (charSeq_le_iff_card_le σ k₀ k).mpr hle; dsimp [k] at hseq_le; omega
  have hS_ge : k - 1 ≤ S.card := by
    let kprev : Fin (n - 1) := ⟨k₀.1 - 1, by omega⟩
    have hprev_le : charSeq σ kprev ≤ k := by
      by_contra hnot'
      have hle := Fin.le_def.mp (U.min'_le kprev (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have : kprev.1 = k₀.1 - 1 := rfl; omega⟩))
      dsimp [kprev] at hle; omega
    exact (by dsimp [kprev, k]; omega : kprev.1 + 1 = k - 1) ▸
      (charSeq_le_iff_card_le σ kprev k).mp hprev_le
  let eS : Fin (k - 1) ≃o S := S.orderIsoOfFin (by omega)
  let b : Fin (k + 1) → ℕ := fun m ↦
    if hm0 : m.1 = 0 then 0 else if hmk : m.1 < k then (eS ⟨m.1 - 1, by omega⟩).1.1 + 1 else n
  have hb_mono : StrictMono b := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    dsimp [b]; have hsucc : j.succ.1 = j.1 + 1 := Fin.val_succ j
    have hcast : j.castSucc.1 = j.1 := rfl; split_ifs <;> try omega
    exact Nat.succ_lt_succ (eS.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
  let P := partitionOfBounds (n := n) b
  have hsurj : IsDiscreteSurjective (fun x : Fin n ↦ {σ x}) :=
    isDiscreteSurjective_iff.mpr fun y ↦ ⟨σ.symm y, by simp⟩
  rcases (discreteCoveringConjecture_iff.mp hdisc) hn (by omega : 1 ≤ k) _ P hsurj
      (isContiguousPartition_partitionOfBounds hb_mono (by simp [b])
        (by simp [b, show k ≠ 0 by omega])) with
    ⟨j, r, hr, s, hs, l, hl1, hlk, hsub⟩
  change {r, s} ⊆ (convPerm σ)^[l] {r, s} at hsub
  have hrs_ne : r ≠ s := fun heq ↦ by
    subst heq; rw [Finset.pair_eq_singleton, iterate_convPerm_singleton,
      Finset.singleton_subset_singleton] at hsub
    exact hσ.iterate_ne_self hl1 (by omega : l < n) hsub.symm
  wlog hrs_lt : r < s generalizing r s
  · exact this s hs r hr (Finset.pair_comm r s ▸ hsub) hrs_ne.symm
      (lt_of_le_of_ne (not_lt.mp hrs_lt) hrs_ne.symm)
  have hS_avoid : ∀ t : Fin (n - 1), r.1 ≤ t.1 → t.1 + 1 ≤ s.1 → t ∉ S := fun t hrt hts htS ↦ by
    let c := eS.symm ⟨t, htS⟩
    have hc_val : b ⟨c.1 + 1, by omega⟩ = t.1 + 1 := by
      dsimp [b]; rw [ite_eq_left (by omega)]
      have heS_c : (eS c).1 = t := congrArg Subtype.val (eS.apply_symm_apply ⟨t, htS⟩)
      simp [heS_c]
    rw [mem_partitionOfBounds_iff] at hr hs
    have hj1 := Fin.lt_def.mp (hb_mono.lt_iff_lt.mp
      (by omega : b j.castSucc < b ⟨c.1 + 1, by omega⟩))
    have hj2 := Fin.lt_def.mp (hb_mono.lt_iff_lt.mp
      (by omega : b ⟨c.1 + 1, by omega⟩ < b j.succ))
    rw [Fin.val_castSucc] at hj1; rw [Fin.val_succ] at hj2; omega
  have hrs_ne_set : ({r, s} : Finset (Fin n)).Nonempty := ⟨r, Finset.mem_insert_self _ _⟩
  have hIcc_sub :
      Set.Icc (r.1 : ℝ) (s.1 : ℝ) ⊆ (plExt hn σ)^[l] '' Set.Icc (r.1 : ℝ) (s.1 : ℝ) := by
    have hmin_sub : ((((convPerm σ)^[l] {r, s}).min'
        (iterate_convPerm_nonempty σ hrs_ne_set l)).1 : ℝ) ≤ r.1 := by
      exact_mod_cast Finset.min'_le _ r (hsub (Finset.mem_insert_self _ _))
    have hmax_sub : (s.1 : ℝ) ≤ ((((convPerm σ)^[l] {r, s}).max'
        (iterate_convPerm_nonempty σ hrs_ne_set l)).1 : ℝ) := by
      exact_mod_cast Finset.le_max' _ s
        (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self s)))
    have h2 := iterate_plExt_Icc_convPerm hn σ hrs_ne_set l
    rw [le_antisymm (Finset.min'_le _ r (Finset.mem_insert_self _ _))
        (Finset.le_min' _ _ _ fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            [exact le_rfl; exact (Finset.mem_singleton.mp hx) ▸ hrs_lt.le]),
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            [exact hrs_lt.le; exact (Finset.mem_singleton.mp hx) ▸ le_rfl])
        (Finset.le_max' _ s (Finset.mem_insert_of_mem (Finset.mem_singleton_self s)))] at h2
    exact (Set.Icc_subset_Icc hmin_sub hmax_sub).trans h2
  rcases exists_mem_Icc_isFixedPt_of_surjOn (((plExt_continuous hn σ).iterate l).continuousOn)
      (by exact_mod_cast hrs_lt.le) hIcc_sub with ⟨x₀, hx₀_icc, hx₀_fix⟩
  have hnat_iter : ∀ (m : ℕ) (u : Fin n), (plExt hn σ)^[m] (u.1 : ℝ) = ((σ^[m] u).1 : ℝ) := by
    intro m; induction m with | zero => intro u; simp | succ m ih =>
      intro u; rw [Function.iterate_succ_apply', ih u, plExt_nat hn σ (σ^[m] u).isLt,
        Function.iterate_succ_apply']
  have havoid : ∀ m : ℕ, ∀ u : Fin n, (plExt hn σ)^[m] x₀ ≠ (u.1 : ℝ) := fun m u heq ↦ by
    have hfix_m : (plExt hn σ)^[l] ((plExt hn σ)^[m] x₀) = (plExt hn σ)^[m] x₀ := by
      rw [← Function.iterate_add_apply, add_comm l m, Function.iterate_add_apply, hx₀_fix]
    rw [heq, hnat_iter l u] at hfix_m
    exact hσ.iterate_ne_self hl1 (by omega : l < n) (Fin.ext (by exact_mod_cast hfix_m))
  have hmem_Ioo : ∀ m : ℕ, ∃ t : Fin (n - 1),
      (plExt hn σ)^[m] x₀ ∈ Set.Ioo (t.1 : ℝ) (t.1 + 1) := fun m ↦ by
    have hy_icc : (plExt hn σ)^[m] x₀ ∈ Set.Icc (0 : ℝ) ((n - 1 : ℕ) : ℝ) := by
      cases m with
      | zero => exact ⟨(by exact_mod_cast Nat.zero_le r.1 : (0 : ℝ) ≤ r.1).trans hx₀_icc.1,
          hx₀_icc.2.trans (by exact_mod_cast (by omega : s.1 ≤ n - 1))⟩
      | succ m => rw [Function.iterate_succ_apply']; exact plExt_mem_Icc hn2' σ _
    let k_fl := Nat.floor ((plExt hn σ)^[m] x₀)
    have hk_fl : k_fl < n - 1 := (Nat.floor_lt hy_icc.1).mpr
      (lt_of_le_of_ne hy_icc.2 (havoid m ⟨n - 1, by omega⟩))
    refine ⟨⟨k_fl, hk_fl⟩, lt_of_le_of_ne (Nat.floor_le hy_icc.1)
      (havoid m ⟨k_fl, by omega⟩).symm, Nat.lt_floor_add_one _⟩
  choose w hw using hmem_Ioo
  have hw_uniq : ∀ {m₁ m₂ : ℕ}, (plExt hn σ)^[m₁] x₀ = (plExt hn σ)^[m₂] x₀ → w m₁ = w m₂ := by
    intro m₁ m₂ heq; have h1 := hw m₁; have h2 := hw m₂; rw [heq] at h1; by_contra hne
    rcases lt_or_gt_of_ne (fun hval ↦ hne (Fin.ext hval)) with hlt | hgt
    · linarith [h1.2, h2.1, (by exact_mod_cast hlt : ((w m₁).1 : ℝ) + 1 ≤ (w m₂).1)]
    · linarith [h1.1, h2.2, (by exact_mod_cast hgt : ((w m₂).1 : ℝ) + 1 ≤ (w m₁).1)]
  let wFin : Fin (l + 1) → Fin (n - 1) := fun m ↦ w m.1
  have hclosed : IsPermGraphClosedWalk σ (w 0) l wFin := ⟨hl1, rfl, hw_uniq hx₀_fix, fun t ↦
    permGraphAdj_of_plExt_Ioo hn σ (hw t.1)
      (by rw [← Function.iterate_succ_apply' (plExt hn σ) t.1 x₀]; exact hw (t.1 + 1))⟩
  have hchar_le : charNumber σ (w 0) ≤ k :=
    (charNumber_le_of_subset hl1 ((adjPair_subset_iterate_convPerm_iff_exists_walk σ (w 0) (w 0)
      hl1).mpr ⟨wFin, hclosed.2.1, hclosed.2.2.1, hclosed.2.2.2⟩)).trans hlk
  have hw0_ge : r.1 ≤ (w 0).1 := by
    have : r.1 < (w 0).1 + 1 := by exact_mod_cast hx₀_icc.1.trans_lt (hw 0).2
    omega
  have hw0_le : (w 0).1 + 1 ≤ s.1 := by
    have : (w 0).1 < s.1 := by exact_mod_cast (hw 0).1.trans_le hx₀_icc.2
    omega
  exact hS_avoid (w 0) hw0_ge hw0_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hchar_le⟩)

/-- The characteristic sequence conjecture is equivalent to the discrete covering conjecture. -/
theorem characteristicSequenceConjecture_iff_discreteCoveringConjecture :
    CharacteristicSequenceConjecture ↔ DiscreteCoveringConjecture :=
  ⟨discreteCoveringConjecture_of_characteristicSequenceConjecture,
    characteristicSequenceConjecture_of_discreteCoveringConjecture⟩

/-! ### 4. Sharpness remarks -/

/-- For the non-transitive transposition `Equiv.swap (0 : Fin 3) 2`, both characteristic numbers
equal $2$ and `charSeq` starts at $2 > 1$, showing that transitivity cannot be omitted. -/
theorem remark36_swapZeroTwo :
    ¬ IsTransitivePerm (Equiv.swap (0 : Fin 3) 2) ∧
      charNumber (Equiv.swap (0 : Fin 3) 2) 0 = 2 ∧
      charNumber (Equiv.swap (0 : Fin 3) 2) 1 = 2 ∧
      charSeq (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2
  have hnot_trans : ¬ IsTransitivePerm τ := fun hτ ↦ by
    rcases (isTransitivePerm_iff.mp hτ) 1 0 with ⟨m, hm⟩
    have hfix : ∀ k : ℕ, (τ^[k]) 1 = 1 := fun k ↦ by
      induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih]; decide
    rw [hfix m] at hm; exact absurd hm (by decide)
  have hc : ∀ i : Fin 2, charNumber τ i = 2 := fun i ↦ (charNumber_eq_iff).mpr
    ⟨by omega, by fin_cases i <;> decide, fun l hl1 hlt ↦ by
      obtain rfl : l = 1 := by omega
      fin_cases i <;> decide⟩
  exact ⟨hnot_trans, hc 0, hc 1, by
    rcases exists_perm_charSeq τ with ⟨π, hπ⟩; simpa [hc (π 0)] using congrFun hπ 0⟩

/-- The transitive $4$-cycle $0 \mapsto 1 \mapsto 3 \mapsto 2 \mapsto 0$ on `Fin 4`
(corresponding to $(1 \to 2 \to 4 \to 3 \to 1)$). -/
def fourCycle36 : Equiv.Perm (Fin 4) := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

/-- For `fourCycle36`, the permutation is transitive with characteristic numbers `(2, 1, 2)`,
whereas replacing step-by-step convex hulls with direct endpoint crossings yields minimal crossing
times `(3, 1, 3)`, whose sorted rearrangement `(1, 3, 3)` exceeds `1 + 1` at index $1$. -/
theorem remark36_fourCycleWithoutHull :
    IsTransitivePerm fourCycle36 ∧
      charNumber fourCycle36 = ![2, 1, 2] ∧
      (∀ i : Fin 3,
        (1 ≤ (![3, 1, 3] : Fin 3 → ℕ) i ∧
          (((fourCycle36^[((![3, 1, 3] : Fin 3 → ℕ) i)] ⟨i.1, by omega⟩).1 : ℤ) - i.1) *
            (((fourCycle36^[((![3, 1, 3] : Fin 3 → ℕ) i)] ⟨i.1 + 1, by omega⟩).1 : ℤ) -
              (i.1 + 1)) < 0) ∧
        ∀ l, 1 ≤ l → l < (![3, 1, 3] : Fin 3 → ℕ) i →
          ¬ ((((fourCycle36^[l] ⟨i.1, by omega⟩).1 : ℤ) - i.1) *
            (((fourCycle36^[l] ⟨i.1 + 1, by omega⟩).1 : ℤ) - (i.1 + 1)) < 0)) ∧
      ((![3, 1, 3] : Fin 3 → ℕ) ∘ Tuple.sort (![3, 1, 3] : Fin 3 → ℕ)) = ![1, 3, 3] ∧
      1 + 1 < (![1, 3, 3] : Fin 3 → ℕ) 1 := by
  have htrans : IsTransitivePerm fourCycle36 := fun x y ↦ by
    fin_cases x <;> fin_cases y <;>
      first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
            | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
  have hchar : charNumber fourCycle36 = ![2, 1, 2] := by
    ext i; fin_cases i
    · refine (charNumber_eq_iff).mpr ⟨by decide, by decide, fun l hl1 hlt ↦ ?_⟩
      change l < 2 at hlt; obtain rfl : l = 1 := (by omega)
      decide
    · exact (charNumber_eq_iff).mpr ⟨by decide, by decide, fun l hl1 hlt ↦ by
        change l < 1 at hlt; omega⟩
    · refine (charNumber_eq_iff).mpr ⟨by decide, by decide, fun l hl1 hlt ↦ ?_⟩
      change l < 2 at hlt; obtain rfl : l = 1 := (by omega)
      decide
  have hcross : ∀ i : Fin 3,
      (1 ≤ (![3, 1, 3] : Fin 3 → ℕ) i ∧
        (((fourCycle36^[((![3, 1, 3] : Fin 3 → ℕ) i)] ⟨i.1, by omega⟩).1 : ℤ) - i.1) *
          (((fourCycle36^[((![3, 1, 3] : Fin 3 → ℕ) i)] ⟨i.1 + 1, by omega⟩).1 : ℤ) -
            (i.1 + 1)) < 0) ∧
      ∀ l, 1 ≤ l → l < (![3, 1, 3] : Fin 3 → ℕ) i →
        ¬ ((((fourCycle36^[l] ⟨i.1, by omega⟩).1 : ℤ) - i.1) *
          (((fourCycle36^[l] ⟨i.1 + 1, by omega⟩).1 : ℤ) - (i.1 + 1)) < 0) := fun i ↦ by
    fin_cases i <;> refine ⟨⟨by decide, by decide⟩, fun l hl1 hlt ↦ ?_⟩
    · change l < 3 at hlt; rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl <;> decide
    · change l < 1 at hlt; omega
    · change l < 3 at hlt; rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl <;> decide
  have hsort : ((![3, 1, 3] : Fin 3 → ℕ) ∘ Tuple.sort (![3, 1, 3] : Fin 3 → ℕ)) = ![1, 3, 3] := by
    have hmono : Monotone ((![3, 1, 3] : Fin 3 → ℕ) ∘ Equiv.swap (0 : Fin 3) 1) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
    rw [Tuple.unique_monotone (Tuple.monotone_sort (![3, 1, 3] : Fin 3 → ℕ)) hmono]
    ext i; fin_cases i <;> rfl
  exact ⟨htrans, hchar, hcross, hsort, by decide⟩

/-! ### 5. Concrete families and small-order verification -/

private lemma finRotate_iterate_val {n : ℕ} (hn : 1 ≤ n) (x : Fin n) (m : ℕ) :
    ((finRotate n)^[m] x).1 = (x.1 + m) % n := by
  induction m with | zero => simp [Nat.mod_eq_of_lt x.isLt] | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ∀ y : Fin n, (finRotate n y).1 = (y.1 + 1) % n := fun y ↦ by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
      rw [coe_finRotate]; split_ifs with h
      · subst h; simp
      · exact (Nat.mod_eq_of_lt (by have := Fin.val_lt_last h; omega : y.1 + 1 < k + 1)).symm
    rw [hstep, ih, Nat.mod_add_mod, add_assoc]

/-- The cyclic rotation `finRotate n` is transitive for every $n \ge 1$. -/
theorem isTransitivePerm_finRotate {n : ℕ} (hn : 1 ≤ n) : IsTransitivePerm (finRotate n) :=
  fun x y ↦ ⟨n - x.1 + y.1, Fin.ext (by
    rw [finRotate_iterate_val hn x, show x.1 + (n - x.1 + y.1) = y.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt])⟩

private lemma finRotate_mk_lt {n k : ℕ} (hk : k < n - 1) :
    finRotate n ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
  ext; rw [← Function.iterate_one (finRotate n), finRotate_iterate_val (by omega)]
  exact Nat.mod_eq_of_lt (by dsimp; omega)

private lemma finRotate_mk_last {n : ℕ} (hn : 1 ≤ n) : finRotate n ⟨n - 1, by omega⟩ = ⟨0, hn⟩ := by
  ext; rw [← Function.iterate_one (finRotate n), finRotate_iterate_val hn]
  dsimp; rw [Nat.sub_add_cancel hn, Nat.mod_self]

private lemma iterate_convPerm_finRotate_lt {n : ℕ} (i : Fin (n - 1)) {m : ℕ}
    (hm : m ≤ n - 1 - i.1 - 1) :
    (convPerm (finRotate n))^[m] (adjPair i) =
      {⟨i.1 + m, by omega⟩, ⟨i.1 + m + 1, by omega⟩} := by
  induction m with | zero => ext x; simp [mem_adjPair_iff] | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega), convPerm_eq_discreteHull_image]
    have h1 := finRotate_mk_lt (n := n) (k := i.1 + m) (by omega)
    have h2 := finRotate_mk_lt (n := n) (k := i.1 + m + 1) (by omega)
    have himg : ({⟨i.1 + m, by omega⟩, ⟨i.1 + m + 1, by omega⟩} : Finset (Fin n)).image
        (finRotate n) = {⟨i.1 + m + 1, by omega⟩, ⟨i.1 + m + 2, by omega⟩} := by
      ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩ <;> [exact Or.inl h1; exact Or.inr h2]
      · rintro (rfl | rfl) <;> [exact ⟨_, Or.inl rfl, h1⟩; exact ⟨_, Or.inr rfl, h2⟩]
    rw [himg]; ext x; rw [mem_discreteHull_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨a, ha, b, hb, hax, hxb⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rw [Fin.le_def] at hax hxb; rw [Fin.ext_iff, Fin.ext_iff]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> dsimp at hax hxb ⊢ <;> omega
    · rcases h with rfl | rfl <;>
        [exact ⟨_, Finset.mem_insert_self _ _, _, Finset.mem_insert_self _ _, le_rfl, le_rfl⟩;
         exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), le_rfl, le_rfl⟩]

/-- Every characteristic number of `finRotate n` ($n \ge 2$) is
`charNumber (finRotate n) i = n - 1 - i`. -/
theorem charNumber_finRotate {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    charNumber (finRotate n) i = n - 1 - i.1 := by
  rw [charNumber_eq_iff]; have hi : i.1 < n - 1 := i.isLt
  refine ⟨by omega, ?_, fun l hl1 hlt hsub ↦ ?_⟩
  · have hprev : (convPerm (finRotate n))^[n - 1 - i.1 - 1] (adjPair i) =
        {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
      rw [iterate_convPerm_finRotate_lt i le_rfl]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [show n - 1 - i.1 = (n - 1 - i.1 - 1) + 1 by omega, Function.iterate_succ_apply',
      hprev, convPerm_eq_discreteHull_image]
    intro x _; rw [mem_discreteHull_iff]
    refine ⟨⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨n - 1, by omega⟩,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), finRotate_mk_last (by omega)⟩,
      ⟨n - 1, by omega⟩, Finset.mem_image.mpr ⟨⟨n - 2, by omega⟩, Finset.mem_insert_self _ _,
        by rw [finRotate_mk_lt (by omega)]; ext; dsimp; omega⟩,
      Fin.le_def.mpr (by dsimp; omega), Fin.le_def.mpr (by dsimp; omega)⟩
  · rw [iterate_convPerm_finRotate_lt i (by omega)] at hsub
    have hmem := hsub (mem_adjPair_iff.mpr (Or.inl rfl))
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem; omega

/-- The characteristic sequence of `finRotate n` ($n \ge 2$) is $1, 2, \dots, n - 1$, i.e.,
`charSeq (finRotate n) i = i + 1` in $0$-indexed `Fin (n - 1)` coordinates. -/
theorem charSeq_finRotate {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    charSeq (finRotate n) i = i.1 + 1 := by
  have hmono : Monotone (charNumber (finRotate n) ∘ (Fin.revPerm : Equiv.Perm (Fin (n - 1)))) :=
    fun a b hab ↦ by simp [charNumber_finRotate hn]; omega
  have happly := congrFun (charSeq_eq_of_monotone_comp Fin.revPerm hmono) i
  simp only [Function.comp_apply, charNumber_finRotate hn, Fin.revPerm_apply, Fin.val_rev] at happly
  have : i.1 < n - 1 := i.isLt; omega

/-- The Štefan permutation on `Fin (2 * n + 1)` corresponding to the cycle
$(1 \to n + 1 \to n + 2 \to n \to n + 3 \to n - 1 \to \dots \to 2n \to 2 \to 2n + 1 \to 1)$. -/
def stefanPerm (n : ℕ) : Equiv.Perm (Fin (2 * n + 1)) where
  toFun x := if hx0 : x.1 = 0 then ⟨n, by omega⟩
    else if hxn : x.1 < n then ⟨2 * n + 1 - x.1, by omega⟩
    else if hxne : x.1 = n then ⟨n + 1, by omega⟩
    else if hx2 : x.1 < 2 * n then ⟨2 * n - x.1, by omega⟩ else ⟨0, by omega⟩
  invFun y := if hy0 : y.1 = 0 then ⟨2 * n, by omega⟩
    else if hyn : y.1 < n then ⟨2 * n - y.1, by omega⟩
    else if hyne : y.1 = n then ⟨0, by omega⟩
    else if hyn1 : y.1 = n + 1 then ⟨n, by omega⟩ else ⟨2 * n + 1 - y.1, by omega⟩
  left_inv x := Fin.ext (by
    dsimp; rcases Nat.lt_trichotomy x.1 n with hlt | heq | hgt
    · by_cases h0 : x.1 = 0 <;> [simp [h0]; (simp [h0, hlt]; split_ifs <;> simp at * <;> omega)]
    · by_cases h0 : x.1 = 0 <;> [simp [h0]; simp [heq, show n ≠ 0 by omega]]
    · by_cases h2 : x.1 < 2 * n
      · simp [show x.1 ≠ 0 by omega, show ¬ x.1 < n by omega, show x.1 ≠ n by omega, h2]
        split_ifs <;> simp at * <;> omega
      · simp [show x.1 ≠ 0 by omega, show ¬ x.1 < n by omega, show x.1 ≠ n by omega, h2]; omega)
  right_inv y := Fin.ext (by
    dsimp; rcases Nat.lt_trichotomy y.1 n with hlt | heq | hgt
    · by_cases h0 : y.1 = 0 <;> (simp [h0, hlt]; split_ifs <;> simp at * <;> omega)
    · by_cases h0 : y.1 = 0 <;>
        [(simp [h0]; split_ifs <;> simp at * <;> omega); simp [heq, show n ≠ 0 by omega]]
    · by_cases h1 : y.1 = n + 1
      · simp [h1]; split_ifs <;> simp at * <;> omega
      · simp [show y.1 ≠ 0 by omega, show ¬ y.1 < n by omega, show y.1 ≠ n by omega, h1]
        split_ifs <;> simp at * <;> omega)

private lemma stefanPerm_val {n : ℕ} (x : Fin (2 * n + 1)) :
    (stefanPerm n x).1 = if x.1 = 0 then n else if x.1 < n then 2 * n + 1 - x.1
      else if x.1 = n then n + 1 else if x.1 < 2 * n then 2 * n - x.1 else 0 := by
  simp only [stefanPerm, Equiv.coe_fn_mk]; split_ifs <;> rfl

private lemma stefanPerm_iterate_even {n : ℕ} (t : ℕ) (ht : t ≤ n) :
    (stefanPerm n)^[2 * t] ⟨n, by omega⟩ = ⟨n - t, by omega⟩ := by
  induction t with | zero => simp | succ t ih =>
    have h1 : (stefanPerm n)^[2 * t + 1] ⟨n, by omega⟩ = ⟨n + 1 + t, by omega⟩ := by
      rw [Function.iterate_succ_apply', ih (by omega)]; ext; rw [stefanPerm_val]; dsimp
      split_ifs <;> omega
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Function.iterate_succ_apply', h1]
    ext; rw [stefanPerm_val]; dsimp; split_ifs <;> omega

private lemma stefanPerm_iterate_odd {n : ℕ} (t : ℕ) (ht : t < n) :
    (stefanPerm n)^[2 * t + 1] ⟨n, by omega⟩ = ⟨n + 1 + t, by omega⟩ := by
  rw [Function.iterate_succ_apply', stefanPerm_iterate_even t (by omega)]
  ext; rw [stefanPerm_val]; dsimp; split_ifs <;> omega

/-- The Štefan permutation `stefanPerm n` is transitive on `Fin (2 * n + 1)` for every $n$. -/
theorem isTransitivePerm_stefanPerm (n : ℕ) : IsTransitivePerm (stefanPerm n) := by
  have hper : (stefanPerm n)^[2 * n + 1] ⟨n, by omega⟩ = ⟨n, by omega⟩ := by
    rw [Function.iterate_succ_apply', stefanPerm_iterate_even n le_rfl]
    ext; rw [stefanPerm_val]; dsimp; split_ifs <;> omega
  have hreach : ∀ y : Fin (2 * n + 1), ∃ k < 2 * n + 1,
      (stefanPerm n)^[k] ⟨n, by omega⟩ = y := fun y ↦ by
    by_cases hy : y.1 ≤ n
    · exact ⟨2 * (n - y.1), by omega,
        by rw [stefanPerm_iterate_even (n - y.1) (by omega)]; ext; dsimp; omega⟩
    · exact ⟨2 * (y.1 - n - 1) + 1, by omega,
        by rw [stefanPerm_iterate_odd (y.1 - n - 1) (by omega)]; ext; dsimp; omega⟩
  intro x y; rcases hreach x with ⟨kx, _, hfx⟩; rcases hreach y with ⟨ky, _, hfy⟩
  exact ⟨(2 * n + 1 - kx) + ky, by
    rw [← hfx, ← Function.iterate_add_apply, show (2 * n + 1 - kx) + ky + kx = ky + (2 * n + 1)
      by omega, Function.iterate_add_apply, hper, hfy]⟩

private lemma permGraphAdj_stefanPerm_iff {n : ℕ} (hn : 1 ≤ n) (i j : Fin (2 * n)) :
    PermGraphAdj (stefanPerm n) i j ↔
      (i.1 = 0 ∧ n ≤ j.1) ∨ (1 ≤ i.1 ∧ i.1 < n ∧ j.1 = 2 * n - i.1) ∨
      (i.1 = n ∧ (j.1 = n - 1 ∨ j.1 = n)) ∨ (n + 1 ≤ i.1 ∧ j.1 = 2 * n - 1 - i.1) := by
  rw [permGraphAdj_iff, convPerm_eq_discreteHull_image]
  have hij : i.1 < 2 * n := i.isLt; have hjj : j.1 < 2 * n := j.isLt
  have hhull : ∀ a b : Fin (2 * n + 1), a ≤ b →
      (adjPair j ⊆ discreteHull {a, b} ↔ a.1 ≤ j.1 ∧ j.1 + 1 ≤ b.1) := fun a b hab ↦
    ⟨fun hsub ↦ by
      rcases mem_discreteHull_iff.mp (hsub (mem_adjPair_iff.mpr (Or.inl rfl))) with
        ⟨u, hu, _, _, hux, _⟩
      rcases mem_discreteHull_iff.mp (hsub (mem_adjPair_iff.mpr (Or.inr rfl))) with
        ⟨_, _, v, hv, _, hxv⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hu hv; rw [Fin.le_def] at hab hux hxv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> dsimp at hux hxv <;> omega,
     fun ⟨haj, hjb⟩ x hx ↦ by
      rw [mem_adjPair_iff] at hx; rw [mem_discreteHull_iff]
      refine ⟨a, Finset.mem_insert_self _ _, b,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_, ?_⟩ <;>
        (rcases hx with rfl | rfl <;> exact Fin.le_def.mpr (by dsimp; omega))⟩
  rw [show (adjPair i).image (stefanPerm n) =
      {stefanPerm n ⟨i.1, by omega⟩, stefanPerm n ⟨i.1 + 1, by omega⟩} by ext z; simp [adjPair_def]]
  have h1val := stefanPerm_val (n := n) ⟨i.1, by omega⟩
  have h2val := stefanPerm_val (n := n) ⟨i.1 + 1, by omega⟩; dsimp at h1val h2val
  by_cases hi0 : i.1 = 0
  · rw [hhull _ _ (Fin.le_def.mpr (by rw [h1val, h2val]; split_ifs <;> omega)), h1val, h2val]
    split_ifs <;> omega
  · rw [Finset.pair_comm, hhull _ _ (Fin.le_def.mpr (by rw [h1val, h2val]; split_ifs <;> omega)),
      h1val, h2val]; split_ifs <;> omega

private def stefanChain {n a : ℕ} (ha : a < n) (t : ℕ) : Fin (2 * n) :=
  if t % 2 = 0 then ⟨a - min t (2 * a) / 2, by omega⟩
  else ⟨2 * n - 1 - (a - 1 - min t (2 * a) / 2), by omega⟩

private lemma stefanPerm_forced_walk {n : ℕ} (hn : 1 ≤ n) {m : ℕ}
    {w : Fin (m + 1) → Fin (2 * n)} (hwalk : IsPermGraphWalk (stefanPerm n) m w)
    (a : ℕ) (ha : a < n) (k : ℕ) (hk : k ≤ m) (hwk : w ⟨k, by omega⟩ = ⟨a, by omega⟩) :
    ∀ t (hkt : k + t ≤ m), t ≤ 2 * a →
      (t % 2 = 0 → (w ⟨k + t, by omega⟩).1 = a - t / 2) ∧
      (t % 2 = 1 → (w ⟨k + t, by omega⟩).1 = 2 * n - a + t / 2) := by
  intro t hkt ht; induction t with
  | zero => exact ⟨fun _ ↦ by simp [hwk], fun h ↦ by omega⟩
  | succ t ih =>
    rcases ih (by omega) (by omega) with ⟨ih0, ih1⟩; have hadj := hwalk ⟨k + t, by omega⟩
    have hcast : (⟨k + t, by omega⟩ : Fin m).castSucc = ⟨k + t, by omega⟩ := rfl
    have hsucc : (⟨k + t, by omega⟩ : Fin m).succ = ⟨k + (t + 1), by omega⟩ := by
      ext; change k + t + 1 = k + (t + 1); omega
    rw [hcast, hsucc, permGraphAdj_stefanPerm_iff hn] at hadj
    by_cases ht_even : t % 2 = 0
    · have := ih0 ht_even; rcases hadj with ⟨h0, _⟩ | ⟨_, _, hnext⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
    · have := ih1 (by omega)
      rcases hadj with ⟨h0, _⟩ | ⟨_, hlt, _⟩ | ⟨h0, _⟩ | ⟨_, hnext⟩ <;> omega

private lemma stefanChain_walk {n : ℕ} (hn : 1 ≤ n) (a : ℕ) (ha : a < n) (t : ℕ) (ht : t < 2 * a) :
    PermGraphAdj (stefanPerm n) (stefanChain ha t) (stefanChain ha (t + 1)) := by
  rw [permGraphAdj_stefanPerm_iff hn]; dsimp [stefanChain]
  simp only [min_eq_left (by omega : t ≤ 2 * a), min_eq_left (by omega : t + 1 ≤ 2 * a)]
  split_ifs <;> dsimp <;> omega

/-- Exact characteristic numbers of the Štefan permutation `stefanPerm n` for $n \ge 1$:
`charNumber (stefanPerm n) n = 1`, `charNumber (stefanPerm n) i = 2 * (i + 1)` for $0 \le i < n$,
and `charNumber (stefanPerm n) i = 2 * (2 * n - i)` for $n < i < 2 * n$. -/
theorem charNumber_stefanPerm {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n)) :
    charNumber (stefanPerm n) i =
      if i.1 = n then 1 else if i.1 < n then 2 * (i.1 + 1) else 2 * (2 * n - i.1) := by
  split_ifs with hin hlt
  · rw [charNumber_eq_iff_min_closedWalk]
    refine ⟨⟨fun _ ↦ i, le_rfl, rfl, rfl, fun _ ↦ ?_⟩, fun l hl ⟨w, hw⟩ ↦ by have := hw.1; omega⟩
    rw [permGraphAdj_stefanPerm_iff hn]; exact Or.inr (Or.inr (Or.inl ⟨hin, Or.inr hin⟩))
  · rw [charNumber_eq_iff_min_closedWalk]; let m := 2 * (i.1 + 1)
    let wN : ℕ → Fin (2 * n) := fun t ↦ if t ≤ 2 * i.1 then stefanChain hlt t
      else if t = 2 * i.1 + 1 then ⟨2 * n - 1 - i.1, by omega⟩ else i
    have hw : IsPermGraphClosedWalk (stefanPerm n) i m (fun t ↦ wN t.1) := by
      refine ⟨by omega, by simp [wN, stefanChain],
        by simp [wN, show ¬ m ≤ 2 * i.1 by omega, show m ≠ 2 * i.1 + 1 by omega], fun t ↦ ?_⟩
      change PermGraphAdj (stefanPerm n) (wN t.1) (wN (t.1 + 1)); have ht_lt : t.1 < m := t.isLt
      by_cases h1 : t.1 + 1 ≤ 2 * i.1
      · rw [show wN t.1 = stefanChain hlt t.1 by dsimp [wN]; rw [ite_eq_left (by omega)],
          show wN (t.1 + 1) = stefanChain hlt (t.1 + 1) by dsimp [wN]; rw [ite_eq_left h1]]
        exact stefanChain_walk hn i.1 hlt t.1 (by omega)
      · by_cases h0 : t.1 ≤ 2 * i.1
        · rw [show wN t.1 = ⟨0, by omega⟩ by
              dsimp [wN]; rw [ite_eq_left h0]; ext; dsimp [stefanChain]
              rw [ite_eq_left (by omega)]; simp only [min_eq_left h0]; omega,
            show wN (t.1 + 1) = ⟨2 * n - 1 - i.1, by omega⟩ by
              dsimp [wN]; rw [ite_eq_right h1, ite_eq_left (by omega)],
            permGraphAdj_stefanPerm_iff hn]
          exact Or.inl ⟨rfl, by dsimp; omega⟩
        · rw [show wN t.1 = ⟨2 * n - 1 - i.1, by omega⟩ by
              dsimp [wN]; rw [ite_eq_right h0, ite_eq_left (by omega)],
            show wN (t.1 + 1) = i by dsimp [wN]; rw [ite_eq_right h1, ite_eq_right (by omega)],
            permGraphAdj_stefanPerm_iff hn]
          by_cases hilast : i.1 = n - 1 <;>
            [exact Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, Or.inl (by omega)⟩));
             exact Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩))]
    refine ⟨⟨fun t ↦ wN t.1, hw⟩, fun l hl ⟨w', hw'⟩ ↦ ?_⟩; have hl1 : 1 ≤ l := hw'.1
    by_cases h2i : l ≤ 2 * i.1
    · have hf := stefanPerm_forced_walk hn hw'.2.2.2 i.1 hlt 0 (by omega) hw'.2.1 l (by omega) h2i
      have hlast : (⟨0 + l, by omega⟩ : Fin (l + 1)) = Fin.last l := by ext; simp
      by_cases he : l % 2 = 0
      · have := hf.1 he; rw [hlast, hw'.2.2.1] at this; omega
      · have := hf.2 (by omega); rw [hlast, hw'.2.2.1] at this; omega
    · have hl_eq : l = 2 * i.1 + 1 := by omega
      have hf := stefanPerm_forced_walk hn hw'.2.2.2 i.1 hlt 0
        (by omega) hw'.2.1 (2 * i.1) (by omega) le_rfl
      have h0_eq : w' ⟨2 * i.1, by omega⟩ = ⟨0, by omega⟩ := by
        ext; simpa using hf.1 (by omega)
      have hadj := hw'.2.2.2 ⟨2 * i.1, by omega⟩
      have hsucc : (⟨2 * i.1, by omega⟩ : Fin l).succ = Fin.last l := by
        ext; change 2 * i.1 + 1 = l; omega
      change PermGraphAdj (stefanPerm n) (w' ⟨2 * i.1, by omega⟩) (w' _) at hadj
      rw [hsucc, h0_eq, hw'.2.2.1, permGraphAdj_stefanPerm_iff hn] at hadj; dsimp at hadj
      rcases hadj with ⟨_, hni⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
  · rw [charNumber_eq_iff_min_closedWalk]; have hgt : n + 1 ≤ i.1 := by omega
    let a := 2 * n - 1 - i.1; have ha_lt : a < n := (by omega)
    let m := 2 * (2 * n - i.1)
    let wN : ℕ → Fin (2 * n) := fun t ↦
      if t = 0 then i else if t ≤ 2 * a + 1 then stefanChain ha_lt (t - 1) else i
    have hw : IsPermGraphClosedWalk (stefanPerm n) i m (fun t ↦ wN t.1) := by
      refine ⟨by omega, by simp [wN],
        by simp [wN, show m ≠ 0 by omega, show ¬ m ≤ 2 * a + 1 by omega], fun t ↦ ?_⟩
      change PermGraphAdj (stefanPerm n) (wN t.1) (wN (t.1 + 1)); have ht_lt : t.1 < m := t.isLt
      by_cases ht0 : t.1 = 0
      · rw [show wN t.1 = i by simp [wN, ht0], show wN (t.1 + 1) = ⟨a, by omega⟩ by
            simp only [wN, ht0, zero_add, one_ne_zero, ↓reduceIte,
              ite_eq_left (by omega : 1 ≤ 2 * a + 1), tsub_self]
            ext; dsimp [stefanChain]; simp,
          permGraphAdj_stefanPerm_iff hn]
        exact Or.inr (Or.inr (Or.inr ⟨hgt, rfl⟩))
      · by_cases ht1 : t.1 + 1 ≤ 2 * a + 1
        · rw [show wN t.1 = stefanChain ha_lt (t.1 - 1) by
              dsimp [wN]; rw [ite_eq_right ht0, ite_eq_left (by omega)],
            show wN (t.1 + 1) = stefanChain ha_lt (t.1 - 1 + 1) by
              dsimp [wN]; rw [ite_eq_left ht1]; congr 1; omega]
          exact stefanChain_walk hn a ha_lt (t.1 - 1) (by omega)
        · rw [show wN t.1 = ⟨0, by omega⟩ by
              dsimp [wN]; rw [ite_eq_right ht0, ite_eq_left (by omega)]; ext; dsimp [stefanChain]
              rw [ite_eq_left (by omega)]
              simp only [min_eq_left (by omega : t.1 - 1 ≤ 2 * a)]; omega,
            show wN (t.1 + 1) = i by dsimp [wN]; rw [ite_eq_right ht1],
            permGraphAdj_stefanPerm_iff hn]
          exact Or.inl ⟨rfl, by omega⟩
    refine ⟨⟨fun t ↦ wN t.1, hw⟩, fun l hl ⟨w', hw'⟩ ↦ ?_⟩; have hl1 : 1 ≤ l := hw'.1
    have hw'1 : w' ⟨1, by omega⟩ = ⟨a, by omega⟩ := by
      have hadj := hw'.2.2.2 ⟨0, by omega⟩
      change PermGraphAdj (stefanPerm n) (w' 0) (w' ⟨1, by omega⟩) at hadj
      rw [hw'.2.1, permGraphAdj_stefanPerm_iff hn] at hadj
      rcases hadj with ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _⟩ | ⟨_, heq⟩ <;> try omega
      exact Fin.ext heq
    have hl_ge : 2 ≤ l := by
      by_contra hlt2
      have h1 : (⟨1, by omega⟩ : Fin (l + 1)) = Fin.last l := by ext; simp; omega
      rw [h1, hw'.2.2.1] at hw'1; have := congrArg Fin.val hw'1; dsimp [a] at this; omega
    have hf := stefanPerm_forced_walk hn hw'.2.2.2 a ha_lt 1 hl1 hw'1 (l - 1)
      (by omega) (by dsimp [a]; omega)
    have hlast : (⟨1 + (l - 1), by omega⟩ : Fin (l + 1)) = Fin.last l := by ext; simp; omega
    by_cases he : (l - 1) % 2 = 0
    · have := hf.1 he; rw [hlast, hw'.2.2.1] at this; dsimp [a] at this; omega
    · have := hf.2 (by omega); rw [hlast, hw'.2.2.1] at this; dsimp [a] at this; omega

private lemma card_filter_charNumber_stefanPerm {n : ℕ} (hn : 1 ≤ n) (B : ℕ)
    (hB1 : 1 ≤ B) (hB2 : B < 2 * n) :
    (Finset.univ.filter (fun i : Fin (2 * n) ↦ charNumber (stefanPerm n) i ≤ B)).card =
      2 * (B / 2) + 1 := by
  let m := B / 2; have hm_lt : m < n := by omega
  let A₁ := Finset.univ.image (fun k : Fin m ↦ (⟨k.1, by omega⟩ : Fin (2 * n)))
  let A₂ : Finset (Fin (2 * n)) := {⟨n, by omega⟩}
  let A₃ := Finset.univ.image (fun k : Fin m ↦ (⟨2 * n - m + k.1, by omega⟩ : Fin (2 * n)))
  have hfilter : Finset.univ.filter (fun i : Fin (2 * n) ↦ charNumber (stefanPerm n) i ≤ B) =
      A₁ ∪ (A₂ ∪ A₃) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image, Fin.ext_iff, A₁, A₂, A₃]
    rw [charNumber_stefanPerm hn i]; split_ifs with h1 h2
    · exact ⟨fun _ ↦ Or.inr (Or.inl h1), fun _ ↦ hB1⟩
    · refine ⟨fun _ ↦ Or.inl ⟨⟨i.1, by omega⟩, rfl⟩, ?_⟩
      rintro (⟨k, hk⟩ | h | ⟨k, hk⟩) <;> omega
    · refine ⟨fun _ ↦ Or.inr (Or.inr ⟨⟨i.1 - (2 * n - m), by omega⟩, by dsimp; omega⟩), ?_⟩
      rintro (⟨k, hk⟩ | h | ⟨k, hk⟩) <;> omega
  have hdisj23 : Disjoint A₂ A₃ := Finset.disjoint_left.mpr fun x hx2 hx3 ↦ by
    rcases Finset.mem_image.mp hx3 with ⟨k, _, rfl⟩
    have := congrArg Fin.val (Finset.mem_singleton.mp hx2); dsimp at this; omega
  have hdisj1 : Disjoint A₁ (A₂ ∪ A₃) := Finset.disjoint_left.mpr fun x hx1 hx23 ↦ by
    rcases Finset.mem_image.mp hx1 with ⟨k, _, rfl⟩; rcases Finset.mem_union.mp hx23 with hx2 | hx3
    · have := congrArg Fin.val (Finset.mem_singleton.mp hx2); dsimp at this; omega
    · rcases Finset.mem_image.mp hx3 with ⟨k', _, hkk⟩
      have := congrArg Fin.val hkk; dsimp at this; omega
  rw [hfilter, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj23,
    (Finset.card_image_of_injective _ fun a b h ↦
      Fin.ext (by simpa using congrArg Fin.val h)).trans (Finset.card_fin m),
    (Finset.card_image_of_injective _ fun a b h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)).trans (Finset.card_fin m),
    Finset.card_singleton]; omega

/-- Exact characteristic sequence of `stefanPerm n` for $n \ge 1$:
$m'_0 = 1$, $m'_j = 2 \lfloor (j + 1)/2 \rfloor$ for $1 \le j \le 2n - 2$, and $m'_{2n-1} = 2n$. -/
theorem charSeq_stefanPerm {n : ℕ} (hn : 1 ≤ n) (j : Fin (2 * n)) :
    charSeq (stefanPerm n) j =
      if j.1 = 0 then 1 else if j.1 < 2 * n - 1 then 2 * ((j.1 + 1) / 2) else 2 * n := by
  have hj_lt_2n : j.1 < 2 * n := j.isLt
  have hiff : ∀ B, 1 ≤ B → B < 2 * n → (charSeq (stefanPerm n) j ≤ B ↔ j.1 < 2 * (B / 2) + 1) :=
    fun B hB1 hB2 ↦ by
      rw [charSeq_le_iff_card_le, show (Finset.univ.filter fun i : Fin ((2 * n + 1) - 1) ↦
          charNumber (stefanPerm n) i ≤ B).card =
        (Finset.univ.filter fun i : Fin (2 * n) ↦ charNumber (stefanPerm n) i ≤ B).card from rfl,
        card_filter_charNumber_stefanPerm hn B hB1 hB2]; omega
  split_ifs with hj0 hj_lt
  · have := (hiff 1 le_rfl (by omega)).mpr (by omega)
    have h1 : 1 ≤ charSeq (stefanPerm n) j := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hcard := (charSeq_le_iff_card_le (stefanPerm n) j 0).mp h0.le
      rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ j.1) hcard) with ⟨i₀, hi₀⟩
      have := charNumber_pos (stefanPerm n) i₀; rw [Finset.mem_filter] at hi₀; omega
    omega
  · let B := 2 * ((j.1 + 1) / 2); have := (hiff B (by omega) (by omega)).mpr (by dsimp [B]; omega)
    have := (hiff (B - 1) (by omega) (by omega)).not.mpr (by dsimp [B]; omega); omega
  · have hle : charSeq (stefanPerm n) j ≤ 2 * n := by
      rw [charSeq_le_iff_card_le, show Finset.univ.filter (fun i : Fin ((2 * n + 1) - 1) ↦
          charNumber (stefanPerm n) i ≤ 2 * n) = Finset.univ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [show (i : Fin ((2 * n + 1) - 1)) = (⟨i.1, by omega⟩ : Fin (2 * n)) from rfl,
          charNumber_stefanPerm hn]; split_ifs <;> omega, Finset.card_fin]; omega
    have := (hiff (2 * n - 1) (by omega) (by omega)).not.mpr (by omega); omega

/-- Every Štefan permutation `stefanPerm n` ($n \ge 1$) satisfies the characteristic sequence
bound `charSeq (stefanPerm n) j ≤ j.1 + 1`. -/
theorem charSeq_stefanPerm_le {n : ℕ} (hn : 1 ≤ n) (j : Fin (2 * n)) :
    charSeq (stefanPerm n) j ≤ j.1 + 1 := by rw [charSeq_stefanPerm hn j]; split_ifs <;> omega

private def insertEverywhere {α : Type*} (x : α) : List α → List (List α)
  | [] => [[x]] | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)
private def permsList {α : Type*} : List α → List (List α)
  | [] => [[]] | x :: xs => (permsList xs).flatMap (insertEverywhere x)
private lemma mem_insertEverywhere_append {α : Type*} (x : α) (l₁ l₂ : List α) :
    l₁ ++ x :: l₂ ∈ insertEverywhere x (l₁ ++ l₂) := by
  induction l₁ with | nil => cases l₂ <;> simp [insertEverywhere] | cons y ys ih =>
    simp only [List.cons_append, insertEverywhere, List.mem_cons, List.mem_map]
    exact Or.inr ⟨ys ++ x :: l₂, ih, rfl⟩
private lemma mem_permsList_of_perm {α : Type*} {xs l : List α} (h : List.Perm xs l) :
    xs ∈ permsList l := by
  induction l generalizing xs with
  | nil => rw [List.perm_nil.mp h]; simp [permsList]
  | cons x l' ih =>
    rcases List.append_of_mem (h.symm.subset List.mem_cons_self) with ⟨l₁, l₂, rfl⟩
    simp only [permsList, List.mem_flatMap]
    exact ⟨l₁ ++ l₂, ih ((List.perm_middle.symm.trans h).cons_inv),
      mem_insertEverywhere_append x l₁ l₂⟩
private def finList : (m n : ℕ) → m ≤ n → List (Fin n)
  | 0, _, _ => [] | m + 1, n, h => ⟨m, h⟩ :: finList m n (Nat.le_of_succ_le h)
private lemma finList_spec : ∀ (m n : ℕ) (h : m ≤ n), (finList m n h).Nodup ∧
    (∀ x ∈ finList m n h, x.1 < m) ∧ (∀ i : Fin n, i.1 < m → i ∈ finList m n h)
  | 0, _, _ => ⟨List.nodup_nil, fun _ h ↦ by simp [finList] at h, fun _ hi ↦ by omega⟩
  | m + 1, n, h => by
    rcases finList_spec m n (Nat.le_of_succ_le h) with ⟨hnod, hlt, hmem⟩
    refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ Nat.lt_irrefl m (hlt _ hm), hnod⟩,
      fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ Nat.lt_succ_self m)
        fun hx' ↦ (hlt x hx').trans (Nat.lt_succ_self m),
      fun i hi ↦ List.mem_cons.mpr
        (if he : i.1 = m then Or.inl (Fin.ext he) else Or.inr (hmem i (by omega)))⟩

private def minMaxRange {n : ℕ} (f : Fin n → Fin n) (a b : ℕ) (hab : a ≤ b) (hb : b < n) :
    ℕ → ℕ × ℕ
  | 0 => let y := (f ⟨a, by omega⟩).1; (y, y)
  | k + 1 => if h : a + k + 1 ≤ b then let p := minMaxRange f a b hab hb k
      let y := (f ⟨a + k + 1, by omega⟩).1; (min p.1 y, max p.2 y)
    else minMaxRange f a b hab hb k
private def stepBox {n : ℕ} (f : Fin n → Fin n) (p : ℕ × ℕ) : ℕ × ℕ :=
  if h : p.1 ≤ p.2 ∧ p.2 < n then minMaxRange f p.1 p.2 h.1 h.2 (p.2 - p.1) else (0, 0)
private def iterBox {n : ℕ} (f : Fin n → Fin n) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p | m + 1, p => iterBox f m (stepBox f p)
private def hasRetFast {n : ℕ} (f : Fin n → Fin n) (j : Fin (n - 1)) : ℕ → Bool
  | 0 => false | B + 1 => let q := iterBox f (B + 1) (j.1, j.1 + 1)
    (q.1 ≤ j.1 && j.1 + 1 ≤ q.2) || hasRetFast f j B
private def checkCSBool {n : ℕ} (f : Fin n → Fin n) : Bool :=
  (finList (n - 1) (n - 1) le_rfl).all fun i ↦
    i.1 + 1 ≤ (finList (n - 1) (n - 1) le_rfl).countP fun j ↦ hasRetFast f j (i.1 + 1)

private lemma minMaxRange_mem {n : ℕ} (f : Fin n → Fin n) (a b : ℕ) (hab : a ≤ b) (hb : b < n)
    (k : ℕ) : (minMaxRange f a b hab hb k).1 ≤ (minMaxRange f a b hab hb k).2 ∧
      (minMaxRange f a b hab hb k).2 < n ∧ ∃ x₁ x₂ : Fin n, a ≤ x₁.1 ∧ x₁.1 ≤ b ∧ a ≤ x₂.1 ∧
        x₂.1 ≤ b ∧ (minMaxRange f a b hab hb k).1 = (f x₁).1 ∧
        (minMaxRange f a b hab hb k).2 = (f x₂).1 := by
  induction k with
  | zero => refine ⟨le_rfl, (f ⟨a, by omega⟩).isLt, ⟨a, by omega⟩, ⟨a, by omega⟩,
      le_rfl, hab, le_rfl, hab, rfl, rfl⟩
  | succ k ih =>
    dsimp [minMaxRange]; split_ifs with h
    · rcases ih with ⟨h12, h2n, x₁, x₂, hx1a, hx1b, hx2a, hx2b, hx1, hx2⟩
      refine ⟨le_trans (min_le_left _ _) (h12.trans (le_max_left _ _)),
        max_lt h2n (f ⟨a + k + 1, by omega⟩).isLt, ?_⟩
      rcases min_cases (minMaxRange f a b hab hb k).1 (f ⟨a + k + 1, by omega⟩).1 with
        ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
      rcases max_cases (minMaxRange f a b hab hb k).2 (f ⟨a + k + 1, by omega⟩).1 with
        ⟨hmax, _⟩ | ⟨hmax, _⟩
      · exact ⟨x₁, x₂, hx1a, hx1b, hx2a, hx2b, hmin.trans hx1, hmax.trans hx2⟩
      · exact ⟨x₁, ⟨a + k + 1, by omega⟩, hx1a, hx1b, by dsimp; omega, h, hmin.trans hx1, hmax⟩
      · exact ⟨⟨a + k + 1, by omega⟩, x₂, by dsimp; omega, h, hx2a, hx2b, hmin, hmax.trans hx2⟩
      · exact ⟨⟨a + k + 1, by omega⟩, ⟨a + k + 1, by omega⟩, by dsimp; omega, h,
          by dsimp; omega, h, hmin, hmax⟩
    · exact ih

private lemma iterBox_sound {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ x, f x = σ x) (m : ℕ) (p : ℕ × ℕ) (hp : p.1 ≤ p.2 ∧ p.2 < n) (S : Finset (Fin n))
    (hS : ∀ x : Fin n, p.1 ≤ x.1 → x.1 ≤ p.2 → x ∈ S) :
    (iterBox f m p).1 ≤ (iterBox f m p).2 ∧ (iterBox f m p).2 < n ∧ ∀ y : Fin n,
      (iterBox f m p).1 ≤ y.1 → y.1 ≤ (iterBox f m p).2 → y ∈ (convPerm σ)^[m] S := by
  induction m generalizing p S with | zero => exact ⟨hp.1, hp.2, hS⟩ | succ m ih =>
    have hstep : stepBox f p = minMaxRange f p.1 p.2 hp.1 hp.2 (p.2 - p.1) := by
      dsimp [stepBox]; rw [dite_eq_left hp]
    rcases minMaxRange_mem f p.1 p.2 hp.1 hp.2 (p.2 - p.1) with
      ⟨hq12, hq2n, x₁, x₂, hx1a, hx1b, hx2a, hx2b, hq1, hq2⟩
    rw [← hstep] at hq12 hq2n hq1 hq2
    refine ih _ ⟨hq12, hq2n⟩ (convPerm σ S) fun z hz1 hz2 ↦ ?_
    rw [convPerm_eq_discreteHull_image, mem_discreteHull_iff]
    exact ⟨σ x₁, Finset.mem_image_of_mem σ (hS x₁ hx1a hx1b), σ x₂,
      Finset.mem_image_of_mem σ (hS x₂ hx2a hx2b),
      Fin.le_def.mpr (by rw [← hf x₁, ← hq1]; exact hz1),
      Fin.le_def.mpr (by rw [← hf x₂, ← hq2]; exact hz2)⟩

private lemma hasRetFast_sound {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ x, f x = σ x) (j : Fin (n - 1)) (B : ℕ) (h : hasRetFast f j B = true) :
    charNumber σ j ≤ B := by
  induction B with | zero => simp [hasRetFast] at h | succ B ih =>
    simp only [hasRetFast, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hlo, hhi⟩ | hprev
    · refine charNumber_le_of_subset (by omega : 1 ≤ B + 1) fun z hz ↦ ?_
      have hs := (iterBox_sound σ f hf (B + 1) (j.1, j.1 + 1) (by have := j.isLt; omega)
        (adjPair j) fun x hx1 hx2 ↦ mem_adjPair_iff.mpr (by
          rcases (by omega : x.1 = j.1 ∨ x.1 = j.1 + 1) with h' | h'
          · exact Or.inl (Fin.ext (by dsimp; omega))
          · exact Or.inr (Fin.ext (by dsimp; omega)))).2.2 z
      rw [mem_adjPair_iff] at hz; rcases hz with rfl | rfl <;> exact hs (by dsimp; omega)
        (by dsimp; omega)
    · exact (ih hprev).trans (Nat.le_succ B)

private lemma checkCS_sound {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ x, f x = σ x) (hcheck : checkCSBool f = true) (i : Fin (n - 1)) :
    charSeq σ i ≤ i.1 + 1 := by
  rw [charSeq_le_iff_card_le]; dsimp [checkCSBool] at hcheck
  have hspec := finList_spec (n - 1) (n - 1) le_rfl
  have hi := List.all_eq_true.mp hcheck i (hspec.2.2 i i.isLt)
  simp only [decide_eq_true_eq] at hi; refine hi.trans ?_
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hspec.1.filter _)]
  refine Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, hasRetFast_sound σ f hf j (i.1 + 1) (List.mem_filter.mp
      (List.mem_toFinset.mp hj)).2⟩

private def cycleFromList {n : ℕ} (z : Fin n) : List (Fin n) → Fin n → Fin n
  | [], _ | _ :: [], _ => z
  | cur :: y :: ys, x => if x = cur then y else cycleFromList z (y :: ys) x

private lemma orbit_ne_of_isTransitivePerm {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsTransitivePerm σ) {u v : ℕ} (huv : u < v) (hv : v < n) (x : Fin n) :
    (σ^[u]) x ≠ (σ^[v]) x := fun heq ↦ by
  have hsub : (σ^[v]) x = (σ^[u]) ((σ^[v - u]) x) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le huv.le]
  exact hσ.iterate_ne_self (by omega) (by omega) (σ.injective.iterate u (hsub ▸ heq.symm))

private lemma exists_cycleList_of_isTransitivePerm {n : ℕ} (hn : 1 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : IsTransitivePerm σ) :
    ∃ xs ∈ permsList ((List.finRange n).erase ⟨0, hn⟩),
      ∀ x : Fin n, cycleFromList ⟨0, hn⟩ (⟨0, hn⟩ :: xs) x = σ x := by
  let z : Fin n := ⟨0, hn⟩
  let xs : List (Fin n) := (List.finRange (n - 1)).map (fun k ↦ (σ^[k.1 + 1]) z)
  have hnodup_full : (z :: xs).Nodup := by
    have hinj : Function.Injective (fun k : Fin n ↦ (σ^[k.1]) z) := fun a b hab ↦ by
      rcases lt_trichotomy a b with h | rfl | h
      · exact absurd hab (orbit_ne_of_isTransitivePerm hσ (Fin.lt_def.mp h) b.isLt z)
      · rfl
      · exact absurd hab.symm (orbit_ne_of_isTransitivePerm hσ (Fin.lt_def.mp h) a.isLt z)
    have hmap : z :: xs = (List.finRange n).map (fun k : Fin n ↦ (σ^[k.1]) z) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
      rw [List.finRange_succ, List.map_cons, List.map_map]
      simp [xs, z, Function.comp_def, Function.iterate_succ_apply']
    rw [hmap]; exact (List.nodup_finRange n).map hinj
  have huniv : (z :: xs).toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup hnodup_full, Fintype.card_fin, List.length_cons,
      List.length_map, List.length_finRange]; omega)
  have hperm_full : List.Perm (z :: xs) (List.finRange n) :=
    (List.perm_ext_iff_of_nodup hnodup_full (List.nodup_finRange n)).mpr fun y ↦
      ⟨fun _ ↦ List.mem_finRange y, fun _ ↦ List.mem_toFinset.mp (huniv ▸ Finset.mem_univ y)⟩
  refine ⟨xs, mem_permsList_of_perm (by simpa using hperm_full.erase z), fun x ↦ ?_⟩
  have hx_orb : ∃ k < n, (σ^[k]) z = x := by
    rcases hσ z x with ⟨m, hm⟩; refine ⟨m % n, Nat.mod_lt m hn, ?_⟩
    have hmul : ∀ q, (σ^[n * q]) z = z := fun q ↦ by
      induction q with | zero => simp | succ q ih =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, hσ.iterate_self_eq, ih]
    conv_rhs => rw [← hm, ← Nat.mod_add_div m n, Function.iterate_add_apply, hmul]
  rcases hx_orb with ⟨k, hk, rfl⟩
  have hcycle_gen : ∀ r a : ℕ, a + r = n - 1 → a ≤ k →
      cycleFromList z ((σ^[a]) z :: (List.finRange r).map (fun j ↦ (σ^[a + j.1 + 1]) z))
        ((σ^[k]) z) = σ ((σ^[k]) z) := by
    intro r; induction r with
    | zero =>
      intro a ha hak; obtain rfl : k = n - 1 := (by omega); obtain rfl : a = n - 1 := (by omega)
      rw [List.finRange_zero, List.map_nil]; dsimp [cycleFromList]
      rw [← Function.iterate_succ_apply' σ (n - 1) z, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hn, hσ.iterate_self_eq]
    | succ r ih =>
      intro a ha hak; rw [List.finRange_succ, List.map_cons, List.map_map]
      rw [show (σ^[a + ((0 : Fin (r + 1)).1) + 1]) z = (σ^[a + 1]) z from rfl,
        List.map_congr_left (fun j _ ↦ by simp [Fin.val_succ, add_assoc, add_comm 1 j.1] :
          ∀ j ∈ List.finRange r, ((fun j : Fin (r + 1) ↦ (σ^[a + j.1 + 1]) z) ∘ Fin.succ) j =
            (σ^[a + 1 + j.1 + 1]) z)]
      dsimp [cycleFromList]; by_cases hka : k = a
      · subst hka; rw [ite_eq_left rfl]
        exact (Function.iterate_succ_apply σ k z).symm.trans (Function.iterate_succ_apply' σ k z)
      · rw [ite_eq_right (orbit_ne_of_isTransitivePerm hσ (by omega) hk z).symm]
        exact ih (a + 1) (by omega) (by omega)
  simpa [xs, z] using hcycle_gen (n - 1) 0 (zero_add _) (Nat.zero_le k)

private lemma checkAllCycles_5 : (permsList ([1, 2, 3, 4] : List (Fin 5))).all
    (fun xs ↦ checkCSBool (cycleFromList 0 (0 :: xs))) = true := by decide

/-- Unconditional verification of the characteristic sequence conjecture for all $1 \le n \le 5$. -/
theorem characteristicSequence_le_of_le_five {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5)
    (σ : Equiv.Perm (Fin n)) (hσ : IsTransitivePerm σ) (i : Fin (n - 1)) :
    charSeq σ i ≤ i.1 + 1 := by
  have solve : ∀ (m : ℕ) [NeZero m] (l : List (Fin m)), (List.finRange m).erase 0 = l →
      (permsList l).all (fun xs ↦ checkCSBool (cycleFromList 0 (0 :: xs))) = true →
      ∀ (τ : Equiv.Perm (Fin m)) (_ : IsTransitivePerm τ) (j : Fin (m - 1)),
        charSeq τ j ≤ j.1 + 1 := fun m _ l he hall τ hτ j ↦ by
    rcases exists_cycleList_of_isTransitivePerm NeZero.one_le hτ with ⟨xs, hxs, hfun⟩
    exact checkCS_sound τ _ hfun (List.all_eq_true.mp hall xs (he ▸ hxs)) j
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with rfl | rfl | rfl | rfl | rfl <;>
    [exact Fin.elim0 i;
     exact solve 2 [1] (by decide) (by decide) σ hσ i;
     exact solve 3 [1, 2] (by decide) (by decide) σ hσ i;
     exact solve 4 [1, 2, 3] (by decide) (by decide) σ hσ i;
     exact solve 5 [1, 2, 3, 4] (by decide) checkAllCycles_5 σ hσ i]

end Papers.arxiv_2205_07225
