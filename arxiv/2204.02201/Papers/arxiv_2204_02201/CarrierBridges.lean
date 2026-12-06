module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geyang Wang, Qi Wang, "On the size
   distribution of Levenshtein balls with radius one", arXiv:2204.02201 (2024-02-23 revision),
   https://arxiv.org/abs/2204.02201. Original paper copyright (c) 2022–2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.DeletionBall
public import PaperLib.Combinatorics.Words.EditDistance
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2204_02201.Expectations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Carrier Bridges for Words, FLL Metric, Measures, and Conditional Expectations

This module bridges the paper-specific finite word structures in `Papers.arxiv_2204_02201` to
canonical `PaperLib` and `Mathlib` carriers and proves the structural distance properties from
Section 2 of Geyang Wang and Qi Wang, *"On the size distribution of the fixed-length Levenshtein
balls with radius one"* (`arXiv:2204.02201`, 2024-02-23 revision):

1. **Combinatorial word bridges (`PaperLib.Combinatorics.Words.DeletionBall`,
   `PaperLib.Combinatorics.Words.EditDistance`)**:
   - `isSubsequence_iff_sublist_ofFn`: `IsSubsequence y x ↔ List.ofFn y <+ List.ofFn x`.
   - `image_ofFn_deletionSphere_eq_deletionBall` & `card_deletionSphere_eq_card_deletionBall`:
     `(deletionSphere t x).image List.ofFn = List.deletionBall (List.ofFn x) (t : ℤ)` for `t ≤ n`.
   - `runCount_ofFn_eq_numRuns`: `(List.ofFn x).runCount = numRuns x`.
   - `fllDist_add_lcsLength_ofFn`: `fllDist x y + (List.ofFn x).lcsLength (List.ofFn y) = n`.
2. **Definition 2.3 characterization and metric triangle inequality (`fllball_arxiv.tex:169-172`)**:
   - `deletionSphere_inter_nonempty_iff_exists_insertionSphere` and
     `fllDist_eq_iff_isLeast_deletion_insertion`: $d_l(\boldsymbol{x}, \boldsymbol{y}) = t$ iff $t$
     is the smallest integer such that $\boldsymbol{x}$ can be transformed into $\boldsymbol{y}$ by
     $t$ deletions and $t$ insertions.
   - `fllDist_triangle`: triangle inequality $d_l(\boldsymbol{x}, \boldsymbol{z}) \le
     d_l(\boldsymbol{x}, \boldsymbol{y}) + d_l(\boldsymbol{y}, \boldsymbol{z})$.
3. **Measure-theoretic and conditional-expectation bridges (`Mathlib.MeasureTheory`)**:
   - `uniformSymbolMeasure`, `uniformWordMeasure_eq_pi`: product measure decomposition of
     `uniformWordMeasure m n`.
   - `uniformExpect_eq_integral`: `uniformExpect g = ∫ x, g x ∂(uniformWordMeasure m n)`.
   - `wordDoobMartingale_ae_eq_condExp`, `wordDoobMartingale_eq_condExp`: identification of
     `wordDoobMartingale g i` with `(uniformWordMeasure m n)[g | wordPrefixFiltration m n i]`.
   - `condUniformExpectFirst_eq_condExp`, `condUniformExpectLast_eq_condExp`,
     `condExp_firstAltLen_eq`, `condExp_lastAltLen_eq`: Lemma 2.2 expressed using canonical
     `MeasureTheory.condExp`.

## Source correspondence

* `fllball_arxiv.tex`, Section 2, lines 122–173 and 227–240.
-/

public section

namespace Papers.arxiv_2204_02201

open Finset MeasureTheory
open scoped ENNReal List

/-! ### 1. Bridges to `PaperLib.Combinatorics.Words` -/

/-- A fixed-length word `y : Word m k` is a subsequence (`IsSubsequence`) of `x : Word m n` if
and only if `List.ofFn y` is a sublist (`List.Sublist`) of `List.ofFn x`. -/
theorem isSubsequence_iff_sublist_ofFn {m k n : ℕ} (y : Word m k) (x : Word m n) :
    IsSubsequence y x ↔ List.ofFn y <+ List.ofFn x := by
  induction n generalizing k with
  | zero =>
    constructor
    · rintro ⟨ι, _, rfl⟩
      rcases k with _ | k'
      · simp
      · exact Fin.elim0 (ι 0)
    · intro hsub
      simp only [List.ofFn_zero, List.sublist_nil, List.ofFn_eq_nil_iff] at hsub
      subst hsub
      exact isSubsequence_zero_left y x
  | succ n ih =>
    constructor
    · rintro ⟨ι, hι, rfl⟩
      rcases k with _ | k'
      · simp
      · rw [List.ofFn_succ, List.ofFn_succ]
        by_cases h0 : (ι 0).1 = 0
        · have h0_eq : ι 0 = 0 := Fin.ext h0
          let ι' : Fin k' → Fin n := fun j ↦
            ⟨(ι j.succ).1 - 1, by
              have hlt : 0 < (ι j.succ).1 := by
                have := hι (Fin.succ_pos j)
                omega
              have hle := (ι j.succ).2
              omega⟩
          have hι' : StrictMono ι' := fun a b hab ↦ by
            have hlt_ab : a.succ < b.succ := Fin.succ_lt_succ_iff.mpr hab
            have ha0 : 0 < (ι a.succ).1 := by
              have := hι (Fin.succ_pos a)
              omega
            have hb0 : 0 < (ι b.succ).1 := by
              have := hι (Fin.succ_pos b)
              omega
            have hιab : (ι a.succ).1 < (ι b.succ).1 := hι hlt_ab
            change (ι a.succ).1 - 1 < (ι b.succ).1 - 1
            omega
          have hsub' :=
            (ih (fun j ↦ (x ∘ ι) j.succ) (fun i ↦ x i.succ)).mp ⟨ι', hι', by
              funext j
              change x (ι j.succ) = x (ι' j).succ
              congr 1
              have hpos : 0 < (ι j.succ).1 := by
                have := hι (Fin.succ_pos j)
                omega
              exact Fin.ext (by dsimp [ι']; omega)⟩
          have hhead : (x ∘ ι) 0 = x 0 := by simp [h0_eq]
          rw [hhead]
          exact List.Sublist.cons_cons (x 0) hsub'
        · let ι' : Fin (k' + 1) → Fin n := fun j ↦
            ⟨(ι j).1 - 1, by
              have h0_pos : 0 < (ι 0).1 := Nat.pos_of_ne_zero h0
              have hj_pos : 0 < (ι j).1 := lt_of_lt_of_le h0_pos (hι.monotone (Fin.zero_le j))
              have hj_lt := (ι j).2
              omega⟩
          have hι' : StrictMono ι' := fun a b hab ↦ by
            have ha_pos : 0 < (ι a).1 :=
              lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (hι.monotone (Fin.zero_le a))
            have hb_pos : 0 < (ι b).1 :=
              lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (hι.monotone (Fin.zero_le b))
            have hιab : (ι a).1 < (ι b).1 := hι hab
            change (ι a).1 - 1 < (ι b).1 - 1
            omega
          have hsub' :=
            (ih (x ∘ ι) (fun i ↦ x i.succ)).mp ⟨ι', hι', by
              funext j
              have hj_pos : 0 < (ι j).1 :=
                lt_of_lt_of_le (Nat.pos_of_ne_zero h0) (hι.monotone (Fin.zero_le j))
              change x (ι j) = x (ι' j).succ
              congr 1
              exact Fin.ext (by dsimp [ι']; omega)⟩
          rw [← List.ofFn_succ]
          exact List.Sublist.cons (x 0) hsub'
    · intro hsub
      rcases k with _ | k'
      · exact isSubsequence_zero_left y x
      · rw [List.ofFn_succ, List.ofFn_succ] at hsub
        rcases List.sublist_cons_iff.mp hsub with htail | ⟨r, hr_eq, hsub'⟩
        · rw [← List.ofFn_succ] at htail
          rcases (ih y (fun i ↦ x i.succ)).mpr htail with ⟨ι', hι', hy⟩
          refine ⟨fun j ↦ (ι' j).succ, fun a b hab ↦ Fin.succ_lt_succ_iff.mpr (hι' hab), ?_⟩
          rw [hy]
          rfl
        · obtain ⟨hy0, hrof⟩ := List.cons.inj hr_eq
          have hsub'' : List.ofFn (fun j ↦ y j.succ) <+ List.ofFn (fun i ↦ x i.succ) := by
            simpa [hrof] using hsub'
          rcases (ih (fun j ↦ y j.succ) (fun i ↦ x i.succ)).mpr hsub'' with ⟨ι', hι', hy_tail⟩
          refine ⟨Fin.cases 0 (fun j ↦ (ι' j).succ), ?_, ?_⟩
          · intro a b
            refine Fin.cases (fun b ↦ Fin.cases (fun hlt ↦ (lt_irrefl _ hlt).elim)
              (fun b' _ ↦ Fin.succ_pos (ι' b')) b)
              (fun a' b ↦ Fin.cases (fun hlt ↦ (Fin.not_lt_zero a'.succ hlt).elim)
                (fun b' hlt ↦ Fin.succ_lt_succ_iff.mpr (hι' (Fin.succ_lt_succ_iff.mp hlt))) b) a b
          · funext j
            refine Fin.cases ?_ (fun j' ↦ ?_) j
            · simp [hy0]
            · change y j'.succ = x (ι' j').succ
              exact congrFun hy_tail j'

/-- For `t ≤ n`, the image of `deletionSphere t x` under `List.ofFn` coincides with the canonical
`PaperLib` deletion ball `List.deletionBall (List.ofFn x) (t : ℤ)`. -/
theorem image_ofFn_deletionSphere_eq_deletionBall {m n t : ℕ} (ht : t ≤ n) (x : Word m n) :
    (deletionSphere t x).image List.ofFn = List.deletionBall (List.ofFn x) (t : ℤ) := by
  ext w
  simp only [Finset.mem_image, mem_deletionSphere_iff, isSubsequence_iff_sublist_ofFn,
    List.mem_deletionBall_nat, List.length_ofFn, ht, true_and]
  constructor
  · rintro ⟨y, hyx, rfl⟩
    refine ⟨hyx, ?_⟩
    rw [List.length_ofFn]
    omega
  · rintro ⟨hwx, hlen⟩
    have hw_len : w.length = n - t := by omega
    refine ⟨fun k ↦ w[k.1], ?_, ?_⟩
    · convert hwx using 1
      refine List.ext_getElem (by simp [hw_len]) fun i hi₁ hi₂ ↦ ?_
      simp
    · refine List.ext_getElem (by simp [hw_len]) fun i hi₁ hi₂ ↦ ?_
      simp

/-- For `t ≤ n`, the cardinality of `deletionSphere t x` equals
`(List.deletionBall (List.ofFn x) (t : ℤ)).card`. -/
theorem card_deletionSphere_eq_card_deletionBall {m n t : ℕ} (ht : t ≤ n) (x : Word m n) :
    (deletionSphere t x).card = (List.deletionBall (List.ofFn x) (t : ℤ)).card := by
  rw [← image_ofFn_deletionSphere_eq_deletionBall ht x]
  exact (Finset.card_image_of_injective _ List.ofFn_injective).symm

/-- The paper's run count `numRuns x` agrees with the canonical `PaperLib` run count
`(List.ofFn x).runCount`. -/
theorem runCount_ofFn_eq_numRuns {m n : ℕ} (x : Word m n) :
    (List.ofFn x).runCount = numRuns x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← List.card_deletionBall_one_eq_runCount, ← card_deletionSphere_one hn x]
    simpa using (card_deletionSphere_eq_card_deletionBall hn x).symm

/-- The fixed-length Levenshtein distance `fllDist x y` satisfies the exact LCS duality identity
`fllDist x y + (List.ofFn x).lcsLength (List.ofFn y) = n`. -/
theorem fllDist_add_lcsLength_ofFn {m n : ℕ} (x y : Word m n) :
    fllDist x y + (List.ofFn x).lcsLength (List.ofFn y) = n := by
  have hlcs_le : (List.ofFn x).lcsLength (List.ofFn y) ≤ n := by
    simpa [List.length_ofFn] using List.lcsLength_le_length_left (List.ofFn x) (List.ofFn y)
  have hd_le : fllDist x y ≤ n := fllDist_le_length x y
  have h1 : fllDist x y ≤ n - (List.ofFn x).lcsLength (List.ofFn y) := by
    rw [fllDist_le_iff]
    obtain ⟨w, hwx, hwy, hwlen⟩ :=
      List.exists_sublist_length_eq_lcsLength (List.ofFn x) (List.ofFn y)
    have hw_eq : w.length = n - (n - (List.ofFn x).lcsLength (List.ofFn y)) := by omega
    let u : Word m (n - (n - (List.ofFn x).lcsLength (List.ofFn y))) :=
      fun k ↦ w[k.1]'(by omega)
    have hu_ofFn : List.ofFn u = w := by
      refine List.ext_getElem (by simp [hw_eq]) fun i hi₁ hi₂ ↦ ?_
      simp [u]
    refine ⟨u, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · rw [mem_deletionSphere_iff, isSubsequence_iff_sublist_ofFn, hu_ofFn]
      exact hwx
    · rw [mem_deletionSphere_iff, isSubsequence_iff_sublist_ofFn, hu_ofFn]
      exact hwy
  have h2 : n - fllDist x y ≤ (List.ofFn x).lcsLength (List.ofFn y) := by
    obtain ⟨u, hu⟩ := (fllDist_le_iff x y (fllDist x y)).mp le_rfl
    rw [Finset.mem_inter, mem_deletionSphere_iff, mem_deletionSphere_iff,
      isSubsequence_iff_sublist_ofFn, isSubsequence_iff_sublist_ofFn] at hu
    have hlen := List.length_le_lcsLength_of_sublist hu.1 hu.2
    simpa [List.length_ofFn] using hlen
  omega

/-! ### 2. Definition 2.3 Deletion/Insertion Characterization and Triangle Inequality -/

/-- For `t ≤ n`, $D_t(\boldsymbol{x}) \cap D_t(\boldsymbol{y}) \ne \emptyset$ if and only if
$\boldsymbol{y}$ belongs to the insertion $t$-sphere $I_t(\boldsymbol{u})$ of some
$\boldsymbol{u} \in D_t(\boldsymbol{x})$ (i.e., $\boldsymbol{x}$ transforms into $\boldsymbol{y}$
by $t$ deletions followed by $t$ insertions). -/
theorem deletionSphere_inter_nonempty_iff_exists_insertionSphere {m n t : ℕ} (ht : t ≤ n)
    (x y : Word m n) :
    (deletionSphere t x ∩ deletionSphere t y).Nonempty ↔
      ∃ u ∈ deletionSphere t x,
        (fun k : Fin (n - t + t) ↦ y (Fin.cast (Nat.sub_add_cancel ht) k)) ∈
          insertionSphere t u := by
  constructor
  · rintro ⟨u, hu⟩
    rw [Finset.mem_inter, mem_deletionSphere_iff, mem_deletionSphere_iff] at hu
    refine ⟨u, (mem_deletionSphere_iff t x u).mpr hu.1, ?_⟩
    rw [mem_insertionSphere_iff]
    rcases hu.2 with ⟨ι, hι, rfl⟩
    let ι' : Fin (n - t) → Fin (n - t + t) := fun j ↦ (ι j).cast (Nat.sub_add_cancel ht).symm
    exact ⟨ι', fun a b hab ↦ hι hab, rfl⟩
  · rintro ⟨u, hu, hy⟩
    rw [mem_deletionSphere_iff] at hu
    rw [mem_insertionSphere_iff] at hy
    refine ⟨u, Finset.mem_inter.mpr ⟨(mem_deletionSphere_iff t x u).mpr hu, ?_⟩⟩
    rw [mem_deletionSphere_iff]
    rcases hy with ⟨ι, hι, hy_eq⟩
    refine ⟨fun j ↦ (ι j).cast (Nat.sub_add_cancel ht), fun a b hab ↦ hι hab, ?_⟩
    funext j
    exact congrFun hy_eq j

/-- **Definition 2.3 (`fllball_arxiv.tex:172`)**: `fllDist x y = t` if and only if `t` is the least
integer `s ≤ n` such that `x` can be transformed into `y` by `s` deletions followed by `s`
insertions. -/
theorem fllDist_eq_iff_isLeast_deletion_insertion {m n : ℕ} (x y : Word m n) (t : ℕ) :
    fllDist x y = t ↔
      IsLeast
        {s : ℕ | ∃ (hs : s ≤ n) (u : Word m (n - s)), u ∈ deletionSphere s x ∧
          (fun k : Fin (n - s + s) ↦ y (Fin.cast (Nat.sub_add_cancel hs) k)) ∈
            insertionSphere s u}
        t := by
  have hset :
      {s : ℕ | ∃ (hs : s ≤ n) (u : Word m (n - s)), u ∈ deletionSphere s x ∧
        (fun k : Fin (n - s + s) ↦ y (Fin.cast (Nat.sub_add_cancel hs) k)) ∈
          insertionSphere s u} =
      {s : ℕ | s ≤ n ∧ fllDist x y ≤ s} := by
    ext s
    constructor
    · rintro ⟨hs, u, hu, hy⟩
      exact ⟨hs, (fllDist_le_iff x y s).mpr
        ((deletionSphere_inter_nonempty_iff_exists_insertionSphere hs x y).mpr ⟨u, hu, hy⟩)⟩
    · rintro ⟨hs, hds⟩
      obtain ⟨u, hu, hy⟩ :=
        (deletionSphere_inter_nonempty_iff_exists_insertionSphere hs x y).mp
          ((fllDist_le_iff x y s).mp hds)
      exact ⟨hs, u, hu, hy⟩
  rw [hset]
  constructor
  · rintro rfl
    exact ⟨⟨fllDist_le_length x y, le_rfl⟩, fun _ hs ↦ hs.2⟩
  · intro hleast
    exact le_antisymm hleast.1.2 (hleast.2 ⟨fllDist_le_length x y, le_rfl⟩)

/-- **Triangle inequality for `fllDist`**: for all words `x y z : Word m n`,
`fllDist x z ≤ fllDist x y + fllDist y z`. -/
theorem fllDist_triangle {m n : ℕ} (x y z : Word m n) :
    fllDist x z ≤ fllDist x y + fllDist y z := by
  set d₁ := fllDist x y
  set d₂ := fllDist y z
  by_cases hsum : n ≤ d₁ + d₂
  · exact (fllDist_le_length x z).trans hsum
  · have hlt : d₁ + d₂ < n := Nat.lt_of_not_ge hsum
    have hd₁ : d₁ ≤ n := fllDist_le_length x y
    have hd₂ : d₂ ≤ n := fllDist_le_length y z
    obtain ⟨u, hu⟩ := (fllDist_le_iff x y d₁).mp le_rfl
    rw [Finset.mem_inter, mem_deletionSphere_iff, mem_deletionSphere_iff] at hu
    obtain ⟨hu_x, ⟨ι₁, hι₁, hu_y⟩⟩ := hu
    obtain ⟨v, hv⟩ := (fllDist_le_iff y z d₂).mp le_rfl
    rw [Finset.mem_inter, mem_deletionSphere_iff, mem_deletionSphere_iff] at hv
    obtain ⟨⟨ι₂, hι₂, hv_y⟩, hv_z⟩ := hv
    let S₁ : Finset (Fin n) := Finset.univ.image ι₁
    let S₂ : Finset (Fin n) := Finset.univ.image ι₂
    have hS₁ : S₁.card = n - d₁ := by
      rw [Finset.card_image_of_injective _ hι₁.injective, Finset.card_univ, Fintype.card_fin]
    have hS₂ : S₂.card = n - d₂ := by
      rw [Finset.card_image_of_injective _ hι₂.injective, Finset.card_univ, Fintype.card_fin]
    have hUnion : (S₁ ∪ S₂).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hInter_sum := Finset.card_inter_add_card_union S₁ S₂
    have hcard : n - (d₁ + d₂) ≤ (S₁ ∩ S₂).card := by omega
    let e := (S₁ ∩ S₂).orderEmbOfFin rfl
    let castEmb : Fin (n - (d₁ + d₂)) ↪o Fin (S₁ ∩ S₂).card := Fin.castLEOrderEmb hcard
    let w : Word m (n - (d₁ + d₂)) := fun k ↦ y (e (castEmb k))
    have hmem_S₁ : ∀ k : Fin (n - (d₁ + d₂)), ∃ j : Fin (n - d₁), ι₁ j = e (castEmb k) := by
      intro k
      have hk := (Finset.orderEmbOfFin_mem (S₁ ∩ S₂) rfl (castEmb k))
      have hk1 : e (castEmb k) ∈ S₁ := (Finset.mem_inter.mp hk).1
      simpa [S₁] using hk1
    let g₁ : Fin (n - (d₁ + d₂)) → Fin (n - d₁) := fun k ↦ Classical.choose (hmem_S₁ k)
    have hg₁_spec : ∀ k, ι₁ (g₁ k) = e (castEmb k) :=
      fun k ↦ Classical.choose_spec (hmem_S₁ k)
    have hg₁_mono : StrictMono g₁ := by
      intro a b hab
      apply hι₁.lt_iff_lt.mp
      rw [hg₁_spec a, hg₁_spec b]
      exact e.strictMono (castEmb.strictMono hab)
    have hwu : IsSubsequence w u := ⟨g₁, hg₁_mono, by
      funext k
      rw [hu_y]
      exact congrArg y (hg₁_spec k).symm⟩
    have hmem_S₂ : ∀ k : Fin (n - (d₁ + d₂)), ∃ j : Fin (n - d₂), ι₂ j = e (castEmb k) := by
      intro k
      have hk := (Finset.orderEmbOfFin_mem (S₁ ∩ S₂) rfl (castEmb k))
      have hk2 : e (castEmb k) ∈ S₂ := (Finset.mem_inter.mp hk).2
      simpa [S₂] using hk2
    let g₂ : Fin (n - (d₁ + d₂)) → Fin (n - d₂) := fun k ↦ Classical.choose (hmem_S₂ k)
    have hg₂_spec : ∀ k, ι₂ (g₂ k) = e (castEmb k) :=
      fun k ↦ Classical.choose_spec (hmem_S₂ k)
    have hg₂_mono : StrictMono g₂ := by
      intro a b hab
      apply hι₂.lt_iff_lt.mp
      rw [hg₂_spec a, hg₂_spec b]
      exact e.strictMono (castEmb.strictMono hab)
    have hwv : IsSubsequence w v := ⟨g₂, hg₂_mono, by
      funext k
      rw [hv_y]
      exact congrArg y (hg₂_spec k).symm⟩
    rw [fllDist_le_iff]
    exact ⟨w, Finset.mem_inter.mpr ⟨
      (mem_deletionSphere_iff (d₁ + d₂) x w).mpr (isSubsequence_trans hwu hu_x),
      (mem_deletionSphere_iff (d₁ + d₂) z w).mpr (isSubsequence_trans hwv hv_z)⟩⟩

/-! ### 3. Measure-Theoretic and Conditional-Expectation Bridges -/

/-- The uniform probability measure on the finite alphabet `Fin m`. -/
@[nolint defsWithUnderscore]
noncomputable def uniformSymbolMeasure (m : ℕ) : Measure (Fin m) :=
  ((m : ℝ≥0∞)⁻¹) • (Measure.count : Measure (Fin m))

instance instIsProbabilityMeasureUniformSymbolMeasure {m : ℕ} [NeZero m] :
    IsProbabilityMeasure (uniformSymbolMeasure m) := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  constructor
  rw [uniformSymbolMeasure, smul_apply, smul_eq_mul, ← Finset.coe_univ,
    Measure.count_apply_finset, Finset.card_univ, Fintype.card_fin,
    ENNReal.inv_mul_cancel hm0 hm_top]

/-- Singleton measure under `uniformSymbolMeasure m`. -/
@[simp]
theorem uniformSymbolMeasure_singleton (m : ℕ) (a : Fin m) :
    uniformSymbolMeasure m {a} = (m : ℝ≥0∞)⁻¹ := by
  rw [uniformSymbolMeasure, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

/-- Real singleton measure under `uniformSymbolMeasure m`. -/
@[simp]
theorem uniformSymbolMeasure_real_singleton {m : ℕ} (a : Fin m) :
    (uniformSymbolMeasure m).real {a} = 1 / (m : ℝ) := by
  rw [Measure.real, uniformSymbolMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div]

/-- Singleton measure under `uniformWordMeasure m n`. -/
@[simp]
theorem uniformWordMeasure_singleton (m n : ℕ) (x : Word m n) :
    uniformWordMeasure m n {x} = ((m : ℝ≥0∞) ^ n)⁻¹ := by
  rw [uniformWordMeasure_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

/-- `uniformWordMeasure m n` equals the canonical product measure
`Measure.pi (fun _ : Fin n ↦ uniformSymbolMeasure m)` on `Word m n := Fin n → Fin m`. -/
theorem uniformWordMeasure_eq_pi {m n : ℕ} [NeZero m] :
    uniformWordMeasure m n = Measure.pi (fun _ : Fin n ↦ uniformSymbolMeasure m) := by
  rw [Measure.ext_iff_singleton]
  intro x
  rw [uniformWordMeasure_singleton, Measure.pi_singleton]
  simp [ENNReal.inv_pow]

/-- `uniformExpect g` equals the Bochner integral `∫ x, g x ∂(uniformWordMeasure m n)`. -/
theorem uniformExpect_eq_integral {m n : ℕ} (g : Word m n → ℝ) :
    uniformExpect g = ∫ x, g x ∂(uniformWordMeasure m n) := by
  rw [uniformExpect_def, uniformWordMeasure_def, integral_smul_measure, integral_count, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- Under `uniformWordMeasure m n`, almost-everywhere equality coincides with everywhere
equality because every singleton word has positive measure. -/
theorem ae_eq_iff_forall_eq_uniformWordMeasure {m n : ℕ} {β : Type*}
    {f₁ f₂ : Word m n → β} :
    f₁ =ᵐ[uniformWordMeasure m n] f₂ ↔ ∀ x, f₁ x = f₂ x := by
  constructor
  · intro h x
    rw [Filter.EventuallyEq, ae_iff] at h
    by_contra hne
    have hsub : ({x} : Set (Word m n)) ⊆ {y | ¬ f₁ y = f₂ y} := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      simpa [hy] using hne
    have h0 : uniformWordMeasure m n {x} = 0 := measure_mono_null hsub h
    have hpow_top : (m : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)
    rw [uniformWordMeasure_singleton, ENNReal.inv_eq_zero] at h0
    exact hpow_top h0
  · exact fun h ↦ Filter.Eventually.of_forall h

private theorem setIntegral_uniformWordMeasure_eq {m n : ℕ} (s : Set (Word m n))
    [DecidablePred (· ∈ s)] (f : Word m n → ℝ) :
    ∫ x in s, f x ∂(uniformWordMeasure m n) =
      (((m : ℝ) ^ n)⁻¹) * ∑ x ∈ (Finset.univ : Finset (Word m n)).filter (· ∈ s), f x := by
  have hs : s = ((Finset.univ : Finset (Word m n)).filter (· ∈ s) : Set (Word m n)) := by
    ext x
    simp
  rw [uniformWordMeasure_def, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  congr 1
  conv_lhs => rw [hs]
  rw [setIntegral_finset _ Integrable.of_finite]
  simp

private lemma sum_filter_prefixWord_card {m n i : ℕ} (hi : i ≤ n) (u : Word m i) :
    ((Finset.univ : Finset (Word m n)).filter (fun x ↦ prefixWord x i hi = u)).card =
      m ^ (n - i) := by
  have h1 := sum_filter_prefixWord_eq hi u (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Fintype.card_fin] at h1
  exact h1

/-- `wordDoobMartingale g i` is almost everywhere equal to the canonical Mathlib conditional
expectation `(uniformWordMeasure m n)[g | wordPrefixFiltration m n i]`. -/
theorem wordDoobMartingale_ae_eq_condExp {m n : ℕ} [NeZero m] (g : Word m n → ℝ) (i : ℕ) :
    wordDoobMartingale g i =ᵐ[uniformWordMeasure m n]
      (uniformWordMeasure m n)[g | wordPrefixFiltration m n i] := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hm_le : (wordPrefixFiltration m n i) ≤ (inferInstance : MeasurableSpace (Word m n)) :=
    (wordPrefixFiltration m n).le i
  have hsm : StronglyMeasurable[wordPrefixFiltration m n i] (wordDoobMartingale g i) :=
    (martingale_wordDoobMartingale g).stronglyAdapted i
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_le Integrable.of_finite
    (fun s _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_) hsm.aestronglyMeasurable
  rcases hs with ⟨t, _, rfl⟩
  classical
  let i' := min i n
  have hi' : i' ≤ n := min_le_right i n
  rw [setIntegral_uniformWordMeasure_eq _ (wordDoobMartingale g i),
    setIntegral_uniformWordMeasure_eq _ g]
  congr 1
  have hbiUnion :
      (Finset.univ : Finset (Word m n)).filter
          (fun x ↦ x ∈ (fun y : Word m n ↦ prefixWord y i' hi') ⁻¹' t) =
        ((Finset.univ : Finset (Word m i')).filter (· ∈ t)).biUnion (fun u ↦
          (Finset.univ : Finset (Word m n)).filter (fun x ↦ prefixWord x i' hi' = u)) := by
    ext x
    simp
  have hdisj :
      (((Finset.univ : Finset (Word m i')).filter (· ∈ t)) : Set (Word m i')).PairwiseDisjoint
        (fun u ↦ (Finset.univ : Finset (Word m n)).filter
          (fun x ↦ prefixWord x i' hi' = u)) := by
    intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hne (hx1.symm.trans hx2)
  rw [hbiUnion, Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hconst :
      ∀ x ∈ (Finset.univ : Finset (Word m n)).filter (fun x ↦ prefixWord x i' hi' = u),
        wordDoobMartingale g i x =
          (∑ y ∈ (Finset.univ : Finset (Word m n)).filter
            (fun y ↦ prefixWord y i' hi' = u), g y) / ((m : ℝ) ^ (n - i')) := by
    intro x hx
    have hxu : prefixWord x (min i n) (min_le_right i n) = u := (Finset.mem_filter.mp hx).2
    rw [wordDoobMartingale_def, hxu]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    sum_filter_prefixWord_card hi' u, Nat.cast_pow,
    mul_div_cancel₀ _ (pow_ne_zero (n - i') hm_ne)]

/-- Pointwise identification of `wordDoobMartingale g i` with the canonical Mathlib conditional
expectation `(uniformWordMeasure m n)[g | wordPrefixFiltration m n i]`. -/
theorem wordDoobMartingale_eq_condExp {m n : ℕ} [NeZero m] (g : Word m n → ℝ) (i : ℕ) :
    wordDoobMartingale g i = (uniformWordMeasure m n)[g | wordPrefixFiltration m n i] :=
  funext (ae_eq_iff_forall_eq_uniformWordMeasure.mp (wordDoobMartingale_ae_eq_condExp g i))

private lemma condUniformCoord_eq_condExp {m n : ℕ} [NeZero m] (hn : 0 < n) (idx : Fin n)
    (g : Word m n → ℝ) :
    (fun x : Word m n ↦
        (∑ y ∈ (Finset.univ : Finset (Word m n)).filter (fun y ↦ y idx = x idx), g y) /
          ((m : ℝ) ^ (n - 1))) =
      (uniformWordMeasure m n)[g |
        MeasurableSpace.comap (fun y : Word m n ↦ y idx) inferInstance] := by
  let F : Word m n → ℝ := fun x ↦
    (∑ y ∈ (Finset.univ : Finset (Word m n)).filter (fun y ↦ y idx = x idx), g y) /
      ((m : ℝ) ^ (n - 1))
  have hm_le :
      MeasurableSpace.comap (fun y : Word m n ↦ y idx) inferInstance ≤
        (inferInstance : MeasurableSpace (Word m n)) := by
    rintro s ⟨_, _, rfl⟩
    exact MeasurableSet.of_discrete
  have hproj :
      @Measurable (Word m n) (Fin m)
        (MeasurableSpace.comap (fun y : Word m n ↦ y idx) inferInstance) inferInstance
        (fun y : Word m n ↦ y idx) :=
    fun _ ht ↦ ⟨_, ht, rfl⟩
  have hsm :
      StronglyMeasurable[MeasurableSpace.comap (fun y : Word m n ↦ y idx) inferInstance] F := by
    let U : Fin m → ℝ := fun a ↦
      (∑ y ∈ (Finset.univ : Finset (Word m n)).filter (fun y ↦ y idx = a), g y) /
        ((m : ℝ) ^ (n - 1))
    change StronglyMeasurable[MeasurableSpace.comap (fun y : Word m n ↦ y idx) inferInstance]
      (U ∘ fun x : Word m n ↦ x idx)
    exact StronglyMeasurable.of_discrete.comp_measurable hproj
  have hae :
      F =ᵐ[uniformWordMeasure m n]
        (uniformWordMeasure m n)[g |
          MeasurableSpace.comap (fun y : Word m n ↦ y idx) inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm_le Integrable.of_finite
      (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_) hsm.aestronglyMeasurable
    rcases hs with ⟨t, _, rfl⟩
    classical
    rw [setIntegral_uniformWordMeasure_eq _ F, setIntegral_uniformWordMeasure_eq _ g]
    congr 1
    have hbiUnion :
        (Finset.univ : Finset (Word m n)).filter
            (fun x ↦ x ∈ (fun y : Word m n ↦ y idx) ⁻¹' t) =
          ((Finset.univ : Finset (Fin m)).filter (· ∈ t)).biUnion (fun a ↦
            (Finset.univ : Finset (Word m n)).filter (fun x ↦ x idx = a)) := by
      ext x
      simp
    have hdisj :
        (((Finset.univ : Finset (Fin m)).filter (· ∈ t)) : Set (Fin m)).PairwiseDisjoint
          (fun a ↦ (Finset.univ : Finset (Word m n)).filter (fun x ↦ x idx = a)) := by
      intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
    rw [hbiUnion, Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hconst :
        ∀ x ∈ (Finset.univ : Finset (Word m n)).filter (fun x ↦ x idx = a),
          F x =
            (∑ y ∈ (Finset.univ : Finset (Word m n)).filter (fun y ↦ y idx = a), g y) /
              ((m : ℝ) ^ (n - 1)) := by
      intro x hx
      have hxa : x idx = a := (Finset.mem_filter.mp hx).2
      dsimp [F]
      rw [hxa]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_fiber :
        ((Finset.univ : Finset (Word m n)).filter (fun x ↦ x idx = a)).card = m ^ (n - 1) := by
      have hm_ne : m ≠ 0 := NeZero.ne m
      have hsum := sum_filter_coord_eq_of_perm_invariant (m := m) (n := n)
        (g := fun _ ↦ (1 : ℕ)) (fun _ _ ↦ rfl) idx a
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Fintype.card_fin] at hsum
      have hpow : m ^ n = m * m ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [hpow] at hsum
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hm_ne) hsum
    have hm_ne_real : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    rw [hcard_fiber, Nat.cast_pow, mul_div_cancel₀ _ (pow_ne_zero (n - 1) hm_ne_real)]
  exact funext (ae_eq_iff_forall_eq_uniformWordMeasure.mp hae)

/-- `condUniformExpectFirst` coincides with the canonical Mathlib conditional expectation given the
first coordinate `y ⟨0, hn⟩`. -/
theorem condUniformExpectFirst_eq_condExp {m n : ℕ} [NeZero m] (hn : 0 < n)
    (g : Word m n → ℝ) (x : Word m n) :
    condUniformExpectFirst hn g (x ⟨0, hn⟩) =
      ((uniformWordMeasure m n)[g |
        MeasurableSpace.comap (fun y : Word m n ↦ y ⟨0, hn⟩) inferInstance]) x := by
  exact congrFun (condUniformCoord_eq_condExp hn ⟨0, hn⟩ g) x

/-- `condUniformExpectLast` coincides with the canonical Mathlib conditional expectation given the
last coordinate `y ⟨n - 1, _⟩`. -/
theorem condUniformExpectLast_eq_condExp {m n : ℕ} [NeZero m] (hn : 0 < n)
    (g : Word m n → ℝ) (x : Word m n) :
    condUniformExpectLast hn g (x ⟨n - 1, by omega⟩) =
      ((uniformWordMeasure m n)[g |
        MeasurableSpace.comap (fun y : Word m n ↦ y ⟨n - 1, by omega⟩) inferInstance]) x := by
  exact congrFun (condUniformCoord_eq_condExp hn ⟨n - 1, by omega⟩ g) x

/-- **Lemma 2.2(1) (Eq. (1)) in canonical `MeasureTheory.condExp`
form**: for $m > 1$ and $n > 0$, $\mathbb{E}[h(\boldsymbol{x}) \mid x_1] = 2 - m^{-(n-1)}$. -/
theorem condExp_firstAltLen_eq {m n : ℕ} (hm : 1 < m) (hn : 0 < n) :
    (uniformWordMeasure m n)[fun y : Word m n ↦ (firstAltLen y : ℝ) |
        MeasurableSpace.comap (fun y : Word m n ↦ y ⟨0, hn⟩) inferInstance] =
      fun _ ↦ 2 - 1 / ((m : ℝ) ^ (n - 1)) := by
  have : NeZero m := ⟨by omega⟩
  funext x
  rw [← condUniformExpectFirst_eq_condExp hn (fun y : Word m n ↦ (firstAltLen y : ℝ)) x]
  exact (condExpect_firstAltLen hm hn (x ⟨0, hn⟩)).2

/-- **Lemma 2.2(2) (Eq. (2)) in canonical `MeasureTheory.condExp`
form**: for $m > 1$ and $n > 0$, $\mathbb{E}[t(\boldsymbol{x}) \mid x_n] = 2 - m^{-(n-1)}$. -/
theorem condExp_lastAltLen_eq {m n : ℕ} (hm : 1 < m) (hn : 0 < n) :
    (uniformWordMeasure m n)[fun y : Word m n ↦ (lastAltLen y : ℝ) |
        MeasurableSpace.comap (fun y : Word m n ↦ y ⟨n - 1, by omega⟩) inferInstance] =
      fun _ ↦ 2 - 1 / ((m : ℝ) ^ (n - 1)) := by
  have : NeZero m := ⟨by omega⟩
  funext x
  rw [← condUniformExpectLast_eq_condExp hn (fun y : Word m n ↦ (lastAltLen y : ℝ)) x]
  exact (condExpect_lastAltLen hm hn (x ⟨n - 1, by omega⟩)).2

end Papers.arxiv_2204_02201
