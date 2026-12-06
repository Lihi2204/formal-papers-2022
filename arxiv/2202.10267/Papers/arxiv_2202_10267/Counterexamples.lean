module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Rey, "Greedy approximation
   algorithms for sparse collections", arXiv:2202.10267, https://arxiv.org/abs/2202.10267, DOI:
   https://doi.org/10.5565/publmat6812411. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Papers.arxiv_2202_10267.Defs

/-!
# Counterexamples to Splitting Carleson Collections

This module formalizes the two lower-bound counterexamples from Section 1 and Section 4 of
Guillermo Rey, *Greedy approximation algorithms for sparse collections* (`arXiv:2202.10267`),
under standard Lean axioms:

1. **General measurable sets on `ℝ`**: the collection `counterSet1 lam m` shows that for every
   `lam ≥ 2` and `N ≥ 1`, there exists a finite collection of Lebesgue-measurable subsets of `ℝ`
   with Carleson constant at most `lam` such that every `N`-partition (and every `N`-cover)
   contains a subcollection with Carleson constant at least `lam / 2`.
2. **Dyadic rectangles in `ℝ^d` (`2 ≤ d`)**: the staircase rectangles `stairsRect m j` and
   point-mass measure `stairsMeasure d` show that there exists a Borel measure on `ℝ^d` for which,
   for every `N ≥ 1` and `Λ ≥ 2`, there is a finite collection of dyadic rectangles with Carleson
   constant at most `Λ` that cannot be partitioned (or covered) into `N` subcollections all
   having Carleson constant below `Λ / 2`.

## Main declarations

* `Papers.arxiv_2202_10267.counterSet1`, `Papers.arxiv_2202_10267.split_counter1`,
  `Papers.arxiv_2202_10267.split_counter1_cover`, `Papers.arxiv_2202_10267.no_split_theorem`.
* `Papers.arxiv_2202_10267.dyadicRectangle`, `Papers.arxiv_2202_10267.IsDyadicRectangle`,
  `Papers.arxiv_2202_10267.stairsRect`, `Papers.arxiv_2202_10267.stairsDisjointPart`,
  `Papers.arxiv_2202_10267.stairsOrigin`, `Papers.arxiv_2202_10267.stairsPt`,
  `Papers.arxiv_2202_10267.stairsMeasure`.
* `Papers.arxiv_2202_10267.carlesonConst_stairsRect_le`,
  `Papers.arxiv_2202_10267.le_carlesonConst_stairsRect`,
  `Papers.arxiv_2202_10267.dyadic_rectangle_no_split`,
  `Papers.arxiv_2202_10267.dyadic_rectangle_no_split_cover`.

## Source correspondence

Corresponds to `snippet.tex` (`arXiv:2202.10267`):

* Section 1 and Section 4 (Theorem B at `snippet.tex:299-306`, Theorem 4.3 at
  `snippet.tex:736-743`): `counterSet1`, `split_counter1`, `split_counter1_cover`,
  `no_split_theorem` (indexing `m + 1` in `counterSet1 lam m` aligns with `m ≥ 1` on
  `snippet.tex:745-748`).
* Section 4 (Theorem 4.4 at `snippet.tex:780-889`, Figure 1, Eqs. `(4.6)` and `(4.7)`):
  `dyadicRectangle`, `IsDyadicRectangle`, `stairsRect`, `stairsDisjointPart`, `stairsOrigin`,
  `stairsPt`, `stairsMeasure`, `carlesonConst_stairsRect_le`, `le_carlesonConst_stairsRect`,
  `dyadic_rectangle_no_split`, `dyadic_rectangle_no_split_cover`.

## Formalization Notes

* In Theorem 4.4 (`snippet.tex:780-784`), the dimension hypothesis `2 ≤ d` is omitted from the
  theorem statement even though the proof constructs `R_m^j = [0, 2^m) × [j, j + 2^{-m})` in two
  coordinates; the dyadic rectangle theorems here require `2 ≤ d` (and `d = 1`, `d = 0` fail as
  disproved in `ErrataCounterexamples.lean`).
-/

public noncomputable section

namespace Papers.arxiv_2202_10267

open Filter MeasureTheory Set
open PaperLib PaperLib.MeasureTheory
open scoped ENNReal

section RealCounterexample

/-- The counterexample set `R_{m+1} = [0, 1) ∪ [m + 1, m + 1 + (lam - 1)⁻¹)` on `ℝ`. -/
def counterSet1 (lam : ℝ) (m : ℕ) : Set ℝ :=
  Set.Ico 0 1 ∪ Set.Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + (lam - 1)⁻¹)

theorem counterSet1_def (lam : ℝ) (m : ℕ) :
    counterSet1 lam m = Set.Ico 0 1 ∪ Set.Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + (lam - 1)⁻¹) := by
  rfl

@[simp, grind =]
theorem mem_counterSet1 {lam : ℝ} {m : ℕ} {x : ℝ} :
    x ∈ counterSet1 lam m ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∨ x ∈ Set.Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + (lam - 1)⁻¹) :=
  Iff.rfl

@[measurability]
theorem measurableSet_counterSet1 (lam : ℝ) (m : ℕ) : MeasurableSet (counterSet1 lam m) :=
  measurableSet_Ico.union measurableSet_Ico

private lemma disjoint_Ico_counterSet1 (lam : ℝ) (m : ℕ) :
    Disjoint (Set.Ico (0 : ℝ) 1) (Set.Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + (lam - 1)⁻¹)) := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith [hx0.2, hx1.1]

private lemma pairwiseDisjoint_counterSet1Tail {lam : ℝ} (hlam : 2 ≤ lam) :
    Pairwise fun m₁ m₂ : ℕ ↦
      Disjoint (Set.Ico ((m₁ : ℝ) + 1) ((m₁ : ℝ) + 1 + (lam - 1)⁻¹))
        (Set.Ico ((m₂ : ℝ) + 1) ((m₂ : ℝ) + 1 + (lam - 1)⁻¹)) := by
  have hinv_le : (lam - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hordered : ∀ {a b : ℕ}, a < b →
      Disjoint (Set.Ico ((a : ℝ) + 1) ((a : ℝ) + 1 + (lam - 1)⁻¹))
        (Set.Ico ((b : ℝ) + 1) ((b : ℝ) + 1 + (lam - 1)⁻¹)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    linarith [hxa.2, hxb.1, hinv_le]
  intro m₁ m₂ hne
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact hordered hlt
  · exact (hne rfl).elim
  · exact (hordered hgt).symm

theorem volume_counterSet1 {lam : ℝ} (hlam : 1 < lam) (m : ℕ) :
    volume (counterSet1 lam m) = ENNReal.ofReal (1 + (lam - 1)⁻¹) := by
  have hpos : 0 < (lam - 1)⁻¹ := inv_pos.2 (by linarith)
  rw [counterSet1, measure_union (disjoint_Ico_counterSet1 lam m) measurableSet_Ico,
    Real.volume_Ico, Real.volume_Ico, sub_zero, add_sub_cancel_left,
    ← ENNReal.ofReal_add zero_le_one hpos.le]

private lemma volume_counterSet1Tail (lam : ℝ) (m : ℕ) :
    volume (Set.Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + (lam - 1)⁻¹)) =
      ENNReal.ofReal ((lam - 1)⁻¹) := by
  rw [Real.volume_Ico, add_sub_cancel_left]

private lemma inv_lam_mul_volume_counterSet1 {lam : ℝ} (hlam : 2 ≤ lam) (m : ℕ) :
    (ENNReal.ofReal lam)⁻¹ * volume (counterSet1 lam m) ≤
      volume (Set.Ico ((m : ℝ) + 1) ((m : ℝ) + 1 + (lam - 1)⁻¹)) := by
  have h1 : 1 < lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hsub_pos : 0 < lam - 1 := by linarith
  rw [volume_counterSet1 h1 m, volume_counterSet1Tail lam m,
    ← ENNReal.ofReal_inv_of_pos hlam_pos, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h1_add : 1 + (lam - 1)⁻¹ = lam * (lam - 1)⁻¹ := by
    calc 1 + (lam - 1)⁻¹ = (lam - 1) * (lam - 1)⁻¹ + (lam - 1)⁻¹ := by
          rw [mul_inv_cancel₀ hsub_pos.ne']
      _ = lam * (lam - 1)⁻¹ := by ring
  rw [h1_add, ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]

theorem carlesonConst_counterSet1_le {lam : ℝ} (hlam : 2 ≤ lam) (M : ℕ) :
    carlesonConst volume (fun m : Fin M ↦ counterSet1 lam m.1) ≤ ENNReal.ofReal lam := by
  have h1 : 1 < lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hη0 : (ENNReal.ofReal lam)⁻¹ ≠ 0 := by simp
  have hηtop : (ENNReal.ofReal lam)⁻¹ ≠ ⊤ := by simp [hlam_pos]
  have hsp : IsSparse volume (fun m : Fin M ↦ counterSet1 lam m.1) (ENNReal.ofReal lam)⁻¹ :=
    isSparse_of_exists_disjoint
      (fun m : Fin M ↦ Set.Ico ((m.1 : ℝ) + 1) ((m.1 : ℝ) + 1 + (lam - 1)⁻¹))
      (fun _ ↦ measurableSet_Ico)
      (fun _ ↦ Set.subset_union_right)
      (fun _ _ hne ↦ pairwiseDisjoint_counterSet1Tail hlam (Fin.val_ne_of_ne hne))
      (fun m ↦ inv_lam_mul_volume_counterSet1 hlam m.1)
  have hfin : ∀ m : Fin M, volume (counterSet1 lam m.1) ≠ ⊤ := fun m ↦ by
    rw [volume_counterSet1 h1 m.1]; exact ENNReal.ofReal_ne_top
  exact (carlesonConst_le_inv_of_isSparse (fun m : Fin M ↦ measurableSet_counterSet1 lam m.1)
    hfin hη0 hηtop hsp).trans_eq (inv_inv _)

private lemma exists_card_ge_of_biUnion_eq_univ {M N C : ℕ} (hN : 1 ≤ N) (hM : N * C ≤ M)
    (F : Fin N → Finset (Fin M)) (hF : Finset.univ.biUnion F = Finset.univ) :
    ∃ i : Fin N, C ≤ (F i).card := by
  by_contra hall
  push Not at hall
  have hsum1 : M ≤ ∑ i : Fin N, (F i).card := by
    calc M = (Finset.univ : Finset (Fin M)).card := (Finset.card_fin M).symm
      _ = (Finset.univ.biUnion F).card := by rw [hF]
      _ ≤ ∑ i : Fin N, (F i).card := Finset.card_biUnion_le
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum2 : ∑ i : Fin N, (F i).card < ∑ _i : Fin N, C :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hall i
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum2
  omega

/-- Cover version of Theorem B (`snippet.tex:299-306`) and Theorem 4.3 (`snippet.tex:736-743`):
any `N`-cover of the constructed collection `counterSet1 lam` contains a subcollection with
Carleson constant at least `lam / 2`. -/
theorem split_counter1_cover {lam : ℝ} (hlam : 2 ≤ lam) {N : ℕ} (hN : 1 ≤ N) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ R : Fin M → Set ℝ,
      (∀ m, MeasurableSet (R m)) ∧ (∀ m, volume (R m) ≠ ⊤) ∧
      carlesonConst volume R ≤ ENNReal.ofReal lam ∧
      ∀ S : Fin N → Set (Fin M), (⋃ i, S i = Set.univ) →
        ∃ i : Fin N, ENNReal.ofReal (lam / 2) ≤ carlesonConst volume (fun k : S i ↦ R k.1) := by
  classical
  let C : ℕ := Nat.ceil (lam - 1)
  have hC1 : 1 ≤ C := Nat.one_le_ceil_iff.2 (by linarith)
  have hlam_C : lam - 1 ≤ (C : ℝ) := Nat.le_ceil (lam - 1)
  let M : ℕ := N * C
  have hM : 1 ≤ M := Nat.mul_pos hN hC1
  refine ⟨M, hM, fun m : Fin M ↦ counterSet1 lam m.1,
    fun m ↦ measurableSet_counterSet1 lam m.1, fun m ↦ ?_,
    carlesonConst_counterSet1_le hlam M, fun S hS ↦ ?_⟩
  · rw [volume_counterSet1 (by linarith) m.1]; exact ENNReal.ofReal_ne_top
  · let F : Fin N → Finset (Fin M) := fun i ↦ Finset.univ.filter fun m : Fin M ↦ m ∈ S i
    have hFcov : Finset.univ.biUnion F = Finset.univ := by
      ext m
      simp only [F, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      have hm : m ∈ ⋃ i, S i := by rw [hS]; exact Set.mem_univ m
      exact Set.mem_iUnion.1 hm
    obtain ⟨i, hiC⟩ := exists_card_ge_of_biUnion_eq_univ hN (le_rfl : N * C ≤ M) F hFcov
    refine ⟨i, ?_⟩
    have hcard : Fintype.card (S i) = (F i).card := by
      simp [F]
    have hK_pos : 1 ≤ Fintype.card (S i) := by omega
    have hK_ge : lam - 1 ≤ (Fintype.card (S i) : ℝ) :=
      hlam_C.trans (by exact_mod_cast hcard ▸ hiC)
    let R_sub : S i → Set ℝ := fun k ↦ counterSet1 lam k.1.1
    let G : Finset (S i) := Finset.univ
    have hG_card : G.card = Fintype.card (S i) := Finset.card_univ
    have h1 : 1 < lam := by linarith
    have hsub_pos : 0 < lam - 1 := by linarith
    have hinv_pos : 0 < (lam - 1)⁻¹ := inv_pos.2 hsub_pos
    have hnum : ∑ k ∈ G, volume (R_sub k) =
        ENNReal.ofReal ((G.card : ℝ) * (1 + (lam - 1)⁻¹)) := by
      simp_rw [R_sub, volume_counterSet1 h1]
      rw [Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast G.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hsh_le : volume (shadow R_sub (G : Set (S i))) ≤
        ENNReal.ofReal (1 + (G.card : ℝ) * (lam - 1)⁻¹) := by
      have hsh_eq : shadow R_sub (G : Set (S i)) =
          Set.Ico (0 : ℝ) 1 ∪
            ⋃ k ∈ G, Set.Ico ((k.1.1 : ℝ) + 1) ((k.1.1 : ℝ) + 1 + (lam - 1)⁻¹) := by
        ext x
        simp only [mem_shadow, Finset.mem_coe, R_sub, mem_counterSet1, mem_union, mem_iUnion,
          exists_prop]
        constructor
        · rintro ⟨k, hk, hxk | hxk⟩
          · exact Or.inl hxk
          · exact Or.inr ⟨k, hk, hxk⟩
        · rintro (hx | ⟨k, hk, hxk⟩)
          · have hGne : G.Nonempty := by rw [← Finset.card_pos, hG_card]; omega
            obtain ⟨k₀, hk₀⟩ := hGne
            exact ⟨k₀, hk₀, Or.inl hx⟩
          · exact ⟨k, hk, Or.inr hxk⟩
      rw [hsh_eq]
      calc volume (Set.Ico (0 : ℝ) 1 ∪
              ⋃ k ∈ G, Set.Ico ((k.1.1 : ℝ) + 1) ((k.1.1 : ℝ) + 1 + (lam - 1)⁻¹))
          ≤ volume (Set.Ico (0 : ℝ) 1) +
              volume (⋃ k ∈ G, Set.Ico ((k.1.1 : ℝ) + 1) ((k.1.1 : ℝ) + 1 + (lam - 1)⁻¹)) :=
            measure_union_le _ _
        _ ≤ 1 + ∑ k ∈ G, volume (Set.Ico ((k.1.1 : ℝ) + 1) ((k.1.1 : ℝ) + 1 + (lam - 1)⁻¹)) := by
            gcongr
            · rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
            · exact measure_biUnion_finset_le G _
        _ = 1 + (G.card : ℝ≥0∞) * ENNReal.ofReal ((lam - 1)⁻¹) := by
            congr 1
            simp_rw [Real.volume_Ico, add_sub_cancel_left]
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal (1 + (G.card : ℝ) * (lam - 1)⁻¹) := by
            rw [← ENNReal.ofReal_natCast G.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    have hsh_pos : 0 < volume (shadow R_sub (G : Set (S i))) := by
      have hGne : G.Nonempty := by rw [← Finset.card_pos, hG_card]; omega
      obtain ⟨k₀, hk₀⟩ := hGne
      have hIco_sub : Set.Ico (0 : ℝ) 1 ⊆ shadow R_sub (G : Set (S i)) := by
        calc Set.Ico (0 : ℝ) 1 ⊆ R_sub k₀ := Set.subset_union_left
          _ ⊆ shadow R_sub (G : Set (S i)) := subset_shadow hk₀
      calc (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = volume (Set.Ico (0 : ℝ) 1) := by rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
        _ ≤ volume (shadow R_sub (G : Set (S i))) := measure_mono hIco_sub
    have hsh_pos' : 0 < 1 + (G.card : ℝ) * (lam - 1)⁻¹ := by positivity
    have hratio : lam / 2 ≤ (G.card : ℝ) * (1 + (lam - 1)⁻¹) /
        (1 + (G.card : ℝ) * (lam - 1)⁻¹) := by
      have hK_real : 1 ≤ (G.card : ℝ) * (lam - 1)⁻¹ := by
        have h1' : lam - 1 ≤ (G.card : ℝ) := by simpa [hG_card] using hK_ge
        calc (1 : ℝ) = (lam - 1) * (lam - 1)⁻¹ := (mul_inv_cancel₀ hsub_pos.ne').symm
          _ ≤ (G.card : ℝ) * (lam - 1)⁻¹ := mul_le_mul_of_nonneg_right h1' hinv_pos.le
      have hden_le : 1 + (G.card : ℝ) * (lam - 1)⁻¹ ≤ 2 * ((G.card : ℝ) * (lam - 1)⁻¹) := by
        linarith
      have hG_pos : (0 : ℝ) < (G.card : ℝ) := by
        exact_mod_cast (by omega : 0 < G.card)
      calc lam / 2 = (1 + (lam - 1)⁻¹) / (2 * (lam - 1)⁻¹) := by
            field_simp [hsub_pos.ne']
            ring
        _ = (G.card : ℝ) * (1 + (lam - 1)⁻¹) / (2 * ((G.card : ℝ) * (lam - 1)⁻¹)) := by
            field_simp [hG_pos.ne', hsub_pos.ne']
        _ ≤ (G.card : ℝ) * (1 + (lam - 1)⁻¹) / (1 + (G.card : ℝ) * (lam - 1)⁻¹) := by
            exact div_le_div_of_nonneg_left (by positivity) hsh_pos' hden_le
    calc ENNReal.ofReal (lam / 2)
        ≤ ENNReal.ofReal ((G.card : ℝ) * (1 + (lam - 1)⁻¹) /
            (1 + (G.card : ℝ) * (lam - 1)⁻¹)) := ENNReal.ofReal_le_ofReal hratio
      _ = ENNReal.ofReal ((G.card : ℝ) * (1 + (lam - 1)⁻¹)) /
            ENNReal.ofReal (1 + (G.card : ℝ) * (lam - 1)⁻¹) :=
          ENNReal.ofReal_div_of_pos hsh_pos'
      _ ≤ (∑ k ∈ G, volume (R_sub k)) / volume (shadow R_sub (G : Set (S i))) := by
          rw [hnum]
          exact ENNReal.div_le_div_left hsh_le _
      _ = avgHeight volume R_sub G := (avgHeight_def volume R_sub G).symm
      _ ≤ carlesonConst volume R_sub := avgHeight_le_carlesonConst volume R_sub G

/-- Theorem B: no splitting into `N` subcollections can reduce the
Carleson constant below `lam / 2` for general measurable collections on `ℝ`. -/
theorem no_split_theorem {lam : ℝ} (hlam : 2 ≤ lam) {N : ℕ} (hN : 1 ≤ N) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ R : Fin M → Set ℝ,
      (∀ m, MeasurableSet (R m)) ∧ (∀ m, volume (R m) ≠ ⊤) ∧
      carlesonConst volume R ≤ ENNReal.ofReal lam ∧
      ∀ S : Fin N → Set (Fin M), (⋃ i, S i = Set.univ) →
        ∃ i : Fin N, ENNReal.ofReal (lam / 2) ≤ carlesonConst volume (fun k : S i ↦ R k.1) :=
  split_counter1_cover hlam hN

/-- Theorem 4.3 (`snippet.tex:736-743`): partition version of the 1D counterexample. -/
theorem split_counter1 {lam : ℝ} (hlam : 2 ≤ lam) {N : ℕ} (hN : 1 ≤ N) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ R : Fin M → Set ℝ,
      (∀ m, MeasurableSet (R m)) ∧ (∀ m, volume (R m) ≠ ⊤) ∧
      carlesonConst volume R ≤ ENNReal.ofReal lam ∧
      ∀ c : Fin M → Fin N,
        ∃ i : Fin N, ENNReal.ofReal (lam / 2) ≤
          carlesonConst volume (fun k : {m : Fin M // c m = i} ↦ R k.1) := by
  obtain ⟨M, hM, R, hmeas, hfin, hcar, hcov⟩ := split_counter1_cover hlam hN
  refine ⟨M, hM, R, hmeas, hfin, hcar, fun c ↦ ?_⟩
  let S : Fin N → Set (Fin M) := fun i ↦ {m : Fin M | c m = i}
  have hS : ⋃ i, S i = Set.univ := by
    ext m
    simp [S]
  exact hcov S hS

end RealCounterexample

section DyadicRectangleCounterexample

/-- A `d`-dimensional axis-parallel dyadic rectangle `∏ k, [a_k 2^{-ℓ_k}, (a_k + 1) 2^{-ℓ_k})`. -/
def dyadicRectangle {d : ℕ} (ℓ a : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun k ↦ MeasureTheory.dyadicInterval1D (ℓ k) (a k)

theorem dyadicRectangle_def {d : ℕ} (ℓ a : Fin d → ℤ) :
    dyadicRectangle ℓ a = Set.pi Set.univ fun k ↦ MeasureTheory.dyadicInterval1D (ℓ k) (a k) := by
  rfl

@[simp, grind =]
theorem mem_dyadicRectangle {d : ℕ} {ℓ a : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ dyadicRectangle ℓ a ↔ ∀ k, x k ∈ MeasureTheory.dyadicInterval1D (ℓ k) (a k) := by
  simp [dyadicRectangle]

private lemma measurableSet_dyadicInterval1D (ℓ a : ℤ) :
    MeasurableSet (dyadicInterval1D ℓ a) := by
  rw [dyadicInterval1D_def]
  exact measurableSet_Ico

@[measurability]
theorem measurableSet_dyadicRectangle {d : ℕ} (ℓ a : Fin d → ℤ) :
    MeasurableSet (dyadicRectangle ℓ a) :=
  MeasurableSet.univ_pi fun k ↦ measurableSet_dyadicInterval1D (ℓ k) (a k)

/-- Predicate asserting that `S ⊆ ℝ^d` is an axis-parallel dyadic rectangle. -/
def IsDyadicRectangle {d : ℕ} (S : Set (Fin d → ℝ)) : Prop :=
  ∃ ℓ a : Fin d → ℤ, S = dyadicRectangle ℓ a

theorem isDyadicRectangle_iff {d : ℕ} (S : Set (Fin d → ℝ)) :
    IsDyadicRectangle S ↔ ∃ ℓ a : Fin d → ℤ, S = dyadicRectangle ℓ a :=
  Iff.rfl

theorem IsDyadicRectangle.measurableSet {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : IsDyadicRectangle S) : MeasurableSet S := by
  rcases hS with ⟨ℓ, a, rfl⟩
  exact measurableSet_dyadicRectangle ℓ a

/-- The dyadic staircase rectangle `R_m^j = [0, 2^m) × [j, j + 2^{-m}) × [0, 1)^{d-2}`. -/
def stairsRect {d : ℕ} (m j : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun k ↦
    if k.1 = 0 then Set.Ico (0 : ℝ) ((2 : ℝ) ^ m)
    else if k.1 = 1 then Set.Ico (j : ℝ) ((j : ℝ) + (2 : ℝ) ^ (-(m : ℤ)))
    else Set.Ico (0 : ℝ) 1

theorem stairsRect_def {d : ℕ} (m j : ℕ) :
    stairsRect (d := d) m j =
      Set.pi Set.univ fun k ↦
        if k.1 = 0 then Set.Ico (0 : ℝ) ((2 : ℝ) ^ m)
        else if k.1 = 1 then Set.Ico (j : ℝ) ((j : ℝ) + (2 : ℝ) ^ (-(m : ℤ)))
        else Set.Ico (0 : ℝ) 1 := by
  rfl

@[simp, grind =]
theorem mem_stairsRect {d : ℕ} {m j : ℕ} {x : Fin d → ℝ} :
    x ∈ stairsRect (d := d) m j ↔
      ∀ k, x k ∈
        if k.1 = 0 then Set.Ico (0 : ℝ) ((2 : ℝ) ^ m)
        else if k.1 = 1 then Set.Ico (j : ℝ) ((j : ℝ) + (2 : ℝ) ^ (-(m : ℤ)))
        else Set.Ico (0 : ℝ) 1 := by
  simp [stairsRect]

@[measurability]
theorem measurableSet_stairsRect {d : ℕ} (m j : ℕ) : MeasurableSet (stairsRect (d := d) m j) :=
  MeasurableSet.univ_pi fun k ↦ by split_ifs <;> exact measurableSet_Ico

/-- The pairwise-disjoint corner region
`E(R_m^j) = [2^{m-1}, 2^m) × [j + 2^{-m-1}, j + 2^{-m}) × [0, 1)^{d-2}`. -/
def stairsDisjointPart {d : ℕ} (m j : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun k ↦
    if k.1 = 0 then Set.Ico ((2 : ℝ) ^ ((m : ℤ) - 1)) ((2 : ℝ) ^ (m : ℤ))
    else if k.1 = 1 then
      Set.Ico ((j : ℝ) + (2 : ℝ) ^ (-(m : ℤ) - 1)) ((j : ℝ) + (2 : ℝ) ^ (-(m : ℤ)))
    else Set.Ico (0 : ℝ) 1

theorem stairsDisjointPart_def {d : ℕ} (m j : ℕ) :
    stairsDisjointPart (d := d) m j =
      Set.pi Set.univ fun k ↦
        if k.1 = 0 then Set.Ico ((2 : ℝ) ^ ((m : ℤ) - 1)) ((2 : ℝ) ^ (m : ℤ))
        else if k.1 = 1 then
          Set.Ico ((j : ℝ) + (2 : ℝ) ^ (-(m : ℤ) - 1)) ((j : ℝ) + (2 : ℝ) ^ (-(m : ℤ)))
        else Set.Ico (0 : ℝ) 1 := by
  rfl

@[simp, grind =]
theorem mem_stairsDisjointPart {d : ℕ} {m j : ℕ} {x : Fin d → ℝ} :
    x ∈ stairsDisjointPart (d := d) m j ↔
      ∀ k, x k ∈
        if k.1 = 0 then Set.Ico ((2 : ℝ) ^ ((m : ℤ) - 1)) ((2 : ℝ) ^ (m : ℤ))
        else if k.1 = 1 then
          Set.Ico ((j : ℝ) + (2 : ℝ) ^ (-(m : ℤ) - 1)) ((j : ℝ) + (2 : ℝ) ^ (-(m : ℤ)))
        else Set.Ico (0 : ℝ) 1 := by
  simp [stairsDisjointPart]

@[measurability]
theorem measurableSet_stairsDisjointPart {d : ℕ} (m j : ℕ) :
    MeasurableSet (stairsDisjointPart (d := d) m j) :=
  MeasurableSet.univ_pi fun k ↦ by split_ifs <;> exact measurableSet_Ico

theorem stairsDisjointPart_subset_stairsRect {d : ℕ} (m j : ℕ) :
    stairsDisjointPart (d := d) m j ⊆ stairsRect (d := d) m j := by
  intro x hx
  rw [mem_stairsRect]
  rw [mem_stairsDisjointPart] at hx
  intro k
  have hk := hx k
  split_ifs at hk ⊢
  · exact ⟨(zpow_pos two_pos _).le.trans hk.1, by simpa [zpow_natCast] using hk.2⟩
  · exact ⟨le_trans (le_add_of_nonneg_right (zpow_pos two_pos _).le) hk.1, hk.2⟩
  · exact hk

/-- The base point `(0, j, 0, ..., 0)` shared by every rectangle `R_m^j` in row `j`. -/
def stairsOrigin {d : ℕ} (j : ℕ) : Fin d → ℝ :=
  fun k ↦ if k.1 = 1 then (j : ℝ) else 0

theorem stairsOrigin_def {d : ℕ} (j : ℕ) :
    stairsOrigin (d := d) j = fun k ↦ if k.1 = 1 then (j : ℝ) else 0 := by
  rfl

@[simp, grind =]
theorem stairsOrigin_apply {d : ℕ} (j : ℕ) (k : Fin d) :
    stairsOrigin (d := d) j k = if k.1 = 1 then (j : ℝ) else 0 := by
  rfl

/-- The distinguished point `x_m^j ∈ E(R_m^j)` placed at
`((3/4) * 2^m, j + (3/4) * 2^{-m}, 0, ..., 0)`. -/
def stairsPt {d : ℕ} (m j : ℕ) : Fin d → ℝ :=
  fun k ↦
    if k.1 = 0 then (3 / 4 : ℝ) * (2 : ℝ) ^ m
    else if k.1 = 1 then (j : ℝ) + (3 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))
    else 0

theorem stairsPt_def {d : ℕ} (m j : ℕ) :
    stairsPt (d := d) m j =
      fun k ↦
        if k.1 = 0 then (3 / 4 : ℝ) * (2 : ℝ) ^ m
        else if k.1 = 1 then (j : ℝ) + (3 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))
        else 0 := by
  rfl

@[simp, grind =]
theorem stairsPt_apply {d : ℕ} (m j : ℕ) (k : Fin d) :
    stairsPt (d := d) m j k =
      if k.1 = 0 then (3 / 4 : ℝ) * (2 : ℝ) ^ m
      else if k.1 = 1 then (j : ℝ) + (3 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))
      else 0 := by
  rfl

/-- The atomic measure `μ = ∑_j (δ_{(0, j)} + ∑_m (1 + j)⁻¹ δ_{x_m^j})` on `ℝ^d`. -/
def stairsMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.sum fun j : ℕ ↦
    Measure.dirac (stairsOrigin j) +
      Measure.sum fun m : ℕ ↦ ((1 + (j : ℝ≥0∞))⁻¹ • Measure.dirac (stairsPt m j))

theorem stairsMeasure_def (d : ℕ) :
    stairsMeasure d =
      Measure.sum fun j : ℕ ↦
        Measure.dirac (stairsOrigin j) +
          Measure.sum fun m : ℕ ↦ ((1 + (j : ℝ≥0∞))⁻¹ • Measure.dirac (stairsPt m j)) := by
  rfl

theorem isDyadicRectangle_stairsRect {d : ℕ} (m j : ℕ) :
    IsDyadicRectangle (stairsRect (d := d) m j) := by
  let ℓ : Fin d → ℤ := fun k ↦ if k.1 = 0 then -(m : ℤ) else if k.1 = 1 then (m : ℤ) else 0
  let a : Fin d → ℤ := fun k ↦ if k.1 = 1 then (j : ℤ) * (2 : ℤ) ^ m else 0
  refine ⟨ℓ, a, ?_⟩
  ext x
  simp only [mem_stairsRect, mem_dyadicRectangle, dyadicInterval1D_def]
  refine forall_congr' fun k ↦ ?_
  by_cases h0 : k.1 = 0
  · simp [ℓ, a, h0, zpow_natCast]
  · by_cases h1 : k.1 = 1
    · have hmul : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) = 1 := by
        rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
      simp only [ℓ, a, h1, Nat.one_ne_zero, ↓reduceIte, Int.cast_mul, Int.cast_natCast,
        Int.cast_pow, Int.cast_ofNat]
      rw [mul_assoc, hmul, mul_one, add_mul, mul_assoc, hmul, mul_one, one_mul]
    · simp [ℓ, a, h0, h1]

theorem stairsPt_mem_stairsDisjointPart {d : ℕ} (m j : ℕ) :
    stairsPt (d := d) m j ∈ stairsDisjointPart (d := d) m j := by
  rw [mem_stairsDisjointPart]
  intro k
  by_cases h0 : k.1 = 0
  · simp only [stairsPt_apply, h0, ↓reduceIte, mem_Ico]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (m : ℤ) := zpow_pos two_pos _
    have hhalf : (2 : ℝ) ^ ((m : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (m : ℤ) := by
      rw [zpow_sub₀ two_ne_zero, zpow_one]; ring
    rw [hhalf, ← zpow_natCast (2 : ℝ) m]
    exact ⟨by linarith, by linarith⟩
  · by_cases h1 : k.1 = 1
    · simp only [stairsPt_apply, h1, Nat.one_ne_zero, ↓reduceIte, mem_Ico]
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos two_pos _
      have hhalf : (2 : ℝ) ^ (-(m : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
        rw [zpow_sub₀ two_ne_zero, zpow_one]; ring
      rw [hhalf]
      exact ⟨by linarith, by linarith⟩
    · simp [h0, h1]

theorem stairsOrigin_mem_stairsRect_iff {d : ℕ} (hd : 2 ≤ d) (m j j' : ℕ) :
    stairsOrigin (d := d) j' ∈ stairsRect (d := d) m j ↔ j' = j := by
  constructor
  · intro hmem
    rw [mem_stairsRect] at hmem
    let k1 : Fin d := ⟨1, by omega⟩
    have hk1 := hmem k1
    have hpow_le : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ one_le_two (by omega)
    simp only [stairsOrigin_apply, k1, Nat.one_ne_zero, ↓reduceIte, mem_Ico] at hk1
    have hle : j ≤ j' := by exact_mod_cast hk1.1
    have hlt_real : (j' : ℝ) < (j : ℝ) + 1 := by linarith [hk1.2, hpow_le]
    have hlt : j' < j + 1 := by exact_mod_cast hlt_real
    omega
  · rintro rfl
    rw [mem_stairsRect]
    intro k
    by_cases h0 : k.1 = 0
    · simp only [stairsOrigin_apply, h0, Nat.zero_ne_one, ↓reduceIte, mem_Ico]
      exact ⟨le_rfl, by positivity⟩
    · by_cases h1 : k.1 = 1
      · simp only [stairsOrigin_apply, h1, Nat.one_ne_zero, ↓reduceIte, mem_Ico]
        exact ⟨le_rfl, lt_add_of_pos_right _ (by positivity)⟩
      · simp [h0, h1]

theorem stairsPt_mem_stairsRect_iff {d : ℕ} (hd : 2 ≤ d) (m' j' m j : ℕ) :
    stairsPt (d := d) m' j' ∈ stairsRect (d := d) m j ↔ m' = m ∧ j' = j := by
  constructor
  · intro hmem
    rw [mem_stairsRect] at hmem
    let k0 : Fin d := ⟨0, by omega⟩
    let k1 : Fin d := ⟨1, by omega⟩
    have hk0 := hmem k0
    have hk1 := hmem k1
    simp only [stairsPt_apply, k0, k1, ↓reduceIte, Nat.one_ne_zero, mem_Ico] at hk0 hk1
    have hm'_le1 : (2 : ℝ) ^ (-(m' : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ one_le_two (by omega)
    have hm_le1 : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ one_le_two (by omega)
    have hm'_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m' : ℤ)) := zpow_pos two_pos _
    have hj_lt : (j : ℝ) < (j' : ℝ) + 1 := by linarith
    have hj'_lt : (j' : ℝ) < (j : ℝ) + 1 := by linarith
    have hj : j' = j := by
      have h1 : j < j' + 1 := by exact_mod_cast hj_lt
      have h2 : j' < j + 1 := by exact_mod_cast hj'_lt
      omega
    subst hj
    have hpow_neg : (3 / 4 : ℝ) * (2 : ℝ) ^ (-(m' : ℤ)) < (2 : ℝ) ^ (-(m : ℤ)) := by linarith
    have hm_le_m' : m ≤ m' := by
      by_contra hlt
      have hsucc : m' + 1 ≤ m := by omega
      have hle_neg : -(m : ℤ) ≤ -(m' : ℤ) - 1 := by omega
      have h2_le : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(m' : ℤ) - 1) :=
        zpow_le_zpow_right₀ one_le_two hle_neg
      have hhalf : (2 : ℝ) ^ (-(m' : ℤ) - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m' : ℤ)) := by
        rw [zpow_sub₀ two_ne_zero, zpow_one]; ring
      linarith
    have hm'_le_m : m' ≤ m := by
      by_contra hlt
      have hsucc : m + 1 ≤ m' := by omega
      have hle_pos : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ m' :=
        pow_le_pow_right₀ one_le_two hsucc
      have hdouble : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
      linarith
    exact ⟨by omega, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact stairsDisjointPart_subset_stairsRect m' j' (stairsPt_mem_stairsDisjointPart m' j')

private lemma stairsOrigin_notMem_stairsDisjointPart {d : ℕ} (hd : 2 ≤ d) (m j j' : ℕ) :
    stairsOrigin (d := d) j' ∉ stairsDisjointPart (d := d) m j := by
  intro hmem
  rw [mem_stairsDisjointPart] at hmem
  have hk0 := hmem ⟨0, by omega⟩
  simp only [stairsOrigin_apply, Nat.zero_ne_one, ↓reduceIte, mem_Ico] at hk0
  linarith [zpow_pos (zero_lt_two (α := ℝ)) ((m : ℤ) - 1), hk0.1]

theorem stairsMeasure_stairsRect {d : ℕ} (hd : 2 ≤ d) (m j : ℕ) :
    stairsMeasure d (stairsRect (d := d) m j) = 1 + (1 + (j : ℝ≥0∞))⁻¹ := by
  have hmeas := measurableSet_stairsRect (d := d) m j
  rw [stairsMeasure, Measure.sum_apply _ hmeas]
  have hterm : ∀ j' : ℕ,
      ((Measure.dirac (stairsOrigin (d := d) j') +
        Measure.sum fun m' : ℕ ↦ ((1 + (j' : ℝ≥0∞))⁻¹ • Measure.dirac (stairsPt m' j'))) :
          Measure (Fin d → ℝ)) (stairsRect (d := d) m j) =
      if j' = j then 1 + (1 + (j : ℝ≥0∞))⁻¹ else 0 := by
    intro j'
    rw [add_apply, Measure.dirac_apply' _ hmeas, Measure.sum_apply _ hmeas]
    simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas]
    by_cases hj : j' = j
    · subst hj
      have ho : (stairsRect (d := d) m j').indicator (1 : (Fin d → ℝ) → ℝ≥0∞)
          (stairsOrigin j') = 1 :=
        indicator_of_mem ((stairsOrigin_mem_stairsRect_iff hd m j' j').2 rfl) _
      have hp : (∑' m' : ℕ, (1 + (j' : ℝ≥0∞))⁻¹ *
          (stairsRect (d := d) m j').indicator 1 (stairsPt m' j')) =
          (1 + (j' : ℝ≥0∞))⁻¹ := by
        rw [tsum_eq_single m]
        · simp [(stairsPt_mem_stairsRect_iff hd m j' m j').2 ⟨rfl, rfl⟩]
        · intro m' hm'
          have hnot : stairsPt (d := d) m' j' ∉ stairsRect (d := d) m j' := by
            intro hmem
            exact hm' ((stairsPt_mem_stairsRect_iff hd m' j' m j').1 hmem).1
          simp [hnot]
      simp [ho, hp]
    · have ho : (stairsRect (d := d) m j).indicator (1 : (Fin d → ℝ) → ℝ≥0∞)
          (stairsOrigin j') = 0 := by
        refine indicator_of_notMem (fun hmem ↦ hj ?_) _
        exact (stairsOrigin_mem_stairsRect_iff hd m j j').1 hmem
      have hp : ∀ m' : ℕ, (1 + (j' : ℝ≥0∞))⁻¹ *
          (stairsRect (d := d) m j).indicator 1 (stairsPt m' j') = 0 := by
        intro m'
        have hnot : stairsPt (d := d) m' j' ∉ stairsRect (d := d) m j := by
          intro hmem
          exact hj ((stairsPt_mem_stairsRect_iff hd m' j' m j).1 hmem).2
        simp [hnot]
      simp [hj, ho, hp]
  simp_rw [hterm]
  rw [tsum_eq_single j]
  · simp
  · intro j' hj'
    simp [hj']

theorem stairsMeasure_stairsDisjointPart {d : ℕ} (hd : 2 ≤ d) (m j : ℕ) :
    stairsMeasure d (stairsDisjointPart (d := d) m j) = (1 + (j : ℝ≥0∞))⁻¹ := by
  have hmeas := measurableSet_stairsDisjointPart (d := d) m j
  rw [stairsMeasure, Measure.sum_apply _ hmeas]
  have hterm : ∀ j' : ℕ,
      ((Measure.dirac (stairsOrigin (d := d) j') +
        Measure.sum fun m' : ℕ ↦ ((1 + (j' : ℝ≥0∞))⁻¹ • Measure.dirac (stairsPt m' j'))) :
          Measure (Fin d → ℝ)) (stairsDisjointPart (d := d) m j) =
      if j' = j then (1 + (j : ℝ≥0∞))⁻¹ else 0 := by
    intro j'
    rw [add_apply, Measure.dirac_apply' _ hmeas, Measure.sum_apply _ hmeas]
    simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas]
    have ho : (stairsDisjointPart (d := d) m j).indicator (1 : (Fin d → ℝ) → ℝ≥0∞)
        (stairsOrigin j') = 0 :=
      indicator_of_notMem (stairsOrigin_notMem_stairsDisjointPart hd m j j') _
    by_cases hj : j' = j
    · subst hj
      have hp : (∑' m' : ℕ, (1 + (j' : ℝ≥0∞))⁻¹ *
          (stairsDisjointPart (d := d) m j').indicator 1 (stairsPt m' j')) =
          (1 + (j' : ℝ≥0∞))⁻¹ := by
        rw [tsum_eq_single m]
        · simp [stairsPt_mem_stairsDisjointPart m j']
        · intro m' hm'
          have hnot : stairsPt (d := d) m' j' ∉ stairsDisjointPart (d := d) m j' := by
            intro hmem
            have hmem' := stairsDisjointPart_subset_stairsRect m j' hmem
            exact hm' ((stairsPt_mem_stairsRect_iff hd m' j' m j').1 hmem').1
          simp [hnot]
      simp [ho, hp]
    · have hp : ∀ m' : ℕ, (1 + (j' : ℝ≥0∞))⁻¹ *
          (stairsDisjointPart (d := d) m j).indicator 1 (stairsPt m' j') = 0 := by
        intro m'
        have hnot : stairsPt (d := d) m' j' ∉ stairsDisjointPart (d := d) m j := by
          intro hmem
          have hmem' := stairsDisjointPart_subset_stairsRect m j hmem
          exact hj ((stairsPt_mem_stairsRect_iff hd m' j' m j).1 hmem').2
        simp [hnot]
      simp [hj, ho, hp]
  simp_rw [hterm]
  rw [tsum_eq_single j]
  · simp
  · intro j' hj'
    simp [hj']

private lemma disjoint_stairsDisjointPart_of_ne {d : ℕ} (hd : 2 ≤ d)
    {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) (j : ℕ) :
    Disjoint (stairsDisjointPart (d := d) m₁ j) (stairsDisjointPart (d := d) m₂ j) := by
  have hord : ∀ {a b : ℕ}, a < b →
      Disjoint (stairsDisjointPart (d := d) a j) (stairsDisjointPart (d := d) b j) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    rw [mem_stairsDisjointPart] at hxa hxb
    have ha0 := hxa ⟨0, by omega⟩
    have hb0 := hxb ⟨0, by omega⟩
    simp only [↓reduceIte, mem_Ico] at ha0 hb0
    have hle : (2 : ℝ) ^ (a : ℤ) ≤ (2 : ℝ) ^ ((b : ℤ) - 1) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    linarith [ha0.2, hb0.1]
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact hord hlt
  · exact (hm rfl).elim
  · exact (hord hgt).symm

private lemma stairsMeasure_stairsRect_ne_top {d : ℕ} (hd : 2 ≤ d) (m j : ℕ) :
    stairsMeasure d (stairsRect (d := d) m j) ≠ ⊤ := by
  rw [stairsMeasure_stairsRect hd m j]
  have hinv_le : (1 + (j : ℝ≥0∞))⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_self_add
  exact (add_le_add le_rfl hinv_le |>.trans_lt (by norm_num)).ne

private lemma carlesonConst_stairsRect_inj_le {d : ℕ} (hd : 2 ≤ d) {ι : Type*}
    {f : ι → ℕ} (hf : Function.Injective f) (j : ℕ) :
    carlesonConst (stairsMeasure d) (fun i ↦ stairsRect (f i) j) ≤ 2 + (j : ℝ≥0∞) := by
  let a : ℝ≥0∞ := 1 + (j : ℝ≥0∞)
  have ha0 : a ≠ 0 := by positivity
  have hatop : a ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.natCast_ne_top j⟩
  let b : ℝ≥0∞ := 2 + (j : ℝ≥0∞)
  have hb0 : b ≠ 0 := by positivity
  have hbtop : b ≠ ⊤ := ENNReal.add_ne_top.2 ⟨by simp, ENNReal.natCast_ne_top j⟩
  let η : ℝ≥0∞ := b⁻¹
  have hη0 : η ≠ 0 := ENNReal.inv_ne_zero.2 hbtop
  have hηtop : η ≠ ⊤ := ENNReal.inv_ne_top.2 hb0
  let E : ι → Set (Fin d → ℝ) := fun i ↦ stairsDisjointPart (f i) j
  have hE_meas : ∀ i : ι, MeasurableSet (E i) := fun i ↦ measurableSet_stairsDisjointPart (f i) j
  have hE_sub : ∀ i : ι, E i ⊆ stairsRect (f i) j :=
    fun i ↦ stairsDisjointPart_subset_stairsRect (f i) j
  have hE_disj : Pairwise fun i₁ i₂ : ι ↦ Disjoint (E i₁) (E i₂) := by
    intro i₁ i₂ hne
    exact disjoint_stairsDisjointPart_of_ne hd (fun h ↦ hne (hf h)) j
  have hE_lb : ∀ i : ι, η * stairsMeasure d (stairsRect (f i) j) ≤ stairsMeasure d (E i) := by
    intro i
    rw [stairsMeasure_stairsRect hd (f i) j, stairsMeasure_stairsDisjointPart hd (f i) j]
    have hrect_eq : (1 : ℝ≥0∞) + a⁻¹ = b * a⁻¹ := by
      have ha_eq : (1 : ℝ≥0∞) = a * a⁻¹ := (ENNReal.mul_inv_cancel ha0 hatop).symm
      calc (1 : ℝ≥0∞) + a⁻¹ = a * a⁻¹ + 1 * a⁻¹ := by nth_rw 1 [ha_eq, one_mul]
        _ = (a + 1) * a⁻¹ := (add_mul a 1 a⁻¹).symm
        _ = b * a⁻¹ := by dsimp only [a, b]; ring
    change b⁻¹ * (1 + a⁻¹) ≤ a⁻¹
    rw [hrect_eq, ← mul_assoc, ENNReal.inv_mul_cancel hb0 hbtop, one_mul]
  have hsp : IsSparse (stairsMeasure d) (fun i ↦ stairsRect (f i) j) η :=
    isSparse_of_exists_disjoint E hE_meas hE_sub hE_disj hE_lb
  calc carlesonConst (stairsMeasure d) (fun i ↦ stairsRect (f i) j)
      ≤ η⁻¹ := carlesonConst_le_inv_of_isSparse
        (fun i ↦ measurableSet_stairsRect (f i) j)
        (fun i ↦ stairsMeasure_stairsRect_ne_top hd (f i) j) hη0 hηtop hsp
    _ = 2 + (j : ℝ≥0∞) := inv_inv b

/-- Eq. `(4.6)` (`snippet.tex:872`): every finite subcollection `F` of row `j` has Carleson
constant at most `2 + j` with respect to `stairsMeasure d`. -/
theorem carlesonConst_stairsRect_le {d : ℕ} (hd : 2 ≤ d) (F : Finset ℕ) (j : ℕ) :
    carlesonConst (stairsMeasure d) (fun m : F ↦ stairsRect m.1 j) ≤ 2 + (j : ℝ≥0∞) :=
  carlesonConst_stairsRect_inj_le hd Subtype.val_injective j

private lemma avgHeight_stairsRect_eq {d : ℕ} (hd : 2 ≤ d) (F : Finset ℕ) (j : ℕ) :
    avgHeight (stairsMeasure d) (fun m : F ↦ stairsRect m.1 j) Finset.univ =
      (F.card : ℝ≥0∞) * (2 + (j : ℝ≥0∞)) / (1 + (j : ℝ≥0∞) + (F.card : ℝ≥0∞)) := by
  classical
  by_cases hF : F = ∅
  · subst hF
    simp
  · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.2 hF
    let R : F → Set (Fin d → ℝ) := fun m ↦ stairsRect m.1 j
    let a : ℝ≥0∞ := 1 + (j : ℝ≥0∞)
    have ha0 : a ≠ 0 := by positivity
    have hatop : a ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.natCast_ne_top j⟩
    have hainv0 : a⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hatop
    have hainv_top : a⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 ha0
    have hnum : ∑ m : F, stairsMeasure d (R m) =
        (F.card : ℝ≥0∞) * (2 + (j : ℝ≥0∞)) * a⁻¹ := by
      have hterm : ∀ m : F, stairsMeasure d (R m) = (2 + (j : ℝ≥0∞)) * a⁻¹ := by
        intro m
        dsimp only [R]
        rw [stairsMeasure_stairsRect hd m.1 j]
        have ha_eq : (1 : ℝ≥0∞) = a * a⁻¹ := (ENNReal.mul_inv_cancel ha0 hatop).symm
        calc (1 : ℝ≥0∞) + a⁻¹ = a * a⁻¹ + 1 * a⁻¹ := by nth_rw 1 [ha_eq, one_mul]
          _ = (a + 1) * a⁻¹ := (add_mul a 1 a⁻¹).symm
          _ = (2 + (j : ℝ≥0∞)) * a⁻¹ := by dsimp only [a]; ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_assoc]
    let sh : Set (Fin d → ℝ) := shadow R (Finset.univ : Finset F)
    have hsh_meas : MeasurableSet sh :=
      measurableSet_shadow_finset Finset.univ fun m _ ↦ measurableSet_stairsRect m.1 j
    have hsh_eq : stairsMeasure d sh = (1 + (j : ℝ≥0∞) + (F.card : ℝ≥0∞)) * a⁻¹ := by
      rw [stairsMeasure, Measure.sum_apply _ hsh_meas]
      have hmem_sh_orig : ∀ j' : ℕ, stairsOrigin (d := d) j' ∈ sh ↔ j' = j := by
        intro j'
        simp only [sh, mem_shadow, Finset.mem_coe, Finset.mem_univ, true_and, R,
          stairsOrigin_mem_stairsRect_iff hd]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; obtain ⟨m₀, hm₀⟩ := hFne; exact ⟨⟨m₀, hm₀⟩, rfl⟩
      have hmem_sh_pt : ∀ m' j' : ℕ, stairsPt (d := d) m' j' ∈ sh ↔ m' ∈ F ∧ j' = j := by
        intro m' j'
        simp only [sh, mem_shadow, Finset.mem_coe, Finset.mem_univ, true_and, R,
          stairsPt_mem_stairsRect_iff hd]
        constructor
        · rintro ⟨m, hmEq, hjEq⟩; exact ⟨hmEq ▸ m.2, hjEq⟩
        · rintro ⟨hm', hj'⟩; exact ⟨⟨m', hm'⟩, rfl, hj'⟩
      have hterm : ∀ j' : ℕ,
          ((Measure.dirac (stairsOrigin (d := d) j') +
            Measure.sum fun m' : ℕ ↦ ((1 + (j' : ℝ≥0∞))⁻¹ • Measure.dirac (stairsPt m' j'))) :
              Measure (Fin d → ℝ)) sh =
          if j' = j then 1 + (F.card : ℝ≥0∞) * a⁻¹ else 0 := by
        intro j'
        rw [add_apply, Measure.dirac_apply' _ hsh_meas, Measure.sum_apply _ hsh_meas]
        simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hsh_meas]
        by_cases hj : j' = j
        · subst hj
          have ho : sh.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (stairsOrigin j') = 1 :=
            indicator_of_mem ((hmem_sh_orig j').2 rfl) _
          have hsum_pt : (∑' m' : ℕ, a⁻¹ * sh.indicator 1 (stairsPt m' j')) =
              (F.card : ℝ≥0∞) * a⁻¹ := by
            have hite : ∀ m' : ℕ, a⁻¹ * sh.indicator 1 (stairsPt m' j') =
                if m' ∈ F then a⁻¹ else 0 := by
              intro m'
              by_cases hm' : m' ∈ F
              · simp [hm', (hmem_sh_pt m' j').2 ⟨hm', rfl⟩]
              · have hnot : stairsPt (d := d) m' j' ∉ sh := by
                  intro hmem
                  exact hm' ((hmem_sh_pt m' j').1 hmem).1
                simp [hm', hnot]
            simp_rw [hite]
            rw [tsum_eq_sum (s := F) fun m' hm' ↦ ite_eq_right_iff.mpr fun h ↦ (hm' h).elim]
            rw [Finset.sum_congr rfl fun m' hm' ↦ ite_eq_left_iff.mpr fun h ↦ (h hm').elim,
              Finset.sum_const, nsmul_eq_mul]
          simp [a, ho, hsum_pt]
        · have ho : sh.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (stairsOrigin j') = 0 :=
            indicator_of_notMem (fun hmem ↦ hj ((hmem_sh_orig j').1 hmem)) _
          have hp : ∀ m' : ℕ, (1 + (j' : ℝ≥0∞))⁻¹ * sh.indicator 1 (stairsPt m' j') = 0 := by
            intro m'
            have hnot : stairsPt (d := d) m' j' ∉ sh := by
              intro hmem
              exact hj ((hmem_sh_pt m' j').1 hmem).2
            simp [hnot]
          simp [hj, ho, hp]
      simp_rw [hterm]
      rw [tsum_eq_single j]
      · simp only [↓reduceIte]
        have ha_eq : (1 : ℝ≥0∞) = a * a⁻¹ := (ENNReal.mul_inv_cancel ha0 hatop).symm
        calc (1 : ℝ≥0∞) + (F.card : ℝ≥0∞) * a⁻¹
            = a * a⁻¹ + (F.card : ℝ≥0∞) * a⁻¹ := by nth_rw 1 [ha_eq]
          _ = (a + (F.card : ℝ≥0∞)) * a⁻¹ := (add_mul _ _ _).symm
          _ = (1 + (j : ℝ≥0∞) + (F.card : ℝ≥0∞)) * a⁻¹ := by simp [a]
      · intro j' hj'
        simp [hj']
    rw [avgHeight_def, hnum, hsh_eq, ENNReal.mul_div_mul_right _ _ hainv0 hainv_top]

/-- Eq. `(4.7)` (`snippet.tex:873`): every finite subcollection `F` of row `j` has Carleson
constant at least `F.card * (2 + j) / (1 + j + F.card)` with respect to `stairsMeasure d`. -/
theorem le_carlesonConst_stairsRect {d : ℕ} (hd : 2 ≤ d) (F : Finset ℕ) (j : ℕ) :
    (F.card : ℝ≥0∞) * (2 + (j : ℝ≥0∞)) / (1 + (j : ℝ≥0∞) + (F.card : ℝ≥0∞)) ≤
      carlesonConst (stairsMeasure d) (fun m : F ↦ stairsRect m.1 j) := by
  rw [← avgHeight_stairsRect_eq hd F j]
  exact avgHeight_le_carlesonConst (stairsMeasure d) _ Finset.univ

/-- Cover version of Theorem 4.4 (`snippet.tex:780-889`, repaired for `2 ≤ d`): with respect to
`stairsMeasure d`, any `N`-cover of `R` contains a subcollection with Carleson constant at least
`Λ / 2`. -/
theorem dyadic_rectangle_no_split_cover {d : ℕ} (hd : 2 ≤ d) :
    ∃ μ : Measure (Fin d → ℝ), ∀ N Λ : ℕ, 1 ≤ N → 2 ≤ Λ →
      ∃ M : ℕ, 1 ≤ M ∧ ∃ R : Fin M → Set (Fin d → ℝ),
        (∀ m, IsDyadicRectangle (R m)) ∧ (∀ m, μ (R m) ≠ ⊤) ∧
        carlesonConst μ R ≤ (Λ : ℝ≥0∞) ∧
        ∀ S : Fin N → Set (Fin M), (⋃ i, S i = Set.univ) →
          ∃ i : Fin N, ((Λ : ℝ≥0∞) / 2) ≤ carlesonConst μ (fun k : S i ↦ R k.1) := by
  classical
  refine ⟨stairsMeasure d, fun N Λ hN hΛ ↦ ?_⟩
  let j : ℕ := Λ - 2
  let C : ℕ := Λ - 1
  have hC1 : 1 ≤ C := by omega
  let M : ℕ := N * C
  have hM : 1 ≤ M := Nat.mul_pos hN hC1
  have hj_add2 : 2 + (j : ℝ≥0∞) = (Λ : ℝ≥0∞) := by
    norm_cast
    omega
  have hj_add1 : 1 + (j : ℝ≥0∞) = (C : ℝ≥0∞) := by
    norm_cast
    omega
  refine ⟨M, hM, fun m : Fin M ↦ stairsRect m.1 j,
    fun m ↦ isDyadicRectangle_stairsRect m.1 j,
    fun m ↦ stairsMeasure_stairsRect_ne_top hd m.1 j, ?_, fun S hS ↦ ?_⟩
  · calc carlesonConst (stairsMeasure d) (fun m : Fin M ↦ stairsRect m.1 j)
        ≤ 2 + (j : ℝ≥0∞) := carlesonConst_stairsRect_inj_le hd Fin.val_injective j
      _ = (Λ : ℝ≥0∞) := hj_add2
  · let Fs : Fin N → Finset (Fin M) := fun i ↦ Finset.univ.filter fun m : Fin M ↦ m ∈ S i
    have hFcov : Finset.univ.biUnion Fs = Finset.univ := by
      ext m
      simp only [Fs, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      have hm : m ∈ ⋃ i, S i := by rw [hS]; exact Set.mem_univ m
      exact Set.mem_iUnion.1 hm
    obtain ⟨i, hiC⟩ := exists_card_ge_of_biUnion_eq_univ hN (le_rfl : N * C ≤ M) Fs hFcov
    refine ⟨i, ?_⟩
    let F : Finset ℕ := (Fs i).image Fin.val
    have hF_card : F.card = (Fs i).card :=
      Finset.card_image_of_injective (Fs i) Fin.val_injective
    have hCF : C ≤ F.card := hF_card.symm ▸ hiC
    have hF_pos : 0 < F.card := lt_of_lt_of_le hC1 hCF
    have hF0 : (F.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hF_pos.ne'
    have hFtop : (F.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top F.card
    let e : F ≃ S i :=
      { toFun := fun n ↦
          let m : Fin M := ⟨n.1, by
            have hn := n.2
            dsimp only [F] at hn
            rw [Finset.mem_image] at hn
            rcases hn with ⟨m, _, hm⟩
            exact hm ▸ m.2⟩
          have hm : m ∈ S i := by
            have hn := n.2
            dsimp only [F] at hn
            rw [Finset.mem_image] at hn
            rcases hn with ⟨m', hm', hEq⟩
            have hm_eq : m' = m := Fin.ext hEq
            exact hm_eq ▸ (Finset.mem_filter.1 hm').2
          ⟨m, hm⟩
        invFun := fun k ↦
          ⟨k.1.1, Finset.mem_image.2
            ⟨k.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, k.2⟩, rfl⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    let G : Finset (S i) := Finset.univ.map e.toEmbedding
    have hG_avg : avgHeight (stairsMeasure d) (fun k : S i ↦ stairsRect k.1.1 j) G =
        avgHeight (stairsMeasure d) (fun m : F ↦ stairsRect m.1 j) Finset.univ := by
      have hnum : ∑ k ∈ G, stairsMeasure d (stairsRect k.1.1 j) =
          ∑ m : F, stairsMeasure d (stairsRect m.1 j) := by
        dsimp only [G]
        rw [Finset.sum_map]
        rfl
      have hsh : shadow (fun k : S i ↦ stairsRect (d := d) k.1.1 j) (G : Set (S i)) =
          shadow (fun m : F ↦ stairsRect (d := d) m.1 j) (Finset.univ : Finset F) := by
        ext x
        simp only [mem_shadow, Finset.mem_coe, G, Finset.mem_map, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding]
        exact ⟨fun ⟨k, ⟨m, hm⟩, hx⟩ ↦ ⟨m, by subst hm; exact hx⟩,
          fun ⟨m, hx⟩ ↦ ⟨e m, ⟨m, rfl⟩, hx⟩⟩
      rw [avgHeight_def, avgHeight_def, hnum, hsh]
    have hden_le : (1 : ℝ≥0∞) + (j : ℝ≥0∞) + (F.card : ℝ≥0∞) ≤ 2 * (F.card : ℝ≥0∞) := by
      rw [hj_add1]
      have hC_le : (C : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) := Nat.cast_le.2 hCF
      calc (C : ℝ≥0∞) + (F.card : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) + (F.card : ℝ≥0∞) :=
            add_le_add hC_le le_rfl
        _ = 2 * (F.card : ℝ≥0∞) := (two_mul _).symm
    calc ((Λ : ℝ≥0∞) / 2)
        = ((F.card : ℝ≥0∞) * (Λ : ℝ≥0∞)) / (2 * (F.card : ℝ≥0∞)) := by
            rw [mul_comm (F.card : ℝ≥0∞) (Λ : ℝ≥0∞),
              ENNReal.mul_div_mul_right (Λ : ℝ≥0∞) 2 hF0 hFtop]
      _ ≤ (F.card : ℝ≥0∞) * (2 + (j : ℝ≥0∞)) / (1 + (j : ℝ≥0∞) + (F.card : ℝ≥0∞)) := by
            rw [hj_add2]
            exact ENNReal.div_le_div_left hden_le _
      _ = avgHeight (stairsMeasure d) (fun m : F ↦ stairsRect m.1 j) Finset.univ :=
            (avgHeight_stairsRect_eq hd F j).symm
      _ = avgHeight (stairsMeasure d) (fun k : S i ↦ stairsRect k.1.1 j) G := hG_avg.symm
      _ ≤ carlesonConst (stairsMeasure d) (fun k : S i ↦ stairsRect k.1.1 j) :=
            avgHeight_le_carlesonConst (stairsMeasure d) _ G

/-- Theorem 4.4 (`snippet.tex:780-784`, repaired for `2 ≤ d`): there exists a measure `μ` on
`ℝ^d` such that for every `N ≥ 1` and `Λ ≥ 2`, there is a finite collection of dyadic rectangles
with Carleson constant at most `Λ` such that every `N`-partition has a piece with Carleson
constant at least `Λ / 2`. -/
theorem dyadic_rectangle_no_split {d : ℕ} (hd : 2 ≤ d) :
    ∃ μ : Measure (Fin d → ℝ), ∀ N Λ : ℕ, 1 ≤ N → 2 ≤ Λ →
      ∃ M : ℕ, 1 ≤ M ∧ ∃ R : Fin M → Set (Fin d → ℝ),
        (∀ m, IsDyadicRectangle (R m)) ∧ (∀ m, μ (R m) ≠ ⊤) ∧
        carlesonConst μ R ≤ (Λ : ℝ≥0∞) ∧
        ∀ c : Fin M → Fin N,
          ∃ i : Fin N, ((Λ : ℝ≥0∞) / 2) ≤
            carlesonConst μ (fun k : {m : Fin M // c m = i} ↦ R k.1) := by
  obtain ⟨μ, hcov⟩ := dyadic_rectangle_no_split_cover hd
  refine ⟨μ, fun N Λ hN hΛ ↦ ?_⟩
  obtain ⟨M, hM, R, hrect, hfin, hcar, hsplit⟩ := hcov N Λ hN hΛ
  refine ⟨M, hM, R, hrect, hfin, hcar, fun c ↦ ?_⟩
  let S : Fin N → Set (Fin M) := fun i ↦ {m : Fin M | c m = i}
  have hS : ⋃ i, S i = Set.univ := by
    ext m
    simp [S]
  exact hsplit S hS

end DyadicRectangleCounterexample

end Papers.arxiv_2202_10267
