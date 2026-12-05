module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Monochromatic products and
   sums in 2-colorings of N", arXiv:2205.12921, https://arxiv.org/abs/2205.12921, DOI:
   https://doi.org/10.1016/j.aim.2024.110095. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12921.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases

/-!
# Locally Balanced 2-Colorings of $\mathbb{N}^+$

Formalizes the locally balanced Ramsey results of Matt Bowen, *"Monochromatic products and sums in
$2$-colorings of $\mathbb{N}$"* (`arXiv:2205.12921`, *Advances in Mathematics*, 2025), proved under
standard Lean axioms.

## Main declarations

- `prop_1_5_balanced_pos`, `prop_1_5_balanced_pos_coloring`: colorful product-of-sums dichotomy for
  locally balanced 2-coverings and 2-colorings of `ℕ+`.
- `thm_3_4_balanced_quad`, `thm_3_4_balanced_quad_coloring`: monochromatic `{x, y, x * y, x + y}`
  configurations in every locally balanced 2-covering and 2-coloring of `ℕ+`, proved via the
  faithful two-box progression-dilation diagram.
- `thm_1_6_local_repaired`: monochromatic Moreira configurations with monochromatic step sizes
  `c (x i) = col`, strict lower bound `M < x i`, and injectivity in every locally balanced
  2-coloring of `ℕ+`.
- `isLocallyBalancedColoring_twoAdicParity`, `exists_monoQuad_twoAdicParity`: non-vacuity witness
  showing that 2-adic valuation parity is locally balanced and yields a monochromatic quadruple.

## Source correspondence

- `Proposition 1.5` (`\label{balanced pos}`, `main.tex:131-136`): `prop_1_5_balanced_pos`,
  `prop_1_5_balanced_pos_coloring`.
- `Theorem 3.4` (`main.tex:270-279`) and `Figure 1` (`mor_new.PNG`, `main.tex:261-266`):
  `thm_3_4_balanced_quad`, `thm_3_4_balanced_quad_coloring`.
- `Theorem 1.6` (`\label{thm:local}`, `main.tex:141-143`, proof `main.tex:285-315`):
  `thm_1_6_local_repaired` (repaired indexing and quantifiers; see `ErrataWitness.lean` for the
  refutation of the literal printed typo).
-/

public section

namespace Papers.arxiv_2205_12921

open Filter Function Set

/-! ### 1. Colorful Product-of-Sums Dichotomy for Locally Balanced Colorings -/

/-- Every locally balanced 2-covering `C₀ ∪ C₁ = Set.univ` of `ℕ+` admits a color `i : Fin 2`
such that for any block-size function `f : ℕ → ℕ`, initial block size `k`, and lower bound `M`,
there is a pairwise disjoint family `S : ℕ → Finset ℕ+` above `M` with `(S 0).card = k` and
`(S j).card = f j` (`1 ≤ j`) whose nonempty blockwise products of sums lie in the `i`-th class
when intersecting `S 0` and in the complementary class when disjoint from `S 0`. -/
theorem prop_1_5_balanced_pos {C₀ C₁ : Set ℕ+} (hbal : IsLocallyBalanced C₀ C₁) :
    ∃ i : Fin 2, ∀ (f : ℕ → ℕ) (k M : ℕ), ∃ S : ℕ → Finset ℕ+,
      (S 0).card = k ∧
      (∀ j, 1 ≤ j → (S j).card = f j) ∧
      (∀ j, ∀ s ∈ S j, M < (s : ℕ)) ∧
      Pairwise (Disjoint on S) ∧
      ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ j, (S j : Set ℕ+) →
        ((S 0 ∩ F).Nonempty → Combinatorics.prodOfSums S F ∈ (if i = 0 then C₀ else C₁)) ∧
        (Disjoint (S 0) F → Combinatorics.prodOfSums S F ∈ (if i = 0 then C₁ else C₀)) := by
  obtain ⟨L, e, hL, heL, he, hcases⟩ := hbal.exists_isMinimalMulLeftIdeal_mem
  rcases hcases with ⟨hC₀e, p, hpL, hC₁p⟩ | ⟨hC₁e, p, hpL, hC₀p⟩
  · refine ⟨1, fun f k M ↦ ?_⟩
    obtain ⟨S, hcard, hgt, _, hdis, hdich⟩ :=
      thm_3_2_pos_plus_plus hL heL he hpL hC₁p hC₀e (fun j ↦ if j = 0 then k else f j) M
    refine ⟨S, by simpa using hcard 0, fun j hj ↦ ?_, hgt, hdis, fun F hFne hFsub ↦ ?_⟩
    · have hj0 : j ≠ 0 := Nat.ne_of_gt hj
      simpa [hj0] using hcard j
    · simpa using hdich F hFne hFsub
  · refine ⟨0, fun f k M ↦ ?_⟩
    obtain ⟨S, hcard, hgt, _, hdis, hdich⟩ :=
      thm_3_2_pos_plus_plus hL heL he hpL hC₀p hC₁e (fun j ↦ if j = 0 then k else f j) M
    refine ⟨S, by simpa using hcard 0, fun j hj ↦ ?_, hgt, hdis, fun F hFne hFsub ↦ ?_⟩
    · have hj0 : j ≠ 0 := Nat.ne_of_gt hj
      simpa [hj0] using hcard j
    · simpa using hdich F hFne hFsub

/-- Coloring form of the colorful product-of-sums dichotomy for locally balanced 2-colorings of
`ℕ+`. -/
theorem prop_1_5_balanced_pos_coloring {c : ℕ+ → Fin 2} (hbal : IsLocallyBalancedColoring c) :
    ∃ i : Fin 2, ∀ (f : ℕ → ℕ) (k M : ℕ), ∃ S : ℕ → Finset ℕ+,
      (S 0).card = k ∧
      (∀ j, 1 ≤ j → (S j).card = f j) ∧
      (∀ j, ∀ s ∈ S j, M < (s : ℕ)) ∧
      Pairwise (Disjoint on S) ∧
      ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ j, (S j : Set ℕ+) →
        ((S 0 ∩ F).Nonempty → c (Combinatorics.prodOfSums S F) = i) ∧
        (Disjoint (S 0) F → c (Combinatorics.prodOfSums S F) = 1 - i) := by
  obtain ⟨i, hi⟩ := prop_1_5_balanced_pos (isLocallyBalancedColoring_iff.mp hbal)
  refine ⟨i, fun f k M ↦ ?_⟩
  obtain ⟨S, h0, hj, hgt, hdis, hdich⟩ := hi f k M
  refine ⟨S, h0, hj, hgt, hdis, fun F hFne hFsub ↦ ?_⟩
  have h := hdich F hFne hFsub
  fin_cases i
  · simpa using h
  · simpa using h

/-! ### 2. Monochromatic `{x, y, x * y, x + y}` via the Two-Box Progression-Dilation Diagram -/

private lemma pnat_aps_nonempty {A : Set ℕ+} (hA : Set.IsAddSemigroupPiecewiseSyndetic A) :
    A.Nonempty := by
  have hinf : A.Infinite :=
    ((Set.isAddSemigroupPiecewiseSyndetic_pnat_iff_image_val.mp hA).infinite).of_image PNat.val
  exact hinf.nonempty

private lemma pnat_aps_infinite {A : Set ℕ+} (hA : Set.IsAddSemigroupPiecewiseSyndetic A) :
    A.Infinite :=
  ((Set.isAddSemigroupPiecewiseSyndetic_pnat_iff_image_val.mp hA).infinite).of_image PNat.val

private lemma pnat_aps_inter_of_not_aps {A C₀ C₁ : Set ℕ+}
    (hA : Set.IsAddSemigroupPiecewiseSyndetic A) (hcov : C₀ ∪ C₁ = Set.univ)
    (hC₁ : ¬ Set.IsAddSemigroupPiecewiseSyndetic C₁) :
    Set.IsAddSemigroupPiecewiseSyndetic (A ∩ C₀) := by
  have hunion : A = (A ∩ C₀) ∪ (A ∩ C₁) := by
    rw [← Set.inter_union_distrib_left, hcov, Set.inter_univ]
  have hdisj : Set.IsAddSemigroupPiecewiseSyndetic (A ∩ C₀) ∨
      Set.IsAddSemigroupPiecewiseSyndetic (A ∩ C₁) :=
    Set.isAddSemigroupPiecewiseSyndetic_union_iff.mp (hunion ▸ hA)
  exact hdisj.resolve_right fun h ↦ hC₁ (h.mono Set.inter_subset_right)

private lemma isThickSet_of_union_univ_not_aps {C₀ C₁ : Set ℕ+} (hcov : C₀ ∪ C₁ = Set.univ)
    (hC₁ : ¬ Set.IsAddSemigroupPiecewiseSyndetic C₁) :
    Set.IsThickSet C₀ := by
  rw [Set.isThickSet_iff_not_isSyndeticSet_compl]
  intro hsyn
  have hsub : C₀ᶜ ⊆ C₁ := fun x hx ↦ by
    have : x ∈ C₀ ∪ C₁ := hcov.symm ▸ Set.mem_univ x
    exact this.resolve_left hx
  exact hC₁ (isAddSemigroupPiecewiseSyndetic_of_isSyndeticSet (hsyn.mono hsub))

private lemma balanced_quad_of_not_aps {C₀ C₁ : Set ℕ+} (hcov : C₀ ∪ C₁ = Set.univ)
    (hC₁ : ¬ Set.IsAddSemigroupPiecewiseSyndetic C₁) :
    ∃ x y : ℕ+, ({x, y, x * y, x + y} : Set ℕ+) ⊆ C₀ := by
  have hC₀_aps : Set.IsAddSemigroupPiecewiseSyndetic C₀ := by
    have h := pnat_aps_inter_of_not_aps Set.isAddSemigroupPiecewiseSyndetic_univ hcov hC₁
    simpa [Set.univ_inter] using h
  have hC₀_mps : Set.IsSemigroupPiecewiseSyndetic C₀ :=
    (isThickSet_of_union_univ_not_aps hcov hC₁).isSemigroupPiecewiseSyndetic
  obtain ⟨n, hn⟩ := thm_2_4_ip_vdw hC₀_aps 1
  obtain ⟨S, hScard, _, hSsub⟩ := lem_2_3_ps_3 hC₀_mps n 0
  obtain ⟨y, hyS, hA'ps⟩ := hn S hScard.ge
  have hyC₀ : y ∈ C₀ := hSsub hyS
  have hmul_ps : Set.IsAddSemigroupPiecewiseSyndetic
      ((y * ·) '' (C₀ ∩ ⋂ (i : ℕ+) (_ : (i : ℕ) ≤ 1), Set.leftAddPreimageSet (i * y) C₀)) :=
    (lem_2_3_ps_2 y _).mpr hA'ps
  obtain ⟨z, ⟨x, hxA', rfl⟩, hyxC₀⟩ :=
    pnat_aps_nonempty (pnat_aps_inter_of_not_aps hmul_ps hcov hC₁)
  refine ⟨x, y, ?_⟩
  intro w hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact hxA'.1
  · exact hyC₀
  · simpa [mul_comm] using hyxC₀
  · have h1 := Set.mem_iInter.mp (Set.mem_iInter.mp hxA'.2 (1 : ℕ+)) le_rfl
    have hadd : (1 : ℕ+) * y + x = x + y := by rw [one_mul, add_comm]
    exact hadd ▸ h1

private lemma prodOfSums_pnatNonemptySums_mem {S : ℕ → Finset ℕ+}
    (hdis : Pairwise (Disjoint on S)) {A B : Set ℕ+}
    (hdich : ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) →
      ((S 0 ∩ F).Nonempty → Combinatorics.prodOfSums S F ∈ A) ∧
      (Disjoint (S 0) F → Combinatorics.prodOfSums S F ∈ B)) :
    (S 0).pnatNonemptySums ⊆ A ∧
    (∀ i, 1 ≤ i → (S i).pnatNonemptySums ⊆ B) ∧
    (∀ i, 1 ≤ i → ∀ y₀ ∈ (S 0).pnatNonemptySums, ∀ y₁ ∈ (S i).pnatNonemptySums, y₀ * y₁ ∈ A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨F₀, hF₀ne, hF₀sub, hy₀eq⟩ := Finset.mem_pnatNonemptySums_iff.mp hy₀
    have hF₀U : (F₀ : Set ℕ+) ⊆ ⋃ j, (S j : Set ℕ+) :=
      fun s hs ↦ Set.mem_iUnion.mpr ⟨0, hF₀sub hs⟩
    have hpos : Combinatorics.prodOfSums S F₀ = y₀ :=
      PNat.eq ((Combinatorics.prodOfSums_eq_sum_of_subset hdis hF₀ne hF₀sub).trans hy₀eq.symm)
    have hinter : (S 0 ∩ F₀).Nonempty := by
      rwa [Finset.inter_eq_right.mpr hF₀sub]
    exact hpos ▸ (hdich F₀ hF₀ne hF₀U).1 hinter
  · intro i hi y₁ hy₁
    obtain ⟨F₁, hF₁ne, hF₁sub, hy₁eq⟩ := Finset.mem_pnatNonemptySums_iff.mp hy₁
    have hF₁U : (F₁ : Set ℕ+) ⊆ ⋃ j, (S j : Set ℕ+) :=
      fun s hs ↦ Set.mem_iUnion.mpr ⟨i, hF₁sub hs⟩
    have hpos : Combinatorics.prodOfSums S F₁ = y₁ :=
      PNat.eq ((Combinatorics.prodOfSums_eq_sum_of_subset hdis hF₁ne hF₁sub).trans hy₁eq.symm)
    have hdisj : Disjoint (S 0) F₁ :=
      (hdis (Nat.ne_of_lt hi)).mono_right hF₁sub
    exact hpos ▸ (hdich F₁ hF₁ne hF₁U).2 hdisj
  · intro i hi y₀ hy₀ y₁ hy₁
    obtain ⟨F₀, hF₀ne, hF₀sub, hy₀eq⟩ := Finset.mem_pnatNonemptySums_iff.mp hy₀
    obtain ⟨F₁, hF₁ne, hF₁sub, hy₁eq⟩ := Finset.mem_pnatNonemptySums_iff.mp hy₁
    have hFne : (F₀ ∪ F₁).Nonempty := hF₀ne.mono Finset.subset_union_left
    have hFU : ((F₀ ∪ F₁ : Finset ℕ+) : Set ℕ+) ⊆ ⋃ j, (S j : Set ℕ+) := by
      intro s hs
      rcases Finset.mem_union.mp hs with hs0 | hs1
      · exact Set.mem_iUnion.mpr ⟨0, hF₀sub hs0⟩
      · exact Set.mem_iUnion.mpr ⟨i, hF₁sub hs1⟩
    have hsep : ∀ j : ℕ, ¬ ((S j ∩ F₀).Nonempty ∧ (S j ∩ F₁).Nonempty) := by
      intro j ⟨⟨s₀, hs₀⟩, ⟨s₁, hs₁⟩⟩
      rw [Finset.mem_inter] at hs₀ hs₁
      have hj0 : j = 0 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdis hne) hs₀.1 (hF₀sub hs₀.2)
      have hji : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdis hne) hs₁.1 (hF₁sub hs₁.2)
      omega
    have hpos0 : Combinatorics.prodOfSums S F₀ = y₀ :=
      PNat.eq ((Combinatorics.prodOfSums_eq_sum_of_subset hdis hF₀ne hF₀sub).trans hy₀eq.symm)
    have hpos1 : Combinatorics.prodOfSums S F₁ = y₁ :=
      PNat.eq ((Combinatorics.prodOfSums_eq_sum_of_subset hdis hF₁ne hF₁sub).trans hy₁eq.symm)
    have hmul : Combinatorics.prodOfSums S (F₀ ∪ F₁) = y₀ * y₁ := by
      rw [Combinatorics.prodOfSums_union_of_disjoint hdis hsep, hpos0, hpos1]
    have hinter : (S 0 ∩ (F₀ ∪ F₁)).Nonempty := by
      obtain ⟨s, hs⟩ := hF₀ne
      exact ⟨s, Finset.mem_inter.mpr ⟨hF₀sub hs, Finset.mem_union_left _ hs⟩⟩
    exact hmul ▸ (hdich (F₀ ∪ F₁) hFne hFU).1 hinter

private lemma balanced_quad_of_ideal {C₀ C₁ : Set ℕ+} (hcov : C₀ ∪ C₁ = Set.univ)
    {L : Set (Ultrafilter ℕ+)} (hL : Ultrafilter.IsMinimalMulLeftIdeal L)
    {e p : Ultrafilter ℕ+} (heL : e ∈ L) (he : Ultrafilter.IsUltraMulIdempotent e) (hpL : p ∈ L)
    (hC₀p : C₀ ∈ p) (hC₁e : C₁ ∈ e) (hC₀_aps : Set.IsAddSemigroupPiecewiseSyndetic C₀) :
    ∃ x y : ℕ+, ({x, y, x * y, x + y} : Set ℕ+) ⊆ C₀ ∨ ({x, y, x * y, x + y} : Set ℕ+) ⊆ C₁ := by
  obtain ⟨n₀, hn₀⟩ := thm_2_4_ip_vdw hC₀_aps 1
  obtain ⟨S, hScard, _, _, hdis, hdich⟩ :=
    thm_3_2_pos_plus_plus hL heL he hpL hC₀p hC₁e (fun i ↦ if i = 0 then n₀ else i) 0
  obtain ⟨hS0_sub, hSi_sub, hS0i_mul⟩ := prodOfSums_pnatNonemptySums_mem hdis hdich
  obtain ⟨y₀, hy₀S, hA₀'ps⟩ := hn₀ (S 0) (by simpa using (hScard 0).ge)
  set A₀' : Set ℕ+ :=
    C₀ ∩ ⋂ (i : ℕ+) (_ : (i : ℕ) ≤ 1), Set.leftAddPreimageSet (i * y₀) C₀
  have hy₀C₀ : y₀ ∈ C₀ := hS0_sub hy₀S
  by_cases hcase0 : (((y₀ * ·) '' A₀') ∩ C₀).Nonempty
  · obtain ⟨_, ⟨x, hxA₀', rfl⟩, hy₀xC₀⟩ := hcase0
    refine ⟨x, y₀, Or.inl ?_⟩
    intro w hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hxA₀'.1
    · exact hy₀C₀
    · simpa [mul_comm] using hy₀xC₀
    · have h1 := Set.mem_iInter.mp (Set.mem_iInter.mp hxA₀'.2 (1 : ℕ+)) le_rfl
      have hadd : (1 : ℕ+) * y₀ + x = x + y₀ := by rw [one_mul, add_comm]
      exact hadd ▸ h1
  · have hA₁_eq : ((y₀ * ·) '' A₀') ∩ C₁ = (y₀ * ·) '' A₀' := by
      ext z
      refine ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, ?_⟩⟩
      have hcovz : z ∈ C₀ ∪ C₁ := hcov.symm ▸ Set.mem_univ z
      exact hcovz.resolve_left fun hzC₀ ↦ hcase0 ⟨z, hz, hzC₀⟩
    set A₁ : Set ℕ+ := ((y₀ * ·) '' A₀') ∩ C₁
    have hA₁_ps : Set.IsAddSemigroupPiecewiseSyndetic A₁ := by
      rw [hA₁_eq]; exact (lem_2_3_ps_2 y₀ A₀').mpr hA₀'ps
    obtain ⟨n₁, hn₁⟩ := thm_2_4_ip_vdw hA₁_ps ((y₀ : ℕ) ^ 2)
    let idx : ℕ := max 1 n₁
    have hidx1 : 1 ≤ idx := le_max_left 1 n₁
    have hidx_card : n₁ ≤ (S idx).card := by
      have hne : idx ≠ 0 := Nat.ne_of_gt hidx1
      have hcard : (S idx).card = idx := by simpa [hne] using hScard idx
      exact (le_max_right 1 n₁).trans_eq hcard.symm
    obtain ⟨y₁, hy₁S, hA₁'ps⟩ := hn₁ (S idx) hidx_card
    set A₁' : Set ℕ+ :=
      A₁ ∩ ⋂ (i : ℕ+) (_ : (i : ℕ) ≤ (y₀ : ℕ) ^ 2), Set.leftAddPreimageSet (i * y₁) A₁
    have hy₁C₁ : y₁ ∈ C₁ := hSi_sub idx hidx1 hy₁S
    by_cases hcase1 : (((y₁ * ·) '' A₁') ∩ C₁).Nonempty
    · obtain ⟨_, ⟨z, hzA₁', rfl⟩, hy₁zC₁⟩ := hcase1
      refine ⟨z, y₁, Or.inr ?_⟩
      intro w hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hzA₁'.1.2
      · exact hy₁C₁
      · simpa [mul_comm] using hy₁zC₁
      · have h1le : ((1 : ℕ+) : ℕ) ≤ (y₀ : ℕ) ^ 2 := by
          rw [PNat.val_ofNat, sq]
          exact Nat.mul_le_mul y₀.pos y₀.pos
        have h1 : (1 : ℕ+) * y₁ + z ∈ A₁ :=
          Set.mem_iInter.mp (Set.mem_iInter.mp hzA₁'.2 (1 : ℕ+)) h1le
        have hadd : (1 : ℕ+) * y₁ + z = z + y₁ := by rw [one_mul, add_comm]
        exact (hadd ▸ h1).2
    · have hmul1_ps : Set.IsAddSemigroupPiecewiseSyndetic ((y₁ * ·) '' A₁') :=
        (lem_2_3_ps_2 y₁ A₁').mpr hA₁'ps
      obtain ⟨x', hx'img⟩ := pnat_aps_nonempty hmul1_ps
      have hx'C₀ : x' ∈ C₀ :=
        (hcov.symm ▸ Set.mem_univ x' : x' ∈ C₀ ∪ C₁).resolve_right fun hx'C₁ ↦
          hcase1 ⟨x', hx'img, hx'C₁⟩
      obtain ⟨w, hwA₁', hx'eq⟩ := hx'img
      obtain ⟨x, hxA₀', hweq⟩ := hwA₁'.1.1
      refine ⟨x, y₀ * y₁, Or.inl ?_⟩
      intro z hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hxA₀'.1
      · exact hS0i_mul idx hidx1 y₀ hy₀S y₁ hy₁S
      · have hmul_eq : x * (y₀ * y₁) = x' := by
          dsimp only at hx'eq hweq
          rw [← hx'eq, ← hweq]; exact PNat.eq (by simp only [PNat.mul_coe]; ring)
        exact hmul_eq ▸ hx'C₀
      · have hsq_le : ((y₀ * y₀ : ℕ+) : ℕ) ≤ (y₀ : ℕ) ^ 2 := by
          simp only [PNat.mul_coe, sq, le_rfl]
        have hshift : (y₀ * y₀) * y₁ + w ∈ A₁ :=
          Set.mem_iInter.mp (Set.mem_iInter.mp hwA₁'.2 (y₀ * y₀)) hsq_le
        obtain ⟨u, huA₀', hueq⟩ := hshift.1
        have hsum_eq : y₀ * u = y₀ * (x + y₀ * y₁) := by
          dsimp only at hueq hweq
          rw [hueq, ← hweq]
          exact PNat.eq (by simp only [PNat.add_coe, PNat.mul_coe]; ring)
        have hux : u = x + y₀ * y₁ := mul_left_cancel hsum_eq
        exact hux ▸ huA₀'.1

/-- Every locally balanced 2-covering `C₀ ∪ C₁ = Set.univ` of `ℕ+` contains a monochromatic
quadruple `{x, y, x * y, x + y}`. -/
theorem thm_3_4_balanced_quad {C₀ C₁ : Set ℕ+} (hbal : IsLocallyBalanced C₀ C₁) :
    ∃ x y : ℕ+, ({x, y, x * y, x + y} : Set ℕ+) ⊆ C₀ ∨ ({x, y, x * y, x + y} : Set ℕ+) ⊆ C₁ := by
  have hcov : C₀ ∪ C₁ = Set.univ := (isLocallyBalanced_iff.mp hbal).1
  by_cases hC₀ : Set.IsAddSemigroupPiecewiseSyndetic C₀
  · by_cases hC₁ : Set.IsAddSemigroupPiecewiseSyndetic C₁
    · obtain ⟨L, e, hL, heL, he, hcases⟩ := hbal.exists_isMinimalMulLeftIdeal_mem
      rcases hcases with ⟨hC₀e, p, hpL, hC₁p⟩ | ⟨hC₁e, p, hpL, hC₀p⟩
      · obtain ⟨x, y, hxy⟩ :=
          balanced_quad_of_ideal (Set.union_comm C₀ C₁ ▸ hcov) hL heL he hpL hC₁p hC₀e hC₁
        exact ⟨x, y, hxy.symm⟩
      · exact balanced_quad_of_ideal hcov hL heL he hpL hC₀p hC₁e hC₀
    · obtain ⟨x, y, hxy⟩ := balanced_quad_of_not_aps hcov hC₁
      exact ⟨x, y, Or.inl hxy⟩
  · obtain ⟨x, y, hxy⟩ := balanced_quad_of_not_aps (Set.union_comm C₀ C₁ ▸ hcov) hC₀
    exact ⟨x, y, Or.inr hxy⟩

/-- Every locally balanced 2-coloring of `ℕ+` contains a monochromatic quadruple
`{x, y, x * y, x + y}`. -/
theorem thm_3_4_balanced_quad_coloring {c : ℕ+ → Fin 2} (hbal : IsLocallyBalancedColoring c) :
    ∃ (col : Fin 2) (x y : ℕ+), HasMonoQuad c col x y := by
  obtain ⟨x, y, hxy | hxy⟩ := thm_3_4_balanced_quad (isLocallyBalancedColoring_iff.mp hbal)
  · refine ⟨0, x, y, hasMonoQuad_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · exact hxy (by simp)
    · exact hxy (by simp)
    · exact hxy (by simp)
    · exact hxy (by simp)
  · refine ⟨1, x, y, hasMonoQuad_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · exact hxy (by simp)
    · exact hxy (by simp)
    · exact hxy (by simp)
    · exact hxy (by simp)

/-! ### 3. Monochromatic Moreira Configurations in Locally Balanced 2-Colorings -/

private lemma val_prod_pnat {ι : Type*} (s : Finset ι) (f : ι → ℕ+) :
    ((∏ i ∈ s, f i : ℕ+) : ℕ) = ∏ i ∈ s, (f i : ℕ) := by
  rw [← PNat.coe_coeMonoidHom, map_prod]

private lemma exists_mul_prod_Ico_eq_of_partial_chain {A : ℕ → Set ℕ+} {y : ℕ → ℕ+} {m : ℕ}
    (hdiv : ∀ s < m, A (s + 1) ⊆ (y s * ·) '' A s) {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m)
    {u : ℕ+} (hu : u ∈ A b) : ∃ x0 : ℕ+, x0 * ∏ s ∈ Finset.Ico a b, y s = u := by
  induction b generalizing u with
  | zero => exact ⟨u, by rw [Nat.eq_zero_of_le_zero hab]; simp⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨u, by simp⟩
    · obtain ⟨v, hv, rfl⟩ := hdiv b (Nat.lt_of_succ_le hbm) hu
      obtain ⟨x0, hx0⟩ := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hbm) hv
      refine ⟨x0, ?_⟩
      rw [Finset.prod_Ico_succ_top (Nat.le_of_lt_succ hlt), ← mul_assoc, hx0, mul_comm]

private lemma extract_moreira_of_partial_chain (c : ℕ+ → Fin 2) (col : Fin 2) {n : ℕ}
    (hn : 1 ≤ n) (k M m : ℕ) (A : ℕ → Set ℕ+) (y : ℕ → ℕ+) (idx : Fin n → ℕ)
    (hidx : StrictMono idx) (hidx_le : idx ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ≤ m)
    (hstep : ∀ s < m, A (s + 1) ⊆ (y s * ·) '' (A s ∩
      ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * ∏ r ∈ Finset.range s, (y r : ℕ) ^ 2),
        Set.leftAddPreimageSet (f * y s) (A s)))
    (hy_gt : ∀ s < m, max M (∏ r ∈ Finset.range s, (y r : ℕ)) < (y s : ℕ))
    (hA_last_ps : Set.IsAddSemigroupPiecewiseSyndetic
      (A (idx ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)))
    (hA_col : ∀ r : Fin n, ∀ z ∈ A (idx r), c z = col)
    (hprod_col : ∀ r : Fin n, r.1 ≠ 0 →
      c (∏ s ∈ Finset.Ico (idx ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r.2⟩) (idx r), y s) =
        col) :
    ∃ x : Fin n → ℕ+,
      Function.Injective x ∧ (∀ i, M < (x i : ℕ)) ∧ (∀ i, c (x i) = col) ∧
      HasMonoMoreiraConfig c col k x := by
  let A' : ℕ → Set ℕ+ := fun s ↦ if s ≤ m then A s else ∅
  have hstep' : ∀ s : ℕ, A' (s + 1) ⊆ (y s * ·) '' (A' s ∩
      ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * ∏ r ∈ Finset.range s, (y r : ℕ) ^ 2),
        Set.leftAddPreimageSet (f * y s) (A' s)) := by
    intro s
    by_cases hs : s < m
    · have hs1 : s + 1 ≤ m := hs
      have hs0 : s ≤ m := Nat.le_of_lt hs
      simp only [A', hs1, hs0, ite_true]
      exact hstep s hs
    · have hs1 : ¬ s + 1 ≤ m := by omega
      simp only [A', hs1, ite_false, Set.empty_subset]
  let zero : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hidx_le_m : ∀ r : Fin n, idx r ≤ m := fun r ↦
    (hidx.monotone (show r ≤ last by change r.1 ≤ n - 1; omega)).trans hidx_le
  let Ptop : ℕ+ := ∏ s ∈ Finset.Ico (idx zero) (idx last), y s
  let tailVal : Fin n → ℕ := fun r ↦ if r.1 = 0 then 0 else
    ((∏ s ∈ Finset.Ico (idx ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r.2⟩) (idx r),
      y s : ℕ+) : ℕ)
  let Bmax : ℕ := max M (Finset.univ.sup tailVal)
  obtain ⟨u, huA, hu_not⟩ := ((pnat_aps_infinite hA_last_ps).sdiff
    ((Set.finite_Iic (Bmax * (Ptop : ℕ))).preimage PNat.coe_injective.injOn)).nonempty
  obtain ⟨x0, hx0_eq⟩ := exists_mul_prod_Ico_eq_of_partial_chain
    (fun s hs ↦ (hstep s hs).trans (Set.image_mono Set.inter_subset_left))
    (hidx.monotone (show zero ≤ last from Nat.zero_le _)) hidx_le huA
  have hx0_gt : Bmax < (x0 : ℕ) := by
    have hu_gt : Bmax * (Ptop : ℕ) < (u : ℕ) := by
      change ¬ ((u : ℕ) ≤ Bmax * (Ptop : ℕ)) at hu_not; omega
    have hval : (x0 : ℕ) * (Ptop : ℕ) = (u : ℕ) := by
      rw [← PNat.mul_coe]; exact congrArg PNat.val hx0_eq
    exact Nat.lt_of_mul_lt_mul_right (hval ▸ hu_gt)
  let x : Fin n → ℕ+ := fun r ↦ if r.1 = 0 then x0 else
    ∏ s ∈ Finset.Ico (idx ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r.2⟩) (idx r), y s
  have hx_lt_of_pos : ∀ {r₁ r₂ : Fin n}, r₁.1 ≠ 0 → r₁ < r₂ → (x r₁ : ℕ) < (x r₂ : ℕ) := by
    intro r₁ r₂ hr₁ h12
    have hr₂ : r₂.1 ≠ 0 := by have : r₁.1 < r₂.1 := h12; omega
    let r₁' : Fin n := ⟨r₁.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r₁.2⟩
    let r₂' : Fin n := ⟨r₂.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r₂.2⟩
    have hlt₂ : idx r₂' < idx r₂ := hidx (show r₂' < r₂ by change r₂.1 - 1 < r₂.1; omega)
    set m₂ : ℕ := idx r₂ - 1
    have hm₂_lt : m₂ < m := lt_of_lt_of_le (by omega) (hidx_le_m r₂)
    have hle1 : (x r₁ : ℕ) ≤ ∏ s ∈ Finset.range m₂, (y s : ℕ) := by
      change ((if r₁.1 = 0 then x0 else ∏ s ∈ Finset.Ico (idx r₁') (idx r₁), y s : ℕ+) : ℕ) ≤ _
      simp only [hr₁, ite_false, val_prod_pnat]
      refine Finset.prod_le_prod_of_subset_of_one_le (fun s hs ↦ ?_) (fun s _ _ ↦ (y s).pos)
      have hs1 : s < idx r₁ := (Finset.mem_Ico.mp hs).2
      have h12' : idx r₁ ≤ idx r₂' := hidx.monotone
        (by change r₁.1 ≤ r₂.1 - 1; have : r₁.1 < r₂.1 := h12; omega)
      exact Finset.mem_range.mpr (by omega)
    have hle2 : (y m₂ : ℕ) ≤ (x r₂ : ℕ) := by
      change _ ≤ ((if r₂.1 = 0 then x0 else ∏ s ∈ Finset.Ico (idx r₂') (idx r₂), y s : ℕ+) : ℕ)
      simp only [hr₂, ite_false, val_prod_pnat]
      exact Finset.single_le_prod (f := fun s ↦ (y s : ℕ)) (fun s _ ↦ (y s).pos)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    exact lt_of_le_of_lt hle1
      (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (hy_gt m₂ hm₂_lt)) hle2)
  have hx_inj : Function.Injective x := fun r₁ r₂ heq ↦ by
    by_contra hne
    have hval : (x r₁ : ℕ) = (x r₂ : ℕ) := congrArg PNat.val heq
    by_cases h1 : r₁.1 = 0
    · have h2 : r₂.1 ≠ 0 := fun h2 ↦ hne (Fin.ext (h1.trans h2.symm))
      have hx1 : (x r₁ : ℕ) = (x0 : ℕ) := by simp [x, h1]
      have hx2 : (x r₂ : ℕ) ≤ Bmax := le_trans
        (by simpa [x, tailVal, h2] using Finset.le_sup (f := tailVal) (Finset.mem_univ r₂))
        (le_max_right _ _)
      omega
    · by_cases h2 : r₂.1 = 0
      · have hx2 : (x r₂ : ℕ) = (x0 : ℕ) := by simp [x, h2]
        have hx1 : (x r₁ : ℕ) ≤ Bmax := le_trans
          (by simpa [x, tailVal, h1] using Finset.le_sup (f := tailVal) (Finset.mem_univ r₁))
          (le_max_right _ _)
        omega
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hx_lt_of_pos h1 hlt).ne hval
        · exact (hx_lt_of_pos h2 hgt).ne hval.symm
  have hx_gt : ∀ r : Fin n, M < (x r : ℕ) := by
    intro r
    by_cases hr : r.1 = 0
    · simp only [x, hr, ite_true]; exact lt_of_le_of_lt (le_max_left _ _) hx0_gt
    · let r' : Fin n := ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r.2⟩
      have hlt : idx r' < idx r := hidx (show r' < r by change r.1 - 1 < r.1; omega)
      have hr'_lt : idx r' < m := lt_of_lt_of_le hlt (hidx_le_m r)
      change M < ((if r.1 = 0 then x0 else ∏ s ∈ Finset.Ico (idx r') (idx r), y s : ℕ+) : ℕ)
      simp only [hr, ite_false, val_prod_pnat]
      exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (hy_gt (idx r') hr'_lt))
        (Finset.single_le_prod (f := fun s ↦ (y s : ℕ)) (fun s _ ↦ (y s).pos)
          (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩))
  have hx0_mem' : x0 * Ptop ∈ A' (idx last) := by
    have hle : idx last ≤ m := hidx_le
    simpa only [A', hle, ite_true] using hx0_eq ▸ huA
  have hmor : HasMonoMoreiraConfig c col k x := by
    rw [hasMonoMoreiraConfig_iff]
    intro i d hd
    have hmem' := Combinatorics.moreira_config_mem_of_step_chain hstep' hn hidx hx0_mem' i d hd
    have hle : idx i ≤ m := hidx_le_m i
    simp only [A', hle, ite_true] at hmem'
    exact hA_col i _ hmem'
  have hx_col : ∀ r : Fin n, c (x r) = col := by
    intro r
    by_cases hr : r.1 = 0
    · have hr0 : r = zero := Fin.ext hr
      subst hr0
      have h0 := (hasMonoMoreiraConfig_iff.mp hmor) zero (fun _ ↦ 0) (fun _ ↦ Nat.zero_le k)
      have hf : Finset.univ.filter (· ≤ zero) = {zero} := by
        ext ⟨j, hj⟩; simp [Fin.le_def, Fin.ext_iff, zero]
      have heq : (⟨((∏ j ∈ Finset.univ.filter (· ≤ zero), x j : ℕ+) : ℕ) +
          ∑ j ∈ Finset.univ.filter (zero < ·), 0 * (x j : ℕ),
          Nat.add_pos_left (∏ j ∈ Finset.univ.filter (· ≤ zero), x j).pos _⟩ : ℕ+) = x zero :=
        PNat.eq (by simp [hf])
      exact heq ▸ h0
    · simpa only [x, hr, ite_false] using hprod_col r hr
  exact ⟨x, hx_inj, hx_gt, hx_col, hmor⟩

private lemma eq_one_sub_of_ne_fin2 {a b : Fin 2} (h : a ≠ b) : a = 1 - b := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma color_class_compl (c : ℕ+ → Fin 2) (j : Fin 2) :
    {z : ℕ+ | c z = j} ∪ {z : ℕ+ | c z = 1 - j} = Set.univ := by
  ext z
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases hz : c z = j
  · exact Or.inl hz
  · exact Or.inr (eq_one_sub_of_ne_fin2 hz)

private lemma local_moreira_of_not_aps (c : ℕ+ → Fin 2) (j : Fin 2)
    (hB : ¬ Set.IsAddSemigroupPiecewiseSyndetic {z : ℕ+ | c z = 1 - j})
    {n : ℕ} (hn : 1 ≤ n) (k M : ℕ) :
    ∃ x : Fin n → ℕ+,
      Function.Injective x ∧ (∀ i, M < (x i : ℕ)) ∧ (∀ i, c (x i) = j) ∧
      HasMonoMoreiraConfig c j k x := by
  classical
  set A : Set ℕ+ := {z : ℕ+ | c z = j}
  set B : Set ℕ+ := {z : ℕ+ | c z = 1 - j}
  have hcov : A ∪ B = Set.univ := color_class_compl c j
  have hA_aps : Set.IsAddSemigroupPiecewiseSyndetic A := by
    simpa [Set.univ_inter] using
      pnat_aps_inter_of_not_aps Set.isAddSemigroupPiecewiseSyndetic_univ hcov hB
  have hA_mps : Set.IsSemigroupPiecewiseSyndetic A :=
    (isThickSet_of_union_univ_not_aps hcov hB).isSemigroupPiecewiseSyndetic
  have hstep_ex : ∀ (X : Set ℕ+), Set.IsAddSemigroupPiecewiseSyndetic X → ∀ P : ℕ,
      ∃ q : ℕ+ × Set ℕ+, max M P < (q.1 : ℕ) ∧ q.1 ∈ A ∧
        Set.IsAddSemigroupPiecewiseSyndetic q.2 ∧ q.2 ⊆ A ∧
        q.2 ⊆ (q.1 * ·) '' (X ∩
          ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * P ^ 2), Set.leftAddPreimageSet (f * q.1) X) := by
    intro X hX P
    obtain ⟨N, hN⟩ := thm_2_4_ip_vdw hX (k * P ^ 2)
    obtain ⟨S, hScard, hSgt, hSsub⟩ := lem_2_3_ps_3 hA_mps N (max M P)
    obtain ⟨ym, hymS, hDps⟩ := hN S hScard.ge
    have hym_gt : max M P < (ym : ℕ) := Finset.lt_of_mem_pnatNonemptySums hSgt hymS
    have hmul_ps : Set.IsAddSemigroupPiecewiseSyndetic ((ym * ·) '' (X ∩
        ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * P ^ 2), Set.leftAddPreimageSet (f * ym) X)) :=
      (lem_2_3_ps_2 ym _).mpr hDps
    have hnext_ps := pnat_aps_inter_of_not_aps hmul_ps hcov hB
    exact ⟨(ym, _), hym_gt, hSsub hymS, hnext_ps, Set.inter_subset_right, Set.inter_subset_left⟩
  let seq : ℕ → {st : Set ℕ+ × ℕ // Set.IsAddSemigroupPiecewiseSyndetic st.1 ∧ st.1 ⊆ A} :=
    Nat.rec ⟨(A, 1), hA_aps, Subset.rfl⟩ fun _ ih ↦
      let q := hstep_ex ih.1.1 ih.2.1 ih.1.2
      ⟨(q.choose.2, ih.1.2 * (q.choose.1 : ℕ)), q.choose_spec.2.2.1, q.choose_spec.2.2.2.1⟩
  let Aseq : ℕ → Set ℕ+ := fun m ↦ (seq m).1.1
  let Pseq : ℕ → ℕ := fun m ↦ (seq m).1.2
  let y : ℕ → ℕ+ := fun m ↦ (hstep_ex (seq m).1.1 (seq m).2.1 (seq m).1.2).choose.1
  have hPseq : ∀ m : ℕ, Pseq m = ∏ r ∈ Finset.range m, (y r : ℕ) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Finset.prod_range_succ, ← ih]
  have hy_gt : ∀ m : ℕ, max M (∏ r ∈ Finset.range m, (y r : ℕ)) < (y m : ℕ) := fun m ↦ by
    rw [← hPseq m]
    exact (hstep_ex (seq m).1.1 (seq m).2.1 (seq m).1.2).choose_spec.1
  have hy_mem : ∀ m : ℕ, y m ∈ A := fun m ↦
    (hstep_ex (seq m).1.1 (seq m).2.1 (seq m).1.2).choose_spec.2.1
  have hstep : ∀ m : ℕ, Aseq (m + 1) ⊆ (y m * ·) '' (Aseq m ∩
      ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * ∏ r ∈ Finset.range m, (y r : ℕ) ^ 2),
        Set.leftAddPreimageSet (f * y m) (Aseq m)) := fun m ↦ by
    have hsq : ∏ r ∈ Finset.range m, (y r : ℕ) ^ 2 = Pseq m ^ 2 := by
      rw [hPseq m, Finset.prod_pow]
    rw [hsq]
    exact (hstep_ex (seq m).1.1 (seq m).2.1 (seq m).1.2).choose_spec.2.2.2.2
  let idx : Fin n → ℕ := fun r ↦ r.1
  refine extract_moreira_of_partial_chain c j hn k M (n - 1) Aseq y idx
    (fun _ _ h ↦ h) le_rfl (fun s _ ↦ hstep s) (fun s _ ↦ hy_gt s) (seq (n - 1)).2.1
    (fun r z hz ↦ (seq r.1).2.2 hz) ?_
  intro r hr
  have hico : Finset.Ico (r.1 - 1) r.1 = {r.1 - 1} := by
    have h1 : r.1 = (r.1 - 1) + 1 := by omega
    conv_lhs => rw [h1]
    exact Nat.Ico_succ_singleton (r.1 - 1)
  change c (∏ s ∈ Finset.Ico (r.1 - 1) r.1, y s) = j
  rw [hico, Finset.prod_singleton]
  exact hy_mem (r.1 - 1)

private lemma le_val_of_mem_growing_blocks {S : ℕ → Finset ℕ+}
    (hcard : ∀ r, 1 ≤ r → (S r).card = r)
    (hgrow : ∀ i j, i < j → ∀ x ∈ (S i).pnatNonemptySums, ∀ z ∈ S j, x < z) :
    ∀ r, 1 ≤ r → ∀ z ∈ S r, r ≤ (z : ℕ) := by
  intro r
  induction r with
  | zero => intro h0; omega
  | succ r ih =>
    intro _ z hz
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact z.pos
    · have hne : (S r).Nonempty := Finset.card_pos.mp (by rw [hcard r hr]; exact hr)
      obtain ⟨w, hw⟩ := hne
      have hw_le : r ≤ (w : ℕ) := ih hr w hw
      have hlt : w < z := hgrow r (r + 1) (Nat.lt_succ_self r) w
        (Finset.mem_pnatNonemptySums_of_mem hw) z hz
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hw_le hlt)

/-- Block-extension induction inside a single application of `thm_3_2_pos_plus_plus`: given a valid
partial step-chain up to `m` ending in `A`, after at most `d + 1` steps we either return to `A`
with the block product `∏_{s ∈ [m, m')} y' s ∈ A`, or stay in `B` for `d + 1` consecutive sets
`A'_{m+1}, ..., A'_{m+1+d}` with step sizes `y'_{m+1}, ..., y'_{m+d} ∈ B` and tracked union `F`. -/
private lemma block_inner_induction (c : ℕ+ → Fin 2) (j : Fin 2) (k M : ℕ)
    {S : ℕ → Finset ℕ+} {N₀ : ℕ}
    (hS0_card : (S 0).card = N₀)
    (hSr_card : ∀ r, 1 ≤ r → (S r).card = r)
    (hS_grow : ∀ i₁ i₂, i₁ < i₂ → ∀ x ∈ (S i₁).pnatNonemptySums, ∀ z ∈ S i₂, x < z)
    (hdis : Pairwise (Disjoint on S))
    (hdich : ∀ F : Finset ℕ+, F.Nonempty → (F : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) →
      ((S 0 ∩ F).Nonempty → Combinatorics.prodOfSums S F ∈ {z : ℕ+ | c z = j}) ∧
      (Disjoint (S 0) F → Combinatorics.prodOfSums S F ∈ {z : ℕ+ | c z = 1 - j}))
    (m : ℕ) (Aseq : ℕ → Set ℕ+) (y : ℕ → ℕ+)
    (hS0_gt : ∀ s ∈ S 0, max M (∏ r ∈ Finset.range m, (y r : ℕ)) < (s : ℕ))
    (hN₀ : ∀ T : Finset ℕ+, N₀ ≤ T.card →
      ∃ d ∈ T.pnatNonemptySums, Set.IsAddSemigroupPiecewiseSyndetic
        (Aseq m ∩ ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * (∏ r ∈ Finset.range m, (y r : ℕ)) ^ 2),
          Set.leftAddPreimageSet (f * d) (Aseq m)))
    (hstep : ∀ s < m, Aseq (s + 1) ⊆ (y s * ·) '' (Aseq s ∩
      ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * ∏ r ∈ Finset.range s, (y r : ℕ) ^ 2),
        Set.leftAddPreimageSet (f * y s) (Aseq s)))
    (hy_gt : ∀ s < m, max M (∏ r ∈ Finset.range s, (y r : ℕ)) < (y s : ℕ)) :
    ∀ d : ℕ,
      (∃ (m' : ℕ) (A' : ℕ → Set ℕ+) (y' : ℕ → ℕ+),
        m < m' ∧
        (∀ s ≤ m, A' s = Aseq s) ∧
        (∀ s < m, y' s = y s) ∧
        (∀ s < m', A' (s + 1) ⊆ (y' s * ·) '' (A' s ∩
          ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * ∏ r ∈ Finset.range s, (y' r : ℕ) ^ 2),
            Set.leftAddPreimageSet (f * y' s) (A' s))) ∧
        (∀ s < m', max M (∏ r ∈ Finset.range s, (y' r : ℕ)) < (y' s : ℕ)) ∧
        Set.IsAddSemigroupPiecewiseSyndetic (A' m') ∧
        A' m' ⊆ {z : ℕ+ | c z = j} ∧
        ∏ s ∈ Finset.Ico m m', y' s ∈ {z : ℕ+ | c z = j}) ∨
      (∃ (A' : ℕ → Set ℕ+) (y' : ℕ → ℕ+) (bmax : ℕ) (F : Finset ℕ+),
        (∀ s ≤ m, A' s = Aseq s) ∧
        (∀ s < m, y' s = y s) ∧
        (∀ s < m + 1 + d, A' (s + 1) ⊆ (y' s * ·) '' (A' s ∩
          ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * ∏ r ∈ Finset.range s, (y' r : ℕ) ^ 2),
            Set.leftAddPreimageSet (f * y' s) (A' s))) ∧
        (∀ s < m + 1 + d, max M (∏ r ∈ Finset.range s, (y' r : ℕ)) < (y' s : ℕ)) ∧
        Set.IsAddSemigroupPiecewiseSyndetic (A' (m + 1 + d)) ∧
        (∀ q ≤ d, A' (m + 1 + q) ⊆ {z : ℕ+ | c z = 1 - j}) ∧
        (∀ q < d, y' (m + 1 + q) ∈ {z : ℕ+ | c z = 1 - j}) ∧
        (S 0 ∩ F).Nonempty ∧
        (F : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) ∧
        (∀ i, bmax < i → Disjoint (S i) F) ∧
        Combinatorics.prodOfSums S F = ∏ s ∈ Finset.Ico m (m + 1 + d), y' s) := by
  intro d
  induction d with
  | zero =>
    obtain ⟨ym, hymS, hDps⟩ := hN₀ (S 0) hS0_card.ge
    obtain ⟨H₀, hH₀ne, hH₀sub, hym_eq⟩ := Finset.mem_pnatNonemptySums_iff.mp hymS
    have hym_gt : max M (∏ r ∈ Finset.range m, (y r : ℕ)) < (ym : ℕ) :=
      Finset.lt_of_mem_pnatNonemptySums hS0_gt hymS
    have hmul_ps : Set.IsAddSemigroupPiecewiseSyndetic ((ym * ·) '' (Aseq m ∩
        ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * (∏ r ∈ Finset.range m, (y r : ℕ)) ^ 2),
          Set.leftAddPreimageSet (f * ym) (Aseq m))) :=
      (lem_2_3_ps_2 ym _).mpr hDps
    obtain ⟨col', hnext_ps⟩ := lem_2_3_ps_1_cover hmul_ps c
    let A' : ℕ → Set ℕ+ := fun s ↦ if s = m + 1 then
      ((ym * ·) '' (Aseq m ∩
        ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * (∏ r ∈ Finset.range m, (y r : ℕ)) ^ 2),
          Set.leftAddPreimageSet (f * ym) (Aseq m))) ∩ {z : ℕ+ | c z = col'}
      else Aseq s
    let y' : ℕ → ℕ+ := fun s ↦ if s = m then ym else y s
    have hA'eq : ∀ s ≤ m, A' s = Aseq s := fun s hs ↦ by
      have hne : s ≠ m + 1 := by omega
      simp [A', hne]
    have hy'eq : ∀ s < m, y' s = y s := fun s hs ↦ by
      have hne : s ≠ m := by omega
      simp [y', hne]
    have hprod_eq : ∀ s ≤ m, ∏ r ∈ Finset.range s, (y' r : ℕ) = ∏ r ∈ Finset.range s, (y r : ℕ) :=
      fun s hs ↦ Finset.prod_congr rfl fun r hr ↦ by
        rw [hy'eq r (lt_of_lt_of_le (Finset.mem_range.mp hr) hs)]
    have hsq_eq : ∀ s ≤ m,
        ∏ r ∈ Finset.range s, (y' r : ℕ) ^ 2 = ∏ r ∈ Finset.range s, (y r : ℕ) ^ 2 :=
      fun s hs ↦ Finset.prod_congr rfl fun r hr ↦ by
        rw [hy'eq r (lt_of_lt_of_le (Finset.mem_range.mp hr) hs)]
    have hstep' : ∀ s < m + 1, A' (s + 1) ⊆ (y' s * ·) '' (A' s ∩
        ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * ∏ r ∈ Finset.range s, (y' r : ℕ) ^ 2),
          Set.leftAddPreimageSet (f * y' s) (A' s)) := by
      intro s hs
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hlt | hsm
      · rw [hA'eq (s + 1) hlt, hA'eq s (Nat.le_of_lt hlt), hy'eq s hlt,
          hsq_eq s (Nat.le_of_lt hlt)]
        exact hstep s hlt
      · subst hsm
        rw [hA'eq s le_rfl, hsq_eq s le_rfl, Finset.prod_pow]
        simp only [A', y', ite_true]
        exact Set.inter_subset_left
    have hy'gt : ∀ s < m + 1, max M (∏ r ∈ Finset.range s, (y' r : ℕ)) < (y' s : ℕ) := by
      intro s hs
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hlt | hsm
      · rw [hy'eq s hlt, hprod_eq s (Nat.le_of_lt hlt)]; exact hy_gt s hlt
      · subst hsm
        rw [hprod_eq s le_rfl]; simp only [y', ite_true]; exact hym_gt
    have hpos0 : Combinatorics.prodOfSums S H₀ = ∏ s ∈ Finset.Ico m (m + 1), y' s := by
      rw [Nat.Ico_succ_singleton, Finset.prod_singleton]
      simp only [y', ite_true]
      exact PNat.eq
        ((Combinatorics.prodOfSums_eq_sum_of_subset hdis hH₀ne hH₀sub).trans hym_eq.symm)
    have hH₀U : (H₀ : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) :=
      fun s hs ↦ Set.mem_iUnion.mpr ⟨0, hH₀sub hs⟩
    have hH₀inter : (S 0 ∩ H₀).Nonempty := by rwa [Finset.inter_eq_right.mpr hH₀sub]
    by_cases hcol : col' = j
    · left
      refine ⟨m + 1, A', y', Nat.lt_succ_self m, hA'eq, hy'eq, hstep', hy'gt,
        by simpa [A'] using hnext_ps, ?_, ?_⟩
      · intro z hz
        simp only [A', ite_true] at hz
        exact hcol ▸ hz.2
      · exact hpos0 ▸ (hdich H₀ hH₀ne hH₀U).1 hH₀inter
    · right
      have hcol1 : col' = 1 - j := eq_one_sub_of_ne_fin2 hcol
      refine ⟨A', y', 0, H₀, hA'eq, hy'eq, hstep', hy'gt, by simpa [A'] using hnext_ps,
        fun q hq ↦ ?_, fun q hq ↦ absurd hq (Nat.not_lt_zero q), hH₀inter, hH₀U, ?_, hpos0⟩
      · obtain rfl : q = 0 := Nat.eq_zero_of_le_zero hq
        intro z hz
        simp only [Nat.add_zero, A', ite_true] at hz
        exact hcol1 ▸ hz.2
      · intro i hi
        exact (hdis (Nat.ne_of_gt hi)).mono_right hH₀sub
  | succ d ih =>
    rcases ih with hA_out | ⟨A₁, y₁, bmax, F, hA₁eq, hy₁eq, hstep₁, hy₁gt, hA₁ps,
        hA₁B, hy₁B, hFinter, hFU, hFdisj, hFprod⟩
    · exact Or.inl hA_out
    · set s : ℕ := m + 1 + d
      set Ps : ℕ := ∏ r ∈ Finset.range s, (y₁ r : ℕ)
      obtain ⟨Ns, hNs⟩ := thm_2_4_ip_vdw hA₁ps (k * Ps ^ 2)
      let b' : ℕ := max (bmax + 1) (max Ns (max M Ps + 1))
      have hb'_gt : bmax < b' := lt_of_lt_of_le (Nat.lt_succ_self bmax) (le_max_left _ _)
      have hb'_pos : 1 ≤ b' := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hb'_gt)
      have hb'_card : Ns ≤ (S b').card := by
        rw [hSr_card b' hb'_pos]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      obtain ⟨ys, hysS, hDs_ps⟩ := hNs (S b') hb'_card
      obtain ⟨H', hH'ne, hH'sub, hys_eq⟩ := Finset.mem_pnatNonemptySums_iff.mp hysS
      have hSb'_gt : ∀ z ∈ S b', max M Ps < (z : ℕ) := fun z hz ↦ by
        have hle : b' ≤ (z : ℕ) := le_val_of_mem_growing_blocks hSr_card hS_grow b' hb'_pos z hz
        have h1 : max M Ps + 1 ≤ b' := le_trans (le_max_right _ _) (le_max_right _ _)
        omega
      have hys_gt : max M Ps < (ys : ℕ) := Finset.lt_of_mem_pnatNonemptySums hSb'_gt hysS
      have hmul_ps : Set.IsAddSemigroupPiecewiseSyndetic ((ys * ·) '' (A₁ s ∩
          ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * Ps ^ 2), Set.leftAddPreimageSet (f * ys) (A₁ s))) :=
        (lem_2_3_ps_2 ys _).mpr hDs_ps
      obtain ⟨col', hnext_ps⟩ := lem_2_3_ps_1_cover hmul_ps c
      let A₂ : ℕ → Set ℕ+ := fun t ↦ if t = s + 1 then
        ((ys * ·) '' (A₁ s ∩
          ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * Ps ^ 2), Set.leftAddPreimageSet (f * ys) (A₁ s))) ∩
          {z : ℕ+ | c z = col'}
        else A₁ t
      let y₂ : ℕ → ℕ+ := fun t ↦ if t = s then ys else y₁ t
      have hA₂eq₁ : ∀ t ≤ s, A₂ t = A₁ t := fun t ht ↦ by
        have hne : t ≠ s + 1 := by omega
        simp [A₂, hne]
      have hy₂eq₁ : ∀ t < s, y₂ t = y₁ t := fun t ht ↦ by
        have hne : t ≠ s := by omega
        simp [y₂, hne]
      have hprod₂ : ∀ t ≤ s, ∏ r ∈ Finset.range t, (y₂ r : ℕ) = ∏ r ∈ Finset.range t, (y₁ r : ℕ) :=
        fun t ht ↦ Finset.prod_congr rfl fun r hr ↦ by
          rw [hy₂eq₁ r (lt_of_lt_of_le (Finset.mem_range.mp hr) ht)]
      have hsq₂ : ∀ t ≤ s,
          ∏ r ∈ Finset.range t, (y₂ r : ℕ) ^ 2 = ∏ r ∈ Finset.range t, (y₁ r : ℕ) ^ 2 :=
        fun t ht ↦ Finset.prod_congr rfl fun r hr ↦ by
          rw [hy₂eq₁ r (lt_of_lt_of_le (Finset.mem_range.mp hr) ht)]
      have hstep₂ : ∀ t < s + 1, A₂ (t + 1) ⊆ (y₂ t * ·) '' (A₂ t ∩
          ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * ∏ r ∈ Finset.range t, (y₂ r : ℕ) ^ 2),
            Set.leftAddPreimageSet (f * y₂ t) (A₂ t)) := by
        intro t ht
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | hts
        · rw [hA₂eq₁ (t + 1) hlt, hA₂eq₁ t (Nat.le_of_lt hlt), hy₂eq₁ t hlt,
            hsq₂ t (Nat.le_of_lt hlt)]
          exact hstep₁ t hlt
        · subst hts
          rw [hA₂eq₁ s le_rfl, hsq₂ s le_rfl, Finset.prod_pow]
          simp only [A₂, y₂, ite_true, Ps]
          exact Set.inter_subset_left
      have hy₂gt : ∀ t < s + 1, max M (∏ r ∈ Finset.range t, (y₂ r : ℕ)) < (y₂ t : ℕ) := by
        intro t ht
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | hts
        · rw [hy₂eq₁ t hlt, hprod₂ t (Nat.le_of_lt hlt)]; exact hy₁gt t hlt
        · subst hts
          rw [hprod₂ s le_rfl]; simp only [y₂, ite_true]; exact hys_gt
      have hsep : ∀ i : ℕ, ¬ ((S i ∩ F).Nonempty ∧ (S i ∩ H').Nonempty) := by
        intro i ⟨hFi, ⟨w, hw⟩⟩
        rw [Finset.mem_inter] at hw
        have hib : i = b' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdis hne) hw.1 (hH'sub hw.2)
        subst hib
        obtain ⟨v, hv⟩ := hFi
        rw [Finset.mem_inter] at hv
        exact Finset.disjoint_left.mp (hFdisj b' hb'_gt) hv.1 hv.2
      have hposH' : Combinatorics.prodOfSums S H' = ys :=
        PNat.eq ((Combinatorics.prodOfSums_eq_sum_of_subset hdis hH'ne hH'sub).trans hys_eq.symm)
      have hFU' : ((F ∪ H' : Finset ℕ+) : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) := by
        intro z hz
        rcases Finset.mem_union.mp hz with hzF | hzH'
        · exact hFU hzF
        · exact Set.mem_iUnion.mpr ⟨b', hH'sub hzH'⟩
      have hFinter' : (S 0 ∩ (F ∪ H')).Nonempty := by
        obtain ⟨w, hw⟩ := hFinter
        rw [Finset.mem_inter] at hw
        exact ⟨w, Finset.mem_inter.mpr ⟨hw.1, Finset.mem_union_left _ hw.2⟩⟩
      have hFne' : (F ∪ H').Nonempty := hH'ne.mono Finset.subset_union_right
      have hprod_new : Combinatorics.prodOfSums S (F ∪ H') = ∏ t ∈ Finset.Ico m (s + 1), y₂ t := by
        rw [Combinatorics.prodOfSums_union_of_disjoint hdis hsep, hFprod, hposH',
          Finset.prod_Ico_succ_top (by omega : m ≤ s)]
        have hcongr : ∏ t ∈ Finset.Ico m s, y₁ t = ∏ t ∈ Finset.Ico m s, y₂ t :=
          Finset.prod_congr rfl fun t ht ↦ (hy₂eq₁ t (Finset.mem_Ico.mp ht).2).symm
        rw [hcongr]
        simp only [y₂, ite_true]
      have hA₂eq : ∀ t ≤ m, A₂ t = Aseq t := fun t ht ↦
        (hA₂eq₁ t (by omega)).trans (hA₁eq t ht)
      have hy₂eq : ∀ t < m, y₂ t = y t := fun t ht ↦
        (hy₂eq₁ t (by omega)).trans (hy₁eq t ht)
      by_cases hcol : col' = j
      · left
        refine ⟨s + 1, A₂, y₂, by omega, hA₂eq, hy₂eq, hstep₂, hy₂gt,
          by simpa [A₂] using hnext_ps, ?_, ?_⟩
        · intro z hz
          simp only [A₂, ite_true] at hz
          exact hcol ▸ hz.2
        · exact hprod_new ▸ (hdich (F ∪ H') hFne' hFU').1 hFinter'
      · right
        have hcol1 : col' = 1 - j := eq_one_sub_of_ne_fin2 hcol
        have hysB : ys ∈ {z : ℕ+ | c z = 1 - j} := by
          have hH'U : (H' : Set ℕ+) ⊆ ⋃ i, (S i : Set ℕ+) :=
            fun z hz ↦ Set.mem_iUnion.mpr ⟨b', hH'sub hz⟩
          have hdis0 : Disjoint (S 0) H' :=
            (hdis (Nat.ne_of_lt hb'_pos)).mono_right hH'sub
          exact hposH' ▸ (hdich H' hH'ne hH'U).2 hdis0
        have hs1 : m + 1 + (d + 1) = s + 1 := (Nat.add_assoc (m + 1) d 1).symm
        have hA₂_top_ps : Set.IsAddSemigroupPiecewiseSyndetic (A₂ (m + 1 + (d + 1))) := by
          rw [hs1]
          simpa only [A₂, ite_true] using hnext_ps
        refine ⟨A₂, y₂, b', F ∪ H', hA₂eq, hy₂eq, hs1 ▸ hstep₂, hs1 ▸ hy₂gt,
          hA₂_top_ps, ?_, ?_, hFinter', hFU', ?_, hs1 ▸ hprod_new⟩
        · intro q hq
          rcases Nat.lt_or_eq_of_le hq with hlt | rfl
          · rw [hA₂eq₁ (m + 1 + q) (by omega)]
            exact hA₁B q (Nat.le_of_lt_succ hlt)
          · intro z hz
            rw [hs1] at hz
            simp only [A₂, ite_true] at hz
            exact hcol1 ▸ hz.2
        · intro q hq
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt | rfl
          · rw [hy₂eq₁ (m + 1 + q) (by omega)]
            exact hy₁B q hlt
          · simp only [y₂, s, ite_true]
            exact hysB
        · intro i hi
          rw [Finset.disjoint_union_right]
          exact ⟨hFdisj i (lt_trans hb'_gt hi), (hdis (Nat.ne_of_gt hi)).mono_right hH'sub⟩

private lemma local_moreira_of_ideal (c : ℕ+ → Fin 2) (j : Fin 2)
    {L : Set (Ultrafilter ℕ+)} (hL : Ultrafilter.IsMinimalMulLeftIdeal L)
    {e p : Ultrafilter ℕ+} (heL : e ∈ L) (he : Ultrafilter.IsUltraMulIdempotent e) (hpL : p ∈ L)
    (hAp : {z : ℕ+ | c z = j} ∈ p) (hBe : {z : ℕ+ | c z = 1 - j} ∈ e)
    (hA_aps : Set.IsAddSemigroupPiecewiseSyndetic {z : ℕ+ | c z = j})
    {n : ℕ} (hn : 1 ≤ n) (k M : ℕ) :
    ∃ (col : Fin 2) (x : Fin n → ℕ+),
      Function.Injective x ∧ (∀ i, M < (x i : ℕ)) ∧ (∀ i, c (x i) = col) ∧
      HasMonoMoreiraConfig c col k x := by
  have houter : ∀ t : ℕ,
      (∃ x : Fin n → ℕ+,
        Function.Injective x ∧ (∀ i, M < (x i : ℕ)) ∧ (∀ i, c (x i) = 1 - j) ∧
        HasMonoMoreiraConfig c (1 - j) k x) ∨
      (∃ (m : ℕ) (Aseq : ℕ → Set ℕ+) (y : ℕ → ℕ+) (idx : Fin (t + 1) → ℕ),
        StrictMono idx ∧
        idx ⟨t, Nat.lt_succ_self t⟩ = m ∧
        (∀ s < m, Aseq (s + 1) ⊆ (y s * ·) '' (Aseq s ∩
          ⋂ (f : ℕ+) (_ : (f : ℕ) ≤ k * ∏ r ∈ Finset.range s, (y r : ℕ) ^ 2),
            Set.leftAddPreimageSet (f * y s) (Aseq s))) ∧
        (∀ s < m, max M (∏ r ∈ Finset.range s, (y r : ℕ)) < (y s : ℕ)) ∧
        Set.IsAddSemigroupPiecewiseSyndetic (Aseq m) ∧
        (∀ r : Fin (t + 1), Aseq (idx r) ⊆ {z : ℕ+ | c z = j}) ∧
        (∀ r : Fin t, ∏ s ∈ Finset.Ico (idx r.castSucc) (idx r.succ), y s ∈
          {z : ℕ+ | c z = j})) := by
    intro t
    induction t with
    | zero =>
      right
      refine ⟨0, fun _ ↦ {z : ℕ+ | c z = j}, fun _ ↦ 1, fun _ ↦ 0,
        fun a b h ↦ absurd h (by omega), rfl, fun s hs ↦ absurd hs (Nat.not_lt_zero s),
        fun s hs ↦ absurd hs (Nat.not_lt_zero s), hA_aps, fun _ ↦ Subset.rfl,
        fun r ↦ Fin.elim0 r⟩
    | succ t ih =>
      rcases ih with hB_done | ⟨m, Aseq, y, idx, hidx, hidx_top, hstep, hy_gt, hAm_ps,
          hA_sub, hprod_A⟩
      · exact Or.inl hB_done
      · set Pm : ℕ := ∏ r ∈ Finset.range m, (y r : ℕ)
        obtain ⟨N₀, hN₀⟩ := thm_2_4_ip_vdw hAm_ps (k * Pm ^ 2)
        obtain ⟨S, hScard, hSgt, hSgrow, hdis, hdich⟩ :=
          thm_3_2_pos_plus_plus hL heL he hpL hAp hBe (fun r ↦ if r = 0 then N₀ else r)
            (max M Pm)
        have hS0_card : (S 0).card = N₀ := by simpa using hScard 0
        have hSr_card : ∀ r, 1 ≤ r → (S r).card = r := fun r hr ↦ by
          have hr0 : r ≠ 0 := Nat.ne_of_gt hr
          simpa [hr0] using hScard r
        rcases block_inner_induction c j k M hS0_card hSr_card hSgrow hdis hdich m Aseq y
            (hSgt 0) hN₀ hstep hy_gt (n - 1) with
          ⟨m', A', y', hmm', hA'eq, hy'eq, hstep', hy'gt, hAm'ps, hAm'sub, hprod_new⟩ |
          ⟨A', y', _, _, _, _, hstep', hy'gt, hB_top_ps, hB_sub, hyB, _, _, _, _⟩
        · right
          let idx' : Fin (t + 2) → ℕ := fun r ↦
            if h : r.1 < t + 1 then idx ⟨r.1, h⟩ else m'
          have hidx'_mono : StrictMono idx' := by
            intro a b hab
            by_cases hb : b.1 < t + 1
            · have ha : a.1 < t + 1 := lt_trans hab hb
              simp only [idx', ha, hb, ↓reduceDIte]
              exact hidx hab
            · have ha : a.1 < t + 1 := by omega
              simp only [idx', ha, hb, ↓reduceDIte]
              have hle : idx ⟨a.1, ha⟩ ≤ idx ⟨t, Nat.lt_succ_self t⟩ :=
                hidx.monotone (show (⟨a.1, ha⟩ : Fin (t + 1)) ≤ ⟨t, Nat.lt_succ_self t⟩ by
                  change a.1 ≤ t; omega)
              exact lt_of_le_of_lt (hidx_top ▸ hle) hmm'
          have hidx'_top : idx' ⟨t + 1, Nat.lt_succ_self (t + 1)⟩ = m' := by
            simp [idx']
          refine ⟨m', A', y', idx', hidx'_mono, hidx'_top, hstep', hy'gt, hAm'ps, ?_, ?_⟩
          · intro r
            by_cases hr : r.1 < t + 1
            · simp only [idx', hr, ↓reduceDIte]
              have hle : idx ⟨r.1, hr⟩ ≤ m := hidx_top ▸ hidx.monotone
                (show (⟨r.1, hr⟩ : Fin (t + 1)) ≤ ⟨t, Nat.lt_succ_self t⟩ by
                  change r.1 ≤ t; omega)
              rw [hA'eq _ hle]
              exact hA_sub ⟨r.1, hr⟩
            · simp only [idx', hr, ↓reduceDIte]
              exact hAm'sub
          · intro r
            by_cases hr : r.1 < t
            · have h1 : r.castSucc.1 < t + 1 := Nat.lt_succ_of_lt hr
              have h2 : r.succ.1 < t + 1 := Nat.succ_lt_succ hr
              simp only [idx', h1, h2, ↓reduceDIte]
              have hle : idx ⟨r.succ.1, h2⟩ ≤ m := hidx_top ▸ hidx.monotone
                (show (⟨r.succ.1, h2⟩ : Fin (t + 1)) ≤ ⟨t, Nat.lt_succ_self t⟩ by
                  change r.1 + 1 ≤ t; omega)
              have hcongr : ∏ s ∈ Finset.Ico (idx ⟨r.castSucc.1, h1⟩) (idx ⟨r.succ.1, h2⟩), y' s =
                  ∏ s ∈ Finset.Ico (idx ⟨r.castSucc.1, h1⟩) (idx ⟨r.succ.1, h2⟩), y s :=
                Finset.prod_congr rfl fun s hs ↦
                  hy'eq s (lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 hle)
              rw [hcongr]
              exact hprod_A ⟨r.1, hr⟩
            · have hreq : r.1 = t := by omega
              have h1 : r.castSucc.1 < t + 1 := by simp [hreq]
              have h2 : ¬ r.succ.1 < t + 1 := by simp [hreq]
              simp only [idx', h1, h2, ↓reduceDIte]
              have htop : idx ⟨r.castSucc.1, h1⟩ = m := by
                have : (⟨r.castSucc.1, h1⟩ : Fin (t + 1)) = ⟨t, Nat.lt_succ_self t⟩ :=
                  Fin.ext hreq
                rw [this, hidx_top]
              rw [htop]
              exact hprod_new
        · left
          let idxB : Fin n → ℕ := fun r ↦ m + 1 + r.1
          have htop_eq : idxB ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = m + 1 + (n - 1) := rfl
          refine extract_moreira_of_partial_chain c (1 - j) hn k M (m + 1 + (n - 1)) A' y' idxB
            (fun a b hab ↦ by change m + 1 + a.1 < m + 1 + b.1; exact Nat.add_lt_add_left hab _)
            le_rfl hstep' hy'gt hB_top_ps
            (fun r z hz ↦ hB_sub r.1 (by omega) hz) ?_
          intro r hr
          have hico : Finset.Ico (m + 1 + (r.1 - 1)) (m + 1 + r.1) = {m + 1 + (r.1 - 1)} := by
            have h1 : m + 1 + r.1 = (m + 1 + (r.1 - 1)) + 1 := by omega
            conv_lhs => rw [h1]
            exact Nat.Ico_succ_singleton (m + 1 + (r.1 - 1))
          change c (∏ s ∈ Finset.Ico (m + 1 + (r.1 - 1)) (m + 1 + r.1), y' s) = 1 - j
          rw [hico, Finset.prod_singleton]
          exact hyB (r.1 - 1) (by omega)
  rcases houter (n - 1) with hB_done | ⟨m, Aseq, y, idx, hidx, hidx_top, hstep, hy_gt, hAm_ps,
      hA_sub, hprod_A⟩
  · exact ⟨1 - j, hB_done⟩
  · have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    let eFin : Fin n ≃ Fin ((n - 1) + 1) := finCongr hn_eq.symm
    let idx' : Fin n → ℕ := fun r ↦ idx (eFin r)
    have hidx'_mono : StrictMono idx' := fun a b hab ↦ hidx hab
    have hidx'_top : idx' ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = m := hidx_top
    obtain ⟨x, hx_inj, hx_gt, hx_col, hmor⟩ :=
      extract_moreira_of_partial_chain c j hn k M m Aseq y idx' hidx'_mono hidx'_top.le hstep
        hy_gt (hidx'_top.symm ▸ hAm_ps) (fun r z hz ↦ hA_sub (eFin r) hz) (fun r hr ↦ by
          have hr' : r.1 - 1 < n - 1 := by omega
          let q : Fin (n - 1) := ⟨r.1 - 1, hr'⟩
          have hq1 : eFin ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) r.2⟩ = q.castSucc :=
            Fin.ext rfl
          have hq2 : eFin r = q.succ := Fin.ext (by change r.1 = (r.1 - 1) + 1; omega)
          change c (∏ s ∈ Finset.Ico (idx (eFin _)) (idx (eFin r)), y s) = j
          rw [hq1, hq2]
          exact hprod_A q)
    exact ⟨j, x, hx_inj, hx_gt, hx_col, hmor⟩

/-- Every locally balanced 2-coloring of `ℕ+` contains, for any length `n ≥ 1`, coefficient bound
`k`, and lower bound `M`, an injective tuple `x : Fin n → ℕ+` strictly above `M` all of whose
entries and Moreira linear-multiplicative combinations have the same color `col`. -/
theorem thm_1_6_local_repaired (c : ℕ+ → Fin 2) (hbal : IsLocallyBalancedColoring c) {n : ℕ}
    (hn : 1 ≤ n) (k M : ℕ) :
    ∃ (col : Fin 2) (x : Fin n → ℕ+),
      Function.Injective x ∧ (∀ i, M < (x i : ℕ)) ∧ (∀ i, c (x i) = col) ∧
      HasMonoMoreiraConfig c col k x := by
  by_cases h0 : Set.IsAddSemigroupPiecewiseSyndetic {z : ℕ+ | c z = 0}
  · by_cases h1 : Set.IsAddSemigroupPiecewiseSyndetic {z : ℕ+ | c z = 1}
    · obtain ⟨L, e, hL, heL, he, hcases⟩ :=
        (isLocallyBalancedColoring_iff.mp hbal).exists_isMinimalMulLeftIdeal_mem
      rcases hcases with ⟨hC₀e, p, hpL, hC₁p⟩ | ⟨hC₁e, p, hpL, hC₀p⟩
      · exact local_moreira_of_ideal c 1 hL heL he hpL hC₁p hC₀e h1 hn k M
      · exact local_moreira_of_ideal c 0 hL heL he hpL hC₀p hC₁e h0 hn k M
    · obtain ⟨x, hx⟩ := local_moreira_of_not_aps c 0 h1 hn k M
      exact ⟨0, x, hx⟩
  · obtain ⟨x, hx⟩ := local_moreira_of_not_aps c 1 h0 hn k M
    exact ⟨1, x, hx⟩

/-! ### 4. Non-Vacuity Witness: 2-Adic Valuation Parity -/

private lemma factorization_two_mul_two (n : ℕ+) :
    ((2 * n : ℕ+) : ℕ).factorization 2 = (n : ℕ).factorization 2 + 1 := by
  rw [PNat.mul_coe, PNat.val_ofNat,
    Nat.factorization_mul (by norm_num) (Nat.ne_of_gt n.pos),
    Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two, add_comm]

/-- The 2-adic valuation parity 2-coloring of `ℕ+` is locally balanced (witnessed by `T = Set.univ`
and multiplicative syndeticity with `F = {1, 2}`). -/
theorem isLocallyBalancedColoring_twoAdicParity :
    IsLocallyBalancedColoring
      (fun n : ℕ+ ↦ ⟨(n : ℕ).factorization 2 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) := by
  let c : ℕ+ → Fin 2 := fun n ↦ ⟨(n : ℕ).factorization 2 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩
  have hcov : {n : ℕ+ | c n = 0} ∪ {n : ℕ+ | c n = 1} = Set.univ := color_class_compl c 0
  have hsyn : ∀ col : Fin 2, Set.IsSyndeticSet {n : ℕ+ | c n = col} := by
    intro col
    rw [Set.isSyndeticSet_iff]
    refine ⟨{(1 : ℕ+), (2 : ℕ+)}, fun s ↦ ?_⟩
    by_cases hs : c s = col
    · exact ⟨1, by simp, by simpa using hs⟩
    · refine ⟨2, by simp, ?_⟩
      change c (2 * s) = col
      have hfac := factorization_two_mul_two s
      have hlt : (s : ℕ).factorization 2 % 2 < 2 := Nat.mod_lt _ Nat.zero_lt_two
      apply Fin.ext
      change ((2 * s : ℕ+) : ℕ).factorization 2 % 2 = col.1
      rw [hfac]
      have hne : (s : ℕ).factorization 2 % 2 ≠ col.1 := fun heq ↦ hs (Fin.ext heq)
      have hcol : col.1 < 2 := col.isLt
      omega
  exact isLocallyBalancedColoring_iff.mpr
    (isLocallyBalanced_iff.mpr ⟨hcov, Set.univ, {n | c n = 0}, {n | c n = 1},
      Set.isThickSet_univ, hsyn 0, hsyn 1, Set.inter_subset_left, Set.inter_subset_left⟩)

/-- Instantiation of `thm_3_4_balanced_quad_coloring` on the locally balanced 2-adic valuation
parity coloring of `ℕ+`. -/
theorem exists_monoQuad_twoAdicParity :
    ∃ (col : Fin 2) (x y : ℕ+),
      HasMonoQuad (fun n : ℕ+ ↦ ⟨(n : ℕ).factorization 2 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩)
        col x y :=
  thm_3_4_balanced_quad_coloring isLocallyBalancedColoring_twoAdicParity

end Papers.arxiv_2205_12921
