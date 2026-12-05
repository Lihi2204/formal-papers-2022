module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Michael Zheng, "Interval
   colorings of graphs—Coordinated and unstable no‐wait schedules", arXiv:2205.05947,
   https://arxiv.org/abs/2205.05947v1, DOI: https://doi.org/10.1002/jgt.23003. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05947.BoldFConstruction
public import Papers.arxiv_2205_05947.SevastianovRigidity

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases

/-!
# Exact Interval Spectrum, Gap Characterization, and Spectral-Gaps Theorem

Formalizes Section 3.2 (Lemma `\label{F}` and the `(k, d) = (1, 25)` odd-`d` erratum
counterexample) and Section 4 (Theorem `\label{spectral-gaps}`) of `arXiv:2205.05947v1`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_05947.boldFExpectedSpectrum`, `boldFExpectedSpectrum_def`: expected
  interval spectrum `{T_0 + 1} ∪ ⋃ j, [T_0 + T_j - 22 - k, T_0 + T_j - 23]` of `boldF k d`.
- `Papers.arxiv_2205_05947.boldF_isIntervalColorable`, `intervalColorableSet_boldF_subset`,
  `subset_intervalColorableSet_boldF`, `intervalColorableSet_boldF_eq`: exact determination of
  `(boldF k d).intervalColorableSet` for `1 ≤ k`, `24 ≤ d`, and `Even d`.
- `Papers.arxiv_2205_05947.gapsOfSizeAtLeast_boldF_eq_of_le`, `gapsOfSizeAtLeast_boldF_eq`,
  `setOf_isSpectrumGap_boldF_eq`, `boldF_lemma_F`: exact spectrum-gap characterization and Lemma
  `\label{F}` showing `boldF k d` has `k` gaps in total, each of size at least `d`.
- `Papers.arxiv_2205_05947.not_isIntervalColorable_boldF_of_odd`,
  `erratum_boldF_one_twentyFive_not_isIntervalColorable`: non-interval-colorability when `k` and
  `d` are odd (`d ≥ 24`), including `(k, d) = (1, 25)`.
- `Papers.arxiv_2205_05947.exists_boldF_spectral_gaps`, `exists_graph_spectral_gaps`:
  Theorem `\label{spectral-gaps}` for all `k, d : ℕ` (including `k = 0` via `K₂` and arbitrary
  `d : ℕ` via `boldF k (max 24 (2 * d))`).

## Source correspondence

Formalizes Section 3.2 (`Lemma \label{F}`, lines 349–393) and Section 4 (`Theorem
\label{spectral-gaps}`, lines 121–123 and 419–421) of `arXiv:2205.05947v1`
(`Interval-thickness-2022-5-12.tex`).

## Formalization Notes

Lemma `\label{F}` in `arXiv:2205.05947v1` (lines 364–366) omits the `Even d` hypothesis assumed in
the preceding construction paragraph (line 352); `(k, d) = (1, 25)` is a concrete counterexample
(`erratum_boldF_one_twentyFive_not_isIntervalColorable`).
-/

public section

namespace Papers.arxiv_2205_05947

open SimpleGraph

/-! ### 1. Expected Spectrum and Normalization Helpers -/

section Helpers

/-- Expected interval coloring spectrum of `boldF k d` for `1 ≤ k`, `24 ≤ d`, and `Even d`:
`{T_0 + 1} ∪ ⋃ j : Fin k, [T_0 + T_j - 22 - k, T_0 + T_j - 23]`. -/
@[expose] def boldFExpectedSpectrum (k d : ℕ) : Set ℕ :=
  {boldFT0 k d + 1} ∪ ⋃ j : Fin k,
    Set.Icc (boldFT0 k d + boldFTj k d j - 22 - k) (boldFT0 k d + boldFTj k d j - 23)

/-- Definitional expansion of `boldFExpectedSpectrum`. -/
theorem boldFExpectedSpectrum_def (k d : ℕ) :
    boldFExpectedSpectrum k d =
      {boldFT0 k d + 1} ∪ ⋃ j : Fin k,
        Set.Icc (boldFT0 k d + boldFTj k d j - 22 - k) (boldFT0 k d + boldFTj k d j - 23) :=
  rfl

private lemma pullback_compRight {V V' α β : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (C : G.EdgeLabeling α) (h : G' →g G) (f : α → β) :
    (C.compRight f).pullback h = (C.pullback h).compRight f := by
  funext e
  rw [EdgeLabeling.pullback_apply, EdgeLabeling.compRight_apply, EdgeLabeling.compRight_apply,
    EdgeLabeling.pullback_apply]

private lemma range_compRight {V α β : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling α)
    (f : α → β) : Set.range (C.compRight f) = f '' Set.range C := by
  ext y; constructor
  · rintro ⟨e, rfl⟩; exact ⟨C e, ⟨e, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨e, rfl⟩, rfl⟩; exact ⟨e, by simp⟩

private lemma pendantColorSet_compRight {α β : Type*} {b D : ℕ}
    (C : (sevastianovF b D).EdgeLabeling α) (f : α → β) :
    pendantColorSet (C.compRight f) = f '' pendantColorSet C := by
  ext y; simp only [mem_pendantColorSet_iff, Set.mem_image]; constructor
  · rintro ⟨j, rfl⟩; exact ⟨C (pendantEdge b D j), ⟨j, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, by simp⟩

private lemma image_add_Icc (a c p : ℤ) :
    (· + p) '' Set.Icc a c = Set.Icc (a + p) (c + p) := by
  ext z; simp only [Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨_, _⟩ ↦ ⟨z - p, ⟨by omega, by omega⟩, by omega⟩⟩

private lemma image_sub_left_Icc (a c m : ℤ) :
    (fun z ↦ m - z) '' Set.Icc a c = Set.Icc (m - c) (m - a) := by
  ext z; simp only [Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨_, _⟩ ↦ ⟨m - z, ⟨by omega, by omega⟩, by omega⟩⟩

private lemma two_mul_d_mul_k_ge {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) :
    d + k + 23 ≤ 2 * d * k := by
  have hk1 : 1 ≤ 2 * k - 1 := by omega
  have hdk : 24 * (2 * k - 1) ≤ d * (2 * k - 1) := Nat.mul_le_mul_right (2 * k - 1) hd
  have hmul : 2 * d * k = d + d * (2 * k - 1) := by
    calc 2 * d * k = d * (2 * k) := by ring
      _ = d * (1 + (2 * k - 1)) := by congr 1; omega
      _ = d + d * (2 * k - 1) := by ring
  omega

private lemma boldFT0_ge {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) :
    72 * k + 1 ≤ boldFT0 k d := by
  have hk2 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right k hk
  have hprod : 72 * k ≤ 3 * k ^ 2 * d :=
    calc 72 * k = 3 * k * 24 := by ring
      _ ≤ 3 * k ^ 2 * d := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hk2) hd
  rw [boldFT0_def]; omega

private lemma boldFTj_add_le_boldFT0 {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) (j : Fin k) :
    boldFTj k d j + k ≤ boldFT0 k d := by
  have hj : j.val + 1 ≤ k := j.isLt
  have h2 : 2 * (j.val + 1) * d * k ≤ 2 * k ^ 2 * d :=
    calc 2 * (j.val + 1) * d * k ≤ 2 * k * d * k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hj))
      _ = 2 * k ^ 2 * d := by ring
  have hk2 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right k hk
  have h1 : k ≤ k ^ 2 * d :=
    calc k = k * 1 := by ring
      _ ≤ k ^ 2 * d := Nat.mul_le_mul hk2 (by omega)
  rw [boldFTj_def, boldFT0_def]
  calc 2 * (j.val + 1) * d * k + 1 + k ≤ 2 * k ^ 2 * d + 1 + k ^ 2 * d := by omega
    _ = 3 * k ^ 2 * d + 1 := by ring

private lemma boldFTj_ge {k d : ℕ} (hd : 24 ≤ d) (j : Fin k) :
    48 * k + 1 ≤ boldFTj k d j := by
  have h1 : 48 * k ≤ 2 * (j.val + 1) * d * k :=
    calc 48 * k = 2 * 1 * 24 * k := by ring
      _ ≤ 2 * (j.val + 1) * d * k :=
        Nat.mul_le_mul_right k (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.succ_pos _)) hd)
  rw [boldFTj_def]; omega

private lemma boldFTj_mono {k d : ℕ} {i j : Fin k} (hij : i.val ≤ j.val) :
    boldFTj k d i ≤ boldFTj k d j := by
  rw [boldFTj_def, boldFTj_def]
  have h := Nat.mul_le_mul_right k (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 (by omega :
    i.val + 1 ≤ j.val + 1)))
  omega

private lemma boldFTj_sub_ge_of_lt {k d : ℕ} (hd : 24 ≤ d) {i j : Fin k} (hij : i.val < j.val) :
    48 * k ≤ boldFTj k d j - boldFTj k d i := by
  have hmul : 2 * d * k ≤ boldFTj k d j - boldFTj k d i := by
    rw [boldFTj_def, boldFTj_def]
    have hstep : 2 * (i.val + 1) * d * k + 2 * d * k ≤ 2 * (j.val + 1) * d * k := by
      have h1 : i.val + 2 ≤ j.val + 1 := by omega
      calc 2 * (i.val + 1) * d * k + 2 * d * k = 2 * (i.val + 2) * d * k := by ring
        _ ≤ 2 * (j.val + 1) * d * k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 h1))
    omega
  have h48 : 48 * k ≤ 2 * d * k :=
    calc 48 * k = 2 * 24 * k := by ring
      _ ≤ 2 * d * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hd)
  omega

private lemma normalize_boldF_coloring {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) (hEven : Even d)
    {C : (boldF k d).EdgeLabeling ℤ} (hC : IsIntIntervalEdgeColoring (boldF k d) C) :
    ∃ C' : (boldF k d).EdgeLabeling ℤ,
      IsIntIntervalEdgeColoring (boldF k d) C' ∧
      (Set.range C').ncard = (Set.range C).ncard ∧
      Set.range (C'.pullback (boldFGraphEmb0 k d).toHom) =
        Set.Icc 1 ((boldFT0 k d : ℤ) + 1) ∧
      pendantColorSet (C'.pullback (boldFGraphEmb0 k d).toHom) =
        Set.Icc 13 (12 + (k : ℤ)) := by
  let C0 := C.pullback (boldFGraphEmb0 k d).toHom
  have hC0 : IsIntIntervalEdgeColoring (sevastianovF k (boldFD0 k d)) C0 :=
    isIntIntervalEdgeColoring_pullback_boldF0 hC
  obtain ⟨c₁, hrg, hor, hpend1, hpend2⟩ :=
    (sevastianov_lemma_s hk (le_boldFD0 hd) (even_boldFD0_of_even hEven)).2.2.2 C0 hC0
  have hT0 : (boldFD0 k d : ℤ) + 25 = (boldFT0 k d : ℤ) := by
    exact_mod_cast boldFD0_add_twentyFive hk hd
  rcases hor with hwl1 | hwl2
  · let f : ℤ → ℤ := (· + (1 - c₁))
    refine ⟨C.compRight f, hC.compRight_add (1 - c₁), ?_, ?_, ?_⟩
    · rw [range_compRight, Set.ncard_image_of_injective _ (add_left_injective (1 - c₁))]
    · rw [pullback_compRight, range_compRight, hrg, image_add_Icc, hT0]
      congr 1 <;> omega
    · rw [pullback_compRight, pendantColorSet_compRight, hpend1 hwl1, image_add_Icc]
      congr 1 <;> omega
  · let m : ℤ := c₁ + (boldFT0 k d : ℤ) + 1
    let f : ℤ → ℤ := fun z ↦ m - z
    refine ⟨C.compRight f, hC.compRight_sub_left m, ?_, ?_, ?_⟩
    · rw [range_compRight, Set.ncard_image_of_injective _ sub_right_injective]
    · rw [pullback_compRight, range_compRight, hrg, image_sub_left_Icc, hT0]
      dsimp only [m]; congr 1 <;> omega
    · rw [pullback_compRight, pendantColorSet_compRight, hpend2 hwl2, image_sub_left_Icc, hT0]
      dsimp only [m]; congr 1 <;> omega

end Helpers

/-! ### 2. Exact Interval Spectrum of `boldF k d` -/

section ExactSpectrum

/-- Upper inclusion `S(boldF k d) ⊆ boldFExpectedSpectrum k d` for `1 ≤ k`, `24 ≤ d`, and
`Even d`. -/
theorem intervalColorableSet_boldF_subset {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d)
    (hEven : Even d) :
    (boldF k d).intervalColorableSet ⊆ boldFExpectedSpectrum k d := by
  classical
  intro t ht
  rw [mem_intervalColorableSet_iff_exists_int (connected_boldF k d)] at ht
  obtain ⟨_, Craw, hCraw, hcard_raw⟩ := ht
  obtain ⟨C, hC, hcard_eq, hrg0, hpend0⟩ := normalize_boldF_coloring hk hd hEven hCraw
  have hcard : (Set.range C).ncard = t := hcard_eq.trans hcard_raw
  let C0 := C.pullback (boldFGraphEmb0 k d).toHom
  let Cj : ∀ j : Fin k, (sevastianovF 1 (boldFDj k d j)).EdgeLabeling ℤ :=
    fun j ↦ C.pullback (boldFGraphEmbJ k d j).toHom
  let q : Fin k → ℤ := fun j ↦ C0 (pendantEdge k (boldFD0 k d) j)
  have hq_bounds : ∀ j : Fin k, 13 ≤ q j ∧ q j ≤ 12 + (k : ℤ) := fun j ↦ by
    have hmem : q j ∈ Set.Icc 13 (12 + (k : ℤ)) :=
      hpend0 ▸ mem_pendantColorSet_iff.mpr ⟨j, rfl⟩
    exact Set.mem_Icc.mp hmem
  have hTj : ∀ j : Fin k, (boldFDj k d j : ℤ) + 25 = (boldFTj k d j : ℤ) := fun j ↦ by
    exact_mod_cast boldFDj_add_twentyFive hd j
  have hdich : ∀ j : Fin k,
      Set.range (Cj j) = Set.Icc (q j - 12) (q j + (boldFDj k d j : ℤ) + 13) ∨
      Set.range (Cj j) = Set.Icc (q j - (boldFDj k d j : ℤ) - 13) (q j + 12) := fun j ↦ by
    have hCj := isIntIntervalEdgeColoring_pullback_boldFJ j hC
    have hd_j := sevastianovF_single_pendant_range_dichotomy (one_le_boldFDj hd j) hCj
    rwa [pullback_boldFJ_pendant_eq j C] at hd_j
  have htype1_sub : ∀ j : Fin k,
      Set.range (Cj j) = Set.Icc (q j - 12) (q j + (boldFDj k d j : ℤ) + 13) →
      Set.range (Cj j) ⊆ Set.Icc 1 ((boldFT0 k d : ℤ) + 1) := by
    intro j hrgj x hx
    rw [hrgj, Set.mem_Icc] at hx
    have hq := hq_bounds j
    have hT := hTj j
    have hle : boldFTj k d j + k ≤ boldFT0 k d := boldFTj_add_le_boldFT0 hk hd j
    rw [Set.mem_Icc]; omega
  let S₂ : Finset (Fin k) := Finset.univ.filter fun j ↦
    Set.range (Cj j) = Set.Icc (q j - (boldFDj k d j : ℤ) - 13) (q j + 12)
  by_cases hS₂ : S₂.Nonempty
  · let jstar : Fin k := S₂.max' hS₂
    have hjstar_mem : jstar ∈ S₂ := S₂.max'_mem hS₂
    have hjstar_rg :
        Set.range (Cj jstar) =
          Set.Icc (q jstar - (boldFDj k d jstar : ℤ) - 13) (q jstar + 12) :=
      (Finset.mem_filter.mp hjstar_mem).2
    let L : ℤ := q jstar - (boldFDj k d jstar : ℤ) - 13
    let U : ℤ := (boldFT0 k d : ℤ) + 1
    have hT0_ge := boldFT0_ge hk hd
    have hTj_ge := boldFTj_ge hd jstar
    have hq_star := hq_bounds jstar
    have hT_star := hTj jstar
    have hL_le_one : L ≤ 1 := by dsimp [L]; omega
    have hL_le_q : L ≤ q jstar + 12 := by dsimp [L]; omega
    have hU_ge_one : 1 ≤ U := by dsimp [U]; omega
    have hrange_eq : Set.range C = Set.Icc L U := by
      refine Set.Subset.antisymm ?_ ?_
      · rw [range_boldF_eq_union C]
        refine Set.union_subset ?_ (Set.iUnion_subset fun j x hx ↦ ?_)
        · rw [hrg0]; intro x hx; rw [Set.mem_Icc] at hx ⊢; omega
        · by_cases hj : j ∈ S₂
          · have hrgj := (Finset.mem_filter.mp hj).2
            rw [hrgj, Set.mem_Icc] at hx
            have hle_star : j ≤ jstar := S₂.le_max' j hj
            have hqj := hq_bounds j
            have hT_j := hTj j
            have hdiff_L : L ≤ q j - (boldFDj k d j : ℤ) - 13 := by
              rcases eq_or_lt_of_le (Fin.le_def.mp hle_star) with heq | hlt
              · obtain rfl : j = jstar := Fin.ext heq; exact le_rfl
              · have hsub := boldFTj_sub_ge_of_lt hd hlt
                dsimp [L]; omega
            rw [Set.mem_Icc]; dsimp [U]; omega
          · have hrgj := (hdich j).resolve_right (fun h ↦ hj (Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, h⟩))
            have hsub := htype1_sub j hrgj hx
            rw [Set.mem_Icc] at hsub ⊢; omega
      · have hL_mem : L ∈ Set.range C := by
          rw [range_boldF_eq_union C]
          refine .inr (Set.mem_iUnion.mpr ⟨jstar, ?_⟩)
          rw [hjstar_rg, Set.mem_Icc]; exact ⟨le_rfl, hL_le_q⟩
        have hU_mem : U ∈ Set.range C := by
          rw [range_boldF_eq_union C]
          refine .inl ?_
          rw [hrg0, Set.mem_Icc]; exact ⟨hU_ge_one, le_rfl⟩
        exact (hC.ordConnected_range_of_connected (connected_boldF k d)).out hL_mem hU_mem
    have ht_eq : (t : ℤ) = (boldFT0 k d : ℤ) + (boldFTj k d jstar : ℤ) - 10 - q jstar := by
      rw [← hcard, hrange_eq, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
      dsimp [L, U]
      have hpos : 0 ≤ (boldFT0 k d : ℤ) + 1 + 1 - (q jstar - (boldFDj k d jstar : ℤ) - 13) := by
        omega
      rw [Int.toNat_of_nonneg hpos]
      omega
    have hsum_ge : 22 + k ≤ boldFT0 k d + boldFTj k d jstar := by omega
    refine .inr (Set.mem_iUnion.mpr ⟨jstar, ?_⟩)
    rw [Set.mem_Icc]
    omega
  · have hrange_eq : Set.range C = Set.Icc 1 ((boldFT0 k d : ℤ) + 1) := by
      rw [range_boldF_eq_union C]
      refine Set.Subset.antisymm (Set.union_subset (hrg0 ▸ Set.Subset.rfl)
        (Set.iUnion_subset fun j ↦ ?_)) (hrg0 ▸ Set.subset_union_left)
      have hj_not : j ∉ S₂ := fun hj ↦ hS₂ ⟨j, hj⟩
      have hrgj := (hdich j).resolve_right (fun h ↦ hj_not (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, h⟩))
      exact htype1_sub j hrgj
    have ht_eq : t = boldFT0 k d + 1 := by
      rw [← hcard, hrange_eq, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
      omega
    exact .inl (Set.mem_singleton_iff.mpr ht_eq)

/-- Lower inclusion `boldFExpectedSpectrum k d ⊆ S(boldF k d)` for `1 ≤ k`, `24 ≤ d`, and
`Even d`. -/
theorem subset_intervalColorableSet_boldF {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) (hEven : Even d) :
    boldFExpectedSpectrum k d ⊆ (boldF k d).intervalColorableSet := by
  intro t ht
  have hD0_le : k ≤ boldFD0 k d := le_boldFD0 hd
  have hD0_even : Even (boldFD0 k d) := even_boldFD0_of_even hEven
  have hT0_26 : (boldFD0 k d : ℤ) + 26 = (boldFT0 k d : ℤ) + 1 := by
    have hT0 := boldFD0_add_twentyFive hk hd
    omega
  have hTj : ∀ j : Fin k, (boldFDj k d j : ℤ) + 25 = (boldFTj k d j : ℤ) := fun j ↦ by
    exact_mod_cast boldFDj_add_twentyFive hd j
  have hT0_ge := boldFT0_ge hk hd
  rw [mem_intervalColorableSet_iff_exists_int (connected_boldF k d)]
  rcases ht with ht0 | htj
  · obtain rfl : t = boldFT0 k d + 1 := Set.mem_singleton_iff.mp ht0
    let C0 := sevastianovStdColoring hk hD0_le hD0_even
    have hC0 := isIntIntervalEdgeColoring_sevastianovStdColoring hk hD0_le hD0_even
    have hrg0 := range_sevastianovStdColoring hk hD0_le hD0_even
    have hbranch : ∀ j : Fin k,
        ∃ Cj : (sevastianovF 1 (boldFDj k d j)).EdgeLabeling ℤ,
          IsIntIntervalEdgeColoring (sevastianovF 1 (boldFDj k d j)) Cj ∧
          Set.range Cj = Set.Icc (1 + (j.val : ℤ))
            (13 + (j.val : ℤ) + (boldFDj k d j : ℤ) + 13) ∧
          Cj (pendantEdge 1 (boldFDj k d j) ⟨0, Nat.one_pos⟩) =
            C0 (pendantEdge k (boldFD0 k d) j) := by
      intro j
      obtain ⟨Cj, hCj, hrgj, hpj⟩ := exists_single_pendant_type1_coloring (one_le_boldFDj hd j)
        (even_boldFDj j) (13 + (j.val : ℤ))
      refine ⟨Cj, hCj, ?_, ?_⟩
      · rw [hrgj]; congr 1; omega
      · exact hpj.trans (pendant_apply_sevastianovStdColoring hk hD0_le hD0_even j).symm
    choose Cj hCj hrgj hcompat using hbranch
    obtain ⟨C, hC, hrange⟩ := exists_glued_boldF_coloring C0 Cj hC0 hCj hcompat
    have hrange_eq : Set.range C = Set.Icc 1 ((boldFT0 k d : ℤ) + 1) := by
      rw [hrange]
      refine Set.Subset.antisymm (Set.union_subset ?_ (Set.iUnion_subset fun j x hx ↦ ?_)) ?_
      · rw [hrg0, hT0_26]
      · rw [hrgj j, Set.mem_Icc] at hx
        have hj : j.val + 1 ≤ k := j.isLt
        have hle := boldFTj_add_le_boldFT0 hk hd j
        have hTj_j := hTj j
        rw [Set.mem_Icc]; omega
      · intro x hx
        refine .inl ?_
        rw [hrg0, hT0_26]; rw [Set.mem_Icc] at hx ⊢; omega
    refine ⟨by omega, C, hC, ?_⟩
    rw [hrange_eq, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  · obtain ⟨j, hj_mem⟩ := Set.mem_iUnion.mp htj
    rw [Set.mem_Icc] at hj_mem
    have hTj_ge := boldFTj_ge hd j
    have hsum_ge : 22 + k ≤ boldFT0 k d + boldFTj k d j := by omega
    let r : ℕ := boldFT0 k d + boldFTj k d j - 23 - t
    have hr_lt : r < k := by dsimp [r]; omega
    let σ : Equiv.Perm (Fin k) := Equiv.swap j ⟨r, hr_lt⟩
    obtain ⟨C0, hC0, hrg0, hC0_pend⟩ :=
      exists_type1_coloring_sevastianovF hk hD0_le hD0_even σ
    have hbranch : ∀ i : Fin k,
        ∃ Ci : (sevastianovF 1 (boldFDj k d i)).EdgeLabeling ℤ,
          IsIntIntervalEdgeColoring (sevastianovF 1 (boldFDj k d i)) Ci ∧
          Ci (pendantEdge 1 (boldFDj k d i) ⟨0, Nat.one_pos⟩) =
            C0 (pendantEdge k (boldFD0 k d) i) ∧
          (i = j → Set.range Ci =
            Set.Icc ((r : ℤ) - (boldFDj k d j : ℤ)) (25 + (r : ℤ))) ∧
          (i ≠ j → Set.range Ci =
            Set.Icc (1 + ((σ i).val : ℤ))
              (13 + ((σ i).val : ℤ) + (boldFDj k d i : ℤ) + 13)) := by
      intro i
      by_cases hij : i = j
      · subst hij
        obtain ⟨Ci, hCi, hrgi, hpi⟩ := exists_single_pendant_type2_coloring (one_le_boldFDj hd i)
          (even_boldFDj i) (13 + (r : ℤ))
        have hσi : (σ i).val = r := by dsimp [σ]; rw [Equiv.swap_apply_left]
        refine ⟨Ci, hCi, ?_, fun _ ↦ ?_, fun h ↦ absurd rfl h⟩
        · rw [hpi, hC0_pend i, hσi]
        · rw [hrgi]; congr 1 <;> omega
      · obtain ⟨Ci, hCi, hrgi, hpi⟩ := exists_single_pendant_type1_coloring (one_le_boldFDj hd i)
          (even_boldFDj i) (13 + ((σ i).val : ℤ))
        refine ⟨Ci, hCi, hpi.trans (hC0_pend i).symm, fun h ↦ absurd h hij, fun _ ↦ ?_⟩
        rw [hrgi]; congr 1; omega
    choose Cj hCj hcompat hrg_eq hrg_ne using hbranch
    obtain ⟨C, hC, hrange⟩ := exists_glued_boldF_coloring C0 Cj hC0 hCj hcompat
    let L : ℤ := (r : ℤ) - (boldFDj k d j : ℤ)
    let U : ℤ := (boldFT0 k d : ℤ) + 1
    have hTj_star := hTj j
    have hL_le_one : L ≤ 1 := by dsimp [L]; omega
    have hL_le_hi : L ≤ 25 + (r : ℤ) := by dsimp [L]; omega
    have hU_ge_one : 1 ≤ U := by dsimp [U]; omega
    have hrange_eq : Set.range C = Set.Icc L U := by
      refine Set.Subset.antisymm ?_ ?_
      · rw [hrange]
        refine Set.union_subset ?_ (Set.iUnion_subset fun i x hx ↦ ?_)
        · intro x hx; rw [hrg0, hT0_26] at hx; rw [Set.mem_Icc] at hx ⊢; dsimp [U]; omega
        · by_cases hij : i = j
          · rw [hrg_eq i hij, Set.mem_Icc] at hx
            rw [Set.mem_Icc]; dsimp [L, U]; omega
          · rw [hrg_ne i hij, Set.mem_Icc] at hx
            have hi_lt : (σ i).val + 1 ≤ k := (σ i).isLt
            have hle := boldFTj_add_le_boldFT0 hk hd i
            have hTi := hTj i
            rw [Set.mem_Icc]; dsimp [U]; omega
      · have hL_mem : L ∈ Set.range C := by
          rw [hrange]
          refine .inr (Set.mem_iUnion.mpr ⟨j, ?_⟩)
          rw [hrg_eq j rfl, Set.mem_Icc]; exact ⟨le_rfl, hL_le_hi⟩
        have hU_mem : U ∈ Set.range C := by
          rw [hrange]
          refine .inl ?_
          rw [hrg0, hT0_26, Set.mem_Icc]; exact ⟨hU_ge_one, le_rfl⟩
        exact (hC.ordConnected_range_of_connected (connected_boldF k d)).out hL_mem hU_mem
    refine ⟨by omega, C, hC, ?_⟩
    rw [hrange_eq, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    dsimp [L, U, r]
    omega

/-- For `1 ≤ k`, `24 ≤ d`, and `Even d`, `boldF k d` is interval colorable. -/
theorem boldF_isIntervalColorable {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) (hEven : Even d) :
    (boldF k d).IsIntervalColorable :=
  isIntervalColorable_iff_nonempty_intervalColorableSet.mpr
    ⟨boldFT0 k d + 1, subset_intervalColorableSet_boldF hk hd hEven (.inl rfl)⟩

/-- For `1 ≤ k`, `24 ≤ d`, and `Even d`, the interval spectrum of `boldF k d` equals
`boldFExpectedSpectrum k d`. -/
theorem intervalColorableSet_boldF_eq {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) (hEven : Even d) :
    (boldF k d).intervalColorableSet = boldFExpectedSpectrum k d :=
  Set.Subset.antisymm (intervalColorableSet_boldF_subset hk hd hEven)
    (subset_intervalColorableSet_boldF hk hd hEven)

end ExactSpectrum

/-! ### 3. Spectrum Gap Characterization and Lemma `\label{F}` -/

section LemmaF

private def boldFGapLeft (k d : ℕ) (j : Fin k) : ℕ :=
  if j.val = 0 then boldFT0 k d + 1 else boldFT0 k d + 2 * j.val * d * k - 22

private def boldFGapRight (k d : ℕ) (j : Fin k) : ℕ :=
  boldFT0 k d + boldFTj k d j - 22 - k

private lemma boldFGapLeft_eq_of_pos {k d : ℕ} (hd : 24 ≤ d) {j : Fin k} (hj : 0 < j.val) :
    boldFGapLeft k d j = boldFT0 k d + boldFTj k d ⟨j.val - 1, by omega⟩ - 23 := by
  have hj0 : j.val ≠ 0 := by omega
  have h1 : 48 ≤ 2 * j.val * d * k :=
    calc 48 = 2 * 1 * 24 * 1 := by norm_num
      _ ≤ 2 * j.val * d * k :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hj) hd) (Nat.one_le_of_lt j.isLt)
  have h2 : 2 * ((j.val - 1) + 1) * d * k = 2 * j.val * d * k := by
    congr 2; congr 1; omega
  rw [boldFGapLeft, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), boldFTj_def, h2]
  omega

private lemma boldFGapLeft_mem_expected {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) (j : Fin k) :
    boldFGapLeft k d j ∈ boldFExpectedSpectrum k d := by
  by_cases hj : j.val = 0
  · refine .inl ?_
    rw [Set.mem_singleton_iff, boldFGapLeft, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj
    rw [boldFGapLeft_eq_of_pos hd hpos]
    refine .inr (Set.mem_iUnion.mpr ⟨(⟨j.val - 1, by omega⟩ : Fin k), ?_⟩)
    have hTj_ge := boldFTj_ge hd (⟨j.val - 1, by omega⟩ : Fin k)
    have hT0_ge := boldFT0_ge hk hd
    rw [Set.mem_Icc]
    exact ⟨by omega, le_rfl⟩

private lemma boldFGapRight_mem_expected {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) (j : Fin k) :
    boldFGapRight k d j ∈ boldFExpectedSpectrum k d := by
  refine .inr (Set.mem_iUnion.mpr ⟨j, ?_⟩)
  have hTj_ge := boldFTj_ge hd j
  have hT0_ge := boldFT0_ge hk hd
  rw [boldFGapRight, Set.mem_Icc]
  exact ⟨le_rfl, by omega⟩

private lemma boldFGap_size_ge {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) (j : Fin k) :
    boldFGapLeft k d j + d + 1 ≤ boldFGapRight k d j := by
  have hmul := two_mul_d_mul_k_ge hk hd
  have hT0_ge := boldFT0_ge hk hd
  have hTj_ge := boldFTj_ge hd j
  by_cases hj : j.val = 0
  · rw [boldFGapLeft, ite_eq_left_iff.mpr (fun h ↦ absurd hj h), boldFGapRight, boldFTj_def, hj]
    have h2 : 2 * (0 + 1) * d * k = 2 * d * k := by ring
    omega
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero hj
    rw [boldFGapLeft, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), boldFGapRight, boldFTj_def]
    have hstep : 2 * (j.val + 1) * d * k = 2 * j.val * d * k + 2 * d * k := by ring
    omega

private lemma boldFGap_disjoint_expected {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) (j : Fin k) :
    Disjoint (Set.Ioo (boldFGapLeft k d j) (boldFGapRight k d j))
      (boldFExpectedSpectrum k d) := by
  rw [Set.disjoint_left]
  intro x hx hxS
  rw [Set.mem_Ioo] at hx
  have hT0_ge := boldFT0_ge hk hd
  rcases hxS with hx0 | hxi
  · have hx_eq : x = boldFT0 k d + 1 := Set.mem_singleton_iff.mp hx0
    have ha0_le : boldFT0 k d + 1 ≤ boldFGapLeft k d j := by
      by_cases hj : j.val = 0
      · rw [boldFGapLeft, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      · rw [boldFGapLeft, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
        have hpos : 1 ≤ j.val := Nat.pos_of_ne_zero hj
        have h48 : 48 ≤ 2 * j.val * d * k :=
          calc 48 = 2 * 1 * 24 * 1 := by norm_num
            _ ≤ 2 * j.val * d * k :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpos) hd)
                (Nat.one_le_of_lt j.isLt)
        omega
    omega
  · obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.mp hxi
    rw [Set.mem_Icc] at hi_mem
    rcases lt_or_ge i.val j.val with hij | hji
    · have hj_pos : 0 < j.val := by omega
      have hbi_le : boldFT0 k d + boldFTj k d i - 23 ≤ boldFGapLeft k d j := by
        rw [boldFGapLeft, ite_eq_right_iff.mpr (fun h ↦ by omega), boldFTj_def]
        have hstep : 2 * (i.val + 1) * d * k ≤ 2 * j.val * d * k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hij))
        omega
      omega
    · have hle : boldFGapRight k d j ≤ boldFT0 k d + boldFTj k d i - 22 - k := by
        rw [boldFGapRight]
        have := boldFTj_mono (k := k) (d := d) hji
        omega
      omega

private lemma expected_min_le {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) {y : ℕ}
    (hy : y ∈ boldFExpectedSpectrum k d) : boldFT0 k d + 1 ≤ y := by
  rcases hy with rfl | hyi
  · exact le_rfl
  · obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.mp hyi
    have hTi_ge := boldFTj_ge hd i
    rw [Set.mem_Icc] at hi_mem
    omega

private lemma eq_boldFGap_of_isSpectrumGap {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) {X : Set ℕ}
    (hgap : IsSpectrumGap (boldFExpectedSpectrum k d) X) :
    ∃ j : Fin k, X = Set.Ioo (boldFGapLeft k d j) (boldFGapRight k d j) := by
  obtain ⟨a, b, hab, ha, hb, rfl, hdisj⟩ := isSpectrumGap_iff_exists_Ioo.mp hgap
  have ha0_le := expected_min_le hk hd ha
  have hb_ne0 : b ≠ boldFT0 k d + 1 := by omega
  rcases hb with hb0 | hbj
  · exact absurd (Set.mem_singleton_iff.mp hb0) hb_ne0
  · obtain ⟨j, hj_mem⟩ := Set.mem_iUnion.mp hbj
    rw [Set.mem_Icc] at hj_mem
    have hTj_ge := boldFTj_ge hd j
    have hT0_ge := boldFT0_ge hk hd
    have hb_eq : b = boldFGapRight k d j := by
      by_contra hne
      have hgt : boldFGapRight k d j < b := by rw [boldFGapRight] at hne ⊢; omega
      by_cases ha_lt : a < boldFGapRight k d j
      · exact Set.disjoint_left.mp hdisj ⟨ha_lt, hgt⟩ (boldFGapRight_mem_expected hk hd j)
      · have ha1_mem : a + 1 ∈ boldFExpectedSpectrum k d :=
          .inr (Set.mem_iUnion.mpr ⟨j, Set.mem_Icc.mpr ⟨by rw [boldFGapRight] at ha_lt; omega,
            by omega⟩⟩)
        exact Set.disjoint_left.mp hdisj ⟨by omega, by omega⟩ ha1_mem
    have ha_eq : a = boldFGapLeft k d j := by
      by_cases hj0 : j.val = 0
      · rw [boldFGapLeft, ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h)]
        rcases ha with ha0 | hai
        · exact Set.mem_singleton_iff.mp ha0
        · exfalso
          obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.mp hai
          rw [Set.mem_Icc] at hi_mem
          have hle := boldFTj_mono (k := k) (d := d) (by omega : j.val ≤ i.val)
          rw [hb_eq, boldFGapRight] at hab
          omega
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
        let jprev : Fin k := ⟨j.val - 1, by omega⟩
        have hLj : boldFGapLeft k d j = boldFT0 k d + boldFTj k d jprev - 23 :=
          boldFGapLeft_eq_of_pos hd hj_pos
        have hLj_mem : boldFGapLeft k d j ∈ boldFExpectedSpectrum k d :=
          boldFGapLeft_mem_expected hk hd j
        have hLj_lt_b : boldFGapLeft k d j < b := by
          rw [hb_eq]
          have := boldFGap_size_ge hk hd j
          omega
        have hLj_le_a : boldFGapLeft k d j ≤ a := by
          by_contra! hlt
          exact Set.disjoint_left.mp hdisj ⟨hlt, hLj_lt_b⟩ hLj_mem
        rcases ha with ha0 | hai
        · rw [Set.mem_singleton_iff.mp ha0] at hLj_le_a
          have hTprev_ge := boldFTj_ge hd jprev
          rw [hLj] at hLj_le_a
          omega
        · obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.mp hai
          rw [Set.mem_Icc] at hi_mem
          rcases lt_or_ge i.val j.val with hij | hji
          · have hbi_le : boldFT0 k d + boldFTj k d i - 23 ≤ boldFGapLeft k d j := by
              rw [hLj]
              exact Nat.sub_le_sub_right (Nat.add_le_add_left
                (boldFTj_mono (k := k) (d := d) (by dsimp [jprev]; omega)) _) 23
            exact le_antisymm (hi_mem.2.trans hbi_le) hLj_le_a
          · have hle := boldFTj_mono (k := k) (d := d) hji
            rw [hb_eq, boldFGapRight] at hab
            omega
    exact ⟨j, by rw [ha_eq, hb_eq]⟩

private lemma boldFGap_injective {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) :
    Function.Injective fun j : Fin k ↦
      Set.Ioo (boldFGapLeft k d j) (boldFGapRight k d j) := by
  intro i j hij
  change Set.Ioo (boldFGapLeft k d i) (boldFGapRight k d i) =
    Set.Ioo (boldFGapLeft k d j) (boldFGapRight k d j) at hij
  have hi_le : boldFGapLeft k d i + 2 ≤ boldFGapRight k d i := by
    have := boldFGap_size_ge hk hd i; omega
  have hj_le : boldFGapLeft k d j + 2 ≤ boldFGapRight k d j := by
    have := boldFGap_size_ge hk hd j; omega
  have h1 : boldFGapRight k d i - 1 ∈ Set.Ioo (boldFGapLeft k d j) (boldFGapRight k d j) := by
    rw [← hij, Set.mem_Ioo]; omega
  have h2 : boldFGapRight k d j - 1 ∈ Set.Ioo (boldFGapLeft k d i) (boldFGapRight k d i) := by
    rw [hij, Set.mem_Ioo]; omega
  have hR_eq : boldFGapRight k d i = boldFGapRight k d j := by
    rw [Set.mem_Ioo] at h1 h2; omega
  rw [boldFGapRight, boldFGapRight] at hR_eq
  have hTi_ge := boldFTj_ge hd i
  have hTj_ge := boldFTj_ge hd j
  have hT0_ge := boldFT0_ge hk hd
  have hTeq : boldFTj k d i = boldFTj k d j := by omega
  rw [boldFTj_def, boldFTj_def] at hTeq
  have hdk_pos : 0 < 2 * d * k := by positivity
  have hval : i.val + 1 = j.val + 1 := by nlinarith
  exact Fin.ext (by omega)

/-- Exact characterization of the `d`-gaps of `boldF k d'` whenever `1 ≤ k`, `24 ≤ d'`,
`Even d'`, and `d ≤ d'`. -/
theorem gapsOfSizeAtLeast_boldF_eq_of_le {k d' d : ℕ} (hk : 1 ≤ k) (hd' : 24 ≤ d')
    (hEven' : Even d') (hdd' : d ≤ d') :
    gapsOfSizeAtLeast (boldF k d').intervalColorableSet d =
      Set.range fun j : Fin k ↦
        Set.Ioo
          (if j.val = 0 then boldFT0 k d' + 1 else boldFT0 k d' + 2 * j.val * d' * k - 22)
          (boldFT0 k d' + boldFTj k d' j - 22 - k) := by
  rw [intervalColorableSet_boldF_eq hk hd' hEven']
  ext X
  simp only [mem_gapsOfSizeAtLeast_iff, Set.mem_range]
  constructor
  · rintro ⟨hgap, _⟩
    obtain ⟨j, rfl⟩ := eq_boldFGap_of_isSpectrumGap hk hd' hgap
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    change IsSpectrumGap (boldFExpectedSpectrum k d')
        (Set.Ioo (boldFGapLeft k d' j) (boldFGapRight k d' j)) ∧
      d ≤ (Set.Ioo (boldFGapLeft k d' j) (boldFGapRight k d' j)).ncard
    have hsz := boldFGap_size_ge hk hd' j
    refine ⟨isSpectrumGap_iff_exists_Ioo.mpr ⟨boldFGapLeft k d' j, boldFGapRight k d' j,
      by omega, boldFGapLeft_mem_expected hk hd' j, boldFGapRight_mem_expected hk hd' j, rfl,
      boldFGap_disjoint_expected hk hd' j⟩, ?_⟩
    have hIoo : Set.Ioo (boldFGapLeft k d' j) (boldFGapRight k d' j) =
        Set.Icc (boldFGapLeft k d' j + 1) (boldFGapRight k d' j - 1) := by
      ext n; simp only [Set.mem_Ioo, Set.mem_Icc]; omega
    rw [hIoo, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega

/-- Exact characterization of the `d`-gaps of `boldF k d` for `1 ≤ k`, `24 ≤ d`, and `Even d`. -/
theorem gapsOfSizeAtLeast_boldF_eq {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) (hEven : Even d) :
    gapsOfSizeAtLeast (boldF k d).intervalColorableSet d =
      Set.range fun j : Fin k ↦
        Set.Ioo
          (if j.val = 0 then boldFT0 k d + 1 else boldFT0 k d + 2 * j.val * d * k - 22)
          (boldFT0 k d + boldFTj k d j - 22 - k) :=
  gapsOfSizeAtLeast_boldF_eq_of_le hk hd hEven le_rfl

/-- Exact characterization of all spectrum gaps of `boldF k d'` whenever `1 ≤ k`, `24 ≤ d'`, and
`Even d'`. -/
theorem setOf_isSpectrumGap_boldF_eq {k d' : ℕ} (hk : 1 ≤ k) (hd' : 24 ≤ d')
    (hEven' : Even d') :
    {X : Set ℕ | IsSpectrumGap (boldF k d').intervalColorableSet X} =
      Set.range fun j : Fin k ↦
        Set.Ioo
          (if j.val = 0 then boldFT0 k d' + 1 else boldFT0 k d' + 2 * j.val * d' * k - 22)
          (boldFT0 k d' + boldFTj k d' j - 22 - k) := by
  have h0 : {X : Set ℕ | IsSpectrumGap (boldF k d').intervalColorableSet X} =
      gapsOfSizeAtLeast (boldF k d').intervalColorableSet 0 := by
    ext X; simp only [Set.mem_ofPred_eq, mem_gapsOfSizeAtLeast_iff, Nat.zero_le, and_true]
  rw [h0, gapsOfSizeAtLeast_boldF_eq_of_le hk hd' hEven' (Nat.zero_le d')]

/-- For `1 ≤ k`, `24 ≤ d`, and `Even d`, `boldF k d` is interval colorable and its interval
spectrum has `k` gaps in total, each of size at least `d`. -/
theorem boldF_lemma_F {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d) (hEven : Even d) :
    (boldF k d).IsIntervalColorable ∧
    {X : Set ℕ | IsSpectrumGap (boldF k d).intervalColorableSet X}.ncard = k ∧
    (∀ X : Set ℕ, IsSpectrumGap (boldF k d).intervalColorableSet X → d ≤ X.ncard) ∧
    (gapsOfSizeAtLeast (boldF k d).intervalColorableSet d).ncard = k := by
  refine ⟨boldF_isIntervalColorable hk hd hEven, ?_, ?_, ?_⟩
  · rw [setOf_isSpectrumGap_boldF_eq hk hd hEven]
    change (Set.range fun j : Fin k ↦ Set.Ioo (boldFGapLeft k d j) (boldFGapRight k d j)).ncard = k
    rw [Set.ncard_range_of_injective (boldFGap_injective hk hd), Nat.card_fin]
  · intro X hX
    have hmem : X ∈ gapsOfSizeAtLeast (boldF k d).intervalColorableSet d := by
      rw [gapsOfSizeAtLeast_boldF_eq hk hd hEven, ← setOf_isSpectrumGap_boldF_eq hk hd hEven]
      exact hX
    exact (mem_gapsOfSizeAtLeast_iff.mp hmem).2
  · rw [gapsOfSizeAtLeast_boldF_eq hk hd hEven]
    change (Set.range fun j : Fin k ↦ Set.Ioo (boldFGapLeft k d j) (boldFGapRight k d j)).ncard = k
    rw [Set.ncard_range_of_injective (boldFGap_injective hk hd), Nat.card_fin]

end LemmaF

/-! ### 4. Odd-`d` Non-Colorability and the `(k, d) = (1, 25)` Erratum Counterexample -/

section Erratum

/-- When `1 ≤ k`, `24 ≤ d`, `Odd k`, and `Odd d`, `boldFD0 k d = 3 k^2 d - 24` is odd, so the
embedded base gadget `F_0` admits no `ℤ`-interval coloring and `boldF k d` is not interval
colorable. -/
theorem not_isIntervalColorable_boldF_of_odd {k d : ℕ} (hk : 1 ≤ k) (hd : 24 ≤ d)
    (hOdd_k : Odd k) (hOdd_d : Odd d) : ¬ (boldF k d).IsIntervalColorable := by
  rw [← isIntIntervalColorable_iff_isIntervalColorable (connected_boldF k d) (boldF_ne_bot k d)]
  rintro ⟨C, hC⟩
  have hOdd_prod : Odd (3 * k ^ 2 * d) := ((by decide : Odd 3).mul (hOdd_k.pow)).mul hOdd_d
  have hge : 24 ≤ 3 * k ^ 2 * d :=
    calc 24 = 3 * 1 * 8 := by norm_num
      _ ≤ 3 * 1 ^ 2 * d := by omega
      _ ≤ 3 * k ^ 2 * d :=
        Nat.mul_le_mul_right d (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hk 2))
  obtain ⟨m, hm⟩ := hOdd_prod
  have hOdd_D0 : Odd (boldFD0 k d) := by
    rw [boldFD0_def, hm]
    refine ⟨m - 12, ?_⟩
    omega
  exact not_isIntIntervalEdgeColoring_sevastianovF_of_odd hk (le_boldFD0 hd) hOdd_D0 _
    (isIntIntervalEdgeColoring_pullback_boldF0 hC)

/-- Counterexample showing the necessity of `Even d` for `boldF k d`: `(k, d) = (1, 25)` satisfies
`1 ≤ 1` and `24 ≤ 25`, yet `boldF 1 25` is not interval colorable because `d = 25` is odd. -/
theorem erratum_boldF_one_twentyFive_not_isIntervalColorable :
    1 ≤ 1 ∧ 24 ≤ 25 ∧ ¬ (boldF 1 25).IsIntervalColorable :=
  ⟨le_rfl, by omega, not_isIntervalColorable_boldF_of_odd le_rfl (by omega) ⟨0, rfl⟩ ⟨12, rfl⟩⟩

end Erratum

/-! ### 5. Main Spectral-Gaps Theorem -/

section SpectralGapsTheorem

/-- Parameterized spectral-gaps witness for `1 ≤ k`: `boldF k (max 24 (2 * d))` is connected,
bipartite, and interval colorable, with `k` spectrum gaps in total, each of size at least `d`. -/
theorem exists_boldF_spectral_gaps {k d : ℕ} (hk : 1 ≤ k) :
    let d' := max 24 (2 * d)
    (boldF k d').Connected ∧ (boldF k d').IsBipartite ∧ (boldF k d').IsIntervalColorable ∧
      {X : Set ℕ | IsSpectrumGap (boldF k d').intervalColorableSet X}.ncard = k ∧
      (∀ X : Set ℕ, IsSpectrumGap (boldF k d').intervalColorableSet X → d ≤ X.ncard) ∧
      (gapsOfSizeAtLeast (boldF k d').intervalColorableSet d).ncard = k := by
  intro d'
  have hd' : 24 ≤ d' := le_max_left 24 (2 * d)
  have hdd' : d ≤ d' := le_trans (by omega : d ≤ 2 * d) (le_max_right 24 (2 * d))
  have hEven' : Even d' := by
    rcases le_total 24 (2 * d) with h | h
    · dsimp [d']; rw [max_eq_right h]; exact even_two_mul d
    · dsimp [d']; rw [max_eq_left h]; exact ⟨12, rfl⟩
  refine ⟨connected_boldF k d', isBipartite_boldF k d',
    boldF_isIntervalColorable hk hd' hEven', ?_, ?_, ?_⟩
  · rw [setOf_isSpectrumGap_boldF_eq hk hd' hEven']
    change (Set.range fun j : Fin k ↦
      Set.Ioo (boldFGapLeft k d' j) (boldFGapRight k d' j)).ncard = k
    rw [Set.ncard_range_of_injective (boldFGap_injective hk hd'), Nat.card_fin]
  · intro X hX
    have hmem : X ∈ gapsOfSizeAtLeast (boldF k d').intervalColorableSet d := by
      rw [gapsOfSizeAtLeast_boldF_eq_of_le hk hd' hEven' hdd',
        ← setOf_isSpectrumGap_boldF_eq hk hd' hEven']
      exact hX
    exact (mem_gapsOfSizeAtLeast_iff.mp hmem).2
  · rw [gapsOfSizeAtLeast_boldF_eq_of_le hk hd' hEven' hdd']
    change (Set.range fun j : Fin k ↦
      Set.Ioo (boldFGapLeft k d' j) (boldFGapRight k d' j)).ncard = k
    rw [Set.ncard_range_of_injective (boldFGap_injective hk hd'), Nat.card_fin]

/-- For every `k, d : ℕ`, there exists a finite connected bipartite interval-colorable simple
graph `G` whose interval spectrum `G.intervalColorableSet` has `k` gaps in total, each of size
at least `d` (and `k` gaps of size at least `d`). -/
theorem exists_graph_spectral_gaps (k d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.IsBipartite ∧ G.IsIntervalColorable ∧
      {X : Set ℕ | IsSpectrumGap G.intervalColorableSet X}.ncard = k ∧
      (∀ X : Set ℕ, IsSpectrumGap G.intervalColorableSet X → d ≤ X.ncard) ∧
      (gapsOfSizeAtLeast G.intervalColorableSet d).ncard = k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine ⟨Fin 2, inferInstance, ⊤, connected_top, ⟨Coloring.mk id (fun h ↦ h)⟩,
      isIntervalColorable_top_fin_two, ?_, ?_, ncard_gapsOfSizeAtLeast_top_fin_two d⟩
    · have hemp : {X : Set ℕ | IsSpectrumGap (⊤ : SimpleGraph (Fin 2)).intervalColorableSet X} =
          gapsOfSizeAtLeast (⊤ : SimpleGraph (Fin 2)).intervalColorableSet 0 := by
        ext X; simp only [Set.mem_ofPred_eq, mem_gapsOfSizeAtLeast_iff, Nat.zero_le, and_true]
      rw [hemp, ncard_gapsOfSizeAtLeast_top_fin_two 0]
    · intro X hgap
      rw [intervalColorableSet_top_fin_two, isSpectrumGap_iff_exists_Ioo] at hgap
      obtain ⟨a, b, hab, ha, hb, _, _⟩ := hgap
      simp only [Set.mem_singleton_iff] at ha hb
      omega
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let d' := max 24 (2 * d)
    have h := exists_boldF_spectral_gaps (k := k) (d := d) hk
    exact ⟨BoldFVertex k d', inferInstance, boldF k d', h⟩

end SpectralGapsTheorem

end Papers.arxiv_2205_05947
