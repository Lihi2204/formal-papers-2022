module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Carbonero, Dylan Obata, "The
   Integer-Magic Spectra of Trees", arXiv:2202.09477, https://arxiv.org/abs/2202.09477. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09477.ForcedLabeling

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Integer-Magic Spectrum of an Arbitrary Tree

This module formalizes Section 4 (`\section{The Main Result}`, Theorem ) of
Carbonero and Obata, *The Integer-Magic Spectra of Trees* (`arXiv:2202.09477`), on finite simple
trees (`SimpleGraph.IsTree`) with `[Fintype V]`:

1. **Forced divisors and alternating layer invariants**: defines `forcedDivisors hT c₁` (`C`),
   `sigmaEven T k`, `sigmaOdd hT c₁ c₂ k`, `spectrumDivisors σ C` (`D`), and the explicit
   three-branch spectrum formula `treeSpectrumFormula σ C`, proving algebraic reductions
   (`sigmaEven_eq_sub_one`, `sigmaOdd_swap`) and case-splitting characterizations.
2. **Main spectrum characterization**: proves
   `intMagicSpectrum_eq_of_diam_eq_two_mul` for even diameter `T.diam = 2 * k`,
   `intMagicSpectrum_eq_of_diam_eq_two_mul_add_one` for odd diameter `T.diam = 2 * k + 1`, and the
   bicenter-swap invariance identity `treeSpectrumFormula_odd_swap`.
3. **Unified parameter-free statement and corollaries**: defines canonical `treeSigma hT` and
   `treeForcedDivisors hT` via coordinated Jordan center selection (`T.center`), proves the
   unified formula `intMagicSpectrum_eq_of_isTree`, and establishes vanishing/emptiness corollaries
   including `intMagicSpectrum_eq_empty_of_forcedLabeling_eq_zero`.
4. **Concrete non-vacuity witnesses**: checks all three branches of the main theorem and the
   vanishing-edge obstruction on `pathGraph 2`, `pathGraph 3`, `starGraph (0 : Fin 4)`,
   `pathGraph 4`, and `pathGraph 5`.

## Main declarations

- `Papers.arxiv_2202_09477.forcedDivisors`, `Papers.arxiv_2202_09477.forcedDivisors_def`,
  `Papers.arxiv_2202_09477.mem_forcedDivisors_iff`,
  `Papers.arxiv_2202_09477.forcedDivisors_eq_of_even`,
  `Papers.arxiv_2202_09477.one_mem_forcedDivisors_of_nonempty_edgeSet`,
  `Papers.arxiv_2202_09477.zero_mem_forcedDivisors_iff`,
  `Papers.arxiv_2202_09477.forcedDivisors_eq_univ_of_zero_mem`
- `Papers.arxiv_2202_09477.sigmaEven`, `Papers.arxiv_2202_09477.sigmaEven_def`,
  `Papers.arxiv_2202_09477.sigmaEven_eq_sub_one`
- `Papers.arxiv_2202_09477.sigmaOdd`, `Papers.arxiv_2202_09477.sigmaOdd_def`,
  `Papers.arxiv_2202_09477.sigmaOdd_swap`
- `Papers.arxiv_2202_09477.spectrumDivisors`, `Papers.arxiv_2202_09477.spectrumDivisors_def`,
  `Papers.arxiv_2202_09477.mem_spectrumDivisors_iff`
- `Papers.arxiv_2202_09477.treeSpectrumFormula`,
  `Papers.arxiv_2202_09477.treeSpectrumFormula_def`,
  `Papers.arxiv_2202_09477.treeSpectrumFormula_of_mem`,
  `Papers.arxiv_2202_09477.treeSpectrumFormula_of_zero`,
  `Papers.arxiv_2202_09477.treeSpectrumFormula_of_ne`,
  `Papers.arxiv_2202_09477.mem_treeSpectrumFormula_of_ne_iff`
- `Papers.arxiv_2202_09477.intMagicSpectrum_eq_of_diam_eq_two_mul`,
  `Papers.arxiv_2202_09477.intMagicSpectrum_eq_of_diam_eq_two_mul_add_one`,
  `Papers.arxiv_2202_09477.treeSpectrumFormula_odd_swap`
- `Papers.arxiv_2202_09477.treeSigma`, `Papers.arxiv_2202_09477.treeSigma_def`,
  `Papers.arxiv_2202_09477.treeSigma_even`, `Papers.arxiv_2202_09477.treeSigma_odd_mem`,
  `Papers.arxiv_2202_09477.treeForcedDivisors`,
  `Papers.arxiv_2202_09477.treeForcedDivisors_def`,
  `Papers.arxiv_2202_09477.treeForcedDivisors_even`,
  `Papers.arxiv_2202_09477.treeForcedDivisors_odd_mem`,
  `Papers.arxiv_2202_09477.treeSigma_and_forcedDivisors_odd_mem`,
  `Papers.arxiv_2202_09477.intMagicSpectrum_eq_of_isTree`
- `Papers.arxiv_2202_09477.intMagicSpectrum_eq_empty_of_forcedLabeling_eq_zero`,
  `Papers.arxiv_2202_09477.intMagicSpectrum_eq_empty_of_sigmaEven_mem`,
  `Papers.arxiv_2202_09477.intMagicSpectrum_eq_empty_of_sigmaOdd_mem`,
  `Papers.arxiv_2202_09477.intMagicSpectrum_eq_of_sigmaEven_eq_zero`,
  `Papers.arxiv_2202_09477.intMagicSpectrum_eq_of_sigmaOdd_eq_zero`
- `Papers.arxiv_2202_09477.pathGraph_two_spectrum_witness`,
  `Papers.arxiv_2202_09477.pathGraph_three_spectrum_witness`,
  `Papers.arxiv_2202_09477.starGraph_three_spectrum_witness`,
  `Papers.arxiv_2202_09477.pathGraph_four_spectrum_witness`,
  `Papers.arxiv_2202_09477.pathGraph_five_spectrum_witness`

## Source correspondence

Corresponds to Section 4 (`\section{The Main Result}`) of
`main.tex` (`arXiv:2202.09477`):
- Auxiliary sets and sums in Theorem  (`C`, `\sigma`, `D`, and the piecewise
  spectrum formula): `forcedDivisors`, `sigmaEven`, `sigmaOdd`, `spectrumDivisors`, and
  `treeSpectrumFormula`.
- Theorem : `intMagicSpectrum_eq_of_diam_eq_two_mul`,
  `intMagicSpectrum_eq_of_diam_eq_two_mul_add_one`, and `intMagicSpectrum_eq_of_isTree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_09477

open SimpleGraph
open scoped Finset

/-! ### 1. Forced Divisors, Alternating Layer Sums, and Spectrum Formula -/

section SpectrumDefinitions

/-- The set `C` of all integers dividing at least one edge weight of `forcedLabeling hT c₁`. -/
def forcedDivisors {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (c₁ : V) :
    Set ℤ :=
  {m : ℤ | ∃ e : T.edgeSet, m ∣ forcedLabeling hT c₁ e}

/-- Definitional unfolding of `forcedDivisors`. -/
theorem forcedDivisors_def {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (c₁ : V) :
    forcedDivisors hT c₁ = {m : ℤ | ∃ e : T.edgeSet, m ∣ forcedLabeling hT c₁ e} :=
  rfl

/-- Membership characterization for `forcedDivisors`. -/
@[simp, grind =]
theorem mem_forcedDivisors_iff {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (c₁ : V) {m : ℤ} :
    m ∈ forcedDivisors hT c₁ ↔ ∃ e : T.edgeSet, m ∣ forcedLabeling hT c₁ e :=
  Iff.rfl

/-- In an even-diameter tree, `forcedDivisors hT c₁` is independent of `c₁`. -/
theorem forcedDivisors_eq_of_even {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (heven : Even T.diam) (c₁ c₁' : V) :
    forcedDivisors hT c₁ = forcedDivisors hT c₁' := by
  simp only [forcedDivisors_def, forcedLabeling_eq_of_even hT heven c₁ c₁']

/-- Whenever `T` has at least one edge, `1` lies in `forcedDivisors hT c₁`. -/
theorem one_mem_forcedDivisors_of_nonempty_edgeSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (c₁ : V) (hne : Nonempty T.edgeSet) :
    (1 : ℤ) ∈ forcedDivisors hT c₁ := by
  obtain ⟨e⟩ := hne
  exact ⟨e, one_dvd _⟩

/-- `0` lies in `forcedDivisors hT c₁` if and only if some edge receives forced weight `0`. -/
theorem zero_mem_forcedDivisors_iff {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (c₁ : V) :
    (0 : ℤ) ∈ forcedDivisors hT c₁ ↔ ∃ e : T.edgeSet, forcedLabeling hT c₁ e = 0 := by
  simp [zero_dvd_iff]

/-- If `0 ∈ forcedDivisors hT c₁`, then every integer lies in `forcedDivisors hT c₁`. -/
theorem forcedDivisors_eq_univ_of_zero_mem {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (c₁ : V) (h0 : (0 : ℤ) ∈ forcedDivisors hT c₁) :
    forcedDivisors hT c₁ = Set.univ := by
  obtain ⟨e, he⟩ := (zero_mem_forcedDivisors_iff hT c₁).mp h0
  ext m
  simp only [mem_forcedDivisors_iff, Set.mem_univ, iff_true]
  exact ⟨e, he ▸ dvd_zero m⟩

/-- The alternating layer sum `σ = ∑ i ∈ [1, k + 1], (-1)^(k + i) * |D_{k + 1 - i}|` for an
even-diameter tree of radius `k`. -/
noncomputable def sigmaEven {V : Type*} [Fintype V] (T : SimpleGraph V) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (k + 1), (-1 : ℤ) ^ (k + i) * ((centerLayer T (k + 1 - i)).ncard : ℤ)

/-- Definitional unfolding of `sigmaEven`. -/
theorem sigmaEven_def {V : Type*} [Fintype V] (T : SimpleGraph V) (k : ℕ) :
    sigmaEven T k =
      ∑ i ∈ Finset.Icc 1 (k + 1),
        (-1 : ℤ) ^ (k + i) * ((centerLayer T (k + 1 - i)).ncard : ℤ) :=
  rfl

/-- Splitting off the `i = k + 1` term from `sigmaEven` in an even-diameter tree subtracts
`|(centerLayer T 0)| = 1`. -/
theorem sigmaEven_eq_sub_one {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (heven : Even T.diam) (k : ℕ) :
    sigmaEven T k =
      (∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + i) * ((centerLayer T (k + 1 - i)).ncard : ℤ)) -
        1 := by
  rw [sigmaEven_def, Finset.sum_Icc_succ_top (by omega), Nat.sub_self,
    centerLayer_zero_eq_center hT, hT.ncard_center_eq_one_iff_even_diam.mpr heven, Nat.cast_one,
    mul_one]
  have hpow : (-1 : ℤ) ^ (k + (k + 1)) = -1 := by
    have hodd : Odd (k + (k + 1)) := ⟨k, by omega⟩
    exact hodd.neg_one_pow
  rw [hpow, ← sub_eq_add_neg]

/-- The alternating branch-layer difference
`σ = ∑ i ∈ [1, k], (-1)^i * (|D^{c₁}_{k + 1 - i}| - |D^{c₂}_{k + 1 - i}|)` for an odd-diameter
tree with bicenter `c₁, c₂` and `T.diam = 2 * k + 1`. -/
noncomputable def sigmaOdd {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (c₁ c₂ : V) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 k,
    (-1 : ℤ) ^ i *
      (((branchLayer hT c₁ (k + 1 - i)).ncard : ℤ) -
        ((branchLayer hT c₂ (k + 1 - i)).ncard : ℤ))

/-- Definitional unfolding of `sigmaOdd`. -/
theorem sigmaOdd_def {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (c₁ c₂ : V)
    (k : ℕ) :
    sigmaOdd hT c₁ c₂ k =
      ∑ i ∈ Finset.Icc 1 k,
        (-1 : ℤ) ^ i *
          (((branchLayer hT c₁ (k + 1 - i)).ncard : ℤ) -
            ((branchLayer hT c₂ (k + 1 - i)).ncard : ℤ)) :=
  rfl

/-- Swapping the two center vertices negates `sigmaOdd`. -/
theorem sigmaOdd_swap {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (c₁ c₂ : V)
    (k : ℕ) :
    sigmaOdd hT c₁ c₂ k = -sigmaOdd hT c₂ c₁ k := by
  rw [sigmaOdd_def, sigmaOdd_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The set `D` of positive natural divisors `d` of `σ` such that `(d : ℤ) ∉ C`. -/
def spectrumDivisors (σ : ℤ) (C : Set ℤ) : Set ℕ :=
  {d : ℕ | 0 < d ∧ (d : ℤ) ∣ σ ∧ (d : ℤ) ∉ C}

/-- Definitional unfolding of `spectrumDivisors`. -/
theorem spectrumDivisors_def (σ : ℤ) (C : Set ℤ) :
    spectrumDivisors σ C = {d : ℕ | 0 < d ∧ (d : ℤ) ∣ σ ∧ (d : ℤ) ∉ C} :=
  rfl

/-- Membership characterization for `spectrumDivisors`. -/
@[simp, grind =]
theorem mem_spectrumDivisors_iff {σ : ℤ} {C : Set ℤ} {d : ℕ} :
    d ∈ spectrumDivisors σ C ↔ 0 < d ∧ (d : ℤ) ∣ σ ∧ (d : ℤ) ∉ C :=
  Iff.rfl

/-- The three-branch explicit formula for the integer-magic spectrum of a finite tree given its
alternating invariant `σ` and forced-divisor set `C`. -/
noncomputable def treeSpectrumFormula (σ : ℤ) (C : Set ℤ) : Set ℕ :=
  let _ : Decidable (σ ∈ C) := Classical.propDecidable _
  if σ ∈ C then ∅
  else if σ = 0 then {h : ℕ | 0 < h ∧ (h : ℤ) ∉ C}
  else ⋃ d ∈ spectrumDivisors σ C, {h : ℕ | 0 < h ∧ d ∣ h}

/-- Definitional unfolding of `treeSpectrumFormula`. -/
theorem treeSpectrumFormula_def (σ : ℤ) (C : Set ℤ) :
    treeSpectrumFormula σ C =
      (let _ : Decidable (σ ∈ C) := Classical.propDecidable _
       if σ ∈ C then ∅
       else if σ = 0 then {h : ℕ | 0 < h ∧ (h : ℤ) ∉ C}
       else ⋃ d ∈ spectrumDivisors σ C, {h : ℕ | 0 < h ∧ d ∣ h}) :=
  rfl

/-- When `σ ∈ C`, `treeSpectrumFormula σ C` is empty. -/
theorem treeSpectrumFormula_of_mem {σ : ℤ} {C : Set ℤ} (hσC : σ ∈ C) :
    treeSpectrumFormula σ C = ∅ := by
  rw [treeSpectrumFormula_def]
  dsimp only
  exact ite_eq_left hσC

/-- When `σ ∉ C` and `σ = 0`, `treeSpectrumFormula σ C` equals `{h : ℕ | 0 < h ∧ (h : ℤ) ∉ C}`. -/
theorem treeSpectrumFormula_of_zero {σ : ℤ} {C : Set ℤ} (hσC : σ ∉ C) (hσ0 : σ = 0) :
    treeSpectrumFormula σ C = {h : ℕ | 0 < h ∧ (h : ℤ) ∉ C} := by
  rw [treeSpectrumFormula_def]
  dsimp only
  rw [ite_eq_right hσC, ite_eq_left hσ0]

/-- When `σ ∉ C` and `σ ≠ 0`, `treeSpectrumFormula σ C` equals the union of positive multiples of
elements of `spectrumDivisors σ C`. -/
theorem treeSpectrumFormula_of_ne {σ : ℤ} {C : Set ℤ} (hσC : σ ∉ C) (hσ0 : σ ≠ 0) :
    treeSpectrumFormula σ C = ⋃ d ∈ spectrumDivisors σ C, {h : ℕ | 0 < h ∧ d ∣ h} := by
  rw [treeSpectrumFormula_def]
  dsimp only
  rw [ite_eq_right hσC, ite_eq_right hσ0]

/-- Membership characterization for `treeSpectrumFormula σ C` when `σ ∉ C` and `σ ≠ 0`. -/
theorem mem_treeSpectrumFormula_of_ne_iff {σ : ℤ} {C : Set ℤ} (hσC : σ ∉ C) (hσ0 : σ ≠ 0)
    {h : ℕ} :
    h ∈ treeSpectrumFormula σ C ↔ ∃ d ∈ spectrumDivisors σ C, 0 < h ∧ d ∣ h := by
  simp only [treeSpectrumFormula_of_ne hσC hσ0, Set.mem_iUnion₂, Set.mem_ofPred_eq]
  exact ⟨fun ⟨d, hd, hpos, hdvd⟩ ↦ ⟨d, hd, hpos, hdvd⟩,
    fun ⟨d, hd, hpos, hdvd⟩ ↦ ⟨d, hd, hpos, hdvd⟩⟩

end SpectrumDefinitions

/-! ### 2. The Main Spectrum Theorem -/

section MainSpectrumTheorem

private lemma intMagicSpectrum_eq_treeSpectrumFormula_of_equiv {V : Type*} [Finite V]
    (T : SimpleGraph V) (f : T.edgeSet → ℤ) (σ : ℤ) (C : Set ℤ)
    (hC : C = {m : ℤ | ∃ e : T.edgeSet, m ∣ f e})
    (h_eq : ∀ h : ℕ, 0 < h →
      (T.IsMagic (ZMod h) ↔
        ∃ x : ℤ, (∀ e : T.edgeSet, ¬(x * f e ≡ 0 [ZMOD h])) ∧ (x * σ ≡ 0 [ZMOD h]))) :
    T.intMagicSpectrum = treeSpectrumFormula σ C := by
  have hmemC : ∀ m : ℤ, m ∈ C ↔ ∃ e : T.edgeSet, m ∣ f e := fun m ↦ by rw [hC]; rfl
  by_cases hσC : σ ∈ C
  · rw [treeSpectrumFormula_of_mem hσC, Set.eq_empty_iff_forall_notMem]
    intro h hh
    obtain ⟨hpos, hmag⟩ := SimpleGraph.mem_intMagicSpectrum_iff.mp hh
    obtain ⟨x, hx1, hx2⟩ := (h_eq h hpos).mp hmag
    obtain ⟨e, m, hm⟩ := (hmemC σ).mp hσC
    apply hx1 e
    rw [Int.modEq_zero_iff_dvd] at hx2 ⊢
    rw [hm, ← mul_assoc]
    exact dvd_mul_of_dvd_left hx2 m
  · by_cases hσ0 : σ = 0
    · rw [treeSpectrumFormula_of_zero hσC hσ0]
      ext h
      rw [SimpleGraph.mem_intMagicSpectrum_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hpos, hmag⟩
        refine ⟨hpos, fun hmem ↦ ?_⟩
        obtain ⟨x, hx1, _⟩ := (h_eq h hpos).mp hmag
        obtain ⟨e, he⟩ := (hmemC (h : ℤ)).mp hmem
        apply hx1 e
        rw [Int.modEq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right he x
      · rintro ⟨hpos, hnmem⟩
        refine ⟨hpos, (h_eq h hpos).mpr ⟨1, fun e he ↦ ?_, ?_⟩⟩
        · apply hnmem
          rw [one_mul, Int.modEq_zero_iff_dvd] at he
          exact (hmemC (h : ℤ)).mpr ⟨e, he⟩
        · rw [hσ0, mul_zero]
    · rw [treeSpectrumFormula_of_ne hσC hσ0]
      ext h
      rw [SimpleGraph.mem_intMagicSpectrum_iff, Set.mem_iUnion₂]
      constructor
      · rintro ⟨hpos, hmag⟩
        obtain ⟨x, hx1, hx2⟩ := (h_eq h hpos).mp hmag
        set d : ℕ := Int.gcd σ (h : ℤ)
        have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
          have hdvd := Int.gcd_dvd_right σ (h : ℤ)
          change ((d : ℕ) : ℤ) ∣ (h : ℤ) at hdvd
          rw [hd0, Nat.cast_zero, zero_dvd_iff] at hdvd
          omega
        have hd_dvd_σ : (d : ℤ) ∣ σ := Int.gcd_dvd_left σ (h : ℤ)
        have hd_dvd_h : d ∣ h := Int.ofNat_dvd.mp (Int.gcd_dvd_right σ (h : ℤ))
        have hd_notMem : (d : ℤ) ∉ C := by
          intro hmem
          obtain ⟨e, he⟩ := (hmemC (d : ℤ)).mp hmem
          apply hx1 e
          rw [Int.modEq_zero_iff_dvd] at hx2 ⊢
          have hbez : (d : ℤ) = σ * Int.gcdA σ (h : ℤ) + (h : ℤ) * Int.gcdB σ (h : ℤ) :=
            Int.gcd_eq_gcd_ab σ (h : ℤ)
          have hxd : (h : ℤ) ∣ x * (d : ℤ) := by
            rw [hbez, mul_add]
            refine dvd_add ?_ ?_
            · calc
                (h : ℤ) ∣ x * σ := hx2
                _ ∣ (x * σ) * Int.gcdA σ (h : ℤ) := dvd_mul_right _ _
                _ = x * (σ * Int.gcdA σ (h : ℤ)) := by ring
            · have heq :
                  x * ((h : ℤ) * Int.gcdB σ (h : ℤ)) = (h : ℤ) * (x * Int.gcdB σ (h : ℤ)) := by
                ring
              rw [heq]
              exact dvd_mul_right _ _
          exact dvd_trans hxd (mul_dvd_mul_left x he)
        exact ⟨d, ⟨hd_pos, hd_dvd_σ, hd_notMem⟩, hpos, hd_dvd_h⟩
      · rintro ⟨d, ⟨hd_pos, hd_dvd_σ, hd_notMem⟩, hpos, hd_dvd_h⟩
        refine ⟨hpos, (h_eq h hpos).mpr ⟨((h / d : ℕ) : ℤ), fun e he ↦ ?_, ?_⟩⟩
        · apply hd_notMem
          refine (hmemC (d : ℤ)).mpr ⟨e, ?_⟩
          rw [Int.modEq_zero_iff_dvd] at he
          set q : ℕ := h / d
          have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hpos hd_dvd_h) hd_pos
          have hq_ne : (q : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hq_pos)
          have hmul : (h : ℤ) = (q : ℤ) * (d : ℤ) := by
            exact_mod_cast (Nat.div_mul_cancel hd_dvd_h).symm
          rw [hmul] at he
          exact (mul_dvd_mul_iff_left hq_ne).mp he
        · rw [Int.modEq_zero_iff_dvd]
          obtain ⟨m, hm⟩ := hd_dvd_σ
          have hmul : (h : ℤ) = ((h / d : ℕ) : ℤ) * (d : ℤ) := by
            exact_mod_cast (Nat.div_mul_cancel hd_dvd_h).symm
          refine ⟨m, ?_⟩
          calc
            ((h / d : ℕ) : ℤ) * σ = ((h / d : ℕ) : ℤ) * ((d : ℤ) * m) := by rw [hm]
            _ = (((h / d : ℕ) : ℤ) * (d : ℤ)) * m := by ring
            _ = (h : ℤ) * m := by rw [← hmul]

/-- **Main spectrum theorem (even diameter)**: for a finite tree `T` of diameter `2 * k` with
center `c ∈ T.center`,
`T.intMagicSpectrum = treeSpectrumFormula (sigmaEven T k) (forcedDivisors hT c)`. -/
theorem intMagicSpectrum_eq_of_diam_eq_two_mul {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hdiam : T.diam = 2 * k) {c : V} (hc : c ∈ T.center) :
    T.intMagicSpectrum = treeSpectrumFormula (sigmaEven T k) (forcedDivisors hT c) := by
  refine intMagicSpectrum_eq_treeSpectrumFormula_of_equiv T (forcedLabeling hT c)
    (sigmaEven T k) (forcedDivisors hT c) (forcedDivisors_def hT c) fun h _ ↦ ?_
  rw [isMagic_zmod_iff_even hT hdiam hc h]
  have heven : Even T.diam := ⟨k, by omega⟩
  rw [sigmaEven_eq_sub_one hT heven k]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  set S : ℤ :=
    ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + i) * ((centerLayer T (k + 1 - i)).ncard : ℤ)
  rw [Int.modEq_iff_dvd, Int.modEq_zero_iff_dvd]
  have heq : x * (S - 1) = -(x - x * S) := by ring
  rw [heq, dvd_neg]

/-- **Main spectrum theorem (odd diameter)**: for a finite tree `T` of diameter `2 * k + 1` with
distinct center vertices `c₁, c₂ ∈ T.center`,
`T.intMagicSpectrum = treeSpectrumFormula (sigmaOdd hT c₁ c₂ k) (forcedDivisors hT c₁)`. -/
theorem intMagicSpectrum_eq_of_diam_eq_two_mul_add_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V}
    (hc₁ : c₁ ∈ T.center) (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) :
    T.intMagicSpectrum = treeSpectrumFormula (sigmaOdd hT c₁ c₂ k) (forcedDivisors hT c₁) := by
  refine intMagicSpectrum_eq_treeSpectrumFormula_of_equiv T (forcedLabeling hT c₁)
    (sigmaOdd hT c₁ c₂ k) (forcedDivisors hT c₁) (forcedDivisors_def hT c₁) fun h _ ↦ ?_
  rw [isMagic_zmod_iff_odd hT hdiam hc₁ hc₂ hne h]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  set S₁ : ℤ := ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ i * ((branchLayer hT c₁ (k + 1 - i)).ncard : ℤ)
  set S₂ : ℤ := ∑ i ∈ Finset.Icc 1 k, (-1 : ℤ) ^ i * ((branchLayer hT c₂ (k + 1 - i)).ncard : ℤ)
  have hsig : sigmaOdd hT c₁ c₂ k = S₁ - S₂ := by
    simp only [sigmaOdd_def, mul_sub, Finset.sum_sub_distrib, S₁, S₂]
  rw [hsig, Int.modEq_iff_dvd, Int.modEq_zero_iff_dvd]
  have heq : x * (S₁ - S₂) = -(x * S₂ - x * S₁) := by ring
  rw [heq, dvd_neg]

/-- Swapping the bicenter vertices `c₁` and `c₂` preserves the spectrum formula of an odd-diameter
tree. -/
theorem treeSpectrumFormula_odd_swap {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) :
    treeSpectrumFormula (sigmaOdd hT c₁ c₂ k) (forcedDivisors hT c₁) =
      treeSpectrumFormula (sigmaOdd hT c₂ c₁ k) (forcedDivisors hT c₂) := by
  rw [← intMagicSpectrum_eq_of_diam_eq_two_mul_add_one hT hdiam hc₁ hc₂ hne,
    ← intMagicSpectrum_eq_of_diam_eq_two_mul_add_one hT hdiam hc₂ hc₁ hne.symm]

end MainSpectrumTheorem

/-! ### 3. Unified Parameter-Free Formulation and Corollaries -/

section UnifiedTheoremAndCorollaries

/-- Canonical alternating invariant `σ` of a finite tree `T`, defined by `sigmaEven T (T.diam / 2)`
for even diameter and `sigmaOdd hT c₁ c₂ (T.diam / 2)` for odd diameter on the chosen Jordan
bicenter `(c₁, c₂)`. -/
noncomputable def treeSigma {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) : ℤ :=
  let _ : Decidable (Even T.diam) := Classical.propDecidable _
  if heven : Even T.diam then
    sigmaEven T (T.diam / 2)
  else
    let hex := hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one (k := T.diam / 2)
      (by obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp heven; omega)
    let c₁ := Classical.choose hex
    let c₂ := Classical.choose (Classical.choose_spec hex)
    sigmaOdd hT c₁ c₂ (T.diam / 2)

/-- Definitional unfolding of `treeSigma`. -/
theorem treeSigma_def {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    treeSigma hT =
      (let _ : Decidable (Even T.diam) := Classical.propDecidable _
       if heven : Even T.diam then
         sigmaEven T (T.diam / 2)
       else
         let hex := hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one (k := T.diam / 2)
           (by obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp heven; omega)
         let c₁ := Classical.choose hex
         let c₂ := Classical.choose (Classical.choose_spec hex)
         sigmaOdd hT c₁ c₂ (T.diam / 2)) :=
  rfl

/-- Canonical forced-divisor set `C` of a finite tree `T`, matching the chosen Jordan center vertex
of `treeSigma hT`. -/
noncomputable def treeForcedDivisors {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) : Set ℤ :=
  let _ : Decidable (Even T.diam) := Classical.propDecidable _
  if heven : Even T.diam then
    let c := Classical.choose (hT.existsUnique_mem_center_of_diam_eq_two_mul (k := T.diam / 2)
      (by obtain ⟨k, hk⟩ := heven; omega))
    forcedDivisors hT c
  else
    let hex := hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one (k := T.diam / 2)
      (by obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp heven; omega)
    let c₁ := Classical.choose hex
    forcedDivisors hT c₁

/-- Definitional unfolding of `treeForcedDivisors`. -/
theorem treeForcedDivisors_def {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    treeForcedDivisors hT =
      (let _ : Decidable (Even T.diam) := Classical.propDecidable _
       if heven : Even T.diam then
         let c := Classical.choose (hT.existsUnique_mem_center_of_diam_eq_two_mul
           (k := T.diam / 2) (by obtain ⟨k, hk⟩ := heven; omega))
         forcedDivisors hT c
       else
         let hex := hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one (k := T.diam / 2)
           (by obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp heven; omega)
         let c₁ := Classical.choose hex
         forcedDivisors hT c₁) :=
  rfl

/-- For an even-diameter tree, `treeSigma hT` equals `sigmaEven T (T.diam / 2)`. -/
theorem treeSigma_even {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (heven : Even T.diam) :
    treeSigma hT = sigmaEven T (T.diam / 2) := by
  rw [treeSigma_def]
  dsimp only
  exact dite_eq_left heven

/-- For an even-diameter tree, `treeForcedDivisors hT` equals `forcedDivisors hT c` for every
`c : V`. -/
theorem treeForcedDivisors_even {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (heven : Even T.diam) (c : V) :
    treeForcedDivisors hT = forcedDivisors hT c := by
  rw [treeForcedDivisors_def]
  dsimp only
  rw [dite_eq_left heven]
  exact forcedDivisors_eq_of_even hT heven _ c

/-- For an odd-diameter tree, there exists an ordered bicenter pair `c₁, c₂ ∈ T.center` (`c₁ ≠ c₂`)
realizing both `treeSigma hT` and `treeForcedDivisors hT`. -/
theorem treeSigma_and_forcedDivisors_odd_mem {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hodd : Odd T.diam) :
    ∃ c₁ ∈ T.center, ∃ c₂ ∈ T.center, c₁ ≠ c₂ ∧
      treeSigma hT = sigmaOdd hT c₁ c₂ (T.diam / 2) ∧
      treeForcedDivisors hT = forcedDivisors hT c₁ := by
  have hne : ¬Even T.diam := Nat.not_even_iff_odd.mpr hodd
  have hdiam : T.diam = 2 * (T.diam / 2) + 1 := by obtain ⟨k, hk⟩ := hodd; omega
  let hex := hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one (k := T.diam / 2) hdiam
  let c₁ := Classical.choose hex
  let c₂ := Classical.choose (Classical.choose_spec hex)
  have hspec : T.Adj c₁ c₂ ∧ T.center = {c₁, c₂} :=
    Classical.choose_spec (Classical.choose_spec hex)
  have hc₁ : c₁ ∈ T.center := by simp [hspec.2]
  have hc₂ : c₂ ∈ T.center := by simp [hspec.2]
  refine ⟨c₁, hc₁, c₂, hc₂, hspec.1.ne, ?_, ?_⟩
  · rw [treeSigma_def]
    dsimp only
    exact dite_eq_right hne
  · rw [treeForcedDivisors_def]
    dsimp only
    exact dite_eq_right hne

/-- For an odd-diameter tree, there exist distinct center vertices `c₁, c₂ ∈ T.center` with
`treeSigma hT = sigmaOdd hT c₁ c₂ (T.diam / 2)`. -/
theorem treeSigma_odd_mem {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hodd : Odd T.diam) :
    ∃ c₁ ∈ T.center, ∃ c₂ ∈ T.center, c₁ ≠ c₂ ∧
      treeSigma hT = sigmaOdd hT c₁ c₂ (T.diam / 2) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hne, hsig, -⟩ := treeSigma_and_forcedDivisors_odd_mem hT hodd
  exact ⟨c₁, hc₁, c₂, hc₂, hne, hsig⟩

/-- For an odd-diameter tree, there exists a center vertex `c₁ ∈ T.center` with
`treeForcedDivisors hT = forcedDivisors hT c₁`. -/
theorem treeForcedDivisors_odd_mem {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hodd : Odd T.diam) :
    ∃ c₁ ∈ T.center, treeForcedDivisors hT = forcedDivisors hT c₁ := by
  obtain ⟨c₁, hc₁, -, -, -, -, hdiv⟩ := treeSigma_and_forcedDivisors_odd_mem hT hodd
  exact ⟨c₁, hc₁, hdiv⟩

/-- **Unified parameter-free main spectrum theorem**: for every finite tree `T`,
`T.intMagicSpectrum = treeSpectrumFormula (treeSigma hT) (treeForcedDivisors hT)`. -/
theorem intMagicSpectrum_eq_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    T.intMagicSpectrum = treeSpectrumFormula (treeSigma hT) (treeForcedDivisors hT) := by
  rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hdiam : T.diam = 2 * k := by omega
    have hhalf : T.diam / 2 = k := by omega
    have heven : Even T.diam := ⟨k, hk⟩
    obtain ⟨c, hc, -⟩ := hT.existsUnique_mem_center_of_diam_eq_two_mul hdiam
    rw [treeSigma_even hT heven, hhalf, treeForcedDivisors_even hT heven c]
    exact intMagicSpectrum_eq_of_diam_eq_two_mul hT hdiam hc
  · have hhalf : T.diam / 2 = k := by omega
    obtain ⟨c₁, hc₁, c₂, hc₂, hne, hsig, hdiv⟩ :=
      treeSigma_and_forcedDivisors_odd_mem hT ⟨k, hk⟩
    rw [hsig, hhalf, hdiv]
    exact intMagicSpectrum_eq_of_diam_eq_two_mul_add_one hT hk hc₁ hc₂ hne

/-- If the forced labeling vanishes on some edge (with `Even T.diam` or `c₁ ∈ T.center`), then `T`
has empty integer-magic spectrum. -/
theorem intMagicSpectrum_eq_empty_of_forcedLabeling_eq_zero {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {c₁ : V} (hc₁ : Even T.diam ∨ c₁ ∈ T.center)
    (hzero : ∃ e : T.edgeSet, forcedLabeling hT c₁ e = 0) :
    T.intMagicSpectrum = ∅ := by
  have h0_mem : (0 : ℤ) ∈ forcedDivisors hT c₁ := (zero_mem_forcedDivisors_iff hT c₁).mpr hzero
  rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hdiam : T.diam = 2 * k := by omega
    have heven : Even T.diam := ⟨k, hk⟩
    obtain ⟨c, hc, -⟩ := hT.existsUnique_mem_center_of_diam_eq_two_mul hdiam
    rw [intMagicSpectrum_eq_of_diam_eq_two_mul hT hdiam hc, forcedDivisors_eq_of_even hT heven c c₁,
      forcedDivisors_eq_univ_of_zero_mem hT c₁ h0_mem]
    exact treeSpectrumFormula_of_mem (Set.mem_univ _)
  · have hc₁_mem : c₁ ∈ T.center := hc₁.resolve_left (Nat.not_even_iff_odd.mpr ⟨k, hk⟩)
    obtain ⟨a, b, hadj, hcenter⟩ :=
      hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one hk
    have ha_or_hb : c₁ = a ∨ c₁ = b := by simpa [hcenter] using hc₁_mem
    rcases ha_or_hb with rfl | rfl
    · have hc₂ : b ∈ T.center := by simp [hcenter]
      rw [intMagicSpectrum_eq_of_diam_eq_two_mul_add_one hT hk hc₁_mem hc₂ hadj.ne,
        forcedDivisors_eq_univ_of_zero_mem hT c₁ h0_mem]
      exact treeSpectrumFormula_of_mem (Set.mem_univ _)
    · have hc₂ : a ∈ T.center := by simp [hcenter]
      rw [intMagicSpectrum_eq_of_diam_eq_two_mul_add_one hT hk hc₁_mem hc₂ hadj.symm.ne,
        forcedDivisors_eq_univ_of_zero_mem hT c₁ h0_mem]
      exact treeSpectrumFormula_of_mem (Set.mem_univ _)

/-- In an even-diameter tree, if `sigmaEven T k ∈ forcedDivisors hT c`, then `T.intMagicSpectrum` is
empty. -/
theorem intMagicSpectrum_eq_empty_of_sigmaEven_mem {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hdiam : T.diam = 2 * k) {c : V} (hc : c ∈ T.center)
    (hmem : sigmaEven T k ∈ forcedDivisors hT c) :
    T.intMagicSpectrum = ∅ := by
  rw [intMagicSpectrum_eq_of_diam_eq_two_mul hT hdiam hc]
  exact treeSpectrumFormula_of_mem hmem

/-- In an odd-diameter tree, if `sigmaOdd hT c₁ c₂ k ∈ forcedDivisors hT c₁`, then
`T.intMagicSpectrum` is empty. -/
theorem intMagicSpectrum_eq_empty_of_sigmaOdd_mem {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂)
    (hmem : sigmaOdd hT c₁ c₂ k ∈ forcedDivisors hT c₁) :
    T.intMagicSpectrum = ∅ := by
  rw [intMagicSpectrum_eq_of_diam_eq_two_mul_add_one hT hdiam hc₁ hc₂ hne]
  exact treeSpectrumFormula_of_mem hmem

/-- In an even-diameter tree, if `sigmaEven T k = 0` and `(0 : ℤ) ∉ forcedDivisors hT c`, then
`T.intMagicSpectrum = {h : ℕ | 0 < h ∧ (h : ℤ) ∉ forcedDivisors hT c}`. -/
theorem intMagicSpectrum_eq_of_sigmaEven_eq_zero {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hdiam : T.diam = 2 * k) {c : V} (hc : c ∈ T.center)
    (h0 : sigmaEven T k = 0) (hnmem : (0 : ℤ) ∉ forcedDivisors hT c) :
    T.intMagicSpectrum = {h : ℕ | 0 < h ∧ (h : ℤ) ∉ forcedDivisors hT c} := by
  rw [intMagicSpectrum_eq_of_diam_eq_two_mul hT hdiam hc]
  exact treeSpectrumFormula_of_zero (h0.symm ▸ hnmem) h0

/-- In an odd-diameter tree, if `sigmaOdd hT c₁ c₂ k = 0` and `(0 : ℤ) ∉ forcedDivisors hT c₁`,
then `T.intMagicSpectrum = {h : ℕ | 0 < h ∧ (h : ℤ) ∉ forcedDivisors hT c₁}`. -/
theorem intMagicSpectrum_eq_of_sigmaOdd_eq_zero {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) (h0 : sigmaOdd hT c₁ c₂ k = 0)
    (hnmem : (0 : ℤ) ∉ forcedDivisors hT c₁) :
    T.intMagicSpectrum = {h : ℕ | 0 < h ∧ (h : ℤ) ∉ forcedDivisors hT c₁} := by
  rw [intMagicSpectrum_eq_of_diam_eq_two_mul_add_one hT hdiam hc₁ hc₂ hne]
  exact treeSpectrumFormula_of_zero (h0.symm ▸ hnmem) h0

end UnifiedTheoremAndCorollaries

/-! ### 4. Concrete Spectrum Witnesses -/

section ConcreteWitnesses

/-- Case 2 witness (`σ = 0 ∉ C`): on `pathGraph 2` (`diam = 1`), `sigmaOdd = 0`, every edge weight
is `1`, and `intMagicSpectrum = {h : ℕ | 1 < h}`. -/
theorem pathGraph_two_spectrum_witness :
    let T := pathGraph 2
    let hT : T.IsTree := isTree_pathGraph.mpr (by decide)
    sigmaOdd hT (0 : Fin 2) 1 0 = 0 ∧
      (0 : ℤ) ∉ forcedDivisors hT (0 : Fin 2) ∧
      treeSpectrumFormula (sigmaOdd hT (0 : Fin 2) 1 0) (forcedDivisors hT (0 : Fin 2)) =
        {h : ℕ | 1 < h} ∧
      T.intMagicSpectrum = {h : ℕ | 1 < h} := by
  intro T hT
  have hdiam : T.diam = 1 := by simp [T]
  have hrad : T.radius = 1 := hT.radius_eq_of_diam_eq_two_mul_add_one (k := 0) hdiam
  have hc0 : (0 : Fin 2) ∈ T.center := by
    rw [mem_center_iff, hrad, eccent_pathGraph]
    simp
  have hc1 : (1 : Fin 2) ∈ T.center := by
    rw [mem_center_iff, hrad, eccent_pathGraph]
    simp
  have hsig : sigmaOdd hT (0 : Fin 2) 1 0 = 0 := by
    simp [sigmaOdd_def]
  have hf_one : ∀ e : T.edgeSet, forcedLabeling hT (0 : Fin 2) e = 1 := by
    intro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : T.Adj u v := he
      have hu : T.IsPendant u := by
        rw [isPendant_iff]
        fin_cases u <;> decide
      exact forcedLabeling_get_of_isPendant hT 0 hu hadj
  have h0 : (0 : ℤ) ∉ forcedDivisors hT (0 : Fin 2) := by
    rw [mem_forcedDivisors_iff]
    rintro ⟨e, he⟩
    rw [hf_one e, zero_dvd_iff] at he
    omega
  have hform :
      treeSpectrumFormula (sigmaOdd hT (0 : Fin 2) 1 0) (forcedDivisors hT (0 : Fin 2)) =
        {h : ℕ | 1 < h} := by
    rw [treeSpectrumFormula_of_zero (hsig.symm ▸ h0) hsig]
    ext h
    simp only [Set.mem_ofPred_eq, mem_forcedDivisors_iff]
    constructor
    · rintro ⟨hpos, hn⟩
      by_contra hle
      have hh1 : h = 1 := by omega
      subst hh1
      apply hn
      exact ⟨⟨s(0, 1), by simp [T, pathGraph_adj]⟩, by simp [hf_one]⟩
    · rintro hgt
      refine ⟨by omega, ?_⟩
      rintro ⟨e, he⟩
      rw [hf_one e, Int.ofNat_dvd_left] at he
      have hle : h ≤ 1 := Nat.le_of_dvd (by decide) he
      omega
  have hspec : T.intMagicSpectrum = {h : ℕ | 1 < h} := by
    rw [intMagicSpectrum_eq_of_diam_eq_two_mul_add_one hT (k := 0) hdiam hc0 hc1 (by decide)]
    exact hform
  exact ⟨hsig, h0, hform, hspec⟩

/-- Case 1 witness (`σ ∈ C`): on `pathGraph 3` (`diam = 2`, center `1`), `sigmaEven = 1 ∈ C` and
`intMagicSpectrum = ∅`. -/
theorem pathGraph_three_spectrum_witness :
    let T := pathGraph 3
    let hT : T.IsTree := isTree_pathGraph.mpr (by decide)
    sigmaEven T 1 = 1 ∧
      (1 : ℤ) ∈ forcedDivisors hT (1 : Fin 3) ∧
      T.intMagicSpectrum = ∅ := by
  intro T hT
  obtain ⟨hdiam, hrad, hcenter⟩ := pathGraph_three_diam_radius_center
  have hc1 : (1 : Fin 3) ∈ T.center := by simp [T, hcenter]
  have hl0 : (centerLayer T 0).ncard = 1 := by
    rw [centerLayer_zero_of_even hT ⟨1, by omega⟩ hc1, Set.ncard_singleton]
  have hl1 : (centerLayer T 1).ncard = 2 := by
    have hset : centerLayer T 1 = ({0, 2} : Set (Fin 3)) := by
      ext v
      rw [mem_centerLayer_iff, centerDist_eq_dist_of_center_eq_singleton hcenter]
      fin_cases v <;> simp [dist_pathGraph_eq_natDist, Nat.dist]
    rw [hset, Set.ncard_pair (by decide)]
  have hsig : sigmaEven T 1 = 1 := by
    rw [sigmaEven_def, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
    norm_num [hl0, hl1]
  have h1 : (1 : ℤ) ∈ forcedDivisors hT (1 : Fin 3) :=
    one_mem_forcedDivisors_of_nonempty_edgeSet hT 1 ⟨⟨s(0, 1), by simp [T, pathGraph_adj]⟩⟩
  have hspec : T.intMagicSpectrum = ∅ :=
    intMagicSpectrum_eq_empty_of_sigmaEven_mem hT (k := 1) hdiam hc1 (hsig.symm ▸ h1)
  exact ⟨hsig, h1, hspec⟩

/-- Case 3 witness (`σ ∉ C` and `σ ≠ 0`): on `starGraph (0 : Fin 4)` (`diam = 2`, center `0`),
`sigmaEven = 2`, `spectrumDivisors = {2}`, and `intMagicSpectrum = {h : ℕ | 0 < h ∧ 2 ∣ h}`. -/
theorem starGraph_three_spectrum_witness :
    let T := starGraph (0 : Fin 4)
    let hT : T.IsTree := isTree_starGraph (0 : Fin 4)
    sigmaEven T 1 = 2 ∧
      spectrumDivisors (sigmaEven T 1) (forcedDivisors hT (0 : Fin 4)) = {2} ∧
      T.intMagicSpectrum = {h : ℕ | 0 < h ∧ 2 ∣ h} := by
  intro T hT
  have hdist0 : ∀ v : Fin 4, T.dist 0 v = if v = 0 then 0 else 1 := fun v ↦ by
    rw [dist_starGraph]
    split_ifs <;> simp_all
  have hdiam : T.diam = 2 := diam_starGraph_fin (r := 3) (by decide)
  have hrad : T.radius = 1 := hT.radius_eq_of_diam_eq_two_mul (k := 1) hdiam
  have hc0 : (0 : Fin 4) ∈ T.center := by
    rw [mem_center_iff, hrad]
    refine le_antisymm ?_ (hrad ▸ T.radius_le_eccent)
    refine iSup_le fun v ↦ ?_
    rw [edist_starGraph]
    split_ifs with h1 h2
    · simp
    · simp
    · exact absurd (Or.inl rfl) h2
  have hcenter : T.center = ({0} : Set (Fin 4)) :=
    hT.center_eq_singleton_of_diam_eq_two_mul (k := 1) hdiam hc0
  have hl0 : (centerLayer T 0).ncard = 1 := by
    rw [centerLayer_zero_of_even hT ⟨1, by omega⟩ hc0, Set.ncard_singleton]
  have hl1 : (centerLayer T 1).ncard = 3 := by
    have hset : centerLayer T 1 = ({1, 2, 3} : Set (Fin 4)) := by
      ext v
      rw [mem_centerLayer_iff, centerDist_eq_dist_of_center_eq_singleton hcenter,
        SimpleGraph.dist_comm, hdist0 v]
      fin_cases v <;> simp
    rw [hset, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  have hsig : sigmaEven T 1 = 2 := by
    rw [sigmaEven_def, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
    norm_num [hl0, hl1]
  have hf_one : ∀ e : T.edgeSet, forcedLabeling hT (0 : Fin 4) e = 1 := by
    intro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : T.Adj u v := he
      change (forcedLabeling hT (0 : Fin 4)).get u v hadj = 1
      by_cases hu0 : u = 0
      · subst hu0
        have hv0 : v ≠ 0 := hadj.ne.symm
        have hv_p : T.IsPendant v := degree_starGraph_of_ne_center hv0
        rw [EdgeLabeling.get_comm]
        exact forcedLabeling_get_of_isPendant hT 0 hv_p hadj.symm
      · have hu_p : T.IsPendant u := degree_starGraph_of_ne_center hu0
        exact forcedLabeling_get_of_isPendant hT 0 hu_p hadj
  have h2_notMem : (2 : ℤ) ∉ forcedDivisors hT (0 : Fin 4) := by
    rw [mem_forcedDivisors_iff]
    rintro ⟨e, he⟩
    rw [hf_one e] at he
    norm_num at he
  have hD : spectrumDivisors (sigmaEven T 1) (forcedDivisors hT (0 : Fin 4)) = {2} := by
    rw [hsig]
    ext d
    rw [mem_spectrumDivisors_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hd_pos, hd_dvd, hd_notMem⟩
      have hne1 : d ≠ 1 := by
        rintro rfl
        exact hd_notMem
          (one_mem_forcedDivisors_of_nonempty_edgeSet hT 0 ⟨⟨s(0, 1), by simp [T, starGraph_adj]⟩⟩)
      have hd_le : d ≤ 2 := Int.le_of_dvd (by decide) hd_dvd |> Int.ofNat_le.mp
      omega
    · rintro rfl
      exact ⟨by decide, dvd_refl 2, h2_notMem⟩
  have hspec : T.intMagicSpectrum = {h : ℕ | 0 < h ∧ 2 ∣ h} := by
    rw [intMagicSpectrum_eq_of_diam_eq_two_mul hT (k := 1) hdiam hc0,
      treeSpectrumFormula_of_ne (hsig.symm ▸ h2_notMem) (by rw [hsig]; decide), hD]
    ext h
    simp
  exact ⟨hsig, hD, hspec⟩

/-- Odd-diameter vanishing forced-weight witness: on `pathGraph 4` (`diam = 3`),
`forcedLabeling hT 1` vanishes on the central edge `s(1, 2)`, hence `intMagicSpectrum = ∅`. -/
theorem pathGraph_four_spectrum_witness :
    let T := pathGraph 4
    let hT : T.IsTree := isTree_pathGraph.mpr (by decide)
    (forcedLabeling hT (1 : Fin 4)).get 1 2 (by decide) = 0 ∧
      T.intMagicSpectrum = ∅ := by
  intro T hT
  obtain ⟨hdiam, -, hcenter, hadj12⟩ := pathGraph_four_diam_radius_center
  obtain ⟨hl0, hbr1, hbl1⟩ := pathGraph_four_branch_witness
  have hc1 : (1 : Fin 4) ∈ T.center := by simp [T, hcenter]
  have hc2 : (2 : Fin 4) ∈ T.center := by simp [T, hcenter]
  have hbl0 : (branchLayer hT (1 : Fin 4) 0).ncard = 1 := by
    have h10 : (1 : Fin 4) ∈ centerLayer T 0 := centerDist_eq_zero_of_mem_center hc1
    exact ncard_branchLayer_self hT h10
  have hbl1_card : (branchLayer hT (1 : Fin 4) 1).ncard = 1 := by
    rw [hbl1, Set.ncard_singleton]
  have hzero : (forcedLabeling hT (1 : Fin 4)).get 1 2 hadj12 = 0 := by
    rw [forcedLabeling_get_of_mem_center hT 1 hc1 hc2 hadj12, forcedWeight_def,
      show T.diam / 2 = 1 by rw [hdiam]]
    simp only [Nat.sub_zero, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton]
    norm_num [hbl0, hbl1_card]
  have hspec : T.intMagicSpectrum = ∅ :=
    intMagicSpectrum_eq_empty_of_forcedLabeling_eq_zero hT (Or.inr hc1)
      ⟨⟨s(1, 2), hadj12⟩, hzero⟩
  exact ⟨hzero, hspec⟩

/-- Even-diameter vanishing forced-weight witness: on `pathGraph 5` (`diam = 4`),
`forcedLabeling hT 2` vanishes on `s(1, 2)`, hence `intMagicSpectrum = ∅`. -/
theorem pathGraph_five_spectrum_witness :
    let T := pathGraph 5
    let hT : T.IsTree := isTree_pathGraph.mpr (by decide)
    (forcedLabeling hT (2 : Fin 5)).get 1 2 (by decide) = 0 ∧
      T.intMagicSpectrum = ∅ := by
  intro T hT
  have hdiam : T.diam = 4 := by simp [T]
  have hrad : T.radius = 2 := hT.radius_eq_of_diam_eq_two_mul (k := 2) hdiam
  have hc2 : (2 : Fin 5) ∈ T.center := by
    rw [mem_center_iff, hrad, eccent_pathGraph]
    simp
  have hcenter : T.center = ({2} : Set (Fin 5)) :=
    hT.center_eq_singleton_of_diam_eq_two_mul (k := 2) hdiam hc2
  obtain ⟨-, hl1, hbr1, -, -⟩ := pathGraph_five_branchLayer_witness
  have hd1 : centerDist T (1 : Fin 5) = 1 := by
    rw [centerDist_eq_dist_of_center_eq_singleton hcenter]
    simp [T, dist_pathGraph_eq_natDist, Nat.dist]
  have hd2 : centerDist T (2 : Fin 5) = 0 := centerDist_eq_zero_of_mem_center hc2
  have hbl1 : (branchLayer hT (1 : Fin 5) 1).ncard = 1 :=
    ncard_branchLayer_self hT (mem_centerLayer_iff.mpr hd1)
  have hbl2 : (branchLayer hT (1 : Fin 5) 2).ncard = 1 := by
    have hset : branchLayer hT (1 : Fin 5) 2 = ({0} : Set (Fin 5)) := by
      rw [branchLayer_def, hbr1]
      ext v
      rw [Set.mem_inter_iff, mem_centerLayer_iff,
        centerDist_eq_dist_of_center_eq_singleton hcenter]
      fin_cases v <;> simp [T, dist_pathGraph_eq_natDist, Nat.dist]
    rw [hset, Set.ncard_singleton]
  have hadj12 : T.Adj 1 2 := by simp [T, pathGraph_adj]
  have hzero : (forcedLabeling hT (2 : Fin 5)).get 1 2 hadj12 = 0 := by
    rw [forcedLabeling_get_of_centerDist hT 2 hadj12 hd1 (by omega), forcedWeight_def,
      show T.diam / 2 = 2 by rw [hdiam]]
    simp only [show 2 + 1 - 1 = 2 by decide, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    norm_num [hbl1, hbl2]
  have hspec : T.intMagicSpectrum = ∅ :=
    intMagicSpectrum_eq_empty_of_forcedLabeling_eq_zero hT (Or.inl ⟨2, by omega⟩)
      ⟨⟨s(1, 2), hadj12⟩, hzero⟩
  exact ⟨hzero, hspec⟩

end ConcreteWitnesses

end Papers.arxiv_2202_09477
