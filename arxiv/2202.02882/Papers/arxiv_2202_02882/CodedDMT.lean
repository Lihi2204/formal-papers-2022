module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Seifi, Amir K. Khandani, "Diversity
   Multiplexing Trade-off and Selection Gain in Media-Based Modulation", arXiv:2202.02882 (v1),
   https://arxiv.org/abs/2202.02882. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2202_02882.Defs
public import TauCeti.InformationTheory.Coding.Basic
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2202_02882.HypergeomPEP
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# MDS-Coded Error Probability Bounds for Media-Based Modulation

This module formalizes Section 5 of Seifi and Khandani
(`arXiv:2202.02882v1`) through the finite-SNR word error probability upper bounds, establishing
the support-restricted subcode cardinality bound for maximum distance separable (MDS) codes, the
disjoint-subset MBM encoder mapping and its chi-squared pairwise codeword distance law, Gautschi's
Gamma ratio bound, and the coded word error probability upper bounds (see
`Papers/arxiv_2202_02882/CodedDMTAchievability.lean` for the high-SNR DMT asymptotics).

## Main declarations

- `Papers.arxiv_2202_02882.supportRestrictedSubcode` and
  `Papers.arxiv_2202_02882.exactSupportSubcode`: coordinate-support subcodes $\Delta(I)$.
- `Papers.arxiv_2202_02882.mds_supportRestrictedSubcode_card_le`: the MDS subcode bound
  $\lvert \Delta(I) \rvert \le q^{\lvert I \rvert - D + 1}$ for $\lvert I \rvert \ge D$.
- `Papers.arxiv_2202_02882.DisjointMBMEncoder`,
  `Papers.arxiv_2202_02882.encodeCodeword`, and
  `Papers.arxiv_2202_02882.hasLaw_codedPairwiseEnergy_div`: disjoint-subset constellation
  partition encoder and $\chi^2_{n \lvert I \rvert}$ law of normalized pairwise codeword distance.
- `Papers.arxiv_2202_02882.gamma_add_half_div_gamma_add_one_le`: Gautschi's inequality
  $\Gamma(x + 1/2) / \Gamma(x + 1) \le 1 / \sqrt{x}$ for $x > 0$.
- `Papers.arxiv_2202_02882.codedEnsembleMLWordError`,
  `Papers.arxiv_2202_02882.codedWordErrorBound`,
  `Papers.arxiv_2202_02882.codedWordErrorBound_le_pow_two_mul`,
  `Papers.arxiv_2202_02882.codedWordErrorBound_realDim_le_mul_card`, and
  `Papers.arxiv_2202_02882.codedWordErrorBound_realDim_le`: union-bound coded word error
  probability inequalities.

## Source correspondence

- `DMT_arxiv.tex` (`arXiv:2202.02882v1`):
  - Section 1.1 (`Diversity and Multiplexing`, lines 64–68, eq. `(67)`):
    `codedWordErrorBound_realDim_le`.
  - Section 5.1 (`Encoder Mapping`, lines 186–200, eq. `(191)`):
    `DisjointMBMEncoder`, `exists_disjointMBMEncoder`, `encodeCodeword`.
  - Section 5.2 (`Decoder Analysis`, lines 220–316, eqs. `(249)`, `(286)`, `(294)`, `(302)`,
    `(308)`, `(315)`): `supportRestrictedSubcode`, `exactSupportSubcode`,
    `mds_supportRestrictedSubcode_card_le`, `hasLaw_codedPairwiseEnergy_div`,
    `gamma_add_half_div_gamma_add_one_le`, `codedEnsembleMLWordError`,
    `codedWordErrorBound`, `codedWordErrorBound_le_sum_Icc`,
    `codedWordErrorBound_le_geometric_sum`, `codedWordErrorBound_le_geometric_sum_of_two_le_dist`,
    `codedWordErrorBound_le_pow_two_mul`, `codedWordErrorBound_realDim_le_mul_card`,
    `codedWordErrorBound_realDim_le`.

## Formalization Notes

See `README.md#formalization-notes`. In Section 5.2 (lines 296–299), substituting `(142)` omits
the factor `2` bounding `1 + (n*i + 1) / ((n*i + 2) * c) ≤ 2`;
`codedWordErrorBound_le_geometric_sum` keeps the factor `2` in `(302)`, and
`codedWordErrorBound_le_geometric_sum_of_two_le_dist` proves `(302)` literally when `2 ≤ D`.
-/

public section

namespace Papers.arxiv_2202_02882

open scoped NNReal ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

/-! ### Section 5.2: MDS Code Support-Restricted Subcode Bounds -/

/-- The subset of codewords in a linear code `Δ` whose nonzero entries lie inside `I`. -/
def supportRestrictedSubcode {F ι : Type*} [Semiring F]
    (Δ : TauCeti.LinearCode F ι) (I : Finset ι) : Set (ι → F) :=
  {u ∈ (Δ : Set (ι → F)) | ∀ j : ι, j ∉ I → u j = 0}

theorem supportRestrictedSubcode_def {F ι : Type*} [Semiring F]
    (Δ : TauCeti.LinearCode F ι) (I : Finset ι) :
    supportRestrictedSubcode Δ I =
      {u ∈ (Δ : Set (ι → F)) | ∀ j : ι, j ∉ I → u j = 0} := by
  unfold supportRestrictedSubcode; rfl

@[simp]
theorem mem_supportRestrictedSubcode_iff {F ι : Type*} [Semiring F]
    {Δ : TauCeti.LinearCode F ι} {I : Finset ι} {u : ι → F} :
    u ∈ supportRestrictedSubcode Δ I ↔ u ∈ Δ ∧ ∀ j : ι, j ∉ I → u j = 0 := by
  rw [supportRestrictedSubcode_def]; rfl

/-- The subset `Δ(I)` of codewords in `Δ` having nonzero entries precisely on `I` and zeros
outside `I`. -/
def exactSupportSubcode {F ι : Type*} [Semiring F]
    (Δ : TauCeti.LinearCode F ι) (I : Finset ι) : Set (ι → F) :=
  {u ∈ (Δ : Set (ι → F)) | ∀ j : ι, u j ≠ 0 ↔ j ∈ I}

theorem exactSupportSubcode_def {F ι : Type*} [Semiring F]
    (Δ : TauCeti.LinearCode F ι) (I : Finset ι) :
    exactSupportSubcode Δ I = {u ∈ (Δ : Set (ι → F)) | ∀ j : ι, u j ≠ 0 ↔ j ∈ I} := by
  unfold exactSupportSubcode; rfl

@[simp]
theorem mem_exactSupportSubcode_iff {F ι : Type*} [Semiring F]
    {Δ : TauCeti.LinearCode F ι} {I : Finset ι} {u : ι → F} :
    u ∈ exactSupportSubcode Δ I ↔ u ∈ Δ ∧ ∀ j : ι, u j ≠ 0 ↔ j ∈ I := by
  rw [exactSupportSubcode_def]; rfl

theorem exactSupportSubcode_subset_supportRestrictedSubcode {F ι : Type*} [Semiring F]
    (Δ : TauCeti.LinearCode F ι) (I : Finset ι) :
    exactSupportSubcode Δ I ⊆ supportRestrictedSubcode Δ I := fun _ hu ↦
  let hu' := mem_exactSupportSubcode_iff.mp hu
  mem_supportRestrictedSubcode_iff.mpr ⟨hu'.1, fun j hj ↦ not_not.mp (mt (hu'.2 j).mp hj)⟩

/-- No codeword in a linear code `Δ` has exact support `I` when `0 < I.card` and `I.card` is
strictly below the Hamming minimum distance of `Δ`. -/
theorem exactSupportSubcode_eq_empty_of_lt {F ι : Type*} [Semiring F] [DecidableEq F]
    [Fintype ι] (Δ : TauCeti.LinearCode F ι) {I : Finset ι}
    (hpos : 0 < I.card) (hlt : I.card < (Δ : Set (ι → F)).hammingMinDist) :
    exactSupportSubcode Δ I = ∅ := by
  ext u; simp only [mem_exactSupportSubcode_iff, mem_empty_iff_false, iff_false, not_and]
  intro hu hsupp
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
  have hu0 : u ≠ 0 := fun hz ↦ (hsupp j₀).mpr hj₀ (by simp [hz])
  have hnorm : hammingNorm u = I.card := by
    rw [TauCeti.hammingNorm_eq_ncard_support,
      show Function.support u = (I : Set ι) by ext j; simp [hsupp j], Set.ncard_coe_finset]
  have hd_le := Set.hammingMinDist_le_hammingNorm Δ.zero_mem hu hu0; omega

theorem mds_exactSupportSubcode_card_eq_zero_of_lt {F : Type*} [Field F]
    [DecidableEq F] {N : ℕ} (Δ : TauCeti.LinearCode F (Fin N)) {I : Finset (Fin N)}
    (hpos : 0 < I.card) (hlt : I.card < (Δ : Set (Fin N → F)).hammingMinDist) :
    Nat.card (exactSupportSubcode Δ I) = 0 := by
  rw [exactSupportSubcode_eq_empty_of_lt Δ hpos hlt]; simp

private lemma hammingMinDist_pos_of_ne_bot {F ι : Type*} [Semiring F] [Fintype ι] [DecidableEq F]
    {Δ : TauCeti.LinearCode F ι} (hΔ : Δ ≠ ⊥) :
    0 < (Δ : Set (ι → F)).hammingMinDist := by
  rw [Set.hammingMinDist_pos_iff]
  obtain ⟨x, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hΔ
  exact ⟨0, Δ.zero_mem, x, hx.1, hx.2.symm⟩

/-- MDS code support-restricted subcode cardinality bound (equation `(249)`): if `Δ` is an
`(N, K, D)` MDS code over `GF(q)` and `|I| ≥ D`, then at most `q ^ (|I| - D + 1)` codewords in `Δ`
vanish outside `I`. -/
theorem mds_supportRestrictedSubcode_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N : ℕ} {Δ : TauCeti.LinearCode F (Fin N)} (hMDS : TauCeti.IsMDS Δ)
    {I : Finset (Fin N)} (hD : (Δ : Set (Fin N → F)).hammingMinDist ≤ I.card) :
    Nat.card (supportRestrictedSubcode Δ I) ≤
      Fintype.card F ^ (I.card - (Δ : Set (Fin N → F)).hammingMinDist + 1) := by
  set D := (Δ : Set (Fin N → F)).hammingMinDist; set K := Module.finrank F Δ
  have hKD : K + D = N + 1 := by simpa [K, D] using hMDS.finrank_add_hammingMinDist
  have hD_pos : 0 < D := hammingMinDist_pos_of_ne_bot hMDS.ne_bot
  have hI_le_N : I.card ≤ N := by simpa using Finset.card_le_univ I
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq (show I.card - D + 1 ≤ I.card by omega)
  set S : Finset (Fin N) := J ∪ (Finset.univ \ I)
  have hdisj : Disjoint J (Finset.univ \ I) := Finset.disjoint_left.mpr fun _ hj hn ↦
    (Finset.mem_sdiff.mp hn).2 (hJI hj)
  have hSncard : (S : Set (Fin N)).ncard = K := by
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
      Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin,
      hJcard]; omega
  have hInfo := ((TauCeti.isMDS_iff_forall_isInformationSet hMDS.ne_bot).mp hMDS)
    (S : Set (Fin N)) hSncard
  let φ : supportRestrictedSubcode Δ I → (J → F) := fun u j ↦ u.1 j.1
  have hφ_inj : Function.Injective φ := fun u v huv ↦ by
    have hu := mem_supportRestrictedSubcode_iff.mp u.2
    have hv := mem_supportRestrictedSubcode_iff.mp v.2
    have huv_val : (⟨u.1, hu.1⟩ : Δ) = (⟨v.1, hv.1⟩ : Δ) := hInfo.ext fun i ↦ by
      rcases Finset.mem_union.mp i.2 with hiJ | hiC
      · exact congrFun huv ⟨i.1, hiJ⟩
      · have hiNotI : i.1 ∉ I := (Finset.mem_sdiff.mp hiC).2
        change u.1 i.1 = v.1 i.1; rw [hu.2 i.1 hiNotI, hv.2 i.1 hiNotI]
    exact Subtype.ext (congrArg (Subtype.val : Δ → Fin N → F) huv_val)
  exact (Nat.card_le_card_of_injective φ hφ_inj).trans_eq (by simp [hJcard])

theorem mds_exactSupportSubcode_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N : ℕ} {Δ : TauCeti.LinearCode F (Fin N)} (hMDS : TauCeti.IsMDS Δ)
    {I : Finset (Fin N)} (hD : (Δ : Set (Fin N → F)).hammingMinDist ≤ I.card) :
    Nat.card (exactSupportSubcode Δ I) ≤
      Fintype.card F ^ (I.card - (Δ : Set (Fin N → F)).hammingMinDist + 1) :=
  (Nat.card_le_card_of_injective
      (Set.inclusion (exactSupportSubcode_subset_supportRestrictedSubcode Δ I))
      (Set.inclusion_injective _)).trans (mds_supportRestrictedSubcode_card_le hMDS hD)

/-- Exact count of codewords supported precisely on a minimum-weight coordinate set `I` of size
`D`: `|Δ(I)| = q - 1`. -/
theorem mds_exactSupportSubcode_card_eq_sub_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N : ℕ} {Δ : TauCeti.LinearCode F (Fin N)} (hMDS : TauCeti.IsMDS Δ)
    {I : Finset (Fin N)} (hI : I.card = (Δ : Set (Fin N → F)).hammingMinDist) :
    Nat.card (exactSupportSubcode Δ I) = Fintype.card F - 1 := by
  set D := (Δ : Set (Fin N → F)).hammingMinDist; set K := Module.finrank F Δ
  have hKD : K + D = N + 1 := by simpa [K, D] using hMDS.finrank_add_hammingMinDist
  have hD_pos : 0 < D := hammingMinDist_pos_of_ne_bot hMDS.ne_bot
  have hI_le_N : I.card ≤ N := by simpa using Finset.card_le_univ I
  obtain ⟨j₀, hj₀I⟩ := Finset.card_pos.mp (hI.symm ▸ hD_pos)
  set S : Finset (Fin N) := insert j₀ (Finset.univ \ I)
  have hSncard : (S : Set (Fin N)).ncard = K := by
    rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [hj₀I]),
      Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hI]
    omega
  have hInfo := ((TauCeti.isMDS_iff_forall_isInformationSet hMDS.ne_bot).mp hMDS)
    (S : Set (Fin N)) hSncard
  let e : exactSupportSubcode Δ I ≃ {a : F // a ≠ 0} :=
    { toFun := fun u ↦ ⟨u.1 j₀, ((mem_exactSupportSubcode_iff.mp u.2).2 j₀).mpr hj₀I⟩
      invFun := fun a ↦
        let y : (↥(S : Set (Fin N))) → F := fun i ↦ if i.1 = j₀ then a.1 else 0
        let x : Δ := hInfo.equiv.symm y
        ⟨x.1, by
          rw [mem_exactSupportSubcode_iff]
          have hx_j₀ : x.1 j₀ = a.1 := by
            simpa [x, y] using hInfo.equiv_symm_apply y ⟨j₀, Finset.mem_insert_self j₀ _⟩
          have hx_out : ∀ k, k ∉ I → x.1 k = 0 := fun k hkI ↦ by
            have hkS : k ∈ S :=
              Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkI⟩)
            have hkj₀ : k ≠ j₀ := fun h ↦ hkI (h ▸ hj₀I)
            simpa [x, y, hkj₀] using hInfo.equiv_symm_apply y ⟨k, hkS⟩
          have hx0 : x.1 ≠ 0 := fun hz ↦ a.2 (by rw [← hx_j₀, hz]; rfl)
          refine ⟨x.2, fun j ↦ ⟨fun hxj ↦ by_contra fun hjI ↦ hxj (hx_out j hjI), fun hjI ↦ by
            by_contra hxj
            have hsupp : Function.support x.1 ⊆ (I.erase j : Set (Fin N)) := fun k hk ↦
              Finset.mem_coe.mpr (Finset.mem_erase.mpr
                ⟨fun h ↦ hk (h ▸ hxj), by_contra fun hkN ↦ hk (hx_out k hkN)⟩)
            have hnorm_lt : hammingNorm x.1 < D := by
              rw [TauCeti.hammingNorm_eq_ncard_support]
              calc (Function.support x.1).ncard
                  ≤ ((I.erase j : Finset (Fin N)) : Set (Fin N)).ncard :=
                    Set.ncard_le_ncard hsupp (Finset.finite_toSet _)
                _ = I.card - 1 := by rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hjI]
                _ < D := by omega
            have hd_le := Set.hammingMinDist_le_hammingNorm Δ.zero_mem x.2 hx0; omega⟩⟩⟩
      left_inv := fun u ↦ by
        have hu := mem_exactSupportSubcode_iff.mp u.2
        have hu_eq : (hInfo.equiv.symm (fun i : ↥(S : Set (Fin N)) ↦
            if i.1 = j₀ then u.1 j₀ else 0) : Δ) = ⟨u.1, hu.1⟩ := hInfo.ext fun i ↦ by
          change (hInfo.equiv.symm _ : Fin N → F) i.1 = u.1 i.1; rw [hInfo.equiv_symm_apply]
          rcases Finset.mem_insert.mp i.2 with hij₀ | hiC
          · simp [hij₀]
          · have hiNotI : i.1 ∉ I := (Finset.mem_sdiff.mp hiC).2
            simp only [show i.1 ≠ j₀ from fun h ↦ hiNotI (h ▸ hj₀I), ↓reduceIte]
            exact (not_not.mp (mt (hu.2 i.1).mp hiNotI)).symm
        exact Subtype.ext (congrArg (Subtype.val : Δ → Fin N → F) hu_eq)
      right_inv := fun a ↦ Subtype.ext <| by
        simpa using hInfo.equiv_symm_apply
          (fun i : (↥(S : Set (Fin N))) ↦ if i.1 = j₀ then a.1 else 0)
          ⟨j₀, Finset.mem_insert_self j₀ _⟩ }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

/-! ### Section 5.1 & 5.2: Disjoint-Subset Encoder Mapping and Pairwise Energy Law -/

/-- Disjoint-subset MBM encoder mapping `g = (g_0, ..., g_{N-1})` partitioning a constellation of
size `M ≥ N * |F|` into `N` pairwise disjoint subsets of size `|F|` (Section 5.1). -/
structure DisjointMBMEncoder (F : Type*) (N M : ℕ) where
  /-- Coordinatewise constellation index map `g_i : F → Fin M`. -/
  map : Fin N → F → Fin M
  /-- Injectivity of each coordinatewise map `g_i`. -/
  map_injective : ∀ i : Fin N, Function.Injective (map i)
  /-- Pairwise disjointness of constellation index subsets across distinct coordinates. -/
  disjoint_ranges : ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → ∀ a b : F, map i₁ a ≠ map i₂ b

/-- Existence of a disjoint-subset MBM encoder whenever `N * Fintype.card F ≤ M`. -/
theorem exists_disjointMBMEncoder (F : Type*) [Fintype F] {N M : ℕ}
    (hM : N * Fintype.card F ≤ M) : Nonempty (DisjointMBMEncoder F N M) := by
  rcases isEmpty_or_nonempty F with hemp | _
  · exact ⟨⟨fun _ a ↦ hemp.elim a, fun _ a ↦ hemp.elim a, fun _ _ _ a ↦ hemp.elim a⟩⟩
  · let e := Fintype.equivFin F
    refine ⟨⟨fun i a ↦ ⟨i.1 * Fintype.card F + (e a).1, ?_⟩, ?_, ?_⟩⟩
    · have := Nat.mul_le_mul_right (Fintype.card F) i.2; simp only [Nat.succ_mul] at this
      have := (e a).2; omega
    · intro i a b hab; exact e.injective (Fin.ext (by
        have := congrArg Fin.val hab; dsimp at this; omega))
    · intro i₁ i₂ hne_i a b hab
      have hval := congrArg Fin.val hab; dsimp at hval
      have ha := (e a).2; have hb := (e b).2
      rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
      · have := Nat.mul_le_mul_right (Fintype.card F) hlt; simp only [Nat.succ_mul] at this; omega
      · exact hne_i (Fin.ext heq)
      · have := Nat.mul_le_mul_right (Fintype.card F) hgt; simp only [Nat.succ_mul] at this; omega

/-- Encoded MBM constellation sequence `g(u) = (h_{g_0(u_0)}, ..., h_{g_{N-1}(u_{N-1})})`
(equation `(191)`). -/
def encodeCodeword {F : Type*} {N M n : ℕ} (g : DisjointMBMEncoder F N M)
    (h : Fin M → EuclideanSpace ℝ (Fin n)) (u : Fin N → F) :
    Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ h (g.map i (u i))

theorem encodeCodeword_def {F : Type*} {N M n : ℕ} (g : DisjointMBMEncoder F N M)
    (h : Fin M → EuclideanSpace ℝ (Fin n)) (u : Fin N → F) :
    encodeCodeword g h u = fun i ↦ h (g.map i (u i)) := by
  let _ := g.map; unfold encodeCodeword; rfl

@[simp]
theorem encodeCodeword_apply {F : Type*} {N M n : ℕ} (g : DisjointMBMEncoder F N M)
    (h : Fin M → EuclideanSpace ℝ (Fin n)) (u : Fin N → F) (i : Fin N) :
    encodeCodeword g h u i = h (g.map i (u i)) := by rw [encodeCodeword_def g]

/-- Coordinate difference support `I = {i | u_i ≠ u'_i}` of two codewords `u, u' : Fin N → F`. -/
def diffSupport {F : Type*} {N : ℕ} [DecidableEq F] (u u' : Fin N → F) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ u i ≠ u' i

theorem diffSupport_def {F : Type*} {N : ℕ} [DecidableEq F] (u u' : Fin N → F) :
    diffSupport u u' = Finset.univ.filter fun i : Fin N ↦ u i ≠ u' i := by unfold diffSupport; rfl

@[simp]
theorem mem_diffSupport_iff {F : Type*} {N : ℕ} [DecidableEq F] {u u' : Fin N → F} {i : Fin N} :
    i ∈ diffSupport u u' ↔ u i ≠ u' i := by rw [diffSupport_def]; simp

theorem diffSupport_nonempty_of_ne {F : Type*} {N : ℕ} [DecidableEq F] {u u' : Fin N → F}
    (hne : u ≠ u') : (diffSupport u u').Nonempty := by
  by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
  exact hne (funext fun i ↦ by_contra fun hi ↦
    Finset.notMem_empty i (hempty ▸ mem_diffSupport_iff.mpr hi))

/-- Restriction of squared codeword Euclidean distance to the difference support `I`
(equation `(277)`). -/
theorem sum_norm_sq_encodeCodeword_sub_eq {F : Type*} [DecidableEq F] {N M n : ℕ}
    (g : DisjointMBMEncoder F N M) (h : Fin M → EuclideanSpace ℝ (Fin n)) (u u' : Fin N → F) :
    ∑ i : Fin N, ‖encodeCodeword g h u i - encodeCodeword g h u' i‖ ^ 2 =
      ∑ i ∈ diffSupport u u', ‖h (g.map i (u i)) - h (g.map i (u' i))‖ ^ 2 := by
  rw [diffSupport_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [encodeCodeword_apply g h u i, encodeCodeword_apply g h u' i]
  split_ifs with hi
  · rfl
  · push Not at hi; simp [hi]

/-- Under a disjoint-subset encoder `g`, the `2 |I|` constellation indices `g_i(u_i)` and
`g_i(u'_i)` for `i ∈ diffSupport u u'` are pairwise distinct in `Fin M`. -/
theorem disjointMBMEncoder_pair_injective {F : Type*} [DecidableEq F] {N M : ℕ}
    (g : DisjointMBMEncoder F N M) (u u' : Fin N → F) :
    Function.Injective (fun p : diffSupport u u' × Bool ↦
      if p.2 then g.map p.1.1 (u p.1.1) else g.map p.1.1 (u' p.1.1)) := by
  rintro ⟨⟨i₁, hi₁⟩, b₁⟩ ⟨⟨i₂, hi₂⟩, b₂⟩ heq; dsimp only at heq
  by_cases hi : i₁ = i₂
  · subst hi; cases b₁ <;> cases b₂ <;> first | rfl |
      exact absurd (g.map_injective i₁ heq).symm (mem_diffSupport_iff.mp hi₁) |
      exact absurd (g.map_injective i₁ heq) (mem_diffSupport_iff.mp hi₁)
  · cases b₁ <;> cases b₂ <;> exact absurd heq (g.disjoint_ranges i₁ i₂ hi _ _)

private lemma sum_norm_sq_toLp_sub {n : ℕ} (a b : Fin n → ℝ) :
    ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ ^ 2 = ∑ d : Fin n, (a d - b d) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun d _ ↦ by simp [sq_abs]

/-- Under the i.i.d. Rayleigh-fading MBM ensemble `mbmEnsembleMeasure M n snr` (`snr > 0`), the
normalized squared Euclidean distance `‖g(u) - g(u')‖^2 / (2 * snr)` between two codewords `u, u'`
with difference support `I = diffSupport u u'` has a chi-squared distribution with `n * |I|`
degrees of freedom (Section 5.2, line 279). -/
theorem hasLaw_codedPairwiseEnergy_div {F : Type*} [DecidableEq F] {N M n : ℕ}
    (g : DisjointMBMEncoder F N M) (u u' : Fin N → F) {snr : ℝ≥0} (hsnr : 0 < snr) :
    HasLaw
      (fun h : Fin M → Fin n → ℝ ↦
        (∑ i : Fin N,
          ‖WithLp.toLp 2 (h (g.map i (u i))) - WithLp.toLp 2 (h (g.map i (u' i)))‖ ^ 2) /
          (2 * (snr : ℝ)))
      (TauCeti.Probability.chiSquaredMeasure ((n * (diffSupport u u').card : ℕ) : ℝ))
      (mbmEnsembleMeasure M n snr) := by
  set I := diffSupport u u'
  let curryMeas : ((p : (i : Fin M) × Fin n) → ℝ) ≃ᵐ (Fin M → Fin n → ℝ) :=
    MeasurableEquiv.piCurry (fun (_ : Fin M) (_ : Fin n) ↦ ℝ)
  let μProd : Measure ((p : (i : Fin M) × Fin n) → ℝ) :=
    Measure.pi fun _ : (i : Fin M) × Fin n ↦ gaussianReal 0 snr
  have hmp_curry : MeasurePreserving curryMeas μProd (mbmEnsembleMeasure M n snr) := by
    rw [mbmEnsembleMeasure_def, mbmPointMeasure_def]
    exact TauCeti.measurePreserving_piCurry (fun (_ : Fin M) (_ : Fin n) ↦ gaussianReal 0 snr)
  have hcoord_law : ∀ md : (i : Fin M) × Fin n,
      HasLaw (fun w : (p : (i : Fin M) × Fin n) → ℝ ↦ w md) (gaussianReal 0 snr) μProd := fun md ↦
    ⟨(measurable_pi_apply md).aemeasurable, (measurePreserving_eval _ md).map_eq⟩
  have hindep_all : iIndepFun
      (fun (md : (i : Fin M) × Fin n) (w : (p : (i : Fin M) × Fin n) → ℝ) ↦ w md) μProd :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  let block : I × Fin n → Finset ((i : Fin M) × Fin n) := fun p ↦
    {⟨g.map p.1.1 (u p.1.1), p.2⟩, ⟨g.map p.1.1 (u' p.1.1), p.2⟩}
  have hblock_disj : Pairwise fun p₁ p₂ ↦ Disjoint (block p₁) (block p₂) := by
    rintro ⟨⟨i₁, hi₁⟩, d₁⟩ ⟨⟨i₂, hi₂⟩, d₂⟩ hne; rw [Finset.disjoint_left]; intro md h1 h2
    simp only [block, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hd : d₁ = d₂ := by
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;>
        exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
    have hi : i₁ = i₂ := by_contra fun hne_i ↦ by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        exact g.disjoint_ranges i₁ i₂ hne_i _ _ (Sigma.mk.inj_iff.mp (h1.symm.trans h2)).1
    exact hne (Prod.ext (Subtype.ext hi) hd)
  let σ : ℝ := Real.sqrt (2 * (snr : ℝ)); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  let Z : (I × Fin n) → ((p : (i : Fin M) × Fin n) → ℝ) → ℝ := fun p w ↦
    (w ⟨g.map p.1.1 (u p.1.1), p.2⟩ - w ⟨g.map p.1.1 (u' p.1.1), p.2⟩) / σ
  have hindep_Z : iIndepFun Z μProd := by
    have hZ_comp : ∀ p : I × Fin n, Z p = (fun v : block p → ℝ ↦
        (v ⟨⟨g.map p.1.1 (u p.1.1), p.2⟩, by simp [block]⟩ -
         v ⟨⟨g.map p.1.1 (u' p.1.1), p.2⟩, by simp [block]⟩) / σ) ∘
        (fun w (k : block p) ↦ w k.1) := fun _ ↦ rfl
    simpa [funext hZ_comp] using (hindep_all.finsets_comp
      (fun md ↦ (measurable_pi_apply md).aemeasurable) block hblock_disj).comp _ fun _ ↦
        by fun_prop
  have hZ_law : ∀ p : I × Fin n, HasLaw (Z p) (gaussianReal 0 1) μProd := by
    rintro ⟨⟨i, hi⟩, d⟩
    let md₁ : (k : Fin M) × Fin n := ⟨g.map i (u i), d⟩
    let md₂ : (k : Fin M) × Fin n := ⟨g.map i (u' i), d⟩
    have hmd_ne : md₁ ≠ md₂ := fun h ↦
      (mem_diffSupport_iff.mp hi) (g.map_injective i (Sigma.mk.inj_iff.mp h).1)
    have hsub_law : HasLaw (fun w ↦ w md₁ - w md₂) (gaussianReal 0 (snr + snr)) μProd := by
      have hneg : HasLaw (fun w ↦ -(w md₂)) (gaussianReal 0 snr) μProd := by
        simpa using gaussianReal_const_sub (hcoord_law md₂) 0
      have hsum : HasLaw (fun w ↦ w md₁ + -w md₂) (gaussianReal 0 snr ∗ gaussianReal 0 snr) μProd :=
        ((hindep_all.indepFun hmd_ne).comp measurable_id measurable_neg).hasLaw_add
          (hcoord_law md₁) hneg
      rw [ProbabilityTheory.gaussianReal_conv_gaussianReal, add_zero] at hsum
      simpa only [sub_eq_add_neg] using hsum
    have hscale : HasLaw (fun w ↦ σ⁻¹ * (w md₁ - w md₂))
        ((gaussianReal 0 (snr + snr)).map (σ⁻¹ * ·)) μProd :=
      ⟨by fun_prop, by
        change μProd.map ((σ⁻¹ * ·) ∘ fun w ↦ w md₁ - w md₂) = _
        rw [← Measure.map_map (by fun_prop) (by fun_prop), hsub_law.map_eq]⟩
    rw [gaussianReal_map_const_mul] at hscale
    have hv_eq : NNReal.mk (σ⁻¹ ^ 2) (sq_nonneg _) * (snr + snr) = 1 := by
      ext; change σ⁻¹ ^ 2 * ((snr : ℝ) + (snr : ℝ)) = 1
      simp only [σ, inv_pow]; rw [Real.sq_sqrt (by positivity)]
      field_simp [NNReal.coe_ne_zero.mpr hsnr.ne']; ring
    simpa only [Z, div_eq_inv_mul, md₁, md₂, mul_zero, hv_eq] using hscale
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep_Z hZ_law
  rw [show Fintype.card (I × Fin n) = n * I.card by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]] at hsum_law
  let obj : (Fin M → Fin n → ℝ) → ℝ := fun h ↦
    (∑ i : Fin N,
      ‖WithLp.toLp 2 (h (g.map i (u i))) - WithLp.toLp 2 (h (g.map i (u' i)))‖ ^ 2) /
      (2 * (snr : ℝ))
  have hcomp_eq : obj ∘ curryMeas = fun w ↦ ∑ p : I × Fin n, Z p w ^ 2 := by
    ext w; dsimp only [Function.comp_apply, obj]
    have hnorm_sum : ∑ i : Fin N,
        ‖WithLp.toLp 2 (curryMeas w (g.map i (u i))) -
          WithLp.toLp 2 (curryMeas w (g.map i (u' i)))‖ ^ 2 =
        ∑ i ∈ I, ∑ d : Fin n,
          (curryMeas w (g.map i (u i)) d - curryMeas w (g.map i (u' i)) d) ^ 2 := by
      have h1 := sum_norm_sq_encodeCodeword_sub_eq g (fun m ↦ WithLp.toLp 2 (curryMeas w m)) u u'
      simp only [encodeCodeword_apply] at h1; rw [h1]
      exact Finset.sum_congr rfl fun i _ ↦ sum_norm_sq_toLp_sub _ _
    rw [hnorm_sum, Fintype.sum_prod_type]
    conv_rhs =>
      dsimp only [Z]
      rw [Finset.univ_eq_attach, Finset.sum_attach I (fun j : Fin N ↦ ∑ d : Fin n,
        ((w ⟨g.map j (u j), d⟩ - w ⟨g.map j (u' j), d⟩) / σ) ^ 2)]
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [curryMeas, MeasurableEquiv.coe_piCurry, Sigma.curry, div_pow, σ]
    rw [Real.sq_sqrt (by positivity)]
  rw [← hcomp_eq] at hsum_law
  exact ⟨by fun_prop, by
    rw [← hmp_curry.map_eq, Measure.map_map (by fun_prop) curryMeas.measurable]
    exact hsum_law.map_eq⟩

/-- Ensemble expectation of the conditional ML pairwise error probability between distinct
codewords `u ≠ u'` under a disjoint-subset MBM encoder equals `exactPEPIntegral (n * |I|) snr`
(equation `(284)`). -/
theorem codedPairwiseError_ensemble_eq_exactPEPIntegral {F : Type*} [DecidableEq F] {N M n : ℕ}
    (g : DisjointMBMEncoder F N M) {u u' : Fin N → F} (hne : u ≠ u')
    (hn : 1 ≤ n) {snr : ℝ≥0} (hsnr : 0 < snr) :
    ∫ h : Fin M → Fin n → ℝ,
      gaussianQ (Real.sqrt (∑ i : Fin N,
        ‖WithLp.toLp 2 (h (g.map i (u i))) - WithLp.toLp 2 (h (g.map i (u' i)))‖ ^ 2) / 2)
      ∂mbmEnsembleMeasure M n snr =
      exactPEPIntegral (n * (diffSupport u u').card) snr := by
  have hm_pos : 1 ≤ n * (diffSupport u u').card :=
    Nat.mul_pos hn (Finset.card_pos.mpr (diffSupport_nonempty_of_ne hne))
  have hcomp := (hasLaw_codedPairwiseEnergy_div (n := n) g u u' hsnr).integral_comp
    (integrable_gaussianQ_chiSquaredMeasure hm_pos (snr : ℝ)).aestronglyMeasurable
  rw [exactPEPIntegral_eq_integral_chiSquaredMeasure hm_pos (snr : ℝ), ← hcomp]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  dsimp only [Function.comp_apply]; congr 1
  have hsum_nn : 0 ≤ ∑ i : Fin N,
      ‖WithLp.toLp 2 (h (g.map i (u i))) - WithLp.toLp 2 (h (g.map i (u' i)))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have harg : (snr : ℝ) * ((∑ i : Fin N,
      ‖WithLp.toLp 2 (h (g.map i (u i))) - WithLp.toLp 2 (h (g.map i (u' i)))‖ ^ 2) /
      (2 * (snr : ℝ))) / 2 =
      (∑ i : Fin N,
        ‖WithLp.toLp 2 (h (g.map i (u i))) - WithLp.toLp 2 (h (g.map i (u' i)))‖ ^ 2) / 4 := by
    have hsnr_pos : (0 : ℝ) < (snr : ℝ) := hsnr; field_simp [hsnr_pos.ne']; ring
  rw [harg, Real.sqrt_div hsum_nn, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Section 5.2: Gautschi's Gamma Ratio Inequality -/

/-- Gautschi's Gamma ratio inequality (line 304):
$$\frac{\Gamma(x + 1/2)}{\Gamma(x + 1)} \le \frac{1}{\sqrt{x}} \qquad (x > 0).$$ -/
theorem gamma_add_half_div_gamma_add_one_le {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1 / 2) / Real.Gamma (x + 1) ≤ 1 / Real.sqrt x := by
  have hx1 : 0 < x + 1 := by linarith
  have hxh : 0 < x + 1 / 2 := by linarith
  have hlog := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr hx) (mem_Ioi.mpr hx1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + 1) = x + 1 / 2 by simp; ring] at hlog
  simp only [smul_eq_mul, Function.comp_apply] at hlog
  have hgx := Real.Gamma_pos_of_pos hx; have hgx1 := Real.Gamma_pos_of_pos hx1
  have hgxh := Real.Gamma_pos_of_pos hxh; have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hgxh, Real.exp_add, mul_comm (1 / 2 : ℝ), mul_comm (1 / 2 : ℝ),
    Real.exp_mul, Real.exp_mul, Real.exp_log hgx, Real.exp_log hgx1] at hexp
  have hsq : Real.Gamma (x + 1 / 2) ^ 2 ≤ Real.Gamma x * Real.Gamma (x + 1) := by
    calc Real.Gamma (x + 1 / 2) ^ 2
        ≤ (Real.Gamma x ^ (1 / 2 : ℝ) * Real.Gamma (x + 1) ^ (1 / 2 : ℝ)) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hgxh, abs_of_pos (by positivity)]; exact hexp)
      _ = Real.Gamma x * Real.Gamma (x + 1) := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hgx.le, ← Real.rpow_natCast,
            ← Real.rpow_mul hgx1.le]; norm_num
  have hdiv_sq : (Real.Gamma (x + 1 / 2) / Real.Gamma (x + 1)) ^ 2 ≤ (1 / Real.sqrt x) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt hx.le, div_le_div_iff₀ (sq_pos_of_pos hgx1) hx]
    calc Real.Gamma (x + 1 / 2) ^ 2 * x ≤ (Real.Gamma x * Real.Gamma (x + 1)) * x :=
          mul_le_mul_of_nonneg_right hsq hx.le
      _ = (x * Real.Gamma x) * Real.Gamma (x + 1) := by ring
      _ = 1 * Real.Gamma (x + 1) ^ 2 := by rw [← Real.Gamma_add_one hx.ne']; ring
  nlinarith [div_nonneg hgxh.le hgx1.le, one_div_nonneg.mpr (Real.sqrt_nonneg x)]

/-! ### Section 5.2: Union Bound on Coded Word Error Probability -/

/-- Union-bound coded word error probability over all coordinate difference supports `I` with
`D ≤ |I| ≤ N` (equation `(286)`):
$$P_w^{\mathrm{ub}}(\Delta, n, \mathsf{snr}) =
\sum_{\substack{I \subseteq \{0, \dots, N-1\} \\ D \le \lvert I \rvert \le N}}
\lvert \Delta(I) \rvert \, \overline{\phi_{n \lvert I \rvert}(\mathsf{snr})}.$$ -/
noncomputable def codedWordErrorBound {F : Type*} [Semiring F] [DecidableEq F]
    {N : ℕ} (Δ : TauCeti.LinearCode F (Fin N)) (n : ℕ) (snr : ℝ) : ℝ :=
  ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin N) ↦
      (Δ : Set (Fin N → F)).hammingMinDist ≤ I.card),
    (Nat.card (exactSupportSubcode Δ I) : ℝ) * exactPEPIntegral (n * I.card) snr

theorem codedWordErrorBound_def {F : Type*} [Semiring F] [DecidableEq F]
    {N : ℕ} (Δ : TauCeti.LinearCode F (Fin N)) (n : ℕ) (snr : ℝ) :
    codedWordErrorBound Δ n snr =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin N) ↦
          (Δ : Set (Fin N → F)).hammingMinDist ≤ I.card),
        (Nat.card (exactSupportSubcode Δ I) : ℝ) * exactPEPIntegral (n * I.card) snr := by
  unfold codedWordErrorBound; rfl

theorem codedWordErrorBound_nonneg {F : Type*} [Semiring F] [DecidableEq F]
    {N : ℕ} (Δ : TauCeti.LinearCode F (Fin N)) (n : ℕ) (snr : ℝ) :
    0 ≤ codedWordErrorBound Δ n snr := by
  rw [codedWordErrorBound_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (exactPEPIntegral_nonneg _ _)

private lemma measurable_lp_norm_sub {n : ℕ} {α : Type*} [MeasurableSpace α]
    (a b : α → Fin n → ℝ) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x ↦ ‖WithLp.toLp 2 (a x) - WithLp.toLp 2 (b x)‖ := by
  have heq : (fun x ↦ ‖WithLp.toLp 2 (a x) - WithLp.toLp 2 (b x)‖) =
      fun x ↦ Real.sqrt (∑ d : Fin n, (a x d - b x d) ^ 2) := funext fun x ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), sum_norm_sq_toLp_sub]
  rw [heq]
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun d _ ↦
    (((measurable_pi_apply d).comp ha).sub ((measurable_pi_apply d).comp hb)).pow_const 2)

private lemma ae_mbmEnsemble_injective {M n : ℕ} (hn : 1 ≤ n) {snr : ℝ≥0} (hsnr : 0 < snr) :
    ∀ᵐ h ∂(mbmEnsembleMeasure M n snr),
      Function.Injective (fun m : Fin M ↦ WithLp.toLp 2 (h m)) := by
  let d₀ : Fin n := ⟨0, hn⟩
  have hcoord : ∀ m : Fin M, HasLaw (fun h : Fin M → Fin n → ℝ ↦ h m d₀) (gaussianReal 0 snr)
      (mbmEnsembleMeasure M n snr) := fun m ↦
    ⟨((measurable_pi_apply d₀).comp (measurable_pi_apply m)).aemeasurable, by
      rw [mbmEnsembleMeasure_def, mbmPointMeasure_def]
      exact ((measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 snr) d₀).comp
        (measurePreserving_eval
          (fun _ : Fin M ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 snr) m)).map_eq⟩
  have hpair : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ →
      ∀ᵐ h ∂(mbmEnsembleMeasure M n snr), h m₁ d₀ ≠ h m₂ d₀ := fun m₁ m₂ hne ↦ by
    have hindep : IndepFun (fun h : Fin M → Fin n → ℝ ↦ h m₁ d₀)
        (fun h : Fin M → Fin n → ℝ ↦ h m₂ d₀) (mbmEnsembleMeasure M n snr) := by
      rw [mbmEnsembleMeasure_def]
      exact (iIndepFun_pi (μ := fun _ : Fin M ↦ mbmPointMeasure n snr)
        (X := fun (_ : Fin M) (v : Fin n → ℝ) ↦ v d₀)
        (fun _ ↦ (measurable_pi_apply d₀).aemeasurable)).indepFun hne
    have hdiff : HasLaw (fun h : Fin M → Fin n → ℝ ↦ h m₁ d₀ - h m₂ d₀)
        (gaussianReal 0 (snr + snr)) (mbmEnsembleMeasure M n snr) := by
      have hneg : HasLaw (fun h : Fin M → Fin n → ℝ ↦ -(h m₂ d₀)) (gaussianReal 0 snr)
          (mbmEnsembleMeasure M n snr) := by simpa using gaussianReal_const_sub (hcoord m₂) 0
      have hsum : HasLaw (fun h : Fin M → Fin n → ℝ ↦ h m₁ d₀ + -h m₂ d₀)
          (gaussianReal 0 snr ∗ gaussianReal 0 snr) (mbmEnsembleMeasure M n snr) :=
        (hindep.comp measurable_id measurable_neg).hasLaw_add (hcoord m₁) hneg
      rw [ProbabilityTheory.gaussianReal_conv_gaussianReal, add_zero] at hsum
      simpa only [sub_eq_add_neg] using hsum
    have : NullSingletonClass (gaussianReal 0 (snr + snr)) :=
      nullSingletonClass_gaussianReal (by positivity : (snr + snr : ℝ≥0) ≠ 0)
    have hzero : mbmEnsembleMeasure M n snr
        ((fun h : Fin M → Fin n → ℝ ↦ h m₁ d₀ - h m₂ d₀) ⁻¹' {(0 : ℝ)}) = 0 := by
      rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton (0 : ℝ)), hdiff.map_eq]
      exact MeasureTheory.measure_singleton (0 : ℝ)
    exact compl_mem_ae_iff.mpr ((by ext h; simp [sub_eq_zero] :
      {h : Fin M → Fin n → ℝ | h m₁ d₀ = h m₂ d₀} =
        (fun h : Fin M → Fin n → ℝ ↦ h m₁ d₀ - h m₂ d₀) ⁻¹' {(0 : ℝ)}) ▸ hzero)
  have hall : ∀ᵐ h ∂(mbmEnsembleMeasure M n snr),
      ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → h m₁ d₀ ≠ h m₂ d₀ :=
    ae_all_iff.2 fun m₁ ↦ ae_all_iff.2 fun m₂ ↦ by
      by_cases hne : m₁ = m₂
      · exact ae_of_all _ fun _ h ↦ absurd hne h
      · exact (hpair m₁ m₂ hne).mono fun _ h _ ↦ h
  exact hall.mono fun h hh m₁ m₂ hEq ↦ by_contra fun hne ↦
    hh m₁ m₂ hne (congrFun (congrArg WithLp.ofLp hEq) d₀)

/-- Exact conditional AWGN pairwise error probability between distinct block vectors
`x₀ ≠ x₁ : Fin N → EuclideanSpace ℝ (Fin n)`. -/
theorem blockAWGN_pairwiseError_prob {N n : ℕ}
    {x₀ x₁ : Fin N → EuclideanSpace ℝ (Fin n)} (hne : x₀ ≠ x₁) :
    (Measure.pi fun _ : Fin N ↦ awgnMeasure n).real
      {z : Fin N → Fin n → ℝ |
        ∑ i : Fin N, ‖(x₀ i + WithLp.toLp 2 (z i)) - x₁ i‖ ^ 2 ≤
          ∑ i : Fin N, ‖WithLp.toLp 2 (z i)‖ ^ 2} =
      gaussianQ (Real.sqrt (∑ i : Fin N, ‖x₀ i - x₁ i‖ ^ 2) / 2) := by
  let eIdx : ((i : Fin N) × Fin n) ≃ Fin (N * n) :=
    (Equiv.sigmaEquivProd (Fin N) (Fin n)).trans finProdFinEquiv
  let curryMeas := MeasurableEquiv.piCurry (fun (_ : Fin N) (_ : Fin n) ↦ ℝ)
  let flatMeas :=
    curryMeas.symm.trans (MeasurableEquiv.piCongrLeft (fun _ : Fin (N * n) ↦ ℝ) eIdx)
  have hmp_flat : MeasurePreserving flatMeas
      (Measure.pi fun _ : Fin N ↦ awgnMeasure n) (awgnMeasure (N * n)) := by
    have hmp1 : MeasurePreserving curryMeas
        (Measure.pi fun _ : (i : Fin N) × Fin n ↦ gaussianReal 0 1)
        (Measure.pi fun _ : Fin N ↦ awgnMeasure n) := by
      simp only [awgnMeasure_def]
      exact TauCeti.measurePreserving_piCurry (fun (_ : Fin N) (_ : Fin n) ↦ gaussianReal 0 1)
    have hmp2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (N * n) ↦ ℝ) eIdx)
        (Measure.pi fun _ : (i : Fin N) × Fin n ↦ gaussianReal 0 1) (awgnMeasure (N * n)) := by
      rw [awgnMeasure_def]
      exact measurePreserving_piCongrLeft (fun _ : Fin (N * n) ↦ gaussianReal 0 1) eIdx
    exact hmp2.comp hmp1.symm
  let v₀ : EuclideanSpace ℝ (Fin (N * n)) :=
    WithLp.toLp 2 (fun k : Fin (N * n) ↦ (x₀ (eIdx.symm k).1).ofLp (eIdx.symm k).2)
  let v₁ : EuclideanSpace ℝ (Fin (N * n)) :=
    WithLp.toLp 2 (fun k : Fin (N * n) ↦ (x₁ (eIdx.symm k).1).ofLp (eIdx.symm k).2)
  have hv_ne : v₀ ≠ v₁ := fun heq ↦ hne <| funext fun i ↦ PiLp.ext fun d ↦ by
    simpa [v₀, v₁] using congrFun (congrArg WithLp.ofLp heq) (eIdx ⟨i, d⟩)
  have hblock_sq : ∀ a : Fin N → Fin n → ℝ,
      ∑ k : Fin (N * n), (a (eIdx.symm k).1 (eIdx.symm k).2) ^ 2 =
        ∑ i : Fin N, ‖WithLp.toLp 2 (a i)‖ ^ 2 := fun a ↦ by
    rw [Equiv.sum_comp eIdx.symm (fun p : (i : Fin N) × Fin n ↦ (a p.1 p.2) ^ 2),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_congr rfl fun d _ ↦ by simp [Real.norm_eq_abs, sq_abs]).symm
  have hv_norm_sq : ‖v₀ - v₁‖ ^ 2 = ∑ i : Fin N, ‖x₀ i - x₁ i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, v₀, v₁]
    rw [hblock_sq (fun i d ↦ (x₀ i).ofLp d - (x₁ i).ofLp d)]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1
  have hpre : flatMeas ⁻¹'
      {w : Fin (N * n) → ℝ | mlPairwiseErrorEvent v₀ v₁ (v₀ + WithLp.toLp 2 w)} =
      {z : Fin N → Fin n → ℝ |
        ∑ i : Fin N, ‖(x₀ i + WithLp.toLp 2 (z i)) - x₁ i‖ ^ 2 ≤
          ∑ i : Fin N, ‖WithLp.toLp 2 (z i)‖ ^ 2} := by
    ext z; simp only [mem_preimage, mem_ofPred_eq, mlPairwiseErrorEvent_def]
    have hflat_apply : ∀ k : Fin (N * n), flatMeas z k = z (eIdx.symm k).1 (eIdx.symm k).2 :=
      fun k ↦ by
        simp only [flatMeas, curryMeas, MeasurableEquiv.coe_trans, Function.comp_apply,
          MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.coe_piCurry_symm]
        rw [Equiv.piCongrLeft_apply_eq_cast]; simp [Sigma.uncurry]
    have hlhs : ‖(v₀ + WithLp.toLp 2 (flatMeas z)) - v₁‖ ^ 2 =
        ∑ i : Fin N, ‖(x₀ i + WithLp.toLp 2 (z i)) - x₁ i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.add_apply, v₀, v₁, hflat_apply]
      rw [hblock_sq (fun i d ↦ ((x₀ i).ofLp d + z i d) - (x₁ i).ofLp d)]
      exact Finset.sum_congr rfl fun i _ ↦ by congr 1
    have hrhs : ‖(v₀ + WithLp.toLp 2 (flatMeas z)) - v₀‖ ^ 2 =
        ∑ i : Fin N, ‖WithLp.toLp 2 (z i)‖ ^ 2 := by
      rw [add_sub_cancel_left, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, hflat_apply]; exact hblock_sq z
    rw [hlhs, hrhs]
  have hmeas_ev : MeasurableSet
      {w : Fin (N * n) → ℝ | mlPairwiseErrorEvent v₀ v₁ (v₀ + WithLp.toLp 2 w)} := by
    simp only [mlPairwiseErrorEvent_def]
    refine measurableSet_le ?_ ?_
    · rw [show (fun w : Fin (N * n) → ℝ ↦ ‖(v₀ + WithLp.toLp 2 w) - v₁‖ ^ 2) =
          fun w ↦ ∑ k : Fin (N * n), ((v₀.ofLp k + w k) - v₁.ofLp k) ^ 2 by
        ext w; rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [sq_abs]]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_const.add (measurable_pi_apply k)).sub measurable_const).pow_const 2
    · rw [show (fun w : Fin (N * n) → ℝ ↦ ‖(v₀ + WithLp.toLp 2 w) - v₀‖ ^ 2) =
          fun w ↦ ∑ k : Fin (N * n), (w k) ^ 2 by
        ext w; rw [add_sub_cancel_left, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [sq_abs]]
      exact Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).pow_const 2
  rw [← hpre, hmp_flat.measureReal_preimage hmeas_ev.nullMeasurableSet,
    awgn_mlPairwiseError_prob hv_ne, ← Real.sqrt_sq (norm_nonneg (v₀ - v₁)), hv_norm_sq]

/-- Ensemble-averaged ML codeword decoding error probability given transmitted codeword `u ∈ Δ`
under a disjoint-subset MBM encoder `g` and `n` real receiver dimensions. -/
noncomputable def codedEnsembleMLWordError {F : Type*} [Semiring F] {N M : ℕ}
    (Δ : TauCeti.LinearCode F (Fin N)) (g : DisjointMBMEncoder F N M)
    (n : ℕ) (snr : ℝ≥0) (u : Fin N → F) : ℝ :=
  ∫ h : Fin M → Fin n → ℝ,
    (Measure.pi fun _ : Fin N ↦ awgnMeasure n).real
      {z : Fin N → Fin n → ℝ | ∃ u' ∈ Δ, u' ≠ u ∧
        ∑ i : Fin N,
          ‖(encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u i + WithLp.toLp 2 (z i)) -
            encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u' i‖ ^ 2 ≤
          ∑ i : Fin N, ‖WithLp.toLp 2 (z i)‖ ^ 2}
    ∂mbmEnsembleMeasure M n snr

theorem codedEnsembleMLWordError_def {F : Type*} [Semiring F] {N M : ℕ}
    (Δ : TauCeti.LinearCode F (Fin N)) (g : DisjointMBMEncoder F N M)
    (n : ℕ) (snr : ℝ≥0) (u : Fin N → F) :
    codedEnsembleMLWordError Δ g n snr u =
      ∫ h : Fin M → Fin n → ℝ,
        (Measure.pi fun _ : Fin N ↦ awgnMeasure n).real
          {z : Fin N → Fin n → ℝ | ∃ u' ∈ Δ, u' ≠ u ∧
            ∑ i : Fin N,
              ‖(encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u i + WithLp.toLp 2 (z i)) -
                encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u' i‖ ^ 2 ≤
              ∑ i : Fin N, ‖WithLp.toLp 2 (z i)‖ ^ 2}
        ∂mbmEnsembleMeasure M n snr := by
  let _ := g.map; unfold codedEnsembleMLWordError; rfl

/-- Ensemble ML codeword decoding error probability bound (equation `(286)`): for any linear
code `Δ ≠ ⊥` over a finite field `F`, any disjoint-subset MBM encoder `g`, and any transmitted
codeword `u ∈ Δ`, the ensemble-averaged ML codeword error probability is bounded above by
`codedWordErrorBound Δ n snr`. -/
theorem codedEnsemble_mlWordError_prob_le {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {N M n : ℕ} (hn : 1 ≤ n) {Δ : TauCeti.LinearCode F (Fin N)} (hΔ : Δ ≠ ⊥)
    (g : DisjointMBMEncoder F N M) {snr : ℝ≥0} (hsnr : 0 < snr)
    {u : Fin N → F} (hu : u ∈ Δ) :
    codedEnsembleMLWordError Δ g n snr u ≤ codedWordErrorBound Δ n snr := by
  rw [codedEnsembleMLWordError_def]
  classical
  let instFintype : Fintype F := Fintype.ofFinite F
  set D := (Δ : Set (Fin N → F)).hammingMinDist
  have hD_pos : 0 < D := hammingMinDist_pos_of_ne_bot hΔ
  let errCodewords : Finset (Fin N → F) := (Set.toFinset (Δ : Set (Fin N → F))).erase u
  let qPair : (Fin N → F) → (Fin M → Fin n → ℝ) → ℝ := fun u' h ↦
    gaussianQ (Real.sqrt (∑ i : Fin N,
      ‖WithLp.toLp 2 (h (g.map i (u i))) - WithLp.toLp 2 (h (g.map i (u' i)))‖ ^ 2) / 2)
  let pairEv : (Fin N → F) → (Fin M → Fin n → ℝ) → Set (Fin N → Fin n → ℝ) := fun u' h ↦
    {z : Fin N → Fin n → ℝ |
      ∑ i : Fin N, ‖(encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u i + WithLp.toLp 2 (z i)) -
        encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u' i‖ ^ 2 ≤
        ∑ i : Fin N, ‖WithLp.toLp 2 (z i)‖ ^ 2}
  let unionEv : (Fin M → Fin n → ℝ) → Set (Fin N → Fin n → ℝ) := fun h ↦
    {z : Fin N → Fin n → ℝ | ∃ u' ∈ Δ, u' ≠ u ∧ z ∈ pairEv u' h}
  have hunion_eq : ∀ h, unionEv h = ⋃ u' ∈ errCodewords, pairEv u' h := fun h ↦ by
    ext z; simp only [unionEv, mem_ofPred_eq, mem_iUnion, errCodewords, Finset.mem_erase,
      Set.mem_toFinset, SetLike.mem_coe]
    exact ⟨fun ⟨u', h1, h2, h3⟩ ↦ ⟨u', ⟨h2, h1⟩, h3⟩, fun ⟨u', ⟨h2, h1⟩, h3⟩ ↦ ⟨u', h1, h2, h3⟩⟩
  have hcond_bound : ∀ᵐ h ∂(mbmEnsembleMeasure M n snr),
      (Measure.pi fun _ : Fin N ↦ awgnMeasure n).real (unionEv h) ≤
        ∑ u' ∈ errCodewords, qPair u' h := by
    refine (ae_mbmEnsemble_injective (M := M) hn hsnr).mono fun h hinj ↦ ?_
    rw [hunion_eq h]
    refine (measureReal_biUnion_finset_le errCodewords _).trans (Finset.sum_le_sum fun u' hu' ↦ ?_)
    have henc_ne : encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u ≠
        encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u' := fun heq ↦
      (Finset.mem_erase.mp hu').1 <| funext fun i ↦
        (g.map_injective i (hinj (by simpa using congrFun heq i))).symm
    rw [blockAWGN_pairwiseError_prob henc_ne]; simp only [qPair, encodeCodeword_apply, le_rfl]
  have hint_rhs_u' : ∀ u' ∈ errCodewords,
      Integrable (qPair u') (mbmEnsembleMeasure M n snr) := fun u' _ ↦
    Integrable.of_bound ((continuous_gaussianQ.measurable.comp
      ((Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_lp_norm_sub (fun h : Fin M → Fin n → ℝ ↦ h (g.map i (u i)))
          (fun h : Fin M → Fin n → ℝ ↦ h (g.map i (u' i)))
          (measurable_pi_apply _) (measurable_pi_apply _)).pow_const 2)).div_const
      2)).aestronglyMeasurable) 1
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (gaussianQ_nonneg _)]; exact (gaussianQ_lt_one _).le)
  have hint_lhs : Integrable
      (fun h : Fin M → Fin n → ℝ ↦ (Measure.pi fun _ : Fin N ↦ awgnMeasure n).real (unionEv h))
      (mbmEnsembleMeasure M n snr) := by
    refine Integrable.of_bound ?_ 1
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hmeas_set : MeasurableSet
        {p : (Fin M → Fin n → ℝ) × (Fin N → Fin n → ℝ) | p.2 ∈ unionEv p.1} := by
      rw [show {p : (Fin M → Fin n → ℝ) × (Fin N → Fin n → ℝ) | p.2 ∈ unionEv p.1} =
          ⋃ u' ∈ errCodewords, {p | p.2 ∈ pairEv u' p.1} by
        ext p; simp [mem_ofPred_eq, hunion_eq p.1, mem_iUnion]]
      refine Finset.measurableSet_biUnion errCodewords fun u' _ ↦ measurableSet_le
        (Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_lp_norm_sub
          (fun p : (Fin M → Fin n → ℝ) × (Fin N → Fin n → ℝ) ↦ p.1 (g.map i (u i)) + p.2 i)
          (fun p : (Fin M → Fin n → ℝ) × (Fin N → Fin n → ℝ) ↦ p.1 (g.map i (u' i)))
          (by fun_prop) (by fun_prop)).pow_const 2)
        (Finset.measurable_sum Finset.univ fun i _ ↦ by
          simpa using (measurable_lp_norm_sub
            (fun p : (Fin M → Fin n → ℝ) × (Fin N → Fin n → ℝ) ↦ p.2 i)
            (fun _ : (Fin M → Fin n → ℝ) × (Fin N → Fin n → ℝ) ↦ (0 : Fin n → ℝ))
            (by fun_prop) measurable_const).pow_const 2)
    exact (measurable_measure_prodMk_left hmeas_set).ennreal_toReal.aestronglyMeasurable
  calc ∫ h : Fin M → Fin n → ℝ,
        (Measure.pi fun _ : Fin N ↦ awgnMeasure n).real (unionEv h) ∂mbmEnsembleMeasure M n snr
      ≤ ∫ h : Fin M → Fin n → ℝ, ∑ u' ∈ errCodewords, qPair u' h ∂mbmEnsembleMeasure M n snr :=
        integral_mono_ae hint_lhs (MeasureTheory.integrable_finsetSum errCodewords hint_rhs_u')
          hcond_bound
    _ = ∑ u' ∈ errCodewords, ∫ h : Fin M → Fin n → ℝ, qPair u' h ∂mbmEnsembleMeasure M n snr :=
        MeasureTheory.integral_finsetSum errCodewords hint_rhs_u'
    _ = ∑ u' ∈ errCodewords, exactPEPIntegral (n * (diffSupport u u').card) snr :=
        Finset.sum_congr rfl fun u' hu' ↦
          codedPairwiseError_ensemble_eq_exactPEPIntegral g (Finset.mem_erase.mp hu').1.symm hn hsnr
    _ = codedWordErrorBound Δ n snr := by
        rw [codedWordErrorBound_def]
        let suppSet := Finset.univ.filter fun I : Finset (Fin N) ↦ D ≤ I.card
        have hmaps : ∀ u' ∈ errCodewords, diffSupport u u' ∈ suppSet := fun u' hu' ↦ by
          obtain ⟨hu'ne, hu'Δ⟩ := Finset.mem_erase.mp hu'
          rw [Set.mem_toFinset, SetLike.mem_coe] at hu'Δ
          have hnorm : hammingNorm (u' - u) = (diffSupport u u').card := by
            rw [TauCeti.hammingNorm_eq_ncard_support,
              show Function.support (u' - u) = (diffSupport u u' : Set (Fin N)) by
                ext j; simp [sub_ne_zero, ne_comm], Set.ncard_coe_finset]
          have hd_le := Set.hammingMinDist_le_hammingNorm Δ.zero_mem
            (Δ.sub_mem hu'Δ hu) (sub_ne_zero.mpr hu'ne)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun I hI ↦ ?_
        have hID : D ≤ I.card := (Finset.mem_filter.mp hI).2
        let fiber := errCodewords.filter fun u' ↦ diffSupport u u' = I
        rw [Finset.sum_congr rfl (fun u' hu' ↦ by rw [(Finset.mem_filter.mp hu').2]),
          Finset.sum_const, nsmul_eq_mul]; congr 1
        let φ : exactSupportSubcode Δ I → fiber := fun v ↦ ⟨u + v.1, by
          have hv := mem_exactSupportSubcode_iff.mp v.2
          have hv_ne : v.1 ≠ 0 := fun h0 ↦ by
            obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le hD_pos hID)
            exact (hv.2 j₀).mpr hj₀ (by simp [h0])
          rw [Finset.mem_filter, Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe]
          refine ⟨⟨add_ne_left.mpr hv_ne, Δ.add_mem hu hv.1⟩, ?_⟩
          ext j; rw [mem_diffSupport_iff, Pi.add_apply]
          exact (⟨fun h h0 ↦ h (by simp [h0]), fun hv0 heq ↦ hv0 <|
            add_left_cancel (show u j + v.1 j = u j + 0 by simpa using heq.symm)⟩ :
              u j ≠ u j + v.1 j ↔ v.1 j ≠ 0).trans (hv.2 j)⟩
        have hφ_bij : Function.Bijective φ :=
          ⟨fun _ _ hEq ↦ Subtype.ext (add_left_cancel (congrArg Subtype.val hEq)), fun w ↦ by
            obtain ⟨hw_err, hw_supp⟩ := Finset.mem_filter.mp w.2
            obtain ⟨_, hw_Δ⟩ := Finset.mem_erase.mp hw_err
            rw [Set.mem_toFinset, SetLike.mem_coe] at hw_Δ
            refine ⟨⟨w.1 - u, mem_exactSupportSubcode_iff.mpr ⟨Δ.sub_mem hw_Δ hu, fun j ↦ by
              rw [← hw_supp, mem_diffSupport_iff, Pi.sub_apply, sub_ne_zero, ne_comm]⟩⟩,
              Subtype.ext (add_sub_cancel u w.1)⟩⟩
        rw [Nat.card_congr (Equiv.ofBijective φ hφ_bij), Nat.card_eq_fintype_card,
          Fintype.card_coe]

/-! ### Section 5.2: MDS Code Word Error Probability Upper Bounds -/

private lemma exactPEPIntegral_le_two_div_sqrt_two_pi_mul {m : ℕ} (hm : 1 ≤ m)
    {snr : ℝ} (hc : 1 ≤ halfSnr snr) :
    exactPEPIntegral m snr ≤
      (2 / Real.sqrt (2 * Real.pi * m)) * (1 + halfSnr snr) ^ (-(m : ℝ) / 2) := by
  set c := halfSnr snr; have hc_eq : c = snr / 2 := halfSnr_def snr
  have hsnr_pos : 0 < snr := by linarith
  have hc1 : 0 < 1 + c := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hgam := gamma_add_half_div_gamma_add_one_le (x := (m : ℝ) / 2) (by positivity)
  rw [show (m : ℝ) / 2 + 1 / 2 = ((m : ℝ) + 1) / 2 by ring,
    show (m : ℝ) / 2 + 1 = ((m : ℝ) + 2) / 2 by ring] at hgam
  have hpref : Real.Gamma (((m : ℝ) + 1) / 2) /
      (2 * Real.sqrt Real.pi * Real.Gamma (((m : ℝ) + 2) / 2)) ≤
      1 / Real.sqrt (2 * Real.pi * m) := by
    refine (show Real.Gamma (((m : ℝ) + 1) / 2) /
        (2 * Real.sqrt Real.pi * Real.Gamma (((m : ℝ) + 2) / 2)) ≤
        (1 / Real.sqrt ((m : ℝ) / 2)) / (2 * Real.sqrt Real.pi) by
      rw [show Real.Gamma (((m : ℝ) + 1) / 2) /
          (2 * Real.sqrt Real.pi * Real.Gamma (((m : ℝ) + 2) / 2)) =
          (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 2) / 2)) /
            (2 * Real.sqrt Real.pi) by ring]
      exact div_le_div_of_nonneg_right hgam (by positivity)).trans_eq ?_
    rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      Real.sqrt_mul zero_le_two Real.pi]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr hm_pos).ne']; rw [Real.sq_sqrt zero_le_two]
  have hbr : 1 + ((m : ℝ) + 1) / (((m : ℝ) + 2) * c) ≤ 2 := by
    have : ((m : ℝ) + 1) / (((m : ℝ) + 2) * c) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have htight := exactPEPIntegral_le_pepTightUpperBound hm hsnr_pos
  rw [pepTightUpperBound_def] at htight
  calc exactPEPIntegral m snr
      ≤ (Real.Gamma (((m : ℝ) + 1) / 2) /
          (2 * Real.sqrt Real.pi * Real.Gamma (((m : ℝ) + 2) / 2))) *
          (1 + c) ^ (-(m : ℝ) / 2) * (1 + ((m : ℝ) + 1) / (((m : ℝ) + 2) * c)) := htight
    _ ≤ (1 / Real.sqrt (2 * Real.pi * m)) * (1 + c) ^ (-(m : ℝ) / 2) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpref (Real.rpow_nonneg hc1.le _)) hbr
          (by positivity) (by positivity)
    _ = (2 / Real.sqrt (2 * Real.pi * m)) * (1 + c) ^ (-(m : ℝ) / 2) := by ring

private lemma exactPEPIntegral_le_sqrt_div_sqrt {m : ℕ} (hm : 1 ≤ m) {snr : ℝ} (hsnr : 0 < snr) :
    exactPEPIntegral m snr ≤
      (Real.sqrt (1 + halfSnr snr) / Real.sqrt (2 * Real.pi * halfSnr snr * m)) *
        (1 + halfSnr snr) ^ (-(m : ℝ) / 2) := by
  set c := halfSnr snr; have hc_eq : c = snr / 2 := halfSnr_def snr
  have hc_pos : 0 < c := by linarith
  have hc1 : 0 < 1 + c := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha : (0 : ℝ) < ((m : ℝ) + 1) / 2 := by positivity
  have hb : (0 : ℝ) < ((m : ℝ) + 2) / 2 := by positivity
  have hhyp := (one_le_ordinaryHypergeometric_one_and_le ha (by linarith : ((m : ℝ) + 1) / 2 ≤
    ((m : ℝ) + 2) / 2) (div_nonneg zero_le_one hc1.le) (by rw [div_lt_one hc1]; linarith)).2
  have hhyp_le : ordinaryHypergeometric (1 : ℝ) (((m : ℝ) + 1) / 2) (((m : ℝ) + 2) / 2)
      (1 / (1 + c)) ≤ (1 + c) / c := by
    refine hhyp.trans ?_
    rw [show 1 + (((m : ℝ) + 1) / 2 / (((m : ℝ) + 2) / 2)) *
        (1 / (1 + c) / (1 - 1 / (1 + c))) = 1 + ((m : ℝ) + 1) / (((m : ℝ) + 2) * c) by
      have hn2 : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hc_pos.ne', hc1.ne', hn2]; ring]
    have hdiv : ((m : ℝ) + 1) / (((m : ℝ) + 2) * c) ≤ 1 / c := by
      rw [div_le_div_iff₀ (by positivity) hc_pos]; nlinarith
    calc 1 + ((m : ℝ) + 1) / (((m : ℝ) + 2) * c) ≤ 1 + 1 / c := by linarith
      _ = (1 + c) / c := by field_simp [hc_pos.ne']; ring
  have hgam := gamma_add_half_div_gamma_add_one_le (x := (m : ℝ) / 2) (by positivity)
  rw [show (m : ℝ) / 2 + 1 / 2 = ((m : ℝ) + 1) / 2 by ring,
    show (m : ℝ) / 2 + 1 = ((m : ℝ) + 2) / 2 by ring] at hgam
  rw [exactPEPIntegral_eq_exactPEPHypergeom hm hsnr, exactPEPHypergeom_def]
  have hpref_nn : 0 ≤ (Real.sqrt (c / Real.pi) * Real.Gamma (((m : ℝ) + 1) / 2)) /
      (2 * (1 + c) ^ (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 2) / 2)) := by
    have := Real.Gamma_pos_of_pos ha; have := Real.Gamma_pos_of_pos hb; positivity
  refine (mul_le_mul_of_nonneg_left hhyp_le hpref_nn).trans ?_
  have hrpow_split :
      (1 + c) ^ (((m : ℝ) + 1) / 2) = Real.sqrt (1 + c) * (1 + c) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc1]; congr 1; ring
  have hsqrt_1c : Real.sqrt (1 + c) ≠ 0 := (Real.sqrt_pos.mpr hc1).ne'
  rw [show (Real.sqrt (c / Real.pi) * Real.Gamma (((m : ℝ) + 1) / 2)) /
      (2 * (1 + c) ^ (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 2) / 2)) * ((1 + c) / c) =
      ((Real.sqrt (c / Real.pi) * ((1 + c) / c)) / (2 * Real.sqrt (1 + c))) *
        (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 2) / 2)) *
        (1 + c) ^ (-(m : ℝ) / 2) by
    rw [hrpow_split, neg_div, Real.rpow_neg hc1.le]
    field_simp [hc_pos.ne', hsqrt_1c, (Real.rpow_pos_of_pos hc1 _).ne',
      (Real.Gamma_pos_of_pos hb).ne']]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgam (by positivity))
    (Real.rpow_nonneg hc1.le _)).trans_eq ?_
  rw [Real.sqrt_div hc_pos.le, Real.sqrt_div hm_pos.le,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * c) m,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) c, Real.sqrt_mul zero_le_two Real.pi]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr hc_pos).ne', hsqrt_1c, (Real.sqrt_pos.mpr hm_pos).ne']
  rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hc_pos.le, Real.sq_sqrt hc1.le]; ring

/-- MDS coded word error probability bound grouped by coordinate support size `i = |I|`
(equation `(294)`):
$$P_w^{\mathrm{ub}}(\Delta, n, \mathsf{snr}) \le
\sum_{i = D}^{N} \binom{N}{i} q^{i - D + 1}\, \overline{\phi_{n i}(\mathsf{snr})}.$$ -/
theorem codedWordErrorBound_le_sum_Icc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N : ℕ} {Δ : TauCeti.LinearCode F (Fin N)} (hMDS : TauCeti.IsMDS Δ) (n : ℕ) (snr : ℝ) :
    codedWordErrorBound Δ n snr ≤
      ∑ i ∈ Finset.Icc (Δ : Set (Fin N → F)).hammingMinDist N,
        (N.choose i : ℝ) *
          (Fintype.card F : ℝ) ^ (i - (Δ : Set (Fin N → F)).hammingMinDist + 1) *
          exactPEPIntegral (n * i) snr := by
  set D := (Δ : Set (Fin N → F)).hammingMinDist
  let suppSet := Finset.univ.filter fun I : Finset (Fin N) ↦ D ≤ I.card
  have hmaps : ∀ I ∈ suppSet, I.card ∈ Finset.Icc D N := fun I hI ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hI).2, by simpa using Finset.card_le_univ I⟩
  rw [codedWordErrorBound_def]
  refine (Finset.sum_le_sum fun I hI ↦ mul_le_mul_of_nonneg_right (show
      (Nat.card (exactSupportSubcode Δ I) : ℝ) ≤ (Fintype.card F : ℝ) ^ (I.card - D + 1) by
      exact_mod_cast mds_exactSupportSubcode_card_le hMDS (Finset.mem_filter.mp hI).2)
    (exactPEPIntegral_nonneg _ _)).trans_eq ?_
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfib_eq : suppSet.filter (fun I : Finset (Fin N) ↦ I.card = i) =
      Finset.powersetCard i Finset.univ := by
    ext I; simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ h.2, fun hcard ↦ ⟨hcard ▸ (Finset.mem_Icc.mp hi).1, hcard⟩⟩
  rw [hfib_eq, Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_powersetCard.mp hI).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

private lemma codedWordErrorBound_le_mul_geometric_sum
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N : ℕ} {Δ : TauCeti.LinearCode F (Fin N)} (hMDS : TauCeti.IsMDS Δ)
    {n : ℕ} {snr C : ℝ} (hc1 : 0 < 1 + halfSnr snr)
    (hpep : ∀ i ∈ Finset.Icc (Δ : Set (Fin N → F)).hammingMinDist N,
      exactPEPIntegral (n * i) snr ≤
        C * (1 + halfSnr snr) ^ (-((n * i : ℕ) : ℝ) / 2)) :
    codedWordErrorBound Δ n snr ≤
      (C * (Fintype.card F : ℝ) ^ (-(((Δ : Set (Fin N → F)).hammingMinDist : ℤ) - 1))) *
        ∑ i ∈ Finset.Icc (Δ : Set (Fin N → F)).hammingMinDist N,
          (N.choose i : ℝ) *
            ((Fintype.card F : ℝ) * (1 + halfSnr snr) ^ (-(n : ℝ) / 2)) ^ i := by
  set D := (Δ : Set (Fin N → F)).hammingMinDist; set c := halfSnr snr
  set q : ℝ := (Fintype.card F : ℝ)
  have hD_pos : 1 ≤ D := Nat.succ_le_iff.mpr (hammingMinDist_pos_of_ne_bot hMDS.ne_bot)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  refine (codedWordErrorBound_le_sum_Icc hMDS n snr).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
  have hiD : D ≤ i := (Finset.mem_Icc.mp hi).1
  have hq_split : q ^ (i - D + 1) = q ^ (-((D : ℤ) - 1)) * q ^ i := by
    rw [← zpow_natCast q (i - D + 1), ← zpow_natCast q i, ← zpow_add₀ hq_pos.ne']; congr 1; omega
  have hc_pow : (1 + c) ^ (-((n * i : ℕ) : ℝ) / 2) = ((1 + c) ^ (-(n : ℝ) / 2)) ^ i := by
    rw [← Real.rpow_natCast ((1 + c) ^ (-(n : ℝ) / 2)) i, ← Real.rpow_mul hc1.le]
    congr 1; push_cast; ring
  exact (mul_le_mul_of_nonneg_left (hpep i hi) (by positivity)).trans_eq
    (by rw [hq_split, hc_pow, mul_pow]; ring)

/-- Geometric-sum upper bound on the MDS coded word error probability for `1 ≤ n` and
`1 ≤ halfSnr snr` (equation `(302)` with the factor `2` bounding
`1 + (n i + 1) / ((n i + 2) c) ≤ 2`). -/
theorem codedWordErrorBound_le_geometric_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N : ℕ} {Δ : TauCeti.LinearCode F (Fin N)} (hMDS : TauCeti.IsMDS Δ)
    {n : ℕ} (hn : 1 ≤ n) {snr : ℝ} (hc : 1 ≤ halfSnr snr) :
    codedWordErrorBound Δ n snr ≤
      (2 * (Fintype.card F : ℝ) ^ (-(((Δ : Set (Fin N → F)).hammingMinDist : ℤ) - 1)) /
          Real.sqrt (2 * Real.pi * n)) *
        ∑ i ∈ Finset.Icc (Δ : Set (Fin N → F)).hammingMinDist N,
          (N.choose i : ℝ) *
            ((Fintype.card F : ℝ) * (1 + halfSnr snr) ^ (-(n : ℝ) / 2)) ^ i := by
  have hD_pos : 1 ≤ (Δ : Set (Fin N → F)).hammingMinDist :=
    Nat.succ_le_iff.mpr (hammingMinDist_pos_of_ne_bot hMDS.ne_bot)
  have hc1 : 0 < 1 + halfSnr snr := by linarith
  have hbound := codedWordErrorBound_le_mul_geometric_sum hMDS (n := n)
    (C := 2 / Real.sqrt (2 * Real.pi * n)) hc1 fun i hi ↦ by
      have hi_pos : 1 ≤ i := le_trans hD_pos (Finset.mem_Icc.mp hi).1
      refine (exactPEPIntegral_le_two_div_sqrt_two_pi_mul (Nat.mul_pos hn hi_pos) hc).trans ?_
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two
        (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)) (Real.rpow_nonneg hc1.le _)
      push_cast; have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi_pos
      nlinarith [(by positivity : (0 : ℝ) ≤ 2 * Real.pi * n)]
  convert hbound using 2; ring

/-- Geometric-sum upper bound without the factor of `2` (equation `(302)` literally) when
`2 ≤ D`, `1 ≤ n`, and `1 ≤ halfSnr snr`. -/
theorem codedWordErrorBound_le_geometric_sum_of_two_le_dist
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N : ℕ} {Δ : TauCeti.LinearCode F (Fin N)} (hMDS : TauCeti.IsMDS Δ)
    (hD2 : 2 ≤ (Δ : Set (Fin N → F)).hammingMinDist)
    {n : ℕ} (hn : 1 ≤ n) {snr : ℝ} (hc : 1 ≤ halfSnr snr) :
    codedWordErrorBound Δ n snr ≤
      ((Fintype.card F : ℝ) ^ (-(((Δ : Set (Fin N → F)).hammingMinDist : ℤ) - 1)) /
          Real.sqrt (2 * Real.pi * n)) *
        ∑ i ∈ Finset.Icc (Δ : Set (Fin N → F)).hammingMinDist N,
          (N.choose i : ℝ) *
            ((Fintype.card F : ℝ) * (1 + halfSnr snr) ^ (-(n : ℝ) / 2)) ^ i := by
  set c := halfSnr snr; have hc_eq : c = snr / 2 := halfSnr_def snr
  have hsnr_pos : 0 < snr := by linarith
  have hc1 : 0 < 1 + c := by linarith
  have hbound := codedWordErrorBound_le_mul_geometric_sum hMDS (n := n)
    (C := 1 / Real.sqrt (2 * Real.pi * n)) hc1 fun i hi ↦ by
      have hi2 : 2 ≤ i := le_trans hD2 (Finset.mem_Icc.mp hi).1
      refine (exactPEPIntegral_le_sqrt_div_sqrt (Nat.mul_pos hn (by omega)) hsnr_pos).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hc1.le _)
      rw [← Real.sqrt_div (by positivity),
        show (1 : ℝ) / Real.sqrt (2 * Real.pi * n) = Real.sqrt (1 / (2 * Real.pi * n)) by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
      refine Real.sqrt_le_sqrt ?_
      have hi_real : (2 : ℝ) ≤ i := Nat.ofNat_le_cast.mpr hi2
      have hni_ge : (2 : ℝ) * n ≤ ((n * i : ℕ) : ℝ) := by push_cast; nlinarith
      have hden_pos : 0 < 2 * Real.pi * c * ((n * i : ℕ) : ℝ) :=
        mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.mul_pos hn (by omega)))
      rw [div_le_div_iff₀ hden_pos (by positivity), one_mul]
      calc (1 + c) * (2 * Real.pi * n) ≤ (2 * c) * (2 * Real.pi * n) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 2 * Real.pi * c * ((n * i : ℕ) : ℝ) := by
            nlinarith [mul_le_mul_of_nonneg_left hni_ge (by positivity : 0 ≤ 2 * Real.pi * c)]
  convert hbound using 2; ring

private lemma sum_Icc_choose_mul_pow_le {N D : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ i ∈ Finset.Icc D N, (N.choose i : ℝ) * x ^ i ≤ (2 : ℝ) ^ N * x ^ D := by
  have h1 : ∑ i ∈ Finset.Icc D N, (N.choose i : ℝ) * x ^ i ≤
      (∑ i ∈ Finset.Icc D N, (N.choose i : ℝ)) * x ^ D := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx0 hx1 (Finset.mem_Icc.mp hi).1) (Nat.cast_nonneg _)
  have h2 : ∑ i ∈ Finset.Icc D N, (N.choose i : ℝ) ≤ (2 : ℝ) ^ N := by
    rw [show (2 : ℝ) ^ N = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) by
      exact_mod_cast (Nat.sum_range_choose N).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2))
      (fun _ _ _ ↦ Nat.cast_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hx0 D))

private lemma zpow_neg_sub_one_mul_pow {q : ℝ} (hq_pos : 0 < q) (D : ℕ) :
    q ^ (-((D : ℤ) - 1)) * q ^ D = q := by
  rw [← zpow_natCast q D, ← zpow_add₀ hq_pos.ne', show -((D : ℤ) - 1) + D = 1 by ring, zpow_one]

private lemma mul_rpow_neg_div_two_le_one {q c : ℝ} (hc1 : 0 < 1 + c) {m : ℕ}
    (hq : q ≤ (1 + c) ^ ((m : ℝ) / 2)) : q * (1 + c) ^ (-(m : ℝ) / 2) ≤ 1 := by
  rw [neg_div, Real.rpow_neg hc1.le, ← div_eq_mul_inv]
  exact (div_le_one (Real.rpow_pos_of_pos hc1 _)).mpr hq

/-- Monotonicity bound on the geometric sum when `q ≤ (1 + c)^{n / 2}` (equation `(308)`):
$$P_w^{\mathrm{ub}}(\Delta, n, \mathsf{snr}) \le
\frac{2^{N + 1}}{\sqrt{2\pi n}}\, q\, (1 + c)^{-n D / 2}.$$ -/
theorem codedWordErrorBound_le_pow_two_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N : ℕ} {Δ : TauCeti.LinearCode F (Fin N)} (hMDS : TauCeti.IsMDS Δ)
    {n : ℕ} (hn : 1 ≤ n) {snr : ℝ} (hc : 1 ≤ halfSnr snr)
    (hq : (Fintype.card F : ℝ) ≤ (1 + halfSnr snr) ^ ((n : ℝ) / 2)) :
    codedWordErrorBound Δ n snr ≤
      ((2 : ℝ) ^ (N + 1) / Real.sqrt (2 * Real.pi * n)) *
        (Fintype.card F : ℝ) *
        (1 + halfSnr snr) ^ (-(n : ℝ) * ((Δ : Set (Fin N → F)).hammingMinDist : ℝ) / 2) := by
  set D := (Δ : Set (Fin N → F)).hammingMinDist
  set c := halfSnr snr; set q : ℝ := (Fintype.card F : ℝ)
  have hc1 : 0 < 1 + c := by linarith
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let x : ℝ := q * (1 + c) ^ (-(n : ℝ) / 2)
  have hq_cancel : q ^ (-((D : ℤ) - 1)) * x ^ D = q * (1 + c) ^ (-(n : ℝ) * (D : ℝ) / 2) := by
    simp only [x, mul_pow]
    rw [← mul_assoc, zpow_neg_sub_one_mul_pow hq_pos D, ← Real.rpow_natCast ((1 + c) ^ _) D,
      ← Real.rpow_mul hc1.le]; congr 2; ring
  refine (codedWordErrorBound_le_geometric_sum hMDS hn hc).trans <|
    (mul_le_mul_of_nonneg_left
      (sum_Icc_choose_mul_pow_le (by positivity) (mul_rpow_neg_div_two_le_one hc1 hq))
      (by positivity)).trans_eq ?_
  rw [show (2 * q ^ (-((D : ℤ) - 1)) / Real.sqrt (2 * Real.pi * n)) * ((2 : ℝ) ^ N * x ^ D) =
      ((2 : ℝ) ^ (N + 1) / Real.sqrt (2 * Real.pi * n)) * (q ^ (-((D : ℤ) - 1)) * x ^ D) by
    rw [pow_succ']; ring, hq_cancel]; ring

private lemma realDim_rpow_aux {c q r τ : ℝ} {Nr D : ℕ} (hc : 1 ≤ c) (hr_le : r / τ ≤ Nr)
    (hq : q ≤ (1 + c) ^ (r / τ)) :
    q ≤ (1 + c) ^ ((realDim Nr : ℝ) / 2) ∧
      q * (1 + c) ^ (-(D : ℝ) * Nr) ≤ (1 + c) ^ (-((D : ℝ) * Nr - r / τ)) := by
  have hc1 : 0 < 1 + c := by linarith
  refine ⟨?_, (mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hc1.le _)).trans_eq
    (by rw [← Real.rpow_add hc1]; congr 1; ring)⟩
  rw [show (realDim Nr : ℝ) / 2 = (Nr : ℝ) by rw [realDim_eq]; push_cast; ring]
  exact hq.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hr_le)

/-- Coded word error probability bound in `n = 2 N_r` real dimensions for any `(N, K, D)` MDS code
with `q ≤ (1 + halfSnr snr) ^ N_r` and `1 ≤ halfSnr snr`:
$$P_w^{\mathrm{ub}}(\Delta, 2 N_r, \mathsf{snr}) \le
\frac{2^N}{\sqrt{2\pi N_r}}\, q \left(1 + \frac{\mathsf{snr}}{2}\right)^{-D N_r}.$$ -/
theorem codedWordErrorBound_realDim_le_mul_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N : ℕ} {Δ : TauCeti.LinearCode F (Fin N)} (hMDS : TauCeti.IsMDS Δ)
    {Nr : ℕ} (hNr : 1 ≤ Nr) {snr : ℝ} (hc : 1 ≤ halfSnr snr)
    (hq : (Fintype.card F : ℝ) ≤ (1 + halfSnr snr) ^ Nr) :
    codedWordErrorBound Δ (realDim Nr) snr ≤
      ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr)) * (Fintype.card F : ℝ) *
        (1 + halfSnr snr) ^ (-(((Δ : Set (Fin N → F)).hammingMinDist : ℝ) * Nr)) := by
  set D := (Δ : Set (Fin N → F)).hammingMinDist
  set c := halfSnr snr; set q : ℝ := (Fintype.card F : ℝ)
  have hc_eq : c = snr / 2 := halfSnr_def snr
  have hsnr_pos : 0 < snr := by linarith
  have hc1 : 0 < 1 + c := by linarith
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hD_pos : 1 ≤ D := Nat.succ_le_iff.mpr (hammingMinDist_pos_of_ne_bot hMDS.ne_bot)
  have hn : 1 ≤ realDim Nr := by rw [realDim_eq]; omega
  have hq_le_nr : q ≤ (1 + c) ^ ((realDim Nr : ℝ) / 2) := by
    rw [show (realDim Nr : ℝ) / 2 = (Nr : ℝ) by rw [realDim_eq]; push_cast; ring,
      Real.rpow_natCast]
    exact hq
  let x : ℝ := q * (1 + c) ^ (-(realDim Nr : ℝ) / 2)
  have hq_cancel : q ^ (-((D : ℤ) - 1)) * x ^ D = q * (1 + c) ^ (-((D : ℝ) * Nr)) := by
    simp only [x, mul_pow]
    rw [← mul_assoc, zpow_neg_sub_one_mul_pow hq_pos D, ← Real.rpow_natCast ((1 + c) ^ _) D,
      ← Real.rpow_mul hc1.le, realDim_eq]
    congr 2; push_cast; ring
  have hbound := codedWordErrorBound_le_mul_geometric_sum hMDS (n := realDim Nr)
    (C := 1 / Real.sqrt (2 * Real.pi * Nr)) hc1 fun i hi ↦ by
      have hi1 : 1 ≤ i := le_trans hD_pos (Finset.mem_Icc.mp hi).1
      refine (exactPEPIntegral_le_sqrt_div_sqrt (Nat.mul_pos hn hi1) hsnr_pos).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hc1.le _)
      rw [← Real.sqrt_div (by positivity),
        show (1 : ℝ) / Real.sqrt (2 * Real.pi * Nr) = Real.sqrt (1 / (2 * Real.pi * Nr)) by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
      refine Real.sqrt_le_sqrt ?_
      have hi_real : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi1
      have hNr_pos : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
      have hden_pos : 0 < 2 * Real.pi * c * ((realDim Nr * i : ℕ) : ℝ) :=
        mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.mul_pos hn hi1))
      rw [div_le_div_iff₀ hden_pos (by positivity), one_mul]
      have hni_eq : ((realDim Nr * i : ℕ) : ℝ) = 2 * (Nr : ℝ) * i := by
        rw [realDim_eq]; push_cast; ring
      rw [hni_eq]
      calc (1 + c) * (2 * Real.pi * Nr) ≤ (2 * c) * (2 * Real.pi * Nr) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 2 * Real.pi * c * (2 * (Nr : ℝ) * i) := by
            have : (Nr : ℝ) ≤ (Nr : ℝ) * i := le_mul_of_one_le_right hNr_pos.le hi_real
            nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * Real.pi * c)]
  refine hbound.trans ?_
  calc ((1 / Real.sqrt (2 * Real.pi * Nr)) * q ^ (-((D : ℤ) - 1))) *
        ∑ i ∈ Finset.Icc D N, (N.choose i : ℝ) * x ^ i
      ≤ ((1 / Real.sqrt (2 * Real.pi * Nr)) * q ^ (-((D : ℤ) - 1))) * ((2 : ℝ) ^ N * x ^ D) :=
        mul_le_mul_of_nonneg_left
          (sum_Icc_choose_mul_pow_le (by positivity) (mul_rpow_neg_div_two_le_one hc1 hq_le_nr))
          (by positivity)
    _ = ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr)) * q * (1 + c) ^ (-((D : ℝ) * Nr)) := by
        rw [show ((1 / Real.sqrt (2 * Real.pi * Nr)) * q ^ (-((D : ℤ) - 1))) *
            ((2 : ℝ) ^ N * x ^ D) =
            ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr)) * (q ^ (-((D : ℤ) - 1)) * x ^ D) by
              ring, hq_cancel]; ring

/-- Coded word error probability upper bound for `n = 2 N_r` real dimensions and field size
`q ≤ (1 + c)^{r / τ}` with `r / τ ≤ N_r` and `1 ≤ halfSnr snr` (equations `(67)` and `(315)`):
$$P_w^{\mathrm{ub}}(\Delta, 2 N_r, \mathsf{snr}) \le
\frac{2^N}{\sqrt{2\pi N_r}} \left(1 + \frac{\mathsf{snr}}{2}\right)^{-(D N_r - r / \tau)}.$$ -/
theorem codedWordErrorBound_realDim_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N : ℕ} {Δ : TauCeti.LinearCode F (Fin N)} (hMDS : TauCeti.IsMDS Δ)
    {Nr : ℕ} (hNr : 1 ≤ Nr) {r τ snr : ℝ} (hr_le : r / τ ≤ Nr)
    (hc : 1 ≤ halfSnr snr) (hq : (Fintype.card F : ℝ) ≤ (1 + halfSnr snr) ^ (r / τ)) :
    codedWordErrorBound Δ (realDim Nr) snr ≤
      ((2 : ℝ) ^ N / Real.sqrt (2 * Real.pi * Nr)) *
        (1 + halfSnr snr) ^ (-(((Δ : Set (Fin N → F)).hammingMinDist : ℝ) * Nr - r / τ)) := by
  set D := (Δ : Set (Fin N → F)).hammingMinDist
  set c := halfSnr snr
  obtain ⟨hq_le_nr, hq_rpow⟩ := realDim_rpow_aux (D := D) hc hr_le hq
  rw [show (realDim Nr : ℝ) / 2 = (Nr : ℝ) by rw [realDim_eq]; push_cast; ring,
    Real.rpow_natCast] at hq_le_nr
  refine (codedWordErrorBound_realDim_le_mul_card hMDS hNr hc hq_le_nr).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [neg_mul] using hq_rpow) (by positivity)

end Papers.arxiv_2202_02882

end
