module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Nikolai Zamarashkin,
   Eugene Tyrtyshnikov, "On the algorithm of best approximation by low rank matrices in the
   Chebyshev norm", arXiv:2201.12301, https://arxiv.org/abs/2201.12301. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2201_12301.Defs

import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Compactness.Compact

/-!
# Characteristic Sets, Helly's Theorem, and Shnirelman's Theorem

Formalizes Section 3.2 of `arXiv:2201.12301`:
- Closedness, real convexity, and boundedness/compactness of sublevel sets `sublevelAt` and
  `sublevelSet` when the columns of `V` are linearly independent (`existance_lemma_matrix`,
  `isCompact_sublevelSet_univ`).
- Helly's theorem for families of closed convex sets with a bounded nonempty finite
  sub-intersection (`helly_closed_convex_bounded`).
- Shnirelman's theorem equating `kSubsetChebError` at `Module.finrank ℝ (n → 𝕜) + 1` (so
  `Fintype.card n + 1` over `ℝ` and `2 * Fintype.card n + 1` over `ℂ`) with `chebApproxError`
  (`schnirelman_matrix`, `kSubsetChebError_finrank_eq_chebApproxError`).
- Existence of characteristic sets of cardinality at most `r + 1` (real) or `2r + 1` (complex),
  lower bound `r + 1 ≤ J'.card` for Chebyshev systems with `a ∉ approxSubspace V`, and exact
  cardinality `J'.card = r + 1` for every real Chebyshev characteristic set.

## Main declarations

* `Papers.arxiv_2201_12301.isClosed_sublevelAt`, `Papers.arxiv_2201_12301.convex_sublevelAt`,
  `Papers.arxiv_2201_12301.isClosed_sublevelSet`,
  `Papers.arxiv_2201_12301.convex_sublevelSet`.
* `Papers.arxiv_2201_12301.existance_lemma_matrix`,
  `Papers.arxiv_2201_12301.isCompact_sublevelSet_univ`.
* `Papers.arxiv_2201_12301.helly_closed_convex_bounded`.
* `Papers.arxiv_2201_12301.schnirelman_matrix`,
  `Papers.arxiv_2201_12301.schnirelman_matrix_real`,
  `Papers.arxiv_2201_12301.schnirelman_matrix_complex`,
  `Papers.arxiv_2201_12301.kSubsetChebError_finrank_eq_chebApproxError`.
* `Papers.arxiv_2201_12301.exists_characteristicSet`,
  `Papers.arxiv_2201_12301.IsCharacteristicSet.card_ge_of_chebyshev`,
  `Papers.arxiv_2201_12301.exists_characteristicSet_chebyshev`,
  `Papers.arxiv_2201_12301.IsCharacteristicSet.card_eq_of_real_chebyshev`.

## Source correspondence

* `main.tex` (Section 3.2, lines 333–451):
  - Lemma 1 (sublevel sets, lines 358–398): `existance_lemma_matrix`
  - Theorem 4 (Helly, lines 411–413): `helly_closed_convex_bounded`
  - Theorem 5 (Shnirelman, lines 416–443): `schnirelman_matrix`
  - Theorem 6 (characteristic set cardinality, lines 446–451): `exists_characteristicSet`,
    `exists_characteristicSet_real`, `exists_characteristicSet_complex`,
    `IsCharacteristicSet.card_ge_of_chebyshev`, `exists_characteristicSet_chebyshev`,
    `IsCharacteristicSet.card_eq_of_real_chebyshev`.

## Implementation notes

In `schnirelman_matrix`, `Nonempty m` ensures bounded finite sub-intersections exist and that
nonempty `sublevelSet V a Finset.univ lam` bounds `chebApproxError V a ≤ lam` even for negative
`lam`; `kSubsetChebError_finrank_eq_chebApproxError` handles `IsEmpty m` separately via
`Fintype.card m < Module.finrank ℝ (n → 𝕜) + 1`.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2201_12301

section SublevelSets

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- Every single-row sublevel set `sublevelAt V a j lam` is closed in `n → 𝕜`. -/
theorem isClosed_sublevelAt [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) (j : m) (lam : ℝ) :
    IsClosed (sublevelAt V a j lam) := by
  rw [sublevelAt_def]
  have hcont : Continuous fun u : n → 𝕜 ↦ ‖a j - (V *ᵥ u) j‖ := by
    have hmul : Continuous fun u : n → 𝕜 ↦ (V *ᵥ u) j := by
      simp_rw [Matrix.mulVec, dotProduct]
      fun_prop
    exact (continuous_const.sub hmul).norm
  exact isClosed_le hcont continuous_const

/-- Every single-row sublevel set `sublevelAt V a j lam` is convex over `ℝ`. -/
theorem convex_sublevelAt [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) (j : m) (lam : ℝ) :
    Convex ℝ (sublevelAt V a j lam) := by
  intro u hu v hv s t hs ht hst
  rw [mem_sublevelAt_iff] at hu hv ⊢
  have hlin : a j - (V *ᵥ (s • u + t • v)) j =
      s • (a j - (V *ᵥ u) j) + t • (a j - (V *ᵥ v) j) := by
    have hsmul (c : ℝ) (w : n → 𝕜) : V *ᵥ (c • w) = c • (V *ᵥ w) := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
        Matrix.mulVec_smul]
    rw [Matrix.mulVec_add, hsmul, hsmul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    have ha : a j = s • a j + t • a j := by
      rw [← add_smul, hst, one_smul]
    conv_lhs => rw [ha]
    rw [smul_sub, smul_sub]
    abel
  rw [hlin]
  calc
    ‖s • (a j - (V *ᵥ u) j) + t • (a j - (V *ᵥ v) j)‖
      ≤ ‖s • (a j - (V *ᵥ u) j)‖ + ‖t • (a j - (V *ᵥ v) j)‖ := norm_add_le _ _
    _ = s * ‖a j - (V *ᵥ u) j‖ + t * ‖a j - (V *ᵥ v) j‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    _ ≤ s * lam + t * lam := by gcongr
    _ = lam := by rw [← add_mul, hst, one_mul]

/-- Every subset sublevel set `sublevelSet V a J' lam` is closed in `n → 𝕜`. -/
theorem isClosed_sublevelSet [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) (J' : Finset m)
    (lam : ℝ) : IsClosed (sublevelSet V a J' lam) := by
  rw [sublevelSet_def]
  exact isClosed_biInter fun j _ ↦ isClosed_sublevelAt V a j lam

/-- Every subset sublevel set `sublevelSet V a J' lam` is convex over `ℝ`. -/
theorem convex_sublevelSet [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) (J' : Finset m)
    (lam : ℝ) : Convex ℝ (sublevelSet V a J' lam) := by
  rw [sublevelSet_def]
  exact convex_iInter₂ fun j _ ↦ convex_sublevelAt V a j lam

/-- **Lemma 1** (`arXiv:2201.12301`, Sec. 3.2): if the columns of `V` are linearly independent,
then every `sublevelAt V a j lam` is convex over `ℝ` and closed, and
`sublevelSet V a Finset.univ lam` is bounded for every `lam : ℝ`. -/
theorem existance_lemma_matrix [Fintype m] [Fintype n] {V : Matrix m n 𝕜}
    (hV : LinearIndependent 𝕜 V.col) (a : m → 𝕜) (lam : ℝ) :
    (∀ j : m, Convex ℝ (sublevelAt V a j lam) ∧ IsClosed (sublevelAt V a j lam)) ∧
      Bornology.IsBounded (sublevelSet V a Finset.univ lam) := by
  refine ⟨fun j ↦ ⟨convex_sublevelAt V a j lam, isClosed_sublevelAt V a j lam⟩, ?_⟩
  have hinj : Function.Injective V.mulVecLin := Matrix.mulVec_injective_iff.mpr hV
  obtain ⟨K, _, hK⟩ := V.mulVecLin.injective_iff_antilipschitz.mp hinj
  rw [isBounded_iff_forall_norm_le]
  refine ⟨(K : ℝ) * max (‖a‖ + lam) 0, fun u hu ↦ ?_⟩
  rw [mem_sublevelSet_iff] at hu
  have hVu : ‖V.mulVecLin u‖ ≤ max (‖a‖ + lam) 0 := by
    rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    intro j
    have hj : ‖a j - (V *ᵥ u) j‖ ≤ lam := hu j (Finset.mem_univ j)
    calc
      ‖(V.mulVecLin u) j‖ = ‖a j - (a j - (V *ᵥ u) j)‖ := by
        change ‖(V *ᵥ u) j‖ = _
        rw [sub_sub_cancel]
      _ ≤ ‖a j‖ + ‖a j - (V *ᵥ u) j‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + lam := add_le_add (norm_le_pi_norm a j) hj
      _ ≤ max (‖a‖ + lam) 0 := le_max_left _ _
  have hnorm : ‖u‖ ≤ (K : ℝ) * ‖V.mulVecLin u‖ := by
    simpa only [dist_zero_right, map_zero] using hK.le_mul_dist u 0
  exact hnorm.trans (mul_le_mul_of_nonneg_left hVu K.coe_nonneg)

/-- When `V.col` is linearly independent, the full sublevel set `sublevelSet V a Finset.univ lam`
is compact in `n → 𝕜`. -/
theorem isCompact_sublevelSet_univ [Fintype m] [Fintype n] {V : Matrix m n 𝕜}
    (hV : LinearIndependent 𝕜 V.col) (a : m → 𝕜) (lam : ℝ) :
    IsCompact (sublevelSet V a Finset.univ lam) := by
  have : ProperSpace (n → 𝕜) := FiniteDimensional.proper_rclike 𝕜 (n → 𝕜)
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_sublevelSet V a Finset.univ lam)
    (existance_lemma_matrix hV a lam).2

end SublevelSets

section HellyAndShnirelman

/-- **Helly's theorem** for closed convex sets with a bounded nonempty finite sub-intersection
(`arXiv:2201.12301`, Sec. 3.2). -/
theorem helly_closed_convex_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} {K : ι → Set E}
    (hcard : Module.finrank ℝ E + 1 ≤ ENat.card ι) (hconv : ∀ i, Convex ℝ (K i))
    (hclosed : ∀ i, IsClosed (K i))
    (hbdd : ∃ S : Finset ι, S.Nonempty ∧ Bornology.IsBounded (⋂ i ∈ S, K i))
    (hinter : ∀ I : Finset ι, I.card = Module.finrank ℝ E + 1 → (⋂ i ∈ I, K i).Nonempty) :
    (⋂ i, K i).Nonempty := by
  classical
  have hinter_le : ∀ J : Finset ι, J.card ≤ Module.finrank ℝ E + 1 → (⋂ i ∈ J, K i).Nonempty := by
    intro J hJ
    obtain ⟨J', hJJ', hJ'card⟩ : ∃ J' : Finset ι, J ⊆ J' ∧ J'.card = Module.finrank ℝ E + 1 := by
      by_cases hinf : Infinite ι
      · exact Infinite.exists_superset_card_eq J _ hJ
      · have : Finite ι := Finite.of_not_infinite hinf
        have : Fintype ι := Fintype.ofFinite ι
        apply Finset.exists_superset_card_eq hJ
        rw [ENat.card_eq_coe_fintype_card] at hcard
        exact_mod_cast hcard
    exact (hinter J' hJ'card).mono (Set.biInter_mono hJJ' fun _ _ ↦ Set.Subset.rfl)
  obtain ⟨S, _, hbddS⟩ := hbdd
  let C : Set E := ⋂ i ∈ S, K i
  have hC_closed : IsClosed C := isClosed_biInter fun i _ ↦ hclosed i
  have hC_compact : IsCompact C := Metric.isCompact_of_isClosed_isBounded hC_closed hbddS
  have hC_conv : Convex ℝ C := convex_iInter₂ fun i _ ↦ hconv i
  let F : ι → Set E := fun i ↦ C ∩ K i
  have hF_conv : ∀ i, Convex ℝ (F i) := fun i ↦ hC_conv.inter (hconv i)
  have hF_compact : ∀ i, IsCompact (F i) := fun i ↦ hC_compact.inter_right (hclosed i)
  have hF_inter : ∀ I : Finset ι, I.card ≤ Module.finrank ℝ E + 1 → (⋂ i ∈ I, F i).Nonempty := by
    intro I _
    have hSI : (⋂ i ∈ S ∪ I, K i).Nonempty :=
      Convex.helly_theorem' (fun i _ ↦ hconv i) fun J _ hJ ↦ hinter_le J hJ
    refine hSI.mono ?_
    intro x hx
    simp only [Set.mem_iInter] at hx ⊢
    intro i hi
    refine ⟨?_, hx i (Finset.mem_union_right S hi)⟩
    simp only [C, Set.mem_iInter]
    intro j hj
    exact hx j (Finset.mem_union_left I hj)
  obtain ⟨x, hx⟩ := Convex.helly_theorem_compact' hF_conv hF_compact hF_inter
  refine ⟨x, ?_⟩
  simp only [Set.mem_iInter] at hx ⊢
  exact fun i ↦ (hx i).2

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- Equivalence `subsetChebError V a Finset.univ = chebApproxError V a`. -/
private lemma subsetChebError_univ [Fintype m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) :
    subsetChebError V a Finset.univ = chebApproxError V a := by
  rw [subsetChebError_def, chebApproxError_eq_sInf, chebApproxError_eq_sInf]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun u ↦ ?_
  have hnorm : ‖subVec a Finset.univ - subMatrix V Finset.univ *ᵥ u‖ = ‖a - V *ᵥ u‖ := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      have hpt : (subVec a Finset.univ - subMatrix V Finset.univ *ᵥ u) i = (a - V *ᵥ u) i.1 := by
        simp [subVec_apply, subMatrix_mulVec]
      rw [hpt]
      exact norm_le_pi_norm (a - V *ᵥ u) i.1
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      have hpt : (a - V *ᵥ u) i =
          (subVec a Finset.univ - subMatrix V Finset.univ *ᵥ u) ⟨i, Finset.mem_univ i⟩ := by
        simp [subVec_apply, subMatrix_mulVec]
      rw [hpt]
      exact norm_le_pi_norm (subVec a Finset.univ - subMatrix V Finset.univ *ᵥ u)
        ⟨i, Finset.mem_univ i⟩
  rw [hnorm]

/-- If `subsetChebError V a J' ≤ lam`, then `sublevelSet V a J' lam` is nonempty. -/
theorem sublevelSet_nonempty_of_le [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) (J' : Finset m)
    {lam : ℝ} (hlam : subsetChebError V a J' ≤ lam) :
    (sublevelSet V a J' lam).Nonempty := by
  obtain ⟨u, hu⟩ := exists_isBestCoeff (subMatrix V J') (subVec a J')
  refine ⟨u, mem_sublevelSet_iff.mpr fun j hj ↦ ?_⟩
  have hpt : ‖a j - (V *ᵥ u) j‖ = ‖(subVec a J' - subMatrix V J' *ᵥ u) ⟨j, hj⟩‖ := by
    simp [subVec_apply, subMatrix_mulVec]
  calc
    ‖a j - (V *ᵥ u) j‖ = ‖(subVec a J' - subMatrix V J' *ᵥ u) ⟨j, hj⟩‖ := hpt
    _ ≤ ‖subVec a J' - subMatrix V J' *ᵥ u‖ := norm_le_pi_norm _ _
    _ = subsetChebError V a J' := by rw [hu.norm_sub_mulVec_eq, subsetChebError_def]
    _ ≤ lam := hlam

/-- If `subsetChebError V a J' < lam`, then `sublevelSet V a J' lam` is nonempty. -/
theorem sublevelSet_nonempty_of_lt [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜) (J' : Finset m)
    {lam : ℝ} (hlam : subsetChebError V a J' < lam) :
    (sublevelSet V a J' lam).Nonempty :=
  sublevelSet_nonempty_of_le V a J' hlam.le

/-- Conversely, when `m` is nonempty, any element of `sublevelSet V a Finset.univ lam` bounds
`chebApproxError V a ≤ lam`. -/
theorem chebApproxError_le_of_sublevelSet_nonempty [Fintype m] [Nonempty m] [Fintype n]
    (V : Matrix m n 𝕜) (a : m → 𝕜) {lam : ℝ}
    (hne : (sublevelSet V a Finset.univ lam).Nonempty) :
    chebApproxError V a ≤ lam := by
  obtain ⟨u, hu⟩ := hne
  rw [mem_sublevelSet_iff] at hu
  obtain ⟨j₀⟩ := ‹Nonempty m›
  have hlam : 0 ≤ lam := (norm_nonneg _).trans (hu j₀ (Finset.mem_univ j₀))
  refine (chebApproxError_le_norm_sub V a u).trans ?_
  rw [pi_norm_le_iff_of_nonneg hlam]
  exact fun j ↦ hu j (Finset.mem_univ j)

/-- Helper: `subsetChebError V a J' ≤ kSubsetChebError V a k` whenever `J'.card ≤ k`. -/
private lemma subsetChebError_le_kSubsetChebError [Finite m] [Fintype n] (V : Matrix m n 𝕜)
    (a : m → 𝕜) {J' : Finset m} {k : ℕ} (hcard : J'.card ≤ k) :
    subsetChebError V a J' ≤ kSubsetChebError V a k := by
  have : Fintype m := Fintype.ofFinite m
  rw [kSubsetChebError_def]
  refine le_csSup ⟨chebApproxError V a, ?_⟩ ⟨J', hcard, rfl⟩
  rintro _ ⟨K, _, rfl⟩
  exact subsetChebError_le_chebApproxError V a K

/-- Helper: when `Fintype.card m ≤ k`, `kSubsetChebError V a k = chebApproxError V a`. -/
private lemma kSubsetChebError_eq_of_card_le [Fintype m] [Fintype n] (V : Matrix m n 𝕜)
    (a : m → 𝕜) {k : ℕ} (hle : Fintype.card m ≤ k) :
    kSubsetChebError V a k = chebApproxError V a := by
  refine le_antisymm (kSubsetChebError_le_chebApproxError V a k) ?_
  rw [← subsetChebError_univ]
  exact subsetChebError_le_kSubsetChebError V a (by simpa only [Finset.card_univ] using hle)

/-- **Shnirelman's theorem** (Theorem 5, `arXiv:2201.12301`, Sec. 3.2):
for `k = Module.finrank ℝ (n → 𝕜) + 1`, if for all `μ_k < lam < lam₀` the sets `sublevelAt` are
closed and convex over `ℝ` and some nonempty finite intersection `sublevelSet V a S lam` is
bounded, then `kSubsetChebError V a k = chebApproxError V a`. -/
theorem schnirelman_matrix [Fintype m] [Nonempty m] [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜)
    {lam₀ : ℝ} (hlam₀ : kSubsetChebError V a (Module.finrank ℝ (n → 𝕜) + 1) < lam₀)
    (hcond : ∀ lam, kSubsetChebError V a (Module.finrank ℝ (n → 𝕜) + 1) < lam → lam < lam₀ →
      (∀ j : m, IsClosed (sublevelAt V a j lam) ∧ Convex ℝ (sublevelAt V a j lam)) ∧
        ∃ S : Finset m, S.Nonempty ∧ Bornology.IsBounded (sublevelSet V a S lam)) :
    kSubsetChebError V a (Module.finrank ℝ (n → 𝕜) + 1) = chebApproxError V a := by
  set d := Module.finrank ℝ (n → 𝕜)
  set mu := kSubsetChebError V a (d + 1)
  by_cases hcard : Fintype.card m ≤ d + 1
  · exact kSubsetChebError_eq_of_card_le V a hcard
  have hcard_ge : d + 1 ≤ Fintype.card m := (not_le.mp hcard).le
  have hENat : d + 1 ≤ ENat.card m := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard_ge
  have hlevel_ne : ∀ lam, mu < lam → lam < lam₀ →
      (sublevelSet V a Finset.univ lam).Nonempty := by
    intro lam hmu_lt hlt_lam0
    obtain ⟨hjc, S, hSne, hSbdd⟩ := hcond lam hmu_lt hlt_lam0
    have hinter : ∀ I : Finset m, I.card = d + 1 →
        (⋂ j ∈ I, sublevelAt V a j lam).Nonempty := by
      intro I hI
      have hsub_lt : subsetChebError V a I < lam :=
        (subsetChebError_le_kSubsetChebError V a hI.le).trans_lt hmu_lt
      simpa only [← sublevelSet_def] using sublevelSet_nonempty_of_lt V a I hsub_lt
    have hbdd' : ∃ S : Finset m, S.Nonempty ∧
        Bornology.IsBounded (⋂ j ∈ S, sublevelAt V a j lam) := by
      refine ⟨S, hSne, ?_⟩
      simpa only [← sublevelSet_def] using hSbdd
    obtain ⟨u, hu⟩ := helly_closed_convex_bounded hENat (fun j ↦ (hjc j).2)
      (fun j ↦ (hjc j).1) hbdd' hinter
    refine ⟨u, mem_sublevelSet_iff.mpr fun j _ ↦ ?_⟩
    exact mem_sublevelAt_iff.mp (Set.mem_iInter.mp hu j)
  let seq : ℕ → ℝ := fun t ↦ mu + (lam₀ - mu) / ((t : ℝ) + 2)
  have hseq_gt : ∀ t : ℕ, mu < seq t := fun t ↦ by
    have : 0 < (lam₀ - mu) / ((t : ℝ) + 2) := div_pos (sub_pos.mpr hlam₀) (by positivity)
    linarith
  have hseq_lt : ∀ t : ℕ, seq t < lam₀ := fun t ↦ by
    have hdiv : (lam₀ - mu) / ((t : ℝ) + 2) < lam₀ - mu :=
      div_lt_self (sub_pos.mpr hlam₀) (by linarith [Nat.cast_nonneg (α := ℝ) t])
    linarith
  have hseq_anti : ∀ t : ℕ, seq (t + 1) ≤ seq t := fun t ↦ by
    have hpos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
    have hle : (t : ℝ) + 2 ≤ ((t + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
    have hdiv : (lam₀ - mu) / (((t + 1 : ℕ) : ℝ) + 2) ≤ (lam₀ - mu) / ((t : ℝ) + 2) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hlam₀.le) hpos hle
    exact add_le_add_right hdiv mu
  let K : ℕ → Set (n → 𝕜) := fun t ↦ sublevelSet V a Finset.univ (seq t)
  have hK_anti : ∀ t : ℕ, K (t + 1) ⊆ K t := fun t ↦
    sublevelSet_mono_lam V a Finset.univ (hseq_anti t)
  have hK_ne : ∀ t : ℕ, (K t).Nonempty := fun t ↦ hlevel_ne (seq t) (hseq_gt t) (hseq_lt t)
  have hK_closed : ∀ t : ℕ, IsClosed (K t) := fun t ↦
    isClosed_sublevelSet V a Finset.univ (seq t)
  have hK0_compact : IsCompact (K 0) := by
    have : ProperSpace (n → 𝕜) := FiniteDimensional.proper_rclike 𝕜 (n → 𝕜)
    obtain ⟨_, S, _, hSbdd⟩ := hcond (seq 0) (hseq_gt 0) (hseq_lt 0)
    have hsub : K 0 ⊆ sublevelSet V a S (seq 0) :=
      sublevelSet_anti_subset V a (Finset.subset_univ S) (seq 0)
    exact Metric.isCompact_of_isClosed_isBounded (hK_closed 0) (hSbdd.subset hsub)
  obtain ⟨u₀, hu₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_anti hK_ne hK0_compact hK_closed
  have hmu_le : chebApproxError V a ≤ mu := by
    refine chebApproxError_le_of_sublevelSet_nonempty V a
      ⟨u₀, mem_sublevelSet_iff.mpr fun j _ ↦ ?_⟩
    have htend : Filter.Tendsto seq Filter.atTop (nhds mu) := by
      have hinv :
          Filter.Tendsto (fun t : ℕ ↦ (lam₀ - mu) / ((t : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      simpa only [seq, add_zero] using tendsto_const_nhds.add hinv
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun t ↦ ?_)
    exact mem_sublevelSet_iff.mp (Set.mem_iInter.mp hu₀ t) j (Finset.mem_univ j)
  exact le_antisymm (kSubsetChebError_le_chebApproxError V a (d + 1)) hmu_le

/-- Real-space dimension identity `Module.finrank ℝ (n → ℂ) = 2 * Fintype.card n`. -/
private lemma finrank_real_pi_complex [Fintype n] :
    Module.finrank ℝ (n → ℂ) = 2 * Fintype.card n := by
  rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  simp [Nat.mul_comm]

/-- **Shnirelman's theorem** in the real case (`𝕜 = ℝ`, `k = Fintype.card n + 1`). -/
theorem schnirelman_matrix_real [Fintype m] [Nonempty m] [Fintype n] (V : Matrix m n ℝ)
    (a : m → ℝ) {lam₀ : ℝ} (hlam₀ : kSubsetChebError V a (Fintype.card n + 1) < lam₀)
    (hcond : ∀ lam, kSubsetChebError V a (Fintype.card n + 1) < lam → lam < lam₀ →
      (∀ j : m, IsClosed (sublevelAt V a j lam) ∧ Convex ℝ (sublevelAt V a j lam)) ∧
        ∃ S : Finset m, S.Nonempty ∧ Bornology.IsBounded (sublevelSet V a S lam)) :
    kSubsetChebError V a (Fintype.card n + 1) = chebApproxError V a := by
  have hdim : Module.finrank ℝ (n → ℝ) = Fintype.card n := Module.finrank_pi ℝ
  simpa only [hdim] using schnirelman_matrix V a (lam₀ := lam₀)
    (by simpa only [hdim] using hlam₀) (by simpa only [hdim] using hcond)

/-- **Shnirelman's theorem** in the complex case (`𝕜 = ℂ`, `k = 2 * Fintype.card n + 1`). -/
theorem schnirelman_matrix_complex [Fintype m] [Nonempty m] [Fintype n] (V : Matrix m n ℂ)
    (a : m → ℂ) {lam₀ : ℝ} (hlam₀ : kSubsetChebError V a (2 * Fintype.card n + 1) < lam₀)
    (hcond : ∀ lam, kSubsetChebError V a (2 * Fintype.card n + 1) < lam → lam < lam₀ →
      (∀ j : m, IsClosed (sublevelAt V a j lam) ∧ Convex ℝ (sublevelAt V a j lam)) ∧
        ∃ S : Finset m, S.Nonempty ∧ Bornology.IsBounded (sublevelSet V a S lam)) :
    kSubsetChebError V a (2 * Fintype.card n + 1) = chebApproxError V a := by
  have hdim : Module.finrank ℝ (n → ℂ) = 2 * Fintype.card n := finrank_real_pi_complex
  simpa only [hdim] using schnirelman_matrix V a (lam₀ := lam₀)
    (by simpa only [hdim] using hlam₀) (by simpa only [hdim] using hcond)

/-- For any matrix `V : Matrix m n 𝕜` with linearly independent columns (including `IsEmpty m`),
`kSubsetChebError V a (Module.finrank ℝ (n → 𝕜) + 1) = chebApproxError V a`. -/
theorem kSubsetChebError_finrank_eq_chebApproxError [Fintype m] [Fintype n] {V : Matrix m n 𝕜}
    (hV : LinearIndependent 𝕜 V.col) (a : m → 𝕜) :
    kSubsetChebError V a (Module.finrank ℝ (n → 𝕜) + 1) = chebApproxError V a := by
  rcases isEmpty_or_nonempty m with hm_empty | hm_ne
  · exact kSubsetChebError_eq_of_card_le V a
      (by simp [Fintype.card_eq_zero])
  · refine schnirelman_matrix V a
      (lam₀ := kSubsetChebError V a (Module.finrank ℝ (n → 𝕜) + 1) + 1)
      (lt_add_one _) fun lam _ _ ↦ ?_
    obtain ⟨h1, h2⟩ := existance_lemma_matrix hV a lam
    exact ⟨fun j ↦ ⟨(h1 j).2, (h1 j).1⟩, Finset.univ, Finset.univ_nonempty, h2⟩

end HellyAndShnirelman

section CharacteristicSets

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- Existence of a characteristic set of size at most `Module.finrank ℝ (n → 𝕜) + 1` whenever
`V.col` is linearly independent (`arXiv:2201.12301`, Sec. 3.2). -/
theorem exists_characteristicSet [Fintype m] [Fintype n] {V : Matrix m n 𝕜}
    (hV : LinearIndependent 𝕜 V.col) (a : m → 𝕜) :
    ∃ J' : Finset m, IsCharacteristicSet V a J' ∧ J'.card ≤ Module.finrank ℝ (n → 𝕜) + 1 := by
  classical
  let k := Module.finrank ℝ (n → 𝕜) + 1
  obtain ⟨J₀, hJ₀_card, hJ₀_eq⟩ := exists_subset_card_le_eq_kSubsetChebError V a k
  have hJ₀_cheb : subsetChebError V a J₀ = chebApproxError V a :=
    hJ₀_eq.trans (kSubsetChebError_finrank_eq_chebApproxError hV a)
  let cand : Finset (Finset m) :=
    J₀.powerset.filter fun J' ↦ subsetChebError V a J' = chebApproxError V a
  have hcand_ne : cand.Nonempty :=
    ⟨J₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self J₀, hJ₀_cheb⟩⟩
  obtain ⟨J', hJ'_mem, hJ'_min⟩ := cand.exists_min_image Finset.card hcand_ne
  have hJ'_pow := (Finset.mem_filter.mp hJ'_mem).1
  have hJ'_eq := (Finset.mem_filter.mp hJ'_mem).2
  refine ⟨J', isCharacteristicSet_iff.mpr ⟨hJ'_eq, fun J'' hJ'' ↦ ?_⟩,
    (Finset.card_le_card (Finset.mem_powerset.mp hJ'_pow)).trans hJ₀_card⟩
  have hle : subsetChebError V a J'' ≤ chebApproxError V a :=
    (subsetChebError_mono V a hJ''.subset).trans_eq hJ'_eq
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hJ''_cand : J'' ∈ cand := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hJ''.subset.trans (Finset.mem_powerset.mp hJ'_pow)), heq⟩
  exact absurd (hJ'_min J'' hJ''_cand) (Finset.card_lt_card hJ'').not_ge

/-- Real-case characteristic set bound (`J'.card ≤ Fintype.card n + 1`). -/
theorem exists_characteristicSet_real [Fintype m] [Fintype n] {V : Matrix m n ℝ}
    (hV : LinearIndependent ℝ V.col) (a : m → ℝ) :
    ∃ J' : Finset m, IsCharacteristicSet V a J' ∧ J'.card ≤ Fintype.card n + 1 := by
  have hdim : Module.finrank ℝ (n → ℝ) = Fintype.card n := Module.finrank_pi ℝ
  simpa only [hdim] using exists_characteristicSet hV a

/-- Complex-case characteristic set bound (`J'.card ≤ 2 * Fintype.card n + 1`). -/
theorem exists_characteristicSet_complex [Fintype m] [Fintype n] {V : Matrix m n ℂ}
    (hV : LinearIndependent ℂ V.col) (a : m → ℂ) :
    ∃ J' : Finset m, IsCharacteristicSet V a J' ∧ J'.card ≤ 2 * Fintype.card n + 1 := by
  have hdim : Module.finrank ℝ (n → ℂ) = 2 * Fintype.card n := finrank_real_pi_complex
  simpa only [hdim] using exists_characteristicSet hV a

/-- For a Chebyshev system `V` with `Fintype.card n ≤ Fintype.card m` and `a ∉ approxSubspace V`,
every characteristic set has cardinality at least `Fintype.card n + 1`. -/
theorem IsCharacteristicSet.card_ge_of_chebyshev [Fintype m] [Fintype n] {V : Matrix m n 𝕜}
    (hV : IsChebyshevSystem V) (hle : Fintype.card n ≤ Fintype.card m) {a : m → 𝕜}
    (ha : a ∉ approxSubspace V) {J' : Finset m} (hJ' : IsCharacteristicSet V a J') :
    Fintype.card n + 1 ≤ J'.card := by
  classical
  by_contra hlt
  have hle_J' : J'.card ≤ Fintype.card n := Nat.lt_succ_iff.mp (not_le.mp hlt)
  obtain ⟨K, hJ'K, _, hK_card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ J') hle_J'
    (by simpa only [Finset.card_univ] using hle)
  let e : n ≃ K := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hK_card.symm)
  let row : n ↪ m := e.toEmbedding.trans (Function.Embedding.subtype _)
  let M : Matrix n n 𝕜 := V.submatrix row id
  have hdet : M.det ≠ 0 := (isChebyshevSystem_iff_det_ne_zero V).mp hV row
  let u : n → 𝕜 := M⁻¹ *ᵥ (a ∘ row)
  have hmul_row (k : n) : (V *ᵥ u) (row k) = a (row k) := by
    have hM_mul : M *ᵥ u = a ∘ row := by
      simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    have hk := congrFun hM_mul k
    simpa [M, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hk
  have hsub_mem : subVec a J' ∈ approxSubspace (subMatrix V J') := by
    refine mem_approxSubspace_iff.mpr ⟨u, ?_⟩
    ext ⟨j, hj⟩
    let k : n := e.symm ⟨j, hJ'K hj⟩
    have hrow_k : row k = j := by
      change (e (e.symm ⟨j, hJ'K hj⟩)).1 = j
      simp
    rw [subMatrix_mulVec, subVec_apply]
    change (V *ᵥ u) j = a j
    rw [← hrow_k, hmul_row k]
  have hzero : subsetChebError V a J' = 0 := by
    rw [subsetChebError_def, chebApproxError_eq_zero_iff]
    exact hsub_mem
  have ha_mem : a ∈ approxSubspace V := by
    rw [← chebApproxError_eq_zero_iff, ← (isCharacteristicSet_iff.mp hJ').1, hzero]
  exact ha ha_mem

/-- Combined existence and cardinality bounds for characteristic sets of Chebyshev systems
(`arXiv:2201.12301`, Sec. 3.2, Theorem 6 at lines 446–451). -/
theorem exists_characteristicSet_chebyshev [Fintype m] [Fintype n] {V : Matrix m n 𝕜}
    (hV : IsChebyshevSystem V) (hle : Fintype.card n ≤ Fintype.card m) {a : m → 𝕜}
    (ha : a ∉ approxSubspace V) :
    ∃ J' : Finset m, IsCharacteristicSet V a J' ∧
      Fintype.card n + 1 ≤ J'.card ∧ J'.card ≤ Module.finrank ℝ (n → 𝕜) + 1 := by
  have hlin : LinearIndependent 𝕜 V.col :=
    hV.linearIndependent_col (by simpa only [Nat.card_eq_fintype_card] using hle)
  obtain ⟨J', hJ', hle_card⟩ := exists_characteristicSet hlin a
  exact ⟨J', hJ', hJ'.card_ge_of_chebyshev hV hle ha, hle_card⟩

/-- Complex Chebyshev system characteristic set existence with `r + 1 ≤ J'.card ≤ 2r + 1`. -/
theorem exists_characteristicSet_chebyshev_complex [Fintype m] [Fintype n] {V : Matrix m n ℂ}
    (hV : IsChebyshevSystem V) (hle : Fintype.card n ≤ Fintype.card m) {a : m → ℂ}
    (ha : a ∉ approxSubspace V) :
    ∃ J' : Finset m, IsCharacteristicSet V a J' ∧
      Fintype.card n + 1 ≤ J'.card ∧ J'.card ≤ 2 * Fintype.card n + 1 := by
  have hdim : Module.finrank ℝ (n → ℂ) = 2 * Fintype.card n := finrank_real_pi_complex
  simpa only [hdim] using exists_characteristicSet_chebyshev hV hle ha

/-- Helper: restricting `V` and `a` to `J'`, then to `K₀ : Finset J'`, yields the same
Chebyshev error as restricting directly to `K₀.image Subtype.val`. -/
private lemma subsetChebError_image_val [Fintype n] (V : Matrix m n 𝕜) (a : m → 𝕜)
    (J' : Finset m) (K₀ : Finset J') [DecidableEq m] :
    subsetChebError V a (K₀.image Subtype.val) =
      subsetChebError (subMatrix V J') (subVec a J') K₀ := by
  rw [subsetChebError_def, subsetChebError_def, chebApproxError_eq_sInf, chebApproxError_eq_sInf]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun u ↦ ?_
  have hnorm : ‖subVec a (K₀.image Subtype.val) - subMatrix V (K₀.image Subtype.val) *ᵥ u‖ =
      ‖subVec (subVec a J') K₀ - subMatrix (subMatrix V J') K₀ *ᵥ u‖ := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      rintro ⟨j, hj⟩
      obtain ⟨y, hyK, rfl⟩ := Finset.mem_image.mp hj
      have hpt : (subVec a (K₀.image Subtype.val) - subMatrix V (K₀.image Subtype.val) *ᵥ u)
          ⟨y.1, hj⟩ =
          (subVec (subVec a J') K₀ - subMatrix (subMatrix V J') K₀ *ᵥ u) ⟨y, hyK⟩ := by
        simp [subVec_apply, subMatrix_mulVec]
      rw [hpt]
      exact norm_le_pi_norm (subVec (subVec a J') K₀ - subMatrix (subMatrix V J') K₀ *ᵥ u)
        ⟨y, hyK⟩
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      rintro ⟨y, hyK⟩
      have hy_img : y.1 ∈ K₀.image Subtype.val := Finset.mem_image_of_mem Subtype.val hyK
      have hpt : (subVec (subVec a J') K₀ - subMatrix (subMatrix V J') K₀ *ᵥ u) ⟨y, hyK⟩ =
          (subVec a (K₀.image Subtype.val) - subMatrix V (K₀.image Subtype.val) *ᵥ u)
            ⟨y.1, hy_img⟩ := by
        simp [subVec_apply, subMatrix_mulVec]
      rw [hpt]
      exact norm_le_pi_norm
        (subVec a (K₀.image Subtype.val) - subMatrix V (K₀.image Subtype.val) *ᵥ u)
        ⟨y.1, hy_img⟩
  rw [hnorm]

/-- In the real Chebyshev case (`𝕜 = ℝ`, `a ∉ approxSubspace V`), every characteristic set has
cardinality exactly `Fintype.card n + 1`. -/
theorem IsCharacteristicSet.card_eq_of_real_chebyshev [Fintype m] [Fintype n] {V : Matrix m n ℝ}
    (hV : IsChebyshevSystem V) (hle : Fintype.card n ≤ Fintype.card m) {a : m → ℝ}
    (ha : a ∉ approxSubspace V) {J' : Finset m} (hJ' : IsCharacteristicSet V a J') :
    J'.card = Fintype.card n + 1 := by
  classical
  have hge : Fintype.card n + 1 ≤ J'.card := hJ'.card_ge_of_chebyshev hV hle ha
  refine le_antisymm ?_ hge
  have hsub_cheb : IsChebyshevSystem (subMatrix V J') := by
    rw [isChebyshevSystem_iff_det_ne_zero]
    intro row
    let row' : n ↪ m := row.trans (Function.Embedding.subtype _)
    have hmat : (subMatrix V J').submatrix row id = V.submatrix row' id := by
      ext i j
      simp [subMatrix_apply, row']
    rw [hmat]
    exact (isChebyshevSystem_iff_det_ne_zero V).mp hV row'
  have hsub_lin : LinearIndependent ℝ (subMatrix V J').col :=
    hsub_cheb.linearIndependent_col (by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact (Nat.le_succ _).trans hge)
  obtain ⟨K₀, hK₀, hK₀_card⟩ := exists_characteristicSet_real hsub_lin (subVec a J')
  let K : Finset m := K₀.image Subtype.val
  have hK_sub : K ⊆ J' := by
    intro j hj
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
    exact y.2
  have hK_err : subsetChebError V a K = chebApproxError V a := by
    rw [subsetChebError_image_val, (isCharacteristicSet_iff.mp hK₀).1, ← subsetChebError_def,
      (isCharacteristicSet_iff.mp hJ').1]
  by_contra hlt
  have hK_card : K.card < J'.card :=
    (Finset.card_image_le.trans hK₀_card).trans_lt (not_le.mp hlt)
  have hK_ssub : K ⊂ J' := Finset.ssubset_iff_subset_ne.mpr
    ⟨hK_sub, fun heq ↦ hK_card.ne (congrArg Finset.card heq)⟩
  exact ((isCharacteristicSet_iff.mp hJ').2 K hK_ssub).ne hK_err

/-- Real Chebyshev system characteristic set existence with exact cardinality
`Fintype.card n + 1`. -/
theorem exists_characteristicSet_chebyshev_real [Fintype m] [Fintype n] {V : Matrix m n ℝ}
    (hV : IsChebyshevSystem V) (hle : Fintype.card n ≤ Fintype.card m) {a : m → ℝ}
    (ha : a ∉ approxSubspace V) :
    ∃ J' : Finset m, IsCharacteristicSet V a J' ∧ J'.card = Fintype.card n + 1 := by
  obtain ⟨J', hJ', _, _⟩ := exists_characteristicSet_chebyshev hV hle ha
  exact ⟨J', hJ', hJ'.card_eq_of_real_chebyshev hV hle ha⟩

end CharacteristicSets

end Papers.arxiv_2201_12301
