module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Arreche, Yi Zhang, "Mahler
   discrete residues and summability for rational functions", arXiv:2202.09805 (v1),
   https://arxiv.org/abs/2202.09805, DOI: https://doi.org/10.1145/3476446.3536186. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09805.Basic
public import Papers.arxiv_2202_09805.Decomposition
public import Papers.arxiv_2202_09805.TrajectoriesAndTrees
public import Papers.arxiv_2202_09805.MahlerCoefficients
public import Papers.arxiv_2202_09805.SupportAndDispersion
public import Papers.arxiv_2202_09805.LaurentResidues
public import Papers.arxiv_2202_09805.CyclicOperators
public import Papers.arxiv_2202_09805.NonTorsionResidues
public import Papers.arxiv_2202_09805.TorsionResidues
public import Papers.arxiv_2202_09805.TorsionReduction

/-!
# Main Theorem and Constructive Mahler Reduction

Unified Mahler discrete residues at Mahler trees, the Main Theorem characterizing Mahler
summability of rational functions by the vanishing of all Mahler discrete residues (`thm:main`),
and the constructive Mahler reduction `\bar{f} = f + Δ(g)` (`sec:reduction`), proven under
standard Lean axioms.

## Main declarations

* `treeResidue`: unified Mahler discrete residue `dres(f, τ, k) ∈ Kˣ →₀ K` at any Mahler tree
  `τ ∈ 𝒯_M` (`defn:non-torsion-residues` and `defn:torsion-residues`).
* `isMahlerSummable_treeProj_iff`: `f_τ` is Mahler summable iff `treeResidue sys hp f τ k = 0`
  for all `k : ℕ` (`prop:tree-residues`).
* `isMahlerSummable_iff_residues_eq_zero` and
  `isMahlerSummable_iff_canonical_residues_eq_zero`: Main Theorem (`thm:main`), proving that
  `f ∈ K(x)` is Mahler summable iff `dres(f, ∞) = 0` and `dres(f, τ, k) = 0` for all
  `τ ∈ 𝒯_M` and `k : ℕ`.
* `mahlerCert` and `mahlerRem`: constructive global Mahler certificate `g ∈ K(x)` and Mahler
  reduction `\bar{f} = f + Δ(g)` (`eq:mahler-reduction`, `sec:reduction`).
* `mahlerRem_eq_zero_iff_isMahlerSummable` and `mahlerRem_smul`: kernel characterization
  `\bar{f} = 0 ↔ IsMahlerSummable p hp f` and scalar homogeneity `\overline{c • f} = c • \bar{f}`.
* `mahlerReduction_not_additive`: counterexample showing `\bar{f}_1 \tilde{+} \bar{f}_2` is not
  well-defined (`sec:reduction`).

## Source correspondence

* Section 1 (`arXiv:2202.09805v1`, `sec:introduction`): `thm:main`, `eq:mahler-reduction`.
* Section 4.3 (`arXiv:2202.09805v1`, `sec:proof`): `prop:tree-residues` and proof of `thm:main`.
* Section 4.4 (`arXiv:2202.09805v1`, `sec:reduction`): `mahlerCert`, `mahlerRem`,
  `mahlerRem_eq_zero_iff_isMahlerSummable`, `mahlerRem_smul`, `mahlerReduction_not_additive`.
-/

public section

namespace Papers.arxiv_2202_09805

open Polynomial RatFunc LaurentPolynomial

section UnifiedTreeResiduesAndMainTheorem

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Unified Mahler discrete residue `dres(f, τ, k) ∈ Kˣ →₀ K` at any Mahler tree `τ ∈ 𝒯_M`,
dispatching to `torsionResidue` when `τ ⊂ Kˣ_t` (`defn:torsion-residues`) and
`nonTorsionResidue` when `τ ⊄ Kˣ_t` (`defn:non-torsion-residues`). -/
noncomputable def treeResidue {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) (k : ℕ) : Kˣ →₀ K := by
  classical
  exact if IsTorsionTree τ then torsionResidue sys hp f τ k
  else nonTorsionResidue sys hp f τ k

lemma treeResidue_of_isTorsionTree {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} (htor : IsTorsionTree τ) (k : ℕ) :
    treeResidue sys hp f τ k = torsionResidue sys hp f τ k := by
  classical
  dsimp only [treeResidue]
  exact ite_eq_left_iff.mpr fun h ↦ absurd htor h

lemma treeResidue_of_not_isTorsionTree {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)} (htor : ¬ IsTorsionTree τ) (k : ℕ) :
    treeResidue sys hp f τ k = nonTorsionResidue sys hp f τ k := by
  classical
  dsimp only [treeResidue]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h htor

@[simp]
lemma treeResidue_zero_order {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    treeResidue sys hp f τ 0 = 0 := by
  classical
  dsimp only [treeResidue]
  split_ifs
  · exact torsionResidue_zero_order sys hp f τ
  · exact nonTorsionResidue_eq_zero_of_zero sys hp f τ

lemma treeResidue_eq_zero_of_notMem_mahlerSupp {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) {τ : MahlerTree K p (by omega)}
    (hsupp : some τ ∉ mahlerSupp (by omega) f) (k : ℕ) :
    treeResidue sys hp f τ k = 0 := by
  classical
  dsimp only [treeResidue]
  split_ifs
  · exact torsionResidue_eq_zero_of_notMem_mahlerSupp sys hp f hsupp k
  · exact nonTorsionResidue_eq_zero_of_notMem_mahlerSupp sys hp f hsupp k

/-- **Proposition `prop:tree-residues` (`arXiv:2202.09805v1`)**: for any `f ∈ K(x)` and any
Mahler tree `τ ∈ 𝒯_M`, the `τ`-component `f_τ` is Mahler summable if and only if
`dres(f, τ, k) = 0` for every `k : ℕ`. -/
theorem isMahlerSummable_treeProj_iff {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    IsMahlerSummable p (by omega) (treeProj (by omega) τ f) ↔
      ∀ k : ℕ, treeResidue sys hp f τ k = 0 := by
  by_cases htor : IsTorsionTree τ
  · simp_rw [treeResidue_of_isTorsionTree sys hp f htor]
    exact isMahlerSummable_treeProj_iff_of_isTorsionTree sys hp f htor
  · simp_rw [treeResidue_of_not_isTorsionTree sys hp f htor]
    exact isMahlerSummable_treeProj_iff_of_not_isTorsionTree sys hp f htor

/-- **Main Theorem `thm:main` (`arXiv:2202.09805v1`)**: a rational function `f ∈ K(x)` over an
algebraically closed field `K` of characteristic zero (`2 ≤ p`) is Mahler summable if and only if
all of its Mahler discrete residues vanish: `dres(f, ∞) = 0` and `dres(f, τ, k) = 0` for every
`τ ∈ 𝒯_M` and `k : ℕ`. -/
theorem isMahlerSummable_iff_residues_eq_zero {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K) :
    IsMahlerSummable p (by omega) f ↔
      laurentResidue p hp (laurentPart f) = 0 ∧
        ∀ (τ : MahlerTree K p (by omega)) (k : ℕ), treeResidue sys hp f τ k = 0 := by
  have hp1 : 1 ≤ p := by omega
  rw [isMahlerSummable_iff_laurent_and_tree hp1 f,
    exists_laurentMahlerDelta_eq_iff_laurentResidue_eq_zero p hp (laurentPart f)]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨gT, hgT⟩ τ k
    have hgT' : treePart f = mahlerDelta p hp1 (treePart gT) := by
      rw [← treePart_mahlerDelta, hgT, treePart_of_isTreeRatFunc (isTreeRatFunc_treePart f)]
    have hτ : IsMahlerSummable p hp1 (treeProj hp1 τ f) :=
      ⟨treeProj hp1 τ gT, ((treePart_mahlerDelta_eq_iff_treeProj hp1 f gT).mp hgT' τ).symm⟩
    exact (isMahlerSummable_treeProj_iff sys hp f τ).mp hτ k
  · intro hall
    have hτ : ∀ τ : MahlerTree K p hp1, IsMahlerSummable p hp1 (treeProj hp1 τ f) :=
      fun τ ↦ (isMahlerSummable_treeProj_iff sys hp f τ).mpr (hall τ)
    choose g_of hg_of using hτ
    let S : Finset (MahlerTree K p hp1) := (poleSet f).image (mahlerTreeOf p hp1)
    let gT : RatFunc K := ∑ τ ∈ S, treeProj hp1 τ (g_of τ)
    have hgT_tree : IsTreeRatFunc gT := by
      refine Finset.sum_induction _ _ (fun _ _ ha hb ↦ ha.add hb) isTreeRatFunc_zero fun τ _ ↦ ?_
      exact ((mem_treeSubspace_iff hp1 τ _).mp (treeProj_mem_treeSubspace hp1 τ _)).1
    refine ⟨gT, ?_⟩
    rw [Eq.comm, ← treePart_of_isTreeRatFunc hgT_tree, treePart_mahlerDelta_eq_iff_treeProj hp1]
    intro τ
    by_cases hτ_mem : τ ∈ S
    · have hproj_sum : treeProj hp1 τ gT = treeProj hp1 τ (g_of τ) := by
        dsimp only [gT]
        rw [map_sum, Finset.sum_eq_single τ]
        · exact (mem_treeSubspace_iff_treeProj_eq hp1 τ _).mp
            (treeProj_mem_treeSubspace hp1 τ (g_of τ))
        · intro τ' _ hne
          refine eq_of_isTreeRatFunc_of_pfCoeff_eq (isTreeRatFunc_treeProj hp1 τ _)
            isTreeRatFunc_zero fun α k ↦ ?_
          rw [pfCoeff_treeProj, pfCoeff_treeProj, pfCoeff_zero]
          split_ifs with h1 h2
          · exact absurd (h2.symm.trans h1) hne
          · rfl
          · rfl
        · intro hnot
          exact absurd hτ_mem hnot
      rw [hproj_sum, ← treeProj_mahlerDelta, hg_of τ,
        (mem_treeSubspace_iff_treeProj_eq hp1 τ _).mp (treeProj_mem_treeSubspace hp1 τ f)]
    · have hsing_empty : singSupp hp1 f τ = ∅ := by
        ext α
        simp only [mem_singSupp_iff, Finset.notMem_empty, iff_false, not_and]
        exact fun hα ht ↦ hτ_mem (ht ▸ Finset.mem_image_of_mem _ hα)
      have hfτ0 : treeProj hp1 τ f = 0 := by
        rw [treeProj_apply, hsing_empty, Finset.sum_empty]
      have hproj_sum : treeProj hp1 τ gT = 0 := by
        dsimp only [gT]
        rw [map_sum]
        refine Finset.sum_eq_zero fun τ' hτ' ↦ ?_
        have hne : τ' ≠ τ := fun heq ↦ hτ_mem (heq ▸ hτ')
        refine eq_of_isTreeRatFunc_of_pfCoeff_eq (isTreeRatFunc_treeProj hp1 τ _)
          isTreeRatFunc_zero fun α k ↦ ?_
        rw [pfCoeff_treeProj, pfCoeff_treeProj, pfCoeff_zero]
        split_ifs with h1 h2
        · exact absurd (h2.symm.trans h1) hne
        · rfl
        · rfl
      rw [hfτ0, hproj_sum, map_zero]

/-- Main Theorem `thm:main` instantiated with `canonicalCompatibleRoots K p hp`. -/
theorem isMahlerSummable_iff_canonical_residues_eq_zero {p : ℕ} (hp : 2 ≤ p) (f : RatFunc K) :
    IsMahlerSummable p (by omega) f ↔
      laurentResidue p hp (laurentPart f) = 0 ∧
        ∀ (τ : MahlerTree K p (by omega)) (k : ℕ),
          treeResidue (canonicalCompatibleRoots K p hp) hp f τ k = 0 :=
  isMahlerSummable_iff_residues_eq_zero (canonicalCompatibleRoots K p hp) hp f

end UnifiedTreeResiduesAndMainTheorem

section MahlerReduction

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Unified tree Mahler certificate `g_τ^{(h)} ∈ K(x)_τ` (`rem:tree-remainder`). -/
noncomputable def treeCert {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) : RatFunc K := by
  classical
  exact if IsTorsionTree τ then torsionTreeCert sys hp f τ
  else nonTorsionTreeCert sys hp f τ

/-- Unified tree Mahler remainder `\bar{f}_τ^{(h)} = f_τ + Δ(g_τ^{(h)})`
(`rem:tree-remainder`, `eq:last-f-bar`). -/
@[expose]
noncomputable def treeRem {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) : RatFunc K :=
  treeProj (by omega) τ f + mahlerDelta p (by omega) (treeCert sys hp f τ)

lemma treeCert_mem_treeSubspace {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    treeCert sys hp f τ ∈ treeSubspace (by omega) τ := by
  classical
  dsimp only [treeCert]
  split_ifs
  · exact torsionTreeCert_mem_treeSubspace sys hp f τ
  · exact nonTorsionTreeCert_mem_treeSubspace sys hp f τ

lemma treeRem_mem_treeSubspace {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    treeRem sys hp f τ ∈ treeSubspace (by omega) τ := by
  have hp1 : 1 ≤ p := by omega
  rw [treeRem, mahlerDelta_apply, sub_eq_add_neg]
  refine (treeSubspace hp1 τ).add_mem (treeProj_mem_treeSubspace hp1 τ f) ?_
  refine (treeSubspace hp1 τ).add_mem ?_
    ((treeSubspace hp1 τ).neg_mem (treeCert_mem_treeSubspace sys hp f τ))
  exact mahlerOp_mem_treeSubspace hp1 (treeCert_mem_treeSubspace sys hp f τ)

lemma treeRem_eq_zero_iff {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p)
    (f : RatFunc K) (τ : MahlerTree K p (by omega)) :
    treeRem sys hp f τ = 0 ↔ ∀ k : ℕ, treeResidue sys hp f τ k = 0 := by
  classical
  by_cases htor : IsTorsionTree τ
  · have hrem : treeRem sys hp f τ = torsionTreeRem sys hp f τ := by
      rw [treeRem, torsionTreeRem_def, treeCert, ite_eq_left_iff.mpr fun h ↦ absurd htor h]
    rw [hrem]
    simp_rw [treeResidue_of_isTorsionTree sys hp f htor]
    exact torsionTreeRem_eq_zero_iff sys hp f htor
  · have hrem : treeRem sys hp f τ = nonTorsionTreeRem sys hp f τ := by
      rw [treeRem, nonTorsionTreeRem_def, treeCert, ite_eq_right_iff.mpr fun h ↦ absurd h htor]
    rw [hrem]
    simp_rw [treeResidue_of_not_isTorsionTree sys hp f htor]
    exact nonTorsionTreeRem_eq_zero_iff sys hp f htor

/-- Global constructive Mahler certificate `g = g_L + g_T ∈ K(x)` (`sec:reduction`). -/
noncomputable def mahlerCert {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K) : RatFunc K := by
  classical
  exact laurentToRatFunc (laurentCert p hp (laurentPart f)) +
    ∑ τ ∈ (poleSet f).image (mahlerTreeOf p (by omega)), treeCert sys hp f τ

/-- Global Mahler reduction `\bar{f} = \nabla(f) = f + Δ(g) ∈ K(x)`
(`eq:mahler-reduction`, `sec:reduction`). -/
noncomputable def mahlerRem {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K) : RatFunc K :=
  f + mahlerDelta p (by omega) (mahlerCert sys hp f)

lemma isTreeRatFunc_sum_treeCert {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K) :
    IsTreeRatFunc
      (∑ τ ∈ (poleSet f).image (mahlerTreeOf p (by omega)), treeCert sys hp f τ) := by
  refine Finset.sum_induction _ _ (fun _ _ ha hb ↦ ha.add hb) isTreeRatFunc_zero fun τ _ ↦ ?_
  exact ((mem_treeSubspace_iff (by omega) τ _).mp (treeCert_mem_treeSubspace sys hp f τ)).1

/-- Laurent component of `mahlerCert sys hp f` (`sec:reduction`). -/
theorem laurentPart_mahlerCert {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K) :
    laurentPart (mahlerCert sys hp f) = laurentCert p hp (laurentPart f) := by
  rw [mahlerCert, map_add, laurentPart_laurentToRatFunc,
    laurentPart_of_isTreeRatFunc (isTreeRatFunc_sum_treeCert sys hp f), add_zero]

/-- Tree component of `mahlerCert sys hp f` (`sec:reduction`). -/
theorem treePart_mahlerCert {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K) :
    treePart (mahlerCert sys hp f) =
      ∑ τ ∈ (poleSet f).image (mahlerTreeOf p (by omega)), treeCert sys hp f τ := by
  rw [mahlerCert, map_add, treePart_laurentToRatFunc, zero_add,
    treePart_of_isTreeRatFunc (isTreeRatFunc_sum_treeCert sys hp f)]

/-- Laurent component of `mahlerRem sys hp f` equals `laurentRem p hp (laurentPart f)`
(`sec:reduction`). -/
theorem laurentPart_mahlerRem {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K) :
    laurentPart (mahlerRem sys hp f) = laurentRem p hp (laurentPart f) := by
  rw [mahlerRem, map_add, laurentPart_mahlerDelta, laurentPart_mahlerCert,
    laurentRem_eq_add_laurentMahlerDelta]

/-- Tree component of `mahlerRem sys hp f` equals the sum of `treeRem sys hp f τ`
(`sec:reduction`). -/
theorem treePart_mahlerRem {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K) :
    treePart (mahlerRem sys hp f) =
      ∑ τ ∈ (poleSet f).image (mahlerTreeOf p (by omega)), treeRem sys hp f τ := by
  have hp1 : 1 ≤ p := by omega
  rw [mahlerRem, map_add, treePart_mahlerDelta, treePart_mahlerCert,
    ← sum_treeProj_eq_treePart hp1 f, map_sum, ← Finset.sum_add_distrib]
  rfl

/-- **Equation `eq:mahler-reduction` and Section 4.4 (`sec:reduction`)**: `f ∈ K(x)` is Mahler
summable if and only if its Mahler reduction `\bar{f} = mahlerRem sys hp f` is zero. -/
theorem isMahlerSummable_iff_mahlerRem_eq_zero {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (f : RatFunc K) :
    IsMahlerSummable p (by omega) f ↔ mahlerRem sys hp f = 0 := by
  have hp1 : 1 ≤ p := by omega
  rw [isMahlerSummable_iff_residues_eq_zero sys hp f, ← laurentRem_eq_zero_iff p hp (laurentPart f),
    ← laurentPart_mahlerRem sys hp f]
  constructor
  · rintro ⟨hL, hT⟩
    rw [← laurentToRatFunc_laurentPart_add_treePart (mahlerRem sys hp f), hL, map_zero, zero_add,
      treePart_mahlerRem]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    exact (treeRem_eq_zero_iff sys hp f τ).mpr (hT τ)
  · intro hrem0
    refine ⟨by rw [hrem0, map_zero], fun τ ↦ ?_⟩
    rw [← treeRem_eq_zero_iff sys hp f τ]
    by_cases hτ : τ ∈ (poleSet f).image (mahlerTreeOf p hp1)
    · have hproj0 : treeProj hp1 τ (treePart (mahlerRem sys hp f)) = 0 := by
        rw [hrem0, map_zero, map_zero]
      rw [treePart_mahlerRem, map_sum, Finset.sum_eq_single τ] at hproj0
      · rwa [(mem_treeSubspace_iff_treeProj_eq hp1 τ _).mp (treeRem_mem_treeSubspace sys hp f τ)]
          at hproj0
      · intro τ' _ hne
        refine eq_of_isTreeRatFunc_of_pfCoeff_eq (isTreeRatFunc_treeProj hp1 τ _)
          isTreeRatFunc_zero fun α k ↦ ?_
        have hmem' := (mem_treeSubspace_iff hp1 τ' _).mp (treeRem_mem_treeSubspace sys hp f τ')
        rw [pfCoeff_treeProj, pfCoeff_zero]
        split_ifs with htree
        · exact pfCoeff_eq_zero_of_notMem_poleSet
            (fun hpole ↦ hne ((hmem'.2 α hpole).symm.trans htree)) k
        · rfl
      · intro hnot; exact absurd hτ hnot
    · have hsupp : some τ ∉ mahlerSupp hp1 f := by
        intro hs
        obtain ⟨α, hα⟩ := (mem_mahlerSupp_some_iff hp1 f τ).mp hs
        rw [mem_singSupp_iff] at hα
        exact hτ (hα.2 ▸ Finset.mem_image_of_mem _ hα.1)
      exact (treeRem_eq_zero_iff sys hp f τ).mpr
        (treeResidue_eq_zero_of_notMem_mahlerSupp sys hp f hsupp)

/-- **Section 4.4 (`sec:reduction`)**: scalar homogeneity `\overline{c \cdot f} = c \cdot \bar{f}`
of the global Mahler reduction. -/
theorem mahlerRem_smul {p : ℕ}
    (sys : CompatibleRootsOfUnity K p) (hp : 2 ≤ p) (c : K) (f : RatFunc K) :
    mahlerRem sys hp (c • f) = c • mahlerRem sys hp f := by
  classical
  have hp1 : 1 ≤ p := by omega
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, zero_smul, ← isMahlerSummable_iff_mahlerRem_eq_zero]
    exact ⟨0, map_zero _⟩
  · have hpole_eq : poleSet (c • f) = poleSet f := by
      ext α
      simp only [mem_poleSet_iff_exists_pfCoeff_ne_zero, pfCoeff_smul, mul_ne_zero_iff,
        hc, ne_eq, not_false_eq_true, true_and]
    have hord_eq : ∀ α : Kˣ, poleOrder (c • f) α = poleOrder f α := by
      intro α
      by_cases hα : α ∈ poleSet f
      · have hα' : α ∈ poleSet (c • f) := hpole_eq ▸ hα
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          have h0 := pfCoeff_eq_zero_of_poleOrder_lt hgt
          exact pfCoeff_poleOrder_ne_zero_of_mem_poleSet hα' (by rw [pfCoeff_smul, h0, mul_zero])
        · by_contra hgt
          push Not at hgt
          have h0 : pfCoeff (c • f) α (poleOrder f α) = 0 :=
            pfCoeff_eq_zero_of_poleOrder_lt hgt
          rw [pfCoeff_smul] at h0
          exact pfCoeff_poleOrder_ne_zero_of_mem_poleSet hα ((mul_eq_zero.mp h0).resolve_left hc)
      · have hα' : α ∉ poleSet (c • f) := hpole_eq ▸ hα
        have hpos1 := (poleOrder_pos_iff (c • f) α).not.mpr hα'
        have hpos2 := (poleOrder_pos_iff f α).not.mpr hα
        omega
    have hsing_eq : ∀ τ : MahlerTree K p hp1, singSupp hp1 (c • f) τ = singSupp hp1 f τ := by
      intro τ
      ext α
      simp only [mem_singSupp_iff, hpole_eq]
    have hsupp_eq : mahlerSupp hp1 (c • f) = mahlerSupp hp1 f := by
      ext pt
      cases pt with
      | none =>
        simp only [mem_mahlerSupp_none_iff, map_smul, ne_eq, smul_eq_zero, hc, false_or]
      | some τ =>
        simp only [mem_mahlerSupp_some_iff, hsing_eq]
    have hnt_h : ∀ τ, nonTorsionHeight sys hp (c • f) τ = nonTorsionHeight sys hp f τ := by
      intro τ
      by_cases hcond : ¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 f
      · have hcond' : ¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 (c • f) :=
          ⟨hcond.1, hsupp_eq ▸ hcond.2⟩
        rw [nonTorsionHeight_of_cond sys hp hcond'.1 hcond'.2,
          nonTorsionHeight_of_cond sys hp hcond.1 hcond.2]
        simp only [hsing_eq]
      · have hcond' : ¬ (¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 (c • f)) :=
          fun h ↦ hcond ⟨h.1, hsupp_eq ▸ h.2⟩
        rw [nonTorsionHeight_of_not_cond sys hp _ τ hcond',
          nonTorsionHeight_of_not_cond sys hp _ τ hcond]
    have hnt_a : ∀ τ, nonTorsionAnchor sys hp (c • f) τ = nonTorsionAnchor sys hp f τ := by
      intro τ
      by_cases hcond : ¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 f
      · have hcond' : ¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 (c • f) :=
          ⟨hcond.1, hsupp_eq ▸ hcond.2⟩
        rw [nonTorsionAnchor_of_cond sys hp hcond'.1 hcond'.2,
          nonTorsionAnchor_of_cond sys hp hcond.1 hcond.2]
        simp only [hsing_eq, hnt_h]
      · have hcond' : ¬ (¬ IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 (c • f)) :=
          fun h ↦ hcond ⟨h.1, hsupp_eq ▸ h.2⟩
        rw [nonTorsionAnchor_of_not_cond sys hp _ τ hcond',
          nonTorsionAnchor_of_not_cond sys hp _ τ hcond]
    have hnt_m : ∀ τ, nonTorsionMaxOrder hp (c • f) τ = nonTorsionMaxOrder hp f τ := by
      intro τ
      rw [nonTorsionMaxOrder_def, nonTorsionMaxOrder_def]
      simp only [hsing_eq]
      exact Finset.sup_congr rfl fun α _ ↦ hord_eq α
    have ht_h : ∀ τ, torsionHeight hp (c • f) τ = torsionHeight hp f τ := by
      intro τ
      by_cases hcond : IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 f
      · have hcond' : IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 (c • f) :=
          ⟨hcond.1, hsupp_eq ▸ hcond.2⟩
        obtain ⟨hmem1, hmin1⟩ := torsionHeight_spec hp (c • f) hcond'.1 hcond'.2
        obtain ⟨hmem2, hmin2⟩ := torsionHeight_spec hp f hcond.1 hcond.2
        exact le_antisymm
          (not_lt.mp fun hlt ↦ hmin1 _ hlt fun α hα ↦ hmem2 α (hsing_eq τ ▸ hα))
          (not_lt.mp fun hlt ↦ hmin2 _ hlt fun α hα ↦ hmem1 α ((hsing_eq τ).symm ▸ hα))
      · have hcond' : ¬ (IsTorsionTree τ ∧ some τ ∈ mahlerSupp hp1 (c • f)) :=
          fun h ↦ hcond ⟨h.1, hsupp_eq ▸ h.2⟩
        rw [torsionHeight_of_not_cond hp _ τ hcond', torsionHeight_of_not_cond hp _ τ hcond]
    have ht_m : ∀ τ, torsionMaxOrder hp (c • f) τ = torsionMaxOrder hp f τ := by
      intro τ
      rw [torsionMaxOrder_def, torsionMaxOrder_def]
      simp only [hsing_eq]
      exact Finset.sup_congr rfl fun α _ ↦ hord_eq α
    have hnt_hat : ∀ (τ : MahlerTree K p hp1) (γ : Kˣ) (h m k n : ℕ) (i : ZMod (p ^ n)),
        nonTorsionHatCoeff sys hp (c • f) τ γ h m k n i =
          c * nonTorsionHatCoeff sys hp f τ γ h m k n i := by
      intro τ γ h m k n i
      induction n generalizing k with
      | zero =>
        simp only [nonTorsionHatCoeff_zero, nonTorsionCoeff_def, pfCoeff_smul]
      | succ n ih =>
        rw [nonTorsionHatCoeff_succ, nonTorsionHatCoeff_succ, nonTorsionCoeff_def,
          nonTorsionCoeff_def, pfCoeff_smul, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [ih s]
        ring
    have ht_inv : ∀ (τ : MahlerTree K p hp1) {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
        (m k : ℕ) (l : ZMod (cycleLength τ)),
        torsionCyclicInvCoeff sys hp (c • f) τ hγ m k l =
          c * torsionCyclicInvCoeff sys hp f τ hγ m k l := by
      intro τ γ hγ m k l
      by_cases hk : 1 ≤ k ∧ k ≤ m
      · rw [torsionCyclicInvCoeff_def, torsionCyclicInvCoeff_def,
          dite_eq_left hk, dite_eq_left hk]
        have hd_smul :
            (fun p₀ : Fin m × ZMod (cycleLength τ) ↦
              torsionCoeff sys hp (c • f) τ γ (p₀.1.1 + 1) 0 0 p₀.2) =
            c • (fun p₀ : Fin m × ZMod (cycleLength τ) ↦
              torsionCoeff sys hp f τ γ (p₀.1.1 + 1) 0 0 p₀.2) := by
          ext p₀
          simp only [Pi.smul_apply, smul_eq_mul, torsionCoeff_def, pfCoeff_smul]
        rw [hd_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      · rw [torsionCyclicInvCoeff_def, torsionCyclicInvCoeff_def,
          dite_eq_right_iff.mpr (fun h ↦ absurd h hk),
          dite_eq_right_iff.mpr (fun h ↦ absurd h hk), mul_zero]
    have ht_hat : ∀ (τ : MahlerTree K p hp1) {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ)
        (m k n : ℕ) (i : ZMod (p ^ n)) (l : ZMod (cycleLength τ)),
        torsionHatCoeff sys hp (c • f) hγ m k n i l =
          c * torsionHatCoeff sys hp f hγ m k n i l := by
      intro τ γ hγ m k n i l
      induction n generalizing k with
      | zero => rw [torsionHatCoeff_zero, torsionHatCoeff_zero, ht_inv]
      | succ n ih =>
        rw [torsionHatCoeff_succ, torsionHatCoeff_succ, torsionCoeff_def, torsionCoeff_def,
          pfCoeff_smul, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [ih s]
        ring
    have hcert_tree : ∀ τ : MahlerTree K p hp1,
        treeCert sys hp (c • f) τ = c • treeCert sys hp f τ := by
      intro τ
      dsimp only [treeCert]
      by_cases htor : IsTorsionTree τ
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd htor h),
          ite_eq_left_iff.mpr (fun h ↦ absurd htor h)]
        by_cases hsupp : some τ ∈ mahlerSupp hp1 f
        · have hsupp' : some τ ∈ mahlerSupp hp1 (c • f) := hsupp_eq ▸ hsupp
          rw [torsionTreeCert_of_cond sys hp htor hsupp',
            torsionTreeCert_of_cond sys hp htor hsupp]
          dsimp only
          rw [ht_h, ht_m]
          set hγ := (nonempty_mahlerCycle_of_isTorsionTree hp htor).some_mem
          induction (torsionHeight hp f τ) with
          | zero => simp
          | succ n ih =>
            rw [torsionTreeCertStep_succ, torsionTreeCertStep_succ, ih, smul_add,
              Finset.smul_sum]
            refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [ht_hat, map_mul, RatFunc.smul_eq_C_mul, mul_assoc]
        · have hsupp' : some τ ∉ mahlerSupp hp1 (c • f) := hsupp_eq ▸ hsupp
          rw [torsionTreeCert_of_not_cond sys hp _ τ (fun h ↦ absurd h.2 hsupp'),
            torsionTreeCert_of_not_cond sys hp _ τ (fun h ↦ absurd h.2 hsupp), smul_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htor),
          ite_eq_right_iff.mpr (fun h ↦ absurd h htor)]
        by_cases hsupp : some τ ∈ mahlerSupp hp1 f
        · have hsupp' : some τ ∈ mahlerSupp hp1 (c • f) := hsupp_eq ▸ hsupp
          rw [nonTorsionTreeCert_of_cond sys hp htor hsupp',
            nonTorsionTreeCert_of_cond sys hp htor hsupp, hnt_a, hnt_h, hnt_m]
          set h := nonTorsionHeight sys hp f τ
          have hstep : ∀ n : ℕ,
              nonTorsionTreeCertStep sys hp (c • f) τ (nonTorsionAnchor sys hp f τ) h
                (nonTorsionMaxOrder hp f τ) n =
              c • nonTorsionTreeCertStep sys hp f τ (nonTorsionAnchor sys hp f τ) h
                (nonTorsionMaxOrder hp f τ) n := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [nonTorsionTreeCertStep_succ, nonTorsionTreeCertStep_succ, ih, smul_add,
                Finset.smul_sum]
              refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hnt_hat, map_mul, RatFunc.smul_eq_C_mul, mul_assoc]
          exact hstep h
        · have hsupp' : some τ ∉ mahlerSupp hp1 (c • f) := hsupp_eq ▸ hsupp
          rw [nonTorsionTreeCert_of_not_cond sys hp _ τ (fun h ↦ absurd h.2 hsupp'),
            nonTorsionTreeCert_of_not_cond sys hp _ τ (fun h ↦ absurd h.2 hsupp), smul_zero]
    rw [← laurentToRatFunc_laurentPart_add_treePart (mahlerRem sys hp (c • f)),
      ← laurentToRatFunc_laurentPart_add_treePart (c • mahlerRem sys hp f),
      laurentPart_mahlerRem sys hp (c • f), map_smul laurentPart, map_smul laurentPart,
      laurentPart_mahlerRem sys hp f, laurentRem_smul, map_smul laurentToRatFunc,
      treePart_mahlerRem, map_smul treePart, treePart_mahlerRem, hpole_eq, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [treeRem, treeRem, map_smul, hcert_tree, map_smul, smul_add]

/-- **Section 4.4 (`sec:reduction`) counterexample**: for `p = 2`, `f₁ = x`, and
`f₂ = x^4 - x^2 = Δ(x^2)`, we have `\bar{f}_1 = x` and `\bar{f}_2 = 0`, yet
`\overline{f_1 + f_2} = x^4 \ne x = \overline{\bar{f}_1 + \bar{f}_2}`, showing that the
binary operation `\bar{f}_1 \tilde{+} \bar{f}_2 := \overline{f_1 + f_2}` is not well-defined on
`\{\bar{f} \mid f \in K(x)\}`. -/
theorem mahlerReduction_not_additive (sys : CompatibleRootsOfUnity K 2) :
    let f₁ : RatFunc K := RatFunc.X
    let f₂ : RatFunc K := (RatFunc.X : RatFunc K) ^ 4 - (RatFunc.X : RatFunc K) ^ 2
    mahlerRem sys (by omega) f₁ = f₁ ∧
      mahlerRem sys (by omega) f₂ = 0 ∧
      mahlerRem sys (by omega) (f₁ + f₂) = (RatFunc.X : RatFunc K) ^ 4 ∧
      mahlerRem sys (by omega) (f₁ + f₂) ≠
        mahlerRem sys (by omega) (mahlerRem sys (by omega) f₁ + mahlerRem sys (by omega) f₂) := by
  dsimp only
  have hp1 : 1 ≤ 2 := by omega
  have hp2 : 2 ≤ 2 := by omega
  let f₁ : RatFunc K := RatFunc.X
  let f₂ : RatFunc K := (RatFunc.X : RatFunc K) ^ 4 - (RatFunc.X : RatFunc K) ^ 2
  have hf₂_delta : f₂ = mahlerDelta 2 hp1 ((RatFunc.X : RatFunc K) ^ 2) := by
    rw [mahlerDelta_apply, map_pow, mahlerOp_X, ← pow_mul]
  have hrem₂ : mahlerRem sys hp2 f₂ = 0 :=
    (isMahlerSummable_iff_mahlerRem_eq_zero sys hp2 f₂).mp ⟨_, hf₂_delta.symm⟩
  have hf₁_laurent : f₁ = laurentToRatFunc (LaurentPolynomial.T 1) := by
    simp [f₁]
  have hf₁_tree : treePart f₁ = 0 := by
    rw [hf₁_laurent, treePart_laurentToRatFunc]
  have hf₁_poles : poleSet f₁ = ∅ := by
    ext α
    rw [mem_poleSet_iff_exists_pfCoeff_ne_zero]
    simp only [Finset.notMem_empty, iff_false, not_exists]
    intro k
    rw [← pfCoeff_treePart, hf₁_tree, pfCoeff_zero]
    simp
  have hf₁_lpart : laurentPart f₁ = LaurentPolynomial.T 1 := by
    rw [hf₁_laurent, laurentPart_laurentToRatFunc]
  have hi_ndvd : ¬ ((2 : ℤ) ∣ 1) := by decide
  let θ : Trajectory 2 := Trajectory.orbit 1 hi_ndvd
  have htraj1 : trajectoryOf 2 hp2 1 = θ :=
    eq_of_memTrajectory_both hp2 (mem_trajectoryOf_self 2 hp2 1) ⟨0, by norm_num⟩
  have hT1_supp :
      (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial K).coeff.support = {1} := by
    ext j
    simp only [Finsupp.mem_support_iff, LaurentPolynomial.T_apply, Finset.mem_singleton, ne_eq]
    split_ifs with h
    · simp [h.symm]
    · simp [Ne.symm h]
  have hT1_traj :
      laurentTrajSupport 2 hp2
        (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial K) = {θ} := by
    ext θ'
    simp [laurentTrajSupport_def, hT1_supp, htraj1]
  have hT1_ne : trajectoryProj 2 hp2 θ
      (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial K) ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : LaurentPolynomial K ↦ q.coeff 1) h0
    simp only [trajectoryProj_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    split_ifs at hc with hmem
    · simp [LaurentPolynomial.T_apply] at hc
    · exact hmem ⟨0, by norm_num⟩
  have hT1_max :
      laurentOrbitMaxExp 2 hp2 1 hi_ndvd
        (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial K) = 0 := by
    have hspec := laurentOrbitMaxExp_spec 2 hp2 hi_ndvd hT1_ne
    simp only [LaurentPolynomial.T_apply, one_mul, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not] at hspec
    have hpow : (2 : ℤ) ^ laurentOrbitMaxExp 2 hp2 1 hi_ndvd
        (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial K) = (2 : ℤ) ^ 0 := by
      simpa using hspec.symm
    exact Int.pow_right_injective (by decide : (1 : ℕ) < (2 : ℤ).natAbs) hpow
  have hT1_res :
      laurentResidue 2 hp2 (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial K) θ = 1 := by
    rw [laurentResidue_orbit_eq_sum_range 2 hp2 _ hi_ndvd
      (fun k hk ↦ laurentOrbitMaxExp_eq_zero_of_lt 2 hp2 hi_ndvd _ hk), hT1_max]
    rw [show Finset.range (0 + 1) = {0} by decide, Finset.sum_singleton]
    simp only [LaurentPolynomial.T_apply]
    norm_num
  have hT1_rem :
      laurentRem 2 hp2 (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial K) =
        LaurentPolynomial.T 1 := by
    rw [laurentRem_def, hT1_traj, Finset.sum_singleton,
      laurentThetaRem_orbit_of_ne_zero 2 hp2 hi_ndvd hT1_ne, hT1_res, hT1_max]
    simp
  have hrem₁ : mahlerRem sys hp2 f₁ = f₁ := by
    rw [← laurentToRatFunc_laurentPart_add_treePart (mahlerRem sys hp2 f₁),
      laurentPart_mahlerRem, treePart_mahlerRem, hf₁_poles, Finset.image_empty, Finset.sum_empty,
      add_zero, hf₁_lpart, hT1_rem, ← hf₁_laurent]
  let pL : LaurentPolynomial K :=
    LaurentPolynomial.T 4 - LaurentPolynomial.T 2 + LaurentPolynomial.T 1
  have hf12_laurent : f₁ + f₂ = laurentToRatFunc pL := by
    dsimp only [f₁, f₂, pL]
    rw [map_add, map_sub, laurentToRatFunc_T, laurentToRatFunc_T, laurentToRatFunc_T]
    norm_num
    ring
  have hf12_tree : treePart (f₁ + f₂) = 0 := by
    rw [hf12_laurent, treePart_laurentToRatFunc]
  have hf12_poles : poleSet (f₁ + f₂) = ∅ := by
    ext α
    rw [mem_poleSet_iff_exists_pfCoeff_ne_zero]
    simp only [Finset.notMem_empty, iff_false, not_exists]
    intro k
    rw [← pfCoeff_treePart, hf12_tree, pfCoeff_zero]
    simp
  have hf12_lpart : laurentPart (f₁ + f₂) = pL := by
    rw [hf12_laurent, laurentPart_laurentToRatFunc]
  have hpL_coeff : ∀ j : ℤ, pL.coeff j =
      (if j = 4 then (1 : K) else 0) - (if j = 2 then 1 else 0) + (if j = 1 then 1 else 0) := by
    intro j
    simp only [pL, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      Finsupp.add_apply, Finsupp.sub_apply, LaurentPolynomial.T_apply, eq_comm]
  have hpL_traj : laurentTrajSupport 2 hp2 pL = {θ} := by
    ext θ'
    simp only [laurentTrajSupport_def, Finset.mem_image, Finsupp.mem_support_iff, hpL_coeff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj_cases : j = 4 ∨ j = 2 ∨ j = 1 := by
        by_contra hnot
        push Not at hnot
        simp [hnot.1, hnot.2.1, hnot.2.2] at hj
      rcases hj_cases with rfl | rfl | rfl
      · exact (eq_trajectoryOf_of_mem hp2 (θ := θ) ⟨2, by norm_num⟩).symm
      · exact (eq_trajectoryOf_of_mem hp2 (θ := θ) ⟨1, by norm_num⟩).symm
      · exact htraj1
    · rintro rfl
      exact ⟨1, by norm_num, htraj1⟩
  have hpL_ne : trajectoryProj 2 hp2 θ pL ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : LaurentPolynomial K ↦ q.coeff 4) h0
    simp only [trajectoryProj_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    split_ifs at hc with hmem
    · rw [hpL_coeff] at hc
      norm_num at hc
    · exact hmem ⟨2, by norm_num⟩
  have hpL_max : laurentOrbitMaxExp 2 hp2 1 hi_ndvd pL = 2 := by
    apply le_antisymm
    · by_contra hgt
      have hlt : 2 < laurentOrbitMaxExp 2 hp2 1 hi_ndvd pL := by omega
      have hspec := laurentOrbitMaxExp_spec 2 hp2 hi_ndvd hpL_ne
      rw [hpL_coeff] at hspec
      have h23 :
          (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ laurentOrbitMaxExp 2 hp2 1 hi_ndvd pL :=
        pow_le_pow_right₀ (by decide) (by omega)
      simp [show (2 : ℤ) ^ laurentOrbitMaxExp 2 hp2 1 hi_ndvd pL ≠ 4 by omega,
        show (2 : ℤ) ^ laurentOrbitMaxExp 2 hp2 1 hi_ndvd pL ≠ 2 by omega,
        show (2 : ℤ) ^ laurentOrbitMaxExp 2 hp2 1 hi_ndvd pL ≠ 1 by omega] at hspec
    · by_contra hlt
      push Not at hlt
      have h0 := laurentOrbitMaxExp_eq_zero_of_lt 2 hp2 hi_ndvd pL hlt
      rw [hpL_coeff] at h0
      norm_num at h0
  have hpL_res : laurentResidue 2 hp2 pL θ = 1 := by
    rw [laurentResidue_orbit_eq_sum_range 2 hp2 _ hi_ndvd
      (fun k hk ↦ laurentOrbitMaxExp_eq_zero_of_lt 2 hp2 hi_ndvd _ hk), hpL_max]
    rw [show Finset.range 3 = {0, 1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hpL_coeff, hpL_coeff, hpL_coeff]
    norm_num
  have hpL_rem : laurentRem 2 hp2 pL = LaurentPolynomial.T 4 := by
    rw [laurentRem_def, hpL_traj, Finset.sum_singleton,
      laurentThetaRem_orbit_of_ne_zero 2 hp2 hi_ndvd hpL_ne, hpL_res, hpL_max]
    simp only [map_one, one_mul]
    congr 1
  have hrem12 : mahlerRem sys hp2 (f₁ + f₂) = (RatFunc.X : RatFunc K) ^ 4 := by
    rw [← laurentToRatFunc_laurentPart_add_treePart (mahlerRem sys hp2 (f₁ + f₂)),
      laurentPart_mahlerRem, treePart_mahlerRem, hf12_poles, Finset.image_empty, Finset.sum_empty,
      add_zero, hf12_lpart, hpL_rem, laurentToRatFunc_T]
    norm_num
  refine ⟨hrem₁, hrem₂, hrem12, ?_⟩
  rw [hrem12, hrem₁, hrem₂, add_zero, hrem₁]
  intro hX4
  have hpoly : (Polynomial.X : Polynomial K) ^ 4 = Polynomial.X :=
    RatFunc.algebraMap_injective K (by simpa [RatFunc.algebraMap_X] using hX4)
  have hdeg := congrArg Polynomial.natDegree hpoly
  simp at hdeg

end MahlerReduction

attribute [nolint defsWithUnderscore]
  treeResidue treeCert treeRem mahlerCert mahlerRem

end Papers.arxiv_2202_09805
