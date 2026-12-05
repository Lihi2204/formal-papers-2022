module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan van Waaij, "Necessary and sufficient
   conditions for identifiability in the admixture model", arXiv:2202.05540 (v1),
   https://arxiv.org/abs/2202.05540. Original paper copyright (c) 2022 Jan van Waaij, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2202_05540.Defs

import Papers.arxiv_2202_05540.Cones
import Papers.arxiv_2202_05540.ConvexSets

/-!
# Sufficient Conditions for Identifiability and Sharpness Counterexamples

This module formalizes Sections 2.1 and 2.2 together with the introductory maximality discussion in
Section 3 of Jan van Waaij, *Necessary and sufficient conditions for identifiability in the
admixture model* (`arXiv:2202.05540v1`).

We establish identifiability of `Papers.arxiv_2202_05540.anchorQModel` (`𝓜'`) via column convex
hulls and extreme-point uniqueness, and of `Papers.arxiv_2202_05540.anchorFModel` (`𝓜''`) via
row cones and positive-scaling rigidity of linearly independent generators. From these
variable-`K` theorems we deduce the fixed-`K` specializations of Cabreros and Storey, formalize the
row-permutation block-form obstruction in their argument (`\label{eq:blockformofF}`), prove all
four sharpness and anchor-perturbation constructions in Section 2.2, and derive the Section 3
fixed-`K` maximality corollaries together with their `N = K` and `M = K` boundary counterexamples.

## Main declarations

* `Papers.arxiv_2202_05540.matrixColConvexHull_mul_eq_of_mem_anchorAdmixtureMatrices`,
  `Papers.arxiv_2202_05540.matrixRowCone_mul_eq_of_mem_anchorFreqMatrices`: `co(F * Q) = co(F)`
  under `Q ∈ 𝓠_K^{an}` and `cone(F * Q) = cone(Q)` under `F ∈ 𝓕_K^{an}`.
* `Papers.arxiv_2202_05540.isIdentifiableModel_anchorQModel`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_indepFreq_anchorAdmixture`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_strongIndepFreq_anchorAdmixture`: identifiability of
  `𝓜'` and its fixed-`K` specializations.
* `Papers.arxiv_2202_05540.isIdentifiableModel_anchorFModel`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_anchorFreq_indepAdmixture`: identifiability of `𝓜''`
  and its fixed-`K` specialization.
* `Papers.arxiv_2202_05540.exists_perm_topBlock_isDiag_of_mem_anchorFreqMatrices`,
  `Papers.arxiv_2202_05540.exists_anchorFreq_mul_eq_not_topBlock_isDiag`: single-matrix row
  permutation into top-diagonal block form `(D; A)` versus failure of simultaneous top-diagonal
  block form for observationally equal pairs in `𝓕_2^{an} × 𝓠_2^{in}`.
* `Papers.arxiv_2202_05540.add_one_le_of_mem_anchorAdmixtureMatrices_of_pos_col`,
  `Papers.arxiv_2202_05540.exists_anchorAdmixture_mul_eq_not_equiv_of_notMem_indepFreq`,
  `Papers.arxiv_2202_05540.exists_notMem_anchorAdmixture_mul_eq_not_equiv`: sharpness of `𝓕_K^{in}`
  and of `𝓠_K^{an}` for `𝓜'`.
* `Papers.arxiv_2202_05540.add_one_le_of_mem_anchorFreqMatrices_of_pos_row`,
  `Papers.arxiv_2202_05540.exists_anchorFreq_mul_eq_not_equiv_of_notMem_indepAdmixture`,
  `Papers.arxiv_2202_05540.exists_notMem_anchorFreq_mul_eq_not_equiv`: sharpness of `𝓠_K^{in}` and
  of `𝓕_K^{an}` for `𝓜''`.
* `Papers.arxiv_2202_05540.not_isIdentifiableModel_superset_indepFreqMatrices`,
  `Papers.arxiv_2202_05540.indepFreqMatrices_ssubset_freqMatrices`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_freqMatrices_anchorAdmixtureMatrices_self`:
  maximality of `𝓕_K^{in}` when `K + 1 ≤ N` and identifiability of `𝓕_K × 𝓠_K^{an}` at `N = K`.
* `Papers.arxiv_2202_05540.not_isIdentifiableModel_superset_indepAdmixtureMatrices`,
  `Papers.arxiv_2202_05540.exists_ssubset_indepAdmixtureMatrices_isIdentifiableModel_two`:
  maximality of `𝓠_K^{in}` when `K + 1 ≤ M` and an identifiable strict superset of `𝓠_2^{in}` at
  `M = K = N = 2`.
* `Papers.arxiv_2202_05540.exists_notMem_anchorAdmixture_not_isIdentifiableModel_insert`,
  `Papers.arxiv_2202_05540.exists_notMem_anchorFreq_not_isIdentifiableModel_insert`: adjoining a
  single matrix missing one anchor column (respectively, one anchor row) breaks identifiability.

## Source correspondence

* Section 2.1 (`\label{eq:blockformofF}`, lines 126–141):
  `Papers.arxiv_2202_05540.isIdentifiableModel_strongIndepFreq_anchorAdmixture`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_anchorFreq_indepAdmixture`,
  `Papers.arxiv_2202_05540.exists_perm_topBlock_isDiag_of_mem_anchorFreqMatrices`,
  `Papers.arxiv_2202_05540.exists_anchorFreq_mul_eq_not_topBlock_isDiag`.
* `\label{thm:identifiabilityanchorinQ}` (Section 2.2, lines 152–166):
  `Papers.arxiv_2202_05540.matrixColConvexHull_mul_eq_of_mem_anchorAdmixtureMatrices`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_anchorQModel`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_indepFreq_anchorAdmixture`.
* `\label{thm:identifiabilityanchorinQcounterexample}` (Section 2.2, lines 169–217):
  `Papers.arxiv_2202_05540.add_one_le_of_mem_anchorAdmixtureMatrices_of_pos_col`,
  `Papers.arxiv_2202_05540.exists_anchorAdmixture_mul_eq_not_equiv_of_notMem_indepFreq`,
  `Papers.arxiv_2202_05540.exists_notMem_anchorAdmixture_mul_eq_not_equiv`.
* `\label{thm:identifiabilityanchorinF}` (Section 2.2, lines 223–238):
  `Papers.arxiv_2202_05540.matrixRowCone_mul_eq_of_mem_anchorFreqMatrices`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_anchorFModel`.
* `\label{thm:identifiabilityanchorinFcounterexample}` (Section 2.2, lines 244–296):
  `Papers.arxiv_2202_05540.add_one_le_of_mem_anchorFreqMatrices_of_pos_row`,
  `Papers.arxiv_2202_05540.exists_anchorFreq_mul_eq_not_equiv_of_notMem_indepAdmixture`,
  `Papers.arxiv_2202_05540.exists_notMem_anchorFreq_mul_eq_not_equiv`.
* Section 3 introductory remarks (lines 305–308):
  `Papers.arxiv_2202_05540.not_isIdentifiableModel_superset_indepFreqMatrices`,
  `Papers.arxiv_2202_05540.indepFreqMatrices_ssubset_freqMatrices`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_freqMatrices_anchorAdmixtureMatrices_self`,
  `Papers.arxiv_2202_05540.not_isIdentifiableModel_superset_indepAdmixtureMatrices`,
  `Papers.arxiv_2202_05540.exists_ssubset_indepAdmixtureMatrices_isIdentifiableModel_two`,
  `Papers.arxiv_2202_05540.exists_notMem_anchorAdmixture_not_isIdentifiableModel_insert`,
  `Papers.arxiv_2202_05540.exists_notMem_anchorFreq_not_isIdentifiableModel_insert`.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2202_05540

/-! ### Private algebraic and combinatorial helpers -/

private lemma col_mul_eq_sum_smul {M K N : ℕ} (F : Matrix (Fin M) (Fin K) ℝ)
    (Q : Matrix (Fin K) (Fin N) ℝ) (i : Fin N) :
    ∑ k : Fin K, Q k i • F.col k = (F * Q).col i := by
  ext s; simp [Matrix.col_apply, Matrix.mul_apply, mul_comm]

private lemma row_mul_eq_sum_smul {M K N : ℕ} (F : Matrix (Fin M) (Fin K) ℝ)
    (Q : Matrix (Fin K) (Fin N) ℝ) (s : Fin M) :
    ∑ k : Fin K, F s k • Q.row k = (F * Q).row s := by
  ext i; simp [Matrix.row_apply, Matrix.mul_apply]

private lemma exists_ne_fin {K : ℕ} (hK : 2 ≤ K) (k : Fin K) : ∃ ℓ : Fin K, ℓ ≠ k := by
  by_cases hk : k.val = 0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ hk (congr_arg Fin.val h).symm⟩

private lemma injective_of_anchor_col {K N : ℕ} {Q : Matrix (Fin K) (Fin N) ℝ}
    {g : Fin K → Fin N} (hg : ∀ k, Q.col (g k) = Pi.single k 1) :
    Function.Injective g := by
  intro k₁ k₂ hk
  by_contra hne
  have hval : Q.col (g k₁) k₁ = Q.col (g k₂) k₁ := congr_fun (congr_arg Q.col hk) k₁
  rw [hg k₁, hg k₂] at hval
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval

private lemma injective_of_anchor_row {M K : ℕ} {F : Matrix (Fin M) (Fin K) ℝ}
    {g : Fin K → Fin M} (hpos : ∀ k, 0 < F (g k) k)
    (hzero : ∀ k ℓ, ℓ ≠ k → F (g k) ℓ = 0) :
    Function.Injective g := by
  intro k₁ k₂ hk
  by_contra hne
  have hp := hpos k₁
  rw [hk, hzero k₂ k₁ hne] at hp
  exact lt_irrefl 0 hp

private lemma add_one_le_of_injective_ne {K n : ℕ} {f : Fin K → Fin n}
    (hf : Function.Injective f) (i₀ : Fin n) (hne : ∀ k, f k ≠ i₀) : K + 1 ≤ n := by
  let g : Fin (K + 1) → Fin n := Fin.cases i₀ f
  have hg : Function.Injective g := by
    refine Fin.cases ?_ ?_
    · exact Fin.cases (fun _ ↦ rfl) fun k₂ h ↦ False.elim (hne k₂ (by simpa [g] using h.symm))
    · intro k₁
      exact Fin.cases (fun h ↦ False.elim (hne k₁ (by simpa [g] using h)))
        fun k₂ h ↦ congr_arg Fin.succ (hf (by simpa [g] using h))
  simpa using Fintype.card_le_of_injective g hg

private lemma sum_pair_erase {K : ℕ} [DecidableEq (Fin K)] {V : Type*} [AddCommMonoid V]
    {k₀ k₁ : Fin K} (hk₁₀ : k₁ ≠ k₀) (f : Fin K → V) :
    ∑ k : Fin K, f k = f k₀ + f k₁ + ∑ k ∈ (Finset.univ.erase k₀).erase k₁, f k := by
  have hk₁_mem : k₁ ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hk₁₀, Finset.mem_univ k₁⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀),
    ← Finset.add_sum_erase (Finset.univ.erase k₀) f hk₁_mem, add_assoc]

private lemma sum_eq_of_pair_eq {K : ℕ} {V : Type*} [AddCommMonoid V] {k₀ k₁ : Fin K}
    (hk₁₀ : k₁ ≠ k₀) {f g : Fin K → V} (hpair : f k₀ + f k₁ = g k₀ + g k₁)
    (hrest : ∀ k, k ≠ k₀ → k ≠ k₁ → f k = g k) :
    ∑ k : Fin K, f k = ∑ k : Fin K, g k := by
  classical
  rw [sum_pair_erase hk₁₀ f, sum_pair_erase hk₁₀ g, hpair]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    hrest k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1

private lemma sum_pi_single_mul {K : ℕ} [DecidableEq (Fin K)] (a : Fin K) (c : ℝ)
    (f : Fin K → ℝ) :
    ∑ x : Fin K, (Pi.single a c : Fin K → ℝ) x * f x = c * f a := by
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
    (fun h ↦ (h (Finset.mem_univ a)).elim)]
  simp

private lemma sum_pi_single_eq {K : ℕ} [DecidableEq (Fin K)] (a : Fin K) (c : ℝ) :
    ∑ x : Fin K, (Pi.single a c : Fin K → ℝ) x = c := by
  simpa only [mul_one] using sum_pi_single_mul a c (fun _ ↦ 1)

private lemma exists_pos_row_eq_single_iff {M K : ℕ} [DecidableEq (Fin K)]
    (A : Matrix (Fin M) (Fin K) ℝ) (s : Fin M) (k : Fin K) :
    (∃ δ_k : ℝ, 0 < δ_k ∧ A.row s = δ_k • Pi.single k 1) ↔
      0 < A s k ∧ ∀ ℓ : Fin K, ℓ ≠ k → A s ℓ = 0 := by
  refine ⟨fun ⟨δ_k, hδ, hrow⟩ ↦ ⟨?_, fun ℓ hℓ ↦ ?_⟩, fun ⟨hpos, hzero⟩ ↦ ⟨A s k, hpos, ?_⟩⟩
  · have hk := congr_fun hrow k
    simp only [Matrix.row_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hk
    linarith
  · simpa [Matrix.row_apply, Pi.single_eq_of_ne hℓ] using congr_fun hrow ℓ
  · ext ℓ
    by_cases hℓ : ℓ = k
    · subst hℓ; simp
    · simp [Pi.single_eq_of_ne hℓ, hzero ℓ hℓ]

/-! ### Sufficient conditions for identifiability via convex hulls and cones -/

/-- When `Q` satisfies the anchor condition on `Q`, the column convex hull of `F * Q` coincides
with the column convex hull of `F`. -/
theorem matrixColConvexHull_mul_eq_of_mem_anchorAdmixtureMatrices {M K N : ℕ}
    (F : Matrix (Fin M) (Fin K) ℝ) {Q : Matrix (Fin K) (Fin N) ℝ}
    (hQ : Q ∈ anchorAdmixtureMatrices K N) :
    matrixColConvexHull (F * Q) = matrixColConvexHull F := by
  classical
  obtain ⟨hQ_adm, hQ_anc⟩ := mem_anchorAdmixtureMatrices_iff.mp hQ
  refine Set.Subset.antisymm (matrixColConvexHull_mul_subset F hQ_adm) ?_
  rw [matrixColConvexHull_def F]
  refine convexHull_min ?_ (convex_matrixColConvexHull (F * Q))
  rintro _ ⟨k, rfl⟩
  obtain ⟨i, hi⟩ := hQ_anc k
  have hcol : (F * Q).col i = F.col k := by
    ext s
    have hqi : ∀ ℓ : Fin K, Q ℓ i = (Pi.single k (1 : ℝ) : Fin K → ℝ) ℓ :=
      fun ℓ ↦ by simpa only [Matrix.col_apply] using congr_fun hi ℓ
    simp only [Matrix.col_apply, Matrix.mul_apply, hqi]
    simpa [mul_comm] using sum_pi_single_mul k 1 (fun ℓ ↦ F s ℓ)
  exact hcol ▸ col_mem_matrixColConvexHull (F * Q) i

/-- The variable-`K` anchor-`Q` model `𝓜' = ⋃_{K=1}^{min(M+1, N)} 𝓕_K^{in} × 𝓠_K^{an}` is
identifiable. -/
theorem isIdentifiableModel_anchorQModel (M N : ℕ) :
    IsIdentifiableModel (anchorQModel M N) := by
  rw [isIdentifiableModel_iff]
  rintro ⟨K₁, F₁, Q₁⟩ hp₁ ⟨K₂, F₂, Q₂⟩ hp₂ hmul
  rw [mem_anchorQModel_iff] at hp₁ hp₂
  dsimp only at hp₁ hp₂ hmul
  obtain ⟨-, -, hF₁, hQ₁⟩ := hp₁
  obtain ⟨-, -, hF₂, hQ₂⟩ := hp₂
  obtain ⟨-, haff₁⟩ := mem_indepFreqMatrices_iff_affineIndependent.mp hF₁
  obtain ⟨-, haff₂⟩ := mem_indepFreqMatrices_iff_affineIndependent.mp hF₂
  obtain ⟨hinj₁, -, hmin₁⟩ := injective_and_extremePoints_and_minimal_of_affineIndependent haff₁
  obtain ⟨hinj₂, -, hmin₂⟩ := injective_and_extremePoints_and_minimal_of_affineIndependent haff₂
  have hC : convexHull ℝ (Set.range F₁.col) = convexHull ℝ (Set.range F₂.col) := by
    rw [← matrixColConvexHull_def, ← matrixColConvexHull_def,
      ← matrixColConvexHull_mul_eq_of_mem_anchorAdmixtureMatrices F₁ hQ₁,
      ← matrixColConvexHull_mul_eq_of_mem_anchorAdmixtureMatrices F₂ hQ₂, hmul]
  have hrange : Set.range F₁.col = Set.range F₂.col :=
    hmin₁.unique_of_convexHull_eq rfl hC.symm hmin₂
  let e₁ : Fin K₁ ≃ Set.range F₁.col := Equiv.ofInjective F₁.col hinj₁
  let e₂ : Fin K₂ ≃ Set.range F₂.col := Equiv.ofInjective F₂.col hinj₂
  let eST : Set.range F₁.col ≃ Set.range F₂.col :=
    { toFun := fun x ↦ ⟨x.1, hrange ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, hrange.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : Fin K₁ ≃ Fin K₂ := e₁.trans (eST.trans e₂.symm)
  have hK : K₁ = K₂ := by simpa using Fintype.card_congr e
  subst hK
  let π : Equiv.Perm (Fin K₁) := e.symm
  have hF_col : ∀ k : Fin K₁, F₂.col k = F₁.col (π k) := fun k ↦
    (congr_arg Subtype.val (e₁.apply_symm_apply (eST.symm (e₂ k)))).symm
  obtain ⟨hQ₁_nn, hQ₁_sum⟩ :=
    mem_admixtureMatrices_iff.mp (mem_anchorAdmixtureMatrices_iff.mp hQ₁).1
  obtain ⟨hQ₂_nn, hQ₂_sum⟩ :=
    mem_admixtureMatrices_iff.mp (mem_anchorAdmixtureMatrices_iff.mp hQ₂).1
  have huniq := (forall_hasUniqueConvexCombination_iff_affineIndependent F₁.col).mpr haff₁
  have hQ_eq : ∀ k i, Q₂ k i = Q₁ (π k) i := by
    intro k i
    let w₁ : Fin K₁ → ℝ := fun ℓ ↦ Q₁ ℓ i
    let w₂ : Fin K₁ → ℝ := fun ℓ ↦ Q₂ (π.symm ℓ) i
    have hw₁ : IsConvexWeight (Fin K₁) w₁ := isConvexWeight_iff.mpr ⟨fun ℓ ↦ hQ₁_nn ℓ i, hQ₁_sum i⟩
    have hw₂ : IsConvexWeight (Fin K₁) w₂ := isConvexWeight_iff.mpr
      ⟨fun ℓ ↦ hQ₂_nn (π.symm ℓ) i, (Equiv.sum_comp π.symm fun ℓ ↦ Q₂ ℓ i).trans (hQ₂_sum i)⟩
    have hsum₁ : ∑ ℓ : Fin K₁, w₁ ℓ • F₁.col ℓ = (F₁ * Q₁).col i := col_mul_eq_sum_smul F₁ Q₁ i
    have hsum₂ : ∑ ℓ : Fin K₁, w₂ ℓ • F₁.col ℓ = (F₁ * Q₁).col i := by
      have hrew : ∑ ℓ : Fin K₁, Q₂ (π.symm ℓ) i • F₁.col ℓ = ∑ m : Fin K₁, Q₂ m i • F₂.col m :=
        (Equiv.sum_comp π fun ℓ ↦ Q₂ (π.symm ℓ) i • F₁.col ℓ).symm.trans
          (Finset.sum_congr rfl fun m _ ↦ by rw [π.symm_apply_apply, hF_col m])
      exact hrew.trans ((col_mul_eq_sum_smul F₂ Q₂ i).trans
        (congr_arg (fun A ↦ A.col i) hmul.symm))
    have hx_mem : (F₁ * Q₁).col i ∈ convexHull ℝ (Set.range F₁.col) :=
      mem_convexHull_range_iff_exists_isConvexWeight.mpr ⟨w₁, hw₁, hsum₁⟩
    have hw_eq : w₂ = w₁ :=
      (hasUniqueConvexCombination_iff.mp (huniq _ hx_mem)).2 hw₂ hw₁ hsum₂ hsum₁
    simpa [w₁, w₂] using congr_fun hw_eq (π k)
  rw [admixtureEquiv_sigma_mk_iff]
  exact ⟨rfl, π, fun s k ↦ congr_fun (hF_col k) s, hQ_eq⟩

private lemma isIdentifiableModel_zero_admixture {M N : ℕ}
    {SF : Set (Matrix (Fin M) (Fin 0) ℝ)} {SQ : Set (Matrix (Fin 0) (Fin N) ℝ)}
    (hSQ : SQ ⊆ admixtureMatrices 0 N) :
    IsIdentifiableModel (Sigma.mk 0 '' (SF ×ˢ SQ)) := by
  rw [isIdentifiableModel_iff]
  rintro _ ⟨⟨F₁, Q₁⟩, ⟨-, hQ₁⟩, rfl⟩ _ ⟨⟨F₂, Q₂⟩, -, rfl⟩ _
  cases N with
  | zero =>
    cases Subsingleton.elim F₁ F₂
    cases Subsingleton.elim Q₁ Q₂
    exact admixtureEquiv_refl _
  | succ n =>
    have hsum := (mem_admixtureMatrices_iff.mp (hSQ hQ₁)).2 0
    simp at hsum

/-- At any fixed population count `K`, the product `𝓕_K^{in} × 𝓠_K^{an}` is identifiable. -/
theorem isIdentifiableModel_indepFreq_anchorAdmixture (M K N : ℕ) :
    IsIdentifiableModel (Sigma.mk K '' (indepFreqMatrices M K ×ˢ anchorAdmixtureMatrices K N)) := by
  cases K with
  | zero =>
    exact isIdentifiableModel_zero_admixture (anchorAdmixtureMatrices_subset_admixtureMatrices 0 N)
  | succ k =>
    refine IsIdentifiableModel.mono ?_ (isIdentifiableModel_anchorQModel M N)
    rw [anchorQModel_eq_unbounded]
    rintro _ ⟨⟨F, Q⟩, ⟨hF, hQ⟩, rfl⟩
    exact ⟨Nat.le_add_left 1 k, hF, hQ⟩

/-- At any fixed population count `K`, the model `𝓕̃_K^{in} × 𝓠_K^{an}` with linearly independent
columns of `F` and the anchor condition on `Q` is identifiable. -/
theorem isIdentifiableModel_strongIndepFreq_anchorAdmixture (M K N : ℕ) :
    IsIdentifiableModel
      (Sigma.mk K '' (strongIndepFreqMatrices M K ×ˢ anchorAdmixtureMatrices K N)) :=
  IsIdentifiableModel.mono
    (Set.image_mono (Set.prod_mono (strongIndepFreqMatrices_subset_indepFreqMatrices M K)
      Set.Subset.rfl))
    (isIdentifiableModel_indepFreq_anchorAdmixture M K N)

/-- When `F` satisfies the anchor condition on `F`, the pointed cone generated by the rows of
`F * Q` coincides with the pointed cone generated by the rows of `Q`. -/
theorem matrixRowCone_mul_eq_of_mem_anchorFreqMatrices {M K N : ℕ}
    {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ anchorFreqMatrices M K)
    (Q : Matrix (Fin K) (Fin N) ℝ) :
    matrixRowCone (F * Q) = matrixRowCone Q := by
  classical
  obtain ⟨hF_freq, hF_anc⟩ := mem_anchorFreqMatrices_iff_row_single.mp hF
  have hF_nn : ∀ s k, 0 ≤ F s k := fun s k ↦ ((mem_freqMatrices_iff.mp hF_freq) s k).1
  refine le_antisymm (matrixRowCone_mul_le hF_nn Q) ?_
  rw [matrixRowCone_def Q]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  obtain ⟨s, δ, hδ, hrow⟩ := hF_anc k
  have hmul_row : (F * Q).row s = δ • Q.row k := by
    ext i
    have hfs : ∀ ℓ : Fin K, F s ℓ = (Pi.single k δ : Fin K → ℝ) ℓ := fun ℓ ↦ by
      have hℓ_eq := congr_fun hrow ℓ
      by_cases hℓk : ℓ = k
      · subst hℓk; simpa [Matrix.row_apply] using hℓ_eq
      · simpa [Matrix.row_apply, Pi.single_eq_of_ne hℓk] using hℓ_eq
    simp only [Matrix.row_apply, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul, hfs]
    exact sum_pi_single_mul k δ (fun ℓ ↦ Q ℓ i)
  have hq_eq : Q.row k = δ⁻¹ • (F * Q).row s := by rw [hmul_row, inv_smul_smul₀ hδ.ne']
  exact hq_eq ▸ (matrixRowCone (F * Q)).smul_mem (inv_nonneg.mpr hδ.le)
    (row_mem_matrixRowCone (F * Q) s)

/-- The variable-`K` anchor-`F` model `𝓜'' = ⋃_{K=1}^{min(M, N)} 𝓕_K^{an} × 𝓠_K^{in}` is
identifiable. -/
theorem isIdentifiableModel_anchorFModel (M N : ℕ) :
    IsIdentifiableModel (anchorFModel M N) := by
  rw [isIdentifiableModel_iff]
  rintro ⟨K₁, F₁, Q₁⟩ hp₁ ⟨K₂, F₂, Q₂⟩ hp₂ hmul
  rw [mem_anchorFModel_iff] at hp₁ hp₂
  dsimp only at hp₁ hp₂ hmul
  obtain ⟨-, -, hF₁, hQ₁⟩ := hp₁
  obtain ⟨-, -, hF₂, hQ₂⟩ := hp₂
  obtain ⟨hQ₁_adm, hq₁⟩ := mem_indepAdmixtureMatrices_iff.mp hQ₁
  obtain ⟨hQ₂_adm, hq₂⟩ := mem_indepAdmixtureMatrices_iff.mp hQ₂
  have hhull : PointedCone.hull ℝ (Set.range Q₁.row) = PointedCone.hull ℝ (Set.range Q₂.row) := by
    rw [← matrixRowCone_def, ← matrixRowCone_def,
      ← matrixRowCone_mul_eq_of_mem_anchorFreqMatrices hF₁ Q₁,
      ← matrixRowCone_mul_eq_of_mem_anchorFreqMatrices hF₂ Q₂, hmul]
  obtain ⟨hK, π, ε, -, hQ_smul⟩ := exists_perm_pos_smul_of_hull_range_eq hq₁ hq₂ hhull
  subst hK
  have hQ_smul' : ∀ k : Fin K₁, Q₂.row k = ε k • Q₁.row (π k) := fun k ↦ by simpa using hQ_smul k
  obtain ⟨-, hQ₁_sum⟩ := mem_admixtureMatrices_iff.mp hQ₁_adm
  obtain ⟨-, hQ₂_sum⟩ := mem_admixtureMatrices_iff.mp hQ₂_adm
  have hε_sum : ∑ ℓ : Fin K₁, ε (π.symm ℓ) • Q₁.row ℓ = ∑ ℓ : Fin K₁, (1 : ℝ) • Q₁.row ℓ := by
    ext i
    have hcomp : ∑ ℓ : Fin K₁, ε (π.symm ℓ) • Q₁.row ℓ = ∑ k : Fin K₁, Q₂.row k :=
      (Equiv.sum_comp π fun ℓ ↦ ε (π.symm ℓ) • Q₁.row ℓ).symm.trans
        (Finset.sum_congr rfl fun k _ ↦ by rw [π.symm_apply_apply, hQ_smul' k])
    have hlhs : (∑ ℓ : Fin K₁, ε (π.symm ℓ) • Q₁.row ℓ) i = 1 := by
      rw [hcomp]; simpa [Matrix.row_apply] using hQ₂_sum i
    have hrhs : (∑ ℓ : Fin K₁, (1 : ℝ) • Q₁.row ℓ) i = 1 := by
      simpa [Matrix.row_apply] using hQ₁_sum i
    rw [hlhs, hrhs]
  have hε_one : ∀ k : Fin K₁, ε k = 1 := fun k ↦ by
    simpa using Fintype.linearIndependent_iffₛ.mp hq₁ _ _ hε_sum (π k)
  have hQ_row : ∀ k : Fin K₁, Q₂.row k = Q₁.row (π k) := fun k ↦ by
    simpa [hε_one k] using hQ_smul' k
  have hF₁_nn : ∀ s k, 0 ≤ F₁ s k :=
    fun s k ↦ ((mem_freqMatrices_iff.mp (mem_anchorFreqMatrices_iff.mp hF₁).1) s k).1
  have hF₂_nn : ∀ s k, 0 ≤ F₂ s k :=
    fun s k ↦ ((mem_freqMatrices_iff.mp (mem_anchorFreqMatrices_iff.mp hF₂).1) s k).1
  have huniq := forall_unique_nonneg_sum_iff_linearIndependent.mpr hq₁
  have hF_eq : ∀ s k, F₂ s k = F₁ s (π k) := by
    intro s k
    let c₁ : Fin K₁ → ℝ := fun ℓ ↦ F₁ s ℓ
    let c₂ : Fin K₁ → ℝ := fun ℓ ↦ F₂ s (π.symm ℓ)
    have hsum₁ : ∑ ℓ : Fin K₁, c₁ ℓ • Q₁.row ℓ = (F₁ * Q₁).row s := row_mul_eq_sum_smul F₁ Q₁ s
    have hsum₂ : ∑ ℓ : Fin K₁, c₂ ℓ • Q₁.row ℓ = (F₁ * Q₁).row s := by
      have hrew : ∑ ℓ : Fin K₁, F₂ s (π.symm ℓ) • Q₁.row ℓ = ∑ m : Fin K₁, F₂ s m • Q₂.row m :=
        (Equiv.sum_comp π fun ℓ ↦ F₂ s (π.symm ℓ) • Q₁.row ℓ).symm.trans
          (Finset.sum_congr rfl fun m _ ↦ by rw [π.symm_apply_apply, hQ_row m])
      exact hrew.trans ((row_mul_eq_sum_smul F₂ Q₂ s).trans
        (congr_arg (fun A ↦ A.row s) hmul.symm))
    have hx_mem : (F₁ * Q₁).row s ∈ PointedCone.hull ℝ (Set.range Q₁.row) :=
      mem_hull_range_iff_exists_nonneg.mpr ⟨c₁, hF₁_nn s, hsum₁⟩
    have hc_eq : c₂ = c₁ :=
      huniq _ hx_mem c₂ c₁ (fun ℓ ↦ hF₂_nn s (π.symm ℓ)) (hF₁_nn s) hsum₂ hsum₁
    simpa [c₁, c₂] using congr_fun hc_eq (π k)
  rw [admixtureEquiv_sigma_mk_iff]
  exact ⟨rfl, π, hF_eq, fun k i ↦ congr_fun (hQ_row k) i⟩

/-- At any fixed population count `K`, the product `𝓕_K^{an} × 𝓠_K^{in}` is identifiable. -/
theorem isIdentifiableModel_anchorFreq_indepAdmixture (M K N : ℕ) :
    IsIdentifiableModel (Sigma.mk K '' (anchorFreqMatrices M K ×ˢ indepAdmixtureMatrices K N)) := by
  cases K with
  | zero =>
    exact isIdentifiableModel_zero_admixture (indepAdmixtureMatrices_subset_admixtureMatrices 0 N)
  | succ k =>
    refine IsIdentifiableModel.mono ?_ (isIdentifiableModel_anchorFModel M N)
    rw [anchorFModel_eq_unbounded]
    rintro _ ⟨⟨F, Q⟩, ⟨hF, hQ⟩, rfl⟩
    exact ⟨Nat.le_add_left 1 k, hF, hQ⟩

/-! ### Row-permutation block-form analysis for `𝓕_K^{an} × 𝓠_K^{in}` -/

/-- Every individual anchor frequency matrix `F ∈ 𝓕_K^{an}` satisfies `K ≤ M` and admits a row
permutation `σ : Equiv.Perm (Fin M)` whose top `K × K` block is diagonal with strictly positive
diagonal entries. -/
theorem exists_perm_topBlock_isDiag_of_mem_anchorFreqMatrices {M K : ℕ}
    {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ anchorFreqMatrices M K) :
    ∃ (hKM : K ≤ M) (σ : Equiv.Perm (Fin M)),
      ((F.submatrix σ id).submatrix (Fin.castLE hKM) id).IsDiag ∧
        ∀ k : Fin K, 0 < ((F.submatrix σ id).submatrix (Fin.castLE hKM) id) k k := by
  classical
  obtain ⟨-, hanc⟩ := mem_anchorFreqMatrices_iff.mp hF
  choose f hf_pos hf_zero using hanc
  have hf_inj : Function.Injective f := injective_of_anchor_row hf_pos hf_zero
  have hKM : K ≤ M := by simpa using Fintype.card_le_of_injective f hf_inj
  let T : Finset (Fin M) := Finset.univ.image f
  let U : Finset (Fin M) := Finset.univ.image (Fin.castLE hKM)
  let Tc : Finset (Fin M) := Tᶜ
  let Uc : Finset (Fin M) := Uᶜ
  have hT_card : T.card = K := by
    rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_fin]
  have hU_card : U.card = K := by
    rw [Finset.card_image_of_injective Finset.univ (Fin.castLE_injective hKM), Finset.card_fin]
  let e_rest : Uc ≃ Tc := Finset.equivOfCardEq
    (by simp only [Uc, Tc, Finset.card_compl, hU_card, hT_card])
  have hmem_U : ∀ s : Fin M, s ∈ U ↔ s.val < K := fun s ↦ by
    simp only [U, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hs ↦ ⟨⟨s.val, hs⟩, rfl⟩⟩
  let g : Fin M → Fin M := fun s ↦
    if hs : s.val < K then f ⟨s.val, hs⟩
    else (e_rest ⟨s, Finset.mem_compl.mpr ((hmem_U s).not.mpr hs)⟩).val
  have hg_mem_T : ∀ {s : Fin M} (hs : s.val < K), g s ∈ T := fun {s} hs ↦ by
    dsimp only [g]; split_ifs
    exact Finset.mem_image.mpr ⟨⟨s.val, hs⟩, Finset.mem_univ _, rfl⟩
  have hg_notMem_T : ∀ {s : Fin M} (hs : ¬ s.val < K), g s ∉ T := fun {s} hs ↦ by
    dsimp only [g]; split_ifs
    exact Finset.mem_compl.mp (e_rest ⟨s, Finset.mem_compl.mpr ((hmem_U s).not.mpr hs)⟩).2
  have hg_inj : Function.Injective g := by
    intro s₁ s₂ hgs
    by_cases h₁ : s₁.val < K <;> by_cases h₂ : s₂.val < K
    · dsimp only [g] at hgs
      split_ifs at hgs
      have hk := congr_arg Fin.val (hf_inj hgs)
      exact Fin.ext hk
    · exact False.elim (hg_notMem_T h₂ (hgs ▸ hg_mem_T h₁))
    · exact False.elim (hg_notMem_T h₁ (hgs.symm ▸ hg_mem_T h₂))
    · dsimp only [g] at hgs
      split_ifs at hgs
      exact congr_arg Subtype.val (e_rest.injective (Subtype.ext hgs))
  let σ : Equiv.Perm (Fin M) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hσ_cast : ∀ k : Fin K, σ (Fin.castLE hKM k) = f k := fun k ↦ by
    change g (Fin.castLE hKM k) = f k
    dsimp only [g]
    split_ifs with hs
    · rfl
    · exact False.elim (hs k.isLt)
  refine ⟨hKM, σ, fun k ℓ hkℓ ↦ ?_, fun k ↦ ?_⟩
  · simp only [Matrix.submatrix_apply, id_eq, hσ_cast]; exact hf_zero k ℓ hkℓ.symm
  · simp only [Matrix.submatrix_apply, id_eq, hσ_cast]; exact hf_pos k

/-- For `2 ≤ M` and `2 ≤ N`, there exist observationally equal pairs
`(F₁, Q₁), (F₂, Q₂) ∈ 𝓕_2^{an} × 𝓠_2^{in}` with `F₁ * Q₁ = F₂ * Q₂` such that `F₁` already has a
diagonal top `2 × 2` block with positive diagonal entries, whereas under the same row ordering the
top `2 × 2` block of `F₂` is not diagonal. -/
theorem exists_anchorFreq_mul_eq_not_topBlock_isDiag {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    ∃ (F₁ F₂ : Matrix (Fin M) (Fin 2) ℝ) (Q₁ Q₂ : Matrix (Fin 2) (Fin N) ℝ),
      F₁ ∈ anchorFreqMatrices M 2 ∧
        Q₁ ∈ indepAdmixtureMatrices 2 N ∧
        F₂ ∈ anchorFreqMatrices M 2 ∧
        Q₂ ∈ indepAdmixtureMatrices 2 N ∧
        F₁ * Q₁ = F₂ * Q₂ ∧
        (F₁.submatrix (Fin.castLE hM) id).IsDiag ∧
        (∀ k : Fin 2, 0 < (F₁.submatrix (Fin.castLE hM) id) k k) ∧
        ¬ (F₂.submatrix (Fin.castLE hM) id).IsDiag := by
  let F₁ : Matrix (Fin M) (Fin 2) ℝ := Matrix.of fun s k ↦
    if s.val = 0 then (if k.val = 0 then 1 else 0)
    else if s.val = 1 then (if k.val = 1 then 1 else 0) else (1 / 2 : ℝ)
  let Q₁ : Matrix (Fin 2) (Fin N) ℝ := Matrix.of fun k i ↦
    if i.val = 0 then (if k.val = 0 then 1 else 0) else (if k.val = 1 then 1 else 0)
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let F₂ : Matrix (Fin M) (Fin 2) ℝ := F₁.submatrix id τ
  let Q₂ : Matrix (Fin 2) (Fin N) ℝ := Q₁.submatrix τ id
  have hF₁_freq : F₁ ∈ freqMatrices M 2 := mem_freqMatrices_iff.mpr fun s k ↦ by
    simp only [F₁, Matrix.of_apply]; split_ifs <;> norm_num
  have hF₁_anc : F₁ ∈ anchorFreqMatrices M 2 := by
    rw [mem_anchorFreqMatrices_iff]
    refine ⟨hF₁_freq, fun k ↦ ?_⟩
    fin_cases k
    · exact ⟨⟨0, by omega⟩, by simp [F₁],
        fun ℓ hℓ ↦ by fin_cases ℓ <;> [exact (hℓ rfl).elim; simp [F₁]]⟩
    · exact ⟨⟨1, by omega⟩, by simp [F₁],
        fun ℓ hℓ ↦ by fin_cases ℓ <;> [simp [F₁]; exact (hℓ rfl).elim]⟩
  have hQ₁_adm : Q₁ ∈ admixtureMatrices 2 N := by
    rw [mem_admixtureMatrices_iff]
    refine ⟨fun k i ↦ by simp only [Q₁, Matrix.of_apply]; split_ifs <;> norm_num, fun i ↦ ?_⟩
    rw [Fin.sum_univ_two]; by_cases hi : i.val = 0 <;> simp [Q₁, hi]
  have hQ₁_anc : Q₁ ∈ anchorAdmixtureMatrices 2 N := by
    rw [mem_anchorAdmixtureMatrices_iff]
    refine ⟨hQ₁_adm, fun k ↦ ?_⟩
    fin_cases k
    · exact ⟨⟨0, by omega⟩, col_eq_single_of_entry_eq_one hQ₁_adm (by simp [Q₁])⟩
    · exact ⟨⟨1, by omega⟩, col_eq_single_of_entry_eq_one hQ₁_adm (by simp [Q₁])⟩
  have hQ₁_ind : Q₁ ∈ indepAdmixtureMatrices 2 N :=
    anchorAdmixtureMatrices_subset_indepAdmixtureMatrices 2 N hQ₁_anc
  have hequiv : AdmixtureEquivFixed F₁ Q₁ F₂ Q₂ :=
    admixtureEquivFixed_iff_submatrix.mpr ⟨τ, rfl, rfl⟩
  refine ⟨F₁, F₂, Q₁, Q₂, hF₁_anc, hQ₁_ind,
    (submatrix_id_perm_mem_anchorFreqMatrices_iff τ).mpr hF₁_anc,
    (submatrix_perm_id_mem_indepAdmixtureMatrices_iff τ).mpr hQ₁_ind,
    mul_eq_of_admixtureEquivFixed hequiv, ?_, fun k ↦ by fin_cases k <;> simp [F₁], ?_⟩
  · intro k ℓ hkℓ
    fin_cases k <;> fin_cases ℓ <;> try exact (hkℓ rfl).elim
    all_goals simp [F₁]
  · intro hdiag
    have h01 : (F₂.submatrix (Fin.castLE hM) id) 0 1 = 0 := hdiag (by decide : (0 : Fin 2) ≠ 1)
    have hval : (F₂.submatrix (Fin.castLE hM) id) 0 1 = 1 := by simp [F₂, τ, F₁]
    linarith

/-! ### Sharpness counterexamples for `𝓜'` -/

/-- For `2 ≤ K`, any anchor admixture matrix `Q ∈ 𝓠_K^{an}` that also contains a strictly positive
column necessarily has at least `K + 1` columns. -/
theorem add_one_le_of_mem_anchorAdmixtureMatrices_of_pos_col {K N : ℕ} (hK : 2 ≤ K)
    {Q : Matrix (Fin K) (Fin N) ℝ} (hQ : Q ∈ anchorAdmixtureMatrices K N)
    (hpos : ∃ i : Fin N, ∀ k : Fin K, 0 < Q k i) :
    K + 1 ≤ N := by
  classical
  obtain ⟨-, hanc⟩ := mem_anchorAdmixtureMatrices_iff.mp hQ
  obtain ⟨i₀, hi₀⟩ := hpos
  choose f hf using hanc
  refine add_one_le_of_injective_ne (injective_of_anchor_col hf) i₀ fun k hfk ↦ ?_
  obtain ⟨ℓ, hℓ⟩ := exists_ne_fin hK k
  have h0 : Q ℓ (f k) = 0 := by
    simpa [Matrix.col_apply, Pi.single_eq_of_ne hℓ] using congr_fun (hf k) ℓ
  rw [hfk] at h0
  linarith [hi₀ ℓ]

/-- If `2 ≤ K`, `F ∈ 𝓕_K \ 𝓕_K^{in}`, and `Q ∈ 𝓠_K^{an}` has a column with all entries strictly
positive, then there exists `Q₂ ∈ 𝓠_K^{an}` such that `F * Q = F * Q₂` while `(F, Q)` and
`(F, Q₂)` are not permutation equivalent. -/
theorem exists_anchorAdmixture_mul_eq_not_equiv_of_notMem_indepFreq {M K N : ℕ} (hK : 2 ≤ K)
    {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ freqMatrices M K \ indepFreqMatrices M K)
    {Q : Matrix (Fin K) (Fin N) ℝ} (hQ : Q ∈ anchorAdmixtureMatrices K N)
    (hpos : ∃ i : Fin N, ∀ k : Fin K, 0 < Q k i) :
    ∃ Q₂ ∈ anchorAdmixtureMatrices K N,
      F * Q = F * Q₂ ∧ ¬ AdmixtureEquivFixed F Q F Q₂ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hpos
  obtain ⟨hF_freq, hF_not_ind⟩ := hF
  have hnot_aff : ¬ AffineIndependent ℝ F.col := fun haff ↦
    hF_not_ind (mem_indepFreqMatrices_iff_affineIndependent.mpr ⟨hF_freq, haff⟩)
  obtain ⟨hQ_adm, hQ_anc⟩ := mem_anchorAdmixtureMatrices_iff.mp hQ
  obtain ⟨hQ_nn, hQ_sum⟩ := mem_admixtureMatrices_iff.mp hQ_adm
  have hw_open : IsOpenConvexWeight (Fin K) (Q.col i₀) :=
    isOpenConvexWeight_iff.mpr ⟨fun k ↦ hi₀ k, hQ_sum i₀⟩
  obtain ⟨c, hc, hc_ne, hc_sum⟩ :=
    exists_ne_isConvexWeight_of_not_affineIndependent hnot_aff hw_open
  obtain ⟨hc_nn, hc_one⟩ := isConvexWeight_iff.mp hc
  let Q₂ : Matrix (Fin K) (Fin N) ℝ := Matrix.of fun k j ↦ if j = i₀ then c k else Q k j
  have hQ₂_adm : Q₂ ∈ admixtureMatrices K N := by
    rw [mem_admixtureMatrices_iff]
    refine ⟨fun k j ↦ ?_, fun j ↦ ?_⟩
    · simp only [Q₂, Matrix.of_apply]; split_ifs <;> [exact hc_nn k; exact hQ_nn k j]
    · rcases eq_or_ne j i₀ with rfl | hj
      · simpa [Q₂] using hc_one
      · simpa [Q₂, hj] using hQ_sum j
  have hne_i₀ : ∀ {k : Fin K} {j : Fin N}, Q.col j = Pi.single k 1 → j ≠ i₀ := by
    intro k j hj hji
    obtain ⟨ℓ, hℓ⟩ := exists_ne_fin hK k
    have h0 : Q ℓ j = 0 := by
      simpa [Matrix.col_apply, Pi.single_eq_of_ne hℓ] using congr_fun hj ℓ
    rw [hji] at h0; linarith [hi₀ ℓ]
  have hQ₂_anc : Q₂ ∈ anchorAdmixtureMatrices K N := by
    rw [mem_anchorAdmixtureMatrices_iff]
    refine ⟨hQ₂_adm, fun k ↦ ?_⟩
    obtain ⟨j, hj⟩ := hQ_anc k
    exact ⟨j, funext fun ℓ ↦ by simpa [Q₂, Matrix.col_apply, hne_i₀ hj] using congr_fun hj ℓ⟩
  have hmul : F * Q = F * Q₂ := by
    ext s j
    rcases eq_or_ne j i₀ with rfl | hj
    · have hcol_eq : (F * Q₂).col j = (F * Q).col j := by
        rw [← col_mul_eq_sum_smul F Q₂ j, ← col_mul_eq_sum_smul F Q j]
        simp only [Q₂, Matrix.of_apply, ↓reduceIte]
        exact hc_sum
      exact (congr_fun hcol_eq s).symm
    · simp [Matrix.mul_apply, Q₂, hj]
  refine ⟨Q₂, hQ₂_anc, hmul, fun hadm ↦ ?_⟩
  obtain ⟨π, -, hQ_perm⟩ := admixtureEquivFixed_iff.mp hadm
  have hπ_id : ∀ k : Fin K, π k = k := by
    intro k
    obtain ⟨j, hj⟩ := hQ_anc k
    have h1 : Q (π k) j = 1 := by
      have hqk : Q₂ k j = Q k j := by simp [Q₂, hne_i₀ hj]
      have hk1 : Q k j = 1 := by simpa [Matrix.col_apply] using congr_fun hj k
      linarith [hQ_perm k j]
    by_contra hπk
    have h0 : Q (π k) j = 0 := by
      simpa [Matrix.col_apply, Pi.single_eq_of_ne hπk] using congr_fun hj (π k)
    linarith
  apply hc_ne
  ext k
  simpa [Q₂, Matrix.col_apply, hπ_id k] using hQ_perm k i₀

private noncomputable def shearFreqMatrix {M K : ℕ} (F : Matrix (Fin M) (Fin K) ℝ)
    (k₀ k₁ : Fin K) (δ : ℝ) : Matrix (Fin M) (Fin K) ℝ :=
  Matrix.of fun s k ↦ if k = k₀ then (F s k₀ - δ * F s k₁) / (1 - δ) else F s k

private noncomputable def shearAdmixtureMatrix {K N : ℕ} (Q : Matrix (Fin K) (Fin N) ℝ)
    (k₀ k₁ : Fin K) (δ : ℝ) : Matrix (Fin K) (Fin N) ℝ :=
  Matrix.of fun k i ↦
    if k = k₀ then (1 - δ) * Q k₀ i else if k = k₁ then Q k₁ i + δ * Q k₀ i else Q k i

private lemma shearFreqMatrix_mem_indepFreqMatrices {M K : ℕ} {F : Matrix (Fin M) (Fin K) ℝ}
    (hF : F ∈ indepFreqMatrices M K) {k₀ k₁ : Fin K} (hk₁₀ : k₁ ≠ k₀) {δ : ℝ}
    (hδ₀ : 0 < δ) (h1δ : 0 < 1 - δ) (hk₀ : ∀ s : Fin M, δ ≤ F s k₀ ∧ F s k₀ ≤ 1 - δ) :
    shearFreqMatrix F k₀ k₁ δ ∈ indepFreqMatrices M K := by
  classical
  obtain ⟨hF_freq, haff⟩ := mem_indepFreqMatrices_iff_affineIndependent.mp hF
  have hF_bounds := mem_freqMatrices_iff.mp hF_freq
  have hfreq₂ : shearFreqMatrix F k₀ k₁ δ ∈ freqMatrices M K := by
    rw [mem_freqMatrices_iff]
    intro s k
    simp only [shearFreqMatrix, Matrix.of_apply]
    split_ifs
    · obtain ⟨hk₀_lo, hk₀_hi⟩ := hk₀ s
      obtain ⟨hk₁_lo, hk₁_hi⟩ := hF_bounds s k₁
      exact ⟨div_nonneg (by nlinarith) h1δ.le, (div_le_one h1δ).mpr (by nlinarith)⟩
    · exact hF_bounds s k
  refine mem_indepFreqMatrices_iff_affineIndependent.mpr ⟨hfreq₂, ?_⟩
  rw [affineIndependent_iff_of_fintype] at haff ⊢
  intro w hw_sum hw_vsub
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ w _ hw_sum 0,
    Finset.weightedVSubOfPoint_apply] at hw_vsub
  simp only [vsub_eq_sub, sub_zero] at hw_vsub
  let w' : Fin K → ℝ := fun k ↦
    if k = k₀ then w k₀ / (1 - δ) else if k = k₁ then w k₁ - δ * w k₀ / (1 - δ) else w k
  have hne : 1 - δ ≠ 0 := h1δ.ne'
  have hw'_sum : ∑ k : Fin K, w' k = 0 := by
    refine (sum_eq_of_pair_eq hk₁₀ ?_ fun k hk₀_ne hk₁_ne ↦ by simp [w', hk₀_ne, hk₁_ne]).trans
      hw_sum
    simp only [w', ↓reduceIte, hk₁₀]; field_simp; ring
  have hw'_comb : ∑ k : Fin K, w' k • F.col k = 0 := by
    refine (sum_eq_of_pair_eq hk₁₀ ?_ fun k hk₀_ne hk₁_ne ↦ ?_).trans hw_vsub
    · ext s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, w',
        shearFreqMatrix, Matrix.of_apply, ↓reduceIte, hk₁₀]
      field_simp; ring
    · ext s; simp [w', shearFreqMatrix, Matrix.col_apply, hk₀_ne, hk₁_ne]
  have hw'_vsub : Finset.univ.weightedVSub F.col w' = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ w' F.col hw'_sum 0,
      Finset.weightedVSubOfPoint_apply]
    simpa only [vsub_eq_sub, sub_zero] using hw'_comb
  have hw'_zero := haff w' hw'_sum hw'_vsub
  have hwk₀ : w k₀ = 0 :=
    (div_eq_zero_iff.mp (by simpa [w'] using hw'_zero k₀)).resolve_right hne
  have hwk₁ : w k₁ = 0 := by
    have h1 : w k₁ - δ * w k₀ / (1 - δ) = 0 := by simpa [w', hk₁₀] using hw'_zero k₁
    rw [hwk₀] at h1
    simpa using h1
  intro k
  by_cases hk₀_eq : k = k₀
  · exact hk₀_eq ▸ hwk₀
  · by_cases hk₁_eq : k = k₁
    · exact hk₁_eq ▸ hwk₁
    · simpa [w', hk₀_eq, hk₁_eq] using hw'_zero k

private lemma shearAdmixtureMatrix_mem_and_anchors {K N : ℕ} {Q : Matrix (Fin K) (Fin N) ℝ}
    (hQ : Q ∈ admixtureMatrices K N) {k₀ k₁ : Fin K} (hk₁₀ : k₁ ≠ k₀) {δ : ℝ}
    (hδ₀ : 0 < δ) (h1δ : 0 < 1 - δ) :
    shearAdmixtureMatrix Q k₀ k₁ δ ∈ admixtureMatrices K N \ anchorAdmixtureMatrices K N ∧
      {k : Fin K | ∃ i : Fin N, (shearAdmixtureMatrix Q k₀ k₁ δ).col i = Pi.single k 1} =
        {k : Fin K | ∃ i : Fin N, Q.col i = Pi.single k 1} \ {k₀} := by
  classical
  obtain ⟨hQ_nn, hQ_sum⟩ := mem_admixtureMatrices_iff.mp hQ
  let Q₂ := shearAdmixtureMatrix Q k₀ k₁ δ
  have hQ₂_adm : Q₂ ∈ admixtureMatrices K N := by
    rw [mem_admixtureMatrices_iff]
    refine ⟨fun k i ↦ ?_, fun i ↦ ?_⟩
    · simp only [Q₂, shearAdmixtureMatrix, Matrix.of_apply]
      split_ifs
      · exact mul_nonneg h1δ.le (hQ_nn k₀ i)
      · exact add_nonneg (hQ_nn k₁ i) (mul_nonneg hδ₀.le (hQ_nn k₀ i))
      · exact hQ_nn k i
    · refine (sum_eq_of_pair_eq hk₁₀ ?_ fun k hk₀_ne hk₁_ne ↦ ?_).trans (hQ_sum i)
      · simp only [Q₂, shearAdmixtureMatrix, Matrix.of_apply, ↓reduceIte, hk₁₀]; ring
      · simp [Q₂, shearAdmixtureMatrix, hk₀_ne, hk₁_ne]
  have hnot_k₀ : ∀ i : Fin N, Q₂.col i ≠ Pi.single k₀ 1 := by
    intro i hcol
    have h1 : Q₂ k₀ i = 1 := by simpa [Matrix.col_apply] using congr_fun hcol k₀
    have hle : Q k₀ i ≤ 1 := entry_le_one_of_mem_admixtureMatrices hQ k₀ i
    have hval : Q₂ k₀ i = (1 - δ) * Q k₀ i := by simp [Q₂, shearAdmixtureMatrix]
    nlinarith
  have hcol_eq_of_zero : ∀ {i : Fin N}, Q k₀ i = 0 → Q₂.col i = Q.col i := fun {i} hz ↦ by
    ext ℓ; simp only [Q₂, shearAdmixtureMatrix, Matrix.col_apply, Matrix.of_apply]
    split_ifs with hℓ₀ hℓ₁
    · subst hℓ₀; simp [hz]
    · subst hℓ₁; simp [hz]
    · rfl
  have hanchors : {k : Fin K | ∃ i : Fin N, Q₂.col i = Pi.single k 1} =
      {k : Fin K | ∃ i : Fin N, Q.col i = Pi.single k 1} \ {k₀} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi⟩
      have hk_ne₀ : k ≠ k₀ := fun h ↦ hnot_k₀ i (h ▸ hi)
      have hk₀_zero : Q k₀ i = 0 := by
        have h0 : (1 - δ) * Q k₀ i = 0 := by
          simpa [Q₂, shearAdmixtureMatrix, Matrix.col_apply, Pi.single_eq_of_ne (Ne.symm hk_ne₀)]
            using congr_fun hi k₀
        exact (mul_eq_zero.mp h0).resolve_left h1δ.ne'
      exact ⟨⟨i, (hcol_eq_of_zero hk₀_zero).symm.trans hi⟩, hk_ne₀⟩
    · rintro ⟨⟨i, hi⟩, hk_ne₀⟩
      have hk₀_zero : Q k₀ i = 0 := by
        simpa only [Matrix.col_apply, Pi.single_eq_of_ne (Ne.symm hk_ne₀)] using congr_fun hi k₀
      exact ⟨i, (hcol_eq_of_zero hk₀_zero).trans hi⟩
  refine ⟨⟨hQ₂_adm, fun hanc ↦ ?_⟩, hanchors⟩
  obtain ⟨i, hi⟩ := (mem_anchorAdmixtureMatrices_iff.mp hanc).2 k₀
  exact hnot_k₀ i hi

/-- If `2 ≤ K`, `F ∈ 𝓕_K^{in}` has a column `k₀` bounded in `[δ, 1 - δ]` for some `0 < δ < 1 / 2`,
and `Q ∈ 𝓠_K`, then there exist `F₂ ∈ 𝓕_K^{in}` and `Q₂ ∈ 𝓠_K \ 𝓠_K^{an}` such that
`F * Q = F₂ * Q₂`, `(F, Q)` and `(F₂, Q₂)` are not permutation equivalent, and the anchor-column
index set of `Q₂` equals that of `Q` minus `{k₀}`. -/
theorem exists_notMem_anchorAdmixture_mul_eq_not_equiv {M K N : ℕ} (hK : 2 ≤ K)
    {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ indepFreqMatrices M K)
    {k₀ : Fin K} {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hk₀ : ∀ s : Fin M, δ ≤ F s k₀ ∧ F s k₀ ≤ 1 - δ)
    {Q : Matrix (Fin K) (Fin N) ℝ} (hQ : Q ∈ admixtureMatrices K N) :
    ∃ (F₂ : Matrix (Fin M) (Fin K) ℝ) (Q₂ : Matrix (Fin K) (Fin N) ℝ),
      F₂ ∈ indepFreqMatrices M K ∧
        Q₂ ∈ admixtureMatrices K N \ anchorAdmixtureMatrices K N ∧
        F * Q = F₂ * Q₂ ∧
        ¬ AdmixtureEquivFixed F Q F₂ Q₂ ∧
        {k : Fin K | ∃ i : Fin N, Q₂.col i = Pi.single k 1} =
          {k : Fin K | ∃ i : Fin N, Q.col i = Pi.single k 1} \ {k₀} := by
  classical
  obtain ⟨k₁, hk₁₀⟩ := exists_ne_fin hK k₀
  have h1δ : 0 < 1 - δ := by linarith [hδ₁]
  have hne : 1 - δ ≠ 0 := h1δ.ne'
  let F₂ := shearFreqMatrix F k₀ k₁ δ
  let Q₂ := shearAdmixtureMatrix Q k₀ k₁ δ
  have hF₂_ind := shearFreqMatrix_mem_indepFreqMatrices hF hk₁₀ hδ₀ h1δ hk₀
  obtain ⟨hQ₂_diff, hQ₂_anc⟩ := shearAdmixtureMatrix_mem_and_anchors hQ hk₁₀ hδ₀ h1δ
  have hmul : F * Q = F₂ * Q₂ := by
    ext s i; simp only [Matrix.mul_apply]
    refine sum_eq_of_pair_eq hk₁₀ ?_ fun k hk₀_ne hk₁_ne ↦ ?_
    · simp only [F₂, Q₂, shearFreqMatrix, shearAdmixtureMatrix, Matrix.of_apply, ↓reduceIte, hk₁₀]
      field_simp; ring
    · dsimp only [F₂, Q₂]; simp [shearFreqMatrix, shearAdmixtureMatrix, hk₀_ne, hk₁_ne]
  refine ⟨F₂, Q₂, hF₂_ind, hQ₂_diff, hmul, fun hadm ↦ ?_, hQ₂_anc⟩
  obtain ⟨π, hF_perm, -⟩ := admixtureEquivFixed_iff_col_row.mp hadm
  obtain ⟨-, haff⟩ := mem_indepFreqMatrices_iff_affineIndependent.mp hF
  rw [affineIndependent_iff_of_fintype] at haff
  let w : Fin K → ℝ := Pi.single k₀ 1 - Pi.single k₁ δ - Pi.single (π k₀) (1 - δ)
  have hw_sum : ∑ k : Fin K, w k = 0 := by
    simp only [w, Pi.sub_apply, Finset.sum_sub_distrib, sum_pi_single_eq]; ring
  have hw_comb : ∑ k : Fin K, w k • F.col k = 0 := by
    ext s
    have hs := congr_fun (hF_perm k₀) s
    simp only [F₂, shearFreqMatrix, Matrix.col_apply, Matrix.of_apply, ↓reduceIte] at hs
    have hmul_eq : F s k₀ - δ * F s k₁ = F s (π k₀) * (1 - δ) := (div_eq_iff hne).mp hs
    simp only [w, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply, sum_pi_single_mul]
    linarith
  have hw_vsub : Finset.univ.weightedVSub F.col w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ w F.col hw_sum 0,
      Finset.weightedVSubOfPoint_apply]
    simpa only [vsub_eq_sub, sub_zero] using hw_comb
  have hw_zero := haff w hw_sum hw_vsub k₀
  simp only [w, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hk₁₀.symm] at hw_zero
  by_cases hπ : π k₀ = k₀
  · rw [hπ, Pi.single_eq_same] at hw_zero; linarith
  · rw [Pi.single_eq_of_ne (Ne.symm hπ)] at hw_zero; linarith

/-! ### Sharpness counterexamples for `𝓜''` -/

/-- For `2 ≤ K`, any anchor frequency matrix `F ∈ 𝓕_K^{an}` that also contains a row bounded below
by `δ > 0` necessarily has at least `K + 1` rows. -/
theorem add_one_le_of_mem_anchorFreqMatrices_of_pos_row {M K : ℕ} (hK : 2 ≤ K)
    {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ anchorFreqMatrices M K)
    {δ : ℝ} (hδ : 0 < δ) (hi : ∃ i : Fin M, ∀ k : Fin K, δ ≤ F i k) :
    K + 1 ≤ M := by
  classical
  obtain ⟨-, hanc⟩ := mem_anchorFreqMatrices_iff.mp hF
  obtain ⟨i₀, hi₀⟩ := hi
  choose f hf_pos hf_zero using hanc
  refine add_one_le_of_injective_ne (injective_of_anchor_row hf_pos hf_zero) i₀ fun k hfk ↦ ?_
  obtain ⟨ℓ, hℓ⟩ := exists_ne_fin hK k
  have h0 : F (f k) ℓ = 0 := hf_zero k ℓ hℓ
  rw [hfk] at h0
  linarith [hi₀ ℓ]

/-- If `2 ≤ K`, `F ∈ 𝓕_K^{an}` has a row `i` with entries in `[δ, 1 - δ]` for some `δ > 0`, and
`Q ∈ 𝓠_K \ 𝓠_K^{in}`, then there exists `F₂ ∈ 𝓕_K^{an}` such that `F * Q = F₂ * Q` while
`(F, Q)` and `(F₂, Q)` are not permutation equivalent. -/
theorem exists_anchorFreq_mul_eq_not_equiv_of_notMem_indepAdmixture {M K N : ℕ} (hK : 2 ≤ K)
    {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ anchorFreqMatrices M K)
    {δ : ℝ} (hδ : 0 < δ) {i : Fin M} (hi : ∀ k : Fin K, δ ≤ F i k ∧ F i k ≤ 1 - δ)
    {Q : Matrix (Fin K) (Fin N) ℝ}
    (hQ : Q ∈ admixtureMatrices K N \ indepAdmixtureMatrices K N) :
    ∃ F₂ ∈ anchorFreqMatrices M K,
      F * Q = F₂ * Q ∧ ¬ AdmixtureEquivFixed F Q F₂ Q := by
  classical
  obtain ⟨hQ_adm, hQ_not_ind⟩ := hQ
  have hnot_li : ¬ LinearIndependent ℝ Q.row := fun hli ↦
    hQ_not_ind (mem_indepAdmixtureMatrices_iff.mpr ⟨hQ_adm, hli⟩)
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨v, hv_sum, k_nz, hvk_nz⟩ := hnot_li
  let B : ℝ := 1 + ∑ k : Fin K, |v k|
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∑ k : Fin K, |v k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg (v k)
    linarith
  let α : ℝ := δ / B
  have hα_pos : 0 < α := div_pos hδ hB_pos
  have hαv_bounds : ∀ k : Fin K, -δ ≤ α * v k ∧ α * v k ≤ δ := fun k ↦ by
    refine abs_le.mp ?_
    have habs_le : |v k| ≤ B := by
      have hle := Finset.single_le_sum (fun ℓ _ ↦ abs_nonneg (v ℓ)) (Finset.mem_univ k)
      linarith
    rw [abs_mul, abs_of_pos hα_pos]
    calc
      α * |v k| = δ * (|v k| / B) := by dsimp [α]; ring
      _ ≤ δ * 1 := by gcongr; exact (div_le_one hB_pos).mpr habs_le
      _ = δ := mul_one δ
  obtain ⟨hF_freq, hF_anc⟩ := mem_anchorFreqMatrices_iff.mp hF
  have hF_bounds := mem_freqMatrices_iff.mp hF_freq
  let F₂ : Matrix (Fin M) (Fin K) ℝ :=
    Matrix.of fun s k ↦ if s = i then F i k + α * v k else F s k
  have hF₂_freq : F₂ ∈ freqMatrices M K := by
    rw [mem_freqMatrices_iff]; intro s k; simp only [F₂, Matrix.of_apply]
    split_ifs
    · exact ⟨by linarith [(hi k).1, (hαv_bounds k).1], by linarith [(hi k).2, (hαv_bounds k).2]⟩
    · exact hF_bounds s k
  have hne_i : ∀ {k : Fin K} {s : Fin M}, (∀ ℓ : Fin K, ℓ ≠ k → F s ℓ = 0) → s ≠ i := by
    intro k s hs_zero hsi
    obtain ⟨ℓ, hℓ⟩ := exists_ne_fin hK k
    have h0 : F s ℓ = 0 := hs_zero ℓ hℓ
    rw [hsi] at h0; linarith [(hi ℓ).1]
  have hF₂_anc : F₂ ∈ anchorFreqMatrices M K := by
    rw [mem_anchorFreqMatrices_iff]
    refine ⟨hF₂_freq, fun k ↦ ?_⟩
    obtain ⟨s, hs_pos, hs_zero⟩ := hF_anc k
    exact ⟨s, by simpa [F₂, hne_i hs_zero] using hs_pos,
      fun ℓ hℓ ↦ by simpa [F₂, hne_i hs_zero] using hs_zero ℓ hℓ⟩
  have hmul : F * Q = F₂ * Q := by
    ext s j
    rcases eq_or_ne s i with rfl | hs
    · have hvj : ∑ k : Fin K, v k * Q k j = 0 := by
        simpa [Matrix.row_apply] using congr_fun hv_sum j
      simp only [Matrix.mul_apply, F₂, Matrix.of_apply, ↓reduceIte]
      calc
        ∑ k : Fin K, F s k * Q k j
            = (∑ k : Fin K, F s k * Q k j) + α * (∑ k : Fin K, v k * Q k j) := by
              rw [hvj, mul_zero, add_zero]
        _ = ∑ k : Fin K, (F s k + α * v k) * Q k j := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp [Matrix.mul_apply, F₂, hs]
  refine ⟨F₂, hF₂_anc, hmul, fun hadm ↦ ?_⟩
  obtain ⟨π, hF_perm, -⟩ := admixtureEquivFixed_iff.mp hadm
  have hπ_id : ∀ k : Fin K, π k = k := by
    intro k
    obtain ⟨s, hs_pos, hs_zero⟩ := hF_anc k
    have hpos_π : 0 < F s (π k) := by
      have hf₂ : F₂ s k = F s k := by simp [F₂, hne_i hs_zero]
      linarith [hF_perm s k]
    by_contra hπk
    linarith [hs_zero (π k) hπk]
  have hi_eq : F₂ i k_nz = F i (π k_nz) := hF_perm i k_nz
  rw [hπ_id k_nz] at hi_eq
  simp only [F₂, Matrix.of_apply, ↓reduceIte] at hi_eq
  exact (mul_ne_zero hα_pos.ne' hvk_nz) (by linarith)

private def dualShearFreqMatrix {M K : ℕ} (F : Matrix (Fin M) (Fin K) ℝ)
    (k₀ k₁ : Fin K) (δ : ℝ) : Matrix (Fin M) (Fin K) ℝ :=
  Matrix.of fun s k ↦ if k = k₁ then (1 - δ) * F s k₁ + δ * F s k₀ else F s k

private noncomputable def dualShearAdmixtureMatrix {K N : ℕ} (Q : Matrix (Fin K) (Fin N) ℝ)
    (k₀ k₁ : Fin K) (δ : ℝ) : Matrix (Fin K) (Fin N) ℝ :=
  Matrix.of fun k i ↦
    if k = k₁ then Q k₁ i / (1 - δ)
    else if k = k₀ then Q k₀ i - δ / (1 - δ) * Q k₁ i else Q k i

private lemma dualShearFreqMatrix_mem_and_anchors {M K : ℕ} {F : Matrix (Fin M) (Fin K) ℝ}
    (hF : F ∈ freqMatrices M K) {k₀ k₁ : Fin K} (hk₁₀ : k₁ ≠ k₀) {δ : ℝ}
    (hδ₀ : 0 < δ) (h1δ : 0 < 1 - δ) :
    dualShearFreqMatrix F k₀ k₁ δ ∈ freqMatrices M K \ anchorFreqMatrices M K ∧
      {k : Fin K |
        ∃ (s : Fin M) (δ_k : ℝ),
          0 < δ_k ∧ (dualShearFreqMatrix F k₀ k₁ δ).row s = δ_k • Pi.single k 1} =
      {k : Fin K |
        ∃ (s : Fin M) (δ_k : ℝ), 0 < δ_k ∧ F.row s = δ_k • Pi.single k 1} \ {k₀} := by
  classical
  have hF_bounds := mem_freqMatrices_iff.mp hF
  let F₂ := dualShearFreqMatrix F k₀ k₁ δ
  have hF₂_freq : F₂ ∈ freqMatrices M K := by
    rw [mem_freqMatrices_iff]; intro s k; simp only [F₂, dualShearFreqMatrix, Matrix.of_apply]
    split_ifs
    · obtain ⟨h1_lo, h1_hi⟩ := hF_bounds s k₁
      obtain ⟨h0_lo, h0_hi⟩ := hF_bounds s k₀
      exact ⟨by nlinarith, by nlinarith⟩
    · exact hF_bounds s k
  have hnot_k₀ : ¬ ∃ (s : Fin M) (δ_k : ℝ), 0 < δ_k ∧ F₂.row s = δ_k • Pi.single k₀ 1 := by
    rintro ⟨s, δ_k, hδ_k, hrow⟩
    obtain ⟨hpos, hzero⟩ := (exists_pos_row_eq_single_iff F₂ s k₀).mp ⟨δ_k, hδ_k, hrow⟩
    have hf₀ : 0 < F s k₀ := by simpa [F₂, dualShearFreqMatrix, hk₁₀.symm] using hpos
    have hf₁ : (1 - δ) * F s k₁ + δ * F s k₀ = 0 := by
      simpa [F₂, dualShearFreqMatrix] using hzero k₁ hk₁₀
    nlinarith [(hF_bounds s k₁).1]
  have hanchors :
      {k : Fin K | ∃ (s : Fin M) (δ_k : ℝ), 0 < δ_k ∧ F₂.row s = δ_k • Pi.single k 1} =
      {k : Fin K | ∃ (s : Fin M) (δ_k : ℝ), 0 < δ_k ∧ F.row s = δ_k • Pi.single k 1} \ {k₀} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
      exists_pos_row_eq_single_iff]
    constructor
    · rintro ⟨s, hpos, hzero⟩
      have hk_ne₀ : k ≠ k₀ := fun h ↦
        hnot_k₀ ⟨s, (exists_pos_row_eq_single_iff F₂ s k₀).mpr (h ▸ ⟨hpos, hzero⟩)⟩
      have hf_k₀ : F s k₀ = 0 := by
        simpa [F₂, dualShearFreqMatrix, hk₁₀.symm] using hzero k₀ (Ne.symm hk_ne₀)
      refine ⟨⟨s, ?_, fun ℓ hℓ ↦ ?_⟩, hk_ne₀⟩
      · by_cases hk₁_eq : k = k₁
        · subst hk₁_eq
          simp only [F₂, dualShearFreqMatrix, Matrix.of_apply, ↓reduceIte, hf_k₀, mul_zero,
            add_zero] at hpos
          exact pos_of_mul_pos_right hpos h1δ.le
        · simpa [F₂, dualShearFreqMatrix, hk₁_eq] using hpos
      · by_cases hℓ₁ : ℓ = k₁
        · subst hℓ₁
          have h0 := hzero ℓ hℓ
          simp only [F₂, dualShearFreqMatrix, Matrix.of_apply, ↓reduceIte, hf_k₀, mul_zero,
            add_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left h1δ.ne'
        · simpa [F₂, dualShearFreqMatrix, hℓ₁] using hzero ℓ hℓ
    · rintro ⟨⟨s, hpos, hzero⟩, hk_ne₀⟩
      have hf_k₀ : F s k₀ = 0 := hzero k₀ (Ne.symm hk_ne₀)
      refine ⟨s, ?_, fun ℓ hℓ ↦ ?_⟩
      · by_cases hk₁_eq : k = k₁
        · subst hk₁_eq; simp [F₂, dualShearFreqMatrix, hf_k₀, mul_pos h1δ hpos]
        · simpa [F₂, dualShearFreqMatrix, hk₁_eq] using hpos
      · by_cases hℓ₁ : ℓ = k₁
        · subst hℓ₁; simp [F₂, dualShearFreqMatrix, hzero ℓ hℓ, hf_k₀]
        · simpa [F₂, dualShearFreqMatrix, hℓ₁] using hzero ℓ hℓ
  refine ⟨⟨hF₂_freq, fun hanc ↦ ?_⟩, hanchors⟩
  exact hnot_k₀ ((mem_anchorFreqMatrices_iff_row_single.mp hanc).2 k₀)

private lemma dualShearAdmixtureMatrix_mem_indepAdmixtureMatrices {K N : ℕ}
    {Q : Matrix (Fin K) (Fin N) ℝ} (hQ : Q ∈ indepAdmixtureMatrices K N)
    {k₀ k₁ : Fin K} (hk₁₀ : k₁ ≠ k₀) {δ : ℝ} (hδ₀ : 0 < δ) (h1δ : 0 < 1 - δ)
    (hk₀ : ∀ i : Fin N, δ ≤ Q k₀ i) :
    dualShearAdmixtureMatrix Q k₀ k₁ δ ∈ indepAdmixtureMatrices K N := by
  classical
  obtain ⟨hQ_adm, hq_li⟩ := mem_indepAdmixtureMatrices_iff.mp hQ
  obtain ⟨hQ_nn, hQ_sum⟩ := mem_admixtureMatrices_iff.mp hQ_adm
  let Q₂ := dualShearAdmixtureMatrix Q k₀ k₁ δ
  have hne : 1 - δ ≠ 0 := h1δ.ne'
  have hQ₂_adm : Q₂ ∈ admixtureMatrices K N := by
    rw [mem_admixtureMatrices_iff]
    refine ⟨fun k i ↦ ?_, fun i ↦ ?_⟩
    · simp only [Q₂, dualShearAdmixtureMatrix, Matrix.of_apply]
      split_ifs
      · exact div_nonneg (hQ_nn k₁ i) h1δ.le
      · have hpair_le : Q k₀ i + Q k₁ i ≤ 1 := by
          have hrest_nn : 0 ≤ ∑ m ∈ (Finset.univ.erase k₀).erase k₁, Q m i :=
            Finset.sum_nonneg fun m _ ↦ hQ_nn m i
          linarith [sum_pair_erase hk₁₀ (fun m ↦ Q m i), hQ_sum i]
        have hsub : δ / (1 - δ) * Q k₁ i ≤ δ := by
          calc
            δ / (1 - δ) * Q k₁ i ≤ δ / (1 - δ) * (1 - δ) :=
              mul_le_mul_of_nonneg_left (by linarith [hk₀ i]) (div_nonneg hδ₀.le h1δ.le)
            _ = δ := div_mul_cancel₀ δ hne
        linarith [hk₀ i]
      · exact hQ_nn k i
    · refine (sum_eq_of_pair_eq hk₁₀ ?_ fun k hk₀_ne hk₁_ne ↦ ?_).trans (hQ_sum i)
      · simp only [Q₂, dualShearAdmixtureMatrix, Matrix.of_apply, ↓reduceIte, hk₁₀.symm]
        field_simp; ring
      · dsimp only [Q₂]; simp [dualShearAdmixtureMatrix, hk₀_ne, hk₁_ne]
  refine mem_indepAdmixtureMatrices_iff.mpr ⟨hQ₂_adm, ?_⟩
  rw [Fintype.linearIndependent_iff] at hq_li ⊢
  intro g hg
  let g' : Fin K → ℝ := fun k ↦
    if k = k₀ then g k₀ else if k = k₁ then (g k₁ - δ * g k₀) / (1 - δ) else g k
  have hg'_sum : ∑ k : Fin K, g' k • Q.row k = 0 := by
    refine (sum_eq_of_pair_eq hk₁₀ ?_ fun k hk₀_ne hk₁_ne ↦ ?_).trans hg
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, g',
        dualShearAdmixtureMatrix, Matrix.of_apply, ↓reduceIte, hk₁₀, hk₁₀.symm]
      field_simp; ring
    · ext i; simp [g', dualShearAdmixtureMatrix, Matrix.row_apply, hk₀_ne, hk₁_ne]
  have hg'_zero := hq_li g' hg'_sum
  have hgk₀ : g k₀ = 0 := by simpa [g'] using hg'_zero k₀
  have hgk₁ : g k₁ = 0 := by
    have hnum : g k₁ - δ * g k₀ = 0 :=
      (div_eq_zero_iff.mp (by simpa [g', hk₁₀] using hg'_zero k₁)).resolve_right hne
    rw [hgk₀] at hnum; linarith
  intro k
  by_cases hk₀_eq : k = k₀
  · exact hk₀_eq ▸ hgk₀
  · by_cases hk₁_eq : k = k₁
    · exact hk₁_eq ▸ hgk₁
    · simpa [g', hk₀_eq, hk₁_eq] using hg'_zero k

/-- If `2 ≤ K`, `F ∈ 𝓕_K`, and `Q ∈ 𝓠_K^{in}` has a row `k₀` bounded below by `δ` for some
`0 < δ < 1 / 2`, then there exist `F₂ ∈ 𝓕_K \ 𝓕_K^{an}` and `Q₂ ∈ 𝓠_K^{in}` such that
`F * Q = F₂ * Q₂`, `(F, Q)` and `(F₂, Q₂)` are not permutation equivalent, and the anchor-row index
set of `F₂` equals that of `F` minus `{k₀}`. -/
theorem exists_notMem_anchorFreq_mul_eq_not_equiv {M K N : ℕ} (hK : 2 ≤ K)
    {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ freqMatrices M K)
    {Q : Matrix (Fin K) (Fin N) ℝ} (hQ : Q ∈ indepAdmixtureMatrices K N)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) {k₀ : Fin K}
    (hk₀ : ∀ i : Fin N, δ ≤ Q k₀ i) :
    ∃ (F₂ : Matrix (Fin M) (Fin K) ℝ) (Q₂ : Matrix (Fin K) (Fin N) ℝ),
      F₂ ∈ freqMatrices M K \ anchorFreqMatrices M K ∧
        Q₂ ∈ indepAdmixtureMatrices K N ∧
        F * Q = F₂ * Q₂ ∧
        ¬ AdmixtureEquivFixed F Q F₂ Q₂ ∧
        {k : Fin K | ∃ (s : Fin M) (δ_k : ℝ), 0 < δ_k ∧ F₂.row s = δ_k • Pi.single k 1} =
          {k : Fin K | ∃ (s : Fin M) (δ_k : ℝ), 0 < δ_k ∧ F.row s = δ_k • Pi.single k 1} \
            {k₀} := by
  classical
  obtain ⟨k₁, hk₁₀⟩ := exists_ne_fin hK k₀
  have h1δ : 0 < 1 - δ := by linarith [hδ₁]
  have hne : 1 - δ ≠ 0 := h1δ.ne'
  let F₂ := dualShearFreqMatrix F k₀ k₁ δ
  let Q₂ := dualShearAdmixtureMatrix Q k₀ k₁ δ
  obtain ⟨hF₂_diff, hF₂_anc⟩ := dualShearFreqMatrix_mem_and_anchors hF hk₁₀ hδ₀ h1δ
  have hQ₂_ind := dualShearAdmixtureMatrix_mem_indepAdmixtureMatrices hQ hk₁₀ hδ₀ h1δ hk₀
  have hmul : F * Q = F₂ * Q₂ := by
    ext s i; simp only [Matrix.mul_apply]
    refine sum_eq_of_pair_eq hk₁₀ ?_ fun k hk₀_ne hk₁_ne ↦ ?_
    · simp only [F₂, Q₂, dualShearFreqMatrix, dualShearAdmixtureMatrix, Matrix.of_apply,
        ↓reduceIte, hk₁₀.symm]
      field_simp; ring
    · dsimp only [F₂, Q₂]; simp [dualShearFreqMatrix, dualShearAdmixtureMatrix, hk₀_ne, hk₁_ne]
  refine ⟨F₂, Q₂, hF₂_diff, hQ₂_ind, hmul, fun hadm ↦ ?_, hF₂_anc⟩
  obtain ⟨π, -, hQ_perm⟩ := admixtureEquivFixed_iff_col_row.mp hadm
  obtain ⟨-, hq_li⟩ := mem_indepAdmixtureMatrices_iff.mp hQ
  let c : Fin K → ℝ := Pi.single k₁ 1 - Pi.single (π k₁) (1 - δ)
  have hc_sum : ∑ k : Fin K, c k • Q.row k = 0 := by
    ext i
    have hi := congr_fun (hQ_perm k₁) i
    simp only [Q₂, dualShearAdmixtureMatrix, Matrix.row_apply, Matrix.of_apply, ↓reduceIte] at hi
    have hmul_eq : Q k₁ i = Q (π k₁) i * (1 - δ) := (div_eq_iff hne).mp hi
    simp only [c, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply, sum_pi_single_mul]
    linarith
  have hc_zero := Fintype.linearIndependent_iff.mp hq_li c hc_sum k₁
  simp only [c, Pi.sub_apply, Pi.single_eq_same] at hc_zero
  by_cases hπ : π k₁ = k₁
  · rw [hπ, Pi.single_eq_same] at hc_zero; linarith
  · rw [Pi.single_eq_of_ne (Ne.symm hπ)] at hc_zero; linarith

/-! ### Fixed-`K` maximality corollaries and boundary counterexamples -/

/-- When `K + 1 ≤ N`, any subset `F' ⊆ 𝓕_K` strictly larger than `𝓕_K^{in}` makes the fixed-`K`
model `F' × 𝓠_K^{an}` unidentifiable. -/
theorem not_isIdentifiableModel_superset_indepFreqMatrices {M K N : ℕ} (hN : K + 1 ≤ N)
    {F' : Set (Matrix (Fin M) (Fin K) ℝ)} (hstrict : indepFreqMatrices M K ⊂ F')
    (hsub : F' ⊆ freqMatrices M K) :
    ¬ IsIdentifiableModel (Sigma.mk K '' (F' ×ˢ anchorAdmixtureMatrices K N)) := by
  obtain ⟨F, hFF', hF_not_ind⟩ := Set.ssubset_iff_subset_ne.mp hstrict |>.2 |> fun hne ↦
    Set.not_subset.mp fun h ↦ hne (Set.Subset.antisymm hstrict.1 h)
  have hF_freq : F ∈ freqMatrices M K := hsub hFF'
  have hK : 2 ≤ K := by
    by_contra hlt
    have : Subsingleton (Fin K) := ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    exact hF_not_ind (mem_indepFreqMatrices_iff_affineIndependent.mpr
      ⟨hF_freq, affineIndependent_of_subsingleton ℝ F.col⟩)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  classical
  let Q : Matrix (Fin K) (Fin N) ℝ := Matrix.of fun k j ↦
    if hj : j.val < K then (Pi.single ⟨j.val, hj⟩ (1 : ℝ) : Fin K → ℝ) k else (K : ℝ)⁻¹
  have hQ_adm : Q ∈ admixtureMatrices K N := by
    rw [mem_admixtureMatrices_iff]
    refine ⟨fun k j ↦ ?_, fun j ↦ ?_⟩
    · simp only [Q, Matrix.of_apply]
      split_ifs with hj <;>
        [exact (IsConvexWeight.single ⟨j.val, hj⟩).nonneg k; exact inv_nonneg.mpr hK_pos.le]
    · by_cases hj : j.val < K <;> [simp [Q, hj]; simp [Q, hj, hK_pos.ne']]
  have hQ_anc : Q ∈ anchorAdmixtureMatrices K N :=
    mem_anchorAdmixtureMatrices_iff.mpr ⟨hQ_adm, fun k ↦
      ⟨⟨k.val, by omega⟩, col_eq_single_of_entry_eq_one hQ_adm (by simp [Q, k.isLt])⟩⟩
  have hpos : ∃ i : Fin N, ∀ k : Fin K, 0 < Q k i :=
    ⟨⟨K, by omega⟩, fun k ↦ by simp [Q, inv_pos.mpr hK_pos]⟩
  obtain ⟨Q₂, hQ₂_anc, hmul, hnot_eq⟩ :=
    exists_anchorAdmixture_mul_eq_not_equiv_of_notMem_indepFreq hK ⟨hF_freq, hF_not_ind⟩
      hQ_anc hpos
  exact fun hid ↦ hnot_eq (admixtureEquiv_mk_iff_admixtureEquivFixed.mp
    (hid ⟨(F, Q), ⟨hFF', hQ_anc⟩, rfl⟩ ⟨(F, Q₂), ⟨hFF', hQ₂_anc⟩, rfl⟩ hmul))

/-- Whenever `2 ≤ K`, `𝓕_K^{in}` is a strict subset of `𝓕_K` (witnessed by the zero matrix). -/
theorem indepFreqMatrices_ssubset_freqMatrices (M : ℕ) {K : ℕ} (hK : 2 ≤ K) :
    indepFreqMatrices M K ⊂ freqMatrices M K := by
  refine Set.ssubset_iff_of_subset (indepFreqMatrices_subset_freqMatrices M K) |>.mpr ?_
  refine ⟨0, mem_freqMatrices_iff.mpr fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun h0 ↦ ?_⟩
  have hinj : Function.Injective (0 : Matrix (Fin M) (Fin K) ℝ).col :=
    (mem_distinctFreqMatrices_iff.mp (indepFreqMatrices_subset_distinctFreqMatrices M K h0)).2
  have h01 : (⟨0, by omega⟩ : Fin K) = ⟨1, by omega⟩ := hinj (by ext s; simp)
  simp at h01

/-- At the boundary `N = K`, every matrix in `𝓠_K^{an}` is a permutation matrix, so the full
model `𝓕_K × 𝓠_K^{an}` is identifiable for all `M, K : ℕ` (showing that the dimension bound
`K + 1 ≤ N` in `not_isIdentifiableModel_superset_indepFreqMatrices` cannot be dropped). -/
theorem isIdentifiableModel_freqMatrices_anchorAdmixtureMatrices_self (M K : ℕ) :
    IsIdentifiableModel (Sigma.mk K '' (freqMatrices M K ×ˢ anchorAdmixtureMatrices K K)) := by
  classical
  rw [isIdentifiableModel_iff]
  rintro _ ⟨⟨F₁, Q₁⟩, ⟨-, hQ₁⟩, rfl⟩ _ ⟨⟨F₂, Q₂⟩, ⟨-, hQ₂⟩, rfl⟩ hmul
  dsimp only at hmul
  obtain ⟨-, hanc₁⟩ := mem_anchorAdmixtureMatrices_iff.mp hQ₁
  obtain ⟨-, hanc₂⟩ := mem_anchorAdmixtureMatrices_iff.mp hQ₂
  choose g₁ hg₁ using hanc₁; choose g₂ hg₂ using hanc₂
  let σ₁ : Equiv.Perm (Fin K) :=
    Equiv.ofBijective g₁ (Finite.injective_iff_bijective.mp (injective_of_anchor_col hg₁))
  let σ₂ : Equiv.Perm (Fin K) :=
    Equiv.ofBijective g₂ (Finite.injective_iff_bijective.mp (injective_of_anchor_col hg₂))
  have hg₁' : ∀ k, Q₁.col (σ₁ k) = Pi.single k 1 := hg₁
  have hg₂' : ∀ k, Q₂.col (σ₂ k) = Pi.single k 1 := hg₂
  have hQ₁_col : ∀ i : Fin K, Q₁.col i = Pi.single (σ₁.symm i) 1 :=
    fun i ↦ by simpa only [σ₁.apply_symm_apply] using hg₁' (σ₁.symm i)
  have hQ₂_col : ∀ i : Fin K, Q₂.col i = Pi.single (σ₂.symm i) 1 :=
    fun i ↦ by simpa only [σ₂.apply_symm_apply] using hg₂' (σ₂.symm i)
  let π : Equiv.Perm (Fin K) := σ₂.trans σ₁.symm
  rw [admixtureEquiv_mk_iff]
  refine ⟨π, fun s k ↦ ?_, fun k i ↦ ?_⟩
  · have hprod := congr_arg (fun A ↦ A s (σ₂ k)) hmul
    have hlhs : (F₁ * Q₁) s (σ₂ k) = F₁ s (π k) := by
      have hqi : ∀ ℓ : Fin K, Q₁ ℓ (σ₂ k) = (Pi.single (π k) (1 : ℝ) : Fin K → ℝ) ℓ :=
        fun ℓ ↦ by simpa [Matrix.col_apply, π] using congr_fun (hQ₁_col (σ₂ k)) ℓ
      simp only [Matrix.mul_apply, hqi]
      simpa [mul_comm] using sum_pi_single_mul (π k) 1 (fun ℓ ↦ F₁ s ℓ)
    have hrhs : (F₂ * Q₂) s (σ₂ k) = F₂ s k := by
      have hqi : ∀ ℓ : Fin K, Q₂ ℓ (σ₂ k) = (Pi.single k (1 : ℝ) : Fin K → ℝ) ℓ :=
        fun ℓ ↦ by simpa [Matrix.col_apply] using congr_fun (hQ₂_col (σ₂ k)) ℓ
      simp only [Matrix.mul_apply, hqi]
      simpa [mul_comm] using sum_pi_single_mul k 1 (fun ℓ ↦ F₂ s ℓ)
    exact hrhs.symm.trans (hprod.symm.trans hlhs)
  · have h2 : Q₂ k i = (Pi.single (σ₂.symm i) (1 : ℝ) : Fin K → ℝ) k := by
      simpa [Matrix.col_apply] using congr_fun (hQ₂_col i) k
    have h1 : Q₁ (π k) i = (Pi.single (σ₁.symm i) (1 : ℝ) : Fin K → ℝ) (π k) := by
      simpa [Matrix.col_apply] using congr_fun (hQ₁_col i) (π k)
    rw [h2, h1]
    by_cases hki : k = σ₂.symm i
    · have hπi : π k = σ₁.symm i := by simp [π, hki]
      rw [hπi, hki, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne fun heq ↦
        hki (σ₂.eq_symm_apply.mpr (by simpa [π] using congr_arg σ₁ heq))]

/-- When `K + 1 ≤ M`, any subset `Q' ⊆ 𝓠_K` strictly larger than `𝓠_K^{in}` makes the fixed-`K`
model `𝓕_K^{an} × Q'` unidentifiable. -/
theorem not_isIdentifiableModel_superset_indepAdmixtureMatrices {M K N : ℕ} (hM : K + 1 ≤ M)
    {Q' : Set (Matrix (Fin K) (Fin N) ℝ)} (hstrict : indepAdmixtureMatrices K N ⊂ Q')
    (hsub : Q' ⊆ admixtureMatrices K N) :
    ¬ IsIdentifiableModel (Sigma.mk K '' (anchorFreqMatrices M K ×ˢ Q')) := by
  obtain ⟨Q, hQQ', hQ_not_ind⟩ := Set.ssubset_iff_subset_ne.mp hstrict |>.2 |> fun hne ↦
    Set.not_subset.mp fun h ↦ hne (Set.Subset.antisymm hstrict.1 h)
  have hQ_adm : Q ∈ admixtureMatrices K N := hsub hQQ'
  rcases Nat.lt_or_ge K 2 with hK_lt | hK
  · interval_cases K
    · exact False.elim
        (hQ_not_ind (mem_indepAdmixtureMatrices_iff.mpr ⟨hQ_adm, linearIndependent_empty_type⟩))
    · cases N with
      | zero =>
        let F₁ : Matrix (Fin M) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
        let F₂ : Matrix (Fin M) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
        have hF₁ : F₁ ∈ anchorFreqMatrices M 1 := mem_anchorFreqMatrices_iff.mpr
          ⟨mem_freqMatrices_iff.mpr fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun k ↦
            ⟨⟨0, by omega⟩, by simp [F₁], fun ℓ hℓ ↦ (hℓ (Subsingleton.elim ℓ k)).elim⟩⟩
        have hF₂ : F₂ ∈ anchorFreqMatrices M 1 := mem_anchorFreqMatrices_iff.mpr
          ⟨mem_freqMatrices_iff.mpr fun _ _ ↦ by simp [F₂]; norm_num, fun k ↦
            ⟨⟨0, by omega⟩, by simp [F₂], fun ℓ hℓ ↦ (hℓ (Subsingleton.elim ℓ k)).elim⟩⟩
        intro hid
        have heq := hid ⟨(F₁, Q), ⟨hF₁, hQQ'⟩, rfl⟩ ⟨(F₂, Q), ⟨hF₂, hQQ'⟩, rfl⟩
          (Subsingleton.elim _ _)
        obtain ⟨π, hF_eq, -⟩ := admixtureEquiv_mk_iff.mp heq
        have hval := hF_eq ⟨0, by omega⟩ 0
        rw [Subsingleton.elim (π 0) 0] at hval
        simp [F₁, F₂] at hval
      | succ n =>
        have hli : LinearIndependent ℝ Q.row := linearIndependent_unique_iff.mpr fun hzero ↦ by
          have hsum := (mem_admixtureMatrices_iff.mp hQ_adm).2 0
          have h0 : Q 0 0 = 0 := congr_fun hzero 0
          simp [h0] at hsum
        exact False.elim (hQ_not_ind (mem_indepAdmixtureMatrices_iff.mpr ⟨hQ_adm, hli⟩))
  · let F : Matrix (Fin M) (Fin K) ℝ := Matrix.of fun s k ↦
      if s.val < K then (if s.val = k.val then 1 else 0) else (1 / 2 : ℝ)
    have hF_freq : F ∈ freqMatrices M K := mem_freqMatrices_iff.mpr fun s k ↦ by
      simp only [F, Matrix.of_apply]; split_ifs <;> norm_num
    have hF_anc : F ∈ anchorFreqMatrices M K := by
      rw [mem_anchorFreqMatrices_iff]
      refine ⟨hF_freq, fun k ↦ ⟨⟨k.val, by omega⟩, by simp [F, k.isLt], fun ℓ hℓ ↦ ?_⟩⟩
      have hne_val : k.val ≠ ℓ.val := fun h ↦ hℓ (Fin.ext h).symm
      simp [F, k.isLt, hne_val]
    have hi : ∀ k : Fin K, (1 / 2 : ℝ) ≤ F ⟨K, by omega⟩ k ∧
        F ⟨K, by omega⟩ k ≤ 1 - (1 / 2 : ℝ) := fun k ↦ by simp [F]; norm_num
    obtain ⟨F₂, hF₂_anc, hmul, hnot_eq⟩ :=
      exists_anchorFreq_mul_eq_not_equiv_of_notMem_indepAdmixture hK hF_anc (by norm_num) hi
        ⟨hQ_adm, hQ_not_ind⟩
    exact fun hid ↦ hnot_eq (admixtureEquiv_mk_iff_admixtureEquivFixed.mp
      (hid ⟨(F, Q), ⟨hF_anc, hQQ'⟩, rfl⟩ ⟨(F₂, Q), ⟨hF₂_anc, hQQ'⟩, rfl⟩ hmul))

/-- At the boundary `M = K = 2` and `N = 2`, adjoining the constant `1 / 2` matrix to `𝓠_2^{in}`
yields a strict superset `Q' ⊆ 𝓠_2` for which `𝓕_2^{an} × Q'` is nonempty and still identifiable
(showing that `K + 1 ≤ M` in `not_isIdentifiableModel_superset_indepAdmixtureMatrices` cannot be
dropped). -/
theorem exists_ssubset_indepAdmixtureMatrices_isIdentifiableModel_two :
    ∃ Q' : Set (Matrix (Fin 2) (Fin 2) ℝ),
      indepAdmixtureMatrices 2 2 ⊂ Q' ∧
        Q' ⊆ admixtureMatrices 2 2 ∧
        (Sigma.mk 2 '' (anchorFreqMatrices 2 2 ×ˢ Q') : Set (AdmixturePair 2 2)).Nonempty ∧
        IsIdentifiableModel (Sigma.mk 2 '' (anchorFreqMatrices 2 2 ×ˢ Q')) := by
  classical
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  let Q' : Set (Matrix (Fin 2) (Fin 2) ℝ) := indepAdmixtureMatrices 2 2 ∪ {Q₀}
  have hQ₀_adm : Q₀ ∈ admixtureMatrices 2 2 :=
    mem_admixtureMatrices_iff.mpr ⟨fun _ _ ↦ by simp [Q₀], fun _ ↦ by simp [Q₀]⟩
  have hQ₀_not_ind : Q₀ ∉ indepAdmixtureMatrices 2 2 := fun hmem ↦
    absurd ((mem_indepAdmixtureMatrices_iff.mp hmem).2.injective (by ext i; simp [Q₀]))
      (by decide : (0 : Fin 2) ≠ 1)
  have hstrict : indepAdmixtureMatrices 2 2 ⊂ Q' :=
    Set.ssubset_iff_of_subset Set.subset_union_left |>.mpr
      ⟨Q₀, Set.mem_union_right _ rfl, hQ₀_not_ind⟩
  have hsub : Q' ⊆ admixtureMatrices 2 2 := by
    rintro Q (hQ | rfl) <;>
      [exact indepAdmixtureMatrices_subset_admixtureMatrices 2 2 hQ; exact hQ₀_adm]
  have hI_anc : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ anchorFreqMatrices 2 2 :=
    mem_anchorFreqMatrices_iff.mpr
      ⟨mem_freqMatrices_iff.mpr fun s k ↦ by fin_cases s <;> fin_cases k <;> simp,
        fun k ↦ ⟨k, by simp, fun _ hℓ ↦ Matrix.one_apply_ne' hℓ⟩⟩
  have hne : (Sigma.mk 2 '' (anchorFreqMatrices 2 2 ×ˢ Q') : Set (AdmixturePair 2 2)).Nonempty :=
    ⟨⟨2, 1, Q₀⟩, ⟨(1, Q₀), ⟨hI_anc, Set.mem_union_right _ rfl⟩, rfl⟩⟩
  have hmixed_impossible : ∀ {F₁ F₂ Q₁ : Matrix (Fin 2) (Fin 2) ℝ},
      F₁ ∈ anchorFreqMatrices 2 2 → Q₁ ∈ indepAdmixtureMatrices 2 2 → F₁ * Q₁ ≠ F₂ * Q₀ := by
    intro F₁ F₂ Q₁ hF₁ hQ₁ hmul
    obtain ⟨-, hanc₁⟩ := mem_anchorFreqMatrices_iff.mp hF₁
    obtain ⟨hQ₁_adm, hq₁_li⟩ := mem_indepAdmixtureMatrices_iff.mp hQ₁
    have hcol_eq : ∀ k : Fin 2, Q₁ k 0 = Q₁ k 1 := fun k ↦ by
      obtain ⟨s, hs_pos, hs_zero⟩ := hanc₁ k
      have h01 : (F₁ * Q₁) s 0 = (F₁ * Q₁) s 1 := by
        rw [hmul]; simp [Matrix.mul_apply, Fin.sum_univ_two, Q₀]
      have heval : ∀ j : Fin 2, (F₁ * Q₁) s j = F₁ s k * Q₁ k j := fun j ↦ by
        rw [Matrix.mul_apply, Finset.sum_eq_single k
          (fun ℓ _ hℓ ↦ by simp [hs_zero ℓ hℓ]) (fun h ↦ (h (Finset.mem_univ k)).elim)]
      rw [heval 0, heval 1] at h01
      exact mul_left_cancel₀ hs_pos.ne' h01
    let c : Fin 2 → ℝ := ![Q₁ 1 0, -Q₁ 0 0]
    have hc_sum : ∑ k : Fin 2, c k • Q₁.row k = 0 := by
      ext j; fin_cases j
      · simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.row_apply,
          smul_eq_mul, c, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, Fin.zero_eta]
        ring
      · simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.row_apply,
          smul_eq_mul, c, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, Fin.mk_one]
        rw [← hcol_eq 0, ← hcol_eq 1]; ring
    have hc0 : Q₁ 1 0 = 0 := by simpa [c] using Fintype.linearIndependent_iff.mp hq₁_li c hc_sum 0
    have hc1 : Q₁ 0 0 = 0 := by
      have hneg : -Q₁ 0 0 = 0 := by
        simpa [c] using Fintype.linearIndependent_iff.mp hq₁_li c hc_sum 1
      linarith
    have hsum := (mem_admixtureMatrices_iff.mp hQ₁_adm).2 0
    rw [Fin.sum_univ_two, hc1, hc0] at hsum; norm_num at hsum
  refine ⟨Q', hstrict, hsub, hne, isIdentifiableModel_iff.mpr ?_⟩
  rintro _ ⟨⟨F₁, Q₁⟩, ⟨hF₁, hQ₁⟩, rfl⟩ _ ⟨⟨F₂, Q₂⟩, ⟨hF₂, hQ₂⟩, rfl⟩ hmul
  dsimp only at hmul
  rcases hQ₁ with hQ₁_ind | rfl
  · rcases hQ₂ with hQ₂_ind | rfl
    · exact isIdentifiableModel_anchorFreq_indepAdmixture 2 2 2
        ⟨(F₁, Q₁), ⟨hF₁, hQ₁_ind⟩, rfl⟩ ⟨(F₂, Q₂), ⟨hF₂, hQ₂_ind⟩, rfl⟩ hmul
    · exact False.elim (hmixed_impossible hF₁ hQ₁_ind hmul)
  · rcases hQ₂ with hQ₂_ind | rfl
    · exact False.elim (hmixed_impossible hF₂ hQ₂_ind hmul.symm)
    · choose g₁ hg₁_pos hg₁_zero using (mem_anchorFreqMatrices_iff.mp hF₁).2
      choose g₂ hg₂_pos hg₂_zero using (mem_anchorFreqMatrices_iff.mp hF₂).2
      let σ₁ : Equiv.Perm (Fin 2) := Equiv.ofBijective g₁
        (Finite.injective_iff_bijective.mp (injective_of_anchor_row hg₁_pos hg₁_zero))
      let σ₂ : Equiv.Perm (Fin 2) := Equiv.ofBijective g₂
        (Finite.injective_iff_bijective.mp (injective_of_anchor_row hg₂_pos hg₂_zero))
      have hg₁_z' : ∀ k ℓ, ℓ ≠ k → F₁ (σ₁ k) ℓ = 0 := hg₁_zero
      have hg₂_z' : ∀ k ℓ, ℓ ≠ k → F₂ (σ₂ k) ℓ = 0 := hg₂_zero
      have hF₁_zero : ∀ s ℓ, ℓ ≠ σ₁.symm s → F₁ s ℓ = 0 :=
        fun s ℓ hℓ ↦ by simpa only [σ₁.apply_symm_apply] using hg₁_z' (σ₁.symm s) ℓ hℓ
      have hF₂_zero : ∀ s ℓ, ℓ ≠ σ₂.symm s → F₂ s ℓ = 0 :=
        fun s ℓ hℓ ↦ by simpa only [σ₂.apply_symm_apply] using hg₂_z' (σ₂.symm s) ℓ hℓ
      let π : Equiv.Perm (Fin 2) := σ₂.trans σ₁.symm
      refine admixtureEquiv_mk_iff.mpr ⟨π, fun s k ↦ ?_, fun _ _ ↦ rfl⟩
      by_cases hk : k = σ₂.symm s
      · subst hk
        have hrow_eq := congr_arg (fun A ↦ A s 0) hmul
        have hlhs : (F₁ * Q₀) s 0 = F₁ s (σ₁.symm s) * (1 / 2) := by
          rw [Matrix.mul_apply, Finset.sum_eq_single (σ₁.symm s)
            (fun ℓ _ hℓ ↦ by simp [hF₁_zero s ℓ hℓ]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp [Q₀]
        have hrhs : (F₂ * Q₀) s 0 = F₂ s (σ₂.symm s) * (1 / 2) := by
          rw [Matrix.mul_apply, Finset.sum_eq_single (σ₂.symm s)
            (fun ℓ _ hℓ ↦ by simp [hF₂_zero s ℓ hℓ]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp [Q₀]
        rw [hlhs, hrhs] at hrow_eq
        have hπ_eq : π (σ₂.symm s) = σ₁.symm s := by simp [π]
        rw [hπ_eq]; linarith
      · rw [hF₂_zero s k hk, hF₁_zero s (π k) fun heq ↦
          hk (σ₂.eq_symm_apply.mpr (by simpa [π] using congr_arg σ₁ heq))]

/-- Whenever `2 ≤ K`, `K ≤ M + 1`, and `Q ∈ 𝓠_K^{an}` (in particular whenever `2 ≤ K ≤ N`), for
every population `k₀ : Fin K` there exists `Q₂ ∈ 𝓠_K \ 𝓠_K^{an}` missing only the single anchor
column `k₀` such that adjoining `Q₂` to `𝓠_K^{an}` makes `𝓕_K^{in} × insert Q₂ 𝓠_K^{an}`
unidentifiable. -/
theorem exists_notMem_anchorAdmixture_not_isIdentifiableModel_insert {M K N : ℕ}
    (hK : 2 ≤ K) (hKM : K ≤ M + 1) {Q : Matrix (Fin K) (Fin N) ℝ}
    (hQ : Q ∈ anchorAdmixtureMatrices K N) (k₀ : Fin K) :
    ∃ Q₂ ∈ admixtureMatrices K N \ anchorAdmixtureMatrices K N,
      {k : Fin K | ∃ i : Fin N, Q₂.col i = Pi.single k 1} = Set.univ \ {k₀} ∧
        ¬ IsIdentifiableModel
          (Sigma.mk K '' (indepFreqMatrices M K ×ˢ insert Q₂ (anchorAdmixtureMatrices K N))) := by
  classical
  let F₀ : Matrix (Fin M) (Fin K) ℝ := Matrix.of fun s k ↦
    if k.val = 0 then (1 / 2 : ℝ) else if k.val = 1 then 0 else if s.val + 2 = k.val then 1 else 0
  have hF₀_freq : F₀ ∈ freqMatrices M K := mem_freqMatrices_iff.mpr fun s k ↦ by
    simp only [F₀, Matrix.of_apply]; split_ifs <;> norm_num
  have hF₀_ind : F₀ ∈ indepFreqMatrices M K := by
    refine mem_indepFreqMatrices_iff_affineIndependent.mpr ⟨hF₀_freq, ?_⟩
    rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_vsub
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ w F₀.col hw_sum 0,
      Finset.weightedVSubOfPoint_apply] at hw_vsub
    simp only [vsub_eq_sub, sub_zero] at hw_vsub
    have hs_last := congr_fun hw_vsub ⟨M - 1, by omega⟩
    have hw0 : w ⟨0, by omega⟩ = 0 := by
      rw [Finset.sum_apply, Finset.sum_eq_single ⟨0, by omega⟩] at hs_last
      · simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul, F₀, Matrix.of_apply,
          ↓reduceIte, Pi.zero_apply] at hs_last; linarith
      · intro k _ hk0
        have hk0_val : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        by_cases hk1_val : k.val = 1 <;> [simp [F₀, hk1_val]; skip]
        have hne_last : M - 1 + 2 ≠ k.val := by have := k.isLt; omega
        simp [F₀, hk0_val, hk1_val, hne_last]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hw_ge2 : ∀ k : Fin K, 2 ≤ k.val → w k = 0 := fun k hk2 ↦ by
      have hs_k := congr_fun hw_vsub ⟨k.val - 2, by omega⟩
      rw [Finset.sum_apply, Finset.sum_eq_single k] at hs_k
      · have hk0_val : k.val ≠ 0 := by omega
        have hk1_val : k.val ≠ 1 := by omega
        have heq_idx : k.val - 2 + 2 = k.val := by omega
        simpa [F₀, Matrix.col_apply, hk0_val, hk1_val, heq_idx] using hs_k
      · intro ℓ _ hℓk
        by_cases hℓ0 : ℓ.val = 0
        · simp [(Fin.ext hℓ0 : ℓ = ⟨0, by omega⟩), hw0]
        · by_cases hℓ1 : ℓ.val = 1 <;> [simp [F₀, hℓ1]; skip]
          have hne_idx : k.val - 2 + 2 ≠ ℓ.val := fun h ↦ hℓk (Fin.ext (by omega))
          simp [F₀, hℓ0, hℓ1, hne_idx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hw1 : w ⟨1, by omega⟩ = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ ⟨1, by omega⟩)
      have herase : ∑ k ∈ Finset.univ.erase ⟨1, by omega⟩, w k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk_ne1 : k.val ≠ 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
          by_cases hk0 : k.val = 0 <;>
            [exact (Fin.ext hk0 : k = ⟨0, by omega⟩) ▸ hw0; exact hw_ge2 k (by omega)]
      linarith
    intro k
    by_cases hk0 : k.val = 0
    · exact (Fin.ext hk0 : k = ⟨0, by omega⟩).symm ▸ hw0
    · by_cases hk1 : k.val = 1 <;>
        [exact (Fin.ext hk1 : k = ⟨1, by omega⟩).symm ▸ hw1; exact hw_ge2 k (by omega)]
  let τ : Equiv.Perm (Fin K) := Equiv.swap ⟨0, by omega⟩ k₀
  let F : Matrix (Fin M) (Fin K) ℝ := F₀.submatrix id τ
  have hF_ind : F ∈ indepFreqMatrices M K :=
    (submatrix_id_perm_mem_indepFreqMatrices_iff τ).mpr hF₀_ind
  have hk₀_bounds : ∀ s : Fin M, (1 / 4 : ℝ) ≤ F s k₀ ∧ F s k₀ ≤ 1 - (1 / 4 : ℝ) := fun s ↦ by
    have hval : F s k₀ = 1 / 2 := by simp [F, τ, F₀]
    rw [hval]; norm_num
  obtain ⟨hQ_adm, hQ_anc⟩ := mem_anchorAdmixtureMatrices_iff.mp hQ
  obtain ⟨F₂, Q₂, hF₂_ind, hQ₂_diff, hmul, hnot_eq, hQ₂_anc⟩ :=
    exists_notMem_anchorAdmixture_mul_eq_not_equiv hK hF_ind (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) hk₀_bounds hQ_adm
  have hQ_set : {k : Fin K | ∃ i : Fin N, Q.col i = Pi.single k 1} = Set.univ :=
    Set.eq_univ_of_forall hQ_anc
  refine ⟨Q₂, hQ₂_diff, hQ₂_anc.trans (by rw [hQ_set]), fun hid ↦ hnot_eq
    (admixtureEquiv_mk_iff_admixtureEquivFixed.mp
      (hid ⟨(F, Q), ⟨hF_ind, Set.mem_insert_of_mem Q₂ hQ⟩, rfl⟩
        ⟨(F₂, Q₂), ⟨hF₂_ind, Set.mem_insert Q₂ _⟩, rfl⟩ hmul))⟩

/-- Whenever `2 ≤ K`, `K ≤ N`, and `F ∈ 𝓕_K^{an}` (in particular whenever `2 ≤ K ≤ min M N`), for
every population `k₀ : Fin K` there exists `F₂ ∈ 𝓕_K \ 𝓕_K^{an}` missing only the single anchor
row `k₀` such that adjoining `F₂` to `𝓕_K^{an}` makes `(insert F₂ 𝓕_K^{an}) × 𝓠_K^{in}`
unidentifiable. -/
theorem exists_notMem_anchorFreq_not_isIdentifiableModel_insert {M K N : ℕ}
    (hK : 2 ≤ K) (hKN : K ≤ N) {F : Matrix (Fin M) (Fin K) ℝ}
    (hF : F ∈ anchorFreqMatrices M K) (k₀ : Fin K) :
    ∃ F₂ ∈ freqMatrices M K \ anchorFreqMatrices M K,
      {k : Fin K | ∃ (s : Fin M) (δ_k : ℝ), 0 < δ_k ∧ F₂.row s = δ_k • Pi.single k 1} =
        Set.univ \ {k₀} ∧
        ¬ IsIdentifiableModel
          (Sigma.mk K '' (insert F₂ (anchorFreqMatrices M K) ×ˢ indepAdmixtureMatrices K N)) := by
  classical
  let Q₀ : Matrix (Fin K) (Fin N) ℝ := Matrix.of fun k i ↦
    if hi : i.val < K then (Pi.single ⟨i.val, hi⟩ (1 : ℝ) : Fin K → ℝ) k
    else (Pi.single k₀ (1 : ℝ) : Fin K → ℝ) k
  let Q : Matrix (Fin K) (Fin N) ℝ := Matrix.of fun k i ↦
    if k = k₀ then (1 / 4 : ℝ) + (3 / 4 : ℝ) * Q₀ k₀ i else (3 / 4 : ℝ) * Q₀ k i
  have hQ₀_adm : Q₀ ∈ admixtureMatrices K N := mem_admixtureMatrices_iff.mpr
    ⟨fun k i ↦ by simp only [Q₀, Matrix.of_apply]; split_ifs <;>
        exact (IsConvexWeight.single _).nonneg k,
      fun i ↦ by by_cases hi : i.val < K <;> simp [Q₀, hi]⟩
  obtain ⟨hQ₀_nn, hQ₀_sum⟩ := mem_admixtureMatrices_iff.mp hQ₀_adm
  have hQ_adm : Q ∈ admixtureMatrices K N := by
    rw [mem_admixtureMatrices_iff]
    refine ⟨fun k i ↦ by simp only [Q, Matrix.of_apply]; split_ifs <;>
        [linarith [hQ₀_nn k₀ i]; linarith [hQ₀_nn k i]], fun i ↦ ?_⟩
    have hsum_split := Finset.add_sum_erase Finset.univ (fun k ↦ Q k i) (Finset.mem_univ k₀)
    have herase : ∑ k ∈ Finset.univ.erase k₀, Q k i =
        (3 / 4 : ℝ) * ∑ k ∈ Finset.univ.erase k₀, Q₀ k i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Q, (Finset.mem_erase.mp hk).1]
    have hQ₀_split := Finset.add_sum_erase Finset.univ (fun k ↦ Q₀ k i) (Finset.mem_univ k₀)
    have hqk₀ : Q k₀ i = 1 / 4 + (3 / 4) * Q₀ k₀ i := by simp [Q]
    linarith [hQ₀_sum i]
  have hQ_ind : Q ∈ indepAdmixtureMatrices K N := by
    refine mem_indepAdmixtureMatrices_iff.mpr
      ⟨hQ_adm, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
    have hi_k₀ := congr_fun hg ⟨k₀.val, by omega⟩
    have hgk₀ : g k₀ = 0 := by
      rw [Finset.sum_apply, Finset.sum_eq_single k₀] at hi_k₀
      · simp only [Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Q, Q₀, Matrix.of_apply,
          ↓reduceIte, k₀.isLt, ↓reduceDIte, Pi.single_eq_same, Pi.zero_apply] at hi_k₀
        linarith
      · intro ℓ _ hℓ; simp [Q, Q₀, k₀.isLt, hℓ]
      · intro h; exact (h (Finset.mem_univ _)).elim
    intro k
    by_cases hk : k = k₀
    · exact hk ▸ hgk₀
    · have hi_k := congr_fun hg ⟨k.val, by omega⟩
      rw [Finset.sum_apply, Finset.sum_eq_single k] at hi_k
      · simp only [Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Q, Q₀, Matrix.of_apply,
          ↓reduceIte, k.isLt, hk, ↓reduceDIte, Pi.single_eq_same, Pi.zero_apply] at hi_k
        linarith
      · intro ℓ _ hℓk
        by_cases hℓ₀ : ℓ = k₀
        · subst hℓ₀; simp [hgk₀]
        · simp [Q, Q₀, k.isLt, hℓ₀, Pi.single_eq_of_ne hℓk]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hk₀_lo : ∀ i : Fin N, (1 / 4 : ℝ) ≤ Q k₀ i := fun i ↦ by
    simp only [Q, Matrix.of_apply, ↓reduceIte]; linarith [hQ₀_nn k₀ i]
  obtain ⟨hF_freq, hF_anc⟩ := mem_anchorFreqMatrices_iff_row_single.mp hF
  obtain ⟨F₂, Q₂, hF₂_diff, hQ₂_ind, hmul, hnot_eq, hF₂_anc⟩ :=
    exists_notMem_anchorFreq_mul_eq_not_equiv hK hF_freq hQ_ind
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2) hk₀_lo
  have hF_set : {k | ∃ (s : Fin M) (δ_k : ℝ), 0 < δ_k ∧ F.row s = δ_k • Pi.single k 1} =
      Set.univ := Set.eq_univ_of_forall hF_anc
  refine ⟨F₂, hF₂_diff, hF₂_anc.trans (by rw [hF_set]), fun hid ↦ hnot_eq
    (admixtureEquiv_mk_iff_admixtureEquivFixed.mp
      (hid ⟨(F, Q), ⟨Set.mem_insert_of_mem F₂ hF, hQ_ind⟩, rfl⟩
        ⟨(F₂, Q₂), ⟨Set.mem_insert F₂ _, hQ₂_ind⟩, rfl⟩ hmul))⟩

end Papers.arxiv_2202_05540
