module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan van Waaij, "Necessary and sufficient
   conditions for identifiability in the admixture model", arXiv:2202.05540 (v2),
   https://arxiv.org/abs/2202.05540. Original paper copyright (c) 2022 Jan van Waaij, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05540.Defs

/-!
# Necessary and Sufficient Conditions for Identifiability in the Unadmixed Model

This file formalizes Section 4 (*Unadmixted*) of Jan van Waaij, *Necessary and sufficient
conditions for identifiability in the admixture model* (`arXiv:2202.05540v2`), treating the
non-admixed regime in which every individual inherits its genome from a single ancestral population
(`Q k i ∈ {0, 1}` for all `k, i`).

In this regime, a column-stochastic matrix `Q ∈ admixtureMatrices K N` has `{0, 1}`-valued entries
if and only if every column of `Q` is a standard basis vector `Pi.single k 1`. Requiring in
addition that every ancestral population `k` appears as at least one column yields
`unadmixedMatrices K N` (`𝓠_K^{ua}`), while requiring pairwise distinct columns of `F` yields
`distinctFreqMatrices M K` (`𝓕_K^d`). We establish:

1. **Sufficiency across unknown `K`**: the variable-`K` unadmixed model
   `unadmixedModel M N = ⋃_{K ≥ 1} 𝓕_K^d × 𝓠_K^{ua}` is identifiable for all `M, N : ℕ`
   (`Papers.arxiv_2202_05540.isIdentifiableModel_unadmixedModel`).
2. **Sharpness of `K < N` at the square boundary `N = K`**: when `N = K`, even the full frequency
   product `𝓕_K × 𝓠_K^{ua}` is identifiable
   (`Papers.arxiv_2202_05540.isIdentifiableModel_freqMatrices_prod_unadmixedMatrices_self`).
3. **Necessity and maximality**:
   * When `K < N`, any matrix `F ∈ 𝓕_K \ 𝓕_K^d` admits two unadmixed matrices
     `Q₁, Q₂ ∈ 𝓠_K^{ua}` with `F * Q₁ = F * Q₂` and `(F, Q₁) ≁ (F, Q₂)`.
   * When `2 ≤ K` (or `1 ≤ N`, or `1 ≤ M`), any binary-column matrix `Q ∈ 𝓠_K \ 𝓠_K^{ua}` and any
     `F ∈ 𝓕_K^d` admit `F₂ ∈ 𝓕_K^d` with `F * Q = F₂ * Q` and `(F, Q) ≁ (F₂, Q)`.
   * Consequently, for `1 ≤ M` and `K < N`, neither `𝓕_K^d` inside `𝓕_K` nor `𝓠_K^{ua}` inside the
     binary-entry subset of `𝓠_K` can be strictly enlarged without losing identifiability
     (`Papers.arxiv_2202_05540.isIdentifiableModel_enlarged_unadmixed_iff`).
4. **Non-vacuity and concrete `M = 2, K = 2, N = 3` witnesses**: exact dimension characterizations
   for inhabitation together with explicit `2 × 2` and `2 × 3` matrix witnesses.

## Main declarations

* `Papers.arxiv_2202_05540.forall_exists_col_eq_single_iff_binary`: equivalence between unit-basis
  columns and `{0, 1}` entries for column-stochastic admixture matrices.
* `Papers.arxiv_2202_05540.range_col_mul_eq_of_mem_unadmixedMatrices`: equality of column sets
  `Set.range (F * Q).col = Set.range F.col` for `Q ∈ unadmixedMatrices K N`.
* `Papers.arxiv_2202_05540.admixtureEquiv_of_mem_distinctFreqMatrices_of_mem_unadmixedMatrices`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_unadmixedModel`: identifiability of `𝓜'''`.
* `Papers.arxiv_2202_05540.isIdentifiableModel_freqMatrices_prod_unadmixedMatrices_self`:
  identifiability of `𝓕_K × 𝓠_K^{ua}` at `N = K`, witnessing sharpness of the hypothesis `K < N`.
* `Papers.arxiv_2202_05540.exists_unadmixedMatrices_not_admixtureEquiv_of_col_eq`,
  `Papers.arxiv_2202_05540.exists_unadmixedMatrices_not_admixtureEquiv_of_not_distinct`,
  `Papers.arxiv_2202_05540.exists_unadmixedMatrices_not_admixtureEquivFixed_of_not_distinct`:
  non-identifiability when `F` has duplicate columns and `K < N`.
* `Papers.arxiv_2202_05540.exists_distinctFreqMatrices_not_admixtureEquiv_of_one_le_markers`,
  `Papers.arxiv_2202_05540.exists_distinctFreqMatrices_not_admixtureEquiv_of_missing_col`,
  `Papers.arxiv_2202_05540.exists_distinctFreqMatrices_not_admixtureEquiv_of_not_unadmixed`,
  `Papers.arxiv_2202_05540.exists_distinctFreqMatrices_not_admixtureEquiv_of_one_le_samples`,
  `Papers.arxiv_2202_05540.exists_distinctFreqMatrices_not_admixtureEquivFixed_of_not_unadmixed`:
  non-identifiability when a binary-column admixture matrix omits an ancestral population.
* `Papers.arxiv_2202_05540.isIdentifiableModel_prod_unadmixedMatrices_iff`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_distinctFreqMatrices_prod_iff`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_enlarged_unadmixed_iff`: necessary and sufficient
  conditions and joint maximality of `𝓕_K^d` and `𝓠_K^{ua}`.
* `Papers.arxiv_2202_05540.nonempty_distinctFreqMatrices_of_pos`,
  `Papers.arxiv_2202_05540.nonempty_unadmixedMatrices_iff`,
  `Papers.arxiv_2202_05540.nonempty_unadmixedModel_iff`,
  `Papers.arxiv_2202_05540.exists_mem_unadmixedModel_two_three`,
  `Papers.arxiv_2202_05540.exists_duplicate_col_counterexample_two_three`,
  `exists_missing_pop_counterexample_two_three`: non-vacuity characterizations
  and explicit `M = 2, K = 2, N = 3` matrix witnesses.

## Source correspondence

* Section 4 introductory characterization of non-admixed matrices (lines 394–397):
  `Papers.arxiv_2202_05540.forall_exists_col_eq_single_iff_binary`.
* Section 4 first theorem and column-set identity in its proof (lines 398–407):
  `Papers.arxiv_2202_05540.range_col_mul_eq_of_mem_unadmixedMatrices`,
  `Papers.arxiv_2202_05540.admixtureEquiv_of_mem_distinctFreqMatrices_of_mem_unadmixedMatrices`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_unadmixedModel`.
* Section 4 second theorem, first statement and proof (lines 409–410, 415–419):
  `Papers.arxiv_2202_05540.exists_unadmixedMatrices_not_admixtureEquiv_of_col_eq`,
  `Papers.arxiv_2202_05540.exists_unadmixedMatrices_not_admixtureEquiv_of_not_distinct`,
  `Papers.arxiv_2202_05540.exists_unadmixedMatrices_not_admixtureEquivFixed_of_not_distinct`.
* Section 4 second theorem, second statement and proof (lines 412, 421–422):
  `Papers.arxiv_2202_05540.exists_distinctFreqMatrices_not_admixtureEquiv_of_one_le_markers`,
  `Papers.arxiv_2202_05540.exists_distinctFreqMatrices_not_admixtureEquiv_of_missing_col`,
  `Papers.arxiv_2202_05540.exists_distinctFreqMatrices_not_admixtureEquiv_of_not_unadmixed`,
  `Papers.arxiv_2202_05540.exists_distinctFreqMatrices_not_admixtureEquiv_of_one_le_samples`,
  `Papers.arxiv_2202_05540.exists_distinctFreqMatrices_not_admixtureEquivFixed_of_not_unadmixed`.
* Section 4 maximality and necessity discussion (lines 408, 423–424):
  `Papers.arxiv_2202_05540.isIdentifiableModel_freqMatrices_prod_unadmixedMatrices_self`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_prod_unadmixedMatrices_iff`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_distinctFreqMatrices_prod_iff`,
  `Papers.arxiv_2202_05540.isIdentifiableModel_enlarged_unadmixed_iff`.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2202_05540

/-! ### Binary-column admixture matrices and column ranges -/

private def unitColMatrix {K N : ℕ} (σ : Fin N → Fin K) : Matrix (Fin K) (Fin N) ℝ :=
  Matrix.of fun k i ↦ if k = σ i then 1 else 0

private lemma unitColMatrix_col {K N : ℕ} (σ : Fin N → Fin K) (i : Fin N) :
    (unitColMatrix σ).col i = Pi.single (σ i) 1 := by
  ext k
  simp only [Matrix.col_apply, unitColMatrix, Matrix.of_apply]
  by_cases hk : k = σ i
  · subst hk; simp
  · simp [hk]

private lemma unitColMatrix_mem_admixtureMatrices {K N : ℕ} (σ : Fin N → Fin K) :
    unitColMatrix σ ∈ admixtureMatrices K N := by
  rw [mem_admixtureMatrices_iff]
  refine ⟨fun k i ↦ ?_, fun i ↦ ?_⟩
  · simp only [unitColMatrix, Matrix.of_apply]
    split_ifs <;> norm_num
  · simp only [unitColMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hmem
      exact (hmem (Finset.mem_univ (σ i))).elim

private lemma unitColMatrix_mem_unadmixedMatrices_of_surjective {K N : ℕ} {σ : Fin N → Fin K}
    (hσ : Function.Surjective σ) :
    unitColMatrix σ ∈ unadmixedMatrices K N := by
  rw [mem_unadmixedMatrices_iff]
  refine ⟨unitColMatrix_mem_admixtureMatrices σ, fun i ↦ ⟨σ i, unitColMatrix_col σ i⟩, fun k ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hσ k
  exact ⟨i, unitColMatrix_col σ i⟩

private lemma col_mul_eq_of_col_eq_single {M K N : ℕ} (F : Matrix (Fin M) (Fin K) ℝ)
    {Q : Matrix (Fin K) (Fin N) ℝ} {i : Fin N} {k : Fin K} (hcol : Q.col i = Pi.single k 1) :
    (F * Q).col i = F.col k := by
  ext s
  have hQ : ∀ ℓ : Fin K, Q ℓ i = (Pi.single k (1 : ℝ) : Fin K → ℝ) ℓ :=
    fun ℓ ↦ by simpa [Matrix.col_apply] using congr_fun hcol ℓ
  simp only [Matrix.col_apply, Matrix.mul_apply, hQ]
  rw [Finset.sum_eq_single k]
  · simp
  · intro ℓ _ hℓ
    simp [Pi.single_eq_of_ne hℓ]
  · intro hmem
    exact (hmem (Finset.mem_univ k)).elim

/-- For an admixture matrix `Q ∈ 𝓠_K`, every column of `Q` is a standard basis vector
`Pi.single k 1` if and only if every entry of `Q` belongs to `{0, 1}`. -/
theorem forall_exists_col_eq_single_iff_binary {K N : ℕ} {Q : Matrix (Fin K) (Fin N) ℝ}
    (hQ : Q ∈ admixtureMatrices K N) :
    (∀ i : Fin N, ∃ k : Fin K, Q.col i = Pi.single k 1) ↔ ∀ k i, Q k i = 0 ∨ Q k i = 1 := by
  classical
  refine ⟨fun hcol k i ↦ ?_, fun hbin i ↦ ?_⟩
  · obtain ⟨k₀, hk₀⟩ := hcol i
    have hki := congr_fun hk₀ k
    rw [Matrix.col_apply] at hki
    by_cases hk : k = k₀
    · subst hk; exact Or.inr (by simpa using hki)
    · exact Or.inl (by simpa [Pi.single_eq_of_ne hk] using hki)
  · by_contra hnone
    push Not at hnone
    have hall0 : ∀ k : Fin K, Q k i = 0 := fun k ↦
      (hbin k i).elim id fun h1 ↦ (hnone k (col_eq_single_of_entry_eq_one hQ h1)).elim
    have hsum := (mem_admixtureMatrices_iff.mp hQ).2 i
    simp [hall0] at hsum

/-- When `Q ∈ 𝓠_K^{ua}` is an unadmixed matrix, the set of columns of `F * Q` equals the set of
columns of `F`. -/
theorem range_col_mul_eq_of_mem_unadmixedMatrices {M K N : ℕ} (F : Matrix (Fin M) (Fin K) ℝ)
    {Q : Matrix (Fin K) (Fin N) ℝ} (hQ : Q ∈ unadmixedMatrices K N) :
    Set.range (F * Q).col = Set.range F.col := by
  obtain ⟨_, hcol, hanc⟩ := mem_unadmixedMatrices_iff.mp hQ
  ext v
  simp only [Set.mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hcol i
    exact ⟨k, (col_mul_eq_of_col_eq_single F hk).symm.trans hi⟩
  · obtain ⟨i, hi⟩ := hanc k
    exact ⟨i, (col_mul_eq_of_col_eq_single F hi).trans hk⟩

/-! ### Identifiability of the unadmixed model -/

/-- If `F₁ ∈ 𝓕_{K₁}^d`, `Q₁ ∈ 𝓠_{K₁}^{ua}`, `F₂ ∈ 𝓕_{K₂}^d`, and `Q₂ ∈ 𝓠_{K₂}^{ua}` satisfy
`F₁ * Q₁ = F₂ * Q₂`, then `K₁ = K₂` and `(F₁, Q₁)` is permutation-equivalent to `(F₂, Q₂)`. -/
theorem admixtureEquiv_of_mem_distinctFreqMatrices_of_mem_unadmixedMatrices {M N K₁ K₂ : ℕ}
    {F₁ : Matrix (Fin M) (Fin K₁) ℝ} {Q₁ : Matrix (Fin K₁) (Fin N) ℝ}
    {F₂ : Matrix (Fin M) (Fin K₂) ℝ} {Q₂ : Matrix (Fin K₂) (Fin N) ℝ}
    (hF₁ : F₁ ∈ distinctFreqMatrices M K₁) (hQ₁ : Q₁ ∈ unadmixedMatrices K₁ N)
    (hF₂ : F₂ ∈ distinctFreqMatrices M K₂) (hQ₂ : Q₂ ∈ unadmixedMatrices K₂ N)
    (hmul : F₁ * Q₁ = F₂ * Q₂) :
    AdmixtureEquiv (⟨K₁, F₁, Q₁⟩ : AdmixturePair M N) ⟨K₂, F₂, Q₂⟩ := by
  classical
  have hinj₁ : Function.Injective F₁.col := (mem_distinctFreqMatrices_iff.mp hF₁).2
  have hinj₂ : Function.Injective F₂.col := (mem_distinctFreqMatrices_iff.mp hF₂).2
  have hrange : Set.range F₁.col = Set.range F₂.col := by
    rw [← range_col_mul_eq_of_mem_unadmixedMatrices F₁ hQ₁, hmul,
      range_col_mul_eq_of_mem_unadmixedMatrices F₂ hQ₂]
  have hf_ex : ∀ k : Fin K₂, ∃ m : Fin K₁, F₁.col m = F₂.col k := fun k ↦ by
    have hmem : F₂.col k ∈ Set.range F₁.col := hrange.symm ▸ ⟨k, rfl⟩
    exact hmem
  have hg_ex : ∀ m : Fin K₁, ∃ k : Fin K₂, F₂.col k = F₁.col m := fun m ↦ by
    have hmem : F₁.col m ∈ Set.range F₂.col := hrange ▸ ⟨m, rfl⟩
    exact hmem
  choose f hf using hf_ex
  choose g hg using hg_ex
  let e : Fin K₂ ≃ Fin K₁ :=
    { toFun := f
      invFun := g
      left_inv := fun k ↦ hinj₂ ((hg (f k)).trans (hf k))
      right_inv := fun m ↦ hinj₁ ((hf (g m)).trans (hg m)) }
  have hK : K₁ = K₂ := by
    simpa [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e.symm⟩
  subst hK
  let π : Equiv.Perm (Fin K₁) :=
    { toFun := f
      invFun := g
      left_inv := fun k ↦ hinj₂ ((hg (f k)).trans (hf k))
      right_inv := fun m ↦ hinj₁ ((hf (g m)).trans (hg m)) }
  have hπ_col : ∀ k : Fin K₁, F₁.col (π k) = F₂.col k := hf
  rw [admixtureEquiv_mk_iff]
  refine ⟨π, fun s k ↦ congr_fun (hπ_col k).symm s, fun k i ↦ ?_⟩
  obtain ⟨_, hcol₁, _⟩ := mem_unadmixedMatrices_iff.mp hQ₁
  obtain ⟨_, hcol₂, _⟩ := mem_unadmixedMatrices_iff.mp hQ₂
  obtain ⟨k₁, hk₁⟩ := hcol₁ i
  obtain ⟨k₂, hk₂⟩ := hcol₂ i
  have hmul_i : F₁.col k₁ = F₂.col k₂ := by
    rw [← col_mul_eq_of_col_eq_single F₁ hk₁, hmul, col_mul_eq_of_col_eq_single F₂ hk₂]
  have hk₁_eq : k₁ = π k₂ := hinj₁ (hmul_i.trans (hπ_col k₂).symm)
  have hQ₁_apply : Q₁ (π k) i = (Pi.single (π k₂) (1 : ℝ) : Fin K₁ → ℝ) (π k) := by
    simpa [Matrix.col_apply, hk₁_eq] using congr_fun hk₁ (π k)
  have hQ₂_apply : Q₂ k i = (Pi.single k₂ (1 : ℝ) : Fin K₁ → ℝ) k := by
    simpa [Matrix.col_apply] using congr_fun hk₂ k
  rw [hQ₂_apply, hQ₁_apply]
  by_cases hk : k = k₂
  · subst hk; simp
  · simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (π.injective.ne hk)]

/-- The unadmixed model `𝓜''' = ⋃_{K ≥ 1} 𝓕_K^d × 𝓠_K^{ua}` is identifiable for all marker counts
`M` and sample sizes `N`. -/
theorem isIdentifiableModel_unadmixedModel (M N : ℕ) :
    IsIdentifiableModel (unadmixedModel M N) := by
  rw [isIdentifiableModel_iff]
  rintro ⟨K₁, F₁, Q₁⟩ hp₁ ⟨K₂, F₂, Q₂⟩ hp₂ hmul
  obtain ⟨_, hF₁, hQ₁⟩ := mem_unadmixedModel_iff.mp hp₁
  obtain ⟨_, hF₂, hQ₂⟩ := mem_unadmixedModel_iff.mp hp₂
  exact admixtureEquiv_of_mem_distinctFreqMatrices_of_mem_unadmixedMatrices
    hF₁ hQ₁ hF₂ hQ₂ hmul

/-- At the square boundary `N = K`, every matrix in `𝓠_K^{ua}` is a column permutation of the
identity matrix, so even the full product `𝓕_K × 𝓠_K^{ua}` (allowing duplicate columns in `F`) is
identifiable. -/
theorem isIdentifiableModel_freqMatrices_prod_unadmixedMatrices_self (M K : ℕ) :
    IsIdentifiableModel (Sigma.mk K '' (freqMatrices M K ×ˢ unadmixedMatrices K K)) := by
  classical
  rw [isIdentifiableModel_iff]
  rintro _ ⟨⟨F₁, Q₁⟩, ⟨_, hQ₁⟩, rfl⟩ _ ⟨⟨F₂, Q₂⟩, ⟨_, hQ₂⟩, rfl⟩ hmul
  dsimp only at hmul
  obtain ⟨_, hcol₁, hanc₁⟩ := mem_unadmixedMatrices_iff.mp hQ₁
  obtain ⟨_, hcol₂, hanc₂⟩ := mem_unadmixedMatrices_iff.mp hQ₂
  choose σ₁ hσ₁ using hcol₁
  choose σ₂ hσ₂ using hcol₂
  have hsurj₁ : Function.Surjective σ₁ := by
    intro k
    obtain ⟨i, hi⟩ := hanc₁ k
    refine ⟨i, ?_⟩
    by_contra hne
    have hval := congr_fun ((hσ₁ i).symm.trans hi) k
    simp [Pi.single_eq_of_ne (Ne.symm hne)] at hval
  have hsurj₂ : Function.Surjective σ₂ := by
    intro k
    obtain ⟨i, hi⟩ := hanc₂ k
    refine ⟨i, ?_⟩
    by_contra hne
    have hval := congr_fun ((hσ₂ i).symm.trans hi) k
    simp [Pi.single_eq_of_ne (Ne.symm hne)] at hval
  let e₁ : Equiv.Perm (Fin K) := Equiv.ofBijective σ₁ (Finite.surjective_iff_bijective.mp hsurj₁)
  let e₂ : Equiv.Perm (Fin K) := Equiv.ofBijective σ₂ (Finite.surjective_iff_bijective.mp hsurj₂)
  let π : Equiv.Perm (Fin K) := e₂.symm.trans e₁
  rw [admixtureEquiv_mk_iff]
  refine ⟨π, fun s k ↦ ?_, fun k i ↦ ?_⟩
  · let i : Fin K := e₂.symm k
    have hi₁ : (F₁ * Q₁).col i = F₁.col (π k) :=
      col_mul_eq_of_col_eq_single F₁ (hσ₁ i)
    have hi₂ : (F₂ * Q₂).col i = F₂.col k := by
      have he₂ : σ₂ i = k := e₂.apply_symm_apply k
      simpa [he₂] using col_mul_eq_of_col_eq_single F₂ (hσ₂ i)
    have hcol_eq : F₂.col k = F₁.col (π k) :=
      hi₂.symm.trans ((congr_arg (fun A ↦ A.col i) hmul).symm.trans hi₁)
    exact congr_fun hcol_eq s
  · have hQ₁_apply : Q₁ (π k) i = (Pi.single (e₁ i) (1 : ℝ) : Fin K → ℝ) (e₁ (e₂.symm k)) := by
      simpa [Matrix.col_apply, π, e₁] using congr_fun (hσ₁ i) (π k)
    have hQ₂_apply : Q₂ k i = (Pi.single (e₂ i) (1 : ℝ) : Fin K → ℝ) k := by
      simpa [Matrix.col_apply, e₂] using congr_fun (hσ₂ i) k
    rw [hQ₂_apply, hQ₁_apply]
    by_cases hk : k = e₂ i
    · subst hk; simp
    · have hne : e₁ (e₂.symm k) ≠ e₁ i :=
        e₁.injective.ne fun h ↦ hk (by simpa using congr_arg e₂ h)
      simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hne]

/-! ### Necessity and maximality of the unadmixed conditions -/

/-- If `K < N` and an `M × K` matrix `F` has at least two identical columns, then there exist two
unadmixed matrices `Q₁, Q₂ ∈ 𝓠_K^{ua}` such that `F * Q₁ = F * Q₂` while `(F, Q₁)` and `(F, Q₂)`
are not permutation-equivalent. -/
theorem exists_unadmixedMatrices_not_admixtureEquiv_of_col_eq {M K N : ℕ} (hKN : K < N)
    {F : Matrix (Fin M) (Fin K) ℝ} (hdup : ∃ k ℓ : Fin K, k ≠ ℓ ∧ F.col k = F.col ℓ) :
    ∃ Q₁ ∈ unadmixedMatrices K N, ∃ Q₂ ∈ unadmixedMatrices K N,
      F * Q₁ = F * Q₂ ∧ ¬ AdmixtureEquiv (⟨K, F, Q₁⟩ : AdmixturePair M N) ⟨K, F, Q₂⟩ := by
  classical
  obtain ⟨k, ℓ, hkℓ, hcol_eq⟩ := hdup
  let σ₁ : Fin N → Fin K := fun i ↦ if hi : i.val < K then ⟨i.val, hi⟩ else k
  let σ₂ : Fin N → Fin K := fun i ↦ if hi : i.val < K then ⟨i.val, hi⟩ else ℓ
  have hsurj₁ : Function.Surjective σ₁ := fun m ↦
    ⟨⟨m.val, lt_trans m.isLt hKN⟩, by simp [σ₁, m.isLt]⟩
  have hsurj₂ : Function.Surjective σ₂ := fun m ↦
    ⟨⟨m.val, lt_trans m.isLt hKN⟩, by simp [σ₂, m.isLt]⟩
  let Q₁ : Matrix (Fin K) (Fin N) ℝ := unitColMatrix σ₁
  let Q₂ : Matrix (Fin K) (Fin N) ℝ := unitColMatrix σ₂
  refine ⟨Q₁, unitColMatrix_mem_unadmixedMatrices_of_surjective hsurj₁,
    Q₂, unitColMatrix_mem_unadmixedMatrices_of_surjective hsurj₂, ?_, ?_⟩
  · ext s i
    have h₁ : (F * Q₁).col i = F.col (σ₁ i) :=
      col_mul_eq_of_col_eq_single F (unitColMatrix_col σ₁ i)
    have h₂ : (F * Q₂).col i = F.col (σ₂ i) :=
      col_mul_eq_of_col_eq_single F (unitColMatrix_col σ₂ i)
    have hFσ : F.col (σ₁ i) = F.col (σ₂ i) := by
      by_cases hi : i.val < K
      · simp [σ₁, σ₂, hi]
      · simp [σ₁, σ₂, hi, hcol_eq]
    exact congr_fun (h₁.trans (hFσ.trans h₂.symm)) s
  · rw [admixtureEquiv_mk_iff]
    rintro ⟨π, _, hQ_eq⟩
    let iℓ : Fin N := ⟨ℓ.val, lt_trans ℓ.isLt hKN⟩
    have hσ₁_iℓ : σ₁ iℓ = ℓ := by simp [σ₁, iℓ, ℓ.isLt]
    have hσ₂_iℓ : σ₂ iℓ = ℓ := by simp [σ₂, iℓ, ℓ.isLt]
    have hπℓ : π ℓ = ℓ := by
      have h1 := hQ_eq ℓ iℓ
      simp only [Q₁, Q₂, unitColMatrix, Matrix.of_apply, hσ₁_iℓ, hσ₂_iℓ, ↓reduceIte] at h1
      by_cases hne : π ℓ = ℓ
      · exact hne
      · simp [hne] at h1
    let iK : Fin N := ⟨K, hKN⟩
    have hσ₁_iK : σ₁ iK = k := by simp [σ₁, iK]
    have hσ₂_iK : σ₂ iK = ℓ := by simp [σ₂, iK]
    have h2 := hQ_eq ℓ iK
    simp only [Q₁, Q₂, unitColMatrix, Matrix.of_apply, hσ₁_iK, hσ₂_iK, hπℓ,
      ↓reduceIte, hkℓ.symm] at h2
    norm_num at h2

/-- If `K < N` and `F ∈ 𝓕_K \ 𝓕_K^d` is a frequency matrix whose columns are not pairwise
distinct, then there exist `Q₁, Q₂ ∈ 𝓠_K^{ua}` such that `F * Q₁ = F * Q₂` while `(F, Q₁)` and
`(F, Q₂)` are not permutation-equivalent. -/
theorem exists_unadmixedMatrices_not_admixtureEquiv_of_not_distinct {M K N : ℕ} (hKN : K < N)
    {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ freqMatrices M K)
    (hFd : F ∉ distinctFreqMatrices M K) :
    ∃ Q₁ ∈ unadmixedMatrices K N, ∃ Q₂ ∈ unadmixedMatrices K N,
      F * Q₁ = F * Q₂ ∧ ¬ AdmixtureEquiv (⟨K, F, Q₁⟩ : AdmixturePair M N) ⟨K, F, Q₂⟩ := by
  have hnot_inj : ¬ Function.Injective F.col :=
    fun hinj ↦ hFd (mem_distinctFreqMatrices_iff.mpr ⟨hF, hinj⟩)
  rw [Function.not_injective_iff] at hnot_inj
  obtain ⟨k, ℓ, hcol_eq, hkℓ⟩ := hnot_inj
  exact exists_unadmixedMatrices_not_admixtureEquiv_of_col_eq hKN ⟨k, ℓ, hkℓ, hcol_eq⟩

/-- Fixed-`K` formulation of non-identifiability when `K < N` and `F ∈ 𝓕_K \ 𝓕_K^d`. -/
theorem exists_unadmixedMatrices_not_admixtureEquivFixed_of_not_distinct {M K N : ℕ}
    (hKN : K < N) {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ freqMatrices M K)
    (hFd : F ∉ distinctFreqMatrices M K) :
    ∃ Q₁ ∈ unadmixedMatrices K N, ∃ Q₂ ∈ unadmixedMatrices K N,
      F * Q₁ = F * Q₂ ∧ ¬ AdmixtureEquivFixed F Q₁ F Q₂ := by
  obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hmul, hne⟩ :=
    exists_unadmixedMatrices_not_admixtureEquiv_of_not_distinct hKN hF hFd
  exact ⟨Q₁, hQ₁, Q₂, hQ₂, hmul,
    fun heq ↦ hne (admixtureEquiv_mk_iff_admixtureEquivFixed.mpr heq)⟩

private lemma exists_unitInterval_ne_all {K : ℕ} (f : Fin K → ℝ) (hf : ∀ ℓ, f ℓ ≤ 1) :
    ∃ c : ℝ, (0 ≤ c ∧ c ≤ 1) ∧ ∀ ℓ : Fin K, c ≠ f ℓ := by
  classical
  let S : Finset ℝ := (Finset.univ.image f).filter (fun x ↦ 0 < x)
  by_cases hS : S.Nonempty
  · let m : ℝ := S.min' hS
    have hm_mem : m ∈ S := Finset.min'_mem S hS
    have hm_pos : 0 < m := (Finset.mem_filter.mp hm_mem).2
    obtain ⟨ℓ₀, _, hℓ₀⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm_mem).1
    have hm_le : m ≤ 1 := hℓ₀ ▸ hf ℓ₀
    refine ⟨m / 2, ⟨by linarith, by linarith⟩, fun ℓ ↦ ?_⟩
    by_cases hpos : 0 < f ℓ
    · have hmem : f ℓ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ ℓ, rfl⟩, hpos⟩
      have hle : m ≤ f ℓ := Finset.min'_le S (f ℓ) hmem
      linarith
    · linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun ℓ ↦ ?_⟩
    have hle0 : f ℓ ≤ 0 := by
      by_contra hgt
      have hpos : 0 < f ℓ := not_le.mp hgt
      have hmem : f ℓ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ ℓ, rfl⟩, hpos⟩
      rw [hS] at hmem
      exact Finset.notMem_empty _ hmem
    linarith

/-- If `1 ≤ M`, every column of `Q` is a standard basis vector `Pi.single m 1`, some basis vector
`Pi.single k 1` does not occur as a column of `Q`, and `F ∈ 𝓕_K^d`, then there exists
`F₂ ∈ 𝓕_K^d` such that `F * Q = F₂ * Q` while `(F, Q)` and `(F₂, Q)` are not
permutation-equivalent. -/
theorem exists_distinctFreqMatrices_not_admixtureEquiv_of_one_le_markers {M K N : ℕ}
    (hM : 1 ≤ M) {Q : Matrix (Fin K) (Fin N) ℝ}
    (hcol : ∀ i : Fin N, ∃ m : Fin K, Q.col i = Pi.single m 1)
    (hmiss : ∃ k : Fin K, ∀ i : Fin N, Q.col i ≠ Pi.single k 1)
    {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ distinctFreqMatrices M K) :
    ∃ F₂ ∈ distinctFreqMatrices M K,
      F * Q = F₂ * Q ∧ ¬ AdmixtureEquiv (⟨K, F, Q⟩ : AdmixturePair M N) ⟨K, F₂, Q⟩ := by
  classical
  obtain ⟨hF_freq, hinj⟩ := mem_distinctFreqMatrices_iff.mp hF
  obtain ⟨k, hk_miss⟩ := hmiss
  let s₀ : Fin M := ⟨0, hM⟩
  obtain ⟨c, ⟨hc₀, hc₁⟩, hc_ne⟩ :=
    exists_unitInterval_ne_all (fun ℓ ↦ F s₀ ℓ) (fun ℓ ↦ (mem_freqMatrices_iff.mp hF_freq s₀ ℓ).2)
  let F₂ : Matrix (Fin M) (Fin K) ℝ := Matrix.of fun s ℓ ↦ if ℓ = k then c else F s ℓ
  have hF₂_freq : F₂ ∈ freqMatrices M K := by
    rw [mem_freqMatrices_iff]
    intro s ℓ
    simp only [F₂, Matrix.of_apply]
    split_ifs
    · exact ⟨hc₀, hc₁⟩
    · exact mem_freqMatrices_iff.mp hF_freq s ℓ
  have hF₂_dist : F₂ ∈ distinctFreqMatrices M K := by
    rw [mem_distinctFreqMatrices_iff]
    refine ⟨hF₂_freq, fun ℓ₁ ℓ₂ hcol_eq ↦ ?_⟩
    by_cases h₁ : ℓ₁ = k <;> by_cases h₂ : ℓ₂ = k
    · exact h₁.trans h₂.symm
    · exfalso
      have hs₀ := congr_fun hcol_eq s₀
      simp only [Matrix.col_apply, F₂, Matrix.of_apply, h₁, h₂, ↓reduceIte] at hs₀
      exact hc_ne ℓ₂ hs₀
    · exfalso
      have hs₀ := congr_fun hcol_eq s₀
      simp only [Matrix.col_apply, F₂, Matrix.of_apply, h₁, h₂, ↓reduceIte] at hs₀
      exact hc_ne ℓ₁ hs₀.symm
    · apply hinj
      ext s
      have hs := congr_fun hcol_eq s
      simpa [Matrix.col_apply, F₂, h₁, h₂] using hs
  refine ⟨F₂, hF₂_dist, ?_, ?_⟩
  · ext s i
    obtain ⟨m, hm⟩ := hcol i
    have hmk : m ≠ k := fun heq ↦ hk_miss i (heq ▸ hm)
    have h₁ : (F * Q).col i = F.col m := col_mul_eq_of_col_eq_single F hm
    have h₂ : (F₂ * Q).col i = F₂.col m := col_mul_eq_of_col_eq_single F₂ hm
    have hFm : F.col m = F₂.col m := by
      ext r
      simp [Matrix.col_apply, F₂, hmk]
    exact congr_fun (h₁.trans (hFm.trans h₂.symm)) s
  · rw [admixtureEquiv_mk_iff]
    rintro ⟨π, hF_eq, _⟩
    have hs₀ := hF_eq s₀ k
    simp only [F₂, Matrix.of_apply, ↓reduceIte] at hs₀
    exact hc_ne (π k) hs₀

/-- If `2 ≤ K`, every column of `Q` is a standard basis vector `Pi.single m 1`, some basis vector
`Pi.single k 1` does not occur as a column of `Q`, and `F ∈ 𝓕_K^d`, then there exists
`F₂ ∈ 𝓕_K^d` such that `F * Q = F₂ * Q` while `(F, Q)` and `(F₂, Q)` are not
permutation-equivalent. -/
theorem exists_distinctFreqMatrices_not_admixtureEquiv_of_missing_col {M K N : ℕ}
    (hK : 2 ≤ K) {Q : Matrix (Fin K) (Fin N) ℝ}
    (hcol : ∀ i : Fin N, ∃ m : Fin K, Q.col i = Pi.single m 1)
    (hmiss : ∃ k : Fin K, ∀ i : Fin N, Q.col i ≠ Pi.single k 1)
    {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ distinctFreqMatrices M K) :
    ∃ F₂ ∈ distinctFreqMatrices M K,
      F * Q = F₂ * Q ∧ ¬ AdmixtureEquiv (⟨K, F, Q⟩ : AdmixturePair M N) ⟨K, F₂, Q⟩ := by
  cases M with
  | zero =>
    exfalso
    have hinj : Function.Injective F.col := (mem_distinctFreqMatrices_iff.mp hF).2
    let k₀ : Fin K := ⟨0, by omega⟩
    let k₁ : Fin K := ⟨1, by omega⟩
    have heq : F.col k₀ = F.col k₁ := funext fun s ↦ s.elim0
    have hk₀₁ : (k₀ : ℕ) = (k₁ : ℕ) := congr_arg Fin.val (hinj heq)
    simp [k₀, k₁] at hk₀₁
  | succ m =>
    exact exists_distinctFreqMatrices_not_admixtureEquiv_of_one_le_markers
      (Nat.succ_le_succ (Nat.zero_le m)) hcol hmiss hF

/-- If `2 ≤ K`, `Q ∈ 𝓠_K \ 𝓠_K^{ua}` has unit-basis columns, and `F ∈ 𝓕_K^d`, then there exists
`F₂ ∈ 𝓕_K^d` such that `F * Q = F₂ * Q` while `(F, Q)` and `(F₂, Q)` are not
permutation-equivalent. -/
theorem exists_distinctFreqMatrices_not_admixtureEquiv_of_not_unadmixed {M K N : ℕ}
    (hK : 2 ≤ K) {Q : Matrix (Fin K) (Fin N) ℝ}
    (hQ : Q ∈ admixtureMatrices K N) (hQua : Q ∉ unadmixedMatrices K N)
    (hcol : ∀ i : Fin N, ∃ m : Fin K, Q.col i = Pi.single m 1)
    {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ distinctFreqMatrices M K) :
    ∃ F₂ ∈ distinctFreqMatrices M K,
      F * Q = F₂ * Q ∧ ¬ AdmixtureEquiv (⟨K, F, Q⟩ : AdmixturePair M N) ⟨K, F₂, Q⟩ := by
  have hmiss : ∃ k : Fin K, ∀ i : Fin N, Q.col i ≠ Pi.single k 1 := by
    by_contra h
    push Not at h
    exact hQua (mem_unadmixedMatrices_iff.mpr ⟨hQ, hcol, h⟩)
  exact exists_distinctFreqMatrices_not_admixtureEquiv_of_missing_col hK hcol hmiss hF

/-- If `1 ≤ N`, `Q ∈ 𝓠_K \ 𝓠_K^{ua}` has unit-basis columns, and `F ∈ 𝓕_K^d`, then `2 ≤ K` holds
automatically and there exists `F₂ ∈ 𝓕_K^d` such that `F * Q = F₂ * Q` while `(F, Q)` and
`(F₂, Q)` are not permutation-equivalent. -/
theorem exists_distinctFreqMatrices_not_admixtureEquiv_of_one_le_samples {M K N : ℕ}
    (hN : 1 ≤ N) {Q : Matrix (Fin K) (Fin N) ℝ}
    (hQ : Q ∈ admixtureMatrices K N) (hQua : Q ∉ unadmixedMatrices K N)
    (hcol : ∀ i : Fin N, ∃ m : Fin K, Q.col i = Pi.single m 1)
    {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ distinctFreqMatrices M K) :
    ∃ F₂ ∈ distinctFreqMatrices M K,
      F * Q = F₂ * Q ∧ ¬ AdmixtureEquiv (⟨K, F, Q⟩ : AdmixturePair M N) ⟨K, F₂, Q⟩ := by
  have hmiss : ∃ k : Fin K, ∀ i : Fin N, Q.col i ≠ Pi.single k 1 := by
    by_contra h
    push Not at h
    exact hQua (mem_unadmixedMatrices_iff.mpr ⟨hQ, hcol, h⟩)
  obtain ⟨k, hk⟩ := hmiss
  obtain ⟨m₀, hm₀⟩ := hcol ⟨0, hN⟩
  have hne : m₀ ≠ k := fun heq ↦ hk ⟨0, hN⟩ (heq ▸ hm₀)
  have hK : 2 ≤ K := by
    by_contra hlt
    apply hne
    ext
    omega
  exact exists_distinctFreqMatrices_not_admixtureEquiv_of_not_unadmixed hK hQ hQua hcol hF

/-- Fixed-`K` formulation of non-identifiability when `2 ≤ K` and `Q ∈ 𝓠_K \ 𝓠_K^{ua}` has
unit-basis columns. -/
theorem exists_distinctFreqMatrices_not_admixtureEquivFixed_of_not_unadmixed {M K N : ℕ}
    (hK : 2 ≤ K) {Q : Matrix (Fin K) (Fin N) ℝ}
    (hQ : Q ∈ admixtureMatrices K N) (hQua : Q ∉ unadmixedMatrices K N)
    (hcol : ∀ i : Fin N, ∃ m : Fin K, Q.col i = Pi.single m 1)
    {F : Matrix (Fin M) (Fin K) ℝ} (hF : F ∈ distinctFreqMatrices M K) :
    ∃ F₂ ∈ distinctFreqMatrices M K,
      F * Q = F₂ * Q ∧ ¬ AdmixtureEquivFixed F Q F₂ Q := by
  obtain ⟨F₂, hF₂, hmul, hne⟩ :=
    exists_distinctFreqMatrices_not_admixtureEquiv_of_not_unadmixed hK hQ hQua hcol hF
  exact ⟨F₂, hF₂, hmul, fun heq ↦ hne (admixtureEquiv_mk_iff_admixtureEquivFixed.mpr heq)⟩

/-! ### Non-vacuity, dimension bounds, and maximality equivalences -/

/-- Whenever `1 ≤ M`, `distinctFreqMatrices M K` (`𝓕_K^d`) is nonempty for every population count
`K : ℕ`. -/
theorem nonempty_distinctFreqMatrices_of_pos {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    (distinctFreqMatrices M K).Nonempty := by
  cases K with
  | zero =>
    refine ⟨Matrix.of fun _ k ↦ k.elim0, ?_⟩
    rw [mem_distinctFreqMatrices_iff, mem_freqMatrices_iff]
    exact ⟨fun _ k ↦ k.elim0, fun k ↦ k.elim0⟩
  | succ k =>
    let F : Matrix (Fin M) (Fin (k + 1)) ℝ :=
      Matrix.of fun _ j ↦ (j.val : ℝ) / ((k + 1 : ℕ) : ℝ)
    refine ⟨F, ?_⟩
    rw [mem_distinctFreqMatrices_iff, mem_freqMatrices_iff]
    have hden : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    refine ⟨fun _ j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
    · simp only [F, Matrix.of_apply]
      refine ⟨div_nonneg (Nat.cast_nonneg j.val) hden.le, (div_le_one hden).mpr ?_⟩
      exact_mod_cast j.isLt.le
    · have hs₀ := congr_fun hj ⟨0, hM⟩
      simp only [Matrix.col_apply, F, Matrix.of_apply] at hs₀
      have hval : (j₁.val : ℝ) = (j₂.val : ℝ) := (div_left_inj₀ hden.ne').mp hs₀
      exact Fin.ext (Nat.cast_injective hval)

/-- For `1 ≤ K`, the set `𝓠_K^{ua}` of unadmixed `K × N` matrices is nonempty if and only if
`K ≤ N`. -/
theorem nonempty_unadmixedMatrices_iff {K N : ℕ} (hK : 1 ≤ K) :
    (unadmixedMatrices K N).Nonempty ↔ K ≤ N := by
  refine ⟨fun ⟨Q, hQ⟩ ↦ ?_, fun hKN ↦ ?_⟩
  · by_contra hlt
    rw [unadmixedMatrices_eq_empty_of_lt (by omega)] at hQ
    exact hQ
  · let σ : Fin N → Fin K := fun i ↦ if hi : i.val < K then ⟨i.val, hi⟩ else ⟨0, hK⟩
    have hsurj : Function.Surjective σ := fun m ↦
      ⟨⟨m.val, lt_of_lt_of_le m.isLt hKN⟩, by simp [σ, m.isLt]⟩
    exact ⟨unitColMatrix σ, unitColMatrix_mem_unadmixedMatrices_of_surjective hsurj⟩

/-- The unadmixed model `unadmixedModel M N` (`𝓜'''`) is nonempty if and only if `1 ≤ N`. -/
theorem nonempty_unadmixedModel_iff (M N : ℕ) :
    (unadmixedModel M N).Nonempty ↔ 1 ≤ N := by
  refine ⟨fun ⟨⟨K, F, Q⟩, hp⟩ ↦ ?_, fun hN ↦ ?_⟩
  · rw [mem_unadmixedModel_iff] at hp
    dsimp only at hp
    obtain ⟨hK, _, hQ⟩ := hp
    exact le_trans hK ((nonempty_unadmixedMatrices_iff hK).mp ⟨Q, hQ⟩)
  · obtain ⟨Q, hQ⟩ := (nonempty_unadmixedMatrices_iff (le_refl 1)).mpr hN
    let F : Matrix (Fin M) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 0
    have hF : F ∈ distinctFreqMatrices M 1 := by
      rw [mem_distinctFreqMatrices_iff, mem_freqMatrices_iff]
      exact ⟨fun _ _ ↦ ⟨le_refl 0, zero_le_one⟩, Function.injective_of_subsingleton F.col⟩
    exact ⟨⟨1, F, Q⟩, mem_unadmixedModel_iff.mpr ⟨le_refl 1, hF, hQ⟩⟩

/-- When `K < N` and `SF ⊆ 𝓕_K`, the fixed-`K` product `SF × 𝓠_K^{ua}` is identifiable if and
only if `SF ⊆ 𝓕_K^d`. -/
theorem isIdentifiableModel_prod_unadmixedMatrices_iff {M K N : ℕ} (hKN : K < N)
    {SF : Set (Matrix (Fin M) (Fin K) ℝ)} (hSF : SF ⊆ freqMatrices M K) :
    IsIdentifiableModel (Sigma.mk K '' (SF ×ˢ unadmixedMatrices K N)) ↔
      SF ⊆ distinctFreqMatrices M K := by
  refine ⟨fun hId F hF ↦ ?_, fun hsub ↦ ?_⟩
  · by_contra hFd
    obtain ⟨Q₁, hQ₁, Q₂, hQ₂, hmul, hne⟩ :=
      exists_unadmixedMatrices_not_admixtureEquiv_of_not_distinct hKN (hSF hF) hFd
    have hp₁ : (⟨K, F, Q₁⟩ : AdmixturePair M N) ∈
        Sigma.mk K '' (SF ×ˢ unadmixedMatrices K N) := ⟨(F, Q₁), ⟨hF, hQ₁⟩, rfl⟩
    have hp₂ : (⟨K, F, Q₂⟩ : AdmixturePair M N) ∈
        Sigma.mk K '' (SF ×ˢ unadmixedMatrices K N) := ⟨(F, Q₂), ⟨hF, hQ₂⟩, rfl⟩
    exact hne (isIdentifiableModel_iff.mp hId hp₁ hp₂ hmul)
  · rw [isIdentifiableModel_iff]
    rintro _ ⟨⟨F₁, Q₁⟩, ⟨hF₁, hQ₁⟩, rfl⟩ _ ⟨⟨F₂, Q₂⟩, ⟨hF₂, hQ₂⟩, rfl⟩ hmul
    exact admixtureEquiv_of_mem_distinctFreqMatrices_of_mem_unadmixedMatrices
      (hsub hF₁) hQ₁ (hsub hF₂) hQ₂ hmul

/-- When `1 ≤ M` and `SQ` is a set of binary-entry admixture matrices in `𝓠_K`, the fixed-`K`
product `𝓕_K^d × SQ` is identifiable if and only if `SQ ⊆ 𝓠_K^{ua}`. -/
theorem isIdentifiableModel_distinctFreqMatrices_prod_iff {M K N : ℕ} (hM : 1 ≤ M)
    {SQ : Set (Matrix (Fin K) (Fin N) ℝ)}
    (hSQ : SQ ⊆ {Q ∈ admixtureMatrices K N | ∀ k i, Q k i = 0 ∨ Q k i = 1}) :
    IsIdentifiableModel (Sigma.mk K '' (distinctFreqMatrices M K ×ˢ SQ)) ↔
      SQ ⊆ unadmixedMatrices K N := by
  refine ⟨fun hId Q hQ_mem ↦ ?_, fun hsub ↦ ?_⟩
  · by_contra hQua
    obtain ⟨hQ, hbin⟩ := hSQ hQ_mem
    have hcol : ∀ i : Fin N, ∃ m : Fin K, Q.col i = Pi.single m 1 :=
      (forall_exists_col_eq_single_iff_binary hQ).mpr hbin
    have hmiss : ∃ k : Fin K, ∀ i : Fin N, Q.col i ≠ Pi.single k 1 := by
      by_contra h
      push Not at h
      exact hQua (mem_unadmixedMatrices_iff.mpr ⟨hQ, hcol, h⟩)
    obtain ⟨F, hF⟩ := nonempty_distinctFreqMatrices_of_pos hM K
    obtain ⟨F₂, hF₂, hmul, hne⟩ :=
      exists_distinctFreqMatrices_not_admixtureEquiv_of_one_le_markers hM hcol hmiss hF
    have hp₁ : (⟨K, F, Q⟩ : AdmixturePair M N) ∈
        Sigma.mk K '' (distinctFreqMatrices M K ×ˢ SQ) := ⟨(F, Q), ⟨hF, hQ_mem⟩, rfl⟩
    have hp₂ : (⟨K, F₂, Q⟩ : AdmixturePair M N) ∈
        Sigma.mk K '' (distinctFreqMatrices M K ×ˢ SQ) := ⟨(F₂, Q), ⟨hF₂, hQ_mem⟩, rfl⟩
    exact hne (isIdentifiableModel_iff.mp hId hp₁ hp₂ hmul)
  · rw [isIdentifiableModel_iff]
    rintro _ ⟨⟨F₁, Q₁⟩, ⟨hF₁, hQ₁⟩, rfl⟩ _ ⟨⟨F₂, Q₂⟩, ⟨hF₂, hQ₂⟩, rfl⟩ hmul
    exact admixtureEquiv_of_mem_distinctFreqMatrices_of_mem_unadmixedMatrices
      hF₁ (hsub hQ₁) hF₂ (hsub hQ₂) hmul

/-- Joint maximality of `𝓕_K^d` and `𝓠_K^{ua}` under the non-admixed assumption: when `1 ≤ M` and
`K < N`, for any `𝓕_K^d ⊆ SF ⊆ 𝓕_K` and any `𝓠_K^{ua} ⊆ SQ ⊆ {Q ∈ 𝓠_K | ∀ k i, Q k i ∈ {0, 1}}`,
the product `SF × SQ` is identifiable if and only if `SF = 𝓕_K^d` and `SQ = 𝓠_K^{ua}`. -/
theorem isIdentifiableModel_enlarged_unadmixed_iff {M K N : ℕ} (hM : 1 ≤ M) (hKN : K < N)
    {SF : Set (Matrix (Fin M) (Fin K) ℝ)} (hSF_sub : SF ⊆ freqMatrices M K)
    (hSF_sup : distinctFreqMatrices M K ⊆ SF)
    {SQ : Set (Matrix (Fin K) (Fin N) ℝ)}
    (hSQ_sub : SQ ⊆ {Q ∈ admixtureMatrices K N | ∀ k i, Q k i = 0 ∨ Q k i = 1})
    (hSQ_sup : unadmixedMatrices K N ⊆ SQ) :
    IsIdentifiableModel (Sigma.mk K '' (SF ×ˢ SQ)) ↔
      SF = distinctFreqMatrices M K ∧ SQ = unadmixedMatrices K N := by
  refine ⟨fun hId ↦ ?_, ?_⟩
  · have hId_F : IsIdentifiableModel (Sigma.mk K '' (SF ×ˢ unadmixedMatrices K N)) :=
      hId.mono (Set.image_mono (Set.prod_mono Set.Subset.rfl hSQ_sup))
    have hId_Q : IsIdentifiableModel (Sigma.mk K '' (distinctFreqMatrices M K ×ˢ SQ)) :=
      hId.mono (Set.image_mono (Set.prod_mono hSF_sup Set.Subset.rfl))
    exact ⟨Set.Subset.antisymm
        ((isIdentifiableModel_prod_unadmixedMatrices_iff hKN hSF_sub).mp hId_F) hSF_sup,
      Set.Subset.antisymm
        ((isIdentifiableModel_distinctFreqMatrices_prod_iff hM hSQ_sub).mp hId_Q) hSQ_sup⟩
  · rintro ⟨rfl, rfl⟩
    exact (isIdentifiableModel_prod_unadmixedMatrices_iff hKN
      (distinctFreqMatrices_subset_freqMatrices M K)).mpr Set.Subset.rfl

/-! ### Explicit `M = 2, K = 2, N = 3` matrix witnesses -/

/-- Explicit `K = 2` witness inhabiting `unadmixedModel 2 3` on `2 × 2` and `2 × 3` matrices. -/
theorem exists_mem_unadmixedModel_two_three :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin 3) ℝ),
      (⟨2, F, Q⟩ : AdmixturePair 2 3) ∈ unadmixedModel 2 3 := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun s k ↦ if s = k then 1 else 0
  let σ : Fin 3 → Fin 2 := fun i ↦ if i.val = 0 then 0 else 1
  let Q : Matrix (Fin 2) (Fin 3) ℝ := unitColMatrix σ
  have hF_freq : F ∈ freqMatrices 2 2 := by
    rw [mem_freqMatrices_iff]
    intro s k
    simp only [F, Matrix.of_apply]
    split_ifs <;> norm_num
  have hF_dist : F ∈ distinctFreqMatrices 2 2 := by
    rw [mem_distinctFreqMatrices_iff]
    refine ⟨hF_freq, fun k₁ k₂ hk ↦ ?_⟩
    have hval := congr_fun hk k₁
    simp only [Matrix.col_apply, F, Matrix.of_apply, ↓reduceIte] at hval
    by_cases heq : k₁ = k₂
    · exact heq
    · simp [heq] at hval
  have hsurj : Function.Surjective σ := by
    intro k
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  refine ⟨F, Q, ?_⟩
  rw [mem_unadmixedModel_iff]
  exact ⟨by decide, hF_dist, unitColMatrix_mem_unadmixedMatrices_of_surjective hsurj⟩

/-- Explicit `M = 2, K = 2, N = 3` counterexample with duplicate columns in `F`: there exist an
explicit `F ∈ 𝓕_2 \ 𝓕_2^d` and two explicit unadmixed matrices `Q₁, Q₂ ∈ 𝓠_2^{ua}` with
`F * Q₁ = F * Q₂` and `(F, Q₁) ≁ (F, Q₂)`. -/
theorem exists_duplicate_col_counterexample_two_three :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℝ) (Q₁ Q₂ : Matrix (Fin 2) (Fin 3) ℝ),
      F ∈ freqMatrices 2 2 ∧ F ∉ distinctFreqMatrices 2 2 ∧
        Q₁ ∈ unadmixedMatrices 2 3 ∧ Q₂ ∈ unadmixedMatrices 2 3 ∧
        F * Q₁ = F * Q₂ ∧ ¬ AdmixtureEquiv (⟨2, F, Q₁⟩ : AdmixturePair 2 3) ⟨2, F, Q₂⟩ := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun s _ ↦ if s.val = 0 then (1 / 3 : ℝ) else 2 / 3
  let σ₁ : Fin 3 → Fin 2 := fun i ↦ if i.val = 1 then 1 else 0
  let σ₂ : Fin 3 → Fin 2 := fun i ↦ if i.val = 0 then 0 else 1
  let Q₁ : Matrix (Fin 2) (Fin 3) ℝ := unitColMatrix σ₁
  let Q₂ : Matrix (Fin 2) (Fin 3) ℝ := unitColMatrix σ₂
  have hF : F ∈ freqMatrices 2 2 := by
    rw [mem_freqMatrices_iff]
    intro s _
    simp only [F, Matrix.of_apply]
    split_ifs <;> norm_num
  have hFd : F ∉ distinctFreqMatrices 2 2 := by
    rw [mem_distinctFreqMatrices_iff]
    rintro ⟨_, hinj⟩
    have h01 : (0 : Fin 2) = 1 := hinj (by ext s; rfl)
    exact absurd h01 (by decide)
  have hsurj₁ : Function.Surjective σ₁ := by
    intro k; fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hsurj₂ : Function.Surjective σ₂ := by
    intro k; fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  refine ⟨F, Q₁, Q₂, hF, hFd, unitColMatrix_mem_unadmixedMatrices_of_surjective hsurj₁,
    unitColMatrix_mem_unadmixedMatrices_of_surjective hsurj₂, ?_, ?_⟩
  · ext s i
    have h₁ : (F * Q₁).col i = F.col (σ₁ i) :=
      col_mul_eq_of_col_eq_single F (unitColMatrix_col σ₁ i)
    have h₂ : (F * Q₂).col i = F.col (σ₂ i) :=
      col_mul_eq_of_col_eq_single F (unitColMatrix_col σ₂ i)
    exact congr_fun (h₁.trans ((by ext r; rfl : F.col (σ₁ i) = F.col (σ₂ i)).trans h₂.symm)) s
  · rw [admixtureEquiv_mk_iff]
    rintro ⟨π, _, hQ_eq⟩
    have h0 := hQ_eq 0 0
    have h2 := hQ_eq 0 2
    by_cases hm : π 0 = 0
    · simp [hm, Q₁, Q₂, unitColMatrix, σ₁, σ₂] at h2
    · simp [hm, Q₁, Q₂, unitColMatrix, σ₁, σ₂] at h0

/-- Explicit `M = 2, K = 2, N = 3` counterexample with a missing ancestral population in `Q`:
there exist an explicit binary-column matrix `Q ∈ 𝓠_2 \ 𝓠_2^{ua}` and two explicit matrices
`F₁, F₂ ∈ 𝓕_2^d` with `F₁ * Q = F₂ * Q` and `(F₁, Q) ≁ (F₂, Q)`. -/
theorem exists_missing_pop_counterexample_two_three :
    ∃ (Q : Matrix (Fin 2) (Fin 3) ℝ) (F₁ F₂ : Matrix (Fin 2) (Fin 2) ℝ),
      Q ∈ admixtureMatrices 2 3 ∧ Q ∉ unadmixedMatrices 2 3 ∧
        (∀ i : Fin 3, ∃ m : Fin 2, Q.col i = Pi.single m 1) ∧
        F₁ ∈ distinctFreqMatrices 2 2 ∧ F₂ ∈ distinctFreqMatrices 2 2 ∧
        F₁ * Q = F₂ * Q ∧ ¬ AdmixtureEquiv (⟨2, F₁, Q⟩ : AdmixturePair 2 3) ⟨2, F₂, Q⟩ := by
  let Q : Matrix (Fin 2) (Fin 3) ℝ := unitColMatrix (fun _ ↦ 0)
  let F₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun s k ↦ if s = k then 1 else 0
  let F₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun s k ↦ if k.val = 0 then (if s.val = 0 then 1 else 0) else 1 / 2
  have hQ_adm : Q ∈ admixtureMatrices 2 3 := unitColMatrix_mem_admixtureMatrices _
  have hQ_not_ua : Q ∉ unadmixedMatrices 2 3 := by
    rw [mem_unadmixedMatrices_iff]
    rintro ⟨_, _, hanc⟩
    obtain ⟨i, hi⟩ := hanc 1
    have hval := congr_fun ((unitColMatrix_col (fun _ : Fin 3 ↦ (0 : Fin 2)) i).symm.trans hi) 1
    simp at hval
  have hF₁ : F₁ ∈ distinctFreqMatrices 2 2 := by
    rw [mem_distinctFreqMatrices_iff, mem_freqMatrices_iff]
    refine ⟨fun s k ↦ by simp only [F₁, Matrix.of_apply]; split_ifs <;> norm_num, fun k₁ k₂ hk ↦ ?_⟩
    have hval := congr_fun hk k₁
    simp only [Matrix.col_apply, F₁, Matrix.of_apply, ↓reduceIte] at hval
    by_cases heq : k₁ = k₂
    · exact heq
    · simp [heq] at hval
  have hF₂ : F₂ ∈ distinctFreqMatrices 2 2 := by
    rw [mem_distinctFreqMatrices_iff, mem_freqMatrices_iff]
    refine ⟨fun s k ↦ by simp only [F₂, Matrix.of_apply]; split_ifs <;> norm_num, fun k₁ k₂ hk ↦ ?_⟩
    fin_cases k₁ <;> fin_cases k₂
    · rfl
    · have hval := congr_fun hk 0
      simp only [Matrix.col_apply, F₂, Matrix.of_apply, Fin.val_zero, ↓reduceIte,
        one_ne_zero] at hval
      norm_num at hval
    · have hval := congr_fun hk 0
      simp only [Matrix.col_apply, F₂, Matrix.of_apply, Fin.val_zero, ↓reduceIte,
        one_ne_zero] at hval
      norm_num at hval
    · rfl
  refine ⟨Q, F₁, F₂, hQ_adm, hQ_not_ua, fun i ↦ ⟨0, unitColMatrix_col _ i⟩, hF₁, hF₂, ?_, ?_⟩
  · ext s i
    have h₁ : (F₁ * Q).col i = F₁.col 0 :=
      col_mul_eq_of_col_eq_single F₁ (unitColMatrix_col _ i)
    have h₂ : (F₂ * Q).col i = F₂.col 0 :=
      col_mul_eq_of_col_eq_single F₂ (unitColMatrix_col _ i)
    have hcol0 : F₁.col 0 = F₂.col 0 := by
      ext r
      fin_cases r <;> simp [Matrix.col_apply, F₁, F₂]
    exact congr_fun (h₁.trans (hcol0.trans h₂.symm)) s
  · rw [admixtureEquiv_mk_iff]
    rintro ⟨π, hF_eq, _⟩
    have hs0 := hF_eq 0 1
    simp only [F₁, F₂, Matrix.of_apply, Fin.val_one, one_ne_zero, ↓reduceIte] at hs0
    split_ifs at hs0 <;> norm_num at hs0

end Papers.arxiv_2202_05540
