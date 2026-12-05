module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibragim A. Tlyustangelov, "On symmetries of
   3-dimensional algebraic continued fractions", arXiv:2212.04758 (arXiv:2212.04758v1),
   https://arxiv.org/abs/2212.04758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04758.AlgebraicEigenbasis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Group

/-!
# Frame Uniqueness, Fixed-Point-Free Permutations, and Proper Symmetry Invariance

This module proves frame recovery from equality of multidimensional continued fractions,
reindexing and `GL_n(ℤ)`-conjugation equivariance of `symZ`, `symPerm`, `IsProperSymmetry`, and
`IsProperCyclicSymmetry`, fixed-point-freeness of `symPerm` for palindromic symmetries of
algebraic continued fractions, and rational/real fixed-vector characterizations of proper
symmetries for I. A. Tlyustangelov, *On symmetries of 3-dimensional algebraic continued fractions*
(`arXiv:2212.04758v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04758.continuedFraction_eq_iff`
* `Papers.arxiv_2212_04758.isIrrationalFrame_comp_perm`,
  `Papers.arxiv_2212_04758.isIrrationalFrame_map_glZ`
* `Papers.arxiv_2212_04758.mem_symZ_comp_perm_iff`, `Papers.arxiv_2212_04758.symPerm_comp_perm`
* `Papers.arxiv_2212_04758.mem_symZ_map_glZ_iff`, `Papers.arxiv_2212_04758.symPerm_map_glZ`
* `Papers.arxiv_2212_04758.symPerm_eq_one_of_apply_eq`,
  `Papers.arxiv_2212_04758.IsPalindromicSymmetry.symPerm_ne_self`
* `Papers.arxiv_2212_04758.isProperSymmetry_iff_exists_fixed_notMem`,
  `Papers.arxiv_2212_04758.isProperSymmetry_iff_exists_int_fixed`,
  `Papers.arxiv_2212_04758.isProperSymmetry_iff_det_sub_one_eq_zero`
* `Papers.arxiv_2212_04758.isProperSymmetry_comp_perm_iff`,
  `Papers.arxiv_2212_04758.isProperCyclicSymmetry_comp_perm_iff`,
  `Papers.arxiv_2212_04758.isProperSymmetry_map_glZ_iff`,
  `Papers.arxiv_2212_04758.isProperCyclicSymmetry_map_glZ_iff`

## Source correspondence

* `main.tex` (`arXiv:2212.04758v1`):
  Section 1 (`main.tex:184-214`), Section 3 (`main.tex:298-432`), and Section 6
  (`main.tex:3854-3865`, `main.tex:3959-3961`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_04758

open KleinPolyhedron Matrix IntermediateField

/-! ### Uniqueness of irrational frames from equality of continued fractions -/

private theorem exists_submodule_le_of_subset_biUnion {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (W : ι → Submodule ℝ E) :
    ∀ s : Finset ι, (V : Set E) ⊆ (⋃ j ∈ s, (W j : Set E)) → ∃ j ∈ s, V ≤ W j := by
  classical
  intro s; induction s using Finset.induction with
  | empty =>
    intro hsub
    have h0 : (0 : E) ∈ (⋃ j ∈ (∅ : Finset ι), (W j : Set E)) := hsub V.zero_mem
    simp at h0
  | @insert j₀ s _ ih =>
    intro hsub
    by_cases hVj₀ : V ≤ W j₀
    · exact ⟨j₀, Finset.mem_insert_self j₀ s, hVj₀⟩
    by_cases hVs : (V : Set E) ⊆ ⋃ j ∈ s, (W j : Set E)
    · rcases ih hVs with ⟨j, hjs, hVj⟩; exact ⟨j, Finset.mem_insert_of_mem hjs, hVj⟩
    exfalso
    rcases Set.not_subset.mp hVj₀ with ⟨x, hxV, hxnot⟩
    rcases Set.not_subset.mp hVs with ⟨y, hyV, hynot_u⟩
    have hynot : ∀ j ∈ s, y ∉ W j := fun j hjs hyj ↦ hynot_u (Set.mem_biUnion hjs hyj)
    have hyj₀ : y ∈ W j₀ := by
      have hmem := hsub hyV; simp only [Finset.mem_insert, Set.mem_iUnion] at hmem
      rcases hmem with ⟨j, rfl | hjs, hyj⟩
      · exact hyj
      · exact (hynot j hjs hyj).elim
    let c : Fin (s.card + 1) → ℝ := fun k ↦ (k : ℕ) + 1
    have hc_ne : ∀ k, c k ≠ 0 := fun k ↦ by positivity
    have hline_s : ∀ k : Fin (s.card + 1), ∃ j : s, y + c k • x ∈ W j := fun k ↦ by
      have hmem := hsub (V.add_mem hyV (V.smul_mem (c k) hxV))
      simp only [Finset.mem_insert, Set.mem_iUnion] at hmem
      rcases hmem with ⟨j, rfl | hjs, hkj⟩
      · exfalso
        have hcx : c k • x ∈ W j := by simpa using (W j).sub_mem hkj hyj₀
        exact hxnot (by simpa [smul_smul, inv_mul_cancel₀ (hc_ne k)] using
          (W j).smul_mem (c k)⁻¹ hcx)
      · exact ⟨⟨j, hjs⟩, hkj⟩
    choose f hf using hline_s
    obtain ⟨k₁, k₂, hk_ne, hfk⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt f (by simp : Fintype.card s < _)
    have hm₁ : y + c k₁ • x ∈ W (f k₁) := hf k₁
    have hm₂ : y + c k₂ • x ∈ W (f k₁) := hfk ▸ hf k₂
    have hdiff : (c k₁ - c k₂) • x ∈ W (f k₁) := by
      simpa [sub_smul] using (W (f k₁)).sub_mem hm₁ hm₂
    have hsub_ne : c k₁ - c k₂ ≠ 0 := fun h0 ↦
      hk_ne (Fin.ext (Nat.cast_injective (R := ℝ) (by dsimp [c] at h0; linarith)))
    have hxj : x ∈ W (f k₁) := by
      simpa [smul_smul, inv_mul_cancel₀ hsub_ne] using (W (f k₁)).smul_mem (c k₁ - c k₂)⁻¹ hdiff
    exact hynot (f k₁).1 (f k₁).2
      (by simpa using (W (f k₁)).sub_mem hm₁ ((W (f k₁)).smul_mem (c k₁) hxj))

private theorem finrank_hyperfaceSpan_add_one {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsLineFrame l) (i : Fin n) :
    Module.finrank ℝ (hyperfaceSpan l i) + 1 = n := by
  obtain ⟨v, hv⟩ := hl.exists_basis
  have hcompl : IsCompl (hyperfaceSpan l i) (l i) := by
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · ext x; simp only [Submodule.mem_inf, Submodule.mem_bot]; constructor
      · rintro ⟨hxH, hxl⟩
        rw [mem_hyperfaceSpan_basis_iff v hv i x] at hxH
        rcases Submodule.mem_span_singleton.mp (hv i ▸ hxl) with ⟨c, rfl⟩
        have hc : c = 0 := by simpa using hxH
        simp [hc]
      · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · rw [eq_top_iff, ← hl.iSup_eq_top]; refine iSup_le fun j ↦ ?_
      by_cases hj : j = i
      · subst hj; exact le_sup_right
      · exact (show l j ≤ hyperfaceSpan l i by
          rw [hyperfaceSpan_def]; exact le_iSup₂_of_le j hj le_rfl).trans le_sup_left
  have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
  rwa [hl.finrank_eq_one i, Module.finrank_fin_fun] at hsum

/-- Two irrational line frames in `Fin n → ℝ` generate the same multidimensional continued fraction
if and only if they differ by a permutation of indices. -/
theorem continuedFraction_eq_iff {n : ℕ} {l₁ l₂ : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl₁ : IsIrrationalFrame l₁) (hl₂ : IsIrrationalFrame l₂) :
    continuedFraction l₁ = continuedFraction l₂ ↔ ∃ σ : Equiv.Perm (Fin n), l₁ = l₂ ∘ σ := by
  refine ⟨fun hcf ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ continuedFraction_comp_perm l₂ σ⟩
  cases n with
  | zero => exact ⟨Equiv.refl (Fin 0), funext fun i ↦ Fin.elim0 i⟩
  | succ d =>
    have hlf₁ : IsLineFrame l₁ := (isIrrationalFrame_iff.mp hl₁).1
    have hlf₂ : IsLineFrame l₂ := (isIrrationalFrame_iff.mp hl₂).1
    have hcomp : ∀ y : Fin (d + 1) → ℝ,
        (∃ i, y ∈ hyperfaceSpan l₁ i) ↔ (∃ j, y ∈ hyperfaceSpan l₂ j) := fun y ↦ by
      rw [← not_iff_not]; push Not
      rw [← exists_pos_smul_mem_continuedFraction_iff hl₁ y,
        ← exists_pos_smul_mem_continuedFraction_iff hl₂ y, hcf]
    have hτ_ex : ∀ i : Fin (d + 1), ∃ j : Fin (d + 1),
        hyperfaceSpan l₁ i = hyperfaceSpan l₂ j := fun i ↦ by
      have hsub : ((hyperfaceSpan l₁ i : Submodule ℝ (Fin (d + 1) → ℝ)) : Set _) ⊆
          ⋃ j ∈ (Finset.univ : Finset (Fin (d + 1))), (hyperfaceSpan l₂ j : Set _) :=
        fun y hy ↦ let ⟨j, hj⟩ := (hcomp y).mp ⟨i, hy⟩; Set.mem_biUnion (Finset.mem_univ j) hj
      rcases exists_submodule_le_of_subset_biUnion _ _ Finset.univ hsub with ⟨j, _, hle⟩
      refine ⟨j, Submodule.eq_of_le_of_finrank_eq hle ?_⟩
      have h1 := finrank_hyperfaceSpan_add_one hlf₁ i
      have h2 := finrank_hyperfaceSpan_add_one hlf₂ j
      omega
    choose τ hτ using hτ_ex
    have hH₁_inj : Function.Injective (hyperfaceSpan l₁) := by
      obtain ⟨v, hv⟩ := hlf₁.exists_basis
      intro i₁ i₂ hEq; by_contra hne
      have hmem : v i₁ ∈ hyperfaceSpan l₁ i₂ := by
        rw [mem_hyperfaceSpan_basis_iff v hv i₂]; simp [hne]
      rw [← hEq, mem_hyperfaceSpan_basis_iff v hv i₁] at hmem; simp at hmem
    have hτ_inj : Function.Injective τ := fun i₁ i₂ hEq ↦
      hH₁_inj ((hτ i₁).trans ((congrArg (hyperfaceSpan l₂) hEq).trans (hτ i₂).symm))
    let σ : Equiv.Perm (Fin (d + 1)) :=
      Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
    have hσ : ∀ i, hyperfaceSpan l₁ i = hyperfaceSpan l₂ (σ i) := hτ
    refine ⟨σ, funext fun i ↦ ?_⟩
    rw [Function.comp_apply, ← iInf_hyperfaceSpan_ne_eq hlf₁ i,
      ← iInf_hyperfaceSpan_ne_eq hlf₂ (σ i)]
    ext y; simp only [Submodule.mem_iInf]
    refine ⟨fun h k hk ↦ ?_, fun h j hj ↦ ?_⟩
    · have hj : σ.symm k ≠ i := fun hji ↦ hk (by simp [← hji])
      have hyH := h (σ.symm k) hj
      rw [hσ] at hyH; simpa using hyH
    · rw [hσ j]; exact h (σ j) (σ.injective.ne hj)

/-! ### Reindexing and `GL_n(ℤ)`-conjugation equivariance -/

/-- Reindexing a frame by a permutation preserves `IsIrrationalFrame`. -/
theorem isIrrationalFrame_comp_perm {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsIrrationalFrame l) (π : Equiv.Perm (Fin n)) : IsIrrationalFrame (l ∘ π) := by
  rcases isIrrationalFrame_iff.mp hl with ⟨hlf, hirr⟩
  rcases isLineFrame_iff.mp hlf with ⟨hf, hs⟩
  refine isIrrationalFrame_iff.mpr
    ⟨isLineFrame_iff.mpr ⟨fun i ↦ hf (π i), (Equiv.iSup_comp π).trans hs⟩, fun i ↦ ?_⟩
  have hH : hyperfaceSpan (l ∘ π) i = hyperfaceSpan l (π i) := by
    rw [hyperfaceSpan_def, hyperfaceSpan_def]
    refine le_antisymm (iSup₂_le fun j hj ↦ le_iSup₂_of_le (π j) (π.injective.ne hj) le_rfl)
      (iSup₂_le fun k hk ↦ ?_)
    have hj : π.symm k ≠ i := fun h ↦ hk (by simp [← h])
    exact le_iSup₂_of_le (π.symm k) hj (by simp)
  rw [hH]; exact hirr (π i)

/-- Mapping an irrational frame by `X ∈ GL_n(ℤ)` preserves `IsIrrationalFrame`. -/
theorem isIrrationalFrame_map_glZ {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsIrrationalFrame l) (X : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsIrrationalFrame (fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i)) := by
  rcases isIrrationalFrame_iff.mp hl with ⟨hlf, hirr⟩
  rcases isLineFrame_iff.mp hlf with ⟨hf, hs⟩
  refine isIrrationalFrame_iff.mpr ⟨isLineFrame_iff.mpr ⟨fun i ↦
    ((glZLinearEquiv X).toLinearEquiv.finrank_map_eq (l i)).trans (hf i), ?_⟩, fun i ↦ ?_⟩
  · rw [← Submodule.map_iSup, hs, Submodule.map_top]; exact (glZLinearEquiv X).toLinearEquiv.range
  · have hH : hyperfaceSpan (fun j ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l j)) i =
        Submodule.map (glZLinearEquiv X).toLinearMap (hyperfaceSpan l i) := by
      rw [hyperfaceSpan_def, hyperfaceSpan_def, Submodule.map_iSup]
      exact iSup_congr fun j ↦ (Submodule.map_iSup _ _).symm
    rw [hH]; ext y
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Submodule.mem_map, Set.mem_singleton_iff]
    refine ⟨?_, fun hy ↦ hy ▸ ⟨⟨0, Submodule.zero_mem _, map_zero _⟩, zero_mem_integerLattice⟩⟩
    rintro ⟨⟨x, hxH, rfl⟩, hyZ⟩
    have hxZ : x ∈ integerLattice (Fin n) := by
      have himg : glZLinearEquiv X⁻¹ (glZLinearEquiv X x) ∈ integerLattice (Fin n) := by
        rw [← glZLinearEquiv_image_integerLattice X⁻¹]; exact ⟨_, hyZ, rfl⟩
      rwa [← glZLinearEquiv_symm, ContinuousLinearEquiv.symm_apply_apply] at himg
    have hx0 : x = 0 := by
      have hm : x ∈ (hyperfaceSpan l i : Set (Fin n → ℝ)) ∩ integerLattice (Fin n) := ⟨hxH, hxZ⟩
      rwa [hirr i, Set.mem_singleton_iff] at hm
    simp [hx0]

/-- Reindexing `l` by `π` leaves `symZ` unchanged. -/
theorem mem_symZ_comp_perm_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (π : Equiv.Perm (Fin n)) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    G ∈ symZ (l ∘ π) ↔ G ∈ symZ l := by
  simp [mem_symZ_iff, continuedFraction_comp_perm]

/-- Under reindexing `l ↦ l ∘ π`, `symPerm` conjugates by `π`. -/
theorem symPerm_comp_perm {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsIrrationalFrame l) {G : Matrix.GeneralLinearGroup (Fin n) ℤ} (hG : G ∈ symZ l)
    (π : Equiv.Perm (Fin n)) :
    symPerm (l ∘ π) G = π⁻¹ * symPerm l G * π := by
  have hlf' : IsLineFrame (l ∘ π) := (isIrrationalFrame_iff.mp (isIrrationalFrame_comp_perm hl π)).1
  refine symPerm_eq_of_map_eq hlf' fun i ↦ ?_
  simp [Function.comp_apply, Equiv.Perm.mul_apply, map_line_eq_symPerm hl hG (π i)]

/-- `X * G * X⁻¹` belongs to `symZ` of the `X`-mapped frame iff `G ∈ symZ l`. -/
theorem mem_symZ_map_glZ_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (X G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    X * G * X⁻¹ ∈ symZ (fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i)) ↔
      G ∈ symZ l := by
  rw [mem_symZ_iff, mem_symZ_iff, ← glZLinearEquiv_image_continuedFraction X l]
  have hcomp : glZLinearEquiv (X * G * X⁻¹) '' (glZLinearEquiv X '' continuedFraction l) =
      glZLinearEquiv X '' (glZLinearEquiv G '' continuedFraction l) := by
    rw [← Set.image_comp, ← Set.image_comp]; congr 1; funext x
    change glZLinearEquiv (X * G * X⁻¹) (glZLinearEquiv X x) =
      glZLinearEquiv X (glZLinearEquiv G x)
    rw [glZLinearEquiv_mul, glZLinearEquiv_mul, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.trans_apply, ← glZLinearEquiv_symm,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [hcomp]
  exact ⟨fun h ↦ Set.image_injective.mpr (glZLinearEquiv X).injective h,
    fun h ↦ congrArg (glZLinearEquiv X '' ·) h⟩

/-- `symPerm` is invariant under simultaneous `GL_n(ℤ)` action on `(l, G)`. -/
theorem symPerm_map_glZ {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsIrrationalFrame l) (X : Matrix.GeneralLinearGroup (Fin n) ℤ)
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} (hG : G ∈ symZ l) :
    symPerm (fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i)) (X * G * X⁻¹) =
      symPerm l G := by
  have hlf' : IsLineFrame (fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i)) :=
    (isIrrationalFrame_iff.mp (isIrrationalFrame_map_glZ hl X)).1
  refine symPerm_eq_of_map_eq hlf' fun i ↦ ?_
  rw [← Submodule.map_comp]
  have hlin : (glZLinearEquiv (X * G * X⁻¹)).toLinearMap.comp (glZLinearEquiv X).toLinearMap =
      (glZLinearEquiv X).toLinearMap.comp (glZLinearEquiv G).toLinearMap :=
    LinearMap.ext fun x ↦ by
      change glZLinearEquiv (X * G * X⁻¹) (glZLinearEquiv X x) =
        glZLinearEquiv X (glZLinearEquiv G x)
      rw [glZLinearEquiv_mul, glZLinearEquiv_mul, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.trans_apply, ← glZLinearEquiv_symm,
        ContinuousLinearEquiv.symm_apply_apply]
  rw [hlin, Submodule.map_comp, map_line_eq_symPerm hl hG i]

/-! ### Fixed-point-freeness of palindromic symmetries of algebraic continued fractions -/

/-- If an integer symmetry `G ∈ symZ l` of an algebraic continued fraction fixes a single index
`i`, then `symPerm l G = 1` (`G` is a Dirichlet symmetry). -/
theorem symPerm_eq_one_of_apply_eq {d : ℕ} {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)}
    (hl : IsAlgebraicCF l) {G : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ} (hG : G ∈ symZ l)
    {i : Fin (d + 1)} (hi : symPerm l G i = i) : symPerm l G = 1 := by
  let π : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 i
  let l' : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ) := l ∘ π
  have hl' : IsAlgebraicCF l' := hl.comp_perm π
  have hG' : G ∈ symZ l' := (mem_symZ_comp_perm_iff π G).mpr hG
  have hfix0 : symPerm l' G 0 = 0 := by
    rw [symPerm_comp_perm hl.isIrrationalFrame hG π]
    change (Equiv.swap 0 i) (symPerm l G ((Equiv.swap 0 i) 0)) = 0
    simp [hi]
  obtain ⟨α, hl'0, _⟩ := hl'.existsUnique_cons_one 0
  set K : IntermediateField ℚ ℝ := adjoin ℚ (Set.range α)
  have hfe := hl'.exists_field_embeddings hl'0
  dsimp only at hfe
  rcases hfe with ⟨_, _, _, _, σ, _, _, hl'_lines⟩
  have hmap0 := map_line_eq_symPerm hl'.isIrrationalFrame hG' 0
  rw [hfix0, hl'0] at hmap0
  have hmem0 : glZLinearEquiv G (Fin.cons 1 α) ∈ ℝ ∙ Fin.cons 1 α := by
    rw [← hmap0]; exact ⟨Fin.cons 1 α, Submodule.mem_span_singleton_self _, rfl⟩
  rcases Submodule.mem_span_singleton.mp hmem0 with ⟨μ, hμ_eq⟩
  have hGb : glZLinearEquiv G (Fin.cons 1 α) = μ • Fin.cons 1 α := hμ_eq.symm
  let bK : Fin (d + 1) → K :=
    Fin.cons (1 : K) (fun j ↦ ⟨α j, subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩⟩)
  have hbK_val : ∀ k, (bK k : ℝ) = (Fin.cons 1 α : Fin (d + 1) → ℝ) k := fun k ↦
    Fin.cases rfl (fun _ ↦ rfl) k
  have hμK : μ ∈ K := by
    have h0 : ∑ k : Fin (d + 1), (G.1 0 k : ℝ) * (Fin.cons 1 α : Fin (d + 1) → ℝ) k = μ := by
      simpa [glZLinearEquiv_apply, mulVec, dotProduct] using congrFun hGb 0
    rw [← h0]; exact K.sum_mem fun k _ ↦ K.mul_mem (K.intCast_mem _) (hbK_val k ▸ (bK k).2)
  have hmul_K : ∀ r : Fin (d + 1), ∑ k, (G.1 r k : K) * bK k = ⟨μ, hμK⟩ * bK r := fun r ↦
    Subtype.ext <| by
      simpa [hbK_val, glZLinearEquiv_apply, mulVec, dotProduct] using congrFun hGb r
  have hperm1 : symPerm l' G = 1 := by
    refine symPerm_eq_of_map_eq (isIrrationalFrame_iff.mp hl'.isIrrationalFrame).1 fun m ↦ ?_
    let vm : Fin (d + 1) → ℝ := Fin.cons 1
      (fun j ↦ σ m ⟨α j, subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩⟩)
    have hvm_eq : ∀ k, vm k = σ m (bK k) := fun k ↦
      Fin.cases (by simp [vm, bK]) (fun _ ↦ rfl) k
    have hGvm : glZLinearEquiv G vm = σ m ⟨μ, hμK⟩ • vm := by
      ext r; simpa [glZLinearEquiv_apply, mulVec, dotProduct, hvm_eq, map_sum, map_mul]
        using congrArg (σ m) (hmul_K r)
    have hunit : IsUnit (σ m ⟨μ, hμK⟩) := by
      refine IsUnit.mk0 _ fun h0 ↦ ?_
      have hvm0 : vm ≠ 0 :=
        fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [vm] using (congrFun h 0).symm)
      exact hvm0 ((glZLinearEquiv G).injective (by rw [hGvm, h0, zero_smul, map_zero]))
    rw [Equiv.Perm.one_apply, hl'_lines m]
    exact (Submodule.map_span _ _).trans <| by
      rw [Set.image_singleton]
      change ℝ ∙ glZLinearEquiv G vm = ℝ ∙ vm
      rw [hGvm, Submodule.span_singleton_smul_eq hunit]
  have hconj := symPerm_comp_perm hl.isIrrationalFrame hG π
  rw [hperm1] at hconj
  calc symPerm l G = π * (π⁻¹ * symPerm l G * π) * π⁻¹ := by group
    _ = 1 := by rw [← hconj]; group

/-- Every palindromic symmetry of an algebraic continued fraction acts without fixed points on the
frame indices. -/
theorem IsPalindromicSymmetry.symPerm_ne_self {d : ℕ}
    {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ} (hG : IsPalindromicSymmetry l G)
    (i : Fin (d + 1)) : symPerm l G i ≠ i := by
  rcases isPalindromicSymmetry_iff.mp hG with ⟨hGs, hne1⟩
  exact fun hfix ↦ hne1 (symPerm_eq_one_of_apply_eq hl hGs hfix)

/-! ### Characterizations and invariance of proper symmetries -/

/-- A palindromic symmetry `G` of an algebraic continued fraction `CF(l)` is proper if and only if
`G` fixes a vector avoiding all hyperface spans of `l`. -/
theorem isProperSymmetry_iff_exists_fixed_notMem {d : ℕ}
    {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ} (hG : IsPalindromicSymmetry l G) :
    IsProperSymmetry l G ↔
      ∃ x : Fin (d + 1) → ℝ, (∀ i, x ∉ hyperfaceSpan l i) ∧ glZLinearEquiv G x = x := by
  have hirr := hl.isIrrationalFrame
  have hlf : IsLineFrame l := (isIrrationalFrame_iff.mp hirr).1
  rw [isProperSymmetry_def]
  refine ⟨fun ⟨_, C, hC, x, hxS, hxG⟩ ↦ ?_, fun ⟨x, hxnot, hxG⟩ ↦ ⟨hG, ?_⟩⟩
  · have hxint : x ∈ interior C :=
      kleinSail_subset_interior (hirr.isIrrationalCone_of_mem hC) hxS
    have hxU : x ∈ ⋃ C' ∈ simplicialCones l, interior C' := Set.mem_biUnion hC hxint
    rw [iUnion_interior_simplicialCones hlf] at hxU
    exact ⟨x, hxU, hxG⟩
  · have hxU : x ∈ ⋃ C ∈ simplicialCones l, interior C := by
      rw [iUnion_interior_simplicialCones hlf]; exact hxnot
    rcases Set.mem_iUnion₂.mp hxU with ⟨C, hC, hxint⟩
    obtain ⟨r, _, hrx⟩ := exists_pos_smul_mem_kleinSail (hirr.isIrrationalCone_of_mem hC) hxint
    exact ⟨C, hC, r • x, hrx, by rw [map_smul, hxG]⟩

private theorem exists_int_fixed_of_det_sub_one_eq_zero {d : ℕ}
    {G : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ}
    (hdet : (G.1.map (Int.castRingHom ℚ) - 1).det = 0) :
    ∃ z : Fin (d + 1) → ℤ, z ≠ 0 ∧ G.1 *ᵥ z = z := by
  obtain ⟨q, hq0, hmulQ⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  let denProd : ℕ := ∏ j : Fin (d + 1), (q j).den
  have hD_pos : 0 < denProd := Finset.prod_pos fun j _ ↦ (q j).den_pos
  have hDq_int : ∀ i : Fin (d + 1), ∃ m : ℤ, (m : ℚ) = (denProd : ℚ) * q i := fun i ↦ by
    rcases Finset.dvd_prod_of_mem (fun j : Fin (d + 1) ↦ (q j).den) (Finset.mem_univ i) with
      ⟨s, hs⟩
    have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_pos.ne'
    refine ⟨(s : ℤ) * (q i).num, ?_⟩
    change (((s : ℤ) * (q i).num : ℤ) : ℚ) = ((∏ j : Fin (d + 1), (q j).den : ℕ) : ℚ) * q i
    rw [hs]; push_cast
    calc (s : ℚ) * ((q i).num : ℚ)
        = (s : ℚ) * (((q i).den : ℚ) * ((q i).num / (q i).den)) := by
          rw [mul_div_cancel₀ _ hden_ne]
      _ = ((q i).den : ℚ) * (s : ℚ) * q i := by rw [Rat.num_div_den]; ring
  choose z hz using hDq_int
  refine ⟨z, fun h0 ↦ ?_, ?_⟩
  · rcases Function.ne_iff.mp hq0 with ⟨i₀, hi₀⟩
    have hzi : ((z i₀ : ℤ) : ℚ) = 0 := by simp [h0]
    rw [hz i₀, mul_eq_zero] at hzi
    exact hi₀ (hzi.resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne'))
  · have hqG : G.1.map (Int.castRingHom ℚ) *ᵥ q = q :=
      sub_eq_zero.mp (by rwa [sub_mulVec, one_mulVec] at hmulQ)
    have hGq : G.1.map (Int.castRingHom ℚ) *ᵥ (fun i ↦ (z i : ℚ)) = fun i ↦ (z i : ℚ) := by
      rw [show (fun i ↦ (z i : ℚ)) = (denProd : ℚ) • q from funext hz, mulVec_smul, hqG]
    ext r; apply Int.cast_injective (α := ℚ)
    simpa [mulVec, dotProduct] using congrFun hGq r

/-- A palindromic symmetry `G` of an algebraic continued fraction `CF(l)` is proper if and only if
`G` fixes a nonzero integer vector in `ℤ^{d+1}`. -/
theorem isProperSymmetry_iff_exists_int_fixed {d : ℕ}
    {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ} (hG : IsPalindromicSymmetry l G) :
    IsProperSymmetry l G ↔ ∃ z : Fin (d + 1) → ℤ, z ≠ 0 ∧ G.1 *ᵥ z = z := by
  rw [isProperSymmetry_iff_exists_fixed_notMem hl hG]
  refine ⟨fun ⟨x, hxnot, hxG⟩ ↦ ?_, fun ⟨z, hz0, hzG⟩ ↦ ?_⟩
  · have hx0 : x ≠ 0 := fun h0 ↦ hxnot 0 (h0 ▸ Submodule.zero_mem _)
    have hmulR : (G.1.map (Int.castRingHom ℝ) - 1) *ᵥ x = 0 := by
      rw [sub_mulVec, one_mulVec, sub_eq_zero]
      simpa [glZLinearEquiv_apply] using hxG
    have hdetR : (G.1.map (Int.castRingHom ℝ) - 1).det = 0 :=
      exists_mulVec_eq_zero_iff.mp ⟨x, hx0, hmulR⟩
    have hmapQR : ((G.1.map (Int.castRingHom ℚ) - 1).map (algebraMap ℚ ℝ)).det = 0 := by
      have hmat : (G.1.map (Int.castRingHom ℚ) - 1).map (algebraMap ℚ ℝ) =
          G.1.map (Int.castRingHom ℝ) - 1 := by
        ext r c; simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub,
          Int.coe_castRingHom, eq_ratCast, Rat.cast_intCast]
        split_ifs <;> simp
      rwa [hmat]
    rw [← RingHom.mapMatrix_apply, ← (algebraMap ℚ ℝ).map_det, map_eq_zero] at hmapQR
    exact exists_int_fixed_of_det_sub_one_eq_zero hmapQR
  · let x : Fin (d + 1) → ℝ := fun i ↦ (z i : ℝ)
    have hx_ne : x ≠ 0 := fun h0 ↦ hz0 (funext fun i ↦
      Int.cast_injective (α := ℝ) (by simpa [x] using congrFun h0 i))
    have hxnot : ∀ i, x ∉ hyperfaceSpan l i := fun i hxi ↦ by
      have hm : x ∈ (hyperfaceSpan l i : Set _) ∩ integerLattice (Fin (d + 1)) :=
        ⟨hxi, intCast_mem_integerLattice z⟩
      rw [(isIrrationalFrame_iff.mp hl.isIrrationalFrame).2 i, Set.mem_singleton_iff] at hm
      exact hx_ne hm
    refine ⟨x, hxnot, ?_⟩
    ext r
    have hzr := congrArg (Int.cast : ℤ → ℝ) (congrFun hzG r)
    simpa [x, glZLinearEquiv_apply, mulVec, dotProduct] using hzr

/-- Determinant characterization of proper symmetries among palindromic symmetries of an algebraic
continued fraction. -/
theorem isProperSymmetry_iff_det_sub_one_eq_zero {d : ℕ}
    {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ} (hG : IsPalindromicSymmetry l G) :
    IsProperSymmetry l G ↔ (G.1.map (Int.castRingHom ℚ) - 1).det = 0 := by
  rw [isProperSymmetry_iff_exists_int_fixed hl hG]
  refine ⟨fun ⟨z, hz0, hzG⟩ ↦ exists_mulVec_eq_zero_iff.mp ⟨fun i ↦ (z i : ℚ), ?_, ?_⟩,
    exists_int_fixed_of_det_sub_one_eq_zero⟩
  · intro h0
    refine hz0 (funext fun i ↦ Int.cast_injective (α := ℚ) ?_)
    simpa using congrFun h0 i
  · rw [sub_mulVec, one_mulVec, sub_eq_zero]; ext r
    simpa [mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (congrFun hzG r)

/-- Reindexing `l` by `π` preserves `IsPalindromicSymmetry`. -/
theorem isPalindromicSymmetry_comp_perm_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsIrrationalFrame l) (π : Equiv.Perm (Fin n))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsPalindromicSymmetry (l ∘ π) G ↔ IsPalindromicSymmetry l G := by
  rw [isPalindromicSymmetry_iff, isPalindromicSymmetry_iff, mem_symZ_comp_perm_iff]
  refine and_congr_right fun hG ↦ ?_
  rw [symPerm_comp_perm hl hG π]
  refine ⟨fun hne h1 ↦ hne (by rw [h1]; group), fun hne h1 ↦ hne ?_⟩
  calc symPerm l G = π * (π⁻¹ * symPerm l G * π) * π⁻¹ := by group
    _ = 1 := by rw [h1]; group

/-- Reindexing `l` by `π` preserves `IsCyclicSymmetry`. -/
theorem isCyclicSymmetry_comp_perm_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsIrrationalFrame l) (π : Equiv.Perm (Fin n))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsCyclicSymmetry (l ∘ π) G ↔ IsCyclicSymmetry l G := by
  rw [isCyclicSymmetry_iff, isCyclicSymmetry_iff, mem_symZ_comp_perm_iff]
  refine and_congr_right fun hG ↦ ?_
  have hconj : symPerm (l ∘ π) G = π⁻¹ * symPerm l G * (π⁻¹)⁻¹ := by
    simpa using symPerm_comp_perm hl hG π
  rw [hconj, Equiv.Perm.card_support_conj]
  refine and_congr_left fun _ ↦ ⟨fun hc ↦ ?_, fun hc ↦ hc.conj⟩
  have hc' : (π * (π⁻¹ * symPerm l G * (π⁻¹)⁻¹) * π⁻¹).IsCycle := hc.conj
  simpa [mul_assoc] using hc'

/-- Reindexing `l` by `π` preserves `IsProperSymmetry`. -/
theorem isProperSymmetry_comp_perm_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsIrrationalFrame l) (π : Equiv.Perm (Fin n))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsProperSymmetry (l ∘ π) G ↔ IsProperSymmetry l G := by
  have hcone_perm : ∀ (τ : Equiv.Perm (Fin n)) (v : Fin n → (Fin n → ℝ)),
      coneOfRays (fun i ↦ v (τ i)) = coneOfRays v := fun τ v ↦ by
    ext x; simp only [coneOfRays_def, Set.mem_ofPred_eq]
    exact ⟨fun ⟨c, hc, hx⟩ ↦ ⟨fun k ↦ c (τ.symm k), fun k ↦ hc (τ.symm k),
        hx.trans ((Equiv.sum_comp τ.symm (fun i ↦ c i • v (τ i))).symm.trans (by simp))⟩,
      fun ⟨c, hc, hx⟩ ↦ ⟨fun i ↦ c (τ i), fun i ↦ hc (τ i),
        hx.trans (Equiv.sum_comp τ (fun k ↦ c k • v k)).symm⟩⟩
  have hcones : simplicialCones (l ∘ π) = simplicialCones l := by
    ext C; simp only [simplicialCones_def, Set.mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun ⟨v, hv, hC⟩ ↦ ⟨fun k ↦ v (π.symm k),
        fun k ↦ ⟨(hv (π.symm k)).1, by simpa using (hv (π.symm k)).2⟩,
        hC.trans (hcone_perm π.symm v).symm⟩,
      fun ⟨v, hv, hC⟩ ↦ ⟨fun i ↦ v (π i), fun i ↦ ⟨(hv (π i)).1, (hv (π i)).2⟩,
        hC.trans (hcone_perm π v).symm⟩⟩
  rw [isProperSymmetry_def, isProperSymmetry_def, isPalindromicSymmetry_comp_perm_iff hl π G,
    hcones]

/-- Reindexing `l` by `π` preserves `IsProperCyclicSymmetry`. -/
theorem isProperCyclicSymmetry_comp_perm_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsIrrationalFrame l) (π : Equiv.Perm (Fin n))
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsProperCyclicSymmetry (l ∘ π) G ↔ IsProperCyclicSymmetry l G := by
  rw [isProperCyclicSymmetry_iff, isProperCyclicSymmetry_iff,
    isProperSymmetry_comp_perm_iff hl π G, isCyclicSymmetry_comp_perm_iff hl π G]

/-- `GL_n(ℤ)` conjugation preserves `IsPalindromicSymmetry`. -/
theorem isPalindromicSymmetry_map_glZ_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsIrrationalFrame l) (X G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsPalindromicSymmetry (fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i))
      (X * G * X⁻¹) ↔ IsPalindromicSymmetry l G := by
  rw [isPalindromicSymmetry_iff, isPalindromicSymmetry_iff, mem_symZ_map_glZ_iff X G]
  exact and_congr_right fun hG ↦ by rw [symPerm_map_glZ hl X hG]

/-- `GL_n(ℤ)` conjugation preserves `IsCyclicSymmetry`. -/
theorem isCyclicSymmetry_map_glZ_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsIrrationalFrame l) (X G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsCyclicSymmetry (fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i))
      (X * G * X⁻¹) ↔ IsCyclicSymmetry l G := by
  rw [isCyclicSymmetry_iff, isCyclicSymmetry_iff, mem_symZ_map_glZ_iff X G]
  exact and_congr_right fun hG ↦ by rw [symPerm_map_glZ hl X hG]

/-- `GL_{d+1}(ℤ)` conjugation preserves `IsProperSymmetry` on algebraic continued fractions. -/
theorem isProperSymmetry_map_glZ_iff {d : ℕ} {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)}
    (hl : IsAlgebraicCF l) (X G : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ) :
    IsProperSymmetry (fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i))
      (X * G * X⁻¹) ↔ IsProperSymmetry l G := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpal : IsPalindromicSymmetry l G :=
      (isPalindromicSymmetry_map_glZ_iff hl.isIrrationalFrame X G).mp
        ((isProperSymmetry_def _ _).mp h).1
    obtain ⟨z, hz0, hzG⟩ :=
      (isProperSymmetry_iff_exists_int_fixed (hl.map_glZ X)
        ((isProperSymmetry_def _ _).mp h).1).mp h
    refine (isProperSymmetry_iff_exists_int_fixed hl hpal).mpr ⟨(X⁻¹).1 *ᵥ z, ?_, ?_⟩
    · intro h0
      have hz' : z = X.1 *ᵥ ((X⁻¹).1 *ᵥ z) := by
        rw [mulVec_mulVec, show X.1 * (X⁻¹).1 = 1 from Units.mul_inv X, one_mulVec]
      exact hz0 (by rw [hz', h0, mulVec_zero])
    · have h1 : (X⁻¹).1 *ᵥ ((X * G * X⁻¹).1 *ᵥ z) = (X⁻¹).1 *ᵥ z := congrArg _ hzG
      rwa [mulVec_mulVec, show (X⁻¹).1 * (X * G * X⁻¹).1 = G.1 * (X⁻¹).1 by
        change (X⁻¹).1 * (X.1 * G.1 * (X⁻¹).1) = G.1 * (X⁻¹).1
        rw [← Matrix.mul_assoc (X⁻¹).1 (X.1 * G.1), ← Matrix.mul_assoc (X⁻¹).1 X.1,
          show (X⁻¹).1 * X.1 = 1 from Units.inv_mul X, Matrix.one_mul], ← mulVec_mulVec] at h1
  · have hpal' : IsPalindromicSymmetry
        (fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i)) (X * G * X⁻¹) :=
      (isPalindromicSymmetry_map_glZ_iff hl.isIrrationalFrame X G).mpr
        ((isProperSymmetry_def _ _).mp h).1
    obtain ⟨z, hz0, hzG⟩ :=
      (isProperSymmetry_iff_exists_int_fixed hl ((isProperSymmetry_def _ _).mp h).1).mp h
    refine (isProperSymmetry_iff_exists_int_fixed (hl.map_glZ X) hpal').mpr ⟨X.1 *ᵥ z, ?_, ?_⟩
    · intro h0
      have hz' : z = (X⁻¹).1 *ᵥ (X.1 *ᵥ z) := by
        rw [mulVec_mulVec, show (X⁻¹).1 * X.1 = 1 from Units.inv_mul X, one_mulVec]
      exact hz0 (by rw [hz', h0, mulVec_zero])
    · calc (X * G * X⁻¹).1 *ᵥ (X.1 *ᵥ z)
          = (X.1 * G.1 * ((X⁻¹).1 * X.1)) *ᵥ z := by
            rw [mulVec_mulVec]; simp only [Units.val_mul, Matrix.mul_assoc]
        _ = X.1 *ᵥ z := by
            rw [show (X⁻¹).1 * X.1 = 1 from Units.inv_mul X, Matrix.mul_one, ← mulVec_mulVec, hzG]

/-- `GL_{d+1}(ℤ)` conjugation preserves `IsProperCyclicSymmetry` on algebraic continued fractions.
-/
theorem isProperCyclicSymmetry_map_glZ_iff {d : ℕ}
    {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)} (hl : IsAlgebraicCF l)
    (X G : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ) :
    IsProperCyclicSymmetry (fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i))
      (X * G * X⁻¹) ↔ IsProperCyclicSymmetry l G := by
  rw [isProperCyclicSymmetry_iff, isProperCyclicSymmetry_iff, isProperSymmetry_map_glZ_iff hl X G,
    isCyclicSymmetry_map_glZ_iff hl.isIrrationalFrame X G]

end Papers.arxiv_2212_04758
