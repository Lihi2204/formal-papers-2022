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

public import Papers.arxiv_2212_04758.ModelClasses
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_04758.AlgebraicEigenbasis
import Papers.arxiv_2212_04758.ProperSubspaces
import Papers.arxiv_2212_04758.SymmetryAction

/-!
# Model Order-Two Proper Symmetry Matrices and Algebraic Orbit Classes

This module formalizes the characterization of the ten model algebraic continued-fraction classes
`\widetilde{\mathbf{CF}}_1` through `\widetilde{\mathbf{CF}}_{10}` by the order-two proper symmetry
operators `\widetilde{G}_1` through `\widetilde{G}_{10}`, together with the equivalence between the
algebraic coordinate conditions on `ℚ(α, β, γ)` and membership in the `GL_4(ℤ)`-orbit classes
`\overline{\widetilde{\mathbf{CF}}_i}`, for I. A. Tlyustangelov, *On symmetries of 3-dimensional
algebraic continued fractions* (`arXiv:2212.04758v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04758.mem_tildeCFClass_iff_properSymmetry_tildeG`
* `Papers.arxiv_2212_04758.theorem3Condition_iff_mem_orbitTildeCFClass`

## Source correspondence

* `main.tex` (`arXiv:2212.04758v1`):
  Section 5 Lemma 9 (, lines 2395–3136) and Section 6 Lemma 11
  (, lines 3846–3856).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_04758

open KleinPolyhedron Matrix IntermediateField

/-! ### Helper lemmas on 4-vectors, field embeddings, and `tildeG` equivariance -/

private lemma range_vec3_eq (α β γ : ℝ) :
    Set.range (![α, β, γ] : Fin 3 → ℝ) = ({α, β, γ} : Set ℝ) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ by subst hj; fin_cases j <;> simp,
    fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

private lemma cons_one_vec3_eq (α β γ : ℝ) :
    (Fin.cons (1 : ℝ) (![α, β, γ] : Fin 3 → ℝ) : Fin 4 → ℝ) = ![1, α, β, γ] := by
  ext k; fin_cases k <;> rfl

private lemma exists_field_embeddings_vec4
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β, γ]) :
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℝ)
    ∃ (_ : NumberField K), NumberField.IsTotallyReal K ∧
      LinearIndependent ℚ (![1, α, β, γ] : Fin 4 → ℝ) ∧
      Submodule.span ℚ (Set.range (![1, α, β, γ] : Fin 4 → ℝ)) = K.toSubmodule ∧
      ∃ σ : Fin 4 → (K →+* ℝ), Function.Bijective σ ∧ σ 0 = K.val.toRingHom ∧
        ∀ k : Fin 4, l k = ℝ ∙ ![1,
          σ k ⟨α, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩,
          σ k ⟨β, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩,
          σ k ⟨γ, IntermediateField.subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩] := by
  dsimp only
  have hl0' : l 0 = ℝ ∙ Fin.cons (1 : ℝ) (![α, β, γ] : Fin 3 → ℝ) := by
    rwa [cons_one_vec3_eq]
  have hfe := hl.exists_field_embeddings hl0'
  dsimp only at hfe
  rcases hfe with ⟨hNF, hTR, hli, hspan, σ, hbij, hσ0, hlines⟩
  rw [cons_one_vec3_eq] at hli hspan
  let K₀ := adjoin ℚ (Set.range (![α, β, γ] : Fin 3 → ℝ))
  let K := adjoin ℚ ({α, β, γ} : Set ℝ)
  let e : K₀ ≃ₐ[ℚ] K := IntermediateField.equivOfEq (congrArg (adjoin ℚ) (range_vec3_eq α β γ))
  have hFD : FiniteDimensional ℚ K := LinearEquiv.finiteDimensional e.toLinearEquiv
  have hNF' : NumberField K := NumberField.of_module_finite ℚ K
  have hTR' : NumberField.IsTotallyReal K :=
    (NumberField.isTotallyReal_iff_ofRingEquiv e.toRingEquiv).mp hTR
  let g : (K₀ →+* ℝ) → (K →+* ℝ) := fun φ ↦ φ.comp e.symm.toAlgHom.toRingHom
  have hg : Function.Bijective g :=
    ⟨fun φ₁ φ₂ h ↦ RingHom.ext fun y ↦ by simpa [g] using RingHom.congr_fun h (e y),
      fun ψ ↦ ⟨ψ.comp e.toAlgHom.toRingHom, RingHom.ext fun x ↦ by simp [g]⟩⟩
  refine ⟨hNF', hTR', hli, by simpa [range_vec3_eq α β γ] using hspan,
    fun k ↦ g (σ k), hg.comp hbij, ?_, fun k ↦ ?_⟩
  · ext x; change σ 0 (e.symm x) = (x : ℝ); rw [hσ0]; rfl
  · refine (hlines k).trans (congrArg (ℝ ∙ ·) ?_)
    ext c; fin_cases c <;> rfl

private lemma glZLinearEquiv_map_ringHom {K : Type*} [CommRing K] (φ : K →+* ℝ)
    (G : Matrix.GeneralLinearGroup (Fin 4) ℤ) (v : Fin 4 → K) :
    glZLinearEquiv G (fun c ↦ φ (v c)) = fun r ↦ φ (∑ c, (G.1 r c : K) * v c) := by
  ext r; simp [glZLinearEquiv_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]

private lemma map_rat_affine {K : IntermediateField ℚ ℝ} (φ : K →+* ℝ) (x y z : K)
    {q₀ q₁ q₂ q₃ : ℚ} (h : (q₃ : ℝ) * z = q₀ + q₁ * x + q₂ * y) :
    (q₃ : ℝ) * φ z = q₀ + q₁ * φ x + q₂ * φ y := by
  have hK : (q₃ : K) * z = q₀ + q₁ * x + q₂ * y := Subtype.ext <| by
    simpa [IntermediateField.coe_add, IntermediateField.coe_mul, map_ratCast] using h
  simpa [map_ratCast] using congrArg φ hK

private lemma map_tildeGamma {K : IntermediateField ℚ ℝ} (φ : K →+* ℝ) (i : Fin 10)
    (x y z : K) (hz : (z : ℝ) = tildeGamma i (x : ℝ) (y : ℝ)) :
    φ z = tildeGamma i (φ x) (φ y) := by
  rw [tildeGamma_def] at hz ⊢
  fin_cases i <;> dsimp at hz ⊢
  · exact congrArg φ (Subtype.ext hz)
  · exact congrArg φ (Subtype.ext hz)
  · exact congrArg φ (Subtype.ext hz)
  · have h := map_rat_affine φ x y z (q₀ := 0) (q₁ := 1) (q₂ := 1) (q₃ := 2)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y z (q₀ := 0) (q₁ := 1) (q₂ := 1) (q₃ := 2)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y z (q₀ := 1) (q₁ := 1) (q₂ := 1) (q₃ := 2)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y z (q₀ := 1) (q₁ := 1) (q₂ := 1) (q₃ := 2)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y z (q₀ := 0) (q₁ := 1) (q₂ := 1) (q₃ := 2)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y z (q₀ := 0) (q₁ := 1) (q₂ := 1) (q₃ := 2)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y z (q₀ := 0) (q₁ := -1) (q₂ := 1) (q₃ := 4)
      (by push_cast; linarith)
    push_cast at h; linarith

private lemma map_tildePsiSum {K : IntermediateField ℚ ℝ} (φ : K →+* ℝ) (i : Fin 10)
    (x y s : K) (hs : (s : ℝ) = tildePsiSum i (x : ℝ) (y : ℝ)) :
    φ s = tildePsiSum i (φ x) (φ y) := by
  rw [tildePsiSum_def] at hs ⊢
  fin_cases i <;> dsimp at hs ⊢
  · have h := map_rat_affine φ x y s (q₀ := 0) (q₁ := -1) (q₂ := -1) (q₃ := 1)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y s (q₀ := 1) (q₁ := -1) (q₂ := -1) (q₃ := 1)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y s (q₀ := 2) (q₁ := -1) (q₂ := -1) (q₃ := 1)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y s (q₀ := 0) (q₁ := -1) (q₂ := -1) (q₃ := 1)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y s (q₀ := 2) (q₁ := -1) (q₂ := -1) (q₃ := 1)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y s (q₀ := 0) (q₁ := -1) (q₂ := -1) (q₃ := 1)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y s (q₀ := 2) (q₁ := -1) (q₂ := -1) (q₃ := 1)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y s (q₀ := 2) (q₁ := -1) (q₂ := -1) (q₃ := 2)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y s (q₀ := 4) (q₁ := -1) (q₂ := -1) (q₃ := 2)
      (by push_cast; linarith)
    push_cast at h; linarith
  · have h := map_rat_affine φ x y s (q₀ := 4) (q₁ := -1) (q₂ := -1) (q₃ := 2)
      (by push_cast; linarith)
    push_cast at h; linarith

private lemma tildeG_apply_zero (i : Fin 10) (v : Fin 4 → ℝ) :
    glZLinearEquiv (tildeG i) v 0 = v 0 := by
  fin_cases i <;>
    simp [tildeG_val, tildeGMatrix_def, glZLinearEquiv_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]

private lemma tildeG_vec_eval (i : Fin 10) (α β γ : ℝ) :
    glZLinearEquiv (tildeG i) ![1, α, β, γ] =
      match i with
      | ⟨0, _⟩ => ![1, γ, -α - β - γ, α]
      | ⟨1, _⟩ => ![1, γ, 1 - α - β - γ, α]
      | ⟨2, _⟩ => ![1, γ, 2 - α - β - γ, α]
      | ⟨3, _⟩ => ![1, -α + 2 * γ, -β - 2 * γ, γ]
      | ⟨4, _⟩ => ![1, -α + 2 * γ, 2 - β - 2 * γ, γ]
      | ⟨5, _⟩ => ![1, -1 - α + 2 * γ, 1 - β - 2 * γ, γ]
      | ⟨6, _⟩ => ![1, -1 - α + 2 * γ, 3 - β - 2 * γ, γ]
      | ⟨7, _⟩ => ![1, -α + 2 * γ, 1 - β - γ, γ]
      | ⟨8, _⟩ => ![1, -α + 2 * γ, 2 - β - γ, γ]
      | ⟨9, _⟩ => ![1, α + 4 * γ, 2 - α - β - 2 * γ, -γ] := by
  fin_cases i <;> ext r <;> fin_cases r <;>
    simp [tildeG_val, tildeGMatrix_def, glZLinearEquiv_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] <;> ring

private lemma tildeG_vec_eq_iff (i : Fin 10) (α β γ α' β' γ' : ℝ) :
    glZLinearEquiv (tildeG i) ![1, α, β, γ] = ![1, α', β', γ'] ↔
      TildeRelation i α β γ α' β' ∧ γ' = tildeGamma i α' α := by
  rw [tildeG_vec_eval, tildeRelation_def, tildeGamma_def, tildePsiSum_def, tildeGamma_def]
  fin_cases i <;> dsimp only <;>
    exact ⟨fun heq ↦ by
      have h1 := congrFun heq 1; have h2 := congrFun heq 2; have h3 := congrFun heq 3
      simp at h1 h2 h3
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ by ext r; fin_cases r <;> simp <;> linarith⟩

private lemma permDoubleSwap0213_sq : permDoubleSwap0213 ^ 2 = 1 := by
  ext x; fin_cases x <;> simp [sq]

private lemma permDoubleSwap0213_ne_one : permDoubleSwap0213 ≠ 1 := by
  intro h; have h0 := congrArg (· (0 : Fin 4)) h; simp at h0

private lemma orderOf_permDoubleSwap0213 : orderOf permDoubleSwap0213 = 2 :=
  orderOf_eq_prime permDoubleSwap0213_sq permDoubleSwap0213_ne_one

private lemma properSymmetry_and_order_two_comp_perm_iff
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l) (π : Equiv.Perm (Fin 4))
    (G : Matrix.GeneralLinearGroup (Fin 4) ℤ) :
    (IsProperSymmetry (l ∘ π) G ∧ orderOf (symPerm (l ∘ π) G) = 2) ↔
      (IsProperSymmetry l G ∧ orderOf (symPerm l G) = 2) := by
  rw [isProperSymmetry_comp_perm_iff hl.isIrrationalFrame π G]
  refine and_congr_right fun hprop ↦ ?_
  have hGs : G ∈ symZ l := (isPalindromicSymmetry_iff.mp ((isProperSymmetry_def l G).mp hprop).1).1
  rw [symPerm_comp_perm hl.isIrrationalFrame hGs π]
  have hconj : π⁻¹ * symPerm l G * π = MulAut.conj (π⁻¹) (symPerm l G) := by
    simp
  rw [hconj, MulEquiv.orderOf_eq]

/-! ### Characterization of `\widetilde{\mathbf{CF}}_i` by `\widetilde{G}_i` -/

/-- A 3-dimensional algebraic continued fraction belongs to `\widetilde{\mathbf{CF}}_{i+1}` if and
only if `\widetilde{G}_{i+1}` is a proper symmetry of it whose induced line permutation has order
`2`. -/
theorem mem_tildeCFClass_iff_properSymmetry_tildeG
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l) (i : Fin 10) :
    continuedFraction l ∈ tildeCFClass i ↔
      IsProperSymmetry l (tildeG i) ∧ orderOf (symPerm l (tildeG i)) = 2 := by
  constructor
  · intro hmem
    rcases mem_tildeCFClass_iff.mp hmem with ⟨l', α, β, γ, hl', hcf_eq, σ, hσ, hl'_lines, hrel⟩
    obtain ⟨π, rfl⟩ := (continuedFraction_eq_iff hl.isIrrationalFrame hl'.isIrrationalFrame).mp
      hcf_eq
    rw [properSymmetry_and_order_two_comp_perm_iff hl' π (tildeG i)]
    let K : IntermediateField ℚ ℝ := adjoin ℚ ({α, β, γ} : Set ℝ)
    rcases (isTildeEmbeddingFamily_def K σ).mp hσ with
      ⟨_, hσ0, _, _, τ, hτ_val, hτ_sq, hσ3⟩
    have hτ_inv : ∀ x : K, τ (τ x) = x := fun x ↦ AlgEquiv.congr_fun hτ_sq x
    let α₀ : K := ⟨α, subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩
    let β₀ : K := ⟨β, subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩
    let γ₀ : K := ⟨γ, subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩
    let v₀ : Fin 4 → K := ![1, α₀, β₀, γ₀]
    let b : Fin 4 → (Fin 4 → ℝ) := fun k c ↦ σ k (v₀ c)
    have hb_eq : ∀ k : Fin 4, b k = ![1, σ k α₀, σ k β₀, σ k γ₀] := fun k ↦ by
      ext c; fin_cases c <;> simp [b, v₀]
    have hb_gen : ∀ k : Fin 4, b k ≠ 0 ∧ l' k = ℝ ∙ b k := fun k ↦
      ⟨fun h0 ↦ one_ne_zero (α := ℝ) (by simpa [hb_eq k] using (congrFun h0 0).symm),
        (hl'_lines k).trans (congrArg (ℝ ∙ ·) (hb_eq k).symm)⟩
    have hγ'_eq : σ 2 γ₀ = tildeGamma i (σ 2 α₀) α := by
      have hz : (γ₀ : ℝ) = tildeGamma i (α₀ : ℝ) ((τ α₀ : K) : ℝ) := by
        rw [hτ_val]; exact ((tildeRelation_def _ _ _ _ _ _).mp hrel).2
      have hmap := map_tildeGamma (σ 2) i α₀ (τ α₀) γ₀ hz
      have hα_back : σ 2 (τ α₀) = α := by rw [← hτ_val, hτ_inv]
      rwa [hα_back] at hmap
    have hGb0 : glZLinearEquiv (tildeG i) ![1, α, β, γ] = ![1, σ 2 α₀, σ 2 β₀, σ 2 γ₀] :=
      (tildeG_vec_eq_iff i α β γ (σ 2 α₀) (σ 2 β₀) (σ 2 γ₀)).mpr ⟨hrel, hγ'_eq⟩
    have hmul_K : ∀ r : Fin 4, ∑ c, ((tildeG i).1 r c : K) * v₀ c = τ (v₀ r) := fun r ↦ by
      apply Subtype.ext
      have h0_eq : (fun c ↦ K.val.toRingHom (v₀ c)) = ![1, α, β, γ] := by
        ext c; fin_cases c <;> rfl
      have hr := congrFun (glZLinearEquiv_map_ringHom K.val.toRingHom (tildeG i) v₀) r
      rw [h0_eq, hGb0] at hr
      refine hr.symm.trans ?_
      rw [hτ_val]; fin_cases r <;> simp [v₀]
    have hσ_τ : ∀ (k : Fin 4) (x : K), σ k (τ x) = σ (permDoubleSwap0213 k) x := fun k x ↦ by
      fin_cases k
      · simp [hσ0, hτ_val]
      · simp [hσ3]
      · simp [hσ0, ← hτ_val, hτ_inv]
      · simp [hσ3, hτ_inv]
    have hb_map : ∀ k : Fin 4, glZLinearEquiv (tildeG i) (b k) = b (permDoubleSwap0213 k) :=
        fun k ↦ by
      refine (glZLinearEquiv_map_ringHom (σ k) (tildeG i) v₀).trans ?_
      ext r; rw [hmul_K r, hσ_τ k (v₀ r)]
    have hline_map : ∀ k : Fin 4,
        Submodule.map (glZLinearEquiv (tildeG i)).toLinearMap (l' k) =
          l' (permDoubleSwap0213 k) := fun k ↦ by
      rw [(hb_gen k).2, (hb_gen (permDoubleSwap0213 k)).2, Submodule.map_span, Set.image_singleton]
      exact congrArg (ℝ ∙ ·) (hb_map k)
    have hGs : tildeG i ∈ symZ l' :=
      (mem_symZ_iff).mpr ((glZLinearEquiv_image_continuedFraction_eq_iff
        hl'.isIrrationalFrame (tildeG i)).mpr ⟨permDoubleSwap0213, hline_map⟩)
    have hperm : symPerm l' (tildeG i) = permDoubleSwap0213 :=
      symPerm_eq_of_map_eq (isIrrationalFrame_iff.mp hl'.isIrrationalFrame).1 hline_map
    have hord : orderOf (symPerm l' (tildeG i)) = 2 := by
      rw [hperm, orderOf_permDoubleSwap0213]
    have hpal : IsPalindromicSymmetry l' (tildeG i) :=
      isPalindromicSymmetry_iff.mpr ⟨hGs, by rw [hperm]; exact permDoubleSwap0213_ne_one⟩
    have hprop : IsProperSymmetry l' (tildeG i) :=
      (isProperSymmetry_iff_prod_eq_one_of_involution_basis hl' hpal hb_gen (μ := fun _ ↦ 1)
        (by simpa using hb_map 0) (by simpa using hb_map 1)
        (by simpa using hb_map 2) (by simpa using hb_map 3)).mpr ⟨by norm_num, by norm_num⟩
    exact ⟨hprop, hord⟩
  · rintro ⟨hprop, hord⟩
    have hpal : IsPalindromicSymmetry l (tildeG i) := (isProperSymmetry_def l _).mp hprop |>.1
    obtain ⟨π, hπ⟩ := exists_perm_symPerm_doubleSwap0213_of_order_two hl hpal hord
    let l' : Fin 4 → Submodule ℝ (Fin 4 → ℝ) := l ∘ π
    have hl' : IsAlgebraicCF l' := hl.comp_perm π
    have hGs' : tildeG i ∈ symZ l' :=
      (mem_symZ_comp_perm_iff π (tildeG i)).mpr (isPalindromicSymmetry_iff.mp hpal).1
    obtain ⟨u, hu0, _⟩ := hl'.existsUnique_cons_one 0
    let α : ℝ := u 0
    let β : ℝ := u 1
    let γ : ℝ := u 2
    have hl'0 : l' 0 = ℝ ∙ ![1, α, β, γ] := by
      refine hu0.trans (congrArg (ℝ ∙ ·) ?_); ext c; fin_cases c <;> rfl
    obtain ⟨_, _, _, hspan, σ, hbij, hσ0, hl'_lines⟩ := exists_field_embeddings_vec4 hl' hl'0
    let K : IntermediateField ℚ ℝ := adjoin ℚ ({α, β, γ} : Set ℝ)
    let α₀ : K := ⟨α, subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩
    let β₀ : K := ⟨β, subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩
    let γ₀ : K := ⟨γ, subset_adjoin ℚ ({α, β, γ} : Set ℝ) (by simp)⟩
    let v₀ : Fin 4 → K := ![1, α₀, β₀, γ₀]
    let b : Fin 4 → (Fin 4 → ℝ) := fun k ↦ ![1, σ k α₀, σ k β₀, σ k γ₀]
    have hb_v₀ : ∀ (k c : Fin 4), b k c = σ k (v₀ c) := fun k c ↦ by
      fin_cases c <;> simp [b, v₀]
    have hb_map : ∀ k : Fin 4, glZLinearEquiv (tildeG i) (b k) = b (permDoubleSwap0213 k) :=
        fun k ↦ by
      have hm := map_line_eq_symPerm hl'.isIrrationalFrame hGs' k
      rw [hπ, hl'_lines k, hl'_lines (permDoubleSwap0213 k), Submodule.map_span,
        Set.image_singleton] at hm
      have hmem : glZLinearEquiv (tildeG i) (b k) ∈ ℝ ∙ b (permDoubleSwap0213 k) := by
        change glZLinearEquiv (tildeG i) (b k) ∈
          ℝ ∙ ![1, σ (permDoubleSwap0213 k) α₀, σ (permDoubleSwap0213 k) β₀,
            σ (permDoubleSwap0213 k) γ₀]
        rw [← hm]; exact Submodule.mem_span_singleton_self _
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have hc0 := congrFun hc 0
      rw [tildeG_apply_zero] at hc0
      have hc1 : c = 1 := by simpa [b] using hc0
      subst hc1; simpa using hc.symm
    have hb0_eq : b 0 = ![1, α, β, γ] := by
      ext c; fin_cases c <;> simp [b, hσ0, α₀, β₀, γ₀]
    have hK_decomp : ∀ x : K, ∃ q : Fin 4 → ℚ, x = ∑ c : Fin 4, q c • v₀ c := fun x ↦ by
      have hx : (x : ℝ) ∈ Submodule.span ℚ (Set.range (![1, α, β, γ] : Fin 4 → ℝ)) := by
        rw [hspan]; exact x.2
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨q, hq⟩
      refine ⟨q, Subtype.ext (hq.symm.trans ?_)⟩
      rw [IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_; fin_cases c <;> rfl
    have hb2_mem : ∀ r : Fin 4, b 2 r ∈ K := fun r ↦ by
      have hr : ∑ c : Fin 4, ((tildeG i).1 r c : ℝ) * (v₀ c : ℝ) = b 2 r := by
        have h0 := congrFun (hb_map 0) r
        rw [hb0_eq, permDoubleSwap0213_zero, glZLinearEquiv_apply, Matrix.mulVec, dotProduct] at h0
        refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans h0
        rw [Matrix.map_apply]
        congr 1; fin_cases c <;> rfl
      rw [← hr]
      exact K.sum_mem fun c _ ↦ K.mul_mem (K.intCast_mem _) (v₀ c).2
    have hσ2_mem : ∀ x : K, σ 2 x ∈ K := fun x ↦ by
      rcases hK_decomp x with ⟨q, rfl⟩
      have hexp : σ 2 (∑ c : Fin 4, q c • v₀ c) = ∑ c : Fin 4, (q c : ℝ) * b 2 c := by
        change (σ 2).toRatAlgHom (∑ c : Fin 4, q c • v₀ c) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Rat.smul_def, map_mul, map_ratCast]
        exact congrArg ((q c : ℝ) * ·) (hb_v₀ 2 c).symm
      rw [hexp]
      exact K.sum_mem fun c _ ↦ K.mul_mem (SubfieldClass.ratCast_mem K _) (hb2_mem c)
    let τ₀ : K →ₐ[ℚ] K :=
      { toFun := fun x ↦ ⟨σ 2 x, hσ2_mem x⟩
        map_one' := Subtype.ext (map_one (σ 2))
        map_mul' := fun x y ↦ Subtype.ext (map_mul (σ 2) x y)
        map_zero' := Subtype.ext (map_zero (σ 2))
        map_add' := fun x y ↦ Subtype.ext (map_add (σ 2) x y)
        commutes' := fun q ↦ Subtype.ext ((σ 2).toRatAlgHom.commutes q) }
    have hmul_K : ∀ r : Fin 4, ∑ c, ((tildeG i).1 r c : K) * v₀ c = τ₀ (v₀ r) := fun r ↦ by
      apply Subtype.ext
      have h0 := congrFun (hb_map 0) r
      rw [hb0_eq, permDoubleSwap0213_zero] at h0
      have hlhs : ((∑ c : Fin 4, ((tildeG i).1 r c : K) * v₀ c : K) : ℝ) =
          glZLinearEquiv (tildeG i) ![1, α, β, γ] r := by
        rw [IntermediateField.coe_sum, glZLinearEquiv_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [IntermediateField.coe_mul, Matrix.map_apply,
          show ((((tildeG i).1 r c : K) : ℝ)) = ((tildeG i).1 r c : ℝ) by norm_cast]
        congr 1; fin_cases c <;> rfl
      exact hlhs.trans (h0.trans (hb_v₀ 2 r))
    have hτ₀_v₀ : ∀ r : Fin 4, τ₀ (τ₀ (v₀ r)) = v₀ r := fun r ↦ by
      apply Subtype.ext
      change σ 2 (τ₀ (v₀ r)) = (v₀ r : ℝ)
      rw [← hmul_K r]
      have h2 := congrFun (glZLinearEquiv_map_ringHom (σ 2) (tildeG i) v₀) r
      have hb2_eq : (fun c ↦ σ 2 (v₀ c)) = b 2 := funext fun c ↦ (hb_v₀ 2 c).symm
      rw [hb2_eq, hb_map 2, permDoubleSwap0213_two] at h2
      exact h2.symm.trans (by rw [hb_v₀ 0 r, hσ0]; rfl)
    have hτ₀_sq : ∀ x : K, τ₀ (τ₀ x) = x := fun x ↦ by
      rcases hK_decomp x with ⟨q, rfl⟩
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Rat.smul_def, map_mul, map_ratCast, map_mul, map_ratCast, hτ₀_v₀ c]
    let τ : K ≃ₐ[ℚ] K := AlgEquiv.ofAlgHom τ₀ τ₀ (AlgHom.ext hτ₀_sq) (AlgHom.ext hτ₀_sq)
    have hτ_val : ∀ x : K, (τ x : ℝ) = σ 2 x := fun _ ↦ rfl
    have hσ3_v₀ : ∀ r : Fin 4, σ 3 (v₀ r) = σ 1 (τ (v₀ r)) := fun r ↦ by
      have h1 := congrFun (glZLinearEquiv_map_ringHom (σ 1) (tildeG i) v₀) r
      have hb1_eq : (fun c ↦ σ 1 (v₀ c)) = b 1 := funext fun c ↦ (hb_v₀ 1 c).symm
      rw [hb1_eq, hb_map 1, permDoubleSwap0213_one] at h1
      have hτ_eq : τ (v₀ r) = ∑ c, ((tildeG i).1 r c : K) * v₀ c := (hmul_K r).symm
      rw [hτ_eq]; exact (hb_v₀ 3 r).symm.trans h1
    have hσ3_eq : σ 3 = (σ 1).comp τ.toRingHom := by
      ext x; rcases hK_decomp x with ⟨q, rfl⟩
      change (σ 3).toRatAlgHom (∑ c : Fin 4, q c • v₀ c) =
        ((σ 1).toRatAlgHom.comp τ.toAlgHom) (∑ c : Fin 4, q c • v₀ c)
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Rat.smul_def, map_mul, map_ratCast, map_mul, map_ratCast]
      congr 1; exact hσ3_v₀ c
    have hrange2 : Set.range (σ 2) = (K : Set ℝ) := by
      ext y; simp only [Set.mem_range, SetLike.mem_coe]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hσ2_mem x,
        fun hy ↦ ⟨τ ⟨y, hy⟩, congrArg Subtype.val (hτ₀_sq ⟨y, hy⟩)⟩⟩
    have hrange3 : Set.range (σ 3) = Set.range (σ 1) := by
      rw [hσ3_eq]; change Set.range ((σ 1) ∘ τ) = Set.range (σ 1)
      rw [Set.range_comp, τ.surjective.range_eq, Set.image_univ]
    have hσ_tilde : IsTildeEmbeddingFamily K σ :=
      (isTildeEmbeddingFamily_def K σ).mpr
        ⟨hbij, hσ0, hrange2, hrange3, τ, hτ_val, AlgEquiv.ext hτ₀_sq, hσ3_eq⟩
    have hrel : TildeRelation i α β γ (σ 2 α₀) (σ 2 β₀) := by
      have h02 : glZLinearEquiv (tildeG i) ![1, α, β, γ] = ![1, σ 2 α₀, σ 2 β₀, σ 2 γ₀] := by
        have hm0 := hb_map 0; rw [hb0_eq, permDoubleSwap0213_zero] at hm0; exact hm0
      exact ((tildeG_vec_eq_iff i α β γ (σ 2 α₀) (σ 2 β₀) (σ 2 γ₀)).mp h02).1
    exact mem_tildeCFClass_iff.mpr
      ⟨l', α, β, γ, hl', (continuedFraction_comp_perm l π).symm, σ, hσ_tilde, hl'_lines, hrel⟩

/-! ### Orbit characterization and equivalence with `Theorem3Condition` -/

private lemma adjoin_le_of_vecEquiv {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h : VecEquiv ![1, a₁, b₁, c₁] ![1, a₂, b₂, c₂]) :
    IntermediateField.adjoin ℚ ({a₂, b₂, c₂} : Set ℝ) ≤
      IntermediateField.adjoin ℚ ({a₁, b₁, c₁} : Set ℝ) := by
  let K₁ : IntermediateField ℚ ℝ := adjoin ℚ ({a₁, b₁, c₁} : Set ℝ)
  let v₁ : Fin 4 → ℝ := ![1, a₁, b₁, c₁]
  let v₂ : Fin 4 → ℝ := ![1, a₂, b₂, c₂]
  have hv₁ : ∀ c : Fin 4, v₁ c ∈ K₁ := fun c ↦ by
    fin_cases c
    · exact K₁.one_mem
    · exact subset_adjoin ℚ ({a₁, b₁, c₁} : Set ℝ) (by simp [v₁])
    · exact subset_adjoin ℚ ({a₁, b₁, c₁} : Set ℝ) (by simp [v₁])
    · exact subset_adjoin ℚ ({a₁, b₁, c₁} : Set ℝ) (by simp [v₁])
  rcases (vecEquiv_def v₁ v₂).mp h with ⟨X, μ, hμ, hX⟩
  have hμv : ∀ r : Fin 4, μ * v₂ r ∈ K₁ := fun r ↦ by
    have hr : ∑ c : Fin 4, (X.1 r c : ℝ) * v₁ c = μ * v₂ r := by
      simpa [glZLinearEquiv_apply, Matrix.mulVec, dotProduct] using congrFun hX r
    rw [← hr]
    exact K₁.sum_mem fun c _ ↦ K₁.mul_mem (K₁.intCast_mem _) (hv₁ c)
  have hμK : μ ∈ K₁ := by simpa [v₂] using hμv 0
  have hv₂ : ∀ r : Fin 4, v₂ r ∈ K₁ := fun r ↦ by
    have hm := K₁.mul_mem (K₁.inv_mem hμK) (hμv r)
    rwa [inv_mul_cancel_left₀ hμ] at hm
  rw [adjoin_le_iff]
  rintro x (rfl | rfl | rfl)
  · exact hv₂ 1
  · exact hv₂ 2
  · exact hv₂ 3

private lemma adjoin_eq_of_vecEquiv {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h : VecEquiv ![1, a₁, b₁, c₁] ![1, a₂, b₂, c₂]) :
    IntermediateField.adjoin ℚ ({a₁, b₁, c₁} : Set ℝ) =
      IntermediateField.adjoin ℚ ({a₂, b₂, c₂} : Set ℝ) :=
  le_antisymm (adjoin_le_of_vecEquiv h.symm) (adjoin_le_of_vecEquiv h)

private lemma transport_tilde_of_field_eq {K₁ K₂ : IntermediateField ℚ ℝ} (hK : K₁ = K₂)
    {σ : Fin 4 → (K₁ →+* ℝ)} (hσ : IsTildeEmbeddingFamily K₁ σ) :
    ∃ σ' : Fin 4 → (K₂ →+* ℝ), IsTildeEmbeddingFamily K₂ σ' ∧
      ∀ (k : Fin 4) (x : ℝ) (hx₁ : x ∈ K₁) (hx₂ : x ∈ K₂), σ' k ⟨x, hx₂⟩ = σ k ⟨x, hx₁⟩ := by
  subst hK; exact ⟨σ, hσ, fun _ _ _ _ ↦ rfl⟩

private lemma rat_comb_ne_zero {α' β' γ' : ℝ}
    (hli : LinearIndependent ℚ (![1, α', β', γ'] : Fin 4 → ℝ)) {q₀ q₁ q₂ q₃ : ℚ}
    (hq : q₀ ≠ 0 ∨ q₁ ≠ 0 ∨ q₂ ≠ 0 ∨ q₃ ≠ 0) :
    (q₀ : ℝ) + (q₁ : ℝ) * α' + (q₂ : ℝ) * β' + (q₃ : ℝ) * γ' ≠ 0 := by
  intro h
  have h0 := Fintype.linearIndependent_iff.mp hli ![q₀, q₁, q₂, q₃] (by
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Rat.smul_def]
    linarith)
  have hc0 : q₀ = 0 := by simpa using h0 0
  have hc1 : q₁ = 0 := by simpa using h0 1
  have hc2 : q₂ = 0 := by simpa using h0 2
  have hc3 : q₃ = 0 := by simpa using h0 3
  rcases hq with hq | hq | hq | hq <;> contradiction

private lemma tildeRelation_nondegeneracy {i : Fin 10} {α' β' γ' a₂ b₂ : ℝ}
    (hli : LinearIndependent ℚ (![1, α', β', γ'] : Fin 4 → ℝ))
    (hrel : TildeRelation i α' β' γ' a₂ b₂) :
    (a₂ ≠ α' ∧ α' + a₂ ∉ Set.range (Rat.cast : ℚ → ℝ)) ∧
      (b₂ ≠ β' ∧ β' + b₂ ∉ Set.range (Rat.cast : ℚ → ℝ)) := by
  rcases (tildeRelation_def i α' β' γ' a₂ b₂).mp hrel with ⟨hpsi, hgam⟩
  rw [tildeGamma_def] at hgam
  rw [tildePsiSum_def] at hpsi
  have ha_ne : a₂ ≠ α' := fun ha ↦ by
    subst ha
    fin_cases i <;> dsimp at hgam
    · exact rat_comb_ne_zero hli (q₀ := 0) (q₁ := 1) (q₂ := 0) (q₃ := -1) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := 0) (q₁ := 1) (q₂ := 0) (q₃ := -1) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := 0) (q₁ := 1) (q₂ := 0) (q₃ := -1) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := 0) (q₁ := 1) (q₂ := 0) (q₃ := -1) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := 0) (q₁ := 1) (q₂ := 0) (q₃ := -1) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := 1) (q₁ := 2) (q₂ := 0) (q₃ := -2) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := 1) (q₁ := 2) (q₂ := 0) (q₃ := -2) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := 0) (q₁ := 1) (q₂ := 0) (q₃ := -1) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := 0) (q₁ := 1) (q₂ := 0) (q₃ := -1) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := 0) (q₁ := 0) (q₂ := 0) (q₃ := 1) (by decide)
        (by push_cast; linarith)
  have ha_sum : α' + a₂ ∉ Set.range (Rat.cast : ℚ → ℝ) := by
    rintro ⟨r, hr⟩
    fin_cases i <;> dsimp at hgam
    · exact rat_comb_ne_zero hli (q₀ := -r) (q₁ := 1) (q₂ := 0) (q₃ := 1) (by simp)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -r) (q₁ := 1) (q₂ := 0) (q₃ := 1) (by simp)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -r) (q₁ := 1) (q₂ := 0) (q₃ := 1) (by simp)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -r / 2) (q₁ := 0) (q₂ := 0) (q₃ := 1) (by simp)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -r / 2) (q₁ := 0) (q₂ := 0) (q₃ := 1) (by simp)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -(r + 1) / 2) (q₁ := 0) (q₂ := 0) (q₃ := 1) (by simp)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -(r + 1) / 2) (q₁ := 0) (q₂ := 0) (q₃ := 1) (by simp)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -r / 2) (q₁ := 0) (q₂ := 0) (q₃ := 1) (by simp)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -r / 2) (q₁ := 0) (q₂ := 0) (q₃ := 1) (by simp)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -r) (q₁ := 2) (q₂ := 0) (q₃ := 4) (by simp)
        (by push_cast; linarith)
  have hb_sum : β' + b₂ ∉ Set.range (Rat.cast : ℚ → ℝ) := by
    rintro ⟨r, hr⟩
    rw [← hr] at hpsi
    fin_cases i <;> dsimp at hpsi
    · exact ha_sum ⟨-r, by push_cast; linarith⟩
    · exact ha_sum ⟨1 - r, by push_cast; linarith⟩
    · exact ha_sum ⟨2 - r, by push_cast; linarith⟩
    · exact ha_sum ⟨-r, by push_cast; linarith⟩
    · exact ha_sum ⟨2 - r, by push_cast; linarith⟩
    · exact ha_sum ⟨-r, by push_cast; linarith⟩
    · exact ha_sum ⟨2 - r, by push_cast; linarith⟩
    · exact ha_sum ⟨2 - 2 * r, by push_cast; linarith⟩
    · exact ha_sum ⟨4 - 2 * r, by push_cast; linarith⟩
    · exact ha_sum ⟨4 - 2 * r, by push_cast; linarith⟩
  have hb_ne : b₂ ≠ β' := fun hb ↦ by
    subst hb
    fin_cases i <;> dsimp at hgam hpsi
    · exact rat_comb_ne_zero hli (q₀ := 0) (q₁ := 1) (q₂ := 2) (q₃ := 1) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -1) (q₁ := 1) (q₂ := 2) (q₃ := 1) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -2) (q₁ := 1) (q₂ := 2) (q₃ := 1) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := 0) (q₁ := 0) (q₂ := 2) (q₃ := 2) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -2) (q₁ := 0) (q₂ := 2) (q₃ := 2) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -1) (q₁ := 0) (q₂ := 2) (q₃ := 2) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -3) (q₁ := 0) (q₂ := 2) (q₃ := 2) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -1) (q₁ := 0) (q₂ := 2) (q₃ := 1) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -2) (q₁ := 0) (q₂ := 2) (q₃ := 1) (by decide)
        (by push_cast; linarith)
    · exact rat_comb_ne_zero hli (q₀ := -2) (q₁ := 1) (q₂ := 2) (q₃ := 2) (by decide)
        (by push_cast; linarith)
  exact ⟨⟨ha_ne, ha_sum⟩, ⟨hb_ne, hb_sum⟩⟩

private def kleinPerm (m : Fin 4) : Equiv.Perm (Fin 4) :=
  match m with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => permDoubleSwap0123
  | ⟨2, _⟩ => permDoubleSwap0213
  | ⟨3, _⟩ => permDoubleSwap0123 * permDoubleSwap0213

private lemma kleinPerm_zero (m : Fin 4) : kleinPerm m 0 = m := by
  fin_cases m <;> simp [kleinPerm]

private lemma kleinPerm_two (m : Fin 4) : kleinPerm m 2 = permDoubleSwap0213 m := by
  fin_cases m <;> simp [kleinPerm]

private lemma kleinPerm_three (m : Fin 4) :
    kleinPerm m 3 = permDoubleSwap0213 (kleinPerm m 1) := by
  fin_cases m <;> simp [kleinPerm]

/-- For any 3-dimensional algebraic continued fraction with first line generated by `(1, α, β, γ)`,
the algebraic coordinate condition at index `i` holds if and only if the continued fraction belongs
to `\overline{\widetilde{\mathbf{CF}}_{i+1}}`. -/
theorem theorem3Condition_iff_mem_orbitTildeCFClass
    {l : Fin 4 → Submodule ℝ (Fin 4 → ℝ)} (hl : IsAlgebraicCF l)
    {α β γ : ℝ} (hl0 : l 0 = ℝ ∙ ![1, α, β, γ]) (i : Fin 10) :
    Theorem3Condition i α β γ ↔ continuedFraction l ∈ orbitTildeCFClass i := by
  constructor
  · intro hcond
    rcases (theorem3Condition_def i α β γ).mp hcond with
      ⟨σ, hσ, ω, ψ, _, _, hveq, hpsi⟩
    let α' : ℝ := (ω : ℝ)
    let β' : ℝ := (ψ : ℝ)
    let γ' : ℝ := tildeGamma i (ω : ℝ) (σ 2 ω)
    let K : IntermediateField ℚ ℝ := adjoin ℚ ({α, β, γ} : Set ℝ)
    let K' : IntermediateField ℚ ℝ := adjoin ℚ ({α', β', γ'} : Set ℝ)
    have hK_eq : K = K' := adjoin_eq_of_vecEquiv hveq
    obtain ⟨σ', hσ', hσ'_eq⟩ := transport_tilde_of_field_eq hK_eq hσ
    rcases (vecEquiv_def ![1, α, β, γ] ![1, α', β', γ']).mp hveq with ⟨X, μ, hμ, hX⟩
    rcases isAlgebraicCF_iff.mp hl with ⟨A, hA⟩
    let lX : Fin 4 → Submodule ℝ (Fin 4 → ℝ) :=
      fun k ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l k)
    have hAX : IsAssociatedCF (X * A * X⁻¹) lX := hA.map_glZ X
    have hlX0 : lX 0 = ℝ ∙ (![1, α', β', γ'] : Fin 4 → ℝ) := by
      dsimp only [lX]
      rw [hl0, Submodule.map_span, Set.image_singleton]
      change ℝ ∙ glZLinearEquiv X ![1, α, β, γ] = ℝ ∙ ![1, α', β', γ']
      rw [hX, Submodule.span_singleton_smul_eq (IsUnit.mk0 μ hμ)]
    have hlX_alg : IsAlgebraicCF lX := isAlgebraicCF_iff.mpr ⟨X * A * X⁻¹, hAX⟩
    obtain ⟨_, _, _, _, σ₀, hσ₀_bij, _, hlX_lines⟩ := exists_field_embeddings_vec4 hlX_alg hlX0
    have hσ'_bij : Function.Bijective σ' := ((isTildeEmbeddingFamily_def K' σ').mp hσ').1
    let e₀ : Fin 4 ≃ (K' →+* ℝ) := Equiv.ofBijective σ₀ hσ₀_bij
    let e' : Fin 4 ≃ (K' →+* ℝ) := Equiv.ofBijective σ' hσ'_bij
    let π : Equiv.Perm (Fin 4) := e'.trans e₀.symm
    let l' : Fin 4 → Submodule ℝ (Fin 4 → ℝ) := fun k ↦ ℝ ∙ ![1,
      σ' k ⟨α', subset_adjoin ℚ ({α', β', γ'} : Set ℝ) (by simp)⟩,
      σ' k ⟨β', subset_adjoin ℚ ({α', β', γ'} : Set ℝ) (by simp)⟩,
      σ' k ⟨γ', subset_adjoin ℚ ({α', β', γ'} : Set ℝ) (by simp)⟩]
    have hl'_perm : l' = lX ∘ π := by
      ext k : 1
      have hπk : σ₀ (π k) = σ' k := e₀.apply_symm_apply (e' k)
      rw [Function.comp_apply, hlX_lines (π k)]
      dsimp only [l']
      rw [hπk]
    have hl'_alg : IsAlgebraicCF l' := hl'_perm ▸ hlX_alg.comp_perm π
    have hcf_img : glZLinearEquiv X '' continuedFraction l = continuedFraction l' := by
      rw [glZLinearEquiv_image_continuedFraction X l, hl'_perm, continuedFraction_comp_perm]
    have hα'_val : σ' 2 ⟨α', subset_adjoin ℚ ({α', β', γ'} : Set ℝ) (by simp)⟩ = σ 2 ω :=
      hσ'_eq 2 α' ω.2 _
    have hβ'_val : σ' 2 ⟨β', subset_adjoin ℚ ({α', β', γ'} : Set ℝ) (by simp)⟩ = σ 2 ψ :=
      hσ'_eq 2 β' ψ.2 _
    have hrel : TildeRelation i α' β' γ'
        (σ' 2 ⟨α', subset_adjoin ℚ ({α', β', γ'} : Set ℝ) (by simp)⟩)
        (σ' 2 ⟨β', subset_adjoin ℚ ({α', β', γ'} : Set ℝ) (by simp)⟩) := by
      rw [tildeRelation_def, hα'_val, hβ'_val]; exact ⟨hpsi, rfl⟩
    exact mem_orbitTildeCFClass_iff.mpr
      ⟨(algebraicCFSet_def 3) ▸ ⟨l, hl, rfl⟩,
        X, mem_tildeCFClass_iff.mpr ⟨l', α', β', γ', hl'_alg, hcf_img, σ', hσ', fun _ ↦ rfl, hrel⟩⟩
  · intro horb
    rcases mem_orbitTildeCFClass_iff.mp horb with ⟨_, X, hXmem⟩
    rcases mem_tildeCFClass_iff.mp hXmem with
      ⟨l', α', β', γ', hl', hcf_eq, σ', hσ', hl'_lines, hrel⟩
    let K' : IntermediateField ℚ ℝ := adjoin ℚ ({α', β', γ'} : Set ℝ)
    rcases (isTildeEmbeddingFamily_def K' σ').mp hσ' with
      ⟨hbij', hσ'0, _, _, τ', hτ'_val, hτ'_sq, hσ'3⟩
    have hτ'_inv : ∀ y : K', τ' (τ' y) = y := fun y ↦ AlgEquiv.congr_fun hτ'_sq y
    let α'₀ : K' := ⟨α', subset_adjoin ℚ ({α', β', γ'} : Set ℝ) (by simp)⟩
    let β'₀ : K' := ⟨β', subset_adjoin ℚ ({α', β', γ'} : Set ℝ) (by simp)⟩
    let γ'₀ : K' := ⟨γ', subset_adjoin ℚ ({α', β', γ'} : Set ℝ) (by simp)⟩
    have hl'0 : l' 0 = ℝ ∙ ![1, α', β', γ'] := by
      refine (hl'_lines 0).trans (congrArg (ℝ ∙ ·) ?_)
      ext c; fin_cases c <;> simp [hσ'0]
    obtain ⟨hNF', hTR', hli', hspan', _⟩ := exists_field_embeddings_vec4 hl' hl'0
    rcases tildeRelation_nondegeneracy hli' hrel with ⟨⟨ha_ne, ha_sum⟩, ⟨hb_ne, hb_sum⟩⟩
    have hdeg_α' : (minpoly ℚ α').degree = 4 :=
      @degree_minpoly_eq_four_of_tildeEmbedding K' hNF' hTR' σ' hσ' α'₀ ha_ne ha_sum
    have hdeg_β' : (minpoly ℚ β').degree = 4 :=
      @degree_minpoly_eq_four_of_tildeEmbedding K' hNF' hTR' σ' hσ' β'₀ hb_ne hb_sum
    have hcf_X : continuedFraction (fun k ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l k)) =
        continuedFraction l' :=
      (glZLinearEquiv_image_continuedFraction X l).symm.trans hcf_eq
    obtain ⟨π, hπ⟩ :=
      (continuedFraction_eq_iff (hl.map_glZ X).isIrrationalFrame hl'.isIrrationalFrame).mp hcf_X
    let m : Fin 4 := π 0
    have hmap0 : Submodule.map (glZLinearEquiv X).toLinearMap (l 0) = l' m :=
      congrFun hπ 0
    rw [hl0, hl'_lines m, Submodule.map_span, Set.image_singleton] at hmap0
    have hmem_m : glZLinearEquiv X ![1, α, β, γ] ∈ ℝ ∙ ![1, σ' m α'₀, σ' m β'₀, σ' m γ'₀] := by
      have hmap0' : ℝ ∙ glZLinearEquiv X ![1, α, β, γ] =
          ℝ ∙ ![1, σ' m α'₀, σ' m β'₀, σ' m γ'₀] := hmap0
      rw [← hmap0']; exact Submodule.mem_span_singleton_self _
    rcases Submodule.mem_span_singleton.mp hmem_m with ⟨μ_inv, hμ_eq⟩
    have hμ_ne : μ_inv ≠ 0 := fun h0 ↦ by
      have hv0 : (![1, α, β, γ] : Fin 4 → ℝ) ≠ 0 :=
        fun h ↦ one_ne_zero (α := ℝ) (by simpa using (congrFun h 0).symm)
      exact hv0 ((glZLinearEquiv X).injective (by rw [← hμ_eq, h0, zero_smul, map_zero]))
    have hveq_m : VecEquiv ![1, α, β, γ] ![1, σ' m α'₀, σ' m β'₀, σ' m γ'₀] :=
      (vecEquiv_def _ _).mpr ⟨X, μ_inv, hμ_ne, hμ_eq.symm⟩
    let K : IntermediateField ℚ ℝ := adjoin ℚ ({α, β, γ} : Set ℝ)
    have hK_m : K = adjoin ℚ ({σ' m α'₀, σ' m β'₀, σ' m γ'₀} : Set ℝ) :=
      adjoin_eq_of_vecEquiv hveq_m
    let v'₀ : Fin 4 → K' := ![1, α'₀, β'₀, γ'₀]
    have hK'_decomp : ∀ y : K', ∃ q : Fin 4 → ℚ, y = ∑ c : Fin 4, q c • v'₀ c := fun y ↦ by
      have hy : (y : ℝ) ∈ Submodule.span ℚ (Set.range (![1, α', β', γ'] : Fin 4 → ℝ)) := by
        rw [hspan']; exact y.2
      rw [Submodule.mem_span_range_iff_exists_fun] at hy
      rcases hy with ⟨q, hq⟩
      refine ⟨q, Subtype.ext (hq.symm.trans ?_)⟩
      rw [IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_; fin_cases c <;> rfl
    have hv'₀_mem_K : ∀ c : Fin 4, σ' m (v'₀ c) ∈ K := fun c ↦ by
      rw [hK_m]
      fin_cases c
      · simp [v'₀, (adjoin ℚ ({σ' m α'₀, σ' m β'₀, σ' m γ'₀} : Set ℝ)).one_mem]
      · exact subset_adjoin ℚ ({σ' m α'₀, σ' m β'₀, σ' m γ'₀} : Set ℝ) (by simp [v'₀])
      · exact subset_adjoin ℚ ({σ' m α'₀, σ' m β'₀, σ' m γ'₀} : Set ℝ) (by simp [v'₀])
      · exact subset_adjoin ℚ ({σ' m α'₀, σ' m β'₀, σ' m γ'₀} : Set ℝ) (by simp [v'₀])
    have hφ_mem : ∀ y : K', σ' m y ∈ K := fun y ↦ by
      rcases hK'_decomp y with ⟨q, rfl⟩
      change (σ' m).toRatAlgHom (∑ c : Fin 4, q c • v'₀ c) ∈ K
      rw [map_sum]
      exact K.sum_mem fun c _ ↦ by
        rw [Rat.smul_def, map_mul, map_ratCast]
        exact K.mul_mem (SubfieldClass.ratCast_mem K _) (hv'₀_mem_K c)
    let e₀ : K' →ₐ[ℚ] K :=
      { toFun := fun y ↦ ⟨σ' m y, hφ_mem y⟩
        map_one' := Subtype.ext (map_one (σ' m))
        map_mul' := fun x y ↦ Subtype.ext (map_mul (σ' m) x y)
        map_zero' := Subtype.ext (map_zero (σ' m))
        map_add' := fun x y ↦ Subtype.ext (map_add (σ' m) x y)
        commutes' := fun q ↦ Subtype.ext ((σ' m).toRatAlgHom.commutes q) }
    have he₀_surj : Function.Surjective e₀ := by
      have hK_le : K ≤ (σ' m).toRatAlgHom.fieldRange := by
        rw [hK_m, adjoin_le_iff]
        rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
      intro z; rcases hK_le z.2 with ⟨y, hy⟩; exact ⟨y, Subtype.ext hy⟩
    let e : K' ≃ₐ[ℚ] K := AlgEquiv.ofBijective e₀ ⟨e₀.toRingHom.injective, he₀_surj⟩
    have he_val : ∀ y : K', (e y : ℝ) = σ' m y := fun _ ↦ rfl
    have hσ'_τ' : ∀ (k : Fin 4) (y : K'), σ' k (τ' y) = σ' (permDoubleSwap0213 k) y := fun k y ↦ by
      fin_cases k
      · simp [hσ'0, hτ'_val]
      · simp [hσ'3]
      · simp [hσ'0, ← hτ'_val, hτ'_inv]
      · simp [hσ'3, hτ'_inv]
    let σ_K : Fin 4 → (K →+* ℝ) :=
      fun k ↦ (σ' (kleinPerm m k)).comp e.symm.toAlgHom.toRingHom
    let τ_K : K ≃ₐ[ℚ] K := e.symm.trans (τ'.trans e)
    have hpre_bij : Function.Bijective
        (fun φ : K' →+* ℝ ↦ φ.comp e.symm.toAlgHom.toRingHom) :=
      ⟨fun φ₁ φ₂ h ↦ RingHom.ext fun y ↦ by simpa using RingHom.congr_fun h (e y),
        fun ψ ↦ ⟨ψ.comp e.toAlgHom.toRingHom, RingHom.ext fun x ↦ by simp⟩⟩
    have hσ_K_bij : Function.Bijective σ_K :=
      hpre_bij.comp (hbij'.comp (kleinPerm m).bijective)
    have hσ_K0 : σ_K 0 = K.val.toRingHom := by
      ext x; change σ' (kleinPerm m 0) (e.symm x) = (x : ℝ)
      rw [kleinPerm_zero m, ← he_val, e.apply_symm_apply]
    have hτ_K_val : ∀ x : K, (τ_K x : ℝ) = σ_K 2 x := fun x ↦ by
      change (e (τ' (e.symm x)) : ℝ) = σ' (kleinPerm m 2) (e.symm x)
      rw [he_val, hσ'_τ' m (e.symm x), kleinPerm_two m]
    have hτ_K_sq : τ_K.trans τ_K = AlgEquiv.refl := by ext x; simp [τ_K, hτ'_inv]
    have hσ_K3 : σ_K 3 = (σ_K 1).comp τ_K.toRingHom := by
      ext x
      change σ' (kleinPerm m 3) (e.symm x) = σ' (kleinPerm m 1) (e.symm (e (τ' (e.symm x))))
      rw [e.symm_apply_apply, hσ'_τ' (kleinPerm m 1) (e.symm x), kleinPerm_three m]
    have hrange2_K : Set.range (σ_K 2) = (K : Set ℝ) := by
      ext z; simp only [Set.mem_range, SetLike.mem_coe]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (hτ_K_val x ▸ (τ_K x).2),
        fun hz ↦ ⟨τ_K ⟨z, hz⟩, by
          rw [← hτ_K_val]; exact congrArg Subtype.val (AlgEquiv.congr_fun hτ_K_sq ⟨z, hz⟩)⟩⟩
    have hrange3_K : Set.range (σ_K 3) = Set.range (σ_K 1) := by
      rw [hσ_K3]; change Set.range ((σ_K 1) ∘ τ_K) = Set.range (σ_K 1)
      rw [Set.range_comp, τ_K.surjective.range_eq, Set.image_univ]
    have hσ_K_tilde : IsTildeEmbeddingFamily K σ_K :=
      (isTildeEmbeddingFamily_def K σ_K).mpr
        ⟨hσ_K_bij, hσ_K0, hrange2_K, hrange3_K, τ_K, hτ_K_val, hτ_K_sq, hσ_K3⟩
    let ω : K := e α'₀
    let ψ : K := e β'₀
    have hmin_ω : minpoly ℚ (ω : ℝ) = minpoly ℚ α' := by
      change minpoly ℚ (K.val (e α'₀)) = minpoly ℚ (K'.val α'₀)
      rw [minpoly.algHom_eq K.val K.val.injective, minpoly.algEquiv_eq e α'₀,
        minpoly.algHom_eq K'.val K'.val.injective]
    have hmin_ψ : minpoly ℚ (ψ : ℝ) = minpoly ℚ β' := by
      change minpoly ℚ (K.val (e β'₀)) = minpoly ℚ (K'.val β'₀)
      rw [minpoly.algHom_eq K.val K.val.injective, minpoly.algEquiv_eq e β'₀,
        minpoly.algHom_eq K'.val K'.val.injective]
    have hω_conj : σ_K 2 ω = σ' m (τ' α'₀) := by rw [← hτ_K_val]; simp [τ_K, ω, he_val]
    have hψ_conj : σ_K 2 ψ = σ' m (τ' β'₀) := by rw [← hτ_K_val]; simp [τ_K, ψ, he_val]
    rcases (tildeRelation_def i α' β' γ' (σ' 2 α'₀) (σ' 2 β'₀)).mp hrel with ⟨hpsi', hgam'⟩
    have hγ_map : σ' m γ'₀ = tildeGamma i (ω : ℝ) (σ_K 2 ω) := by
      have hz : (γ'₀ : ℝ) = tildeGamma i (α'₀ : ℝ) ((τ' α'₀ : K') : ℝ) := by
        rw [hτ'_val]; exact hgam'
      have hm := map_tildeGamma (σ' m) i α'₀ (τ' α'₀) γ'₀ hz
      rwa [← he_val α'₀, ← hω_conj] at hm
    have hpsi_map : (ψ : ℝ) + σ_K 2 ψ = tildePsiSum i (ω : ℝ) (σ_K 2 ω) := by
      let s : K' := β'₀ + τ' β'₀
      have hs : (s : ℝ) = tildePsiSum i (α'₀ : ℝ) ((τ' α'₀ : K') : ℝ) := by
        simpa [s, α'₀, β'₀, hτ'_val] using hpsi'
      have hm := map_tildePsiSum (σ' m) i α'₀ (τ' α'₀) s hs
      have hlhs : σ' m s = (ψ : ℝ) + σ_K 2 ψ := by
        change σ' m (β'₀ + τ' β'₀) = _; rw [map_add, ← he_val β'₀, ← hψ_conj]
      rwa [hlhs, ← he_val α'₀, ← hω_conj] at hm
    refine (theorem3Condition_def i α β γ).mpr
      ⟨σ_K, hσ_K_tilde, ω, ψ, hmin_ω ▸ hdeg_α', hmin_ψ ▸ hdeg_β', ?_, hpsi_map⟩
    have hvec_eq : (![1, σ' m α'₀, σ' m β'₀, σ' m γ'₀] : Fin 4 → ℝ) =
        ![1, (ω : ℝ), (ψ : ℝ), tildeGamma i (ω : ℝ) (σ_K 2 ω)] := by
      ext c; fin_cases c <;> simp [ω, ψ, he_val, hγ_map]
    exact hvec_eq ▸ hveq_m

end Papers.arxiv_2212_04758
