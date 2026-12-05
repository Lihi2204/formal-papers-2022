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

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Papers.arxiv_2212_04758.Defs
public import Papers.arxiv_2212_04758.ModelClasses
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Norm.Defs

/-!
# Algebraic Eigenbases, Frame Irrationality, and Eigenvalue Irrationality

Foundational properties of algebraic multidimensional continued fractions for I. A. Tlyustangelov,
*On symmetries of 3-dimensional algebraic continued fractions* (`arXiv:2212.04758v1`), verified
under standard Lean axioms: `GL_n(ℤ)` conjugation and permutation invariance, eigenline uniqueness
and frame irrationality, the correspondence between `ℚ`-bases of totally real number fields and
hyperbolic `SL_n(ℤ)` / `GL_n(ℤ)` eigenframes, irrationality of non-scalar symmetry eigenvalues, and
a quartic minimal-polynomial degree criterion.

## Main declarations

* `Papers.arxiv_2212_04758.IsHyperbolicGL.conj`, `Papers.arxiv_2212_04758.IsAlgebraicCF.map_glZ`
* `Papers.arxiv_2212_04758.IsAssociatedCF.map_glZ`,
  `Papers.arxiv_2212_04758.continuedFraction_comp_perm`,
  `Papers.arxiv_2212_04758.mem_algebraicCFSet_map_glZ_iff`
* `Papers.arxiv_2212_04758.IsAssociatedCF.existsUnique_eigenline_of_eigenvector`,
  `Papers.arxiv_2212_04758.IsAssociatedCF.exists_perm_of_associated`,
  `Papers.arxiv_2212_04758.IsAssociatedCF.isIrrationalFrame`,
  `Papers.arxiv_2212_04758.IsAlgebraicCF.isIrrationalFrame`,
  `Papers.arxiv_2212_04758.IsAlgebraicCF.existsUnique_cons_one`
* `Papers.arxiv_2212_04758.totallyReal_qBasis_iff_exists_hyperbolicSL`,
  `Papers.arxiv_2212_04758.eigenbasis_of_hyperbolicGL`,
  `Papers.arxiv_2212_04758.eigenbasis_of_hyperbolicSL`,
  `Papers.arxiv_2212_04758.IsAlgebraicCF.exists_field_embeddings`,
  `Papers.arxiv_2212_04758.isAlgebraicCF_of_totallyReal_qBasis`
* `Papers.arxiv_2212_04758.not_mem_range_ratCast_of_symZ_eigenvector_at`,
  `Papers.arxiv_2212_04758.not_mem_range_ratCast_of_symZ_eigenvector`,
  `Papers.arxiv_2212_04758.symPerm_ne_self_of_sq_eq_one`,
  `Papers.arxiv_2212_04758.degree_minpoly_eq_four_of_tildeEmbedding`

## Source correspondence

* `main.tex` (`arXiv:2212.04758v1`): Section 1 Proposition 1
  (, `main.tex:173-176`), surrounding definitions
  (`main.tex:180-196`), and Section 3 Lemma 1 (, `main.tex:298-305`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2212_04758
open KleinPolyhedron Matrix IntermediateField NumberField NumberField.InfinitePlace
open scoped IntermediateField NumberField Polynomial

/-! ### `GL_n(ℤ)` conjugation and permutation invariance -/

private theorem charpoly_map_conj_glZ {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (X A : GeneralLinearGroup (Fin n) ℤ) :
    ((X * A * X⁻¹).1.map (Int.castRingHom R)).charpoly =
      (A.1.map (Int.castRingHom R)).charpoly := by
  let f := Int.castRingHom R
  have hdet1 : X.1.det * X⁻¹.1.det = 1 := by
    rw [← det_mul, show X.1 * X⁻¹.1 = 1 from Units.mul_inv X, det_one]
  have hPdet : (X.1.map f).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← f.map_det]; intro h0
    exact zero_ne_one (by rw [Int.cast_eq_zero.mp h0, zero_mul] at hdet1; exact hdet1)
  have hmul : (X * A * X⁻¹).1 * X.1 = X.1 * A.1 := by
    change X.1 * A.1 * X⁻¹.1 * X.1 = X.1 * A.1
    rw [mul_assoc (X.1 * A.1), show X⁻¹.1 * X.1 = 1 from Units.inv_mul X, mul_one]
  have hm := congrArg (·.map f) hmul; rw [Matrix.map_mul, Matrix.map_mul] at hm
  exact charpoly_eq_of_mul_eq_mul hPdet hm

/-- Conjugating a hyperbolic operator in `GL_n(ℤ)` by `X ∈ GL_n(ℤ)` preserves hyperbolicity. -/
theorem IsHyperbolicGL.conj {n : ℕ} (X A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hA : IsHyperbolicGL A) : IsHyperbolicGL (X * A * X⁻¹) := by
  rw [isHyperbolicGL_iff] at hA ⊢; rwa [charpoly_map_conj_glZ X A, charpoly_map_conj_glZ X A]

/-- Mapping an eigenline frame of `A` by `X ∈ GL_n(ℤ)` gives an associated frame of `X * A * X⁻¹`.
-/
theorem IsAssociatedCF.map_glZ {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (X : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (h : IsAssociatedCF A l) :
    IsAssociatedCF (X * A * X⁻¹) (fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i)) := by
  rcases isAssociatedCF_iff.mp h with ⟨hA, hframe⟩
  rcases isEigenlineFrame_iff.mp hframe with ⟨hlf, heig⟩
  rcases isLineFrame_iff.mp hlf with ⟨hf, hs⟩
  refine isAssociatedCF_iff.mpr ⟨IsHyperbolicGL.conj X A hA, isEigenlineFrame_iff.mpr
    ⟨isLineFrame_iff.mpr ⟨fun i ↦ ((glZLinearEquiv X).toLinearEquiv.finrank_map_eq (l i)).trans
      (hf i), ?_⟩, fun i ↦ ?_⟩⟩
  · rw [← Submodule.map_iSup, hs, Submodule.map_top]; exact (glZLinearEquiv X).toLinearEquiv.range
  · rcases heig i with ⟨μ, hμ⟩; refine ⟨μ, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    change glZLinearEquiv (X * A * X⁻¹) (glZLinearEquiv X x) = μ • glZLinearEquiv X x
    have hinv : glZLinearEquiv X⁻¹ (glZLinearEquiv X x) = x := by
      rw [← glZLinearEquiv_symm, ContinuousLinearEquiv.symm_apply_apply]
    rw [glZLinearEquiv_mul, glZLinearEquiv_mul, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.trans_apply, hinv, hμ x hx, map_smul]

/-- Mapping the lines of an algebraic continued fraction by `X ∈ GL_n(ℤ)` preserves algebraicity. -/
theorem IsAlgebraicCF.map_glZ {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (X : Matrix.GeneralLinearGroup (Fin n) ℤ) (hl : IsAlgebraicCF l) :
    IsAlgebraicCF (fun i ↦ Submodule.map (glZLinearEquiv X).toLinearMap (l i)) := by
  rcases isAlgebraicCF_iff.mp hl with ⟨A, hA⟩
  exact isAlgebraicCF_iff.mpr ⟨X * A * X⁻¹, hA.map_glZ X⟩

private theorem coneOfRays_comp_equiv {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n → (Fin n → ℝ)) :
    coneOfRays (fun i ↦ v (π i)) = coneOfRays v := by
  ext x; simp only [coneOfRays_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨c, hc, hx⟩ ↦ ⟨fun k ↦ c (π.symm k), fun k ↦ hc (π.symm k),
      hx.trans ((Equiv.sum_comp π.symm (fun i ↦ c i • v (π i))).symm.trans (by simp))⟩,
    fun ⟨c, hc, hx⟩ ↦ ⟨fun i ↦ c (π i), fun i ↦ hc (π i),
      hx.trans (Equiv.sum_comp π (fun k ↦ c k • v k)).symm⟩⟩

/-- Reindexing a family of lines by a permutation preserves its continued fraction. -/
theorem continuedFraction_comp_perm {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (π : Equiv.Perm (Fin n)) : continuedFraction (l ∘ π) = continuedFraction l := by
  have hcones : simplicialCones (l ∘ π) = simplicialCones l := by
    ext C; simp only [simplicialCones_def, Set.mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun ⟨v, hv, hC⟩ ↦ ⟨fun k ↦ v (π.symm k),
        fun k ↦ ⟨(hv (π.symm k)).1, by simpa using (hv (π.symm k)).2⟩,
        hC.trans (coneOfRays_comp_equiv π.symm v).symm⟩,
      fun ⟨v, hv, hC⟩ ↦ ⟨fun i ↦ v (π i), fun i ↦ ⟨(hv (π i)).1, (hv (π i)).2⟩,
        hC.trans (coneOfRays_comp_equiv π v).symm⟩⟩
  rw [continuedFraction_def, continuedFraction_def, hcones]

/-- Permuting an eigenline frame associated with `A` preserves `IsAssociatedCF A`. -/
theorem IsAssociatedCF.comp_perm {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (h : IsAssociatedCF A l) (π : Equiv.Perm (Fin n)) :
    IsAssociatedCF A (l ∘ π) := by
  rcases isAssociatedCF_iff.mp h with ⟨hA, hframe⟩
  rcases isEigenlineFrame_iff.mp hframe with ⟨hlf, heig⟩
  rcases isLineFrame_iff.mp hlf with ⟨hf, hs⟩
  exact isAssociatedCF_iff.mpr ⟨hA, isEigenlineFrame_iff.mpr
    ⟨isLineFrame_iff.mpr ⟨fun i ↦ hf (π i), (Equiv.iSup_comp π).trans hs⟩, fun i ↦ heig (π i)⟩⟩

/-- Permuting the lines of an algebraic continued fraction preserves `IsAlgebraicCF`. -/
theorem IsAlgebraicCF.comp_perm {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (π : Equiv.Perm (Fin n)) : IsAlgebraicCF (l ∘ π) := by
  rcases isAlgebraicCF_iff.mp hl with ⟨A, hA⟩; exact isAlgebraicCF_iff.mpr ⟨A, hA.comp_perm π⟩

/-- The set `algebraicCFSet d` is invariant under the natural action of `GL_{d+1}(ℤ)`. -/
theorem mem_algebraicCFSet_map_glZ_iff {d : ℕ} (X : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ)
    (S : Set (Fin (d + 1) → ℝ)) :
    glZLinearEquiv X '' S ∈ algebraicCFSet d ↔ S ∈ algebraicCFSet d := by
  have himp : ∀ (Y : GeneralLinearGroup (Fin (d + 1)) ℤ) (T : Set (Fin (d + 1) → ℝ)),
      T ∈ algebraicCFSet d → glZLinearEquiv Y '' T ∈ algebraicCFSet d := by
    intro Y T hT; rw [algebraicCFSet_def] at hT ⊢; rcases hT with ⟨l, hl, rfl⟩
    exact ⟨fun i ↦ Submodule.map (glZLinearEquiv Y).toLinearMap (l i),
      hl.map_glZ Y, glZLinearEquiv_image_continuedFraction Y l⟩
  refine ⟨fun h ↦ ?_, himp X S⟩; have h' := himp X⁻¹ (glZLinearEquiv X '' S) h
  have hcomp : (glZLinearEquiv X⁻¹ : (Fin (d + 1) → ℝ) → _) ∘ glZLinearEquiv X = id := by
    funext x; change glZLinearEquiv X⁻¹ (glZLinearEquiv X x) = x
    rw [← glZLinearEquiv_symm, ContinuousLinearEquiv.symm_apply_apply]
  rwa [← Set.image_comp, hcomp, Set.image_id] at h'

/-! ### Rational invariant subspaces, eigenline uniqueness, and irrationality -/

/-- Every hyperbolic operator in `GL_n(ℤ)` acts on a positive-dimensional ambient space. -/
theorem IsHyperbolicGL.pos {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ}
    (hA : IsHyperbolicGL A) : 0 < n := by
  by_contra h; have hn0 := Nat.eq_zero_of_not_pos h; subst hn0
  have hirr := (isHyperbolicGL_iff.mp hA).1; rw [charpoly_isEmpty] at hirr
  exact hirr.not_isUnit isUnit_one

private theorem charpoly_map_rat_eq_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    ((M.map (Int.castRingHom ℚ)).charpoly).map (algebraMap ℚ ℝ) =
      (M.map (Int.castRingHom ℝ)).charpoly := by
  rw [← charpoly_map, Matrix.map_map,
    show ((algebraMap ℚ ℝ) ∘ (Int.castRingHom ℚ)) = (Int.castRingHom ℝ : ℤ → ℝ) by ext; simp]

private theorem aeval_mulVec_sum_X_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (c w : Fin n → ℚ) :
    (Polynomial.aeval M (∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ))) *ᵥ w =
      ∑ k : Fin n, c k • ((M ^ (k : ℕ)) *ᵥ w) := by
  have hsum : Polynomial.aeval M (∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)) =
      ∑ k : Fin n, c k • (M ^ (k : ℕ)) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  rw [hsum]; ext i; simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

private theorem eq_bot_or_eq_top_of_irreducible_charpoly {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hM : Irreducible M.charpoly) (W : Submodule ℚ (Fin n → ℚ)) (hinv : ∀ w ∈ W, M *ᵥ w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_contra! hboth; rcases hboth with ⟨hne_bot, hne_top⟩
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hlt : Module.finrank ℚ W < n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hne_top
  have hpow : ∀ m : ℕ, (M ^ m) *ᵥ w ∈ W := fun m ↦ by
    induction m with
    | zero => simpa using hwW
    | succ m ih => rw [pow_succ', ← mulVec_mulVec]; exact hinv _ ih
  have hnot_li : ¬ LinearIndependent ℚ (fun k : Fin n ↦ (⟨(M ^ (k : ℕ)) *ᵥ w, hpow k⟩ : W)) :=
    fun hli ↦ not_le_of_gt hlt (by simpa using hli.fintype_card_le_finrank)
  rcases Fintype.not_linearIndependent_iff.mp hnot_li with ⟨c, hc_sum, k₀, hck₀⟩
  have hc_vec : ∑ k : Fin n, c k • ((M ^ (k : ℕ)) *ᵥ w) = 0 := by
    simpa using congrArg Subtype.val hc_sum
  let P : ℚ[X] := ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
  have hP_coeff : P.coeff (k₀ : ℕ) = c k₀ := by
    change Polynomial.lcoeff ℚ (k₀ : ℕ) P = c k₀
    simp [P, map_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]
  have hP_ne : P ≠ 0 := fun h0 ↦ hck₀ (by simpa [h0] using hP_coeff.symm)
  have hP_deg : P.natDegree < n := by
    have hn_pos : 0 < n := Nat.zero_le _ |>.trans_lt k₀.2
    have hle : P.natDegree ≤ n - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (c k) k).trans (Nat.le_sub_one_of_lt k.2)
    omega
  have hndvd : ¬ (M.charpoly ∣ P) := fun hdvd ↦ by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hP_ne
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin] at hle; omega
  rcases hM.coprime_iff_not_dvd.mpr hndvd with ⟨a, b, hab⟩
  have haeval := congrArg (Polynomial.aeval M) hab
  simp only [map_add, map_mul, map_one, aeval_self_charpoly, mul_zero, zero_add] at haeval
  have hw_eq : w = (Polynomial.aeval M b) *ᵥ ((Polynomial.aeval M P) *ᵥ w) := by
    rw [mulVec_mulVec, haeval, one_mulVec]
  rw [aeval_mulVec_sum_X_pow, hc_vec, mulVec_zero] at hw_eq; exact hw0 hw_eq

private theorem comap_linearCombination_eq_bot_or_top {n : ℕ} {A : GeneralLinearGroup (Fin n) ℤ}
    (hA : IsHyperbolicGL A) {v : Fin n → ℝ} {μ : ℝ} (hμ : glZLinearEquiv A v = μ • v)
    (S : Submodule ℚ ℝ) (hS : ∀ x ∈ S, μ * x ∈ S) :
    Submodule.comap (Fintype.linearCombination ℚ v) S = ⊥ ∨
      Submodule.comap (Fintype.linearCombination ℚ v) S = ⊤ := by
  let φ : (Fin n → ℚ) →ₗ[ℚ] ℝ := Fintype.linearCombination ℚ v
  have hdot : ∀ w : Fin n → ℚ, φ ((A.1.map (Int.castRingHom ℚ))ᵀ *ᵥ w) = μ * φ w := fun w ↦ by
    have hcalc : ∑ j : Fin n, (((A.1.map (Int.castRingHom ℚ))ᵀ *ᵥ w) j : ℝ) * v j =
        ∑ i : Fin n, (w i : ℝ) * (glZLinearEquiv A v i) := by
      simp only [mulVec, dotProduct, transpose_apply, map_apply, Int.coe_castRingHom,
        glZLinearEquiv_apply]; push_cast; simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [φ, Fintype.linearCombination_apply, Rat.smul_def]; rw [hcalc, hμ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hM : Irreducible ((A.1.map (Int.castRingHom ℚ))ᵀ).charpoly := by
    rw [charpoly_transpose]; exact (isHyperbolicGL_iff.mp hA).1
  exact eq_bot_or_eq_top_of_irreducible_charpoly hM (Submodule.comap φ S) fun w hw ↦ by
    change φ (_ *ᵥ w) ∈ S; rw [hdot w]; exact hS (φ w) hw

private theorem linearIndependent_rat_of_hyperbolicGL_eigenvector {n : ℕ}
    {A : GeneralLinearGroup (Fin n) ℤ} (hA : IsHyperbolicGL A) {v : Fin n → ℝ}
    (hv : v ≠ 0) {μ : ℝ} (hμ : glZLinearEquiv A v = μ • v) : LinearIndependent ℚ v := by
  let φ : (Fin n → ℚ) →ₗ[ℚ] ℝ := Fintype.linearCombination ℚ v
  have hne_top : Submodule.comap φ ⊥ ≠ ⊤ := by
    rcases Function.ne_iff.mp hv with ⟨j₀, hj₀⟩; intro htop
    have hmem : (Pi.single j₀ (1 : ℚ) : Fin n → ℚ) ∈ Submodule.comap φ ⊥ := by rw [htop]; trivial
    simp only [Submodule.mem_comap, Submodule.mem_bot, φ, Fintype.linearCombination_apply,
      Rat.smul_def, Pi.single_apply, apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmem; exact hj₀ hmem
  have hbot := (comap_linearCombination_eq_bot_or_top hA hμ ⊥ (by simp)).resolve_right hne_top
  exact Fintype.linearIndependent_iff.mpr fun w hw ↦ by
    have hm : w ∈ Submodule.comap φ ⊥ := by simpa [φ, Fintype.linearCombination_apply] using hw
    rw [hbot, Submodule.mem_bot] at hm; exact congrFun hm

private theorem charpoly_eq_prod_of_basis_eigenvectors {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) {μ : Fin n → ℝ} (heig : ∀ i, M *ᵥ b i = μ i • b i) :
    M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i)) := by
  let B : Matrix (Fin n) (Fin n) ℝ := of fun r i ↦ b i r
  let Cmat : Matrix (Fin n) (Fin n) ℝ := of fun i c ↦ b.repr (Pi.single c 1) i
  have hBC : B * Cmat = 1 := by
    ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [B, Cmat, Pi.single_apply, mul_comm, eq_comm]
      using congrFun (b.sum_repr (Pi.single c (1 : ℝ))) r
  have hBdet : B.det ≠ 0 := fun h0 ↦ by
    have hd := congrArg Matrix.det hBC; rw [det_mul, h0, zero_mul, det_one] at hd
    exact zero_ne_one hd
  have hMB : M * B = B * diagonal μ := by
    ext r i; rw [Matrix.mul_apply, Matrix.mul_apply]
    simpa [B, mulVec, dotProduct, Matrix.diagonal_apply, mul_comm]
      using congrFun (heig i) r
  rw [charpoly_eq_of_mul_eq_mul hBdet hMB, charpoly_diagonal]

/-- Every nonzero real eigenvector of a hyperbolic operator `A` spans a unique line of any
eigenline frame associated with `A`. -/
theorem IsAssociatedCF.existsUnique_eigenline_of_eigenvector {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) ℤ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (h : IsAssociatedCF A l) {v : Fin n → ℝ} (hv : v ≠ 0) {μ : ℝ}
    (hμ : glZLinearEquiv A v = μ • v) : ∃! i : Fin n, l i = ℝ ∙ v := by
  rcases isAssociatedCF_iff.mp h with ⟨hA, hframe⟩
  rcases isEigenlineFrame_iff.mp hframe with ⟨hlf, heig⟩
  obtain ⟨b, hb⟩ := hlf.exists_basis; choose μf hμf using heig
  have hb_eig : ∀ i, (A.1.map (Int.cast : ℤ → ℝ)) *ᵥ b i = μf i • b i := fun i ↦ by
    simpa [glZLinearEquiv_apply] using hμf i (b i) (hb i ▸ Submodule.mem_span_singleton_self (b i))
  have hsep : (∏ i : Fin n, (Polynomial.X - Polynomial.C (μf i))).Separable := by
    rw [← charpoly_eq_prod_of_basis_eigenvectors _ b hb_eig,
      show A.1.map (Int.cast : ℤ → ℝ) = A.1.map (Int.castRingHom ℝ) from rfl,
      ← charpoly_map_rat_eq_real A.1, Polynomial.separable_map]
    exact (isHyperbolicGL_iff.mp hA).1.separable
  have hinj := hsep.injective_of_prod_X_sub_C; have hv_sum := (b.sum_repr v).symm
  have hAv : glZLinearEquiv A v = ∑ i : Fin n, (b.repr v i * μf i) • b i := by
    conv_lhs => rw [hv_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, hμf i (b i) (hb i ▸ Submodule.mem_span_singleton_self (b i)), smul_smul]
  have hμv : μ • v = ∑ i : Fin n, (b.repr v i * μ) • b i := by
    conv_lhs => rw [hv_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm]
  have hrepr_eq : ∀ i, b.repr v i * μf i = b.repr v i * μ := fun i ↦ by
    simpa [map_sum, Finsupp.single_apply] using
      congrArg (b.repr · i) (hAv.symm.trans (hμ.trans hμv))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, b.repr v i₀ ≠ 0 := by
    by_contra! hall; exact hv (b.repr.injective (by ext i; simp [hall i]))
  have hμ_eq : μf i₀ = μ := mul_left_cancel₀ hi₀ (hrepr_eq i₀)
  have hother : ∀ j, j ≠ i₀ → b.repr v j = 0 := fun j hj ↦
    (mul_eq_zero.mp (show b.repr v j * (μf j - μ) = 0 by linarith [hrepr_eq j])).resolve_right
      (sub_ne_zero.mpr (hμ_eq ▸ hinj.ne hj))
  have hv_single : v = b.repr v i₀ • b i₀ := by
    conv_lhs => rw [hv_sum]
    exact Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hother j hj, zero_smul])
      (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem)
  have hspan_eq : l i₀ = ℝ ∙ v := by
    rw [hb i₀, hv_single]; exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hi₀) (b i₀)).symm
  exact ⟨i₀, hspan_eq, fun j hj ↦ hlf.injective (hj.trans hspan_eq.symm)⟩

/-- Any two eigenline frames associated with the same hyperbolic operator differ by a permutation.
-/
theorem IsAssociatedCF.exists_perm_of_associated {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ}
    {l l' : Fin n → Submodule ℝ (Fin n → ℝ)} (h : IsAssociatedCF A l) (h' : IsAssociatedCF A l') :
    ∃ π : Equiv.Perm (Fin n), l' = l ∘ π := by
  rcases isEigenlineFrame_iff.mp (isAssociatedCF_iff.mp h').2 with ⟨hlf', heig'⟩
  obtain ⟨b', hb'⟩ := hlf'.exists_basis
  have hex : ∀ j : Fin n, ∃ i : Fin n, l i = l' j := fun j ↦ by
    rcases heig' j with ⟨μ, hμ⟩
    obtain ⟨i, hi, _⟩ := h.existsUnique_eigenline_of_eigenvector (b'.ne_zero j)
      (hμ (b' j) (hb' j ▸ Submodule.mem_span_singleton_self (b' j)))
    exact ⟨i, hi.trans (hb' j).symm⟩
  choose f hf using hex
  have hfinj : Function.Injective f := fun j₁ j₂ heq ↦
    hlf'.injective ((hf j₁).symm.trans ((congrArg l heq).trans (hf j₂)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), funext fun j ↦ (hf j).symm⟩

/-- All eigenline frames associated with the same hyperbolic operator define the same continued
fraction. -/
theorem IsAssociatedCF.continuedFraction_eq {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ}
    {l l' : Fin n → Submodule ℝ (Fin n → ℝ)} (h : IsAssociatedCF A l) (h' : IsAssociatedCF A l') :
    continuedFraction l = continuedFraction l' := by
  rcases h.exists_perm_of_associated h' with ⟨π, rfl⟩; exact (continuedFraction_comp_perm l π).symm

/-- Every eigenline frame associated with a hyperbolic operator in `GL_n(ℤ)` is irrational. -/
theorem IsAssociatedCF.isIrrationalFrame {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (h : IsAssociatedCF A l) : IsIrrationalFrame l := by
  rcases isAssociatedCF_iff.mp h with ⟨hA, hframe⟩
  rcases isEigenlineFrame_iff.mp hframe with ⟨hlf, heig⟩
  refine isIrrationalFrame_iff.mpr ⟨hlf, fun i ↦ ?_⟩; obtain ⟨b, hb⟩ := hlf.exists_basis
  have hH_inv : ∀ x ∈ hyperfaceSpan l i, glZLinearEquiv A x ∈ hyperfaceSpan l i := by
    have hle : Submodule.map (glZLinearEquiv A).toLinearMap (hyperfaceSpan l i) ≤
        hyperfaceSpan l i := by
      rw [hyperfaceSpan_def, Submodule.map_iSup]; refine iSup_le fun j ↦ ?_
      rw [Submodule.map_iSup]; refine iSup_le fun hj ↦ ?_
      rcases heig j with ⟨μ, hμ⟩; rintro _ ⟨x, hx, rfl⟩
      change glZLinearEquiv A x ∈ ⨆ k, ⨆ (_ : k ≠ i), l k
      rw [hμ x hx]; exact (le_iSup₂ (f := fun k (_ : k ≠ i) ↦ l k) j hj) ((l j).smul_mem μ hx)
    exact fun x hx ↦ hle ⟨x, hx, rfl⟩
  let ιQR : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℝ) :=
    LinearMap.pi fun r ↦ (Algebra.linearMap ℚ ℝ).comp (LinearMap.proj r)
  let W : Submodule ℚ (Fin n → ℚ) := Submodule.comap ιQR ((hyperfaceSpan l i).restrictScalars ℚ)
  have hW_inv : ∀ w ∈ W, (A.1.map (Int.castRingHom ℚ)) *ᵥ w ∈ W := fun w hw ↦ by
    change ιQR ((A.1.map (Int.castRingHom ℚ)) *ᵥ w) ∈ hyperfaceSpan l i
    rw [show ιQR ((A.1.map (Int.castRingHom ℚ)) *ᵥ w) = glZLinearEquiv A (ιQR w) by
      ext r; simp [ιQR, glZLinearEquiv_apply, mulVec, dotProduct]]; exact hH_inv (ιQR w) hw
  have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
    have hspan_top : hyperfaceSpan l i = ⊤ := by
      rw [eq_top_iff]; intro x _
      rw [show x = ∑ r : Fin n, x r • ιQR (Pi.single r 1) by
        ext k; simp [ιQR, Pi.single_apply, mul_ite]]
      refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
      have hm : (Pi.single r (1 : ℚ) : Fin n → ℚ) ∈ W := by rw [htop]; trivial
      exact hm
    have hmem : b i ∈ hyperfaceSpan l i := by rw [hspan_top]; trivial
    rw [mem_hyperfaceSpan_basis_iff b hb i] at hmem; simp at hmem
  have hW_bot := (eq_bot_or_eq_top_of_irreducible_charpoly (isHyperbolicGL_iff.mp hA).1 W
    hW_inv).resolve_right hW_ne_top
  ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_integerLattice_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, fun hx ↦ hx ▸ ⟨(hyperfaceSpan l i).zero_mem, 0, by ext; simp⟩⟩; rintro ⟨hxH, z, rfl⟩
  have hzW : (fun r : Fin n ↦ (z r : ℚ)) ∈ W := by
    change (fun r : Fin n ↦ ((z r : ℚ) : ℝ)) ∈ hyperfaceSpan l i; simpa using hxH
  rw [hW_bot, Submodule.mem_bot] at hzW
  ext r; have hzr : z r = 0 := by simpa using congrFun hzW r
  simp [hzr]

/-- Every algebraic continued-fraction line frame is an irrational frame. -/
theorem IsAlgebraicCF.isIrrationalFrame {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) : IsIrrationalFrame l := by
  rcases isAlgebraicCF_iff.mp hl with ⟨A, hA⟩; exact hA.isIrrationalFrame

/-- Each line `l i` of a `d`-dimensional algebraic continued fraction has a unique generator with
leading coordinate `1`. -/
theorem IsAlgebraicCF.existsUnique_cons_one {d : ℕ}
    {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)} (hl : IsAlgebraicCF l) (i : Fin (d + 1)) :
    ∃! α : Fin d → ℝ, l i = ℝ ∙ Fin.cons 1 α := by
  rcases isAlgebraicCF_iff.mp hl with ⟨A, hA⟩; rcases isAssociatedCF_iff.mp hA with ⟨hAhyp, hframe⟩
  rcases isEigenlineFrame_iff.mp hframe with ⟨hlf, heig⟩; obtain ⟨b, hb⟩ := hlf.exists_basis
  rcases heig i with ⟨μ, hμ⟩
  have hb0 : b i 0 ≠ 0 := (linearIndependent_rat_of_hyperbolicGL_eigenvector hAhyp (b.ne_zero i)
    (hμ (b i) (hb i ▸ Submodule.mem_span_singleton_self (b i)))).ne_zero 0
  let α : Fin d → ℝ := fun j ↦ (b i 0)⁻¹ * b i j.succ
  have hcons : (Fin.cons 1 α : Fin (d + 1) → ℝ) = (b i 0)⁻¹ • b i := by
    ext k; exact Fin.cases (by simp [inv_mul_cancel₀ hb0]) (fun j ↦ by simp [α]) k
  have hl_eq : l i = ℝ ∙ (Fin.cons 1 α : Fin (d + 1) → ℝ) := by
    rw [hb i, hcons, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hb0))]
  refine ⟨α, hl_eq, fun α' hα' ↦ ?_⟩
  have hmem : (Fin.cons 1 α' : Fin (d + 1) → ℝ) ∈ ℝ ∙ (Fin.cons 1 α : Fin (d + 1) → ℝ) := by
    rw [← hl_eq, hα']; exact Submodule.mem_span_singleton_self _
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have hc1 : c = 1 := by simpa using congrFun hc 0
  subst hc1; rw [one_smul] at hc; ext j; simpa using (congrFun hc j.succ).symm

/-! ### Totally real number fields and hyperbolic `GL_n(ℤ)` / `SL_n(ℤ)` eigenbases -/

private noncomputable def ringHomRealEquivRealComplex (K : Type*) [Field K] :
    (K →+* ℝ) ≃ { φ : K →+* ℂ // ComplexEmbedding.IsReal φ } where
  toFun σ := ⟨Complex.ofRealHom.comp σ, by
    rw [ComplexEmbedding.isReal_iff]; ext x; simp [ComplexEmbedding.conjugate_coe_eq]⟩
  invFun φ := φ.2.embedding
  left_inv σ := by
    ext x; exact Complex.ofReal_injective (by simp [ComplexEmbedding.IsReal.coe_embedding_apply])
  right_inv φ :=
    Subtype.ext <| RingHom.ext fun x ↦ ComplexEmbedding.IsReal.coe_embedding_apply φ.2 x

private theorem card_ringHom_real_eq_nrRealPlaces (K : Type*) [Field K] [NumberField K] :
    Fintype.card (K →+* ℝ) = nrRealPlaces K := by
  classical
  let instFin : Fintype (K →+* ℝ) := Fintype.ofEquiv _ (ringHomRealEquivRealComplex K).symm
  convert (Fintype.card_congr (ringHomRealEquivRealComplex K)).trans (card_real_embeddings K)

private theorem isEigenlineFrame_and_splits_of_field_mul {d : ℕ} {K : Type*} [Field K]
    [NumberField K] (A : GeneralLinearGroup (Fin (d + 1)) ℤ) (bK : Fin (d + 1) → K)
    (hb0 : bK 0 = 1) {η : K} (hprim : ℚ⟮η⟯ = ⊤) (hmul : ∀ j, ∑ k, (A.1 j k : K) * bK k = η * bK j)
    {σ : Fin (d + 1) → (K →+* ℝ)} (hσ : Function.Bijective σ) :
    IsEigenlineFrame A (fun i ↦ ℝ ∙ Fin.cons 1 (fun r ↦ σ i (bK r.succ))) ∧
      ((A.1.map (Int.castRingHom ℝ)).charpoly).Splits := by
  let w : Fin (d + 1) → (Fin (d + 1) → ℝ) := fun i ↦ Fin.cons (1 : ℝ) (fun r ↦ σ i (bK r.succ))
  have hw_eq : ∀ i k, w i k = σ i (bK k) := fun i k ↦
    Fin.cases (by change (1 : ℝ) = σ i (bK 0); rw [hb0, map_one]) (fun _ ↦ rfl) k
  have hw_eig : ∀ i, glZLinearEquiv A (w i) = σ i η • w i := fun i ↦ by
    ext j; simpa [glZLinearEquiv_apply, mulVec, dotProduct, hw_eq i, map_sum, map_mul]
      using congrArg (σ i) (hmul j)
  have hw_ne : ∀ i, w i ≠ 0 := fun i h0 ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [hw_eq i 0, hb0] using (congrFun h0 0).symm)
  have hμ_inj : Function.Injective (fun i ↦ σ i η) := by
    intro i₁ i₂ heq; apply hσ.injective
    have hadj : Algebra.adjoin ℚ ({η} : Set K) = ⊤ := by
      rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic η), hprim]
      rfl
    have hmem_eq : η ∈ AlgHom.equalizer (σ i₁).toRatAlgHom (σ i₂).toRatAlgHom := heq
    have hle := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hmem_eq)
    rw [hadj] at hle; ext x; exact hle Algebra.mem_top
  have hw_li : LinearIndependent ℝ w := Module.End.eigenvectors_linearIndependent'
    (glZLinearEquiv A).toLinearMap (fun i ↦ σ i η) hμ_inj w
    fun i ↦ ⟨Module.End.mem_eigenspace_iff.mpr (hw_eig i), hw_ne i⟩
  let bw : Module.Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ) :=
    Module.Basis.mk hw_li (hw_li.span_eq_top_of_card_eq_finrank (by simp)).ge
  refine ⟨isEigenlineFrame_iff.mpr ⟨?_, fun i ↦ ⟨σ i η, fun x hx ↦ ?_⟩⟩, ?_⟩
  · convert isLineFrame_of_basis bw using 1; ext i; simp [bw, w]
  · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; rw [map_smul, hw_eig i, smul_comm]
  · have hbw_eig : ∀ i, (A.1.map (Int.cast : ℤ → ℝ)) *ᵥ bw i = σ i η • bw i := fun i ↦ by
      simpa [bw, glZLinearEquiv_apply] using hw_eig i
    rw [show A.1.map (Int.castRingHom ℝ) = A.1.map (Int.cast : ℤ → ℝ) from rfl,
      charpoly_eq_prod_of_basis_eigenvectors _ bw hbw_eig]
    exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (σ i η)

private theorem exists_hyperbolicSL_and_eigenlineFrame {d : ℕ} (K : IntermediateField ℚ ℝ)
    [NumberField K] [IsTotallyReal K] {α : Fin d → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) α))
    (hspan : Submodule.span ℚ (Set.range (Fin.cons (1 : ℝ) α)) = K.toSubmodule) :
    ∃ (A : SpecialLinearGroup (Fin (d + 1)) ℤ) (η : K), IsHyperbolicSL A ∧
      glZLinearEquiv (slToGL A) (Fin.cons 1 α) = (η : ℝ) • Fin.cons 1 α ∧
      ∀ {σ : Fin (d + 1) → (K →+* ℝ)}, Function.Bijective σ →
        IsEigenlineFrame (slToGL A) (fun i ↦ ℝ ∙ Fin.cons 1 (fun j ↦ σ i ⟨α j, by
          change (Fin.cons (1 : ℝ) α : Fin (d + 1) → ℝ) j.succ ∈ K.toSubmodule
          rw [← hspan]; exact Submodule.subset_span ⟨j.succ, rfl⟩⟩)) := by
  classical
  let bK : Fin (d + 1) → K := fun k ↦ ⟨(Fin.cons (1 : ℝ) α : Fin (d + 1) → ℝ) k, by
    change (Fin.cons (1 : ℝ) α : Fin (d + 1) → ℝ) k ∈ K.toSubmodule
    rw [← hspan]; exact Submodule.subset_span ⟨k, rfl⟩⟩
  have hbK_li : LinearIndependent ℚ bK := Fintype.linearIndependent_iff.mpr fun c hc ↦
    Fintype.linearIndependent_iff.mp hli c (by simpa [bK] using congrArg (K.val : K → ℝ) hc)
  have hbK_span : Submodule.span ℚ (Set.range bK) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hxK⟩ _
    have hx_sp : x ∈ Submodule.span ℚ (Set.range (Fin.cons (1 : ℝ) α)) := hspan ▸ hxK
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_sp ⊢
    rcases hx_sp with ⟨c, rfl⟩; exact ⟨c, Subtype.ext (by simp [bK])⟩
  let bQ : Module.Basis (Fin (d + 1)) ℚ K := Module.Basis.mk hbK_li hbK_span.ge
  have hbQ_apply : ∀ k, bQ k = bK k := fun k ↦ by simp [bQ]
  have hfinrank : Module.finrank ℚ K = d + 1 := by
    rw [Module.finrank_eq_card_basis bQ, Fintype.card_fin]
  let w₁ : InfinitePlace K := InfinitePlace.mk (Complex.ofRealHom.comp K.val.toRingHom)
  obtain ⟨u, hu_log⟩ := Units.dirichletUnitTheorem.exists_unit K w₁
  let v : (𝓞 K)ˣ := u ^ 2; let eZ := RingOfIntegers.basis K
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let denFn : ι → Fin (d + 1) → Fin (d + 1) → ℕ := fun i' j' k' ↦
    (bQ.repr ((eZ i' : K) * bQ j') k').den
  let N : ℕ := ∏ i : ι, ∏ j : Fin (d + 1), ∏ k : Fin (d + 1), denFn i j k
  have hN_nz : NeZero N := ⟨(Finset.prod_pos fun _ _ ↦
    Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Rat.den_pos _).ne'⟩
  let modMap : ℕ → (ι → ZMod N) := fun r i ↦ (eZ.repr (v ^ r : 𝓞 K) i : ZMod N)
  obtain ⟨r₁, r₂, hr_ne, hmod_eq⟩ := Finite.exists_ne_map_eq_of_infinite modMap
  obtain ⟨m, hm_pos, hm_dvd⟩ : ∃ m : ℕ, 0 < m ∧
      ∀ i : ι, (N : ℤ) ∣ eZ.repr (((v ^ m : (𝓞 K)ˣ) : 𝓞 K) - 1) i := by
    suffices ∀ a b : ℕ, a < b → modMap a = modMap b →
        ∃ m : ℕ, 0 < m ∧ ∀ i : ι, (N : ℤ) ∣ eZ.repr (((v ^ m : (𝓞 K)ˣ) : 𝓞 K) - 1) i by
      rcases lt_or_gt_of_ne hr_ne with h | h
      · exact this _ _ h hmod_eq
      · exact this _ _ h hmod_eq.symm
    intro a b hab heq; refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
    have hdvd_diff : ∀ i : ι,
        (N : ℤ) ∣ eZ.repr (((v ^ b : (𝓞 K)ˣ) : 𝓞 K) - ((v ^ a : (𝓞 K)ˣ) : 𝓞 K)) i := fun i ↦ by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, map_sub, Finsupp.sub_apply, Int.cast_sub,
        sub_eq_zero]; exact congrFun heq.symm i
    choose q hq using hdvd_diff; let y : 𝓞 K := ∑ i : ι, q i • eZ i
    have hdiff_eq : ((v ^ b : (𝓞 K)ˣ) : 𝓞 K) - ((v ^ a : (𝓞 K)ˣ) : 𝓞 K) = (N : ℤ) • y := by
      conv_lhs => rw [← eZ.sum_repr (((v ^ b : (𝓞 K)ˣ) : 𝓞 K) - ((v ^ a : (𝓞 K)ˣ) : 𝓞 K))]
      simp only [y, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hq i, mul_smul]
    have hmul_inv : ((v ^ (b - a) : (𝓞 K)ˣ) : 𝓞 K) - 1 = (N : ℤ) • (y * ↑((v ^ a)⁻¹ : (𝓞 K)ˣ)) := by
      have hvb : v ^ b = v ^ (b - a) * v ^ a := by rw [← pow_add, Nat.sub_add_cancel hab.le]
      calc ((v ^ (b - a) : (𝓞 K)ˣ) : 𝓞 K) - 1
          = (((v ^ b : (𝓞 K)ˣ) : 𝓞 K) - ((v ^ a : (𝓞 K)ˣ) : 𝓞 K)) * ↑((v ^ a)⁻¹ : (𝓞 K)ˣ) := by
            rw [hvb, Units.val_mul, sub_mul, mul_assoc, Units.mul_inv, mul_one]
        _ = (N : ℤ) • (y * ↑((v ^ a)⁻¹ : (𝓞 K)ˣ)) := by rw [hdiff_eq, smul_mul_assoc]
    intro i; rw [hmul_inv, map_zsmul, Finsupp.smul_apply, smul_eq_mul]; exact dvd_mul_right _ _
  let ηu : (𝓞 K)ˣ := v ^ m
  have hη_prim : ℚ⟮(ηu : K)⟯ = ⊤ := by
    refine is_primitive_element_of_infinitePlace_lt (x := (ηu : 𝓞 K)) (w := w₁)
      (Units.ne_zero ηu) (fun w' hw' ↦ ?_) (Or.inl (IsTotallyReal.isReal w₁))
    have hu_lt := (Real.log_neg_iff (Units.pos_at_place u w')).mp (hu_log w' hw')
    change w' (ηu : K) < 1; rw [show (ηu : K) = (u : K) ^ (2 * m) by simp [ηu, v, ← pow_mul],
      map_pow]; exact pow_lt_one₀ (apply_nonneg w' _) hu_lt (by omega)
  have hrepr_int : ∀ j k : Fin (d + 1), ∃ z : ℤ, (z : ℚ) = bQ.repr ((ηu : K) * bQ j) k := by
    intro j k; choose c hc using hm_dvd
    have hη_sum : (ηu : K) = (∑ i : ι, (c i : ℚ) • ((N : ℚ) • (eZ i : K))) + 1 := by
      have h1 : (ηu : 𝓞 K) - 1 = ∑ i : ι, ((N : ℤ) * c i) • eZ i := by
        conv_lhs => rw [← eZ.sum_repr ((ηu : 𝓞 K) - 1)]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [ηu]; rw [hc i]
      simpa [map_sum, mul_comm (N : ℤ), mul_smul, zsmul_eq_mul, Rat.smul_def, mul_assoc] using
        congrArg (algebraMap (𝓞 K) K) (eq_add_of_sub_eq h1)
    have hprod_int : ∀ i : ι, ∃ t : ℤ, (t : ℚ) = (N : ℚ) * bQ.repr ((eZ i : K) * bQ j) k :=
        fun i ↦ by
      have hdvd : denFn i j k ∣ N := dvd_trans
        (Finset.dvd_prod_of_mem (denFn i j) (Finset.mem_univ k))
        (dvd_trans (Finset.dvd_prod_of_mem (fun j' ↦ ∏ k', denFn i j' k') (Finset.mem_univ j))
          (Finset.dvd_prod_of_mem (fun i' ↦ ∏ j', ∏ k', denFn i' j' k') (Finset.mem_univ i)))
      rcases hdvd with ⟨s, hs⟩; let q : ℚ := bQ.repr ((eZ i : K) * bQ j) k
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      have hqd : (q.den : ℚ) * bQ.repr ((eZ i : K) * bQ j) k = q.num := by
        change (q.den : ℚ) * q = q.num; conv_lhs => rhs; rw [← Rat.num_div_den q]
        exact mul_div_cancel₀ (q.num : ℚ) hden_ne
      refine ⟨(s : ℤ) * q.num, ?_⟩
      rw [hs]; change (((s : ℤ) * q.num : ℤ) : ℚ) = ((q.den * s : ℕ) : ℚ) * _
      push_cast; rw [mul_right_comm, hqd, mul_comm]
    choose t ht using hprod_int; let φk : K →ₗ[ℚ] ℚ := (Finsupp.lapply k).comp bQ.repr.toLinearMap
    refine ⟨(∑ i : ι, c i * t i) + (if j = k then 1 else 0), ?_⟩
    change (((∑ i : ι, c i * t i) + if j = k then 1 else 0 : ℤ) : ℚ) = φk ((ηu : K) * bQ j)
    rw [hη_sum, add_mul, one_mul, Finset.sum_mul, map_add, map_sum]; push_cast; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact congrArg ((c i : ℚ) * ·) (ht i)
    · change (if j = k then (1 : ℚ) else 0) = bQ.repr (bQ j) k
      simp [bQ.repr_self, Finsupp.single_apply]
  choose aMat haMat using hrepr_int
  let A_mat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := of aMat
  have hA_mapQ : A_mat.map (Int.castRingHom ℚ) = (Algebra.leftMulMatrix bQ (ηu : K))ᵀ := by
    ext j k; simp [A_mat, haMat j k, Algebra.leftMulMatrix_eq_repr_mul]
  have hA_det : A_mat.det = 1 := by
    have hnorm : Algebra.norm ℚ (ηu : K) = 1 := by
      rw [show (ηu : K) = ((u ^ m : (𝓞 K)ˣ) : K) ^ 2 by simp [ηu, v, pow_right_comm u 2 m],
        map_pow, ← sq_abs, Units.norm, one_pow]
    have hd := (Int.castRingHom ℚ).map_det A_mat
    rw [Int.coe_castRingHom, RingHom.mapMatrix_apply, hA_mapQ, det_transpose,
      ← Algebra.norm_eq_matrix_det bQ (ηu : K), hnorm] at hd; simpa using hd
  let A : SpecialLinearGroup (Fin (d + 1)) ℤ := ⟨A_mat, hA_det⟩
  have hmul_bK : ∀ j, ∑ k, (A_mat j k : K) * bK k = (ηu : K) * bK j := fun j ↦ by
    have hsum := bQ.sum_repr ((ηu : K) * bQ j)
    simp_rw [← haMat j, hbQ_apply] at hsum; simpa [A_mat, Rat.smul_def] using hsum
  have hboth : ∀ {σ : Fin (d + 1) → (K →+* ℝ)}, Function.Bijective σ →
      IsEigenlineFrame (slToGL A) (fun i ↦ ℝ ∙ Fin.cons 1 (fun r ↦ σ i (bK r.succ))) ∧
        ((A_mat.map (Int.castRingHom ℝ)).charpoly).Splits := fun hσ ↦ by
    have h := isEigenlineFrame_and_splits_of_field_mul (slToGL A) bK (Subtype.ext rfl) hη_prim
      (fun j ↦ by rw [slToGL_val]; exact hmul_bK j) hσ
    rwa [slToGL_val] at h
  have hirr_char : Irreducible ((A_mat.map (Int.castRingHom ℚ)).charpoly) := by
    rw [hA_mapQ, charpoly_transpose]; let M := Algebra.leftMulMatrix bQ (ηu : K)
    have hint : IsIntegral ℚ (ηu : K) := Algebra.IsIntegral.isIntegral (ηu : K)
    have hdeg_min : (minpoly ℚ (ηu : K)).natDegree = d + 1 := by
      rw [← adjoin.finrank hint, hη_prim, finrank_top', hfinrank]
    have heq_poly : M.charpoly = minpoly ℚ (ηu : K) :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) M.charpoly_monic
        (minpoly.dvd ℚ (ηu : K) (Algebra.aeval_charpoly_leftMulMatrix bQ (ηu : K)))
        (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin, hdeg_min])
    rw [heq_poly]; exact minpoly.irreducible hint
  have hcard : Fintype.card (K →+* ℝ) = d + 1 := by
    rw [card_ringHom_real_eq_nrRealPlaces K, ← IsTotallyReal.finrank, hfinrank]
  let σ₀ : Fin (d + 1) ≃ (K →+* ℝ) := Fintype.equivOfCardEq (by simp [hcard])
  refine ⟨A, (ηu : K), isHyperbolicSL_iff.mpr ⟨hirr_char, (hboth σ₀.bijective).2⟩, ?_,
    fun hσ ↦ (hboth hσ).1⟩
  ext j; rw [glZLinearEquiv_apply, slToGL_val]
  simpa [A, bK, mulVec, dotProduct] using congrArg (K.val : K → ℝ) (hmul_bK j)

/-- Given a hyperbolic operator `A ∈ GL_{d+1}(ℤ)` with eigenvector `Fin.cons 1 α`, `K = ℚ(α)` is a
totally real number field with `ℚ`-basis `Fin.cons 1 α` whose real embeddings determine an
eigenline frame of `A`. -/
theorem eigenbasis_of_hyperbolicGL {d : ℕ} {A : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ}
    (hA : IsHyperbolicGL A) {α : Fin d → ℝ} {μ : ℝ}
    (hμ : glZLinearEquiv A (Fin.cons 1 α) = μ • Fin.cons 1 α) :
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range α)
    ∃ (_ : NumberField K), NumberField.IsTotallyReal K ∧ LinearIndependent ℚ (Fin.cons (1 : ℝ) α) ∧
      Submodule.span ℚ (Set.range (Fin.cons (1 : ℝ) α)) = K.toSubmodule ∧
      ∃ σ : Fin (d + 1) → (K →+* ℝ), Function.Bijective σ ∧ σ 0 = K.val.toRingHom ∧
        IsEigenlineFrame A (fun i ↦ ℝ ∙ Fin.cons 1
          (fun j ↦ σ i ⟨α j, IntermediateField.subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩⟩)) := by
  classical
  dsimp only; set K : IntermediateField ℚ ℝ := adjoin ℚ (Set.range α)
  let v : Fin (d + 1) → ℝ := Fin.cons (1 : ℝ) α
  have hv_ne : v ≠ 0 :=
    fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v] using (congrFun h0 0).symm)
  have hli : LinearIndependent ℚ v := linearIndependent_rat_of_hyperbolicGL_eigenvector hA hv_ne hμ
  let χ : ℚ[X] := (A.1.map (Int.castRingHom ℚ)).charpoly
  have hχ_irr : Irreducible χ := (isHyperbolicGL_iff.mp hA).1
  have hμ_aeval : Polynomial.aeval μ χ = 0 := by
    let N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      scalar (Fin (d + 1)) μ - A.1.map (Int.cast : ℤ → ℝ)
    have hmul0 : N *ᵥ v = 0 := by
      rw [sub_mulVec, scalar_apply]; ext i
      simp only [Pi.sub_apply, Pi.zero_apply, mulVec_diagonal, sub_eq_zero]
      simpa [v, glZLinearEquiv_apply] using (congrFun hμ i).symm
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, charpoly_map_rat_eq_real A.1,
      show A.1.map (Int.castRingHom ℝ) = A.1.map (Int.cast : ℤ → ℝ) from rfl, eval_charpoly]
    exact exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul0⟩
  have hmin : χ = minpoly ℚ μ :=
    minpoly.eq_of_irreducible_of_monic hχ_irr hμ_aeval (charpoly_monic _)
  have hμ_int : IsIntegral ℚ μ := ⟨χ, charpoly_monic _, hμ_aeval⟩
  have hvK : ∀ k : Fin (d + 1), v k ∈ K := fun k ↦
    Fin.cases K.one_mem (fun j ↦ subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩) k
  have hμK : μ ∈ K := by
    have h0 : ∑ k : Fin (d + 1), (A.1 0 k : ℝ) * v k = μ := by
      simpa [v, glZLinearEquiv_apply, mulVec, dotProduct] using congrFun hμ 0
    rw [← h0]; exact K.sum_mem fun k _ ↦ K.mul_mem (K.intCast_mem _) (hvK k)
  have hv_mem_μ : ∀ k : Fin (d + 1), v k ∈ ℚ⟮μ⟯ := by
    let φ : (Fin (d + 1) → ℚ) →ₗ[ℚ] ℝ := Fintype.linearCombination ℚ v
    have hne_bot : Submodule.comap φ ℚ⟮μ⟯.toSubmodule ≠ ⊥ := fun hbot ↦ by
      have hm0 : (Pi.single 0 (1 : ℚ) : Fin (d + 1) → ℚ) ∈ Submodule.comap φ ℚ⟮μ⟯.toSubmodule := by
        simp only [Submodule.mem_comap, φ, Fintype.linearCombination_apply, Rat.smul_def,
          Pi.single_apply, apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact (ℚ⟮μ⟯).one_mem
      rw [hbot, Submodule.mem_bot] at hm0
      exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa using congrFun hm0 0)
    have htop := (comap_linearCombination_eq_bot_or_top hA hμ ℚ⟮μ⟯.toSubmodule fun _ hx ↦
      (ℚ⟮μ⟯).mul_mem (mem_adjoin_simple_self ℚ μ) hx).resolve_left hne_bot
    intro k
    have hmk : (Pi.single k (1 : ℚ) : Fin (d + 1) → ℚ) ∈ Submodule.comap φ ℚ⟮μ⟯.toSubmodule := by
      rw [htop]; trivial
    simpa [Submodule.mem_comap, φ, Fintype.linearCombination_apply, Rat.smul_def, Pi.single_apply,
      apply_ite Rat.cast, ite_mul] using hmk
  have hK_eq : K = ℚ⟮μ⟯ := le_antisymm
    (adjoin_le_iff.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hv_mem_μ j.succ) (adjoin_simple_le_iff.mpr hμK)
  have hFD : FiniteDimensional ℚ K := hK_eq ▸ adjoin.finiteDimensional hμ_int
  have hNF : NumberField K := of_module_finite ℚ K
  have hfinrank : Module.finrank ℚ K = d + 1 := by
    rw [LinearEquiv.finrank_eq (equivOfEq hK_eq).toLinearEquiv, adjoin.finrank hμ_int, ← hmin,
      charpoly_natDegree_eq_dim, Fintype.card_fin]
  let bK : Fin (d + 1) → K := fun k ↦ ⟨v k, hvK k⟩
  have hbK_li : LinearIndependent ℚ bK := Fintype.linearIndependent_iff.mpr fun c hc ↦
    Fintype.linearIndependent_iff.mp hli c (by simpa [bK] using congrArg (K.val : K → ℝ) hc)
  have hbK_span : Submodule.span ℚ (Set.range bK) = ⊤ :=
    hbK_li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hfinrank])
  have hspan_v : Submodule.span ℚ (Set.range v) = K.toSubmodule := by
    have hmap := congrArg (Submodule.map K.val.toLinearMap) hbK_span
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_map,
      show (K.val.toLinearMap '' Set.range bK) = Set.range v by ext; simp [bK]] at hmap
    exact hmap.trans (by ext; simp)
  have hcard_hom : Fintype.card (K →+* ℝ) = d + 1 := by
    have he1 : (K →+* ℝ) ≃ (K →ₐ[ℚ] ℝ) :=
      ⟨fun f ↦ f.toRatAlgHom, fun f ↦ f.toRingHom, fun _ ↦ rfl, fun _ ↦ by ext; rfl⟩
    have he2 : (K →ₐ[ℚ] ℝ) ≃ (ℚ⟮μ⟯ →ₐ[ℚ] ℝ) :=
      ⟨fun f ↦ f.comp (equivOfEq hK_eq).symm.toAlgHom, fun f ↦ f.comp (equivOfEq hK_eq).toAlgHom,
        fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
    have he3 := algHomAdjoinIntegralEquiv ℚ (K := ℝ) hμ_int
    have he4 : { x : ℝ // x ∈ (minpoly ℚ μ).aroots ℝ } ≃ (minpoly ℚ μ).rootSet ℝ :=
      Equiv.subtypeEquivRight fun x ↦ by
        rw [Polynomial.mem_aroots, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hμ_int)]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨minpoly.ne_zero hμ_int, h⟩⟩
    let instFin : Fintype (K →+* ℝ) :=
      Fintype.ofEquiv _ (he1.trans (he2.trans (he3.trans he4))).symm
    have hsp : ((minpoly ℚ μ).map (algebraMap ℚ ℝ)).Splits := by
      rw [← hmin, charpoly_map_rat_eq_real A.1]; exact (isHyperbolicGL_iff.mp hA).2
    convert (Fintype.card_congr (he1.trans (he2.trans (he3.trans he4)))).trans ?_
    rw [Polynomial.card_rootSet_eq_natDegree (hmin ▸ hχ_irr).separable hsp, ← hmin,
      charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hTR : IsTotallyReal K := by
    rw [← nrComplexPlaces_eq_zero_iff]
    have hreal : nrRealPlaces K = d + 1 := by rw [← card_ringHom_real_eq_nrRealPlaces K, hcard_hom]
    have hsum := card_add_two_mul_card_eq_rank K; omega
  let e₀ : Fin (d + 1) ≃ (K →+* ℝ) := Fintype.equivOfCardEq (by simp [hcard_hom])
  let e : Fin (d + 1) ≃ (K →+* ℝ) := (Equiv.swap 0 (e₀.symm K.val.toRingHom)).trans e₀
  have hprim_K : ℚ⟮(⟨μ, hμK⟩ : K)⟯ = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    have hx' : x ∈ IntermediateField.map K.val ℚ⟮(⟨μ, hμK⟩ : K)⟯ := by
      rw [adjoin_map, Set.image_singleton]; exact hK_eq ▸ hx
    rcases hx' with ⟨y, hy, hyx⟩; exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  have hmul_bK : ∀ j, ∑ k, (A.1 j k : K) * bK k = ⟨μ, hμK⟩ * bK j := fun j ↦ Subtype.ext <| by
    simpa [bK, glZLinearEquiv_apply, mulVec, dotProduct] using congrFun hμ j
  exact ⟨hNF, hTR, hli, hspan_v, ⇑e, e.bijective, by simp [e]; rfl,
    (isEigenlineFrame_and_splits_of_field_mul A bK (Subtype.ext rfl) hprim_K hmul_bK e.bijective).1⟩

/-- Specialization of `eigenbasis_of_hyperbolicGL` to hyperbolic operators `A ∈ SL_{d+1}(ℤ)`. -/
theorem eigenbasis_of_hyperbolicSL {d : ℕ} {A : Matrix.SpecialLinearGroup (Fin (d + 1)) ℤ}
    (hA : IsHyperbolicSL A) {α : Fin d → ℝ} {μ : ℝ}
    (hμ : glZLinearEquiv (slToGL A) (Fin.cons 1 α) = μ • Fin.cons 1 α) :
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range α)
    ∃ (_ : NumberField K), NumberField.IsTotallyReal K ∧ LinearIndependent ℚ (Fin.cons (1 : ℝ) α) ∧
      Submodule.span ℚ (Set.range (Fin.cons (1 : ℝ) α)) = K.toSubmodule ∧
      ∃ σ : Fin (d + 1) → (K →+* ℝ), Function.Bijective σ ∧ σ 0 = K.val.toRingHom ∧
        IsEigenlineFrame (slToGL A) (fun i ↦ ℝ ∙ Fin.cons 1
          (fun j ↦ σ i ⟨α j, IntermediateField.subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩⟩)) :=
  eigenbasis_of_hyperbolicGL (isHyperbolicSL_def A |>.mp hA) hμ

/-- The entries `1, α₁, …, α_d` form a `ℚ`-basis of a totally real number field `K ⊆ ℝ` if and only
if `Fin.cons 1 α` is an eigenvector of some hyperbolic operator in `SL_{d+1}(ℤ)`. -/
theorem totallyReal_qBasis_iff_exists_hyperbolicSL {d : ℕ} (α : Fin d → ℝ) :
    (∃ (K : IntermediateField ℚ ℝ) (_ : NumberField K), NumberField.IsTotallyReal K ∧
      LinearIndependent ℚ (Fin.cons (1 : ℝ) α) ∧
      Submodule.span ℚ (Set.range (Fin.cons (1 : ℝ) α)) = K.toSubmodule) ↔
    ∃ A : Matrix.SpecialLinearGroup (Fin (d + 1)) ℤ,
      IsHyperbolicSL A ∧ ∃ μ : ℝ, glZLinearEquiv (slToGL A) (Fin.cons 1 α) = μ • Fin.cons 1 α := by
  refine ⟨fun ⟨K, hNF, hTR, hli, hspan⟩ ↦ ?_, fun ⟨A, hA, μ, hμ⟩ ↦ ?_⟩
  · obtain ⟨A, η, hA, hμ, _⟩ := @exists_hyperbolicSL_and_eigenlineFrame d K hNF hTR α hli hspan
    exact ⟨A, hA, (η : ℝ), hμ⟩
  · obtain ⟨hNF, hTR, hli, hspan, _⟩ := eigenbasis_of_hyperbolicSL hA hμ
    exact ⟨adjoin ℚ (Set.range α), hNF, hTR, hli, hspan⟩

/-- For any `d`-dimensional algebraic continued fraction `CF(l)` with `l 0 = ℝ ∙ Fin.cons 1 α`,
`K = ℚ(α)` is a totally real number field with `ℚ`-basis `Fin.cons 1 α` whose real embeddings
parameterize all frame lines `l i`. -/
theorem IsAlgebraicCF.exists_field_embeddings {d : ℕ}
    {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)} (hl : IsAlgebraicCF l)
    {α : Fin d → ℝ} (hl0 : l 0 = ℝ ∙ Fin.cons 1 α) :
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range α)
    ∃ (_ : NumberField K), NumberField.IsTotallyReal K ∧ LinearIndependent ℚ (Fin.cons (1 : ℝ) α) ∧
      Submodule.span ℚ (Set.range (Fin.cons (1 : ℝ) α)) = K.toSubmodule ∧
      ∃ σ : Fin (d + 1) → (K →+* ℝ), Function.Bijective σ ∧ σ 0 = K.val.toRingHom ∧
        ∀ i, l i = ℝ ∙ Fin.cons 1
          (fun j ↦ σ i ⟨α j, IntermediateField.subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩⟩) := by
  dsimp only; rcases isAlgebraicCF_iff.mp hl with ⟨A, hA⟩
  rcases (isEigenlineFrame_iff.mp (isAssociatedCF_iff.mp hA).2).2 0 with ⟨μ, hμ⟩
  obtain ⟨hNF, hTR, hli, hspan, σ₀, hσ₀_bij, hσ₀0, hframe₀⟩ :=
    eigenbasis_of_hyperbolicGL (isAssociatedCF_iff.mp hA).1
      (hμ _ (hl0 ▸ Submodule.mem_span_singleton_self _))
  let l₀ : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ) := fun i ↦
    ℝ ∙ Fin.cons 1 (fun j ↦ σ₀ i ⟨α j, subset_adjoin ℚ (Set.range α) ⟨j, rfl⟩⟩)
  have hAssoc₀ : IsAssociatedCF A l₀ :=
    isAssociatedCF_iff.mpr ⟨(isAssociatedCF_iff.mp hA).1, hframe₀⟩
  obtain ⟨π, hπ⟩ := hAssoc₀.exists_perm_of_associated hA
  have hl₀_zero : l₀ 0 = ℝ ∙ Fin.cons 1 α := by dsimp only [l₀]; rw [hσ₀0]; rfl
  have hπ0 : π 0 = 0 := (isEigenlineFrame_iff.mp hframe₀).1.injective <|
    (congrFun hπ 0).symm.trans (hl0.trans hl₀_zero.symm)
  exact ⟨hNF, hTR, hli, hspan, σ₀ ∘ π, hσ₀_bij.comp π.bijective,
    by simp [Function.comp_apply, hπ0, hσ₀0], fun i ↦ congrFun hπ i⟩

/-- Any `ℚ`-basis `Fin.cons 1 α` of a totally real number field `K ⊆ ℝ` and bijection
`σ : Fin (d + 1) → (K →+* ℝ)` generate an algebraic continued-fraction line frame. -/
theorem isAlgebraicCF_of_totallyReal_qBasis {d : ℕ} (K : IntermediateField ℚ ℝ)
    [NumberField K] [NumberField.IsTotallyReal K] {α : Fin d → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) α))
    (hspan : Submodule.span ℚ (Set.range (Fin.cons (1 : ℝ) α)) = K.toSubmodule)
    {σ : Fin (d + 1) → (K →+* ℝ)} (hσ : Function.Bijective σ) :
    IsAlgebraicCF (fun i ↦ ℝ ∙ Fin.cons 1 (fun j ↦ σ i ⟨α j, by
      change (Fin.cons (1 : ℝ) α : Fin (d + 1) → ℝ) j.succ ∈ K.toSubmodule
      rw [← hspan]; exact Submodule.subset_span ⟨j.succ, rfl⟩⟩)) := by
  obtain ⟨A, _, hA, _, hframe⟩ := exists_hyperbolicSL_and_eigenlineFrame K hli hspan
  exact isAlgebraicCF_iff.mpr ⟨slToGL A,
    isAssociatedCF_iff.mpr ⟨isHyperbolicSL_def A |>.mp hA, hframe hσ⟩⟩

/-! ### Irrationality of symmetry eigenvalues and quartic minimal-polynomial degree -/

/-- No integer symmetry `G ∈ symZ l` distinct from `±I` can have a rational eigenvalue on any
nonzero vector in a frame line `l i` of an algebraic continued fraction. -/
theorem not_mem_range_ratCast_of_symZ_eigenvector_at {d : ℕ}
    {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ} (hG : G ∈ symZ l) (hne_one : G ≠ 1)
    (hne_neg : G.1 ≠ -1) {i : Fin (d + 1)} {v : Fin (d + 1) → ℝ} (hv0 : v ≠ 0) (hvl : v ∈ l i)
    {lam : ℝ} (hlam : glZLinearEquiv G v = lam • v) : lam ∉ Set.range (Rat.cast : ℚ → ℝ) := by
  have hmap := map_line_eq_symPerm hl.isIrrationalFrame hG i
  have hGv_ne : glZLinearEquiv G v ≠ 0 :=
    fun h0 ↦ hv0 ((glZLinearEquiv G).injective (h0.trans (map_zero _).symm))
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hGv_ne (by rw [hlam, h0, zero_smul])
  have hv_perm : v ∈ l (symPerm l G i) := by
    have hmem : lam • v ∈ l (symPerm l G i) := by rw [← hlam, ← hmap]; exact ⟨v, hvl, rfl⟩
    simpa [inv_smul_smul₀ hlam_ne] using (l (symPerm l G i)).smul_mem lam⁻¹ hmem
  rcases isAlgebraicCF_iff.mp hl with ⟨A, hA⟩; rcases isAssociatedCF_iff.mp hA with ⟨hAhyp, hframe⟩
  rcases (isEigenlineFrame_iff.mp hframe).2 (symPerm l G i) with ⟨μ, hμ⟩
  have hli := linearIndependent_rat_of_hyperbolicGL_eigenvector hAhyp hv0 (hμ v hv_perm)
  rintro ⟨q, rfl⟩
  let MQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
    G.1.map (Int.castRingHom ℚ) - scalar (Fin (d + 1)) q
  have hMQ_ne : MQ ≠ 0 := fun h0 ↦ by
    have hentry : ∀ r c : Fin (d + 1), (G.1 r c : ℚ) = diagonal (fun _ ↦ q) r c :=
      fun r c ↦ sub_eq_zero.mp (by simpa [MQ] using congrFun (congrFun h0 r) c)
    let m : ℤ := G.1 0 0; have hq_eq : q = (m : ℚ) := by simpa [m] using (hentry 0 0).symm
    have hG_eq : G.1 = m • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) := by
      ext r c
      have hrc : ((G.1 r c : ℤ) : ℚ) = ((if r = c then m else 0 : ℤ) : ℚ) := by
        simpa [hq_eq, Matrix.diagonal_apply, apply_ite Int.cast] using hentry r c
      rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      simpa [mul_ite, mul_one, mul_zero] using Int.cast_injective hrc
    have hdet_unit : IsUnit (m ^ (d + 1)) := by
      have hu : IsUnit G.1.det := isUnit_iff_exists_inv.mpr ⟨(G⁻¹).1.det, by
        rw [← det_mul, show G.1 * (G⁻¹).1 = 1 from Units.mul_inv G, det_one]⟩
      rwa [hG_eq, det_smul, Fintype.card_fin, det_one, mul_one] at hu
    rcases Int.isUnit_iff.mp ((isUnit_pow_iff (Nat.succ_ne_zero d)).mp hdet_unit) with hm1 | hm1
    · exact hne_one (Units.ext (by rw [hG_eq, hm1, one_smul]; rfl))
    · exact hne_neg (by rw [hG_eq, hm1, neg_one_smul])
  obtain ⟨r₀, c₀, hrc₀⟩ : ∃ r₀ c₀ : Fin (d + 1), MQ r₀ c₀ ≠ 0 := by
    by_contra! hall; exact hMQ_ne (by ext r c; exact hall r c)
  have hw_sum : ∑ c : Fin (d + 1), MQ r₀ c • v c = 0 := by
    have hr := congrFun hlam r₀
    simp only [glZLinearEquiv_apply, mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul] at hr
    have hcalc : ∑ c : Fin (d + 1), (MQ r₀ c : ℝ) * v c =
        (∑ c : Fin (d + 1), (G.1 r₀ c : ℝ) * v c) - (q : ℝ) * v r₀ := by
      simp only [MQ, Matrix.sub_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.scalar_apply,
        Matrix.diagonal_apply]
      push_cast; simp_rw [sub_mul, Finset.sum_sub_distrib, apply_ite Rat.cast, Rat.cast_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]; simp
    rw [show (∑ c : Fin (d + 1), MQ r₀ c • v c) = ∑ c : Fin (d + 1), (MQ r₀ c : ℝ) * v c by
      simp [Rat.smul_def], hcalc, hr, sub_self]
  exact hrc₀ (Fintype.linearIndependent_iff.mp hli (fun c ↦ MQ r₀ c) hw_sum c₀)

/-- Specialization of `not_mem_range_ratCast_of_symZ_eigenvector_at` to `l 0`. -/
theorem not_mem_range_ratCast_of_symZ_eigenvector {d : ℕ}
    {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ} (hG : G ∈ symZ l) (hne_one : G ≠ 1)
    (hne_neg : G.1 ≠ -1) {v : Fin (d + 1) → ℝ} (hv0 : v ≠ 0) (hvl : v ∈ l 0) {lam : ℝ}
    (hlam : glZLinearEquiv G v = lam • v) : lam ∉ Set.range (Rat.cast : ℚ → ℝ) :=
  not_mem_range_ratCast_of_symZ_eigenvector_at hl hG hne_one hne_neg hv0 hvl hlam

/-- Any involutive symmetry `G ∈ symZ l` (`G ^ 2 = 1`) distinct from `±I` acts without fixed points
on the frame indices of an algebraic continued fraction. -/
theorem symPerm_ne_self_of_sq_eq_one {d : ℕ} {l : Fin (d + 1) → Submodule ℝ (Fin (d + 1) → ℝ)}
    (hl : IsAlgebraicCF l) {G : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ} (hG : G ∈ symZ l)
    (hsq : G ^ 2 = 1) (hne_one : G ≠ 1) (hne_neg : G.1 ≠ -1) (i : Fin (d + 1)) :
    symPerm l G i ≠ i := by
  intro hfix; have hmap := map_line_eq_symPerm hl.isIrrationalFrame hG i
  rw [hfix] at hmap; obtain ⟨α, hα, _⟩ := hl.existsUnique_cons_one i
  have hv0_eq : (Fin.cons 1 α : Fin (d + 1) → ℝ) 0 = 1 := rfl
  have hv0 : (Fin.cons 1 α : Fin (d + 1) → ℝ) ≠ 0 :=
    fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (hv0_eq.symm.trans (congrFun h0 0))
  have hvl : Fin.cons 1 α ∈ l i := hα ▸ Submodule.mem_span_singleton_self _
  have hGv_mem : glZLinearEquiv G (Fin.cons 1 α) ∈ ℝ ∙ Fin.cons 1 α := by
    rw [← hα, ← hmap]; exact ⟨Fin.cons 1 α, hvl, rfl⟩
  rcases Submodule.mem_span_singleton.mp hGv_mem with ⟨lam, hlam⟩; have hlam_symm := hlam.symm
  have hsq_v : glZLinearEquiv (G ^ 2) (Fin.cons 1 α) = (lam ^ 2) • Fin.cons 1 α := by
    rw [sq, glZLinearEquiv_mul, ContinuousLinearEquiv.trans_apply, hlam_symm, map_smul, hlam_symm,
      smul_smul, ← sq]
  rw [hsq, glZLinearEquiv_one, ContinuousLinearEquiv.refl_apply] at hsq_v
  have hlam_sq : lam ^ 2 = 1 := by
    have h0 := (congrFun hsq_v 0).symm; rwa [Pi.smul_apply, hv0_eq, smul_eq_mul, mul_one] at h0
  have hrat : lam ∈ Set.range (Rat.cast : ℚ → ℝ) := by
    rcases sq_eq_one_iff.mp hlam_sq with rfl | rfl <;> [exact ⟨1, by simp⟩; exact ⟨-1, by simp⟩]
  exact not_mem_range_ratCast_of_symZ_eigenvector_at hl hG hne_one hne_neg hv0 hvl hlam_symm hrat

/-- In a totally real quartic subfield `K ⊆ ℝ` equipped with a tilde-embedding family `σ`, any
`x ∈ K` with `σ 2 x ≠ x` and `(x : ℝ) + σ 2 x ∉ ℚ` has minimal polynomial of degree `4` over `ℚ`. -/
theorem degree_minpoly_eq_four_of_tildeEmbedding (K : IntermediateField ℚ ℝ)
    [NumberField K] [NumberField.IsTotallyReal K] {σ : Fin 4 → (K →+* ℝ)}
    (hσ : IsTildeEmbeddingFamily K σ) {x : K} (hne : σ 2 x ≠ (x : ℝ))
    (hsum : (x : ℝ) + σ 2 x ∉ Set.range (Rat.cast : ℚ → ℝ)) :
    (minpoly ℚ (x : ℝ)).degree = 4 := by
  have hbij : Function.Bijective σ := ((isTildeEmbeddingFamily_def K σ).mp hσ).1
  have hfinrank : Module.finrank ℚ K = 4 := by
    rw [IsTotallyReal.finrank, ← card_ringHom_real_eq_nrRealPlaces K]; classical
    let instFin : Fintype (K →+* ℝ) := Fintype.ofEquiv _ (Equiv.ofBijective σ hbij)
    convert (Fintype.card_of_bijective hbij).symm.trans (Fintype.card_fin 4)
  change (minpoly ℚ (K.val x)).degree = 4; rw [minpoly.algHom_eq K.val K.val.injective x]
  have hx_int : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let P : ℚ[X] := minpoly ℚ x; have hP_monic : P.Monic := minpoly.monic hx_int
  have hP_dvd_four : P.natDegree ∣ 4 := hfinrank ▸ minpoly.degree_dvd hx_int
  let Q : ℝ[X] := P.map (algebraMap ℚ ℝ); have hQ_monic : Q.Monic := hP_monic.map (algebraMap ℚ ℝ)
  have hQ_deg : Q.natDegree = P.natDegree := hP_monic.natDegree_map (algebraMap ℚ ℝ)
  have hroot : ∀ φ : K →+* ℝ, Q.IsRoot (φ x) := fun φ ↦ by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def,
      show φ x = φ.toRatAlgHom x from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  rcases Polynomial.dvd_iff_isRoot.mpr (hroot K.val.toRingHom) with ⟨R, hQR⟩
  have hR_root : R.IsRoot (σ 2 x) := by
    have hev : Q.eval (σ 2 x) = 0 := hroot (σ 2)
    rw [hQR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hne)
  rcases Polynomial.dvd_iff_isRoot.mpr hR_root with ⟨S, hRS⟩
  let F : ℝ[X] := (Polynomial.X - Polynomial.C (x : ℝ)) * (Polynomial.X - Polynomial.C (σ 2 x))
  have hF_dvd : F ∣ Q := ⟨S, by
    dsimp only [F]; rw [hQR, hRS, show K.val.toRingHom x = (x : ℝ) from rfl]; ring⟩
  have hF_monic : F.Monic := (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
  have hF_deg : F.natDegree = 2 := by
    dsimp only [F]; rw [(Polynomial.monic_X_sub_C _).natDegree_mul (Polynomial.monic_X_sub_C _),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have h2_le : 2 ≤ P.natDegree := by
    rw [← hF_deg, ← hQ_deg]; exact Polynomial.natDegree_le_of_dvd hF_dvd hQ_monic.ne_zero
  have hdeg_ne_two : P.natDegree ≠ 2 := fun h2 ↦ by
    have hQF := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hF_monic hQ_monic hF_dvd
      (by rw [hQ_deg, h2, hF_deg])
    have hcoeff1 : F.coeff 1 = -((x : ℝ) + σ 2 x) := by
      have hF_exp : F = Polynomial.X ^ 2 - Polynomial.C ((x : ℝ) + σ 2 x) * Polynomial.X +
          Polynomial.C ((x : ℝ) * σ 2 x) := by dsimp only [F]; simp only [map_add, map_mul]; ring
      rw [hF_exp]; simp [Polynomial.coeff_X_pow]
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hQF
    rw [hcoeff1, show Q.coeff 1 = (P.coeff 1 : ℝ) by simp [Q]] at hc
    exact hsum ⟨-P.coeff 1, by push_cast; linarith⟩
  have hle4 : P.natDegree ≤ 4 := Nat.le_of_dvd (by decide) hP_dvd_four
  have hdeg4 : P.natDegree = 4 := by
    rcases (show P.natDegree = 2 ∨ P.natDegree = 3 ∨ P.natDegree = 4 by omega) with h2 | h3 | h4
    · exact absurd h2 hdeg_ne_two
    · exfalso; revert hP_dvd_four; rw [h3]; decide
    · exact h4
  change P.degree = 4; rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hdeg4]; rfl

end Papers.arxiv_2212_04758
