module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristobal Arratia, "A geometric
   decomposition of real diagonalizable matrices with complex eigenvalues", arXiv:2208.12746
   (v1), https://arxiv.org/abs/2208.12746v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import Papers.arxiv_2208_12746.RealGeometricDecomposition

/-!
# Existence of the Real Geometric Decomposition and Real Canonical Form

This module proves that every real square matrix $M \in \mathbb{R}^{n \times n}$ whose
complexification is diagonalizable admits:
1. a complete biorthogonal system of $j$ real eigenpairs and $k$ complex conjugate eigenpairs
   ($j + 2k = n$) yielding the real geometric decomposition
   `realGeometricDecomposition` (`draftArXiv1.tex`, eq. 15); and
2. a real invertible change-of-basis matrix $B_{\mathbb{R}}$ putting $M$ into the real
   block-diagonal canonical form `realCanonicalFormMatrix` (`draftArXiv1.tex`, eqs. 2–3).

## Main declarations

- `Papers.arxiv_2208_12746.exists_realGeometricDecomposition`: existence of the real geometric
  decomposition for any real diagonalizable matrix.
- `Papers.arxiv_2208_12746.exists_realCanonicalForm`: existence of the real block-diagonal
  canonical similarity form for any real diagonalizable matrix.

## Source correspondence

- `draftArXiv1.tex`:
  - Eq. (2)–(3) (lines 58–76) and lines 237–243: `exists_realCanonicalForm`.
  - Eq. (15) (lines 239–242): `exists_realGeometricDecomposition`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_12746

open scoped Matrix

public section

section ExistenceHelpers

private def ofRealVec {n : Type*} (v : n → ℝ) : n → ℂ := fun i => (v i : ℂ)

private lemma ofRealVec_apply {n : Type*} (v : n → ℝ) (i : n) :
    ofRealVec v i = (v i : ℂ) := rfl

private lemma star_ofRealVec_dotProduct_ofRealVec {n : Type*} [Fintype n]
    (x y : n → ℝ) :
    star (ofRealVec x) ⬝ᵥ ofRealVec y = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp [ofRealVec, dotProduct, Complex.conj_ofReal]

private lemma star_ofRealVec_dotProduct_complexVec {n : Type*} [Fintype n]
    (x u v : n → ℝ) :
    star (ofRealVec x) ⬝ᵥ complexVec u v =
      ((x ⬝ᵥ u : ℝ) : ℂ) + ((x ⬝ᵥ v : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [ofRealVec, dotProduct, Complex.conj_ofReal, Complex.re_sum, Complex.mul_re]
  · simp [ofRealVec, dotProduct, Complex.conj_ofReal, Complex.im_sum, Complex.mul_im]

private lemma star_complexVec_dotProduct_ofRealVec {n : Type*} [Fintype n]
    (u v x : n → ℝ) :
    star (complexVec u v) ⬝ᵥ ofRealVec x =
      ((u ⬝ᵥ x : ℝ) : ℂ) - ((v ⬝ᵥ x : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [ofRealVec, dotProduct, Complex.re_sum, Complex.mul_re]
  · simp [ofRealVec, dotProduct, Complex.im_sum, Complex.mul_im, Finset.sum_neg_distrib]

private lemma linearIndependent_ofRealVec {n ι : Type*} [Finite ι] {v : ι → (n → ℝ)}
    (hv : LinearIndependent ℝ v) :
    LinearIndependent ℂ (fun i => ofRealVec (v i)) := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc
  have hre_c : ∑ i, (c i).re • v i = 0 := by
    ext row
    have hrow := congr_arg Complex.re (congr_fun hc row)
    simpa [ofRealVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hrow
  have him_c : ∑ i, (c i).im • v i = 0 := by
    ext row
    have hrow := congr_arg Complex.im (congr_fun hc row)
    simpa [ofRealVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hrow
  intro i
  apply Complex.ext
  · exact hv (fun i => (c i).re) hre_c i
  · exact hv (fun i => (c i).im) him_c i

private lemma list_prod_sub_eigenspace_apply {n : Type*} (T : Module.End ℂ (n → ℂ))
    (L : List ℂ) (ν : ℂ) (x : n → ℂ) (hx : x ∈ Module.End.eigenspace T ν) :
    (L.map (fun μ => T - μ • (1 : Module.End ℂ (n → ℂ)))).prod x =
      (L.map (fun μ => ν - μ)).prod • x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_apply_eq_comp, ih,
      map_smul, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      Module.End.mem_eigenspace_iff.mp hx, ← sub_smul, smul_smul, mul_comm]

private lemma list_prod_ne_zero {L : List ℂ} (hL : ∀ z ∈ L, z ≠ 0) : L.prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (hL a (List.mem_cons.mpr (Or.inl rfl)))
      (ih fun z hz => hL z (List.mem_cons.mpr (Or.inr hz)))

private lemma eigenspaces_eq_zero_of_sum_eq_zero {n : Type*} (T : Module.End ℂ (n → ℂ))
    (S : Finset ℂ) (f : ℂ → (n → ℂ)) (hf : ∀ μ ∈ S, f μ ∈ Module.End.eigenspace T μ)
    (hsum : ∑ μ ∈ S, f μ = 0) :
    ∀ μ ∈ S, f μ = 0 := by
  classical
  intro μ₀ hμ₀
  let L : List ℂ := (S.erase μ₀).toList
  let P : Module.End ℂ (n → ℂ) := (L.map (fun μ => T - μ • (1 : Module.End ℂ (n → ℂ)))).prod
  have hP0 : P (∑ μ ∈ S, f μ) = 0 := by rw [hsum, map_zero]
  rw [map_sum] at hP0
  have hsingle : (∑ μ ∈ S, P (f μ)) = P (f μ₀) := by
    refine Finset.sum_eq_single μ₀ ?_ ?_
    · intro μ hμ hne
      rw [list_prod_sub_eigenspace_apply T L μ (f μ) (hf μ hμ)]
      have hmemL : μ ∈ L := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne, hμ⟩)
      have hprod0 : (L.map (fun a => μ - a)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨μ, hmemL, sub_self μ⟩)
      rw [hprod0, zero_smul]
    · intro hnot
      exact absurd hμ₀ hnot
  rw [hsingle, list_prod_sub_eigenspace_apply T L μ₀ (f μ₀) (hf μ₀ hμ₀)] at hP0
  have hprod_ne : (L.map (fun a => μ₀ - a)).prod ≠ 0 := by
    refine list_prod_ne_zero fun z hz => ?_
    rcases List.mem_map.mp hz with ⟨a, haL, rfl⟩
    have ha := Finset.mem_erase.mp (Finset.mem_toList.mp haL)
    exact sub_ne_zero.mpr (Ne.symm ha.1)
  exact (smul_eq_zero.mp hP0).resolve_left hprod_ne

private lemma linearIndependent_real_and_complexPair {n : Type*} {j k : ℕ}
    {a : Fin j → (n → ℝ)} {b p : Fin k → (n → ℝ)}
    (hliC : LinearIndependent ℂ
      (Sum.elim (fun i => ofRealVec (a i))
        (Sum.elim (fun r => complexVec (b r) (p r))
          (fun r => star (complexVec (b r) (p r)))))) :
    LinearIndependent ℝ (Sum.elim a (Sum.elim b p)) := by
  rw [Fintype.linearIndependent_iff] at hliC ⊢
  intro coeff hsum
  let cC : Fin j ⊕ (Fin k ⊕ Fin k) → ℂ :=
    Sum.elim (fun i => (coeff (Sum.inl i) : ℂ))
      (Sum.elim
        (fun r => ((coeff (Sum.inr (Sum.inl r)) : ℂ) -
          (coeff (Sum.inr (Sum.inr r)) : ℂ) * Complex.I) / 2)
        (fun r => ((coeff (Sum.inr (Sum.inl r)) : ℂ) +
          (coeff (Sum.inr (Sum.inr r)) : ℂ) * Complex.I) / 2))
  have hcC : ∑ idx : Fin j ⊕ (Fin k ⊕ Fin k),
      cC idx • (Sum.elim (fun i => ofRealVec (a i))
        (Sum.elim (fun r => complexVec (b r) (p r))
          (fun r => star (complexVec (b r) (p r))))) idx = 0 := by
    ext row
    have hrow := congr_arg Complex.ofReal (congr_fun hsum row)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_add,
      Complex.ofReal_mul] at hrow
    simp only [cC, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, ofRealVec, star_complexVec, complexVec_apply, Pi.neg_apply,
      Complex.ofReal_neg]
    have hcomb :
        (∑ r : Fin k,
            (((coeff (Sum.inr (Sum.inl r)) : ℂ) -
                (coeff (Sum.inr (Sum.inr r)) : ℂ) * Complex.I) / 2) *
              ((b r row : ℂ) + (p r row : ℂ) * Complex.I)) +
          (∑ r : Fin k,
            (((coeff (Sum.inr (Sum.inl r)) : ℂ) +
                (coeff (Sum.inr (Sum.inr r)) : ℂ) * Complex.I) / 2) *
              ((b r row : ℂ) + -(p r row : ℂ) * Complex.I)) =
          (∑ r : Fin k, (coeff (Sum.inr (Sum.inl r)) : ℂ) * (b r row : ℂ)) +
            (∑ r : Fin k, (coeff (Sum.inr (Sum.inr r)) : ℂ) * (p r row : ℂ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hi2 : Complex.I ^ 2 = -1 := by simp
      calc
        (((coeff (Sum.inr (Sum.inl r)) : ℂ) -
            (coeff (Sum.inr (Sum.inr r)) : ℂ) * Complex.I) / 2) *
          ((b r row : ℂ) + (p r row : ℂ) * Complex.I) +
        (((coeff (Sum.inr (Sum.inl r)) : ℂ) +
            (coeff (Sum.inr (Sum.inr r)) : ℂ) * Complex.I) / 2) *
          ((b r row : ℂ) + -(p r row : ℂ) * Complex.I)
          = (coeff (Sum.inr (Sum.inl r)) : ℂ) * (b r row : ℂ) -
              (coeff (Sum.inr (Sum.inr r)) : ℂ) * (p r row : ℂ) * Complex.I ^ 2 := by ring
        _ = (coeff (Sum.inr (Sum.inl r)) : ℂ) * (b r row : ℂ) +
              (coeff (Sum.inr (Sum.inr r)) : ℂ) * (p r row : ℂ) := by rw [hi2]; ring
    rw [hcomb]
    simpa using hrow
  have hzero := hliC cC hcC
  intro idx
  rcases idx with i | (r | r)
  · exact Complex.ofReal_eq_zero.mp (hzero (Sum.inl i))
  · have h1 := hzero (Sum.inr (Sum.inl r))
    have h2 := hzero (Sum.inr (Sum.inr r))
    simp only [cC, Sum.elim_inr, Sum.elim_inl] at h1 h2
    have hadd : (coeff (Sum.inr (Sum.inl r)) : ℂ) = 0 := by
      linear_combination h1 + h2
    exact Complex.ofReal_eq_zero.mp hadd
  · have h1 := hzero (Sum.inr (Sum.inl r))
    have h2 := hzero (Sum.inr (Sum.inr r))
    simp only [cC, Sum.elim_inr, Sum.elim_inl] at h1 h2
    have hsub : (coeff (Sum.inr (Sum.inr r)) : ℂ) * Complex.I = 0 := by
      linear_combination h2 - h1
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hI)

section MatrixEigenHelpers

variable {n : Type*} [Fintype n]

private lemma conj_mem_eigenspace_iff (M : Matrix n n ℝ) (μ : ℂ) (v : n → ℂ) :
    v ∈ Module.End.eigenspace (M.map Complex.ofReal).mulVecLin μ ↔
      star v ∈ Module.End.eigenspace (M.map Complex.ofReal).mulVecLin (star μ) := by
  simp only [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    ext row
    have hrow := congr_arg star (congr_fun hv row)
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.conj_ofReal] using hrow
  · intro hv
    ext row
    have hrow := congr_arg star (congr_fun hv row)
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.conj_ofReal] using hrow

private lemma star_mem_spectrum_finset (M : Matrix n n ℝ)
    (b₀ : Module.Basis n ℂ (n → ℂ)) (lam₀ : n → ℂ)
    (hb₀ : ∀ i, (M.map Complex.ofReal) *ᵥ b₀ i = lam₀ i • b₀ i) :
    ∀ μ ∈ Finset.univ.image lam₀, star μ ∈ Finset.univ.image lam₀ := by
  classical
  let TC : Module.End ℂ (n → ℂ) := (M.map Complex.ofReal).mulVecLin
  let S : Finset ℂ := Finset.univ.image lam₀
  intro μ hμ
  have hne : Module.End.eigenspace TC μ ≠ ⊥ := by
    rcases Finset.mem_image.mp hμ with ⟨i, _, rfl⟩
    intro hbot
    have hmem : b₀ i ∈ Module.End.eigenspace TC (lam₀ i) :=
      Module.End.mem_eigenspace_iff.mpr (hb₀ i)
    rw [hbot, Submodule.mem_bot] at hmem
    exact b₀.ne_zero i hmem
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_contra hnot
  let L : List ℂ := S.toList
  let P : Module.End ℂ (n → ℂ) := (L.map (fun ν => TC - ν • (1 : Module.End ℂ (n → ℂ)))).prod
  have hP_ann : ∀ x : n → ℂ, P x = 0 := by
    intro x
    have hx : x ∈ Submodule.span ℂ (Set.range b₀) := by rw [b₀.span_eq]; trivial
    refine Submodule.span_induction (fun y hy => ?_) (map_zero P)
      (fun y z _ _ hy hz => by rw [map_add, hy, hz, add_zero])
      (fun c y _ hy => by rw [map_smul, hy, smul_zero]) hx
    rcases hy with ⟨i, rfl⟩
    have hmem : b₀ i ∈ Module.End.eigenspace TC (lam₀ i) :=
      Module.End.mem_eigenspace_iff.mpr (hb₀ i)
    rw [list_prod_sub_eigenspace_apply TC L (lam₀ i) (b₀ i) hmem]
    have hmemL : lam₀ i ∈ L :=
      Finset.mem_toList.mpr (Finset.mem_image_of_mem lam₀ (Finset.mem_univ i))
    have hprod0 : (L.map (fun ν => lam₀ i - ν)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨lam₀ i, hmemL, sub_self (lam₀ i)⟩)
    rw [hprod0, zero_smul]
  have hP_star := hP_ann (star v)
  rw [list_prod_sub_eigenspace_apply TC L (star μ) (star v)
    ((conj_mem_eigenspace_iff M μ v).mp hv_mem)] at hP_star
  have hprod_ne : (L.map (fun ν => star μ - ν)).prod ≠ 0 := by
    refine list_prod_ne_zero fun z hz => ?_
    rcases List.mem_map.mp hz with ⟨ν, hνL, rfl⟩
    have hνS : ν ∈ S := Finset.mem_toList.mp hνL
    exact sub_ne_zero.mpr (fun heq => hnot (heq ▸ hνS))
  have hw0 : star v = 0 := (smul_eq_zero.mp hP_star).resolve_left hprod_ne
  exact hv_ne (star_eq_zero.mp hw0)

private lemma real_eigenspace_iff (M : Matrix n n ℝ) (μ : ℂ) (him : μ.im = 0) (v : n → ℂ) :
    v ∈ Module.End.eigenspace (M.map Complex.ofReal).mulVecLin μ ↔
      realPartVec v ∈ Module.End.eigenspace M.mulVecLin μ.re ∧
        imagPartVec v ∈ Module.End.eigenspace M.mulVecLin μ.re := by
  have hμ_eq : μ = (μ.re : ℂ) + (0 : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [him]
  have hv_eq : v = complexVec (realPartVec v) (imagPartVec v) :=
    (complexVec_realPart_imagPart v).symm
  conv_lhs => rw [hv_eq, hμ_eq]
  simp only [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply,
    rightEigenvector_complexVec_iff, zero_smul, sub_zero, add_zero]

private noncomputable def realEigenSubBasis (M : Matrix n n ℝ) (μ : ℂ) :
    Module.Basis (Fin (Module.finrank ℝ (Module.End.eigenspace M.mulVecLin μ.re))) ℝ
      (Module.End.eigenspace M.mulVecLin μ.re) :=
  Module.finBasis ℝ (Module.End.eigenspace M.mulVecLin μ.re)

private noncomputable def complexEigenSubBasis (M : Matrix n n ℝ) (μ : ℂ) :
    Module.Basis
      (Fin (Module.finrank ℂ (Module.End.eigenspace (M.map Complex.ofReal).mulVecLin μ))) ℂ
      (Module.End.eigenspace (M.map Complex.ofReal).mulVecLin μ) :=
  Module.finBasis ℂ (Module.End.eigenspace (M.map Complex.ofReal).mulVecLin μ)

private noncomputable def eigenFamilyVec (M : Matrix n n ℝ) (S : Finset ℂ) :
    (Σ μ : S.filter (fun μ => μ.im = 0),
        Fin (Module.finrank ℝ (Module.End.eigenspace M.mulVecLin μ.1.re))) ⊕
      ((Σ μ : S.filter (fun μ => 0 < μ.im),
          Fin (Module.finrank ℂ (Module.End.eigenspace (M.map Complex.ofReal).mulVecLin μ.1))) ⊕
        (Σ μ : S.filter (fun μ => 0 < μ.im),
          Fin (Module.finrank ℂ (Module.End.eigenspace (M.map Complex.ofReal).mulVecLin μ.1)))) →
    (n → ℂ)
  | Sum.inl ⟨μ, m⟩ => ofRealVec ((realEigenSubBasis M μ.1 m : n → ℝ))
  | Sum.inr (Sum.inl ⟨μ, m⟩) => (complexEigenSubBasis M μ.1 m : n → ℂ)
  | Sum.inr (Sum.inr ⟨μ, m⟩) => star (complexEigenSubBasis M μ.1 m : n → ℂ)

private def eigenFamilyVal (S : Finset ℂ) {M : Matrix n n ℝ} :
    (Σ μ : S.filter (fun μ => μ.im = 0),
        Fin (Module.finrank ℝ (Module.End.eigenspace M.mulVecLin μ.1.re))) ⊕
      ((Σ μ : S.filter (fun μ => 0 < μ.im),
          Fin (Module.finrank ℂ (Module.End.eigenspace (M.map Complex.ofReal).mulVecLin μ.1))) ⊕
        (Σ μ : S.filter (fun μ => 0 < μ.im),
          Fin (Module.finrank ℂ (Module.End.eigenspace (M.map Complex.ofReal).mulVecLin μ.1)))) →
    ℂ
  | Sum.inl ⟨μ, _⟩ => μ.1
  | Sum.inr (Sum.inl ⟨μ, _⟩) => μ.1
  | Sum.inr (Sum.inr ⟨μ, _⟩) => star μ.1

private lemma eigenFamilyVal_mem (S : Finset ℂ) (M : Matrix n n ℝ)
    (hstar : ∀ μ ∈ S, star μ ∈ S) (idx) :
    eigenFamilyVal (M := M) S idx ∈ S := by
  rcases idx with ⟨μ, _⟩ | (⟨μ, _⟩ | ⟨μ, _⟩)
  · exact (Finset.mem_filter.mp μ.2).1
  · exact (Finset.mem_filter.mp μ.2).1
  · exact hstar μ.1 (Finset.mem_filter.mp μ.2).1

private lemma eigenFamilyVec_mem_eigenspace (M : Matrix n n ℝ) (S : Finset ℂ) (idx) :
    eigenFamilyVec M S idx ∈
      Module.End.eigenspace (M.map Complex.ofReal).mulVecLin
        (eigenFamilyVal (M := M) S idx) := by
  rcases idx with ⟨⟨μ, hμ⟩, m⟩ | (⟨⟨μ, hμ⟩, m⟩ | ⟨⟨μ, hμ⟩, m⟩)
  · have h0 : μ.im = 0 := (Finset.mem_filter.mp hμ).2
    change eigenFamilyVec M S (Sum.inl ⟨⟨μ, hμ⟩, m⟩) ∈
      Module.End.eigenspace (M.map Complex.ofReal).mulVecLin μ
    rw [eigenFamilyVec, real_eigenspace_iff M μ h0]
    have hre : realPartVec (ofRealVec (realEigenSubBasis M μ m : n → ℝ)) =
        (realEigenSubBasis M μ m : n → ℝ) := by
      ext row; simp [realPartVec_apply, ofRealVec_apply]
    have him : imagPartVec (ofRealVec (realEigenSubBasis M μ m : n → ℝ)) = 0 := by
      ext row; simp [imagPartVec_apply, ofRealVec_apply]
    rw [hre, him]
    exact ⟨(realEigenSubBasis M μ m).2, zero_mem _⟩
  · exact (complexEigenSubBasis M μ m).2
  · exact (conj_mem_eigenspace_iff M μ _).mp (complexEigenSubBasis M μ m).2

private lemma eigenFamilyVec_linearIndependent (M : Matrix n n ℝ) (S : Finset ℂ)
    (hstar : ∀ μ ∈ S, star μ ∈ S) :
    LinearIndependent ℂ (eigenFamilyVec M S) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hc
  let TC : Module.End ℂ (n → ℂ) := (M.map Complex.ofReal).mulVecLin
  let g : ℂ → (n → ℂ) := fun ν =>
    ∑ idx, if eigenFamilyVal (M := M) S idx = ν then coeff idx • eigenFamilyVec M S idx else 0
  have hg_sum : ∑ ν ∈ S, g ν = 0 := by
    have hswap : (∑ ν ∈ S, g ν) =
        ∑ idx, ∑ ν ∈ S,
          if eigenFamilyVal (M := M) S idx = ν then coeff idx • eigenFamilyVec M S idx else 0 :=
      Finset.sum_comm
    rw [hswap]
    have hinner : ∀ idx, (∑ ν ∈ S,
        if eigenFamilyVal (M := M) S idx = ν then coeff idx • eigenFamilyVec M S idx else 0) =
        coeff idx • eigenFamilyVec M S idx := by
      intro idx
      rw [Finset.sum_ite_eq]
      exact ite_eq_left_iff.mpr fun hnot => absurd (eigenFamilyVal_mem S M hstar idx) hnot
    simp_rw [hinner]
    exact hc
  have hg_mem : ∀ ν ∈ S, g ν ∈ Module.End.eigenspace TC ν := by
    intro ν _
    refine Submodule.sum_mem _ fun idx _ => ?_
    split_ifs with heq
    · subst heq
      exact Submodule.smul_mem _ _ (eigenFamilyVec_mem_eigenspace M S idx)
    · exact zero_mem _
  have hg0 := eigenspaces_eq_zero_of_sum_eq_zero TC S g hg_mem hg_sum
  intro idx₀
  rcases idx₀ with ⟨⟨μ, hμ⟩, m₀⟩ | (⟨⟨μ, hμ⟩, m₀⟩ | ⟨⟨μ, hμ⟩, m₀⟩)
  · have hμS : μ ∈ S := (Finset.mem_filter.mp hμ).1
    have h0 : μ.im = 0 := (Finset.mem_filter.mp hμ).2
    have hgμ := hg0 μ hμS
    have hcollapse : g μ =
        ∑ m, coeff (Sum.inl ⟨⟨μ, hμ⟩, m⟩) •
          ofRealVec ((realEigenSubBasis M μ m : n → ℝ)) := by
      dsimp only [g]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hpos0 : (∑ x : Σ ν : S.filter (fun ν => 0 < ν.im),
          Fin (Module.finrank ℂ (Module.End.eigenspace TC ν.1)),
          if eigenFamilyVal (M := M) S (Sum.inr (Sum.inl x)) = μ then
            coeff (Sum.inr (Sum.inl x)) • eigenFamilyVec M S (Sum.inr (Sum.inl x))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hpos : 0 < x.1.1.im := (Finset.mem_filter.mp x.1.2).2
        have hne : eigenFamilyVal (M := M) S (Sum.inr (Sum.inl x)) ≠ μ := by
          intro heq
          have him := congr_arg Complex.im heq
          change x.1.1.im = μ.im at him
          linarith
        exact ite_eq_right_iff.mpr fun h => absurd h hne
      have hneg0 : (∑ x : Σ ν : S.filter (fun ν => 0 < ν.im),
          Fin (Module.finrank ℂ (Module.End.eigenspace TC ν.1)),
          if eigenFamilyVal (M := M) S (Sum.inr (Sum.inr x)) = μ then
            coeff (Sum.inr (Sum.inr x)) • eigenFamilyVec M S (Sum.inr (Sum.inr x))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hpos : 0 < x.1.1.im := (Finset.mem_filter.mp x.1.2).2
        have hne : eigenFamilyVal (M := M) S (Sum.inr (Sum.inr x)) ≠ μ := by
          intro heq
          have him := congr_arg Complex.im heq
          change (star x.1.1).im = μ.im at him
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        exact ite_eq_right_iff.mpr fun h => absurd h hne
      rw [hpos0, hneg0, add_zero, add_zero, Fintype.sum_sigma]
      rw [Finset.sum_eq_single (⟨μ, hμ⟩ : S.filter (fun ν => ν.im = 0))]
      · refine Finset.sum_congr rfl fun m _ => ?_
        change (if μ = μ then
            coeff (Sum.inl ⟨⟨μ, hμ⟩, m⟩) • ofRealVec (realEigenSubBasis M μ m : n → ℝ)
          else 0) = _
        exact ite_eq_left_iff.mpr fun h => absurd rfl h
      · intro ν _ hne
        refine Finset.sum_eq_zero fun m _ => ?_
        have hne' : eigenFamilyVal (M := M) S (Sum.inl ⟨ν, m⟩) ≠ μ := by
          intro h
          exact hne (Subtype.ext h)
        exact ite_eq_right_iff.mpr fun h => absurd h hne'
      · intro hnot
        exact absurd (Finset.mem_univ (⟨μ, hμ⟩ : S.filter (fun ν => ν.im = 0))) hnot
    rw [hcollapse] at hgμ
    have hli0 := linearIndependent_ofRealVec
      ((realEigenSubBasis M μ).linearIndependent.map'
        (Submodule.subtype _) (Submodule.ker_subtype _))
    exact Fintype.linearIndependent_iff.mp hli0 _ hgμ m₀
  · have hμS : μ ∈ S := (Finset.mem_filter.mp hμ).1
    have hp : 0 < μ.im := (Finset.mem_filter.mp hμ).2
    have hgμ := hg0 μ hμS
    have hcollapse : g μ =
        ∑ m, coeff (Sum.inr (Sum.inl ⟨⟨μ, hμ⟩, m⟩)) •
          (complexEigenSubBasis M μ m : n → ℂ) := by
      dsimp only [g]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hinl0 : (∑ x : Σ ν : S.filter (fun ν => ν.im = 0),
          Fin (Module.finrank ℝ (Module.End.eigenspace M.mulVecLin ν.1.re)),
          if eigenFamilyVal (M := M) S (Sum.inl x) = μ then
            coeff (Sum.inl x) • eigenFamilyVec M S (Sum.inl x)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have h0 : x.1.1.im = 0 := (Finset.mem_filter.mp x.1.2).2
        have hne : eigenFamilyVal (M := M) S (Sum.inl x) ≠ μ := by
          intro heq
          have him := congr_arg Complex.im heq
          change x.1.1.im = μ.im at him
          linarith
        exact ite_eq_right_iff.mpr fun h => absurd h hne
      have hneg0 : (∑ x : Σ ν : S.filter (fun ν => 0 < ν.im),
          Fin (Module.finrank ℂ (Module.End.eigenspace TC ν.1)),
          if eigenFamilyVal (M := M) S (Sum.inr (Sum.inr x)) = μ then
            coeff (Sum.inr (Sum.inr x)) • eigenFamilyVec M S (Sum.inr (Sum.inr x))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hpos : 0 < x.1.1.im := (Finset.mem_filter.mp x.1.2).2
        have hne : eigenFamilyVal (M := M) S (Sum.inr (Sum.inr x)) ≠ μ := by
          intro heq
          have him := congr_arg Complex.im heq
          change (star x.1.1).im = μ.im at him
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        exact ite_eq_right_iff.mpr fun h => absurd h hne
      rw [hinl0, hneg0, zero_add, add_zero, Fintype.sum_sigma]
      rw [Finset.sum_eq_single (⟨μ, hμ⟩ : S.filter (fun ν => 0 < ν.im))]
      · refine Finset.sum_congr rfl fun m _ => ?_
        change (if μ = μ then
            coeff (Sum.inr (Sum.inl ⟨⟨μ, hμ⟩, m⟩)) • (complexEigenSubBasis M μ m : n → ℂ)
          else 0) = _
        exact ite_eq_left_iff.mpr fun h => absurd rfl h
      · intro ν _ hne
        refine Finset.sum_eq_zero fun m _ => ?_
        have hne' : eigenFamilyVal (M := M) S (Sum.inr (Sum.inl ⟨ν, m⟩)) ≠ μ := by
          intro h
          exact hne (Subtype.ext h)
        exact ite_eq_right_iff.mpr fun h => absurd h hne'
      · intro hnot
        exact absurd (Finset.mem_univ (⟨μ, hμ⟩ : S.filter (fun ν => 0 < ν.im))) hnot
    rw [hcollapse] at hgμ
    have hli_pos :=
      (complexEigenSubBasis M μ).linearIndependent.map'
        (Submodule.subtype _) (Submodule.ker_subtype _)
    exact Fintype.linearIndependent_iff.mp hli_pos _ hgμ m₀
  · have hμS : μ ∈ S := (Finset.mem_filter.mp hμ).1
    have hp : 0 < μ.im := (Finset.mem_filter.mp hμ).2
    have hstarS : star μ ∈ S := hstar μ hμS
    have hgμ := hg0 (star μ) hstarS
    have hcollapse : g (star μ) =
        ∑ m, coeff (Sum.inr (Sum.inr ⟨⟨μ, hμ⟩, m⟩)) •
          star (complexEigenSubBasis M μ m : n → ℂ) := by
      dsimp only [g]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hinl0 : (∑ x : Σ ν : S.filter (fun ν => ν.im = 0),
          Fin (Module.finrank ℝ (Module.End.eigenspace M.mulVecLin ν.1.re)),
          if eigenFamilyVal (M := M) S (Sum.inl x) = star μ then
            coeff (Sum.inl x) • eigenFamilyVec M S (Sum.inl x)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have h0 : x.1.1.im = 0 := (Finset.mem_filter.mp x.1.2).2
        have hne : eigenFamilyVal (M := M) S (Sum.inl x) ≠ star μ := by
          intro heq
          have him := congr_arg Complex.im heq
          change x.1.1.im = (star μ).im at him
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        exact ite_eq_right_iff.mpr fun h => absurd h hne
      have hpos0 : (∑ x : Σ ν : S.filter (fun ν => 0 < ν.im),
          Fin (Module.finrank ℂ (Module.End.eigenspace TC ν.1)),
          if eigenFamilyVal (M := M) S (Sum.inr (Sum.inl x)) = star μ then
            coeff (Sum.inr (Sum.inl x)) • eigenFamilyVec M S (Sum.inr (Sum.inl x))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hpos : 0 < x.1.1.im := (Finset.mem_filter.mp x.1.2).2
        have hne : eigenFamilyVal (M := M) S (Sum.inr (Sum.inl x)) ≠ star μ := by
          intro heq
          have him := congr_arg Complex.im heq
          change x.1.1.im = (star μ).im at him
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        exact ite_eq_right_iff.mpr fun h => absurd h hne
      rw [hinl0, hpos0, zero_add, zero_add, Fintype.sum_sigma]
      rw [Finset.sum_eq_single (⟨μ, hμ⟩ : S.filter (fun ν => 0 < ν.im))]
      · refine Finset.sum_congr rfl fun m _ => ?_
        change (if star μ = star μ then
            coeff (Sum.inr (Sum.inr ⟨⟨μ, hμ⟩, m⟩)) • star (complexEigenSubBasis M μ m : n → ℂ)
          else 0) = _
        exact ite_eq_left_iff.mpr fun h => absurd rfl h
      · intro ν _ hne
        refine Finset.sum_eq_zero fun m _ => ?_
        have hne' : eigenFamilyVal (M := M) S (Sum.inr (Sum.inr ⟨ν, m⟩)) ≠ star μ := by
          intro h
          exact hne (Subtype.ext (star_injective h))
        exact ite_eq_right_iff.mpr fun h => absurd h hne'
      · intro hnot
        exact absurd (Finset.mem_univ (⟨μ, hμ⟩ : S.filter (fun ν => 0 < ν.im))) hnot
    rw [hcollapse] at hgμ
    have hstar_sum :
        (∑ m, star (coeff (Sum.inr (Sum.inr ⟨⟨μ, hμ⟩, m⟩))) •
          (complexEigenSubBasis M μ m : n → ℂ)) = 0 := by
      ext row
      have hrow := congr_arg star (congr_fun hgμ row)
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul'] using hrow
    have hli_pos :=
      (complexEigenSubBasis M μ).linearIndependent.map'
        (Submodule.subtype _) (Submodule.ker_subtype _)
    exact star_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_pos _ hstar_sum m₀)

private lemma eigenFamilyVec_span_top (M : Matrix n n ℝ)
    (b₀ : Module.Basis n ℂ (n → ℂ)) (lam₀ : n → ℂ)
    (hb₀ : ∀ i, (M.map Complex.ofReal) *ᵥ b₀ i = lam₀ i • b₀ i) :
    ⊤ ≤ Submodule.span ℂ (Set.range (eigenFamilyVec M (Finset.univ.image lam₀))) := by
  classical
  let TC : Module.End ℂ (n → ℂ) := (M.map Complex.ofReal).mulVecLin
  let TR : Module.End ℝ (n → ℝ) := M.mulVecLin
  let S : Finset ℂ := Finset.univ.image lam₀
  have hstar : ∀ μ ∈ S, star μ ∈ S := star_mem_spectrum_finset M b₀ lam₀ hb₀
  have htop : (⨆ μ ∈ S, Module.End.eigenspace TC μ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span ℂ (Set.range b₀) := by rw [b₀.span_eq]; trivial
    refine Submodule.span_induction (fun y hy => ?_) (zero_mem _)
      (fun y z _ _ hy hz => add_mem hy hz) (fun c y _ hy => Submodule.smul_mem _ c hy) hx
    rcases hy with ⟨i, rfl⟩
    have hmem : b₀ i ∈ Module.End.eigenspace TC (lam₀ i) :=
      Module.End.mem_eigenspace_iff.mpr (hb₀ i)
    exact le_biSup (fun ν => Module.End.eigenspace TC ν)
      (Finset.mem_image_of_mem lam₀ (Finset.mem_univ i)) hmem
  rw [← htop]
  refine iSup₂_le fun μ hμ v hv => ?_
  rcases lt_trichotomy μ.im 0 with hn | h0 | hp
  · have hstarS : star μ ∈ S := hstar μ hμ
    have hsp : 0 < (star μ).im := by simp [hn]
    have hμp : star μ ∈ S.filter (fun ν => 0 < ν.im) := Finset.mem_filter.mpr ⟨hstarS, hsp⟩
    have hstar_mem : star v ∈ Module.End.eigenspace TC (star μ) :=
      (conj_mem_eigenspace_iff M μ v).mp hv
    have hdecomp := (complexEigenSubBasis M (star μ)).sum_repr ⟨star v, hstar_mem⟩
    have hv_eq : v = ∑ m,
        star ((complexEigenSubBasis M (star μ)).repr ⟨star v, hstar_mem⟩ m) •
          eigenFamilyVec M S (Sum.inr (Sum.inr ⟨⟨star μ, hμp⟩, m⟩)) := by
      ext row
      have hval : (∑ m, ((complexEigenSubBasis M (star μ)).repr ⟨star v, hstar_mem⟩) m •
          ((complexEigenSubBasis M (star μ) m : n → ℂ))) = star v := by
        simpa only [map_sum, map_smul, Submodule.subtype_apply] using
          congr_arg (Module.End.eigenspace TC (star μ)).subtype hdecomp
      have hrow' := congr_arg star (congr_fun hval row)
      simpa [eigenFamilyVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        star_sum, star_mul'] using hrow'.symm
    rw [hv_eq]
    exact Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · have hμ0 : μ ∈ S.filter (fun ν => ν.im = 0) := Finset.mem_filter.mpr ⟨hμ, h0⟩
    rcases (real_eigenspace_iff M μ h0 v).mp hv with ⟨hre_mem, him_mem⟩
    have hofReal_mem : ∀ x ∈ Module.End.eigenspace TR μ.re,
        ofRealVec x ∈ Submodule.span ℂ (Set.range (eigenFamilyVec M S)) := by
      intro x hx
      have hxd := (realEigenSubBasis M μ).sum_repr ⟨x, hx⟩
      have hx_eq : ofRealVec x = ∑ m,
          ((realEigenSubBasis M μ).repr ⟨x, hx⟩ m : ℂ) •
            eigenFamilyVec M S (Sum.inl ⟨⟨μ, hμ0⟩, m⟩) := by
        ext row
        have hval : (∑ m, ((realEigenSubBasis M μ).repr ⟨x, hx⟩) m •
            ((realEigenSubBasis M μ m : n → ℝ))) = x := by
          simpa only [map_sum, map_smul, Submodule.subtype_apply] using
            congr_arg (Module.End.eigenspace TR μ.re).subtype hxd
        have hrow := congr_arg Complex.ofReal (congr_fun hval row)
        simpa [eigenFamilyVec, ofRealVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_sum, Complex.ofReal_mul] using hrow.symm
      rw [hx_eq]
      exact Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    have hv_eq : v = ofRealVec (realPartVec v) + Complex.I • ofRealVec (imagPartVec v) := by
      ext row
      apply Complex.ext <;> simp [ofRealVec, realPartVec_apply, imagPartVec_apply]
    rw [hv_eq]
    exact add_mem (hofReal_mem _ hre_mem)
      (Submodule.smul_mem _ Complex.I (hofReal_mem _ him_mem))
  · have hμp : μ ∈ S.filter (fun ν => 0 < ν.im) := Finset.mem_filter.mpr ⟨hμ, hp⟩
    have hdecomp := (complexEigenSubBasis M μ).sum_repr ⟨v, hv⟩
    have hv_eq : v = ∑ m,
        ((complexEigenSubBasis M μ).repr ⟨v, hv⟩ m) •
          eigenFamilyVec M S (Sum.inr (Sum.inl ⟨⟨μ, hμp⟩, m⟩)) := by
      ext row
      have hval : (∑ m, ((complexEigenSubBasis M μ).repr ⟨v, hv⟩) m •
          ((complexEigenSubBasis M μ m : n → ℂ))) = v := by
        simpa only [map_sum, map_smul, Submodule.subtype_apply] using
          congr_arg (Module.End.eigenspace TC μ).subtype hdecomp
      have hrow := congr_fun hval row
      simpa [eigenFamilyVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hrow.symm
    rw [hv_eq]
    exact Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private lemma dual_biorthogonal_of_complex_basis
    {j k : ℕ} (hne : Nonempty n)
    {a : Fin j → (n → ℝ)} {b p : Fin k → (n → ℝ)}
    (V : Fin j ⊕ (Fin k ⊕ Fin k) → (n → ℂ))
    (hV_inl : ∀ i, V (Sum.inl i) = ofRealVec (a i))
    (hV_inr_inl : ∀ r, V (Sum.inr (Sum.inl r)) = complexVec (b r) (p r))
    (hV_inr_inr : ∀ r, V (Sum.inr (Sum.inr r)) = star (complexVec (b r) (p r)))
    (hV_li : LinearIndependent ℂ V)
    (hV_span : ⊤ ≤ Submodule.span ℂ (Set.range V)) :
    j + 2 * k = Fintype.card n ∧
    ∃ (c : Fin j → (n → ℝ)) (d q : Fin k → (n → ℝ)),
      (∀ i i', i ≠ i' → c i ⬝ᵥ a i' = 0) ∧
      (∀ i, c i ⬝ᵥ a i ≠ 0) ∧
      (∀ i r, c i ⬝ᵥ b r = 0 ∧ c i ⬝ᵥ p r = 0) ∧
      (∀ r i, d r ⬝ᵥ a i = 0 ∧ q r ⬝ᵥ a i = 0) ∧
      (∀ r s, r ≠ s →
        d r ⬝ᵥ b s = 0 ∧ q r ⬝ᵥ p s = 0 ∧ q r ⬝ᵥ b s = 0 ∧ d r ⬝ᵥ p s = 0) ∧
      (∀ r, d r ⬝ᵥ b r = q r ⬝ᵥ p r ∧ q r ⬝ᵥ b r = -(d r ⬝ᵥ p r)) ∧
      (∀ r, 0 < complexPairNorm (b r) (d r) (q r)) := by
  classical
  have hV_nonempty : Nonempty (Fin j ⊕ (Fin k ⊕ Fin k)) := by
    by_contra h_empty
    have hspan_bot : Submodule.span ℂ (Set.range V) = ⊥ := by
      rw [Set.range_eq_empty_iff.mpr ⟨fun x => h_empty ⟨x⟩⟩, Submodule.span_empty]
    have htop_bot : (⊤ : Submodule ℂ (n → ℂ)) = ⊥ :=
      le_antisymm (hV_span.trans (le_of_eq hspan_bot)) bot_le
    rcases hne with ⟨r0⟩
    have hmem : (Pi.single r0 (1 : ℂ)) ∈ (⊤ : Submodule ℂ (n → ℂ)) := trivial
    rw [htop_bot, Submodule.mem_bot] at hmem
    have h10 := congr_fun hmem r0
    simp at h10
  let B_V : Module.Basis (Fin j ⊕ (Fin k ⊕ Fin k)) ℂ (n → ℂ) :=
    Module.Basis.mk hV_li hV_span
  have hBV_apply : ∀ idx row, B_V idx row = V idx row :=
    fun idx row => congr_fun (congr_fun (Module.Basis.coe_mk hV_li hV_span) idx) row
  have hcard : j + 2 * k = Fintype.card n := by
    have hfr := Module.finrank_eq_card_basis B_V
    simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at hfr
    omega
  let P : Matrix n (Fin j ⊕ (Fin k ⊕ Fin k)) ℂ := fun row idx => V idx row
  let Q : Matrix (Fin j ⊕ (Fin k ⊕ Fin k)) n ℂ :=
    LinearMap.toMatrix' B_V.equivFun.toLinearMap
  have hQP : Q * P = 1 := by
    ext idx₁ idx₂
    have h1 := congr_fun
      (LinearMap.toMatrix'_mulVec B_V.equivFun.toLinearMap (B_V idx₂)) idx₁
    simp only [LinearEquiv.coe_coe, Module.Basis.equivFun_apply, Module.Basis.repr_self,
      Finsupp.single_apply] at h1
    have hmul : (Q * P) idx₁ idx₂ =
        (LinearMap.toMatrix' B_V.equivFun.toLinearMap *ᵥ B_V idx₂) idx₁ := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun row _ => ?_
      dsimp only [Q, P]
      rw [hBV_apply]
    rw [hmul, h1, Matrix.one_apply]
    by_cases heq : idx₁ = idx₂
    · subst heq; simp
    · simp [heq, Ne.symm heq]
  have hPQ : P * Q = 1 := by
    ext row₁ row₂
    have hsum := congr_fun (B_V.sum_equivFun (Pi.single row₂ 1)) row₁
    have hmul : (P * Q) row₁ row₂ =
        ∑ idx, B_V.equivFun (Pi.single row₂ 1) idx * P row₁ idx := by
      simp only [Matrix.mul_apply, Q, LinearMap.toMatrix'_apply, LinearEquiv.coe_coe]
      refine Finset.sum_congr rfl fun idx _ => mul_comm _ _
    have hrhs : (∑ idx, (B_V.equivFun (Pi.single row₂ 1)) idx • B_V idx) row₁ =
        ∑ idx, B_V.equivFun (Pi.single row₂ 1) idx * P row₁ idx := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hBV_apply, P]
    rw [hmul, ← hrhs, hsum, Pi.single_apply, Matrix.one_apply, eq_comm]
  let τ : (Fin j ⊕ (Fin k ⊕ Fin k)) ≃ (Fin j ⊕ (Fin k ⊕ Fin k)) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)
  have hV_τ : ∀ idx row, V (τ idx) row = star (V idx row) := by
    intro idx row
    rcases idx with i | (r | r)
    · simp [τ, hV_inl, ofRealVec, Complex.conj_ofReal]
    · simp [τ, hV_inr_inl, hV_inr_inr]
    · simp [τ, hV_inr_inl, hV_inr_inr]
  have hQ_τ : ∀ idx row, Q (τ idx) row = star (Q idx row) := by
    let Q' : Matrix (Fin j ⊕ (Fin k ⊕ Fin k)) n ℂ := fun idx row => star (Q (τ idx) row)
    have hQ'P : Q' * P = 1 := by
      ext idx idx'
      have h1 := congr_arg star (congr_fun (congr_fun hQP (τ idx)) (τ idx'))
      have h_rhs : star ((1 : Matrix (Fin j ⊕ (Fin k ⊕ Fin k)) _ ℂ) (τ idx) (τ idx')) =
          (1 : Matrix (Fin j ⊕ (Fin k ⊕ Fin k)) _ ℂ) idx idx' := by
        simp [Matrix.one_apply, τ.injective.eq_iff]
      rw [h_rhs] at h1
      have hlhs : (Q' * P) idx idx' = star ((Q * P) (τ idx) (τ idx')) := by
        rw [Matrix.mul_apply, Matrix.mul_apply, star_sum]
        refine Finset.sum_congr rfl fun row _ => ?_
        dsimp only [Q', P]
        rw [star_mul', hV_τ, star_star]
      rw [hlhs, h1]
    have hQ'_eq : Q' = Q := by
      calc
        Q' = Q' * (P * Q) := by rw [hPQ, Matrix.mul_one]
        _ = (Q' * P) * Q := by rw [Matrix.mul_assoc]
        _ = Q := by rw [hQ'P, Matrix.one_mul]
    intro idx row
    have h := congr_arg star (congr_fun (congr_fun hQ'_eq idx) row)
    simpa [Q'] using h
  let u : Fin j ⊕ (Fin k ⊕ Fin k) → (n → ℂ) := fun idx row => star (Q idx row)
  have hu_dot : ∀ idx idx', star (u idx) ⬝ᵥ V idx' = if idx = idx' then 1 else 0 := by
    intro idx idx'
    have h := congr_fun (congr_fun hQP idx) idx'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [u, P, dotProduct] using h
  let c : Fin j → (n → ℝ) := fun i => realPartVec (u (Sum.inl i))
  let d : Fin k → (n → ℝ) := fun r => realPartVec (u (Sum.inr (Sum.inl r)))
  let q : Fin k → (n → ℝ) := fun r => imagPartVec (u (Sum.inr (Sum.inl r)))
  have hu_inl : ∀ i : Fin j, u (Sum.inl i) = ofRealVec (c i) := by
    intro i
    ext row
    have hreal : star (u (Sum.inl i) row) = u (Sum.inl i) row := by
      have h := hQ_τ (Sum.inl i) row
      simpa [u, τ] using h
    have him0 : (u (Sum.inl i) row).im = 0 := Complex.conj_eq_iff_im.mp hreal
    apply Complex.ext <;> simp [ofRealVec, c, realPartVec_apply, him0]
  have hu_inr_inl : ∀ r : Fin k, u (Sum.inr (Sum.inl r)) = complexVec (d r) (q r) :=
    fun r => (complexVec_realPart_imagPart (u (Sum.inr (Sum.inl r)))).symm
  have hu_inr_inr : ∀ r : Fin k, u (Sum.inr (Sum.inr r)) = star (complexVec (d r) (q r)) := by
    intro r
    ext row
    have h := hQ_τ (Sum.inr (Sum.inl r)) row
    have hτ : τ (Sum.inr (Sum.inl r)) = Sum.inr (Sum.inr r) := rfl
    rw [hτ] at h
    have hrow : u (Sum.inr (Sum.inr r)) row = star (u (Sum.inr (Sum.inl r)) row) := by
      simp only [u]
      rw [h, star_star]
    rw [hrow, hu_inr_inl]
    rfl
  refine ⟨hcard, c, d, q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i' hne'
    have h := hu_dot (Sum.inl i) (Sum.inl i')
    rw [hu_inl i, hV_inl i', star_ofRealVec_dotProduct_ofRealVec,
      ite_eq_right_iff.mpr (by simp [hne'])] at h
    exact Complex.ofReal_eq_zero.mp h
  · intro i
    have h := hu_dot (Sum.inl i) (Sum.inl i)
    rw [hu_inl i, hV_inl i, star_ofRealVec_dotProduct_ofRealVec,
      ite_eq_left_iff.mpr (fun h => absurd rfl h)] at h
    have h1 : c i ⬝ᵥ a i = 1 := Complex.ofReal_injective h
    rw [h1]
    exact one_ne_zero
  · intro i r
    have h := hu_dot (Sum.inl i) (Sum.inr (Sum.inl r))
    rw [hu_inl i, hV_inr_inl r, star_ofRealVec_dotProduct_complexVec] at h
    simp only [reduceCtorEq, ↓reduceIte] at h
    exact ⟨Complex.ofReal_eq_zero.mp (by simpa using congr_arg Complex.re h),
      Complex.ofReal_eq_zero.mp (by simpa using congr_arg Complex.im h)⟩
  · intro r i
    have h := hu_dot (Sum.inr (Sum.inl r)) (Sum.inl i)
    rw [hu_inr_inl r, hV_inl i, star_complexVec_dotProduct_ofRealVec] at h
    simp only [reduceCtorEq, ↓reduceIte] at h
    exact ⟨by simpa using congr_arg Complex.re h,
      neg_eq_zero.mp (by simpa using congr_arg Complex.im h)⟩
  · intro r s hne'
    have h1 := hu_dot (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl s))
    have h2 := hu_dot (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inl s))
    rw [hu_inr_inl r, hV_inr_inl s, ite_eq_right_iff.mpr (by simp [hne'])] at h1
    rw [hu_inr_inr r, hV_inr_inl s, ite_eq_right_iff.mpr (by simp)] at h2
    exact cross_pair_biorthogonal_eq_zero h1 h2
  · intro r
    have h2 := hu_dot (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inl r))
    rw [hu_inr_inr r, hV_inr_inl r, ite_eq_right_iff.mpr (by simp)] at h2
    exact (conj_biorthogonal_iff (b r) (p r) (d r) (q r)).mp h2
  · intro r
    have h1 := hu_dot (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl r))
    rw [hu_inr_inl r, hV_inr_inl r, ite_eq_left_iff.mpr (fun h => absurd rfl h)] at h1
    have hdq : d r ⬝ᵥ b r = q r ⬝ᵥ p r ∧ q r ⬝ᵥ b r = -(d r ⬝ᵥ p r) := by
      have h2 := hu_dot (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inl r))
      rw [hu_inr_inr r, hV_inr_inl r, ite_eq_right_iff.mpr (by simp)] at h2
      exact (conj_biorthogonal_iff (b r) (p r) (d r) (q r)).mp h2
    have hsq := normSq_dotProduct_star_complexVec hdq.1 hdq.2
    rw [h1, Complex.normSq_one] at hsq
    linarith

private lemma exists_biorthogonal_eigensystem [DecidableEq n] (M : Matrix n n ℝ)
    (hM : PaperLib.Matrix.IsDiagonalizable (M.map Complex.ofReal)) :
    ∃ (j k : ℕ) (_ : j + 2 * k = Fintype.card n)
      (α : Fin j → ℝ) (a c : Fin j → (n → ℝ))
      (σ ω : Fin k → ℝ) (b p d q : Fin k → (n → ℝ)),
      LinearIndependent ℝ (Sum.elim a (Sum.elim b p)) ∧
      (∀ i, M *ᵥ a i = α i • a i) ∧
      (∀ r, M *ᵥ b r = σ r • b r - ω r • p r ∧ M *ᵥ p r = σ r • p r + ω r • b r) ∧
      (∀ r, 0 < ω r) ∧
      (∀ i i', i ≠ i' → c i ⬝ᵥ a i' = 0) ∧
      (∀ i, c i ⬝ᵥ a i ≠ 0) ∧
      (∀ i r, c i ⬝ᵥ b r = 0 ∧ c i ⬝ᵥ p r = 0) ∧
      (∀ r i, d r ⬝ᵥ a i = 0 ∧ q r ⬝ᵥ a i = 0) ∧
      (∀ r s, r ≠ s →
        d r ⬝ᵥ b s = 0 ∧ q r ⬝ᵥ p s = 0 ∧ q r ⬝ᵥ b s = 0 ∧ d r ⬝ᵥ p s = 0) ∧
      (∀ r, d r ⬝ᵥ b r = q r ⬝ᵥ p r ∧ q r ⬝ᵥ b r = -(d r ⬝ᵥ p r)) ∧
      (∀ r, 0 < complexPairNorm (b r) (d r) (q r)) := by
  classical
  by_cases hne : Nonempty n
  · obtain ⟨b₀, lam₀, hb₀⟩ :=
      (PaperLib.Matrix.isDiagonalizable_iff_exists_basis (M.map Complex.ofReal)).mp hM
    let S : Finset ℂ := Finset.univ.image lam₀
    have hstar : ∀ μ ∈ S, star μ ∈ S := star_mem_spectrum_finset M b₀ lam₀ hb₀
    let Idx₀ := Σ μ : S.filter (fun μ => μ.im = 0),
      Fin (Module.finrank ℝ (Module.End.eigenspace M.mulVecLin μ.1.re))
    let Idx_pos := Σ μ : S.filter (fun μ => 0 < μ.im),
      Fin (Module.finrank ℂ (Module.End.eigenspace (M.map Complex.ofReal).mulVecLin μ.1))
    let j : ℕ := Fintype.card Idx₀
    let k : ℕ := Fintype.card Idx_pos
    let e₀ : Fin j ≃ Idx₀ := (Fintype.equivFin Idx₀).symm
    let e_pos : Fin k ≃ Idx_pos := (Fintype.equivFin Idx_pos).symm
    let α : Fin j → ℝ := fun i => (e₀ i).1.1.re
    let a : Fin j → (n → ℝ) := fun i => (realEigenSubBasis M (e₀ i).1.1 (e₀ i).2 : n → ℝ)
    let σ : Fin k → ℝ := fun r => (e_pos r).1.1.re
    let ω : Fin k → ℝ := fun r => (e_pos r).1.1.im
    let w_pos : Fin k → (n → ℂ) :=
      fun r => (complexEigenSubBasis M (e_pos r).1.1 (e_pos r).2 : n → ℂ)
    let b : Fin k → (n → ℝ) := fun r => realPartVec (w_pos r)
    let p : Fin k → (n → ℝ) := fun r => imagPartVec (w_pos r)
    have hω_pos : ∀ r, 0 < ω r := fun r => (Finset.mem_filter.mp (e_pos r).1.2).2
    have ha_eig : ∀ i, M *ᵥ a i = α i • a i :=
      fun i => Module.End.mem_eigenspace_iff.mp (realEigenSubBasis M (e₀ i).1.1 (e₀ i).2).2
    have hbp_eig : ∀ r, M *ᵥ b r = σ r • b r - ω r • p r ∧ M *ᵥ p r = σ r • p r + ω r • b r := by
      intro r
      have heq :=
        Module.End.mem_eigenspace_iff.mp (complexEigenSubBasis M (e_pos r).1.1 (e_pos r).2).2
      have hlam : (e_pos r).1.1 = (σ r : ℂ) + (ω r : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [σ, ω]
      have hw_eq : w_pos r = complexVec (b r) (p r) := (complexVec_realPart_imagPart (w_pos r)).symm
      change (M.map Complex.ofReal) *ᵥ w_pos r = (e_pos r).1.1 • w_pos r at heq
      rw [hw_eq, hlam] at heq
      exact (rightEigenvector_complexVec_iff M (σ r) (ω r) (b r) (p r)).mp heq
    let eIdx : (Fin j ⊕ (Fin k ⊕ Fin k)) ≃ (Idx₀ ⊕ (Idx_pos ⊕ Idx_pos)) :=
      e₀.sumCongr (e_pos.sumCongr e_pos)
    let V : Fin j ⊕ (Fin k ⊕ Fin k) → (n → ℂ) :=
      Sum.elim (fun i => ofRealVec (a i))
        (Sum.elim (fun r => complexVec (b r) (p r))
          (fun r => star (complexVec (b r) (p r))))
    have hV_comp : V = eigenFamilyVec M S ∘ eIdx := by
      ext idx row
      rcases idx with i | (r | r)
      · rfl
      · have hw_eq : complexVec (b r) (p r) = w_pos r := complexVec_realPart_imagPart (w_pos r)
        change complexVec (b r) (p r) row = eigenFamilyVec M S (Sum.inr (Sum.inl (e_pos r))) row
        rw [hw_eq]
        rfl
      · have hw_eq : complexVec (b r) (p r) = w_pos r := complexVec_realPart_imagPart (w_pos r)
        change star (complexVec (b r) (p r)) row =
          eigenFamilyVec M S (Sum.inr (Sum.inr (e_pos r))) row
        rw [hw_eq]
        rfl
    have hV_li : LinearIndependent ℂ V := by
      rw [hV_comp]
      exact (eigenFamilyVec_linearIndependent M S hstar).comp eIdx eIdx.injective
    have hV_span : ⊤ ≤ Submodule.span ℂ (Set.range V) := by
      rw [hV_comp, eIdx.surjective.range_comp]
      exact eigenFamilyVec_span_top M b₀ lam₀ hb₀
    obtain ⟨hcard, c, d, q, hca_o, hca_d, hcbp_o, hdqa_o, hdqbp_c, hdqbp_s, hν_pos⟩ :=
      dual_biorthogonal_of_complex_basis hne V
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hV_li hV_span
    exact ⟨j, k, hcard, α, a, c, σ, ω, b, p, d, q,
      linearIndependent_real_and_complexPair hV_li,
      ha_eig, hbp_eig, hω_pos, hca_o, hca_d, hcbp_o, hdqa_o, hdqbp_c, hdqbp_s, hν_pos⟩
  · have hcard0 : Fintype.card n = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun r => hne ⟨r⟩⟩
    refine ⟨0, 0, by omega, Fin.elim0, Fin.elim0, Fin.elim0,
      Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      ?_, fun i => Fin.elim0 i, fun r => Fin.elim0 r, fun r => Fin.elim0 r,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
    rw [Fintype.linearIndependent_iff]
    intro _ _ idx
    rcases idx with i | (r | r)
    · exact Fin.elim0 i
    · exact Fin.elim0 r
    · exact Fin.elim0 r

end MatrixEigenHelpers

end ExistenceHelpers

section MainExistence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Existence of the real geometric decomposition: for any real matrix `M : Matrix n n ℝ`
whose complexification `M.map Complex.ofReal` is diagonalizable, there exist `j, k : ℕ` with
`j + 2 * k = Fintype.card n` and a complete biorthogonal system of `j` real eigenpairs
`(α_i, a_i, c_i)` and `k` complex conjugate eigenpairs
`(σ_r ± i ω_r, b_r ± i p_r, d_r ± i q_r)` with `ω_r > 0` satisfying `LinearIndependent`,
the right and left eigenvector equations, all biorthogonality conditions, `c_i ⬝ᵥ a_i ≠ 0`,
`complexPairNorm (b r) (d r) (q r) > 0`, and
`M = realGeometricDecomposition α a c σ ω b p d q`. -/
theorem exists_realGeometricDecomposition (M : Matrix n n ℝ)
    (hM : PaperLib.Matrix.IsDiagonalizable (M.map Complex.ofReal)) :
    ∃ (j k : ℕ) (_ : j + 2 * k = Fintype.card n)
      (α : Fin j → ℝ) (a c : Fin j → (n → ℝ))
      (σ ω : Fin k → ℝ) (b p d q : Fin k → (n → ℝ)),
      LinearIndependent ℝ (Sum.elim a (Sum.elim b p)) ∧
      (∀ i, M *ᵥ a i = α i • a i) ∧
      (∀ r, M *ᵥ b r = σ r • b r - ω r • p r ∧ M *ᵥ p r = σ r • p r + ω r • b r) ∧
      (∀ i, c i ᵥ* M = α i • c i) ∧
      (∀ r, d r ᵥ* M = σ r • d r + ω r • q r ∧ q r ᵥ* M = σ r • q r - ω r • d r) ∧
      (∀ r, 0 < ω r) ∧
      (∀ i i', i ≠ i' → c i ⬝ᵥ a i' = 0) ∧
      (∀ i, c i ⬝ᵥ a i ≠ 0) ∧
      (∀ i r, c i ⬝ᵥ b r = 0 ∧ c i ⬝ᵥ p r = 0) ∧
      (∀ r i, d r ⬝ᵥ a i = 0 ∧ q r ⬝ᵥ a i = 0) ∧
      (∀ r s, r ≠ s →
        d r ⬝ᵥ b s = 0 ∧ q r ⬝ᵥ p s = 0 ∧ q r ⬝ᵥ b s = 0 ∧ d r ⬝ᵥ p s = 0) ∧
      (∀ r, d r ⬝ᵥ b r = q r ⬝ᵥ p r ∧ q r ⬝ᵥ b r = -(d r ⬝ᵥ p r)) ∧
      (∀ r, 0 < complexPairNorm (b r) (d r) (q r)) ∧
      M = realGeometricDecomposition α a c σ ω b p d q := by
  obtain ⟨j, k, hcard, α, a, c, σ, ω, b, p, d, q, hli, ha, hbp, hω, hca_o, hca_d,
    hcbp_o, hdqa_o, hdqbp_c, hdqbp_s, hν⟩ := exists_biorthogonal_eigensystem M hM
  have hDecomp : M = realGeometricDecomposition α a c σ ω b p d q :=
    realGeometricDecomposition_eq_of_biorthogonal M α a c σ ω b p d q
      hcard hli ha hbp hca_o hca_d hcbp_o hdqa_o hdqbp_c hdqbp_s (fun r => ne_of_gt (hν r))
  have hc_left : ∀ i, c i ᵥ* M = α i • c i := by
    intro i
    rw [hDecomp]
    ext col
    have hcomp_zero :
        (c i ᵥ* ∑ r : Fin k, complexEigenComponent (σ r) (ω r) (b r) (p r) (d r) (q r)) = 0 := by
      rw [Matrix.vecMul_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      exact vecMul_complexEigenComponent_eq_zero_of_ortho (σ r) (ω r) (b r) (p r) (d r) (q r)
        (c i) (hcbp_o i r).1 (hcbp_o i r).2
    have hsum1 :
        (c i ᵥ* ∑ i' : Fin j, (α i' / (c i' ⬝ᵥ a i')) • Matrix.vecMulVec (a i') (c i')) =
          α i • c i := by
      rw [Matrix.vecMul_sum]
      rw [Finset.sum_eq_single i]
      · rw [Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, smul_smul,
          div_mul_cancel₀ _ (hca_d i)]
      · intro i' _ hne
        rw [Matrix.vecMul_smul, Matrix.vecMul_vecMulVec,
          hca_o i i' (Ne.symm hne), zero_smul, smul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hsum := congr_fun (by
      rw [realGeometricDecomposition_def, Matrix.vecMul_add, hsum1, hcomp_zero, add_zero] :
        c i ᵥ* realGeometricDecomposition α a c σ ω b p d q = α i • c i) col
    exact hsum
  have hdq_left : ∀ r,
      d r ᵥ* M = σ r • d r + ω r • q r ∧ q r ᵥ* M = σ r • q r - ω r • d r := by
    intro r
    have hreal_zero : ∀ (v : n → ℝ), (∀ i, v ⬝ᵥ a i = 0) →
        (v ᵥ* ∑ i : Fin j, (α i / (c i ⬝ᵥ a i)) • Matrix.vecMulVec (a i) (c i)) = 0 := by
      intro v hv
      rw [Matrix.vecMul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, hv i, zero_smul, smul_zero]
    constructor
    · rw [hDecomp, realGeometricDecomposition_def, Matrix.vecMul_add,
        hreal_zero (d r) (fun i => (hdqa_o r i).1), zero_add, Matrix.vecMul_sum]
      rw [Finset.sum_eq_single r]
      · exact vecMul_real_complexEigenComponent (σ r) (ω r)
          (hdqbp_s r).1 (hdqbp_s r).2 (ne_of_gt (hν r))
      · intro s _ hne
        exact vecMul_complexEigenComponent_eq_zero_of_ortho (σ s) (ω s) (b s) (p s) (d s) (q s)
          (d r) (hdqbp_c r s (Ne.symm hne)).1 (hdqbp_c r s (Ne.symm hne)).2.2.2
      · intro hr
        exact absurd (Finset.mem_univ r) hr
    · rw [hDecomp, realGeometricDecomposition_def, Matrix.vecMul_add,
        hreal_zero (q r) (fun i => (hdqa_o r i).2), zero_add, Matrix.vecMul_sum]
      rw [Finset.sum_eq_single r]
      · exact vecMul_imag_complexEigenComponent (σ r) (ω r)
          (hdqbp_s r).1 (hdqbp_s r).2 (ne_of_gt (hν r))
      · intro s _ hne
        exact vecMul_complexEigenComponent_eq_zero_of_ortho (σ s) (ω s) (b s) (p s) (d s) (q s)
          (q r) (hdqbp_c r s (Ne.symm hne)).2.2.1 (hdqbp_c r s (Ne.symm hne)).2.1
      · intro hr
        exact absurd (Finset.mem_univ r) hr
  exact ⟨j, k, hcard, α, a, c, σ, ω, b, p, d, q, hli, ha, hbp, hc_left, hdq_left, hω,
    hca_o, hca_d, hcbp_o, hdqa_o, hdqbp_c, hdqbp_s, hν, hDecomp⟩

/-- Existence of the real canonical similarity form: for every real matrix `M : Matrix n n ℝ`
whose complexification `M.map Complex.ofReal` is diagonalizable, there exist `j, k : ℕ` with
`j + 2 * k = Fintype.card n`, eigenvalues `α : Fin j → ℝ`, `σ, ω : Fin k → ℝ` (`0 < ω r`),
real vectors `a : Fin j → (n → ℝ)`, `b, p : Fin k → (n → ℝ)`, and a two-sided inverse `B_inv` of
`B_ℝ = realEigenBasisMatrix a b p` such that
`M * B_ℝ = B_ℝ * realCanonicalFormMatrix α σ ω` and
`M = B_ℝ * realCanonicalFormMatrix α σ ω * B_inv`. -/
theorem exists_realCanonicalForm (M : Matrix n n ℝ)
    (hM : PaperLib.Matrix.IsDiagonalizable (M.map Complex.ofReal)) :
    ∃ (j k : ℕ) (_ : j + 2 * k = Fintype.card n)
      (α : Fin j → ℝ) (σ ω : Fin k → ℝ)
      (a : Fin j → (n → ℝ)) (b p : Fin k → (n → ℝ))
      (B_inv : Matrix (Fin j ⊕ (Fin k × Fin 2)) n ℝ),
      (∀ r, 0 < ω r) ∧
      B_inv * realEigenBasisMatrix a b p = 1 ∧
      realEigenBasisMatrix a b p * B_inv = 1 ∧
      M * realEigenBasisMatrix a b p =
        realEigenBasisMatrix a b p * realCanonicalFormMatrix α σ ω ∧
      M = realEigenBasisMatrix a b p * realCanonicalFormMatrix α σ ω * B_inv := by
  obtain ⟨j, k, hcard, α, a, _, σ, ω, b, p, _, _, hli, ha, hbp, hω, _, _, _, _, _, _, _⟩ :=
    exists_biorthogonal_eigensystem M hM
  obtain ⟨B_inv, hB1, hB2⟩ := exists_inv_realEigenBasisMatrix hcard hli
  have hmul := mul_realEigenBasisMatrix_eq_mul_realCanonicalFormMatrix M α σ ω a b p ha hbp
  refine ⟨j, k, hcard, α, σ, ω, a, b, p, B_inv, hω, hB1, hB2, hmul, ?_⟩
  calc
    M = M * 1 := (Matrix.mul_one M).symm
    _ = M * (realEigenBasisMatrix a b p * B_inv) := by rw [hB2]
    _ = (M * realEigenBasisMatrix a b p) * B_inv := (Matrix.mul_assoc _ _ _).symm
    _ = (realEigenBasisMatrix a b p * realCanonicalFormMatrix α σ ω) * B_inv := by rw [hmul]

end MainExistence

end

end Papers.arxiv_2208_12746
