module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandar Juvekar, Arian Nadjimzadah, "Notions
   of Tensor Rank", arXiv:2210.01183, https://arxiv.org/abs/2210.01183. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Perfect
public import Papers.arxiv_2210_01183.GeometricRank
public import Papers.arxiv_2210_01183.ZariskiTangentSpace

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2210_01183.GStableRank
import Papers.arxiv_2210_01183.WeightedFiltration
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Slice Rank vs. Geometric Rank and Theorem `thm:sr-gr`

This module formalizes Lemma `lem:simple-stuff` (parts 1–3, `main.tex:658-662`), the determinantal
tangent space bound $\mathrm{SR}(T_A M_r) \le 2r$ (`main.tex:653-656`), Lemma `lem:key-mosh`
(`main.tex:632-637`), and **Theorem `thm:sr-gr`** (`main.tex:547-552`, [CM21]):
$\mathrm{SR}(T) \le 3\,\mathrm{GR}(T)$ for every $3$-tensor $T$ over a perfect field.

## Main definitions

* `Papers.arxiv_2210_01183.matFlatEquiv`: flattening equivalence
  $K^{m \times n} \simeq K^{m \times n}$.
* `Papers.arxiv_2210_01183.rankLeVariety`: the determinantal variety $M_r$ of $m \times n$
  matrices of rank at most $r$ (`main.tex:626`).

## Main results

* `Papers.arxiv_2210_01183.matrixSpaceSliceRank_le_finrank`,
  `Papers.arxiv_2210_01183.matrixSpaceSliceRank_mono`,
  `Papers.arxiv_2210_01183.matrixSpaceSliceRank_sup_le`: Lemma `lem:simple-stuff` parts 1–3
  (`main.tex:658-662`).
* `Papers.arxiv_2210_01183.matrixSpaceSliceRank_tangent_rankLeVariety_le`:
  $\mathrm{SR}(T_A M_r) \le 2r$ (`main.tex:653-656`).
* `Papers.arxiv_2210_01183.matrixSpaceSliceRank_le_two_mul_add_codim`: Lemma `lem:key-mosh`
  (`main.tex:632-637`), $\mathrm{SR}(L) \le 2r + \mathrm{codim}_L L_r$.
* `Papers.arxiv_2210_01183.algClosureSliceRank_le_two_mul_geometricRank`:
  $\overline{\mathrm{SR}}(T) \le 2\,\mathrm{GR}(T)$ (`main.tex:638-644`).
* `Papers.arxiv_2210_01183.sliceRank_le_three_mul_geometricRank`: **Theorem `thm:sr-gr`**
  (`main.tex:547-552`), $\mathrm{SR}(T) \le 3\,\mathrm{GR}(T)$ over any perfect field.
-/

public section

namespace Papers.arxiv_2210_01183

/-! ### Lemma `lem:simple-stuff` (parts 1–3), determinantal tangent space, and `lem:key-mosh` -/

section KeyMoshkovitzLemma

/-- **Lemma `lem:simple-stuff` part 1 (`main.tex:660`)**: $\mathrm{SR}(L) \le \dim L$ for any
matrix subspace $L \le K^{m \times n}$. -/
theorem matrixSpaceSliceRank_le_finrank {K : Type*} [Field K] {m n : ℕ}
    (L : Submodule K (Matrix (Fin m) (Fin n) K)) :
    matrixSpaceSliceRank L ≤ Module.finrank K L := by
  rw [matrixSpaceSliceRank_eq, sliceRank_le_iff_exists_vanishing_subspaces]
  refine ⟨fun idx ↦ match idx with | 0 => ⊥ | 1 => ⊤ | 2 => ⊤, ?_, ?_⟩
  · rw [Fin.sum_univ_three]
    change (Module.finrank K L - Module.finrank K (⊥ : Submodule K L)) +
      (Module.finrank K (Fin m → K) - Module.finrank K (⊤ : Submodule K (Fin m → K))) +
      (Module.finrank K (Fin n → K) - Module.finrank K (⊤ : Submodule K (Fin n → K))) ≤
      Module.finrank K L
    simp
  · intro x hx
    have h0 : x 0 = 0 := (Submodule.mem_bot K).mp (hx 0)
    exact (matrixSpaceTensor L).map_coord_zero 0 h0

/-- **Lemma `lem:simple-stuff` part 2 (`main.tex:661`)**: if $L' \le L$, then
$\mathrm{SR}(L') \le \mathrm{SR}(L)$. -/
theorem matrixSpaceSliceRank_mono {K : Type*} [Field K] {m n : ℕ}
    {L' L : Submodule K (Matrix (Fin m) (Fin n) K)} (h : L' ≤ L) :
    matrixSpaceSliceRank L' ≤ matrixSpaceSliceRank L := by
  let f : ∀ idx : Fin 3, MatrixSpaceModes L' idx →ₗ[K] MatrixSpaceModes L idx := fun idx ↦
    match idx with | 0 => Submodule.inclusion h | 1 => LinearMap.id | 2 => LinearMap.id
  have hT : matrixSpaceTensor L' = (matrixSpaceTensor L).compLinearMap f := by
    ext x
    simp [MultilinearMap.compLinearMap_apply, matrixSpaceTensor_apply, f]
  rw [matrixSpaceSliceRank_eq, matrixSpaceSliceRank_eq, hT]
  exact sliceRank_compLinearMap_le (by decide) (matrixSpaceTensor L) f

/-- **Lemma `lem:simple-stuff` part 3 (`main.tex:662`)**:
$\mathrm{SR}(L + L') \le \mathrm{SR}(L) + \mathrm{SR}(L')$. -/
theorem matrixSpaceSliceRank_sup_le {K : Type*} [Field K] {m n : ℕ}
    (L L' : Submodule K (Matrix (Fin m) (Fin n) K)) :
    matrixSpaceSliceRank (L ⊔ L') ≤ matrixSpaceSliceRank L + matrixSpaceSliceRank L' := by
  classical
  let φ : (L × L') →ₗ[K] (L ⊔ L' : Submodule K (Matrix (Fin m) (Fin n) K)) :=
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun p q ↦ Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel)
      map_smul' := fun c p ↦ Subtype.ext (by simp [smul_add]) }
  have hsurj : Function.Surjective φ := fun ⟨v, hv⟩ ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_rightInverse_of_surjective φ (LinearMap.range_eq_top.mpr hsurj)
  let f1 : ∀ idx : Fin 3, MatrixSpaceModes (L ⊔ L') idx →ₗ[K] MatrixSpaceModes L idx := fun idx ↦
    match idx with | 0 => (LinearMap.fst K L L').comp ψ | 1 => LinearMap.id | 2 => LinearMap.id
  let f2 : ∀ idx : Fin 3, MatrixSpaceModes (L ⊔ L') idx →ₗ[K] MatrixSpaceModes L' idx := fun idx ↦
    match idx with | 0 => (LinearMap.snd K L L').comp ψ | 1 => LinearMap.id | 2 => LinearMap.id
  have hsum : matrixSpaceTensor (L ⊔ L') =
      (matrixSpaceTensor L).compLinearMap f1 + (matrixSpaceTensor L').compLinearMap f2 := by
    ext x
    rw [add_apply, MultilinearMap.compLinearMap_apply, MultilinearMap.compLinearMap_apply]
    have hsplit : (x 0 : Matrix (Fin m) (Fin n) K) =
        ((LinearMap.fst K L L' (ψ (x 0)) : L) : Matrix (Fin m) (Fin n) K) +
        ((LinearMap.snd K L L' (ψ (x 0)) : L') : Matrix (Fin m) (Fin n) K) := by
      have := congrArg Subtype.val (LinearMap.congr_fun hψ (x 0))
      exact this.symm
    simp only [matrixSpaceTensor_apply, f1, f2, LinearMap.comp_apply, LinearMap.id_apply]
    rw [hsplit]
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  rw [matrixSpaceSliceRank_eq, matrixSpaceSliceRank_eq, matrixSpaceSliceRank_eq, hsum]
  exact (sliceRank_add_le (by decide) _ _).trans (Nat.add_le_add
    (sliceRank_compLinearMap_le (by decide) (matrixSpaceTensor L) f1)
    (sliceRank_compLinearMap_le (by decide) (matrixSpaceTensor L') f2))

/-- Flatten a matrix $A \in K^{m \times n}$ to `Fin m × Fin n → K`. -/
def matFlatEquiv (K : Type*) [Field K] (m n : ℕ) :
    Matrix (Fin m) (Fin n) K ≃ₗ[K] (Fin m × Fin n → K) where
  toFun A p := A p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The determinantal variety $M_r \subseteq K^{m \times n}$ (flattened to `Fin m × Fin n → K`)
of matrices of rank at most $r$ (`main.tex:626`). -/
def rankLeVariety (K : Type*) [Field K] (m n r : ℕ) : Set (Fin m × Fin n → K) :=
  {v | ((matFlatEquiv K m n).symm v).rank ≤ r}

theorem isAffineVariety_rankLeVariety (K : Type*) [Field K] (m n r : ℕ) :
    IsAffineVariety K (rankLeVariety K m n r) := by
  rw [isAffineVariety_iff_exists_set]
  refine ⟨{q | ∃ (row : Fin (r + 1) ↪ Fin m) (col : Fin (r + 1) ↪ Fin n),
    q = (Matrix.of fun a b : Fin (r + 1) ↦ MvPolynomial.X (row a, col b)).det}, ?_⟩
  ext v
  simp only [rankLeVariety, Set.mem_ofPred_eq, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  constructor
  · rintro hv _ ⟨row, col, rfl⟩
    rw [RingHom.map_det]
    have heq : (MvPolynomial.eval v).mapMatrix
        (Matrix.of fun a b : Fin (r + 1) ↦ MvPolynomial.X (row a, col b)) =
        ((matFlatEquiv K m n).symm v).submatrix row col := by
      ext a b
      change MvPolynomial.eval v (MvPolynomial.X (row a, col b)) = v (row a, col b)
      exact MvPolynomial.eval_X _
    rw [heq]
    exact hv row col
  · intro hv row col
    have h := hv _ ⟨row, col, rfl⟩
    rw [RingHom.map_det] at h
    have heq : (MvPolynomial.eval v).mapMatrix
        (Matrix.of fun a b : Fin (r + 1) ↦ MvPolynomial.X (row a, col b)) =
        ((matFlatEquiv K m n).symm v).submatrix row col := by
      ext a b
      change MvPolynomial.eval v (MvPolynomial.X (row a, col b)) = v (row a, col b)
      exact MvPolynomial.eval_X _
    rwa [heq] at h

/-- Normal form for a rank-$r$ matrix: there exist invertible $P \in GL_m(K), Q \in GL_n(K)$ such
that $P A Q$ is the diagonal block $\mathrm{diag}(I_r, 0)$. -/
private lemma exists_equiv_diagBlock {K : Type*} [Field K] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (hr : A.rank = r) :
    ∃ (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin n) (Fin n) K),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * A * Q = Matrix.of fun i j ↦ if i.val = j.val ∧ i.val < r then (1 : K) else 0 := by
  classical
  let Rng := LinearMap.range A.mulVecLin
  let Ker := LinearMap.ker A.mulVecLin
  have hrng : Module.finrank K Rng = r := hr
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hker : Module.finrank K Ker = n - r := by
    rw [Module.finrank_fin_fun] at hrn
    change Module.finrank K Rng + Module.finrank K Ker = n at hrn
    omega
  have hrm : r ≤ m := by
    rw [← hr]; simpa [Fintype.card_fin] using A.rank_le_card_height
  have hrn_le : r ≤ n := by
    rw [← hr]; simpa [Fintype.card_fin] using A.rank_le_card_width
  obtain ⟨C_rng, hCrng⟩ := Submodule.exists_isCompl Rng
  have hCrng_dim : Module.finrank K C_rng = m - r := by
    have h := Submodule.finrank_add_eq_of_isCompl hCrng
    rw [Module.finrank_fin_fun] at h; omega
  let bRng : Module.Basis (Fin r) K Rng := (Module.finBasis K Rng).reindex (finCongr hrng)
  let bCrng : Module.Basis (Fin (m - r)) K C_rng :=
    (Module.finBasis K C_rng).reindex (finCongr hCrng_dim)
  let bKer : Module.Basis (Fin (n - r)) K Ker :=
    (Module.finBasis K Ker).reindex (finCongr hker)
  -- Lift each `bRng t` to a preimage `u t : Fin n → K` with `A *ᵥ u t = bRng t`.
  choose u hu using fun t : Fin r ↦ (bRng t).2
  -- Build a basis `bN` of `Fin n → K` from `u` and `bKer`.
  let bN_fun : Fin n → (Fin n → K) := fun j ↦
    if hj : j.val < r then u ⟨j.val, hj⟩ else (bKer ⟨j.val - r, by omega⟩ : Fin n → K)
  have hbN_li : LinearIndependent K bN_fun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hA0 : A.mulVec (∑ j : Fin n, c j • bN_fun j) = 0 := by rw [hc, Matrix.mulVec_zero]
    have hRng0 : ∑ t : Fin r, c ⟨t.val, by omega⟩ • bRng t = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hA0]
      change (∑ t : Fin r, c ⟨t.val, by omega⟩ • (bRng t : Fin m → K)) =
        A.mulVecLin (∑ j : Fin n, c j • bN_fun j)
      rw [map_sum]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < r)]
      have hker0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < r),
          A.mulVecLin (c j • bN_fun j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hnot : ¬ j.val < r := (Finset.mem_filter.mp hj).2
        rw [map_smul]
        have hmem : bN_fun j ∈ Ker := by simp only [bN_fun, hnot, ↓reduceDIte]; exact (bKer _).2
        rw [LinearMap.mem_ker.mp hmem, smul_zero]
      rw [hker0, add_zero]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro t _
        exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩
      · intro j hj
        have hlt : j.val < r := (Finset.mem_filter.mp hj).2
        simp only [map_smul, bN_fun, hlt, ↓reduceDIte, hu]
    have hc_lt : ∀ t : Fin r, c ⟨t.val, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp bRng.linearIndependent _ hRng0
    have hKer0 : ∑ s : Fin (n - r), c ⟨r + s.val, by omega⟩ • bKer s = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hc]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < r)]
      have hlt0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < r), c j • bN_fun j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hlt := (Finset.mem_filter.mp hj).2
          rw [show j = ⟨(⟨j.val, hlt⟩ : Fin r).val, by omega⟩ from rfl, hc_lt ⟨j.val, hlt⟩,
            zero_smul]
      rw [hlt0, zero_add]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val - r, by
        have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hv := Fin.mk.inj h
        exact Fin.ext (by omega)
      · intro s _
        refine ⟨⟨r + s.val, by have := s.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        exact Fin.ext (by simp)
      · intro j hj
        have hnot : ¬ j.val < r := (Finset.mem_filter.mp hj).2
        have hidx : (⟨r + (j.val - r), by have := j.isLt; omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp; omega)
        simp only [bN_fun, hnot, ↓reduceDIte, hidx, SetLike.val_smul]
    have hc_ge : ∀ s : Fin (n - r), c ⟨r + s.val, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp bKer.linearIndependent _ hKer0
    intro j
    by_cases hj : j.val < r
    · exact hc_lt ⟨j.val, hj⟩
    · have hjeq : (⟨r + (j.val - r), by have := j.isLt; omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp; omega)
      rw [← hjeq]; exact hc_ge ⟨j.val - r, by have := j.isLt; omega⟩
  -- Build a basis `bM` of `Fin m → K` from `bRng` and `bCrng`.
  let bM_fun : Fin m → (Fin m → K) := fun i ↦
    if hi : i.val < r then (bRng ⟨i.val, hi⟩ : Fin m → K)
    else (bCrng ⟨i.val - r, by omega⟩ : Fin m → K)
  have hbM_li : LinearIndependent K bM_fun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < r), c i • bM_fun i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.val < r), c i • bM_fun i) = 0 := by
      rwa [Finset.sum_filter_add_sum_filter_not]
    have h1_mem : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < r), c i • bM_fun i ∈ Rng :=
      Submodule.sum_mem _ fun i hi ↦ by
        simp only [bM_fun, (Finset.mem_filter.mp hi).2, ↓reduceDIte]
        exact Submodule.smul_mem _ _ (bRng _).2
    have h2_mem : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.val < r), c i • bM_fun i ∈ C_rng :=
      Submodule.sum_mem _ fun i hi ↦ by
        simp only [bM_fun, (Finset.mem_filter.mp hi).2, ↓reduceDIte]
        exact Submodule.smul_mem _ _ (bCrng _).2
    have h1_zero : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < r), c i • bM_fun i = 0 := by
      have hneg : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < r), c i • bM_fun i ∈ C_rng := by
        rw [eq_neg_of_add_eq_zero_left hsplit]; exact C_rng.neg_mem h2_mem
      exact Submodule.disjoint_def.mp hCrng.disjoint _ h1_mem hneg
    have h2_zero : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.val < r), c i • bM_fun i = 0 := by
      rw [h1_zero, zero_add] at hsplit; exact hsplit
    have hc_lt : ∀ t : Fin r, c ⟨t.val, by omega⟩ = 0 := by
      refine Fintype.linearIndependent_iff.mp bRng.linearIndependent _ (Subtype.ext ?_)
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← h1_zero]
      symm
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩
      · intro i hi; simp [bM_fun, (Finset.mem_filter.mp hi).2]
    have hc_ge : ∀ s : Fin (m - r), c ⟨r + s.val, by omega⟩ = 0 := by
      refine Fintype.linearIndependent_iff.mp bCrng.linearIndependent _ (Subtype.ext ?_)
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← h2_zero]
      symm
      refine Finset.sum_bij (fun i hi ↦ ⟨i.val - r, by
        have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := Fin.mk.inj h
        exact Fin.ext (by omega)
      · intro s _
        exact ⟨⟨r + s.val, by have := s.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩
      · intro i hi
        have hnot : ¬ i.val < r := (Finset.mem_filter.mp hi).2
        have hidx : (⟨r + (i.val - r), by have := i.isLt; omega⟩ : Fin m) = i :=
          Fin.ext (by dsimp; omega)
        simp only [bM_fun, hnot, ↓reduceDIte, hidx, SetLike.val_smul]
    intro i
    by_cases hi : i.val < r
    · exact hc_lt ⟨i.val, hi⟩
    · have hieq : (⟨r + (i.val - r), by have := i.isLt; omega⟩ : Fin m) = i :=
        Fin.ext (by dsimp; omega)
      rw [← hieq]; exact hc_ge ⟨i.val - r, by have := i.isLt; omega⟩
  -- Let `Q` have columns `bN_fun`, and `P_inv` have columns `bM_fun`; set `P := P_inv⁻¹`.
  let Q : Matrix (Fin n) (Fin n) K := Matrix.of fun a j ↦ bN_fun j a
  let Pinv : Matrix (Fin m) (Fin m) K := Matrix.of fun a i ↦ bM_fun i a
  have isUnit_det_of_li : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) K),
      LinearIndependent K (fun j : Fin k ↦ fun a : Fin k ↦ M a j) → IsUnit M.det := by
    intro k M hli
    have hinj : Function.Injective M.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      refine funext (Fintype.linearIndependent_iff.mp hli c ?_)
      funext a
      have ha := congrFun hc a
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using ha
    let eM := LinearEquiv.ofInjectiveEndo M.mulVecLin hinj
    let Minv : Matrix (Fin k) (Fin k) K := LinearMap.toMatrix' eM.symm.toLinearMap
    have hmul1 : Minv * M = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      have h1 : Matrix.toLin' Minv = eM.symm.toLinearMap := Matrix.toLin'_toMatrix' _
      have h2 : Matrix.toLin' M = eM.toLinearMap := rfl
      rw [h1, h2]
      apply LinearMap.ext
      intro v
      exact eM.symm_apply_apply v
    have hdet1 : Minv.det * M.det = 1 := by rw [← Matrix.det_mul, hmul1, Matrix.det_one]
    exact isUnit_iff_exists_inv'.mpr ⟨Minv.det, hdet1⟩
  have hQ_det : IsUnit Q.det := isUnit_det_of_li Q hbN_li
  have hPinv_det : IsUnit Pinv.det := isUnit_det_of_li Pinv hbM_li
  let P : Matrix (Fin m) (Fin m) K := Pinv⁻¹
  have hP_det : IsUnit P.det := by
    rw [Matrix.det_nonsing_inv]
    exact hPinv_det.ringInverse
  refine ⟨P, Q, hP_det, hQ_det, ?_⟩
  let D : Matrix (Fin m) (Fin n) K :=
    Matrix.of fun i j ↦ if i.val = j.val ∧ i.val < r then (1 : K) else 0
  have hmul : A * Q = Pinv * D := by
    ext a j
    have hcol : (A * Q).col j = (Pinv * D).col j := by
      have hAQ : (A * Q).col j = A.mulVec (bN_fun j) := by
        funext i; simp [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
      have hPD : (Pinv * D).col j = if hj : j.val < r then bM_fun ⟨j.val, by omega⟩ else 0 := by
        funext i
        simp only [Matrix.col_apply, Matrix.mul_apply, Pinv, D, Matrix.of_apply]
        by_cases hj : j.val < r
        · simp only [hj, ↓reduceDIte]
          have hterm (k : Fin m) :
              bM_fun k i * (if k.val = j.val ∧ k.val < r then (1 : K) else 0) =
                if k = ⟨j.val, by omega⟩ then bM_fun ⟨j.val, by omega⟩ i else 0 := by
            by_cases hk : k = ⟨j.val, by omega⟩
            · subst hk; simp [hj]
            · have hne : k.val ≠ j.val := fun hv ↦ hk (Fin.ext hv)
              simp [hk, hne]
          simp_rw [hterm]
          simp
        · simp only [hj, ↓reduceDIte, Pi.zero_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hcond : ¬ (k.val = j.val ∧ k.val < r) := fun ⟨heq, hlt⟩ ↦ hj (heq ▸ hlt)
          simp [hcond]
      rw [hAQ, hPD]
      by_cases hj : j.val < r
      · simp only [hj, ↓reduceDIte, bN_fun, bM_fun]
        exact hu ⟨j.val, hj⟩
      · simp only [hj, ↓reduceDIte, bN_fun]
        exact LinearMap.mem_ker.mp (bKer ⟨j.val - r, by omega⟩).2
    exact congrFun hcol a
  calc P * A * Q = P * (A * Q) := Matrix.mul_assoc P A Q
    _ = P * (Pinv * D) := by rw [hmul]
    _ = (Pinv⁻¹ * Pinv) * D := (Matrix.mul_assoc Pinv⁻¹ Pinv D).symm
    _ = (1 : Matrix (Fin m) (Fin m) K) * D := by rw [Matrix.nonsing_inv_mul Pinv hPinv_det]
    _ = D := Matrix.one_mul D

/-- **Determinantal tangent space slice-rank bound (`main.tex:653-656`)**: for any $A \in M_r$ of
exact rank $r$, $\mathrm{SR}(T_A M_r) \le 2 r$. -/
theorem matrixSpaceSliceRank_tangent_rankLeVariety_le {K : Type*} [Field K] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (hr : A.rank = r) :
    matrixSpaceSliceRank ((zariskiTangentSpace K (rankLeVariety K m n r)
      (matFlatEquiv K m n A)).map (matFlatEquiv K m n).symm.toLinearMap) ≤ 2 * r := by
  classical
  obtain ⟨P, Q, hP, hQ, hPAQ⟩ := exists_equiv_diagBlock A hr
  let D : Matrix (Fin m) (Fin n) K :=
    Matrix.of fun i j ↦ if i.val = j.val ∧ i.val < r then (1 : K) else 0
  let conjMat : Matrix (Fin m) (Fin n) K ≃ₗ[K] Matrix (Fin m) (Fin n) K :=
    { toFun := fun B ↦ P * B * Q
      invFun := fun B ↦ P⁻¹ * B * Q⁻¹
      map_add' := fun B₁ B₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c B ↦ by simp [Matrix.mul_smul, Matrix.smul_mul]
      left_inv := fun B ↦ by
        calc P⁻¹ * (P * B * Q) * Q⁻¹
            = (P⁻¹ * P) * B * (Q * Q⁻¹) := by simp [Matrix.mul_assoc]
          _ = B := by rw [Matrix.nonsing_inv_mul _ hP, Matrix.mul_nonsing_inv _ hQ,
              Matrix.one_mul, Matrix.mul_one]
      right_inv := fun B ↦ by
        calc P * (P⁻¹ * B * Q⁻¹) * Q
            = (P * P⁻¹) * B * (Q⁻¹ * Q) := by simp [Matrix.mul_assoc]
          _ = B := by rw [Matrix.mul_nonsing_inv _ hP, Matrix.nonsing_inv_mul _ hQ,
              Matrix.one_mul, Matrix.mul_one] }
  let eFlat : (Fin m × Fin n → K) ≃ₗ[K] (Fin m × Fin n → K) :=
    (matFlatEquiv K m n).symm.trans (conjMat.trans (matFlatEquiv K m n))
  -- Conjugation by invertible `P, Q` preserves `rankLeVariety K m n r`.
  have heFlat_Mr : eFlat '' rankLeVariety K m n r = rankLeVariety K m n r := by
    have hrank_conj (B : Matrix (Fin m) (Fin n) K) : (P * B * Q).rank = B.rank := by
      have h1 : (P * B).rank = B.rank := by
        refine le_antisymm (Matrix.rank_mul_le_right P B) ?_
        calc B.rank = (P⁻¹ * (P * B)).rank := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
          _ ≤ (P * B).rank := Matrix.rank_mul_le_right P⁻¹ (P * B)
      have h2 : (P * B * Q).rank = (P * B).rank := by
        refine le_antisymm (Matrix.rank_mul_le_left (P * B) Q) ?_
        calc (P * B).rank = ((P * B * Q) * Q⁻¹).rank := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one]
          _ ≤ (P * B * Q).rank := Matrix.rank_mul_le_left (P * B * Q) Q⁻¹
      exact h2.trans h1
    ext v
    simp only [Set.mem_image, rankLeVariety, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have heq : (matFlatEquiv K m n).symm (eFlat w) = P * (matFlatEquiv K m n).symm w * Q := rfl
      rw [heq, hrank_conj]
      exact hw
    · intro hv
      refine ⟨eFlat.symm v, ?_, eFlat.apply_symm_apply v⟩
      have hrank : ((matFlatEquiv K m n).symm (eFlat.symm v)).rank =
          ((matFlatEquiv K m n).symm v).rank := by
        rw [← hrank_conj ((matFlatEquiv K m n).symm (eFlat.symm v))]
        have heq : P * (matFlatEquiv K m n).symm (eFlat.symm v) * Q =
            (matFlatEquiv K m n).symm (eFlat (eFlat.symm v)) := rfl
        rw [heq, eFlat.apply_symm_apply]
      rwa [hrank]
  -- At `D = diag(I_r, 0)`, every tangent vector `B ∈ T_D M_r` vanishes on the lower-right block!
  have hTD_vanish : ∀ B : Matrix (Fin m) (Fin n) K,
      matFlatEquiv K m n B ∈ zariskiTangentSpace K (rankLeVariety K m n r) (matFlatEquiv K m n D) →
      ∀ (i₀ : Fin m) (j₀ : Fin n), r ≤ i₀.val → r ≤ j₀.val → B i₀ j₀ = 0 := by
    intro B hB i₀ j₀ hi₀ hj₀
    have hrm : r ≤ m := by rw [← hr]; simpa [Fintype.card_fin] using A.rank_le_card_height
    have hrn : r ≤ n := by rw [← hr]; simpa [Fintype.card_fin] using A.rank_le_card_width
    let row : Fin (r + 1) ↪ Fin m :=
      ⟨fun t ↦ if ht : t.val < r then ⟨t.val, by omega⟩ else i₀, fun a b hab ↦ by
        dsimp only at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (Fin.mk.inj hab)
        · exfalso; have := congrArg Fin.val hab; dsimp only at this; omega
        · exfalso; have := congrArg Fin.val hab; dsimp only at this; omega
        · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    let col : Fin (r + 1) ↪ Fin n :=
      ⟨fun t ↦ if ht : t.val < r then ⟨t.val, by omega⟩ else j₀, fun a b hab ↦ by
        dsimp only at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (Fin.mk.inj hab)
        · exfalso; have := congrArg Fin.val hab; dsimp only at this; omega
        · exfalso; have := congrArg Fin.val hab; dsimp only at this; omega
        · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    have hrow_lt : ∀ t : Fin (r + 1), ∀ ht : t.val < r, row t = ⟨t.val, by omega⟩ := fun t ht ↦ by
      change (if h : t.val < r then ⟨t.val, by omega⟩ else i₀) = _
      split_ifs
      rfl
    have hrow_last : row (Fin.last r) = i₀ := by
      change (if h : (Fin.last r).val < r then ⟨(Fin.last r).val, by omega⟩ else i₀) = i₀
      split_ifs with h
      · simp at h
      · rfl
    have hcol_lt : ∀ t : Fin (r + 1), ∀ ht : t.val < r, col t = ⟨t.val, by omega⟩ := fun t ht ↦ by
      change (if h : t.val < r then ⟨t.val, by omega⟩ else j₀) = _
      split_ifs
      rfl
    have hcol_last : col (Fin.last r) = j₀ := by
      change (if h : (Fin.last r).val < r then ⟨(Fin.last r).val, by omega⟩ else j₀) = j₀
      split_ifs with h
      · simp at h
      · rfl
    let g : MvPolynomial (Fin m × Fin n) K :=
      (Matrix.of fun a b : Fin (r + 1) ↦ MvPolynomial.X (row a, col b)).det
    have hg_mem : g ∈ varietyIdeal K (rankLeVariety K m n r) := by
      intro v hv
      rw [MvPolynomial.aeval_eq_eval]
      have hrank_v : ((matFlatEquiv K m n).symm v).rank ≤ r := hv
      rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero] at hrank_v
      dsimp only [g]
      rw [RingHom.map_det]
      have heq : (MvPolynomial.eval v).mapMatrix
          (Matrix.of fun a b : Fin (r + 1) ↦ MvPolynomial.X (row a, col b)) =
          ((matFlatEquiv K m n).symm v).submatrix row col := by
        ext a b
        change MvPolynomial.eval v (MvPolynomial.X (row a, col b)) = v (row a, col b)
        exact MvPolynomial.eval_X _
      rw [heq]
      exact hrank_v row col
    have hdir0 : dirDeriv g (matFlatEquiv K m n D) (matFlatEquiv K m n B) = 0 :=
      (mem_zariskiTangentSpace_iff.mp hB) g hg_mem
    -- Compute `dirDeriv g D B = B i₀ j₀` by differentiating `Matrix.det_apply`!
    have hdir_prod (σ : Equiv.Perm (Fin (r + 1))) :
        dirDeriv (∏ k : Fin (r + 1), MvPolynomial.X (row k, col (σ k)))
          (matFlatEquiv K m n D) (matFlatEquiv K m n B) =
          if σ = 1 then B i₀ j₀ else 0 := by
      have hleib : ∀ (s : Finset (Fin (r + 1))),
          dirDeriv (∏ k ∈ s, MvPolynomial.X (row k, col (σ k)))
            (matFlatEquiv K m n D) (matFlatEquiv K m n B) =
          ∑ k ∈ s, B (row k) (col (σ k)) *
            ∏ l ∈ s.erase k, D (row l) (col (σ l)) := by
        intro s
        induction s using Finset.induction with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty]
          rw [← map_one MvPolynomial.C, dirDeriv_C]
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, dirDeriv_mul, ih, dirDeriv_X, Finset.sum_insert ha,
            Finset.erase_insert ha, MvPolynomial.eval_X, map_prod]
          have hev_prod : ∏ x ∈ s, MvPolynomial.eval (matFlatEquiv K m n D)
              (MvPolynomial.X (row x, col (σ x))) = ∏ l ∈ s, D (row l) (col (σ l)) :=
            Finset.prod_congr rfl fun _ _ ↦ MvPolynomial.eval_X _
          have hDa : matFlatEquiv K m n D (row a, col (σ a)) = D (row a) (col (σ a)) := rfl
          have hBa : matFlatEquiv K m n B (row a, col (σ a)) = B (row a) (col (σ a)) := rfl
          rw [hev_prod, hDa, hBa, Finset.mul_sum]
          have hrest : ∑ k ∈ s,
              D (row a) (col (σ a)) * (B (row k) (col (σ k)) *
                ∏ l ∈ s.erase k, D (row l) (col (σ l))) =
              ∑ k ∈ s, B (row k) (col (σ k)) *
                ∏ l ∈ (insert a s).erase k, D (row l) (col (σ l)) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hne : a ≠ k := fun h ↦ ha (h ▸ hk)
            rw [Finset.erase_insert_of_ne hne,
              Finset.prod_insert (fun hmem ↦ ha (Finset.mem_of_mem_erase hmem))]
            ring
          rw [hrest]; ring
      rw [hleib Finset.univ]
      have hlast_zero : D (row (Fin.last r)) (col (σ (Fin.last r))) = 0 := by
        rw [hrow_last]
        change (if i₀.val = (col (σ (Fin.last r))).val ∧ i₀.val < r then (1 : K) else 0) = 0
        have hcond : ¬ (i₀.val = (col (σ (Fin.last r))).val ∧ i₀.val < r) :=
          fun ⟨_, h⟩ ↦ by omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond
      have hterm (k : Fin (r + 1)) :
          B (row k) (col (σ k)) * ∏ l ∈ Finset.univ.erase k, D (row l) (col (σ l)) =
            if k = Fin.last r then
              B i₀ (col (σ (Fin.last r))) *
                ∏ l ∈ Finset.univ.erase (Fin.last r), D (row l) (col (σ l))
            else 0 := by
        by_cases hk : k = Fin.last r
        · subst hk
          rw [hrow_last, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
          have hmem : Fin.last r ∈ Finset.univ.erase k :=
            Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩
          rw [Finset.prod_eq_zero hmem hlast_zero, mul_zero]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hσ : σ = 1
      · subst hσ
        simp only [Equiv.Perm.one_apply, ↓reduceIte, hcol_last]
        have hprod1 : ∏ l ∈ Finset.univ.erase (Fin.last r), D (row l) (col l) = 1 := by
          refine Finset.prod_eq_one fun l hl ↦ ?_
          have hlt : l.val < r := by
            have hne : l ≠ Fin.last r := Finset.ne_of_mem_erase hl
            have := l.isLt
            have : l.val ≠ r := fun h ↦ hne (Fin.ext h)
            omega
          rw [hrow_lt l hlt, hcol_lt l hlt]
          change (if l.val = l.val ∧ l.val < r then (1 : K) else 0) = 1
          exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hlt⟩ h
        rw [hprod1, mul_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ]
        -- Since `σ ≠ 1`, some `l ≠ Fin.last r` has `σ l ≠ l`, so `D (row l) (col (σ l)) = 0`!
        obtain ⟨l, hl_ne, hσl⟩ : ∃ l : Fin (r + 1), l ≠ Fin.last r ∧ σ l ≠ l := by
          by_contra hall
          push Not at hall
          apply hσ
          refine Equiv.ext fun k ↦ ?_
          by_cases hk : k = Fin.last r
          · subst hk
            change σ (Fin.last r) = Fin.last r
            by_contra hne
            have hfix := hall (σ (Fin.last r)) hne
            exact hne (σ.injective hfix)
          · exact hall k hk
        have hl_lt : l.val < r := by
          have := l.isLt; have : l.val ≠ r := fun h ↦ hl_ne (Fin.ext h); omega
        have hDl0 : D (row l) (col (σ l)) = 0 := by
          rw [hrow_lt l hl_lt]
          by_cases hσlt : (σ l).val < r
          · rw [hcol_lt (σ l) hσlt]
            change (if l.val = (σ l).val ∧ l.val < r then (1 : K) else 0) = 0
            have hval : ¬ (l.val = (σ l).val ∧ l.val < r) :=
              fun ⟨hv, _⟩ ↦ hσl (Fin.ext hv.symm)
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hval
          · have hσlast : σ l = Fin.last r := by
              have := (σ l).isLt; exact Fin.ext (by simp; omega)
            rw [hσlast, hcol_last]
            change (if l.val = j₀.val ∧ l.val < r then (1 : K) else 0) = 0
            have hval : ¬ (l.val = j₀.val ∧ l.val < r) := fun ⟨hv, _⟩ ↦ by omega
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hval
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hl_ne, Finset.mem_univ _⟩) hDl0, mul_zero]
    have hdir_g : dirDeriv g (matFlatEquiv K m n D) (matFlatEquiv K m n B) = B i₀ j₀ := by
      have hdet : g = ∑ σ : Equiv.Perm (Fin (r + 1)),
          ((σ.sign : ℤ) : K) • ∏ k : Fin (r + 1), MvPolynomial.X (row k, col (σ k)) := by
        dsimp only [g]
        rw [← Matrix.det_transpose, Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [Matrix.transpose_apply, Matrix.of_apply, MvPolynomial.smul_eq_C_mul, map_intCast]
      have hdir_sum : ∀ (s : Finset (Equiv.Perm (Fin (r + 1)))),
          dirDeriv (∑ σ ∈ s,
            ((σ.sign : ℤ) : K) • ∏ k : Fin (r + 1), MvPolynomial.X (row k, col (σ k)))
            (matFlatEquiv K m n D) (matFlatEquiv K m n B) =
          ∑ σ ∈ s, ((σ.sign : ℤ) : K) * (if σ = 1 then B i₀ j₀ else 0) := by
        intro s
        induction s using Finset.induction with
        | empty =>
          rw [Finset.sum_empty, Finset.sum_empty, ← map_zero MvPolynomial.C, dirDeriv_C]
        | @insert σ s hσ ih =>
          rw [Finset.sum_insert hσ, Finset.sum_insert hσ, dirDeriv_add, ih, dirDeriv_smul,
            hdir_prod σ]
      rw [hdet, hdir_sum Finset.univ]
      simp [Finset.sum_ite_eq']
    rw [← hdir_g]
    exact hdir0
  -- Bound slice rank of `L_A := T_A M_r` by `2 * r`.
  let LA : Submodule K (Matrix (Fin m) (Fin n) K) :=
    (zariskiTangentSpace K (rankLeVariety K m n r) (matFlatEquiv K m n A)).map
      (matFlatEquiv K m n).symm.toLinearMap
  let LD : Submodule K (Matrix (Fin m) (Fin n) K) :=
    (zariskiTangentSpace K (rankLeVariety K m n r) (matFlatEquiv K m n D)).map
      (matFlatEquiv K m n).symm.toLinearMap
  have hLD_eq : LD = LA.map conjMat.toLinearMap := by
    have heA : eFlat (matFlatEquiv K m n A) = matFlatEquiv K m n D := by
      change matFlatEquiv K m n (P * A * Q) = matFlatEquiv K m n D
      rw [hPAQ]
    have htan := zariskiTangentSpace_image_linearEquiv eFlat (rankLeVariety K m n r)
      (matFlatEquiv K m n A)
    rw [heFlat_Mr, heA] at htan
    dsimp only [LD, LA]
    rw [htan, ← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  -- Show `matrixSpaceSliceRank LA ≤ matrixSpaceSliceRank LD` using `P, Q`.
  have hsr_le : matrixSpaceSliceRank LA ≤ matrixSpaceSliceRank LD := by
    let φ0 : LA →ₗ[K] LD :=
      { toFun := fun B ↦ ⟨conjMat B.1, hLD_eq ▸ Submodule.mem_map_of_mem B.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add conjMat _ _)
        map_smul' := fun c _ ↦ Subtype.ext (map_smul conjMat c _) }
    let f : ∀ idx : Fin 3, MatrixSpaceModes LA idx →ₗ[K] MatrixSpaceModes LD idx := fun idx ↦
      match idx with | 0 => φ0 | 1 => P⁻¹.transpose.mulVecLin | 2 => Q⁻¹.mulVecLin
    have hT : matrixSpaceTensor LA = (matrixSpaceTensor LD).compLinearMap f := by
      ext x
      rw [MultilinearMap.compLinearMap_apply, matrixSpaceTensor_apply, matrixSpaceTensor_apply]
      change ∑ i : Fin m, ∑ j : Fin n, (x 0 : Matrix (Fin m) (Fin n) K) i j * x 1 i * x 2 j =
        ∑ i : Fin m, ∑ j : Fin n,
          (P * (x 0 : Matrix (Fin m) (Fin n) K) * Q) i j *
            (P⁻¹.transpose.mulVec (x 1)) i * (Q⁻¹.mulVec (x 2)) j
      have hdot (M : Matrix (Fin m) (Fin n) K) (u : Fin m → K) (v : Fin n → K) :
          ∑ i : Fin m, ∑ j : Fin n, M i j * u i * v j = dotProduct u (M.mulVec v) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdot, hdot]
      let M : Matrix (Fin m) (Fin n) K := x 0
      calc dotProduct (x 1) (M.mulVec (x 2))
          = dotProduct (x 1) (((P⁻¹ * P) * M * (Q * Q⁻¹)).mulVec (x 2)) := by
              rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_nonsing_inv Q hQ,
                Matrix.one_mul, Matrix.mul_one]
        _ = dotProduct (x 1) (P⁻¹.mulVec ((P * M * Q).mulVec (Q⁻¹.mulVec (x 2)))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (Matrix.vecMul (x 1) P⁻¹)
              ((P * M * Q).mulVec (Q⁻¹.mulVec (x 2))) :=
              Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct (P⁻¹.transpose.mulVec (x 1))
              ((P * M * Q).mulVec (Q⁻¹.mulVec (x 2))) := by
              rw [Matrix.mulVec_transpose]
    rw [matrixSpaceSliceRank_eq, matrixSpaceSliceRank_eq, hT]
    exact sliceRank_compLinearMap_le (by decide) (matrixSpaceTensor LD) f
  -- Bound `matrixSpaceSliceRank LD ≤ 2 * r` via `sliceRank_le_iff_exists_vanishing_subspaces`!
  have hLD_sr : matrixSpaceSliceRank LD ≤ 2 * r := by
    rw [matrixSpaceSliceRank_eq, sliceRank_le_iff_exists_vanishing_subspaces]
    let U0 : Submodule K (Fin m → K) :=
      { carrier := {x | ∀ i : Fin m, i.val < r → x i = 0}
        add_mem' := fun hu hv i hi ↦ by simp [hu i hi, hv i hi]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c _ hv i hi ↦ by simp [hv i hi] }
    let U1 : Submodule K (Fin n → K) :=
      { carrier := {y | ∀ j : Fin n, j.val < r → y j = 0}
        add_mem' := fun hu hv j hj ↦ by simp [hu j hj, hv j hj]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c _ hv j hj ↦ by simp [hv j hj] }
    have hcodim0 : Module.finrank K (Fin m → K) - Module.finrank K U0 ≤ r := by
      let π0 : (Fin m → K) →ₗ[K] (Fin r → K) :=
        { toFun := fun x t ↦ if ht : t.val < m then x ⟨t.val, ht⟩ else 0
          map_add' := fun _ _ ↦ by funext t; by_cases ht : t.val < m <;> simp [ht]
          map_smul' := fun _ _ ↦ by funext t; by_cases ht : t.val < m <;> simp [ht] }
      have hker0 : LinearMap.ker π0 ≤ U0 := fun x hx i hi ↦ by
        have ht := congrFun hx ⟨i.val, hi⟩
        simpa [π0, i.isLt] using ht
      have hrn0 := LinearMap.finrank_range_add_finrank_ker π0
      have hrg0 : Module.finrank K (LinearMap.range π0) ≤ r := by
        calc Module.finrank K (LinearMap.range π0)
            ≤ Module.finrank K (Fin r → K) := Submodule.finrank_le _
          _ = r := Module.finrank_fin_fun K
      have hle0 : Module.finrank K (LinearMap.ker π0) ≤ Module.finrank K U0 :=
        Submodule.finrank_mono hker0
      omega
    have hcodim1 : Module.finrank K (Fin n → K) - Module.finrank K U1 ≤ r := by
      let π1 : (Fin n → K) →ₗ[K] (Fin r → K) :=
        { toFun := fun y t ↦ if ht : t.val < n then y ⟨t.val, ht⟩ else 0
          map_add' := fun _ _ ↦ by funext t; by_cases ht : t.val < n <;> simp [ht]
          map_smul' := fun _ _ ↦ by funext t; by_cases ht : t.val < n <;> simp [ht] }
      have hker1 : LinearMap.ker π1 ≤ U1 := fun y hy j hj ↦ by
        have ht := congrFun hy ⟨j.val, hj⟩
        simpa [π1, j.isLt] using ht
      have hrn1 := LinearMap.finrank_range_add_finrank_ker π1
      have hrg1 : Module.finrank K (LinearMap.range π1) ≤ r := by
        calc Module.finrank K (LinearMap.range π1)
            ≤ Module.finrank K (Fin r → K) := Submodule.finrank_le _
          _ = r := Module.finrank_fin_fun K
      have hle1 : Module.finrank K (LinearMap.ker π1) ≤ Module.finrank K U1 :=
        Submodule.finrank_mono hker1
      omega
    refine ⟨fun idx ↦ match idx with | 0 => ⊤ | 1 => U0 | 2 => U1, ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      change (Module.finrank K LD - Module.finrank K (⊤ : Submodule K LD)) +
        (Module.finrank K (Fin m → K) - Module.finrank K U0) +
        (Module.finrank K (Fin n → K) - Module.finrank K U1) ≤ 2 * r
      simp only [finrank_top, Nat.sub_self, zero_add]
      omega
    · intro x hx
      rw [matrixSpaceTensor_apply]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hi : i.val < r
      · rw [hx 1 i hi, mul_zero, zero_mul]
      · by_cases hj : j.val < r
        · rw [hx 2 j hj, mul_zero]
        · obtain ⟨v, hv, hveq⟩ := (x 0).2
          have hv' : matFlatEquiv K m n (x 0 : Matrix (Fin m) (Fin n) K) ∈
              zariskiTangentSpace K (rankLeVariety K m n r) (matFlatEquiv K m n D) := by
            rw [← hveq]
            simpa using hv
          rw [hTD_vanish (x 0).1 hv' i j (by omega) (by omega), zero_mul, zero_mul]
  exact hsr_le.trans hLD_sr

/-- **Lemma `lem:key-mosh` (`main.tex:632-637`)**: for any matrix subspace $L \le K^{m \times n}$
over an algebraically closed field $K$ and any $r \in \mathbb{N}$,
$\mathrm{SR}(L) \le 2 r + (\dim L - \dim(L \cap M_r))$. -/
theorem matrixSpaceSliceRank_le_two_mul_add_codim {K : Type*} [Field K] [IsAlgClosed K]
    {m n : ℕ} (L : Submodule K (Matrix (Fin m) (Fin n) K)) (r : ℕ) :
    let Lflat : Submodule K (Fin m × Fin n → K) := L.map (matFlatEquiv K m n).toLinearMap
    let Lr : Set (Fin m × Fin n → K) := (Lflat : Set _) ∩ rankLeVariety K m n r
    matrixSpaceSliceRank L ≤ 2 * r + (Module.finrank K L - varietyDim K Lr) := by
  classical
  intro Lflat
  have hLflat_dim : Module.finrank K Lflat = Module.finrank K L :=
    ((matFlatEquiv K m n).submoduleMap L).finrank_eq.symm
  induction r with
  | zero =>
    intro L0
    have hL0_sub : L0 ⊆ ({0} : Set (Fin m × Fin n → K)) := by
      rintro v ⟨_, hv⟩
      rw [Set.mem_singleton_iff]
      have hrank : ((matFlatEquiv K m n).symm v).rank = 0 := Nat.eq_zero_of_le_zero hv
      have hmat0 : (matFlatEquiv K m n).symm v = 0 := by
        have hbot : LinearMap.range ((matFlatEquiv K m n).symm v).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp hrank
        ext i j
        have hmem : ((matFlatEquiv K m n).symm v).mulVec (Pi.single j 1) ∈
            LinearMap.range ((matFlatEquiv K m n).symm v).mulVecLin := ⟨Pi.single j 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        have hi := congrFun hmem i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
      have := congrArg (matFlatEquiv K m n) hmat0
      simpa using this
    have hL0_dim : varietyDim K L0 = 0 := by
      have hbot : ({0} : Set (Fin m × Fin n → K)) =
          ((⊥ : Submodule K (Fin m × Fin n → K)) : Set _) := by
        ext x; simp
      have hle := varietyDim_mono
        (isAffineVariety_inter (isIrreducibleVariety_submodule Lflat).1
          (isAffineVariety_rankLeVariety K m n 0))
        (hbot ▸ (isIrreducibleVariety_submodule (⊥ : Submodule K (Fin m × Fin n → K))).1) hL0_sub
      rw [hbot, varietyDim_submodule, finrank_bot] at hle
      exact Nat.eq_zero_of_le_zero hle
    rw [hL0_dim, Nat.sub_zero, mul_zero, zero_add]
    exact matrixSpaceSliceRank_le_finrank L
  | succ r ih =>
    intro Lr1
    have hLr1_var : IsAffineVariety K Lr1 :=
      isAffineVariety_inter (isIrreducibleVariety_submodule Lflat).1
        (isAffineVariety_rankLeVariety K m n (r + 1))
    have hLr1_ne : Lr1.Nonempty := ⟨0, Lflat.zero_mem, by
      change ((matFlatEquiv K m n).symm 0).rank ≤ r + 1
      rw [map_zero, Matrix.rank_zero]; exact Nat.zero_le _⟩
    obtain ⟨V, hV_irr, hV_sub, hV_dim⟩ := exists_irred_component_varietyDim_eq hLr1_var hLr1_ne
    by_cases hsub_r : V ⊆ rankLeVariety K m n r
    · -- `V ⊆ L_r`, so `dim L_{r+1} = dim V ≤ dim L_r`, hence IH applies directly!
      let Lr : Set (Fin m × Fin n → K) := (Lflat : Set _) ∩ rankLeVariety K m n r
      have hLr_var : IsAffineVariety K Lr :=
        isAffineVariety_inter (isIrreducibleVariety_submodule Lflat).1
          (isAffineVariety_rankLeVariety K m n r)
      have hV_sub_Lr : V ⊆ Lr := fun v hv ↦ ⟨(hV_sub hv).1, hsub_r hv⟩
      have hdim_le : varietyDim K Lr1 ≤ varietyDim K Lr := by
        rw [← hV_dim]
        exact varietyDim_mono hV_irr.1 hLr_var hV_sub_Lr
      have hIH := ih
      change matrixSpaceSliceRank L ≤ 2 * r + (Module.finrank K L - varietyDim K Lr) at hIH
      omega
    · -- Pick `a ∈ V \ M_r`, so `A := matFlatEquiv.symm a` has exact rank `r + 1`.
      obtain ⟨a, haV, ha_not⟩ := Set.not_subset.mp hsub_r
      let A : Matrix (Fin m) (Fin n) K := (matFlatEquiv K m n).symm a
      have ha_eq : matFlatEquiv K m n A = a := (matFlatEquiv K m n).apply_symm_apply a
      have hA_le : A.rank ≤ r + 1 := (hV_sub haV).2
      have hA_gt : ¬ A.rank ≤ r := ha_not
      have hA_rank : A.rank = r + 1 := by omega
      -- Decompose `L = P ⊔ P'` where `P := L ⊓ T_A M_{r+1}`.
      let TA : Submodule K (Matrix (Fin m) (Fin n) K) :=
        (zariskiTangentSpace K (rankLeVariety K m n (r + 1)) a).map
          (matFlatEquiv K m n).symm.toLinearMap
      let P : Submodule K (Matrix (Fin m) (Fin n) K) := L ⊓ TA
      have hP_le_L : P ≤ L := inf_le_left
      obtain ⟨Psub, hPsub⟩ := Submodule.exists_isCompl (P.comap L.subtype)
      let P' : Submodule K (Matrix (Fin m) (Fin n) K) := Psub.map L.subtype
      have hPP'_sup : P ⊔ P' = L := by
        have h1 : (P.comap L.subtype).map L.subtype ⊔ Psub.map L.subtype =
            (P.comap L.subtype ⊔ Psub).map L.subtype := (Submodule.map_sup _ _ _).symm
        rw [Submodule.map_comap_eq_of_le ((Submodule.range_subtype L).symm ▸ hP_le_L)] at h1
        rw [h1, hPsub.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
      have hP'_dim : Module.finrank K P' = Module.finrank K L - Module.finrank K P := by
        have h1 := Submodule.finrank_add_eq_of_isCompl hPsub
        have h2 : Module.finrank K (P.comap L.subtype) = Module.finrank K P := by
          let e2 : (P.comap L.subtype) ≃ₗ[K] P :=
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              invFun := fun y ↦ ⟨⟨y.1, hP_le_L y.2⟩, y.2⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          exact e2.finrank_eq
        have h3 : Module.finrank K P' = Module.finrank K Psub :=
          (Psub.equivMapOfInjective L.subtype L.injective_subtype).finrank_eq.symm
        omega
      -- Show `dim L_{r+1} ≤ dim P` using Lemma `lem:simple-stuff` (parts 4 & 5)!
      have hdim_P : varietyDim K Lr1 ≤ Module.finrank K P := by
        have h1 : varietyDim K V ≤ Module.finrank K (zariskiTangentSpace K V a) :=
          varietyDim_le_finrank_zariskiTangentSpace hV_irr haV
        have h2 : zariskiTangentSpace K V a ≤
            Lflat ⊓ zariskiTangentSpace K (rankLeVariety K m n (r + 1)) a := by
          calc zariskiTangentSpace K V a
              ≤ zariskiTangentSpace K Lr1 a := zariskiTangentSpace_mono hV_sub a
            _ ≤ zariskiTangentSpace K (Lflat : Set _) a ⊓
                  zariskiTangentSpace K (rankLeVariety K m n (r + 1)) a :=
                zariskiTangentSpace_inter_le _ _ a
            _ = Lflat ⊓ zariskiTangentSpace K (rankLeVariety K m n (r + 1)) a := by
                rw [zariskiTangentSpace_submodule Lflat (hV_sub haV).1]
        have h3 : (Lflat ⊓ zariskiTangentSpace K (rankLeVariety K m n (r + 1)) a).map
            (matFlatEquiv K m n).symm.toLinearMap = P := by
          ext B
          simp only [Submodule.mem_map, Submodule.mem_inf, LinearEquiv.coe_coe, P, TA, Lflat]
          constructor
          · rintro ⟨v, ⟨⟨B', hB', rfl⟩, hv⟩, rfl⟩
            simp only [LinearEquiv.symm_apply_apply]
            exact ⟨hB', ⟨matFlatEquiv K m n B', hv, (matFlatEquiv K m n).symm_apply_apply B'⟩⟩
          · rintro ⟨hBL, ⟨v, hv, hveq⟩⟩
            refine ⟨v, ⟨⟨B, hBL, ?_⟩, hv⟩, hveq⟩
            rw [← hveq, (matFlatEquiv K m n).apply_symm_apply]
        have h4 : Module.finrank K
            ↥(Lflat ⊓ zariskiTangentSpace K (rankLeVariety K m n (r + 1)) a) =
            Module.finrank K P := by
          rw [← h3]
          exact ((matFlatEquiv K m n).symm.submoduleMap _).finrank_eq
        rw [← hV_dim, ← h4]
        exact h1.trans (Submodule.finrank_mono h2)
      -- Conclude `SR(L) = SR(P ⊔ P') ≤ SR(P) + SR(P') ≤ 2(r+1) + (dim L - dim L_{r+1})`.
      have hsr_P : matrixSpaceSliceRank P ≤ 2 * (r + 1) := by
        calc matrixSpaceSliceRank P
            ≤ matrixSpaceSliceRank TA := matrixSpaceSliceRank_mono inf_le_right
          _ ≤ 2 * (r + 1) := by
              rw [show TA = (zariskiTangentSpace K (rankLeVariety K m n (r + 1))
                (matFlatEquiv K m n A)).map (matFlatEquiv K m n).symm.toLinearMap by
                rw [ha_eq]]
              exact matrixSpaceSliceRank_tangent_rankLeVariety_le A hA_rank
      have hsr_P' : matrixSpaceSliceRank P' ≤ Module.finrank K L - varietyDim K Lr1 := by
        calc matrixSpaceSliceRank P'
            ≤ Module.finrank K P' := matrixSpaceSliceRank_le_finrank P'
          _ = Module.finrank K L - Module.finrank K P := hP'_dim
          _ ≤ Module.finrank K L - varietyDim K Lr1 := Nat.sub_le_sub_left hdim_P _
      calc matrixSpaceSliceRank L
          = matrixSpaceSliceRank (P ⊔ P') := by rw [hPP'_sup]
        _ ≤ matrixSpaceSliceRank P + matrixSpaceSliceRank P' := matrixSpaceSliceRank_sup_le P P'
        _ ≤ 2 * (r + 1) + (Module.finrank K L - varietyDim K Lr1) := Nat.add_le_add hsr_P hsr_P'

end KeyMoshkovitzLemma

/-! ### Theorem `thm:sr-gr`: $\mathrm{SR}(T) \le 3\,\mathrm{GR}(T)$ over any perfect field -/

section SliceGeometricComparison

/-- **Algebraically closed slice-rank vs. geometric-rank bound (`main.tex:638-644`)**: over any
field $F$, $\overline{\mathrm{SR}}(T) \le 2\,\mathrm{GR}(T)$ for every $3$-tensor $T$. -/
theorem algClosureSliceRank_le_two_mul_geometricRank {F : Type*} [Field F] {n₀ n₁ n₂ : ℕ}
    (T : DTensor F ![n₀, n₁, n₂]) :
    algClosureSliceRank T ≤ 2 * geometricRank (by decide) T := by
  classical
  let K := AlgebraicClosure F
  let TK := baseChangeTensor (algebraMap F K) T
  obtain ⟨r, hgr⟩ := exists_geometricRank_eq_add_codim_sliceRankLeSet T
  let φ : (Fin n₀ → K) →ₗ[K] Matrix (Fin n₁) (Fin n₂) K := sliceMatrixLinearMap TK
  let L : Submodule K (Matrix (Fin n₁) (Fin n₂) K) := sliceSpace TK
  let Lflat : Submodule K (Fin n₁ × Fin n₂ → K) := L.map (matFlatEquiv K n₁ n₂).toLinearMap
  let Lr : Set (Fin n₁ × Fin n₂ → K) := (Lflat : Set _) ∩ rankLeVariety K n₁ n₂ r
  -- Relate `codim X_r` to `dim L - dim L_r` via `X_r ≃ L_r × K^{n₀ - dim L}` (`main.tex:627`)!
  have hcodim_eq : varietyCodim K (sliceRankLeSet TK r) = Module.finrank K L - varietyDim K Lr := by
    let Ker := LinearMap.ker φ
    obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl Ker
    let d := Module.finrank K L
    let k := Module.finrank K Ker
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hdk : d + k = n₀ := by
      have hdom : Module.finrank K (Fin n₀ → K) = n₀ := Module.finrank_fin_fun K
      rw [hdom] at hrn
      have hLrng : L = LinearMap.range φ := sliceSpace_eq_range TK
      rw [← hLrng] at hrn
      exact hrn
    -- `φ` restricts to an isomorphism `C ≃ₗ[K] L`.
    let φC : C →ₗ[K] L :=
      { toFun := fun c ↦
          ⟨φ c.1, by rw [show L = LinearMap.range φ from sliceSpace_eq_range TK]; exact ⟨c.1, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add φ _ _)
        map_smul' := fun a _ ↦ Subtype.ext (map_smul φ a _) }
    have hφC_inj : Function.Injective φC := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have hmem : c.1 ∈ Ker := congrArg Subtype.val hc
      exact Subtype.ext (Submodule.disjoint_def.mp hcompl.disjoint c.1 hmem c.2)
    have hφC_surj : Function.Surjective φC := fun ⟨M, hM⟩ ↦ by
      rw [show L = LinearMap.range φ from sliceSpace_eq_range TK] at hM
      rcases hM with ⟨x, hx⟩
      have hmem : x ∈ Ker ⊔ C := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.mp hmem
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      change φ c = M
      rw [← hx, ← huc, map_add, LinearMap.mem_ker.mp hu, zero_add]
    let eCL : C ≃ₗ[K] L := LinearEquiv.ofBijective φC ⟨hφC_inj, hφC_surj⟩
    -- Build an isomorphism `e : (Fin n₀ → K) ≃ₗ[K] (Fin d ⊕ Fin k → K)` and compare `X_r` with
    -- a cylinder over a linear copy of `L_r`!
    let bL : Module.Basis (Fin d) K L := Module.finBasis K L
    let bKer : Module.Basis (Fin k) K Ker := Module.finBasis K Ker
    let bC : Module.Basis (Fin d) K C := bL.map eCL.symm
    let bAll : Module.Basis (Fin d ⊕ Fin k) K (Fin n₀ → K) :=
      (bC.prod bKer).map (Submodule.prodEquivOfIsCompl C Ker hcompl.symm)
    let eX : (Fin n₀ → K) ≃ₗ[K] (Fin d ⊕ Fin k → K) := bAll.equivFun
    -- Also embed `L` inside `Fin n₁ × Fin n₂ → K` with complement `C_mat` of dim `c_m`.
    obtain ⟨Cmat, hCmat⟩ := Submodule.exists_isCompl Lflat
    let cm := Module.finrank K Cmat
    have hLflat_d : Module.finrank K Lflat = d :=
      ((matFlatEquiv K n₁ n₂).submoduleMap L).finrank_eq.symm
    let bLf : Module.Basis (Fin d) K Lflat := (Module.finBasis K Lflat).reindex (finCongr hLflat_d)
    -- Better: use `bL` mapped by `matFlatEquiv` directly so the `Fin d` coordinates MATCH!
    let eLflat : L ≃ₗ[K] Lflat := (matFlatEquiv K n₁ n₂).submoduleMap L
    let bLf' : Module.Basis (Fin d) K Lflat := bL.map eLflat
    let bCmat : Module.Basis (Fin cm) K Cmat := Module.finBasis K Cmat
    let bMat : Module.Basis (Fin d ⊕ Fin cm) K (Fin n₁ × Fin n₂ → K) :=
      (bLf'.prod bCmat).map (Submodule.prodEquivOfIsCompl Lflat Cmat hCmat)
    let eM : (Fin n₁ × Fin n₂ → K) ≃ₗ[K] (Fin d ⊕ Fin cm → K) := bMat.equivFun
    -- Define `V_r : Set (Fin d → K)` as the coordinates of `L_r` in the `bL`-basis.
    let Vr : Set (Fin d → K) :=
      {u | (∑ i : Fin d, u i • (bL i : Matrix (Fin n₁) (Fin n₂) K)).rank ≤ r}
    have hVr_var : IsAffineVariety K Vr := by
      -- Pullback of `rankLeVariety` along the linear map `u ↦ flat (∑ i, u i • bL i)`.
      let incl : (Fin d → K) →ₗ[K] (Fin n₁ × Fin n₂ → K) :=
        { toFun := fun u ↦ matFlatEquiv K n₁ n₂ (∑ i : Fin d, u i • (bL i : Matrix _ _ K))
          map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by simp [Finset.smul_sum, smul_smul] }
      rcases isAffineVariety_rankLeVariety K n₁ n₂ r with ⟨I, hI⟩
      refine ⟨I.map (pullbackPoly incl).toRingHom, ?_⟩
      ext u
      simp only [Vr, Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
      have hmem : incl u ∈ rankLeVariety K n₁ n₂ r ↔
          (∑ i : Fin d, u i • (bL i : Matrix (Fin n₁) (Fin n₂) K)).rank ≤ r := by
        simp [rankLeVariety, incl]
      rw [← hmem, hI, MvPolynomial.mem_zeroLocus_iff]
      constructor
      · intro hu q hq
        refine Submodule.span_induction (p := fun p _ ↦ MvPolynomial.eval u p = 0) ?_ ?_ ?_ ?_ hq
        · rintro _ ⟨p, hp, rfl⟩
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_pullbackPoly]
          have := hu p hp; rwa [MvPolynomial.aeval_eq_eval] at this
        · simp
        · intro a b _ _ ha hb; simp [ha, hb]
        · intro a b _ hb; simp [hb]
      · intro hu p hp
        rw [MvPolynomial.aeval_eq_eval, ← eval_pullbackPoly]
        exact hu (pullbackPoly incl p) (Ideal.mem_map_of_mem _ hp)
    have hVr_ne : Vr.Nonempty := ⟨0, by simp [Vr]⟩
    -- 1. `eX '' sliceRankLeSet TK r = {z : Fin d ⊕ Fin k → K | z ∘ Sum.inl ∈ Vr}`!
    have heX_img : eX '' sliceRankLeSet TK r = {z : Fin d ⊕ Fin k → K | z ∘ Sum.inl ∈ Vr} := by
      have hφ_eX (x : Fin n₀ → K) :
          φ x = ∑ i : Fin d, eX x (Sum.inl i) • (bL i : Matrix (Fin n₁) (Fin n₂) K) := by
        have hx := (bAll.sum_repr x).symm
        conv_lhs => rw [hx]
        rw [map_sum, Fintype.sum_sum_type]
        have hker0 : ∑ j : Fin k, φ (bAll.repr x (Sum.inr j) • bAll (Sum.inr j)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [map_smul]
          have hmem : bAll (Sum.inr j) ∈ Ker := by simp [bAll, (bKer j).2]
          rw [LinearMap.mem_ker.mp hmem, smul_zero]
        rw [hker0, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
        congr 1
        have h1 : bAll (Sum.inl i) = (eCL.symm (bL i) : Fin n₀ → K) := by simp [bAll, bC]
        rw [h1]
        have h2 := congrArg Subtype.val (eCL.apply_symm_apply (bL i))
        exact h2
      ext z
      simp only [Set.mem_image, mem_sliceRankLeSet, Set.mem_ofPred_eq, Vr]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← sliceMatrixLinearMap_apply] at hx
        simpa [Function.comp_def, ← hφ_eX x] using hx
      · intro hz
        refine ⟨eX.symm z, ?_, eX.apply_symm_apply z⟩
        rw [← sliceMatrixLinearMap_apply]
        change (φ (eX.symm z)).rank ≤ r
        rw [hφ_eX (eX.symm z), eX.apply_symm_apply z]
        exact hz
    -- 2. Relate `varietyDim K Lr` to `varietyDim K Vr` via the coordinate ring of `{z_inr = 0}`.
    have hLr_dim : varietyDim K Lr = varietyDim K Vr := by
      let W0 : Set (Fin d ⊕ Fin cm → K) :=
        {z | z ∘ Sum.inl ∈ Vr ∧ ∀ j : Fin cm, z (Sum.inr j) = 0}
      have heM_img : eM '' Lr = W0 := by
        have hmat_eM (v : Fin n₁ × Fin n₂ → K) :
            v = (∑ i : Fin d, eM v (Sum.inl i) • (bLf' i : Fin n₁ × Fin n₂ → K)) +
              (∑ j : Fin cm, eM v (Sum.inr j) • (bCmat j : Fin n₁ × Fin n₂ → K)) := by
          have hv := (bMat.sum_repr v).symm
          rw [Fintype.sum_sum_type] at hv
          simpa [eM, bMat] using hv
        have hmem_Lflat (v : Fin n₁ × Fin n₂ → K) :
            v ∈ Lflat ↔ ∀ j : Fin cm, eM v (Sum.inr j) = 0 := by
          constructor
          · intro hv j
            have hv_sum :
                v = ∑ i : Fin d, bLf'.repr ⟨v, hv⟩ i • (bLf' i : Fin n₁ × Fin n₂ → K) := by
              have h := congrArg Subtype.val (bLf'.sum_repr ⟨v, hv⟩)
              rw [Submodule.coe_sum] at h; exact h.symm
            have heM_eq : eM v = fun p : Fin d ⊕ Fin cm ↦
                match p with | Sum.inl i => bLf'.repr ⟨v, hv⟩ i | Sum.inr _ => 0 := by
              apply eM.symm.injective
              rw [eM.symm_apply_apply]
              change v = bMat.equivFun.symm _
              calc v = ∑ i : Fin d, bLf'.repr ⟨v, hv⟩ i • (bLf' i : Fin n₁ × Fin n₂ → K) := hv_sum
                _ = bMat.equivFun.symm _ := by
                    rw [Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type]
                    simp [bMat]
            rw [heM_eq]
          · intro h0
            rw [hmat_eM v]
            have h2 : ∑ j : Fin cm, eM v (Sum.inr j) • (bCmat j : Fin n₁ × Fin n₂ → K) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, zero_smul]
            rw [h2, add_zero]
            exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bLf' i).2
        ext z
        simp only [Set.mem_image, Lr, W0, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq,
          rankLeVariety, Vr]
        constructor
        · rintro ⟨v, ⟨hvL, hvr⟩, rfl⟩
          have hz0 : ∀ j : Fin cm, eM v (Sum.inr j) = 0 := (hmem_Lflat v).mp hvL
          refine ⟨?_, hz0⟩
          have hv_eq : (matFlatEquiv K n₁ n₂).symm v =
              ∑ i : Fin d, eM v (Sum.inl i) • (bL i : Matrix (Fin n₁) (Fin n₂) K) := by
            apply (matFlatEquiv K n₁ n₂).injective
            rw [(matFlatEquiv K n₁ n₂).apply_symm_apply, map_sum]
            conv_lhs => rw [hmat_eM v]
            have h2 : ∑ j : Fin cm, eM v (Sum.inr j) • (bCmat j : Fin n₁ × Fin n₂ → K) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by rw [hz0 j, zero_smul]
            rw [h2, add_zero]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
          change (∑ i : Fin d, eM v (Sum.inl i) • (bL i : Matrix (Fin n₁) (Fin n₂) K)).rank ≤ r
          rwa [← hv_eq]
        · rintro ⟨hzr, hz0⟩
          refine ⟨eM.symm z, ⟨(hmem_Lflat (eM.symm z)).mpr (by simpa using hz0), ?_⟩,
            eM.apply_symm_apply z⟩
          have hv_eq : (matFlatEquiv K n₁ n₂).symm (eM.symm z) =
              ∑ i : Fin d, z (Sum.inl i) • (bL i : Matrix (Fin n₁) (Fin n₂) K) := by
            apply (matFlatEquiv K n₁ n₂).injective
            rw [(matFlatEquiv K n₁ n₂).apply_symm_apply, map_sum]
            conv_lhs => rw [hmat_eM (eM.symm z), eM.apply_symm_apply z]
            have h2 : ∑ j : Fin cm, z (Sum.inr j) • (bCmat j : Fin n₁ × Fin n₂ → K) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by rw [hz0 j, zero_smul]
            rw [h2, add_zero]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
          rwa [hv_eq]
      rw [← varietyDim_image_linearEquiv eM Lr, heM_img]
      have hW0_var : IsAffineVariety K W0 := by
        have hZ0 : IsAffineVariety K
            {z : Fin d ⊕ Fin cm → K | ∀ j : Fin cm, z (Sum.inr j) = 0} := by
          rw [isAffineVariety_iff_exists_set]
          exact ⟨Set.range (fun j : Fin cm ↦ MvPolynomial.X (Sum.inr j)), by ext z; simp⟩
        exact isAffineVariety_inter (isAffineVariety_cylinder hVr_var) hZ0
      have hW0_ne : W0.Nonempty := ⟨0, by simp [W0, Vr]⟩
      let proj : MvPolynomial (Fin d ⊕ Fin cm) K →ₐ[K] MvPolynomial (Fin d) K :=
        MvPolynomial.aeval (fun p : Fin d ⊕ Fin cm ↦
          match p with | Sum.inl i => MvPolynomial.X i | Sum.inr _ => 0)
      let φproj :
          MvPolynomial (Fin d ⊕ Fin cm) K →+* MvPolynomial (Fin d) K ⧸ varietyIdeal K Vr :=
        (Ideal.Quotient.mk (varietyIdeal K Vr)).comp proj.toRingHom
      have hφproj_surj : Function.Surjective φproj := fun c ↦ by
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
        refine ⟨MvPolynomial.rename Sum.inl q, ?_⟩
        change Ideal.Quotient.mk _ (proj (MvPolynomial.rename Sum.inl q)) = Ideal.Quotient.mk _ q
        congr 1
        induction q using MvPolynomial.induction_on with
        | C a => simp [proj]
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | mul_X a i ha => rw [map_mul, map_mul, ha, MvPolynomial.rename_X]; simp [proj]
      have hker_proj : RingHom.ker φproj = varietyIdeal K W0 := by
        ext p
        rw [RingHom.mem_ker, MvPolynomial.mem_vanishingIdeal_iff]
        have hev (u : Fin d → K) : MvPolynomial.aeval (Sum.elim u (0 : Fin cm → K)) p =
            MvPolynomial.aeval u (proj p) := by
          induction p using MvPolynomial.induction_on with
          | C a => simp [proj]
          | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
          | mul_X a s ha =>
            rw [map_mul, map_mul, map_mul, ha]
            cases s <;> simp [proj]
        change Ideal.Quotient.mk (varietyIdeal K Vr) (proj p) = 0 ↔ _
        rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_vanishingIdeal_iff]
        constructor
        · intro hq z ⟨hzV, hz0⟩
          have hz' : z = Sum.elim (z ∘ Sum.inl) 0 := by
            funext u; cases u with
            | inl i => rfl
            | inr j => exact hz0 j
          rw [hz', hev]; exact hq (z ∘ Sum.inl) hzV
        · intro hp u hu
          rw [← hev u]
          exact hp (Sum.elim u 0) ⟨by simpa [Function.comp_def] using hu, fun _ ↦ rfl⟩
      have hkrull : ringKrullDim (MvPolynomial (Fin d ⊕ Fin cm) K ⧸ varietyIdeal K W0) =
          ringKrullDim (MvPolynomial (Fin d) K ⧸ varietyIdeal K Vr) :=
        ringKrullDim_eq_of_ringEquiv
          ((Ideal.quotEquivOfEq hker_proj.symm).trans
            (RingHom.quotientKerEquivOfSurjective hφproj_surj))
      have h1 := varietyDim_cast_eq_ringKrullDim hW0_var hW0_ne
      have h2 := varietyDim_cast_eq_ringKrullDim hVr_var hVr_ne
      rw [hkrull, ← h2] at h1
      exact_mod_cast h1
    have hXr_dim : varietyDim K (sliceRankLeSet TK r) = varietyDim K Vr + k := by
      rw [← varietyDim_image_linearEquiv eX (sliceRankLeSet TK r), heX_img,
        varietyDim_cylinder hVr_var hVr_ne, Fintype.card_fin]
    rw [varietyCodim_eq, Fintype.card_fin, hXr_dim, ← hLr_dim]
    omega
  have hkey := matrixSpaceSliceRank_le_two_mul_add_codim L r
  calc algClosureSliceRank T
      = sliceRank TK := algClosureSliceRank_eq T
    _ = matrixSpaceSliceRank L := sliceRank_eq_matrixSpaceSliceRank TK
    _ ≤ 2 * r + (Module.finrank K L - varietyDim K Lr) := hkey
    _ = 2 * r + varietyCodim K (sliceRankLeSet TK r) := by rw [hcodim_eq]
    _ ≤ 2 * (r + varietyCodim K (sliceRankLeSet TK r)) := by omega
    _ = 2 * geometricRank (by decide) T := by rw [← hgr]

/-- **Theorem `thm:sr-gr` (`main.tex:547-552`, [CM21])**: for any $3$-tensor $T$ over a perfect
field $\mathbb{F}$, $\mathrm{SR}(T) \le 3\,\mathrm{GR}(T)$. -/
theorem sliceRank_le_three_mul_geometricRank {F : Type*} [Field F] [PerfectField F]
    {n₀ n₁ n₂ : ℕ} (T : DTensor F ![n₀, n₁, n₂]) :
    sliceRank T ≤ 3 * geometricRank (by decide) T := by
  have h1 := two_mul_sliceRank_le_three_mul_algClosureSliceRank T
  have h2 := algClosureSliceRank_le_two_mul_geometricRank T
  omega

end SliceGeometricComparison

end Papers.arxiv_2210_01183
