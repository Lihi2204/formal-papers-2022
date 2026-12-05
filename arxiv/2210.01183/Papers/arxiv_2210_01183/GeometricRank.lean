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

public import Papers.arxiv_2210_01183.AffineVariety
public import Papers.arxiv_2210_01183.Defs

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Geometric Rank and Lemma `lem:gr-equiv-fact`

This module formalizes geometric rank (`def:gr`), its agreement with matrix rank for $2$-tensors
(`main.tex:271-285`), and the slice-rank characterization Lemma `lem:gr-equiv-fact`
(`main.tex:601-609`, [KMZ20, Theorem 3.1]).

## Main definitions

* `Papers.arxiv_2210_01183.GeoRankCoord`: flattened coordinate type for the first $d - 1$ modes
  of a $d$-tensor.
* `Papers.arxiv_2210_01183.geoRankVariety`: the kernel variety
  $\{(x_1, \dots, x_{d-1}) \in \overline{\mathbb{F}}^{n_1} \times \cdots \times
  \overline{\mathbb{F}}^{n_{d-1}} : \forall z,\, T(x_1, \dots, x_{d-1}, z) = 0\}$
  (`def:gr`, `main.tex:257-263, 287-288`).
* `Papers.arxiv_2210_01183.geometricRank`:
  $\mathrm{GR}(T) = \mathrm{codim}(\mathrm{geoRankVariety}(T))$.
* `Papers.arxiv_2210_01183.sliceRankEqSet`, `Papers.arxiv_2210_01183.sliceRankLeSet`: the
  slice-rank level sets $\{x : \mathrm{rank}\, T(x, \cdot, \cdot) = r\}$ and
  $\{x : \mathrm{rank}\, T(x, \cdot, \cdot) \le r\}$.

## Main results

* `Papers.arxiv_2210_01183.geometricRank_tensorOfMatrix`: Proposition (`main.tex:271-285`),
  $\mathrm{GR}(M) = \mathrm{rank}(M)$ for every matrix $M$.
* `Papers.arxiv_2210_01183.geometricRank_eq_sInf_sliceRank`: Lemma `lem:gr-equiv-fact`
  (`main.tex:601-609`), $\mathrm{GR}(T) = \min_r (r + \mathrm{codim}\{x : \mathrm{rank}\,
  T(x, \cdot, \cdot) = r\})$.
* `Papers.arxiv_2210_01183.exists_geometricRank_eq_add_codim_sliceRankLeSet`: attainment of
  $\mathrm{GR}(T) = r + \mathrm{codim}(X_r)$ (`main.tex:616`).
-/

public section

namespace Papers.arxiv_2210_01183

/-! ### Geometric rank definition and agreement with matrix rank -/

section GeometricRankDef

/-- Coordinate index type for the first $d - 1$ modes of a $d$-tensor with dimensions `n`. -/
abbrev GeoRankCoord {d : ℕ} (n : Fin d → ℕ) : Type :=
  Σ i : {i : Fin d // i.val < d - 1}, Fin (n i.1)

/-- Combine a coordinate tuple `x : GeoRankCoord n → K` for the first $d - 1$ modes with a
last-mode vector `z : Fin (n ⟨d - 1, _⟩) → K`. -/
def geoRankAssemble {K : Type*} {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ}
    (x : GeoRankCoord n → K) (z : Fin (n ⟨d - 1, by omega⟩) → K) :
    ∀ i : Fin d, Fin (n i) → K := fun i ↦
  if hi : i.val < d - 1 then fun j ↦ x ⟨⟨i, hi⟩, j⟩
  else (show i = ⟨d - 1, by omega⟩ from Fin.ext (by have := i.isLt; dsimp only; omega)) ▸ z

/-- The defining polynomial of the `k`-th slice of $T_K(x_1, \dots, x_{d-1}, e_k)$ in
`MvPolynomial (GeoRankCoord n) K`. -/
noncomputable def geoRankSlicePoly {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} (hd : 2 ≤ d)
    (T : DTensor F n) (k : Fin (n ⟨d - 1, by omega⟩)) :
    MvPolynomial (GeoRankCoord n) (AlgebraicClosure F) :=
  let K := AlgebraicClosure F
  ∑ a : (i : Fin d) → Fin (n i),
    if a ⟨d - 1, by omega⟩ = k then
      MvPolynomial.C (algebraMap F K (arrayOfTensor T a)) *
        ∏ i : {i : Fin d // i.val < d - 1}, MvPolynomial.X ⟨i, a i.1⟩
    else 0

theorem eval_geoRankSlicePoly {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} (hd : 2 ≤ d)
    (T : DTensor F n) (k : Fin (n ⟨d - 1, by omega⟩))
    (x : GeoRankCoord n → AlgebraicClosure F) :
    MvPolynomial.eval x (geoRankSlicePoly hd T k) =
      baseChangeTensor (algebraMap F (AlgebraicClosure F)) T
        (geoRankAssemble hd x (Pi.single k 1)) := by
  classical
  let last : Fin d := ⟨d - 1, by omega⟩
  simp only [geoRankSlicePoly, baseChangeTensor_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hprod : ∏ i : Fin d, geoRankAssemble hd x (Pi.single k 1) i (a i) =
      (if a last = k then 1 else 0) *
        ∏ i : {i : Fin d // i.val < d - 1}, x ⟨i, a i.1⟩ := by
    have hsplit : (Finset.univ : Finset (Fin d)) =
        insert last (Finset.univ.filter fun i : Fin d ↦ i.val < d - 1) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, last, true_iff]
      have := i.isLt; omega
    have hnotmem : last ∉ Finset.univ.filter (fun i : Fin d ↦ i.val < d - 1) := by
      simp [last]
    rw [hsplit, Finset.prod_insert hnotmem]
    congr 1
    · simp only [geoRankAssemble, last, lt_self_iff_false, ↓reduceDIte, Pi.single_apply]
    · rw [Finset.prod_subtype (Finset.univ.filter fun i : Fin d ↦ i.val < d - 1)
        (p := fun i : Fin d ↦ i.val < d - 1) (fun i ↦ by simp)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [geoRankAssemble, i.2]
  rw [hprod]
  by_cases h : a last = k
  · simp [last, h, map_mul, map_prod]
  · simp [last, h]

/-- The affine variety $\{(x_1, \dots, x_{d-1}) \in \overline{\mathbb{F}}^{n_1} \times \cdots
\times \overline{\mathbb{F}}^{n_{d-1}} : \forall z,\, T(x_1, \dots, x_{d-1}, z) = 0\}$
(`def:gr`, `main.tex:257-263, 287-288`). -/
def geoRankVariety {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} (hd : 2 ≤ d)
    (T : DTensor F n) : Set (GeoRankCoord n → AlgebraicClosure F) :=
  {x | ∀ z : Fin (n ⟨d - 1, by omega⟩) → AlgebraicClosure F,
    baseChangeTensor (algebraMap F (AlgebraicClosure F)) T (geoRankAssemble hd x z) = 0}

theorem mem_geoRankVariety_iff {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} (hd : 2 ≤ d)
    (T : DTensor F n) (x : GeoRankCoord n → AlgebraicClosure F) :
    x ∈ geoRankVariety hd T ↔
      ∀ z : Fin (n ⟨d - 1, by omega⟩) → AlgebraicClosure F,
        baseChangeTensor (algebraMap F (AlgebraicClosure F)) T (geoRankAssemble hd x z) = 0 := by
  rfl

theorem geoRankAssemble_comp {K L : Type*} (φ : K → L) {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ}
    (x : GeoRankCoord n → K) (z : Fin (n ⟨d - 1, by omega⟩) → K) (i : Fin d) (j : Fin (n i)) :
    geoRankAssemble hd (φ ∘ x) (φ ∘ z) i j = φ (geoRankAssemble hd x z i j) := by
  dsimp only [geoRankAssemble]
  split_ifs with hi
  · rfl
  · generalize_proofs _ h2
    cases h2
    rfl

theorem geoRankAssemble_lt {K : Type*} {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ}
    (x : GeoRankCoord n → K) (z : Fin (n ⟨d - 1, by omega⟩) → K)
    (i : Fin d) (hi : i.val < d - 1) (j : Fin (n i)) :
    geoRankAssemble hd x z i j = x ⟨⟨i, hi⟩, j⟩ := by
  dsimp only [geoRankAssemble]
  split_ifs
  rfl

theorem geoRankAssemble_last {K : Type*} {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ}
    (x : GeoRankCoord n → K) (z : Fin (n ⟨d - 1, by omega⟩) → K) :
    geoRankAssemble hd x z ⟨d - 1, by omega⟩ = z := by
  dsimp only [geoRankAssemble]
  split_ifs with h
  · exact absurd h (lt_irrefl _)
  · rfl

theorem exists_geoRankSlicePoly_over_base {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ}
    (hd : 2 ≤ d) (T : DTensor F n) (k : Fin (n ⟨d - 1, by omega⟩)) :
    ∃ p : MvPolynomial (GeoRankCoord n) F, p.totalDegree ≤ d - 1 ∧
      MvPolynomial.map (algebraMap F (AlgebraicClosure F)) p = geoRankSlicePoly hd T k := by
  classical
  let p : MvPolynomial (GeoRankCoord n) F :=
    ∑ a : (i : Fin d) → Fin (n i),
      if a ⟨d - 1, by omega⟩ = k then
        MvPolynomial.C (arrayOfTensor T a) *
          ∏ i : {i : Fin d // i.val < d - 1}, MvPolynomial.X ⟨i, a i.1⟩
      else 0
  refine ⟨p, ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun a _ ↦ ?_
    split_ifs
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      have hcard : Fintype.card {i : Fin d // i.val < d - 1} = d - 1 := by
        let e : {i : Fin d // i.val < d - 1} ≃ Fin (d - 1) :=
          { toFun := fun i ↦ ⟨i.1.val, i.2⟩
            invFun := fun j ↦ ⟨⟨j.val, by omega⟩, j.isLt⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.card_congr e, Fintype.card_fin]
      calc ∑ i : {i : Fin d // i.val < d - 1},
              (MvPolynomial.X (R := F) (⟨i, a i.1⟩ : GeoRankCoord n)).totalDegree
          ≤ ∑ _i : {i : Fin d // i.val < d - 1}, 1 :=
            Finset.sum_le_sum fun _ _ ↦ le_of_eq (MvPolynomial.totalDegree_X _)
        _ = d - 1 := by simp [hcard]
    · simp
  · simp only [p, geoRankSlicePoly, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · simp [map_mul, map_prod]
    · simp

theorem geoRankVariety_eq_zeroLocus {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} (hd : 2 ≤ d)
    (T : DTensor F n) :
    geoRankVariety hd T =
      {x | ∀ k : Fin (n ⟨d - 1, by omega⟩), MvPolynomial.eval x (geoRankSlicePoly hd T k) = 0} := by
  classical
  let K := AlgebraicClosure F
  let TK := baseChangeTensor (algebraMap F K) T
  let last : Fin d := ⟨d - 1, by omega⟩
  ext x
  simp only [geoRankVariety, Set.mem_ofPred_eq, eval_geoRankSlicePoly]
  constructor
  · intro hx k; exact hx (Pi.single k 1)
  · intro hx z
    have hz : z = ∑ k : Fin (n last), z k • Pi.single k (1 : K) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have hupd (w : Fin (n last) → K) :
        geoRankAssemble hd x w = Function.update (geoRankAssemble hd x 0) last w := by
      funext i
      by_cases hi : i = last
      · subst hi
        simp only [geoRankAssemble, last, lt_self_iff_false, ↓reduceDIte, Function.update_self]
      · have hilt : i.val < d - 1 := by
          have := i.isLt
          have hne : i.val ≠ d - 1 := fun h ↦ hi (Fin.ext h)
          omega
        simp [geoRankAssemble, hilt, hi]
    rw [hz, hupd, TK.map_update_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [TK.map_update_smul, RingHom.id_apply, smul_eq_mul, ← hupd, hx k, mul_zero]

theorem isAffineVariety_geoRankVariety {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} (hd : 2 ≤ d)
    (T : DTensor F n) : IsAffineVariety (AlgebraicClosure F) (geoRankVariety hd T) := by
  rw [geoRankVariety_eq_zeroLocus, isAffineVariety_iff_exists_set]
  refine ⟨Set.range (geoRankSlicePoly hd T), ?_⟩
  ext x; simp

theorem zero_mem_geoRankVariety {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} (hd : 2 ≤ d)
    (T : DTensor F n) : (0 : GeoRankCoord n → AlgebraicClosure F) ∈ geoRankVariety hd T := by
  intro z
  have h0 : geoRankAssemble hd (0 : GeoRankCoord n → AlgebraicClosure F) z ⟨0, by omega⟩ = 0 := by
    simp [geoRankAssemble, show (0 : ℕ) < d - 1 by omega]; rfl
  exact (baseChangeTensor (algebraMap F (AlgebraicClosure F)) T).map_coord_zero ⟨0, by omega⟩ h0

/-- The **geometric rank** of a $d$-tensor $T$ ($d \ge 2$) over a field `F`, defined via
extension to `AlgebraicClosure F` (`def:gr`, `main.tex:257-263, 287-288`). -/
noncomputable def geometricRank {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} (hd : 2 ≤ d)
    (T : DTensor F n) : ℕ :=
  varietyCodim (AlgebraicClosure F) (geoRankVariety hd T)

theorem geometricRank_eq_varietyCodim {F : Type*} [Field F] {d : ℕ} {n : Fin d → ℕ} (hd : 2 ≤ d)
    (T : DTensor F n) :
    geometricRank hd T = varietyCodim (AlgebraicClosure F) (geoRankVariety hd T) := by
  rfl

/-- **Proposition (`main.tex:271-285`)**: for any $m \times n$ matrix $M$ viewed as a $2$-tensor,
$\mathrm{GR}(M) = \mathrm{rank}(M)$. -/
theorem geometricRank_tensorOfMatrix {F : Type*} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) :
    geometricRank (by decide) (tensorOfMatrix M) = M.rank := by
  classical
  let K := AlgebraicClosure F
  let ι := algebraMap F K
  let MK : Matrix (Fin m) (Fin n) K := M.map ι
  let eIdx : Fin m ≃ GeoRankCoord ![m, n] :=
    { toFun := fun i ↦ ⟨⟨0, by decide⟩, i⟩
      invFun := fun ⟨⟨i, hi⟩, j⟩ ↦
        match i, hi, j with
        | ⟨0, _⟩, _, j => j
        | ⟨k + 1, _⟩, hi, _ => absurd hi (by dsimp only; omega)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨i, hi⟩, j⟩ ↦ by
        fin_cases i
        · rfl
        · exact absurd hi (by decide) }
  let eLin : (Fin m → K) ≃ₗ[K] (GeoRankCoord ![m, n] → K) :=
    LinearEquiv.funCongrLeft K K eIdx.symm
  let L : Submodule K (Fin m → K) := LinearMap.ker MK.transpose.mulVecLin
  have himg : eLin '' (L : Set (Fin m → K)) = geoRankVariety (by decide) (tensorOfMatrix M) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, L, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      geoRankVariety]
    have hlast : ![m, n] ⟨2 - 1, by decide⟩ = n := rfl
    have heval (x : Fin m → K) (z : Fin (![m, n] ⟨2 - 1, by decide⟩) → K) :
        baseChangeTensor ι (tensorOfMatrix M)
          (geoRankAssemble (d := 2) (n := ![m, n]) (by decide) (eLin x) z) =
          dotProduct (MK.transpose.mulVec x) (fun j : Fin n ↦ z (j.cast hlast.symm)) := by
      have hbc : baseChangeTensor ι (tensorOfMatrix M) = tensorOfMatrix MK := by
        ext v
        rw [baseChangeTensor_apply, tensorOfMatrix_apply]
        simp only [arrayOfTensor_tensorOfMatrix, MK, Matrix.map_apply, Fin.prod_univ_two]
        let e2 : ((i : Fin 2) → Fin (![m, n] i)) ≃ Fin m × Fin n :=
          { toFun := fun a ↦ (a 0, a 1)
            invFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2
            left_inv := fun a ↦ by funext i; fin_cases i <;> rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [← Fintype.sum_prod_type', ← e2.sum_comp]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [e2, Equiv.coe_fn_mk]
        ring
      rw [hbc, tensorOfMatrix_apply]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hx0 : geoRankAssemble (d := 2) (n := ![m, n]) (by decide) (eLin x) z 0 i = x i := by
        simp [geoRankAssemble, eLin, eIdx]
      have hz1 : geoRankAssemble (d := 2) (n := ![m, n]) (by decide) (eLin x) z 1 j =
          z (j.cast hlast.symm) := by
        simp [geoRankAssemble]
      rw [hx0, hz1]
    constructor
    · rintro ⟨x, hx, rfl⟩ z
      rw [heval, hx, zero_dotProduct]
    · intro hy
      refine ⟨eLin.symm y, ?_, eLin.apply_symm_apply y⟩
      funext j
      have hj := hy (fun a ↦ if a = j.cast hlast.symm then (1 : K) else 0)
      rw [← eLin.apply_symm_apply y, heval] at hj
      have hsum : (MK.transpose.mulVec (eLin.symm y) ⬝ᵥ
          fun i : Fin n ↦ if i.cast hlast.symm = j.cast hlast.symm then (1 : K) else 0) =
          MK.transpose.mulVec (eLin.symm y) j := by
        rw [dotProduct, Finset.sum_eq_single j]
        · simp
        · intro i _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      exact hsum ▸ hj
  have hcard : Fintype.card (GeoRankCoord ![m, n]) = m := by
    rw [← Fintype.card_congr eIdx, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker MK.transpose.mulVecLin
  have hdom : Module.finrank K (Fin m → K) = m := Module.finrank_fin_fun K
  have hdim : varietyDim K (geoRankVariety (by decide) (tensorOfMatrix M)) =
      Module.finrank K L := by
    rw [← himg, varietyDim_image_linearEquiv, varietyDim_submodule]
  have hrank_eq : Module.finrank K (LinearMap.range MK.transpose.mulVecLin) = M.rank := by
    change MK.transpose.rank = M.rank
    rw [Matrix.rank_transpose, Matrix.rank_map]
  rw [hrank_eq, hdom] at hrn
  change M.rank + Module.finrank K L = m at hrn
  rw [geometricRank, varietyCodim_eq, hcard]
  change m - varietyDim K (geoRankVariety (by decide) (tensorOfMatrix M)) = M.rank
  rw [hdim]
  omega

end GeometricRankDef

/-! ### Lemma `lem:gr-equiv-fact`: slice-rank characterization of geometric rank -/

section GeometricRankSliceRephrasing

/-- The set of points $x \in K^{n_0}$ where $\mathrm{rank}\, T(x, \cdot, \cdot) = r$. -/
def sliceRankEqSet {K : Type*} [Field K] {n₀ n₁ n₂ : ℕ} (T : DTensor K ![n₀, n₁, n₂]) (r : ℕ) :
    Set (Fin n₀ → K) :=
  {x | (sliceMatrix T x).rank = r}

/-- The affine variety $X_r = \{x \in K^{n_0} : \mathrm{rank}\, T(x, \cdot, \cdot) \le r\}$
(`main.tex:614`). -/
def sliceRankLeSet {K : Type*} [Field K] {n₀ n₁ n₂ : ℕ} (T : DTensor K ![n₀, n₁, n₂]) (r : ℕ) :
    Set (Fin n₀ → K) :=
  {x | (sliceMatrix T x).rank ≤ r}

theorem mem_sliceRankLeSet {K : Type*} [Field K] {n₀ n₁ n₂ : ℕ} {T : DTensor K ![n₀, n₁, n₂]}
    {r : ℕ} {x : Fin n₀ → K} :
    x ∈ sliceRankLeSet T r ↔ (sliceMatrix T x).rank ≤ r := by
  rfl

/-- Entry polynomial of `sliceMatrix T x` at `(j, k)`. -/
private noncomputable def sliceMatrixEntryPoly {K : Type*} [Field K] {n₀ n₁ n₂ : ℕ}
    (T : DTensor K ![n₀, n₁, n₂]) (j : Fin n₁) (k : Fin n₂) : MvPolynomial (Fin n₀) K :=
  ∑ i : Fin n₀, MvPolynomial.C (sliceMatrix T (Pi.single i 1) j k) * MvPolynomial.X i

private lemma eval_sliceMatrixEntryPoly {K : Type*} [Field K] {n₀ n₁ n₂ : ℕ}
    (T : DTensor K ![n₀, n₁, n₂]) (j : Fin n₁) (k : Fin n₂) (x : Fin n₀ → K) :
    MvPolynomial.eval x (sliceMatrixEntryPoly T j k) = sliceMatrix T x j k := by
  classical
  have hx : x = ∑ i : Fin n₀, x i • Pi.single i (1 : K) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [← sliceMatrixLinearMap_apply]
  conv_rhs => rw [hx]
  rw [map_sum]
  simp only [sliceMatrixEntryPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul, sliceMatrixLinearMap_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Minor polynomial $\det(T(x, \cdot, \cdot)_{r, c})$ in `MvPolynomial (Fin n₀) K`. -/
private noncomputable def sliceMinorPoly {K : Type*} [Field K] {n₀ n₁ n₂ p : ℕ}
    (T : DTensor K ![n₀, n₁, n₂]) (r : Fin p ↪ Fin n₁) (c : Fin p ↪ Fin n₂) :
    MvPolynomial (Fin n₀) K :=
  (Matrix.of fun a b : Fin p ↦ sliceMatrixEntryPoly T (r a) (c b)).det

private lemma eval_sliceMinorPoly {K : Type*} [Field K] {n₀ n₁ n₂ p : ℕ}
    (T : DTensor K ![n₀, n₁, n₂]) (r : Fin p ↪ Fin n₁) (c : Fin p ↪ Fin n₂) (x : Fin n₀ → K) :
    MvPolynomial.eval x (sliceMinorPoly T r c) = ((sliceMatrix T x).submatrix r c).det := by
  rw [sliceMinorPoly, RingHom.map_det]
  congr 1
  ext a b
  simp [eval_sliceMatrixEntryPoly]

theorem isAffineVariety_sliceRankLeSet {K : Type*} [Field K] {n₀ n₁ n₂ : ℕ}
    (T : DTensor K ![n₀, n₁, n₂]) (r : ℕ) : IsAffineVariety K (sliceRankLeSet T r) := by
  rw [isAffineVariety_iff_exists_set]
  refine ⟨{q | ∃ (row : Fin (r + 1) ↪ Fin n₁) (col : Fin (r + 1) ↪ Fin n₂),
    q = sliceMinorPoly T row col}, ?_⟩
  ext x
  simp only [sliceRankLeSet, Set.mem_ofPred_eq, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  constructor
  · rintro hx _ ⟨row, col, rfl⟩
    rw [eval_sliceMinorPoly]
    exact hx row col
  · intro hx row col
    rw [← eval_sliceMinorPoly]
    exact hx _ ⟨row, col, rfl⟩

theorem zero_mem_sliceRankLeSet {K : Type*} [Field K] {n₀ n₁ n₂ : ℕ}
    (T : DTensor K ![n₀, n₁, n₂]) (r : ℕ) : (0 : Fin n₀ → K) ∈ sliceRankLeSet T r := by
  change (sliceMatrix T 0).rank ≤ r
  have h0 : sliceMatrix T 0 = 0 := by rw [← sliceMatrixLinearMap_apply]; exact map_zero _
  rw [h0, Matrix.rank_zero]
  exact Nat.zero_le r

/-- The 3-tensor kernel variety written directly on `Fin n₀ ⊕ Fin n₁ → K`:
`{(x, y) | ∀ k, ∑ j, sliceMatrix TK x j k * y j = 0}`. -/
private def kernelVarietyThree {K : Type*} [Field K] {n₀ n₁ n₂ : ℕ}
    (T : DTensor K ![n₀, n₁, n₂]) : Set (Fin n₀ ⊕ Fin n₁ → K) :=
  {z | (sliceMatrix T (z ∘ Sum.inl)).transpose.mulVec (z ∘ Sum.inr) = 0}

private lemma geoRankVariety_three_equiv {F : Type*} [Field F] {n₀ n₁ n₂ : ℕ}
    (T : DTensor F ![n₀, n₁, n₂]) :
    let K := AlgebraicClosure F
    let TK := baseChangeTensor (algebraMap F K) T
    ∃ e : (Fin n₀ ⊕ Fin n₁ → K) ≃ₗ[K] (GeoRankCoord ![n₀, n₁, n₂] → K),
      e '' kernelVarietyThree TK = geoRankVariety (by decide) T := by
  classical
  intro K TK
  let eIdx : (Fin n₀ ⊕ Fin n₁) ≃ GeoRankCoord ![n₀, n₁, n₂] :=
    { toFun := fun p ↦ match p with
        | Sum.inl i => ⟨⟨0, by decide⟩, i⟩
        | Sum.inr j => ⟨⟨1, by decide⟩, j⟩
      invFun := fun ⟨⟨s, hs⟩, j⟩ ↦
        match s, hs, j with
        | ⟨0, _⟩, _, j => Sum.inl j
        | ⟨1, _⟩, _, j => Sum.inr j
        | ⟨k + 2, _⟩, hs, _ => absurd hs (by dsimp only; omega)
      left_inv := fun p ↦ by cases p <;> rfl
      right_inv := fun ⟨⟨s, hs⟩, j⟩ ↦ by
        fin_cases s
        · rfl
        · rfl
        · exact absurd hs (by decide) }
  let eLin : (Fin n₀ ⊕ Fin n₁ → K) ≃ₗ[K] (GeoRankCoord ![n₀, n₁, n₂] → K) :=
    LinearEquiv.funCongrLeft K K eIdx.symm
  refine ⟨eLin, ?_⟩
  ext w
  simp only [Set.mem_image, kernelVarietyThree, geoRankVariety, Set.mem_ofPred_eq]
  have hlast : ![n₀, n₁, n₂] ⟨3 - 1, by decide⟩ = n₂ := rfl
  have heval (z : Fin n₀ ⊕ Fin n₁ → K) (u : Fin (![n₀, n₁, n₂] ⟨3 - 1, by decide⟩) → K) :
      TK (geoRankAssemble (d := 3) (n := ![n₀, n₁, n₂]) (by decide) (eLin z) u) =
        dotProduct ((sliceMatrix TK (z ∘ Sum.inl)).transpose.mulVec (z ∘ Sum.inr))
          (fun k : Fin n₂ ↦ u (k.cast hlast.symm)) := by
    rw [tensor_apply_eq_sliceMatrix]
    have h0 : geoRankAssemble (d := 3) (n := ![n₀, n₁, n₂]) (by decide) (eLin z) u 0 =
        z ∘ Sum.inl := by
      funext i; simp [geoRankAssemble, eLin, eIdx]; rfl
    have h1 : geoRankAssemble (d := 3) (n := ![n₀, n₁, n₂]) (by decide) (eLin z) u 1 =
        z ∘ Sum.inr := by
      funext j; simp [geoRankAssemble, eLin, eIdx]; rfl
    have h2 : geoRankAssemble (d := 3) (n := ![n₀, n₁, n₂]) (by decide) (eLin z) u 2 =
        fun k : Fin n₂ ↦ u (k.cast hlast.symm) := by
      funext k
      simp only [geoRankAssemble, show ¬ ((2 : Fin 3).val < 3 - 1) by decide, ↓reduceDIte]
      rfl
    rw [h0, h1, h2]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  constructor
  · rintro ⟨z, hz, rfl⟩ u
    rw [heval, hz, zero_dotProduct]
  · intro hw
    refine ⟨eLin.symm w, ?_, eLin.apply_symm_apply w⟩
    funext k
    have hk := hw (fun a ↦ if a = k.cast hlast.symm then (1 : K) else 0)
    rw [← eLin.apply_symm_apply w, heval] at hk
    have hsum : ((sliceMatrix TK (eLin.symm w ∘ Sum.inl)).transpose.mulVec
        (eLin.symm w ∘ Sum.inr) ⬝ᵥ
        fun i : Fin n₂ ↦ if i.cast hlast.symm = k.cast hlast.symm then (1 : K) else 0) =
        (sliceMatrix TK (eLin.symm w ∘ Sum.inl)).transpose.mulVec (eLin.symm w ∘ Sum.inr) k := by
      rw [dotProduct, Finset.sum_eq_single k]
      · simp
      · intro i _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    exact hsum ▸ hk

private lemma geometricRank_three_eq_codim_kernel {F : Type*} [Field F] {n₀ n₁ n₂ : ℕ}
    (T : DTensor F ![n₀, n₁, n₂]) :
    let K := AlgebraicClosure F
    let TK := baseChangeTensor (algebraMap F K) T
    geometricRank (by decide) T = varietyCodim K (kernelVarietyThree TK) := by
  intro K TK
  obtain ⟨e, he⟩ := geoRankVariety_three_equiv T
  have hcard : Fintype.card (GeoRankCoord ![n₀, n₁, n₂]) = Fintype.card (Fin n₀ ⊕ Fin n₁) := by
    have hfin := e.finrank_eq
    simpa [Module.finrank_pi_fintype, Module.finrank_self] using hfin.symm
  simp only [geometricRank, varietyCodim_eq, hcard, ← he, varietyDim_image_linearEquiv]
  rfl

private lemma isAffineVariety_kernelVarietyThree {K : Type*} [Field K] {n₀ n₁ n₂ : ℕ}
    (T : DTensor K ![n₀, n₁, n₂]) : IsAffineVariety K (kernelVarietyThree T) := by
  rw [isAffineVariety_iff_exists_set]
  let eqPoly (k : Fin n₂) : MvPolynomial (Fin n₀ ⊕ Fin n₁) K :=
    ∑ j : Fin n₁, MvPolynomial.rename Sum.inl (sliceMatrixEntryPoly T j k) *
      MvPolynomial.X (Sum.inr j)
  refine ⟨Set.range eqPoly, ?_⟩
  ext z
  simp only [kernelVarietyThree, Set.mem_ofPred_eq, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro hz k
    have hk := congrFun hz k
    simp only [eqPoly, map_sum, map_mul, MvPolynomial.eval_rename, eval_sliceMatrixEntryPoly,
      MvPolynomial.eval_X]
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hk
  · intro hz
    funext k
    have hk := hz k
    simp only [eqPoly, map_sum, map_mul, MvPolynomial.eval_rename, eval_sliceMatrixEntryPoly,
      MvPolynomial.eval_X] at hk
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hk

/-- Linear-algebra helper: if a matrix $M \in K^{n_1 \times n_2}$ has rank $\le r$, and an
$r \times r$ submatrix $M_{I, J}$ is invertible, then any vector $y \in K^{n_1}$ satisfying
$y^T M_{*, J} = 0$ (i.e. $y_I = -(M_{I, J}^T)^{-1} M_{I^c, J}^T y_{I^c}$) satisfies $y^T M = 0$. -/
private lemma vecMul_eq_zero_of_submatrix_det_ne_zero {K : Type*} [Field K] {n₁ n₂ r : ℕ}
    (M : Matrix (Fin n₁) (Fin n₂) K) (hM : M.rank ≤ r)
    (row : Fin r ↪ Fin n₁) (col : Fin r ↪ Fin n₂)
    (hdet : (M.submatrix row col).det ≠ 0)
    (y : Fin n₁ → K)
    (hy : ∀ t : Fin r, ∑ j : Fin n₁, M j (col t) * y j = 0) :
    M.transpose.mulVec y = 0 := by
  classical
  -- The `r` columns `col t` are linearly independent and span the entire column space (rank ≤ r).
  have hcol_li : LinearIndependent K (fun t : Fin r ↦ M.col (col t)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsub : (M.submatrix row col).mulVec c = 0 := by
      funext s
      have hs := congrFun hc (row s)
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.col_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hs
    have hinv : IsUnit (M.submatrix row col).det := isUnit_iff_ne_zero.mpr hdet
    have h0 := congrArg (M.submatrix row col)⁻¹.mulVec hsub
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h0
    exact congrFun h0
  have hspan_eq : Submodule.span K (Set.range fun t : Fin r ↦ M.col (col t)) =
      Submodule.span K (Set.range M.col) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact Submodule.subset_span ⟨col t, rfl⟩
    · have h1 : Module.finrank K (Submodule.span K (Set.range fun t : Fin r ↦ M.col (col t))) =
          r := by
        rw [finrank_span_eq_card hcol_li, Fintype.card_fin]
      have h2 : Module.finrank K (Submodule.span K (Set.range M.col)) = M.rank :=
        M.rank_eq_finrank_span_cols.symm
      have hle : r ≤ M.rank := by
        rw [← h1, ← h2]
        exact Submodule.finrank_mono (Submodule.span_mono (by
          rintro _ ⟨t, rfl⟩; exact ⟨col t, rfl⟩))
      omega
  funext k
  have hk_mem : M.col k ∈ Submodule.span K (Set.range fun t : Fin r ↦ M.col (col t)) := by
    rw [hspan_eq]; exact Submodule.subset_span ⟨k, rfl⟩
  change ∑ j : Fin n₁, M j k * y j = 0
  refine Submodule.span_induction
    (p := fun v _ ↦ ∑ j : Fin n₁, v j * y j = 0) ?_ ?_ ?_ ?_ hk_mem
  · rintro _ ⟨t, rfl⟩; exact hy t
  · simp
  · intro u v _ _ hu hv
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu, hv, add_zero]
  · intro c u _ hu
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu, mul_zero]

/-- **Core Cramer-rule upper bound**: if $W \subseteq K^{n_0}$ is an irreducible affine variety
with $\max_{x \in W} \mathrm{rank}\, T(x, \cdot, \cdot) = r$, then
$\dim(\mathrm{kernelVarietyThree}\, T) \ge \dim W + (n_1 - r)$. -/
private lemma varietyDim_add_sub_le_kernelVarietyThree {K : Type*} [Field K] [IsAlgClosed K]
    {n₀ n₁ n₂ r : ℕ} (T : DTensor K ![n₀, n₁, n₂]) {W : Set (Fin n₀ → K)}
    (hW : IsIrreducibleVariety K W) (hW_le : ∀ x ∈ W, (sliceMatrix T x).rank ≤ r)
    {x₀ : Fin n₀ → K} (hx₀W : x₀ ∈ W) (hx₀r : (sliceMatrix T x₀).rank = r) :
    varietyDim K W + (n₁ - r) ≤ varietyDim K (kernelVarietyThree T) := by
  classical
  obtain ⟨row, col, hdet0⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hx₀r.ge
  let dPoly : MvPolynomial (Fin n₀) K := sliceMinorPoly T row col
  let IW := varietyIdeal K W
  have hIW_prime : IW.IsPrime := (isIrreducibleVariety_iff_isPrime hW.1).mp hW
  let A := MvPolynomial (Fin n₀) K ⧸ IW
  have : IsDomain A := Ideal.Quotient.isDomain IW
  have : Algebra.FiniteType K A := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K IW) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let dBar : A := Ideal.Quotient.mk IW dPoly
  have hdBar_ne : dBar ≠ 0 := by
    intro h0
    have hmem : dPoly ∈ IW := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hev := hmem x₀ hx₀W
    rw [MvPolynomial.aeval_eq_eval, eval_sliceMinorPoly] at hev
    exact hdet0 hev
  let B := Localization.Away dBar
  have : IsNoetherianRing B :=
    IsLocalization.isNoetherianRing (Submonoid.powers dBar) B inferInstance
  let FreeIdx := {j : Fin n₁ // j ∉ Set.range row}
  have hcard_free : Fintype.card FreeIdx = n₁ - r := by
    have h1 := Fintype.card_subtype_compl (fun j : Fin n₁ ↦ j ∈ Set.range row)
    have hrg : Fintype.card {j : Fin n₁ // j ∈ Set.range row} = r := by
      change Fintype.card (Set.range row) = r
      rw [Set.card_range_of_injective row.injective, Fintype.card_fin]
    change Fintype.card {j : Fin n₁ // ¬ j ∈ Set.range row} = n₁ - r
    rw [h1, Fintype.card_fin, hrg]
  let R := MvPolynomial FreeIdx B
  let toB : MvPolynomial (Fin n₀) K →ₐ[K] B :=
    (IsScalarTower.toAlgHom K A B).comp (Ideal.Quotient.mkₐ K IW)
  let Mmat : Matrix (Fin r) (Fin r) B :=
    Matrix.of fun a b ↦ toB (sliceMatrixEntryPoly T (row a) (col b))
  have hMdet : Mmat.det = algebraMap A B dBar := by
    have h1 : toB dPoly = Mmat.det := by
      dsimp only [dPoly, sliceMinorPoly]
      change toB.toRingHom (Matrix.of fun a b ↦ sliceMatrixEntryPoly T (row a) (col b)).det = _
      rw [RingHom.map_det]
      congr 1
    exact h1.symm
  let dInv : B := IsLocalization.Away.invSelf dBar
  have hdInv_mul : algebraMap A B dBar * dInv = 1 :=
    IsLocalization.Away.mul_invSelf dBar
  -- Cramer solution in `R = MvPolynomial FreeIdx B` for the `row`-indexed entries of `y`.
  let yImage (j : Fin n₁) : R :=
    if hj : j ∈ Set.range row then
      let t : Fin r := Classical.choose hj;
      -(MvPolynomial.C dInv * ∑ s : Fin r, MvPolynomial.C (Mmat.transpose.adjugate t s) *
        ∑ k : FreeIdx, MvPolynomial.C (toB (sliceMatrixEntryPoly T k.1 (col s))) *
          MvPolynomial.X k)
    else MvPolynomial.X ⟨j, hj⟩
  let ψ : MvPolynomial (Fin n₀ ⊕ Fin n₁) K →ₐ[K] R :=
    MvPolynomial.aeval fun u ↦ match u with
      | Sum.inl i => MvPolynomial.C (toB (MvPolynomial.X i))
      | Sum.inr j => yImage j
  -- Show `varietyIdeal K (kernelVarietyThree T) ≤ RingHom.ker ψ`.
  have hker_ge : varietyIdeal K (kernelVarietyThree T) ≤ RingHom.ker ψ.toRingHom := by
    intro p hp
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    -- Show `ψ p = 0` by checking its evaluation at every `x ∈ W` with `dPoly(x) ≠ 0` and `yFree`.
    have hev_all : ∀ (x : Fin n₀ → K) (hxW : x ∈ W) (hdx : MvPolynomial.eval x dPoly ≠ 0)
        (yF : FreeIdx → K),
        let evA : A →ₐ[K] K := Ideal.Quotient.liftₐ IW (MvPolynomial.aeval x) (fun g hg ↦ hg x hxW)
        let evB : B →+* K := IsLocalization.Away.lift (x := dBar) (g := evA.toRingHom)
          (isUnit_iff_ne_zero.mpr (by
            change MvPolynomial.aeval x dPoly ≠ 0
            rwa [MvPolynomial.aeval_eq_eval]))
        MvPolynomial.eval₂Hom evB yF (ψ p) = 0 := by
      intro x hxW hdx yF evA evB
      have hevB_toB (q : MvPolynomial (Fin n₀) K) : evB (toB q) = MvPolynomial.eval x q := by
        change evB (algebraMap A B (Ideal.Quotient.mk IW q)) = _
        rw [IsLocalization.Away.lift_eq]
        change MvPolynomial.aeval x q = _
        rw [MvPolynomial.aeval_eq_eval]
      let yFull : Fin n₁ → K := fun j ↦ MvPolynomial.eval₂Hom evB yF (yImage j)
      have hψ_eval : ∀ r : MvPolynomial (Fin n₀ ⊕ Fin n₁) K,
          MvPolynomial.eval₂Hom evB yF (ψ r) = MvPolynomial.eval (Sum.elim x yFull) r := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.eval_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
            IsScalarTower.algebraMap_apply K B R, MvPolynomial.algebraMap_eq,
            MvPolynomial.eval₂Hom_C, IsScalarTower.algebraMap_apply K A B,
            IsLocalization.Away.lift_eq]
          exact evA.commutes c
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | mul_X a u ha =>
          rw [map_mul, map_mul, map_mul, ha]
          congr 1
          cases u with
          | inl i =>
            simp only [ψ, MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_X,
              Sum.elim_inl]
            have := hevB_toB (MvPolynomial.X i)
            simpa only [MvPolynomial.eval_X] using this
          | inr j =>
            simp [ψ, yFull]
      rw [hψ_eval p]
      have hz_mem : Sum.elim x yFull ∈ kernelVarietyThree T := by
        change (sliceMatrix T x).transpose.mulVec yFull = 0
        refine vecMul_eq_zero_of_submatrix_det_ne_zero (sliceMatrix T x) (hW_le x hxW) row col
          (by rwa [← eval_sliceMinorPoly]) yFull fun s ↦ ?_
        -- Split `∑ j : Fin n₁` into `j ∈ range row` and `j ∉ range row`.
        let Msub : Matrix (Fin r) (Fin r) K := (sliceMatrix T x).submatrix row col
        have hMsub_eq : Mmat.map evB = Msub := by
          ext a b
          simp [Mmat, Msub, hevB_toB, eval_sliceMatrixEntryPoly]
        have hMsub_det : Msub.det ≠ 0 := by rwa [← eval_sliceMinorPoly]
        have hev_dInv : evB dInv = Msub.det⁻¹ := by
          have h1 : evB (algebraMap A B dBar * dInv) = 1 := by rw [hdInv_mul, map_one]
          rw [map_mul] at h1
          have h2 : evB (algebraMap A B dBar) = Msub.det := by
            rw [← hMdet, RingHom.map_det]
            exact congrArg Matrix.det hMsub_eq
          rw [h2] at h1
          exact mul_left_cancel₀ hMsub_det (by rw [h1, mul_inv_cancel₀ hMsub_det])
        have hy_row (t : Fin r) :
            yFull (row t) = -(Msub.det⁻¹ * ∑ s' : Fin r, Msub.transpose.adjugate t s' *
              ∑ k : FreeIdx, sliceMatrix T x k.1 (col s') * yF k) := by
          have hmem : row t ∈ Set.range row := ⟨t, rfl⟩
          have hch : Classical.choose hmem = t := row.injective (Classical.choose_spec hmem)
          simp only [yFull, yImage, hmem, ↓reduceDIte, hch, map_neg, map_mul, map_sum,
            MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', hev_dInv, hevB_toB,
            eval_sliceMatrixEntryPoly]
          congr 2
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          congr 1
          have hadj : evB (Mmat.transpose.adjugate t s') =
              Msub.transpose.adjugate t s' := by
            have h := congrFun (congrFun (RingHom.map_adjugate evB Mmat.transpose) t) s'
            change evB (Mmat.transpose.adjugate t s') =
              (Mmat.transpose.map evB).adjugate t s' at h
            rw [Matrix.transpose_map, hMsub_eq] at h
            exact h
          exact hadj
        have hy_free (k : FreeIdx) : yFull k.1 = yF k := by
          change MvPolynomial.eval₂Hom evB yF (yImage k.1) = yF k
          dsimp only [yImage]
          split_ifs with h
          · exact absurd h k.2
          · exact MvPolynomial.eval₂Hom_X' _ _ _
        have hsplit : ∑ j : Fin n₁, sliceMatrix T x j (col s) * yFull j =
            (∑ t : Fin r, Msub.transpose s t * yFull (row t)) +
            (∑ k : FreeIdx, sliceMatrix T x k.1 (col s) * yF k) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ Set.range row)]
          congr 1
          · refine Finset.sum_bij (fun j hj ↦ Classical.choose (Finset.mem_filter.mp hj).2)
              ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro j₁ hj₁ j₂ hj₂ heq
              have h1 := Classical.choose_spec (Finset.mem_filter.mp hj₁).2
              have h2 := Classical.choose_spec (Finset.mem_filter.mp hj₂).2
              rw [← h1, ← h2, heq]
            · intro t _
              have hmem : row t ∈ Set.range row := ⟨t, rfl⟩
              refine ⟨row t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, ?_⟩
              exact row.injective (Classical.choose_spec hmem)
            · intro j hj
              have h1 := Classical.choose_spec (Finset.mem_filter.mp hj).2
              simp only [Msub, Matrix.transpose_apply, Matrix.submatrix_apply, h1]
          · symm
            refine Finset.sum_nbij (fun k : FreeIdx ↦ k.1)
              (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
              (fun a _ b _ h ↦ Subtype.ext h)
              (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
              (fun k _ ↦ by rw [hy_free k])
        rw [hsplit]
        simp_rw [hy_row, mul_neg, Finset.sum_neg_distrib]
        have hcancel : ∑ t : Fin r, Msub.transpose s t *
            (Msub.det⁻¹ * ∑ s' : Fin r, Msub.transpose.adjugate t s' *
              ∑ k : FreeIdx, sliceMatrix T x k.1 (col s') * yF k) =
            ∑ k : FreeIdx, sliceMatrix T x k.1 (col s) * yF k := by
          have h1 : ∑ t : Fin r, Msub.transpose s t *
              (Msub.det⁻¹ * ∑ s' : Fin r, Msub.transpose.adjugate t s' *
                ∑ k : FreeIdx, sliceMatrix T x k.1 (col s') * yF k) =
              Msub.det⁻¹ * ∑ s' : Fin r,
                (∑ t : Fin r, Msub.transpose s t * Msub.transpose.adjugate t s') *
                  (∑ k : FreeIdx, sliceMatrix T x k.1 (col s') * yF k) := by
            have hstep : ∀ t : Fin r, Msub.transpose s t *
                (Msub.det⁻¹ * ∑ s' : Fin r, Msub.transpose.adjugate t s' *
                  ∑ k : FreeIdx, sliceMatrix T x k.1 (col s') * yF k) =
                Msub.det⁻¹ * ∑ s' : Fin r,
                  (Msub.transpose s t * Msub.transpose.adjugate t s') *
                    (∑ k : FreeIdx, sliceMatrix T x k.1 (col s') * yF k) := fun t ↦ by
              rw [mul_left_comm, Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun s' _ ↦ by ring
            simp_rw [hstep]
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [Finset.sum_mul]
          rw [h1]
          have hmul_adj : ∀ s' : Fin r,
              ∑ t : Fin r, Msub.transpose s t * Msub.transpose.adjugate t s' =
                if s = s' then Msub.det else 0 := fun s' ↦ by
            have := congrFun (congrFun (Matrix.mul_adjugate Msub.transpose) s) s'
            simpa [Matrix.mul_apply, Matrix.det_transpose, Matrix.one_apply, smul_eq_mul, mul_ite,
              mul_one, mul_zero] using this
          simp only [hmul_adj, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            ← mul_assoc, inv_mul_cancel₀ hMsub_det, one_mul]
        rw [hcancel, neg_add_cancel]
      have h0 := hp (Sum.elim x yFull) hz_mem
      rwa [MvPolynomial.aeval_eq_eval] at h0
    -- Deduce every coefficient of `ψ p : MvPolynomial FreeIdx B` is `0`.
    ext α
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    let bcoeff : B := (ψ p).coeff α
    obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj (Submonoid.powers dBar) bcoeff
    obtain ⟨m, hm⟩ := s.2
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    -- For every `x ∈ W` with `dPoly(x) ≠ 0`, `q(x) = 0`, so `q * dPoly ∈ IW`, hence `q ∈ IW`.
    have hq_mem : q ∈ IW := by
      have hqd : q * dPoly ∈ IW := by
        intro x hxW
        rw [MvPolynomial.aeval_eq_eval, map_mul]
        by_cases hdx : MvPolynomial.eval x dPoly = 0
        · rw [hdx, mul_zero]
        · refine mul_eq_zero.mpr (Or.inl ?_)
          let evA : A →ₐ[K] K :=
            Ideal.Quotient.liftₐ IW (MvPolynomial.aeval x) (fun g hg ↦ hg x hxW)
          let evB : B →+* K := IsLocalization.Away.lift (x := dBar) (g := evA.toRingHom)
            (isUnit_iff_ne_zero.mpr (by
              change MvPolynomial.aeval x dPoly ≠ 0
              rwa [MvPolynomial.aeval_eq_eval]))
          have hpoly0 : MvPolynomial.map evB (ψ p) = 0 := by
            apply MvPolynomial.funext
            intro yF
            rw [map_zero, MvPolynomial.eval_map]
            exact hev_all x hxW hdx yF
          have hcoeff0 : evB bcoeff = 0 := by
            have := congrArg (fun f : MvPolynomial FreeIdx K ↦ f.coeff α) hpoly0
            simpa only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
              bcoeff] using this
          have hmul0 := congrArg evB ha
          dsimp only at hmul0
          rw [map_mul, hcoeff0, zero_mul] at hmul0
          have hev_a : evB (algebraMap A B (Ideal.Quotient.mk IW q)) = MvPolynomial.eval x q := by
            rw [IsLocalization.Away.lift_eq]
            change MvPolynomial.aeval x q = _
            rw [MvPolynomial.aeval_eq_eval]
          rw [hev_a] at hmul0
          exact hmul0.symm
      exact (hIW_prime.mem_or_mem hqd).resolve_right fun hd ↦
        hdBar_ne (Ideal.Quotient.eq_zero_iff_mem.mpr hd)
    have ha0 : Ideal.Quotient.mk IW q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq_mem
    dsimp only at ha
    rw [ha0, map_zero] at ha
    have hs_unit : IsUnit (algebraMap A B s.1) := IsLocalization.map_units B s
    exact hs_unit.mul_left_eq_zero.mp ha
  -- Step 2: `Localization.Away (ψ (rename inl dPoly))` of `Im(ψ)` is isomorphic to `R`.
  let Q := RingHom.ker ψ.toRingHom
  let C := MvPolynomial (Fin n₀ ⊕ Fin n₁) K ⧸ Q
  let dC : C := Ideal.Quotient.mk Q (MvPolynomial.rename Sum.inl dPoly)
  let eIm : C →ₐ[K] R := Ideal.Quotient.liftₐ Q ψ fun g hg ↦ hg
  have heIm_inj : Function.Injective eIm := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hc
  have hren (q : MvPolynomial (Fin n₀) K) :
      ψ (MvPolynomial.rename Sum.inl q) = MvPolynomial.C (toB q) := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.rename_C]
      change ψ (algebraMap K _ c) = MvPolynomial.C (toB (algebraMap K _ c))
      rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply K B R,
        MvPolynomial.algebraMap_eq]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, map_mul, ha]
      simp [ψ]
  have hdC_img : eIm dC = MvPolynomial.C (algebraMap A B dBar) := hren dPoly
  have : IsDomain B :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hdBar_ne)
  have hdC_ne : dC ≠ 0 := by
    intro h0
    have h1 := congrArg eIm h0
    rw [map_zero, hdC_img] at h1
    have h2 := MvPolynomial.C_injective FreeIdx B (h1.trans (map_zero _).symm)
    have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hdBar_ne
    exact hdBar_ne (IsLocalization.injective B hle (h2.trans (map_zero _).symm))
  have : IsDomain C := by
    have _ : Q.IsPrime := RingHom.ker_isPrime ψ.toRingHom
    exact Ideal.Quotient.isDomain Q
  have : Algebra.FiniteType K C := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K Q) Ideal.Quotient.mk_surjective
  let _ : Algebra C R := eIm.toRingHom.toAlgebra
  have : IsLocalization.Away dC R := by
    have hdC_unit : IsUnit (eIm dC) := isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C dInv, by
      rw [hdC_img, ← map_mul, hdInv_mul, map_one]⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (eIm (dC ^ k))
      rw [map_pow]
      exact hdC_unit.pow k
    · intro r
      -- Write `r : MvPolynomial FreeIdx B` as `eIm c / dBar^k` for some `c : C`.
      induction r using MvPolynomial.induction_on with
      | C b =>
        obtain ⟨⟨a, ⟨s, k, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers dBar) b
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
        refine ⟨⟨Ideal.Quotient.mk Q (MvPolynomial.rename Sum.inl q), ⟨dC ^ k, k, rfl⟩⟩, ?_⟩
        change MvPolynomial.C b * eIm (dC ^ k) =
          eIm (Ideal.Quotient.mk Q (MvPolynomial.rename Sum.inl q))
        dsimp only at ha
        rw [map_pow, hdC_img, ← map_pow, ← map_mul, ← map_pow, ha]
        exact (hren q).symm
      | add r₁ r₂ hr₁ hr₂ =>
        obtain ⟨⟨c₁, ⟨s₁, k₁, rfl⟩⟩, h₁⟩ := hr₁
        obtain ⟨⟨c₂, ⟨s₂, k₂, rfl⟩⟩, h₂⟩ := hr₂
        refine ⟨⟨c₁ * dC ^ k₂ + c₂ * dC ^ k₁, ⟨dC ^ (k₁ + k₂), k₁ + k₂, rfl⟩⟩, ?_⟩
        change (r₁ + r₂) * eIm (dC ^ (k₁ + k₂)) = eIm (c₁ * dC ^ k₂ + c₂ * dC ^ k₁)
        rw [pow_add, map_mul, map_add, map_mul, map_mul, add_mul]
        change r₁ * (eIm (dC ^ k₁) * eIm (dC ^ k₂)) + r₂ * (eIm (dC ^ k₁) * eIm (dC ^ k₂)) = _
        have h₁' : r₁ * eIm (dC ^ k₁) = eIm c₁ := h₁
        have h₂' : r₂ * eIm (dC ^ k₂) = eIm c₂ := h₂
        rw [← mul_assoc, h₁', mul_comm (eIm (dC ^ k₁)) (eIm (dC ^ k₂)), ← mul_assoc, h₂']
      | mul_X r₁ j hr₁ =>
        obtain ⟨⟨c₁, ⟨s₁, k₁, rfl⟩⟩, h₁⟩ := hr₁
        refine ⟨⟨c₁ * Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inr j.1)), ⟨dC ^ k₁, k₁, rfl⟩⟩, ?_⟩
        change (r₁ * MvPolynomial.X j) * eIm (dC ^ k₁) =
          eIm (c₁ * Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inr j.1)))
        have hX : eIm (Ideal.Quotient.mk Q (MvPolynomial.X (Sum.inr j.1))) = MvPolynomial.X j := by
          change ψ (MvPolynomial.X (Sum.inr j.1)) = MvPolynomial.X j
          simp only [ψ, MvPolynomial.aeval_X]
          dsimp only [yImage]
          split_ifs with h
          · exact absurd h j.2
          · rfl
        rw [map_mul, hX]
        have h₁' : r₁ * eIm (dC ^ k₁) = eIm c₁ := h₁
        rw [mul_right_comm, h₁']
    · intro c₁ c₂ hc
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_one, one_mul]
      exact heIm_inj hc
  -- Step 3: Compare Krull dimensions!
  have hdim_C : ringKrullDim C = ringKrullDim A + (n₁ - r : ℕ) := by
    rw [← TauCeti.ringKrullDim_localization_away K hdC_ne R,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      TauCeti.ringKrullDim_localization_away K hdBar_ne B, Nat.card_eq_fintype_card, hcard_free]
  have hker_surj : Function.Surjective
      (Ideal.Quotient.factor hker_ge :
        MvPolynomial (Fin n₀ ⊕ Fin n₁) K ⧸ varietyIdeal K (kernelVarietyThree T) →+* C) :=
    Ideal.Quotient.factor_surjective hker_ge
  have hle := ringKrullDim_le_of_surjective _ hker_surj
  have hkne : (kernelVarietyThree T).Nonempty :=
    ⟨0, by simp [kernelVarietyThree, show sliceMatrix T 0 = 0 by
      rw [← sliceMatrixLinearMap_apply]; exact map_zero _]⟩
  rw [hdim_C, ← varietyDim_cast_eq_ringKrullDim hW.1 hW.2.1,
    ← varietyDim_cast_eq_ringKrullDim (isAffineVariety_kernelVarietyThree T) hkne] at hle
  have hle' : ((varietyDim K W + (n₁ - r) : ℕ) : ℕ∞) ≤
      ((varietyDim K (kernelVarietyThree T) : ℕ) : ℕ∞) := by
    rw [← WithBot.coe_le_coe]
    simpa only [Nat.cast_add, WithBot.coe_add, WithBot.coe_natCast] using hle
  exact Nat.cast_le.mp hle'

/-- **Core Cramer-rule lower bound**: for any irreducible component $Z' \subseteq
\mathrm{kernelVarietyThree}\, T$, letting $r = \max_{(x, y) \in Z'} \mathrm{rank}\,
T(x,\cdot,\cdot)$ and $W = \overline{\pi_0(Z')}$, we have $W \subseteq \overline{U_r}$,
$U_r \neq \emptyset$, and $\dim Z' \le \dim W + (n_1 - r)$. -/
private lemma varietyDim_irred_kernel_le {K : Type*} [Field K] [IsAlgClosed K]
    {n₀ n₁ n₂ : ℕ} (T : DTensor K ![n₀, n₁, n₂]) {Z' : Set (Fin n₀ ⊕ Fin n₁ → K)}
    (hZ' : IsIrreducibleVariety K Z') (hZ'sub : Z' ⊆ kernelVarietyThree T) :
    ∃ r : ℕ, (sliceRankEqSet T r).Nonempty ∧
      varietyDim K Z' ≤ varietyDim K (zariskiClosure K (sliceRankEqSet T r)) + (n₁ - r) := by
  classical
  -- Pick `r = max_{(x, y) ∈ Z'} rank (sliceMatrix T x)`.
  let ranks : Finset ℕ := (Finset.range (n₁ + 1)).filter fun r ↦
    ∃ z ∈ Z', (sliceMatrix T (z ∘ Sum.inl)).rank = r
  have hranks_ne : ranks.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hZ'.2.1
    refine ⟨(sliceMatrix T (z₀ ∘ Sum.inl)).rank, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      z₀, hz₀, rfl⟩⟩
    exact Nat.lt_succ_of_le (by
      simpa [Fintype.card_fin] using (sliceMatrix T (z₀ ∘ Sum.inl)).rank_le_card_height)
  let r := ranks.max' hranks_ne
  obtain ⟨z₀, hz₀Z', hz₀r⟩ := (Finset.mem_filter.mp (Finset.max'_mem ranks hranks_ne)).2
  have hZ'_le : ∀ z ∈ Z', (sliceMatrix T (z ∘ Sum.inl)).rank ≤ r := fun z hz ↦ by
    have hmem : (sliceMatrix T (z ∘ Sum.inl)).rank ∈ ranks :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa [Fintype.card_fin] using (sliceMatrix T (z ∘ Sum.inl)).rank_le_card_height)),
        z, hz, rfl⟩
    exact Finset.le_max' ranks _ hmem
  let x₀ : Fin n₀ → K := z₀ ∘ Sum.inl
  have hx₀_Ur : x₀ ∈ sliceRankEqSet T r := hz₀r
  -- Let `W := zariskiClosure K ((· ∘ Sum.inl) '' Z')`.
  let W : Set (Fin n₀ → K) := zariskiClosure K ((fun z : Fin n₀ ⊕ Fin n₁ → K ↦ z ∘ Sum.inl) '' Z')
  have hIW_eq : varietyIdeal K W =
      (varietyIdeal K Z').comap (MvPolynomial.rename Sum.inl).toRingHom := by
    rw [varietyIdeal_zariskiClosure]
    ext q
    simp only [MvPolynomial.mem_vanishingIdeal_iff, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      MvPolynomial.aeval_eq_eval, MvPolynomial.eval_rename]
  have hIZ'_prime : (varietyIdeal K Z').IsPrime := (isIrreducibleVariety_iff_isPrime hZ'.1).mp hZ'
  have hIW_prime : (varietyIdeal K W).IsPrime := by
    rw [hIW_eq]; exact Ideal.IsPrime.comap _
  have hW_irr : IsIrreducibleVariety K W :=
    (isIrreducibleVariety_iff_isPrime (isAffineVariety_zariskiClosure _)).mpr hIW_prime
  have hW_sub_Xr : W ⊆ sliceRankLeSet T r := by
    refine zariskiClosure_minimal ?_ (isAffineVariety_sliceRankLeSet T r)
    rintro _ ⟨z, hz, rfl⟩
    exact hZ'_le z hz
  -- Pick a nonzero `r × r` minor `dPoly` at `x₀ ∈ W`.
  obtain ⟨row, col, hdet0⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hz₀r.ge
  let dPoly : MvPolynomial (Fin n₀) K := sliceMinorPoly T row col
  have hx₀W : x₀ ∈ W := subset_zariskiClosure _ ⟨z₀, hz₀Z', rfl⟩
  have hd_not_W : dPoly ∉ varietyIdeal K W := fun hd ↦ by
    have h0 := hd x₀ hx₀W
    rw [MvPolynomial.aeval_eq_eval, eval_sliceMinorPoly] at h0
    exact hdet0 h0
  -- Show `W ⊆ zariskiClosure K (sliceRankEqSet T r)`!
  have hW_sub_Ur : W ⊆ zariskiClosure K (sliceRankEqSet T r) := by
    rw [isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hW_irr.1,
      isAffineVariety_iff_zeroLocus_vanishingIdeal.mp (isAffineVariety_zariskiClosure _)]
    refine MvPolynomial.zeroLocus_anti_mono fun f hf ↦ ?_
    rw [varietyIdeal_zariskiClosure] at hf
    have hfd : f * dPoly ∈ varietyIdeal K W := by
      intro x hxW
      rw [MvPolynomial.aeval_eq_eval, map_mul]
      by_cases hdx : MvPolynomial.eval x dPoly = 0
      · rw [hdx, mul_zero]
      · refine mul_eq_zero.mpr (Or.inl ?_)
        have hge : r ≤ (sliceMatrix T x).rank :=
          Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨row, col, by
            rwa [← eval_sliceMinorPoly]⟩
        have hle : (sliceMatrix T x).rank ≤ r := hW_sub_Xr hxW
        have hxUr : x ∈ sliceRankEqSet T r := le_antisymm hle hge
        have := hf x hxUr
        rwa [MvPolynomial.aeval_eq_eval] at this
    exact (hIW_prime.mem_or_mem hfd).resolve_right hd_not_W
  -- Surject `B[FreeIdx]` onto `(K[x, y] / I(Z'))[1 / dPoly]` via Cramer's rule!
  let IW := varietyIdeal K W
  let IZ := varietyIdeal K Z'
  let A := MvPolynomial (Fin n₀) K ⧸ IW
  let C := MvPolynomial (Fin n₀ ⊕ Fin n₁) K ⧸ IZ
  have : IsDomain A := Ideal.Quotient.isDomain IW
  have : IsDomain C := Ideal.Quotient.isDomain IZ
  have : Algebra.FiniteType K A := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K IW) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType K C := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K IZ) Ideal.Quotient.mk_surjective
  let dBar : A := Ideal.Quotient.mk IW dPoly
  let dC : C := Ideal.Quotient.mk IZ (MvPolynomial.rename Sum.inl dPoly)
  have hdBar_ne : dBar ≠ 0 := fun h0 ↦ hd_not_W (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hdC_ne : dC ≠ 0 := fun h0 ↦ by
    have hmem : MvPolynomial.rename Sum.inl dPoly ∈ IZ := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hmemW : dPoly ∈ IW := by change dPoly ∈ varietyIdeal K W; rw [hIW_eq]; exact hmem
    exact hd_not_W hmemW
  let B := Localization.Away dBar
  let C_loc := Localization.Away dC
  have : IsNoetherianRing B :=
    IsLocalization.isNoetherianRing (Submonoid.powers dBar) B
      (Algebra.FiniteType.isNoetherianRing K A)
  let FreeIdx := {j : Fin n₁ // j ∉ Set.range row}
  have hcard_free : Fintype.card FreeIdx = n₁ - r := by
    have h1 := Fintype.card_subtype_compl (fun j : Fin n₁ ↦ j ∈ Set.range row)
    have hrg : Fintype.card {j : Fin n₁ // j ∈ Set.range row} = r := by
      change Fintype.card (Set.range row) = r
      rw [Set.card_range_of_injective row.injective, Fintype.card_fin]
    change Fintype.card {j : Fin n₁ // ¬ j ∈ Set.range row} = n₁ - r
    rw [h1, Fintype.card_fin, hrg]
  -- Map `A → C → C_loc` sends `dBar` to the unit `algebraMap C C_loc dC`, extending to `B → C_loc`.
  let fAC : A →+* C := Ideal.Quotient.lift IW
    ((Ideal.Quotient.mk IZ).comp (MvPolynomial.rename Sum.inl).toRingHom)
    fun q hq ↦ by
      change q ∈ varietyIdeal K W at hq
      rw [hIW_eq] at hq
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  have hfAC_mk (q : MvPolynomial (Fin n₀) K) :
      fAC (Ideal.Quotient.mk IW q) = Ideal.Quotient.mk IZ (MvPolynomial.rename Sum.inl q) := rfl
  let fAC_loc : A →+* C_loc := (algebraMap C C_loc).comp fAC
  have hd_unit : IsUnit (fAC_loc dBar) := by
    change IsUnit (algebraMap C C_loc dC)
    exact IsLocalization.Away.algebraMap_isUnit dC
  let fBC : B →+* C_loc := IsLocalization.Away.lift (x := dBar) (g := fAC_loc) hd_unit
  let θ : MvPolynomial FreeIdx B →+* C_loc :=
    MvPolynomial.eval₂Hom fBC fun k : FreeIdx ↦
      algebraMap C C_loc (Ideal.Quotient.mk IZ (MvPolynomial.X (Sum.inr k.1)))
  -- Prove `θ` is surjective: every generator `X (inl i)`, `X (inr j)`, and `dC⁻¹` is in range.
  have hθ_surj : Function.Surjective θ := by
    have hren_mem (q : MvPolynomial (Fin n₀) K) :
        algebraMap C C_loc (Ideal.Quotient.mk IZ (MvPolynomial.rename Sum.inl q)) ∈
          Set.range θ := by
      refine ⟨MvPolynomial.C (algebraMap A B (Ideal.Quotient.mk IW q)), ?_⟩
      simp only [θ, MvPolynomial.eval₂Hom_C, fBC, IsLocalization.Away.lift_eq, fAC_loc,
        RingHom.comp_apply, hfAC_mk]
    have hinl_mem (i : Fin n₀) :
        algebraMap C C_loc (Ideal.Quotient.mk IZ (MvPolynomial.X (Sum.inl i))) ∈
          Set.range θ := by
      simpa only [MvPolynomial.rename_X] using hren_mem (MvPolynomial.X i)
    have hfree_mem (k : FreeIdx) :
        algebraMap C C_loc (Ideal.Quotient.mk IZ (MvPolynomial.X (Sum.inr k.1))) ∈
          Set.range θ :=
      ⟨MvPolynomial.X k, by simp [θ]⟩
    have hdInv_mem : IsLocalization.Away.invSelf dC ∈ Set.range θ := by
      refine ⟨MvPolynomial.C (IsLocalization.Away.invSelf dBar), ?_⟩
      simp only [θ, MvPolynomial.eval₂Hom_C]
      have h1 : algebraMap C C_loc dC * fBC (IsLocalization.Away.invSelf dBar) = 1 := by
        have h2 : fBC (algebraMap A B dBar * IsLocalization.Away.invSelf dBar) = 1 := by
          rw [IsLocalization.Away.mul_invSelf, map_one]
        rw [map_mul] at h2
        simpa [fBC, fAC_loc, dBar, dC, hfAC_mk] using h2
      exact (IsLocalization.Away.algebraMap_isUnit dC).mul_left_cancel
        (h1.trans (IsLocalization.Away.mul_invSelf dC).symm)
    -- Cramer's rule identity in `C_loc`: for every `t : Fin r`, `X (inr (row t))` is in `range θ`.
    have hrow_mem (t : Fin r) :
        algebraMap C C_loc (Ideal.Quotient.mk IZ (MvPolynomial.X (Sum.inr (row t)))) ∈
          Set.range θ := by
      let Mpoly : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n₀) K) :=
        Matrix.of fun a b ↦ sliceMatrixEntryPoly T (row a) (col b)
      let relPoly : MvPolynomial (Fin n₀ ⊕ Fin n₁) K :=
        MvPolynomial.rename Sum.inl dPoly * MvPolynomial.X (Sum.inr (row t)) +
        ∑ s : Fin r, MvPolynomial.rename Sum.inl (Mpoly.transpose.adjugate t s) *
          ∑ k : FreeIdx, MvPolynomial.rename Sum.inl (sliceMatrixEntryPoly T k.1 (col s)) *
            MvPolynomial.X (Sum.inr k.1)
      have hrel_IZ : relPoly ∈ IZ := by
        intro z hz
        rw [MvPolynomial.aeval_eq_eval]
        have hker_z : (sliceMatrix T (z ∘ Sum.inl)).transpose.mulVec (z ∘ Sum.inr) = 0 :=
          hZ'sub hz
        let Msub : Matrix (Fin r) (Fin r) K := (sliceMatrix T (z ∘ Sum.inl)).submatrix row col
        have hMsub_eq : Mpoly.map (MvPolynomial.eval (z ∘ Sum.inl)) = Msub := by
          ext a b; simp [Mpoly, Msub, eval_sliceMatrixEntryPoly]
        have hrow_sum (s : Fin r) :
            ∑ t' : Fin r, Msub.transpose s t' * z (Sum.inr (row t')) +
            ∑ k : FreeIdx, sliceMatrix T (z ∘ Sum.inl) k.1 (col s) * z (Sum.inr k.1) = 0 := by
          have hs := congrFun hker_z (col s)
          have hsplit : ∑ j : Fin n₁, sliceMatrix T (z ∘ Sum.inl) j (col s) * z (Sum.inr j) =
              (∑ t' : Fin r, Msub.transpose s t' * z (Sum.inr (row t'))) +
              (∑ k : FreeIdx, sliceMatrix T (z ∘ Sum.inl) k.1 (col s) * z (Sum.inr k.1)) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ Set.range row)]
            congr 1
            · refine Finset.sum_bij (fun j hj ↦ Classical.choose (Finset.mem_filter.mp hj).2)
                ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro j₁ hj₁ j₂ hj₂ heq
                have h1 := Classical.choose_spec (Finset.mem_filter.mp hj₁).2
                have h2 := Classical.choose_spec (Finset.mem_filter.mp hj₂).2
                rw [← h1, ← h2, heq]
              · intro t' _
                have hmem : row t' ∈ Set.range row := ⟨t', rfl⟩
                refine ⟨row t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, ?_⟩
                exact row.injective (Classical.choose_spec hmem)
              · intro j hj
                have h1 := Classical.choose_spec (Finset.mem_filter.mp hj).2
                simp only [Msub, Matrix.transpose_apply, Matrix.submatrix_apply, h1]
            · symm
              refine Finset.sum_nbij (fun k : FreeIdx ↦ k.1)
                (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
                (fun a _ b _ h ↦ Subtype.ext h)
                (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ ↦ rfl)
          rw [← hsplit]
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hs
        simp only [relPoly, dPoly, map_add, map_mul, map_sum, MvPolynomial.eval_rename,
          eval_sliceMinorPoly, eval_sliceMatrixEntryPoly, MvPolynomial.eval_X]
        have hadj (s : Fin r) : MvPolynomial.eval (z ∘ Sum.inl) (Mpoly.transpose.adjugate t s) =
            Msub.transpose.adjugate t s := by
          have h := congrFun (congrFun
            (RingHom.map_adjugate (MvPolynomial.eval (z ∘ Sum.inl)) Mpoly.transpose) t) s
          change MvPolynomial.eval (z ∘ Sum.inl) (Mpoly.transpose.adjugate t s) =
            (Mpoly.transpose.map (MvPolynomial.eval (z ∘ Sum.inl))).adjugate t s at h
          rw [Matrix.transpose_map, hMsub_eq] at h
          exact h
        simp_rw [hadj]
        have hstep : ∑ s : Fin r, Msub.transpose.adjugate t s *
            ∑ k : FreeIdx, sliceMatrix T (z ∘ Sum.inl) k.1 (col s) * z (Sum.inr k.1) =
            -(∑ s : Fin r, Msub.transpose.adjugate t s *
              ∑ t' : Fin r, Msub.transpose s t' * z (Sum.inr (row t'))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← mul_neg]
          congr 1
          exact eq_neg_of_add_eq_zero_right (hrow_sum s)
        rw [hstep]
        have hswap : ∑ s : Fin r, Msub.transpose.adjugate t s *
            ∑ t' : Fin r, Msub.transpose s t' * z (Sum.inr (row t')) =
            Msub.det * z (Sum.inr (row t)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have hinner (t' : Fin r) :
              ∑ s : Fin r, Msub.transpose.adjugate t s *
                  (Msub.transpose s t' * z (Sum.inr (row t'))) =
                (if t = t' then Msub.det else 0) * z (Sum.inr (row t')) := by
            have h1 : ∑ s : Fin r, Msub.transpose.adjugate t s *
                  (Msub.transpose s t' * z (Sum.inr (row t'))) =
                (∑ s : Fin r, Msub.transpose.adjugate t s * Msub.transpose s t') *
                  z (Sum.inr (row t')) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [h1]
            congr 1
            have := congrFun (congrFun (Matrix.adjugate_mul Msub.transpose) t) t'
            simpa [Matrix.mul_apply, Matrix.det_transpose, Matrix.one_apply, smul_eq_mul, mul_ite,
              mul_one, mul_zero] using this
          simp only [hinner, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hswap, add_neg_cancel]
      -- Now in `C_loc`, `dC * Y_{row t} = -(sum of elements in range θ)`, multiply by `dC⁻¹`!
      have hrel0 : algebraMap C C_loc (Ideal.Quotient.mk IZ relPoly) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hrel_IZ, map_zero]
      have hsum_mem : algebraMap C C_loc (Ideal.Quotient.mk IZ
          (∑ s : Fin r, MvPolynomial.rename Sum.inl (Mpoly.transpose.adjugate t s) *
            ∑ k : FreeIdx, MvPolynomial.rename Sum.inl (sliceMatrixEntryPoly T k.1 (col s)) *
              MvPolynomial.X (Sum.inr k.1))) ∈ Set.range θ := by
        rw [map_sum, map_sum]
        have hsub : ∀ x ∈ (Set.range θ : Set C_loc), ∀ y ∈ (Set.range θ : Set C_loc),
            x + y ∈ Set.range θ := fun x ⟨a, ha⟩ y ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb]⟩
        have hmul : ∀ x ∈ (Set.range θ : Set C_loc), ∀ y ∈ (Set.range θ : Set C_loc),
            x * y ∈ Set.range θ := fun x ⟨a, ha⟩ y ⟨b, hb⟩ ↦ ⟨a * b, by rw [map_mul, ha, hb]⟩
        have hsum_range {ι : Type} (s : Finset ι) (g : ι → C_loc)
            (hg : ∀ i ∈ s, g i ∈ Set.range θ) : ∑ i ∈ s, g i ∈ Set.range θ := by
          induction s using Finset.induction with
          | empty => exact ⟨0, map_zero _⟩
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi]
            exact hsub _ (hg i (Finset.mem_insert_self _ _)) _
              (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
        refine hsum_range Finset.univ _ fun s _ ↦ ?_
        rw [map_mul, map_mul, map_sum, map_sum]
        refine hmul _ (hren_mem _) _ (hsum_range Finset.univ _ fun k _ ↦ ?_)
        rw [map_mul, map_mul]
        exact hmul _ (hren_mem _) _ (hfree_mem k)
      have hmul_eq : algebraMap C C_loc dC *
          algebraMap C C_loc (Ideal.Quotient.mk IZ (MvPolynomial.X (Sum.inr (row t)))) =
          -(algebraMap C C_loc (Ideal.Quotient.mk IZ
            (∑ s : Fin r, MvPolynomial.rename Sum.inl (Mpoly.transpose.adjugate t s) *
              ∑ k : FreeIdx, MvPolynomial.rename Sum.inl (sliceMatrixEntryPoly T k.1 (col s)) *
                MvPolynomial.X (Sum.inr k.1)))) := by
        apply eq_neg_of_add_eq_zero_left
        simpa [relPoly, dC, map_add, map_mul] using hrel0
      obtain ⟨r₁, hr₁⟩ := hdInv_mem
      obtain ⟨r₂, hr₂⟩ := hsum_mem
      refine ⟨-(r₁ * r₂), ?_⟩
      rw [map_neg, map_mul, hr₁, hr₂, ← mul_neg, ← hmul_eq, ← mul_assoc,
        mul_comm _ (algebraMap C C_loc dC), IsLocalization.Away.mul_invSelf, one_mul]
    have hpoly_mem (p : MvPolynomial (Fin n₀ ⊕ Fin n₁) K) :
        algebraMap C C_loc (Ideal.Quotient.mk IZ p) ∈ Set.range θ := by
      induction p using MvPolynomial.induction_on with
      | C c =>
        simpa only [MvPolynomial.rename_C] using hren_mem (MvPolynomial.C c)
      | add a b ha hb =>
        obtain ⟨r₁, hr₁⟩ := ha
        obtain ⟨r₂, hr₂⟩ := hb
        exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂, map_add, map_add]⟩
      | mul_X a u ha =>
        obtain ⟨r₁, hr₁⟩ := ha
        have hu : algebraMap C C_loc (Ideal.Quotient.mk IZ (MvPolynomial.X u)) ∈ Set.range θ := by
          cases u with
          | inl i => exact hinl_mem i
          | inr j =>
            by_cases hj : j ∈ Set.range row
            · obtain ⟨t, rfl⟩ := hj; exact hrow_mem t
            · exact hfree_mem ⟨j, hj⟩
        obtain ⟨r₂, hr₂⟩ := hu
        exact ⟨r₁ * r₂, by rw [map_mul, hr₁, hr₂, map_mul, map_mul]⟩
    intro z
    obtain ⟨⟨c, ⟨s, k, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers dC) z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨r₁, hr₁⟩ := hpoly_mem p
    obtain ⟨r₂, hr₂⟩ := hdInv_mem
    refine ⟨r₁ * r₂ ^ k, ?_⟩
    rw [map_mul, map_pow, hr₁, hr₂]
    have hmul : z * algebraMap C C_loc (dC ^ k) = algebraMap C C_loc (Ideal.Quotient.mk IZ p) := hc
    rw [← hmul, map_pow, mul_assoc, ← mul_pow,
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  -- Compare Krull dimensions!
  have hle : ringKrullDim C ≤ ringKrullDim A + (n₁ - r : ℕ) := by
    calc ringKrullDim C
        = ringKrullDim C_loc := (TauCeti.ringKrullDim_localization_away K hdC_ne C_loc).symm
      _ ≤ ringKrullDim (MvPolynomial FreeIdx B) := ringKrullDim_le_of_surjective θ hθ_surj
      _ = ringKrullDim B + Fintype.card FreeIdx := by
          rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_eq_fintype_card]
      _ = ringKrullDim A + (n₁ - r : ℕ) := by
          rw [TauCeti.ringKrullDim_localization_away K hdBar_ne B, hcard_free]
  rw [← varietyDim_cast_eq_ringKrullDim hZ'.1 hZ'.2.1,
    ← varietyDim_cast_eq_ringKrullDim hW_irr.1 hW_irr.2.1] at hle
  have hle' : ((varietyDim K Z' : ℕ) : ℕ∞) ≤ ((varietyDim K W + (n₁ - r) : ℕ) : ℕ∞) := by
    rw [← WithBot.coe_le_coe]
    simpa only [Nat.cast_add, WithBot.coe_add, WithBot.coe_natCast] using hle
  have hdim_le : varietyDim K Z' ≤ varietyDim K W + (n₁ - r) := Nat.cast_le.mp hle'
  refine ⟨r, ⟨x₀, hx₀_Ur⟩, hdim_le.trans (Nat.add_le_add_right ?_ _)⟩
  exact varietyDim_mono hW_irr.1 (isAffineVariety_zariskiClosure _) hW_sub_Ur

/-- **Lemma `lem:gr-equiv-fact` (`main.tex:601-609`, [KMZ20, Theorem 3.1])**: for any $3$-tensor
$T$ over any field $F$,
$\mathrm{GR}(T) = \min_r \{r + \mathrm{codim}(\overline{\{x :
\mathrm{rank}\, T(x, \cdot, \cdot) = r\}})\}$. -/
theorem geometricRank_eq_sInf_sliceRank {F : Type*} [Field F] {n₀ n₁ n₂ : ℕ}
    (T : DTensor F ![n₀, n₁, n₂]) :
    let K := AlgebraicClosure F
    let TK := baseChangeTensor (algebraMap F K) T
    (∀ r : ℕ, (sliceRankEqSet TK r).Nonempty →
      geometricRank (by decide) T ≤
        r + varietyCodim K (zariskiClosure K (sliceRankEqSet TK r))) ∧
    (∃ r : ℕ, (sliceRankEqSet TK r).Nonempty ∧
      geometricRank (by decide) T =
        r + varietyCodim K (zariskiClosure K (sliceRankEqSet TK r))) := by
  classical
  intro K TK
  have hupper : ∀ r : ℕ, (sliceRankEqSet TK r).Nonempty →
      geometricRank (by decide) T ≤
        r + varietyCodim K (zariskiClosure K (sliceRankEqSet TK r)) := by
    intro r hr_ne
    let Ubar := zariskiClosure K (sliceRankEqSet TK r)
    have hUbar_var : IsAffineVariety K Ubar := isAffineVariety_zariskiClosure _
    have hUbar_ne : Ubar.Nonempty := hr_ne.mono (subset_zariskiClosure _)
    obtain ⟨W, hW_irr, hW_sub, hW_dim⟩ := exists_irred_component_varietyDim_eq hUbar_var hUbar_ne
    -- Show `W` meets `sliceRankEqSet TK r` via `exists_notMem_forall_le_of_mem_minimalPrimes`.
    let IU := varietyIdeal K Ubar
    let IW := varietyIdeal K W
    have hIW_prime : IW.IsPrime := (isIrreducibleVariety_iff_isPrime hW_irr.1).mp hW_irr
    have hIU_le_IW : IU ≤ IW := MvPolynomial.vanishingIdeal_anti_mono hW_sub
    obtain ⟨P, hP_min, hP_le_IW⟩ := Ideal.exists_minimalPrimes_le hIU_le_IW
    have hP_prime : P.IsPrime := hP_min.1.1
    let WP := MvPolynomial.zeroLocus K P
    have hWP_irr : IsIrreducibleVariety K WP := isIrreducibleVariety_zeroLocus_of_isPrime P
    have hW_sub_WP : W ⊆ WP := by
      rw [isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hW_irr.1]
      exact MvPolynomial.zeroLocus_anti_mono hP_le_IW
    have hWP_sub_Ubar : WP ⊆ Ubar := by
      rw [isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hUbar_var]
      exact MvPolynomial.zeroLocus_anti_mono hP_min.1.2
    have hWP_dim : varietyDim K WP = varietyDim K Ubar :=
      le_antisymm (varietyDim_mono hWP_irr.1 hUbar_var hWP_sub_Ubar)
        (hW_dim ▸ varietyDim_mono hW_irr.1 hWP_irr.1 hW_sub_WP)
    have hfin : IU.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ IU
    obtain ⟨g, hgP, hgis⟩ := Ideal.exists_notMem_forall_le_of_mem_minimalPrimes IU hfin hP_min
    have hg_not_U : g ∉ varietyIdeal K (sliceRankEqSet TK r) := by
      intro hmem
      have hmem' : g ∈ IU := by rwa [show IU = varietyIdeal K (sliceRankEqSet TK r) from
        varietyIdeal_zariskiClosure _]
      exact hgP (hP_min.1.2 hmem')
    obtain ⟨x₀, hx₀U, hx₀g⟩ : ∃ x₀ ∈ sliceRankEqSet TK r, MvPolynomial.aeval x₀ g ≠ 0 := by
      by_contra hall; push Not at hall; exact hg_not_U hall
    have hx₀_WP : x₀ ∈ WP := by
      have hm_le : P ≤ MvPolynomial.vanishingIdeal K {x₀} :=
        hgis (MvPolynomial.vanishingIdeal K {x₀}) inferInstance
          (by
            rw [show IU = varietyIdeal K (sliceRankEqSet TK r) from varietyIdeal_zariskiClosure _]
            exact MvPolynomial.vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hx₀U))
          (by rwa [MvPolynomial.mem_vanishingIdeal_singleton_iff])
      intro p hp
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x₀ p).mp (hm_le hp)
    have hWP_le : ∀ x ∈ WP, (sliceMatrix TK x).rank ≤ r := fun x hx ↦
      zariskiClosure_minimal (S := sliceRankEqSet TK r) (fun _ h ↦ h.le)
        (isAffineVariety_sliceRankLeSet TK r) (hWP_sub_Ubar hx)
    have hdim_le := varietyDim_add_sub_le_kernelVarietyThree TK hWP_irr hWP_le hx₀_WP hx₀U
    rw [geometricRank_three_eq_codim_kernel T, varietyCodim_eq, varietyCodim_eq, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    have hUbar_le_n0 : varietyDim K Ubar ≤ n₀ := by
      simpa [Fintype.card_fin] using varietyDim_le_card hUbar_var
    have hr_le_n1 : r ≤ n₁ := by
      rw [← hx₀U]
      simpa [Fintype.card_fin] using (sliceMatrix TK x₀).rank_le_card_height
    dsimp only [Ubar, K, TK] at hdim_le hWP_dim hUbar_le_n0 ⊢
    omega
  refine ⟨hupper, ?_⟩
  have hkne : (kernelVarietyThree TK).Nonempty :=
    ⟨0, by simp [kernelVarietyThree, show sliceMatrix TK 0 = 0 by
      rw [← sliceMatrixLinearMap_apply]; exact map_zero _]⟩
  obtain ⟨Z', hZ'_irr, hZ'_sub, hZ'_dim⟩ :=
    exists_irred_component_varietyDim_eq (isAffineVariety_kernelVarietyThree TK) hkne
  obtain ⟨r, hr_ne, hdim_le⟩ := varietyDim_irred_kernel_le TK hZ'_irr hZ'_sub
  refine ⟨r, hr_ne, le_antisymm (hupper r hr_ne) ?_⟩
  rw [geometricRank_three_eq_codim_kernel T, varietyCodim_eq, varietyCodim_eq, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  have hUbar_le_n0 : varietyDim K (zariskiClosure K (sliceRankEqSet TK r)) ≤ n₀ := by
    simpa [Fintype.card_fin] using
      varietyDim_le_card (isAffineVariety_zariskiClosure (K := K) (sliceRankEqSet TK r))
  obtain ⟨x₀, hx₀r⟩ := hr_ne
  have hr_le_n1 : r ≤ n₁ := by
    rw [← hx₀r]
    simpa [Fintype.card_fin] using (sliceMatrix TK x₀).rank_le_card_height
  dsimp only [K, TK] at hZ'_dim hdim_le hUbar_le_n0 ⊢
  omega

/-- Corollary (`main.tex:616`): there exists $r \in \mathbb{N}$ such that
$\mathrm{GR}(T) = r + \mathrm{codim}\, X_r$ where
$X_r = \{x \in \overline{\mathbb{F}}^{n_0} : \mathrm{rank}\, T(x, \cdot, \cdot) \le r\}$. -/
theorem exists_geometricRank_eq_add_codim_sliceRankLeSet {F : Type*} [Field F] {n₀ n₁ n₂ : ℕ}
    (T : DTensor F ![n₀, n₁, n₂]) :
    let K := AlgebraicClosure F
    let TK := baseChangeTensor (algebraMap F K) T
    ∃ r : ℕ, geometricRank (by decide) T = r + varietyCodim K (sliceRankLeSet TK r) := by
  classical
  intro K TK
  obtain ⟨hupper, r, hr_ne, hgr_eq⟩ := geometricRank_eq_sInf_sliceRank T
  refine ⟨r, le_antisymm ?_ ?_⟩
  · -- Show `geometricRank T ≤ r + varietyCodim K (sliceRankLeSet TK r)`.
    obtain ⟨W, hW_irr, hW_sub, hW_dim⟩ := exists_irred_component_varietyDim_eq
      (isAffineVariety_sliceRankLeSet TK r) ⟨0, zero_mem_sliceRankLeSet TK r⟩
    let ranks : Finset ℕ := (Finset.range (r + 1)).filter fun r' ↦
      ∃ x ∈ W, (sliceMatrix TK x).rank = r'
    have hranks_ne : ranks.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hW_irr.2.1
      exact ⟨(sliceMatrix TK x₀).rank,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hW_sub hx₀)), x₀, hx₀, rfl⟩⟩
    let r' := ranks.max' hranks_ne
    have hr'_le : r' ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.max'_mem ranks hranks_ne)).1)
    obtain ⟨x₀, hx₀W, hx₀r'⟩ := (Finset.mem_filter.mp (Finset.max'_mem ranks hranks_ne)).2
    have hW_le' : ∀ x ∈ W, (sliceMatrix TK x).rank ≤ r' := fun x hx ↦
      Finset.le_max' ranks _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hW_sub hx)), x, hx, rfl⟩)
    obtain ⟨row, col, hdet0⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hx₀r'.ge
    let dPoly := sliceMinorPoly TK row col
    have hIW_prime : (varietyIdeal K W).IsPrime :=
      (isIrreducibleVariety_iff_isPrime hW_irr.1).mp hW_irr
    have hd_not_W : dPoly ∉ varietyIdeal K W := fun hd ↦ by
      have h0 := hd x₀ hx₀W
      rw [MvPolynomial.aeval_eq_eval, eval_sliceMinorPoly] at h0
      exact hdet0 h0
    have hW_sub_Ur' : W ⊆ zariskiClosure K (sliceRankEqSet TK r') := by
      rw [isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hW_irr.1,
        isAffineVariety_iff_zeroLocus_vanishingIdeal.mp (isAffineVariety_zariskiClosure _)]
      refine MvPolynomial.zeroLocus_anti_mono fun f hf ↦ ?_
      rw [varietyIdeal_zariskiClosure] at hf
      have hfd : f * dPoly ∈ varietyIdeal K W := by
        intro x hxW
        rw [MvPolynomial.aeval_eq_eval, map_mul]
        by_cases hdx : MvPolynomial.eval x dPoly = 0
        · rw [hdx, mul_zero]
        · refine mul_eq_zero.mpr (Or.inl ?_)
          have hge : r' ≤ (sliceMatrix TK x).rank :=
            Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
              ⟨row, col, by rwa [← eval_sliceMinorPoly]⟩
          have hxUr' : x ∈ sliceRankEqSet TK r' := le_antisymm (hW_le' x hxW) hge
          have := hf x hxUr'
          rwa [MvPolynomial.aeval_eq_eval] at this
      exact (hIW_prime.mem_or_mem hfd).resolve_right hd_not_W
    have hdim_le : varietyDim K (sliceRankLeSet TK r) ≤
        varietyDim K (zariskiClosure K (sliceRankEqSet TK r')) := by
      rw [← hW_dim]
      exact varietyDim_mono hW_irr.1 (isAffineVariety_zariskiClosure _) hW_sub_Ur'
    have h1 := hupper r' ⟨x₀, hx₀r'⟩
    simp only [varietyCodim_eq] at h1 ⊢
    dsimp only [K, TK] at hdim_le h1 ⊢
    omega
  · -- Reverse inequality: `zariskiClosure K (sliceRankEqSet TK r) ⊆ sliceRankLeSet TK r`.
    have hsub : zariskiClosure K (sliceRankEqSet TK r) ⊆ sliceRankLeSet TK r :=
      zariskiClosure_minimal (S := sliceRankEqSet TK r) (fun _ h ↦ h.le)
        (isAffineVariety_sliceRankLeSet TK r)
    have hdim := varietyDim_mono (isAffineVariety_zariskiClosure _)
      (isAffineVariety_sliceRankLeSet TK r) hsub
    rw [hgr_eq]
    simp only [varietyCodim_eq]
    dsimp only [K, TK] at hdim ⊢
    omega

end GeometricRankSliceRephrasing

end Papers.arxiv_2210_01183
