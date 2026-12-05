module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shir Peleg, Amir Shpilka, "Robust
   Sylvester-Gallai type theorem for quadratic polynomials", arXiv:2202.04932,
   https://arxiv.org/abs/2202.04932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Complex Approximate Isotropic Position and Design Matrix Rank Bounds

This module proves complex approximate isotropic position under the Barthe/Rado spanning
condition and the Dvir–Saraf–Wigderson (2014) rank/nullity bound for complex `(q, k, t)`-design
matrices.

## Main definitions

* `Papers.arxiv_2202_04932.IsDesignMatrix`: a complex matrix whose rows have support size at most
  `q`, whose columns have support size at least `k`, and whose distinct columns share at most `t`
  common nonzero rows.

## Main results

* `Papers.arxiv_2202_04932.exists_complex_isotropic_weights_ge`: complex approximate isotropic
  position (lower leverage bound) under the Barthe/Rado spanning condition, proved via greedy basis
  selection, Abel summation, and near-minimality of the log-determinant potential.
* `Papers.arxiv_2202_04932.designMatrix_nullity_le`: the DSW nullity/rank bound for complex
  `(q, k, t)`-design matrices.
-/

public section

namespace Papers.arxiv_2202_04932

open Finset Matrix
open scoped ComplexOrder

/-! ### Complex positive definite determinant and rank-one updates -/

private lemma det_eq_ofReal_re_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    A.det = (A.det.re : ℂ) ∧ 0 < A.det.re := by
  have hdet : A.det = ∏ i, (hA.isHermitian.eigenvalues i : ℂ) := by
    simpa using hA.isHermitian.det_eq_prod_eigenvalues
  have hreal : A.det = ((∏ i, hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hdet, Complex.ofReal_prod]
  have hpos : 0 < ∏ i, hA.isHermitian.eigenvalues i :=
    Finset.prod_pos fun i _ => hA.eigenvalues_pos i
  have hre : A.det.re = ∏ i, hA.isHermitian.eigenvalues i := by
    rw [hreal, Complex.ofReal_re]
  exact ⟨by rw [hre, ← hreal], hre ▸ hpos⟩

private lemma det_map_starRingEnd {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) :
    (W.map (starRingEnd ℂ)).det = (starRingEnd ℂ) W.det := by
  simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (starRingEnd ℂ) W).symm

private lemma dotProduct_sum_smul_vecMulVec_star_mulVec {ι n : Type*} [Fintype n]
    (s : Finset ι) (c : ι → ℝ) (v : ι → n → ℂ) (u w : n → ℂ) :
    star u ⬝ᵥ ((∑ i ∈ s, (c i : ℂ) • vecMulVec (v i) (star (v i))) *ᵥ w) =
      ∑ i ∈ s, (c i : ℂ) * (star u ⬝ᵥ v i) * (star (v i) ⬝ᵥ w) := by
  rw [sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_mul]
  ring

private lemma det_add_smul_vecMulVec_star {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : IsUnit B.det) (c : ℂ) (u v : n → ℂ) :
    (B + c • vecMulVec u v).det = B.det * (1 + c * (v ⬝ᵥ (B⁻¹ *ᵥ u))) := by
  have h : c • vecMulVec u v = replicateCol (Fin 1) (c • u) * replicateRow (Fin 1) v :=
    Matrix.ext fun i j => by simp [vecMulVec_apply, Matrix.mul_apply, mul_assoc]
  have h1 : (1 + replicateRow (Fin 1) v * B⁻¹ * replicateCol (Fin 1) (c • u) :
      Matrix (Fin 1) (Fin 1) ℂ) = Matrix.of fun _ _ => 1 + c * (v ⬝ᵥ (B⁻¹ *ᵥ u)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.mul_assoc, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      replicateRow_apply, replicateCol_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
      dotProduct, mulVec, mul_left_comm (B⁻¹ _ _) c, mul_left_comm (v _) c, ← mul_sum]
  calc (B + c • vecMulVec u v).det
      = B.det * (1 + replicateRow (Fin 1) v * B⁻¹ * replicateCol (Fin 1) (c • u)).det := by
        rw [h]; exact det_add_replicateCol_mul_replicateRow hB (c • u) v
    _ = B.det * (1 + c * (v ⬝ᵥ (B⁻¹ *ᵥ u))) := by rw [h1, det_fin_one]; rfl

private lemma posDef_sum_smul_vecMulVec_star {ι n : Type*} [Fintype n]
    (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i) (v : ι → n → ℂ)
    (hv : ∀ w : n → ℂ, (∀ i ∈ s, star (v i) ⬝ᵥ w = 0) → w = 0) :
    (∑ i ∈ s, (c i : ℂ) • vecMulVec (v i) (star (v i))).PosDef := by
  have hpsd : (∑ i ∈ s, (c i : ℂ) • vecMulVec (v i) (star (v i))).PosSemidef :=
    posSemidef_sum s fun i hi => by
      have hci : (0 : ℂ) ≤ (c i : ℂ) := by
        rw [Complex.nonneg_iff]; exact ⟨by simpa using (hc i hi).le, rfl⟩
      exact (posSemidef_vecMulVec_self_star (v i)).smul hci
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun w hw => ?_
  rw [dotProduct_sum_smul_vecMulVec_star_mulVec]
  have hterm : ∀ i ∈ s,
      (c i : ℂ) * (star w ⬝ᵥ v i) * (star (v i) ⬝ᵥ w) =
        ((c i * ‖star (v i) ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
    intro i _
    have hconj : star w ⬝ᵥ v i = star (star (v i) ⬝ᵥ w) := by
      simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hconj, mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_mul,
      Complex.ofReal_pow]
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.pos_iff]
  refine ⟨?_, rfl⟩
  obtain ⟨i, hi, hne⟩ : ∃ i ∈ s, star (v i) ⬝ᵥ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (hv w h)
  exact Finset.sum_pos' (fun j hj => mul_nonneg (hc j hj).le (sq_nonneg _))
    ⟨i, hi, mul_pos (hc i hi) (sq_pos_of_pos (norm_pos_iff.mpr hne))⟩

private lemma det_re_le_det_re_add_sum_smul_vecMulVec_star {ι n : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) {B : Matrix n n ℂ} (hB : B.PosDef) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (v : ι → n → ℂ) :
    B.det.re ≤ (B + ∑ i ∈ s, (c i : ℂ) • vecMulVec (v i) (star (v i))).det.re := by
  classical
  suffices h : B.det.re ≤ (B + ∑ i ∈ s, (c i : ℂ) • vecMulVec (v i) (star (v i))).det.re ∧
      (B + ∑ i ∈ s, (c i : ℂ) • vecMulVec (v i) (star (v i))).PosDef from h.1
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih fun i hi => hc i (mem_insert_of_mem hi)
    have hca := hc a (mem_insert_self a s)
    have hcaC : (0 : ℂ) ≤ (c a : ℂ) := by
      rw [Complex.nonneg_iff]; exact ⟨by simpa using hca, rfl⟩
    rw [sum_insert ha, add_left_comm, add_comm _ (B + _)]
    set M := B + ∑ i ∈ s, (c i : ℂ) • vecMulVec (v i) (star (v i))
    refine ⟨?_, ih2.add_posSemidef ((posSemidef_vecMulVec_self_star (v a)).smul hcaC)⟩
    have hMdet := det_eq_ofReal_re_of_posDef ih2
    have hMunit : IsUnit M.det := by
      rw [isUnit_iff_ne_zero, hMdet.1]; exact_mod_cast hMdet.2.ne'
    have hq_nonneg : 0 ≤ star (v a) ⬝ᵥ (M⁻¹ *ᵥ v a) := ih2.inv.posSemidef.dotProduct_mulVec_nonneg _
    have hq_re : 0 ≤ (star (v a) ⬝ᵥ (M⁻¹ *ᵥ v a)).re := (Complex.nonneg_iff.mp hq_nonneg).1
    have hq_im : (star (v a) ⬝ᵥ (M⁻¹ *ᵥ v a)).im = 0 := (Complex.nonneg_iff.mp hq_nonneg).2.symm
    rw [det_add_smul_vecMulVec_star hMunit, hMdet.1]
    have hre : ((M.det.re : ℂ) * (1 + (c a : ℂ) * (star (v a) ⬝ᵥ (M⁻¹ *ᵥ v a)))).re =
        M.det.re * (1 + c a * (star (v a) ⬝ᵥ (M⁻¹ *ᵥ v a)).re) := by
      simp [Complex.mul_re, Complex.add_re, hq_im]
    rw [hre]
    nlinarith [hMdet.2, mul_nonneg hca hq_re]

private lemma det_re_sum_exp_smul_vecMulVec_star {d : ℕ} (s : Fin d → ℝ)
    (W : Matrix (Fin d) (Fin d) ℂ) :
    (∑ i, (Real.exp (s i) : ℂ) • vecMulVec (W i) (star (W i))).det.re =
      ‖W.det‖ ^ 2 * Real.exp (∑ i, s i) := by
  have hmat : ∑ i, (Real.exp (s i) : ℂ) • vecMulVec (W i) (star (W i)) =
      Wᵀ * diagonal (fun i => (Real.exp (s i) : ℂ)) * W.map (starRingEnd ℂ) := by
    ext j k
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Matrix.mul_apply,
      transpose_apply, diagonal_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
      Matrix.map_apply, Pi.star_apply, RCLike.star_def]
    refine sum_congr rfl fun i _ => by ring
  rw [hmat, det_mul, det_mul, det_transpose, det_diagonal, det_map_starRingEnd,
    ← Complex.ofReal_prod, ← Real.exp_sum]
  have hprod : W.det * (Real.exp (∑ i, s i) : ℂ) * (starRingEnd ℂ) W.det =
      ((‖W.det‖ ^ 2 * Real.exp (∑ i, s i) : ℝ) : ℂ) := by
    rw [mul_right_comm, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hprod, Complex.ofReal_re]

/-! ### Greedy basis selection and Abel summation -/

private lemma exists_antitone_equiv {X : Type*} [Fintype X] (t : X → ℝ) :
    ∃ π : Fin (Fintype.card X) ≃ X, Antitone (t ∘ π) := by
  classical
  suffices ∀ n : ℕ, ∀ {Y : Type _} [Fintype Y], Fintype.card Y = n →
      ∀ f : Y → ℝ, ∃ π : Fin n ≃ Y, Antitone (f ∘ π) from
    this (Fintype.card X) rfl t
  intro n
  induction n with
  | zero =>
    intro Y _ hcard f
    have : IsEmpty Y := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) Y, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro Y _ hcard f
    have hne : (univ : Finset Y).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact Fintype.card_pos_iff.mp (by omega)
    obtain ⟨y₀, _, hmax⟩ := Finset.exists_max_image univ f hne
    let Y' := {y : Y // y ≠ y₀}
    have hcard' : Fintype.card Y' = n := by
      have h1 : Fintype.card Y' = (univ.erase y₀).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ⟨fun x => ⟨x.1, mem_erase.mpr ⟨x.2, mem_univ _⟩⟩,
          fun x => ⟨x.1, ne_of_mem_erase x.2⟩, fun _ => rfl, fun _ => rfl⟩
      rw [h1, card_erase_of_mem (mem_univ y₀), card_univ, hcard]
      omega
    obtain ⟨π', hπ'⟩ := ih (Y := Y') hcard' (fun y => f y.1)
    let toFun : Fin (n + 1) → Y := Fin.cases y₀ (fun i => (π' i).1)
    have hbij : Function.Bijective toFun := by
      refine ⟨fun i j hij => ?_, fun y => ?_⟩
      · cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j' =>
            simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hij
            exact ((π' j').2 hij.symm).elim
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hij
            exact ((π' i').2 hij).elim
          | succ j' =>
            simp only [toFun, Fin.cases_succ] at hij
            exact congrArg Fin.succ (π'.injective (Subtype.ext hij))
      · by_cases hy : y = y₀
        · exact ⟨0, by simp [toFun, hy]⟩
        · exact ⟨(π'.symm ⟨y, hy⟩).succ, by simp [toFun]⟩
    refine ⟨Equiv.ofBijective toFun hbij, fun i j hij => ?_⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j' =>
        simpa [toFun] using hmax (π' j').1 (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' =>
        simpa [toFun] using hπ' (Fin.succ_le_succ_iff.mp hij)

private lemma abel_sum_ge_of_prefix_ge {m : ℕ} {r : ℝ} (f : Fin m → ℝ) (hf : Antitone f)
    (B : Finset (Fin m))
    (hpref : ∀ k : ℕ, k ≤ m → r * (k : ℝ) ≤ ((B.filter fun j : Fin m => j.val < k).card : ℝ))
    (htot : (B.card : ℝ) = r * (m : ℝ)) :
    r * ∑ j : Fin m, f j ≤ ∑ j ∈ B, f j := by
  cases m with
  | zero => simp [Finset.eq_empty_of_isEmpty B]
  | succ m =>
    let a : Fin (m + 1) → ℝ := fun j => (if j ∈ B then (1 : ℝ) else 0) - r
    have hsum_a : ∑ j : Fin (m + 1), a j * f j = (∑ j ∈ B, f j) - r * ∑ j : Fin (m + 1), f j := by
      simp only [a, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter,
        ← mul_sum]
    suffices h : 0 ≤ ∑ j : Fin (m + 1), a j * f j by linarith
    let P : ℕ → ℝ := fun k => ∑ j ∈ univ.filter (fun j : Fin (m + 1) => j.val < k), a j
    let aN : ℕ → ℝ := fun k => if hk : k < m + 1 then a ⟨k, hk⟩ else 0
    let fN : ℕ → ℝ := fun k => if hk : k < m + 1 then f ⟨k, hk⟩ else 0
    have hP0 : P 0 = 0 := by simp [P]
    have hP_nonneg : ∀ k ≤ m + 1, 0 ≤ P k := by
      intro k hk
      have hcard_f : (univ.filter fun j : Fin (m + 1) => j.val < k).card = k := by
        have : univ.filter (fun j : Fin (m + 1) => j.val < k) =
            (Finset.range k).attach.image fun x => ⟨x.1, lt_of_lt_of_le (mem_range.mp x.2) hk⟩ := by
          ext ⟨j, hj⟩
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.mk.injEq,
            Subtype.exists, mem_range, exists_prop, exists_eq_right]
        rw [this, card_image_of_injective]
        · simp
        · intro x y h; exact Subtype.ext (congrArg Fin.val h)
      have hcard_B : (B.filter fun j : Fin (m + 1) => j.val < k) =
          (univ.filter fun j : Fin (m + 1) => j.val < k).filter (· ∈ B) := by
        ext j; simp [and_comm]
      have hP_eq : P k = ((B.filter fun j : Fin (m + 1) => j.val < k).card : ℝ) - r * k := by
        simp only [P, a, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard_f, mul_comm (k : ℝ) r]
        congr 1
        rw [sum_boole, hcard_B]
      rw [hP_eq]
      linarith [hpref k hk]
    have hP_tot : P (m + 1) = 0 := by
      have huniv : univ.filter (fun j : Fin (m + 1) => j.val < m + 1) = univ := by
        ext j; simp only [mem_filter, mem_univ, true_and, iff_true]; exact j.isLt
      simp only [P, huniv, a, sum_sub_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
      linarith
    have hP_step : ∀ k, k < m + 1 → P (k + 1) - P k = aN k := by
      intro k hk
      have hset : univ.filter (fun j : Fin (m + 1) => j.val < k + 1) =
          insert ⟨k, hk⟩ (univ.filter fun j : Fin (m + 1) => j.val < k) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have hnot : (⟨k, hk⟩ : Fin (m + 1)) ∉ univ.filter (fun j : Fin (m + 1) => j.val < k) := by
        simp
      simp only [P, aN, hk, ↓reduceDIte, hset, sum_insert hnot]
      ring
    have htele : ∀ n, n ≤ m →
        ∑ k ∈ range (n + 1), aN k * fN k =
          P (n + 1) * fN n + ∑ k ∈ range n, P (k + 1) * (fN k - fN (k + 1)) := by
      intro n
      induction n with
      | zero =>
        intro _
        have h1 := hP_step 0 (Nat.zero_lt_succ m)
        rw [hP0, sub_zero] at h1
        simp [h1]
      | succ n ih =>
        intro hn
        rw [sum_range_succ, ih (by omega), sum_range_succ]
        have hstep := hP_step (n + 1) (by omega)
        rw [← hstep]
        ring
    have hrew : ∑ j : Fin (m + 1), a j * f j =
        P (m + 1) * fN m + ∑ k ∈ range m, P (k + 1) * (fN k - fN (k + 1)) := by
      rw [← htele m le_rfl, Finset.sum_range]
      refine sum_congr rfl fun j _ => ?_
      simp only [aN, fN, j.isLt, ↓reduceDIte]
    rw [hrew, hP_tot, zero_mul, zero_add]
    refine sum_nonneg fun k hk => ?_
    have hkm : k < m := mem_range.mp hk
    refine mul_nonneg (hP_nonneg (k + 1) (by omega)) ?_
    have hk1 : k < m + 1 := by omega
    have hk2 : k + 1 < m + 1 := by omega
    simp only [fN, hk1, hk2, ↓reduceDIte]
    exact sub_nonneg.mpr (hf (Fin.mk_le_mk.mpr (Nat.le_succ k)))

private lemma exists_basis_embedding_sum_ge {X : Type*} [Fintype X] [Nonempty X] {d : ℕ}
    (U : Matrix X (Fin d) ℂ)
    (hspan : ∀ S : Finset X, (d : ℝ) / Fintype.card X * S.card ≤
      Module.finrank ℂ (Submodule.span ℂ ((fun x => U x) '' (S : Set X))))
    (t : X → ℝ) :
    ∃ e : Fin d ↪ X, (U.submatrix e id).det ≠ 0 ∧
      (d : ℝ) / Fintype.card X * ∑ x, t x ≤ ∑ i : Fin d, t (e i) := by
  classical
  set m := Fintype.card X with hm_def
  obtain ⟨π, hπ⟩ := exists_antitone_equiv t
  let v : Fin m → Fin d → ℂ := fun k => U (π k)
  let B : Finset (Fin m) := univ.filter fun k =>
    v k ∉ Submodule.span ℂ (v '' {j : Fin m | j < k})
  have hB_span : ∀ k : ℕ, k ≤ m →
      Submodule.span ℂ (v '' ((B.filter fun j => j.val < k) : Set (Fin m))) =
        Submodule.span ℂ (v '' {j : Fin m | j.val < k}) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hsub1 : ({j : Fin m | j.val < r + 1} : Set (Fin m)) =
          insert ⟨r, hr⟩ {j : Fin m | j.val < r} := by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]; omega
      have hsub2 : ({j : Fin m | j < ⟨r, hr⟩} : Set (Fin m)) = {j : Fin m | j.val < r} := by
        ext j; rfl
      by_cases hmem : (⟨r, hr⟩ : Fin m) ∈ B
      · have hfilt : (B.filter fun j => j.val < r + 1) =
            insert ⟨r, hr⟩ (B.filter fun j => j.val < r) := by
          ext j; simp only [mem_filter, mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hjB, hjr⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hjr with h | h
            · exact Or.inr ⟨hjB, h⟩
            · exact Or.inl h
          · rintro (h | ⟨hjB, hjr⟩)
            · have hj_eq : j = ⟨r, hr⟩ := Fin.ext h
              exact ⟨hj_eq ▸ hmem, by omega⟩
            · exact ⟨hjB, Nat.lt_succ_of_lt hjr⟩
        rw [hfilt, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert,
          ih (Nat.le_of_succ_le hr), hsub1, Set.image_insert_eq, Submodule.span_insert]
      · have hfilt : (B.filter fun j => j.val < r + 1) = B.filter fun j => j.val < r := by
          ext j; simp only [mem_filter]
          constructor
          · rintro ⟨hjB, hjr⟩
            refine ⟨hjB, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hjr with h | h
            · exact h
            · exfalso; exact hmem ((Fin.ext h.symm : (⟨r, hr⟩ : Fin m) = j) ▸ hjB)
          · rintro ⟨hjB, hjr⟩; exact ⟨hjB, Nat.lt_succ_of_lt hjr⟩
        have hvr : v ⟨r, hr⟩ ∈ Submodule.span ℂ (v '' {j : Fin m | j.val < r}) := by
          simp only [B, mem_filter, mem_univ, true_and, not_not, hsub2] at hmem
          exact hmem
        rw [hfilt, ih (Nat.le_of_succ_le hr), hsub1, Set.image_insert_eq,
          Submodule.span_insert_eq_span hvr]
  have hB_li : LinearIndependent ℂ (fun j : B => v j.1) := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    by_contra hgj
    let s' := s.filter fun x => g x ≠ 0
    have hs'_ne : s'.Nonempty := ⟨j, mem_filter.mpr ⟨hj, hgj⟩⟩
    let xmax := s'.max' hs'_ne
    have hxmax_mem : xmax ∈ s' := max'_mem s' hs'_ne
    have hxmax_ne : g xmax ≠ 0 := (mem_filter.mp hxmax_mem).2
    have hsum' : ∑ x ∈ s', g x • v x.1 = 0 := by
      rw [← hg, Finset.sum_filter]
      refine (Finset.sum_congr rfl fun x _ => ?_).symm
      by_cases hx : g x = 0 <;> simp [hx]
    have hsplit := Finset.add_sum_erase s' (fun x => g x • v x.1) hxmax_mem
    rw [hsum'] at hsplit
    have hvmax : v xmax.1 = ∑ x ∈ s'.erase xmax, (-(g xmax)⁻¹ * g x) • v x.1 := by
      have h1 : g xmax • v xmax.1 = - ∑ x ∈ s'.erase xmax, g x • v x.1 :=
        eq_neg_of_add_eq_zero_left hsplit
      calc v xmax.1 = (g xmax)⁻¹ • (g xmax • v xmax.1) := by rw [inv_smul_smul₀ hxmax_ne]
        _ = (g xmax)⁻¹ • (- ∑ x ∈ s'.erase xmax, g x • v x.1) := by rw [h1]
        _ = ∑ x ∈ s'.erase xmax, (-(g xmax)⁻¹ * g x) • v x.1 := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [smul_smul, neg_mul, neg_smul]
    have hmem_span : v xmax.1 ∈ Submodule.span ℂ (v '' {k : Fin m | k < xmax.1}) := by
      rw [hvmax]
      refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨x.1, ?_, rfl⟩
      have hle : x ≤ xmax := le_max' s' x (mem_of_mem_erase hx)
      have hne : x ≠ xmax := ne_of_mem_erase hx
      exact lt_of_le_of_ne hle hne
    have hnot : v xmax.1 ∉ Submodule.span ℂ (v '' {k : Fin m | k < xmax.1}) :=
      (mem_filter.mp xmax.2).2
    exact hnot hmem_span
  have hpref_eq : ∀ k ≤ m,
      (B.filter fun j => j.val < k).card =
        Module.finrank ℂ (Submodule.span ℂ (v '' {j : Fin m | j.val < k})) := by
    intro k hk
    let Bk := B.filter fun j => j.val < k
    let incl : Bk → B := fun j => ⟨j.1, (mem_filter.mp j.2).1⟩
    have hincl_inj : Function.Injective incl :=
      fun _ _ h => Subtype.ext (congrArg (Subtype.val : B → Fin m) h)
    have hli_k : LinearIndependent ℂ (fun j : Bk => v j.1) := hB_li.comp incl hincl_inj
    have hrange : Set.range (fun j : Bk => v j.1) = v '' (Bk : Set (Fin m)) := by
      ext y; simp
    rw [← hB_span k hk, ← hrange, finrank_span_eq_card hli_k, Fintype.card_coe]
  have hB_card : B.card = d := by
    have hfull := hpref_eq m le_rfl
    have hBm : B.filter (fun j : Fin m => j.val < m) = B := by ext j; simp
    have hSm : ({j : Fin m | j.val < m} : Set (Fin m)) = Set.univ := by ext j; simp
    rw [hBm, hSm] at hfull
    have hle : B.card ≤ d := by
      rw [hfull]
      exact (Submodule.finrank_le _).trans (by simp)
    have hge : (d : ℝ) ≤ B.card := by
      have hsp := hspan univ
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Fintype.card_pos
      have himg : (fun x => U x) '' (Set.univ : Set X) = v '' Set.univ := by
        ext y; simp only [Set.mem_image, Set.mem_univ, true_and, v]
        exact ⟨fun ⟨x, hx⟩ => ⟨π.symm x, by simpa using hx⟩, fun ⟨k, hk⟩ => ⟨π k, hk⟩⟩
      rw [Finset.coe_univ, himg, ← hfull] at hsp
      rw [Finset.card_univ, div_mul_cancel₀ _ hm_pos.ne'] at hsp
      exact hsp
    exact le_antisymm hle (by exact_mod_cast hge)
  have hpref : ∀ k ≤ m, (d : ℝ) / m * (k : ℝ) ≤ ((B.filter fun j => j.val < k).card : ℝ) := by
    intro k hk
    rw [hpref_eq k hk]
    let Sk : Finset X := (univ.filter fun j : Fin m => j.val < k).image π
    have hSk_card : Sk.card = k := by
      rw [card_image_of_injective _ π.injective]
      have : univ.filter (fun j : Fin m => j.val < k) =
          (Finset.range k).attach.image fun x => ⟨x.1, lt_of_lt_of_le (mem_range.mp x.2) hk⟩ := by
        ext ⟨j, hj⟩
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.mk.injEq,
          Subtype.exists, mem_range, exists_prop, exists_eq_right]
      rw [this, card_image_of_injective]
      · simp
      · intro x y h; exact Subtype.ext (congrArg Fin.val h)
    have hSk_img : (fun x => U x) '' (Sk : Set X) = v '' {j : Fin m | j.val < k} := by
      ext y
      simp only [Sk, Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq, v]
      constructor
      · rintro ⟨x, ⟨j, ⟨_, hj⟩, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨π j, ⟨j, ⟨mem_univ _, hj⟩, rfl⟩, rfl⟩
    have hsp := hspan Sk
    rw [hSk_card, hSk_img] at hsp
    exact hsp
  have habel := abel_sum_ge_of_prefix_ge (t ∘ π) hπ B hpref (by
    rw [hB_card, hm_def]
    have hm_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    field_simp)
  let eB : Fin d ≃ B := (Fintype.equivFinOfCardEq (by simp [hB_card])).symm
  let e : Fin d ↪ X :=
    ⟨fun i => π (eB i).1, fun _ _ h => eB.injective (Subtype.ext (π.injective h))⟩
  have hli_e : LinearIndependent ℂ (fun i : Fin d => (U.submatrix e id) i) :=
    hB_li.comp (fun i => eB i) eB.injective
  have hdet : (U.submatrix e id).det ≠ 0 :=
    isUnit_iff_ne_zero.mp
      ((Matrix.linearIndependent_row_iff_isUnit.mp hli_e).map Matrix.detMonoidHom)
  refine ⟨e, hdet, ?_⟩
  have hsum_t : ∑ x : X, t x = ∑ j : Fin m, (t ∘ π) j :=
    (Equiv.sum_comp π t).symm
  have hsum_e : ∑ i : Fin d, t (e i) = ∑ j ∈ B, (t ∘ π) j := by
    rw [← Finset.sum_coe_sort B (t ∘ π)]
    exact Fintype.sum_equiv eB _ _ fun i => rfl
  rw [hsum_t, hsum_e]
  exact habel

/-! ### Complex approximate isotropic position (lower leverage bound) -/

private lemma exists_le_log_det_re_sub {X : Type*} [Fintype X] [Nonempty X] {d : ℕ}
    (U : Matrix X (Fin d) ℂ)
    (hspan : ∀ S : Finset X, (d : ℝ) / Fintype.card X * S.card ≤
      Module.finrank ℂ (Submodule.span ℂ ((fun x => U x) '' (S : Set X)))) :
    ∃ C : ℝ, ∀ t : X → ℝ,
      C ≤ Real.log (∑ x, (Real.exp (t x) : ℂ) • vecMulVec (U x) (star (U x))).det.re -
        (d : ℝ) / Fintype.card X * ∑ x, t x := by
  classical
  let good : Finset (Fin d ↪ X) := univ.filter fun e => (U.submatrix e id).det ≠ 0
  have hgood_ne : good.Nonempty := by
    obtain ⟨e, he, _⟩ := exists_basis_embedding_sum_ge U hspan 0
    exact ⟨e, mem_filter.mpr ⟨mem_univ e, he⟩⟩
  let C : ℝ := good.inf' hgood_ne fun e => Real.log (‖(U.submatrix e id).det‖ ^ 2)
  refine ⟨C, fun t => ?_⟩
  obtain ⟨e, he, hsum⟩ := exists_basis_embedding_sum_ge U hspan t
  set W := U.submatrix e id
  have hsplit : ∑ x, (Real.exp (t x) : ℂ) • vecMulVec (U x) (star (U x)) =
      ∑ i, (Real.exp (t (e i)) : ℂ) • vecMulVec (W i) (star (W i)) +
        ∑ x ∈ (univ.map e)ᶜ, (Real.exp (t x) : ℂ) • vecMulVec (U x) (star (U x)) := by
    rw [← sum_add_sum_compl (univ.map e), sum_map]
    rfl
  have hWpd : (∑ i, (Real.exp (t (e i)) : ℂ) • vecMulVec (W i) (star (W i))).PosDef := by
    refine posDef_sum_smul_vecMulVec_star univ _ (fun i _ => Real.exp_pos _) W fun w hw => ?_
    have hmul : W.map (starRingEnd ℂ) *ᵥ w = 0 := by
      ext i
      simpa [mulVec, dotProduct, Pi.star_apply, RCLike.star_def] using hw i (mem_univ i)
    have hdet' : (W.map (starRingEnd ℂ)).det ≠ 0 := by
      rw [det_map_starRingEnd]
      exact (map_ne_zero (starRingEnd ℂ)).mpr he
    exact eq_zero_of_mulVec_eq_zero hdet' hmul
  have hdet_le := det_re_le_det_re_add_sum_smul_vecMulVec_star (univ.map e)ᶜ hWpd
    (fun x => Real.exp (t x)) (fun x _ => (Real.exp_pos _).le) U
  rw [← hsplit, det_re_sum_exp_smul_vecMulVec_star] at hdet_le
  have hW2 : 0 < ‖W.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he)
  have hC_le : C ≤ Real.log (‖W.det‖ ^ 2) :=
    Finset.inf'_le (f := fun e : Fin d ↪ X => Real.log (‖(U.submatrix e id).det‖ ^ 2))
      (mem_filter.mpr ⟨mem_univ e, he⟩)
  have hlog : Real.log (‖W.det‖ ^ 2) + ∑ i, t (e i) ≤
      Real.log (∑ x, (Real.exp (t x) : ℂ) • vecMulVec (U x) (star (U x))).det.re := by
    calc Real.log (‖W.det‖ ^ 2) + ∑ i, t (e i)
        = Real.log (‖W.det‖ ^ 2 * Real.exp (∑ i, t (e i))) := by
          rw [Real.log_mul hW2.ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ _ := Real.log_le_log (mul_pos hW2 (Real.exp_pos _)) hdet_le
  linarith

private lemma sum_apply_update_eq_add_sub {X β M : Type*} [Fintype X] [DecidableEq X]
    [AddCommGroup M] (g : X → β → M) (t : X → β) (x : X) (b : β) :
    ∑ z, g z (Function.update t x b z) = ∑ z, g z (t z) + (g x b - g x (t x)) := by
  rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x), Function.update_self,
    sum_congr rfl fun z hz => by rw [Function.update_of_ne (ne_of_mem_erase hz)]]
  abel

private lemma det_re_sum_exp_update_add {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
    (U : Matrix X (Fin d) ℂ) (t : X → ℝ) (x : X) (δ : ℝ)
    (ht : (∑ z, (Real.exp (t z) : ℂ) • vecMulVec (U z) (star (U z))).PosDef) :
    (∑ z, (Real.exp (Function.update t x (t x + δ) z) : ℂ) •
        vecMulVec (U z) (star (U z))).det.re =
      (∑ z, (Real.exp (t z) : ℂ) • vecMulVec (U z) (star (U z))).det.re *
        (1 + (Real.exp δ - 1) * (Real.exp (t x) *
          (star (U x) ⬝ᵥ ((∑ z, (Real.exp (t z) : ℂ) •
            vecMulVec (U z) (star (U z)))⁻¹ *ᵥ U x)).re)) := by
  set M := ∑ z, (Real.exp (t z) : ℂ) • vecMulVec (U z) (star (U z))
  have hupd : ∑ z, (Real.exp (Function.update t x (t x + δ) z) : ℂ) •
      vecMulVec (U z) (star (U z)) =
      M + (((Real.exp (t x + δ) - Real.exp (t x) : ℝ) : ℂ)) •
        vecMulVec (U x) (star (U x)) := by
    have h := sum_apply_update_eq_add_sub
      (fun z s => (Real.exp s : ℂ) • vecMulVec (U z) (star (U z))) t x (t x + δ)
    simpa only [M, ← sub_smul, Complex.ofReal_sub] using h
  have hMdet := det_eq_ofReal_re_of_posDef ht
  have hMunit : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, hMdet.1]; exact_mod_cast hMdet.2.ne'
  have hq_im : (star (U x) ⬝ᵥ (M⁻¹ *ᵥ U x)).im = 0 :=
    (Complex.nonneg_iff.mp (ht.inv.posSemidef.dotProduct_mulVec_nonneg (U x))).2.symm
  rw [hupd, det_add_smul_vecMulVec_star hMunit, hMdet.1]
  have hre : ((M.det.re : ℂ) * (1 + ((Real.exp (t x + δ) - Real.exp (t x) : ℝ) : ℂ) *
      (star (U x) ⬝ᵥ (M⁻¹ *ᵥ U x)))).re =
      M.det.re * (1 + (Real.exp (t x + δ) - Real.exp (t x)) *
        (star (U x) ⬝ᵥ (M⁻¹ *ᵥ U x)).re) := by
    simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, hq_im, mul_zero, zero_mul, add_zero,
      sub_zero]
  rw [hre, Complex.ofReal_re, Real.exp_add]
  ring

/-- **Complex approximate isotropic position (lower leverage bound).** Under the Barthe/Rado
spanning condition `∀ S, (d / |X|) * |S| ≤ dim(span {U x | x ∈ S})`, for every `ε > 0` there are
positive weights `p : X → ℝ` such that `A = ∑ x, p x • uₓ uₓᴴ` is Hermitian positive definite
and every leverage `p x * Re (uₓᴴ A⁻¹ uₓ)` is at least `d / |X| - ε`. -/
theorem exists_complex_isotropic_weights_ge {X : Type*} [Fintype X] [Nonempty X] {d : ℕ}
    (U : Matrix X (Fin d) ℂ)
    (hspan : ∀ S : Finset X, (d : ℝ) / Fintype.card X * S.card ≤
      Module.finrank ℂ (Submodule.span ℂ ((fun x => U x) '' (S : Set X))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : X → ℝ, (∀ x, 0 < p x) ∧
      (∑ x, (p x : ℂ) • vecMulVec (U x) (star (U x))).PosDef ∧
      ∀ x, (d : ℝ) / Fintype.card X - ε ≤
        p x * (star (U x) ⬝ᵥ ((∑ z, (p z : ℂ) •
          vecMulVec (U z) (star (U z)))⁻¹ *ᵥ U x)).re := by
  classical
  have hspan_full : ∀ w : Fin d → ℂ, (∀ x ∈ (univ : Finset X), star (U x) ⬝ᵥ w = 0) → w = 0 := by
    intro w hw
    obtain ⟨e, he, _⟩ := exists_basis_embedding_sum_ge U hspan 0
    have hmul : (U.submatrix e id).map (starRingEnd ℂ) *ᵥ w = 0 := by
      ext i
      simpa [mulVec, dotProduct, Pi.star_apply, RCLike.star_def] using hw (e i) (mem_univ _)
    have hdet' : ((U.submatrix e id).map (starRingEnd ℂ)).det ≠ 0 := by
      rw [det_map_starRingEnd]
      exact (map_ne_zero (starRingEnd ℂ)).mpr he
    exact eq_zero_of_mulVec_eq_zero hdet' hmul
  set A : (X → ℝ) → Matrix (Fin d) (Fin d) ℂ :=
    fun t => ∑ x, (Real.exp (t x) : ℂ) • vecMulVec (U x) (star (U x)) with hA
  have hApd : ∀ t, (A t).PosDef := fun t =>
    posDef_sum_smul_vecMulVec_star univ _ (fun x _ => Real.exp_pos _) U hspan_full
  set r : ℝ := (d : ℝ) / Fintype.card X
  have hr0 : 0 ≤ r := by positivity
  set φ : (X → ℝ) → ℝ := fun t => Real.log (A t).det.re - r * ∑ x, t x with hφ
  obtain ⟨C, hC⟩ := exists_le_log_det_re_sub U hspan
  have hbdd : BddBelow (Set.range φ) := ⟨C, by rintro _ ⟨t, rfl⟩; exact hC t⟩
  set δ : ℝ := min 1 (ε / (2 * (1 + r))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδr : (1 + r) * δ ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * (1 + r)) := min_le_right _ _
    have h1r : 0 < 1 + r := by linarith
    calc (1 + r) * δ ≤ (1 + r) * (ε / (2 * (1 + r))) :=
          mul_le_mul_of_nonneg_left hle h1r.le
      _ = ε / 2 := by field_simp
  obtain ⟨t, ht⟩ : ∃ t, φ t < (⨅ t, φ t) + δ ^ 2 :=
    exists_lt_of_ciInf_lt (by linarith [sq_pos_of_pos hδ0])
  refine ⟨fun x => Real.exp (t x), fun x => Real.exp_pos _, hApd t, fun x => ?_⟩
  set q : ℝ := Real.exp (t x) * (star (U x) ⬝ᵥ ((A t)⁻¹ *ᵥ U x)).re with hq
  have hq0 : 0 ≤ q := mul_nonneg (Real.exp_pos _).le
    ((Complex.nonneg_iff.mp ((hApd t).inv.posSemidef.dotProduct_mulVec_nonneg (U x))).1)
  set t' := Function.update t x (t x + δ)
  have hdet_pos : 0 < (A t).det.re := (det_eq_ofReal_re_of_posDef (hApd t)).2
  have hdet'_pos : 0 < (A t').det.re := (det_eq_ofReal_re_of_posDef (hApd t')).2
  have hdet' : (A t').det.re = (A t).det.re * (1 + (Real.exp δ - 1) * q) :=
    det_re_sum_exp_update_add U t x δ (hApd t)
  have hy : 0 < 1 + (Real.exp δ - 1) * q :=
    pos_of_mul_pos_right (hdet' ▸ hdet'_pos) hdet_pos.le
  have hsum' : ∑ z, t' z = ∑ z, t z + δ :=
    (sum_apply_update_eq_add_sub (fun _ s => s) t x (t x + δ)).trans (by ring)
  have hφ' : φ t' = φ t + Real.log (1 + (Real.exp δ - 1) * q) - r * δ := by
    simp only [hφ, hdet', Real.log_mul hdet_pos.ne' hy.ne', hsum']; ring
  have hdiff : -δ ^ 2 < Real.log (1 + (Real.exp δ - 1) * q) - r * δ := by
    linarith [ciInf_le hbdd t']
  have hlog : Real.log (1 + (Real.exp δ - 1) * q) ≤ (Real.exp δ - 1) * q := by
    linarith [Real.log_le_sub_one_of_pos hy]
  have hexp : Real.exp δ - 1 ≤ δ + δ ^ 2 := by
    have habs := Real.abs_exp_sub_one_sub_id_le (x := δ) (by rw [abs_of_pos hδ0]; exact hδ1)
    linarith [(abs_le.mp habs).2]
  have hkey : δ * (r - δ) < δ * (1 + δ) * q := by
    nlinarith [mul_le_mul_of_nonneg_right hexp hq0]
  have hkey' : r - δ < (1 + δ) * q := by
    have : δ * (r - δ) < δ * ((1 + δ) * q) := by linarith
    exact lt_of_mul_lt_mul_left this hδ0.le
  by_contra! hcon
  have hqr : q ≤ r := by linarith
  have hmul : δ * q ≤ δ * r := mul_le_mul_of_nonneg_left hqr hδ0.le
  nlinarith

/-! ### `(q, k, t)`-design matrices and the DSW rank bound -/

/-- A complex matrix `A : Matrix ι κ ℂ` is a `(q, k, t)`-design matrix if every row has at most `q`
nonzero entries, every column has at least `k` nonzero entries, and any two distinct columns share
at most `t` common nonzero rows. -/
structure IsDesignMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (q k t : ℕ) : Prop where
  /-- Each row has at most `q` nonzero entries. -/
  row_card_le : ∀ i : ι, (univ.filter fun j : κ => A i j ≠ 0).card ≤ q
  /-- Each column has at least `k` nonzero entries. -/
  col_card_ge : ∀ j : κ, k ≤ (univ.filter fun i : ι => A i j ≠ 0).card
  /-- Any two distinct columns share at most `t` common nonzero rows. -/
  col_inter_le : ∀ j₁ j₂ : κ, j₁ ≠ j₂ →
    (univ.filter fun i : ι => A i j₁ ≠ 0 ∧ A i j₂ ≠ 0).card ≤ t

private lemma isDesignMatrix_submatrix_cols {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℂ} {q k t : ℕ} (hA : IsDesignMatrix A q k t) (T : Finset κ) :
    IsDesignMatrix (A.submatrix id (Subtype.val : T → κ)) q k t where
  row_card_le i := by
    classical
    calc (univ.filter fun j : T => A i j.1 ≠ 0).card
        = ((univ.filter fun j : T => A i j.1 ≠ 0).image Subtype.val).card :=
          (card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (univ.filter fun j : κ => A i j ≠ 0).card := by
          refine card_le_card fun j hj => ?_
          rcases mem_image.mp hj with ⟨j', hj', rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj').2⟩
      _ ≤ q := hA.row_card_le i
  col_card_ge j := hA.col_card_ge j.1
  col_inter_le j₁ j₂ hne :=
    hA.col_inter_le j₁.1 j₂.1 (fun h => hne (Subtype.ext h))

private lemma finrank_ker_eq_add_submatrix {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) {d : ℕ} (b : Module.Basis (Fin d) ℂ (LinearMap.ker A.mulVecLin))
    (S : Finset κ) :
    d = Module.finrank ℂ
          (LinearMap.ker (A.submatrix id (Subtype.val : (Sᶜ : Finset κ) → κ)).mulVecLin) +
      Module.finrank ℂ
        (Submodule.span ℂ ((fun j : κ => fun r : Fin d => (b r).1 j) '' (S : Set κ))) := by
  classical
  let U : Matrix κ (Fin d) ℂ := fun j r => (b r).1 j
  let φ : LinearMap.ker A.mulVecLin →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun v j => v.1 j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hdim : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = d := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let eKer : LinearMap.ker φ ≃ₗ[ℂ]
      LinearMap.ker (A.submatrix id (Subtype.val : (Sᶜ : Finset κ) → κ)).mulVecLin :=
    { toFun := fun v => ⟨fun j => v.1.1 j.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext i
        simp only [Pi.zero_apply]
        have hAv : (A *ᵥ v.1.1) i = 0 := congrFun (LinearMap.mem_ker.mp v.1.2) i
        have hvS : ∀ j ∈ S, v.1.1 j = 0 := fun j hj =>
          congrFun (LinearMap.mem_ker.mp v.2) ⟨j, hj⟩
        trans (A *ᵥ v.1.1) i
        · simp only [mulVec, dotProduct, submatrix_apply, id_eq]
          rw [Finset.sum_coe_sort Sᶜ (fun j => A i j * v.1.1 j),
            ← Finset.sum_add_sum_compl S (fun j => A i j * v.1.1 j)]
          have hzero : ∑ j ∈ S, A i j * v.1.1 j = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [hvS j hj, mul_zero]
          rw [hzero, zero_add]
        · exact hAv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨⟨fun j => if hj : j ∈ Sᶜ then w.1 ⟨j, hj⟩ else 0, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext i
        simp only [Pi.zero_apply]
        have hAw : ((A.submatrix id (Subtype.val : (Sᶜ : Finset κ) → κ)) *ᵥ w.1) i = 0 :=
          congrFun (LinearMap.mem_ker.mp w.2) i
        trans ((A.submatrix id (Subtype.val : (Sᶜ : Finset κ) → κ)) *ᵥ w.1) i
        · simp only [mulVec, dotProduct, submatrix_apply, id_eq]
          rw [← Finset.sum_add_sum_compl S
            (fun j => A i j * if hj : j ∈ Sᶜ then w.1 ⟨j, hj⟩ else 0)]
          have h1 : ∑ j ∈ S, A i j * (if hj : j ∈ Sᶜ then w.1 ⟨j, hj⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [mem_compl.not.mpr (not_not.mpr hj)]
          rw [h1, zero_add, ← Finset.sum_coe_sort Sᶜ]
          refine Finset.sum_congr rfl fun j _ => by simp [j.2]
        · exact hAw⟩, by
        rw [LinearMap.mem_ker]
        ext j
        simp [φ]⟩
      left_inv := fun v => by
        ext j
        by_cases hj : j ∈ Sᶜ
        · simp [hj]
        · have hjS : j ∈ S := by simpa using hj
          have hvS : v.1.1 j = 0 := congrFun (LinearMap.mem_ker.mp v.2) ⟨j, hjS⟩
          simp [hj, hvS]
      right_inv := fun w => by
        ext j
        simp [j.2] }
  have hker_eq : Module.finrank ℂ (LinearMap.ker φ) =
      Module.finrank ℂ
        (LinearMap.ker (A.submatrix id (Subtype.val : (Sᶜ : Finset κ) → κ)).mulVecLin) :=
    eKer.finrank_eq
  let US : Matrix S (Fin d) ℂ := U.submatrix Subtype.val id
  have hrange_eq : LinearMap.range φ = LinearMap.range US.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, φ, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨b.repr v, ?_⟩
      ext j
      have hv : v = ∑ r : Fin d, b.repr v r • b r := (b.sum_repr v).symm
      conv_rhs => rw [hv]
      simp only [US, U, mulVecLin_apply, mulVec, dotProduct,
        Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine sum_congr rfl fun r _ => mul_comm _ _
    · rintro ⟨c, rfl⟩
      refine ⟨∑ r : Fin d, c r • b r, ?_⟩
      ext j
      simp only [US, U, mulVecLin_apply, mulVec, dotProduct,
        Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine sum_congr rfl fun r _ => mul_comm _ _
  have hrow_eq : LinearMap.range USᵀ.mulVecLin =
      Submodule.span ℂ ((fun j : κ => U j) '' (S : Set κ)) := by
    rw [Matrix.range_mulVecLin]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j.1, j.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
  have hrank : Module.finrank ℂ (LinearMap.range φ) =
      Module.finrank ℂ (Submodule.span ℂ ((fun j : κ => U j) '' (S : Set κ))) := by
    rw [hrange_eq, ← hrow_eq]
    exact (Matrix.rank_transpose US).symm
  rw [hdim, hker_eq, hrank, add_comm] at hrn
  exact hrn.symm

/-- **DSW rank/nullity bound for complex `(q, k, t)`-design matrices**:
if `A : Matrix ι κ ℂ` is a `(q, k, t)`-design matrix with `2 ≤ q`, `1 ≤ k`, `1 ≤ t`, then
`dim(ker A) * (1 + 2k / (q(q - 1)t)) ≤ |κ|`. -/
theorem designMatrix_nullity_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) {q k t : ℕ} (hA : IsDesignMatrix A q k t)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    (Module.finrank ℂ (LinearMap.ker A.mulVecLin) : ℝ) *
      (1 + 2 * (k : ℝ) / ((q : ℝ) * ((q : ℝ) - 1) * (t : ℝ))) ≤ Fintype.card κ := by
  classical
  suffices ∀ n : ℕ, ∀ {κ' : Type _} [Fintype κ'], Fintype.card κ' = n →
      ∀ (M : Matrix ι κ' ℂ), IsDesignMatrix M q k t →
      (Module.finrank ℂ (LinearMap.ker M.mulVecLin) : ℝ) *
        (1 + 2 * (k : ℝ) / ((q : ℝ) * ((q : ℝ) - 1) * (t : ℝ))) ≤ Fintype.card κ' by
    exact this (Fintype.card κ) rfl A hA
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro κ' _ hcard M hM
    classical
    set d := Module.finrank ℂ (LinearMap.ker M.mulVecLin) with hd_def
    have hq_pos : (0 : ℝ) < q := by positivity
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have hk_pos : (0 : ℝ) < k := by positivity
    have ht_pos : (0 : ℝ) < t := by positivity
    set α : ℝ := 1 + 2 * (k : ℝ) / ((q : ℝ) * ((q : ℝ) - 1) * (t : ℝ)) with hα_def
    have hα_pos : 0 < α := by positivity
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · rw [hd0, Nat.cast_zero, zero_mul]; exact Nat.cast_nonneg _
    have hne : Nonempty κ' := by
      by_contra h
      have : IsEmpty κ' := not_nonempty_iff.mp h
      have h0 : d = 0 := by rw [hd_def]; exact Module.finrank_zero_of_subsingleton
      omega
    have hn_pos : (0 : ℝ) < Fintype.card κ' := Nat.cast_pos.mpr Fintype.card_pos
    let b : Module.Basis (Fin d) ℂ (LinearMap.ker M.mulVecLin) :=
      Module.finBasisOfFinrankEq ℂ _ rfl
    let U : Matrix κ' (Fin d) ℂ := fun j r => (b r).1 j
    by_cases hspan : ∀ S : Finset κ', (d : ℝ) / Fintype.card κ' * S.card ≤
        Module.finrank ℂ (Submodule.span ℂ ((fun j => U j) '' (S : Set κ')))
    · have hU_ne : ∀ j : κ', U j ≠ 0 := by
        intro j h0
        have hsp := hspan {j}
        have hdim0 : Module.finrank ℂ (Submodule.span ℂ ((fun x => U x) '' ({j} : Set κ'))) =
          0 := by
          simp [h0]
        rw [Finset.coe_singleton, hdim0, Finset.card_singleton, Nat.cast_one, mul_one,
          Nat.cast_zero] at hsp
        have : (0 : ℝ) < (d : ℝ) / Fintype.card κ' := div_pos (Nat.cast_pos.mpr hd_pos) hn_pos
        linarith
      have hMU : ∀ i : ι, ∑ j : κ', M i j • U j = 0 := by
        intro i
        ext r
        have hbr : (M *ᵥ (b r).1) i = 0 := congrFun (LinearMap.mem_ker.mp (b r).2) i
        simpa only [U, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] using hbr
      let Srow : ι → Finset κ' := fun i => univ.filter fun j => M i j ≠ 0
      let Mplus : Finset ι := univ.filter fun i => (Srow i).Nonempty
      have hMplus_card : (k : ℝ) * Fintype.card κ' ≤ (q : ℝ) * Mplus.card := by
        have h1 : ∑ j : κ', (univ.filter fun i : ι => M i j ≠ 0).card =
            ∑ i ∈ Mplus, (Srow i).card := by
          have hall : ∑ j : κ', (univ.filter fun i : ι => M i j ≠ 0).card =
              ∑ i : ι, (Srow i).card := by
            simp only [Srow, Finset.card_filter]
            exact Finset.sum_comm
          rw [hall]
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
          simp only [mem_filter, mem_univ, true_and, Finset.not_nonempty_iff_eq_empty] at hi
          simp [hi]
        have hlow : k * Fintype.card κ' ≤ ∑ j : κ', (univ.filter fun i : ι => M i j ≠ 0).card := by
          calc k * Fintype.card κ' = ∑ _j : κ', k := by
                rw [sum_const, card_univ, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun j _ => hM.col_card_ge j
        have hhigh : ∑ i ∈ Mplus, (Srow i).card ≤ q * Mplus.card := by
          calc ∑ i ∈ Mplus, (Srow i).card ≤ ∑ _i ∈ Mplus, q :=
                sum_le_sum fun i _ => hM.row_card_le i
            _ = q * Mplus.card := by rw [sum_const, smul_eq_mul, mul_comm]
        exact_mod_cast hlow.trans (h1 ▸ hhigh)
      have hcore : ∀ ε : ℝ, 0 < ε → ε < (d : ℝ) / Fintype.card κ' →
          2 * (k : ℝ) * Fintype.card κ' / ((q : ℝ) * ((q : ℝ) - 1)) ≤
            (t : ℝ) * (Fintype.card κ' / ((d : ℝ) / Fintype.card κ' - ε) - Fintype.card κ') := by
        intro ε hε hε_lt
        obtain ⟨p, hp, hApd, hlev⟩ := exists_complex_isotropic_weights_ge U hspan hε
        set A_p := ∑ x : κ', (p x : ℂ) • vecMulVec (U x) (star (U x)) with hAp_def
        set B := A_p⁻¹ with hB_def
        have hBpd : B.PosDef := hApd.inv
        let z : κ' → κ' → ℂ := fun j l => star (U j) ⬝ᵥ (B *ᵥ U l)
        let g : κ' → ℝ := fun j => (z j j).re
        have hg_pos : ∀ j, 0 < g j := fun j => hBpd.re_dotProduct_pos (hU_ne j)
        have hg_eq : ∀ j, z j j = (g j : ℂ) := fun j => by
          have hnn := hBpd.posSemidef.dotProduct_mulVec_nonneg (U j)
          exact Complex.ext rfl (Complex.nonneg_iff.mp hnn).2.symm
        have hz_symm : ∀ j l, star (z j l) = z l j := fun j l => by
          calc star (star (U j) ⬝ᵥ (B *ᵥ U l))
              = star (B *ᵥ U l) ⬝ᵥ star (star (U j)) := by
                simp only [dotProduct, star_sum, star_mul', Pi.star_apply]
                exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
            _ = (star (U l) ᵥ* Bᴴ) ⬝ᵥ U j := by rw [star_mulVec, star_star]
            _ = (star (U l) ᵥ* B) ⬝ᵥ U j := by rw [hBpd.isHermitian.eq]
            _ = star (U l) ⬝ᵥ (B *ᵥ U j) := (dotProduct_mulVec _ _ _).symm
        let G : κ' → κ' → ℝ := fun j l => ‖z j l‖ ^ 2 / (g j * g l)
        have hG_nonneg : ∀ j l, 0 ≤ G j l := fun j l =>
          div_nonneg (sq_nonneg _) (mul_pos (hg_pos j) (hg_pos l)).le
        have hG_symm : ∀ j l, G j l = G l j := fun j l => by
          simp only [G, ← hz_symm j l, norm_star, mul_comm (g j)]
        have hG_diag : ∀ j, G j j = 1 := fun j => by
          simp only [G, hg_eq j, Complex.norm_real, Real.norm_of_nonneg (hg_pos j).le, sq]
          exact div_self (mul_pos (hg_pos j) (hg_pos j)).ne'
        have hnorm : ∀ j, ∑ l : κ', (p l * g l) * G j l = 1 := by
          intro j
          have hC : ∑ l : κ', (p l : ℂ) * (z j l * z l j) = (g j : ℂ) := by
            have h1 : ∑ l : κ', (p l : ℂ) * (z j l * z l j) =
                star (B *ᵥ U j) ⬝ᵥ (A_p *ᵥ (B *ᵥ U j)) := by
              rw [hAp_def, dotProduct_sum_smul_vecMulVec_star_mulVec]
              refine sum_congr rfl fun l _ => ?_
              have hleft : star (B *ᵥ U j) ⬝ᵥ U l = z j l := by
                rw [star_mulVec, hBpd.isHermitian.eq, ← dotProduct_mulVec]
              rw [hleft, mul_assoc]
            rw [h1, mulVec_mulVec, show A_p * B =
              1 from mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by
              have h := det_eq_ofReal_re_of_posDef hApd
              rw [h.1]; exact_mod_cast h.2.ne')), one_mulVec]
            have h2 : star (B *ᵥ U j) ⬝ᵥ U j = z j j := by
              rw [star_mulVec, hBpd.isHermitian.eq, ← dotProduct_mulVec]
            rw [h2, hg_eq j]
          have hR : ∑ l : κ', p l * ‖z j l‖ ^ 2 = g j := by
            have hre := congrArg Complex.re hC
            rw [Complex.ofReal_re] at hre
            rw [← hre, Complex.re_sum]
            refine sum_congr rfl fun l _ => ?_
            rw [← hz_symm j l, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
              ← Complex.ofReal_mul, Complex.ofReal_re]
          calc ∑ l : κ', (p l * g l) * G j l
              = ∑ l : κ', p l * ‖z j l‖ ^ 2 / g j := by
                refine sum_congr rfl fun l _ => ?_
                have hgl := (hg_pos l).ne'
                have hgj := (hg_pos j).ne'
                simp only [G]; field_simp
            _ = (∑ l : κ', p l * ‖z j l‖ ^ 2) / g j := (sum_div _ _ _).symm
            _ = 1 := by rw [hR, div_self (hg_pos j).ne']
        have hdenom_pos : 0 < (d : ℝ) / Fintype.card κ' - ε := sub_pos.mpr hε_lt
        have hupper : ∑ j : κ', ∑ l ∈ univ.erase j, G j l ≤
            Fintype.card κ' / ((d : ℝ) / Fintype.card κ' - ε) - Fintype.card κ' := by
          have hrow : ∀ j, ∑ l : κ', G j l ≤ 1 / ((d : ℝ) / Fintype.card κ' - ε) := by
            intro j
            rw [le_div_iff₀ hdenom_pos, mul_comm]
            calc ((d : ℝ) / Fintype.card κ' - ε) * ∑ l, G j l
                = ∑ l, ((d : ℝ) / Fintype.card κ' - ε) * G j l := mul_sum _ _ _
              _ ≤ ∑ l, (p l * g l) * G j l := sum_le_sum fun l _ =>
                  mul_le_mul_of_nonneg_right (hlev l) (hG_nonneg j l)
              _ = 1 := hnorm j
          have htot : ∑ j : κ', ∑ l : κ', G j l ≤
              Fintype.card κ' / ((d : ℝ) / Fintype.card κ' - ε) := by
            calc ∑ j : κ', ∑ l : κ', G j l
                ≤ ∑ _j : κ', (1 / ((d : ℝ) / Fintype.card κ' - ε)) :=
                  sum_le_sum fun j _ => hrow j
              _ = Fintype.card κ' / ((d : ℝ) / Fintype.card κ' - ε) := by
                  rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]
          have hdiag_split : ∀ j : κ',
              ∑ l : κ', G j l = 1 + ∑ l ∈ univ.erase j, G j l := fun j => by
            rw [← add_sum_erase univ (G j) (mem_univ j), hG_diag j]
          have hsplit_sum : ∑ j : κ', ∑ l : κ', G j l =
              Fintype.card κ' + ∑ j : κ', ∑ l ∈ univ.erase j, G j l := by
            simp_rw [hdiag_split, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
          linarith
        have hrow_low : ∀ i ∈ Mplus,
            2 / ((q : ℝ) - 1) ≤ ∑ x ∈ (Srow i).offDiag, G x.1 x.2 := by
          intro i hi
          have hSi_ne : (Srow i).Nonempty := (mem_filter.mp hi).2
          obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Srow i)
            (fun j => ‖M i j‖ * √(g j)) hSi_ne
          have hMj₀ : M i j₀ ≠ 0 := (mem_filter.mp hj₀).2
          have hsum_Si : ∑ j ∈ Srow i, M i j • U j = 0 := by
            rw [← hMU i]
            exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
              have hj0 : M i j = 0 := by
                by_contra hne0
                exact hj (mem_filter.mpr ⟨mem_univ j, hne0⟩)
              rw [hj0, zero_smul]
          have hdot0 : ∑ j ∈ Srow i, M i j * z j₀ j = 0 := by
            have h := congrArg (fun v : Fin d → ℂ => star (U j₀) ⬝ᵥ (B *ᵥ v)) hsum_Si
            simp only [mulVec_zero, dotProduct_zero, mulVec_sum, dotProduct_sum, mulVec_smul,
              dotProduct_smul, smul_eq_mul] at h
            exact h
          have hsplit := Finset.add_sum_erase (Srow i) (fun j => M i j * z j₀ j) hj₀
          rw [hdot0] at hsplit
          have heq : M i j₀ * (g j₀ : ℂ) = - ∑ l ∈ (Srow i).erase j₀, M i l * z j₀ l := by
            rw [← hg_eq j₀]; exact eq_neg_of_add_eq_zero_left hsplit
          have h1_le : 1 ≤ ∑ l ∈ (Srow i).erase j₀, √(G j₀ l) := by
            have hbound : ‖M i j₀‖ * g j₀ ≤
                (‖M i j₀‖ * g j₀) * ∑ l ∈ (Srow i).erase j₀, √(G j₀ l) := by
              calc ‖M i j₀‖ * g j₀
                  = ‖M i j₀ * (g j₀ : ℂ)‖ := by
                    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg_pos j₀).le]
                _ = ‖∑ l ∈ (Srow i).erase j₀, M i l * z j₀ l‖ := by rw [heq, norm_neg]
                _ ≤ ∑ l ∈ (Srow i).erase j₀, ‖M i l * z j₀ l‖ := norm_sum_le _ _
                _ = ∑ l ∈ (Srow i).erase j₀, (‖M i l‖ * √(g l)) * (‖z j₀ l‖ / √(g l)) := by
                    refine sum_congr rfl fun l _ => ?_
                    rw [norm_mul]
                    have hs : √(g l) ≠ 0 := (Real.sqrt_pos.mpr (hg_pos l)).ne'
                    field_simp
                _ ≤ ∑ l ∈ (Srow i).erase j₀, (‖M i j₀‖ * √(g j₀)) * (‖z j₀ l‖ / √(g l)) := by
                    refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_right
                      (hmax l (mem_of_mem_erase hl))
                      (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
                _ = (‖M i j₀‖ * g j₀) * ∑ l ∈ (Srow i).erase j₀, √(G j₀ l) := by
                    rw [mul_sum]
                    refine sum_congr rfl fun l _ => ?_
                    have hs0 : √(g j₀) ≠ 0 := (Real.sqrt_pos.mpr (hg_pos j₀)).ne'
                    have hsl : √(g l) ≠ 0 := (Real.sqrt_pos.mpr (hg_pos l)).ne'
                    have hsq : √(g j₀) * √(g j₀) = g j₀ := Real.mul_self_sqrt (hg_pos j₀).le
                    calc ‖M i j₀‖ * √(g j₀) * (‖z j₀ l‖ / √(g l))
                        = ‖M i j₀‖ * (√(g j₀) * √(g j₀)) *
                            (‖z j₀ l‖ / (√(g j₀) * √(g l))) := by field_simp
                      _ = ‖M i j₀‖ * g j₀ * √(G j₀ l) := by
                          rw [hsq]
                          simp only [G, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
                            Real.sqrt_mul (hg_pos j₀).le]
            have hpos : 0 < ‖M i j₀‖ * g j₀ := mul_pos (norm_pos_iff.mpr hMj₀) (hg_pos j₀)
            nlinarith
          have hcs : 1 ≤ (((Srow i).erase j₀).card : ℝ) * ∑ l ∈ (Srow i).erase j₀, G j₀ l := by
            have hsq := sq_sum_le_card_mul_sum_sq (s := (Srow i).erase j₀)
              (f := fun l => √(G j₀ l))
            have hsq' : ∑ l ∈ (Srow i).erase j₀, √(G j₀ l) ^ 2 =
                ∑ l ∈ (Srow i).erase j₀, G j₀ l :=
              sum_congr rfl fun l _ => Real.sq_sqrt (hG_nonneg j₀ l)
            rw [hsq'] at hsq
            nlinarith [h1_le, hsq]
          have hcard_er : (((Srow i).erase j₀).card : ℝ) ≤ (q : ℝ) - 1 := by
            have h1 : ((Srow i).erase j₀).card + 1 = (Srow i).card :=
              Finset.card_erase_add_one hj₀
            have h2 : (Srow i).card ≤ q := hM.row_card_le i
            have h3 : (((Srow i).erase j₀).card : ℝ) + 1 ≤ q := by exact_mod_cast (h1 ▸ h2)
            linarith
          have hhalf : 1 / ((q : ℝ) - 1) ≤ ∑ l ∈ (Srow i).erase j₀, G j₀ l := by
            rw [div_le_iff₀ hq1_pos]
            have hsum_nn : 0 ≤ ∑ l ∈ (Srow i).erase j₀, G j₀ l :=
              sum_nonneg fun l _ => hG_nonneg j₀ l
            nlinarith [mul_le_mul_of_nonneg_right hcard_er hsum_nn]
          let A1 : Finset (κ' × κ') := ((Srow i).erase j₀).image fun l => (j₀, l)
          let A2 : Finset (κ' × κ') := ((Srow i).erase j₀).image fun l => (l, j₀)
          have hdisj : Disjoint A1 A2 := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases mem_image.mp hx1 with ⟨l₁, hl₁, rfl⟩
            rcases mem_image.mp hx2 with ⟨l₂, _, heq2⟩
            exact (ne_of_mem_erase hl₁) (Prod.mk.inj heq2).2.symm
          have hsub : A1 ∪ A2 ⊆ (Srow i).offDiag := by
            intro x hx
            rcases mem_union.mp hx with hx1 | hx2
            · rcases mem_image.mp hx1 with ⟨l, hl, rfl⟩
              exact mem_offDiag.mpr ⟨hj₀, mem_of_mem_erase hl, (ne_of_mem_erase hl).symm⟩
            · rcases mem_image.mp hx2 with ⟨l, hl, rfl⟩
              exact mem_offDiag.mpr ⟨mem_of_mem_erase hl, hj₀, ne_of_mem_erase hl⟩
          have hsum_A1 : ∑ x ∈ A1, G x.1 x.2 = ∑ l ∈ (Srow i).erase j₀, G j₀ l := by
            rw [sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
          have hsum_A2 : ∑ x ∈ A2, G x.1 x.2 = ∑ l ∈ (Srow i).erase j₀, G j₀ l := by
            rw [sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
            exact sum_congr rfl fun l _ => hG_symm l j₀
          have hle_off : ∑ x ∈ A1 ∪ A2, G x.1 x.2 ≤ ∑ x ∈ (Srow i).offDiag, G x.1 x.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hG_nonneg x.1 x.2
          rw [sum_union hdisj, hsum_A1, hsum_A2] at hle_off
          have htwo : 2 / ((q : ℝ) - 1) = 1 / ((q : ℝ) - 1) + 1 / ((q : ℝ) - 1) := by ring
          linarith
        have hdouble : ∑ i ∈ Mplus, ∑ x ∈ (Srow i).offDiag, G x.1 x.2 ≤
            (t : ℝ) * ∑ j : κ', ∑ l ∈ univ.erase j, G j l := by
          have hswap : ∑ i ∈ Mplus, ∑ x ∈ (Srow i).offDiag, G x.1 x.2 =
              ∑ x ∈ (univ : Finset κ').offDiag,
                ((Mplus.filter fun i => x ∈ (Srow i).offDiag).card : ℝ) * G x.1 x.2 := by
            trans ∑ i ∈ Mplus, ∑ x ∈ (univ : Finset κ').offDiag,
                if x ∈ (Srow i).offDiag then G x.1 x.2 else 0
            · refine sum_congr rfl fun i _ => ?_
              rw [← sum_filter]
              congr 1; ext x
              simp only [mem_filter, mem_offDiag, mem_univ, true_and]
              exact ⟨fun h => ⟨h.2.2, h⟩, fun h => h.2⟩
            · rw [sum_comm]
              refine sum_congr rfl fun x _ => ?_
              rw [← sum_filter, sum_const, nsmul_eq_mul]
          rw [hswap]
          have hterm_le : ∀ x ∈ (univ : Finset κ').offDiag,
              ((Mplus.filter fun i => x ∈ (Srow i).offDiag).card : ℝ) * G x.1 x.2 ≤
                (t : ℝ) * G x.1 x.2 := by
            intro x hx
            refine mul_le_mul_of_nonneg_right ?_ (hG_nonneg x.1 x.2)
            have hne_x : x.1 ≠ x.2 := (mem_offDiag.mp hx).2.2
            have hsub_t : Mplus.filter (fun i => x ∈ (Srow i).offDiag) ⊆
                univ.filter fun i => M i x.1 ≠ 0 ∧ M i x.2 ≠ 0 := by
              intro i hi
              have hxS := (mem_filter.mp hi).2
              rcases mem_offDiag.mp hxS with ⟨h1, h2, _⟩
              exact mem_filter.mpr ⟨mem_univ i, (mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
            exact_mod_cast (card_le_card hsub_t).trans (hM.col_inter_le x.1 x.2 hne_x)
          calc ∑ x ∈ (univ : Finset κ').offDiag,
                ((Mplus.filter fun i => x ∈ (Srow i).offDiag).card : ℝ) * G x.1 x.2
              ≤ ∑ x ∈ (univ : Finset κ').offDiag, (t : ℝ) * G x.1 x.2 :=
                sum_le_sum hterm_le
            _ = (t : ℝ) * ∑ x ∈ (univ : Finset κ').offDiag, G x.1 x.2 := (mul_sum _ _ _).symm
            _ = (t : ℝ) * ∑ j : κ', ∑ l ∈ univ.erase j, G j l := by
                congr 1
                have hoff : (univ : Finset κ').offDiag =
                    (univ ×ˢ univ).filter (fun x : κ' × κ' => x.1 ≠ x.2) := by
                  ext x; simp [mem_offDiag]
                rw [hoff, Finset.sum_filter, Finset.sum_product]
                refine sum_congr rfl fun j _ => ?_
                rw [← Finset.sum_filter]
                congr 1; ext l; simp [ne_comm]
        have hsum_low : 2 * (Mplus.card : ℝ) / ((q : ℝ) - 1) ≤
            ∑ i ∈ Mplus, ∑ x ∈ (Srow i).offDiag, G x.1 x.2 := by
          calc 2 * (Mplus.card : ℝ) / ((q : ℝ) - 1)
              = ∑ _i ∈ Mplus, 2 / ((q : ℝ) - 1) := by
                rw [sum_const, nsmul_eq_mul]; ring
            _ ≤ _ := sum_le_sum hrow_low
        have hlow_k : 2 * (k : ℝ) * Fintype.card κ' / ((q : ℝ) * ((q : ℝ) - 1)) ≤
            2 * (Mplus.card : ℝ) / ((q : ℝ) - 1) := by
          rw [div_le_div_iff₀ (mul_pos hq_pos hq1_pos) hq1_pos]
          nlinarith [hMplus_card]
        exact hlow_k.trans (hsum_low.trans (hdouble.trans
          (mul_le_mul_of_nonneg_left hupper ht_pos.le)))
      have hlim : 2 * (k : ℝ) * Fintype.card κ' / ((q : ℝ) * ((q : ℝ) - 1)) ≤
          (t : ℝ) * (Fintype.card κ' / ((d : ℝ) / Fintype.card κ') - Fintype.card κ') := by
        set r : ℝ := (d : ℝ) / Fintype.card κ'
        have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr hd_pos) hn_pos
        by_contra! hlt
        set gap := 2 * (k : ℝ) * Fintype.card κ' / ((q : ℝ) * ((q : ℝ) - 1)) -
          (t : ℝ) * (Fintype.card κ' / r - Fintype.card κ')
        have hgap : 0 < gap := sub_pos.mpr hlt
        set ε := min (r / 2) (gap * r ^ 2 / (4 * (t : ℝ) * Fintype.card κ' + 1))
        have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
        have hε_half : ε ≤ r / 2 := min_le_left _ _
        have hε_lt : ε < r := by linarith
        have hc := hcore ε hε_pos hε_lt
        have hdiff : Fintype.card κ' / (r - ε) - Fintype.card κ' / r =
            Fintype.card κ' * ε / ((r - ε) * r) := by
          have hr1 : r - ε ≠ 0 := (sub_pos.mpr hε_lt).ne'
          field_simp; ring
        have hbound : (t : ℝ) * (Fintype.card κ' / (r - ε) - Fintype.card κ' / r) ≤ gap / 2 := by
          rw [hdiff]
          have hden : r ^ 2 / 2 ≤ (r - ε) * r := by nlinarith
          have hε2 : ε ≤ gap * r ^ 2 / (4 * (t : ℝ) * Fintype.card κ' + 1) := min_le_right _ _
          have h1 : (t : ℝ) * (Fintype.card κ' * ε / ((r - ε) * r)) ≤
              (t : ℝ) * (Fintype.card κ' * ε / (r ^ 2 / 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          have h2 : (t : ℝ) * (Fintype.card κ' * ε / (r ^ 2 / 2)) =
              (2 * (t : ℝ) * Fintype.card κ') * ε / r ^ 2 := by field_simp
          rw [h2] at h1
          have h3 : (2 * (t : ℝ) * Fintype.card κ') * ε ≤ gap / 2 * r ^ 2 := by
            have hden4 : 0 < 4 * (t : ℝ) * Fintype.card κ' + 1 := by positivity
            have h4 : (4 * (t : ℝ) * Fintype.card κ' + 1) * ε ≤ gap * r ^ 2 :=
              (le_div_iff₀' hden4).mp hε2
            nlinarith [mul_pos hε_pos (show (0 : ℝ) < 1 by norm_num)]
          exact h1.trans ((div_le_iff₀ (sq_pos_of_pos hr_pos)).mpr h3)
        linarith
      have hdiv : (Fintype.card κ' : ℝ) / ((d : ℝ) / Fintype.card κ') =
          (Fintype.card κ' : ℝ) ^ 2 / (d : ℝ) := by
        have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
        field_simp
      rw [hdiv] at hlim
      have hlim2 : 2 * (k : ℝ) / ((q : ℝ) * ((q : ℝ) - 1) * (t : ℝ)) ≤
          (Fintype.card κ' : ℝ) / (d : ℝ) - 1 := by
        have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd_pos).ne'
        have hden : 0 < (q : ℝ) * ((q : ℝ) - 1) * (t : ℝ) := by positivity
        rw [div_le_iff₀ hden]
        have hlim' : 2 * (k : ℝ) * Fintype.card κ' ≤
            ((q : ℝ) * ((q : ℝ) - 1) * (t : ℝ)) *
              ((Fintype.card κ' : ℝ) ^ 2 / (d : ℝ) - Fintype.card κ') := by
          have := (div_le_iff₀ (mul_pos hq_pos hq1_pos)).mp hlim
          linarith
        have hfac : ((Fintype.card κ' : ℝ) ^ 2 / (d : ℝ) - Fintype.card κ') =
            Fintype.card κ' * ((Fintype.card κ' : ℝ) / (d : ℝ) - 1) := by field_simp
        rw [hfac] at hlim'
        nlinarith [hn_pos]
      have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have hlim3 : α ≤ (Fintype.card κ' : ℝ) / (d : ℝ) := by rw [hα_def]; linarith
      exact (le_div_iff₀' hd_rpos).mp hlim3
    · push Not at hspan
      obtain ⟨S, hS⟩ := hspan
      have hS_ne : S.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        subst h
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hS
        exact not_lt_of_ge (Nat.cast_nonneg _) hS
      let T : Finset κ' := Sᶜ
      have hT_card : T.card < n := by
        rw [← hcard]
        have hsum : S.card + T.card = Fintype.card κ' := Finset.card_add_card_compl S
        have hS_pos : 0 < S.card := hS_ne.card_pos
        omega
      let MT : Matrix ι T ℂ := M.submatrix id Subtype.val
      have hMT : IsDesignMatrix MT q k t := isDesignMatrix_submatrix_cols hM T
      have hker_eq := finrank_ker_eq_add_submatrix M b S
      set dT := Module.finrank ℂ (LinearMap.ker MT.mulVecLin)
      have hdT_gt : (d : ℝ) / Fintype.card κ' * T.card < dT := by
        have hsum : (S.card : ℝ) + (T.card : ℝ) = Fintype.card κ' := by
          exact_mod_cast Finset.card_add_card_compl S
        have hd_eq : (d : ℝ) = (dT : ℝ) +
            (Module.finrank ℂ (Submodule.span ℂ ((fun j => U j) '' (S : Set κ'))) : ℝ) := by
          exact_mod_cast hker_eq
        have hcancel : (d : ℝ) / Fintype.card κ' * ((S.card : ℝ) + (T.card : ℝ)) = d := by
          rw [hsum, div_mul_cancel₀ _ hn_pos.ne']
        linarith
      have hT_pos : (0 : ℝ) < T.card := by
        by_contra h
        push Not at h
        have hT0 : T.card = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
        have hdT0 : dT = 0 := by
          have : IsEmpty T := by
            rw [← Fintype.card_eq_zero_iff, Fintype.card_coe]; exact hT0
          exact Module.finrank_zero_of_subsingleton
        rw [hdT0, hT0, Nat.cast_zero, mul_zero] at hdT_gt
        exact lt_irrefl _ hdT_gt
      have hIH := ih T.card hT_card (κ' := T) (Fintype.card_coe T) MT hMT
      rw [Fintype.card_coe] at hIH
      have hstep : (d : ℝ) / Fintype.card κ' * (T.card : ℝ) * α < (T.card : ℝ) := by
        calc (d : ℝ) / Fintype.card κ' * (T.card : ℝ) * α
            < (dT : ℝ) * α := mul_lt_mul_of_pos_right hdT_gt hα_pos
          _ ≤ (T.card : ℝ) := hIH
      have hstep2 : (d : ℝ) / Fintype.card κ' * α < 1 := by nlinarith
      have : (d : ℝ) * α < Fintype.card κ' := by
        have := mul_lt_mul_of_pos_right hstep2 hn_pos
        rw [one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hn_pos.ne'] at this
        exact this
      exact this.le

end Papers.arxiv_2202_04932

end
