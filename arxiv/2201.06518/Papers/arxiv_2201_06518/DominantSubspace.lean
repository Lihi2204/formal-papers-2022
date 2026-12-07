module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quirin Aumann, Steffen W. R. Werner,
   "Structured model order reduction for vibro-acoustic problems using interpolation and
   balancing methods", arXiv:2201.06518v1, https://arxiv.org/abs/2201.06518, DOI:
   https://doi.org/10.1016/j.jsv.2022.117363. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06518.BalancedTruncation

/-!
# Dominant Singular Subspaces and Second-Order Balanced Truncation Witnesses

Dominant singular-subspace SVD truncation with exact Euclidean `L²` spectral projection error,
rank-exact column-space recovery, one-sided Gramian balanced truncation symmetry and
positive-definiteness preservation, a concrete `Fin 2` Hurwitz-stable SPD counterexample to the
untransposed structure-recovery coupling factor `S = W_p * V_v`, and a concrete `Fin 2 → Fin 1`
second-order balanced truncation reduction witness under standard Lean axioms.

## Main declarations

* `dominantSubspaceSVD`, `dominantSubspaceSVD_def`, `isOrthonormalCols_dominantSubspaceSVD`,
  `dominantSubspaceSVD_proj_opNorm_eq`, `dominantSubspaceSVD_proj_opNorm_le`,
  `range_le_dominantSubspaceSVD_of_rank_le`, `dominantSubspaceSVD_oneSided_posDef`.
* `sobtSO_literal_S_transfer_ne_fin_two`, `sobt_reduction_witness_fin_two`.

## Source correspondence

Formalizes the dominant-subspace and structure-recovery analysis of Section 3.4 (Table 1 Row 8,
Equation (18), `sections/mor.tex` lines 501–607) and the one-sided Gramian
balancing projections of Section 4.1 (`sections/numerics.tex` lines 194–202) of Q. Aumann and
S. W. R. Werner, *Structured model order reduction for vibro-acoustic problems using interpolation
and balancing methods* (`arXiv:2201.06518v1`).

## Formalization notes

In Equation (18) (`sections/mor.tex`, line 593 of `arXiv:2201.06518v1`), the
coupling matrix is printed as `S = W_p V_v` without transposing `W_p` (and `T_v` omits the
transpose superscript in Table 1 Row 8, `sections/mor.tex` line 507). Even when `n = r = 2` so that
`S_lit = W_p * V_v` is conformable and invertible on a Hurwitz-stable, controllable, observable
SPD second-order system, `sobtSO_literal_S_transfer_ne_fin_two` proves that `S_lit` fails to
recover the block-diagonal Petrov–Galerkin projected companion transfer function, whereas
`sobtSOS W_p V_v = W_pᵀ * V_v` recovers it at every complex frequency
(`sobtSO_transfer_eq_companion_projected`).
-/

public section

namespace Papers.arxiv_2201_06518

open Matrix

/-! ### 1. Dominant Singular Subspaces and One-Sided SOBT -/

section DominantSubspace
open scoped Matrix.Norms.L2Operator

/-- Dominant rank-`r` left singular subspace basis `U₁` of `D : CompactSVD n q (min n q)`. -/
def dominantSubspaceSVD {n q r : ℕ} (D : CompactSVD n q (min n q)) (hr : r ≤ min n q) :
    Matrix (Fin n) (Fin r) ℝ := svdTruncU D hr

/-- Definitional expansion of `dominantSubspaceSVD`. -/
theorem dominantSubspaceSVD_def {n q r : ℕ} (D : CompactSVD n q (min n q)) (hr : r ≤ min n q) :
    dominantSubspaceSVD D hr = svdTruncU D hr := by rfl

/-- Column orthonormality `(dominantSubspaceSVD D hr)ᵀ * dominantSubspaceSVD D hr = 1`. -/
theorem isOrthonormalCols_dominantSubspaceSVD {n q r : ℕ} {D : CompactSVD n q (min n q)}
    {X : Matrix (Fin n) (Fin q) ℝ} (hD : D.IsOrderedThinSVD X) (hr : r ≤ min n q) :
    (dominantSubspaceSVD D hr).IsOrthonormalCols := by
  rw [dominantSubspaceSVD_def]
  exact isOrthonormalCols_svdTruncU (D.isOrderedThinSVD_def X |>.mp hD).1 hr

private theorem dominantSubspaceSVD_residual_eq {n q r : ℕ} {D : CompactSVD n q (min n q)}
    {X : Matrix (Fin n) (Fin q) ℝ} (hD : D.IsOrderedThinSVD X) (hr : r ≤ min n q) :
    let V := dominantSubspaceSVD D hr
    X - (V * Vᵀ) * X = CompactSVD.eval ⟨D.U, fun k ↦ if (k : ℕ) < r then 0 else D.s k, D.V⟩ := by
  intro V; have hDc := (D.isOrderedThinSVD_def X |>.mp hD).1
  have hproj : (V * Vᵀ) * X =
      CompactSVD.eval ⟨svdTruncU D hr, fun l ↦ D.s (Fin.castLE hr l), svdTruncT D hr⟩ := by
    dsimp [V]; rw [Matrix.mul_assoc, dominantSubspaceSVD_def, svdTruncU_transpose_mul hDc hr,
      CompactSVD.eval_def, ← svdTruncSigma_def, Matrix.mul_assoc]
  rw [hproj, (D.isCompactSVD_def X |>.mp hDc).2.2.2]; refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.sub_apply, CompactSVD.eval_apply, CompactSVD.eval_apply, CompactSVD.eval_apply]
  have hsub_sum :
      (∑ l : Fin r, (svdTruncU D hr) i l * D.s (Fin.castLE hr l) * (svdTruncT D hr) j l) =
        ∑ k : Fin (min n q), if (k : ℕ) < r then D.U i k * D.s k * D.V j k else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun l _ ↦ Fin.castLE hr l)
      (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
      (fun _ _ _ _ hab ↦ Fin.castLE_injective hr hab)
      (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ by simp [svdTruncU_def, svdTruncT_def])
  rw [hsub_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only; split_ifs <;> ring

/-- **Exact spectral projection error of `dominantSubspaceSVD`**: for `r < min n q`, the Euclidean
operator norm of `X - (V * Vᵀ) * X` equals the `(r + 1)`-st singular value `D.s ⟨r, hr_lt⟩`. -/
theorem dominantSubspaceSVD_proj_opNorm_eq {n q r : ℕ} {D : CompactSVD n q (min n q)}
    {X : Matrix (Fin n) (Fin q) ℝ} (hD : D.IsOrderedThinSVD X) (hr_lt : r < min n q) :
    let V := dominantSubspaceSVD D (le_of_lt hr_lt)
    ‖X - (V * Vᵀ) * X‖ = D.s ⟨r, hr_lt⟩ := by
  intro V; let m := min n q; have hm : 0 < m := Nat.zero_lt_of_lt hr_lt
  have hDc := (D.isOrderedThinSVD_def X |>.mp hD).1
  have hanti := (D.isOrderedThinSVD_def X |>.mp hD).2
  have hs_nonneg := (D.isCompactSVD_def X |>.mp hDc).2.2.1
  let s_tail : Fin m → ℝ := fun k ↦ if (k : ℕ) < r then 0 else D.s k
  let σ : Fin m ≃ Fin m :=
    { toFun := fun i ↦ if h : i.1 + r < m then ⟨i.1 + r, h⟩ else ⟨i.1 + r - m, by omega⟩
      invFun := fun k ↦ if h : r ≤ k.1 then ⟨k.1 - r, by omega⟩ else ⟨k.1 + m - r, by omega⟩
      left_inv := fun i ↦ by
        ext; by_cases h1 : i.1 + r < m <;> simp only [h1, ↓reduceDIte] <;>
          split_ifs <;> dsimp only <;> omega
      right_inv := fun k ↦ by
        ext; by_cases h1 : r ≤ k.1 <;> simp only [h1, ↓reduceDIte] <;>
          split_ifs <;> dsimp only <;> omega }
  let D_rem : CompactSVD n q m := ⟨D.U.submatrix id σ, s_tail ∘ σ, D.V.submatrix id σ⟩
  have horth_perm : ∀ {p : ℕ} {Q : Matrix (Fin p) (Fin m) ℝ},
      Q.IsOrthonormalCols → (Q.submatrix id σ).IsOrthonormalCols := fun {p} {Q} hQ ↦ by
    rw [isOrthonormalCols_iff] at hQ ⊢; refine Matrix.ext fun i j ↦ ?_
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, σ.injective.eq_iff] using congrFun (congrFun hQ (σ i)) (σ j)
  have hD_rem : D_rem.IsOrderedThinSVD (X - (V * Vᵀ) * X) := by
    rw [CompactSVD.isOrderedThinSVD_iff, CompactSVD.isCompactSVD_def]
    refine ⟨⟨horth_perm (D.isCompactSVD_def X |>.mp hDc).1,
      horth_perm (D.isCompactSVD_def X |>.mp hDc).2.1, fun i ↦ ?_, ?_⟩, fun i j hij ↦ ?_⟩
    · dsimp [D_rem, s_tail]; split_ifs; exacts [le_rfl, hs_nonneg _]
    · rw [dominantSubspaceSVD_residual_eq hD (le_of_lt hr_lt)]; refine Matrix.ext fun a b ↦ ?_
      rw [CompactSVD.eval_apply, CompactSVD.eval_apply]
      exact (Equiv.sum_comp σ fun k ↦ D.U a k * s_tail k * D.V b k).symm
    · dsimp [D_rem, s_tail, σ]; by_cases hj : j.1 + r < m
      · have hi : i.1 + r < m := lt_of_le_of_lt (Nat.add_le_add_right hij r) hj
        have hnr_j : ¬ (j.1 + r < r) := by omega
        have hnr_i : ¬ (i.1 + r < r) := by omega
        simp only [hj, hi, ↓reduceDIte, hnr_j, hnr_i, ↓reduceIte]
        exact hanti (show (⟨i.1 + r, hi⟩ : Fin m) ≤ ⟨j.1 + r, hj⟩ from Nat.add_le_add_right hij r)
      · have hlt_j : j.1 + r - m < r := by omega
        simp only [hj, ↓reduceDIte, hlt_j, ↓reduceIte]
        split_ifs <;> first | exact le_rfl | exact hs_nonneg _
  have hs0 : D_rem.s ⟨0, hm⟩ = D.s ⟨r, hr_lt⟩ := by
    have h0lt : 0 + r < m := by rw [Nat.zero_add]; exact hr_lt
    have hnr : ¬ (0 + r < r) := by omega
    dsimp [D_rem, s_tail, σ]; simp only [h0lt, ↓reduceDIte, hnr, ↓reduceIte]
    congr 1; exact Fin.ext (Nat.zero_add r)
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, ← hD_rem.singularValues_zero_eq_l2_opNorm hm,
    hs0]

/-- Spectral operator-norm bound `‖X - (V * Vᵀ) * X‖ ≤ D.s ⟨r, hr_lt⟩` for `dominantSubspaceSVD`.
-/
theorem dominantSubspaceSVD_proj_opNorm_le {n q r : ℕ} {D : CompactSVD n q (min n q)}
    {X : Matrix (Fin n) (Fin q) ℝ} (hD : D.IsOrderedThinSVD X) (hr_lt : r < min n q) :
    ‖X - (dominantSubspaceSVD D (le_of_lt hr_lt) *
      (dominantSubspaceSVD D (le_of_lt hr_lt))ᵀ) * X‖ ≤ D.s ⟨r, hr_lt⟩ :=
  (dominantSubspaceSVD_proj_opNorm_eq hD hr_lt).le

/-- **Exact column-space inclusion**: when `X.rank ≤ r`, the column space of `X` is contained in
the column space of `dominantSubspaceSVD D hr`. -/
theorem range_le_dominantSubspaceSVD_of_rank_le {n q r : ℕ} {D : CompactSVD n q (min n q)}
    {X : Matrix (Fin n) (Fin q) ℝ} (hD : D.IsOrderedThinSVD X) (hr : r ≤ min n q)
    (hrank : X.rank ≤ r) :
    LinearMap.range X.mulVecLin ≤ LinearMap.range (dominantSubspaceSVD D hr).mulVecLin := by
  have hs_nonneg := (D.isCompactSVD_def X |>.mp (D.isOrderedThinSVD_def X |>.mp hD).1).2.2.1
  have htail : ∀ k : Fin (min n q), (if (k : ℕ) < r then 0 else D.s k) = 0 := fun k ↦ by
    split_ifs with hk; · rfl
    · exact le_antisymm (not_lt.mp (by rw [hD.singularValues_pos_iff_lt_rank k]; omega))
        (hs_nonneg k)
  have hres := dominantSubspaceSVD_residual_eq hD hr; dsimp only at hres
  have heval0 : CompactSVD.eval ⟨D.U, fun k ↦ if (k : ℕ) < r then 0 else D.s k, D.V⟩ = 0 := by
    refine Matrix.ext fun a b ↦ ?_; simp [CompactSVD.eval_apply, htail]
  rw [heval0, sub_eq_zero] at hres; rintro _ ⟨z, rfl⟩
  exact ⟨((dominantSubspaceSVD D hr)ᵀ * X) *ᵥ z, by
    simp only [mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, ← hres]⟩

/-- **One-sided Gramian SOBT structure preservation**: setting `W = V := dominantSubspaceSVD D hr`
preserves symmetry and positive definiteness for any real system matrix `A`. -/
theorem dominantSubspaceSVD_oneSided_posDef {n q r : ℕ} {D : CompactSVD n q (min n q)}
    {X : Matrix (Fin n) (Fin q) ℝ} (hD : D.IsOrderedThinSVD X) (hr : r ≤ min n q) :
    let V := dominantSubspaceSVD D hr
    (∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm → (Vᵀ * A * V).IsSymm) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef → (Vᵀ * A * V).PosDef) := by
  intro V
  have hVV : Vᵀ * V = 1 := isOrthonormalCols_iff.mp (isOrthonormalCols_dominantSubspaceSVD hD hr)
  have hinj : Function.Injective V.mulVec := fun u v huv ↦ by
    calc u = (Vᵀ * V) *ᵥ u := by rw [hVV, one_mulVec]
      _ = Vᵀ *ᵥ (V *ᵥ v) := by rw [← mulVec_mulVec, huv]
      _ = v := by rw [mulVec_mulVec, hVV, one_mulVec]
  refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
  · rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  · rw [← conjTranspose_eq_transpose_of_trivial]; exact hA.conjTranspose_mul_mul_same hinj
end DominantSubspace

/-! ### 2. Discrepancy Counterexample (`Fin 2`) and `Fin 2 → Fin 1` Reduction Witness -/

section SOBTWitnesses

private theorem map_ofReal_mul {a b c : Type*} [Fintype b] (X : Matrix a b ℝ) (Y : Matrix b c ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  refine Matrix.ext fun i j ↦ ?_; simp [Matrix.mul_apply]

private theorem map_ofReal_nonsing_inv {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {S : Matrix ρ ρ ℝ} (hS : IsUnit S) : (S.map Complex.ofReal)⁻¹ = (S⁻¹).map Complex.ofReal := by
  apply inv_eq_right_inv
  rw [← map_ofReal_mul, mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS)]
  refine Matrix.ext fun i j ↦ ?_; by_cases h : i = j <;> simp [h, Matrix.one_apply]

private def witnessSobDp : CompactSVD 4 4 (min 4 4) :=
  ⟨(1 : Matrix (Fin 4) (Fin 4) ℝ), ![15, 5, 0, 0], (1 : Matrix (Fin 4) (Fin 4) ℝ)⟩

private noncomputable def witnessSobDvU : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 3 / 5 | 0, 2 => -4 / 5
    | 1, 1 => 4 / 5 | 1, 3 => -3 / 5
    | 2, 0 => 4 / 5 | 2, 2 => 3 / 5
    | 3, 1 => 3 / 5 | 3, 3 => 4 / 5
    | _, _ => 0

private def witnessSobDvV : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 => 1 | 1, 3 => 1 | 2, 0 => 1 | 3, 1 => 1 | _, _ => 0

private noncomputable def witnessSobDv : CompactSVD 4 4 (min 4 4) :=
  ⟨witnessSobDvU, ![12, 3, 0, 0], witnessSobDvV⟩

private theorem isOrderedThinSVD_witnessSobDp :
    witnessSobDp.IsOrderedThinSVD (witnessSobLpᵀ * witnessSobRp) := by
  rw [CompactSVD.isOrderedThinSVD_iff, CompactSVD.isCompactSVD_iff]
  refine ⟨⟨by change (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1; simp,
    by change (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1; simp,
    fun i ↦ by fin_cases i <;> norm_num [witnessSobDp], ?_⟩, fun i j hij ↦ by
      rw [Fin.le_iff_val_le_val] at hij
      fin_cases i <;> fin_cases j <;> simp [witnessSobDp] at hij ⊢; norm_num⟩
  refine Matrix.ext fun i j ↦ ?_; rw [CompactSVD.eval_apply]
  change (witnessSobLpᵀ * witnessSobRp) i j =
    ∑ k : Fin 4, witnessSobDp.U i k * witnessSobDp.s k * witnessSobDp.V j k
  fin_cases i <;> fin_cases j <;>
    simp [witnessSobDp, witnessSobLp_def, witnessSobRp_def, Matrix.mul_apply, Matrix.one_apply,
      Function.swap];
    norm_num

private theorem isOrderedThinSVD_witnessSobDv :
    witnessSobDv.IsOrderedThinSVD (witnessSobLvᵀ * witnessSobM * witnessSobRv) := by
  rw [CompactSVD.isOrderedThinSVD_iff, CompactSVD.isCompactSVD_iff]
  refine ⟨⟨?_, ?_, fun i ↦ by fin_cases i <;> norm_num [witnessSobDv], ?_⟩, fun i j hij ↦ by
      rw [Fin.le_iff_val_le_val] at hij
      fin_cases i <;> fin_cases j <;> simp [witnessSobDv] at hij ⊢; norm_num⟩
  · change witnessSobDvUᵀ * witnessSobDvU = 1
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [witnessSobDvU, Matrix.mul_apply, Fin.sum_univ_four, Function.swap] <;> norm_num
  · change witnessSobDvVᵀ * witnessSobDvV = 1
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [witnessSobDvV, Matrix.mul_apply, Fin.sum_univ_four, Function.swap]
  · refine Matrix.ext fun i j ↦ ?_; rw [CompactSVD.eval_apply]
    change (witnessSobLvᵀ * witnessSobM * witnessSobRv) i j =
      ∑ k : Fin 4, witnessSobDv.U i k * witnessSobDv.s k * witnessSobDv.V j k
    fin_cases i <;> fin_cases j <;> simp [witnessSobDv, witnessSobDvU, witnessSobDvV,
      witnessSobLv_def, witnessSobM_def, witnessSobRv_def, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.mul_apply, Function.swap] <;> norm_num

private theorem map_ofReal_nonsing_inv_all {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    (X.map Complex.ofReal)⁻¹ = (X⁻¹).map Complex.ofReal := by
  by_cases hX : IsUnit X; · exact map_ofReal_nonsing_inv hX
  · have hdet0 : X.det = 0 := by rwa [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hX
    have hdetC : ¬ IsUnit (X.map Complex.ofReal).det := by
      have hd := (RingHom.map_det Complex.ofRealHom X).symm
      have hcoe : (Complex.ofRealHom : ℝ → ℂ) = Complex.ofReal := rfl
      rw [RingHom.mapMatrix_apply, hcoe, hdet0, Complex.ofReal_zero] at hd
      rw [hd]; exact not_isUnit_zero
    rw [nonsing_inv_apply_not_isUnit _ hdetC,
      nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det X).mpr hX)]
    refine Matrix.ext fun i j ↦ ?_; simp

private theorem posDef_conj_of_left_inv {α : Type*} [Fintype α] [DecidableEq α]
    {A B Binv : Matrix α α ℝ} (hA : A.PosDef) (hinv : Binv * B = 1) : (Bᵀ * A * B).PosDef := by
  have hinj : Function.Injective B.mulVec := fun u v huv ↦ by
    calc u = (Binv * B) *ᵥ u := by rw [hinv, one_mulVec]
      _ = Binv *ᵥ (B *ᵥ v) := by rw [← mulVec_mulVec, huv]
      _ = v := by rw [mulVec_mulVec, hinv, one_mulVec]
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hA.conjTranspose_mul_mul_same hinj

private theorem mul_inv_of_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (h : IsUnit A) :
    A * A⁻¹ = 1 := mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp h)
private theorem inv_mul_of_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (h : IsUnit A) :
    A⁻¹ * A = 1 := nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp h)
private theorem eq_of_nonsing_inv_eq {m : ℕ} {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hB : IsUnit B) (heq : A⁻¹ = B⁻¹) : A = B := by
  have hAu : IsUnit A := by
    by_contra hnot
    have h0 : B⁻¹ * B = 0 := by
      rw [← heq, nonsing_inv_apply_not_isUnit A (mt (isUnit_iff_isUnit_det A).mpr hnot),
        Matrix.zero_mul]
    rw [inv_mul_of_isUnit hB] at h0
    exact (one_ne_zero : (1 : ℝ) ≠ 0)
      (by simpa [Matrix.one_apply] using congrFun (congrFun h0 0) 0)
  calc A = A * (B⁻¹ * B) := by rw [inv_mul_of_isUnit hB, Matrix.mul_one]
    _ = (A * A⁻¹) * B := by rw [← heq, ← Matrix.mul_assoc]
    _ = B := by rw [mul_inv_of_isUnit hAu, Matrix.one_mul]

/-- **Genuine-carrier counterexample to untransposed `S = W_p * V_v`**: there exists a
Hurwitz-stable, controllable, observable `Fin 2` second-order system `(M, C, K, F, G)` with
positive-definite `M, C, K`, positive-definite companion Gramians `P, Q`, partitioned Cholesky
factors `(R_p, R_v)` and `(L_p, L_v)`, and ordered thin SVDs `D_p, D_v` such that at `r = 2` the
literal coupling matrix `S_lit := W_p * V_v` is invertible yet its reduced transfer function fails
to match the block-diagonal Petrov–Galerkin projected companion transfer function, whereas
`sobtSOS W_p V_v = W_pᵀ * V_v` matches it at every `s : ℂ`. -/
theorem sobtSO_literal_S_transfer_ne_fin_two :
    ∃ (M C K F G : Matrix (Fin 2) (Fin 2) ℝ) (R_p R_v L_p L_v : Matrix (Fin 2) (Fin 4) ℝ)
      (D_p D_v : CompactSVD 4 4 (min 4 4)),
      M.PosDef ∧ C.PosDef ∧ K.PosDef ∧ (compStdA M C K).IsHurwitzStable ∧
      (compCtrlGramian M C K F).PosDef ∧ (compObsGramian M C K G).PosDef ∧
      IsPartGramianFactor (compCtrlGramian M C K F) R_p R_v ∧
      IsPartGramianFactor (compObsGramian M C K G) L_p L_v ∧
      D_p.IsOrderedThinSVD (L_pᵀ * R_p) ∧ D_v.IsOrderedThinSVD (L_vᵀ * M * R_v) ∧
      (let hr : 2 ≤ min 4 4 := by decide
       let W_p := sobtSOWp L_p D_p hr; let V_p := sobtSOVp R_p D_p hr
       let W_v := sobtSOWv L_v D_v hr; let V_v := sobtSOVv R_v D_v hr
       let W_fo : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks W_p 0 0 W_v
       let V_fo : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks V_p 0 0 V_v
       let S_lit := W_p * V_v
       IsUnit S_lit ∧ IsUnit (sobtSOS W_p V_v) ∧
       (∃ s : ℂ, sotfTransfer ((sobtSOM S_lit M V_v W_v).map Complex.ofReal)
           ((sobtSOC S_lit C V_v W_v).map Complex.ofReal)
           ((sobtSOK S_lit K V_p W_v).map Complex.ofReal)
           ((sobtSOF S_lit F W_v).map Complex.ofReal) ((sobtSOG G V_p).map Complex.ofReal) s ≠
         compTransfer ((W_foᵀ * compE M * V_fo).map Complex.ofReal)
           ((W_foᵀ * compA K C * V_fo).map Complex.ofReal)
           ((W_foᵀ * compB F).map Complex.ofReal) ((compD G * V_fo).map Complex.ofReal) s)) := by
  rcases companion_lyapunov_witness_fin_two with
    ⟨hM0, hC0, hK0, hHurw0, hP0eq, hQ0eq, hP0fact, hQ0fact, hP0pd, hQ0pd, _, _⟩
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
  let Tinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 0 | 1, 1 => 1
  have hTTinv : T * Tinv = 1 := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [T, Tinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hTinvT : Tinv * T = 1 := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [T, Tinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hTinvTT : Tinvᵀ * Tᵀ = 1 := by rw [← transpose_mul, hTTinv, transpose_one]
  let M := Tᵀ * witnessSobM * T; let C := Tᵀ * witnessSobC * T; let K := Tᵀ * witnessSobK * T
  let F := Tᵀ * witnessSobF; let G := witnessSobG * T
  let R_p := Tinv * witnessSobRp; let R_v := Tinv * witnessSobRv
  let L_p := Tᵀ * witnessSobLp; let L_v := Tinv * witnessSobLv
  let B_L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks Tinv 0 0 Tinv
  let B_R : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks T 0 0 T
  let Q_L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks Tᵀ 0 0 Tinv
  let P := B_L * witnessSobP * B_Lᵀ; let Q := Q_L * witnessSobQ * Q_Lᵀ
  have hBLR : B_L * B_R = 1 := by simp [B_L, B_R, fromBlocks_multiply, hTinvT, fromBlocks_one]
  have hBRL : B_R * B_L = 1 := by simp [B_L, B_R, fromBlocks_multiply, hTTinv, fromBlocks_one]
  have hM : M.PosDef := posDef_conj_of_left_inv hM0 hTinvT
  have hC : C.PosDef := posDef_conj_of_left_inv hC0 hTinvT
  have hK : K.PosDef := posDef_conj_of_left_inv hK0 hTinvT
  have hMu : IsUnit M := (isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hM0u : IsUnit witnessSobM :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM0.det_pos.ne')
  have hMinv : M⁻¹ = Tinv * witnessSobM⁻¹ * Tinvᵀ := inv_eq_right_inv <| by
    calc (Tᵀ * witnessSobM * T) * (Tinv * witnessSobM⁻¹ * Tinvᵀ)
        = Tᵀ * witnessSobM * (T * Tinv) * witnessSobM⁻¹ * Tinvᵀ := by simp only [Matrix.mul_assoc]
      _ = Tᵀ * (witnessSobM * witnessSobM⁻¹) * Tinvᵀ := by
            rw [hTTinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [mul_inv_of_isUnit hM0u, Matrix.mul_one, ← transpose_mul, hTinvT, transpose_one]
  have hHurw : (compStdA M C K).IsHurwitzStable := by
    have hconj : ∀ X, -(Tinv * witnessSobM⁻¹ * Tinvᵀ * (Tᵀ * X * T)) =
        -(Tinv * (witnessSobM⁻¹ * X) * T) := fun X ↦ by
      congr 1; calc Tinv * witnessSobM⁻¹ * Tinvᵀ * (Tᵀ * X * T)
          = Tinv * witnessSobM⁻¹ * (Tinvᵀ * Tᵀ) * X * T := by simp only [Matrix.mul_assoc]
        _ = Tinv * (witnessSobM⁻¹ * X) * T := by
              rw [hTinvTT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hAconj : compStdA M C K = B_L * compStdA witnessSobM witnessSobC witnessSobK * B_R := by
      rw [compStdA_eq_fromBlocks hMu, compStdA_eq_fromBlocks hM0u, hMinv]; dsimp [B_L, B_R, C, K]
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero,
        zero_add, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg]
      rw [hconj witnessSobK, hconj witnessSobC, ← hTinvT]
    have hcp : (compStdA M C K).charpoly =
        (compStdA witnessSobM witnessSobC witnessSobK).charpoly := by
      rw [hAconj, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hBRL,
        Matrix.mul_one]
    rw [isHurwitzStable_iff, hcp, ← isHurwitzStable_iff]; exact hHurw0
  have hP0l := hP0eq ▸ (compCtrlGramian_properties hM0u hHurw0 witnessSobF).1
  have hQ0l := hQ0eq ▸ (compObsGramian_properties hM0u hHurw0 witnessSobG).1
  have hPl : IsCompCtrlLyapunov M C K F P := by
    let L_C : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks Tinv 0 0 Tᵀ
    have hEBL : compE M * B_L = L_C * compE witnessSobM := by
      dsimp [L_C, B_L, M]; rw [compE_def, compE_def, fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc, hTTinv]
    have hABL : compA K C * B_L = L_C * compA witnessSobK witnessSobC := by
      dsimp [L_C, B_L, K, C]; rw [compA_def, compA_def, fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, zero_add, Matrix.one_mul,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hTTinv, Matrix.mul_one]
    have hBF : compB F = L_C * compB witnessSobF := by
      dsimp [L_C, F]; rw [compB_def, compB_def, fromBlocks_mul_fromRows]; simp
    rw [isCompCtrlLyapunov_iff] at hP0l ⊢; dsimp [P]
    calc compA K C * (B_L * witnessSobP * B_Lᵀ) * (compE M)ᵀ +
          compE M * (B_L * witnessSobP * B_Lᵀ) * (compA K C)ᵀ + compB F * (compB F)ᵀ
        = (compA K C * B_L) * witnessSobP * (compE M * B_L)ᵀ +
            (compE M * B_L) * witnessSobP * (compA K C * B_L)ᵀ + compB F * (compB F)ᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
      _ = L_C * (compA witnessSobK witnessSobC * witnessSobP * (compE witnessSobM)ᵀ +
            compE witnessSobM * witnessSobP * (compA witnessSobK witnessSobC)ᵀ +
            compB witnessSobF * (compB witnessSobF)ᵀ) * L_Cᵀ := by
            rw [hEBL, hABL, hBF]
            simp only [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hP0l, Matrix.mul_zero, Matrix.zero_mul]
  have hQl : IsCompObsLyapunov M C K G Q := by
    let L_O : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks Tᵀ 0 0 Tᵀ
    have hEQL : (compE M)ᵀ * Q_L = L_O * (compE witnessSobM)ᵀ := by
      dsimp [L_O, Q_L, M]; rw [compE_transpose, compE_transpose, compE_def, compE_def,
        fromBlocks_multiply, fromBlocks_multiply]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.one_mul, Matrix.mul_assoc, hTTinv, Matrix.mul_one]
    have hAQL : (compA K C)ᵀ * Q_L = L_O * (compA witnessSobK witnessSobC)ᵀ := by
      dsimp [L_O, Q_L, K, C]; rw [compA_def, compA_def, fromBlocks_transpose,
        fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp only [transpose_zero, transpose_one, transpose_neg, transpose_mul, transpose_transpose,
        Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, zero_add, Matrix.one_mul,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hTTinv, Matrix.mul_one]
    have hDG : (compD G)ᵀ = L_O * (compD witnessSobG)ᵀ := by
      dsimp [L_O, G]; rw [compD_def, compD_def, transpose_fromCols, transpose_fromCols,
        fromBlocks_mul_fromRows]; simp [transpose_mul]
    have hEM_Q : Q_Lᵀ * compE M = compE witnessSobM * L_Oᵀ := by
      simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose hEQL
    have hAKC_Q : Q_Lᵀ * compA K C = compA witnessSobK witnessSobC * L_Oᵀ := by
      simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose hAQL
    have hDGT : compD G = compD witnessSobG * L_Oᵀ := by
      simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose hDG
    rw [isCompObsLyapunov_iff] at hQ0l ⊢; dsimp [Q]
    calc (compA K C)ᵀ * (Q_L * witnessSobQ * Q_Lᵀ) * compE M +
          (compE M)ᵀ * (Q_L * witnessSobQ * Q_Lᵀ) * compA K C + (compD G)ᵀ * compD G
        = ((compA K C)ᵀ * Q_L) * witnessSobQ * (Q_Lᵀ * compE M) +
            ((compE M)ᵀ * Q_L) * witnessSobQ * (Q_Lᵀ * compA K C) + (compD G)ᵀ * compD G := by
            simp only [Matrix.mul_assoc]
      _ = L_O * ((compA witnessSobK witnessSobC)ᵀ * witnessSobQ * compE witnessSobM +
            (compE witnessSobM)ᵀ * witnessSobQ * compA witnessSobK witnessSobC +
            (compD witnessSobG)ᵀ * compD witnessSobG) * L_Oᵀ := by
            rw [hAQL, hEM_Q, hEQL, hAKC_Q, hDG, hDGT]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hQ0l, Matrix.mul_zero, Matrix.zero_mul]
  have hPeq := ((compCtrlGramian_properties hMu hHurw F).2.1 P hPl).symm
  have hQeq := ((compObsGramian_properties hMu hHurw G).2.1 Q hQl).symm
  have hPfact : IsPartGramianFactor P R_p R_v := by
    have hR : fromRows R_p R_v = B_L * fromRows witnessSobRp witnessSobRv := by
      dsimp [B_L, R_p, R_v]; rw [fromBlocks_mul_fromRows]; simp
    rw [isPartGramianFactor_iff, hR, transpose_mul]; dsimp [P]
    rw [(isPartGramianFactor_iff _ _ _).mp hP0fact]; simp only [Matrix.mul_assoc]
  have hQfact : IsPartGramianFactor Q L_p L_v := by
    have hL : fromRows L_p L_v = Q_L * fromRows witnessSobLp witnessSobLv := by
      dsimp [Q_L, L_p, L_v]; rw [fromBlocks_mul_fromRows]; simp
    rw [isPartGramianFactor_iff, hL, transpose_mul]; dsimp [Q]
    rw [(isPartGramianFactor_iff _ _ _).mp hQ0fact]; simp only [Matrix.mul_assoc]
  have hPpd : P.PosDef := by
    simpa only [P, transpose_transpose] using posDef_conj_of_left_inv hP0pd
      (B := B_Lᵀ) (Binv := B_Rᵀ) (by rw [← transpose_mul, hBLR, transpose_one])
  have hQpd : Q.PosDef := by
    let Q_R : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks Tinvᵀ 0 0 T
    have hQLR : Q_L * Q_R = 1 := by
      have hTTinvT : Tᵀ * Tinvᵀ = 1 := by rw [← transpose_mul, hTinvT, transpose_one]
      simp [Q_L, Q_R, fromBlocks_multiply, hTTinvT, hTinvT, fromBlocks_one]
    simpa only [Q, transpose_transpose] using posDef_conj_of_left_inv hQ0pd
      (B := Q_Lᵀ) (Binv := Q_Rᵀ) (by rw [← transpose_mul, hQLR, transpose_one])
  have hLpRp : L_pᵀ * R_p = witnessSobLpᵀ * witnessSobRp := by
    dsimp [L_p, R_p]; rw [transpose_mul, transpose_transpose]
    calc witnessSobLpᵀ * T * (Tinv * witnessSobRp)
        = witnessSobLpᵀ * (T * Tinv) * witnessSobRp := by simp only [Matrix.mul_assoc]
      _ = witnessSobLpᵀ * witnessSobRp := by rw [hTTinv, Matrix.mul_one]
  have hLvMRv : L_vᵀ * M * R_v = witnessSobLvᵀ * witnessSobM * witnessSobRv := by
    dsimp [L_v, M, R_v]; rw [transpose_mul]
    calc witnessSobLvᵀ * Tinvᵀ * (Tᵀ * witnessSobM * T) * (Tinv * witnessSobRv)
        = witnessSobLvᵀ * (Tinvᵀ * Tᵀ) * witnessSobM * (T * Tinv) * witnessSobRv := by
            simp only [Matrix.mul_assoc]
      _ = witnessSobLvᵀ * witnessSobM * witnessSobRv := by
            rw [hTinvTT, hTTinv, Matrix.mul_one, Matrix.mul_one]
  have hDp : witnessSobDp.IsOrderedThinSVD (L_pᵀ * R_p) :=
    hLpRp.symm ▸ isOrderedThinSVD_witnessSobDp
  have hDv : witnessSobDv.IsOrderedThinSVD (L_vᵀ * M * R_v) :=
    hLvMRv.symm ▸ isOrderedThinSVD_witnessSobDv
  refine ⟨M, C, K, F, G, R_p, R_v, L_p, L_v, witnessSobDp, witnessSobDv,
    hM, hC, hK, hHurw, hPeq.symm ▸ hPpd, hQeq.symm ▸ hQpd,
    hPeq.symm ▸ hPfact, hQeq.symm ▸ hQfact, hDp, hDv, ?_⟩
  dsimp only; let hr : 2 ≤ min 4 4 := by decide
  set W_p := sobtSOWp L_p witnessSobDp hr; set V_p := sobtSOVp R_p witnessSobDp hr
  set W_v := sobtSOWv L_v witnessSobDv hr; set V_v := sobtSOVv R_v witnessSobDv hr
  set S := sobtSOS W_p V_v; set S_lit := W_p * V_v
  have hpos_p : ∀ i : Fin 2, 0 < witnessSobDp.s (Fin.castLE hr i) := fun i ↦ by
    fin_cases i <;> [change 0 < (![15, 5, 0, 0] : Fin 4 → ℝ) 0;
      change 0 < (![15, 5, 0, 0] : Fin 4 → ℝ) 1] <;> norm_num
  have hpos_v : ∀ i : Fin 2, 0 < witnessSobDv.s (Fin.castLE hr i) := fun i ↦ by
    fin_cases i <;> [change 0 < (![12, 3, 0, 0] : Fin 4 → ℝ) 0;
      change 0 < (![12, 3, 0, 0] : Fin 4 → ℝ) 1] <;> norm_num
  have hgram := sobtSO_gramian_properties hDp.1 hDv.1 hpos_p hpos_v
  have hWpVp : W_pᵀ * V_p = 1 := hgram.1; have hWvMVv : W_vᵀ * M * V_v = 1 := hgram.2.1
  have hWpu : IsUnit W_p := by
    rw [isUnit_iff_isUnit_det, ← det_transpose]
    exact IsUnit.of_mul_eq_one V_p.det (by rw [← det_mul, hWpVp, det_one])
  have hVpu : IsUnit V_p := IsUnit.of_mul_eq_one_right W_pᵀ hWpVp
  have hVvu : IsUnit V_v := IsUnit.of_mul_eq_one_right (W_vᵀ * M) hWvMVv
  have hSu : IsUnit S := by
    rw [show S = W_pᵀ * V_v from sobtSOS_def W_p V_v]
    exact (IsUnit.of_mul_eq_one V_p hWpVp).mul hVvu
  have hSlitu : IsUnit S_lit := hWpu.mul hVvu
  refine ⟨hSlitu, hSu, ?_⟩
  have hSne : S_lit ≠ S := fun hEq ↦ by
    have hVv_inv := mul_inv_of_isUnit hVvu
    have hWpsym : W_p = W_pᵀ := by
      calc W_p = S_lit * V_v⁻¹ := by
              rw [show S_lit = W_p * V_v from rfl, Matrix.mul_assoc, hVv_inv, Matrix.mul_one]
        _ = W_pᵀ := by
              rw [hEq, show S = W_pᵀ * V_v from sobtSOS_def W_p V_v, Matrix.mul_assoc, hVv_inv,
                Matrix.mul_one]
    have hcast1 : Fin.castLE hr 1 = (1 : Fin 4) := rfl
    have hcast0 : Fin.castLE hr 0 = (0 : Fin 4) := rfl
    have h01 : W_p 0 1 = 0 := by
      simp [W_p, sobtSOWp_def, L_p, T, witnessSobLp_def, svdTruncU_def, svdTruncInvSqrt_def,
        witnessSobDp, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, hcast1]
    have h10 : 0 < W_p 1 0 := by
      have heq : W_p 1 0 = 5 * (Real.sqrt 15)⁻¹ := by
        simp [W_p, sobtSOWp_def, L_p, T, witnessSobLp_def, svdTruncU_def, svdTruncInvSqrt_def,
          witnessSobDp, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, hcast0]
      rw [heq]; positivity
    have h10_eq : W_p 0 1 = W_p 1 0 := by simpa using congrFun (congrFun hWpsym 0) 1
    linarith
  by_contra hall; push Not at hall
  let C₀ := W_vᵀ * C * V_v; let K₀ := W_vᵀ * K * V_p; let F₀ := W_vᵀ * F; let G₀ := G * V_p
  have hTu : IsUnit T := IsUnit.of_mul_eq_one Tinv hTTinv
  have hGu : IsUnit G₀ := by
    have hG0u : IsUnit witnessSobG := by
      rw [isUnit_iff_isUnit_det, witnessSobG_def, det_diagonal]; norm_num [Fin.prod_univ_two]
    exact (hG0u.mul hTu).mul hVpu
  have hWvTu : IsUnit W_vᵀ := IsUnit.of_mul_eq_one (M * V_v) (by rw [← Matrix.mul_assoc, hWvMVv])
  have hFu : IsUnit F₀ := by
    have hF0u : IsUnit witnessSobF := by
      rw [isUnit_iff_isUnit_det, witnessSobF_def, det_diagonal]; norm_num [Fin.prod_univ_two]
    have hTTu := IsUnit.of_mul_eq_one Tinvᵀ (by rw [← transpose_mul, hTinvT, transpose_one])
    exact hWvTu.mul (hTTu.mul hF0u)
  have htf_real : ∀ (U : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ),
      sotfTransfer ((sobtSOM U M V_v W_v).map Complex.ofReal)
        ((sobtSOC U C V_v W_v).map Complex.ofReal) ((sobtSOK U K V_p W_v).map Complex.ofReal)
        ((sobtSOF U F W_v).map Complex.ofReal) ((sobtSOG G V_p).map Complex.ofReal) (σ : ℂ) =
      (sobtSOG G V_p * ((σ ^ 2) • sobtSOM U M V_v W_v + σ • sobtSOC U C V_v W_v +
        sobtSOK U K V_p W_v)⁻¹ * sobtSOF U F W_v).map Complex.ofReal := fun U σ ↦ by
    have hlin : ((σ : ℂ) ^ 2) • (sobtSOM U M V_v W_v).map Complex.ofReal +
        (σ : ℂ) • (sobtSOC U C V_v W_v).map Complex.ofReal +
        (sobtSOK U K V_p W_v).map Complex.ofReal =
        (((σ ^ 2) • sobtSOM U M V_v W_v + σ • sobtSOC U C V_v W_v +
          sobtSOK U K V_p W_v)).map Complex.ofReal := by
      refine Matrix.ext fun i j ↦ ?_; simp [sq]
    rw [sotfTransfer_eq_mul_inv_mul, hlin, map_ofReal_nonsing_inv_all, ← map_ofReal_mul,
      ← map_ofReal_mul]
  have heq_sigma : ∀ {σ : ℝ}, 0 < σ →
      (σ ^ 2) • (S_lit⁻¹ - S⁻¹) + σ • (C₀ * (S_lit⁻¹ - S⁻¹)) = 0 := fun {σ} hσ ↦ by
    have hCeq := (hall (σ : ℂ)).trans
      (sobtSO_transfer_eq_companion_projected M C K F G hWpVp hSu (σ : ℂ)).symm
    rw [htf_real S_lit σ, htf_real S σ] at hCeq
    let Q_U : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun U ↦
      (σ ^ 2) • U⁻¹ + σ • (C₀ * U⁻¹) + K₀
    have hfac : ∀ U, sobtSOM U M V_v W_v = 1 → IsUnit U →
        sobtSOG G V_p * ((σ ^ 2) • sobtSOM U M V_v W_v + σ • sobtSOC U C V_v W_v +
          sobtSOK U K V_p W_v)⁻¹ * sobtSOF U F W_v = G₀ * (Q_U U)⁻¹ * F₀ := fun U hU1 hUu ↦ by
      have hP : (σ ^ 2) • sobtSOM U M V_v W_v + σ • sobtSOC U C V_v W_v + sobtSOK U K V_p W_v =
          U * Q_U U := by
        dsimp [Q_U, C₀, K₀]; rw [hU1, sobtSOC_def, sobtSOK_def, Matrix.mul_add, Matrix.mul_add,
          Matrix.mul_smul, Matrix.mul_smul, mul_inv_of_isUnit hUu]
        simp only [Matrix.mul_assoc]
      rw [hP, Matrix.mul_inv_rev, sobtSOG_def, sobtSOF_def]
      calc G₀ * ((Q_U U)⁻¹ * U⁻¹) * (U * F₀) = G₀ * (Q_U U)⁻¹ * (U⁻¹ * U) * F₀ := by
              simp only [Matrix.mul_assoc]
        _ = G₀ * (Q_U U)⁻¹ * F₀ := by rw [inv_mul_of_isUnit hUu, Matrix.mul_one]
    have hGQF : G₀ * (Q_U S_lit)⁻¹ * F₀ = G₀ * (Q_U S)⁻¹ * F₀ := by
      rw [← hfac S_lit (hgram.2.2.1 S_lit hSlitu) hSlitu, ← hfac S (hgram.2.2.1 S hSu) hSu]
      exact Matrix.ext fun i j ↦
        Complex.ofReal_injective (by simpa using congrFun (congrFun hCeq i) j)
    have hQinv : (Q_U S_lit)⁻¹ = (Q_U S)⁻¹ := by
      have hgfc : ∀ X, G₀⁻¹ * (G₀ * X * F₀) * F₀⁻¹ = X := fun X ↦ by
        calc G₀⁻¹ * (G₀ * X * F₀) * F₀⁻¹ = (G₀⁻¹ * G₀) * X * (F₀ * F₀⁻¹) := by
                simp only [Matrix.mul_assoc]
          _ = X := by
                rw [inv_mul_of_isUnit hGu, mul_inv_of_isUnit hFu, Matrix.one_mul, Matrix.mul_one]
      rw [← hgfc (Q_U S_lit)⁻¹, hGQF, hgfc]
    have hVpS : V_p * S = V_v := by
      rw [show S = W_pᵀ * V_v from sobtSOS_def W_p V_v, ← Matrix.mul_assoc,
        mul_eq_one_comm.mp hWpVp, Matrix.one_mul]
    have hQS_eq : Q_U S = W_vᵀ * ((σ ^ 2) • M + σ • C + K) * V_v * S⁻¹ := by
      dsimp [Q_U, C₀]
      have h1S : S⁻¹ = W_vᵀ * M * V_v * S⁻¹ := by rw [hWvMVv, Matrix.one_mul]
      have hKS : K₀ = W_vᵀ * K * V_v * S⁻¹ := by
        dsimp [K₀]; rw [← hVpS]
        simp only [Matrix.mul_assoc, mul_inv_of_isUnit hSu, Matrix.mul_one]
      conv_lhs => enter [1, 1, 2]; rw [h1S]
      rw [hKS]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
    have hQu : IsUnit ((σ ^ 2) • M + σ • C + K) := (isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr
        (((hM.smul (sq_pos_of_pos hσ)).add (hC.smul hσ)).add hK).det_pos.ne')
    have hQSu : IsUnit (Q_U S) := by
      rw [hQS_eq]
      exact ((hWvTu.mul hQu).mul hVvu).mul (IsUnit.of_mul_eq_one_right S (mul_inv_of_isUnit hSu))
    have hQeq := add_right_cancel (eq_of_nonsing_inv_eq hQSu hQinv)
    calc (σ ^ 2) • (S_lit⁻¹ - S⁻¹) + σ • (C₀ * (S_lit⁻¹ - S⁻¹))
        = ((σ ^ 2) • S_lit⁻¹ + σ • (C₀ * S_lit⁻¹)) - ((σ ^ 2) • S⁻¹ + σ • (C₀ * S⁻¹)) := by
            rw [smul_sub, Matrix.mul_sub, smul_sub]; abel
      _ = 0 := sub_eq_zero.mpr hQeq
  let Δ := S_lit⁻¹ - S⁻¹
  have h1 : Δ + C₀ * Δ = 0 := by simpa [Δ] using heq_sigma (show (0 : ℝ) < 1 by norm_num)
  have h2 : (4 : ℝ) • Δ + (2 : ℝ) • (C₀ * Δ) = 0 := by
    have h := heq_sigma (show (0 : ℝ) < 2 by norm_num); norm_num at h; exact h
  rw [eq_neg_of_add_eq_zero_right h1, smul_neg] at h2
  have h2Δ : (2 : ℝ) • Δ = 0 := by
    rwa [show (4 : ℝ) • Δ + -((2 : ℝ) • Δ) = (2 : ℝ) • Δ by
      rw [← sub_eq_add_neg, ← sub_smul]; norm_num] at h2
  exact hSne (eq_of_nonsing_inv_eq hSu
    (sub_eq_zero.mp ((smul_eq_zero.mp h2Δ).resolve_left (by norm_num))))

/-- **Concrete `Fin 2 → Fin 1` reduced-order SOBT witness**: truncating the Hurwitz-stable SPD
`Fin 2` benchmark system `(witnessSobM, witnessSobC, witnessSobK, witnessSobF, witnessSobG)` from
order `2` to reduced order `1` produces mass-biorthogonal velocity SOBT bases (`Wᵀ M V = 1`),
positive-definite reduced `(M̂, Ĉ, K̂)` under free-velocity SOBT, and invertible `sobtSOS`
with exact complex companion transfer-function recovery under structure-recovery SOBT. -/
theorem sobt_reduction_witness_fin_two :
    ∃ D_p D_v : CompactSVD 4 4 (min 4 4),
      D_p.IsOrderedThinSVD (witnessSobLpᵀ * witnessSobRp) ∧
      D_v.IsOrderedThinSVD (witnessSobLvᵀ * witnessSobM * witnessSobRv) ∧
      (let hr : 1 ≤ min 4 4 := by decide
       let W_v := sobtVW witnessSobLv D_v hr; let V_v := sobtVV witnessSobRv D_v hr
       let W_fv := sobtFVW witnessSobRp D_p hr; let V_fv := sobtFVV witnessSobRp D_p hr
       let W_p_so := sobtSOWp witnessSobLp D_p hr; let V_p_so := sobtSOVp witnessSobRp D_p hr
       let W_v_so := sobtSOWv witnessSobLv D_v hr; let V_v_so := sobtSOVv witnessSobRv D_v hr
       let S_so := sobtSOS W_p_so V_v_so
       let W_fo : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks W_p_so 0 0 W_v_so
       let V_fo : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks V_p_so 0 0 V_v_so
       W_vᵀ * witnessSobM * V_v = 1 ∧ (W_fvᵀ * witnessSobM * V_fv).PosDef ∧
       (W_fvᵀ * witnessSobC * V_fv).PosDef ∧ (W_fvᵀ * witnessSobK * V_fv).PosDef ∧ IsUnit S_so ∧
       (∀ s : ℂ, sotfTransfer ((sobtSOM S_so witnessSobM V_v_so W_v_so).map Complex.ofReal)
           ((sobtSOC S_so witnessSobC V_v_so W_v_so).map Complex.ofReal)
           ((sobtSOK S_so witnessSobK V_p_so W_v_so).map Complex.ofReal)
           ((sobtSOF S_so witnessSobF W_v_so).map Complex.ofReal)
           ((sobtSOG witnessSobG V_p_so).map Complex.ofReal) s =
         compTransfer ((W_foᵀ * compE witnessSobM * V_fo).map Complex.ofReal)
           ((W_foᵀ * compA witnessSobK witnessSobC * V_fo).map Complex.ofReal)
           ((W_foᵀ * compB witnessSobF).map Complex.ofReal)
           ((compD witnessSobG * V_fo).map Complex.ofReal) s)) := by
  refine ⟨witnessSobDp, witnessSobDv, isOrderedThinSVD_witnessSobDp,
    isOrderedThinSVD_witnessSobDv, ?_⟩
  dsimp only; let hr : 1 ≤ min 4 4 := by decide
  set W_p_so := sobtSOWp witnessSobLp witnessSobDp hr
  set V_p_so := sobtSOVp witnessSobRp witnessSobDp hr
  set V_v_so := sobtSOVv witnessSobRv witnessSobDv hr; set S_so := sobtSOS W_p_so V_v_so
  rcases companion_lyapunov_witness_fin_two with ⟨hM, hC, hK, _, _, _, _, _, _, _, _, _⟩
  have hDp := isOrderedThinSVD_witnessSobDp.1; have hDv := isOrderedThinSVD_witnessSobDv.1
  have hpos_p : ∀ i : Fin 1, 0 < witnessSobDp.s (Fin.castLE hr i) := fun i ↦ by
    fin_cases i; change 0 < (![15, 5, 0, 0] : Fin 4 → ℝ) 0; norm_num
  have hpos_v : ∀ i : Fin 1, 0 < witnessSobDv.s (Fin.castLE hr i) := fun i ↦ by
    fin_cases i; change 0 < (![12, 3, 0, 0] : Fin 4 → ℝ) 0; norm_num
  have hfv := (sobtFV_properties hDp hpos_p).2.2.2
  have hWpVp : W_p_soᵀ * V_p_so = 1 := (sobtSO_gramian_properties hDp hDv hpos_p hpos_v).1
  have hSu : IsUnit S_so := by
    rw [isUnit_iff_isUnit_det, det_fin_one, isUnit_iff_ne_zero]
    have hcast0 : Fin.castLE hr 0 = (0 : Fin 4) := rfl
    have hw0 : W_p_so 0 0 = 5 * (Real.sqrt 15)⁻¹ := by
      rw [show W_p_so = _ from sobtSOWp_def witnessSobLp witnessSobDp hr,
        svdTruncInvSqrt_def, mul_diagonal, Matrix.mul_apply, Fin.sum_univ_four]
      simp [witnessSobLp_def, svdTruncU_def, witnessSobDp, Matrix.one_apply, hcast0]
    have hw1 : W_p_so 1 0 = 0 := by
      rw [show W_p_so = _ from sobtSOWp_def witnessSobLp witnessSobDp hr,
        svdTruncInvSqrt_def, mul_diagonal, Matrix.mul_apply, Fin.sum_univ_four]
      simp [witnessSobLp_def, svdTruncU_def, witnessSobDp, Matrix.one_apply]
    have hv0 : V_v_so 0 0 = 2 * (Real.sqrt 12)⁻¹ := by
      rw [show V_v_so = _ from sobtSOVv_def witnessSobRv witnessSobDv hr,
        svdTruncInvSqrt_def, mul_diagonal, Matrix.mul_apply, Fin.sum_univ_four]
      simp [witnessSobRv_def, svdTruncT_def, witnessSobDv, witnessSobDvV, hcast0]
    have hv1 : V_v_so 1 0 = 0 := by
      rw [show V_v_so = _ from sobtSOVv_def witnessSobRv witnessSobDv hr,
        svdTruncInvSqrt_def, mul_diagonal, Matrix.mul_apply, Fin.sum_univ_four]
      simp [witnessSobRv_def, svdTruncT_def, witnessSobDv, witnessSobDvV]
    have h00 : S_so 0 0 = (5 * (Real.sqrt 15)⁻¹) * (2 * (Real.sqrt 12)⁻¹) := by
      rw [show S_so = W_p_soᵀ * V_v_so from sobtSOS_def W_p_so V_v_so, Matrix.mul_apply,
        Fin.sum_univ_two, transpose_apply, transpose_apply, hw0, hw1, hv0, hv1, zero_mul, add_zero]
    rw [h00]; positivity
  exact ⟨(sobtV_properties hDv hpos_v).1, hfv witnessSobM hM, hfv witnessSobC hC,
    hfv witnessSobK hK, hSu, fun s ↦ sobtSO_transfer_eq_companion_projected _ _ _ _ _ hWpVp hSu s⟩
end SOBTWitnesses

end Papers.arxiv_2201_06518
