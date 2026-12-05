module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and Optimal Reduction of Scalar Multiplications to Generic Tensors",
   lipics-ccc-2022-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.9. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_9.Defs
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.AlgebraicGeometry.Variety.DominantJacobian
public import PaperLib.LinearAlgebra.PiTensorProduct.Subrank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Differential Analysis of the Subrank Parametrization

Differential and Jacobian criterion for generic subrank lower bounds (§3 of Harm Derksen,
Visu Makam, and Jeroen Zuiddam, *Subrank and Optimal Reduction of Scalar Multiplications to
Generic Tensors*, LIPIcs CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.9`).

## Main results

- `Papers.«lipics-ccc-2022-9».jacobiMatrixAt_subrankMapPoly_mulVec`:
  identifies `jacobiMatrixAt (subrankMapPoly K n r) v` with the differential `dPsi`.
- `Papers.«lipics-ccc-2022-9».lemma_14_general`, `lemma_14`,
  `lemma_14_converse_general`, `lemma_14_converse`:
  Jacobian criterion for `r ≤ genericSubrank K n` (and characteristic-`0` converse).
- `Papers.«lipics-ccc-2022-9».lemma_15_general`, `lemma_15`:
  `GL`-equivariance of `im (dψ_r)`.
- `Papers.«lipics-ccc-2022-9».corollary_16_general`, `corollary_16`,
  `corollary_16_converse_general`, `corollary_16_converse`:
  reduction of the Jacobian criterion to the identity matrices `(I, ..., I, T)`.
- `Papers.«lipics-ccc-2022-9».lemma_17_general`, `lemma_17`, `lemma_18_general`, `lemma_18`,
  `corollary_19_general`, `corollary_19`, `proposition_20_general`, `proposition_20`:
  explicit decomposition of `im ((dψ_r)_{(I,...,I,T)})` into slice-lifted spans and `Y_r`.
- `Papers.«lipics-ccc-2022-9».theorem_13_general`, `theorem_13`, `theorem_13_mat`:
  generic slice-cover sufficient condition for `r ≤ genericSubrank K n`.
- `Papers.«lipics-ccc-2022-9».theorem_21`, `theorem_21_converse`:
  strengthened `W_r` characterization of `r ≤ genericSubrank` in characteristic `0`.
-/

public section

namespace Papers.lipics_ccc_2022_9

open PiTensorProduct

private lemma subtypeNeLift_eta {ι : Type*} [DecidableEq ι] {n : ι → ℕ}
    (j : ι) (x : ∀ i, Fin (n i)) :
    Function.subtypeNeLift (M := fun i ↦ Fin (n i)) j
      (fun i : ({j}ᶜ : Set ι) ↦ x i.1) (x j) = x := by
  funext i
  by_cases hi : i = j
  · subst hi; exact Function.subtypeNeLift_compl_self i _ _
  · exact Function.subtypeNeLift_compl_of_ne j _ _ i hi

private lemma supportCoordEmbed_mem_subrankSupportSpace {K ι : Type*} [Field K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) {f : SupportCoord n r → K}
    (hf : ∀ a : Fin r, f (diagSupportCoord n r hr a) ≠ 0) :
    supportCoordEmbed K n r f ∈ subrankSupportSpace K n r hr := by
  rw [mem_subrankSupportSpace_iff]
  refine ⟨fun x hx ↦ ?_, fun a ↦ ?_⟩
  · have hoff : IsOffDiagSub n r (fun i ↦ Fin.castLE (hr i) (x i)) :=
      ⟨fun i ↦ (x i).isLt, fun heq ↦ hx fun i j ↦ Fin.ext (heq i j)⟩
    simp [hoff]
  · have hdiag : (fun i ↦ Fin.castLE (hr i) a) = (diagSupportCoord n r hr a).1 := by
      funext i; exact (diagSupportCoord_val n r hr a i).symm
    have hnot : ¬ IsOffDiagSub n r (fun i ↦ Fin.castLE (hr i) a) :=
      hdiag.symm ▸ (diagSupportCoord n r hr a).2
    rw [supportCoordEmbed_apply]
    simp only [hnot, ↓reduceDIte]
    have hs : (⟨fun i ↦ Fin.castLE (hr i) a, hnot⟩ : SupportCoord n r) =
        diagSupportCoord n r hr a := Subtype.ext hdiag
    rw [hs]
    exact hf a

/-! ### Core Jacobian Bridge (§3) -/

section JacobianBridge

private lemma pderiv_prod_eq_zero {K σ ι : Type*} [CommRing K]
    (s : Finset ι) (f : ι → MvPolynomial σ K) (p : σ)
    (hp : ∀ i ∈ s, MvPolynomial.pderiv p (f i) = 0) :
    MvPolynomial.pderiv p (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Derivation.leibniz,
        hp i (Finset.mem_insert_self i s),
        ih (fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))]
      simp

private lemma pderiv_X_eq_ite {K σ : Type*} [CommRing K] [DecidableEq σ] (p q : σ) :
    MvPolynomial.pderiv p (MvPolynomial.X q : MvPolynomial σ K) = if q = p then 1 else 0 := by
  by_cases h : q = p
  · subst h; simp
  · simp [h, MvPolynomial.pderiv_X_of_ne h]

private lemma pderiv_subrankMapPoly_inr {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (x : ∀ i, Fin (n i)) (z : SupportCoord n r) :
    MvPolynomial.pderiv (Sum.inr z) (subrankMapPoly K n r x) =
      ∏ i : ι, MvPolynomial.X (Sum.inl ⟨i, (x i, z.1 i)⟩) := by
  classical
  rw [subrankMapPoly_apply, map_sum]
  have hterm (y : SupportCoord n r) :
      MvPolynomial.pderiv (Sum.inr z) ((∏ i : ι, (MvPolynomial.X (Sum.inl ⟨i, (x i, y.1 i)⟩) :
          MvPolynomial (ParamIdx n r) K)) * MvPolynomial.X (Sum.inr y)) =
        if y = z then ∏ i : ι, MvPolynomial.X (Sum.inl ⟨i, (x i, y.1 i)⟩) else 0 := by
    rw [Derivation.leibniz, pderiv_X_eq_ite]
    have hprod : MvPolynomial.pderiv (Sum.inr z) (∏ i : ι, (MvPolynomial.X
        (Sum.inl ⟨i, (x i, y.1 i)⟩) : MvPolynomial (ParamIdx n r) K)) = 0 :=
      pderiv_prod_eq_zero _ _ _ fun i _ ↦ MvPolynomial.pderiv_X_of_ne (by simp)
    rw [hprod, smul_zero, add_zero, smul_eq_mul]
    by_cases hyz : y = z
    · subst hyz; simp
    · simp [hyz]
  simp_rw [hterm]
  rw [Finset.sum_eq_single z]
  · simp
  · intro y _ hy; simp [hy]
  · intro hz; exact (hz (Finset.mem_univ z)).elim

private lemma pderiv_subrankMapPoly_inl {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (x : ∀ i, Fin (n i)) (j : ι) (a b : Fin (n j)) :
    MvPolynomial.pderiv (Sum.inl ⟨j, (a, b)⟩) (subrankMapPoly K n r x) =
      if x j = a then ∑ y : SupportCoord n r, if y.1 j = b then
        (∏ i ∈ Finset.univ.erase j, MvPolynomial.X (Sum.inl ⟨i, (x i, y.1 i)⟩)) *
          MvPolynomial.X (Sum.inr y) else 0
      else 0 := by
  classical
  rw [subrankMapPoly_apply, map_sum]
  have hterm (y : SupportCoord n r) :
      MvPolynomial.pderiv (Sum.inl ⟨j, (a, b)⟩) ((∏ i : ι, (MvPolynomial.X
          (Sum.inl ⟨i, (x i, y.1 i)⟩) : MvPolynomial (ParamIdx n r) K)) *
          MvPolynomial.X (Sum.inr y)) =
        if x j = a ∧ y.1 j = b then
          (∏ i ∈ Finset.univ.erase j, MvPolynomial.X (Sum.inl ⟨i, (x i, y.1 i)⟩)) *
            MvPolynomial.X (Sum.inr y)
        else 0 := by
    rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (by simp), smul_zero, zero_add,
      smul_eq_mul, ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ (MvPolynomial.X (Sum.inl ⟨i, (x i, y.1 i)⟩) : MvPolynomial (ParamIdx n r) K))
        (Finset.mem_univ j), Derivation.leibniz]
    have herase : MvPolynomial.pderiv (Sum.inl ⟨j, (a, b)⟩) (∏ i ∈ Finset.univ.erase j,
        (MvPolynomial.X (Sum.inl ⟨i, (x i, y.1 i)⟩) : MvPolynomial (ParamIdx n r) K)) = 0 :=
      pderiv_prod_eq_zero _ _ _ fun i hi ↦ MvPolynomial.pderiv_X_of_ne fun heq ↦ by
        cases heq; exact Finset.ne_of_mem_erase hi rfl
    rw [herase, smul_zero, zero_add, smul_eq_mul, pderiv_X_eq_ite]
    by_cases hx : x j = a <;> by_cases hyb : y.1 j = b <;> simp [hx, hyb]
    ring
  simp_rw [hterm]
  split_ifs with hx
  · exact Finset.sum_congr rfl fun y _ ↦ by simp [hx]
  · exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]

private lemma sum_pi_mul_paramTensor {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (f : (∀ i, Fin (n i)) → K) (w : ParamIdx n r → K) :
    ∑ y : ∀ i, Fin (n i), f y * paramTensor K w y =
      ∑ z : SupportCoord n r, f z.1 * w (Sum.inr z) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ ¬ IsOffDiagSub n r y)]
  have hzero :
      ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ ¬ IsOffDiagSub n r y), f y * paramTensor K w y = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      have hnot : IsOffDiagSub n r y := by simpa using (Finset.mem_filter.mp hy).2
      rw [paramTensor_apply]; simp only [hnot, ↓reduceDIte, mul_zero]
  rw [hzero, add_zero]; symm
  refine Finset.sum_bij (fun (z : SupportCoord n r) _ ↦ z.1)
    (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩) (fun z _ ↦ ?_)
  rw [paramTensor_apply]; simp only [z.2, ↓reduceDIte]

/-- The Jacobian matrix of `subrankMapPoly K n r` at `v` acts on `w` as the differential
`dPsi K (paramMat K v) (paramTensor K v) (paramMat K w, paramTangent K w)`. -/
theorem jacobiMatrixAt_subrankMapPoly_mulVec {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {n : ι → ℕ} {r : ℕ} (v w : ParamIdx n r → K) :
    (TauCeti.jacobiMatrixAt (subrankMapPoly K n r) v).mulVec w =
      dPsi (r := r) K (paramMat K v) (paramTensor K v) (paramMat K w, paramTangent K w) := by
  classical
  ext x
  rw [Matrix.mulVec, dotProduct, dPsi_apply, Pi.add_apply, Finset.sum_apply, paramTangent_val]
  simp_rw [TauCeti.jacobiMatrixAt_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
    have hsplit (a b : Fin (n j)) :
        MvPolynomial.eval v (MvPolynomial.pderiv (Sum.inl ⟨j, (a, b)⟩)
            (subrankMapPoly K n r x)) * w (Sum.inl ⟨j, (a, b)⟩) =
        if a = x j then ∑ y : SupportCoord n r, if y.1 j = b then
          (∏ i ∈ Finset.univ.erase j, v (Sum.inl ⟨i, (x i, y.1 i)⟩)) *
            v (Sum.inr y) * w (Sum.inl ⟨j, (a, b)⟩) else 0 else 0 := by
      rw [pderiv_subrankMapPoly_inl]
      by_cases hxa : x j = a
      · subst hxa; simp only [↓reduceIte, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ ↦ by
          by_cases hyb : y.1 j = b <;> simp [hyb]
      · simp [hxa, Ne.symm hxa]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq' Finset.univ (x j)]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    have hysum :
        (∑ y : SupportCoord n r, ∑ b : Fin (n j), if y.1 j = b then
          (∏ i ∈ Finset.univ.erase j, v (Sum.inl ⟨i, (x i, y.1 i)⟩)) *
            v (Sum.inr y) * w (Sum.inl ⟨j, (x j, b)⟩) else 0) =
        ∑ y : SupportCoord n r, (∏ i ∈ Finset.univ.erase j, v (Sum.inl ⟨i, (x i, y.1 i)⟩)) *
          w (Sum.inl ⟨j, (x j, y.1 j)⟩) * v (Sum.inr y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ (y.1 j)]
      simp only [Finset.mem_univ, ↓reduceIte]; ring
    rw [hysum, matPiAction_apply, sum_pi_mul_paramTensor]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i ↦ Function.update (paramMat K v) j (paramMat K w j) i (x i) (z.1 i))
      (Finset.mem_univ j), Function.update_self, paramMat_apply]
    have hprod : ∏ i ∈ Finset.univ.erase j,
        Function.update (paramMat K v) j (paramMat K w j) i (x i) (z.1 i) =
        ∏ i ∈ Finset.univ.erase j, v (Sum.inl ⟨i, (x i, z.1 i)⟩) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), paramMat_apply]
    rw [hprod]; ring
  · simp_rw [pderiv_subrankMapPoly_inr, map_prod, MvPolynomial.eval_X]
    rw [matPiAction_apply, sum_pi_mul_paramTensor]
    exact Finset.sum_congr rfl fun z _ ↦ by simp [paramMat_apply]

private def paramEquiv (K : Type*) [Field K] {ι : Type*} [Fintype ι] (n : ι → ℕ) (r : ℕ) :
    (ParamIdx n r → K) ≃
      ((∀ i, Matrix (Fin (n i)) (Fin (n i)) K) × tangentSupportSpace K n r) where
  toFun w := (paramMat K w, paramTangent K w)
  invFun p := mkParam K r p.1 p.2.1
  left_inv w := by
    ext p; dsimp only
    rcases p with ⟨i, a, b⟩ | y
    · rw [mkParam_inl, paramMat_apply]
    · rw [mkParam_inr, paramTangent_val, paramTensor_apply]
      split_ifs with h
      · exact absurd h y.2
      · rfl
  right_inv p := Prod.ext (funext fun i ↦ paramMat_mkParam K r p.1 p.2.1 i)
    (Subtype.ext (by dsimp only; rw [paramTangent_val, paramTensor_mkParam K r p.1 p.2.2]))

/-- Surjectivity of the Jacobian matrix of `subrankMapPoly` at `v` is equivalent to surjectivity
of the differential `dPsi K (paramMat K v) (paramTensor K v)`. -/
theorem mulVec_surjective_jacobiMatrixAt_subrankMapPoly_iff {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {n : ι → ℕ} {r : ℕ} (v : ParamIdx n r → K) :
    (TauCeti.jacobiMatrixAt (subrankMapPoly K n r) v).mulVec.Surjective ↔
      LinearMap.range (dPsi (r := r) K (paramMat K v) (paramTensor K v)) = ⊤ := by
  rw [LinearMap.range_eq_top]
  have hcomp : (TauCeti.jacobiMatrixAt (subrankMapPoly K n r) v).mulVec =
      ⇑(dPsi (r := r) K (paramMat K v) (paramTensor K v)) ∘ ⇑(paramEquiv K n r) := by
    ext w x; exact congrFun (jacobiMatrixAt_subrankMapPoly_mulVec v w) x
  rw [hcomp]; exact Equiv.surjective_comp (paramEquiv K n r) _

/-- The image of the basic open `D(paramOpenPoly)` under `subrankMapPoly` equals
`coordSubrankLocus K n r`. -/
theorem image_subrankMapPoly_basicOpen_eq {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    (fun v x ↦ MvPolynomial.aeval v (subrankMapPoly K n r x)) ''
        {v : ParamIdx n r → K | MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0} =
      coordSubrankLocus K n r := by
  ext T
  rw [mem_coordSubrankLocus_iff_exists_glPiAction_mem_subrankSupportSpace hι hr]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Set.mem_ofPred_eq, aeval_paramOpenPoly_ne_zero_iff] at hv
    refine ⟨fun i ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero (paramMat K v i) (hv.1 i),
      paramTensor K v, hv.2, ?_⟩
    ext x; rw [← matPiAction_gl]; exact (aeval_subrankMapPoly K n r v x).symm
  · rintro ⟨g, T', hT', rfl⟩
    have hT'_tan : T' ∈ tangentSupportSpace K n r := by
      rw [mem_tangentSupportSpace_iff]; intro x hx
      exact hT'.1 (fun i ↦ ⟨(x i).val, hx.1 i⟩) fun heq ↦
        hx.2 fun i j ↦ congrArg Fin.val (heq i j)
    let v := mkParam K r (fun i ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) K)) T'
    have hm : paramMat K v = fun i ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) K) :=
      funext fun i ↦ paramMat_mkParam K r _ _ i
    have ht : paramTensor K v = T' := paramTensor_mkParam K r _ hT'_tan
    refine ⟨v, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, aeval_paramOpenPoly_ne_zero_iff, hm, ht]
      exact ⟨fun i ↦ (g i).det_ne_zero, hT'⟩
    · ext x; dsimp only; rw [aeval_subrankMapPoly, hm, ht, matPiAction_gl]

end JacobianBridge

/-! ### Lemma 14 (§3, line 479) -/

section Lemma14

/-- Pointwise form of Lemma 14: surjectivity of `dPsi` at one point of `D(paramOpenPoly)`
implies `r ≤ genericSubrank K n`. -/
theorem lemma_14_general_of_point {K ι : Type*} [Field K] [Infinite K] [Fintype ι]
    [DecidableEq ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (h : ∃ v ∈ {v : ParamIdx n r → K | MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0},
      LinearMap.range (dPsi (r := r) K (paramMat K v) (paramTensor K v)) = ⊤) :
    r ≤ genericSubrank K n := by
  rw [le_genericSubrank_iff hι, ← image_subrankMapPoly_basicOpen_eq hι hr]
  obtain ⟨v, hv, hsurj⟩ := h
  exact AlgebraicGeometry.dense_image_basicOpen_of_mulVec_surjective_jacobiMatrixAt
    (subrankMapPoly K n r) (paramOpenPoly_ne_zero K n r hr)
    ⟨v, hv, (mulVec_surjective_jacobiMatrixAt_subrankMapPoly_iff v).2 hsurj⟩

/-- **Lemma 14 (general order)**: over an infinite field `K`, generic surjectivity of `dPsi` on
`D(paramOpenPoly)` implies `r ≤ genericSubrank K n`. -/
theorem lemma_14_general {K ι : Type*} [Field K] [Infinite K] [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (h : ∃ V : Set (ParamIdx n r → K),
      @IsOpen (ParamIdx n r → K) (AlgebraicGeometry.affineZariskiTopology K (ParamIdx n r)) V ∧
      V.Nonempty ∧
      V ⊆ {v : ParamIdx n r → K | MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0} ∧
      ∀ v ∈ V, LinearMap.range (dPsi (r := r) K (paramMat K v) (paramTensor K v)) = ⊤) :
    r ≤ genericSubrank K n := by
  obtain ⟨V, -, ⟨v, hv⟩, hsub, hsurj⟩ := h
  exact lemma_14_general_of_point hι hr ⟨v, hsub hv, hsurj v hv⟩

/-- **Lemma 14 (3-tensors)**. -/
theorem lemma_14 {K : Type*} [Field K] [Infinite K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i)
    (h : ∃ V : Set (ParamIdx (threeDims n₁ n₂ n₃) r → K),
      @IsOpen (ParamIdx (threeDims n₁ n₂ n₃) r → K)
        (AlgebraicGeometry.affineZariskiTopology K (ParamIdx (threeDims n₁ n₂ n₃) r)) V ∧
      V.Nonempty ∧
      V ⊆ {v : ParamIdx (threeDims n₁ n₂ n₃) r → K |
        MvPolynomial.aeval v (paramOpenPoly K (threeDims n₁ n₂ n₃) r hr) ≠ 0} ∧
      ∀ v ∈ V, LinearMap.range (dPsi (r := r) K (paramMat K v) (paramTensor K v)) = ⊤) :
    r ≤ genericSubrank K (threeDims n₁ n₂ n₃) :=
  lemma_14_general (by decide) hr h

/-- **Lemma 14 converse (general order, characteristic `0`)**. -/
theorem lemma_14_converse_general {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (hr_le : r ≤ genericSubrank K n) :
    ∃ V : Set (ParamIdx n r → K),
      @IsOpen (ParamIdx n r → K) (AlgebraicGeometry.affineZariskiTopology K (ParamIdx n r)) V ∧
      V.Nonempty ∧
      V ⊆ {v : ParamIdx n r → K | MvPolynomial.aeval v (paramOpenPoly K n r hr) ≠ 0} ∧
      ∀ v ∈ V, LinearMap.range (dPsi (r := r) K (paramMat K v) (paramTensor K v)) = ⊤ := by
  rw [le_genericSubrank_iff hι, ← image_subrankMapPoly_basicOpen_eq hι hr] at hr_le
  obtain ⟨V, hopen, hne, hsub, hsurj⟩ :=
    (AlgebraicGeometry.dense_image_basicOpen_iff_exists_open_mulVec_surjective_jacobiMatrixAt
      (subrankMapPoly K n r) (paramOpenPoly_ne_zero K n r hr)).1 hr_le
  exact ⟨V, hopen, hne, hsub, fun v hv ↦
    (mulVec_surjective_jacobiMatrixAt_subrankMapPoly_iff v).1 (hsurj v hv)⟩

/-- **Lemma 14 converse (3-tensors, characteristic `0`)**. -/
theorem lemma_14_converse {K : Type*} [Field K] [CharZero K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i)
    (hr_le : r ≤ genericSubrank K (threeDims n₁ n₂ n₃)) :
    ∃ V : Set (ParamIdx (threeDims n₁ n₂ n₃) r → K),
      @IsOpen (ParamIdx (threeDims n₁ n₂ n₃) r → K)
        (AlgebraicGeometry.affineZariskiTopology K (ParamIdx (threeDims n₁ n₂ n₃) r)) V ∧
      V.Nonempty ∧
      V ⊆ {v : ParamIdx (threeDims n₁ n₂ n₃) r → K |
        MvPolynomial.aeval v (paramOpenPoly K (threeDims n₁ n₂ n₃) r hr) ≠ 0} ∧
      ∀ v ∈ V, LinearMap.range (dPsi (r := r) K (paramMat K v) (paramTensor K v)) = ⊤ :=
  lemma_14_converse_general (by decide) hr hr_le

end Lemma14

/-! ### Lemma 15 & Corollary 16 (§3, lines 492–506) -/

section Lemma15AndCor16

/-- **Lemma 15 (general order)**: equivariance of the image of `dψ_r` under `GL`. -/
theorem lemma_15_general {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (g : ∀ i, GL (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K) :
    LinearMap.range (dPsi (r := r) K (fun i ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) K)) T) =
      (LinearMap.range (dPsiId K (r := r) T)).map (glPiAction K g).toLinearMap := by
  have heq (A : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (S : tangentSupportSpace K n r) :
      glPiAction K g (dPsiId K T (A, S)) =
        dPsi K (fun i ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) K)) T
          (fun i ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) K) * A i, S) := by
    simp only [dPsi_apply, map_add, map_sum, ← matPiAction_gl]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [matPiAction_mul]
      refine congrArg (fun M ↦ matPiAction K M T) (funext fun i ↦ ?_)
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · rw [matPiAction_mul]; simp
  ext U
  simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe, Prod.exists]
  constructor
  · rintro ⟨A, S, rfl⟩
    refine ⟨dPsiId K T (fun i ↦ ((g i)⁻¹ : GL (Fin (n i)) K) * A i, S), ⟨_, S, rfl⟩, ?_⟩
    rw [heq]
    have hinv : (fun i ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) K) *
        (((g i)⁻¹ : GL (Fin (n i)) K) * A i)) = A := by
      funext i
      rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    exact congrArg (fun M ↦ dPsi (r := r) K (fun i ↦ (g i : Matrix _ _ K)) T (M, S)) hinv
  · rintro ⟨_, ⟨A, S, rfl⟩, rfl⟩
    exact ⟨fun i ↦ (g i : Matrix (Fin (n i)) (Fin (n i)) K) * A i, S, (heq A S).symm⟩

/-- **Lemma 15 (3-tensors)**. -/
theorem lemma_15 {K : Type*} [Field K] {n₁ n₂ n₃ r : ℕ}
    (g : ∀ i, GL (Fin (threeDims n₁ n₂ n₃ i)) K)
    (T : (∀ i, Fin (threeDims n₁ n₂ n₃ i)) → K) :
    LinearMap.range
        (dPsi (r := r) K (fun i ↦ (g i : Matrix (Fin (threeDims n₁ n₂ n₃ i))
          (Fin (threeDims n₁ n₂ n₃ i)) K)) T) =
      (LinearMap.range (dPsiId K (r := r) T)).map (glPiAction K g).toLinearMap :=
  lemma_15_general g T

/-- Pointwise form of Corollary 16: surjectivity of `dPsiId K T` at a single
`T ∈ subrankSupportSpace K n r hr` implies `r ≤ genericSubrank K n`. -/
theorem corollary_16_general_of_point {K ι : Type*} [Field K] [Infinite K] [Fintype ι]
    [DecidableEq ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (h : ∃ T ∈ subrankSupportSpace K n r hr, LinearMap.range (dPsiId K (r := r) T) = ⊤) :
    r ≤ genericSubrank K n := by
  obtain ⟨T, hT, hsurj⟩ := h
  have hT_tan : T ∈ tangentSupportSpace K n r := by
    rw [mem_tangentSupportSpace_iff]; intro x hx
    exact hT.1 (fun i ↦ ⟨(x i).val, hx.1 i⟩) fun heq ↦ hx.2 fun i j ↦ congrArg Fin.val (heq i j)
  let v := mkParam K r (fun _ ↦ 1) T
  have hm : paramMat K v = fun _ ↦ 1 := funext fun i ↦ paramMat_mkParam K r _ _ i
  have ht : paramTensor K v = T := paramTensor_mkParam K r _ hT_tan
  refine lemma_14_general_of_point hι hr ⟨v, ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, aeval_paramOpenPoly_ne_zero_iff, hm, ht]
    exact ⟨fun _ ↦ by simp, hT⟩
  · rw [hm, ht]; exact hsurj

/-- **Corollary 16 (general order)**: over an infinite field `K`, generic surjectivity of
`dPsiId` on `X_r` implies `r ≤ genericSubrank K n`. -/
theorem corollary_16_general {K ι : Type*} [Field K] [Infinite K] [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (h : ∃ V : Set (SupportCoord n r → K),
      @IsOpen (SupportCoord n r → K)
        (AlgebraicGeometry.affineZariskiTopology K (SupportCoord n r)) V ∧
      V.Nonempty ∧
      V ⊆ {f : SupportCoord n r → K | ∀ a : Fin r, f (diagSupportCoord n r hr a) ≠ 0} ∧
      ∀ f ∈ V, LinearMap.range (dPsiId K (r := r) (supportCoordEmbed K n r f)) = ⊤) :
    r ≤ genericSubrank K n := by
  obtain ⟨V, -, ⟨f, hf⟩, hsub, hsurj⟩ := h
  exact corollary_16_general_of_point hι hr
    ⟨supportCoordEmbed K n r f, supportCoordEmbed_mem_subrankSupportSpace hr (hsub hf), hsurj f hf⟩

/-- **Corollary 16 (3-tensors)**. -/
theorem corollary_16 {K : Type*} [Field K] [Infinite K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i)
    (h : ∃ V : Set (SupportCoord (threeDims n₁ n₂ n₃) r → K),
      @IsOpen (SupportCoord (threeDims n₁ n₂ n₃) r → K)
        (AlgebraicGeometry.affineZariskiTopology K (SupportCoord (threeDims n₁ n₂ n₃) r)) V ∧
      V.Nonempty ∧
      V ⊆ {f : SupportCoord (threeDims n₁ n₂ n₃) r → K |
        ∀ a : Fin r, f (diagSupportCoord (threeDims n₁ n₂ n₃) r hr a) ≠ 0} ∧
      ∀ f ∈ V, LinearMap.range (dPsiId K (r := r)
        (supportCoordEmbed K (threeDims n₁ n₂ n₃) r f)) = ⊤) :
    r ≤ genericSubrank K (threeDims n₁ n₂ n₃) :=
  corollary_16_general (by decide) hr h

/-- **Corollary 16 converse (general order, characteristic `0`)**. -/
theorem corollary_16_converse_general {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (hr_le : r ≤ genericSubrank K n) :
    ∃ V : Set (SupportCoord n r → K),
      @IsOpen (SupportCoord n r → K)
        (AlgebraicGeometry.affineZariskiTopology K (SupportCoord n r)) V ∧
      V.Nonempty ∧
      V ⊆ {f : SupportCoord n r → K | ∀ a : Fin r, f (diagSupportCoord n r hr a) ≠ 0} ∧
      ∀ f ∈ V, LinearMap.range (dPsiId K (r := r) (supportCoordEmbed K n r f)) = ⊤ := by
  classical
  let _ : TopologicalSpace (SupportCoord n r → K) :=
    AlgebraicGeometry.affineZariskiTopology K (SupportCoord n r)
  obtain ⟨U, -, ⟨v₀, hv₀⟩, hUsub, hUsurj⟩ := lemma_14_converse_general hι hr hr_le
  let qMap : ParamIdx n r → MvPolynomial (SupportCoord n r) K
    | Sum.inl ⟨_, a, b⟩ => if a = b then 1 else 0
    | Sum.inr y => MvPolynomial.X y
  let φ : (SupportCoord n r → K) → (ParamIdx n r → K) :=
    fun f ↦ mkParam K r (fun _ ↦ 1) (supportCoordEmbed K n r f)
  have hqMap_eval (f : SupportCoord n r → K) (p : ParamIdx n r) :
      MvPolynomial.aeval f (qMap p) = φ f p := by
    rcases p with ⟨i, a, b⟩ | y
    · simp only [qMap, φ, mkParam_inl]; split_ifs with h <;> simp [Matrix.one_apply, h]
    · simp [qMap, φ, mkParam_inr, supportCoordEmbed_apply, y.2]
  let V₁ : Set (SupportCoord n r → K) := {f | ∀ a : Fin r, f (diagSupportCoord n r hr a) ≠ 0}
  let V₂ : Set (SupportCoord n r → K) :=
    {f | LinearMap.range (dPsiId K (r := r) (supportCoordEmbed K n r f)) = ⊤}
  have hV₁_open : IsOpen V₁ := by
    have heq : V₁ = ⋂ a : Fin r, {f : SupportCoord n r → K |
        MvPolynomial.aeval f (MvPolynomial.X (diagSupportCoord n r hr a) :
          MvPolynomial (SupportCoord n r) K) ≠ 0} := by ext f; simp [V₁]
    rw [heq]
    exact isOpen_iInter_of_finite fun a ↦ AlgebraicGeometry.isOpen_affineZariski_basicOpen _
  have hV₂_open : IsOpen V₂ := by
    have heq : V₂ = ⋃ cIdx : (∀ i, Fin (n i)) ↪ ParamIdx n r,
        {f : SupportCoord n r → K | MvPolynomial.aeval f (MvPolynomial.bind₁ qMap
          ((Matrix.of fun x j ↦
            MvPolynomial.pderiv (cIdx j) (subrankMapPoly K n r x)).det)) ≠ 0} := by
      ext f; simp only [V₂, Set.mem_ofPred_eq, Set.mem_iUnion]
      have hdPsi : dPsiId K (r := r) (supportCoordEmbed K n r f) =
          dPsi (r := r) K (paramMat K (φ f)) (paramTensor K (φ f)) := by
        have hm : (fun i : ι ↦ (1 : Matrix (Fin (n i)) (Fin (n i)) K)) = paramMat K (φ f) :=
          funext fun i ↦ (paramMat_mkParam K r (fun _ ↦ 1) (supportCoordEmbed K n r f) i).symm
        have ht : supportCoordEmbed K n r f = paramTensor K (φ f) :=
          (paramTensor_mkParam K r _ (supportCoordEmbed_mem_tangentSupportSpace K n r f)).symm
        change dPsi (r := r) K (fun _ ↦ 1) (supportCoordEmbed K n r f) =
          dPsi (r := r) K (paramMat K (φ f)) (paramTensor K (φ f))
        rw [hm, ht]
      rw [hdPsi, ← mulVec_surjective_jacobiMatrixAt_subrankMapPoly_iff (φ f),
        AlgebraicGeometry.mulVec_surjective_iff_exists_det_submatrix_ne_zero]
      refine exists_congr fun cIdx ↦ ?_
      have hmat : (TauCeti.jacobiMatrixAt (subrankMapPoly K n r) (φ f)).submatrix id cIdx =
          (MvPolynomial.aeval (φ f)).toRingHom.mapMatrix
            (Matrix.of fun x j ↦ MvPolynomial.pderiv (cIdx j) (subrankMapPoly K n r x)) := by
        ext x j; simp [TauCeti.jacobiMatrixAt_apply]
      rw [hmat, ← RingHom.map_det]
      change MvPolynomial.aeval (φ f)
          (Matrix.of fun x j ↦ MvPolynomial.pderiv (cIdx j) (subrankMapPoly K n r x)).det ≠ 0 ↔ _
      rw [MvPolynomial.aeval_bind₁,
        show (fun p ↦ MvPolynomial.aeval f (qMap p)) = φ f from funext (hqMap_eval f)]
    rw [heq]; exact isOpen_iUnion fun cIdx ↦ AlgebraicGeometry.isOpen_affineZariski_basicOpen _
  let f₀ : SupportCoord n r → K := fun y ↦ v₀ (Sum.inr y)
  have hf₀_open := (aeval_paramOpenPoly_ne_zero_iff K n r hr v₀).mp (hUsub hv₀)
  have hf₀_V₁ : f₀ ∈ V₁ := fun a ↦ by
    have hdiag : (fun i ↦ Fin.castLE (hr i) a) = (diagSupportCoord n r hr a).1 := by
      funext i; exact (diagSupportCoord_val n r hr a i).symm
    have hnot := hdiag.symm ▸ (diagSupportCoord n r hr a).2
    have ha := hf₀_open.2.2 a
    rw [paramTensor_apply] at ha
    simp only [hnot, ↓reduceDIte] at ha
    have hs : (⟨fun i ↦ Fin.castLE (hr i) a, hnot⟩ : SupportCoord n r) =
        diagSupportCoord n r hr a := Subtype.ext hdiag
    simpa [f₀, hs] using ha
  have hf₀_V₂ : f₀ ∈ V₂ := by
    have hsupp : supportCoordEmbed K n r f₀ = paramTensor K v₀ := by
      ext x; rw [supportCoordEmbed_apply, paramTensor_apply]
    let g₀ : ∀ i, GL (Fin (n i)) K :=
      fun i ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero (paramMat K v₀ i) (hf₀_open.1 i)
    have h15 := lemma_15_general (r := r) g₀ (paramTensor K v₀)
    have hgl : (fun i ↦ (g₀ i : Matrix (Fin (n i)) (Fin (n i)) K)) = paramMat K v₀ := rfl
    rw [hgl, hUsurj v₀ hv₀] at h15
    have htop := congrArg (Submodule.map (glPiAction K g₀).symm.toLinearMap) h15.symm
    rw [← Submodule.map_comp] at htop
    have hcomp :
        (glPiAction K g₀).symm.toLinearMap.comp (glPiAction K g₀).toLinearMap = LinearMap.id := by
      ext T x; simp
    rw [hcomp, Submodule.map_id, Submodule.map_top, LinearEquiv.range] at htop
    change LinearMap.range (dPsiId K (r := r) (supportCoordEmbed K n r f₀)) = ⊤
    rw [hsupp]; exact htop
  exact ⟨V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨f₀, hf₀_V₁, hf₀_V₂⟩,
    Set.inter_subset_left, fun f hf ↦ hf.2⟩

/-- **Corollary 16 converse (3-tensors, characteristic `0`)**. -/
theorem corollary_16_converse {K : Type*} [Field K] [CharZero K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i)
    (hr_le : r ≤ genericSubrank K (threeDims n₁ n₂ n₃)) :
    ∃ V : Set (SupportCoord (threeDims n₁ n₂ n₃) r → K),
      @IsOpen (SupportCoord (threeDims n₁ n₂ n₃) r → K)
        (AlgebraicGeometry.affineZariskiTopology K (SupportCoord (threeDims n₁ n₂ n₃) r)) V ∧
      V.Nonempty ∧
      V ⊆ {f : SupportCoord (threeDims n₁ n₂ n₃) r → K |
        ∀ a : Fin r, f (diagSupportCoord (threeDims n₁ n₂ n₃) r hr a) ≠ 0} ∧
      ∀ f ∈ V, LinearMap.range (dPsiId K (r := r)
        (supportCoordEmbed K (threeDims n₁ n₂ n₃) r f)) = ⊤ :=
  corollary_16_converse_general (by decide) hr hr_le

end Lemma15AndCor16

/-! ### Lemmas 17–18, Corollary 19, and Proposition 20 (§3, lines 522–565) -/

section DifferentialImage

/-- Evaluating `dPsiId K T` on `(0, S)` returns `S.1`. -/
theorem dPsiId_zero_left {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (T : (∀ i, Fin (n i)) → K) (S : tangentSupportSpace K n r) :
    dPsiId K T (0, S) = S.1 := by
  have hzero (j : ι) :
      matPiAction K (Function.update (fun i ↦ (1 : Matrix (Fin (n i)) (Fin (n i)) K)) j 0) T =
        0 := by
    ext x; rw [matPiAction_apply]
    exact Finset.sum_eq_zero fun y _ ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp), zero_mul]
  simp only [dPsi_apply, Pi.zero_apply, hzero, Finset.sum_const_zero, zero_add, matPiAction_one]

/-- **Lemma 17 (general order)**: the image of `{0} × Y_r` under `dPsiId K T` is `Y_r`. -/
theorem lemma_17_general {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (T : (∀ i, Fin (n i)) → K) :
    LinearMap.range (dPsiId K T ∘ₗ
        LinearMap.inr K (∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (tangentSupportSpace K n r)) =
      tangentSupportSpace K n r := by
  ext U
  simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearMap.inr_apply, dPsiId_zero_left]
  exact ⟨fun ⟨S, hS⟩ ↦ hS ▸ S.2, fun hU ↦ ⟨⟨U, hU⟩, rfl⟩⟩

/-- **Lemma 17 (3-tensors)**. -/
theorem lemma_17 {K : Type*} [Field K] {n₁ n₂ n₃ r : ℕ}
    (T : (∀ i, Fin (threeDims n₁ n₂ n₃ i)) → K) :
    LinearMap.range (dPsiId K T ∘ₗ
        LinearMap.inr K (∀ i, Matrix (Fin (threeDims n₁ n₂ n₃ i))
          (Fin (threeDims n₁ n₂ n₃ i)) K) (tangentSupportSpace K (threeDims n₁ n₂ n₃) r)) =
      tangentSupportSpace K (threeDims n₁ n₂ n₃) r := lemma_17_general T

/-- Span of the mode-`j` slices of `T`. -/
def modeSliceSpan (K : Type*) [Field K] {ι : Type*} [DecidableEq ι] {n : ι → ℕ} (j : ι)
    (T : (∀ i, Fin (n i)) → K) : Submodule K ((∀ i : ({j}ᶜ : Set ι), Fin (n i)) → K) :=
  Submodule.span K (Set.range (fun a : Fin (n j) ↦ sliceAt K j a T))

private lemma dPsiId_single_zero {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (T : (∀ i, Fin (n i)) → K) (j : ι)
    (A : Matrix (Fin (n j)) (Fin (n j)) K) :
    dPsiId K (r := r) T (Pi.single j A, 0) =
      matPiAction K (Function.update (fun i ↦ (1 : Matrix (Fin (n i)) (Fin (n i)) K)) j A) T := by
  simp only [dPsi_apply, ZeroMemClass.coe_zero, map_zero, add_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; ext x; rw [matPiAction_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij]), zero_mul]
  · intro h; exact (h (Finset.mem_univ j)).elim

private lemma sliceAt_matPiAction_update_one {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (j : ι) (A : Matrix (Fin (n j)) (Fin (n j)) K)
    (T : (∀ i, Fin (n i)) → K) (a : Fin (n j)) :
    sliceAt K j a
        (matPiAction K (Function.update (fun i ↦ (1 : Matrix (Fin (n i)) (Fin (n i)) K)) j A) T) =
      ∑ b : Fin (n j), A a b • sliceAt K j b T := by
  classical
  ext y
  simp only [sliceAt_apply, matPiAction_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let lift : Fin (n j) → (∀ i, Fin (n i)) :=
    fun b ↦ Function.subtypeNeLift (M := fun i ↦ Fin (n i)) j y b
  have hlift_self (b : Fin (n j)) : lift b j = b :=
    Function.subtypeNeLift_compl_self (M := fun i ↦ Fin (n i)) j y b
  have hlift_ne (b : Fin (n j)) (i : ι) (hi : i ≠ j) : lift b i = y ⟨i, hi⟩ :=
    Function.subtypeNeLift_compl_of_ne (M := fun i ↦ Fin (n i)) j y b i hi
  have hterm (z : ∀ i, Fin (n i)) :
      (∏ i, Function.update (fun i ↦ (1 : Matrix (Fin (n i)) (Fin (n i)) K)) j A i
          (lift a i) (z i)) * T z =
        if z = lift (z j) then A a (z j) * T (lift (z j)) else 0 := by
    by_cases hz : z = lift (z j)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz h),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj : Function.update (fun i ↦ (1 : Matrix (Fin (n i)) (Fin (n i)) K)) j A j
          (lift a j) (z j) = A a (z j) := by rw [Function.update_self, hlift_self a]
      have hrest : ∏ i ∈ Finset.univ.erase j,
          Function.update (fun i ↦ (1 : Matrix (Fin (n i)) (Fin (n i)) K)) j A i
            (lift a i) (z i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          have hij := Finset.ne_of_mem_erase hi
          have hzi : z i = lift a i := by
            conv_lhs => rw [hz]
            rw [hlift_ne (z j) i hij, hlift_ne a i hij]
          rw [Function.update_of_ne hij, hzi, Matrix.one_apply_eq]
      rw [hj, hrest, mul_one, congrArg T hz]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
      have hex : ∃ i ≠ j, lift a i ≠ z i := by
        by_contra hall; push Not at hall; apply hz; ext i
        by_cases hij : i = j
        · subst hij; rw [hlift_self (z i)]
        · rw [← hall i hij, hlift_ne (z j) i hij, hlift_ne a i hij]
      obtain ⟨i, hij, hne⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [Function.update_of_ne hij, Matrix.one_apply_ne hne]), zero_mul]
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, ← Finset.sum_filter]
  refine Finset.sum_bij (fun z _ ↦ z j) (fun _ _ ↦ Finset.mem_univ _)
    (fun z₁ hz₁ z₂ hz₂ h ↦ by rw [(Finset.mem_filter.mp hz₁).2, (Finset.mem_filter.mp hz₂).2, h])
    (fun b _ ↦ ⟨lift b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hlift_self b]⟩,
      hlift_self b⟩) (fun _ _ ↦ rfl)

/-- **Lemma 18 (general order)**: the image of `Mat_{n_j, n_j}` in slot `j` under `dPsiId K T`
is `sliceLift K j (modeSliceSpan K j T)`. -/
theorem lemma_18_general {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (j : ι) (T : (∀ i, Fin (n i)) → K) :
    LinearMap.range
        (dPsiId K (r := r) T ∘ₗ
          (LinearMap.inl K (∀ i, Matrix (Fin (n i)) (Fin (n i)) K)
              (tangentSupportSpace K n r)).comp
            (LinearMap.single K (fun i ↦ Matrix (Fin (n i)) (Fin (n i)) K) j)) =
      sliceLift K j (modeSliceSpan K j T) := by
  ext U
  simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearMap.single_apply,
    LinearMap.inl_apply, dPsiId_single_zero, mem_sliceLift_iff]
  constructor
  · rintro ⟨A, rfl⟩ a
    rw [sliceAt_matPiAction_update_one]
    exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  · intro hU
    choose c hc using fun a : Fin (n j) ↦
      (Submodule.mem_span_range_iff_exists_fun K).mp (by simpa [modeSliceSpan] using hU a)
    refine ⟨Matrix.of c, ?_⟩
    ext x
    have hslice := congrFun (hc (x j)) (fun i : ({j}ᶜ : Set ι) ↦ x i.1)
    have hmat := congrFun (sliceAt_matPiAction_update_one j (Matrix.of c) T (x j))
      (fun i : ({j}ᶜ : Set ι) ↦ x i.1)
    simpa [sliceAt_apply, subtypeNeLift_eta j x, Matrix.of_apply] using hmat.trans hslice

/-- **Lemma 18 (3-tensors)**. -/
theorem lemma_18 {K : Type*} [Field K] {n₁ n₂ n₃ r : ℕ} (j : Fin 3)
    (T : (∀ i, Fin (threeDims n₁ n₂ n₃ i)) → K) :
    LinearMap.range
        (dPsiId K (r := r) T ∘ₗ
          (LinearMap.inl K (∀ i, Matrix (Fin (threeDims n₁ n₂ n₃ i))
                (Fin (threeDims n₁ n₂ n₃ i)) K)
              (tangentSupportSpace K (threeDims n₁ n₂ n₃) r)).comp
            (LinearMap.single K
              (fun i ↦ Matrix (Fin (threeDims n₁ n₂ n₃ i)) (Fin (threeDims n₁ n₂ n₃ i)) K) j)) =
      sliceLift K j (modeSliceSpan K j T) := lemma_18_general j T

/-- **Corollary 19 (general order)**: decomposition of `im (dPsiId K T)` into the supremum of
mode slice-lifts and `Y_r`. -/
theorem corollary_19_general {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (T : (∀ i, Fin (n i)) → K) :
    LinearMap.range (dPsiId K (r := r) T) =
      (⨆ j : ι, sliceLift K j (modeSliceSpan K j T)) ⊔ tangentSupportSpace K n r := by
  apply le_antisymm
  · rintro _ ⟨⟨A, S⟩, rfl⟩
    have hin : (A, S) = (∑ j : ι, (Pi.single j (A j), (0 : tangentSupportSpace K n r))) +
        (0, S) := by
      refine Prod.ext ?_ ?_
      · ext i a b; simp [Prod.fst_sum, Finset.sum_apply]
      · simp [Prod.snd_sum]
    have hsplit : dPsiId K (r := r) T (A, S) =
        (∑ j : ι, dPsiId K (r := r) T (Pi.single j (A j), 0)) + dPsiId K (r := r) T (0, S) := by
      conv_lhs => rw [hin, map_add, map_sum]
    rw [hsplit]
    refine Submodule.add_mem_sup (Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j ?_) ?_
    · rw [← lemma_18_general (r := r) j T]; exact ⟨A j, rfl⟩
    · rw [dPsiId_zero_left]; exact S.2
  · refine sup_le (iSup_le fun j ↦ ?_) fun U hU ↦ ⟨(0, ⟨U, hU⟩), dPsiId_zero_left T ⟨U, hU⟩⟩
    rw [← lemma_18_general (r := r) j T]; rintro _ ⟨A, rfl⟩; exact ⟨_, rfl⟩

/-- **Corollary 19 (3-tensors)**. -/
theorem corollary_19 {K : Type*} [Field K] {n₁ n₂ n₃ r : ℕ}
    (T : (∀ i, Fin (threeDims n₁ n₂ n₃ i)) → K) :
    LinearMap.range (dPsiId K (r := r) T) =
      (⨆ j : Fin 3, sliceLift K j (modeSliceSpan K j T)) ⊔
        tangentSupportSpace K (threeDims n₁ n₂ n₃) r := corollary_19_general T

/-- Restrict a coordinate tensor in `K^{n_1,...,n_k}` to its top-left `[r]^k` subtensor. -/
def restrictSubtensor (K : Type*) [Field K] {ι : Type*} {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) :
    ((∀ i, Fin (n i)) → K) →ₗ[K] ((∀ _ : ι, Fin r) → K) where
  toFun U x := U fun i ↦ Fin.castLE (hr i) (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem restrictSubtensor_apply (K : Type*) [Field K] {ι : Type*} {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) (U : (∀ i, Fin (n i)) → K) (x : ∀ _ : ι, Fin r) :
    restrictSubtensor K hr U x = U fun i ↦ Fin.castLE (hr i) (x i) := by rfl

/-- Zero-extend a subtensor in `K^{r,...,r}` back to `K^{n_1,...,n_k}`. -/
def embedSubtensor (K : Type*) [Field K] {ι : Type*} [Fintype ι] {n : ι → ℕ} {r : ℕ}
    (_hr : ∀ i, r ≤ n i) :
    ((∀ _ : ι, Fin r) → K) →ₗ[K] ((∀ i, Fin (n i)) → K) where
  toFun S x := if h : ∀ i, (x i).val < r then S fun i ↦ ⟨(x i).val, h i⟩ else 0
  map_add' _ _ := by ext x; by_cases h : ∀ i, (x i).val < r <;> simp [h]
  map_smul' _ _ := by ext x; by_cases h : ∀ i, (x i).val < r <;> simp [h]

@[simp]
theorem embedSubtensor_apply (K : Type*) [Field K] {ι : Type*} [Fintype ι] {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) (S : (∀ _ : ι, Fin r) → K) (x : ∀ i, Fin (n i)) :
    embedSubtensor K hr S x =
      if h : ∀ i, (x i).val < r then S fun i ↦ ⟨(x i).val, h i⟩ else 0 := by rfl

@[simp]
theorem restrictSubtensor_embedSubtensor (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) (S : (∀ _ : ι, Fin r) → K) :
    restrictSubtensor K hr (embedSubtensor K hr S) = S := by ext x; simp

private lemma sub_embedSubtensor_restrictSubtensor_mem {K ι : Type*} [Field K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) (U : (∀ i, Fin (n i)) → K) :
    U - embedSubtensor K hr (restrictSubtensor K hr U) ∈ tangentSupportSpace K n r := by
  rw [mem_tangentSupportSpace_iff]; intro x hx
  simp only [Pi.sub_apply, embedSubtensor_apply, restrictSubtensor_apply]
  split_ifs with h
  · have hcast : (fun i ↦ Fin.castLE (hr i) ⟨(x i).val, h i⟩) = x := by ext i; rfl
    rw [hcast, sub_self]
  · exact absurd hx.1 h

/-- Top-left `[r]^{k-1}` subslice of the `a`-th mode-`j` slice of `T`. -/
def topLeftSlice (K : Type*) [Field K] {ι : Type*} [DecidableEq ι] {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) (j : ι) (a : Fin (n j)) (T : (∀ i, Fin (n i)) → K) :
    (∀ _ : ({j}ᶜ : Set ι), Fin r) → K :=
  fun y ↦ sliceAt K j a T fun i ↦ Fin.castLE (hr i.1) (y i)

@[simp]
theorem topLeftSlice_apply (K : Type*) [Field K] {ι : Type*} [DecidableEq ι] {n : ι → ℕ}
    {r : ℕ} (hr : ∀ i, r ≤ n i) (j : ι) (a : Fin (n j)) (T : (∀ i, Fin (n i)) → K)
    (y : ∀ _ : ({j}ᶜ : Set ι), Fin r) :
    topLeftSlice K hr j a T y = sliceAt K j a T fun i ↦ Fin.castLE (hr i.1) (y i) := by rfl

/-- Span of all top-left `[r]^{k-1}` mode-`j` slices of `T`. -/
def topLeftSliceSpan (K : Type*) [Field K] {ι : Type*} [DecidableEq ι] {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) (j : ι) (T : (∀ i, Fin (n i)) → K) :
    Submodule K ((∀ _ : ({j}ᶜ : Set ι), Fin r) → K) :=
  Submodule.span K (Set.range (fun a : Fin (n j) ↦ topLeftSlice K hr j a T))

private lemma subtypeNeLift_castLE {ι : Type*} [DecidableEq ι] {n : ι → ℕ} {r : ℕ}
    (hr : ∀ i, r ≤ n i) (j : ι) (y : ({j}ᶜ : Set ι) → Fin r) (a : Fin r) :
    Function.subtypeNeLift (M := fun i ↦ Fin (n i)) j
        (fun i : ({j}ᶜ : Set ι) ↦ Fin.castLE (hr i.1) (y i)) (Fin.castLE (hr j) a) =
      fun k ↦ Fin.castLE (hr k)
        (Function.subtypeNeLift (M := fun _ ↦ Fin r) j y a k) := by
  ext k
  by_cases hk : k = j
  · subst hk; simp [Function.subtypeNeLift_compl_self]
  · simp [Function.subtypeNeLift_compl_of_ne j _ _ k hk]

private lemma sliceLift_topLeft_map_le {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) (j : ι) (T : (∀ i, Fin (n i)) → K) :
    (sliceLift K j (topLeftSliceSpan K hr j T)).map (embedSubtensor K hr) ≤
      sliceLift K j (modeSliceSpan K j T) ⊔ tangentSupportSpace K n r := by
  rintro _ ⟨S, hS, rfl⟩
  rw [SetLike.mem_coe, mem_sliceLift_iff] at hS
  choose c hc using fun a : Fin r ↦
    (Submodule.mem_span_range_iff_exists_fun K).mp (by simpa [topLeftSliceSpan] using hS a)
  let U : (∀ i, Fin (n i)) → K := fun x ↦
    if hx : (x j).val < r then
      ∑ b : Fin (n j), c ⟨(x j).val, hx⟩ b * sliceAt K j b T fun i ↦ x i.1
    else 0
  have hU_mem : U ∈ sliceLift K j (modeSliceSpan K j T) := by
    rw [mem_sliceLift_iff]; intro a
    by_cases ha : a.val < r
    · have hslice : sliceAt K j a U = ∑ b : Fin (n j), c ⟨a.val, ha⟩ b • sliceAt K j b T := by
        ext y; simp [U, Function.subtypeNeLift_compl_self, ha]
      rw [hslice]
      exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    · have hslice : sliceAt K j a U = 0 := by ext y; simp [U, Function.subtypeNeLift_compl_self, ha]
      rw [hslice]; exact Submodule.zero_mem _
  have hdiff_mem : embedSubtensor K hr S - U ∈ tangentSupportSpace K n r := by
    rw [mem_tangentSupportSpace_iff]; intro x hx
    have h1 : (x j).val < r := hx.1 j
    have hx1 : ∀ i, (x i).val < r := hx.1
    rw [Pi.sub_apply, embedSubtensor_apply, dite_eq_left hx1]
    dsimp only [U]
    rw [dite_eq_left h1]
    have hpt := congrFun (hc ⟨(x j).val, h1⟩) (fun i : ({j}ᶜ : Set ι) ↦ ⟨(x i.1).val, hx1 i.1⟩)
    have hLHS : (∑ b : Fin (n j), c ⟨(x j).val, h1⟩ b * sliceAt K j b T fun i ↦ x i.1) =
        (∑ b : Fin (n j), c ⟨(x j).val, h1⟩ b • topLeftSlice K hr j b T)
          (fun i : ({j}ᶜ : Set ι) ↦ ⟨(x i.1).val, hx1 i.1⟩) := by
      simp [Finset.sum_apply, topLeftSlice_apply, sliceAt_apply]
    rw [hLHS, hpt, sliceAt_apply,
      subtypeNeLift_eta j (fun i ↦ (⟨(x i).val, hx1 i⟩ : Fin r)), sub_self]
  rw [show embedSubtensor K hr S = U + (embedSubtensor K hr S - U) by abel]
  exact Submodule.add_mem_sup hU_mem hdiff_mem

private lemma sliceLift_mode_le_topLeft {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) (j : ι) (T : (∀ i, Fin (n i)) → K) :
    sliceLift K j (modeSliceSpan K j T) ≤
      (sliceLift K j (topLeftSliceSpan K hr j T)).map (embedSubtensor K hr) ⊔
        tangentSupportSpace K n r := by
  intro U hU
  rw [mem_sliceLift_iff] at hU
  have hres : restrictSubtensor K hr U ∈ sliceLift K j (topLeftSliceSpan K hr j T) := by
    rw [mem_sliceLift_iff]; intro a
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (by simpa [modeSliceSpan] using hU (Fin.castLE (hr j) a))
    have hslice : sliceAt K j a (restrictSubtensor K hr U) =
        ∑ b : Fin (n j), c b • topLeftSlice K hr j b T := by
      ext y
      have hpt := congrFun hc (fun i : ({j}ᶜ : Set ι) ↦ Fin.castLE (hr i.1) (y i))
      simp only [sliceAt_apply, restrictSubtensor_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, topLeftSlice_apply] at hpt ⊢
      rw [hpt]
      exact congrArg U (subtypeNeLift_castLE hr j y a).symm
    rw [hslice]
    exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  rw [show U = embedSubtensor K hr (restrictSubtensor K hr U) +
      (U - embedSubtensor K hr (restrictSubtensor K hr U)) by abel]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hres)
    (sub_embedSubtensor_restrictSubtensor_mem hr U)

/-- **Proposition 20 (general order)**: `im (dPsiId K T)` depends only on the top-left
`[r]^{k-1}` subslices of `T`, plus `Y_r`. -/
theorem proposition_20_general {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) (T : (∀ i, Fin (n i)) → K) :
    LinearMap.range (dPsiId K (r := r) T) =
      (⨆ j : ι, (sliceLift K j (topLeftSliceSpan K hr j T)).map (embedSubtensor K hr)) ⊔
        tangentSupportSpace K n r := by
  rw [corollary_19_general]
  refine le_antisymm (sup_le (iSup_le fun j ↦ (sliceLift_mode_le_topLeft hr j T).trans
      (sup_le ((le_iSup (fun i ↦
        (sliceLift K i (topLeftSliceSpan K hr i T)).map (embedSubtensor K hr)) j).trans
        le_sup_left) le_sup_right)) le_sup_right)
    (sup_le (iSup_le fun j ↦ (sliceLift_topLeft_map_le hr j T).trans
      (sup_le ((le_iSup (fun i ↦ sliceLift K i (modeSliceSpan K i T)) j).trans le_sup_left)
        le_sup_right)) le_sup_right)

/-- **Proposition 20 (3-tensors)**. -/
theorem proposition_20 {K : Type*} [Field K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i)
    (T : (∀ i, Fin (threeDims n₁ n₂ n₃ i)) → K) :
    LinearMap.range (dPsiId K (r := r) T) =
      (⨆ j : Fin 3, (sliceLift K j (topLeftSliceSpan K hr j T)).map (embedSubtensor K hr)) ⊔
        tangentSupportSpace K (threeDims n₁ n₂ n₃) r :=
  proposition_20_general hr T

end DifferentialImage

/-! ### Shared Zariski Openness for Slice Covers (§3) -/

section SliceCoverOpen

private lemma isOpen_linearIndependent_decompTuple {K : Type*} [Field K] (r : ℕ) (a : Fin 3 → ℕ) :
    @IsOpen (DecompTupleIdx (cubeDims 3 r) a → K)
        (AlgebraicGeometry.affineZariskiTopology K (DecompTupleIdx (cubeDims 3 r) a))
        {B | ∀ i, LinearIndependent K (decompTupleGen B i)} := by
  classical
  let _ : TopologicalSpace (DecompTupleIdx (cubeDims 3 r) a → K) :=
    AlgebraicGeometry.affineZariskiTopology K (DecompTupleIdx (cubeDims 3 r) a)
  let V₁ : Set (DecompTupleIdx (cubeDims 3 r) a → K) :=
    ⋂ i : Fin 3, ⋃ e : Fin (a i) ↪ (∀ _ : ({i}ᶜ : Set (Fin 3)), Fin r),
      {B | MvPolynomial.aeval B ((Matrix.of fun t y ↦
        (MvPolynomial.X ⟨i, (t, e y)⟩ : MvPolynomial (DecompTupleIdx (cubeDims 3 r) a) K)).det) ≠
        0}
  have heq : V₁ = {B | ∀ i, LinearIndependent K (decompTupleGen B i)} := by
    ext B; simp only [V₁, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    let M : Matrix (Fin (a i)) (∀ _ : ({i}ᶜ : Set (Fin 3)), Fin r) K :=
      Matrix.of fun t y ↦ decompTupleGen B i t y
    rw [show decompTupleGen B i = M.row from rfl,
      Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
    refine exists_congr fun e ↦ ?_
    have hmat : M.submatrix id e = (MvPolynomial.aeval B).toRingHom.mapMatrix
        (Matrix.of fun t y ↦
          (MvPolynomial.X ⟨i, (t, e y)⟩ : MvPolynomial (DecompTupleIdx (cubeDims 3 r) a) K)) := by
      ext t y; simp [M, decompTupleGen_apply]
    rw [hmat, ← RingHom.map_det]; rfl
  rw [← heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iUnion fun e ↦
    AlgebraicGeometry.isOpen_affineZariski_basicOpen _

private lemma isOpen_sup_sliceLift_eq_top {K : Type*} [Field K] (r : ℕ) (a : Fin 3 → ℕ)
    (W : Submodule K ((∀ _ : Fin 3, Fin r) → K)) :
    @IsOpen (DecompTupleIdx (cubeDims 3 r) a → K)
        (AlgebraicGeometry.affineZariskiTopology K (DecompTupleIdx (cubeDims 3 r) a))
        {B | (⨆ i, sliceLift K i (decompTupleSubmodule K B i)) ⊔ W = ⊤} := by
  classical
  let _ : TopologicalSpace (DecompTupleIdx (cubeDims 3 r) a → K) :=
    AlgebraicGeometry.affineZariskiTopology K (DecompTupleIdx (cubeDims 3 r) a)
  let bW := Module.finBasis K W
  let κ := ((i : Fin 3) × Fin r × Fin (a i)) ⊕ Fin (Module.finrank K W)
  let Mpoly : Matrix κ (Fin 3 → Fin r) (MvPolynomial (DecompTupleIdx (cubeDims 3 r) a) K) :=
    Matrix.of fun k x ↦ match k with
      | Sum.inl ⟨i, c, t⟩ => if x i = c then MvPolynomial.X ⟨i, (t, fun j ↦ x j.1)⟩ else 0
      | Sum.inr l => MvPolynomial.C ((bW l : (Fin 3 → Fin r) → K) x)
  let V₂ : Set (DecompTupleIdx (cubeDims 3 r) a → K) :=
    ⋃ cIdx : (Fin 3 → Fin r) ↪ κ,
      {B | MvPolynomial.aeval B ((Mpoly.transpose.submatrix id cIdx).det) ≠ 0}
  have heq : V₂ = {B | (⨆ i, sliceLift K i (decompTupleSubmodule K B i)) ⊔ W = ⊤} := by
    ext B
    let M : Matrix κ (Fin 3 → Fin r) K := Matrix.of fun k x ↦ match k with
      | Sum.inl ⟨i, c, t⟩ => if x i = c then decompTupleGen B i t (fun j ↦ x j.1) else 0
      | Sum.inr l => (bW l : (Fin 3 → Fin r) → K) x
    have hspan : Submodule.span K (Set.range M.row) =
        (⨆ i, sliceLift K i (decompTupleSubmodule K B i)) ⊔ W := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        rcases k with ⟨i, c, t⟩ | l
        · refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem i ?_)
          rw [mem_sliceLift_iff]; intro c'; rw [decompTupleSubmodule_eq_span]
          by_cases hc : c' = c
          · subst hc
            have hs : sliceAt K i c' (M.row (Sum.inl ⟨i, c', t⟩)) = decompTupleGen B i t := by
              ext y; simp [M, Function.subtypeNeLift_compl_self, Function.subtypeNeLift_coe]
            rw [hs]; exact Submodule.subset_span ⟨t, rfl⟩
          · have hs : sliceAt K i c' (M.row (Sum.inl ⟨i, c, t⟩)) = 0 := by
              ext y; simp [M, Function.subtypeNeLift_compl_self, hc]
            rw [hs]; exact Submodule.zero_mem _
        · exact Submodule.mem_sup_right (bW l).2
      · refine sup_le (iSup_le fun i U hU ↦ ?_) fun w hw ↦ ?_
        · rw [mem_sliceLift_iff] at hU
          have hsum : U = ∑ c : Fin r, fun x ↦
              if x i = c then sliceAt K i c U (fun j ↦ x j.1) else 0 := by
            ext x; rw [Finset.sum_apply, Finset.sum_ite_eq Finset.univ (x i)]
            simp only [Finset.mem_univ, ↓reduceIte, sliceAt_apply]
            exact (congrArg U (subtypeNeLift_eta i x)).symm
          rw [hsum]; refine Submodule.sum_mem _ fun c _ ↦ ?_
          obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
            (by simpa [decompTupleSubmodule_eq_span] using hU c)
          have hvec : (fun x : Fin 3 → Fin r ↦
                if x i = c then sliceAt K i c U (fun j ↦ x j.1) else 0) =
              ∑ t : Fin (a i), coeff t • M.row (Sum.inl ⟨i, c, t⟩) := by
            ext x; by_cases hx : x i = c
            · have hpt := congrFun hcoeff (fun j : ({i}ᶜ : Set (Fin 3)) ↦ x j.1)
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hx, ↓reduceIte, M,
                Matrix.row_apply, Matrix.of_apply] at hpt ⊢; exact hpt.symm
            · simp [hx, M, Finset.sum_apply]
          rw [hvec]; exact Submodule.sum_mem _ fun t _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl ⟨i, c, t⟩, rfl⟩)
        · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
            (show (⟨w, hw⟩ : W) ∈ Submodule.span K (Set.range bW) by rw [bW.span_eq]; trivial)
          rw [show w = ∑ l : Fin (Module.finrank K W), c l • M.row (Sum.inr l) from by
            ext x; simpa [M, Finset.sum_apply] using (congrArg (fun z : W ↦ z.1 x) hc).symm]
          exact Submodule.sum_mem _ fun l _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr l, rfl⟩)
    have hrange : LinearMap.range M.transpose.mulVecLin = Submodule.span K (Set.range M.row) := by
      ext v
      rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun K]
      simp only [Matrix.mulVecLin_apply]
      exact exists_congr fun u ↦ ⟨fun h ↦ by
        ext x; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun h x,
        fun h ↦ by
        ext x; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun h x⟩
    have hsurj : M.transpose.mulVec.Surjective ↔ Submodule.span K (Set.range M.row) = ⊤ := by
      rw [← hrange]; exact (LinearMap.range_eq_top (f := M.transpose.mulVecLin)).symm
    dsimp only [V₂]; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [← hspan, ← hsurj, AlgebraicGeometry.mulVec_surjective_iff_exists_det_submatrix_ne_zero]
    refine exists_congr fun cIdx ↦ ?_
    have hmat : M.transpose.submatrix id cIdx =
        (MvPolynomial.aeval B).toRingHom.mapMatrix (Mpoly.transpose.submatrix id cIdx) := by
      ext x j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.transpose_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply]
      rcases cIdx j with ⟨i, c, t⟩ | l
      · simp only [M, Mpoly, Matrix.of_apply, decompTupleGen_apply]
        by_cases hx : x i = c <;> simp [hx]
      · simp [M, Mpoly]
    rw [hmat, ← RingHom.map_det]; rfl
  rw [← heq]; exact isOpen_iUnion fun cIdx ↦ AlgebraicGeometry.isOpen_affineZariski_basicOpen _

end SliceCoverOpen

/-! ### Theorem 13 (§3, line 442) -/

section Theorem13

private lemma embedSubtensor_top_sup_tangent_eq_top {K ι : Type*} [Field K] [Fintype ι]
    {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    (⊤ : Submodule K ((∀ _ : ι, Fin r) → K)).map (embedSubtensor K hr) ⊔
        tangentSupportSpace K n r = ⊤ := by
  rw [eq_top_iff]; intro U _
  rw [show U = embedSubtensor K hr (restrictSubtensor K hr U) +
      (U - embedSubtensor K hr (restrictSubtensor K hr U)) by abel]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem Submodule.mem_top)
    (sub_embedSubtensor_restrictSubtensor_mem hr U)

private noncomputable def tensorOfSliceTuple {K : Type*} [Field K] {k : ℕ} {n : Fin k → ℕ}
    {r : ℕ} (hr : ∀ i, r ≤ n i) (B : DecompTupleIdx (cubeDims k r) (fun i ↦ n i - r) → K) :
    (∀ i, Fin (n i)) → K := by
  classical
  exact fun x ↦
    if _ : ∃ a : Fin r, x = fun i ↦ Fin.castLE (hr i) a then 1
    else if h : ∃ j : Fin k, r ≤ (x j).val ∧ ∀ i ≠ j, (x i).val < r then
      let j := Classical.choose h
      have hj : r ≤ (x j).val ∧ ∀ i ≠ j, (x i).val < r := Classical.choose_spec h
      have : (x j).val < n j := (x j).isLt
      decompTupleGen B j ⟨(x j).val - r, by omega⟩
        fun i ↦ ⟨(x i.1).val, hj.2 i.1 (Set.mem_compl_singleton_iff.mp i.2)⟩
    else 0

private lemma tensorOfSliceTuple_mem_subrankSupportSpace {K : Type*} [Field K] {k : ℕ}
    {n : Fin k → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (B : DecompTupleIdx (cubeDims k r) (fun i ↦ n i - r) → K) :
    tensorOfSliceTuple hr B ∈ subrankSupportSpace K n r hr := by
  classical
  rw [mem_subrankSupportSpace_iff]
  refine ⟨fun x hx ↦ ?_, fun a ↦ ?_⟩
  · unfold tensorOfSliceTuple
    have h1 : ¬ ∃ a : Fin r,
        (fun i ↦ Fin.castLE (hr i) (x i)) = (fun i ↦ Fin.castLE (hr i) a) := by
      rintro ⟨a, ha⟩; exact hx fun i j ↦ Fin.ext
        ((congrArg Fin.val (congrFun ha i)).trans (congrArg Fin.val (congrFun ha j)).symm)
    have h2 : ¬ ∃ j : Fin k, r ≤ (Fin.castLE (hr j) (x j)).val ∧
        ∀ i ≠ j, (Fin.castLE (hr i) (x i)).val < r := by
      rintro ⟨j, hj, -⟩; exact absurd hj (not_le.mpr (x j).isLt)
    dsimp only; rw [dite_eq_right h1, dite_eq_right h2]
  · unfold tensorOfSliceTuple; dsimp only; rw [dite_eq_left ⟨a, rfl⟩]; exact one_ne_zero

private lemma topLeftSlice_tensorOfSliceTuple {K : Type*} [Field K] {k : ℕ} {n : Fin k → ℕ}
    {r : ℕ} (hr : ∀ i, r ≤ n i)
    (B : DecompTupleIdx (cubeDims k r) (fun i ↦ n i - r) → K) (j : Fin k)
    (t : Fin (n j - r)) :
    topLeftSlice K hr j ⟨r + t.val, by have := t.isLt; omega⟩ (tensorOfSliceTuple hr B) =
      decompTupleGen B j t := by
  classical
  ext y
  let a : Fin (n j) := ⟨r + t.val, by have := t.isLt; omega⟩
  let x : ∀ i, Fin (n i) :=
    Function.subtypeNeLift (M := fun i ↦ Fin (n i)) j
      (fun i : ({j}ᶜ : Set (Fin k)) ↦ Fin.castLE (hr i.1) (y i)) a
  have hxj : (x j).val = r + t.val := by
    rw [show x j = a from Function.subtypeNeLift_compl_self (M := fun i ↦ Fin (n i)) j _ a]
  have hxi (i : Fin k) (hi : i ≠ j) : (x i).val < r := by
    have hx_eq : x i = Fin.castLE (hr i) (y ⟨i, hi⟩) :=
      Function.subtypeNeLift_compl_of_ne (M := fun i ↦ Fin (n i)) j
        (fun i : ({j}ᶜ : Set (Fin k)) ↦ Fin.castLE (hr i.1) (y i)) a i hi
    rw [hx_eq, Fin.val_castLE]
    exact (y ⟨i, hi⟩).isLt
  have hnot1 : ¬ ∃ b : Fin r, x = fun i ↦ Fin.castLE (hr i) b := by
    rintro ⟨b, hb⟩
    have hle := congrArg (fun z ↦ (z j).val) hb
    simp only [hxj, Fin.val_castLE] at hle
    have := b.isLt; omega
  have hex2 : ∃ j' : Fin k, r ≤ (x j').val ∧ ∀ i ≠ j', (x i).val < r :=
    ⟨j, by rw [hxj]; omega, hxi⟩
  simp only [topLeftSlice_apply, sliceAt_apply]
  change tensorOfSliceTuple hr B x = decompTupleGen B j t y
  unfold tensorOfSliceTuple; dsimp only; rw [dite_eq_right hnot1, dite_eq_left hex2]
  have hchoose : Classical.choose hex2 = j := by
    by_contra hne; have h1 := (Classical.choose_spec hex2).1; have h2 := hxi _ hne; omega
  have haux : ∀ (j' : Fin k) (hj' : r ≤ (x j').val ∧ ∀ i ≠ j', (x i).val < r), j' = j →
      decompTupleGen B j' ⟨(x j').val - r, by have := (x j').isLt; omega⟩
        (fun i ↦ ⟨(x i.1).val, hj'.2 i.1 (Set.mem_compl_singleton_iff.mp i.2)⟩) =
      decompTupleGen B j t y := by
    intro j' hj' heq; subst heq; simp only [decompTupleGen_apply]
    have hsub_eq : (⟨(x j').val - r, by have := (x j').isLt; omega⟩ : Fin (n j' - r)) = t :=
      Fin.ext (by dsimp; rw [hxj]; omega)
    have hy_eq : (fun i : ({j'}ᶜ : Set (Fin k)) ↦
        (⟨(x i.1).val, hj'.2 i.1 (Set.mem_compl_singleton_iff.mp i.2)⟩ : Fin r)) = y := by
      ext ⟨i, hi⟩
      have hi' : i ≠ j' := Set.mem_compl_singleton_iff.mp hi
      have hx_eq : x i = Fin.castLE (hr i) (y ⟨i, hi'⟩) :=
        Function.subtypeNeLift_compl_of_ne (M := fun i ↦ Fin (n i)) j'
          (fun i : ({j'}ᶜ : Set (Fin k)) ↦ Fin.castLE (hr i.1) (y i)) a i hi'
      simp [hx_eq]
    rw [hsub_eq, hy_eq]
  exact haux (Classical.choose hex2) (Classical.choose_spec hex2) hchoose

/-- **Theorem 13 (general order)**: over an infinite field `K`, if the `r`-cube admits a
generic slice cover by subspaces of dimensions `n_i - r`, then `r ≤ genericSubrank K n`. -/
theorem theorem_13_general {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 2 ≤ k)
    {n : Fin k → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (_hdim : ∀ i, n i - r ≤ r ^ (k - 1))
    (h : HasGenericSliceCover K (cubeDims k r) (fun i ↦ n i - r)) :
    r ≤ genericSubrank K n := by
  rw [hasGenericSliceCover_iff] at h
  obtain ⟨U, -, ⟨B, hB⟩, hcov⟩ := h
  have hT_ex : ∃ T ∈ subrankSupportSpace K n r hr,
      ∀ j, decompTupleSubmodule K B j ≤ topLeftSliceSpan K hr j T := by
    refine ⟨tensorOfSliceTuple hr B, tensorOfSliceTuple_mem_subrankSupportSpace hr B, fun j ↦ ?_⟩
    rw [decompTupleSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    rw [← topLeftSlice_tensorOfSliceTuple hr B j t]
    exact Submodule.subset_span ⟨⟨r + t.val, by have := t.isLt; omega⟩, rfl⟩
  obtain ⟨T, hT_mem, hT_sub⟩ := hT_ex
  refine corollary_16_general_of_point (by simpa using hk) hr ⟨T, hT_mem, ?_⟩
  have hmap_top :
      (⊤ : Submodule K ((∀ _ : Fin k, Fin r) → K)).map (embedSubtensor K hr) ≤
        ⨆ j : Fin k, (sliceLift K j (topLeftSliceSpan K hr j T)).map (embedSubtensor K hr) := by
    rw [← (hcov B hB).2, Submodule.map_iSup]
    exact iSup_le fun j ↦ (Submodule.map_mono (sliceLift_mono K j (hT_sub j))).trans
      (le_iSup (fun i ↦ (sliceLift K i (topLeftSliceSpan K hr i T)).map (embedSubtensor K hr)) j)
  rw [proposition_20_general hr T, eq_top_iff, ← embedSubtensor_top_sup_tangent_eq_top hr]
  exact sup_le_sup_right hmap_top (tangentSupportSpace K n r)

/-- **Theorem 13 (3-tensors)**. -/
theorem theorem_13 {K : Type*} [Field K] [Infinite K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i)
    (hdim : ∀ i, threeDims n₁ n₂ n₃ i - r ≤ r ^ 2)
    (h : HasGenericSliceCover K (cubeDims 3 r) (fun i ↦ threeDims n₁ n₂ n₃ i - r)) :
    r ≤ genericSubrank K (threeDims n₁ n₂ n₃) :=
  theorem_13_general (by decide) hr hdim h

private def matTupleEquiv (K : Type*) [Field K] (r : ℕ) (a : Fin 3 → ℕ) :
    ((i : Fin 3) → Fin (a i) → Matrix (Fin r) (Fin r) K) ≃ₗ[K]
      (DecompTupleIdx (cubeDims 3 r) a → K) where
  toFun M x := matEquivCompl K x.1 r (M x.1 x.2.1) x.2.2
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp
  invFun B i t := (matEquivCompl K i r).symm (decompTupleGen B i t)
  left_inv M := by
    ext i t a b; dsimp only
    rw [matEquivCompl_symm_apply, decompTupleGen_apply, matEquivCompl_apply]
    fin_cases i <;> simp
  right_inv B := by
    ext ⟨i, t, y⟩; dsimp only
    rw [← decompTupleGen_apply B i t y]
    exact congrFun ((matEquivCompl K i r).apply_symm_apply (decompTupleGen B i t)) y

/-- **Theorem 13 (3-tensors, matrix-subspace formulation via `matSliceLift`)**. -/
theorem theorem_13_mat {K : Type*} [Field K] [Infinite K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i)
    (hdim : ∀ i, threeDims n₁ n₂ n₃ i - r ≤ r ^ 2)
    (h : ∃ U : Set ((i : Fin 3) → Fin (threeDims n₁ n₂ n₃ i - r) → Matrix (Fin r) (Fin r) K),
      @IsOpen _ (AlgebraicGeometry.affineZariskiTopology K
        ((i : Fin 3) × Fin (threeDims n₁ n₂ n₃ i - r) × (Fin r × Fin r)))
        ((fun M ⟨i, t, a, b⟩ ↦ M i t a b) '' U) ∧
      U.Nonempty ∧
      ∀ M ∈ U, (∀ i, LinearIndependent K (M i)) ∧
        ⨆ i, matSliceLift K i (Submodule.span K (Set.range (M i))) = ⊤) :
    r ≤ genericSubrank K (threeDims n₁ n₂ n₃) := by
  let a : Fin 3 → ℕ := fun i ↦ threeDims n₁ n₂ n₃ i - r
  obtain ⟨U, -, ⟨M₀, hM₀⟩, hU⟩ := h
  let B₀ : DecompTupleIdx (cubeDims 3 r) a → K := matTupleEquiv K r a M₀
  have hB₀_li (i : Fin 3) : LinearIndependent K (decompTupleGen B₀ i) := by
    have hgen : decompTupleGen B₀ i = fun t ↦ matEquivCompl K i r (M₀ i t) := by
      ext t y; simp [B₀, matTupleEquiv]
    rw [hgen]
    exact ((matEquivCompl K i r).toLinearMap.linearIndependent_iff
      (matEquivCompl K i r).ker).2 ((hU M₀ hM₀).1 i)
  have hB₀_cov : (⨆ i, sliceLift K i (decompTupleSubmodule K B₀ i)) ⊔ ⊥ = ⊤ := by
    rw [sup_bot_eq, ← (hU M₀ hM₀).2]
    refine iSup_congr fun i ↦ ?_
    rw [matSliceLift_eq, decompTupleSubmodule_eq_span, Submodule.map_span, ← Set.range_comp]
    congr 1
    exact congrArg (Submodule.span K)
      (congrArg Set.range (funext fun t ↦ funext fun y ↦ by simp [B₀, matTupleEquiv]))
  let _ : TopologicalSpace (DecompTupleIdx (cubeDims 3 r) a → K) :=
    AlgebraicGeometry.affineZariskiTopology K (DecompTupleIdx (cubeDims 3 r) a)
  refine theorem_13_general (by decide) hr hdim ?_
  rw [hasGenericSliceCover_iff]
  exact ⟨{B | ∀ i, LinearIndependent K (decompTupleGen B i)} ∩
      {B | (⨆ i, sliceLift K i (decompTupleSubmodule K B i)) ⊔ ⊥ = ⊤},
    (isOpen_linearIndependent_decompTuple r a).inter (isOpen_sup_sliceLift_eq_top r a ⊥),
    ⟨B₀, hB₀_li, hB₀_cov⟩, fun B hB ↦ ⟨hB.1, by simpa using hB.2⟩⟩

end Theorem13

/-! ### Theorem 21 (§3, line 595) -/

section Theorem21

private def diagSlicesSpan (K : Type*) [Field K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i) (j : Fin 3)
    (T : (∀ i, Fin (threeDims n₁ n₂ n₃ i)) → K) :
    Submodule K ((∀ _ : ({j}ᶜ : Set (Fin 3)), Fin r) → K) :=
  Submodule.span K (Set.range (fun a : Fin r ↦ topLeftSlice K hr j (Fin.castLE (hr j) a) T))

private def extraSlicesSpan (K : Type*) [Field K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i) (j : Fin 3)
    (T : (∀ i, Fin (threeDims n₁ n₂ n₃ i)) → K) :
    Submodule K ((∀ _ : ({j}ᶜ : Set (Fin 3)), Fin r) → K) :=
  Submodule.span K (Set.range (fun t : Fin (threeDims n₁ n₂ n₃ j - r) ↦
    topLeftSlice K hr j ⟨r + t.val, by have := t.isLt; omega⟩ T))

private lemma topLeftSliceSpan_eq_sup {K : Type*} [Field K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i) (j : Fin 3)
    (T : (∀ i, Fin (threeDims n₁ n₂ n₃ i)) → K) :
    topLeftSliceSpan K hr j T = diagSlicesSpan K hr j T ⊔ extraSlicesSpan K hr j T := by
  apply le_antisymm
  · rw [topLeftSliceSpan, Submodule.span_le]; rintro _ ⟨a, rfl⟩
    by_cases ha : a.val < r
    · refine Submodule.mem_sup_left (Submodule.subset_span ⟨⟨a.val, ha⟩, ?_⟩)
      congr 2
    · refine Submodule.mem_sup_right
        (Submodule.subset_span ⟨⟨a.val - r, by have := a.isLt; omega⟩, ?_⟩)
      dsimp only; congr 1; exact Fin.ext (by dsimp; omega)
  · exact sup_le (Submodule.span_mono fun _ ⟨a, h⟩ ↦ ⟨_, h⟩)
      (Submodule.span_mono fun _ ⟨t, h⟩ ↦ ⟨_, h⟩)

private lemma topLeftSlice_diag_eq_ite {K : Type*} [Field K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i) {T : (∀ i, Fin (threeDims n₁ n₂ n₃ i)) → K}
    (hT : T ∈ subrankSupportSpace K (threeDims n₁ n₂ n₃) r hr) (j : Fin 3) (a : Fin r)
    (y : ({j}ᶜ : Set (Fin 3)) → Fin r) :
    topLeftSlice K hr j (Fin.castLE (hr j) a) T y =
      if ∀ i : ({j}ᶜ : Set (Fin 3)), y i = a then T (fun k ↦ Fin.castLE (hr k) a) else 0 := by
  have heq : Function.subtypeNeLift (M := fun i ↦ Fin (threeDims n₁ n₂ n₃ i)) j
      (fun i : ({j}ᶜ : Set (Fin 3)) ↦ Fin.castLE (hr i.1) (y i)) (Fin.castLE (hr j) a) =
      fun k ↦ Fin.castLE (hr k) (if h : k = j then a else y ⟨k, h⟩) := by
    ext k; by_cases hk : k = j
    · subst hk; simp [Function.subtypeNeLift_compl_self]
    · simp [Function.subtypeNeLift_compl_of_ne j _ _ k hk, hk]
  rw [topLeftSlice_apply, sliceAt_apply]
  change T (Function.subtypeNeLift (M := fun i ↦ Fin (threeDims n₁ n₂ n₃ i)) j
    (fun i : ({j}ᶜ : Set (Fin 3)) ↦ Fin.castLE (hr i.1) (y i)) (Fin.castLE (hr j) a)) = _
  rw [heq]
  split_ifs with hy
  · congr 1; funext k; by_cases hk : k = j <;> simp [hk, hy]
  · apply hT.1; intro hall; apply hy; rintro ⟨k, hk⟩
    have hk' : k ≠ j := Set.mem_compl_singleton_iff.mp hk
    have h := hall k j
    simp only [dite_eq_right hk'] at h
    exact h

private lemma iSup_sliceLift_diagSlicesSpan_eq_W {K : Type*} [Field K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i) {T : (∀ i, Fin (threeDims n₁ n₂ n₃ i)) → K}
    (hT : T ∈ subrankSupportSpace K (threeDims n₁ n₂ n₃) r hr) :
    (⨆ j : Fin 3, sliceLift K j (diagSlicesSpan K hr j T)) = diagSupportSubspace K r := by
  have hdiag_mem (j : Fin 3) (S : (∀ _ : Fin 3, Fin r) → K) :
      S ∈ sliceLift K j (diagSlicesSpan K hr j T) ↔
        ∀ x : Fin 3 → Fin r, (∃ i₁ i₂ : ({j}ᶜ : Set (Fin 3)), x i₁.1 ≠ x i₂.1) → S x = 0 := by
    rw [mem_sliceLift_iff]
    constructor
    · intro hS x ⟨i₁, i₂, hi⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hS (x j))
      have h0 (a : Fin r) : topLeftSlice K hr j (Fin.castLE (hr j) a) T
          (fun i : ({j}ᶜ : Set (Fin 3)) ↦ x i.1) = 0 := by
        rw [topLeftSlice_diag_eq_ite hr hT, ite_eq_right_iff]
        intro hall; exact absurd ((hall i₁).trans (hall i₂).symm) hi
      have hpt := congrFun hc (fun i : ({j}ᶜ : Set (Fin 3)) ↦ x i.1)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero,
        Finset.sum_const_zero, sliceAt_apply] at hpt
      rw [subtypeNeLift_eta] at hpt
      exact hpt.symm
    · intro hS b; rw [diagSlicesSpan, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun a ↦ (T (fun i ↦ Fin.castLE (hr i) a))⁻¹ *
        S (Function.subtypeNeLift (M := fun _ ↦ Fin r) j
          (fun _ : ({j}ᶜ : Set (Fin 3)) ↦ a) b), ?_⟩
      ext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sliceAt_apply]
      simp_rw [topLeftSlice_diag_eq_ite hr hT]
      by_cases hy : ∀ i₁ i₂ : ({j}ᶜ : Set (Fin 3)), y i₁ = y i₂
      · obtain ⟨i₀⟩ : Nonempty ({j}ᶜ : Set (Fin 3)) := by
          fin_cases j <;> first | exact ⟨⟨1, by decide⟩⟩ | exact ⟨⟨0, by decide⟩⟩
        let a₀ := y i₀
        have hy_eq : y = fun _ ↦ a₀ := funext fun i ↦ hy i i₀
        rw [Finset.sum_eq_single a₀]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (fun i ↦ hy i i₀) h),
            mul_assoc, mul_comm (S _), ← mul_assoc, inv_mul_cancel₀ (hT.2 a₀), one_mul, hy_eq]
        · intro a _ ha
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h i₀).symm ha), mul_zero]
        · intro ha; exact (ha (Finset.mem_univ a₀)).elim
      · push Not at hy; obtain ⟨i₁, i₂, hi⟩ := hy
        have hS0 : S (Function.subtypeNeLift j y b) = 0 := hS _ ⟨i₁, i₂, by
          simpa [Function.subtypeNeLift_compl_of_ne j _ _ i₁.1
              (Set.mem_compl_singleton_iff.mp i₁.2),
            Function.subtypeNeLift_compl_of_ne j _ _ i₂.1 (Set.mem_compl_singleton_iff.mp i₂.2)]
            using hi⟩
        rw [hS0]
        exact Finset.sum_eq_zero fun a _ ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((h i₁).trans (h i₂).symm) hi), mul_zero]
  apply le_antisymm
  · refine iSup_le fun j S hS ↦ (mem_diagSupportSubspace_iff K).2 fun x h01 h02 h12 ↦ ?_
    rw [hdiag_mem j S] at hS
    fin_cases j
    · exact hS x ⟨⟨1, by decide⟩, ⟨2, by decide⟩, h12⟩
    · exact hS x ⟨⟨0, by decide⟩, ⟨2, by decide⟩, h02⟩
    · exact hS x ⟨⟨0, by decide⟩, ⟨1, by decide⟩, h01⟩
  · intro S hS; rw [mem_diagSupportSubspace_iff] at hS
    have hdiag_of (j a b : Fin 3) (ha : a ≠ j) (hb : b ≠ j) (hab : a ≠ b)
        (S' : (Fin 3 → Fin r) → K) (hS' : ∀ x, x a ≠ x b → S' x = 0) :
        S' ∈ sliceLift K j (diagSlicesSpan K hr j T) := by
      rw [hdiag_mem]; rintro x ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, hne⟩
      rw [Set.mem_compl_singleton_iff] at hi₁ hi₂
      have hsub : (i₁ = a ∧ i₂ = b) ∨ (i₁ = b ∧ i₂ = a) := by
        have h12 : i₁.val ≠ i₂.val := fun h ↦ hne (congrArg x (Fin.ext h))
        have ha' := Fin.val_ne_of_ne ha; have hb' := Fin.val_ne_of_ne hb
        have hab' := Fin.val_ne_of_ne hab
        have hi₁' := Fin.val_ne_of_ne hi₁; have hi₂' := Fin.val_ne_of_ne hi₂
        rcases (by omega : (i₁.val = a.val ∧ i₂.val = b.val) ∨
            (i₁.val = b.val ∧ i₂.val = a.val)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨Fin.ext h₁, Fin.ext h₂⟩
        · exact Or.inr ⟨Fin.ext h₁, Fin.ext h₂⟩
      rcases hsub with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hS' x hne
      · exact hS' x hne.symm
    let S₀ : (Fin 3 → Fin r) → K := fun x ↦ if x 1 = x 2 then S x else 0
    let S₁ : (Fin 3 → Fin r) → K := fun x ↦ if x 1 ≠ x 2 ∧ x 0 = x 2 then S x else 0
    let S₂ : (Fin 3 → Fin r) → K := fun x ↦ if x 1 ≠ x 2 ∧ x 0 ≠ x 2 ∧ x 0 = x 1 then S x else 0
    have hS₀ := hdiag_of 0 1 2 (by decide) (by decide) (by decide) S₀ fun x h ↦ by simp [S₀, h]
    have hS₁ := hdiag_of 1 0 2 (by decide) (by decide) (by decide) S₁ fun x h ↦ by simp [S₁, h]
    have hS₂ := hdiag_of 2 0 1 (by decide) (by decide) (by decide) S₂ fun x h ↦ by simp [S₂, h]
    have hsum : S = S₀ + S₁ + S₂ := by
      ext x; simp only [Pi.add_apply, S₀, S₁, S₂]
      by_cases h12 : x 1 = x 2
      · simp [h12]
      · by_cases h02 : x 0 = x 2
        · simp [h12, h02]
        · by_cases h01 : x 0 = x 1 <;> simp [h12, h02, h01, hS x]
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 hS₀)
      (Submodule.mem_iSup_of_mem 1 hS₁)) (Submodule.mem_iSup_of_mem 2 hS₂)

private lemma map_embedSubtensor_sup_tangent_eq_top_iff {K : Type*} [Field K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i)
    {M : Submodule K ((∀ _ : Fin 3, Fin r) → K)} (hW : diagSupportSubspace K r ≤ M) :
    M.map (embedSubtensor K hr) ⊔ tangentSupportSpace K (threeDims n₁ n₂ n₃) r = ⊤ ↔ M = ⊤ := by
  constructor
  · intro htop; rw [eq_top_iff]; intro S _
    have hmem : embedSubtensor K hr S ∈
        M.map (embedSubtensor K hr) ⊔ tangentSupportSpace K (threeDims n₁ n₂ n₃) r :=
      htop.symm ▸ Submodule.mem_top
    obtain ⟨_, ⟨m, hm, rfl⟩, y, hy, heq⟩ := Submodule.mem_sup.mp hmem
    have hres := congrArg (restrictSubtensor K hr) heq
    rw [map_add, restrictSubtensor_embedSubtensor, restrictSubtensor_embedSubtensor] at hres
    have hyW : restrictSubtensor K hr y ∈ diagSupportSubspace K r := by
      rw [mem_diagSupportSubspace_iff]; rw [mem_tangentSupportSpace_iff] at hy
      intro x h01 _ _; exact hy _ ⟨fun i ↦ (x i).isLt, fun hall ↦ h01 (Fin.ext (hall 0 1))⟩
    rw [← hres]; exact M.add_mem hm (hW hyW)
  · intro hM; rw [hM]; exact embedSubtensor_top_sup_tangent_eq_top hr

private lemma range_dPsiId_eq_top_iff_extra_sup_W {K : Type*} [Field K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i)
    {T : (∀ i, Fin (threeDims n₁ n₂ n₃ i)) → K}
    (hT : T ∈ subrankSupportSpace K (threeDims n₁ n₂ n₃) r hr) :
    LinearMap.range (dPsiId K (r := r) T) = ⊤ ↔
      (⨆ j : Fin 3, sliceLift K j (extraSlicesSpan K hr j T)) ⊔ diagSupportSubspace K r = ⊤ := by
  rw [proposition_20 hr T]
  have hsup : (⨆ j : Fin 3, sliceLift K j (topLeftSliceSpan K hr j T)) =
      (⨆ j : Fin 3, sliceLift K j (extraSlicesSpan K hr j T)) ⊔ diagSupportSubspace K r := by
    simp_rw [topLeftSliceSpan_eq_sup, sliceLift_sup]
    rw [iSup_sup_eq, sup_comm, iSup_sliceLift_diagSlicesSpan_eq_W hr hT]
  rw [show (⨆ j : Fin 3, (sliceLift K j (topLeftSliceSpan K hr j T)).map (embedSubtensor K hr)) =
      ((⨆ j : Fin 3, sliceLift K j (extraSlicesSpan K hr j T)) ⊔
        diagSupportSubspace K r).map (embedSubtensor K hr) by rw [← hsup, Submodule.map_iSup]]
  exact map_embedSubtensor_sup_tangent_eq_top_iff hr le_sup_right

/-- **Theorem 21 (forward, arbitrary infinite field)**: if `HasGenericSliceCoverWithW K r (n - r)`
holds, then `r ≤ genericSubrank K (threeDims n₁ n₂ n₃)`. -/
theorem theorem_21 {K : Type*} [Field K] [Infinite K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i)
    (_hdim : ∀ i, threeDims n₁ n₂ n₃ i - r ≤ r ^ 2)
    (h : HasGenericSliceCoverWithW K r (fun i ↦ threeDims n₁ n₂ n₃ i - r)) :
    r ≤ genericSubrank K (threeDims n₁ n₂ n₃) := by
  rw [hasGenericSliceCoverWithW_iff] at h
  obtain ⟨U, -, ⟨B, hB⟩, hcov⟩ := h
  have hT_ex : ∃ T ∈ subrankSupportSpace K (threeDims n₁ n₂ n₃) r hr,
      ∀ j, decompTupleSubmodule K B j ≤ extraSlicesSpan K hr j T := by
    refine ⟨tensorOfSliceTuple hr B, tensorOfSliceTuple_mem_subrankSupportSpace hr B, fun j ↦ ?_⟩
    rw [decompTupleSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨t, rfl⟩; rw [← topLeftSlice_tensorOfSliceTuple hr B j t]
    exact Submodule.subset_span ⟨t, rfl⟩
  obtain ⟨T, hT, hT_sub⟩ := hT_ex
  refine corollary_16_general_of_point (by decide) hr ⟨T, hT, ?_⟩
  have hsup : ⨆ j : Fin 3, sliceLift K j (decompTupleSubmodule K B j) ≤
      ⨆ j : Fin 3, sliceLift K j (extraSlicesSpan K hr j T) := by
    refine iSup_le fun j ↦ ?_
    have hj : sliceLift K (n := fun _ ↦ r) j (decompTupleSubmodule K B j) ≤
        sliceLift K (n := fun _ ↦ r) j (extraSlicesSpan K hr j T) :=
      sliceLift_mono K (n := fun _ ↦ r) j (hT_sub j)
    exact hj.trans (le_iSup (fun i ↦ sliceLift K (n := fun _ ↦ r) i
      (extraSlicesSpan K hr i T)) j)
  rw [range_dPsiId_eq_top_iff_extra_sup_W hr hT, eq_top_iff, ← (hcov B hB).2]
  exact sup_le_sup_right hsup (diagSupportSubspace K r)

/-- **Theorem 21 (converse, characteristic `0`)**: if `r ≤ genericSubrank K (threeDims n₁ n₂ n₃)`
with `r ≤ n_i` and `n_i - r ≤ r^2`, then `HasGenericSliceCoverWithW K r (n - r)` holds. -/
theorem theorem_21_converse {K : Type*} [Field K] [CharZero K] {n₁ n₂ n₃ r : ℕ}
    (hr : ∀ i, r ≤ threeDims n₁ n₂ n₃ i)
    (hdim : ∀ i, threeDims n₁ n₂ n₃ i - r ≤ r ^ 2)
    (hr_le : r ≤ genericSubrank K (threeDims n₁ n₂ n₃)) :
    HasGenericSliceCoverWithW K r (fun i ↦ threeDims n₁ n₂ n₃ i - r) := by
  classical
  let a : Fin 3 → ℕ := fun i ↦ threeDims n₁ n₂ n₃ i - r
  obtain ⟨V, -, ⟨f₀, hf₀⟩, hVsub, hVsurj⟩ := corollary_16_converse_general (by decide) hr hr_le
  let T₀ := supportCoordEmbed K (threeDims n₁ n₂ n₃) r f₀
  have hT₀ := supportCoordEmbed_mem_subrankSupportSpace hr (hVsub hf₀)
  have hT₀_cov : (⨆ j : Fin 3, sliceLift K j (extraSlicesSpan K hr j T₀)) ⊔
      diagSupportSubspace K r = ⊤ := (range_dPsiId_eq_top_iff_extra_sup_W hr hT₀).1 (hVsurj f₀ hf₀)
  let B₀ : DecompTupleIdx (cubeDims 3 r) a → K := fun ⟨j, t, y⟩ ↦
    topLeftSlice K hr j ⟨r + t.val, by have ht : t.val < threeDims n₁ n₂ n₃ j - r := t.isLt; omega⟩
      T₀ y
  have hB₀_extra (j : Fin 3) : decompTupleSubmodule K B₀ j = extraSlicesSpan K hr j T₀ := by
    rw [decompTupleSubmodule_eq_span]
    exact congrArg (Submodule.span K)
      (congrArg Set.range (funext fun t ↦ funext fun y ↦ by simp [B₀]))
  let V₁ : Set (DecompTupleIdx (cubeDims 3 r) a → K) :=
    {B | ∀ i, LinearIndependent K (decompTupleGen B i)}
  let V₂ : Set (DecompTupleIdx (cubeDims 3 r) a → K) :=
    {B | (⨆ i, sliceLift K i (decompTupleSubmodule K B i)) ⊔ diagSupportSubspace K r = ⊤}
  have hV₁_ne : V₁.Nonempty := by
    have hcard (i : Fin 3) : a i ≤ Fintype.card (∀ _ : ({i}ᶜ : Set (Fin 3)), Fin r) := by
      simp only [Fintype.card_fun]
      have hc : ({i}ᶜ : Finset (Fin 3)).card = 2 := by fin_cases i <;> decide
      rw [Fintype.card_fin, Fintype.card_of_subtype ({i}ᶜ : Finset (Fin 3)) (fun _ ↦ by simp), hc]
      exact hdim i
    let e (i : Fin 3) : Fin (a i) ↪ (∀ _ : ({i}ᶜ : Set (Fin 3)), Fin r) :=
      ⟨fun t ↦ (Fintype.equivFin _).symm ⟨t.val, lt_of_lt_of_le t.isLt (hcard i)⟩,
        fun _ _ h ↦ Fin.ext (Fin.mk.inj ((Fintype.equivFin _).symm.injective h))⟩
    let B₁ : DecompTupleIdx (cubeDims 3 r) a → K := fun ⟨i, t, y⟩ ↦ if y = e i t then 1 else 0
    refine ⟨B₁, fun i ↦ Fintype.linearIndependent_iff.2 fun c hc t ↦ ?_⟩
    have hpt := congrFun hc (e i t)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      decompTupleGen_apply, B₁] at hpt
    rw [Finset.sum_eq_single t] at hpt
    · simpa using hpt
    · intro s _ hs
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((e i).injective h.symm) hs), mul_zero]
    · intro ht; exact (ht (Finset.mem_univ t)).elim
  have hV₂_ne : V₂.Nonempty := ⟨B₀, by simpa [V₂, hB₀_extra] using hT₀_cov⟩
  let _ : TopologicalSpace (DecompTupleIdx (cubeDims 3 r) a → K) :=
    AlgebraicGeometry.affineZariskiTopology K (DecompTupleIdx (cubeDims 3 r) a)
  obtain ⟨B, -, hB⟩ := (AlgebraicGeometry.isIrreducible_affineZariski_submodule
      (⊤ : Submodule K (DecompTupleIdx (cubeDims 3 r) a → K))).isPreirreducible V₁ V₂
    (isOpen_linearIndependent_decompTuple r a)
    (isOpen_sup_sliceLift_eq_top r a (diagSupportSubspace K r))
    (by simpa using hV₁_ne) (by simpa using hV₂_ne)
  rw [hasGenericSliceCoverWithW_iff]
  exact ⟨V₁ ∩ V₂, (isOpen_linearIndependent_decompTuple r a).inter
    (isOpen_sup_sliceLift_eq_top r a (diagSupportSubspace K r)), ⟨B, hB⟩, fun _ h ↦ ⟨h.1, h.2⟩⟩

end Theorem21

end Papers.lipics_ccc_2022_9
