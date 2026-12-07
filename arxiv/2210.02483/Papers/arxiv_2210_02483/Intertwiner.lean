module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Refik Mansuroglu, Hanno Sahlmann, "No
   invariant perfect qubit codes", arXiv:2210.02483 (v2), https://arxiv.org/abs/2210.02483, DOI:
   https://doi.org/10.1007/JHEP02(2023)062. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02483.Defs

import PaperLib.RepresentationTheory.SU2.ClebschGordan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import TauCeti.RepresentationTheory.Continuous.Schur

/-!
# Unitary Invariant Forms, Equivariant Bipartition Operators, and Model Independence

This module constructs unitary `SU(2)`-invariant bilinear forms on arbitrary continuous unitary
irreducible representations of `SU(2)`, establishes the equivalence between `IsInvariantTensor`
and `SU(2)`-equivariance of the index-raised bipartition operator `intertwinerOfTensor`
(`Chapters/Basic_Def.tex`, Definition 2.1, and `Chapters/Repartitions.tex`, line 97), and proves
unitary model-independence of `IsInvariantPerfectTensor` across isomorphic site representations
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_02483.exists_unitary_invariantForm_matrix`: existence of a unitary matrix
  `U` satisfying `(siteMatrix π g)ᵀ * U * siteMatrix π g = U` on any continuous unitary
  representation equivalent to `TauCeti.SU2.symPower d`.
* `Papers.arxiv_2210_02483.intertwinerOfTensor`: unitary index-raised bipartition operator
  `H_A →ₗ[ℂ] H_{Aᶜ}` (`bipartitionOp A I ∘ₗ (piKronecker U).toEuclideanLin`).
* `Papers.arxiv_2210_02483.isInvariantTensor_iff_intertwinerOfTensor`: `I` is `SU(2)`-invariant
  iff `intertwinerOfTensor A U I` is an `SU(2)`-intertwiner (`Chapters/Basic_Def.tex`, eq. (2.1)).
* `Papers.arxiv_2210_02483.exists_unitary_intertwining_matrix`: existence of a unitary matrix
  intertwining any two isomorphic continuous unitary irreducible `SU(2)` site representations.
* `Papers.arxiv_2210_02483.siteTransport`,
  `Papers.arxiv_2210_02483.isInvariantPerfectTensor_siteTransport_iff`: transport of invariance
  and perfectness along sitewise unitary equivalences.

## Source correspondence

* `Chapters/Basic_Def.tex`:
  - Definition 2.1 (operator equivariance vs. invariant state): `intertwinerOfTensor`,
    `isInvariantTensor_iff_intertwinerOfTensor`.
* `Chapters/Repartitions.tex`:
  - Remark following Lemma C.4 (isometry equivalence under index-pulling by `ε`):
    `intertwinerOfTensor_adjoint_comp_eq_iff`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset Matrix TauCeti TauCeti.SU2
open scoped InnerProductSpace

namespace Papers.arxiv_2210_02483

/-! ### 1. Unitary invariant forms and equivariant bipartition operators -/

section EquivariantBipartition

private lemma exists_positive_scalar_of_commute_irred {d : ℕ}
    (π : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d + 1))))
    (hirr : Representation.IsIrreducible π.toRepresentation)
    {W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hW_ne : W ≠ 0)
    (hcomm : ∀ g : SU2, Commute (Wᴴ * W) (siteMatrix π g)) :
    ∃ s : ℝ, 0 < s ∧ ((s⁻¹ : ℂ) • W)ᴴ * ((s⁻¹ : ℂ) • W) = 1 ∧
      ((s⁻¹ : ℂ) • W) * ((s⁻¹ : ℂ) • W)ᴴ = 1 := by
  let clm := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Wᴴ * W))
  have hclm_comm : ∀ g : SU2, clm ∘L (π g) = (π g) ∘L clm := fun g ↦ by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hlin : clm.toLinearMap ∘ₗ (π g).toLinearMap = (π g).toLinearMap ∘ₗ clm.toLinearMap := by
      rw [← toEuclideanLin_siteMatrix π g]
      change Matrix.toEuclideanLin (Wᴴ * W) ∘ₗ Matrix.toEuclideanLin (siteMatrix π g) =
        Matrix.toEuclideanLin (siteMatrix π g) ∘ₗ Matrix.toEuclideanLin (Wᴴ * W)
      rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, hcomm g]
    exact LinearMap.congr_fun hlin x
  let f : ContIntertwiningMap π π := { toContinuousLinearMap := clm, isIntertwining' := hclm_comm }
  obtain ⟨c, hc⟩ := ContRepresentation.exists_eq_smul_one_of_isIrreducible π hirr f
  have hmat : Wᴴ * W = c • 1 := by
    apply Matrix.toEuclideanLin.injective
    have hc' := congrArg (fun T : ContIntertwiningMap π π ↦ T.toContinuousLinearMap.toLinearMap) hc
    change Matrix.toEuclideanLin (Wᴴ * W) =
      (c • (1 : EuclideanSpace ℂ (Fin (d + 1)) →L[ℂ] _)).toLinearMap at hc'
    have hR : (c • (1 : EuclideanSpace ℂ (Fin (d + 1)) →L[ℂ] _)).toLinearMap =
        Matrix.toEuclideanLin (c • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) := by
      ext x i; simp [Matrix.toLpLin_one]
    exact hc'.trans hR
  have hc_pos : 0 < RCLike.re c := by
    have htr : (Wᴴ * W).trace = c * ((d : ℂ) + 1) := by
      rw [hmat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      push_cast; ring
    have hre_tr : RCLike.re (Wᴴ * W).trace = RCLike.re c * ((d : ℝ) + 1) := by rw [htr]; simp
    have hpos_tr : 0 < RCLike.re (Wᴴ * W).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        map_sum]
      obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀, W i₀ j₀ ≠ 0 := by
        by_contra h; push Not at h; exact hW_ne (Matrix.ext h)
      refine Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_) ?_
      · change 0 ≤ RCLike.re (star (W i j : ℂ) * (W i j : ℂ))
        rw [RCLike.star_def, RCLike.conj_mul]; norm_cast; positivity
      · refine ⟨j₀, Finset.mem_univ j₀, Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩⟩
        · change 0 ≤ RCLike.re (star (W i j₀ : ℂ) * (W i j₀ : ℂ))
          rw [RCLike.star_def, RCLike.conj_mul]; norm_cast; positivity
        · change 0 < RCLike.re (star (W i₀ j₀ : ℂ) * (W i₀ j₀ : ℂ))
          rw [RCLike.star_def, RCLike.conj_mul]; norm_cast
          exact sq_pos_of_pos (norm_pos_iff.mpr hij)
    have hdim : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    nlinarith
  have hc_real : c = (RCLike.re c : ℂ) := by
    have hc1 : (c • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ))ᴴ = c • 1 := by
      rw [← hmat]; exact (Matrix.isHermitian_conjTranspose_mul_self W).eq
    have h00 := congr_fun₂ hc1 0 0
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact Complex.ext rfl (by
      have := congrArg Complex.im h00
      simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at this ⊢; linarith)
  let s : ℝ := Real.sqrt (RCLike.re c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc_pos
  have hUhU : ((s⁻¹ : ℂ) • W)ᴴ * ((s⁻¹ : ℂ) • W) = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmat, smul_smul,
      hc_real]
    have hcalc : star (s⁻¹ : ℂ) * (s⁻¹ : ℂ) * (RCLike.re c : ℂ) = 1 := by
      have hst : star (s⁻¹ : ℂ) = (s⁻¹ : ℂ) := by simp
      have hs2 : ((s ^ 2 : ℝ) : ℂ) = (RCLike.re c : ℂ) := by
        exact_mod_cast Real.sq_sqrt hc_pos.le
      rw [hst, ← hs2]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne']
    rw [hcalc, one_smul]
  exact ⟨s, hs_pos, hUhU, mul_eq_one_comm.mp hUhU⟩

/-- Every finite-dimensional continuous unitary representation `π` of `SU(2)` equivalent to
`symPower d` admits a unitary matrix `U` satisfying `(siteMatrix π g)ᵀ * U * siteMatrix π g = U`.
-/
theorem exists_unitary_invariantForm_matrix {d : ℕ}
    (π : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d + 1))))
    (hπu : ContRepresentation.IsUnitary π)
    (hπe : Nonempty (π.toRepresentation.Equiv (symPower d))) :
    ∃ U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ g : SU2, (siteMatrix π g)ᵀ * U * siteMatrix π g = U := by
  classical
  have hirr : Representation.IsIrreducible π.toRepresentation :=
    Representation.isIrreducible_of_linearEquiv hπe.some.symm.toLinearEquiv
      (fun g v ↦ by
        simpa using Representation.IntertwiningMap.isIntertwining _ _
          hπe.some.symm.toIntertwiningMap g v)
      (isIrreducible_symPower d)
  let _ := isIrreducible_symPower d
  have hB : ∃ B : LinearMap.BilinForm ℂ (EuclideanSpace ℂ (Fin (d + 1))),
      TauCeti.Representation.IsInvariantForm π.toRepresentation B ∧ B ≠ 0 := by
    let φ := hπe.some
    have hpull {B₀}
        (hinv : TauCeti.Representation.IsInvariantForm (symPower d) B₀)
        (hnd : B₀.Nondegenerate) :
        TauCeti.Representation.IsInvariantForm π.toRepresentation
          (B₀.comp φ.toLinearMap φ.toLinearMap) ∧
          B₀.comp φ.toLinearMap φ.toLinearMap ≠ 0 := by
      refine ⟨TauCeti.Representation.isInvariantForm_iff.mpr fun g x y ↦ ?_, fun h0 ↦ ?_⟩
      · have hx : φ (π g x) = symPower d g (φ x) :=
          Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g x
        have hy : φ (π g y) = symPower d g (φ y) :=
          Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g y
        change B₀ (φ (π g x)) (φ (π g y)) = B₀ (φ x) (φ y)
        rw [hx, hy]; exact hinv.apply g (φ x) (φ y)
      · apply hinv.nondegenerate_iff_ne_zero.mp hnd
        refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
        simpa using DFunLike.congr_fun (DFunLike.congr_fun h0 (φ.symm x)) (φ.symm y)
    rcases Nat.even_or_odd d with hd | hd
    · obtain ⟨B₀, hinv, -, hnd⟩ :=
        (exists_isInvariantForm_isSymm_nondegenerate_symPower_iff d).mpr hd
      exact ⟨_, hpull hinv hnd⟩
    · obtain ⟨B₀, hinv, -, hnd⟩ :=
        (exists_isInvariantForm_isAlt_nondegenerate_symPower_iff d).mpr hd
      exact ⟨_, hpull hinv hnd⟩
  obtain ⟨B, hBinv, hB0⟩ := hB
  let W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    Matrix.of fun i j ↦ B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hW_inv : ∀ g : SU2, (siteMatrix π g)ᵀ * W * siteMatrix π g = W := fun g ↦ by
    ext i j
    have hg := (TauCeti.Representation.isInvariantForm_iff.mp hBinv) g
      (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j (1 : ℂ))
    have hact (k : Fin (d + 1)) :
        π g (EuclideanSpace.single k (1 : ℂ)) =
          ∑ r : Fin (d + 1), siteMatrix π g r k • EuclideanSpace.single r (1 : ℂ) := by
      have hL : π g (EuclideanSpace.single k (1 : ℂ)) =
          Matrix.toEuclideanLin (siteMatrix π g) (EuclideanSpace.single k (1 : ℂ)) :=
        (congrArg (fun L ↦ L (EuclideanSpace.single k (1 : ℂ)))
          (toEuclideanLin_siteMatrix π g)).symm
      rw [hL]; ext s; rw [Matrix.toLpLin_apply]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
    have hmul : ∑ r, (siteMatrix π g)ᵀ i r * ∑ s, W r s * siteMatrix π g s j =
        B (π g (EuclideanSpace.single i 1)) (π g (EuclideanSpace.single j 1)) := by
      rw [hact i, hact j]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum, W, Matrix.of_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    calc ((siteMatrix π g)ᵀ * W * siteMatrix π g) i j
        = ∑ s, (∑ r, siteMatrix π g r i * W r s) * siteMatrix π g s j := by
          simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ r, (siteMatrix π g)ᵀ i r * ∑ s, W r s * siteMatrix π g s j := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ = W i j := hmul.trans hg
  have hW_ne : W ≠ 0 := fun h0 ↦ hB0 <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    have hx : x = ∑ i, x.ofLp i • EuclideanSpace.single i (1 : ℂ) := by
      ext s; simp [Pi.single_apply, mul_ite]
    have hy : y = ∑ j, y.ofLp j • EuclideanSpace.single j (1 : ℂ) := by
      ext s; simp [Pi.single_apply, mul_ite]
    change B x y = 0; rw [hx, hy]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
    have h0ij : (B (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) = 0 :=
      congr_fun₂ h0 i j
    rw [h0ij, mul_zero]
  have hcomm : ∀ g : SU2, Commute (Wᴴ * W) (siteMatrix π g) := fun g ↦ by
    have hg1 := hW_inv g
    have hconj : (siteMatrix π g)ᴴ * Wᴴ * (siteMatrix π g).map star = Wᴴ := by
      have hh := congrArg Matrix.conjTranspose hg1
      have htr : (siteMatrix π g)ᵀᴴ = (siteMatrix π g).map star := by ext a b; rfl
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc, htr] using hh
    have hu := siteMatrix_mul_conjTranspose hπu g
    have hmap : W * siteMatrix π g = (siteMatrix π g).map star * W := by
      have htr : (siteMatrix π g).map star * (siteMatrix π g)ᵀ = 1 := by
        have ht := congrArg Matrix.transpose hu
        have hht : (siteMatrix π g)ᴴᵀ = (siteMatrix π g).map star := by ext a b; rfl
        simpa only [Matrix.transpose_mul, hht, Matrix.transpose_one] using ht
      calc W * siteMatrix π g
          = ((siteMatrix π g).map star * (siteMatrix π g)ᵀ) * (W * siteMatrix π g) := by
            rw [htr, Matrix.one_mul]
        _ = (siteMatrix π g).map star * ((siteMatrix π g)ᵀ * W * siteMatrix π g) := by
            simp only [Matrix.mul_assoc]
        _ = (siteMatrix π g).map star * W := by rw [hg1]
    calc (Wᴴ * W) * siteMatrix π g
        = Wᴴ * ((siteMatrix π g).map star * W) := by rw [Matrix.mul_assoc, hmap]
      _ = (siteMatrix π g * (siteMatrix π g)ᴴ) * (Wᴴ * ((siteMatrix π g).map star * W)) := by
          rw [hu, Matrix.one_mul]
      _ = siteMatrix π g * (((siteMatrix π g)ᴴ * Wᴴ * (siteMatrix π g).map star) * W) := by
          simp only [Matrix.mul_assoc]
      _ = siteMatrix π g * (Wᴴ * W) := by rw [hconj]
  obtain ⟨s, -, hUhU, hUUh⟩ := exists_positive_scalar_of_commute_irred π hirr hW_ne hcomm
  refine ⟨(s⁻¹ : ℂ) • W, hUhU, hUUh, fun g ↦ ?_⟩
  simp only [Matrix.mul_smul, Matrix.smul_mul, hW_inv g]

/-- The `SU(2)`-equivariant bipartition map `intertwinerOfTensor A U I : H_A →ₗ[ℂ] H_{Aᶜ}` obtained
by multiplying `bipartitionOp A I` on the right by the tensor product of sitewise invariant forms
`U i` (satisfying `gᵀ U_i g = U_i`). -/
def intertwinerOfTensor {n : ℕ} {d : Fin n → ℕ} (A : Finset (Fin n))
    (U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    EuclideanSpace ℂ (∀ i : A, Fin (d i + 1)) →ₗ[ℂ]
      EuclideanSpace ℂ (∀ i : {i : Fin n // i ∉ A}, Fin (d i + 1)) :=
  bipartitionOp A I ∘ₗ (Matrix.piKronecker U).toEuclideanLin

/-- Definitional expansion of `intertwinerOfTensor`. -/
theorem intertwinerOfTensor_def {n : ℕ} {d : Fin n → ℕ} (A : Finset (Fin n))
    (U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    intertwinerOfTensor A U I =
      bipartitionOp A I ∘ₗ (Matrix.piKronecker U).toEuclideanLin := by rfl

private lemma piKronecker_toEuclideanLin_eq_bipartitionMatrix_iff {n : ℕ} {d : Fin n → ℕ}
    (M : ∀ i : Fin n, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ)
    (A : Finset (Fin n)) (I J : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    (Matrix.piKronecker M).toEuclideanLin I = J ↔
      (Matrix.piKronecker fun i : {i : Fin n // i ∉ A} ↦ M i.1) *
          bipartitionMatrix A I *
          (Matrix.piKronecker fun i : A ↦ M i.1)ᵀ =
        bipartitionMatrix A J := by
  let MA := Matrix.piKronecker fun i : A ↦ M i.1
  let MB := Matrix.piKronecker fun i : {i : Fin n // i ∉ A} ↦ M i.1
  have hsplit (a a' : ∀ i : A, Fin (d i + 1))
      (b b' : ∀ i : {i : Fin n // i ∉ A}, Fin (d i + 1)) :
      (∏ i : Fin n, M i
        ((bipartitionEquiv A (fun i ↦ Fin (d i + 1))).symm (a, b) i)
        ((bipartitionEquiv A (fun i ↦ Fin (d i + 1))).symm (a', b') i)) =
        MA a a' * MB b b' := by
    have hp := (Fintype.prod_equiv (Equiv.sumCompl (· ∈ A))
      (fun x ↦ match x with
        | Sum.inl i => M i.1 (a i) (a' i)
        | Sum.inr i => M i.1 (b i) (b' i))
      (fun i : Fin n ↦ M i
        ((bipartitionEquiv A (fun i ↦ Fin (d i + 1))).symm (a, b) i)
        ((bipartitionEquiv A (fun i ↦ Fin (d i + 1))).symm (a', b') i))
      (fun x ↦ by rcases x with i | i <;> simp [i.2])).symm
    rw [hp, Fintype.prod_sum_type]; simp [MA, MB, Matrix.piKronecker_apply]
  have hentry (a : ∀ i : A, Fin (d i + 1)) (b : ∀ i : {i : Fin n // i ∉ A}, Fin (d i + 1)) :
      (MB * bipartitionMatrix A I * MAᵀ) b a =
        ((Matrix.piKronecker M).toEuclideanLin I).ofLp
          ((bipartitionEquiv A (fun i ↦ Fin (d i + 1))).symm (a, b)) := by
    rw [Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.piKronecker_apply]
    rw [← Equiv.sum_comp (bipartitionEquiv A (fun i ↦ Fin (d i + 1))).symm,
      Fintype.sum_prod_type]
    calc (MB * bipartitionMatrix A I * MAᵀ) b a
        = ∑ a', (∑ b', MB b b' * bipartitionMatrix A I b' a') * MA a a' := by
          simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ a', ∑ b', (MA a a' * MB b b') *
            I.ofLp ((bipartitionEquiv A (fun i ↦ Fin (d i + 1))).symm (a', b')) := by
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b' _ ↦ by simp [bipartitionMatrix_apply]; ring
      _ = _ := Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ by rw [hsplit]
  constructor
  · intro hIJ; ext b a; rw [hentry a b, hIJ, bipartitionMatrix_apply]
  · intro hM
    ext σ
    have he := congr_fun₂ hM (bipartitionEquiv A (fun i ↦ Fin (d i + 1)) σ).2
      (bipartitionEquiv A (fun i ↦ Fin (d i + 1)) σ).1
    rw [hentry] at he
    simpa only [bipartitionMatrix_apply, Prod.mk.eta, Equiv.symm_apply_apply] using he

/-- When `I` is `SU(2)`-invariant and each `U i` satisfies `gᵀ U_i g = U_i`,
`intertwinerOfTensor A U I` is an `SU(2)`-intertwiner `H_A → H_{Aᶜ}`. -/
theorem intertwinerOfTensor_isIntertwining {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    {I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))} (hI : IsInvariantTensor π I)
    (A : Finset (Fin n))
    {U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hU_inv : ∀ (i : A) (g : SU2),
      (siteMatrix (π i) g)ᵀ * U i * siteMatrix (π i) g = U i) (g : SU2) :
    intertwinerOfTensor A U I ∘ₗ (tensorAction (fun i : A ↦ π i.1) g).toLinearMap =
      (tensorAction (fun i : {i : Fin n // i ∉ A} ↦ π i.1) g).toLinearMap ∘ₗ
        intertwinerOfTensor A U I := by
  let MA := Matrix.piKronecker fun i : A ↦ siteMatrix (π i.1) g
  let MB := Matrix.piKronecker fun i : {i : Fin n // i ∉ A} ↦ siteMatrix (π i.1) g
  let UA := Matrix.piKronecker U
  have hgI : (Matrix.piKronecker fun i ↦ siteMatrix (π i) g).toEuclideanLin I = I := by
    simpa only [tensorAction_apply] using (isInvariantTensor_iff π I).mp hI g
  have hM_inv : MB * bipartitionMatrix A I * MAᵀ = bipartitionMatrix A I :=
    (piKronecker_toEuclideanLin_eq_bipartitionMatrix_iff
      (fun i ↦ siteMatrix (π i) g) A I I).mp hgI
  have hUA_inv : MAᵀ * UA * MA = UA := by
    have hMAt : MAᵀ = Matrix.piKronecker (fun i : A ↦ (siteMatrix (π i.1) g)ᵀ) := by
      ext x y; simp [MA, Matrix.piKronecker_apply]
    rw [hMAt, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    congr 1; funext i; exact hU_inv i g
  have hmat_eq : (bipartitionMatrix A I * UA) * MA = MB * (bipartitionMatrix A I * UA) := by
    calc (bipartitionMatrix A I * UA) * MA
        = bipartitionMatrix A I * (UA * MA) := Matrix.mul_assoc _ _ _
      _ = (MB * bipartitionMatrix A I * MAᵀ) * (UA * MA) := by rw [hM_inv]
      _ = MB * bipartitionMatrix A I * (MAᵀ * UA * MA) := by simp only [Matrix.mul_assoc]
      _ = MB * (bipartitionMatrix A I * UA) := by rw [hUA_inv, Matrix.mul_assoc]
  rw [intertwinerOfTensor_def, bipartitionOp_def, tensorAction_def, tensorAction_def]
  simp only [LinearMap.comp_assoc]
  rw [← Matrix.toLpLin_mul, ← Matrix.toLpLin_mul, ← Matrix.toLpLin_mul, ← Matrix.toLpLin_mul,
    ← Matrix.mul_assoc]
  congr 1

/-- Equivalence between `IsInvariantTensor π I` and `SU(2)`-equivariance of
`intertwinerOfTensor A U I` when each `U i` is unitary and `SU(2)`-invariant
(`Chapters/Basic_Def.tex`, Definition 2.1, eq. (2.1)). -/
theorem isInvariantTensor_iff_intertwinerOfTensor {n : ℕ} {d : Fin n → ℕ}
    {π : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    (A : Finset (Fin n))
    {U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hU_unit' : ∀ i : A, U i * (U i)ᴴ = 1)
    (hU_inv : ∀ (i : A) (g : SU2),
      (siteMatrix (π i) g)ᵀ * U i * siteMatrix (π i) g = U i)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    IsInvariantTensor π I ↔
      ∀ g : SU2,
        intertwinerOfTensor A U I ∘ₗ (tensorAction (fun i : A ↦ π i.1) g).toLinearMap =
          (tensorAction (fun i : {i : Fin n // i ∉ A} ↦ π i.1) g).toLinearMap ∘ₗ
            intertwinerOfTensor A U I := by
  refine ⟨fun hI g ↦ intertwinerOfTensor_isIntertwining hI A hU_inv g, fun hint ↦ ?_⟩
  rw [isInvariantTensor_iff]
  intro g
  rw [tensorAction_apply, piKronecker_toEuclideanLin_eq_bipartitionMatrix_iff _ A]
  let MA := Matrix.piKronecker fun i : A ↦ siteMatrix (π i.1) g
  let MAi := Matrix.piKronecker fun i : A ↦ siteMatrix (π i.1) g⁻¹
  let MB := Matrix.piKronecker fun i : {i : Fin n // i ∉ A} ↦ siteMatrix (π i.1) g
  let UA := Matrix.piKronecker U
  have hg := hint g
  rw [intertwinerOfTensor_def, bipartitionOp_def, tensorAction_def, tensorAction_def] at hg
  simp only [← Matrix.toLpLin_mul, ← Matrix.mul_assoc] at hg
  have hmat : bipartitionMatrix A I * UA * MA = MB * bipartitionMatrix A I * UA :=
    Matrix.toEuclideanLin.injective hg
  have hUA_inv : MAᵀ * UA * MA = UA := by
    have hMAt : MAᵀ = Matrix.piKronecker (fun i : A ↦ (siteMatrix (π i.1) g)ᵀ) := by
      ext x y; simp [MA, Matrix.piKronecker_apply]
    rw [hMAt, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    congr 1; funext i; exact hU_inv i g
  have hUA_u : UA * UAᴴ = 1 := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
      show (fun i : A ↦ U i * (U i)ᴴ) = fun i ↦ 1 from funext hU_unit', Matrix.piKronecker_one]
  have hMA_inv : MA * MAi = 1 := by
    rw [Matrix.piKronecker_mul,
      show (fun i : A ↦ siteMatrix (π i.1) g * siteMatrix (π i.1) g⁻¹) = fun i ↦ 1 from
        funext fun i ↦ by rw [← siteMatrix_mul, mul_inv_cancel, siteMatrix_one],
      Matrix.piKronecker_one]
  have hMAt_UA : MAᵀ * UA = UA * MAi := by
    calc MAᵀ * UA = (MAᵀ * UA * MA) * MAi := by
          rw [Matrix.mul_assoc (MAᵀ * UA), hMA_inv, Matrix.mul_one]
      _ = UA * MAi := by rw [hUA_inv]
  have hmul_UA : (MB * bipartitionMatrix A I * MAᵀ) * UA = bipartitionMatrix A I * UA := by
    calc (MB * bipartitionMatrix A I * MAᵀ) * UA
        = MB * bipartitionMatrix A I * (MAᵀ * UA) := Matrix.mul_assoc _ _ _
      _ = (MB * bipartitionMatrix A I * UA) * MAi := by
          rw [hMAt_UA, ← Matrix.mul_assoc (MB * bipartitionMatrix A I)]
      _ = (bipartitionMatrix A I * UA * MA) * MAi := by rw [← hmat]
      _ = bipartitionMatrix A I * UA := by
          rw [Matrix.mul_assoc (bipartitionMatrix A I * UA), hMA_inv, Matrix.mul_one]
  calc MB * bipartitionMatrix A I * MAᵀ
      = ((MB * bipartitionMatrix A I * MAᵀ) * UA) * UAᴴ := by
        rw [Matrix.mul_assoc (MB * bipartitionMatrix A I * MAᵀ), hUA_u, Matrix.mul_one]
    _ = (bipartitionMatrix A I * UA) * UAᴴ := by rw [hmul_UA]
    _ = bipartitionMatrix A I := by rw [Matrix.mul_assoc, hUA_u, Matrix.mul_one]

/-- When every `U i` is unitary, `intertwinerOfTensor A U I` satisfies `J† J = l • 1` if and
only if `bipartitionOp A I` satisfies `I_A† I_A = l • 1`. -/
theorem intertwinerOfTensor_adjoint_comp_eq_iff {n : ℕ} {d : Fin n → ℕ}
    (A : Finset (Fin n))
    {U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hU_unit : ∀ i : A, (U i)ᴴ * U i = 1) (hU_unit' : ∀ i : A, U i * (U i)ᴴ = 1)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) (l : ℂ) :
    (intertwinerOfTensor A U I).adjoint ∘ₗ intertwinerOfTensor A U I = l • LinearMap.id ↔
      (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = l • LinearMap.id := by
  let UA := Matrix.piKronecker U
  have h1 : UAᴴ * UA = 1 := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
      show (fun i : A ↦ (U i)ᴴ * U i) = fun i ↦ 1 from funext hU_unit, Matrix.piKronecker_one]
  have h2 : UA * UAᴴ = 1 := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
      show (fun i : A ↦ U i * (U i)ᴴ) = fun i ↦ 1 from funext hU_unit', Matrix.piKronecker_one]
  let L := UA.toEuclideanLin
  let Lh := UAᴴ.toEuclideanLin
  have hLhL : Lh ∘ₗ L = LinearMap.id := by
    rw [← Matrix.toLpLin_mul_same, h1, Matrix.toLpLin_one]
  have hLLh : L ∘ₗ Lh = LinearMap.id := by
    rw [← Matrix.toLpLin_mul_same, h2, Matrix.toLpLin_one]
  have hadj : (intertwinerOfTensor A U I).adjoint =
      Lh ∘ₗ (bipartitionOp A I).adjoint := by
    rw [intertwinerOfTensor_def, LinearMap.adjoint_comp,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hadj, intertwinerOfTensor_def]
  constructor
  · intro h
    calc (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I
        = (L ∘ₗ Lh) ∘ₗ (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I ∘ₗ (L ∘ₗ Lh) := by
          rw [hLLh, LinearMap.id_comp, LinearMap.comp_id]
      _ = L ∘ₗ ((Lh ∘ₗ (bipartitionOp A I).adjoint) ∘ₗ (bipartitionOp A I ∘ₗ L)) ∘ₗ Lh := by
          simp only [LinearMap.comp_assoc]
      _ = L ∘ₗ (l • LinearMap.id) ∘ₗ Lh := by rw [h]
      _ = l • (L ∘ₗ Lh) := by simp [LinearMap.comp_smul, LinearMap.smul_comp]
      _ = l • LinearMap.id := by rw [hLLh]
  · intro h
    calc (Lh ∘ₗ (bipartitionOp A I).adjoint) ∘ₗ (bipartitionOp A I ∘ₗ L)
        = Lh ∘ₗ ((bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I) ∘ₗ L := by
          simp only [LinearMap.comp_assoc]
      _ = Lh ∘ₗ (l • LinearMap.id) ∘ₗ L := by rw [h]
      _ = l • (Lh ∘ₗ L) := by simp [LinearMap.comp_smul, LinearMap.smul_comp]
      _ = l • LinearMap.id := by rw [hLhL]

/-- `intertwinerOfTensor A U I = 0` iff `I = 0` when each `U i` is unitary. -/
theorem intertwinerOfTensor_eq_zero_iff {n : ℕ} {d : Fin n → ℕ}
    (A : Finset (Fin n))
    {U : ∀ i : A, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hU_unit' : ∀ i : A, U i * (U i)ᴴ = 1)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    intertwinerOfTensor A U I = 0 ↔ I = 0 := by
  let UA := Matrix.piKronecker U
  have h2 : UA * UAᴴ = 1 := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
      show (fun i : A ↦ U i * (U i)ᴴ) = fun i ↦ 1 from funext hU_unit', Matrix.piKronecker_one]
  constructor
  · intro h
    rw [← bipartitionOp_eq_zero_iff A I]
    calc bipartitionOp A I
        = bipartitionOp A I ∘ₗ (UA.toEuclideanLin ∘ₗ UAᴴ.toEuclideanLin) := by
          rw [← Matrix.toLpLin_mul_same, h2, Matrix.toLpLin_one, LinearMap.comp_id]
      _ = (intertwinerOfTensor A U I) ∘ₗ UAᴴ.toEuclideanLin := by
          rw [intertwinerOfTensor_def, LinearMap.comp_assoc]
      _ = 0 := by rw [h, LinearMap.zero_comp]
  · intro h
    rw [intertwinerOfTensor_def, (bipartitionOp_eq_zero_iff A I).mpr h, LinearMap.zero_comp]

end EquivariantBipartition

/-! ### 2. Unitary sitewise model-independence -/

section ModelIndependence

/-- Any two isomorphic continuous unitary irreducible `SU(2)` representations on
`EuclideanSpace ℂ (Fin (d + 1))` are intertwined by a unitary matrix `V`. -/
theorem exists_unitary_intertwining_matrix {d : ℕ}
    (π ρ : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d + 1))))
    (hπu : ContRepresentation.IsUnitary π)
    (hρu : ContRepresentation.IsUnitary ρ)
    (hirr : Representation.IsIrreducible π.toRepresentation)
    (hφ : Nonempty (π.toRepresentation.Equiv ρ.toRepresentation)) :
    ∃ V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ g : SU2, V * siteMatrix π g = siteMatrix ρ g * V := by
  let φ := hφ.some
  let W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Matrix.toEuclideanLin.symm φ.toLinearMap
  have hW_lin : Matrix.toEuclideanLin W = φ.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hW_ne : W ≠ 0 := fun h0 ↦ by
    have heq := congrArg (fun L : EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] _ ↦
      L (EuclideanSpace.single 0 (1 : ℂ))) hW_lin
    rw [h0, map_zero, LinearMap.zero_apply] at heq
    have hs0 : (EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin (d + 1))) ≠ 0 := by
      intro hs; simpa using congrArg (fun v : EuclideanSpace ℂ (Fin (d + 1)) ↦ v.ofLp 0) hs
    exact hs0 (φ.toLinearEquiv.injective (heq.symm.trans (map_zero φ.toLinearEquiv).symm))
  have hW_int : ∀ g : SU2, W * siteMatrix π g = siteMatrix ρ g * W := fun g ↦ by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, hW_lin,
      toEuclideanLin_siteMatrix, toEuclideanLin_siteMatrix]
    refine LinearMap.ext fun x ↦ ?_
    exact Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g x
  have hcomm : ∀ g : SU2, Commute (Wᴴ * W) (siteMatrix π g) := fun g ↦ by
    have hg1 := hW_int g
    have hconj : (siteMatrix π g)ᴴ * Wᴴ = Wᴴ * (siteMatrix ρ g)ᴴ := by
      simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hg1
    have huπ := siteMatrix_mul_conjTranspose hπu g
    have huρ := siteMatrix_conjTranspose_mul hρu g
    calc (Wᴴ * W) * siteMatrix π g
        = Wᴴ * (siteMatrix ρ g * W) := by rw [Matrix.mul_assoc, hg1]
      _ = (siteMatrix π g * (siteMatrix π g)ᴴ) * (Wᴴ * (siteMatrix ρ g * W)) := by
          rw [huπ, Matrix.one_mul]
      _ = siteMatrix π g * (((siteMatrix π g)ᴴ * Wᴴ) * (siteMatrix ρ g * W)) := by
          simp only [Matrix.mul_assoc]
      _ = siteMatrix π g * (Wᴴ * ((siteMatrix ρ g)ᴴ * siteMatrix ρ g) * W) := by
          rw [hconj]; simp only [Matrix.mul_assoc]
      _ = siteMatrix π g * (Wᴴ * W) := by rw [huρ, Matrix.mul_one]
  obtain ⟨s, -, hVhV, hVVh⟩ := exists_positive_scalar_of_commute_irred π hirr hW_ne hcomm
  refine ⟨(s⁻¹ : ℂ) • W, hVhV, hVVh, fun g ↦ ?_⟩
  simp only [Matrix.smul_mul, Matrix.mul_smul, hW_int g]

/-- Sitewise product operator `(piKronecker V).toEuclideanLin` transporting multipartite tensors. -/
def siteTransport {n : ℕ} {d : Fin n → ℕ}
    (V : ∀ i : Fin n, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ) :
    EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1)) →ₗ[ℂ]
      EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1)) :=
  (Matrix.piKronecker V).toEuclideanLin

theorem siteTransport_def {n : ℕ} {d : Fin n → ℕ}
    (V : ∀ i : Fin n, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ) :
    siteTransport V = (Matrix.piKronecker V).toEuclideanLin := by rfl

@[simp]
theorem siteTransport_eq_zero_iff {n : ℕ} {d : Fin n → ℕ}
    {V : ∀ i : Fin n, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hV : ∀ i, (V i)ᴴ * V i = 1)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    siteTransport V I = 0 ↔ I = 0 := by
  have h1 : (Matrix.piKronecker V)ᴴ * Matrix.piKronecker V = 1 := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
      show (fun i ↦ (V i)ᴴ * V i) = fun _ ↦ 1 from funext hV, Matrix.piKronecker_one]
  constructor
  · intro h0
    have hL := congrArg (Matrix.piKronecker V)ᴴ.toEuclideanLin h0
    rw [siteTransport_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, h1,
      Matrix.toLpLin_one, LinearMap.id_apply, map_zero] at hL
    exact hL
  · intro h0; rw [h0, map_zero]

/-- Sitewise unitary intertwining matrices preserve `IsInvariantTensor`. -/
theorem isInvariantTensor_siteTransport_iff {n : ℕ} {d : Fin n → ℕ}
    {π ρ : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    {V : ∀ i : Fin n, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hint : ∀ i g, V i * siteMatrix (π i) g = siteMatrix (ρ i) g * V i)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    IsInvariantTensor ρ (siteTransport V I) ↔ IsInvariantTensor π I := by
  rw [isInvariantTensor_iff, isInvariantTensor_iff]
  have hcomm (g : SU2) :
      (tensorAction ρ g).toLinearMap (siteTransport V I) =
        siteTransport V ((tensorAction π g).toLinearMap I) := by
    rw [tensorAction_def, tensorAction_def, siteTransport_def, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same,
      Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    have hm : (fun i ↦ siteMatrix (ρ i) g * V i) = fun i ↦ V i * siteMatrix (π i) g :=
      funext fun i ↦ (hint i g).symm
    rw [hm]
  constructor
  · intro h g
    have hg : siteTransport V (tensorAction π g I - I) = 0 := by
      rw [map_sub]
      change siteTransport V ((tensorAction π g).toLinearMap I) - siteTransport V I = 0
      rw [← hcomm g]
      exact sub_eq_zero.mpr (h g)
    exact sub_eq_zero.mp ((siteTransport_eq_zero_iff hV _).mp hg)
  · intro h g
    change (tensorAction ρ g).toLinearMap (siteTransport V I) = siteTransport V I
    rw [hcomm g]
    exact congrArg (siteTransport V) (h g)

/-- Sitewise unitary matrices preserve `IsPerfectTensor`. -/
theorem isPerfectTensor_siteTransport_iff {n : ℕ} {d : Fin n → ℕ}
    {V : ∀ i : Fin n, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hV : ∀ i, (V i)ᴴ * V i = 1) (hV' : ∀ i, V i * (V i)ᴴ = 1)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    IsPerfectTensor (siteTransport V I) ↔ IsPerfectTensor I := by
  suffices hA : ∀ (A : Finset (Fin n)) (l : ℝ),
      (bipartitionOp A (siteTransport V I)).adjoint ∘ₗ bipartitionOp A (siteTransport V I) =
          (l : ℂ) • LinearMap.id ↔
        (bipartitionOp A I).adjoint ∘ₗ bipartitionOp A I = (l : ℂ) • LinearMap.id by
    simp only [isPerfectTensor_iff, hA]
  intro A l
  rw [bipartitionOp_adjoint_comp_eq_smul_iff, bipartitionOp_adjoint_comp_eq_smul_iff]
  have hM : bipartitionMatrix A (siteTransport V I) =
      (Matrix.piKronecker fun i : {i : Fin n // i ∉ A} ↦ V i.1) *
        bipartitionMatrix A I *
        (Matrix.piKronecker fun i : A ↦ V i.1)ᵀ :=
    ((piKronecker_toEuclideanLin_eq_bipartitionMatrix_iff V A I (siteTransport V I)).mp rfl).symm
  let VA := Matrix.piKronecker fun i : A ↦ V i.1
  let VB := Matrix.piKronecker fun i : {i : Fin n // i ∉ A} ↦ V i.1
  have hVB : VBᴴ * VB = 1 := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
      show (fun i : {i : Fin n // i ∉ A} ↦ (V i.1)ᴴ * V i.1) = fun _ ↦ 1 from
        funext fun i ↦ hV i.1, Matrix.piKronecker_one]
  have hVA_u : VA * VAᴴ = 1 := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
      show (fun i : A ↦ V i.1 * (V i.1)ᴴ) = fun _ ↦ 1 from funext fun i ↦ hV' i.1,
      Matrix.piKronecker_one]
  have hVA_u' : VAᴴ * VA = 1 := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
      show (fun i : A ↦ (V i.1)ᴴ * V i.1) = fun _ ↦ 1 from funext fun i ↦ hV i.1,
      Matrix.piKronecker_one]
  have hVAt_l : VAᵀᴴ * VAᵀ = 1 := by
    have ht := congrArg Matrix.transpose hVA_u
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, Matrix.conjTranspose_transpose,
      Matrix.transpose_conjTranspose] using ht
  have hVAt_r : VAᵀ * VAᵀᴴ = 1 := by
    have ht := congrArg Matrix.transpose hVA_u'
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, Matrix.conjTranspose_transpose,
      Matrix.transpose_conjTranspose] using ht
  have hgram : (bipartitionMatrix A (siteTransport V I))ᴴ *
        bipartitionMatrix A (siteTransport V I) =
      VAᵀᴴ * ((bipartitionMatrix A I)ᴴ * bipartitionMatrix A I) * VAᵀ := by
    rw [hM]
    calc (VB * bipartitionMatrix A I * VAᵀ)ᴴ * (VB * bipartitionMatrix A I * VAᵀ)
        = VAᵀᴴ * ((bipartitionMatrix A I)ᴴ * (VBᴴ * VB) * bipartitionMatrix A I) * VAᵀ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = VAᵀᴴ * ((bipartitionMatrix A I)ᴴ * bipartitionMatrix A I) * VAᵀ := by
          rw [hVB, Matrix.mul_one]
  rw [hgram]
  constructor
  · intro h
    calc (bipartitionMatrix A I)ᴴ * bipartitionMatrix A I
        = (VAᵀ * VAᵀᴴ) * ((bipartitionMatrix A I)ᴴ * bipartitionMatrix A I) * (VAᵀ * VAᵀᴴ) := by
          rw [hVAt_r, Matrix.one_mul, Matrix.mul_one]
      _ = VAᵀ * (VAᵀᴴ * ((bipartitionMatrix A I)ᴴ * bipartitionMatrix A I) * VAᵀ) * VAᵀᴴ := by
          simp only [Matrix.mul_assoc]
      _ = VAᵀ * ((l : ℂ) • 1) * VAᵀᴴ := by rw [h]
      _ = (l : ℂ) • 1 := by simp [hVAt_r]
  · intro h
    rw [h]; simp [hVAt_l]

/-- Sitewise unitary intertwining matrices preserve `IsInvariantPerfectTensor`. -/
theorem isInvariantPerfectTensor_siteTransport_iff {n : ℕ} {d : Fin n → ℕ}
    {π ρ : ∀ i : Fin n, ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d i + 1)))}
    {V : ∀ i : Fin n, Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ}
    (hV : ∀ i, (V i)ᴴ * V i = 1) (hV' : ∀ i, V i * (V i)ᴴ = 1)
    (hint : ∀ i g, V i * siteMatrix (π i) g = siteMatrix (ρ i) g * V i)
    (I : EuclideanSpace ℂ (∀ i : Fin n, Fin (d i + 1))) :
    IsInvariantPerfectTensor ρ (siteTransport V I) ↔ IsInvariantPerfectTensor π I := by
  rw [isInvariantPerfectTensor_iff, isInvariantPerfectTensor_iff,
    isInvariantTensor_siteTransport_iff hV hint, isPerfectTensor_siteTransport_iff hV hV']

end ModelIndependence

end Papers.arxiv_2210_02483
