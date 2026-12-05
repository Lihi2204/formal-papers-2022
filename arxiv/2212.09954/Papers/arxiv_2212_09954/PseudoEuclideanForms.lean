module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Singularities
   of Fitzpatrick and convex functions", arXiv:2212.09954, https://arxiv.org/abs/2212.09954.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuadraticForm.Signature
public import PaperLib.Optimization.MonotoneOperator.Fitzpatrick
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_09954.Defs
public import Papers.arxiv_2212_09954.FitzpatrickDefs

import PaperLib.Analysis.InnerProductSpace.Kirszbraun
import PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.InertiaHomotopy
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Singularities of Fitzpatrick and convex functions: Pseudo-Euclidean Forms

Formalization of the standard pseudo-Euclidean form, the canonical diagonal quadratic form and
Kirszbraun maximality characterization, and general Sylvester congruence `S = Vᵀ Λ V` from
Section 4 of Kramkov and Sîrbu, *Singularities of Fitzpatrick and convex functions*
(`arXiv:2212.09954`).

## Main declarations

* `stdFormMatrix_isSymm`, `stdFormMatrix_sProd`, `stdFormMatrix_isPseudoEuclidean`,
  `isSMonotoneSet_stdFormMatrix_iff`, `splitProdEquiv`,
  `isSMonotoneSet_stdFormMatrix_iff_isSetMonotone`,
  `isSMonotoneSet_stdFormMatrix_of_isMaximalMonotone`,
  `fitzpatrickS_stdFormMatrix_eq_fitzpatrick`: standard form in `𝒮^{2m}_m` and Fitzpatrick bridge.
* `canonDiagMatrix_isSymm`, `canonDiagMatrix_isPseudoEuclidean`, `canonDiagMatrix_sProd`,
  `canonSplit`, `isSMonotoneSet_canonDiagMatrix_iff`,
  `isMaximalSMonotone_canonDiagMatrix_iff`,
  `isMaximalSMonotone_canonDiagMatrix_graph_iff_eq_univ`: canonical diagonal form `Λ ∈ 𝒮^d_m`,
  `1`-Lipschitz graph characterization, and Kirszbraun maximality.
* `sProd_transpose_mul_mul`, `exists_congr_canonDiagMatrix`, `isSMonotoneSet_image_of_congr`,
  `isSIsotropicSet_image_of_congr`: general Sylvester congruence `S = Vᵀ Λ V` and invariance.

## Source correspondence

* `ex:1` (`main.tex` lines 1064–1075): `stdFormMatrix_isSymm`, `stdFormMatrix_sProd`,
  `stdFormMatrix_isPseudoEuclidean`, `isSMonotoneSet_stdFormMatrix_iff`,
  `isSMonotoneSet_stdFormMatrix_iff_isSetMonotone`, `fitzpatrickS_stdFormMatrix_eq_fitzpatrick`.
* `ex:2` (`main.tex` lines 1077–1095): `canonDiagMatrix_isSymm`,
  `canonDiagMatrix_isPseudoEuclidean`, `canonDiagMatrix_sProd`,
  `isSMonotoneSet_canonDiagMatrix_iff`, `isMaximalSMonotone_canonDiagMatrix_iff`,
  `isMaximalSMonotone_canonDiagMatrix_graph_iff_eq_univ`.
* Proof of `th:6` (`main.tex` lines 1427–1442): `exists_congr_canonDiagMatrix`,
  `isSMonotoneSet_image_of_congr`, `isSIsotropicSet_image_of_congr`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_09954

open Filter Topology
open scoped InnerProductSpace Matrix NNReal

public section

/-! ### Standard form and monotone-operator bridge -/

private def finTwoMulEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨m + i.1, by omega⟩)
  invFun p := if hp : (p : ℕ) < m then Sum.inl ⟨p, hp⟩ else Sum.inr ⟨p - m, by omega⟩
  left_inv x := by
    rcases x with i | i
    · simp [i.isLt]
    · simp only [Sum.elim_inr, show ¬(m + i.1 < m) by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
  right_inv p := by
    by_cases hp : (p : ℕ) < m
    · simp [hp]
    · simp only [hp, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by simp; omega)

private def stdPartner {m : ℕ} (p : Fin (2 * m)) : Fin (2 * m) :=
  if _ : (p : ℕ) < m then ⟨p.1 + m, by omega⟩ else ⟨p.1 - m, by omega⟩

private lemma stdPartner_involutive (m : ℕ) (p : Fin (2 * m)) :
    stdPartner (stdPartner p) = p := by
  by_cases hp : (p : ℕ) < m
  · simp only [stdPartner, hp, ↓reduceDIte, show ¬((p : ℕ) + m < m) by omega]
    exact Fin.ext (by simp)
  · simp only [stdPartner, hp, ↓reduceDIte, show (p : ℕ) - m < m by omega]
    exact Fin.ext (by simp; omega)

private lemma stdFormMatrix_eq_ite_partner (m : ℕ) (p q : Fin (2 * m)) :
    stdFormMatrix m p q = if q = stdPartner p then 1 else 0 := by
  rw [stdFormMatrix_apply]
  have hc : ((p : ℕ) + m = (q : ℕ) ∨ (q : ℕ) + m = (p : ℕ)) ↔ q = stdPartner p := by
    by_cases hp : (p : ℕ) < m <;>
      simp only [stdPartner, hp, ↓reduceDIte, Fin.ext_iff] <;> omega
  simp [hc]

/-- The standard pseudo-Euclidean matrix `stdFormMatrix m` is symmetric. -/
theorem stdFormMatrix_isSymm (m : ℕ) : (stdFormMatrix m).IsSymm := by
  ext p q; rw [Matrix.transpose_apply, stdFormMatrix_apply, stdFormMatrix_apply]; simp [or_comm]

/-- Explicit coordinate expansion of the bilinear form `sProd (stdFormMatrix m) x y`. -/
theorem stdFormMatrix_sProd (m : ℕ) (x y : EuclideanSpace ℝ (Fin (2 * m))) :
    sProd (stdFormMatrix m) x y =
      ∑ i : Fin m,
        (x ⟨i.1, by omega⟩ * y ⟨m + i.1, by omega⟩ +
          x ⟨m + i.1, by omega⟩ * y ⟨i.1, by omega⟩) := by
  rw [sProd_apply]
  have hrow : ∀ p : Fin (2 * m),
      (∑ q : Fin (2 * m), x p * stdFormMatrix m p q * y q) = x p * y (stdPartner p) := fun p ↦ by
    rw [Finset.sum_eq_single (stdPartner p)]
    · simp [stdFormMatrix_eq_ite_partner]
    · intro q _ hq; simp [stdFormMatrix_eq_ite_partner, hq]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  simp_rw [hrow]
  have heq := Fintype.sum_equiv (finTwoMulEquiv m)
    (fun s ↦ x (finTwoMulEquiv m s) * y (stdPartner (finTwoMulEquiv m s)))
    (fun p ↦ x p * y (stdPartner p)) (fun _ ↦ rfl)
  rw [← heq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hL : stdPartner (finTwoMulEquiv m (Sum.inl i)) = ⟨m + i.1, by omega⟩ := by
    simp only [finTwoMulEquiv, Equiv.coe_fn_mk, Sum.elim_inl, stdPartner, i.isLt, ↓reduceDIte]
    exact Fin.ext (by simp; omega)
  have hR : stdPartner (finTwoMulEquiv m (Sum.inr i)) = ⟨i.1, by omega⟩ := by
    simp only [finTwoMulEquiv, Equiv.coe_fn_mk, Sum.elim_inr, stdPartner,
      show ¬(m + i.1 < m) by omega, ↓reduceDIte]
    exact Fin.ext (by simp)
  rw [hL, hR]; rfl

private lemma stdFormMatrix_mul_self (m : ℕ) : stdFormMatrix m * stdFormMatrix m = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (stdPartner p)]
  · rw [stdFormMatrix_eq_ite_partner, stdFormMatrix_eq_ite_partner, stdPartner_involutive]
    simp [eq_comm]
  · intro k _ hk; simp [stdFormMatrix_eq_ite_partner, hk]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private def hyperbolicSigmaEquiv (m : ℕ) : (Σ _ : Fin m, Fin 2) ≃ Fin (2 * m) where
  toFun p := if p.2 = 0 then ⟨p.1.1, by omega⟩ else ⟨m + p.1.1, by omega⟩
  invFun q := if hq : (q : ℕ) < m then ⟨⟨q, hq⟩, 0⟩ else ⟨⟨q - m, by omega⟩, 1⟩
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hj := j.isLt
    by_cases h0 : j = 0
    · subst h0; simp [i.isLt]
    · have h1 : j = 1 := Fin.ext (by omega)
      subst h1
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, show ¬(m + i.1 < m) by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
  right_inv q := by
    by_cases hq : (q : ℕ) < m
    · simp [hq]
    · simp only [hq, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact Fin.ext (by simp; omega)

private lemma blockDiagonal_hyperbolic_apply (m : ℕ) (a b : Σ _ : Fin m, Fin 2) :
    Matrix.blockDiagonal' (fun _ : Fin m ↦ Matrix.hyperbolicPlaneGram ℝ) a b =
      if a.1 = b.1 ∧ a.2 ≠ b.2 then 1 else 0 := by
  rcases a with ⟨i₁, j₁⟩; rcases b with ⟨i₂, j₂⟩
  by_cases hi : i₁ = i₂
  · subst hi; simp [Matrix.blockDiagonal'_apply_eq, Matrix.hyperbolicPlaneGram_apply]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hi, hi]

/-- The standard `(2m) × (2m)` form belongs to `𝒮^{2m}_m`: it is symmetric, invertible, and has
positive index of inertia `m`. -/
theorem stdFormMatrix_isPseudoEuclidean (m : ℕ) :
    IsPseudoEuclideanMatrix (2 * m) m (stdFormMatrix m) := by
  have hdet : IsUnit (stdFormMatrix m).det :=
    Matrix.isUnit_det_of_mul_eq_one (stdFormMatrix_mul_self m)
  have hsub : stdFormMatrix m =
      (Matrix.blockDiagonal' (fun _ : Fin m ↦ Matrix.hyperbolicPlaneGram ℝ)).submatrix
        (hyperbolicSigmaEquiv m).symm (hyperbolicSigmaEquiv m).symm := by
    ext p q
    rw [Matrix.submatrix_apply, stdFormMatrix_apply, blockDiagonal_hyperbolic_apply]
    by_cases hp : (p : ℕ) < m <;> by_cases hq : (q : ℕ) < m
    · have hc : ¬((p : ℕ) + m = (q : ℕ) ∨ (q : ℕ) + m = (p : ℕ)) := by omega
      simp only [hc, ↓reduceIte, hyperbolicSigmaEquiv, Equiv.coe_fn_symm_mk, hp, hq, ↓reduceDIte,
        ne_eq, not_true_eq_false, and_false]
    · have hc : ((p : ℕ) + m = (q : ℕ) ∨ (q : ℕ) + m = (p : ℕ)) ↔ (p : ℕ) = (q : ℕ) - m := by
        omega
      simp only [hc, hyperbolicSigmaEquiv, Equiv.coe_fn_symm_mk, hp, hq, ↓reduceDIte,
        Fin.ext_iff, ne_eq, zero_ne_one, not_false_eq_true, and_true]
    · have hc : ((p : ℕ) + m = (q : ℕ) ∨ (q : ℕ) + m = (p : ℕ)) ↔ (p : ℕ) - m = (q : ℕ) := by
        omega
      simp only [hc, hyperbolicSigmaEquiv, Equiv.coe_fn_symm_mk, hp, hq, ↓reduceDIte,
        Fin.ext_iff, ne_eq, one_ne_zero, not_false_eq_true, and_true]
    · have hc : ¬((p : ℕ) + m = (q : ℕ) ∨ (q : ℕ) + m = (p : ℕ)) := by omega
      simp only [hc, ↓reduceIte, hyperbolicSigmaEquiv, Equiv.coe_fn_symm_mk, hp, hq, ↓reduceDIte,
        ne_eq, not_true_eq_false, and_false]
  have hsig : (stdFormMatrix m).signature = 0 := by
    rw [hsub, Matrix.signature_submatrix_equiv_self (hyperbolicSigmaEquiv m),
      Matrix.signature_blockDiagonal']
    simp
  have ⟨hdiff, hsum⟩ := Matrix.sigPos_and_sigNeg_of_signature (stdFormMatrix_isSymm m) hdet
  rw [hsig] at hdiff; rw [Fintype.card_fin] at hsum
  exact (isPseudoEuclideanMatrix_def (2 * m) m (stdFormMatrix m)).mpr
    ⟨stdFormMatrix_isSymm m, hdet, by omega⟩

/-- Linear isometric equivalence splitting `EuclideanSpace ℝ (Fin (2 * m))` into the `L²` product
of its first `m` coordinates and its last `m` coordinates. -/
noncomputable def splitProdEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 * m)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) where
  toFun x := WithLp.toLp 2
    (WithLp.toLp 2 (fun i : Fin m ↦ x ⟨i.1, by omega⟩),
     WithLp.toLp 2 (fun i : Fin m ↦ x ⟨m + i.1, by omega⟩))
  invFun p := WithLp.toLp 2 fun k : Fin (2 * m) ↦
    if hk : (k : ℕ) < m then p.fst ⟨k, hk⟩ else p.snd ⟨k - m, by omega⟩
  left_inv x := by
    ext k
    by_cases hk : (k : ℕ) < m
    · simp [hk]
    · simp only [PiLp.toLp_apply, WithLp.toLp_snd, hk, ↓reduceDIte]
      exact congrArg (⇑x) (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨⟨u, v⟩⟩; dsimp only; congr 1
    exact Prod.ext (by ext i; simp [i.isLt]) (by ext i; simp [show ¬(m + i.1 < m) by omega])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin m ↦ x ⟨i.1, by omega⟩),
      WithLp.toLp 2 (fun i : Fin m ↦ x ⟨m + i.1, by omega⟩))‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hsplit := Fintype.sum_equiv (finTwoMulEquiv m)
      (fun s ↦ x (finTwoMulEquiv m s) * x (finTwoMulEquiv m s))
      (fun k ↦ x k * x k) (fun _ ↦ rfl)
    rw [← hsplit, Fintype.sum_sum_type]; rfl

@[simp]
theorem splitProdEquiv_apply_fst (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) (i : Fin m) :
    (splitProdEquiv m x).fst i = x ⟨i.1, by omega⟩ := by rfl

@[simp]
theorem splitProdEquiv_apply_snd (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) (i : Fin m) :
    (splitProdEquiv m x).snd i = x ⟨m + i.1, by omega⟩ := by rfl

/-- Coordinate formula for the inverse of `splitProdEquiv m`. -/
theorem splitProdEquiv_symm_toLp (m : ℕ) (u v : EuclideanSpace ℝ (Fin m)) (k : Fin (2 * m)) :
    ((splitProdEquiv m).symm (WithLp.toLp 2 (u, v))) k =
      if hk : (k : ℕ) < m then u ⟨k, hk⟩ else v ⟨k - m, by omega⟩ := by rfl

/-- Expression of `sProd (stdFormMatrix m) x y` in terms of `splitProdEquiv`. -/
theorem sProd_stdFormMatrix_eq_inner (m : ℕ) (x y : EuclideanSpace ℝ (Fin (2 * m))) :
    sProd (stdFormMatrix m) x y =
      ⟪(splitProdEquiv m x).fst, (splitProdEquiv m y).snd⟫_ℝ +
        ⟪(splitProdEquiv m x).snd, (splitProdEquiv m y).fst⟫_ℝ := by
  rw [stdFormMatrix_sProd, Finset.sum_add_distrib, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, splitProdEquiv_apply_fst, splitProdEquiv_apply_snd]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Quadratic form of `stdFormMatrix m` expressed via `splitProdEquiv`. -/
theorem sProd_stdFormMatrix_self_eq (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    sProd (stdFormMatrix m) x x = 2 * ⟪(splitProdEquiv m x).fst, (splitProdEquiv m x).snd⟫_ℝ := by
  rw [sProd_stdFormMatrix_eq_inner, real_inner_comm (splitProdEquiv m x).snd]; ring

/-- Coordinate characterization of `stdFormMatrix m`-monotonicity. -/
theorem isSMonotoneSet_stdFormMatrix_iff (m : ℕ) (G : Set (EuclideanSpace ℝ (Fin (2 * m)))) :
    IsSMonotoneSet (stdFormMatrix m) G ↔
      IsClosed G ∧ G.Nonempty ∧
        ∀ x ∈ G, ∀ y ∈ G,
          0 ≤ ∑ i : Fin m,
            (x ⟨i.1, by omega⟩ - y ⟨i.1, by omega⟩) *
              (x ⟨m + i.1, by omega⟩ - y ⟨m + i.1, by omega⟩) := by
  rw [isSMonotoneSet_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [stdFormMatrix_sProd]
  have hsum : (∑ i : Fin m, ((x - y) ⟨i.1, by omega⟩ * (x - y) ⟨m + i.1, by omega⟩ +
        (x - y) ⟨m + i.1, by omega⟩ * (x - y) ⟨i.1, by omega⟩)) = 2 * ∑ i : Fin m,
      (x ⟨i.1, by omega⟩ - y ⟨i.1, by omega⟩) *
        (x ⟨m + i.1, by omega⟩ - y ⟨m + i.1, by omega⟩) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp only [PiLp.sub_apply]; ring
  rw [hsum]; exact mul_nonneg_iff_of_pos_left two_pos

/-- Equivalence between `stdFormMatrix m`-monotonicity of the pulled-back graph of `A` and
standard `MonotoneOperator.IsSetMonotone` on `EuclideanSpace ℝ (Fin m)`. -/
theorem isSMonotoneSet_stdFormMatrix_iff_isSetMonotone (m : ℕ)
    (A : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))) :
    IsSMonotoneSet (stdFormMatrix m)
        {z | (splitProdEquiv m z).snd ∈ A (splitProdEquiv m z).fst} ↔
      IsClosed (MonotoneOperator.graph A) ∧ (MonotoneOperator.graph A).Nonempty ∧
        MonotoneOperator.IsSetMonotone A := by
  let e : EuclideanSpace ℝ (Fin (2 * m)) ≃ₜ
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    (splitProdEquiv m).toHomeomorph.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toHomeomorph
  have he_pre : e ⁻¹' MonotoneOperator.graph A =
      {z | (splitProdEquiv m z).snd ∈ A (splitProdEquiv m z).fst} := by
    ext z; simp [e, MonotoneOperator.mem_graph_iff]
  rw [isSMonotoneSet_def, ← he_pre, e.isClosed_preimage, e.surjective.nonempty_preimage]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [MonotoneOperator.isSetMonotone_def]
  refine ⟨fun h x y u v hu hv ↦ ?_, fun h z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · have hs := h ((splitProdEquiv m).symm (WithLp.toLp 2 (x, u)))
      (by simpa [e, MonotoneOperator.mem_graph_iff] using hu)
      ((splitProdEquiv m).symm (WithLp.toLp 2 (y, v)))
      (by simpa [e, MonotoneOperator.mem_graph_iff] using hv)
    rw [sProd_stdFormMatrix_self_eq, map_sub, WithLp.sub_fst, WithLp.sub_snd,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at hs
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hs
    exact nonneg_of_mul_nonneg_right hs two_pos
  · rw [sProd_stdFormMatrix_self_eq, map_sub, WithLp.sub_fst, WithLp.sub_snd]
    simp only [Set.mem_preimage, e, Homeomorph.trans_apply, MonotoneOperator.mem_graph_iff]
      at hz₁ hz₂
    exact mul_nonneg two_pos.le (h hz₁ hz₂)

/-- Every maximally monotone operator `A` on `EuclideanSpace ℝ (Fin m)` defines a closed nonempty
`stdFormMatrix m`-monotone graph in `EuclideanSpace ℝ (Fin (2 * m))`. -/
theorem isSMonotoneSet_stdFormMatrix_of_isMaximalMonotone (m : ℕ)
    {A : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    (hA : MonotoneOperator.IsMaximalMonotone A) :
    IsSMonotoneSet (stdFormMatrix m)
      {z | (splitProdEquiv m z).snd ∈ A (splitProdEquiv m z).fst} := by
  rw [isSMonotoneSet_stdFormMatrix_iff_isSetMonotone]
  refine ⟨IsSeqClosed.isClosed fun seq p hseq hp ↦ hA.mem_of_monotone fun y v hv ↦ ?_,
    hA.graph_nonempty, hA.isSetMonotone⟩
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      ⟪q.1 - y, q.2 - v⟫_ℝ) :=
    (continuous_fst.sub continuous_const).inner (continuous_snd.sub continuous_const)
  exact ge_of_tendsto ((hcont.tendsto p).comp hp)
    (Eventually.of_forall fun n ↦ hA.isSetMonotone (hseq n) hv)

/-- Under the standard splitting `splitProdEquiv m`, the pseudo-Euclidean Fitzpatrick function
`fitzpatrickS (stdFormMatrix m)` coincides with `MonotoneOperator.fitzpatrick`. -/
theorem fitzpatrickS_stdFormMatrix_eq_fitzpatrick (m : ℕ)
    (A : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin (2 * m))) :
    fitzpatrickS (stdFormMatrix m)
        {z | (splitProdEquiv m z).snd ∈ A (splitProdEquiv m z).fst} x =
      MonotoneOperator.fitzpatrick A (splitProdEquiv m x).fst (splitProdEquiv m x).snd := by
  rw [fitzpatrickS_def]
  have hid : ∀ y : EuclideanSpace ℝ (Fin (2 * m)),
      sProd (stdFormMatrix m) x y - (1 / 2 : ℝ) * sProd (stdFormMatrix m) y y =
        ⟪(splitProdEquiv m x).fst, (splitProdEquiv m y).snd⟫_ℝ +
          ⟪(splitProdEquiv m y).fst, (splitProdEquiv m x).snd⟫_ℝ -
          ⟪(splitProdEquiv m y).fst, (splitProdEquiv m y).snd⟫_ℝ := fun y ↦ by
    rw [sProd_stdFormMatrix_eq_inner, sProd_stdFormMatrix_self_eq,
      real_inner_comm (splitProdEquiv m x).snd]; ring
  refine le_antisymm (iSup₂_le fun y hy ↦ ?_) ?_
  · rw [hid y]; exact MonotoneOperator.le_fitzpatrick hy
  · rw [MonotoneOperator.fitzpatrick_le_iff]
    intro y v hv
    let z := (splitProdEquiv m).symm (WithLp.toLp 2 (y, v))
    have hz : z ∈ {w | (splitProdEquiv m w).snd ∈ A (splitProdEquiv m w).fst} := by simp [z, hv]
    have heq := hid z
    simp only [z, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd] at heq
    rw [← heq]
    exact le_iSup₂ (f := fun w _ ↦
      ((sProd (stdFormMatrix m) x w - (1 / 2 : ℝ) * sProd (stdFormMatrix m) w w : ℝ) : EReal))
      z hz

/-! ### Canonical diagonal form and Kirszbraun maximality -/

/-- The canonical diagonal matrix `canonDiagMatrix d m` is symmetric. -/
theorem canonDiagMatrix_isSymm (d m : ℕ) : (canonDiagMatrix d m).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, canonDiagMatrix_apply, canonDiagMatrix_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

private lemma canonDiagMatrix_eq_diagonal (d m : ℕ) :
    canonDiagMatrix d m =
      Matrix.diagonal fun i : Fin d ↦ if (i : ℕ) < m then (1 : ℝ) else -1 := by
  ext i j; rw [canonDiagMatrix_apply, Matrix.diagonal_apply]

private lemma canonDiagMatrix_mul_self (d m : ℕ) :
    canonDiagMatrix d m * canonDiagMatrix d m = 1 := by
  rw [canonDiagMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; split_ifs <;> norm_num

private lemma card_fin_filter_lt_of_le {d m : ℕ} (hm : m ≤ d) :
    (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < m).card = m := by
  conv_rhs => rw [← Fintype.card_fin m, ← Finset.card_univ]
  refine (Finset.card_bij (fun (j : Fin m) _ ↦ Fin.castLE hm j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_inj.mp h)
    fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩).symm

/-- For `m ≤ d`, the canonical diagonal matrix `canonDiagMatrix d m` belongs to `𝒮^d_m`. -/
theorem canonDiagMatrix_isPseudoEuclidean {d m : ℕ} (hm : m ≤ d) :
    IsPseudoEuclideanMatrix d m (canonDiagMatrix d m) := by
  have hsym := canonDiagMatrix_isSymm d m
  have hdet : IsUnit (canonDiagMatrix d m).det :=
    Matrix.isUnit_det_of_mul_eq_one (canonDiagMatrix_mul_self d m)
  have hsig : (canonDiagMatrix d m).signature = 2 * (m : ℤ) - (d : ℤ) := by
    rw [canonDiagMatrix_eq_diagonal, Matrix.signature_diagonal]
    have hterm : ∀ i : Fin d, (if (0 : ℝ) < (if (i : ℕ) < m then 1 else -1) then (1 : ℤ)
        else if (if (i : ℕ) < m then (1 : ℝ) else -1) < 0 then -1 else 0) =
        (if (i : ℕ) < m then (2 : ℤ) else 0) - 1 := fun i ↦ by
      by_cases hi : (i : ℕ) < m <;> simp [hi]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_filter]
    simp [Finset.sum_const, mul_comm, card_fin_filter_lt_of_le hm]
  have ⟨hdiff, hsum⟩ := Matrix.sigPos_and_sigNeg_of_signature hsym hdet
  rw [hsig] at hdiff; rw [Fintype.card_fin] at hsum
  exact (isPseudoEuclideanMatrix_def d m (canonDiagMatrix d m)).mpr ⟨hsym, hdet, by omega⟩

private def finSplitEquiv {d m : ℕ} (hm : m ≤ d) : Fin m ⊕ Fin (d - m) ≃ Fin d where
  toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun k ↦ ⟨m + k.1, by omega⟩)
  invFun j := if hj : (j : ℕ) < m then Sum.inl ⟨j, hj⟩ else Sum.inr ⟨j - m, by omega⟩
  left_inv x := by
    rcases x with i | k
    · simp [i.isLt]
    · simp only [Sum.elim_inr, show ¬(m + k.1 < m) by omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)
  right_inv j := by
    by_cases hj : (j : ℕ) < m
    · simp [hj]
    · simp only [hj, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by simp; omega)

/-- Explicit coordinate expansion of `sProd (canonDiagMatrix d m) x y`. -/
theorem canonDiagMatrix_sProd {d m : ℕ} (hm : m ≤ d) (x y : EuclideanSpace ℝ (Fin d)) :
    sProd (canonDiagMatrix d m) x y =
      ∑ i : Fin m, x ⟨i.1, by omega⟩ * y ⟨i.1, by omega⟩ -
        ∑ k : Fin (d - m), x ⟨m + k.1, by omega⟩ * y ⟨m + k.1, by omega⟩ := by
  rw [sProd_apply]
  have hinner : ∀ p : Fin d, (∑ q : Fin d, x p * canonDiagMatrix d m p q * y q) =
      if (p : ℕ) < m then x p * y p else -(x p * y p) := fun p ↦ by
    rw [Finset.sum_eq_single p]
    · simp only [canonDiagMatrix_apply, ↓reduceIte]; split_ifs <;> ring
    · intro q _ hqp; simp [canonDiagMatrix_apply, hqp.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  have hsplit := Fintype.sum_equiv (finSplitEquiv hm)
    (fun s ↦ if (finSplitEquiv hm s : ℕ) < m then
      x (finSplitEquiv hm s) * y (finSplitEquiv hm s)
      else -(x (finSplitEquiv hm s) * y (finSplitEquiv hm s)))
    (fun p ↦ if (p : ℕ) < m then x p * y p else -(x p * y p)) (fun _ ↦ rfl)
  rw [← hsplit, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · simp [finSplitEquiv, i.isLt]
  · simp [finSplitEquiv, show ¬(m + i.1 < m) by omega]

/-- Linear isometric equivalence splitting `EuclideanSpace ℝ (Fin d)` into `ℝ^m × ℝ^{d-m}` with
the `L²` norm when `m ≤ d`. -/
noncomputable def canonSplit {d m : ℕ} (hm : m ≤ d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (d - m))) where
  toFun x := WithLp.toLp 2
    (WithLp.toLp 2 (fun i : Fin m ↦ x ⟨i.1, by omega⟩),
     WithLp.toLp 2 (fun k : Fin (d - m) ↦ x ⟨m + k.1, by omega⟩))
  invFun p := WithLp.toLp 2 fun j : Fin d ↦
    if hj : (j : ℕ) < m then p.fst ⟨j, hj⟩ else p.snd ⟨j - m, by omega⟩
  left_inv x := by
    ext j
    by_cases hj : (j : ℕ) < m
    · simp [hj]
    · simp only [PiLp.toLp_apply, WithLp.toLp_snd, hj, ↓reduceDIte]
      exact congrArg (⇑x) (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨⟨u, v⟩⟩; dsimp only; congr 1
    exact Prod.ext (by ext i; simp [i.isLt]) (by ext k; simp [show ¬(m + k.1 < m) by omega])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin m ↦ x ⟨i.1, by omega⟩),
      WithLp.toLp 2 (fun k : Fin (d - m) ↦ x ⟨m + k.1, by omega⟩))‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hsplit := Fintype.sum_equiv (finSplitEquiv hm)
      (fun s ↦ x (finSplitEquiv hm s) * x (finSplitEquiv hm s))
      (fun j ↦ x j * x j) (fun _ ↦ rfl)
    rw [← hsplit, Fintype.sum_sum_type]; rfl

@[simp]
theorem canonSplit_apply_fst {d m : ℕ} (hm : m ≤ d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (canonSplit hm x).fst i = x ⟨i.1, by omega⟩ := by rfl

@[simp]
theorem canonSplit_apply_snd {d m : ℕ} (hm : m ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin (d - m)) :
    (canonSplit hm x).snd k = x ⟨m + k.1, by omega⟩ := by rfl

/-- Inner-product expression for `sProd (canonDiagMatrix d m) x y` under `canonSplit`. -/
theorem sProd_canonDiagMatrix_eq_inner {d m : ℕ} (hm : m ≤ d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    sProd (canonDiagMatrix d m) x y =
      ⟪(canonSplit hm x).fst, (canonSplit hm y).fst⟫_ℝ -
        ⟪(canonSplit hm x).snd, (canonSplit hm y).snd⟫_ℝ := by
  rw [canonDiagMatrix_sProd hm, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, canonSplit_apply_fst, canonSplit_apply_snd]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Quadratic form of `canonDiagMatrix d m` expressed via `canonSplit`. -/
theorem sProd_canonDiagMatrix_self_eq {d m : ℕ} (hm : m ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    sProd (canonDiagMatrix d m) x x =
      ‖(canonSplit hm x).fst‖ ^ 2 - ‖(canonSplit hm x).snd‖ ^ 2 := by
  rw [sProd_canonDiagMatrix_eq_inner hm, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Characterization of `canonDiagMatrix d m`-monotone sets as graphs of `1`-Lipschitz maps on
closed nonempty subsets of `EuclideanSpace ℝ (Fin m)`. -/
theorem isSMonotoneSet_canonDiagMatrix_iff {d m : ℕ} (hm : m ≤ d)
    (G : Set (EuclideanSpace ℝ (Fin d))) :
    IsSMonotoneSet (canonDiagMatrix d m) G ↔
      ∃ (D : Set (EuclideanSpace ℝ (Fin m)))
        (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (d - m))),
        IsClosed D ∧ D.Nonempty ∧ LipschitzOnWith 1 f D ∧
          G = (canonSplit hm).symm '' {p | p.fst ∈ D ∧ p.snd = f p.fst} := by
  rw [isSMonotoneSet_def]
  constructor
  · rintro ⟨hG_closed, hG_ne, hG_mono⟩
    classical
    let G' := canonSplit hm '' G
    have hG'_closed : IsClosed G' := (canonSplit hm).toHomeomorph.isClosed_image.mpr hG_closed
    have hG'_lip : ∀ p ∈ G', ∀ q ∈ G', ‖p.snd - q.snd‖ ≤ ‖p.fst - q.fst‖ := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hnn := hG_mono x hx y hy
      rw [sProd_canonDiagMatrix_self_eq hm, map_sub, WithLp.sub_fst, WithLp.sub_snd,
        sub_nonneg] at hnn
      exact le_of_sq_le_sq hnn (norm_nonneg _)
    have hG'_fun : ∀ {u v₁ v₂},
        WithLp.toLp 2 (u, v₁) ∈ G' → WithLp.toLp 2 (u, v₂) ∈ G' → v₁ = v₂ := fun h1 h2 ↦ by
      have hle := hG'_lip _ h1 _ h2
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, sub_self, norm_zero] at hle
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    let D : Set (EuclideanSpace ℝ (Fin m)) := {u | ∃ v, WithLp.toLp 2 (u, v) ∈ G'}
    let f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (d - m)) :=
      fun u ↦ if hu : u ∈ D then Classical.choose hu else 0
    have hf_mem : ∀ {u}, u ∈ D → WithLp.toLp 2 (u, f u) ∈ G' := fun {u} hu ↦ by
      simp only [f, hu, ↓reduceDIte]; exact Classical.choose_spec hu
    have hf_eq_of_mem : ∀ {p}, p ∈ G' → p.fst ∈ D ∧ p.snd = f p.fst := fun {p} hp ↦ by
      have hp_eq : WithLp.toLp 2 (p.fst, p.snd) = p := by rcases p with ⟨⟨_, _⟩⟩; rfl
      have hp' : WithLp.toLp 2 (p.fst, p.snd) ∈ G' := hp_eq.symm ▸ hp
      exact ⟨⟨p.snd, hp'⟩, hG'_fun hp' (hf_mem ⟨p.snd, hp'⟩)⟩
    have hf_lip : LipschitzOnWith 1 f D :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
        simp only [NNReal.coe_one, one_mul, dist_eq_norm]
        simpa using hG'_lip _ (hf_mem hu) _ (hf_mem hv)
    have hD_closed : IsClosed D := IsSeqClosed.isClosed fun u x hu htend ↦ by
      have hcf : CauchySeq (fun n ↦ f (u n)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq ε hε
        refine ⟨N, fun m hm n hn ↦ lt_of_le_of_lt ?_ (hN m hm n hn)⟩
        simpa using hf_lip.dist_le_mul (u m) (hu m) (u n) (hu n)
      obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcf
      have hcont := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin (d - m)))).symm.continuous
      exact ⟨v, hG'_closed.mem_of_tendsto ((hcont.tendsto _).comp (htend.prodMk_nhds hv))
        (Eventually.of_forall fun n ↦ hf_mem (hu n))⟩
    obtain ⟨p₀, hp₀⟩ := hG_ne.image (canonSplit hm)
    refine ⟨D, f, hD_closed, ⟨p₀.fst, (hf_eq_of_mem hp₀).1⟩, hf_lip, Set.ext fun x ↦ ⟨fun hx ↦
      ⟨canonSplit hm x, hf_eq_of_mem ⟨x, hx, rfl⟩, (canonSplit hm).symm_apply_apply x⟩, ?_⟩⟩
    rintro ⟨p, ⟨hpD, hpf⟩, rfl⟩
    have hp_eq : p = WithLp.toLp 2 (p.fst, f p.fst) := by
      rcases p with ⟨⟨_, _⟩⟩; simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hpf
      rw [WithLp.toLp_fst, hpf]
    obtain ⟨y, hy, hy_eq⟩ := hf_mem hpD
    rw [← hp_eq] at hy_eq; rwa [← hy_eq, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨D, f, hD_closed, ⟨u₀, hu₀⟩, hf_lip, rfl⟩
    let S' : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (d - m)))) :=
      {p | p.fst ∈ D ∧ p.snd = f p.fst}
    have hS'_closed : IsClosed S' := IsSeqClosed.isClosed fun seq p hseq hp ↦ by
      have hp1 : Tendsto (fun n ↦ (seq n).fst) atTop (𝓝 p.fst) :=
        ((WithLp.fstL 2 ℝ _ _).continuous.tendsto p).comp hp
      have hp2 : Tendsto (fun n ↦ (seq n).snd) atTop (𝓝 p.snd) :=
        ((WithLp.sndL 2 ℝ _ _).continuous.tendsto p).comp hp
      have hpfst : p.fst ∈ D :=
        hD_closed.mem_of_tendsto hp1 (Eventually.of_forall fun n ↦ (hseq n).1)
      have hf_tend : Tendsto (fun n ↦ f (seq n).fst) atTop (𝓝 (f p.fst)) :=
        (hf_lip.continuousOn.continuousWithinAt hpfst).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp1
            (Eventually.of_forall fun n ↦ (hseq n).1))
      rw [show (fun n ↦ f (seq n).fst) = fun n ↦ (seq n).snd from
        funext fun n ↦ (hseq n).2.symm] at hf_tend
      exact ⟨hpfst, tendsto_nhds_unique hp2 hf_tend⟩
    refine ⟨(canonSplit hm).symm.toHomeomorph.isClosed_image.mpr hS'_closed,
      ⟨(canonSplit hm).symm (WithLp.toLp 2 (u₀, f u₀)),
        ⟨WithLp.toLp 2 (u₀, f u₀), ⟨hu₀, rfl⟩, rfl⟩⟩, ?_⟩
    rintro _ ⟨p, ⟨hpD, hpf⟩, rfl⟩ _ ⟨q, ⟨hqD, hqf⟩, rfl⟩
    rw [sProd_canonDiagMatrix_self_eq hm, map_sub, WithLp.sub_fst, WithLp.sub_snd,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) (by
      rw [hpf, hqf, ← dist_eq_norm, ← dist_eq_norm]
      simpa using hf_lip.dist_le_mul p.fst hpD q.fst hqD) 2

/-- **Kirszbraun maximality characterization**: a `canonDiagMatrix d m`-monotone set `G` is
maximal in `ℳ(canonDiagMatrix d m)` if and only if it is the graph of a globally `1`-Lipschitz
map `f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (d - m))`. -/
theorem isMaximalSMonotone_canonDiagMatrix_iff {d m : ℕ} (hm : m ≤ d)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsSMonotoneSet (canonDiagMatrix d m) G) :
    (∀ G', IsSMonotoneSet (canonDiagMatrix d m) G' → G ⊆ G' → G' = G) ↔
      ∃ f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (d - m)),
        LipschitzWith 1 f ∧ G = (canonSplit hm).symm '' {p | p.snd = f p.fst} := by
  constructor
  · intro hmax
    obtain ⟨D, f, _, _, hf_lip, rfl⟩ := (isSMonotoneSet_canonDiagMatrix_iff hm G).mp hG
    obtain ⟨g, hg_lip, hg_eq⟩ := hf_lip.exists_kirszbraun_extension
    let G' := (canonSplit hm).symm '' {p | p.snd = g p.fst}
    have hG' : IsSMonotoneSet (canonDiagMatrix d m) G' := by
      rw [isSMonotoneSet_canonDiagMatrix_iff hm]
      exact ⟨Set.univ, g, isClosed_univ, Set.univ_nonempty, hg_lip.lipschitzOnWith, by simp [G']⟩
    have hsub : ((canonSplit hm).symm '' {p | p.fst ∈ D ∧ p.snd = f p.fst}) ⊆ G' := by
      rintro _ ⟨p, ⟨hpD, hpf⟩, rfl⟩
      exact ⟨p, show p.snd = g p.fst from hpf.trans (hg_eq hpD).symm, rfl⟩
    exact ⟨g, hg_lip, (hmax G' hG' hsub).symm⟩
  · rintro ⟨f, _, rfl⟩ G' hG' hsub
    obtain ⟨D', f', _, _, _, hG'_eq⟩ := (isSMonotoneSet_canonDiagMatrix_iff hm G').mp hG'
    subst hG'_eq
    have hD' : ∀ u, u ∈ D' ∧ f u = f' u := fun u ↦ by
      obtain ⟨q, ⟨hqD', hqf'⟩, hq_eq⟩ := hsub ⟨WithLp.toLp 2 (u, f u), rfl, rfl⟩
      have hq := (canonSplit hm).symm.injective hq_eq; subst hq; exact ⟨hqD', hqf'⟩
    refine Set.Subset.antisymm ?_ hsub
    rintro _ ⟨p, ⟨hpD', hpf'⟩, rfl⟩
    exact ⟨p, show p.snd = f p.fst from hpf'.trans (hD' p.fst).2.symm, rfl⟩

/-- Domain-universality form of Kirszbraun maximality: the `1`-Lipschitz graph of `f` on `D` is
maximal `canonDiagMatrix d m`-monotone if and only if `D = Set.univ`. -/
theorem isMaximalSMonotone_canonDiagMatrix_graph_iff_eq_univ {d m : ℕ} (hm : m ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD_closed : IsClosed D) (hD_ne : D.Nonempty)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (d - m))}
    (hf_lip : LipschitzOnWith 1 f D) :
    (∀ G', IsSMonotoneSet (canonDiagMatrix d m) G' →
        ((canonSplit hm).symm '' {p | p.fst ∈ D ∧ p.snd = f p.fst}) ⊆ G' →
        G' = (canonSplit hm).symm '' {p | p.fst ∈ D ∧ p.snd = f p.fst}) ↔
      D = Set.univ := by
  let G := (canonSplit hm).symm '' {p | p.fst ∈ D ∧ p.snd = f p.fst}
  have hG : IsSMonotoneSet (canonDiagMatrix d m) G :=
    (isSMonotoneSet_canonDiagMatrix_iff hm G).mpr ⟨D, f, hD_closed, hD_ne, hf_lip, rfl⟩
  rw [isMaximalSMonotone_canonDiagMatrix_iff hm hG]
  constructor
  · rintro ⟨g, _, hg_eq⟩
    ext u
    refine ⟨fun _ ↦ Set.mem_univ u, fun _ ↦ ?_⟩
    have hu : (canonSplit hm).symm (WithLp.toLp 2 (u, g u)) ∈ G := by
      rw [hg_eq]; exact ⟨WithLp.toLp 2 (u, g u), rfl, rfl⟩
    obtain ⟨q, ⟨hqD, _⟩, hq_eq⟩ := hu
    have hq := congr_arg (fun z ↦ (canonSplit hm z).fst) hq_eq
    simp only [LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_fst] at hq
    exact hq ▸ hqD
  · intro hD_univ
    rw [hD_univ] at hf_lip
    exact ⟨f, lipschitzOnWith_univ.mp hf_lip, by simp [G, hD_univ]⟩

/-! ### General Sylvester congruence -/

private lemma inner_toEuclideanLin_left {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin V x, z⟫_ℝ = ⟪x, Matrix.toEuclideanLin Vᵀ z⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    PiLp.toLp_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (A * B) x =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Congruence identity for `sProd`: `sProd (Vᵀ * Λ * V) x y = sProd Λ (V x) (V y)`. -/
theorem sProd_transpose_mul_mul {d : ℕ} (V Λ : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    sProd (Vᵀ * Λ * V) x y =
      sProd Λ (Matrix.toEuclideanLin V x) (Matrix.toEuclideanLin V y) := by
  rw [sProd_def, sProd_def, inner_toEuclideanLin_left, toEuclideanLin_mul_apply,
    toEuclideanLin_mul_apply]

/-- **Sylvester congruence theorem** for pseudo-Euclidean matrices: if `S ∈ 𝒮^d_m`, then `m ≤ d`
and there exists an invertible `d × d` real matrix `V` such that
`S = Vᵀ * canonDiagMatrix d m * V` and
`sProd S x y = sProd (canonDiagMatrix d m) (V x) (V y)` for all `x, y`. -/
theorem exists_congr_canonDiagMatrix {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsPseudoEuclideanMatrix d m S) :
    m ≤ d ∧
      ∃ V : Matrix (Fin d) (Fin d) ℝ, IsUnit V.det ∧
        S = Vᵀ * canonDiagMatrix d m * V ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          sProd S x y =
            sProd (canonDiagMatrix d m)
              (Matrix.toEuclideanLin V x) (Matrix.toEuclideanLin V y) := by
  obtain ⟨hSymm, hDet, hSig⟩ := (isPseudoEuclideanMatrix_def d m S).mp hS
  have hm : m ≤ d := by
    simpa [hSig, Module.finrank_pi] using _root_.sigPos_le_finrank S.toQuadraticForm'
  refine ⟨hm, ?_⟩
  let hH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp Unitary.isUnit_coe
  have hspec : S = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]; rfl
  let e₀ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let c := (finCongr (Fintype.card_fin d)).symm
  let σ : Equiv.Perm (Fin d) := c.trans e₀
  let P : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hP_mul : P * Pᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ.symm i)]
    · simp [P, Matrix.transpose_apply, eq_comm]
    · intro k _ hk; simp [P, show i ≠ σ k from fun h ↦ hk (σ.eq_symm_apply.mpr h.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hQ : IsUnit (U * P).det := by
    rw [Matrix.det_mul]; exact hU.mul (Matrix.isUnit_det_of_mul_eq_one hP_mul)
  let μ : Fin d → ℝ := fun j ↦ PaperLib.Matrix.IsSymm.eigenvalues₀ hSymm (c j)
  have hP_diag : P * Matrix.diagonal μ * Pᵀ = Matrix.diagonal hH.eigenvalues := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [Finset.sum_eq_single (σ.symm a)]
    · have hμa : μ (σ.symm a) = hH.eigenvalues a := by
        dsimp only [μ]; rw [show c (σ.symm a) = e₀.symm a by simp [σ]]; rfl
      simp [P, eq_comm, hμa]
    · intro k _ hk; simp [P, show a ≠ σ k from fun h ↦ hk (σ.eq_symm_apply.mpr h.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hSu : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr hDet
  have hsign : ∀ j : Fin d, Real.sqrt |μ j| ≠ 0 ∧
      Real.sqrt |μ j| * (if (j : ℕ) < m then 1 else -1) * Real.sqrt |μ j| = μ j := fun j ↦ by
    by_cases hj : (j : ℕ) < m
    · have hpos := PaperLib.Matrix.IsSymm.eigenvalues₀_pos_of_lt_sigPos hSymm (c j)
        (by simpa [c, hSig] using hj)
      refine ⟨(Real.sqrt_pos.mpr (abs_pos.mpr hpos.ne')).ne', ?_⟩
      simp only [hj, ↓reduceIte, mul_one]; rw [abs_of_pos hpos, Real.mul_self_sqrt hpos.le]
    · have hneg := PaperLib.Matrix.IsSymm.eigenvalues₀_neg_of_sigPos_le hSymm hSu (c j)
        (by rw [hSig]; exact Nat.le_of_not_lt hj)
      refine ⟨(Real.sqrt_pos.mpr (abs_pos.mpr hneg.ne)).ne', ?_⟩
      simp only [hj, ↓reduceIte]; rw [abs_of_neg hneg]
      have hsq : Real.sqrt (-μ j) * Real.sqrt (-μ j) = -μ j := Real.mul_self_sqrt (by linarith)
      linarith
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun j : Fin d ↦ Real.sqrt |μ j|
  have hD_det : IsUnit D.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun j _ ↦ (hsign j).1
  have hD_canon : D * canonDiagMatrix d m * D = Matrix.diagonal μ := by
    rw [canonDiagMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext j; exact (hsign j).2
  let V : Matrix (Fin d) (Fin d) ℝ := ((U * P) * D)ᵀ
  have hV_det : IsUnit V.det := by rw [Matrix.det_transpose, Matrix.det_mul]; exact hQ.mul hD_det
  have hS_eq : S = Vᵀ * canonDiagMatrix d m * V := by
    rw [Matrix.transpose_transpose,
      show V = D * (U * P)ᵀ by simp [V, D, Matrix.transpose_mul, Matrix.diagonal_transpose]]
    calc S = U * Matrix.diagonal hH.eigenvalues * Uᵀ := hspec
      _ = U * (P * Matrix.diagonal μ * Pᵀ) * Uᵀ := by rw [hP_diag]
      _ = (U * P) * (D * canonDiagMatrix d m * D) * (U * P)ᵀ := by
        rw [hD_canon]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (U * P) * D * canonDiagMatrix d m * (D * (U * P)ᵀ) := by simp only [Matrix.mul_assoc]
  exact ⟨V, hV_det, hS_eq, fun x y ↦ by rw [hS_eq, sProd_transpose_mul_mul]⟩

private noncomputable def invertibleMatrixEquiv {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : IsUnit V.det) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := Matrix.toEuclideanLin V
  invFun := Matrix.toEuclideanLin V⁻¹
  left_inv x := by
    rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hV]
    ext i; simp [Matrix.toEuclideanLin]
  right_inv x := by
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hV]
    ext i; simp [Matrix.toEuclideanLin]
  map_add' := map_add (Matrix.toEuclideanLin V)
  map_smul' := map_smul (Matrix.toEuclideanLin V)
  continuous_toFun := LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin V)
  continuous_invFun := LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin V⁻¹)

private lemma forall_sProd_image_iff {d : ℕ} {S Λ V : Matrix (Fin d) (Fin d) ℝ}
    (hcongr : S = Vᵀ * Λ * V) (G : Set (EuclideanSpace ℝ (Fin d))) (P : ℝ → Prop) :
    (∀ x ∈ G, ∀ y ∈ G, P (sProd S (x - y) (x - y))) ↔
      ∀ x' ∈ Matrix.toEuclideanLin V '' G,
        ∀ y' ∈ Matrix.toEuclideanLin V '' G, P (sProd Λ (x' - y') (x' - y')) := by
  refine ⟨?_, fun h x hx y hy ↦ ?_⟩
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_sub, ← sProd_transpose_mul_mul, ← hcongr]; exact h x hx y hy
  · rw [hcongr, sProd_transpose_mul_mul, map_sub]
    exact h _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hy)

/-- Invariance of `IsSMonotoneSet` under invertible matrix congruence `S = Vᵀ * Λ * V`. -/
theorem isSMonotoneSet_image_of_congr {d : ℕ} {S Λ V : Matrix (Fin d) (Fin d) ℝ}
    (hV : IsUnit V.det) (hcongr : S = Vᵀ * Λ * V) (G : Set (EuclideanSpace ℝ (Fin d))) :
    IsSMonotoneSet S G ↔ IsSMonotoneSet Λ (Matrix.toEuclideanLin V '' G) := by
  let eh := (invertibleMatrixEquiv hV).toHomeomorph
  rw [isSMonotoneSet_def, isSMonotoneSet_def]
  exact and_congr eh.isClosed_image.symm
    (and_congr Set.image_nonempty.symm (forall_sProd_image_iff hcongr G (0 ≤ ·)))

/-- Invariance of `IsSIsotropicSet` under invertible matrix congruence `S = Vᵀ * Λ * V`. -/
theorem isSIsotropicSet_image_of_congr {d : ℕ} {S Λ V : Matrix (Fin d) (Fin d) ℝ}
    (hV : IsUnit V.det) (hcongr : S = Vᵀ * Λ * V) (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsSIsotropicSet S A ↔ IsSIsotropicSet Λ (Matrix.toEuclideanLin V '' A) := by
  let eh := (invertibleMatrixEquiv hV).toHomeomorph
  rw [isSIsotropicSet_def, isSIsotropicSet_def]
  exact and_congr eh.isClosed_image.symm (forall_sProd_image_iff hcongr A (· = 0))

end

end Papers.arxiv_2212_09954
