module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Backward
   martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces", arXiv:2209.04664,
   https://arxiv.org/abs/2209.04664, DOI: https://doi.org/10.1214/23-aap1998. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ClosedHull
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2209_04664.Defs
public import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Fitzpatrick Functions in Pseudo-Euclidean Spaces (Appendix A)

Formalization of Appendix A (`\label{sec:basic-prop-fitzp}`, Theorems 11–13 and Claims 1–2) of
Kramkov and Sîrbu, *Backward martingale transport and Fitzpatrick functions in pseudo-Euclidean
spaces* (`arXiv:2209.04664`):

1. **Orthogonal inertia decomposition (`exists_isSymm_orthogonal_decomp`)**: every
   $S \in \mathcal{S}^d_m$ factors as $S = V^T U V$ with $V$ invertible and $U \in \mathcal{S}^d_m$
   symmetric and orthogonal ($U^2 = I$).
2. **Maximality of subdifferential graphs (`isMaximalSMonotone_subdifferential_of_min_ge`,
   Theorem 11)**: for a closed convex function $f : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$
   satisfying $\min(f(x), f^*(Sx)) \ge \frac{1}{2} S(x, x)$, the set
   $G = \{x \mid Sx \in \partial f(x)\} = \{x \mid f(x) = \frac{1}{2} S(x, x)\} =
   \{x \mid f^*(Sx) = \frac{1}{2} S(x, x)\}$ belongs to $\mathfrak{M}(S)$.
3. **Properties of $S$-Fitzpatrick functions (`fitzpatrickS_closed_convex_and_sandwich`,
   `mem_iff_subdifferential_fitzpatrickS`, Theorem 12)**: for $G \in \mathfrak{M}(S)$, $\psi_G$ is
   closed convex with $\psi_G^*(Sx) \ge \psi_G(x) \ge \frac{1}{2} S(x, x)$ and characterizes
   $x \in G$ via five equivalent conditions.

## Main declarations

- `Papers.«arxiv-2209.04664».fenchelConj`, `Papers.«arxiv-2209.04664».subdiff`
- `Papers.«arxiv-2209.04664».IsClosedConvexMajorant`
- `Papers.«arxiv-2209.04664».exists_isSymm_orthogonal_decomp`
- `Papers.«arxiv-2209.04664».isMaximalSMonotone_subdifferential_of_min_ge`
- `Papers.«arxiv-2209.04664».fitzpatrickS_closed_convex_and_sandwich`,
  `Papers.«arxiv-2209.04664».mem_iff_subdifferential_fitzpatrickS`

## Source correspondence

Corresponds to `bmt-plan.tex` (`arXiv:2209.04664`), Appendix A
(`\label{sec:basic-prop-fitzp}`, `\label{th:11}`, `\label{th:12}`, equations
`\eqref{eq:24}`–`\eqref{eq:28}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2209_04664

/-! ### 1. Legendre–Fenchel conjugate and subdifferential abbreviations on $\mathbb{R}^d$ -/

section ConvexHelpers

variable {d : ℕ}

/-- The Legendre–Fenchel conjugate
$f^*(y) = \sup_{x \in \mathbb{R}^d} (\langle x, y \rangle - f(x))$ on `EuclideanSpace ℝ (Fin d)`. -/
def fenchelConj (f : EuclideanSpace ℝ (Fin d) → EReal)
    (y : EuclideanSpace ℝ (Fin d)) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) f y

/-- The convex subdifferential
$\partial f(x) = \{z \mid \forall x', f(x) + \langle x' - x, z \rangle \le f(x')\}$ on
`EuclideanSpace ℝ (Fin d)`. -/
def subdiff (f : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) f x

theorem fenchelConj_def (f : EuclideanSpace ℝ (Fin d) → EReal)
    (y : EuclideanSpace ℝ (Fin d)) :
    fenchelConj f y = TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) f y := rfl

theorem subdiff_def (f : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) :
    subdiff f x = TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) f x := rfl

theorem fenchelConj_apply (f : EuclideanSpace ℝ (Fin d) → EReal)
    (y : EuclideanSpace ℝ (Fin d)) :
    fenchelConj f y = ⨆ x, ((⟪x, y⟫_ℝ : EReal) - f x) := by
  rw [fenchelConj_def, TauCeti.fenchelConjugate_apply]
  rfl

theorem fenchelConj_toEuclideanLin_eq {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (f : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin d)) :
    fenchelConj f (S.toEuclideanLin x) =
      ⨆ y, (((pseudoInner S x y : ℝ) : EReal) - f y) := by
  rw [fenchelConj_apply]
  refine iSup_congr fun y ↦ ?_
  rw [← pseudoInner_eq_inner_toEuclideanLin, pseudoInner_symm hS]

theorem subdiff_toEuclideanLin_iff_fenchelConj {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) (x : EuclideanSpace ℝ (Fin d)) :
    (S.toEuclideanLin x ∈ subdiff f x ↔ x ∈ subdiff (fenchelConj f) (S.toEuclideanLin x)) ∧
      (S.toEuclideanLin x ∈ subdiff f x ↔
        f x + fenchelConj f (S.toEuclideanLin x) = (pseudoSq S x : EReal)) := by
  have hbiconj : fenchelConj (fenchelConj f) = f :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hbot
  have h1 : S.toEuclideanLin x ∈ subdiff f x ↔
      x ∈ subdiff (fenchelConj f) (S.toEuclideanLin x) := by
    have hflip : (innerₗ (EuclideanSpace ℝ (Fin d))).flip =
        innerₗ (EuclideanSpace ℝ (Fin d)) := by
      ext a b
      exact real_inner_comm a b
    have hbiconj' : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))).flip
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) f) x = f x := by
      rw [hflip]
      exact congrFun hbiconj x
    have h := (TauCeti.mem_subdifferential_fenchelConjugate_iff
      (innerₗ (EuclideanSpace ℝ (Fin d))) (y := S.toEuclideanLin x) hbiconj').symm
    rw [hflip] at h
    exact h
  have h2 : S.toEuclideanLin x ∈ subdiff f x ↔
      f x + fenchelConj f (S.toEuclideanLin x) = (pseudoSq S x : EReal) := by
    rw [subdiff_def, fenchelConj_def,
      TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq]
    simp only [innerₗ_apply_apply]
    rw [← pseudoInner_eq_inner_toEuclideanLin, pseudoInner_symm hS, pseudoSq_def]
  exact ⟨h1, h2⟩

/-- Closed convex functions $g : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ dominating
$\frac{1}{2} S(x, x)$ everywhere (the class $\Psi$ in Appendix A). -/
def IsClosedConvexMajorant (S : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | g p.1 ≤ p.2} ∧
  LowerSemicontinuous g ∧
  (∀ x, g x ≠ ⊥) ∧
  ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤ g x

theorem isClosedConvexMajorant_def (S : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) :
    IsClosedConvexMajorant S g =
      (Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | g p.1 ≤ p.2} ∧
       LowerSemicontinuous g ∧
       (∀ x, g x ≠ ⊥) ∧
       ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤ g x) := rfl

end ConvexHelpers

/-! ### 2. Orthogonal inertia factorization and Theorem 11 -/

section Theorem11

variable {d : ℕ}

/-- Every matrix $S \in \mathcal{S}^d_m$ admits a congruence factorization $S = V^T U V$ with
$V$ invertible and $U \in \mathcal{S}^d_m$ symmetric and orthogonal ($U^2 = I$). -/
theorem exists_isSymm_orthogonal_decomp {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) :
    ∃ (V U : Matrix (Fin d) (Fin d) ℝ),
      IsUnit V.det ∧ IsPseudoEuclideanMatrix U m ∧ U * U = 1 ∧ S = Vᵀ * U * V := by
  classical
  have hH : S.IsHermitian := hS.isSymm
  let lam : Fin d → ℝ := hH.eigenvalues
  let Q : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hQ_orth1 : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hQ_orth2 : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : S = Q * diagonal lam * Qᵀ := by
    simpa [Q, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hdet_prod : S.det = ∏ i, lam i := by
    simpa [lam] using hH.det_eq_prod_eigenvalues
  have hlam_ne : ∀ i, lam i ≠ 0 := by
    have hdet_ne : S.det ≠ 0 := hS.isUnit_det.ne_zero
    rw [hdet_prod] at hdet_ne
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hdet_ne i (Finset.mem_univ i)
  let sgn : Fin d → ℝ := fun i ↦ if 0 < lam i then 1 else -1
  let scl : Fin d → ℝ := fun i ↦ Real.sqrt |lam i|
  let U : Matrix (Fin d) (Fin d) ℝ := diagonal sgn
  let V : Matrix (Fin d) (Fin d) ℝ := diagonal scl * Qᵀ
  have hsgn_sq : ∀ i, sgn i * sgn i = 1 := fun i ↦ by
    dsimp [sgn]; split_ifs <;> norm_num
  have hscl_pos : ∀ i, 0 < scl i := fun i ↦ Real.sqrt_pos.mpr (abs_pos.mpr (hlam_ne i))
  have hscl_sq_sgn : ∀ i, scl i * sgn i * scl i = lam i := fun i ↦ by
    dsimp [scl, sgn]
    split_ifs with hpos
    · rw [abs_of_pos hpos]
      calc Real.sqrt (lam i) * 1 * Real.sqrt (lam i)
          = Real.sqrt (lam i) * Real.sqrt (lam i) := by ring
        _ = lam i := Real.mul_self_sqrt hpos.le
    · have hneg : lam i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hlam_ne i)
      rw [abs_of_neg hneg]
      calc Real.sqrt (-lam i) * (-1) * Real.sqrt (-lam i)
          = -(Real.sqrt (-lam i) * Real.sqrt (-lam i)) := by ring
        _ = -(-lam i) := by rw [Real.mul_self_sqrt (by linarith)]
        _ = lam i := neg_neg _
  have hU_symm : U.IsSymm := isSymm_diagonal sgn
  have hUU : U * U = 1 := by
    ext i j
    simp only [U, diagonal_mul_diagonal, diagonal_apply, hsgn_sq]
    rw [← Matrix.diagonal_one, diagonal_apply]
  have hU_det : IsUnit U.det := by
    refine ⟨⟨U.det, U.det, ?_, ?_⟩, rfl⟩ <;>
      { rw [← Matrix.det_mul, hUU, Matrix.det_one] }
  have hV_det : IsUnit V.det := by
    have hQ_det : IsUnit Q.det := by
      refine ⟨⟨Q.det, Q.det, ?_, ?_⟩, rfl⟩ <;>
        { have h1 : Q.det * Q.det = 1 := by
            calc Q.det * Q.det = Qᵀ.det * Q.det := by rw [Matrix.det_transpose]
              _ = (Qᵀ * Q).det := (Matrix.det_mul Qᵀ Q).symm
              _ = 1 := by rw [hQ_orth1, Matrix.det_one]
          exact h1 }
    have hscl_det : IsUnit (diagonal scl).det := by
      rw [Matrix.det_diagonal]
      exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hscl_pos i).ne')
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact hscl_det.mul hQ_det
  have hfact : Vᵀ * U * V = S := by
    calc Vᵀ * U * V
        = (Q * (diagonal scl)ᵀ) * diagonal sgn * (diagonal scl * Qᵀ) := by
            simp [V, U, Matrix.transpose_mul]
      _ = Q * (diagonal scl * diagonal sgn * diagonal scl) * Qᵀ := by
            rw [diagonal_transpose]
            simp only [Matrix.mul_assoc]
      _ = Q * diagonal lam * Qᵀ := by
            congr 2
            ext i j
            simp only [diagonal_mul_diagonal, diagonal_apply]
            split_ifs with h
            · subst h; exact hscl_sq_sgn i
            · rfl
      _ = S := hspec.symm
  have hU_sig : sigPos (Matrix.toQuadraticForm' U) = m := by
    rw [← hS.sigPos_eq, ← hfact]
    let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun v ↦ V *ᵥ v
        map_add' := Matrix.mulVec_add V
        map_smul' := fun c v ↦ Matrix.mulVec_smul V c v
        invFun := fun v ↦ V⁻¹ *ᵥ v
        left_inv := fun v ↦ by
          dsimp only
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hV_det, Matrix.one_mulVec]
        right_inv := fun v ↦ by
          dsimp only
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV_det, Matrix.one_mulVec] }
    have heq : QuadraticMap.Equivalent (Matrix.toQuadraticForm' (Vᵀ * U * V))
        (Matrix.toQuadraticForm' U) := by
      refine ⟨⟨e, fun v ↦ ?_⟩⟩
      simp only [e, Matrix.toQuadraticForm'_apply]
      calc V *ᵥ v ⬝ᵥ U *ᵥ V *ᵥ v
          = (v ᵥ* Vᵀ) ⬝ᵥ U *ᵥ (V *ᵥ v) := by rw [Matrix.vecMul_transpose]
        _ = v ⬝ᵥ Vᵀ *ᵥ (U *ᵥ (V *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = v ⬝ᵥ (Vᵀ * U * V) *ᵥ v := by
            rw [Matrix.mul_assoc Vᵀ U V, ← Matrix.mulVec_mulVec v Vᵀ (U * V),
              ← Matrix.mulVec_mulVec v U V]
    exact heq.sigPos_eq.symm
  exact ⟨V, U, hV_det, ⟨hU_symm, hU_det, hU_sig⟩, hUU, hfact.symm⟩

/-- Helper for Theorem 11: if $f(x) = \frac{1}{2} S(x, x)$ and $f \ge \frac{1}{2} S(\cdot, \cdot)$
everywhere with $f$ convex, then $Sx \in \partial f(x)$. -/
private lemma toEuclideanLin_mem_subdiff_of_eq_half_sq {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ z, f z ≠ ⊥) (hle : ∀ z, (((1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal) ≤ f z)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : f x = (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)) :
    S.toEuclideanLin x ∈ subdiff f x := by
  rw [subdiff_def, TauCeti.mem_subdifferential_iff]
  refine ⟨hbot x, by rw [hx]; exact EReal.coe_ne_top _, fun x' ↦ ?_⟩
  rcases eq_or_ne (f x') ⊤ with hx' | hx'
  · rw [hx']; exact le_top
  rw [hx, ← EReal.coe_toReal hx' (hbot x'), ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hseg : ∀ t : ℝ, 0 < t → t < 1 →
      (1 / 2 : ℝ) * pseudoSq S x + innerₗ (EuclideanSpace ℝ (Fin d)) (x' - x) (S.toEuclideanLin x) +
        (t / 2 : ℝ) * pseudoSq S (x' - x) ≤ (f x').toReal := by
    intro t ht0 ht1
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hpt1 : (x, (1 / 2 : ℝ) * pseudoSq S x) ∈
        {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2} :=
      le_of_eq hx
    have hpt2 : (x', (f x').toReal) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2} :=
      le_of_eq (EReal.coe_toReal hx' (hbot x')).symm
    have hcomb := hconv hpt1 hpt2 h1t.le ht0.le (sub_add_cancel 1 t)
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hcomb
    have hlow := (hle ((1 - t) • x + t • x')).trans hcomb
    rw [EReal.coe_le_coe_iff] at hlow
    have hvec : (1 - t) • x + t • x' = x + t • (x' - x) := by module
    have hsq_t : pseudoSq S (t • (x' - x)) = t * (t * pseudoSq S (x' - x)) := by
      rw [pseudoSq_def, pseudoInner_smul_left, pseudoInner_smul_right, ← pseudoSq_def]
    rw [hvec, pseudoSq_add hS, pseudoInner_smul_right, hsq_t] at hlow
    have hlin : innerₗ (EuclideanSpace ℝ (Fin d)) (x' - x) (S.toEuclideanLin x) =
        pseudoInner S x (x' - x) := by
      simp only [innerₗ_apply_apply]
      rw [← pseudoInner_eq_inner_toEuclideanLin, pseudoInner_symm hS]
    rw [hlin]
    have hmul : t * ((1 / 2 : ℝ) * pseudoSq S x + pseudoInner S x (x' - x) +
        (t / 2 : ℝ) * pseudoSq S (x' - x)) ≤ t * (f x').toReal := by
      linarith
    exact le_of_mul_le_mul_left hmul ht0
  by_contra hlt
  push Not at hlt
  set gap : ℝ := (1 / 2 : ℝ) * pseudoSq S x +
    innerₗ (EuclideanSpace ℝ (Fin d)) (x' - x) (S.toEuclideanLin x) - (f x').toReal
  have hgap : 0 < gap := sub_pos.mpr hlt
  let t : ℝ := min (1 / 2 : ℝ) (gap / (|pseudoSq S (x' - x)| + 1))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hgap (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1 := hseg t ht0 ht1
  have h2 : t * |pseudoSq S (x' - x)| < gap := by
    have hle : t ≤ gap / (|pseudoSq S (x' - x)| + 1) := min_le_right _ _
    have hpos : 0 < |pseudoSq S (x' - x)| + 1 := by positivity
    calc t * |pseudoSq S (x' - x)|
        ≤ (gap / (|pseudoSq S (x' - x)| + 1)) * |pseudoSq S (x' - x)| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ < gap := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
          nlinarith
  have habs := neg_abs_le (pseudoSq S (x' - x))
  have hmul_abs : -((t / 2) * |pseudoSq S (x' - x)|) ≤ (t / 2) * pseudoSq S (x' - x) := by
    nlinarith [ht0.le]
  have hhalf_pos : 0 ≤ t * |pseudoSq S (x' - x)| := by positivity
  have h3 : (t / 2) * |pseudoSq S (x' - x)| < gap := by linarith
  have h4 : (1 / 2 : ℝ) * pseudoSq S x +
      innerₗ (EuclideanSpace ℝ (Fin d)) (x' - x) (S.toEuclideanLin x) - (f x').toReal = gap := rfl
  linarith [h1, h3, h4, hmul_abs]

private lemma ne_bot_of_coe_le {r : ℝ} {z : EReal} (h : (r : EReal) ≤ z) : z ≠ ⊥ :=
  fun hb ↦ EReal.coe_ne_bot r (le_bot_iff.mp (hb ▸ h))

/-- Orthogonal case of Theorem 11: when $S$ is symmetric and orthogonal ($S^2 = I$), the set
$G = \{x \mid Sx \in \partial f(x)\}$ is maximal $S$-monotone via Moreau's proximal
decomposition. -/
private lemma isMaximalSMonotone_subdiff_of_orthogonal {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) (hOrth : S * S = 1) {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hmin : ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤
      min (f x) (fenchelConj f (S.toEuclideanLin x))) :
    IsMaximalSMonotone S {x | S.toEuclideanLin x ∈ subdiff f x} := by
  set G : Set (EuclideanSpace ℝ (Fin d)) := {x | S.toEuclideanLin x ∈ subdiff f x}
  have hS_invol : ∀ x : EuclideanSpace ℝ (Fin d), S.toEuclideanLin (S.toEuclideanLin x) = x := by
    intro x
    ext i
    simp [Matrix.mulVec_mulVec, hOrth]
  have hS_inner : ∀ x y : EuclideanSpace ℝ (Fin d),
      ⟪S.toEuclideanLin x, S.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    rw [← pseudoInner_eq_inner_symm hSymm, pseudoInner_def, hS_invol]
  have hS_sq : ∀ x : EuclideanSpace ℝ (Fin d), pseudoSq S (S.toEuclideanLin x) = pseudoSq S x := by
    intro x
    rw [pseudoSq_def, pseudoInner_def, hS_invol, pseudoSq_def, pseudoInner_eq_inner_symm hSymm]
  have hf_le : ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤ f x := fun x ↦
    (hmin x).trans (min_le_left _ _)
  have hfconj_le : ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤ fenchelConj f x := fun x ↦ by
    have h := (hmin (S.toEuclideanLin x)).trans (min_le_right _ _)
    rwa [hS_invol, hS_sq] at h
  have hmono : IsSMonotone S G := by
    intro x hx y hy
    have hmon := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      hx hy
    simp only [innerₗ_apply_apply] at hmon
    have heq : pseudoSq S (x - y) = ⟪x - y, S.toEuclideanLin x - S.toEuclideanLin y⟫_ℝ := by
      rw [pseudoSq_def, pseudoInner_def, map_sub]
    rw [heq]
    have hid : ⟪x - y, S.toEuclideanLin x - S.toEuclideanLin y⟫_ℝ =
        ⟪y - x, S.toEuclideanLin y⟫_ℝ - ⟪y - x, S.toEuclideanLin x⟫_ℝ := by
      rw [← neg_sub y x, inner_neg_left, inner_sub_right]
      ring
    linarith
  refine ⟨hmono, fun H hH hGH ↦ Subset.antisymm (fun u huH ↦ ?_) hGH⟩
  by_contra huG
  have hproper : TauCeti.IsProper f := by
    have hex : ∃ x₀, f x₀ ≠ ⊤ := by
      by_contra hall
      push Not at hall
      have h0 : fenchelConj f 0 = ⊥ := by
        unfold fenchelConj
        rw [TauCeti.fenchelConjugate_eq_bot_iff]
        exact hall
      have hc0 := hfconj_le 0
      rw [h0] at hc0
      exact EReal.coe_ne_bot _ (le_bot_iff.mp hc0)
    exact TauCeti.isProper_iff.mpr ⟨hbot, hex⟩
  let v : EuclideanSpace ℝ (Fin d) := u + S.toEuclideanLin u
  let x : EuclideanSpace ℝ (Fin d) := TauCeti.proximalMap f 1 v
  let y : EuclideanSpace ℝ (Fin d) := TauCeti.proximalMap (fenchelConj f) 1 v
  have hxy_sum : x + y = v :=
    TauCeti.proximalMap_add_proximalMap_fenchelConjugate_one hproper hconv hlsc v
  have hy_sub : y ∈ subdiff f x := by
    have h1 : v - x ∈ subdiff f x := by
      simpa [subdiff_def] using
        TauCeti.smul_sub_proximalMap_mem_subdifferential hproper hconv hlsc zero_lt_one v
    have hy_eq : v - x = y := by rw [← hxy_sum]; abel
    rwa [hy_eq] at h1
  have hxy_fy : f x + fenchelConj f y = (⟪x, y⟫_ℝ : EReal) := by
    unfold subdiff at hy_sub
    unfold fenchelConj
    exact (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (innerₗ (EuclideanSpace ℝ (Fin d)))).mp hy_sub
  have hSxy : S.toEuclideanLin x + S.toEuclideanLin y = x + y := by
    calc S.toEuclideanLin x + S.toEuclideanLin y
        = S.toEuclideanLin (x + y) := (map_add _ x y).symm
      _ = S.toEuclideanLin (u + S.toEuclideanLin u) := by rw [hxy_sum]
      _ = S.toEuclideanLin u + u := by rw [map_add, hS_invol]
      _ = v := by dsimp [v]; abel
      _ = x + y := hxy_sum.symm
  have hdiff_eq : x - S.toEuclideanLin y = S.toEuclideanLin x - y := by
    calc x - S.toEuclideanLin y
        = (x + y) - (S.toEuclideanLin y + y) := by abel
      _ = (S.toEuclideanLin x + S.toEuclideanLin y) - (S.toEuclideanLin y + y) := by rw [← hSxy]
      _ = S.toEuclideanLin x - y := by abel
  have hfx_top : f x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential _ hy_sub
  have hfy_top : fenchelConj f y ≠ ⊤ := by
    intro htop
    rw [htop, EReal.add_top_of_ne_bot (hbot x)] at hxy_fy
    exact EReal.coe_ne_top _ hxy_fy.symm
  have hx_sub_conj : x ∈ subdiff (fenchelConj f) y := by
    have hflip : (innerₗ (EuclideanSpace ℝ (Fin d))).flip =
        innerₗ (EuclideanSpace ℝ (Fin d)) := by
      ext a b
      exact real_inner_comm a b
    unfold subdiff at hy_sub ⊢
    unfold fenchelConj
    have h := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin d))) hy_sub
    rwa [hflip] at h
  have hfy_bot : fenchelConj f y ≠ ⊥ :=
    TauCeti.ne_bot_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) hx_sub_conj
  have hfx_ge : (1 / 2 : ℝ) * pseudoSq S x ≤ (f x).toReal := by
    have h := hf_le x
    rw [← EReal.coe_toReal hfx_top (hbot x), EReal.coe_le_coe_iff] at h
    exact h
  have hfy_ge : (1 / 2 : ℝ) * pseudoSq S y ≤ (fenchelConj f y).toReal := by
    have h := hfconj_le y
    rw [← EReal.coe_toReal hfy_top hfy_bot, EReal.coe_le_coe_iff] at h
    exact h
  have hfy_real : (f x).toReal + (fenchelConj f y).toReal = ⟪x, y⟫_ℝ := by
    have h1 := hxy_fy
    rw [← EReal.coe_toReal hfx_top (hbot x), ← EReal.coe_toReal hfy_top hfy_bot,
      ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
    exact h1
  have hnorm_le : (1 / 2 : ℝ) * ‖x - S.toEuclideanLin y‖ ^ 2 ≤ 0 := by
    have hsq_id : ‖x - S.toEuclideanLin y‖ ^ 2 =
        pseudoSq S x + pseudoSq S y - 2 * ⟪x, y⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 2 [hdiff_eq]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hS_inner,
        ← pseudoInner_eq_inner_symm hSymm, ← pseudoInner_eq_inner_toEuclideanLin]
      simp only [pseudoSq_def]
      rw [real_inner_comm y x]
      ring
    linarith
  have hy_eq_Sx : y = S.toEuclideanLin x := by
    have h0 : ‖x - S.toEuclideanLin y‖ = 0 := by nlinarith [sq_nonneg ‖x - S.toEuclideanLin y‖]
    have hxSy : x = S.toEuclideanLin y := sub_eq_zero.mp (norm_eq_zero.mp h0)
    rw [hxSy, hS_invol]
  have hxG : x ∈ G := by
    change S.toEuclideanLin x ∈ subdiff f x
    rwa [← hy_eq_Sx]
  have hxu_ne : x ≠ u := fun hxu ↦ huG (hxu ▸ hxG)
  have hxu_neg : S.toEuclideanLin (x - u) = -(x - u) := by
    have h1 : x - u = S.toEuclideanLin u - S.toEuclideanLin x := by
      have h2 : u + S.toEuclideanLin u = x + S.toEuclideanLin x := by
        dsimp [v] at hxy_sum
        rw [← hxy_sum, hy_eq_Sx]
      calc x - u = (x + S.toEuclideanLin x) - (u + S.toEuclideanLin u) +
            (S.toEuclideanLin u - S.toEuclideanLin x) := by abel
        _ = S.toEuclideanLin u - S.toEuclideanLin x := by rw [h2, sub_self, zero_add]
    rw [map_sub, h1]
    abel
  have hneg_sq : pseudoSq S (x - u) < 0 := by
    rw [pseudoSq_def, pseudoInner_def, hxu_neg, inner_neg_right, real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖x - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxu_ne)
    nlinarith
  have hnonneg_sq : 0 ≤ pseudoSq S (x - u) := hH x (hGH hxG) u huH
  linarith

/-- Helper for Theorem 11: if $Sx \in \partial f(x)$ and $\min(f, f^* \circ S) \ge \frac{1}{2} S$,
then $f(x) = \frac{1}{2} S(x, x)$. -/
private lemma eq_half_sq_of_toEuclideanLin_mem_subdiff {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ z, f z ≠ ⊥)
    (hf_le : ∀ z, (((1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal) ≤ f z)
    (hfconj_le : ∀ z, (((1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal) ≤
      fenchelConj f (S.toEuclideanLin z))
    {x : EuclideanSpace ℝ (Fin d)} (hx : S.toEuclideanLin x ∈ subdiff f x) :
    f x = (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) := by
  have hfy := (subdiff_toEuclideanLin_iff_fenchelConj hS hconv hlsc hbot x).2.mp hx
  have h1 := hf_le x
  have h2 := hfconj_le x
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · rw [htop, EReal.top_add_of_ne_bot (ne_bot_of_coe_le h2)] at hfy
    exact absurd hfy.symm (EReal.coe_ne_top _)
  have h2_top : fenchelConj f (S.toEuclideanLin x) ≠ ⊤ := by
    intro htop2
    rw [htop2, EReal.add_top_of_ne_bot (hbot x)] at hfy
    exact EReal.coe_ne_top _ hfy.symm
  rw [← EReal.coe_toReal htop (hbot x), ← EReal.coe_toReal h2_top (ne_bot_of_coe_le h2),
    ← EReal.coe_add, EReal.coe_eq_coe_iff] at hfy
  rw [← EReal.coe_toReal htop (hbot x), EReal.coe_le_coe_iff] at h1
  rw [← EReal.coe_toReal h2_top (ne_bot_of_coe_le h2), EReal.coe_le_coe_iff] at h2
  rw [← EReal.coe_toReal htop (hbot x), EReal.coe_eq_coe_iff]
  linarith

/-- **Theorem 11 (`\label{th:11}`)**: Let $S \in \mathcal{S}^d_m$ and
$f : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ be closed convex with
$\min(f(x), f^*(Sx)) \ge \frac{1}{2} S(x, x)$ for all $x \in \mathbb{R}^d$. Then
$G = \{x \mid Sx \in \partial f(x)\} \in \mathfrak{M}(S)$ and
$G = \{x \mid f(x) = \frac{1}{2} S(x, x)\} = \{x \mid f^*(Sx) = \frac{1}{2} S(x, x)\}$. -/
theorem isMaximalSMonotone_subdifferential_of_min_ge {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hmin : ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤
      min (f x) (fenchelConj f (S.toEuclideanLin x))) :
    let G := {x | S.toEuclideanLin x ∈ subdiff f x}
    IsMaximalSMonotone S G ∧
      G = {x | f x = (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)} ∧
      G = {x | fenchelConj f (S.toEuclideanLin x) =
        (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)} := by
  intro G
  have hf_le : ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤ f x := fun x ↦
    (hmin x).trans (min_le_left _ _)
  have hfconj_le : ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤
      fenchelConj f (S.toEuclideanLin x) := fun x ↦ (hmin x).trans (min_le_right _ _)
  have heq1 : G = {x | f x = (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)} := by
    ext x
    simp only [G, mem_ofPred_eq]
    exact ⟨eq_half_sq_of_toEuclideanLin_mem_subdiff hS.isSymm hconv hlsc hbot hf_le hfconj_le,
      toEuclideanLin_mem_subdiff_of_eq_half_sq hS.isSymm hconv hbot hf_le⟩
  have heq2 : G = {x | fenchelConj f (S.toEuclideanLin x) =
      (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)} := by
    ext x
    simp only [G, mem_ofPred_eq]
    constructor
    · intro hx
      have hfy := (subdiff_toEuclideanLin_iff_fenchelConj hS.isSymm hconv hlsc hbot x).2.mp hx
      have hx_eq : f x = (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) := by
        have hmem : x ∈ G := hx
        rw [heq1] at hmem
        exact hmem
      rw [hx_eq] at hfy
      have h2 := hfconj_le x
      have h2_top : fenchelConj f (S.toEuclideanLin x) ≠ ⊤ := by
        intro htop2
        rw [htop2, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hfy
        exact EReal.coe_ne_top _ hfy.symm
      rw [← EReal.coe_toReal h2_top (ne_bot_of_coe_le h2), ← EReal.coe_add,
        EReal.coe_eq_coe_iff] at hfy
      rw [← EReal.coe_toReal h2_top (ne_bot_of_coe_le h2), EReal.coe_eq_coe_iff]
      linarith
    · intro hfx
      rw [(subdiff_toEuclideanLin_iff_fenchelConj hS.isSymm hconv hlsc hbot x).1]
      have hS_inv : IsPseudoEuclideanMatrix S⁻¹ m := hS.inv
      have hconj_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
          fenchelConj f p.1 ≤ p.2} :=
        TauCeti.convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) f
      have hconj_bot : ∀ y, fenchelConj f y ≠ ⊥ := by
        intro y
        have hex : ∃ z₀, f z₀ ≠ ⊤ := by
          by_contra hall
          push Not at hall
          have h0 : fenchelConj f 0 = ⊥ := by
            unfold fenchelConj
            rw [TauCeti.fenchelConjugate_eq_bot_iff]
            exact hall
          have hc0 := hfconj_le 0
          simp only [map_zero] at hc0
          rw [h0] at hc0
          exact EReal.coe_ne_bot _ (le_bot_iff.mp hc0)
        obtain ⟨z₀, hz₀⟩ := hex
        exact TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin d))) hz₀ y
      have hconj_le_inv : ∀ y, (((1 / 2 : ℝ) * pseudoSq S⁻¹ y : ℝ) : EReal) ≤ fenchelConj f y := by
        intro y
        have hy_eq : y = S.toEuclideanLin (S⁻¹.toEuclideanLin y) := by
          ext i
          simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hS.isUnit_det]
        have hsq_eq : pseudoSq S⁻¹ y = pseudoSq S (S⁻¹.toEuclideanLin y) := by
          rw [pseudoSq_def, pseudoInner_def]
          nth_rw 1 [hy_eq]
          rw [pseudoSq_def, pseudoInner_eq_inner_toEuclideanLin, real_inner_comm]
        rw [hsq_eq]
        have h := hfconj_le (S⁻¹.toEuclideanLin y)
        rwa [← hy_eq] at h
      have hsub_inv : S⁻¹.toEuclideanLin (S.toEuclideanLin x) ∈
          subdiff (fenchelConj f) (S.toEuclideanLin x) := by
        refine toEuclideanLin_mem_subdiff_of_eq_half_sq hS_inv.isSymm hconj_conv
          hconj_bot hconj_le_inv ?_
        have hx_eq : S⁻¹.toEuclideanLin (S.toEuclideanLin x) = x := by
          ext i
          simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hS.isUnit_det]
        rw [pseudoSq_def, pseudoInner_def, hx_eq]
        rw [pseudoSq_def, pseudoInner_eq_inner_toEuclideanLin, real_inner_comm] at hfx
        exact hfx
      have hx_eq : S⁻¹.toEuclideanLin (S.toEuclideanLin x) = x := by
        ext i
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hS.isUnit_det]
      rwa [hx_eq] at hsub_inv
  refine ⟨?_, heq1, heq2⟩
  -- Reduce maximality of G to the orthogonal case via `S = Vᵀ * U * V`
  obtain ⟨V, U, hV_det, hU, hUU, hfact⟩ := exists_isSymm_orthogonal_decomp hS
  let eV : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    pseudoLinearEquiv V hV_det
  let g : EuclideanSpace ℝ (Fin d) → EReal := fun z ↦ f (eV.symm z)
  have hsq_transport : ∀ z : EuclideanSpace ℝ (Fin d),
      pseudoSq S (eV.symm z) = pseudoSq U z := by
    intro z
    rw [pseudoSq_eq_toQuadraticForm', pseudoSq_eq_toQuadraticForm', hfact]
    simp only [eV, pseudoLinearEquiv_symm_apply, Matrix.toQuadraticForm'_apply]
    have hVinv : V *ᵥ (V⁻¹ *ᵥ z.ofLp) = z.ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV_det, Matrix.one_mulVec]
    change (V⁻¹ *ᵥ z.ofLp) ⬝ᵥ ((Vᵀ * U * V) *ᵥ (V⁻¹ *ᵥ z.ofLp)) = z.ofLp ⬝ᵥ (U *ᵥ z.ofLp)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVinv, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hVinv]
  have hg_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | g p.1 ≤ p.2} := by
    intro ⟨z₁, r₁⟩ hr₁ ⟨z₂, r₂⟩ hr₂ a b ha hb hab
    have h1 : (eV.symm z₁, r₁) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2} := hr₁
    have h2 : (eV.symm z₂, r₂) ∈ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2} := hr₂
    have hc := hconv h1 h2 ha hb hab
    simp only [g, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, map_add, map_smul] at hc ⊢
    exact hc
  have hg_lsc : LowerSemicontinuous g := hlsc.comp eV.symm.continuous
  have hg_bot : ∀ z, g z ≠ ⊥ := fun z ↦ hbot (eV.symm z)
  have hg_conj_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      fenchelConj g y = fenchelConj f (Vᵀ.toEuclideanLin y) := by
    intro y
    rw [fenchelConj_apply, fenchelConj_apply]
    refine Equiv.iSup_congr eV.symm.toEquiv fun x ↦ ?_
    change ((⟪eV.symm x, Vᵀ.toEuclideanLin y⟫_ℝ : EReal) - f (eV.symm x)) =
      ((⟪x, y⟫_ℝ : EReal) - g x)
    congr 2
    have hx : x = eV (eV.symm x) := (eV.apply_symm_apply x).symm
    nth_rw 2 [hx]
    have h1 : ⟪eV (eV.symm x), y⟫_ℝ = (V *ᵥ (eV.symm x).ofLp) ⬝ᵥ y.ofLp := by
      simp only [eV, pseudoLinearEquiv_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
      rw [dotProduct_comm]
      rfl
    have h2 : ⟪eV.symm x, Vᵀ.toEuclideanLin y⟫_ℝ = (eV.symm x).ofLp ⬝ᵥ (Vᵀ *ᵥ y.ofLp) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [dotProduct_comm]
      rfl
    rw [h1, h2, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hg_min : ∀ z, (((1 / 2 : ℝ) * pseudoSq U z : ℝ) : EReal) ≤
      min (g z) (fenchelConj g (U.toEuclideanLin z)) := by
    intro z
    refine le_min ?_ ?_
    · rw [← hsq_transport z]; exact hf_le (eV.symm z)
    · rw [hg_conj_eq, ← hsq_transport z]
      have hlin : Vᵀ.toEuclideanLin (U.toEuclideanLin z) = S.toEuclideanLin (eV.symm z) := by
        ext i
        change (Vᵀ *ᵥ (U *ᵥ z.ofLp)) i = (S *ᵥ (V⁻¹ *ᵥ z.ofLp)) i
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        congr 1
        rw [hfact, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv V hV_det, Matrix.mul_one]
      rw [hlin]
      exact hfconj_le (eV.symm z)
  let GU : Set (EuclideanSpace ℝ (Fin d)) := {z | U.toEuclideanLin z ∈ subdiff g z}
  have hmaxU : IsMaximalSMonotone U GU :=
    isMaximalSMonotone_subdiff_of_orthogonal hU.isSymm hUU hg_conv hg_lsc hg_bot hg_min
  have hGU_eq : GU = eV '' G := by
    ext z
    simp only [GU, mem_ofPred_eq, mem_image]
    constructor
    · intro hz
      have hz_val : g z = (((1 / 2 : ℝ) * pseudoSq U z : ℝ) : EReal) :=
        eq_half_sq_of_toEuclideanLin_mem_subdiff hU.isSymm hg_conv hg_lsc hg_bot
          (fun w ↦ (hg_min w).trans (min_le_left _ _))
          (fun w ↦ (hg_min w).trans (min_le_right _ _)) hz
      refine ⟨eV.symm z, ?_, eV.apply_symm_apply z⟩
      rw [heq1]
      dsimp [g] at hz_val
      rwa [← hsq_transport z] at hz_val
    · rintro ⟨x, hxG, rfl⟩
      rw [heq1] at hxG
      refine toEuclideanLin_mem_subdiff_of_eq_half_sq hU.isSymm hg_conv hg_bot
        (fun w ↦ (hg_min w).trans (min_le_left _ _)) ?_
      dsimp [g]
      rw [eV.symm_apply_apply, hxG, ← hsq_transport (eV x), eV.symm_apply_apply, EReal.coe_mul]
  have hS_eV : ∀ x y : EuclideanSpace ℝ (Fin d),
      pseudoSq S (x - y) = pseudoSq U (eV x - eV y) := by
    intro x y
    rw [← map_sub, ← hsq_transport (eV (x - y)), eV.symm_apply_apply]
  refine ⟨fun x hx y hy ↦ ?_, fun H hH hGH ↦ ?_⟩
  · rw [hS_eV]
    have hxGU : eV x ∈ GU := by rw [hGU_eq]; exact mem_image_of_mem eV hx
    have hyGU : eV y ∈ GU := by rw [hGU_eq]; exact mem_image_of_mem eV hy
    exact hmaxU.isSMonotone (eV x) hxGU (eV y) hyGU
  · have hHU_mono : IsSMonotone U (eV '' H) := by
      rintro _ ⟨x, hxH, rfl⟩ _ ⟨y, hyH, rfl⟩
      rw [← hS_eV]
      exact hH x hxH y hyH
    have hsubGU : GU ⊆ eV '' H := by
      rw [hGU_eq]
      exact image_mono hGH
    have heq_img : eV '' H = GU := hmaxU.eq_of_subset hHU_mono hsubGU
    rw [hGU_eq] at heq_img
    exact eV.injective.image_injective heq_img

end Theorem11

/-! ### 3. Theorem 12: Fundamental properties of $S$-Fitzpatrick functions -/

section Theorem12

variable {d : ℕ}

/-- **Theorem 12 (`\label{th:12}`, first part)**: For $S \in \mathcal{S}^d_m$ and
$G \in \mathfrak{M}(S)$, $\psi_G$ is closed convex and satisfies
$\psi_G^*(Sx) \ge \psi_G(x) \ge \frac{1}{2} S(x, x)$ for all $x \in \mathbb{R}^d$, with
$x \in G \iff \psi_G(x) = \frac{1}{2} S(x, x)$. -/
theorem fitzpatrickS_closed_convex_and_sandwich {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsMaximalSMonotone S G) :
    IsClosedConvexMajorant S (fitzpatrickS S G) ∧
      (∀ x, fitzpatrickS S G x ≤ fenchelConj (fitzpatrickS S G) (S.toEuclideanLin x)) ∧
      (∀ x, x ∈ G ↔ fitzpatrickS S G x = (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)) := by
  have hge : ∀ x, (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) ≤ fitzpatrickS S G x := by
    intro x
    by_cases hxG : x ∈ G
    · exact half_pseudoSq_le_fitzpatrickS_of_mem hxG
    · obtain ⟨y, hyG, hneg⟩ := hG.notMem_of_forall_pos hxG
      refine (EReal.coe_le_coe_iff.mpr ?_).trans (le_fitzpatrickS hyG x)
      rw [pseudoInner_sub_half_sq_eq hS.isSymm y x]
      have hneg' : pseudoSq S (y - x) < 0 := by
        have h : y - x = -(x - y) := by abel
        rwa [h, pseudoSq_neg]
      linarith
  have hmem_iff : ∀ x, x ∈ G ↔
      fitzpatrickS S G x = (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) := by
    intro x
    refine ⟨fitzpatrickS_eq_half_pseudoSq_of_isSMonotone hS.isSymm hG.isSMonotone, fun heq ↦ ?_⟩
    by_contra hxG
    obtain ⟨y, hyG, hneg⟩ := hG.notMem_of_forall_pos hxG
    have hle := @le_fitzpatrickS d S G y hyG x
    rw [heq, EReal.coe_le_coe_iff, pseudoInner_sub_half_sq_eq hS.isSymm y x] at hle
    have hneg' : pseudoSq S (y - x) < 0 := by
      have h : y - x = -(x - y) := by abel
      rwa [h, pseudoSq_neg]
    linarith
  have hconj_ge : ∀ x,
      fitzpatrickS S G x ≤ fenchelConj (fitzpatrickS S G) (S.toEuclideanLin x) := by
    intro x
    rw [fenchelConj_toEuclideanLin_eq hS.isSymm, fitzpatrickS_def]
    refine iSup_le fun z ↦ iSup_le fun hzG ↦ ?_
    have hz_eq := fitzpatrickS_eq_half_pseudoSq_of_isSMonotone hS.isSymm hG.isSMonotone hzG
    calc (((pseudoInner S z x - (1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal))
        = (((pseudoInner S x z - (1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal)) := by
            rw [pseudoInner_symm hS.isSymm]
      _ = (((pseudoInner S x z : ℝ) : EReal) -
            (((1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal)) := by
            rw [← EReal.coe_sub]
      _ = (((pseudoInner S x z : ℝ) : EReal) - fitzpatrickS S G z) := by rw [hz_eq]
      _ ≤ ⨆ y, (((pseudoInner S x y : ℝ) : EReal) - fitzpatrickS S G y) :=
            le_iSup (fun y ↦ (((pseudoInner S x y : ℝ) : EReal) - fitzpatrickS S G y)) z
  exact ⟨⟨convex_epigraph_fitzpatrickS S G, lowerSemicontinuous_fitzpatrickS S G,
    fitzpatrickS_ne_bot hG.nonempty, hge⟩, hconj_ge, hmem_iff⟩

/-- **Theorem 12 (`\label{th:12}`, five-way equivalence `\eqref{eq:28}`)**: For
$S \in \mathcal{S}^d_m$ and $G \in \mathfrak{M}(S)$,
$x \in G \iff Sx \in \partial \psi_G(x) \iff x \in \partial \psi_G^*(Sx) \iff
\psi_G(x) = \frac{1}{2} S(x, x) \iff \psi_G^*(Sx) = \frac{1}{2} S(x, x)$. -/
theorem mem_iff_subdifferential_fitzpatrickS {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    (hS : IsPseudoEuclideanMatrix S m) {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsMaximalSMonotone S G) (x : EuclideanSpace ℝ (Fin d)) :
    List.TFAE [
      x ∈ G,
      S.toEuclideanLin x ∈ subdiff (fitzpatrickS S G) x,
      x ∈ subdiff (fenchelConj (fitzpatrickS S G)) (S.toEuclideanLin x),
      fitzpatrickS S G x = (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal),
      fenchelConj (fitzpatrickS S G) (S.toEuclideanLin x) =
        (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal)
    ] := by
  obtain ⟨⟨hconv, hlsc, hbot, hge⟩, hconj_ge, hmem_iff⟩ :=
    fitzpatrickS_closed_convex_and_sandwich hS hG
  have h11 := isMaximalSMonotone_subdifferential_of_min_ge hS hconv hlsc hbot
    (fun z ↦ le_min (hge z) ((hge z).trans (hconj_ge z)))
  have hsub := subdiff_toEuclideanLin_iff_fenchelConj hS.isSymm hconv hlsc hbot x
  have h_sub_iff_val : S.toEuclideanLin x ∈ subdiff (fitzpatrickS S G) x ↔
      fitzpatrickS S G x = (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) := by
    have heq : x ∈ {z | S.toEuclideanLin z ∈ subdiff (fitzpatrickS S G) z} ↔
        x ∈ {z | fitzpatrickS S G z = (((1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal)} := by
      rw [← h11.2.1]
    exact heq
  have h_sub_iff_conj : S.toEuclideanLin x ∈ subdiff (fitzpatrickS S G) x ↔
      fenchelConj (fitzpatrickS S G) (S.toEuclideanLin x) =
        (((1 / 2 : ℝ) * pseudoSq S x : ℝ) : EReal) := by
    have heq : x ∈ {z | S.toEuclideanLin z ∈ subdiff (fitzpatrickS S G) z} ↔
        x ∈ {z | fenchelConj (fitzpatrickS S G) (S.toEuclideanLin z) =
          (((1 / 2 : ℝ) * pseudoSq S z : ℝ) : EReal)} := by
      rw [← h11.2.2]
    exact heq
  tfae_have 1 ↔ 4 := hmem_iff x
  tfae_have 2 ↔ 4 := h_sub_iff_val
  tfae_have 2 ↔ 3 := hsub.1
  tfae_have 2 ↔ 5 := h_sub_iff_conj
  tfae_finish

end Theorem12

end Papers.arxiv_2209_04664
