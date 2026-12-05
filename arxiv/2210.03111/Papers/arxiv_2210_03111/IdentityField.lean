module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03111.CommutativityWDVV

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Existence and Uniqueness of the Identity Vector Field

This module formalizes Section 7 of Maali Alkadhem and Misha Feigin,
*Commutativity equations and their trigonometric solutions* (`arXiv:2210.03111v2`), under standard
Lean axioms:

1. Commutativity and associativity of the tangent-space multiplication `tangentMul` induced by a
   prepotential $F$, and equivalence of associativity with $F_i F_j = F_j F_i$.
2. Proposition 7.1: equivalence between $B_{ij} = e(F_{ij}) = \sum_k e^k F_{ijk} = \delta_{ij}$ and
   $e$ being the identity vector field of `tangentMul`.
3. Explicit counterexample $F(x_1, x_2) = \frac{1}{6}(x_1 + i x_2)^3$ on $\mathbb{C}^2$ showing
   that the literal statements of Theorems 7.2 and 7.3 fail when $h = 0$ (no non-degenerate linear
   combination $\sum_k \eta^k F_k$ exists), together with the sharp repaired existence and
   uniqueness theorems restoring the non-degeneracy hypothesis of Section 6.
4. Remarks 7.4 and 7.5: two-dimensional Frobenius manifold examples
   $F(t_1, t_2) = \frac{1}{2} t_1^2 t_2 + f(t_2)$ demonstrating non-necessity of maximal rank of
   $P$ and compatibility of maximal rank with non-semisimple (nilpotent) tangent algebras.

## Main declarations

- `Papers.«arxiv-2210.03111».tangentMul_comm`,
  `Papers.«arxiv-2210.03111».tangentMul_assoc_iff_commutativity`: commutativity and associativity of
  `tangentMul`.
- `Papers.«arxiv-2210.03111».identityBMatrix_eq_one_iff_isIdentityFieldAt`,
  `Papers.«arxiv-2210.03111».directionalSecondPartial_eq_one_iff_isIdentityFieldAt`: Proposition 7.1
  equivalence between $B = I$ and `IsIdentityFieldAt`.
- `Papers.«arxiv-2210.03111».isotropicCubicPrepotential`,
  `Papers.«arxiv-2210.03111».isotropicCubicPrepotential_hypotheses`,
  `Papers.«arxiv-2210.03111».not_exists_isIdentityFieldAt_isotropicCubicPrepotential`,
  `Papers.«arxiv-2210.03111».not_exists_constMetricIdentity_isotropicCubicPrepotential`:
  counterexamples to literal identity-field existence when $h = 0$.
- `Papers.«arxiv-2210.03111».constructedIdentityScalar`,
  `Papers.«arxiv-2210.03111».constructedIdentityField`,
  `Papers.«arxiv-2210.03111».isIdentityFieldAt_constructedIdentityField`,
  `Papers.«arxiv-2210.03111».existsUnique_isIdentityFieldAt`,
  `Papers.«arxiv-2210.03111».existsUnique_constMetric_identityVec`,
  `Papers.«arxiv-2210.03111».repairedIdentityField_nonvacuous`: sharp repaired Theorems 7.2 and 7.3
  with joint non-vacuity witness.
- `Papers.«arxiv-2210.03111».twoDimFrobeniusPrepotential`,
  `Papers.«arxiv-2210.03111».twoDimFrobenius_rank_zero_has_identityField`,
  `Papers.«arxiv-2210.03111».twoDimFrobenius_zero_maxRank_and_nilpotent`: Remarks 7.4 and 7.5.

## Source correspondence

- `\eqref{algebra.1}`, `\eqref{e the unity field}`, `\eqref{B matrix and e. formula}`
  (`main.tex:1995-2017`)
- Proposition 7.1 `\label{B matrix and e.2}` (`main.tex:2021-2057`)
- Theorem 7.2 `\label{generalised Th for FF with e}` (`main.tex:2064-2070`)
- Theorem 7.3 `\label{Theorem of unity field}` (`main.tex:2087-2305`)
- Remarks 7.4–7.5 `\label{twodimrem1}`, `\eqref{prepdim2}` (`main.tex:2307-2369`)
-/

public section

namespace Papers.arxiv_2210_03111

open scoped BigOperators Matrix

noncomputable section

/-! ### Tangent Multiplication and Proposition 7.1 -/

section TangentAlgebraAndProp71

variable {N : ℕ}

/-- Commutativity $u \ast_x v = v \ast_x u$ of the tangent multiplication when $F$ is $C^3$ at
$x$. -/
theorem tangentMul_comm {F : (Fin N → ℂ) → ℂ} {x : Fin N → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (u v : Fin N → ℂ) :
    tangentMul F x u v = tangentMul F x v u := by
  ext k
  rw [tangentMul_apply, tangentMul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [thirdPartial_comm₁₂ hF i j k]
  ring

private lemma tangentMul_left_assoc_sum {F : (Fin N → ℂ) → ℂ} {x : Fin N → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (u v w : Fin N → ℂ) (d : Fin N) :
    tangentMul F x (tangentMul F x v u) w d =
      ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        u a * v b * w c * (thirdDerivMatrix F x a * thirdDerivMatrix F x c) b d := by
  simp only [tangentMul_apply]
  calc ∑ k : Fin N, ∑ c : Fin N,
        (∑ b : Fin N, ∑ a : Fin N, v b * u a * thirdPartial F x b a k) * w c *
          thirdPartial F x k c d
      = ∑ k : Fin N, ∑ c : Fin N, ∑ a : Fin N, ∑ b : Fin N,
          u a * v b * w c * (thirdPartial F x a b k * thirdPartial F x c k d) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [thirdPartial_comm₁₂ hF b a k, thirdPartial_comm₁₂ hF k c d]; ring
    _ = ∑ c : Fin N, ∑ a : Fin N, ∑ b : Fin N, ∑ k : Fin N,
          u a * v b * w c * (thirdPartial F x a b k * thirdPartial F x c k d) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
          u a * v b * w c * (thirdDerivMatrix F x a * thirdDerivMatrix F x c) b d := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [Matrix.mul_apply, thirdDerivMatrix_apply, Finset.mul_sum]

/-- Associativity of the tangent multiplication $\ast_x$ is equivalent to the commutativity
equations $F_i(x) F_j(x) = F_j(x) F_i(x)$ when $F$ is $C^3$ at $x$. -/
theorem tangentMul_assoc_iff_commutativity {F : (Fin N → ℂ) → ℂ} {x : Fin N → ℂ}
    (hF : ContDiffAt ℂ 3 F x) :
    (∀ u v w : Fin N → ℂ,
        tangentMul F x (tangentMul F x u v) w = tangentMul F x u (tangentMul F x v w)) ↔
      SatisfiesCommutativityAt F x := by
  rw [satisfiesCommutativityAt_iff]
  constructor
  · intro hassoc
    refine ⟨hF, fun i j ↦ ?_⟩
    ext b d
    have h1 := congrFun (hassoc (stdBasisVec i) (stdBasisVec b) (stdBasisVec j)) d
    rw [tangentMul_comm hF (stdBasisVec i) (stdBasisVec b),
      tangentMul_comm hF (stdBasisVec i)
        (tangentMul F x (stdBasisVec b) (stdBasisVec j))] at h1
    rw [tangentMul_left_assoc_sum hF, tangentMul_left_assoc_sum hF] at h1
    have hsimp_lhs :
        (∑ a : Fin N, ∑ p : Fin N, ∑ c : Fin N,
          stdBasisVec i a * stdBasisVec b p * stdBasisVec j c *
            (thirdDerivMatrix F x a * thirdDerivMatrix F x c) p d) =
          (thirdDerivMatrix F x i * thirdDerivMatrix F x j) b d := by
      rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [stdBasisVec_apply, ha]) (by simp),
        Finset.sum_eq_single b (fun p _ hp ↦ by simp [stdBasisVec_apply, hp]) (by simp),
        Finset.sum_eq_single j (fun c _ hc ↦ by simp [stdBasisVec_apply, hc]) (by simp)]
      simp [stdBasisVec_apply]
    have hsimp_rhs :
        (∑ a : Fin N, ∑ p : Fin N, ∑ c : Fin N,
          stdBasisVec j a * stdBasisVec b p * stdBasisVec i c *
            (thirdDerivMatrix F x a * thirdDerivMatrix F x c) p d) =
          (thirdDerivMatrix F x j * thirdDerivMatrix F x i) b d := by
      rw [Finset.sum_eq_single j (fun a _ ha ↦ by simp [stdBasisVec_apply, ha]) (by simp),
        Finset.sum_eq_single b (fun p _ hp ↦ by simp [stdBasisVec_apply, hp]) (by simp),
        Finset.sum_eq_single i (fun c _ hc ↦ by simp [stdBasisVec_apply, hc]) (by simp)]
      simp [stdBasisVec_apply]
    rwa [hsimp_lhs, hsimp_rhs] at h1
  · rintro ⟨_, hcomm⟩ u v w
    ext d
    rw [tangentMul_comm hF u v, tangentMul_comm hF u (tangentMul F x v w),
      tangentMul_left_assoc_sum hF u v w d, tangentMul_left_assoc_sum hF w v u d]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hcomm a c]; ring

/-- Relation `\eqref{product w.r.t B}`: $(e(x) \ast_x v)^k = \sum_j B_{jk}(x) v^j$ where
$B = \text{identityBMatrix } F\, e\, x$. -/
theorem tangentMul_eq_identityBMatrix_transpose_mulVec {F : (Fin N → ℂ) → ℂ}
    {e : (Fin N → ℂ) → (Fin N → ℂ)} {x : Fin N → ℂ} (hF : ContDiffAt ℂ 3 F x)
    (v : Fin N → ℂ) :
    tangentMul F x (e x) v = (identityBMatrix F e x)ᵀ.mulVec v := by
  ext k
  simp only [tangentMul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    identityBMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [thirdPartial_comm₁₂ hF i j k, thirdPartial_comm₂₃ hF j i k]; ring

/-- Proposition 7.1 (`\label{B matrix and e.2}`): $B(x) = I_N$ is equivalent to $e$ being the
identity vector field of $\ast_x$ at $x$. -/
theorem identityBMatrix_eq_one_iff_isIdentityFieldAt {F : (Fin N → ℂ) → ℂ}
    {e : (Fin N → ℂ) → (Fin N → ℂ)} {x : Fin N → ℂ} (hF : ContDiffAt ℂ 3 F x) :
    identityBMatrix F e x = 1 ↔ IsIdentityFieldAt F e x := by
  rw [isIdentityFieldAt_iff]
  constructor
  · intro hB v
    rw [tangentMul_eq_identityBMatrix_transpose_mulVec hF v, hB, Matrix.transpose_one,
      Matrix.one_mulVec]
  · intro he
    ext j k
    have hv := congrFun (he (stdBasisVec j)) k
    rw [tangentMul_eq_identityBMatrix_transpose_mulVec hF (stdBasisVec j)] at hv
    simpa [Matrix.mulVec, dotProduct, stdBasisVec_apply, Matrix.one_apply, eq_comm] using hv

/-- Directional-derivative formulation of Proposition 7.1: $(e(F_{ij})(x))_{i,j} = I_N$ is
equivalent to `IsIdentityFieldAt F e x` when $F$ is $C^3$ at $x$. -/
theorem directionalSecondPartial_eq_one_iff_isIdentityFieldAt {F : (Fin N → ℂ) → ℂ}
    {e : (Fin N → ℂ) → (Fin N → ℂ)} {x : Fin N → ℂ} (hF : ContDiffAt ℂ 3 F x) :
    (Matrix.of fun i j ↦ directionalSecondPartial F e x i j) = 1 ↔ IsIdentityFieldAt F e x := by
  have heq : (Matrix.of fun i j ↦ directionalSecondPartial F e x i j) = identityBMatrix F e x := by
    ext i j
    rw [Matrix.of_apply, directionalSecondPartial_eq_sum e hF i j, identityBMatrix_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [thirdPartial_comm₁₃ hF k i j, thirdPartial_comm₁₂ hF j i k]
  rw [heq, identityBMatrix_eq_one_iff_isIdentityFieldAt hF]

/-- Domain version of Proposition 7.1 on $U \subseteq \mathbb{C}^N$. -/
theorem identityBMatrix_eq_one_iff_isIdentityFieldOn {F : (Fin N → ℂ) → ℂ}
    {e : (Fin N → ℂ) → (Fin N → ℂ)} {U : Set (Fin N → ℂ)}
    (hF : ∀ x ∈ U, ContDiffAt ℂ 3 F x) :
    (∀ x ∈ U, identityBMatrix F e x = 1) ↔ IsIdentityFieldOn F e U := by
  rw [isIdentityFieldOn_iff]
  exact ⟨fun h x hx ↦ (identityBMatrix_eq_one_iff_isIdentityFieldAt (hF x hx)).mp (h x hx),
    fun h x hx ↦ (identityBMatrix_eq_one_iff_isIdentityFieldAt (hF x hx)).mpr (h x hx)⟩

end TangentAlgebraAndProp71

/-! ### Helper Calculus for Linear Forms, Invertible Coordinate Changes, and 2D Ranks -/

section LinearChangeCalculus

private lemma iteratedDeriv_three_const_mul_cube (c z : ℂ) :
    iteratedDeriv 3 (fun w : ℂ ↦ c * w ^ 3) z = 6 * c := by
  have hd1 : ∀ w : ℂ, HasDerivAt (fun u : ℂ ↦ c * u ^ 3) (3 * c * w ^ 2) w := fun w ↦ by
    simpa [ show 3 - 1 = 2 from rfl ] using ((hasDerivAt_pow 3 w).const_mul c).congr_deriv (by ring)
  have hd2 : ∀ w : ℂ, HasDerivAt (fun u : ℂ ↦ 3 * c * u ^ 2) (6 * c * w) w := fun w ↦ by
    simpa [ show 2 - 1 = 1 from rfl ] using
      ((hasDerivAt_pow 2 w).const_mul (3 * c)).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun u : ℂ ↦ 6 * c * u) (6 * c) z := by
    simpa using (hasDerivAt_id z).const_mul (6 * c)
  have heq1 : deriv (fun u : ℂ ↦ c * u ^ 3) = fun w ↦ 3 * c * w ^ 2 :=
    funext fun w ↦ (hd1 w).deriv
  have heq2 : deriv (fun w : ℂ ↦ 3 * c * w ^ 2) = fun w ↦ 6 * c * w :=
    funext fun w ↦ (hd2 w).deriv
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, heq1, heq2, hd3.deriv]

private lemma thirdPartial_comp_linearForm {N : ℕ} {g : ℂ → ℂ} (hg : ContDiff ℂ 3 g)
    (L : (Fin N → ℂ) →L[ℂ] ℂ) (x : Fin N → ℂ) (i j k : Fin N) :
    thirdPartial (fun y ↦ g (L y)) x i j k =
      L (stdBasisVec i) * L (stdBasisVec j) * L (stdBasisVec k) * iteratedDeriv 3 g (L x) := by
  have hcomp := L.iteratedFDerivWithin_comp_right hg.contDiffOn
    isOpen_univ.uniqueDiffOn isOpen_univ.uniqueDiffOn (i := 3) (x := x) (Set.mem_univ _) le_rfl
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hcomp
  rw [thirdPartial_def]
  change iteratedFDeriv ℂ 3 (g ∘ L) x ![stdBasisVec i, stdBasisVec j, stdBasisVec k] = _
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_three]
  have h0 : (![stdBasisVec i, stdBasisVec j, stdBasisVec k] : Fin 3 → _) 0 = stdBasisVec i := rfl
  have h1 : (![stdBasisVec i, stdBasisVec j, stdBasisVec k] : Fin 3 → _) 1 = stdBasisVec j := rfl
  have h2 : (![stdBasisVec i, stdBasisVec j, stdBasisVec k] : Fin 3 → _) 2 = stdBasisVec k := rfl
  rw [h0, h1, h2, smul_eq_mul]

private lemma thirdPartial_add {N : ℕ} {F₁ F₂ : (Fin N → ℂ) → ℂ} {x : Fin N → ℂ}
    (h₁ : ContDiffAt ℂ 3 F₁ x) (h₂ : ContDiffAt ℂ 3 F₂ x) (i j k : Fin N) :
    thirdPartial (fun y ↦ F₁ y + F₂ y) x i j k =
      thirdPartial F₁ x i j k + thirdPartial F₂ x i j k := by
  rw [thirdPartial_def, thirdPartial_def, thirdPartial_def]
  have hfn : (fun y ↦ F₁ y + F₂ y) = F₁ + F₂ := rfl
  rw [hfn, iteratedFDeriv_add_apply h₁ h₂, add_apply]

private def matrixMulVecCLE {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hM : IsUnit M.det) :
    (Fin N → ℂ) ≃L[ℂ] (Fin N → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := M.mulVec
      map_add' := Matrix.mulVec_add M
      map_smul' := Matrix.mulVec_smul M
      invFun := M⁻¹.mulVec
      left_inv := fun y ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec] }

/-- Transformation rule `\eqref{3rd derivitives after changing variables v1}` for third-order
partial derivatives under an invertible linear coordinate substitution $x = M y$. -/
theorem thirdPartial_comp_mulVec {N : ℕ} (F : (Fin N → ℂ) → ℂ)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : IsUnit M.det) (y : Fin N → ℂ) (i j k : Fin N) :
    thirdPartial (fun z ↦ F (M.mulVec z)) y i j k =
      ∑ a : Fin N, ∑ b : Fin N, ∑ d : Fin N,
        M a i * M b j * M d k * thirdPartial F (M.mulVec y) a b d := by
  let e := matrixMulVecCLE M hM
  have hcomp : (fun z ↦ F (M.mulVec z)) = F ∘ e := rfl
  rw [thirdPartial_def, hcomp, e.iteratedFDeriv_comp_right F y 3,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have he_vec (r : Fin N) : e (stdBasisVec r) = ∑ a : Fin N, M a r • stdBasisVec a := by
    ext a; change (M.mulVec (stdBasisVec r)) a = _
    simp [Matrix.mulVec, dotProduct, stdBasisVec_apply]
  let T := (iteratedFDeriv ℂ 3 F (M.mulVec y)).toMultilinearMap
  have h0 : (fun s : Fin 3 ↦ (e : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ))
      (![stdBasisVec i, stdBasisVec j, stdBasisVec k] s)) =
      Function.update (Function.update (Function.update (0 : Fin 3 → Fin N → ℂ)
        2 (∑ d, M d k • stdBasisVec d)) 1 (∑ b, M b j • stdBasisVec b))
        0 (∑ a, M a i • stdBasisVec a) := by ext s; fin_cases s <;> simp [he_vec]
  have hT : iteratedFDeriv ℂ 3 F (e y)
      (fun s ↦ (e : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ))
        (![stdBasisVec i, stdBasisVec j, stdBasisVec k] s)) =
      T (Function.update (Function.update (Function.update (0 : Fin 3 → Fin N → ℂ)
        2 (∑ d, M d k • stdBasisVec d)) 1 (∑ b, M b j • stdBasisVec b))
        0 (∑ a, M a i • stdBasisVec a)) := by rw [← h0]; rfl
  rw [hT, T.map_update_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [T.map_update_smul, Function.update_comm (by decide : (1 : Fin 3) ≠ 0),
    T.map_update_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [T.map_update_smul, Function.update_comm (by decide : (2 : Fin 3) ≠ 0),
    Function.update_comm (by decide : (2 : Fin 3) ≠ 1),
    T.map_update_sum, Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [T.map_update_smul]
  have htuple : Function.update (Function.update (Function.update (0 : Fin 3 → Fin N → ℂ)
      0 (stdBasisVec a)) 1 (stdBasisVec b)) 2 (stdBasisVec d) =
      ![stdBasisVec a, stdBasisVec b, stdBasisVec d] := by ext s; fin_cases s <;> rfl
  rw [htuple]
  simp only [T, ContinuousMultilinearMap.coe_coe, smul_eq_mul, thirdPartial_def, RingHom.id_apply]
  ring

/-- Matrix transformation rule $\widetilde{F}_a(y) = \sum_p M_{pa} (M^T F_p(M y) M)$ under an
invertible linear coordinate change $x = M y$. -/
theorem thirdDerivMatrix_comp_mulVec {N : ℕ} (F : (Fin N → ℂ) → ℂ)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : IsUnit M.det) (y : Fin N → ℂ) (a : Fin N) :
    thirdDerivMatrix (fun z ↦ F (M.mulVec z)) y a =
      ∑ p : Fin N, M p a • (Mᵀ * thirdDerivMatrix F (M.mulVec y) p * M) := by
  ext b c
  rw [thirdDerivMatrix_apply, thirdPartial_comp_mulVec F hM y a b c, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, thirdDerivMatrix_apply,
    smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

private lemma rank_fin_one_eq_one_of_ne_zero {m : ℕ} {M : Matrix (Fin 1) (Fin m) ℂ}
    {j : Fin m} (hj : M 0 j ≠ 0) : M.rank = 1 := by
  let v : Fin 1 → ℂ := M.mulVecLin (stdBasisVec j)
  have hv0 : v ≠ 0 := fun h ↦ hj (by
    simpa [v, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stdBasisVec_apply]
      using congrFun h 0)
  have hle : M.rank ≤ 1 := (Submodule.finrank_le _).trans (by simp)
  have hmem : v ∈ LinearMap.range M.mulVecLin :=
    LinearMap.mem_range_self M.mulVecLin (stdBasisVec j)
  have h1 : Module.finrank ℂ (ℂ ∙ v) = 1 := finrank_span_singleton (K := ℂ) hv0
  have h2 : Module.finrank ℂ (ℂ ∙ v) ≤ M.rank :=
    Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem v _).mpr hmem)
  omega

end LinearChangeCalculus

/-! ### Counterexample to Literal Theorems 7.2 and 7.3 When $h = 0$ -/

section IsotropicCubicCounterexample

/-- The isotropic cubic prepotential $F(x_1, x_2) = \frac{1}{6}(x_1 + i x_2)^3$ on $\mathbb{C}^2$,
for which $F_1 F_2 = 0 = F_2 F_1$ and $\mathrm{rank}(P) = 1 = 2 - 1$, yet $h = 0$ so no identity
vector field exists. -/
def isotropicCubicPrepotential (x : Fin 2 → ℂ) : ℂ :=
  (1 / 6 : ℂ) * (x 0 + Complex.I * x 1) ^ 3

@[simp]
theorem isotropicCubicPrepotential_apply (x : Fin 2 → ℂ) :
    isotropicCubicPrepotential x = (1 / 6 : ℂ) * (x 0 + Complex.I * x 1) ^ 3 := by
  rfl

/-- Isotropic directional coefficient $(1, i)_r$ for `isotropicCubicPrepotential`. -/
def isoCoeff (i : Fin 2) : ℂ :=
  if i = 0 then 1 else Complex.I

@[simp]
theorem isoCoeff_zero : isoCoeff 0 = 1 := by simp [isoCoeff]

@[simp]
theorem isoCoeff_one : isoCoeff 1 = Complex.I := by simp [isoCoeff]

/-- Smoothness (`ContDiff ℂ 3`) of `isotropicCubicPrepotential`. -/
theorem contDiff_isotropicCubicPrepotential : ContDiff ℂ 3 isotropicCubicPrepotential := by
  unfold isotropicCubicPrepotential; fun_prop

/-- Explicit third-order partial derivatives of `isotropicCubicPrepotential`. -/
theorem thirdPartial_isotropicCubicPrepotential (x : Fin 2 → ℂ) (i j k : Fin 2) :
    thirdPartial isotropicCubicPrepotential x i j k = isoCoeff i * isoCoeff j * isoCoeff k := by
  let L : (Fin 2 → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) +
      Complex.I • ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)
  have hfn : isotropicCubicPrepotential = fun y ↦ (1 / 6 : ℂ) * (L y) ^ 3 := by
    ext y; simp [L, isotropicCubicPrepotential_apply]
  have hg : ContDiff ℂ 3 (fun z : ℂ ↦ (1 / 6 : ℂ) * z ^ 3) := by fun_prop
  rw [hfn, thirdPartial_comp_linearForm hg L x i j k,
    iteratedDeriv_three_const_mul_cube (1 / 6 : ℂ) (L x)]
  have hL : ∀ r : Fin 2, L (stdBasisVec r) = isoCoeff r := fun r ↦ by
    fin_cases r <;> simp [L, stdBasisVec_apply]
  rw [hL, hL, hL]; ring

/-- Joint verification of all literal hypotheses of Theorems 7.2 and 7.3 for
`isotropicCubicPrepotential` on $\mathbb{C}^2$ (with $g = I_2$ and $\widehat{C} = I_2$). -/
theorem isotropicCubicPrepotential_hypotheses (x : Fin 2 → ℂ) :
    SatisfiesCommutativityAt isotropicCubicPrepotential x ∧
      SatisfiesConstMetricWDVVAt isotropicCubicPrepotential 1 x ∧
      (reducedThirdDerivMatrix isotropicCubicPrepotential x 0).rank = 1 := by
  have hC3 : ContDiffAt ℂ 3 isotropicCubicPrepotential x :=
    contDiff_isotropicCubicPrepotential.contDiffAt
  have hprod0 : ∀ a b : Fin 2,
      thirdDerivMatrix isotropicCubicPrepotential x a *
        thirdDerivMatrix isotropicCubicPrepotential x b = 0 := fun a b ↦ by
    ext p q
    simp only [Matrix.mul_apply, thirdDerivMatrix_apply, thirdPartial_isotropicCubicPrepotential,
      Fin.sum_univ_two, Matrix.zero_apply]
    fin_cases a <;> fin_cases b <;> fin_cases p <;> fin_cases q <;> simp
  refine ⟨(satisfiesCommutativityAt_iff _ _).mpr ⟨hC3, fun i j ↦ by rw [hprod0 i j, hprod0 j i]⟩,
    (satisfiesConstMetricWDVVAt_iff _ _ _).mpr ⟨hC3, fun i j k l ↦ ?_⟩, ?_⟩
  · simp only [thirdPartial_isotropicCubicPrepotential, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
  · refine rank_fin_one_eq_one_of_ne_zero (j := 0) ?_
    rw [reducedThirdDerivMatrix_apply, thirdPartial_isotropicCubicPrepotential]
    simp [Fin.succAbove, Complex.I_ne_zero]

/-- Disproof of the literal statement of Theorem 7.2 (`\label{generalised Th for FF with e}`):
despite satisfying $F_1 F_2 = F_2 F_1$ and $\mathrm{rank}(P) = 1 = 2 - 1$,
`isotropicCubicPrepotential` admits no identity vector field at any point $x \in \mathbb{C}^2$. -/
theorem not_exists_isIdentityFieldAt_isotropicCubicPrepotential (x : Fin 2 → ℂ) :
    ¬ ∃ e : (Fin 2 → ℂ) → (Fin 2 → ℂ), IsIdentityFieldAt isotropicCubicPrepotential e x := by
  rintro ⟨e, he⟩
  have hB := (identityBMatrix_eq_one_iff_isIdentityFieldAt
    contDiff_isotropicCubicPrepotential.contDiffAt).mpr he
  have h00 := congrFun (congrFun hB 0) 0
  have h11 := congrFun (congrFun hB 1) 1
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  simp only [identityBMatrix_apply, thirdPartial_isotropicCubicPrepotential, Fin.sum_univ_two,
    Matrix.one_apply, ↓reduceIte, isoCoeff_zero, isoCoeff_one] at h00 h11
  ring_nf at h00 h11
  simp only [Complex.I_sq, hI3] at h00 h11
  have hsum : (0 : ℂ) = 1 + 1 := by linear_combination h00 + h11
  norm_num at hsum

/-- Disproof of the literal statement of Theorem 7.3 (`\label{Theorem of unity field}`): despite
satisfying constant-metric WDVV for $g = I_2$ ($\widehat{C} = I_2$) and
$\mathrm{rank}(\widetilde{P}) = 1 = 2 - 1$, no vector $e(x) \in \mathbb{C}^2$ satisfies
$\sum_k e^k F_{klm}(x) = g_{lm}$. -/
theorem not_exists_constMetricIdentity_isotropicCubicPrepotential (x : Fin 2 → ℂ) :
    ¬ ∃ eVec : Fin 2 → ℂ, ∀ l m : Fin 2,
      ∑ k : Fin 2, eVec k * thirdPartial isotropicCubicPrepotential x k l m =
        (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ l m := by
  rintro ⟨eVec, he⟩
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have h00 := he 0 0
  have h11 := he 1 1
  rw [h1inv] at h00 h11
  simp only [thirdPartial_isotropicCubicPrepotential, Fin.sum_univ_two,
    Matrix.one_apply, ↓reduceIte, isoCoeff_zero, isoCoeff_one] at h00 h11
  ring_nf at h00 h11
  simp only [Complex.I_sq, hI3] at h00 h11
  have hsum : (0 : ℂ) = 1 + 1 := by linear_combination h00 + h11
  norm_num at hsum

end IsotropicCubicCounterexample

/-! ### Sharp Repaired Theorems 7.2 and 7.3: Existence and Uniqueness of the Identity Field -/

section RepairedExistenceAndUniqueness

variable {n : ℕ}

/-- Scalar $h_i(x) = \sum_k A^k(x) F_{kii}(x)$ in Theorem 7.2
(`\label{generalised Th for FF with e}`, `main.tex:2069`). -/
def constructedIdentityScalar (F : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ)
    (i₀ i : Fin (n + 1)) : ℂ :=
  ∑ k : Fin (n + 1), metricCoeffVec F x i₀ k * thirdPartial F x k i i

@[simp]
theorem constructedIdentityScalar_apply (F : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ)
    (i₀ i : Fin (n + 1)) :
    constructedIdentityScalar F x i₀ i =
      ∑ k : Fin (n + 1), metricCoeffVec F x i₀ k * thirdPartial F x k i i := by
  rfl

/-- Constructed identity vector field $e^k(x) = h(x)^{-1} A^k(x)$ in Theorem 7.2
(`main.tex:2068`). -/
def constructedIdentityField (F : (Fin (n + 1) → ℂ) → ℂ) (i₀ : Fin (n + 1))
    (x : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  (constructedIdentityScalar F x i₀ i₀)⁻¹ • metricCoeffVec F x i₀

@[simp]
theorem constructedIdentityField_apply (F : (Fin (n + 1) → ℂ) → ℂ) (i₀ : Fin (n + 1))
    (x : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    constructedIdentityField F i₀ x k =
      (constructedIdentityScalar F x i₀ i₀)⁻¹ * metricCoeffVec F x i₀ k := by
  rfl

private lemma constructedIdentityScalar_eq_diag {F : (Fin (n + 1) → ℂ) → ℂ}
    {x : Fin (n + 1) → ℂ} (i₀ i : Fin (n + 1)) :
    constructedIdentityScalar F x i₀ i = constructedMetricMatrix F x i₀ i i := by
  simp only [constructedIdentityScalar_apply, constructedMetricMatrix_apply]

/-- Independence of $h_i(x) = \sum_k A^k F_{kii}$ from $i$ and non-vanishing under the assumptions
of Proposition 6.6 / Theorem 6.7. -/
theorem constructedIdentityScalar_eq_and_ne_zero {F : (Fin (n + 1) → ℂ) → ℂ}
    {x : Fin (n + 1) → ℂ} (hcomm : SatisfiesCommutativityAt F x) {i₀ : Fin (n + 1)}
    (hrank : (reducedThirdDerivMatrix F x i₀).rank = n)
    (hnondeg :
      ∃ η : Fin (n + 1) → ℂ, IsUnit (∑ k : Fin (n + 1), η k • thirdDerivMatrix F x k).det)
    (i : Fin (n + 1)) :
    constructedIdentityScalar F x i₀ i = constructedIdentityScalar F x i₀ i₀ ∧
      constructedIdentityScalar F x i₀ i ≠ 0 := by
  have hi := (constructedIdentityScalar_eq_diag i₀ i).trans
    ((constructedMetricMatrix_diag_eq hcomm hrank i i₀).trans
      (constructedIdentityScalar_eq_diag i₀ i₀).symm)
  obtain ⟨h, hh0, hB⟩ := constructedMetricMatrix_eq_smul_one_ne_zero hcomm hrank hnondeg
  have hval : constructedIdentityScalar F x i₀ i₀ = h := by
    rw [constructedIdentityScalar_eq_diag i₀ i₀, hB]
    simp
  exact ⟨hi, by rw [hi, hval]; exact hh0⟩

/-- Uniqueness of solutions $e \in \mathbb{C}^N$ to $\sum_k e^k F_{klm}(x) = M_{lm}$ whenever a
non-degenerate linear combination $G = \sum_m \eta^m F_m(x)$ exists. -/
theorem identityVec_unique_of_nondeg {N : ℕ} {F : (Fin N → ℂ) → ℂ} {x : Fin N → ℂ}
    (hC3 : ContDiffAt ℂ 3 F x)
    (hnondeg : ∃ η : Fin N → ℂ, IsUnit (∑ m : Fin N, η m • thirdDerivMatrix F x m).det)
    {M : Matrix (Fin N) (Fin N) ℂ} {e₁ e₂ : Fin N → ℂ}
    (he₁ : ∀ l m : Fin N, ∑ k : Fin N, e₁ k * thirdPartial F x k l m = M l m)
    (he₂ : ∀ l m : Fin N, ∑ k : Fin N, e₂ k * thirdPartial F x k l m = M l m) :
    e₁ = e₂ := by
  obtain ⟨η, hG⟩ := hnondeg
  let G : Matrix (Fin N) (Fin N) ℂ := ∑ m : Fin N, η m • thirdDerivMatrix F x m
  have hGe : ∀ e : Fin N → ℂ,
      (∀ l m : Fin N, ∑ k : Fin N, e k * thirdPartial F x k l m = M l m) →
        G.mulVec e = fun l ↦ ∑ m : Fin N, η m * M m l := fun e he ↦ by
    ext l
    simp only [G, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      thirdDerivMatrix_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← he m l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [thirdPartial_comm₁₃ hC3 m l k, thirdPartial_comm₂₃ hC3 k l m]; ring
  have heq : G.mulVec e₁ = G.mulVec e₂ := (hGe e₁ he₁).trans (hGe e₂ he₂).symm
  calc e₁ = (G⁻¹ * G).mulVec e₁ := by rw [Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec]
    _ = G⁻¹.mulVec (G.mulVec e₂) := by rw [← Matrix.mulVec_mulVec, heq]
    _ = (G⁻¹ * G).mulVec e₂ := by rw [Matrix.mulVec_mulVec]
    _ = e₂ := by rw [Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec]

/-- Sharp repaired Theorem 7.2 (`\label{generalised Th for FF with e}`, `main.tex:2064-2070`):
under the commutativity equations, $\mathrm{rank}(P) = n$, and existence of a non-degenerate linear
combination $\sum_k \eta^k F_k(x)$, `constructedIdentityField F i₀` is the identity vector field at
$x$, with $e^k(x) = h_i(x)^{-1} A^k(x)$ for every $i$. -/
theorem isIdentityFieldAt_constructedIdentityField {F : (Fin (n + 1) → ℂ) → ℂ}
    {x : Fin (n + 1) → ℂ} (hcomm : SatisfiesCommutativityAt F x) {i₀ : Fin (n + 1)}
    (hrank : (reducedThirdDerivMatrix F x i₀).rank = n)
    (hnondeg :
      ∃ η : Fin (n + 1) → ℂ, IsUnit (∑ k : Fin (n + 1), η k • thirdDerivMatrix F x k).det) :
    IsIdentityFieldAt F (constructedIdentityField F i₀) x ∧
      ∀ i : Fin (n + 1),
        constructedIdentityField F i₀ x =
          (constructedIdentityScalar F x i₀ i)⁻¹ • metricCoeffVec F x i₀ := by
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, _⟩
  obtain ⟨h, hh0, hB⟩ := constructedMetricMatrix_eq_smul_one_ne_zero hcomm hrank hnondeg
  have hscal_eq : constructedIdentityScalar F x i₀ i₀ = h := by
    rw [constructedIdentityScalar_eq_diag i₀ i₀, hB]; simp
  refine ⟨(identityBMatrix_eq_one_iff_isIdentityFieldAt hC3).mp ?_, fun i ↦ ?_⟩
  · ext p q
    have hBpq := congrFun (congrFun hB p) q
    rw [constructedMetricMatrix_apply, Matrix.smul_apply, smul_eq_mul] at hBpq
    rw [identityBMatrix_apply]
    calc ∑ k : Fin (n + 1),
          constructedIdentityField F i₀ x k * thirdPartial F x p q k
        = h⁻¹ * ∑ k : Fin (n + 1), metricCoeffVec F x i₀ k * thirdPartial F x k p q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [constructedIdentityField_apply, hscal_eq, thirdPartial_comm₁₃ hC3 p q k,
            thirdPartial_comm₂₃ hC3 k q p]
          ring
      _ = h⁻¹ * (h * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) p q) := by rw [hBpq]
      _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) p q := by
          rw [← mul_assoc, inv_mul_cancel₀ hh0, one_mul]
  · rw [(constructedIdentityScalar_eq_and_ne_zero hcomm hrank hnondeg i).1]; rfl

/-- Pointwise existence and uniqueness for repaired Theorem 7.2. -/
theorem existsUnique_isIdentityFieldAt {F : (Fin (n + 1) → ℂ) → ℂ}
    {x : Fin (n + 1) → ℂ} (hcomm : SatisfiesCommutativityAt F x) {i₀ : Fin (n + 1)}
    (hrank : (reducedThirdDerivMatrix F x i₀).rank = n)
    (hnondeg :
      ∃ η : Fin (n + 1) → ℂ, IsUnit (∑ k : Fin (n + 1), η k • thirdDerivMatrix F x k).det) :
    ∃! eVec : Fin (n + 1) → ℂ, ∀ v : Fin (n + 1) → ℂ, tangentMul F x eVec v = v := by
  rcases (satisfiesCommutativityAt_iff F x).mp hcomm with ⟨hC3, _⟩
  refine ⟨constructedIdentityField F i₀ x,
    (isIdentityFieldAt_iff F (constructedIdentityField F i₀) x).mp
      (isIdentityFieldAt_constructedIdentityField hcomm hrank hnondeg).1, fun eVec he ↦ ?_⟩
  have h1 := (identityBMatrix_eq_one_iff_isIdentityFieldAt hC3).mpr
    ((isIdentityFieldAt_iff F (fun _ ↦ eVec) x).mpr he)
  have h2 := (identityBMatrix_eq_one_iff_isIdentityFieldAt hC3).mpr
    (isIdentityFieldAt_constructedIdentityField hcomm hrank hnondeg).1
  refine identityVec_unique_of_nondeg hC3 hnondeg (M := 1) (fun l m ↦ ?_) (fun l m ↦ ?_)
  · simpa [identityBMatrix_apply, thirdPartial_comm₁₃ hC3, thirdPartial_comm₁₂ hC3] using
      congrFun (congrFun h1 l) m
  · simpa [identityBMatrix_apply, thirdPartial_comm₁₃ hC3, thirdPartial_comm₁₂ hC3] using
      congrFun (congrFun h2 l) m

/-- Matrix form of `SatisfiesConstMetricWDVVAt`: $F_i(x) g F_k(x) = F_k(x) g F_i(x)$ when $F$ is
$C^3$ at $x$. -/
theorem satisfiesConstMetricWDVVAt_iff_matrix {N : ℕ} {F : (Fin N → ℂ) → ℂ}
    {g : Matrix (Fin N) (Fin N) ℂ} {x : Fin N → ℂ} :
    SatisfiesConstMetricWDVVAt F g x ↔
      ContDiffAt ℂ 3 F x ∧
        ∀ i k : Fin N,
          thirdDerivMatrix F x i * g * thirdDerivMatrix F x k =
            thirdDerivMatrix F x k * g * thirdDerivMatrix F x i := by
  rw [satisfiesConstMetricWDVVAt_iff]
  refine and_congr_right fun hC3 ↦ ?_
  have hentry (i k j l : Fin N) :
      (thirdDerivMatrix F x i * g * thirdDerivMatrix F x k) j l =
        ∑ α : Fin N, ∑ β : Fin N, thirdPartial F x i j α * g α β * thirdPartial F x β k l := by
    simp only [Matrix.mul_apply, thirdDerivMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [thirdPartial_comm₁₂ hC3 β k l]
  constructor
  · intro h i k; ext j l; rw [hentry i k j l, hentry k i j l]; exact h i j k l
  · intro h i j k l; rw [← hentry i k j l, ← hentry k i j l, h i k]

/-- Reduction of constant-metric WDVV equations `\eqref{wdvv with const g}` to standard
commutativity $\widetilde{F}_a(y) \widetilde{F}_b(y) = \widetilde{F}_b(y) \widetilde{F}_a(y)$
under $y = \widehat{C} x$ where $\widehat{C} g \widehat{C}^T = I_N$ (`main.tex:2226-2273`). -/
theorem satisfiesCommutativityAt_of_constMetricWDVV {N : ℕ} {F : (Fin N → ℂ) → ℂ}
    {g C_hat : Matrix (Fin N) (Fin N) ℂ} {x : Fin N → ℂ}
    (hwdvv : SatisfiesConstMetricWDVVAt F g x)
    (hCg : C_hat * g * C_hatᵀ = 1) :
    SatisfiesCommutativityAt (fun y ↦ F (C_hat⁻¹.mulVec y)) (C_hat.mulVec x) := by
  rcases satisfiesConstMetricWDVVAt_iff_matrix.mp hwdvv with ⟨hC3, hFgF⟩
  have hChat : IsUnit C_hat.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have hd := congrArg Matrix.det hCg
    simp [Matrix.det_mul, Matrix.det_transpose, h0] at hd
  let M := C_hat⁻¹
  have hM : IsUnit M.det := Matrix.isUnit_nonsing_inv_det C_hat hChat
  have hx_inv : M.mulVec (C_hat.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C_hat hChat, Matrix.one_mulVec]
  have hMMt : M * Mᵀ = g := by
    calc M * Mᵀ = M * (C_hat * g * C_hatᵀ) * Mᵀ := by rw [hCg, Matrix.mul_one]
      _ = (M * C_hat) * g * (M * C_hat)ᵀ := by simp only [Matrix.mul_assoc, Matrix.transpose_mul]
      _ = g := by
        rw [Matrix.nonsing_inv_mul C_hat hChat, Matrix.one_mul, Matrix.transpose_one,
          Matrix.mul_one]
  let e := matrixMulVecCLE M hM
  have hC3_tilde : ContDiffAt ℂ 3 (fun y ↦ F (M.mulVec y)) (C_hat.mulVec x) := by
    have heq : (fun y ↦ F (M.mulVec y)) = F ∘ e := rfl
    have hex : e (C_hat.mulVec x) = x := hx_inv
    rw [heq]; exact (hex ▸ hC3).comp (C_hat.mulVec x) e.contDiff.contDiffAt
  refine (satisfiesCommutativityAt_iff _ _).mpr ⟨hC3_tilde, fun a b ↦ ?_⟩
  rw [thirdDerivMatrix_comp_mulVec F hM (C_hat.mulVec x) a,
    thirdDerivMatrix_comp_mulVec F hM (C_hat.mulVec x) b, hx_inv]
  have hterm (p q : Fin N) :
      (Mᵀ * thirdDerivMatrix F x p * M) * (Mᵀ * thirdDerivMatrix F x q * M) =
        Mᵀ * (thirdDerivMatrix F x p * g * thirdDerivMatrix F x q) * M := by
    calc (Mᵀ * thirdDerivMatrix F x p * M) * (Mᵀ * thirdDerivMatrix F x q * M)
        = Mᵀ * thirdDerivMatrix F x p * (M * Mᵀ) * thirdDerivMatrix F x q * M := by
          simp only [Matrix.mul_assoc]
      _ = Mᵀ * (thirdDerivMatrix F x p * g * thirdDerivMatrix F x q) * M := by
          rw [hMMt]; simp only [Matrix.mul_assoc]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by
    rw [mul_comm (M p a) (M q b), hFgF p q]

/-- Constructed constant-metric identity vector field
$e(x) = \widehat{C}^{-1} e_{\widetilde{F}}(\widehat{C} x)$ for Theorem 7.3. -/
def constructedConstMetricIdentityField (F : (Fin (n + 1) → ℂ) → ℂ)
    (C_hat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i₀ : Fin (n + 1))
    (x : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  C_hat⁻¹.mulVec
    (constructedIdentityField (fun y ↦ F (C_hat⁻¹.mulVec y)) i₀ (C_hat.mulVec x))

/-- Sharp repaired Theorem 7.3 (`\label{Theorem of unity field}`, `main.tex:2087-2305`): if $F$
satisfies constant-metric WDVV `\eqref{wdvv with const g}` for a symmetric invertible matrix $g$,
$\widehat{C} g \widehat{C}^T = I_{n+1}$, $\widetilde{F}(y) = F(\widehat{C}^{-1} y)$ has
$\mathrm{rank}(\widetilde{P}_{i_0}(y)) = n$ at $y = \widehat{C} x$, and a non-degenerate linear
combination $\sum_k \eta^k F_k(x)$ exists, then `constructedConstMetricIdentityField F C_hat i₀ x`
is the unique vector $e(x) \in \mathbb{C}^{n+1}$ satisfying $\sum_k e^k(x) F_{klm}(x) = g_{lm}$
(where $(g_{lm}) = g^{-1}$). -/
theorem constructedConstMetricIdentityField_spec {F : (Fin (n + 1) → ℂ) → ℂ}
    {g C_hat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {x : Fin (n + 1) → ℂ}
    (hg_symm : g.IsSymm) (hg_det : IsUnit g.det)
    (hwdvv : SatisfiesConstMetricWDVVAt F g x)
    (hCg : C_hat * g * C_hatᵀ = 1)
    {i₀ : Fin (n + 1)}
    (hrank :
      (reducedThirdDerivMatrix (fun y ↦ F (C_hat⁻¹.mulVec y)) (C_hat.mulVec x) i₀).rank = n)
    (hnondeg :
      ∃ η : Fin (n + 1) → ℂ, IsUnit (∑ k : Fin (n + 1), η k • thirdDerivMatrix F x k).det) :
    g⁻¹.IsSymm ∧
      (∀ l m : Fin (n + 1),
        ∑ k : Fin (n + 1),
          constructedConstMetricIdentityField F C_hat i₀ x k * thirdPartial F x k l m =
          g⁻¹ l m) ∧
      ∀ e' : Fin (n + 1) → ℂ,
        (∀ l m : Fin (n + 1), ∑ k : Fin (n + 1), e' k * thirdPartial F x k l m = g⁻¹ l m) →
          e' = constructedConstMetricIdentityField F C_hat i₀ x := by
  rcases (satisfiesConstMetricWDVVAt_iff F g x).mp hwdvv with ⟨hC3, _⟩
  have hChat : IsUnit C_hat.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have hd := congrArg Matrix.det hCg
    simp [Matrix.det_mul, Matrix.det_transpose, h0] at hd
  let M := C_hat⁻¹
  have hM : IsUnit M.det := Matrix.isUnit_nonsing_inv_det C_hat hChat
  let y := C_hat.mulVec x
  let F_tilde : (Fin (n + 1) → ℂ) → ℂ := fun z ↦ F (M.mulVec z)
  have hx_inv : M.mulVec y = x := by
    dsimp only [M, y]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C_hat hChat, Matrix.one_mulVec]
  have hMMt : M * Mᵀ = g := by
    calc M * Mᵀ = M * (C_hat * g * C_hatᵀ) * Mᵀ := by rw [hCg, Matrix.mul_one]
      _ = (M * C_hat) * g * (M * C_hat)ᵀ := by simp only [Matrix.mul_assoc, Matrix.transpose_mul]
      _ = g := by
        rw [Matrix.nonsing_inv_mul C_hat hChat, Matrix.one_mul, Matrix.transpose_one,
          Matrix.mul_one]
  have hginv_eq : g⁻¹ = C_hatᵀ * C_hat := by
    apply Matrix.inv_eq_right_inv
    calc g * (C_hatᵀ * C_hat) = M * Mᵀ * C_hatᵀ * C_hat := by
          rw [← hMMt]; simp only [Matrix.mul_assoc]
      _ = M * (C_hat * M)ᵀ * C_hat := by simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv C_hat hChat, Matrix.transpose_one, Matrix.mul_one,
          Matrix.nonsing_inv_mul C_hat hChat]
  have hginv_symm : g⁻¹.IsSymm := by
    have _ := hg_det
    have _ := hg_symm
    change (g⁻¹)ᵀ = g⁻¹
    rw [hginv_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcomm_tilde : SatisfiesCommutativityAt F_tilde y :=
    satisfiesCommutativityAt_of_constMetricWDVV hwdvv hCg
  have hnondeg_tilde : ∃ η_t : Fin (n + 1) → ℂ,
      IsUnit (∑ a : Fin (n + 1), η_t a • thirdDerivMatrix F_tilde y a).det := by
    obtain ⟨η, hη⟩ := hnondeg
    refine ⟨C_hat.mulVec η, ?_⟩
    have hsum_eq : ∑ a : Fin (n + 1), (C_hat.mulVec η) a • thirdDerivMatrix F_tilde y a =
        Mᵀ * (∑ p : Fin (n + 1), η p • thirdDerivMatrix F x p) * M := by
      dsimp only [F_tilde]
      simp_rw [thirdDerivMatrix_comp_mulVec F hM y, hx_inv, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_smul]
      congr 1
      have hMv : (M.mulVec (C_hat.mulVec η)) p = η p := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C_hat hChat, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hMv
    rw [hsum_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hM.mul hη).mul hM
  have hC3_tilde := ((satisfiesCommutativityAt_iff F_tilde y).mp hcomm_tilde).1
  have he_tilde := (identityBMatrix_eq_one_iff_isIdentityFieldAt hC3_tilde).mpr
    (isIdentityFieldAt_constructedIdentityField hcomm_tilde hrank hnondeg_tilde).1
  let e_y := constructedIdentityField F_tilde i₀ y
  let e_x := constructedConstMetricIdentityField F C_hat i₀ x
  have hF_from_tilde : F = fun z ↦ F_tilde (C_hat.mulVec z) := by
    ext z; dsimp only [F_tilde, M]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C_hat hChat, Matrix.one_mulVec]
  have hexists : ∀ l m : Fin (n + 1),
      ∑ k : Fin (n + 1), e_x k * thirdPartial F x k l m = g⁻¹ l m := fun l m ↦ by
    have hF_part : ∀ k : Fin (n + 1), thirdPartial F x k l m =
        ∑ j : Fin (n + 1), ∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
          C_hat j k * C_hat α l * C_hat β m * thirdPartial F_tilde y j α β := fun k ↦ by
      conv_lhs => rw [hF_from_tilde]
      exact thirdPartial_comp_mulVec F_tilde hChat x k l m
    simp_rw [hF_part, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hMey : ∀ j : Fin (n + 1), ∑ k : Fin (n + 1), e_x k * C_hat j k = e_y j := fun j ↦ by
      have h1 : (C_hat.mulVec e_x) j = e_y j := by
        dsimp only [e_x, constructedConstMetricIdentityField]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C_hat hChat, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h1
    have hstep1 : (∑ j : Fin (n + 1), ∑ k : Fin (n + 1), ∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
          e_x k * (C_hat j k * C_hat α l * C_hat β m * thirdPartial F_tilde y j α β)) =
        ∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
          C_hat α l * C_hat β m *
            (∑ j : Fin (n + 1), e_y j * thirdPartial F_tilde y α β j) := by
      have hj : ∀ j : Fin (n + 1),
          (∑ k : Fin (n + 1), ∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
              e_x k * (C_hat j k * C_hat α l * C_hat β m * thirdPartial F_tilde y j α β)) =
            ∑ α : Fin (n + 1), ∑ β : Fin (n + 1),
              C_hat α l * C_hat β m * (e_y j * thirdPartial F_tilde y α β j) := fun j ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [← hMey j, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [thirdPartial_comm₁₃ hC3_tilde j α β, thirdPartial_comm₁₂ hC3_tilde β α j]; ring
      simp_rw [hj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hstep1]
    have hB_tilde : ∀ α β : Fin (n + 1),
        ∑ j : Fin (n + 1), e_y j * thirdPartial F_tilde y α β j =
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) α β := fun α β ↦ by
      simpa only [identityBMatrix_apply] using congrFun (congrFun he_tilde α) β
    simp only [hB_tilde, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    simp [hginv_eq, Matrix.mul_apply, Matrix.transpose_apply]
  exact ⟨hginv_symm, hexists,
    fun e' he' ↦ identityVec_unique_of_nondeg hC3 hnondeg he' hexists⟩

/-- Existential-uniqueness corollary of `constructedConstMetricIdentityField_spec` (repaired
Theorem 7.3). -/
theorem existsUnique_constMetric_identityVec {F : (Fin (n + 1) → ℂ) → ℂ}
    {g C_hat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {x : Fin (n + 1) → ℂ}
    (hg_symm : g.IsSymm) (hg_det : IsUnit g.det)
    (hwdvv : SatisfiesConstMetricWDVVAt F g x)
    (hCg : C_hat * g * C_hatᵀ = 1)
    {i₀ : Fin (n + 1)}
    (hrank :
      (reducedThirdDerivMatrix (fun y ↦ F (C_hat⁻¹.mulVec y)) (C_hat.mulVec x) i₀).rank = n)
    (hnondeg :
      ∃ η : Fin (n + 1) → ℂ, IsUnit (∑ k : Fin (n + 1), η k • thirdDerivMatrix F x k).det) :
    g⁻¹.IsSymm ∧
      ∃! eVec : Fin (n + 1) → ℂ, ∀ l m : Fin (n + 1),
        ∑ k : Fin (n + 1), eVec k * thirdPartial F x k l m = g⁻¹ l m := by
  obtain ⟨hsymm, hex, huniq⟩ :=
    constructedConstMetricIdentityField_spec hg_symm hg_det hwdvv hCg hrank hnondeg
  exact ⟨hsymm, constructedConstMetricIdentityField F C_hat i₀ x, hex, huniq⟩

/-- Domain directional-derivative version of repaired Theorem 7.3: unique vector field $e$ on $U$
satisfying $e(F_{lm})(x) = g_{lm}$. -/
theorem directionalSecondPartial_constMetric_identityField {F : (Fin (n + 1) → ℂ) → ℂ}
    {g C_hat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {U : Set (Fin (n + 1) → ℂ)}
    (hg_symm : g.IsSymm) (hg_det : IsUnit g.det)
    (hwdvv : SatisfiesConstMetricWDVVOn F g U)
    (hCg : C_hat * g * C_hatᵀ = 1)
    {i₀ : Fin (n + 1)}
    (hrank : ∀ x ∈ U,
      (reducedThirdDerivMatrix (fun y ↦ F (C_hat⁻¹.mulVec y)) (C_hat.mulVec x) i₀).rank = n)
    (hnondeg : ∀ x ∈ U,
      ∃ η : Fin (n + 1) → ℂ, IsUnit (∑ k : Fin (n + 1), η k • thirdDerivMatrix F x k).det) :
    ∃ e : (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℂ),
      (∀ x ∈ U, ∀ l m : Fin (n + 1), directionalSecondPartial F e x l m = g⁻¹ l m) ∧
      ∀ e' : (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℂ),
        (∀ x ∈ U, ∀ l m : Fin (n + 1), directionalSecondPartial F e' x l m = g⁻¹ l m) →
          ∀ x ∈ U, e' x = e x := by
  refine ⟨constructedConstMetricIdentityField F C_hat i₀, fun x hx l m ↦ ?_,
    fun e' he' x hx ↦ ?_⟩
  · have hwx := (satisfiesConstMetricWDVVOn_iff F g U).mp hwdvv x hx
    have hC3 := ((satisfiesConstMetricWDVVAt_iff F g x).mp hwx).1
    rw [directionalSecondPartial_eq_sum _ hC3 l m]
    exact (constructedConstMetricIdentityField_spec hg_symm hg_det hwx hCg
      (hrank x hx) (hnondeg x hx)).2.1 l m
  · have hwx := (satisfiesConstMetricWDVVOn_iff F g U).mp hwdvv x hx
    have hC3 := ((satisfiesConstMetricWDVVAt_iff F g x).mp hwx).1
    refine (constructedConstMetricIdentityField_spec hg_symm hg_det hwx hCg
      (hrank x hx) (hnondeg x hx)).2.2 (e' x) fun l m ↦ ?_
    rw [← directionalSecondPartial_eq_sum e' hC3 l m]
    exact he' x hx l m

end RepairedExistenceAndUniqueness

/-! ### Remarks 7.4 and 7.5: Two-Dimensional Frobenius Manifold Examples -/

section TwoDimFrobeniusExamples

/-- Two-dimensional Frobenius manifold prepotential
$F(t^1, t^2) = \frac{1}{2}(t^1)^2 t^2 + f(t^2)$ (`\eqref{prepdim2}`, `main.tex:2312`). -/
def twoDimFrobeniusPrepotential (f : ℂ → ℂ) (t : Fin 2 → ℂ) : ℂ :=
  (1 / 2 : ℂ) * (t 0) ^ 2 * t 1 + f (t 1)

@[simp]
theorem twoDimFrobeniusPrepotential_apply (f : ℂ → ℂ) (t : Fin 2 → ℂ) :
    twoDimFrobeniusPrepotential f t = (1 / 2 : ℂ) * (t 0) ^ 2 * t 1 + f (t 1) := by
  rfl

/-- Constant antidiagonal metric $G = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ in Remark 7.4
(`main.tex:2319-2324`). -/
def twoDimFrobeniusMetric : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Coordinate change matrix $C = \begin{pmatrix} -i/2 & 1/2 \\ i & 1 \end{pmatrix}$ in Remark 7.4
(`main.tex:2330-2334`). -/
def twoDimFrobeniusC : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(Complex.I / 2), (1 / 2 : ℂ); Complex.I, 1]

/-- Inverse coordinate change matrix
$\widehat{C} = \begin{pmatrix} i & -i/2 \\ 1 & 1/2 \end{pmatrix}$ in Remark 7.4
(`main.tex:2335-2339`). -/
def twoDimFrobeniusCHat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, -(Complex.I / 2); 1, (1 / 2 : ℂ)]

/-- Smoothness (`ContDiff ℂ 3`) of `twoDimFrobeniusPrepotential f` when $f$ is $C^3$. -/
theorem contDiff_twoDimFrobeniusPrepotential {f : ℂ → ℂ} (hf : ContDiff ℂ 3 f) :
    ContDiff ℂ 3 (twoDimFrobeniusPrepotential f) := by
  have h1 : ContDiff ℂ 3 (fun t : Fin 2 → ℂ ↦ (1 / 2 : ℂ) * (t 0) ^ 2 * t 1) := by fun_prop
  have h2 : ContDiff ℂ 3 (fun t : Fin 2 → ℂ ↦ f (t 1)) :=
    hf.comp (by fun_prop : ContDiff ℂ 3 fun t : Fin 2 → ℂ ↦ t 1)
  exact h1.add h2

/-- Explicit third-order partial derivatives of `twoDimFrobeniusPrepotential f`. -/
theorem thirdPartial_twoDimFrobeniusPrepotential {f : ℂ → ℂ} (hf : ContDiff ℂ 3 f)
    (t : Fin 2 → ℂ) (i j k : Fin 2) :
    thirdPartial (twoDimFrobeniusPrepotential f) t i j k =
      if i = 1 ∧ j = 1 ∧ k = 1 then iteratedDeriv 3 f (t 1)
      else if (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 0)
      then 1 else 0 := by
  let L0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)
  let L1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)
  let Lp : (Fin 2 → ℂ) →L[ℂ] ℂ := L0 + L1
  let Lm : (Fin 2 → ℂ) →L[ℂ] ℂ := L0 - L1
  let g1 : ℂ → ℂ := fun z ↦ (1 / 12 : ℂ) * z ^ 3
  let g2 : ℂ → ℂ := fun z ↦ -(1 / 12 : ℂ) * z ^ 3
  let g3 : ℂ → ℂ := fun z ↦ -(1 / 6 : ℂ) * z ^ 3
  have hpol : twoDimFrobeniusPrepotential f =
      fun y ↦ ((g1 (Lp y) + g2 (Lm y)) + g3 (L1 y)) + f (L1 y) := by
    ext y
    change (1 / 2 : ℂ) * (y 0) ^ 2 * y 1 + f (y 1) =
      (((1 / 12 : ℂ) * (y 0 + y 1) ^ 3 + -(1 / 12 : ℂ) * (y 0 - y 1) ^ 3) +
        -(1 / 6 : ℂ) * (y 1) ^ 3) + f (y 1)
    ring
  have hg1 : ContDiff ℂ 3 g1 := by unfold g1; fun_prop
  have hg2 : ContDiff ℂ 3 g2 := by unfold g2; fun_prop
  have hg3 : ContDiff ℂ 3 g3 := by unfold g3; fun_prop
  have hc1 : ContDiffAt ℂ 3 (fun y ↦ g1 (Lp y)) t := (hg1.comp Lp.contDiff).contDiffAt
  have hc2 : ContDiffAt ℂ 3 (fun y ↦ g2 (Lm y)) t := (hg2.comp Lm.contDiff).contDiffAt
  have hc3 : ContDiffAt ℂ 3 (fun y ↦ g3 (L1 y)) t := (hg3.comp L1.contDiff).contDiffAt
  have hcf : ContDiffAt ℂ 3 (fun y ↦ f (L1 y)) t := (hf.comp L1.contDiff).contDiffAt
  rw [hpol, thirdPartial_add ((hc1.add hc2).add hc3) hcf,
    thirdPartial_add (hc1.add hc2) hc3, thirdPartial_add hc1 hc2,
    thirdPartial_comp_linearForm hg1 Lp t i j k,
    thirdPartial_comp_linearForm hg2 Lm t i j k,
    thirdPartial_comp_linearForm hg3 L1 t i j k,
    thirdPartial_comp_linearForm hf L1 t i j k,
    iteratedDeriv_three_const_mul_cube (1 / 12 : ℂ),
    iteratedDeriv_three_const_mul_cube (-(1 / 12 : ℂ)),
    iteratedDeriv_three_const_mul_cube (-(1 / 6 : ℂ))]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Lp, Lm, L0, L1, stdBasisVec_apply] <;> ring

/-- Joint non-vacuity witness for repaired Theorems 7.2 and 7.3 on $\mathbb{C}^2$:
$F(x_1, x_2) = \frac{1}{2} x_1^2 x_2 + \frac{1}{6} x_2^3$ satisfies $F_1 F_2 = F_2 F_1$,
constant-metric WDVV for $g = I_2$ ($\widehat{C} = I_2$), $\mathrm{rank}(P) = 1 = 2 - 1$, and
invertibility of a linear combination of $F_k$. -/
theorem repairedIdentityField_nonvacuous :
    let F := twoDimFrobeniusPrepotential (fun z : ℂ ↦ (1 / 6 : ℂ) * z ^ 3)
    SatisfiesCommutativityAt F 0 ∧
      SatisfiesConstMetricWDVVAt F 1 0 ∧
      (reducedThirdDerivMatrix F 0 0).rank = 1 ∧
      ∃ η : Fin 2 → ℂ, IsUnit (∑ k : Fin 2, η k • thirdDerivMatrix F 0 k).det := by
  intro F
  have hf : ContDiff ℂ 3 (fun z : ℂ ↦ (1 / 6 : ℂ) * z ^ 3) := by fun_prop
  have hC3 : ContDiffAt ℂ 3 F 0 := (contDiff_twoDimFrobeniusPrepotential hf).contDiffAt
  have hd3 : ∀ z : ℂ, iteratedDeriv 3 (fun w : ℂ ↦ (1 / 6 : ℂ) * w ^ 3) z = 1 := fun z ↦ by
    rw [iteratedDeriv_three_const_mul_cube]; norm_num
  have hF1 : thirdDerivMatrix F 0 1 = 1 := by
    ext p q
    rw [thirdDerivMatrix_apply, thirdPartial_twoDimFrobeniusPrepotential hf, hd3]
    fin_cases p <;> fin_cases q <;> simp
  have hcomm_eq : ∀ i j : Fin 2,
      thirdDerivMatrix F 0 i * thirdDerivMatrix F 0 j =
        thirdDerivMatrix F 0 j * thirdDerivMatrix F 0 i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hF1]
  have hcomm : SatisfiesCommutativityAt F 0 :=
    (satisfiesCommutativityAt_iff F 0).mpr ⟨hC3, hcomm_eq⟩
  have hwdvv : SatisfiesConstMetricWDVVAt F 1 0 := by
    rw [satisfiesConstMetricWDVVAt_iff_matrix]
    refine ⟨hC3, fun i k ↦ ?_⟩
    simp only [Matrix.mul_one]; exact hcomm_eq i k
  have hrank : (reducedThirdDerivMatrix F 0 0).rank = 1 := by
    refine rank_fin_one_eq_one_of_ne_zero (j := 0) ?_
    rw [reducedThirdDerivMatrix_apply, thirdPartial_twoDimFrobeniusPrepotential hf]
    simp [Fin.succAbove]
  refine ⟨hcomm, hwdvv, hrank, ![0, 1], ?_⟩
  rw [Fin.sum_univ_two]
  simp [hF1]

/-- Matrix identities for $G$, $C$, and $\widehat{C}$ in Remark 7.4 (`main.tex:2319-2349`). -/
theorem twoDimFrobenius_matrix_identities :
    twoDimFrobeniusMetric.IsSymm ∧
      twoDimFrobeniusMetric * twoDimFrobeniusMetric = 1 ∧
      twoDimFrobeniusC * twoDimFrobeniusCHat = 1 ∧
      twoDimFrobeniusCHat * twoDimFrobeniusC = 1 ∧
      twoDimFrobeniusCHat * twoDimFrobeniusMetric * twoDimFrobeniusCHatᵀ = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [twoDimFrobeniusMetric]
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, twoDimFrobeniusMetric]
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> (
      dsimp [twoDimFrobeniusC, twoDimFrobeniusCHat]
      ring_nf; rw [Complex.I_sq]; ring)
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> (
      dsimp [twoDimFrobeniusC, twoDimFrobeniusCHat]
      ring_nf)
    rw [Complex.I_sq]; ring
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> (
      dsimp [twoDimFrobeniusCHat, twoDimFrobeniusMetric]
      ring_nf)
    rw [Complex.I_sq]; ring

/-- Transformed third-order derivatives $\widetilde{F}_{112} = \frac{1}{4} - f'''(i x^1 + x^2)$,
$\widetilde{F}_{122} = -\frac{i}{4} + i f'''(i x^1 + x^2)$, commutativity, and identity field
$e = i \partial_{x^1} + \partial_{x^2}$ in Remark 7.4 (`main.tex:2351-2365`). -/
theorem twoDimFrobenius_transformed_identities {f : ℂ → ℂ} (hf : ContDiff ℂ 3 f)
    (x : Fin 2 → ℂ) :
    let F_tilde := fun y ↦ twoDimFrobeniusPrepotential f (twoDimFrobeniusC.mulVec y)
    thirdPartial F_tilde x 0 0 1 =
        (1 / 4 : ℂ) - iteratedDeriv 3 f (Complex.I * x 0 + x 1) ∧
      thirdPartial F_tilde x 0 1 1 =
        -(Complex.I / 4) + Complex.I * iteratedDeriv 3 f (Complex.I * x 0 + x 1) ∧
      SatisfiesCommutativityAt F_tilde x ∧
      IsIdentityFieldAt F_tilde (fun _ ↦ ![Complex.I, 1]) x := by
  intro F_tilde
  obtain ⟨_, _, hCC, hChatC, hCg⟩ := twoDimFrobenius_matrix_identities
  have hC_det : IsUnit twoDimFrobeniusC.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have hd := congrArg Matrix.det hCC; simp [Matrix.det_mul, h0] at hd
  have hC_eq_inv : twoDimFrobeniusC = twoDimFrobeniusCHat⁻¹ :=
    (Matrix.inv_eq_left_inv hCC).symm
  have ht1 : (twoDimFrobeniusC.mulVec x) 1 = Complex.I * x 0 + x 1 := by
    simp [twoDimFrobeniusC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpart001 : thirdPartial F_tilde x 0 0 1 =
      (1 / 4 : ℂ) - iteratedDeriv 3 f (Complex.I * x 0 + x 1) := by
    rw [thirdPartial_comp_mulVec _ hC_det x 0 0 1]
    simp only [Fin.sum_univ_two, thirdPartial_twoDimFrobeniusPrepotential hf, ht1]
    simp only [twoDimFrobeniusC, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      one_ne_zero, zero_ne_one, and_self, and_false, false_and, or_self, or_false, false_or,
      ↓reduceIte]
    ring_nf; rw [Complex.I_sq]; ring
  have hpart011 : thirdPartial F_tilde x 0 1 1 =
      -(Complex.I / 4) + Complex.I * iteratedDeriv 3 f (Complex.I * x 0 + x 1) := by
    rw [thirdPartial_comp_mulVec _ hC_det x 0 1 1]
    simp only [Fin.sum_univ_two, thirdPartial_twoDimFrobeniusPrepotential hf, ht1]
    simp only [twoDimFrobeniusC, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      one_ne_zero, zero_ne_one, and_self, and_false, false_and, or_self, or_false, false_or,
      ↓reduceIte]
    ring_nf
  have hwdvv_t : SatisfiesConstMetricWDVVAt (twoDimFrobeniusPrepotential f)
      twoDimFrobeniusMetric (twoDimFrobeniusC.mulVec x) := by
    rw [satisfiesConstMetricWDVVAt_iff_matrix]
    refine ⟨(contDiff_twoDimFrobeniusPrepotential hf).contDiffAt, fun i k ↦ ?_⟩
    ext p q
    simp only [Matrix.mul_apply, thirdDerivMatrix_apply,
      thirdPartial_twoDimFrobeniusPrepotential hf, twoDimFrobeniusMetric, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;> fin_cases p <;> fin_cases q <;> simp
  have hcomm_tilde : SatisfiesCommutativityAt F_tilde x := by
    have hx_id : twoDimFrobeniusCHat.mulVec (twoDimFrobeniusC.mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, hChatC, Matrix.one_mulVec]
    have hc := satisfiesCommutativityAt_of_constMetricWDVV hwdvv_t hCg
    rwa [← hC_eq_inv, hx_id] at hc
  have hC3_tilde := ((satisfiesCommutativityAt_iff F_tilde x).mp hcomm_tilde).1
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  have hid : IsIdentityFieldAt F_tilde (fun _ ↦ ![Complex.I, 1]) x := by
    refine (identityBMatrix_eq_one_iff_isIdentityFieldAt hC3_tilde).mp ?_
    ext p q
    rw [identityBMatrix_apply, Fin.sum_univ_two,
      thirdPartial_comp_mulVec _ hC_det x p q 0,
      thirdPartial_comp_mulVec _ hC_det x p q 1]
    simp only [Fin.sum_univ_two, thirdPartial_twoDimFrobeniusPrepotential hf, ht1,
      Matrix.one_apply]
    fin_cases p <;> fin_cases q <;> (
      simp only [Fin.zero_eta, Fin.mk_one, twoDimFrobeniusC, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one, and_self, and_false, false_and,
        or_self, or_false, false_or, ↓reduceIte]
      ring_nf; simp only [Complex.I_sq, hI3, hI4]
      ring)
  exact ⟨hpart001, hpart011, hcomm_tilde, hid⟩

/-- Remark 7.4 (`\label{twodimrem1}`, `main.tex:2363-2365`): for
$f(t^2) = \frac{1}{24}(t^2)^3$, the reduced matrix $\widetilde{P}$ has rank $0 < 2 - 1$, yet
$\widetilde{F}$ satisfies the commutativity equations and admits the identity vector field
$e = i \partial_{x^1} + \partial_{x^2}$. -/
theorem twoDimFrobenius_rank_zero_has_identityField (x : Fin 2 → ℂ) :
    let f := fun z : ℂ ↦ (1 / 24 : ℂ) * z ^ 3
    let F_tilde := fun y ↦ twoDimFrobeniusPrepotential f (twoDimFrobeniusC.mulVec y)
    SatisfiesCommutativityAt F_tilde x ∧
      (reducedThirdDerivMatrix F_tilde x 0).rank = 0 ∧
      IsIdentityFieldAt F_tilde (fun _ ↦ ![Complex.I, 1]) x := by
  intro f F_tilde
  have hf : ContDiff ℂ 3 f := by unfold f; fun_prop
  obtain ⟨h001, h011, hcomm, hid⟩ := twoDimFrobenius_transformed_identities hf x
  have hC3 := ((satisfiesCommutativityAt_iff F_tilde x).mp hcomm).1
  have hd3 : iteratedDeriv 3 f (Complex.I * x 0 + x 1) = 1 / 4 := by
    dsimp only [f]; rw [iteratedDeriv_three_const_mul_cube]; norm_num
  have hP0 : reducedThirdDerivMatrix F_tilde x 0 = 0 := by
    ext r q
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    rw [reducedThirdDerivMatrix_apply, Matrix.zero_apply]
    fin_cases q
    · simp only [Fin.zero_eta, Fin.isValue, Fin.succAbove_zero, Fin.succ_zero_eq_one]
      rw [thirdPartial_comm₂₃ hC3 0 1 0, h001, hd3]; ring
    · simp only [Fin.mk_one, Fin.isValue, Fin.succAbove_zero, Fin.succ_zero_eq_one]
      dsimp only [F_tilde]; rw [h011, hd3]; ring
  rw [hP0, Matrix.rank_zero]
  exact ⟨hcomm, rfl, hid⟩

/-- Remark 7.5 (`main.tex:2367-2369`): for $f = 0$, $\widetilde{P}$ has maximal rank $1 = 2 - 1$,
$\widetilde{F}$ satisfies the commutativity equations with identity vector field $(i, 1)$, and the
tangent algebra possesses the nonzero nilpotent element $w = (-i, 1)$ satisfying
$w \ast_x w = 0$ (hence is non-semisimple). -/
theorem twoDimFrobenius_zero_maxRank_and_nilpotent (x : Fin 2 → ℂ) :
    let F_tilde := fun y ↦ twoDimFrobeniusPrepotential 0 (twoDimFrobeniusC.mulVec y)
    SatisfiesCommutativityAt F_tilde x ∧
      (reducedThirdDerivMatrix F_tilde x 0).rank = 1 ∧
      IsIdentityFieldAt F_tilde (fun _ ↦ ![Complex.I, 1]) x ∧
      (![-Complex.I, (1 : ℂ)] ≠ 0 ∧
        tangentMul F_tilde x ![-Complex.I, 1] ![-Complex.I, 1] = 0) := by
  intro F_tilde
  have hf0 : ContDiff ℂ 3 (0 : ℂ → ℂ) := contDiff_const
  obtain ⟨h001, _, hcomm, hid⟩ := twoDimFrobenius_transformed_identities hf0 x
  have hC3 := ((satisfiesCommutativityAt_iff F_tilde x).mp hcomm).1
  have hd3 : iteratedDeriv 3 (0 : ℂ → ℂ) (Complex.I * x 0 + x 1) = 0 := by
    have h0eq : (0 : ℂ → ℂ) = fun w ↦ (0 : ℂ) * w ^ 3 := by ext; simp
    rw [h0eq, iteratedDeriv_three_const_mul_cube]; ring
  have hrank : (reducedThirdDerivMatrix F_tilde x 0).rank = 1 := by
    refine rank_fin_one_eq_one_of_ne_zero (j := 0) ?_
    rw [reducedThirdDerivMatrix_apply]
    simp only [Fin.isValue, Fin.succAbove_zero, Fin.succ_zero_eq_one]
    rw [thirdPartial_comm₂₃ hC3 0 1 0]
    dsimp only [F_tilde]; rw [h001, hd3]; norm_num
  obtain ⟨_, _, hCC, _, _⟩ := twoDimFrobenius_matrix_identities
  have hC_det : IsUnit twoDimFrobeniusC.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have hd := congrArg Matrix.det hCC; simp [Matrix.det_mul, h0] at hd
  have hw_ne : (![-Complex.I, (1 : ℂ)] : Fin 2 → ℂ) ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp at h1
  have ht1 : (twoDimFrobeniusC.mulVec x) 1 = Complex.I * x 0 + x 1 := by
    simp [twoDimFrobeniusC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  have hI5 : Complex.I ^ 5 = Complex.I := by linear_combination Complex.I * hI4
  have hnil : tangentMul F_tilde x ![-Complex.I, 1] ![-Complex.I, 1] = 0 := by
    ext k
    rw [tangentMul_apply]
    dsimp only [F_tilde]
    simp only [Fin.sum_univ_two, thirdPartial_comp_mulVec _ hC_det x,
      thirdPartial_twoDimFrobeniusPrepotential hf0, ht1, hd3, Pi.zero_apply]
    fin_cases k <;> (
      simp only [Fin.zero_eta, Fin.mk_one, twoDimFrobeniusC, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one, and_self, and_false, false_and,
        or_self, or_false, false_or, ↓reduceIte]
      ring_nf; simp only [Complex.I_sq, hI3, hI4, hI5]
      ring)
  exact ⟨hcomm, hrank, hid, hw_ne, hnil⟩

end TwoDimFrobeniusExamples

end

end Papers.arxiv_2210_03111
