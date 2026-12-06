module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03787.JoinCharpoly

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum

/-!
# Generalized Reciprocal Distance Spectra of Regular Joins and Special Graph Families

This module determines the generalized reciprocal distance characteristic polynomials, spectra,
and spectral radii for complete joins $G_1 \vee G_2$ of regular graphs, complete bipartite graphs
$K_{a,b} = \overline{K_a} \vee \overline{K_b}$, complete split graphs
$CS_{a,b} = K_a \vee \overline{K_b}$, and wheel graphs $W(n) = K_1 \vee C_{n-1}$ under standard
Lean axioms.

## Main declarations

- **Regular complete join characteristic polynomial, spectrum, and spectral radius**:
  `convexAdjMatrix_of_regular`, `sum_joinAuxMatrix_row_of_regular`,
  `genReciprocalDistCharpoly_join_mul_of_regular`, `genReciprocalDistCharpoly_join_of_regular`,
  `genReciprocalDistSpectrum_join_of_regular`,
  `genReciprocalDistSpectralRadius_join_of_regular`.
- **Complete bipartite, complete split, and wheel graph spectra**:
  `bot_join_bot_eq_completeBipartiteGraph`, `genReciprocalDistSpectrum_bot_join_bot`,
  `genReciprocalDistSpectrum_completeBipartiteGraph`,
  `genReciprocalDistSpectralRadius_completeBipartiteGraph`, `completeSplitGraph`,
  `genReciprocalDistSpectrum_completeSplitGraph`,
  `genReciprocalDistSpectralRadius_completeSplitGraph`,
  `genReciprocalDistSpectralRadius_bot_join_top`, `wheelJoinGraph`,
  `wheelJoinGraphIsoWheelGraph`, `genReciprocalDistSpectrum_wheelJoinGraph`,
  `genReciprocalDistSpectrum_wheelGraph`, `genReciprocalDistSpectralRadius_wheelJoinGraph`,
  `genReciprocalDistSpectralRadius_wheelGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`), Section 2
(Lines 118–187):
- Theorem 2.2 (Lines 118–158): `genReciprocalDistCharpoly_join_mul_of_regular`,
  `genReciprocalDistCharpoly_join_of_regular`, `genReciprocalDistSpectrum_join_of_regular`,
  `genReciprocalDistSpectralRadius_join_of_regular`.
- Corollary 2.3 (Lines 162–169): `genReciprocalDistSpectrum_bot_join_bot`,
  `genReciprocalDistSpectrum_completeBipartiteGraph`,
  `genReciprocalDistSpectralRadius_completeBipartiteGraph`.
- Corollary 2.4 (Lines 171–175): `completeSplitGraph`,
  `genReciprocalDistSpectrum_completeSplitGraph`,
  `genReciprocalDistSpectralRadius_completeSplitGraph`,
  `genReciprocalDistSpectralRadius_bot_join_top`.
- Corollary 2.5 (Lines 177–186): `wheelJoinGraph`, `wheelJoinGraphIsoWheelGraph`,
  `genReciprocalDistSpectrum_wheelJoinGraph`, `genReciprocalDistSpectrum_wheelGraph`,
  `genReciprocalDistSpectralRadius_wheelJoinGraph`, `genReciprocalDistSpectralRadius_wheelGraph`.

## Formalization Notes

None in Lines 118–187. (Note: Corollary 2.4 holds for all `|V₁| ≥ 1` and `|V₂| ≥ 1`, generalizing
`b ≥ 2`.)
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2204_03787

/-! ### 1. Generalized Reciprocal Distance Spectrum of Regular Joins -/

section RegularJoinSpectrum

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

/-- For an `r`-regular graph `G`, `G.convexAdjMatrix α = (α * r) • 1 + (1 - α) • G.adjMatrix ℝ`. -/
theorem convexAdjMatrix_of_regular {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    G.convexAdjMatrix α = (α * (r : ℝ)) • (1 : Matrix V V ℝ) + (1 - α) • G.adjMatrix ℝ := by
  ext u v; by_cases huv : u = v
  · subst huv; simp [hreg u, SimpleGraph.adjMatrix_apply]
  · simp [huv, SimpleGraph.adjMatrix_apply]

/-- Every row sum of `joinAuxMatrix α G` on an `r`-regular graph `G` equals `(|V| + r - 1) / 2`. -/
theorem sum_joinAuxMatrix_row_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ)
    (u : V) :
    ∑ v : V, joinAuxMatrix α G u v = ((Fintype.card V : ℝ) + (r : ℝ) - 1) / 2 := by
  rw [joinAuxMatrix_def, convexAdjMatrix_of_regular hreg]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hadj : ∑ v : V, G.adjMatrix ℝ u v = (r : ℝ) := by
    have h := G.adjMatrix_mulVec_const_apply (α := ℝ) (a := 1) (v := u)
    simp only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one, hreg u] at h
    exact h
  rw [hadj]; ring

private lemma aeval_eq_comp_real (q p : ℝ[X]) : Polynomial.aeval q p = p.comp q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.monomial_comp, Polynomial.algebraMap_eq]

private lemma charpoly_half_smul_convexAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α c : ℝ) :
    ((1 / 2 : ℝ) • (c • (1 : Matrix V V ℝ) + G.convexAdjMatrix α)).charpoly =
      Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V) *
        (G.convexAdjCharpoly α).comp (Polynomial.C 2 * Polynomial.X - Polynomial.C c) := by
  set B : Matrix V V ℝ := c • (1 : Matrix V V ℝ) + G.convexAdjMatrix α
  let ψ : ℝ[X] →+* ℝ[X] :=
    (Polynomial.aeval (Polynomial.C 2 * Polynomial.X - Polynomial.C c : ℝ[X])).toRingHom
  have hcm : Matrix.map ((1 / 2 : ℝ) • B).charmatrix (Polynomial.C (2 : ℝ) * ·) =
      ψ.mapMatrix (G.convexAdjMatrix α).charmatrix := by
    funext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.map_apply, Matrix.charmatrix_apply_eq, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.algebraMap_eq,
        B, ψ]
      rw [mul_sub, sub_sub, ← map_mul, ← map_add]; congr 2; ring
    · simp only [Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, zero_add,
        RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg,
        Polynomial.aeval_C, Polynomial.algebraMap_eq, mul_neg, ← map_mul, B, ψ]
      congr 2; ring
  have hscale : (Matrix.map ((1 / 2 : ℝ) • B).charmatrix (Polynomial.C (2 : ℝ) * ·)).det =
      Polynomial.C ((2 : ℝ) ^ Fintype.card V) * ((1 / 2 : ℝ) • B).charpoly := by
    have hsmul : Matrix.map ((1 / 2 : ℝ) • B).charmatrix (Polynomial.C (2 : ℝ) * ·) =
        Polynomial.C (2 : ℝ) • ((1 / 2 : ℝ) • B).charmatrix := by
      ext i j; simp
    rw [hsmul, Matrix.det_smul, ← map_pow]; rfl
  have hdet := congrArg Matrix.det hcm
  rw [hscale, ← RingHom.map_det] at hdet
  have hcomp : ψ (G.convexAdjMatrix α).charmatrix.det =
      (G.convexAdjCharpoly α).comp (Polynomial.C 2 * Polynomial.X - Polynomial.C c) := by
    rw [SimpleGraph.convexAdjCharpoly_def]
    exact aeval_eq_comp_real _ (G.convexAdjMatrix α).charpoly
  rw [hcomp] at hdet
  calc
    ((1 / 2 : ℝ) • B).charpoly
      = Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V) *
          (Polynomial.C ((2 : ℝ) ^ Fintype.card V) * ((1 / 2 : ℝ) • B).charpoly) := by
          rw [← mul_assoc, ← map_mul, ← mul_pow]; norm_num
    _ = Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V) *
          (G.convexAdjCharpoly α).comp (Polynomial.C 2 * Polynomial.X - Polynomial.C c) := by
          rw [hdet]

private lemma joinAuxMatrix_shifted_charpoly_and_coronal {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (α m : ℝ) :
    let n : ℝ := Fintype.card V
    let s : ℝ := α * m + (n + (r : ℝ) - 1) / 2
    let t : ℝ := (α * n + 2 * α * m + (r : ℝ) - 1) / 2
    let P : ℝ[X] := ∏ i ∈ Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)),
      (Polynomial.X - Polynomial.C
        ((α * (n + 2 * m + (r : ℝ)) + (1 - α) * G.adjEigenvalues i - 1) / 2))
    (Polynomial.X - Polynomial.C t) *
        ((joinAuxMatrix α G).charpoly.comp (Polynomial.X - Polynomial.C (α * m))) =
      Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V) * (Polynomial.X - Polynomial.C s) *
        (G.convexAdjCharpoly α).comp
          (Polynomial.C 2 * Polynomial.X - Polynomial.C (α * n + 2 * α * m - 1)) ∧
    (joinAuxMatrix α G).charpoly.comp (Polynomial.X - Polynomial.C (α * m)) =
      (Polynomial.X - Polynomial.C s) * P ∧
    (adjugateCoronal (joinAuxMatrix α G)).comp (Polynomial.X - Polynomial.C (α * m)) =
      Polynomial.C n * P := by
  intro n s t P
  let N : Matrix V V ℝ :=
    (1 / 2 : ℝ) • ((α * n + 2 * α * m - 1) • (1 : Matrix V V ℝ) + G.convexAdjMatrix α)
  have hshift : (α * m) • (1 : Matrix V V ℝ) + joinAuxMatrix α G =
      N + Matrix.vecMulVec (fun _ : V ↦ (1 - α) / 2) (fun _ : V ↦ (1 : ℝ)) := by
    ext u v; by_cases huv : u = v
    · subst huv; simp [N, joinAuxMatrix_def, Matrix.vecMulVec_apply, n]; ring
    · simp [N, joinAuxMatrix_def, huv, Matrix.vecMulVec_apply]; ring
  have hcm : ((α * m) • (1 : Matrix V V ℝ) + joinAuxMatrix α G).charmatrix =
      N.charmatrix -
        Matrix.vecMulVec (fun _ : V ↦ Polynomial.C ((1 - α) / 2)) (fun _ : V ↦ (1 : ℝ[X])) := by
    rw [hshift]; funext u v; by_cases huv : u = v
    · subst huv; simp [Matrix.charmatrix_apply_eq, Matrix.vecMulVec_apply]; ring
    · simp [Matrix.charmatrix_apply_ne, huv, Matrix.vecMulVec_apply]; ring
  have hN_row : ∀ u : V, ∑ v : V, N u v = t := fun u ↦ by
    simp only [N, convexAdjMatrix_of_regular hreg, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Matrix.one_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have hadj : ∑ v : V, G.adjMatrix ℝ u v = (r : ℝ) := by
      have h := G.adjMatrix_mulVec_const_apply (α := ℝ) (a := 1) (v := u)
      simp only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one, hreg u] at h
      exact h
    rw [hadj]; dsimp [t]; ring
  have hdet_M : (joinAuxMatrix α G).charpoly.comp (Polynomial.X - Polynomial.C (α * m)) =
      N.charpoly - Polynomial.C ((1 - α) / 2) * adjugateCoronal N := by
    rw [← det_charmatrix_smul_one_add]
    change ((α * m) • (1 : Matrix V V ℝ) + joinAuxMatrix α G).charmatrix.det = _
    rw [hcm, Matrix.det_sub_vecMulVec_adjugate,
      show (fun _ : V ↦ Polynomial.C ((1 - α) / 2)) =
        Polynomial.C ((1 - α) / 2) • (fun _ : V ↦ (1 : ℝ[X])) by ext; simp,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← adjugateCoronal_def]; rfl
  have hcor_N := mul_adjugateCoronal_of_row_sum_eq hN_row
  have hmul_eq : (Polynomial.X - Polynomial.C t) *
      ((joinAuxMatrix α G).charpoly.comp (Polynomial.X - Polynomial.C (α * m))) =
      (Polynomial.X - Polynomial.C s) * N.charpoly := by
    have hn_cast : (Fintype.card V : ℝ[X]) = Polynomial.C n := by simp [n]
    have hlin : (Polynomial.X - Polynomial.C t) - Polynomial.C ((1 - α) / 2) * Polynomial.C n =
        Polynomial.X - Polynomial.C s := by
      rw [← map_mul, sub_sub, ← map_add]; congr 2; dsimp [s, t]; ring
    calc
      (Polynomial.X - Polynomial.C t) *
          ((joinAuxMatrix α G).charpoly.comp (Polynomial.X - Polynomial.C (α * m)))
        = (Polynomial.X - Polynomial.C t) * N.charpoly -
            Polynomial.C ((1 - α) / 2) *
              ((Polynomial.X - Polynomial.C t) * adjugateCoronal N) := by
            rw [hdet_M]; ring
      _ = ((Polynomial.X - Polynomial.C t) - Polynomial.C ((1 - α) / 2) * Polynomial.C n) *
            N.charpoly := by rw [hcor_N, hn_cast]; ring
      _ = (Polynomial.X - Polynomial.C s) * N.charpoly := by rw [hlin]
  have hN_half : N.charpoly = Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V) *
      (G.convexAdjCharpoly α).comp
        (Polynomial.C 2 * Polynomial.X - Polynomial.C (α * n + 2 * α * m - 1)) :=
    charpoly_half_smul_convexAdjMatrix G α (α * n + 2 * α * m - 1)
  have hN_prod : N.charpoly = (Polynomial.X - Polynomial.C t) * P := by
    have hN_mat : N =
        ((α * (n + 2 * m + (r : ℝ)) - 1) / 2) • (1 : Matrix V V ℝ) +
          ((1 - α) / 2) • G.adjMatrix ℝ := by
      ext u v; by_cases huv : u = v
      · subst huv; simp [N, convexAdjMatrix_of_regular hreg, SimpleGraph.adjMatrix_apply]; ring
      · simp [N, convexAdjMatrix_of_regular hreg, huv]; ring
    let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    rw [hN_mat, charpoly_smul_one_add_smul_adjMatrix,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    congr 1
    · rw [adjEigenvalues_zero_eq_degree_of_regular hreg]; congr 2; dsimp [t]; ring
    · refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 2; ring
  have hchar_M : (joinAuxMatrix α G).charpoly.comp (Polynomial.X - Polynomial.C (α * m)) =
      (Polynomial.X - Polynomial.C s) * P := by
    apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero t)
    rw [hmul_eq, hN_prod]; ring
  have hadj_M : (adjugateCoronal (joinAuxMatrix α G)).comp (Polynomial.X - Polynomial.C (α * m)) =
      Polynomial.C n * P := by
    have hcor_M := congrArg (·.comp (Polynomial.X - Polynomial.C (α * m)))
      (mul_adjugateCoronal_of_row_sum_eq (sum_joinAuxMatrix_row_of_regular hreg α))
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      show (Fintype.card V : ℝ[X]).comp (Polynomial.X - Polynomial.C (α * m)) = Polynomial.C n by
        rw [show (Fintype.card V : ℝ[X]) = Polynomial.C n by simp [n], Polynomial.C_comp]] at hcor_M
    have hs_eq : Polynomial.X - Polynomial.C (α * m) - Polynomial.C ((n + (r : ℝ) - 1) / 2) =
        Polynomial.X - Polynomial.C s := by
      rw [sub_sub, ← map_add]
    rw [hs_eq, hchar_M] at hcor_M
    apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero s)
    calc
      (Polynomial.X - Polynomial.C s) *
          (adjugateCoronal (joinAuxMatrix α G)).comp (Polynomial.X - Polynomial.C (α * m))
        = Polynomial.C n * ((Polynomial.X - Polynomial.C s) * P) := hcor_M
      _ = (Polynomial.X - Polynomial.C s) * (Polynomial.C n * P) := by ring
  refine ⟨?_, hchar_M, hadj_M⟩
  rw [hmul_eq, hN_half]; ring

/-- Polynomial identity expressing `genReciprocalDistCharpoly α (G₁.join G₂)` in terms of the
shifted $A_\alpha$-characteristic polynomials `G₁.convexAdjCharpoly α` and
`G₂.convexAdjCharpoly α` for regular graphs `G₁` and `G₂`. -/
theorem genReciprocalDistCharpoly_join_mul_of_regular [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂) (α : ℝ) :
    let n₁ : ℝ := Fintype.card V₁
    let n₂ : ℝ := Fintype.card V₂
    let t₁ : ℝ := α * n₂ + (1 / 2) * α * n₁ + (1 / 2) * (r₁ : ℝ) - 1 / 2
    let t₂ : ℝ := α * n₁ + (1 / 2) * α * n₂ + (1 / 2) * (r₂ : ℝ) - 1 / 2
    let f : ℝ[X] :=
      (Polynomial.X - Polynomial.C (α * n₂ + n₁ / 2 + (r₁ : ℝ) / 2 - 1 / 2)) *
        (Polynomial.X - Polynomial.C (α * n₁ + n₂ / 2 + (r₂ : ℝ) / 2 - 1 / 2)) -
      Polynomial.C ((1 - α) ^ 2 * n₁ * n₂)
    (Polynomial.X - Polynomial.C t₁) * (Polynomial.X - Polynomial.C t₂) *
        genReciprocalDistCharpoly α (G₁.join G₂) =
      Polynomial.C ((1 / 2 : ℝ) ^ (Fintype.card V₁ + Fintype.card V₂)) *
        (G₁.convexAdjCharpoly α).comp
          (Polynomial.C 2 * Polynomial.X - Polynomial.C (2 * α * n₂ + α * n₁ - 1)) *
        (G₂.convexAdjCharpoly α).comp
          (Polynomial.C 2 * Polynomial.X - Polynomial.C (2 * α * n₁ + α * n₂ - 1)) * f := by
  intro n₁ n₂ t₁ t₂ f
  obtain ⟨hm₁, hchar₁, hadj₁⟩ := joinAuxMatrix_shifted_charpoly_and_coronal hreg₁ α n₂
  obtain ⟨hm₂, hchar₂, hadj₂⟩ := joinAuxMatrix_shifted_charpoly_and_coronal hreg₂ α n₁
  set s₁ : ℝ := α * n₂ + (n₁ + (r₁ : ℝ) - 1) / 2
  set s₂ : ℝ := α * n₁ + (n₂ + (r₂ : ℝ) - 1) / 2
  set P₁ : ℝ[X] := ∏ i ∈ Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₁)),
    (Polynomial.X - Polynomial.C
      ((α * (n₁ + 2 * n₂ + (r₁ : ℝ)) + (1 - α) * G₁.adjEigenvalues i - 1) / 2))
  set P₂ : ℝ[X] := ∏ i ∈ Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₂)),
    (Polynomial.X - Polynomial.C
      ((α * (n₂ + 2 * n₁ + (r₂ : ℝ)) + (1 - α) * G₂.adjEigenvalues i - 1) / 2))
  have ht₁ : (α * n₁ + 2 * α * n₂ + (r₁ : ℝ) - 1) / 2 = t₁ := by dsimp [t₁]; ring
  have ht₂ : (α * n₂ + 2 * α * n₁ + (r₂ : ℝ) - 1) / 2 = t₂ := by dsimp [t₂]; ring
  have hc₁ : α * n₁ + 2 * α * n₂ - 1 = 2 * α * n₂ + α * n₁ - 1 := by ring
  have hc₂ : α * n₂ + 2 * α * n₁ - 1 = 2 * α * n₁ + α * n₂ - 1 := by ring
  rw [ht₁, hc₁, hchar₁] at hm₁
  rw [ht₂, hc₂, hchar₂] at hm₂
  set Q₁ : ℝ[X] := (G₁.convexAdjCharpoly α).comp
    (Polynomial.C 2 * Polynomial.X - Polynomial.C (2 * α * n₂ + α * n₁ - 1))
  set Q₂ : ℝ[X] := (G₂.convexAdjCharpoly α).comp
    (Polynomial.C 2 * Polynomial.X - Polynomial.C (2 * α * n₁ + α * n₂ - 1))
  have hP₁ : Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V₁) * Q₁ =
      (Polynomial.X - Polynomial.C t₁) * P₁ := by
    apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero s₁)
    calc
      (Polynomial.X - Polynomial.C s₁) * (Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V₁) * Q₁)
        = Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V₁) * (Polynomial.X - Polynomial.C s₁) *
            Q₁ := by ring
      _ = (Polynomial.X - Polynomial.C t₁) * ((Polynomial.X - Polynomial.C s₁) * P₁) := hm₁.symm
      _ = (Polynomial.X - Polynomial.C s₁) * ((Polynomial.X - Polynomial.C t₁) * P₁) := by ring
  have hP₂ : Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V₂) * Q₂ =
      (Polynomial.X - Polynomial.C t₂) * P₂ := by
    apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero s₂)
    calc
      (Polynomial.X - Polynomial.C s₂) * (Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V₂) * Q₂)
        = Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V₂) * (Polynomial.X - Polynomial.C s₂) *
            Q₂ := by ring
      _ = (Polynomial.X - Polynomial.C t₂) * ((Polynomial.X - Polynomial.C s₂) * P₂) := hm₂.symm
      _ = (Polynomial.X - Polynomial.C s₂) * ((Polynomial.X - Polynomial.C t₂) * P₂) := by ring
  have hs₁ : s₁ = α * n₂ + n₁ / 2 + (r₁ : ℝ) / 2 - 1 / 2 := by dsimp [s₁]; ring
  have hs₂ : s₂ = α * n₁ + n₂ / 2 + (r₂ : ℝ) / 2 - 1 / 2 := by dsimp [s₂]; ring
  have hf_eq : (Polynomial.X - Polynomial.C s₁) * (Polynomial.X - Polynomial.C s₂) -
      Polynomial.C ((1 - α) ^ 2) * Polynomial.C n₁ * Polynomial.C n₂ = f := by
    dsimp [f]
    rw [hs₁, hs₂, ← map_mul, ← map_mul]
  rw [genReciprocalDistCharpoly_join, hchar₁, hchar₂, hadj₁, hadj₂, pow_add, map_mul]
  calc
    (Polynomial.X - Polynomial.C t₁) * (Polynomial.X - Polynomial.C t₂) *
        ((Polynomial.X - Polynomial.C s₁) * P₁ * ((Polynomial.X - Polynomial.C s₂) * P₂) -
          Polynomial.C ((1 - α) ^ 2) * (Polynomial.C n₁ * P₁) * (Polynomial.C n₂ * P₂))
      = ((Polynomial.X - Polynomial.C t₁) * P₁) * ((Polynomial.X - Polynomial.C t₂) * P₂) *
          ((Polynomial.X - Polynomial.C s₁) * (Polynomial.X - Polynomial.C s₂) -
            Polynomial.C ((1 - α) ^ 2) * Polynomial.C n₁ * Polynomial.C n₂) := by ring
    _ = (Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V₁) * Q₁) *
          (Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V₂) * Q₂) * f := by rw [← hP₁, ← hP₂, hf_eq]
    _ = (Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V₁) *
          Polynomial.C ((1 / 2 : ℝ) ^ Fintype.card V₂)) * Q₁ * Q₂ * f := by ring

/-- Exact characteristic polynomial of `RD_α(G₁.join G₂)` for regular graphs `G₁` and `G₂`. -/
theorem genReciprocalDistCharpoly_join_of_regular [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂) (α : ℝ) :
    let n₁ : ℝ := Fintype.card V₁
    let n₂ : ℝ := Fintype.card V₂
    let n : ℝ := n₁ + n₂
    genReciprocalDistCharpoly α (G₁.join G₂) =
      ((Polynomial.X - Polynomial.C (α * n₂ + n₁ / 2 + (r₁ : ℝ) / 2 - 1 / 2)) *
          (Polynomial.X - Polynomial.C (α * n₁ + n₂ / 2 + (r₂ : ℝ) / 2 - 1 / 2)) -
        Polynomial.C ((1 - α) ^ 2 * n₁ * n₂)) *
      (∏ j ∈ Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₁)),
        (Polynomial.X - Polynomial.C
          ((α * (n + n₂ + (r₁ : ℝ)) + (1 - α) * G₁.adjEigenvalues j - 1) / 2))) *
      (∏ k ∈ Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₂)),
        (Polynomial.X - Polynomial.C
          ((α * (n + n₁ + (r₂ : ℝ)) + (1 - α) * G₂.adjEigenvalues k - 1) / 2))) := by
  intro n₁ n₂ n
  obtain ⟨-, hchar₁, hadj₁⟩ := joinAuxMatrix_shifted_charpoly_and_coronal hreg₁ α n₂
  obtain ⟨-, hchar₂, hadj₂⟩ := joinAuxMatrix_shifted_charpoly_and_coronal hreg₂ α n₁
  rw [genReciprocalDistCharpoly_join, hchar₁, hchar₂, hadj₁, hadj₂]
  have hs₁ : α * n₂ + (n₁ + (r₁ : ℝ) - 1) / 2 = α * n₂ + n₁ / 2 + (r₁ : ℝ) / 2 - 1 / 2 := by ring
  have hs₂ : α * n₁ + (n₂ + (r₂ : ℝ) - 1) / 2 = α * n₁ + n₂ / 2 + (r₂ : ℝ) / 2 - 1 / 2 := by ring
  have hP₁ : (∏ i ∈ Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₁)),
        (Polynomial.X - Polynomial.C
          ((α * (n₁ + 2 * n₂ + (r₁ : ℝ)) + (1 - α) * G₁.adjEigenvalues i - 1) / 2))) =
      ∏ j ∈ Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₁)),
        (Polynomial.X - Polynomial.C
          ((α * (n + n₂ + (r₁ : ℝ)) + (1 - α) * G₁.adjEigenvalues j - 1) / 2)) :=
    Finset.prod_congr rfl fun j _ ↦ by congr 2; dsimp [n]; ring
  have hP₂ : (∏ i ∈ Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₂)),
        (Polynomial.X - Polynomial.C
          ((α * (n₂ + 2 * n₁ + (r₂ : ℝ)) + (1 - α) * G₂.adjEigenvalues i - 1) / 2))) =
      ∏ k ∈ Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₂)),
        (Polynomial.X - Polynomial.C
          ((α * (n + n₁ + (r₂ : ℝ)) + (1 - α) * G₂.adjEigenvalues k - 1) / 2)) :=
    Finset.prod_congr rfl fun k _ ↦ by congr 2; dsimp [n]; ring
  rw [hs₁, hs₂, hP₁, hP₂]
  simp only [n₁, n₂, map_mul]
  ring

private lemma quadratic_join_factor (s₁ s₂ d : ℝ) (hd : 0 ≤ d) :
    let Δ := (s₁ - s₂) ^ 2 + 4 * d
    let μ₁ := (s₁ + s₂ + Real.sqrt Δ) / 2
    let μ₂ := (s₁ + s₂ - Real.sqrt Δ) / 2
    (Polynomial.X - Polynomial.C s₁) * (Polynomial.X - Polynomial.C s₂) - Polynomial.C d =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) := by
  intro Δ μ₁ μ₂
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hsum : μ₁ + μ₂ = s₁ + s₂ := by dsimp [μ₁, μ₂]; ring
  have hprod : μ₁ * μ₂ = s₁ * s₂ - d := by
    dsimp [μ₁, μ₂]
    calc
      (s₁ + s₂ + Real.sqrt Δ) / 2 * ((s₁ + s₂ - Real.sqrt Δ) / 2)
        = ((s₁ + s₂) ^ 2 - Real.sqrt Δ ^ 2) / 4 := by ring
      _ = ((s₁ + s₂) ^ 2 - Δ) / 4 := by rw [Real.sq_sqrt hΔ]
      _ = s₁ * s₂ - d := by dsimp [Δ]; ring
  calc
    (Polynomial.X - Polynomial.C s₁) * (Polynomial.X - Polynomial.C s₂) - Polynomial.C d
      = Polynomial.X ^ 2 - Polynomial.C (s₁ + s₂) * Polynomial.X +
          Polynomial.C (s₁ * s₂ - d) := by
          simp only [map_add, map_sub, map_mul]; ring
    _ = Polynomial.X ^ 2 - Polynomial.C (μ₁ + μ₂) * Polynomial.X + Polynomial.C (μ₁ * μ₂) := by
          rw [hsum, hprod]
    _ = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) := by
          simp only [map_add, map_mul]; ring

/-- **Spectrum of a complete join of regular graphs**: for an `r₁`-regular graph `G₁` on `n₁`
vertices and an `r₂`-regular graph `G₂` on `n₂` vertices, `genReciprocalDistSpectrum α (G₁.join G₂)`
consists of the two roots of `(λ - α n₂ - n₁/2 - r₁/2 + 1/2)(λ - α n₁ - n₂/2 - r₂/2 + 1/2) =
(1 - α)^2 n₁ n₂` together with `(α(n + n₂ + r₁) + (1 - α) λ_j(G₁) - 1)/2` (`j ≥ 1`) and
`(α(n + n₁ + r₂) + (1 - α) λ_k(G₂) - 1)/2` (`k ≥ 1`). -/
theorem genReciprocalDistSpectrum_join_of_regular [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂) (α : ℝ) :
    let n₁ : ℝ := Fintype.card V₁
    let n₂ : ℝ := Fintype.card V₂
    let n : ℝ := n₁ + n₂
    let s₁ : ℝ := α * n₂ + n₁ / 2 + (r₁ : ℝ) / 2 - 1 / 2
    let s₂ : ℝ := α * n₁ + n₂ / 2 + (r₂ : ℝ) / 2 - 1 / 2
    let Δ : ℝ := (s₁ - s₂) ^ 2 + 4 * (1 - α) ^ 2 * n₁ * n₂
    genReciprocalDistSpectrum α (G₁.join G₂) =
      ((s₁ + s₂ + Real.sqrt Δ) / 2) ::ₘ ((s₁ + s₂ - Real.sqrt Δ) / 2) ::ₘ
        (((Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₁))).val.map fun j ↦
            (α * (n + n₂ + (r₁ : ℝ)) + (1 - α) * G₁.adjEigenvalues j - 1) / 2) +
          ((Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₂))).val.map fun k ↦
            (α * (n + n₁ + (r₂ : ℝ)) + (1 - α) * G₂.adjEigenvalues k - 1) / 2)) := by
  intro n₁ n₂ n s₁ s₂ Δ
  have hd : 0 ≤ (1 - α) ^ 2 * n₁ * n₂ := by dsimp [n₁, n₂]; positivity
  have hquad := quadratic_join_factor s₁ s₂ ((1 - α) ^ 2 * n₁ * n₂) hd
  have hΔ_eq : (s₁ - s₂) ^ 2 + 4 * ((1 - α) ^ 2 * n₁ * n₂) = Δ := by dsimp [Δ]; ring
  set μ₁ := (s₁ + s₂ + Real.sqrt Δ) / 2
  set μ₂ := (s₁ + s₂ - Real.sqrt Δ) / 2
  let f₁ : Fin (Fintype.card V₁) → ℝ := fun j ↦
    (α * (n + n₂ + (r₁ : ℝ)) + (1 - α) * G₁.adjEigenvalues j - 1) / 2
  let f₂ : Fin (Fintype.card V₂) → ℝ := fun k ↦
    (α * (n + n₁ + (r₂ : ℝ)) + (1 - α) * G₂.adjEigenvalues k - 1) / 2
  let S₁ := Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₁))
  let S₂ := Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₂))
  have hq_ne : (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hp₁_ne : (∏ j ∈ S₁, (Polynomial.X - Polynomial.C (f₁ j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hp₂_ne : (∏ k ∈ S₂, (Polynomial.X - Polynomial.C (f₂ k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [genReciprocalDistSpectrum_def, genReciprocalDistCharpoly_join_of_regular hreg₁ hreg₂ α]
  change (((Polynomial.X - Polynomial.C s₁) * (Polynomial.X - Polynomial.C s₂) -
      Polynomial.C ((1 - α) ^ 2 * n₁ * n₂)) *
    (∏ j ∈ S₁, (Polynomial.X - Polynomial.C (f₁ j))) *
    (∏ k ∈ S₂, (Polynomial.X - Polynomial.C (f₂ k)))).roots = _
  rw [hquad, hΔ_eq]
  change (((Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)) *
    (∏ j ∈ S₁, (Polynomial.X - Polynomial.C (f₁ j))) *
    (∏ k ∈ S₂, (Polynomial.X - Polynomial.C (f₂ k)))).roots = _
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hq_ne hp₁_ne) hp₂_ne),
    Polynomial.roots_mul (mul_ne_zero hq_ne hp₁_ne),
    Polynomial.roots_mul hq_ne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_prod _ _ hp₁_ne, Polynomial.roots_prod _ _ hp₂_ne]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.singleton_add,
    Multiset.cons_add]
  rfl

/-- **Spectral radius of a complete join of regular graphs** (`0 ≤ α ≤ 1`): equals the larger root
`(s₁ + s₂ + √Δ) / 2` of the quadratic factor. -/
theorem genReciprocalDistSpectralRadius_join_of_regular [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let n₁ : ℝ := Fintype.card V₁
    let n₂ : ℝ := Fintype.card V₂
    let s₁ : ℝ := α * n₂ + n₁ / 2 + (r₁ : ℝ) / 2 - 1 / 2
    let s₂ : ℝ := α * n₁ + n₂ / 2 + (r₂ : ℝ) / 2 - 1 / 2
    let Δ : ℝ := (s₁ - s₂) ^ 2 + 4 * (1 - α) ^ 2 * n₁ * n₂
    genReciprocalDistSpectralRadius α (G₁.join G₂) = (s₁ + s₂ + Real.sqrt Δ) / 2 := by
  intro n₁ n₂ s₁ s₂ Δ
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl ‹Nonempty V₁›.some⟩
  rw [genReciprocalDistSpectralRadius_eq_eigenvalues_zero hα0 hα1]
  set μ₁ := (s₁ + s₂ + Real.sqrt Δ) / 2
  set eig₀ := genReciprocalDistEigenvalues α (G₁.join G₂) ⟨0, Fintype.card_pos⟩
  have hspec := genReciprocalDistSpectrum_join_of_regular hreg₁ hreg₂ α
  dsimp only at hspec
  have hsqrt_ge : |s₁ - s₂| ≤ Real.sqrt Δ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by dsimp [n₁, n₂]; positivity))
  have hs₁_le : s₁ ≤ μ₁ := by dsimp [μ₁]; linarith [le_abs_self (s₁ - s₂)]
  have hs₂_le : s₂ ≤ μ₁ := by dsimp [μ₁]; linarith [neg_le_abs (s₁ - s₂)]
  refine le_antisymm ?_ ?_
  · have heig_mem : eig₀ ∈ genReciprocalDistSpectrum α (G₁.join G₂) := by
      rw [genReciprocalDistSpectrum_eq_map_eigenvalues]
      exact Multiset.mem_map.mpr
        ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [hspec] at heig_mem
    simp only [Multiset.mem_cons, Multiset.mem_add, Multiset.mem_map] at heig_mem
    rcases heig_mem with heq | heq | ⟨j, _, heq⟩ | ⟨k, _, heq⟩
    · exact heq.le
    · rw [heq]; dsimp [μ₁, Δ, s₁, s₂, n₁, n₂]; linarith [Real.sqrt_nonneg
        ((α * (Fintype.card V₂ : ℝ) + (Fintype.card V₁ : ℝ) / 2 + (r₁ : ℝ) / 2 - 1 / 2 -
          (α * (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) / 2 + (r₂ : ℝ) / 2 - 1 / 2)) ^ 2 +
          4 * (1 - α) ^ 2 * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ))]
    · have hj : G₁.adjEigenvalues j ≤ (r₁ : ℝ) := by
        rw [← adjEigenvalues_zero_eq_degree_of_regular hreg₁]
        exact G₁.adjEigenvalues_antitone (Fin.zero_le j)
      have hn₁_nn : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
      have hle_s₁ :
          (α * (n₁ + n₂ + n₂ + (r₁ : ℝ)) + (1 - α) * G₁.adjEigenvalues j - 1) / 2 ≤ s₁ := by
        dsimp [s₁]; nlinarith [sub_nonneg.mpr hα1]
      rw [← heq]
      exact hle_s₁.trans hs₁_le
    · have hk : G₂.adjEigenvalues k ≤ (r₂ : ℝ) := by
        rw [← adjEigenvalues_zero_eq_degree_of_regular hreg₂]
        exact G₂.adjEigenvalues_antitone (Fin.zero_le k)
      have hn₂_nn : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
      have hle_s₂ :
          (α * (n₁ + n₂ + n₁ + (r₂ : ℝ)) + (1 - α) * G₂.adjEigenvalues k - 1) / 2 ≤ s₂ := by
        dsimp [s₂]; nlinarith [sub_nonneg.mpr hα1]
      rw [← heq]
      exact hle_s₂.trans hs₂_le
  · have hμ₁_mem : μ₁ ∈ genReciprocalDistSpectrum α (G₁.join G₂) := by
      rw [hspec]; exact Multiset.mem_cons_self _ _
    rw [genReciprocalDistSpectrum_eq_map_eigenvalues] at hμ₁_mem
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hμ₁_mem
    exact hi ▸ genReciprocalDistEigenvalues_antitone α (G₁.join G₂) (Fin.zero_le i)

end RegularJoinSpectrum

/-! ### 2. Complete Bipartite, Complete Split, and Wheel Graph Spectra -/

section SpecialJoinCorollaries

private lemma map_erase_zero_adjEigenvalues_bot {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [inst : DecidableRel (⊥ : SimpleGraph V).Adj] :
    (Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V))).val.map
        (⊥ : SimpleGraph V).adjEigenvalues =
      Multiset.replicate (Fintype.card V - 1) 0 := by
  have hdec : inst = SimpleGraph.Bot.adjDecidable V := Subsingleton.elim _ _
  subst hdec
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hreg : (⊥ : SimpleGraph V).IsRegularOfDegree 0 := fun v ↦ by
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp
  have h0 : (⊥ : SimpleGraph V).adjEigenvalues i₀ = 0 := by
    rw [adjEigenvalues_zero_eq_degree_of_regular hreg]; simp
  have hcp := ((⊥ : SimpleGraph V).charpoly_adjMatrix_real_eq_prod).symm.trans
    (SimpleGraph.charpoly_adjMatrix_bot (V := V) ℝ)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), h0, map_zero, sub_zero] at hcp
  have hpow : (Polynomial.X : ℝ[X]) ^ Fintype.card V =
      Polynomial.X * Polynomial.X ^ (Fintype.card V - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
  rw [hpow] at hcp
  have hprod := mul_left_cancel₀ Polynomial.X_ne_zero hcp
  have hp_ne : (∏ i ∈ Finset.univ.erase i₀,
      (Polynomial.X - Polynomial.C ((⊥ : SimpleGraph V).adjEigenvalues i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hr := congrArg Polynomial.roots hprod
  rw [Polynomial.roots_prod _ _ hp_ne, Polynomial.roots_pow, Polynomial.roots_X] at hr
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton,
    Multiset.nsmul_singleton] at hr
  exact hr

private lemma map_erase_zero_adjEigenvalues_top {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [inst : DecidableRel (⊤ : SimpleGraph V).Adj] :
    (Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V))).val.map
        (⊤ : SimpleGraph V).adjEigenvalues =
      Multiset.replicate (Fintype.card V - 1) (-1) := by
  have hdec : inst = fun a b ↦ SimpleGraph.Top.adjDecidable V a b := Subsingleton.elim _ _
  subst hdec
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hreg : (⊤ : SimpleGraph V).IsRegularOfDegree (Fintype.card V - 1) := fun v ↦ by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    simp_rw [SimpleGraph.top_adj, Finset.filter_ne]
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have h0 : (⊤ : SimpleGraph V).adjEigenvalues i₀ = ((Fintype.card V - 1 : ℕ) : ℝ) :=
    adjEigenvalues_zero_eq_degree_of_regular hreg
  have hcp := ((⊤ : SimpleGraph V).charpoly_adjMatrix_real_eq_prod).symm.trans
    (SimpleGraph.charpoly_adjMatrix_top (V := V) ℝ)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), h0,
    show Polynomial.C ((Fintype.card V - 1 : ℕ) : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ[X]) by simp,
    show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X - Polynomial.C (-1) by
      rw [map_neg, sub_neg_eq_add, map_one]] at hcp
  have hprod := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero _) hcp
  have hp_ne : (∏ i ∈ Finset.univ.erase i₀,
      (Polynomial.X - Polynomial.C ((⊤ : SimpleGraph V).adjEigenvalues i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hr := congrArg Polynomial.roots hprod
  rw [Polynomial.roots_prod _ _ hp_ne, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton] at hr
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
  exact hr

/-- `(⊥ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂)` coincides with Mathlib's
`completeBipartiteGraph V₁ V₂`. -/
theorem bot_join_bot_eq_completeBipartiteGraph (V₁ V₂ : Type*) :
    (⊥ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂) = completeBipartiteGraph V₁ V₂ := by
  ext (u₁ | u₂) (v₁ | v₂) <;> simp

/-- Spectrum of `RD_α` for `(⊥ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂)`. -/
theorem genReciprocalDistSpectrum_bot_join_bot {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₁] [Nonempty V₂] (α : ℝ) :
    let a : ℝ := Fintype.card V₁
    let b : ℝ := Fintype.card V₂
    let n : ℝ := a + b
    let rad : ℝ := (α - 1 / 2) ^ 2 * (a - b) ^ 2 + 4 * (1 - α) ^ 2 * a * b
    genReciprocalDistSpectrum α ((⊥ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂)) =
      (((α + 1 / 2) * n - 1 + Real.sqrt rad) / 2) ::ₘ
        (((α + 1 / 2) * n - 1 - Real.sqrt rad) / 2) ::ₘ
        (Multiset.replicate (Fintype.card V₁ - 1) ((α * (n + b) - 1) / 2) +
          Multiset.replicate (Fintype.card V₂ - 1) ((α * (n + a) - 1) / 2)) := by
  classical
  intro a b n rad
  have hspec := genReciprocalDistSpectrum_join_of_regular
    (SimpleGraph.IsRegularOfDegree.bot (V := V₁))
    (SimpleGraph.IsRegularOfDegree.bot (V := V₂)) α
  dsimp only at hspec
  rw [hspec]
  have hm₁ : ((Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₁))).val.map fun j ↦
      (α * (n + b + (0 : ℕ)) + (1 - α) * (⊥ : SimpleGraph V₁).adjEigenvalues j - 1) / 2) =
      Multiset.replicate (Fintype.card V₁ - 1) ((α * (n + b) - 1) / 2) := by
    have h := congrArg (Multiset.map fun x : ℝ ↦ (α * (n + b + (0 : ℕ)) + (1 - α) * x - 1) / 2)
      (map_erase_zero_adjEigenvalues_bot (V := V₁))
    rw [Multiset.map_map, Multiset.map_replicate] at h
    simpa [Function.comp_def] using h
  have hm₂ : ((Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₂))).val.map fun k ↦
      (α * (n + a + (0 : ℕ)) + (1 - α) * (⊥ : SimpleGraph V₂).adjEigenvalues k - 1) / 2) =
      Multiset.replicate (Fintype.card V₂ - 1) ((α * (n + a) - 1) / 2) := by
    have h := congrArg (Multiset.map fun x : ℝ ↦ (α * (n + a + (0 : ℕ)) + (1 - α) * x - 1) / 2)
      (map_erase_zero_adjEigenvalues_bot (V := V₂))
    rw [Multiset.map_map, Multiset.map_replicate] at h
    simpa [Function.comp_def] using h
  simp_rw [show (Fintype.card V₁ : ℝ) = a from rfl, show (Fintype.card V₂ : ℝ) = b from rfl,
    show a + b = n from rfl, hm₁, hm₂]
  have hrad : (α * b + a / 2 + (0 : ℕ) / 2 - 1 / 2 - (α * a + b / 2 + (0 : ℕ) / 2 - 1 / 2)) ^ 2 +
      4 * (1 - α) ^ 2 * a * b = rad := by dsimp [rad]; ring
  have hsum : α * b + a / 2 + (0 : ℕ) / 2 - 1 / 2 + (α * a + b / 2 + (0 : ℕ) / 2 - 1 / 2) =
      (α + 1 / 2) * n - 1 := by dsimp [n]; ring
  rw [hrad, hsum]

/-- **Spectrum of `RD_α(K_{a,b})`** on `completeBipartiteGraph V₁ V₂`. -/
theorem genReciprocalDistSpectrum_completeBipartiteGraph {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₁] [Nonempty V₂] (α : ℝ) :
    let a : ℝ := Fintype.card V₁
    let b : ℝ := Fintype.card V₂
    let n : ℝ := a + b
    let rad : ℝ := (α - 1 / 2) ^ 2 * (a - b) ^ 2 + 4 * (1 - α) ^ 2 * a * b
    genReciprocalDistSpectrum α (completeBipartiteGraph V₁ V₂) =
      (((α + 1 / 2) * n - 1 + Real.sqrt rad) / 2) ::ₘ
        (((α + 1 / 2) * n - 1 - Real.sqrt rad) / 2) ::ₘ
        (Multiset.replicate (Fintype.card V₁ - 1) ((α * (n + b) - 1) / 2) +
          Multiset.replicate (Fintype.card V₂ - 1) ((α * (n + a) - 1) / 2)) := by
  rw [← bot_join_bot_eq_completeBipartiteGraph]
  exact genReciprocalDistSpectrum_bot_join_bot α

/-- **Spectral radius of `RD_α(K_{a,b})`** (`0 ≤ α ≤ 1`) on `completeBipartiteGraph V₁ V₂`. -/
theorem genReciprocalDistSpectralRadius_completeBipartiteGraph {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₁] [Nonempty V₂]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let a : ℝ := Fintype.card V₁
    let b : ℝ := Fintype.card V₂
    let n : ℝ := a + b
    genReciprocalDistSpectralRadius α (completeBipartiteGraph V₁ V₂) =
      ((α + 1 / 2) * n - 1 +
        Real.sqrt ((α - 1 / 2) ^ 2 * (a - b) ^ 2 + 4 * (1 - α) ^ 2 * a * b)) / 2 := by
  classical
  intro a b n
  rw [← bot_join_bot_eq_completeBipartiteGraph]
  have hrad_join := genReciprocalDistSpectralRadius_join_of_regular
    (SimpleGraph.IsRegularOfDegree.bot (V := V₁))
    (SimpleGraph.IsRegularOfDegree.bot (V := V₂)) hα0 hα1
  dsimp only at hrad_join
  rw [hrad_join]
  simp_rw [show (Fintype.card V₁ : ℝ) = a from rfl, show (Fintype.card V₂ : ℝ) = b from rfl]
  have hrad : (α * b + a / 2 + (0 : ℕ) / 2 - 1 / 2 - (α * a + b / 2 + (0 : ℕ) / 2 - 1 / 2)) ^ 2 +
      4 * (1 - α) ^ 2 * a * b =
      (α - 1 / 2) ^ 2 * (a - b) ^ 2 + 4 * (1 - α) ^ 2 * a * b := by ring
  rw [hrad]; dsimp [n]; ring

/-- The *complete split graph* $CS_{a,b} = K_a \vee \overline{K_b}$ on `V₁ ⊕ V₂`. -/
@[nolint defsWithUnderscore]
def completeSplitGraph (V₁ V₂ : Type*) : SimpleGraph (V₁ ⊕ V₂) :=
  (⊤ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂)

theorem completeSplitGraph_def (V₁ V₂ : Type*) :
    completeSplitGraph V₁ V₂ = (⊤ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂) := by rfl

/-- **Spectrum of `RD_α(CS_{a,b})`** on `completeSplitGraph V₁ V₂`. -/
theorem genReciprocalDistSpectrum_completeSplitGraph {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₁] [Nonempty V₂] (α : ℝ) :
    let a : ℝ := Fintype.card V₁
    let b : ℝ := Fintype.card V₂
    let n : ℝ := a + b
    let rad : ℝ := ((α - 1) * (a - b) - b / 2 + 1 / 2) ^ 2 + 4 * (1 - α) ^ 2 * a * b
    genReciprocalDistSpectrum α (completeSplitGraph V₁ V₂) =
      (((α + 1) * n - b / 2 - 3 / 2 + Real.sqrt rad) / 2) ::ₘ
        (((α + 1) * n - b / 2 - 3 / 2 - Real.sqrt rad) / 2) ::ₘ
        (Multiset.replicate (Fintype.card V₁ - 1) (α * n - 1) +
          Multiset.replicate (Fintype.card V₂ - 1) ((α * (n + a) - 1) / 2)) := by
  classical
  intro a b n rad
  rw [completeSplitGraph_def]
  have hspec := genReciprocalDistSpectrum_join_of_regular
    (SimpleGraph.IsRegularOfDegree.top (V := V₁))
    (SimpleGraph.IsRegularOfDegree.bot (V := V₂)) α
  dsimp only at hspec
  rw [hspec]
  have ha_sub : ((Fintype.card V₁ - 1 : ℕ) : ℝ) = a - 1 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hm₁ : ((Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₁))).val.map fun j ↦
      (α * (n + b + ((Fintype.card V₁ - 1 : ℕ) : ℝ)) +
        (1 - α) * (⊤ : SimpleGraph V₁).adjEigenvalues j - 1) / 2) =
      Multiset.replicate (Fintype.card V₁ - 1) (α * n - 1) := by
    have h := congrArg (Multiset.map fun x : ℝ ↦
        (α * (n + b + ((Fintype.card V₁ - 1 : ℕ) : ℝ)) + (1 - α) * x - 1) / 2)
      (map_erase_zero_adjEigenvalues_top (V := V₁))
    rw [Multiset.map_map, Multiset.map_replicate] at h
    refine h.trans ?_
    congr 1; rw [ha_sub]; dsimp [n]; ring
  have hm₂ : ((Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V₂))).val.map fun k ↦
      (α * (n + a + (0 : ℕ)) + (1 - α) * (⊥ : SimpleGraph V₂).adjEigenvalues k - 1) / 2) =
      Multiset.replicate (Fintype.card V₂ - 1) ((α * (n + a) - 1) / 2) := by
    have h := congrArg (Multiset.map fun x : ℝ ↦ (α * (n + a + (0 : ℕ)) + (1 - α) * x - 1) / 2)
      (map_erase_zero_adjEigenvalues_bot (V := V₂))
    rw [Multiset.map_map, Multiset.map_replicate] at h
    simpa [Function.comp_def] using h
  simp_rw [show (Fintype.card V₁ : ℝ) = a from rfl, show (Fintype.card V₂ : ℝ) = b from rfl,
    show a + b = n from rfl, hm₁, hm₂, ha_sub]
  have hrad : (α * b + a / 2 + (a - 1) / 2 - 1 / 2 - (α * a + b / 2 + (0 : ℕ) / 2 - 1 / 2)) ^ 2 +
      4 * (1 - α) ^ 2 * a * b = rad := by dsimp [rad]; ring
  have hsum : α * b + a / 2 + (a - 1) / 2 - 1 / 2 + (α * a + b / 2 + (0 : ℕ) / 2 - 1 / 2) =
      (α + 1) * n - b / 2 - 3 / 2 := by dsimp [n]; ring
  rw [hrad, hsum]

/-- **Spectral radius of `RD_α(CS_{a,b})`** (`0 ≤ α ≤ 1`) on `completeSplitGraph V₁ V₂`. -/
theorem genReciprocalDistSpectralRadius_completeSplitGraph {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₁] [Nonempty V₂]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let a : ℝ := Fintype.card V₁
    let b : ℝ := Fintype.card V₂
    let n : ℝ := a + b
    genReciprocalDistSpectralRadius α (completeSplitGraph V₁ V₂) =
      ((α + 1) * n - b / 2 - 3 / 2 +
        Real.sqrt (((α - 1) * (a - b) - b / 2 + 1 / 2) ^ 2 + 4 * (1 - α) ^ 2 * a * b)) / 2 := by
  classical
  intro a b n
  rw [completeSplitGraph_def]
  have hrad_join := genReciprocalDistSpectralRadius_join_of_regular
    (SimpleGraph.IsRegularOfDegree.top (V := V₁))
    (SimpleGraph.IsRegularOfDegree.bot (V := V₂)) hα0 hα1
  dsimp only at hrad_join
  rw [hrad_join]
  have ha_sub : ((Fintype.card V₁ - 1 : ℕ) : ℝ) = a - 1 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  simp_rw [show (Fintype.card V₁ : ℝ) = a from rfl,
    show (Fintype.card V₂ : ℝ) = b from rfl, ha_sub]
  have hrad : (α * b + a / 2 + (a - 1) / 2 - 1 / 2 - (α * a + b / 2 + (0 : ℕ) / 2 - 1 / 2)) ^ 2 +
      4 * (1 - α) ^ 2 * a * b =
      ((α - 1) * (a - b) - b / 2 + 1 / 2) ^ 2 + 4 * (1 - α) ^ 2 * a * b := by ring
  rw [hrad]; dsimp [n]; ring

/-- **Spectral radius of `RD_α(⊥ ∨ ⊤)`** (`0 ≤ α ≤ 1`), parameterized by independence part size
`k = |V₁|` and total order `n = |V₁| + |V₂|`. -/
theorem genReciprocalDistSpectralRadius_bot_join_top {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₁] [Nonempty V₂]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let k : ℝ := Fintype.card V₁
    let n : ℝ := (Fintype.card V₁ : ℝ) + Fintype.card V₂
    genReciprocalDistSpectralRadius α ((⊥ : SimpleGraph V₁).join (⊤ : SimpleGraph V₂)) =
      ((1 + α) * n - k / 2 - 3 / 2 +
        Real.sqrt (((1 - α) * n + 2 * α * k - 3 * k / 2 - 1 / 2) ^ 2 +
          4 * (1 - α) ^ 2 * k * (n - k))) / 2 := by
  intro k n
  rw [Iso.genReciprocalDistSpectralRadius_eq
      (SimpleGraph.Iso.joinComm :
        (⊥ : SimpleGraph V₁).join (⊤ : SimpleGraph V₂) ≃g completeSplitGraph V₂ V₁) α,
    ← completeSplitGraph_def, genReciprocalDistSpectralRadius_completeSplitGraph hα0 hα1]
  dsimp only [k, n]
  have hrad : ((α - 1) * ((Fintype.card V₂ : ℝ) - k) - k / 2 + 1 / 2) ^ 2 +
      4 * (1 - α) ^ 2 * (Fintype.card V₂ : ℝ) * k =
      ((1 - α) * (k + (Fintype.card V₂ : ℝ)) + 2 * α * k - 3 * k / 2 - 1 / 2) ^ 2 +
        4 * (1 - α) ^ 2 * k * (k + (Fintype.card V₂ : ℝ) - k) := by ring
  rw [hrad]; ring

/-- The *wheel join graph* $W(n) = K_1 \vee C_{n-1}$ on `Fin 1 ⊕ Fin (n - 1)`. -/
@[nolint defsWithUnderscore]
def wheelJoinGraph (n : ℕ) : SimpleGraph (Fin 1 ⊕ Fin (n - 1)) :=
  (⊤ : SimpleGraph (Fin 1)).join (SimpleGraph.cycleGraph (n - 1))

theorem wheelJoinGraph_def (n : ℕ) :
    wheelJoinGraph n = (⊤ : SimpleGraph (Fin 1)).join (SimpleGraph.cycleGraph (n - 1)) := by rfl

/-- Canonical graph isomorphism between `wheelJoinGraph n` and `SimpleGraph.wheelGraph (n - 1)`. -/
@[nolint defsWithUnderscore]
def wheelJoinGraphIsoWheelGraph (n : ℕ) :
    wheelJoinGraph n ≃g SimpleGraph.wheelGraph (n - 1) where
  toFun
    | Sum.inl _ => none
    | Sum.inr i => some i
  invFun
    | none => Sum.inl 0
    | some i => Sum.inr i
  left_inv
    | Sum.inl i => congrArg Sum.inl (Subsingleton.elim 0 i)
    | Sum.inr _ => rfl
  right_inv
    | none => rfl
    | some _ => rfl
  map_rel_iff' := @fun x y ↦ by
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        rw [wheelJoinGraph_def, Subsingleton.elim i j]
        simp
      | inr j => rw [wheelJoinGraph_def]; simp
    | inr i =>
      cases y with
      | inl j => rw [wheelJoinGraph_def]; simp
      | inr j => rw [wheelJoinGraph_def]; simp

private lemma charpoly_cycleGraph_eq_prod {m : ℕ} (hm : 3 ≤ m) :
    ((SimpleGraph.cycleGraph m).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) *
        ∏ j ∈ Finset.Icc 1 (m - 1),
          (Polynomial.X - Polynomial.C (2 * Real.cos (2 * (j : ℝ) * Real.pi / (m : ℝ)))) := by
  have hm_pos : 0 < m := by omega
  let b := SimpleGraph.cycleFourierBasis m
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k ↦ (b k : Fin m → ℝ) i
  let d : Fin m → ℝ := fun k ↦
    2 * Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq m k : ℝ) / (m : ℝ))
  have hUU : Uᵀ * U = 1 := by
    ext j k
    have horth := orthonormal_iff_ite.mp b.orthonormal j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
    simpa [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using horth
  have hUU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hUU
  have hmul : (SimpleGraph.cycleGraph m).adjMatrix ℝ * U = U * Matrix.diagonal d := by
    ext i k
    have hscale : (b k : Fin m → ℝ) =
        (if k.val = 0 ∨ 2 * k.val = m then 1 / Real.sqrt (m : ℝ) else Real.sqrt (2 / (m : ℝ))) •
          ⇑(SimpleGraph.cycleFourierVec m k) := by
      ext v
      have hba := SimpleGraph.cycleFourierBasis_apply m k
      change (b k : EuclideanSpace ℝ (Fin m)) v = _
      rw [show b k = _ from hba]
      rfl
    have heig : ((SimpleGraph.cycleGraph m).adjMatrix ℝ *ᵥ (b k : Fin m → ℝ)) i =
        d k * (b k : Fin m → ℝ) i := by
      rw [hscale, Matrix.mulVec_smul, SimpleGraph.adjMatrix_mulVec_cycleFourierVec hm k]
      simp [d]; ring
    calc
      ((SimpleGraph.cycleGraph m).adjMatrix ℝ * U) i k
        = ((SimpleGraph.cycleGraph m).adjMatrix ℝ *ᵥ fun v ↦ U v k) i := rfl
      _ = d k * (b k : Fin m → ℝ) i := heig
      _ = (U * Matrix.diagonal d) i k := by simp [U, Matrix.mul_diagonal, mul_comm]
  have hA : (SimpleGraph.cycleGraph m).adjMatrix ℝ = U * Matrix.diagonal d * Uᵀ := by
    calc
      (SimpleGraph.cycleGraph m).adjMatrix ℝ
        = (SimpleGraph.cycleGraph m).adjMatrix ℝ * (U * Uᵀ) := by rw [hUU', Matrix.mul_one]
      _ = ((SimpleGraph.cycleGraph m).adjMatrix ℝ * U) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = U * Matrix.diagonal d * Uᵀ := by rw [hmul]
  have hd_cos : ∀ k : Fin m, d k = 2 * Real.cos (2 * (k.val : ℝ) * Real.pi / (m : ℝ)) := fun k ↦ by
    dsimp only [d]
    rw [SimpleGraph.cycleFourierFreq_apply]
    split_ifs with hk
    · congr 2; ring
    · have hk_le : k.val ≤ m := k.isLt.le
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have harg : 2 * Real.pi * ((m - k.val : ℕ) : ℝ) / (m : ℝ) =
          2 * Real.pi - 2 * (k.val : ℝ) * Real.pi / (m : ℝ) := by
        rw [Nat.cast_sub hk_le]; field_simp [hm_ne]
      rw [harg, Real.cos_two_pi_sub]
  let k₀ : Fin m := ⟨0, hm_pos⟩
  rw [hA, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.charpoly_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
  congr 1
  · rw [hd_cos k₀]; simp [k₀]
  · simp_rw [hd_cos]
    refine Finset.prod_bij (fun (k : Fin m) _ ↦ k.val)
      (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ Fin.ext h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    · have hk0 : k.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0)
      have hklt := k.isLt
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.mem_Icc] at hj
      exact ⟨⟨j, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by simp [k₀] at h; omega,
        Finset.mem_univ _⟩, rfl⟩

private lemma map_erase_zero_adjEigenvalues_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (Finset.univ.erase (⟨0, Fintype.card_pos_iff.mpr ⟨⟨0, by omega⟩⟩⟩ :
        Fin (Fintype.card (Fin m)))).val.map (SimpleGraph.cycleGraph m).adjEigenvalues =
      (Finset.Icc 1 (m - 1)).val.map fun j : ℕ ↦
        2 * Real.cos (2 * (j : ℝ) * Real.pi / (m : ℝ)) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let i₀ : Fin (Fintype.card (Fin m)) := ⟨0, Fintype.card_pos⟩
  have hreg := SimpleGraph.isRegularOfDegree_cycleGraph hm
  have h0 : (SimpleGraph.cycleGraph m).adjEigenvalues i₀ = 2 := by
    rw [adjEigenvalues_zero_eq_degree_of_regular hreg]; simp
  have hcp := ((SimpleGraph.cycleGraph m).charpoly_adjMatrix_real_eq_prod).symm.trans
    (charpoly_cycleGraph_eq_prod hm)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), h0] at hcp
  have hprod := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 2) hcp
  have hp₁ : (∏ i ∈ Finset.univ.erase i₀,
      (Polynomial.X - Polynomial.C ((SimpleGraph.cycleGraph m).adjEigenvalues i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hp₂ : (∏ j ∈ Finset.Icc 1 (m - 1),
      (Polynomial.X - Polynomial.C (2 * Real.cos (2 * (j : ℝ) * Real.pi / (m : ℝ))))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hr := congrArg Polynomial.roots hprod
  rw [Polynomial.roots_prod _ _ hp₁, Polynomial.roots_prod _ _ hp₂] at hr
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
  exact hr

/-- **Spectrum of `RD_α(W(n))`** on `wheelJoinGraph n` for `4 ≤ n`. -/
theorem genReciprocalDistSpectrum_wheelJoinGraph {n : ℕ} (hn : 4 ≤ n) (α : ℝ) :
    let rad : ℝ := (α * ((n : ℝ) - 2) - (n : ℝ) / 2) ^ 2 + 4 * (1 - α) ^ 2 * ((n : ℝ) - 1)
    genReciprocalDistSpectrum α (wheelJoinGraph n) =
      (((α + 1 / 2) * (n : ℝ) + Real.sqrt rad) / 2) ::ₘ
        (((α + 1 / 2) * (n : ℝ) - Real.sqrt rad) / 2) ::ₘ
        ((Finset.Icc 1 (n - 2)).val.map fun j : ℕ ↦
          (α * ((n : ℝ) + 3) - 1 +
            2 * (1 - α) * Real.cos (2 * (j : ℝ) * Real.pi / ((n : ℝ) - 1))) / 2) := by
  classical
  intro rad
  have hm : 3 ≤ n - 1 := by omega
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  rw [wheelJoinGraph_def]
  have hreg₁ : (⊤ : SimpleGraph (Fin 1)).IsRegularOfDegree 0 := fun v ↦ by
    simp [Subsingleton.elim v 0]
  have hreg₂ := SimpleGraph.isRegularOfDegree_cycleGraph hm
  have hspec := genReciprocalDistSpectrum_join_of_regular hreg₁ hreg₂ α
  dsimp only at hspec
  rw [hspec]
  have herase₁ : (Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 1)))).val =
      0 := by
    have : Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 1))) = ∅ := by
      ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
        not_not]
      have hlt : i.val < 1 := i.isLt.trans_le (by simp)
      exact Fin.ext (by simp only; omega)
    rw [this]; rfl
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn_sub : n - 1 - 1 = n - 2 := by omega
  have hm₂ :
      ((Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin (n - 1))))).val.map
        fun k ↦ (α * ((Fintype.card (Fin 1) : ℝ) + (Fintype.card (Fin (n - 1)) : ℝ) +
          (Fintype.card (Fin 1) : ℝ) + (2 : ℕ)) +
          (1 - α) * (SimpleGraph.cycleGraph (n - 1)).adjEigenvalues k - 1) / 2) =
      ((Finset.Icc 1 (n - 2)).val.map fun j : ℕ ↦
        (α * ((n : ℝ) + 3) - 1 +
          2 * (1 - α) * Real.cos (2 * (j : ℝ) * Real.pi / ((n : ℝ) - 1))) / 2) := by
    have h := congrArg (Multiset.map fun x : ℝ ↦
        (α * ((Fintype.card (Fin 1) : ℝ) + (Fintype.card (Fin (n - 1)) : ℝ) +
          (Fintype.card (Fin 1) : ℝ) + (2 : ℕ)) + (1 - α) * x - 1) / 2)
      (map_erase_zero_adjEigenvalues_cycleGraph hm)
    rw [Multiset.map_map, Multiset.map_map, hn_sub] at h
    refine h.trans (Multiset.map_congr rfl fun j _ ↦ ?_)
    simp only [Function.comp_apply, Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, hn1_cast]
    ring
  rw [herase₁, Multiset.map_zero, zero_add, hm₂]
  simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, hn1_cast]
  have hrad : (α * ((n : ℝ) - 1) + 1 / 2 + 0 / 2 - 1 / 2 -
      (α * 1 + ((n : ℝ) - 1) / 2 + 2 / 2 - 1 / 2)) ^ 2 +
      4 * (1 - α) ^ 2 * 1 * ((n : ℝ) - 1) = rad := by dsimp [rad]; ring
  have hsum : α * ((n : ℝ) - 1) + 1 / 2 + 0 / 2 - 1 / 2 +
      (α * 1 + ((n : ℝ) - 1) / 2 + 2 / 2 - 1 / 2) = (α + 1 / 2) * (n : ℝ) := by ring
  rw [hrad, hsum]

/-- **Spectrum of `RD_α` on `SimpleGraph.wheelGraph (n - 1)`** for `4 ≤ n`. -/
theorem genReciprocalDistSpectrum_wheelGraph {n : ℕ} (hn : 4 ≤ n) (α : ℝ) :
    let rad : ℝ := (α * ((n : ℝ) - 2) - (n : ℝ) / 2) ^ 2 + 4 * (1 - α) ^ 2 * ((n : ℝ) - 1)
    genReciprocalDistSpectrum α (SimpleGraph.wheelGraph (n - 1)) =
      (((α + 1 / 2) * (n : ℝ) + Real.sqrt rad) / 2) ::ₘ
        (((α + 1 / 2) * (n : ℝ) - Real.sqrt rad) / 2) ::ₘ
        ((Finset.Icc 1 (n - 2)).val.map fun j : ℕ ↦
          (α * ((n : ℝ) + 3) - 1 +
            2 * (1 - α) * Real.cos (2 * (j : ℝ) * Real.pi / ((n : ℝ) - 1))) / 2) := by
  rw [← Iso.genReciprocalDistSpectrum_eq (wheelJoinGraphIsoWheelGraph n) α]
  exact genReciprocalDistSpectrum_wheelJoinGraph hn α

/-- **Spectral radius of `RD_α(W(n))`** (`0 ≤ α ≤ 1`, `4 ≤ n`) on `wheelJoinGraph n`. -/
theorem genReciprocalDistSpectralRadius_wheelJoinGraph {n : ℕ} (hn : 4 ≤ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    genReciprocalDistSpectralRadius α (wheelJoinGraph n) =
      ((α + 1 / 2) * (n : ℝ) +
        Real.sqrt ((α * ((n : ℝ) - 2) - (n : ℝ) / 2) ^ 2 +
          4 * (1 - α) ^ 2 * ((n : ℝ) - 1))) / 2 := by
  classical
  have hm : 3 ≤ n - 1 := by omega
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have hreg₁ : (⊤ : SimpleGraph (Fin 1)).IsRegularOfDegree 0 := fun v ↦ by
    simp [Subsingleton.elim v 0]
  rw [wheelJoinGraph_def]
  have hrad_join := genReciprocalDistSpectralRadius_join_of_regular hreg₁
    (SimpleGraph.isRegularOfDegree_cycleGraph hm) hα0 hα1
  dsimp only at hrad_join
  rw [hrad_join]
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, hn1_cast]
  have hrad : (α * ((n : ℝ) - 1) + 1 / 2 + 0 / 2 - 1 / 2 -
      (α * 1 + ((n : ℝ) - 1) / 2 + 2 / 2 - 1 / 2)) ^ 2 +
      4 * (1 - α) ^ 2 * 1 * ((n : ℝ) - 1) =
      (α * ((n : ℝ) - 2) - (n : ℝ) / 2) ^ 2 + 4 * (1 - α) ^ 2 * ((n : ℝ) - 1) := by ring
  rw [hrad]; ring

/-- **Spectral radius of `RD_α` on `SimpleGraph.wheelGraph (n - 1)`** (`0 ≤ α ≤ 1`, `4 ≤ n`). -/
theorem genReciprocalDistSpectralRadius_wheelGraph {n : ℕ} (hn : 4 ≤ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    genReciprocalDistSpectralRadius α (SimpleGraph.wheelGraph (n - 1)) =
      ((α + 1 / 2) * (n : ℝ) +
        Real.sqrt ((α * ((n : ℝ) - 2) - (n : ℝ) / 2) ^ 2 +
          4 * (1 - α) ^ 2 * ((n : ℝ) - 1))) / 2 := by
  rw [← Iso.genReciprocalDistSpectralRadius_eq (wheelJoinGraphIsoWheelGraph n) α]
  exact genReciprocalDistSpectralRadius_wheelJoinGraph hn hα0 hα1

end SpecialJoinCorollaries

end Papers.arxiv_2204_03787
