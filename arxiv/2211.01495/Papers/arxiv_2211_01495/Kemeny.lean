/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Albright, Kimberly P. Hadaway, Ari
   Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen, Abigail K. Nix, "On the Edge Derivative
   of the Normalized Laplacian with Applications to Kemeny's Constant", arXiv:2211.01495v1,
   https://arxiv.org/abs/2211.01495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.KemenyPerturbation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2211_01495.TraceSumsAndBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Edge Derivative of Kemeny's Constant, Bounds, and Extremal Conjectures

Formalization of Section 3 of *On the Edge Derivative of the Normalized Laplacian with
Applications to Kemeny's Constant* (`arXiv:2211.01495v1`), under standard Lean axioms:

1. **Analytical Moore–Penrose trace derivative bridge**: for any connected finite simple graph `G`
   and any finite set `E_C` of non-diagonal vertex pairs, the parameterized Kemeny trace
   `t ↦ (paramNormLapMatrix G E_C t).hermitianPseudoInverse.trace` evaluates to
   `G.kemenyConstant` at `t = 0` and has analytical derivative `G.kemenyEdgeDeriv E_C` at `t = 0`.
2. **Spectral representation, linearity, edge-sum vanishing, edge-transitive graphs, and bounds**:
   the Levene–Loizou eigenvalue sum formula, additivity over non-diagonal vertex pairs, vanishing
   of `∑ e ∈ G.edgeFinset, G.kemenyEdgeDeriv {e}`, vanishing along every edge of an
   edge-transitive graph, and universal eigenvalue-sum bounds on `G.kemenyEdgeDeriv {s(x, y)}`.
3. **Unconditional small-order extremal verifications (`n = 2, 3`)**: exact evaluation of
   `maxKemenyEdgeDeriv 3 = 0` (attained on `lollipopGraph 2 1` at its far edge) and
   `minKemenyEdgeDeriv 3 = -3 / 4` (attained on `pathGraph 3` at its leaf-joining non-edge),
   together with the `n = 2` lollipop verification.
4. **Conditional consequences of the extremal conjectures**: tightened lower bound
   `∑_{λ ≠ 0} (-1 / λ^2) ≤ G.kemenyEdgeDeriv {s(x, y)}` assuming
   `SimpleGraph.MaxNormLapEdgeDerivConjecture`, lollipop upper comparison and linear growth
   assuming `SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture`, and path-endpoint lower comparison
   and cubic growth assuming `SimpleGraph.MinKemenyEdgeDerivPathConjecture`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2211_01495`:

- `paramNormLapMatrix_zero_hermitianPseudoInverse_trace`,
  `hasDerivAt_paramNormLapMatrix_hermitianPseudoInverse_trace`,
  `hasDerivAt_paramNormLapMatrix_hermitianPseudoInverse_trace_of_subset_edgeFinset`,
  `hasDerivAt_paramNormLapMatrix_hermitianPseudoInverse_trace_singleton`.
- `kemenyConstant_eq_sum_inv_eigenvalues₀_paper`,
  `kemenyEdgeDeriv_eq_sum_singleton_paper`,
  `kemenyEdgeDeriv_eq_sum_singleton_of_subset_edgeFinset`,
  `sum_edgeFinset_kemenyEdgeDeriv_eq_zero`,
  `kemenyEdgeDeriv_edgeFinset_eq_zero`,
  `kemenyEdgeDeriv_eq_zero_of_isEdgeTransitive`,
  `kemenyEdgeDeriv_bounds`.
- `kemenyEdgeDeriv_lollipopGraph_one_one`,
  `kemenyEdgeDeriv_lollipopGraph_two_one`,
  `kemenyEdgeDeriv_pathGraph_three_endPair`,
  `maxKemenyEdgeDeriv_three`, `minKemenyEdgeDeriv_three`,
  `lollipop_and_path_extremal_three`.
- `kemenyEdgeDeriv_lower_bound_of_maxNormLapEdgeDerivConjecture`,
  `exists_lollipopGraph_ge_of_maxKemenyEdgeDerivLollipopConjecture`,
  `isBigO_maxKemenyEdgeDeriv_of_maxKemenyEdgeDerivLollipopConjecture`,
  `pathGraph_kemenyEdgeDeriv_le_of_minKemenyEdgeDerivPathConjecture`,
  `isBigO_minKemenyEdgeDeriv_of_minKemenyEdgeDerivPathConjecture`,
  `kemenyEdgeDeriv_sandwich_of_extremal_conjectures`.

## Source correspondence

- `main.tex`:
  - Section 3 introduction (lines 888–900):
    `kemenyConstant_eq_sum_inv_eigenvalues₀_paper`,
    `paramNormLapMatrix_zero_hermitianPseudoInverse_trace`,
    `hasDerivAt_paramNormLapMatrix_hermitianPseudoInverse_trace`,
    `hasDerivAt_paramNormLapMatrix_hermitianPseudoInverse_trace_of_subset_edgeFinset`,
    `hasDerivAt_paramNormLapMatrix_hermitianPseudoInverse_trace_singleton`,
    `kemenyEdgeDeriv_eq_sum_singleton_paper`,
    `kemenyEdgeDeriv_eq_sum_singleton_of_subset_edgeFinset`.
  - Theorem `\ref{kprime}` (lines 962–983):
    `sum_edgeFinset_kemenyEdgeDeriv_eq_zero`, `kemenyEdgeDeriv_edgeFinset_eq_zero`.
  - Theorem `\ref{k-prime-complete-biparite-cycle}` (lines 989–995):
    `kemenyEdgeDeriv_eq_zero_of_isEdgeTransitive`.
  - Theorem `\ref{kbounds}` (lines 1003–1026): `kemenyEdgeDeriv_bounds`.
  - Section 3.2 & Section 4 extremal examples and Conjectures `\ref{conj:max_dir_dir}`,
    `\ref{conj:max_K_dir}`, `\ref{conj:min_K_dir}` (lines 879–881, 1032–1163):
    `kemenyEdgeDeriv_lollipopGraph_one_one`, `kemenyEdgeDeriv_lollipopGraph_two_one`,
    `kemenyEdgeDeriv_pathGraph_three_endPair`, `maxKemenyEdgeDeriv_three`,
    `minKemenyEdgeDeriv_three`, `lollipop_and_path_extremal_three`,
    `kemenyEdgeDeriv_lower_bound_of_maxNormLapEdgeDerivConjecture`,
    `exists_lollipopGraph_ge_of_maxKemenyEdgeDerivLollipopConjecture`,
    `isBigO_maxKemenyEdgeDeriv_of_maxKemenyEdgeDerivLollipopConjecture`,
    `pathGraph_kemenyEdgeDeriv_le_of_minKemenyEdgeDerivPathConjecture`,
    `isBigO_minKemenyEdgeDeriv_of_minKemenyEdgeDerivPathConjecture`,
    `kemenyEdgeDeriv_sandwich_of_extremal_conjectures`.
-/

public section

noncomputable section

open Filter Finset Matrix Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2211_01495

/-! ### 1. Analytical `HasDerivAt` Bridge for Parameterized Kemeny's Constant -/

section AnalyticalBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At `t = 0`, the Moore–Penrose pseudoinverse trace of `paramNormLapMatrix G E_C 0` equals
`G.kemenyConstant` on any connected finite simple graph `G`. -/
theorem paramNormLapMatrix_zero_hermitianPseudoInverse_trace
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (E_C : Finset (Sym2 V)) :
    (paramNormLapMatrix G E_C 0).hermitianPseudoInverse.trace = G.kemenyConstant := by
  rw [paramNormLapMatrix_zero, (G.kemenyConstant_eq_trace_hermitianPseudoInverse_normLapMatrix
    hconn).symm]

private lemma sum_paramAdjMatrix_eq_paramDeg (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (t : ℝ) (u : V) :
    ∑ v : V, paramAdjMatrix G E_C t u v = paramDeg G E_C t u := by
  simp only [paramAdjMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum, paramDeg_apply]
  congr 1
  · rw [G.degree_eq_sum_if_adj]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [SimpleGraph.adjMatrix_apply]
  · congr 1
    rw [SimpleGraph.pairDeg_def, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun v _ ↦ by simp [SimpleGraph.pairAdjMatrix_apply]

private lemma paramNormLapMatrix_mulVec_sqrtParamDeg (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) {t : ℝ} (hpos : ∀ u : V, 0 < paramDeg G E_C t u) :
    paramNormLapMatrix G E_C t *ᵥ (fun u ↦ Real.sqrt (paramDeg G E_C t u)) = 0 := by
  let w : V → ℝ := fun u ↦ Real.sqrt (paramDeg G E_C t u)
  ext u
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hterm : ∀ v : V, paramNormLapMatrix G E_C t u v * w v =
      (if u = v then w u else 0) - (w u)⁻¹ * paramAdjMatrix G E_C t u v := fun v ↦ by
    have hpu : paramDeg G E_C t u ≠ 0 := (hpos u).ne'
    have hwv : w v ≠ 0 := (Real.sqrt_pos.mpr (hpos v)).ne'
    rw [paramNormLapMatrix_apply]
    change ((if u = v then if paramDeg G E_C t u = 0 then (0 : ℝ) else 1 else 0) -
        (w u)⁻¹ * paramAdjMatrix G E_C t u v * (w v)⁻¹) * w v = _
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, hpu, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hwv, mul_one]
    · simp only [huv, ↓reduceIte, zero_sub, neg_mul, mul_assoc, inv_mul_cancel₀ hwv, mul_one]
  change ∑ v : V, paramNormLapMatrix G E_C t u v * w v = 0
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, sum_paramAdjMatrix_eq_paramDeg]
  have hwu : w u ≠ 0 := (Real.sqrt_pos.mpr (hpos u)).ne'
  rw [← Real.mul_self_sqrt (hpos u).le, ← mul_assoc, inv_mul_cancel₀ hwu, one_mul, sub_self]

omit [DecidableEq V] in
private lemma rankOneProj_props {x : V → ℝ} (hdot : dotProduct x x ≠ 0) :
    let P : Matrix V V ℝ := (dotProduct x x)⁻¹ • Matrix.vecMulVec x x
    P.IsSymm ∧ P.IsHermitian ∧ P * P = P ∧ P.trace = 1 := by
  intro P
  have hsymm : P.IsSymm := by ext u v; simp [P, Matrix.vecMulVec_apply, mul_comm]
  have hHerm : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsymm
  have hidem : P * P = P := by
    ext u v
    simp only [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hsum : ∑ k : V, (dotProduct x x)⁻¹ * (x u * x k) * ((dotProduct x x)⁻¹ * (x k * x v)) =
        ((dotProduct x x)⁻¹ * (dotProduct x x)⁻¹ * (x u * x v)) * ∑ k : V, x k * x k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    change (dotProduct x x)⁻¹ * (dotProduct x x)⁻¹ * (x u * x v) * dotProduct x x = _
    field_simp [hdot]
  have htr : P.trace = 1 := by
    simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hdot
  exact ⟨hsymm, hHerm, hidem, htr⟩

private lemma hermitianPseudoInverse_eq_inv_sub_of_proj {L P : Matrix V V ℝ}
    (hL : L.IsHermitian) (hP : P.IsHermitian) (hP_idem : P * P = P)
    (hLP : L * P = 0) (hPL : P * L = 0) (hu : IsUnit (L + P)) :
    L.hermitianPseudoInverse = (L + P)⁻¹ - P ∧
      L.hermitianPseudoInverse * P = 0 ∧ P * L.hermitianPseudoInverse = 0 := by
  let M := L + P
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hu
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMP : M * P = P := by rw [show M = L + P from rfl, Matrix.add_mul, hLP, hP_idem, zero_add]
  have hPM : P * M = P := by rw [show M = L + P from rfl, Matrix.mul_add, hPL, hP_idem, zero_add]
  have hMinvP : M⁻¹ * P = P := by
    nth_rw 1 [← hMP]; rw [← Matrix.mul_assoc, hMinvM, Matrix.one_mul]
  have hPMinv : P * M⁻¹ = P := by
    nth_rw 1 [← hPM]; rw [Matrix.mul_assoc, hMM, Matrix.mul_one]
  let D := M⁻¹ - P
  have hL_eq : L = M - P := by simp [M]
  have hLD : L * D = 1 - P := by
    rw [hL_eq]; dsimp only [D]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hMM, hMP, hPMinv, hP_idem]; abel
  have hDL : D * L = 1 - P := by
    rw [hL_eq]; dsimp only [D]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hMinvM, hMinvP, hPM, hP_idem]; abel
  have h1 : L * D * L = L := by rw [hLD, Matrix.sub_mul, Matrix.one_mul, hPL, sub_zero]
  have h2 : D * L * D = D := by
    rw [hDL, Matrix.sub_mul, Matrix.one_mul]; dsimp only [D]
    rw [Matrix.mul_sub, hPMinv, hP_idem]; abel
  have hHerm1P : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hP
  have hpseud : L.hermitianPseudoInverse = D :=
    (Matrix.eq_hermitianPseudoInverse_of_penrose hL h1 h2 (hLD ▸ hHerm1P) (hDL ▸ hHerm1P)).symm
  refine ⟨hpseud, ?_, ?_⟩
  · rw [hpseud]; dsimp only [D]; rw [Matrix.sub_mul, hMinvP, hP_idem, sub_self]
  · rw [hpseud]; dsimp only [D]; rw [Matrix.mul_sub, hPMinv, hP_idem, sub_self]

private lemma isUnit_normLapMatrix_add_proj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) [Nontrivial V] :
    let w₀ : V → ℝ := fun u ↦ Real.sqrt (G.degree u)
    IsUnit (G.normLapMatrix + (dotProduct w₀ w₀)⁻¹ • Matrix.vecMulVec w₀ w₀) := by
  intro w₀
  let P₀ : Matrix V V ℝ := (dotProduct w₀ w₀)⁻¹ • Matrix.vecMulVec w₀ w₀
  obtain ⟨u₀⟩ := hconn.nonempty
  have hw₀_pos : ∀ u : V, 0 < w₀ u := fun u ↦
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected_nontrivial hconn u))
  have hdot_pos : 0 < dotProduct w₀ w₀ :=
    Finset.sum_pos (fun u _ ↦ mul_pos (hw₀_pos u) (hw₀_pos u)) ⟨u₀, Finset.mem_univ u₀⟩
  have hker : ∀ y : V → ℝ, (G.normLapMatrix + P₀) *ᵥ y = 0 → y = 0 := by
    intro y hy
    have h0 : dotProduct y ((G.normLapMatrix + P₀) *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
    rw [Matrix.add_mulVec, dotProduct_add] at h0
    have hS_nn : 0 ≤ dotProduct y (G.normLapMatrix *ᵥ y) := by
      simpa using G.posSemidef_normLapMatrix.dotProduct_mulVec_nonneg y
    have hP_eq : dotProduct y (P₀ *ᵥ y) = (dotProduct w₀ w₀)⁻¹ * (dotProduct w₀ y) ^ 2 := by
      simp only [P₀, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hP_nn : 0 ≤ dotProduct y (P₀ *ᵥ y) := by rw [hP_eq]; positivity
    have hmv0 : G.normLapMatrix *ᵥ y = 0 :=
      G.posSemidef_normLapMatrix.dotProduct_mulVec_zero_iff.mp (by simpa using (by linarith :
        dotProduct y (G.normLapMatrix *ᵥ y) = 0))
    have hadj_eq := (G.normLapMatrix_mulVec_eq_zero_iff y).mp hmv0
    have hreach : ∀ u : V, G.Reachable u₀ u → y u / w₀ u = y u₀ / w₀ u₀ := by
      intro u ⟨p⟩; induction p with
      | nil => rfl
      | @cons a b _ hab _ ih => exact ih.trans (hadj_eq a b hab).symm
    let c : ℝ := y u₀ / w₀ u₀
    have hy_eq : ∀ u : V, y u = c * w₀ u := fun u ↦
      (div_eq_iff (hw₀_pos u).ne').mp (hreach u (hconn u₀ u))
    have hwy : dotProduct w₀ y = c * dotProduct w₀ w₀ := by
      simp only [dotProduct, hy_eq]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hPy0 : dotProduct y (P₀ *ᵥ y) = 0 := by linarith
    rw [hP_eq, hwy] at hPy0
    have hsq0 : (c * dotProduct w₀ w₀) ^ 2 = 0 :=
      (mul_eq_zero.mp hPy0).resolve_left (inv_ne_zero hdot_pos.ne')
    have hc0 : c = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).resolve_right hdot_pos.ne'
    ext u; rw [hy_eq u, hc0, zero_mul, Pi.zero_apply]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hy_ne (hker y hy0)

omit [Fintype V] [DecidableEq V] in
private lemma tendsto_sum_local {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hjs ih =>
    simp_rw [Finset.sum_insert hjs]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Fintype V] [DecidableEq V] in
private lemma continuousAt_prod_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) t₀) :
    ContinuousAt (fun t ↦ ∏ i ∈ s, f i t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert j s hjs ih =>
    simp_rw [Finset.prod_insert hjs]
    exact (hf j (Finset.mem_insert_self j s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Fintype V] [DecidableEq V] in
private lemma hasDerivAt_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ}
    {t₀ : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (0 : ℝ)
  | @insert j s hjs ih =>
    simp_rw [Finset.sum_insert hjs]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_det_of_entries {A : ℝ → Matrix V V ℝ}
    (hA : ∀ i j : V, ContinuousAt (fun t ↦ A t i j) 0) :
    ContinuousAt (fun t ↦ (A t).det) 0 := by
  simp_rw [Matrix.det_apply']
  exact tendsto_sum_local _ fun σ _ ↦ continuousAt_const.mul
    (continuousAt_prod_local _ fun i _ ↦ hA (σ i) i)

private lemma hasDerivAt_matrix_inv_trace {M : ℝ → Matrix V V ℝ} {M' : Matrix V V ℝ}
    (hM : ∀ i j : V, HasDerivAt (fun t ↦ M t i j) (M' i j) 0) (hu : IsUnit (M 0)) :
    (∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (M t)) ∧
      HasDerivAt (fun t ↦ ((M t)⁻¹).trace) (-((M 0)⁻¹ * M' * (M 0)⁻¹).trace) 0 := by
  have hcont_det : ContinuousAt (fun t ↦ (M t).det) 0 :=
    continuousAt_det_of_entries fun i j ↦ (hM i j).continuousAt
  have hdet0 : (M 0).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (M 0)).mp hu)
  have hev_det : ∀ᶠ t in 𝓝 (0 : ℝ), (M t).det ≠ 0 := hcont_det.eventually_ne hdet0
  refine ⟨hev_det.mono fun t ht ↦
    (Matrix.isUnit_iff_isUnit_det (M t)).mpr (isUnit_iff_ne_zero.mpr ht), ?_⟩
  have hcont_adj : ∀ i j : V, ContinuousAt (fun t ↦ (M t).adjugate i j) 0 := fun i j ↦ by
    simp_rw [Matrix.adjugate_apply]
    refine continuousAt_det_of_entries fun r c ↦ ?_
    by_cases hrj : r = j
    · subst hrj; simp [continuousAt_const]
    · simp [hrj, (hM r c).continuousAt]
  have hcont_inv : ∀ i j : V, ContinuousAt (fun t ↦ (M t)⁻¹ i j) 0 := fun i j ↦ by
    have heq : (fun t ↦ (M t)⁻¹ i j) = fun t ↦ ((M t).det)⁻¹ * (M t).adjugate i j := by
      funext t; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [heq]; exact (hcont_det.inv₀ hdet0).mul (hcont_adj i j)
  rw [hasDerivAt_iff_tendsto_slope]
  let G_fn : ℝ → ℝ := fun t ↦
    -∑ i : V, ∑ k : V, ∑ l : V, (M t)⁻¹ i k * slope (fun s ↦ M s k l) 0 t * (M 0)⁻¹ l i
  have hev_eq : G_fn =ᶠ[𝓝[≠] (0 : ℝ)] slope (fun t ↦ ((M t)⁻¹).trace) 0 := by
    filter_upwards [hev_det.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht _
    have hMt_inv : (M t)⁻¹ * M t = 1 := Matrix.nonsing_inv_mul (M t) (isUnit_iff_ne_zero.mpr ht)
    have hM0_inv : M 0 * (M 0)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (M 0) (isUnit_iff_ne_zero.mpr hdet0)
    have hdiff : (M t)⁻¹ - (M 0)⁻¹ = -((M t)⁻¹ * (M t - M 0) * (M 0)⁻¹) := by
      calc (M t)⁻¹ - (M 0)⁻¹
          = (M t)⁻¹ * (M 0 * (M 0)⁻¹) - ((M t)⁻¹ * M t) * (M 0)⁻¹ := by
            rw [hM0_inv, hMt_inv, Matrix.mul_one, Matrix.one_mul]
        _ = -((M t)⁻¹ * (M t - M 0) * (M 0)⁻¹) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]; abel
    dsimp only [G_fn]
    simp only [slope_def_field, sub_zero, Matrix.trace, Matrix.diag_apply]
    have htr_sub : (∑ i : V, (M t)⁻¹ i i - ∑ i : V, (M 0)⁻¹ i i) / t =
        ∑ i : V, ((M t)⁻¹ - (M 0)⁻¹) i i / t := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]; rfl
    rw [htr_sub, hdiff]
    simp only [Matrix.neg_apply, neg_div, Finset.sum_neg_distrib, Matrix.mul_apply,
      Matrix.sub_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    simp_rw [Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  refine Tendsto.congr' hev_eq ?_
  have hlim : Tendsto G_fn (𝓝[≠] (0 : ℝ))
      (𝓝 (-∑ i : V, ∑ k : V, ∑ l : V, (M 0)⁻¹ i k * M' k l * (M 0)⁻¹ l i)) := by
    refine Tendsto.neg (tendsto_sum_local _ fun i _ ↦ tendsto_sum_local _ fun k _ ↦
      tendsto_sum_local _ fun l _ ↦ ?_)
    exact (((hcont_inv i k).tendsto.mono_left nhdsWithin_le_nhds).mul
      (hasDerivAt_iff_tendsto_slope.mp (hM k l))).mul tendsto_const_nhds
  have hlim_eq : -∑ i : V, ∑ k : V, ∑ l : V, (M 0)⁻¹ i k * M' k l * (M 0)⁻¹ l i =
      -((M 0)⁻¹ * M' * (M 0)⁻¹).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rwa [hlim_eq] at hlim

/-- **Analytical edge derivative of Kemeny's constant**: for any connected finite simple graph `G`
and any finite set `E_C` of non-diagonal vertex pairs, the parameterized Moore–Penrose trace
`t ↦ (paramNormLapMatrix G E_C t).hermitianPseudoInverse.trace` is differentiable at `t = 0` with
derivative `G.kemenyEdgeDeriv E_C`. -/
theorem hasDerivAt_paramNormLapMatrix_hermitianPseudoInverse_trace
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (E_C : Finset (Sym2 V)) (hEC : ∀ e ∈ E_C, ¬ e.IsDiag) :
    HasDerivAt (fun t ↦ (paramNormLapMatrix G E_C t).hermitianPseudoInverse.trace)
      (G.kemenyEdgeDeriv E_C) 0 := by
  by_cases hnt : Nontrivial V
  · obtain ⟨u₀⟩ := hconn.nonempty
    have hdeg : ∀ u : V, 0 < G.degree u := degree_pos_of_connected_nontrivial hconn
    let w : ℝ → V → ℝ := fun t u ↦ Real.sqrt (paramDeg G E_C t u)
    let s : ℝ → ℝ := fun t ↦ dotProduct (w t) (w t)
    let P₀ : ℝ → Matrix V V ℝ := fun t ↦ (s t)⁻¹ • Matrix.vecMulVec (w t) (w t)
    let L : ℝ → Matrix V V ℝ := fun t ↦ paramNormLapMatrix G E_C t
    let M : ℝ → Matrix V V ℝ := fun t ↦ L t + P₀ t
    have hev_deg : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u : V, 0 < paramDeg G E_C t u := by
      rw [eventually_all]; intro u
      have hc : Continuous (fun t ↦ paramDeg G E_C t u) := by
        have heq : (fun t ↦ paramDeg G E_C t u) =
            fun t ↦ (G.degree u : ℝ) + t * (SimpleGraph.pairDeg E_C u : ℝ) := by
          funext t; exact paramDeg_apply G E_C t u
        rw [heq]; fun_prop
      exact (isOpen_lt continuous_const hc).mem_nhds (by simp [hdeg u])
    let w' : V → ℝ := fun u ↦ (2 * w 0 u)⁻¹ * (SimpleGraph.pairDeg E_C u : ℝ)
    have hw_deriv : ∀ u : V, HasDerivAt (fun t ↦ w t u) (w' u) 0 := fun u ↦ by
      have hd : HasDerivAt (fun t ↦ paramDeg G E_C t u) (SimpleGraph.pairDeg E_C u : ℝ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          (SimpleGraph.pairDeg E_C u : ℝ)).const_add (G.degree u : ℝ)
      have h0 : paramDeg G E_C 0 u ≠ 0 := by simp [(Nat.cast_pos.mpr (hdeg u)).ne']
      convert hd.sqrt h0 using 1; dsimp only [w, w']; ring
    have hs0_pos : 0 < s 0 := Finset.sum_pos (fun u _ ↦ by
      have hwu : 0 < w 0 u := by dsimp only [w]; simp [Real.sqrt_pos, Nat.cast_pos.mpr (hdeg u)]
      exact mul_pos hwu hwu) ⟨u₀, Finset.mem_univ u₀⟩
    let s' : ℝ := ∑ u : V, (w' u * w 0 u + w 0 u * w' u)
    have hs_deriv : HasDerivAt s s' 0 :=
      hasDerivAt_sum_local Finset.univ fun u _ ↦ (hw_deriv u).mul (hw_deriv u)
    let P₀' : Matrix V V ℝ := Matrix.of fun i j ↦
      (-s' / (s 0) ^ 2) * (w 0 i * w 0 j) + (s 0)⁻¹ * (w' i * w 0 j + w 0 i * w' j)
    have hP₀_deriv : ∀ i j : V, HasDerivAt (fun t ↦ P₀ t i j) (P₀' i j) 0 := fun i j ↦ by
      have h1 : HasDerivAt (fun t ↦ (s t)⁻¹) (-s' / (s 0) ^ 2) 0 := hs_deriv.inv hs0_pos.ne'
      have h2 : HasDerivAt (fun t ↦ w t i * w t j) (w' i * w 0 j + w 0 i * w' j) 0 :=
        (hw_deriv i).mul (hw_deriv j)
      convert h1.mul h2 using 1
      · funext t; simp [P₀, Matrix.vecMulVec_apply]
      · simp [P₀']
    have hL_deriv : ∀ i j : V, HasDerivAt (fun t ↦ L t i j) (G.normLapDeriv E_C i j) 0 :=
      fun i j ↦ hasDerivAt_paramNormLapMatrix G E_C (fun u _ _ _ ↦ hdeg u) i j
    have hM_deriv : ∀ i j : V,
        HasDerivAt (fun t ↦ M t i j) ((G.normLapDeriv E_C + P₀') i j) 0 :=
      fun i j ↦ (hL_deriv i j).add (hP₀_deriv i j)
    have hw0_eq : w 0 = fun u ↦ Real.sqrt (G.degree u) := by ext u; simp [w]
    have hu0 : IsUnit (M 0) := by
      dsimp only [M, L, P₀, s]; rw [paramNormLapMatrix_zero, hw0_eq]
      exact isUnit_normLapMatrix_add_proj hconn
    obtain ⟨hev_unit, hMinv_deriv⟩ := hasDerivAt_matrix_inv_trace hM_deriv hu0
    have hproj_props : ∀ t : ℝ, (∀ u : V, 0 < paramDeg G E_C t u) → IsUnit (M t) →
        (L t).hermitianPseudoInverse = (M t)⁻¹ - P₀ t ∧
          (L t).hermitianPseudoInverse * P₀ t = 0 ∧
          P₀ t * (L t).hermitianPseudoInverse = 0 ∧
          P₀ t * P₀ t = P₀ t ∧ (P₀ t).trace = 1 := by
      intro t hpos hut
      have hst : s t ≠ 0 := (Finset.sum_pos (fun u _ ↦ by
        have hw_pos : 0 < w t u := Real.sqrt_pos.mpr (hpos u)
        exact mul_pos hw_pos hw_pos) ⟨u₀, Finset.mem_univ u₀⟩).ne'
      obtain ⟨hPsymm, hPHerm, hPidem, hPtr⟩ := rankOneProj_props hst
      have hLw : L t *ᵥ w t = 0 := paramNormLapMatrix_mulVec_sqrtParamDeg G E_C hpos
      have hLP : L t * P₀ t = 0 := by
        ext u v
        simp only [P₀, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
          Matrix.zero_apply]
        have hsum : ∑ k : V, L t u k * ((s t)⁻¹ * (w t k * w t v)) =
            (s t)⁻¹ * ((L t *ᵥ w t) u * w t v) := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum, hLw, Pi.zero_apply, zero_mul, mul_zero]
      have hPL : P₀ t * L t = 0 := by
        have hsymmL : (L t)ᵀ = L t := isSymm_paramNormLapMatrix G E_C t
        have hsymmP : (P₀ t)ᵀ = P₀ t := hPsymm
        rw [← hsymmL, ← hsymmP, ← Matrix.transpose_mul, hLP, Matrix.transpose_zero]
      obtain ⟨hpseud, hSP, hPS⟩ := hermitianPseudoInverse_eq_inv_sub_of_proj
        (isHermitian_paramNormLapMatrix G E_C t) hPHerm hPidem hLP hPL hut
      exact ⟨hpseud, hSP, hPS, hPidem, hPtr⟩
    have hev_trace : (fun t ↦ (L t).hermitianPseudoInverse.trace) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ ((M t)⁻¹).trace - 1 := by
      filter_upwards [hev_deg, hev_unit] with t ht_deg ht_unit
      obtain ⟨hpseud, _, _, _, hPtr⟩ := hproj_props t ht_deg ht_unit
      rw [hpseud, Matrix.trace_sub, hPtr]
    obtain ⟨hpseud0, hSP0, hPS0, hP0_idem, _⟩ := hproj_props 0 (fun u ↦ by simp [hdeg u]) hu0
    have hL0 : L 0 = G.normLapMatrix := paramNormLapMatrix_zero G E_C
    let SPlus := G.normLapMatrix.hermitianPseudoInverse
    have hM0_inv : (M 0)⁻¹ = SPlus + P₀ 0 := by
      have hp : SPlus = (M 0)⁻¹ - P₀ 0 := by simpa [SPlus, hL0] using hpseud0
      rw [hp, sub_add_cancel]
    have hSP0' : SPlus * P₀ 0 = 0 := by simpa [SPlus, hL0] using hSP0
    have hPS0' : P₀ 0 * SPlus = 0 := by simpa [SPlus, hL0] using hPS0
    have hM0_inv_sq : (M 0)⁻¹ ^ 2 = SPlus ^ 2 + P₀ 0 := by
      rw [hM0_inv, sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← sq, hSP0', hPS0',
        hP0_idem]
      abel
    have hP0_idem_deriv : P₀ 0 * P₀' + P₀' * P₀ 0 = P₀' := by
      ext i j
      have hmul_deriv : HasDerivAt (fun t ↦ (P₀ t * P₀ t) i j)
          ((P₀ 0 * P₀' + P₀' * P₀ 0) i j) 0 := by
        simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
        convert hasDerivAt_sum_local Finset.univ
          (fun k _ ↦ (hP₀_deriv i k).mul (hP₀_deriv k j)) using 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hev_idem : (fun t ↦ (P₀ t * P₀ t) i j) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ P₀ t i j := by
        filter_upwards [hev_deg, hev_unit] with t ht_deg ht_unit
        rw [(hproj_props t ht_deg ht_unit).2.2.2.1]
      exact (hmul_deriv.congr_of_eventuallyEq hev_idem.symm).unique (hP₀_deriv i j)
    have hPtr_deriv0 : P₀'.trace = 0 := by
      have htr_d : HasDerivAt (fun t ↦ (P₀ t).trace) P₀'.trace 0 :=
        hasDerivAt_sum_local Finset.univ fun i _ ↦ hP₀_deriv i i
      have hev_tr : (fun t ↦ (P₀ t).trace) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hev_deg, hev_unit] with t ht_deg ht_unit
        exact (hproj_props t ht_deg ht_unit).2.2.2.2
      exact (htr_d.congr_of_eventuallyEq hev_tr.symm).unique (hasDerivAt_const 0 1)
    have htr_P0_P0' : (P₀ 0 * P₀').trace = 0 := by
      have h1 := congrArg Matrix.trace hP0_idem_deriv
      rw [Matrix.trace_add, Matrix.trace_mul_comm P₀' (P₀ 0), hPtr_deriv0] at h1; linarith
    have htr_SPlus_P0' : (SPlus ^ 2 * P₀').trace = 0 := by
      rw [← hP0_idem_deriv, Matrix.mul_add, sq, Matrix.mul_assoc SPlus SPlus (P₀ 0 * P₀'),
        ← Matrix.mul_assoc SPlus (P₀ 0) P₀', hSP0', Matrix.zero_mul, Matrix.mul_zero, zero_add,
        ← Matrix.mul_assoc, Matrix.trace_mul_comm (SPlus * SPlus * P₀') (P₀ 0),
        ← Matrix.mul_assoc (P₀ 0) (SPlus * SPlus) P₀', ← Matrix.mul_assoc (P₀ 0) SPlus SPlus,
        hPS0', Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
    have htr_P0_D : (P₀ 0 * G.normLapDeriv E_C).trace = 0 := by
      have hLw_deriv : G.normLapDeriv E_C *ᵥ w 0 + G.normLapMatrix *ᵥ w' = 0 := by
        ext i
        have hd : HasDerivAt (fun t ↦ (L t *ᵥ w t) i)
            ((G.normLapDeriv E_C *ᵥ w 0 + G.normLapMatrix *ᵥ w') i) 0 := by
          simp only [Matrix.mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
          convert hasDerivAt_sum_local Finset.univ
            (fun j _ ↦ (hL_deriv i j).mul (hw_deriv j)) using 1
          exact Finset.sum_congr rfl fun j _ ↦ by simp [hL0]
        have hev0 : (fun t ↦ (L t *ᵥ w t) i) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hev_deg] with t ht
          rw [paramNormLapMatrix_mulVec_sqrtParamDeg G E_C ht, Pi.zero_apply]
        exact (hd.congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_const 0 0)
      have hdot_S : dotProduct (w 0) (G.normLapMatrix *ᵥ w') = 0 := by
        rw [← G.isSymm_normLapMatrix.eq, Matrix.dotProduct_transpose_mulVec, hw0_eq,
          G.normLapMatrix_mulVec_sqrtDeg_eq_zero, dotProduct_zero]
      have hdot_D : dotProduct (w 0) (G.normLapDeriv E_C *ᵥ w 0) = 0 := by
        have hsum : dotProduct (w 0) (G.normLapDeriv E_C *ᵥ w 0 + G.normLapMatrix *ᵥ w') = 0 := by
          rw [hLw_deriv, dotProduct_zero]
        rw [dotProduct_add, hdot_S, add_zero] at hsum; exact hsum
      have htr_eq : (P₀ 0 * G.normLapDeriv E_C).trace =
          (s 0)⁻¹ * dotProduct (w 0) (G.normLapDeriv E_C *ᵥ w 0) := by
        simp only [P₀, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsymm : G.normLapDeriv E_C j i = G.normLapDeriv E_C i j := by
          simpa [Matrix.transpose_apply] using
            congrFun (congrFun (G.isSymm_normLapDeriv E_C).eq i) j
        rw [hsymm]; ring
      rw [htr_eq, hdot_D, mul_zero]
    have hderiv_sub : HasDerivAt (fun t ↦ ((M t)⁻¹).trace - 1)
        (-((M 0)⁻¹ * (G.normLapDeriv E_C + P₀') * (M 0)⁻¹).trace) 0 := by
      simpa using hMinv_deriv.sub_const (1 : ℝ)
    have hval_eq : -((M 0)⁻¹ * (G.normLapDeriv E_C + P₀') * (M 0)⁻¹).trace =
        G.kemenyEdgeDeriv E_C := by
      rw [Matrix.trace_mul_cycle (M 0)⁻¹ (G.normLapDeriv E_C + P₀') (M 0)⁻¹, ← sq, hM0_inv_sq,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_add, htr_SPlus_P0', htr_P0_D, htr_P0_P0', add_zero, zero_add, add_zero,
        G.kemenyEdgeDeriv_eq_neg_trace_sq_hermitianPseudoInverse_mul]
    rw [← hval_eq]
    exact hderiv_sub.congr_of_eventuallyEq hev_trace
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hEC_empty : E_C = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]; intro he
      induction e using Sym2.ind with | _ u v =>
      exact hEC s(u, v) he (Sym2.mk_isDiag_iff.mpr (Subsingleton.elim u v))
    subst hEC_empty
    have hzero : ∀ t : ℝ, paramNormLapMatrix G ∅ t = 0 := fun t ↦ by
      ext u v; cases Subsingleton.elim u v
      have hdu : G.degree u = 0 := by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        exact fun z hz ↦ ((G.mem_neighborFinset u z).mp hz).ne (Subsingleton.elim u z)
      have hp0 : SimpleGraph.pairDeg (∅ : Finset (Sym2 V)) u = 0 := by
        simp [SimpleGraph.pairDeg_def]
      rw [paramNormLapMatrix_apply_self, hdu, hp0]; simp
    simp_rw [hzero, Matrix.hermitianPseudoInverse_zero, Matrix.trace_zero,
      G.kemenyEdgeDeriv_empty]
    exact hasDerivAt_const 0 0

/-- Analytical Moore–Penrose trace derivative at `t = 0` along any edge subset
`E_C ⊆ G.edgeFinset` of a connected finite simple graph `G`. -/
theorem hasDerivAt_paramNormLapMatrix_hermitianPseudoInverse_trace_of_subset_edgeFinset
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {E_C : Finset (Sym2 V)} (hEC : E_C ⊆ G.edgeFinset) :
    HasDerivAt (fun t ↦ (paramNormLapMatrix G E_C t).hermitianPseudoInverse.trace)
      (G.kemenyEdgeDeriv E_C) 0 :=
  hasDerivAt_paramNormLapMatrix_hermitianPseudoInverse_trace hconn E_C
    fun _ he ↦ G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (hEC he))

/-- Analytical Moore–Penrose trace derivative at `t = 0` along a single distinct vertex pair
`{s(x, y)}` (`x ≠ y`) of a connected finite simple graph `G`. -/
theorem hasDerivAt_paramNormLapMatrix_hermitianPseudoInverse_trace_singleton
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {x y : V} (hxy : x ≠ y) :
    HasDerivAt (fun t ↦ (paramNormLapMatrix G {s(x, y)} t).hermitianPseudoInverse.trace)
      (G.kemenyEdgeDeriv {s(x, y)}) 0 :=
  hasDerivAt_paramNormLapMatrix_hermitianPseudoInverse_trace hconn {s(x, y)} fun e he ↦ by
    rw [Finset.mem_singleton] at he; subst he; simpa [Sym2.mk_isDiag_iff] using hxy

end AnalyticalBridge

/-! ### 2. Spectral Formula, Linearity, Edge Sums, Edge-Transitive Graphs, and Bounds -/

section KemenyTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spectral representation of Kemeny's constant on a connected finite simple graph `G` as the sum
of reciprocals of the nonzero eigenvalues of `G.normLapMatrix`. -/
theorem kemenyConstant_eq_sum_inv_eigenvalues₀_paper {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    G.kemenyConstant =
      ∑ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card V) ↦ G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0),
        (G.isHermitian_normLapMatrix.eigenvalues₀ i)⁻¹ :=
  G.kemenyConstant_eq_sum_inv_eigenvalues₀ hconn

/-- Additivity of the directional edge derivative of Kemeny's constant over any finite set `E_C`
of non-diagonal vertex pairs. -/
theorem kemenyEdgeDeriv_eq_sum_singleton_paper (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (hEC : ∀ e ∈ E_C, ¬ e.IsDiag) :
    G.kemenyEdgeDeriv E_C = ∑ e ∈ E_C, G.kemenyEdgeDeriv {e} :=
  G.kemenyEdgeDeriv_eq_sum_singleton E_C hEC

/-- Additivity of `G.kemenyEdgeDeriv` over edges for any subset `E_C ⊆ G.edgeFinset`. -/
theorem kemenyEdgeDeriv_eq_sum_singleton_of_subset_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] {E_C : Finset (Sym2 V)} (hEC : E_C ⊆ G.edgeFinset) :
    G.kemenyEdgeDeriv E_C = ∑ e ∈ E_C, G.kemenyEdgeDeriv {e} :=
  G.kemenyEdgeDeriv_eq_sum_singleton E_C
    fun _ he ↦ G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (hEC he))

/-- The directional edge derivatives of Kemeny's constant with respect to all edges of a finite
simple graph `G` sum to `0`. -/
theorem sum_edgeFinset_kemenyEdgeDeriv_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, G.kemenyEdgeDeriv {e} = 0 := by
  let hH := G.isHermitian_normLapMatrix
  let nz := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ hH.eigenvalues₀ i ≠ 0
  calc ∑ e ∈ G.edgeFinset, G.kemenyEdgeDeriv {e}
      = ∑ e ∈ G.edgeFinset, ∑ i ∈ nz,
          -(1 / (hH.eigenvalues₀ i) ^ 2) * G.normLapEdgeDeriv {e} (hH.eigenvalues₀ i) :=
        Finset.sum_congr rfl fun e _ ↦ G.kemenyEdgeDeriv_def {e}
    _ = ∑ i ∈ nz, ∑ e ∈ G.edgeFinset,
          -(1 / (hH.eigenvalues₀ i) ^ 2) * G.normLapEdgeDeriv {e} (hH.eigenvalues₀ i) :=
        Finset.sum_comm
    _ = ∑ i ∈ nz, -(1 / (hH.eigenvalues₀ i) ^ 2) *
          ∑ e ∈ G.edgeFinset, G.normLapEdgeDeriv {e} (hH.eigenvalues₀ i) :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ _i ∈ nz, (0 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
        rw [sum_edgeFinset_normLapEdgeDeriv_eq_zero G (hH.eigenvalues₀ i), mul_zero]
    _ = 0 := Finset.sum_const_zero

/-- Parameterizing every edge of `G` simultaneously yields zero Kemeny edge derivative. -/
theorem kemenyEdgeDeriv_edgeFinset_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.kemenyEdgeDeriv G.edgeFinset = 0 := by
  rw [kemenyEdgeDeriv_eq_sum_singleton_of_subset_edgeFinset G Finset.Subset.rfl,
    sum_edgeFinset_kemenyEdgeDeriv_eq_zero]

/-- On any edge-transitive finite simple graph `G`, the directional edge derivative of Kemeny's
constant along every edge `{x, y}` of `G` vanishes. -/
theorem kemenyEdgeDeriv_eq_zero_of_isEdgeTransitive {G : SimpleGraph V} [DecidableRel G.Adj]
    (het : G.IsEdgeTransitive) {x y : V} (hadj : G.Adj x y) :
    G.kemenyEdgeDeriv {s(x, y)} = 0 := by
  rw [G.kemenyEdgeDeriv_def]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [normLapEdgeDeriv_eq_zero_of_isEdgeTransitive het hadj, mul_zero]

private lemma eigenspace_eigenvalues₀_ne_bot (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    Module.End.eigenspace G.normLapMatrix.toEuclideanLin
      (G.isHermitian_normLapMatrix.eigenvalues₀ i) ≠ ⊥ := by
  intro hbot
  have hcard := G.card_filter_eigenvalues₀_normLapMatrix_eq_finrank_eigenspace
    (G.isHermitian_normLapMatrix.eigenvalues₀ i)
  rw [hbot, finrank_bot] at hcard
  have hpos : 0 < (Finset.univ.filter fun j : Fin (Fintype.card V) ↦
      G.isHermitian_normLapMatrix.eigenvalues₀ j =
        G.isHermitian_normLapMatrix.eigenvalues₀ i).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  omega

/-- **Universal spectral bounds on the Kemeny edge derivative**: for any connected finite simple
graph `G` and any vertex pair `{x, y}`, `G.kemenyEdgeDeriv {s(x, y)}` is bounded below by
`(∑_{λ ≠ 0} -2 / λ^2) + G.kemenyConstant` and bounded above by `G.kemenyConstant`. -/
theorem kemenyEdgeDeriv_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (x y : V) :
    (∑ i ∈ Finset.univ.filter
        (fun i : Fin (Fintype.card V) ↦ G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0),
      (-2 : ℝ) / (G.isHermitian_normLapMatrix.eigenvalues₀ i) ^ 2) + G.kemenyConstant ≤
      G.kemenyEdgeDeriv {s(x, y)} ∧
    G.kemenyEdgeDeriv {s(x, y)} ≤ G.kemenyConstant := by
  let hH := G.isHermitian_normLapMatrix
  rw [G.kemenyEdgeDeriv_def, kemenyConstant_eq_sum_inv_eigenvalues₀_paper hconn]
  constructor
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hne : hH.eigenvalues₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hbd := (neg_le_normLapEdgeDeriv_and_le_two_sub
      (eigenspace_eigenvalues₀_ne_bot G i) x y).2
    have hcoef : -(1 / (hH.eigenvalues₀ i) ^ 2) ≤ 0 :=
      neg_nonpos.mpr (div_nonneg zero_le_one (sq_nonneg _))
    calc (-2 : ℝ) / (hH.eigenvalues₀ i) ^ 2 + (hH.eigenvalues₀ i)⁻¹
        = -(1 / (hH.eigenvalues₀ i) ^ 2) * (2 - hH.eigenvalues₀ i) := by field_simp [hne]; ring
      _ ≤ -(1 / (hH.eigenvalues₀ i) ^ 2) * G.normLapEdgeDeriv {s(x, y)} (hH.eigenvalues₀ i) :=
          mul_le_mul_of_nonpos_left hbd hcoef
  · refine Finset.sum_le_sum fun i hi ↦ ?_
    have hne : hH.eigenvalues₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hbd := (neg_le_normLapEdgeDeriv_and_le_two_sub
      (eigenspace_eigenvalues₀_ne_bot G i) x y).1
    have hcoef : -(1 / (hH.eigenvalues₀ i) ^ 2) ≤ 0 :=
      neg_nonpos.mpr (div_nonneg zero_le_one (sq_nonneg _))
    calc -(1 / (hH.eigenvalues₀ i) ^ 2) * G.normLapEdgeDeriv {s(x, y)} (hH.eigenvalues₀ i)
        ≤ -(1 / (hH.eigenvalues₀ i) ^ 2) * (-hH.eigenvalues₀ i) :=
          mul_le_mul_of_nonpos_left hbd hcoef
      _ = (hH.eigenvalues₀ i)⁻¹ := by field_simp [hne]

end KemenyTheorems

/-! ### 3. Unconditional Small-Order Extremal Verifications (`n = 2` and `n = 3`) -/

section SmallOrderExtrema

/-- On `2` vertices, `lollipopGraph 1 1` (isomorphic to `K₂`) attains `maxKemenyEdgeDeriv 2 = 0`
at its far edge. -/
theorem kemenyEdgeDeriv_lollipopGraph_one_one :
    (SimpleGraph.lollipopGraph 1 1).kemenyEdgeDeriv
      {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 0 ∧
    (SimpleGraph.lollipopGraphFin 1 1).kemenyEdgeDeriv
      {SimpleGraph.lollipopFarEdgeFin 2 (by omega)} = SimpleGraph.maxKemenyEdgeDeriv 2 := by
  have hl : (SimpleGraph.lollipopGraph 1 1).kemenyEdgeDeriv
      {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 0 := by
    let iso := SimpleGraph.lollipopGraphOneOneIsoTop
    suffices ∀ q : Sym2 (Fin 1 ⊕ Fin 1), ¬ q.IsDiag →
        (SimpleGraph.lollipopGraph 1 1).kemenyEdgeDeriv {q} = 0 from
      this _ (SimpleGraph.lollipopFarEdge_not_isDiag _ _ _)
    intro q hnd
    induction q using Sym2.ind with | _ u v =>
    rw [← iso.kemenyEdgeDeriv_singleton u v]
    have hab : iso u ≠ iso v := fun h ↦
      hnd (Sym2.mk_isDiag_iff.mpr (iso.injective h))
    have hpair : ∀ a b : Fin 2, a ≠ b → s(a, b) = s((0 : Fin 2), 1) := by decide
    rw [hpair (iso u) (iso v) hab]
    exact SimpleGraph.kemenyEdgeDeriv_top_fin_two
  refine ⟨hl, ?_⟩
  rw [SimpleGraph.kemenyEdgeDeriv_lollipopGraphFin_farEdge (by omega) (by omega) (by omega), hl,
    SimpleGraph.maxKemenyEdgeDeriv_two]

private def pathThreeRevIso : SimpleGraph.pathGraph 3 ≃g SimpleGraph.pathGraph 3 where
  toEquiv := Fin.revPerm
  map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide

private lemma kemenyEdgeDeriv_pathGraph_three_edges :
    (SimpleGraph.pathGraph 3).kemenyEdgeDeriv {s(0, 1)} = 0 ∧
      (SimpleGraph.pathGraph 3).kemenyEdgeDeriv {s(1, 2)} = 0 := by
  have heq : (SimpleGraph.pathGraph 3).kemenyEdgeDeriv {s(1, 2)} =
      (SimpleGraph.pathGraph 3).kemenyEdgeDeriv {s(0, 1)} := by
    have h := pathThreeRevIso.kemenyEdgeDeriv_singleton 0 1
    have hmap : s(pathThreeRevIso 0, pathThreeRevIso 1) = s((1 : Fin 3), 2) := by decide
    rwa [hmap] at h
  have hedges : (SimpleGraph.pathGraph 3).edgeFinset = {s(0, 1), s(1, 2)} := by decide
  have hsum := sum_edgeFinset_kemenyEdgeDeriv_eq_zero (SimpleGraph.pathGraph 3)
  rw [hedges, Finset.sum_pair (by decide)] at hsum
  exact ⟨by linarith, by linarith⟩

/-- On `3` vertices, `lollipopGraph 2 1` (isomorphic to `pathGraph 3`) has Kemeny edge derivative
`0` at its far edge. -/
theorem kemenyEdgeDeriv_lollipopGraph_two_one :
    (SimpleGraph.lollipopGraph 2 1).kemenyEdgeDeriv
      {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} = 0 := by
  let iso := SimpleGraph.lollipopGraphTwoOneIsoPathThree
  suffices ∀ q : Sym2 (Fin 2 ⊕ Fin 1), q ∈ (SimpleGraph.lollipopGraph 2 1).edgeSet →
      (SimpleGraph.lollipopGraph 2 1).kemenyEdgeDeriv {q} = 0 from
    this _ (SimpleGraph.lollipopFarEdge_mem_edgeSet _ _ _)
  intro q hq
  induction q using Sym2.ind with | _ u v =>
  rw [← iso.kemenyEdgeDeriv_singleton u v]
  have hadj : (SimpleGraph.pathGraph 3).Adj (iso u) (iso v) :=
    iso.map_adj_iff.mpr ((SimpleGraph.mem_edgeSet _).mp hq)
  obtain ⟨h01, h12⟩ := kemenyEdgeDeriv_pathGraph_three_edges
  have hcases : ∀ a b : Fin 3, (SimpleGraph.pathGraph 3).Adj a b →
      s(a, b) = s((0 : Fin 3), 1) ∨ s(a, b) = s((1 : Fin 3), 2) := by decide
  rcases hcases (iso u) (iso v) hadj with h | h <;> rw [h]
  · exact h01
  · exact h12

/-- On `pathGraph 3`, the Kemeny edge derivative at `pathEndPair 3` equals `-3 / 4`. -/
theorem kemenyEdgeDeriv_pathGraph_three_endPair :
    (SimpleGraph.pathGraph 3).kemenyEdgeDeriv
      {SimpleGraph.pathEndPair 3 (by omega)} = -3 / 4 := by
  rw [SimpleGraph.pathEndPair_def]
  exact SimpleGraph.kemenyEdgeDeriv_pathGraph_three

private lemma kemenyEdgeDeriv_pathGraph_three_of_ne {x y : Fin 3} (hxy : x ≠ y) :
    (SimpleGraph.pathGraph 3).kemenyEdgeDeriv {s(x, y)} = 0 ∨
      (SimpleGraph.pathGraph 3).kemenyEdgeDeriv {s(x, y)} = -3 / 4 := by
  obtain ⟨h01, h12⟩ := kemenyEdgeDeriv_pathGraph_three_edges
  have hpair : ∀ a b : Fin 3, a ≠ b →
      s(a, b) = s((0 : Fin 3), 1) ∨ s(a, b) = s((1 : Fin 3), 2) ∨
        s(a, b) = s((0 : Fin 3), 2) := by decide
  rcases hpair x y hxy with h | h | h <;> rw [h]
  · exact Or.inl h01
  · exact Or.inl h12
  · exact Or.inr SimpleGraph.kemenyEdgeDeriv_pathGraph_three

private lemma not_connected_of_isolated_fin_three {G : SimpleGraph (Fin 3)}
    (hconn : G.Connected) (v : Fin 3) (hiso : ∀ w : Fin 3, ¬ G.Adj v w) : False := by
  classical
  have hpos := degree_pos_of_connected_nontrivial hconn v
  rw [← G.card_neighborFinset_eq_degree] at hpos
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact hiso w ((G.mem_neighborFinset v w).mp hw)

private lemma kemenyEdgeDerivSet_three :
    SimpleGraph.kemenyEdgeDerivSet 3 = {0, -3 / 4} := by
  let instPath : DecidableRel (SimpleGraph.pathGraph 3).Adj := inferInstance
  have hswap01 : ∀ a b : Fin 3,
      (SimpleGraph.pathGraph 3).Adj (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) ↔
        (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) := by decide
  have hswap12 : ∀ a b : Fin 3,
      (SimpleGraph.pathGraph 3).Adj (Equiv.swap 1 2 a) (Equiv.swap 1 2 b) ↔
        (a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) := by decide
  ext v
  simp only [SimpleGraph.mem_kemenyEdgeDerivSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨G, inst, x, y, hconn, hxy, rfl⟩
    let _ : DecidableRel G.Adj := inst
    by_cases h01 : G.Adj 0 1 <;> by_cases h12 : G.Adj 1 2 <;> by_cases h02 : G.Adj 0 2
    · have hGtop : G = ⊤ := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [h01, h12, h02, h01.symm, h12.symm, h02.symm]
      subst hGtop
      rw [SimpleGraph.kemenyEdgeDeriv_congr_decidable ⊤ inst inferInstance]
      exact Or.inl (kemenyEdgeDeriv_eq_zero_of_isEdgeTransitive
        SimpleGraph.exists_nontrivial_isEdgeTransitive_and_not.1 (by simpa using hxy))
    · have hGpath : G = SimpleGraph.pathGraph 3 := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [SimpleGraph.pathGraph_adj, h01, h12, h02, h01.symm, h12.symm,
            show ¬ G.Adj 2 0 from fun h ↦ h02 h.symm]
      subst hGpath
      rw [SimpleGraph.kemenyEdgeDeriv_congr_decidable (SimpleGraph.pathGraph 3) inst instPath]
      exact kemenyEdgeDeriv_pathGraph_three_of_ne hxy
    · let iso : G ≃g SimpleGraph.pathGraph 3 :=
        { toEquiv := Equiv.swap 0 1
          map_rel_iff' := by
            intro a b; simp only [hswap01 a b]
            fin_cases a <;> fin_cases b <;>
              simp [h01, h12, h02, h01.symm, h02.symm, show ¬ G.Adj 2 1 from fun h ↦ h12 h.symm] }
      rw [SimpleGraph.kemenyEdgeDeriv_congr_decidable G inst inst,
        ← iso.kemenyEdgeDeriv_singleton x y]
      exact kemenyEdgeDeriv_pathGraph_three_of_ne fun h ↦ hxy (iso.injective h)
    · refine False.elim (not_connected_of_isolated_fin_three hconn 2 fun w ↦ ?_)
      fin_cases w <;> simp [show ¬ G.Adj 2 0 from fun h ↦ h02 h.symm,
        show ¬ G.Adj 2 1 from fun h ↦ h12 h.symm]
    · let iso : G ≃g SimpleGraph.pathGraph 3 :=
        { toEquiv := Equiv.swap 1 2
          map_rel_iff' := by
            intro a b; simp only [hswap12 a b]
            fin_cases a <;> fin_cases b <;>
              simp [h01, h12, h02, h12.symm, h02.symm, show ¬ G.Adj 1 0 from fun h ↦ h01 h.symm] }
      rw [SimpleGraph.kemenyEdgeDeriv_congr_decidable G inst inst,
        ← iso.kemenyEdgeDeriv_singleton x y]
      exact kemenyEdgeDeriv_pathGraph_three_of_ne fun h ↦ hxy (iso.injective h)
    · refine False.elim (not_connected_of_isolated_fin_three hconn 0 fun w ↦ ?_)
      fin_cases w <;> simp [h01, h02]
    · refine False.elim (not_connected_of_isolated_fin_three hconn 1 fun w ↦ ?_)
      fin_cases w <;> simp [show ¬ G.Adj 1 0 from fun h ↦ h01 h.symm, h12]
    · refine False.elim (not_connected_of_isolated_fin_three hconn 0 fun w ↦ ?_)
      fin_cases w <;> simp [h01, h02]
  · have hconnP : (SimpleGraph.pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
    rintro (rfl | rfl)
    · exact ⟨SimpleGraph.pathGraph 3, instPath, 0, 1, hconnP, by decide,
        kemenyEdgeDeriv_pathGraph_three_edges.1⟩
    · exact ⟨SimpleGraph.pathGraph 3, instPath, 0, 2, hconnP, by decide,
        SimpleGraph.kemenyEdgeDeriv_pathGraph_three⟩

/-- On `3` vertices, the maximum directional edge derivative of Kemeny's constant over all
connected simple graphs and distinct vertex pairs equals `0`. -/
theorem maxKemenyEdgeDeriv_three : SimpleGraph.maxKemenyEdgeDeriv 3 = 0 := by
  rw [SimpleGraph.maxKemenyEdgeDeriv_def, kemenyEdgeDerivSet_three]
  have hbdd : BddAbove ({0, -3 / 4} : Set ℝ) := ((Set.finite_singleton _).insert _).bddAbove
  refine le_antisymm (csSup_le ⟨0, by simp⟩ ?_) (le_csSup hbdd (by simp))
  rintro x (rfl | rfl) <;> norm_num

/-- On `3` vertices, the minimum directional edge derivative of Kemeny's constant over all
connected simple graphs and distinct vertex pairs equals `-3 / 4`. -/
theorem minKemenyEdgeDeriv_three : SimpleGraph.minKemenyEdgeDeriv 3 = -3 / 4 := by
  rw [SimpleGraph.minKemenyEdgeDeriv_def, kemenyEdgeDerivSet_three]
  have hbdd : BddBelow ({0, -3 / 4} : Set ℝ) := ((Set.finite_singleton _).insert _).bddBelow
  refine le_antisymm (csInf_le hbdd (by simp)) (le_csInf ⟨0, by simp⟩ ?_)
  rintro x (rfl | rfl) <;> norm_num

/-- Unconditional verification at `n = 3` that `maxKemenyEdgeDeriv 3` is attained on
`lollipopGraph 2 1` (and `lollipopGraphFin 2 1`) at its far edge with value `0`, while
`minKemenyEdgeDeriv 3` is attained on `pathGraph 3` at `pathEndPair 3` with value `-3 / 4`. -/
theorem lollipop_and_path_extremal_three :
    (SimpleGraph.lollipopGraph 2 1).kemenyEdgeDeriv
      {SimpleGraph.lollipopFarEdge (by omega) (by omega) (by omega)} =
      SimpleGraph.maxKemenyEdgeDeriv 3 ∧
    (SimpleGraph.lollipopGraphFin 2 1).kemenyEdgeDeriv
      {SimpleGraph.lollipopFarEdgeFin 3 (by omega)} =
      SimpleGraph.maxKemenyEdgeDeriv 3 ∧
    (SimpleGraph.pathGraph 3).kemenyEdgeDeriv
      {SimpleGraph.pathEndPair 3 (by omega)} =
      SimpleGraph.minKemenyEdgeDeriv 3 := by
  rw [kemenyEdgeDeriv_lollipopGraph_two_one,
    SimpleGraph.kemenyEdgeDeriv_lollipopGraphFin_farEdge (by omega) (by omega) (by omega),
    kemenyEdgeDeriv_lollipopGraph_two_one, maxKemenyEdgeDeriv_three,
    kemenyEdgeDeriv_pathGraph_three_endPair, minKemenyEdgeDeriv_three]
  exact ⟨rfl, rfl, rfl⟩

end SmallOrderExtrema

/-! ### 4. Conditional Specializations of the Extremal Conjectures -/

section ConditionalConjectures

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Assuming `SimpleGraph.MaxNormLapEdgeDerivConjecture`, the lower bound on
`G.kemenyEdgeDeriv {s(x, y)}` for any connected finite simple graph `G` tightens from
`(∑_{λ ≠ 0} -2 / λ^2) + G.kemenyConstant` to `∑_{λ ≠ 0} -1 / λ^2`. -/
theorem kemenyEdgeDeriv_lower_bound_of_maxNormLapEdgeDerivConjecture
    (hconj : SimpleGraph.MaxNormLapEdgeDerivConjecture)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (x y : V) :
    (∑ i ∈ Finset.univ.filter
        (fun i : Fin (Fintype.card V) ↦ G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0),
      (-1 : ℝ) / (G.isHermitian_normLapMatrix.eigenvalues₀ i) ^ 2) ≤
      G.kemenyEdgeDeriv {s(x, y)} := by
  let hH := G.isHermitian_normLapMatrix
  by_cases hxy : x = y
  · subst hxy
    rw [G.kemenyEdgeDeriv_singleton_diag]
    exact Finset.sum_nonpos fun _ _ ↦ div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  · rw [G.kemenyEdgeDeriv_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle1 : G.normLapEdgeDeriv {s(x, y)} (hH.eigenvalues₀ i) ≤ 1 :=
      hconj.normLapEdgeDeriv_le_one hconn hxy (eigenspace_eigenvalues₀_ne_bot G i)
    have hcoef : -(1 / (hH.eigenvalues₀ i) ^ 2) ≤ 0 :=
      neg_nonpos.mpr (div_nonneg zero_le_one (sq_nonneg _))
    calc (-1 : ℝ) / (hH.eigenvalues₀ i) ^ 2
        = -(1 / (hH.eigenvalues₀ i) ^ 2) * 1 := by ring
      _ ≤ -(1 / (hH.eigenvalues₀ i) ^ 2) * G.normLapEdgeDeriv {s(x, y)} (hH.eigenvalues₀ i) :=
          mul_le_mul_of_nonpos_left hle1 hcoef

/-- Assuming `SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture`, for any connected finite simple
graph `G` and any distinct vertices `x ≠ y`, `G.kemenyEdgeDeriv {s(x, y)}` is bounded above by
the far-edge Kemeny derivative of a lollipop graph `lollipopGraph r s` of the same order
`r + s = Fintype.card V`. -/
theorem exists_lollipopGraph_ge_of_maxKemenyEdgeDerivLollipopConjecture
    (hconj : SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {x y : V} (hxy : x ≠ y) :
    ∃ (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s),
      r + s = Fintype.card V ∧
      G.kemenyEdgeDeriv {s(x, y)} ≤
        (SimpleGraph.lollipopGraph r s).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr hs (Nat.add_le_add hr hs)} := by
  obtain ⟨r, s, hr, hs, hsum, hle⟩ := hconj.exists_lollipopGraphFin_ge hconn hxy
  rw [SimpleGraph.kemenyEdgeDeriv_lollipopGraphFin_farEdge hr hs] at hle
  exact ⟨r, s, hr, hs, hsum, hle⟩

/-- Assuming `SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture`, the maximum Kemeny edge
derivative `SimpleGraph.maxKemenyEdgeDeriv` grows at most linearly (`O(n)` as `n → ∞`). -/
theorem isBigO_maxKemenyEdgeDeriv_of_maxKemenyEdgeDerivLollipopConjecture
    (hconj : SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture) :
    Asymptotics.IsBigO Filter.atTop SimpleGraph.maxKemenyEdgeDeriv (fun n : ℕ ↦ (n : ℝ)) :=
  (SimpleGraph.maxKemenyEdgeDerivLollipopConjecture_iff.mp hconj).2

/-- Assuming `SimpleGraph.MinKemenyEdgeDerivPathConjecture`, for any connected finite simple
graph `G` on `3 ≤ Fintype.card V` vertices and any distinct vertices `x ≠ y`,
`G.kemenyEdgeDeriv {s(x, y)}` is bounded below by the leaf-joining non-edge Kemeny derivative of
`pathGraph (Fintype.card V)`. -/
theorem pathGraph_kemenyEdgeDeriv_le_of_minKemenyEdgeDerivPathConjecture
    (hconj : SimpleGraph.MinKemenyEdgeDerivPathConjecture)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {x y : V} (hxy : x ≠ y) :
    (SimpleGraph.pathGraph (Fintype.card V)).kemenyEdgeDeriv
        {SimpleGraph.pathEndPair (Fintype.card V) hcard} ≤
      G.kemenyEdgeDeriv {s(x, y)} :=
  hconj.pathGraph_kemenyEdgeDeriv_le hconn hcard hxy

/-- Assuming `SimpleGraph.MinKemenyEdgeDerivPathConjecture`, the minimum Kemeny edge derivative
`SimpleGraph.minKemenyEdgeDeriv` has magnitude at most `O(n^3)` as `n → ∞`. -/
theorem isBigO_minKemenyEdgeDeriv_of_minKemenyEdgeDerivPathConjecture
    (hconj : SimpleGraph.MinKemenyEdgeDerivPathConjecture) :
    Asymptotics.IsBigO Filter.atTop SimpleGraph.minKemenyEdgeDeriv (fun n : ℕ ↦ (n : ℝ) ^ 3) :=
  (SimpleGraph.minKemenyEdgeDerivPathConjecture_iff.mp hconj).2

/-- Combined conditional sandwich and asymptotic improvement: under both
`SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture` and
`SimpleGraph.MinKemenyEdgeDerivPathConjecture`, every connected graph `G` on `n ≥ 3` vertices and
distinct pair `x ≠ y` satisfies the path-to-lollipop Kemeny edge-derivative sandwich with
`minKemenyEdgeDeriv = O(n^3)` and `maxKemenyEdgeDeriv = O(n)`. -/
theorem kemenyEdgeDeriv_sandwich_of_extremal_conjectures
    (hmax : SimpleGraph.MaxKemenyEdgeDerivLollipopConjecture)
    (hmin : SimpleGraph.MinKemenyEdgeDerivPathConjecture)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {x y : V} (hxy : x ≠ y) :
    (∃ (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s),
      r + s = Fintype.card V ∧
      (SimpleGraph.pathGraph (Fintype.card V)).kemenyEdgeDeriv
          {SimpleGraph.pathEndPair (Fintype.card V) hcard} ≤
        G.kemenyEdgeDeriv {s(x, y)} ∧
      G.kemenyEdgeDeriv {s(x, y)} ≤
        (SimpleGraph.lollipopGraph r s).kemenyEdgeDeriv
          {SimpleGraph.lollipopFarEdge hr hs (Nat.add_le_add hr hs)}) ∧
    Asymptotics.IsBigO Filter.atTop SimpleGraph.minKemenyEdgeDeriv (fun n : ℕ ↦ (n : ℝ) ^ 3) ∧
    Asymptotics.IsBigO Filter.atTop SimpleGraph.maxKemenyEdgeDeriv (fun n : ℕ ↦ (n : ℝ)) := by
  obtain ⟨r, s, hr, hs, hsum, hup⟩ :=
    exists_lollipopGraph_ge_of_maxKemenyEdgeDerivLollipopConjecture hmax hconn hxy
  exact ⟨⟨r, s, hr, hs, hsum,
    pathGraph_kemenyEdgeDeriv_le_of_minKemenyEdgeDerivPathConjecture hmin hconn hcard hxy, hup⟩,
    isBigO_minKemenyEdgeDeriv_of_minKemenyEdgeDerivPathConjecture hmin,
    isBigO_maxKemenyEdgeDeriv_of_maxKemenyEdgeDerivLollipopConjecture hmax⟩

end ConditionalConjectures

end Papers.arxiv_2211_01495
