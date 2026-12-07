module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
   relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747,
   https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to
relativistic non-Abelian Chern-Simons-Higgs vortex equations on graphs", arXiv:2203.08747 (v2),
https://arxiv.org/abs/2203.08747. Original paper copyright (c) 2022 Yuanyang Hu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2203_08747.MinimizerExistence

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Implicit Function Differentiation, Euler–Lagrange Stationarity, and Main Theorem

This module completes the proof of Theorem 1.1 of Hu (`arXiv:2203.08747v2`):
1. Strict row-diagonal dominance of the constraint Jacobian at every interior profile
   $\mathbf{w}_0 \in \mathscr{A}^\circ$ and differentiability of the Lagrange multiplier map
   $s \mapsto \mathbf{c}(\mathbf{w}_0 + s\boldsymbol{\varphi})$ at $s = 0$ via the Inverse
   Function Theorem.
2. Euler–Lagrange stationarity of $\mathbf{v}_0 = \mathbf{w}_0 + \mathbf{c}(\mathbf{w}_0)$ for any
   interior minimizer $\mathbf{w}_0 \in \mathscr{A}^\circ$ of $J$, solving the reduced system
   Eq. (3.5) (`main.tex:287-289`) via Eq. (3.11) (`main.tex:314-316`).
3. Existence of solutions $u_i^\lambda = \ln R_i + u_i^0 + v_{0,i}$ to the relativistic
   non-Abelian Chern–Simons–Higgs system Eq. (1.1) (`main.tex:82-84`) for all
   $\lambda > \lambda_1 > \lambda_0$ (Theorem 1.1(ii), `main.tex:126`) and the combined statement
   of Theorem 1.1 (`main.tex:118-127`).

## Formalization Notes

- In Theorem 1.1(i) (`nonAbelianCSH_main_theorem`), `0 < lam` is stated explicitly because
  negative $\lambda < 0$ can admit solutions below $\lambda_0$ even on connected 2-vertex graphs
  with non-constant vortex source density (witnessed by
  `negative_lambda_nonAbelianCSHSolution_counterexample` in `VortexConstraints.lean`).
- In Theorem 1.1(i), non-strict $\lambda \ge \lambda_0$ holds unconditionally for $\lambda > 0$,
  while strict $\lambda > \lambda_0$ holds whenever the vortex source density is non-constant on
  $V$ or $N = 0$ (repairing the constant-source boundary equality $\lambda = \lambda_0$ witnessed
  by `saturated_single_vertex_counterexample` in `VortexConstraints.lean`).
-/

public section

namespace Papers.arxiv_2203_08747

open Matrix Filter Topology Set
open scoped Matrix

section ImplicitFunctionAndEulerLagrange

variable {V : Type*} [Fintype V] {n : ℕ}

private lemma injective_mulVec_of_strictRowDiagDom {M : Matrix (Fin n) (Fin n) ℝ}
    (hdom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i) :
    Function.Injective M.mulVec := by
  intro u₁ u₂ heq
  let v : Fin n → ℝ := fun i ↦ u₁ i - u₂ i
  have hv : M.mulVec v = 0 := by
    ext i
    have hi := congrFun heq i
    simp only [v, mulVec, dotProduct, Pi.zero_apply] at hi ⊢
    have hsub : (∑ x : Fin n, M i x * (u₁ x - u₂ x)) =
        (∑ x : Fin n, M i x * u₁ x) - ∑ x : Fin n, M i x * u₂ x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  have hv_zero : v = 0 := by
    by_contra hv0
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact hv0 (funext hnot)
    obtain ⟨i₁, hi₁⟩ := hex
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|) huniv
    have hvi₀_pos : 0 < |v i₀| := lt_of_lt_of_le (abs_pos.mpr hi₁)
      (hi₀_max i₁ (Finset.mem_univ i₁))
    have hrow0 : (M.mulVec v) i₀ = 0 := congrFun hv i₀
    have hsplit : (M.mulVec v) i₀ =
        M i₀ i₀ * v i₀ + ∑ j ∈ Finset.univ.erase i₀, M i₀ j * v j := by
      simp only [mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hsum_abs : |∑ j ∈ Finset.univ.erase i₀, M i₀ j * v j| ≤
        (∑ j ∈ Finset.univ.erase i₀, |M i₀ j|) * |v i₀| := by
      calc |∑ j ∈ Finset.univ.erase i₀, M i₀ j * v j|
          ≤ ∑ j ∈ Finset.univ.erase i₀, |M i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase i₀, |M i₀ j| * |v j| := by
            refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i₀, |M i₀ j| * |v i₀| :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _)
        _ = (∑ j ∈ Finset.univ.erase i₀, |M i₀ j|) * |v i₀| :=
            (Finset.sum_mul _ _ _).symm
    have hMii_pos : 0 < M i₀ i₀ := lt_of_le_of_lt
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (hdom i₀)
    have hdiag_abs : |M i₀ i₀ * v i₀| = M i₀ i₀ * |v i₀| := by
      rw [abs_mul, abs_of_pos hMii_pos]
    have habs_tri : |M i₀ i₀ * v i₀| ≤
        |(M.mulVec v) i₀| + |∑ j ∈ Finset.univ.erase i₀, M i₀ j * v j| := by
      have h1 : M i₀ i₀ * v i₀ =
          (M.mulVec v) i₀ - ∑ j ∈ Finset.univ.erase i₀, M i₀ j * v j := by linarith
      rw [h1]
      exact abs_sub _ _
    rw [hrow0, abs_zero, zero_add, hdiag_abs] at habs_tri
    have hstrict : (∑ j ∈ Finset.univ.erase i₀, |M i₀ j|) * |v i₀| < M i₀ i₀ * |v i₀| :=
      mul_lt_mul_of_pos_right (hdom i₀) hvi₀_pos
    linarith
  ext i
  exact sub_eq_zero.mp (congrFun hv_zero i)

private noncomputable def linearEquivOfStrictRowDiagDom {M : Matrix (Fin n) (Fin n) ℝ}
    (hdom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := by
  have hinj : Function.Injective (Matrix.mulVecLin M) :=
    injective_mulVec_of_strictRowDiagDom hdom
  have hbij : Function.Bijective (Matrix.mulVecLin M) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact (LinearEquiv.ofBijective (Matrix.mulVecLin M) hbij).toContinuousLinearEquiv

private noncomputable def constraintLinePsi (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w₀ φ : Fin n → V → ℝ) (s : ℝ) (c : Fin n → ℝ) (i : Fin n) : ℝ :=
  let w_s : Fin n → V → ℝ := fun j x ↦ w₀ j x + s * φ j x
  (∑ j : Fin n,
    tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w_s r) (w_s m)) i j *
      Real.exp (c i) * Real.exp (c j)) -
  (rowSumInvKT K i * momentA1 G μ w N p i (w_s i) / P i) * Real.exp (c i) +
  sourceVecB P S N i / lam

private lemma contDiff_constraintLinePsi (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w₀ φ : Fin n → V → ℝ) :
    ContDiff ℝ ⊤ (fun q : ℝ × (Fin n → ℝ) ↦
      constraintLinePsi G μ w K S P N p lam w₀ φ q.1 q.2) := by
  rw [contDiff_pi]
  intro i
  dsimp only [constraintLinePsi]
  have ha1 : ContDiff ℝ ⊤ (fun q : ℝ × (Fin n → ℝ) ↦
      momentA1 G μ w N p i (fun x ↦ w₀ i x + q.1 * φ i x)) := by
    simp only [momentA1_def, muIntegral_def]
    refine ContDiff.sum fun x _ ↦ contDiff_const.mul (ContDiff.exp ?_)
    exact contDiff_const.add (contDiff_const.add (contDiff_fst.mul contDiff_const))
  have ha2 : ∀ r m : Fin n, ContDiff ℝ ⊤ (fun q : ℝ × (Fin n → ℝ) ↦
      momentA2 G μ w N p r m (fun x ↦ w₀ r x + q.1 * φ r x)
        (fun x ↦ w₀ m x + q.1 * φ m x)) := by
    intro r m
    simp only [momentA2_def, muIntegral_def]
    refine ContDiff.sum fun x _ ↦ contDiff_const.mul (ContDiff.exp ?_)
    exact (((contDiff_const.add contDiff_const).add
      (contDiff_const.add (contDiff_fst.mul contDiff_const))).add
      (contDiff_const.add (contDiff_fst.mul contDiff_const)))
  have hexp : ∀ j : Fin n, ContDiff ℝ ⊤ (fun q : ℝ × (Fin n → ℝ) ↦ Real.exp (q.2 j)) := by
    intro j
    have hq2 : ContDiff ℝ ⊤ (fun q : ℝ × (Fin n → ℝ) ↦ q.2 j) :=
      (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp contDiff_snd
    exact hq2.exp
  refine ((ContDiff.sum fun j _ ↦ ?_).sub ?_).add contDiff_const
  · simp only [tildeQMat_apply, of_apply]
    exact (((contDiff_const.mul (contDiff_const.mul (ha2 i j))).mul contDiff_const).mul
      (hexp i)).mul (hexp j)
  · exact ((contDiff_const.mul ha1).div_const _).mul (hexp i)

private lemma hasDerivAt_fin_pi {ι : Type*} [Finite ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ι → E} {f' : ι → E} {x : ℝ}
    (h : ∀ i : ι, HasDerivAt (fun s ↦ f s i) (f' i) x) :
    HasDerivAt f f' x := by
  have := Fintype.ofFinite ι
  classical
  let singleFun (i : ι) (r : E) : ι → E := fun j ↦ if j = i then r else 0
  have hsum : HasDerivAt (fun s ↦ ∑ i : ι, singleFun i (f s i))
      (∑ i : ι, singleFun i (f' i)) x := by
    have hterm : ∀ i : ι, HasDerivAt (fun s ↦ singleFun i (f s i)) (singleFun i (f' i)) x := by
      intro i
      let L : E →L[ℝ] (ι → E) :=
        { toFun := singleFun i
          map_add' := fun a b ↦ by
            ext j; dsimp only [singleFun]; by_cases hji : j = i <;> simp [hji]
          map_smul' := fun r a ↦ by
            ext j; dsimp only [singleFun]; by_cases hji : j = i <;> simp [hji]
          cont := by
            refine continuous_pi fun j ↦ ?_
            dsimp only [singleFun]
            by_cases hji : j = i
            · simp only [hji, ↓reduceIte]; exact continuous_id
            · simp only [hji, ↓reduceIte]; exact continuous_const }
      exact L.hasFDerivAt.comp_hasDerivAt x (h i)
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simpa using hasDerivAt_const x (0 : ι → E)
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  have hfn : (fun s ↦ ∑ i : ι, singleFun i (f s i)) = f := by
    ext s j
    simp [singleFun]
  have hval : (∑ i : ι, singleFun i (f' i)) = f' := by
    ext j
    simp [singleFun]
  rwa [hfn, hval] at hsum

private noncomputable def constraintCJacobian (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w₀ : Fin n → V → ℝ) (t₀ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    if k = i then
      rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w₀ i) (w₀ i) * t₀ i ^ 2 -
        sourceVecB P S N i / lam
    else
      -rowSumInvKT K i * rowSumInvKT K k * sAlpha S i k *
        momentA2 G μ w N p i k (w₀ i) (w₀ k) * t₀ i * t₀ k

private lemma hasDerivAt_constraintLinePsi_c (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    (K S : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) (lam : ℝ)
    (w₀ φ : Fin n → V → ℝ) (c₀ dc : Fin n → ℝ)
    (hquad : ∀ i : Fin n,
      (∑ j : Fin n,
        tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w₀ r) (w₀ m)) i j *
          Real.exp (c₀ i) * Real.exp (c₀ j)) -
      (rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i) * Real.exp (c₀ i) +
      sourceVecB P S N i / lam = 0) :
    HasDerivAt (fun s : ℝ ↦ constraintLinePsi G μ w K S P N p lam w₀ φ 0 (c₀ + s • dc))
      ((constraintCJacobian G μ w K S P N p lam w₀ (fun j ↦ Real.exp (c₀ j))).mulVec dc) 0 := by
  refine hasDerivAt_fin_pi fun i ↦ ?_
  let t₀ : Fin n → ℝ := fun j ↦ Real.exp (c₀ j)
  let Qtilde : Matrix (Fin n) (Fin n) ℝ :=
    tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w₀ r) (w₀ m))
  let B₁ : ℝ := rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i
  have hfn : (fun s : ℝ ↦ constraintLinePsi G μ w K S P N p lam w₀ φ 0 (c₀ + s • dc) i) =
      fun s : ℝ ↦
        (∑ j : Fin n, Qtilde i j *
          (Real.exp (c₀ i + s * dc i) * Real.exp (c₀ j + s * dc j))) -
        B₁ * Real.exp (c₀ i + s * dc i) + sourceVecB P S N i / lam := by
    ext s
    dsimp only [constraintLinePsi, Qtilde, B₁]
    simp only [zero_mul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfn]
  have hd_exp : ∀ j : Fin n,
      HasDerivAt (fun s : ℝ ↦ Real.exp (c₀ j + s * dc j)) (t₀ j * dc j) 0 := by
    intro j
    have hlin : HasDerivAt (fun s : ℝ ↦ c₀ j + s * dc j) (dc j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dc j)).const_add (c₀ j)
    convert hlin.exp using 1
    dsimp only [t₀]; simp
  have hd_prod : ∀ j : Fin n,
      HasDerivAt (fun s : ℝ ↦
          Qtilde i j * (Real.exp (c₀ i + s * dc i) * Real.exp (c₀ j + s * dc j)))
        (Qtilde i j * (t₀ i * dc i * t₀ j + t₀ i * (t₀ j * dc j))) 0 := by
    intro j
    have hmul := ((hd_exp i).mul (hd_exp j)).const_mul (Qtilde i j)
    simpa [t₀] using hmul
  have hd_sum : HasDerivAt (fun s : ℝ ↦
      ∑ j : Fin n, Qtilde i j * (Real.exp (c₀ i + s * dc i) * Real.exp (c₀ j + s * dc j)))
      (∑ j : Fin n, Qtilde i j * (t₀ i * dc i * t₀ j + t₀ i * (t₀ j * dc j))) 0 := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using hasDerivAt_const 0 (0 : ℝ)
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hd_prod a).add ih
  have hd_sub := hd_sum.sub ((hd_exp i).const_mul B₁)
  have hd_add := hd_sub.add_const (sourceVecB P S N i / lam)
  convert hd_add using 1
  simp only [mulVec, dotProduct, constraintCJacobian, of_apply]
  have hq0 : ∑ j : Fin n, Qtilde i j * t₀ i * t₀ j - B₁ * t₀ i = -(sourceVecB P S N i / lam) := by
    have h1 := hquad i
    dsimp only [Qtilde, B₁, t₀] at h1 ⊢
    linarith
  have hsum_dc : (∑ j : Fin n, Qtilde i j * (t₀ i * dc i * t₀ j + t₀ i * (t₀ j * dc j))) -
      B₁ * (t₀ i * dc i) =
      (Qtilde i i * t₀ i ^ 2 + (∑ j : Fin n, Qtilde i j * t₀ i * t₀ j - B₁ * t₀ i)) * dc i +
      ∑ k ∈ Finset.univ.erase i, (Qtilde i k * t₀ i * t₀ k) * dc k := by
    have hsplit1 : (∑ j : Fin n, Qtilde i j * (t₀ i * dc i * t₀ j + t₀ i * (t₀ j * dc j))) =
        (∑ j : Fin n, Qtilde i j * t₀ i * t₀ j) * dc i +
        ∑ k : Fin n, (Qtilde i k * t₀ i * t₀ k) * dc k := by
      have hterm : ∀ j : Fin n,
          Qtilde i j * (t₀ i * dc i * t₀ j + t₀ i * (t₀ j * dc j)) =
          (Qtilde i j * t₀ i * t₀ j) * dc i + (Qtilde i j * t₀ i * t₀ j) * dc j := fun j ↦ by ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsplit1,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ (Qtilde i k * t₀ i * t₀ k) * dc k)
        (Finset.mem_univ i)]
    ring
  rw [hsum_dc, hq0, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  congr 1
  · have hQii : Qtilde i i =
        rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w₀ i) (w₀ i) := by
      dsimp only [Qtilde]; rw [tildeQMat_apply_diag, of_apply]
    rw [hQii]; ring
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp only [hki, ↓reduceIte]
    have hQik : Qtilde i k =
        -rowSumInvKT K i * rowSumInvKT K k * sAlpha S i k *
          momentA2 G μ w N p i k (w₀ i) (w₀ k) := by
      dsimp only [Qtilde]; rw [tildeQMat_apply_of_ne K S _ hki.symm, of_apply]; ring
    rw [hQik]

private lemma strictRowDiagDom_constraintCJacobian {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w₀ : Fin n → V → ℝ} (hw₀ : w₀ ∈ admissibleInteriorA G μ w S P N p lam) :
    ∀ i : Fin n,
      ∑ k ∈ Finset.univ.erase i,
        |constraintCJacobian G μ w K S P N p lam w₀
          (constraintRootT G μ w K S P N p lam w₀) i k| <
      constraintCJacobian G μ w K S P N p lam w₀
        (constraintRootT G μ w K S P N p lam w₀) i i := by
  have hne : Nonempty V := hG.nonempty
  intro i
  have hn : 0 < n := Fin.pos i
  let t₀ := constraintRootT G μ w K S P N p lam w₀
  obtain ⟨ht₀_pos, ht₀_fix⟩ := constraintRootT_spec hG hμ hK hlam (admissibleInteriorA_subset hw₀)
  have hR_pos := rowSumInvKT_pos hn hK i
  have hP_pos := hK.P_pos i
  have hA_pos := hK.sAlpha_diag_pos i
  have ha1_pos := momentA1_pos hμ G w N p i (w₀ i)
  have ha2_pos := momentA2_pos hμ G w N p i i (w₀ i) (w₀ i)
  have hquad := constraintRootT_quadratic hG hμ hK hlam (admissibleInteriorA_subset hw₀) i
  change (∑ k : Fin n,
      tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w₀ r) (w₀ m)) i k *
        t₀ i * t₀ k) -
    (rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i) * t₀ i +
    sourceVecB P S N i / lam = 0 at hquad
  have hsum_off : (∑ k ∈ Finset.univ.erase i,
      |constraintCJacobian G μ w K S P N p lam w₀ t₀ i k|) =
      -∑ k ∈ Finset.univ.erase i,
        tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w₀ r) (w₀ m)) i k *
          t₀ i * t₀ k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp only [constraintCJacobian, of_apply, hki, ↓reduceIte]
    have hRk_pos := rowSumInvKT_pos hn hK k
    have hnonneg : 0 ≤ rowSumInvKT K i * rowSumInvKT K k * sAlpha S i k *
        momentA2 G μ w N p i k (w₀ i) (w₀ k) * t₀ i * t₀ k :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hR_pos.le hRk_pos.le)
        (hK.sAlpha_nonneg i k)) (momentA2_pos hμ G w N p i k (w₀ i) (w₀ k)).le)
        (ht₀_pos i).le) (ht₀_pos k).le
    have habs : |-rowSumInvKT K i * rowSumInvKT K k * sAlpha S i k *
        momentA2 G μ w N p i k (w₀ i) (w₀ k) * t₀ i * t₀ k| =
        rowSumInvKT K i * rowSumInvKT K k * sAlpha S i k *
          momentA2 G μ w N p i k (w₀ i) (w₀ k) * t₀ i * t₀ k := by
      have hneg : -rowSumInvKT K i * rowSumInvKT K k * sAlpha S i k *
          momentA2 G μ w N p i k (w₀ i) (w₀ k) * t₀ i * t₀ k =
          -(rowSumInvKT K i * rowSumInvKT K k * sAlpha S i k *
            momentA2 G μ w N p i k (w₀ i) (w₀ k) * t₀ i * t₀ k) := by ring
      rw [hneg, abs_neg, abs_of_nonneg hnonneg]
    rw [habs, tildeQMat_apply_of_ne K S _ hki.symm, of_apply]
    ring
  have hdiag_eq : constraintCJacobian G μ w K S P N p lam w₀ t₀ i i =
      tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w₀ r) (w₀ m)) i i *
        t₀ i * t₀ i - sourceVecB P S N i / lam := by
    simp only [constraintCJacobian, of_apply, ↓reduceIte, tildeQMat_apply_diag]
    ring
  rw [hsum_off, hdiag_eq]
  have hdiff_eq : (tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w₀ r) (w₀ m)) i i *
      t₀ i * t₀ i - sourceVecB P S N i / lam) -
      (-∑ k ∈ Finset.univ.erase i,
        tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w₀ r) (w₀ m)) i k *
          t₀ i * t₀ k) =
      (rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i) * t₀ i -
        2 * sourceVecB P S N i / lam := by
    have hsplit : tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w₀ r) (w₀ m)) i i *
        t₀ i * t₀ i +
        ∑ k ∈ Finset.univ.erase i,
          tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w₀ r) (w₀ m)) i k *
            t₀ i * t₀ k =
        ∑ k : Fin n,
          tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w₀ r) (w₀ m)) i k *
            t₀ i * t₀ k :=
      Finset.add_sum_erase Finset.univ
        (fun k ↦ tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w₀ r) (w₀ m)) i k *
          t₀ i * t₀ k) (Finset.mem_univ i)
    have h2div : 2 * sourceVecB P S N i / lam = 2 * (sourceVecB P S N i / lam) :=
      mul_div_assoc 2 _ _
    rw [sub_neg_eq_add, h2div]
    linarith
  have hstrict : 2 * sourceVecB P S N i / lam <
      (rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i) * t₀ i := by
    have hBi_ge : rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i ≤
        constraintLinearTerm G μ w K S P N p w₀ t₀ i := by
      rw [constraintLinearTerm_def]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ ?_)
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ht₀_pos j).le hR_pos.le)
        (rowSumInvKT_pos hn hK j).le) (hK.sAlpha_nonneg i j))
        (momentA2_pos hμ G w N p i j (w₀ i) (w₀ j)).le
    have hti_ge : (rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i) /
        (2 * rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w₀ i) (w₀ i)) ≤
        t₀ i := by
      have hfix_i := ht₀_fix i
      rw [constraintMapF_def] at hfix_i
      dsimp only [t₀]
      rw [hfix_i]
      refine div_le_div_of_nonneg_right ?_ (mul_pos (mul_pos (mul_pos two_pos
        (sq_pos_of_pos hR_pos)) hA_pos) ha2_pos).le
      linarith [Real.sqrt_nonneg (max (constraintDiscriminant G μ w K S P N p lam w₀ 1 t₀ i) 0)]
    have hlow_strict : 2 * sourceVecB P S N i / lam <
        (rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i) *
        ((rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i) /
          (2 * rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w₀ i) (w₀ i))) := by
      have hadm_strict := (div_lt_div_iff₀ hlam ha2_pos).mp (hw₀.2 i)
      have heq : (rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i) *
          ((rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i) /
            (2 * rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w₀ i) (w₀ i))) =
          momentA1 G μ w N p i (w₀ i) ^ 2 /
            (2 * P i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w₀ i) (w₀ i)) := by
        field_simp [hR_pos.ne', hP_pos.ne', hA_pos.ne', ha2_pos.ne']
      rw [heq, div_lt_div_iff₀ hlam
        (mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hP_pos)) hA_pos) ha2_pos)]
      linarith [show 4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i *
          momentA2 G μ w N p i i (w₀ i) (w₀ i) =
        2 * sourceVecB P S N i *
          (2 * P i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w₀ i) (w₀ i)) by ring,
        show momentA1 G μ w N p i (w₀ i) ^ 2 * lam =
          lam * momentA1 G μ w N p i (w₀ i) ^ 2 by ring]
    exact hlow_strict.trans_le (mul_le_mul_of_nonneg_left hti_ge
      (div_nonneg (mul_nonneg hR_pos.le ha1_pos.le) hP_pos.le))
  linarith

private lemma plusRoot_of_quad_and_ge_half [Nonempty V] {G : SimpleGraph V}
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ}
    (w_ : Fin n → V → ℝ) (t : Fin n → ℝ) (i : Fin n)
    (hquad : (∑ j : Fin n,
        tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w_ r) (w_ m)) i j *
          t i * t j) -
      (rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i) * t i +
      sourceVecB P S N i / lam = 0)
    (hge : constraintLinearTerm G μ w K S P N p w_ t i ≤
      2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
        momentA2 G μ w N p i i (w_ i) (w_ i) * t i) :
    t i = constraintMapF G μ w K S P N p lam w_ 1 t i := by
  have hn : 0 < n := Fin.pos i
  let A : ℝ := rowSumInvKT K i ^ 2 * sAlpha S i i * momentA2 G μ w N p i i (w_ i) (w_ i)
  let B : ℝ := constraintLinearTerm G μ w K S P N p w_ t i
  let C : ℝ := sourceVecB P S N i / lam
  have hA_pos : 0 < A := mul_pos (mul_pos (sq_pos_of_pos (rowSumInvKT_pos hn hK i))
    (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (w_ i) (w_ i))
  have hquad_ABC : A * t i ^ 2 - B * t i + C = 0 := by
    have hsplit : (∑ j : Fin n,
        tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w_ r) (w_ m)) i j *
          t i * t j) =
        A * t i ^ 2 - (∑ j ∈ Finset.univ.erase i,
          t j * (rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
            momentA2 G μ w N p i j (w_ i) (w_ j))) * t i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      dsimp only [A]
      rw [tildeQMat_apply_diag, of_apply, Finset.sum_mul]
      have hrest : (∑ j ∈ Finset.univ.erase i,
          tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w_ r) (w_ m)) i j *
            t i * t j) =
          -∑ j ∈ Finset.univ.erase i,
            t j * (rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
              momentA2 G μ w N p i j (w_ i) (w_ j)) * t i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [tildeQMat_apply_of_ne K S _ hji.symm, of_apply]; ring
      rw [hrest]; ring
    have hB_eq : B = rowSumInvKT K i * momentA1 G μ w N p i (w_ i) / P i +
        ∑ j ∈ Finset.univ.erase i,
          t j * (rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
            momentA2 G μ w N p i j (w_ i) (w_ j)) := by
      dsimp only [B]
      rw [constraintLinearTerm_def]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit] at hquad
    rw [hB_eq]
    dsimp only [C]
    linarith
  have hdisc_eq : constraintDiscriminant G μ w K S P N p lam w_ 1 t i =
      (2 * A * t i - B) ^ 2 := by
    rw [constraintDiscriminant_def]
    dsimp only [A, B]
    have hC_eq : 4 * 1 * sourceVecB P S N i * rowSumInvKT K i ^ 2 * sAlpha S i i *
        momentA2 G μ w N p i i (w_ i) (w_ i) / lam = 4 * A * C := by
      dsimp only [A, C]; ring
    rw [hC_eq]
    nlinarith
  have hnonneg : 0 ≤ 2 * A * t i - B := by dsimp only [A, B] at hge ⊢; linarith
  have hdisc_nonneg : 0 ≤ constraintDiscriminant G μ w K S P N p lam w_ 1 t i := by
    rw [hdisc_eq]; exact sq_nonneg _
  rw [constraintMapF_def]
  rw [max_eq_left hdisc_nonneg, hdisc_eq, Real.sqrt_sq hnonneg]
  have hden_ne : 2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
      momentA2 G μ w N p i i (w_ i) (w_ i) ≠ 0 := by
    have h2A : 2 * A ≠ 0 := (mul_pos two_pos hA_pos).ne'
    dsimp only [A] at h2A
    convert h2A using 1
    ring
  rw [eq_div_iff hden_ne]
  dsimp only [A, B]
  ring

/-- **Differentiability of the Lagrange multiplier map along interior lines**:
for $\mathbf{w}_0 \in \mathscr{A}^\circ$ and any zero-mean direction
$\boldsymbol{\varphi} \in (H^0(V))^n$, the map
$s \mapsto \mathbf{c}(\mathbf{w}_0 + s\boldsymbol{\varphi})$ is differentiable at $s = 0$. -/
theorem hasDerivAt_constraintConstC_line {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    {N : Fin n → ℕ} {p : ∀ i : Fin n, Fin (N i) → V} {lam : ℝ} (hlam : 0 < lam)
    {w₀ : Fin n → V → ℝ} (hw₀ : w₀ ∈ admissibleInteriorA G μ w S P N p lam)
    (φ : Fin n → V → ℝ) (hφ : ∀ i : Fin n, φ i ∈ zeroMeanSubspace μ) :
    ∃ c' : Fin n → ℝ,
      HasDerivAt (fun s : ℝ ↦
        constraintConstC G μ w K S P N p lam (fun i x ↦ w₀ i x + s * φ i x)) c' 0 := by
  have hne : Nonempty V := hG.nonempty
  let c₀ := constraintConstC G μ w K S P N p lam w₀
  let t₀ := constraintRootT G μ w K S P N p lam w₀
  have ht₀_exp : ∀ j : Fin n, Real.exp (c₀ j) = t₀ j :=
    exp_constraintConstC_eq hG hμ hK hlam (admissibleInteriorA_subset hw₀)
  obtain ⟨ht₀_pos, ht₀_fix⟩ := constraintRootT_spec hG hμ hK hlam (admissibleInteriorA_subset hw₀)
  let Psi := constraintLinePsi G μ w K S P N p lam w₀ φ
  have hPsi_cd : ContDiff ℝ ⊤ (fun q : ℝ × (Fin n → ℝ) ↦ Psi q.1 q.2) :=
    contDiff_constraintLinePsi G μ w K S P N p lam w₀ φ
  have hPsi_strict2 : HasStrictFDerivAt (fun q : ℝ × (Fin n → ℝ) ↦ Psi q.1 q.2)
      (fderiv ℝ (fun q : ℝ × (Fin n → ℝ) ↦ Psi q.1 q.2) (0, c₀)) (0, c₀) :=
    hPsi_cd.hasStrictFDerivAt (by simp)
  set dPsi := fderiv ℝ (fun q : ℝ × (Fin n → ℝ) ↦ Psi q.1 q.2) (0, c₀)
  let M : Matrix (Fin n) (Fin n) ℝ := constraintCJacobian G μ w K S P N p lam w₀ t₀
  have hM_dom := strictRowDiagDom_constraintCJacobian hG hμ hK hlam hw₀
  let eM : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := linearEquivOfStrictRowDiagDom hM_dom
  have hdPsi_c : ∀ dc : Fin n → ℝ, dPsi (0, dc) = M.mulVec dc := by
    intro dc
    have hquad := constraintRootT_quadratic hG hμ hK hlam (admissibleInteriorA_subset hw₀)
    have hquad_c₀ : ∀ i : Fin n,
        (∑ j : Fin n,
          tildeQMat K S (Matrix.of fun r m ↦ momentA2 G μ w N p r m (w₀ r) (w₀ m)) i j *
            Real.exp (c₀ i) * Real.exp (c₀ j)) -
        (rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i) * Real.exp (c₀ i) +
        sourceVecB P S N i / lam = 0 := fun i ↦ by
      simp only [ht₀_exp]; exact hquad i
    have hd1 := hasDerivAt_constraintLinePsi_c G μ w K S P N p lam w₀ φ c₀ dc hquad_c₀
    have hline : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), c₀ + s • dc)) ((0 : ℝ), dc) 0 := by
      have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
      have hc : HasDerivAt (fun s : ℝ ↦ c₀ + s • dc) dc 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dc).const_add c₀
      exact h0.prodMk hc
    have hd2 : HasDerivAt (fun s : ℝ ↦ Psi 0 (c₀ + s • dc)) (dPsi (0, dc)) 0 := by
      have h0c : ((0 : ℝ), c₀ + (0 : ℝ) • dc) = (0, c₀) := by simp
      have hf := hPsi_strict2.hasFDerivAt
      rw [← h0c] at hf
      exact hf.comp_hasDerivAt 0 hline
    have heq := hd2.unique hd1
    have hM_eq : M = constraintCJacobian G μ w K S P N p lam w₀ (fun j ↦ Real.exp (c₀ j)) := by
      dsimp only [M]
      congr 1
      ext j
      exact (ht₀_exp j).symm
    rw [hM_eq]
    exact heq
  let G_map : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun q ↦ (q.1, Psi q.1 q.2)
  let dG_lin : (ℝ × (Fin n → ℝ)) →ₗ[ℝ] (ℝ × (Fin n → ℝ)) :=
    { toFun := fun dq ↦ (dq.1, dPsi dq)
      map_add' := fun a b ↦ by simp
      map_smul' := fun r a ↦ by simp }
  have hdG_bij : Function.Bijective dG_lin := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · change (a.1, dPsi a) = (b.1, dPsi b) at hab
      obtain ⟨h1, h2⟩ := Prod.mk.inj hab
      have ha_split : a = (a.1, 0) + (0, a.2) := by ext <;> simp
      have hb_split : b = (b.1, 0) + (0, b.2) := by ext <;> simp
      rw [ha_split, hb_split, h1, map_add, map_add] at h2
      have h2' : dPsi (0, a.2) = dPsi (0, b.2) := add_left_cancel h2
      rw [hdPsi_c, hdPsi_c] at h2'
      have h2'' : a.2 = b.2 := eM.injective h2'
      exact Prod.ext h1 h2''
    · refine ⟨(y.1, eM.symm (y.2 - dPsi (y.1, 0))), ?_⟩
      refine Prod.ext rfl ?_
      change dPsi (y.1, eM.symm (y.2 - dPsi (y.1, 0))) = y.2
      have hsplit : (y.1, eM.symm (y.2 - dPsi (y.1, 0))) =
          (y.1, 0) + (0, eM.symm (y.2 - dPsi (y.1, 0))) := by ext <;> simp
      rw [hsplit, map_add, hdPsi_c]
      have happ : M.mulVec (eM.symm (y.2 - dPsi (y.1, 0))) =
          eM (eM.symm (y.2 - dPsi (y.1, 0))) := rfl
      rw [happ, eM.apply_symm_apply]
      ring
  let eG : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (ℝ × (Fin n → ℝ)) :=
    (LinearEquiv.ofBijective dG_lin hdG_bij).toContinuousLinearEquiv
  have hG_strict : HasStrictFDerivAt G_map
      (eG : (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ))) (0, c₀) := by
    have hcomp : HasStrictFDerivAt G_map
        ((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).prod dPsi) (0, c₀) :=
      (hasStrictFDerivAt_fst (𝕜 := ℝ)).prodMk hPsi_strict2
    convert hcomp using 1
    ext x <;> rfl
  let e := hG_strict.toOpenPartialHomeomorph G_map
  have hG0 : G_map (0, c₀) = (0, 0) := by
    refine Prod.ext rfl (funext fun i ↦ ?_)
    dsimp only [G_map, Psi, constraintLinePsi]
    simp only [zero_mul, add_zero, ht₀_exp]
    exact constraintRootT_quadratic hG hμ hK hlam (admissibleInteriorA_subset hw₀) i
  have h0_mem_target : ((0 : ℝ), (0 : Fin n → ℝ)) ∈ e.target := by
    rw [← hG0]
    exact hG_strict.image_mem_toOpenPartialHomeomorph_target
  let c_loc : ℝ → (Fin n → ℝ) := fun s ↦ (e.symm (s, 0)).2
  have hc_loc_zero : c_loc 0 = c₀ := by
    dsimp only [c_loc]
    have hsymm0 : e.symm (0, 0) = (0, c₀) := by
      rw [← hG0]
      exact e.left_inv (hG_strict.mem_toOpenPartialHomeomorph_source)
    rw [hsymm0]
  have hc_loc_deriv : HasDerivAt c_loc ((eG.symm (1, 0)).2) 0 := by
    have hinv_strict : HasStrictFDerivAt e.symm
        (eG.symm : (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ))) ((0 : ℝ), (0 : Fin n → ℝ)) := by
      rw [← hG0]
      exact hG_strict.to_localInverse
    have hline0 : HasDerivAt (fun s : ℝ ↦ (s, (0 : Fin n → ℝ))) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 0)
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt 0
      (hinv_strict.hasFDerivAt.comp_hasDerivAt 0 hline0)
    convert hcomp using 1 <;> rfl
  have hadm_nhds : ∀ᶠ s : ℝ in 𝓝 0,
      (fun i x ↦ w₀ i x + s * φ i x) ∈ admissibleInteriorA G μ w S P N p lam := by
    have hopen_s : IsOpen {s : ℝ | ∀ i : Fin n,
        4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / lam <
          momentA1 G μ w N p i (fun x ↦ w₀ i x + s * φ i x) ^ 2 /
            momentA2 G μ w N p i i (fun x ↦ w₀ i x + s * φ i x)
              (fun x ↦ w₀ i x + s * φ i x)} := by
      have heq : {s : ℝ | ∀ i : Fin n,
          4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / lam <
            momentA1 G μ w N p i (fun x ↦ w₀ i x + s * φ i x) ^ 2 /
              momentA2 G μ w N p i i (fun x ↦ w₀ i x + s * φ i x)
                (fun x ↦ w₀ i x + s * φ i x)} =
          ⋂ i : Fin n, {s : ℝ |
            4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / lam <
              momentA1 G μ w N p i (fun x ↦ w₀ i x + s * φ i x) ^ 2 /
                momentA2 G μ w N p i i (fun x ↦ w₀ i x + s * φ i x)
                  (fun x ↦ w₀ i x + s * φ i x)} := by
        ext; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
      have ha1 : Continuous (fun s : ℝ ↦
          momentA1 G μ w N p i (fun x ↦ w₀ i x + s * φ i x)) := by
        simp only [momentA1_def, muIntegral_def]; fun_prop
      have ha2 : Continuous (fun s : ℝ ↦
          momentA2 G μ w N p i i (fun x ↦ w₀ i x + s * φ i x)
            (fun x ↦ w₀ i x + s * φ i x)) := by
        simp only [momentA2_def, muIntegral_def]; fun_prop
      exact (ha1.pow 2).div ha2 fun s ↦ (momentA2_pos hμ G w N p i i _ _).ne'
    have h0_mem : (0 : ℝ) ∈ {s : ℝ | ∀ i : Fin n,
        4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / lam <
          momentA1 G μ w N p i (fun x ↦ w₀ i x + s * φ i x) ^ 2 /
            momentA2 G μ w N p i i (fun x ↦ w₀ i x + s * φ i x)
              (fun x ↦ w₀ i x + s * φ i x)} := fun i ↦ by
      simpa only [zero_mul, add_zero] using hw₀.2 i
    have h1 := hopen_s.mem_nhds h0_mem
    refine Filter.Eventually.mono h1 fun s hs ↦ ⟨fun i ↦ ?_, hs⟩
    change muIntegral μ (fun x ↦ w₀ i x + s * φ i x) = 0
    rw [muIntegral_fun_add, muIntegral_const_mul, hw₀.1 i, hφ i, mul_zero, add_zero]
  have htarget_nhds : ∀ᶠ s : ℝ in 𝓝 0, (s, (0 : Fin n → ℝ)) ∈ e.target := by
    have hline_cont : Continuous (fun s : ℝ ↦ (s, (0 : Fin n → ℝ))) :=
      continuous_id.prodMk continuous_const
    exact (e.open_target.preimage hline_cont).mem_nhds h0_mem_target
  have hplus_nhds : ∀ᶠ s : ℝ in 𝓝 0, ∀ i : Fin n,
      constraintLinearTerm G μ w K S P N p (fun j x ↦ w₀ j x + s * φ j x)
        (fun j ↦ Real.exp (c_loc s j)) i ≤
      2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
        momentA2 G μ w N p i i (fun x ↦ w₀ i x + s * φ i x) (fun x ↦ w₀ i x + s * φ i x) *
        Real.exp (c_loc s i) := by
    rw [Filter.eventually_all]
    intro i
    have hn : 0 < n := Fin.pos i
    have hcont_lhs : ContinuousAt (fun s : ℝ ↦
        constraintLinearTerm G μ w K S P N p (fun j x ↦ w₀ j x + s * φ j x)
          (fun j ↦ Real.exp (c_loc s j)) i) 0 := by
      simp only [constraintLinearTerm_def]
      have ha1 : Continuous (fun s : ℝ ↦
          momentA1 G μ w N p i (fun x ↦ w₀ i x + s * φ i x)) := by
        simp only [momentA1_def, muIntegral_def]; fun_prop
      have ha2 : ∀ j : Fin n, Continuous (fun s : ℝ ↦
          momentA2 G μ w N p i j (fun x ↦ w₀ i x + s * φ i x)
            (fun x ↦ w₀ j x + s * φ j x)) := by
        intro j; simp only [momentA2_def, muIntegral_def]; fun_prop
      have hexp_c : ∀ j : Fin n, ContinuousAt (fun s : ℝ ↦ Real.exp (c_loc s j)) 0 := fun j ↦
        Real.continuous_exp.continuousAt.comp
          ((continuous_apply j).continuousAt.comp hc_loc_deriv.continuousAt)
      have hsum_cont : ContinuousAt (fun s : ℝ ↦
          ∑ j ∈ Finset.univ.erase i, Real.exp (c_loc s j) *
            rowSumInvKT K i * rowSumInvKT K j * sAlpha S i j *
            momentA2 G μ w N p i j (fun x ↦ w₀ i x + s * φ i x)
              (fun x ↦ w₀ j x + s * φ j x)) 0 := by
        classical
        induction (Finset.univ.erase i) using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (((((hexp_c a).mul continuousAt_const).mul continuousAt_const).mul
            continuousAt_const).mul (ha2 a).continuousAt).add ih
      exact ((continuous_const.mul ha1).div_const _).continuousAt.add hsum_cont
    have hcont_rhs : ContinuousAt (fun s : ℝ ↦
        2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
          momentA2 G μ w N p i i (fun x ↦ w₀ i x + s * φ i x) (fun x ↦ w₀ i x + s * φ i x) *
          Real.exp (c_loc s i)) 0 := by
      have ha2 : Continuous (fun s : ℝ ↦
          momentA2 G μ w N p i i (fun x ↦ w₀ i x + s * φ i x)
            (fun x ↦ w₀ i x + s * φ i x)) := by
        simp only [momentA2_def, muIntegral_def]; fun_prop
      have hexp_c : ContinuousAt (fun s : ℝ ↦ Real.exp (c_loc s i)) 0 :=
        Real.continuous_exp.continuousAt.comp
          ((continuous_apply i).continuousAt.comp hc_loc_deriv.continuousAt)
      exact (continuous_const.mul ha2).continuousAt.mul hexp_c
    have hstrict0 : constraintLinearTerm G μ w K S P N p (fun j x ↦ w₀ j x + (0 : ℝ) * φ j x)
        (fun j ↦ Real.exp (c_loc 0 j)) i <
        2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
          momentA2 G μ w N p i i
            (fun x ↦ w₀ i x + (0 : ℝ) * φ i x) (fun x ↦ w₀ i x + (0 : ℝ) * φ i x) *
          Real.exp (c_loc 0 i) := by
      simp only [zero_mul, add_zero, hc_loc_zero, ht₀_exp]
      have hfix_i := ht₀_fix i
      rw [constraintMapF_def] at hfix_i
      have hden_pos : 0 < 2 * rowSumInvKT K i ^ 2 * sAlpha S i i *
          momentA2 G μ w N p i i (w₀ i) (w₀ i) :=
        mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (rowSumInvKT_pos hn hK i)))
          (hK.sAlpha_diag_pos i)) (momentA2_pos hμ G w N p i i (w₀ i) (w₀ i))
      have hsqrt_pos : 0 <
          Real.sqrt (max (constraintDiscriminant G μ w K S P N p lam w₀ 1 t₀ i) 0) := by
        refine Real.sqrt_pos.mpr (lt_of_lt_of_le ?_ (le_max_left _ _))
        have hdisc_mono : constraintDiscriminant G μ w K S P N p lam w₀ 1 0 i ≤
            constraintDiscriminant G μ w K S P N p lam w₀ 1 t₀ i := by
          rw [constraintDiscriminant_def, constraintDiscriminant_def,
            constraintLinearTerm_def, constraintLinearTerm_def]
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
          have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i,
              t₀ j * rowSumInvKT K i * rowSumInvKT K j *
                sAlpha S i j * momentA2 G μ w N p i j (w₀ i) (w₀ j) :=
            Finset.sum_nonneg fun j _ ↦
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ht₀_pos j).le
                (rowSumInvKT_pos hn hK i).le) (rowSumInvKT_pos hn hK j).le)
                (hK.sAlpha_nonneg i j)) (momentA2_pos hμ G w N p i j (w₀ i) (w₀ j)).le
          have hB0_pos : 0 < rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i :=
            div_pos (mul_pos (rowSumInvKT_pos hn hK i) (momentA1_pos hμ G w N p i (w₀ i)))
              (hK.P_pos i)
          nlinarith
        refine lt_of_lt_of_le ?_ hdisc_mono
        rw [constraintDiscriminant_def, constraintLinearTerm_def]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        have ha2_pos := momentA2_pos hμ G w N p i i (w₀ i) (w₀ i)
        have hR_pos := rowSumInvKT_pos hn hK i
        have hP_pos := hK.P_pos i
        have hA_pos := hK.sAlpha_diag_pos i
        have hadm := (div_lt_div_iff₀ hlam ha2_pos).mp (hw₀.2 i)
        rw [sub_pos, div_lt_iff₀ hlam]
        have heq : (rowSumInvKT K i * momentA1 G μ w N p i (w₀ i) / P i) ^ 2 * lam =
            (rowSumInvKT K i ^ 2 / P i ^ 2) * (momentA1 G μ w N p i (w₀ i) ^ 2 * lam) := by ring
        have heq2 : 4 * 1 * sourceVecB P S N i * rowSumInvKT K i ^ 2 * sAlpha S i i *
            momentA2 G μ w N p i i (w₀ i) (w₀ i) =
            (rowSumInvKT K i ^ 2 / P i ^ 2) *
              (4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i *
                momentA2 G μ w N p i i (w₀ i) (w₀ i)) := by
          field_simp [hP_pos.ne']
        rw [heq, heq2]
        exact mul_lt_mul_of_pos_left hadm (div_pos (sq_pos_of_pos hR_pos) (sq_pos_of_pos hP_pos))
      have hmul := (div_eq_iff hden_pos.ne').mp hfix_i.symm
      linarith
    exact (hcont_lhs.eventually_lt hcont_rhs hstrict0).mono fun _ hs ↦ hs.le
  have heq_nhds : c_loc =ᶠ[𝓝 0]
      (fun s : ℝ ↦ constraintConstC G μ w K S P N p lam (fun i x ↦ w₀ i x + s * φ i x)) := by
    filter_upwards [hadm_nhds, htarget_nhds, hplus_nhds] with s hs_adm hs_tgt hs_plus
    have happ : G_map (e.symm (s, 0)) = (s, 0) := e.right_inv hs_tgt
    have hfst : (e.symm (s, 0)).1 = s := congrArg Prod.fst happ
    have hsnd : Psi (e.symm (s, 0)).1 (e.symm (s, 0)).2 = 0 := congrArg Prod.snd happ
    rw [hfst] at hsnd
    let w_s : Fin n → V → ℝ := fun j x ↦ w₀ j x + s * φ j x
    let t_s : Fin n → ℝ := fun j ↦ Real.exp (c_loc s j)
    have ht_s_fix : ∀ i : Fin n, t_s i = constraintMapF G μ w K S P N p lam w_s 1 t_s i := by
      intro i
      refine plusRoot_of_quad_and_ge_half hμ hK w_s t_s i ?_ (hs_plus i)
      have hpsi_i := congrFun hsnd i
      dsimp only [Psi, constraintLinePsi] at hpsi_i
      exact hpsi_i
    have ht_s_eq : t_s = constraintRootT G μ w K S P N p lam w_s :=
      constraintRootT_eq_of_fix hG hμ hK hlam (admissibleInteriorA_subset hs_adm)
        (fun _ ↦ Real.exp_pos _) ht_s_fix
    ext i
    rw [constraintConstC_def]
    have hi := congrFun ht_s_eq i
    dsimp only [t_s] at hi
    rw [← hi, Real.log_exp]
  exact ⟨(eG.symm (1, 0)).2, hc_loc_deriv.congr_of_eventuallyEq heq_nhds.symm⟩

/-- **Euler–Lagrange stationarity for an interior minimizer**: if
$\mathbf{w}_0 \in \mathscr{A}^\circ$ minimizes $J$ over $\mathscr{A}$, then
$\mathbf{v}_0 = \mathbf{w}_0 + \mathbf{c}(\mathbf{w}_0)$ is a critical point of $I$ and hence
solves the reduced system Eq. (3.5). -/
theorem isReducedCSHSolution_of_isMinOn_admissibleInteriorA {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) {lam : ℝ} (hlam : 0 < lam)
    {w₀ : Fin n → V → ℝ} (hw₀_int : w₀ ∈ admissibleInteriorA G μ w S P N p lam)
    (hw₀_min : IsMinOn (constrainedEnergyJ G μ w K S P N p lam)
      (admissibleSetA G μ w S P N p lam) w₀) :
    IsReducedCSHSolution G μ w K N p lam
      (fun i x ↦ w₀ i x + constraintConstC G μ w K S P N p lam w₀ i) := by
  have hne : Nonempty V := hG.nonempty
  have hvol_pos : 0 < graphVolume μ := graphVolume_pos hμ
  let c₀ := constraintConstC G μ w K S P N p lam w₀
  let v₀ : Fin n → V → ℝ := fun i x ↦ w₀ i x + c₀ i
  have hbal : ∀ j : Fin n,
      (∑ k : Fin n, muIntegral μ (fun x ↦
        reducedExpU G μ w N p v₀ j x * matrixQ K S j k * (reducedExpU G μ w N p v₀ k x - 1))) +
      sourceVecB P S N j / lam = 0 :=
    integral_constraint_of_constraintConstC hG hμ hK hlam (admissibleInteriorA_subset hw₀_int)
  rw [isReducedCSHSolution_iff_forall_deriv_eq_zero hμ hK N p lam v₀]
  intro psi
  let phi : Fin n → V → ℝ := fun j ↦ zeroMeanProj μ (psi j)
  let barPsi : Fin n → ℝ := fun j ↦ muIntegral μ (psi j) / graphVolume μ
  have hphi_mem : ∀ j : Fin n, phi j ∈ zeroMeanSubspace μ := fun j ↦
    zeroMeanProj_mem_zeroMeanSubspace hμ (psi j)
  have hpsi_decomp : ∀ (j : Fin n) (x : V), psi j x = phi j x + barPsi j := by
    intro j x
    dsimp only [phi, barPsi]
    rw [zeroMeanProj_def]
    ring
  obtain ⟨c', hc'_deriv⟩ := hasDerivAt_constraintConstC_line hG hμ hK hlam hw₀_int phi hphi_mem
  have hadm_nhds : ∀ᶠ s : ℝ in 𝓝 0,
      (fun i x ↦ w₀ i x + s * phi i x) ∈ admissibleSetA G μ w S P N p lam := by
    have hopen_s : IsOpen {s : ℝ | ∀ i : Fin n,
        4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / lam <
          momentA1 G μ w N p i (fun x ↦ w₀ i x + s * phi i x) ^ 2 /
            momentA2 G μ w N p i i (fun x ↦ w₀ i x + s * phi i x)
              (fun x ↦ w₀ i x + s * phi i x)} := by
      have heq : {s : ℝ | ∀ i : Fin n,
          4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / lam <
            momentA1 G μ w N p i (fun x ↦ w₀ i x + s * phi i x) ^ 2 /
              momentA2 G μ w N p i i (fun x ↦ w₀ i x + s * phi i x)
                (fun x ↦ w₀ i x + s * phi i x)} =
          ⋂ i : Fin n, {s : ℝ |
            4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / lam <
              momentA1 G μ w N p i (fun x ↦ w₀ i x + s * phi i x) ^ 2 /
                momentA2 G μ w N p i i (fun x ↦ w₀ i x + s * phi i x)
                  (fun x ↦ w₀ i x + s * phi i x)} := by
        ext; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
      have ha1 : Continuous (fun s : ℝ ↦
          momentA1 G μ w N p i (fun x ↦ w₀ i x + s * phi i x)) := by
        simp only [momentA1_def, muIntegral_def]; fun_prop
      have ha2 : Continuous (fun s : ℝ ↦
          momentA2 G μ w N p i i (fun x ↦ w₀ i x + s * phi i x)
            (fun x ↦ w₀ i x + s * phi i x)) := by
        simp only [momentA2_def, muIntegral_def]; fun_prop
      exact (ha1.pow 2).div ha2 fun s ↦ (momentA2_pos hμ G w N p i i _ _).ne'
    have h0_mem : (0 : ℝ) ∈ {s : ℝ | ∀ i : Fin n,
        4 * sAlpha S i i * P i ^ 2 * sourceVecB P S N i / lam <
          momentA1 G μ w N p i (fun x ↦ w₀ i x + s * phi i x) ^ 2 /
            momentA2 G μ w N p i i (fun x ↦ w₀ i x + s * phi i x)
              (fun x ↦ w₀ i x + s * phi i x)} := fun i ↦ by
      simpa only [zero_mul, add_zero] using hw₀_int.2 i
    have h1 := hopen_s.mem_nhds h0_mem
    refine Filter.Eventually.mono h1 fun s hs ↦ admissibleInteriorA_subset ⟨fun i ↦ ?_, hs⟩
    change muIntegral μ (fun x ↦ w₀ i x + s * phi i x) = 0
    rw [muIntegral_fun_add, muIntegral_const_mul, hw₀_int.1 i, hphi_mem i, mul_zero, add_zero]
  have hlocal_min : IsLocalMin (fun s : ℝ ↦
      constrainedEnergyJ G μ w K S P N p lam (fun i x ↦ w₀ i x + s * phi i x)) 0 := by
    refine hadm_nhds.mono fun s hs ↦ ?_
    dsimp only
    have h0 : (fun i x ↦ w₀ i x + (0 : ℝ) * phi i x) = w₀ := by ext i x; simp
    rw [h0]
    exact hw₀_min hs
  have hI_cd : ContDiff ℝ ⊤ (vortexEnergyI G μ w K S P N p lam) := by
    have hI_fn : vortexEnergyI G μ w K S P N p lam = fun v ↦
        (1 / 2 : ℝ) * (∑ j : Fin n, ∑ k : Fin n,
            matrixA P S k j * muIntegral μ (carreDuChamp G μ w (v k) (v j))) +
          (lam / 2) * muIntegral μ (fun x ↦ ∑ j : Fin n, ∑ k : Fin n,
            (reducedExpU G μ w N p v j x - 1) * matrixQ K S j k *
              (reducedExpU G μ w N p v k x - 1)) +
          muIntegral μ (fun x ↦ ∑ j : Fin n, (sourceVecB P S N j / graphVolume μ) * v j x) :=
      funext fun v ↦ vortexEnergyI_def G μ w K S P N p lam v
    rw [hI_fn]
    classical
    have hcoord : ∀ (k : Fin n) (z : V), ContDiff ℝ ⊤ (fun v : Fin n → V → ℝ ↦ v k z) := by
      intro k z
      have hk : ContDiff ℝ ⊤ (fun v : Fin n → V → ℝ ↦ v k) :=
        contDiff_apply ℝ (fun _ : Fin n ↦ (V → ℝ)) k
      exact (contDiff_apply ℝ (fun _ : V ↦ ℝ) z).comp hk
    have hcarre : ∀ k j : Fin n,
        ContDiff ℝ ⊤ (fun v : Fin n → V → ℝ ↦ muIntegral μ (carreDuChamp G μ w (v k) (v j))) := by
      intro k j
      have heq : (fun v : Fin n → V → ℝ ↦ muIntegral μ (carreDuChamp G μ w (v k) (v j))) =
          fun v ↦ ∑ x : V, μ x * ((1 / (2 * μ x)) *
            ∑ y : V, (if G.Adj x y then w x y else 0) * (v k y - v k x) * (v j y - v j x)) := by
        ext v; rw [muIntegral_def]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [carreDuChamp_def]
        congr 2
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> ring
      rw [heq]
      refine ContDiff.sum fun x _ ↦
        contDiff_const.mul (contDiff_const.mul (ContDiff.sum fun y _ ↦ ?_))
      exact (contDiff_const.mul ((hcoord k y).sub (hcoord k x))).mul ((hcoord j y).sub (hcoord j x))
    have hexp_u : ∀ (j : Fin n) (x : V),
        ContDiff ℝ ⊤ (fun v : Fin n → V → ℝ ↦ reducedExpU G μ w N p v j x) := by
      intro j x
      simp only [reducedExpU_def]
      exact (contDiff_const.add (hcoord j x)).exp
    have hpot : ContDiff ℝ ⊤ (fun v : Fin n → V → ℝ ↦
        muIntegral μ (fun x ↦ ∑ j : Fin n, ∑ k : Fin n,
          (reducedExpU G μ w N p v j x - 1) * matrixQ K S j k *
            (reducedExpU G μ w N p v k x - 1))) := by
      simp only [muIntegral_def]
      refine ContDiff.sum fun x _ ↦
        contDiff_const.mul (ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦ ?_)
      exact (((hexp_u j x).sub contDiff_const).mul contDiff_const).mul
        ((hexp_u k x).sub contDiff_const)
    have hlin : ContDiff ℝ ⊤ (fun v : Fin n → V → ℝ ↦
        muIntegral μ (fun x ↦ ∑ j : Fin n, (sourceVecB P S N j / graphVolume μ) * v j x)) := by
      simp only [muIntegral_def]
      refine ContDiff.sum fun x _ ↦ contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)
      exact contDiff_const.mul (hcoord j x)
    exact ((contDiff_const.mul (ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦
      contDiff_const.mul (hcarre k j))).add (contDiff_const.mul hpot)).add hlin
  let dir : Fin n → V → ℝ := fun j x ↦ phi j x + c' j
  have hcurve_deriv : HasDerivAt (fun s : ℝ ↦
      (fun j x ↦ (w₀ j x + s * phi j x) +
        constraintConstC G μ w K S P N p lam (fun i y ↦ w₀ i y + s * phi i y) j))
      dir 0 := by
    refine hasDerivAt_fin_pi
      (f := fun s : ℝ ↦ fun j x ↦ (w₀ j x + s * phi j x) +
        constraintConstC G μ w K S P N p lam (fun i y ↦ w₀ i y + s * phi i y) j)
      (f' := dir) fun j ↦ ?_
    refine hasDerivAt_fin_pi
      (f := fun s : ℝ ↦ fun x ↦ (w₀ j x + s * phi j x) +
        constraintConstC G μ w K S P N p lam (fun i y ↦ w₀ i y + s * phi i y) j)
      (f' := dir j) fun x ↦ ?_
    have hc_j : HasDerivAt (fun s : ℝ ↦
        constraintConstC G μ w K S P N p lam (fun i y ↦ w₀ i y + s * phi i y) j) (c' j) 0 := by
      let proj_j : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      exact proj_j.hasFDerivAt.comp_hasDerivAt 0 hc'_deriv
    have hw_j : HasDerivAt (fun s : ℝ ↦ w₀ j x + s * phi j x) (phi j x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (phi j x)).const_add (w₀ j x)
    exact hw_j.add hc_j
  have hJ_deriv1 : HasDerivAt (fun s : ℝ ↦
      constrainedEnergyJ G μ w K S P N p lam (fun i x ↦ w₀ i x + s * phi i x))
      ((fderiv ℝ (vortexEnergyI G μ w K S P N p lam) v₀) dir) 0 := by
    have hv0_eq : (fun j x ↦ (w₀ j x + (0 : ℝ) * phi j x) +
        constraintConstC G μ w K S P N p lam (fun i y ↦ w₀ i y + (0 : ℝ) * phi i y) j) = v₀ := by
      ext j x; simp [v₀, c₀]
    have hcomp := ((hI_cd.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
      0 hcurve_deriv
    rw [hv0_eq] at hcomp
    exact hcomp
  have hJ_deriv2 : HasDerivAt (fun s : ℝ ↦
      constrainedEnergyJ G μ w K S P N p lam (fun i x ↦ w₀ i x + s * phi i x))
      (∑ j : Fin n, muIntegral μ (fun x ↦
        (-(∑ k : Fin n, matrixA P S j k * muLaplacian G μ w (v₀ k) x) +
          lam * ∑ k : Fin n,
            reducedExpU G μ w N p v₀ j x * matrixQ K S j k *
              (reducedExpU G μ w N p v₀ k x - 1) +
          sourceVecB P S N j / graphVolume μ) * dir j x)) 0 := by
    have hline_v : HasDerivAt (fun s : ℝ ↦ (fun j x ↦ v₀ j x + s * dir j x)) dir 0 := by
      refine hasDerivAt_fin_pi
        (f := fun s : ℝ ↦ fun j x ↦ v₀ j x + s * dir j x) (f' := dir) fun j ↦ ?_
      refine hasDerivAt_fin_pi
        (f := fun s : ℝ ↦ fun x ↦ v₀ j x + s * dir j x) (f' := dir j) fun x ↦ ?_
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dir j x)).const_add (v₀ j x)
    have hcomp2 := ((hI_cd.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
      0 hline_v
    have hv0_dir : (fun j x ↦ v₀ j x + (0 : ℝ) * dir j x) = v₀ := by ext j x; simp
    rw [hv0_dir] at hcomp2
    change HasDerivAt (fun s : ℝ ↦
        vortexEnergyI G μ w K S P N p lam (fun j x ↦ v₀ j x + s * dir j x))
      ((fderiv ℝ (vortexEnergyI G μ w K S P N p lam) v₀) dir) 0 at hcomp2
    have hline_I := hasDerivAt_vortexEnergyI_line hμ hw hK N p lam v₀ dir
    have heq_fderiv := hline_I.unique hcomp2
    convert hJ_deriv1 using 1
  have hderiv_zero := hlocal_min.hasDerivAt_eq_zero hJ_deriv2
  let E : Fin n → V → ℝ := fun j x ↦
    -(∑ k : Fin n, matrixA P S j k * muLaplacian G μ w (v₀ k) x) +
    lam * ∑ k : Fin n,
      reducedExpU G μ w N p v₀ j x * matrixQ K S j k *
        (reducedExpU G μ w N p v₀ k x - 1) +
    sourceVecB P S N j / graphVolume μ
  have hE_int : ∀ j : Fin n, muIntegral μ (E j) = 0 := by
    intro j
    dsimp only [E]
    have hneg_fn : (fun x ↦ -∑ k : Fin n, matrixA P S j k * muLaplacian G μ w (v₀ k) x) =
        -(fun x ↦ ∑ k : Fin n, matrixA P S j k * muLaplacian G μ w (v₀ k) x) := rfl
    rw [muIntegral_fun_add, muIntegral_fun_add, hneg_fn, muIntegral_neg, muIntegral_sum,
      muIntegral_const_mul, muIntegral_sum, muIntegral_const]
    have hlap0 : ∑ k : Fin n, muIntegral μ (fun x ↦
        matrixA P S j k * muLaplacian G μ w (v₀ k) x) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [muIntegral_const_mul, muIntegral_muLaplacian_eq_zero G hμ hw (v₀ k), mul_zero]
    rw [hlap0, neg_zero, zero_add]
    have hbal_j := hbal j
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hmul := congrArg (fun z : ℝ ↦ lam * z) hbal_j
    rw [mul_add, mul_zero, mul_div_cancel₀ _ hlam_ne] at hmul
    have hvol_cancel : sourceVecB P S N j / graphVolume μ * graphVolume μ = sourceVecB P S N j :=
      div_mul_cancel₀ _ hvol_pos.ne'
    linarith
  have hphi_orth : ∑ j : Fin n, muIntegral μ (fun x ↦ E j x * phi j x) = 0 := by
    have hsplit : (∑ j : Fin n, muIntegral μ (fun x ↦ E j x * dir j x)) =
        (∑ j : Fin n, muIntegral μ (fun x ↦ E j x * phi j x)) +
        ∑ j : Fin n, c' j * muIntegral μ (E j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfn : (fun x ↦ E j x * dir j x) =
          fun x ↦ E j x * phi j x + c' j * E j x := by
        ext x; dsimp only [dir]; ring
      rw [hfn, muIntegral_fun_add, muIntegral_const_mul]
    have hzero_c : ∑ j : Fin n, c' j * muIntegral μ (E j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hE_int j, mul_zero]
    change ∑ j : Fin n, muIntegral μ (fun x ↦ E j x * dir j x) = 0 at hderiv_zero
    linarith
  have hpsi_orth : ∑ j : Fin n, muIntegral μ (fun x ↦ E j x * psi j x) = 0 := by
    have hsplit : (∑ j : Fin n, muIntegral μ (fun x ↦ E j x * psi j x)) =
        (∑ j : Fin n, muIntegral μ (fun x ↦ E j x * phi j x)) +
        ∑ j : Fin n, barPsi j * muIntegral μ (E j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfn : (fun x ↦ E j x * psi j x) =
          fun x ↦ E j x * phi j x + barPsi j * E j x := by
        ext x; rw [hpsi_decomp j x]; ring
      rw [hfn, muIntegral_fun_add, muIntegral_const_mul]
    have hzero_b : ∑ j : Fin n, barPsi j * muIntegral μ (E j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hE_int j, mul_zero]
    linarith
  exact hpsi_orth

end ImplicitFunctionAndEulerLagrange

/-! ### Main Theorem -/

section MainTheorem

variable {V : Type*} [Fintype V] {n : ℕ}

/-- **Theorem 1.1(ii)**: Assume `K` satisfies Eqs. (1.2)–(1.6) with
rank `0 < n`. Then there exists a constant $\lambda_1 > \lambda_0$ such that for all
$\lambda > \lambda_1$, the relativistic non-Abelian Chern–Simons–Higgs system Eq. (1.1) admits
a solution $(u_1^\lambda, \dots, u_n^\lambda)$. -/
theorem exists_nonAbelianCSHSolution_of_gt_critLambda {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (hn : 0 < n) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) :
    ∃ lam1 : ℝ, criticalLambda0 μ K P N < lam1 ∧
      ∀ {lam : ℝ}, lam1 < lam →
        ∃ u : Fin n → V → ℝ, IsNonAbelianCSHSolution G μ w K N p lam u := by
  have hne : Nonempty V := hG.nonempty
  obtain ⟨lam1, hlam1_gt, hex_min⟩ :=
    exists_isMinOn_admissibleInteriorA hG hμ hw hK hn N p
  refine ⟨lam1, hlam1_gt, fun {lam} hlam ↦ ?_⟩
  have hlam_pos : 0 < lam :=
    lt_of_le_of_lt (criticalLambda0_nonneg hn hμ hK N) (hlam1_gt.trans hlam)
  obtain ⟨w₀, hw₀_int, hw₀_min⟩ := hex_min hlam
  let v₀ : Fin n → V → ℝ :=
    fun i x ↦ w₀ i x + constraintConstC G μ w K S P N p lam w₀ i
  have hv₀_red : IsReducedCSHSolution G μ w K N p lam v₀ :=
    isReducedCSHSolution_of_isMinOn_admissibleInteriorA hG hμ hw hK N p hlam_pos hw₀_int hw₀_min
  exact ⟨fun i x ↦ Real.log (rowSumInvKT K i) + bgU0 G μ w N p i x + v₀ i x,
    (isReducedCSHSolution_iff_isNonAbelianCSHSolution hG hw hμ hK N p lam v₀).mp hv₀_red⟩

/-- **Theorem 1.1**: Combined necessary threshold and supercritical existence
theorem for the relativistic non-Abelian Chern–Simons–Higgs system Eq. (1.1) on a connected
finite weighted graph `G`:
- **(i)** Every solution of Eq. (1.1) at `λ > 0` satisfies $\lambda \ge \lambda_0$ (Eq. (1.8)),
  and strictly $\lambda > \lambda_0$ whenever the vortex source density is non-constant on `V`
  (or `N = 0`).
- **(ii)** When `0 < n`, there exists $\lambda_1 > \lambda_0$ such that Eq. (1.1) admits a
  solution for every $\lambda > \lambda_1$. -/
theorem nonAbelianCSH_main_theorem {G : SimpleGraph V} (hG : G.Connected)
    {μ : V → ℝ} {w : V → V → ℝ} (hμ : IsPosVertexMeasure μ) (hw : G.IsPosEdgeWeight w)
    {K S : Matrix (Fin n) (Fin n) ℝ} {P : Fin n → ℝ} (hK : IsCartanDecomposition K P S)
    (hn : 0 < n) (N : Fin n → ℕ) (p : ∀ i : Fin n, Fin (N i) → V) :
    (∀ {lam : ℝ} {u : Fin n → V → ℝ},
      0 < lam → IsNonAbelianCSHSolution G μ w K N p lam u →
        criticalLambda0 μ K P N ≤ lam ∧
          (((∃ (i : Fin n) (x₀ x₁ : V),
              abelianSource μ (N i) (p i) x₀ ≠ abelianSource μ (N i) (p i) x₁) ∨
            ∀ i : Fin n, N i = 0) → criticalLambda0 μ K P N < lam)) ∧
    (∃ lam1 : ℝ, criticalLambda0 μ K P N < lam1 ∧
      ∀ {lam : ℝ}, lam1 < lam →
        ∃ u : Fin n → V → ℝ, IsNonAbelianCSHSolution G μ w K N p lam u) := by
  refine ⟨fun {lam} {u} hlam hu ↦ ?_,
    exists_nonAbelianCSHSolution_of_gt_critLambda hG hμ hw hK hn N p⟩
  exact ⟨necessary_lambda_ge_criticalLambda0 hn hG hμ hw hK hlam hu,
    fun hnonconst ↦ necessary_lambda_gt_criticalLambda0 hn hG hμ hw hK hlam hnonconst hu⟩

end MainTheorem

end arxiv_2203_08747

end Papers
