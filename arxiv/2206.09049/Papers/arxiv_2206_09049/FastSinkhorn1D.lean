module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qichen Liao, Zihao Wang, Jing Chen, Bo Bai,
   Shi Jin, Hao Wu, "Fast Sinkhorn II: Collinear Triangular Matrix and Linear Time Accurate
   Computation of Optimal Transport", arXiv:2206.09049, https://arxiv.org/abs/2206.09049, DOI:
   https://doi.org/10.1007/s10915-023-02403-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09049.CollinearTriangularAlgebra
public import Papers.arxiv_2206_09049.IPOT
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The 1D Fast Sinkhorn II (FS-2) Algorithm

This module formalizes Section 4 of Liao et al. (`arXiv:2206.09049`) under standard Lean axioms:
the 1D uniform-grid $\ell^1$ ground cost and Gibbs kernel $K_{i,j} = \lambda^{|i - j|}$, exact
equivalence between the repaired vector-updated 1D FS-2 algorithm and IPOT (`ipotRun`), an
explicit counterexample showing where the literal pseudocode of Algorithm 5 (`\label{alg:FS-2}`)
diverges from IPOT, and the $O(N)$ recursive evaluation of the Wasserstein-1 inner product
$\langle C, \Gamma \rangle$ together with the source discrepancy in the upper recurrence of
`\eqref{eqn:CGAMMA}`.

## Main declarations

* `Papers.«arxiv-2206.09049».grid1DCost`, `grid1DKernel`, `grid1DKernel_eq_gibbsKernel`,
  `grid1DKernel_eq_coltMatrix`: 1D uniform-grid $\ell^1$ cost $C_{i,j} = h |i - j|$ and Gibbs
  kernel $K_{i,j} = (e^{-h/\delta})^{|i - j|}$ in `coltUnitSet N`.
* `Papers.«arxiv-2206.09049».FS2State1D`, `fs2StateMatrix`, `fs2TransposeMatrix`, `fs2Init1D`,
  `fs2InnerStep1D`, `fs2OuterStep1D`, `fs2Run1D`, `fs2Run1D_eq_ipotRun`: repaired $O(N)$
  vector-state implementation of 1D FS-2 and its exact equality with
  `ipotRun u v (grid1DKernel N h δ) L t` at every iteration.
* `Papers.«arxiv-2206.09049».FS2LiteralState1D`, `fs2LiteralOuterStep`, `fs2LiteralRun`,
  `fs2Literal_ne_ipot_at_step_two`: literal Algorithm 5 update and explicit $N = 2$ counterexample
  with strictly positive probability vectors $u = (1/4, 3/4)$ and $v = (1/2, 1/2)$ showing that
  reusing the $Q$-superdiagonal $\gamma'$ inside `CMV(φ, β^L, β^U, γ, γ')` makes the second outer
  step diverge from IPOT (`fs2.ψ 0 ≠ ip2.ψ 0`), while multiplying $\gamma', \alpha^L, \alpha^U$ by
  $\lambda$ at the end of the outer step leaves $Q^{(t+1)} = K \odot \Gamma^{(t)}$ rather than
  $\Gamma^{(t)}$.
* `Papers.«arxiv-2206.09049».coltLowerRowCost`, `coltUpperRowCost`, `coltLowerRowCost_eq_sum`,
  `coltUpperRowCost_eq_sum`, `coltCostInner_eq_sum`: repaired $O(N)$ linear recurrences computing
  `⟪grid1DCost N h, coltMatrix γ γ' r r'⟫_ℝ` for all `N : ℕ` and `0 ≤ h`.
* `Papers.«arxiv-2206.09049».coltUpperLiteralRowCost`, `coltUpperLiteral_counterexample`: strictly
  positive unit-probability CoLT transport plan counterexample on $N = 3$, $h = 1$ showing that the
  literal upper recurrence in `\eqref{eqn:CGAMMA}` disagrees with both row $0$ of `C ⊙ Γ`
  ($11/9 \ne 3/9$) and the total inner product $\langle C, \Gamma \rangle$ ($16/9 \ne 8/9$).
* `Papers.«arxiv-2206.09049».fs2Cost1D`, `fs2Cost1D_eq_ipotRun`, `exists_fs2_1D_witness`:
  end-to-end $O(N)$ 1D FS-2 transport-cost equivalence with IPOT and joint non-vacuity witness.

## Source correspondence

* Section 4 (`\label{sec:fs2}`):
  - Equation (`\label{eqn:originalK}`): `grid1DCost`, `grid1DKernel`,
    `grid1DKernel_eq_gibbsKernel`, `grid1DKernel_eq_coltMatrix`.
  - Algorithm 5 (`\label{alg:FS-2}`): `FS2State1D`, `fs2Init1D`, `fs2InnerStep1D`,
    `fs2OuterStep1D`, `fs2Run1D`, `fs2Run1D_eq_ipotRun`, `fs2LiteralRun`,
    `fs2Literal_ne_ipot_at_step_two`.
  - Equations (`\label{eqn:w1_summation}`) and (`\label{eqn:CGAMMA}`): `coltLowerRowCost`,
    `coltLowerRowCost_eq_sum`, `coltUpperRowCost`, `coltUpperRowCost_eq_sum`,
    `coltUpperLiteralRowCost`, `coltUpperLiteral_counterexample`, `coltCostInner_eq_sum`,
    `fs2Cost1D`, `fs2Cost1D_eq_ipotRun`.

## Formalization notes

* Algorithm 5 (`\label{alg:FS-2}`):
  1. Across outer iterations, Algorithm 5's loop variables store the CoLT parameters of
     $Q^{(t)}$. Because $Q^{(t)}$ is asymmetric whenever $u \ne v$, $Q^{(t)}$ and $(Q^{(t)})^\top$
     have distinct superdiagonals $Q^{(t)}_{i,i+1} = \gamma'_i$ and
     $(Q^{(t)})^\top_{i,i+1} = Q^{(t)}_{i+1,i} = \gamma_i \alpha^L_i$. Reusing the single vector
     $\gamma'$ for $(Q^{(t)})^\top$ inside `CMV(φ, β^L, β^U, γ, γ')` makes the inner scaling step
     diverge from IPOT, giving `fs2.ψ 0 ≠ ip2.ψ 0` at $t = 2$ already for $N = 2$,
     $u = (1/4, 3/4)$, $v = (1/2, 1/2)$, $h = \delta = 1$, $L = 1$
     (`fs2Literal_ne_ipot_at_step_two`).
  2. Multiplying $\gamma', \alpha^L, \alpha^U$ by $\lambda$ at lines 12–16 after the final inner
     loop leaves the stored CoLT vectors representing $Q^{(t+1)} = K \odot \Gamma^{(t)}$ rather
     than $\Gamma^{(t)}$ for the post-loop cost evaluation (`coltMatrix fs1.γ fs1.γ' fs1.αL fs1.αU
     0 1 ≠ ip1.Γ 0 1` at $t = 1$). Maintaining the CoLT parameters of $\Gamma$ (together with the
     superdiagonal and ratios of $\Gamma^\top$) and multiplying by $K$ at the start of each outer
     step (`fs2OuterStep1D`) restores exact agreement with `ipotRun` (`fs2Run1D_eq_ipotRun`).
* Equation (`\label{eqn:CGAMMA}`): the literal upper recurrence
  $q_{N-1} = h\gamma'_{N-1}$, $q'_{N-1} = h\gamma'_{N-1} + h$,
  $q_j = r'_j (q_{j+1} + q'_{j+1})$, $q'_j = r'_j q'_{j+1} + h$ disagrees with row $0$ of
  `\eqref{eqn:w1_summation}` and with $\langle C, \Gamma \rangle$ already at $N = 3$, $h = 1$ on
  the strictly positive uniform unit-probability transport plan
  $\Gamma = \frac{1}{9}\mathbf{1}_{3\times 3} \in \Pi(u, v) \cap \mathcal{C}^3_\times$ for
  $u = v = (1/3, 1/3, 1/3)$, giving $11/9 \ne 3/9$ on row $0$ and $16/9 \ne 8/9$ in total
  (`coltUpperLiteral_counterexample`). The exact recurrence is
  $q_{N-1} = 0$, $q_{N-2} = q'_{N-2} = h\gamma'_{N-2}$ (in 0-based indexing), and
  $q_j = r'_j(q_{j+1} + q'_{j+1}) + h\gamma'_j$, $q'_j = r'_j q'_{j+1} + h\gamma'_j$
  (`coltUpperRowCost_eq_sum`).
-/

public section

namespace Papers.arxiv_2206_09049

open scoped BigOperators Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### 1D uniform-grid cost matrix and Gibbs kernel -/

/-- 1D uniform-grid $\ell^1$ cost matrix on `Fin N` with grid spacing `h`, having $(i, j)$-entry
$|i - j| |h|$ (equal to $h |i - j|$ for $h \ge 0$). -/
def grid1DCost (N : ℕ) (h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  l1CostMatrix (fun i (_ : Fin 1) ↦ (i.1 : ℝ) * h) (fun j (_ : Fin 1) ↦ (j.1 : ℝ) * h)

/-- Definitional expansion of `grid1DCost`. -/
theorem grid1DCost_def (N : ℕ) (h : ℝ) :
    grid1DCost N h =
      l1CostMatrix (fun i (_ : Fin 1) ↦ (i.1 : ℝ) * h) (fun j (_ : Fin 1) ↦ (j.1 : ℝ) * h) := by
  rfl

/-- Entrywise formula for `grid1DCost N h`. -/
@[simp, grind =]
theorem grid1DCost_apply (N : ℕ) (h : ℝ) (i j : Fin N) :
    grid1DCost N h i j = |(i.1 : ℝ) - (j.1 : ℝ)| * |h| := by
  rw [grid1DCost_def, l1CostMatrix_fin_one, ← sub_mul, abs_mul]

/-- Entrywise formula `grid1DCost N h i j = h * |i - j|` for nonnegative grid spacing `h ≥ 0`. -/
theorem grid1DCost_apply_of_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (i j : Fin N) :
    grid1DCost N h i j = h * |(i.1 : ℝ) - (j.1 : ℝ)| := by
  rw [grid1DCost_apply, abs_of_nonneg hh, mul_comm]

/-- Natural-number distance formula for `grid1DCost N h` when `h ≥ 0`. -/
theorem grid1DCost_apply_nat_of_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (i j : Fin N) :
    grid1DCost N h i j = ((max i.1 j.1 - min i.1 j.1 : ℕ) : ℝ) * h := by
  rw [grid1DCost_apply_of_nonneg N hh]
  rcases le_or_gt i.1 j.1 with hij | hji
  · have hmax : max i.1 j.1 = j.1 := max_eq_right hij
    have hmin : min i.1 j.1 = i.1 := min_eq_left hij
    rw [hmax, hmin, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hij)), neg_sub,
      Nat.cast_sub hij]; ring
  · have hmax : max i.1 j.1 = i.1 := max_eq_left hji.le
    have hmin : min i.1 j.1 = j.1 := min_eq_right hji.le
    rw [hmax, hmin, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji.le)),
      Nat.cast_sub hji.le]; ring

/-- Every entry of `grid1DCost N h` is nonnegative. -/
theorem grid1DCost_nonneg (N : ℕ) (h : ℝ) (i j : Fin N) : 0 ≤ grid1DCost N h i j :=
  l1CostMatrix_nonneg _ _ i j

/-- Diagonal entries of `grid1DCost N h` vanish. -/
theorem grid1DCost_diag (N : ℕ) (h : ℝ) (i : Fin N) : grid1DCost N h i i = 0 :=
  l1CostMatrix_self_diag _ i

/-- `grid1DCost N h` is symmetric. -/
@[simp]
theorem grid1DCost_transpose (N : ℕ) (h : ℝ) : (grid1DCost N h)ᵀ = grid1DCost N h :=
  l1CostMatrix_transpose _ _

/-- 1D uniform-grid Gibbs kernel $K_{i,j} = (e^{-h/\delta})^{|i - j|}$. -/
noncomputable def grid1DKernel (N : ℕ) (h δ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-h / δ) ^ (max i.1 j.1 - min i.1 j.1)

/-- Definitional expansion of `grid1DKernel`. -/
theorem grid1DKernel_def (N : ℕ) (h δ : ℝ) :
    grid1DKernel N h δ = Matrix.of fun i j ↦ Real.exp (-h / δ) ^ (max i.1 j.1 - min i.1 j.1) := by
  rfl

/-- Entrywise formula for `grid1DKernel N h δ`. -/
@[simp, grind =]
theorem grid1DKernel_apply (N : ℕ) (h δ : ℝ) (i j : Fin N) :
    grid1DKernel N h δ i j = Real.exp (-h / δ) ^ (max i.1 j.1 - min i.1 j.1) := by rfl

/-- Every entry of `grid1DKernel N h δ` is strictly positive. -/
theorem grid1DKernel_pos (N : ℕ) (h δ : ℝ) (i j : Fin N) : 0 < grid1DKernel N h δ i j :=
  pow_pos (Real.exp_pos _) _

/-- `grid1DKernel N h δ` is symmetric. -/
@[simp]
theorem grid1DKernel_transpose (N : ℕ) (h δ : ℝ) :
    (grid1DKernel N h δ)ᵀ = grid1DKernel N h δ := by
  ext i j; simp [max_comm, min_comm]

/-- For nonnegative grid spacing `h ≥ 0`, `grid1DKernel N h δ` agrees with
`gibbsKernel (grid1DCost N h) δ`. -/
theorem grid1DKernel_eq_gibbsKernel (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (δ : ℝ) :
    grid1DKernel N h δ = gibbsKernel (grid1DCost N h) δ := by
  ext i j
  rw [grid1DKernel_apply, gibbsKernel_apply, grid1DCost_apply_nat_of_nonneg N hh,
    ← Real.exp_nat_mul]
  congr 1; ring

private lemma card_fin_subinterval {M a b : ℕ} (hb : b ≤ M) :
    (Finset.univ.filter (fun k : Fin M ↦ a ≤ k.1 ∧ k.1 < b)).card = b - a := by
  let f : Fin (b - a) ↪ Fin M := ⟨fun t ↦ ⟨a + t.1, by omega⟩, fun x y h ↦ Fin.ext (by
    have := congr_arg Fin.val h; change a + x.1 = a + y.1 at this; omega)⟩
  have hmap : Finset.univ.filter (fun k : Fin M ↦ a ≤ k.1 ∧ k.1 < b) = Finset.univ.map f := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hk ↦ ⟨⟨k.1 - a, by omega⟩, by change a + (k.1 - a) = k.1; omega⟩,
      fun ⟨t, ht⟩ ↦ by change a + t.1 = k.1 at ht; omega⟩
  rw [hmap, Finset.card_map, Finset.card_fin]

/-- Explicit `coltMatrix` representation of `grid1DKernel N h δ` with $\lambda = e^{-h/\delta}$. -/
theorem grid1DKernel_eq_coltMatrix (N : ℕ) (h δ : ℝ) :
    let lam := Real.exp (-h / δ)
    grid1DKernel N h δ = coltMatrix (fun _ : Fin N ↦ 1) (fun _ : Fin (N - 1) ↦ lam)
      (fun _ : Fin (N - 1) ↦ lam) (fun _ : Fin (N - 2) ↦ lam) := by
  intro lam; ext i j
  rw [grid1DKernel_apply, coltMatrix_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hij_val : i.1 < j.1 := hij
    rw [lColtMatrix_apply_of_lt _ _ hij, zero_add, uColtMatrix_apply_of_lt _ _ hij]
    simp only [Finset.prod_const]
    have hfilt : Finset.univ.filter (fun k : Fin (N - 2) ↦ i.1 ≤ k.1 ∧ k.1 + 1 < j.1) =
        Finset.univ.filter (fun k : Fin (N - 2) ↦ i.1 ≤ k.1 ∧ k.1 < j.1 - 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt, card_fin_subinterval (M := N - 2) (by omega), max_eq_right hij_val.le,
      min_eq_left hij_val.le]
    have hpow : j.1 - i.1 = 1 + (j.1 - 1 - i.1) := by omega
    rw [hpow, pow_add, pow_one]
  · rw [lColtMatrix_apply_diag, uColtMatrix_apply_of_le _ _ le_rfl, add_zero, max_self, min_self,
      Nat.sub_self, pow_zero]
  · have hji_val : j.1 < i.1 := hji
    rw [uColtMatrix_apply_of_le _ _ hji.le, add_zero, lColtMatrix_apply_of_le _ _ hji.le]
    simp only [Finset.prod_const, one_mul]
    rw [card_fin_subinterval (M := N - 1) (by omega), max_eq_left hji_val.le,
      min_eq_right hji_val.le]

/-- The 1D uniform-grid Gibbs kernel `grid1DKernel N h δ` belongs to `coltUnitSet N`. -/
theorem grid1DKernel_mem_coltUnitSet (N : ℕ) (h δ : ℝ) :
    grid1DKernel N h δ ∈ coltUnitSet N := by
  rw [grid1DKernel_eq_coltMatrix N h δ]
  exact coltMatrix_mem_coltUnitSet (fun _ ↦ one_ne_zero) (fun _ ↦ Real.exp_ne_zero _)
    (fun _ ↦ Real.exp_ne_zero _) (fun _ ↦ Real.exp_ne_zero _)

private lemma hadamard_transpose {ι κ : Type*} (A B : Matrix ι κ ℝ) :
    (A ⊙ B)ᵀ = Aᵀ ⊙ Bᵀ := by
  ext i j; rfl

/-! ### Repaired 1D FS-2 state, exact equivalence with IPOT, and literal pseudocode discrepancy -/

/-- Repaired $O(N)$ state of the 1D FS-2 algorithm storing the scaling vectors `φ, ψ`, the four
CoLT parameter vectors `(γ, γ', r, r')` of the transport plan $\Gamma$, and the superdiagonal and
ratio vectors `(γT', rT, rT')` of $\Gamma^\top$. -/
@[ext]
structure FS2State1D (N : ℕ) where
  /-- Row scaling vector. -/
  φ : Fin N → ℝ
  /-- Column scaling vector. -/
  ψ : Fin N → ℝ
  /-- Diagonal entries of $\Gamma$ (and $\Gamma^\top$). -/
  γ : Fin N → ℝ
  /-- Superdiagonal entries of $\Gamma$. -/
  γ' : Fin (N - 1) → ℝ
  /-- Lower ratio vector of $\Gamma$. -/
  r : Fin (N - 1) → ℝ
  /-- Upper ratio vector of $\Gamma$. -/
  r' : Fin (N - 2) → ℝ
  /-- Superdiagonal entries of $\Gamma^\top$ (equal to the subdiagonal of $\Gamma$). -/
  γT' : Fin (N - 1) → ℝ
  /-- Lower ratio vector of $\Gamma^\top$. -/
  rT : Fin (N - 1) → ℝ
  /-- Upper ratio vector of $\Gamma^\top$. -/
  rT' : Fin (N - 2) → ℝ

/-- Transport plan matrix $\Gamma$ represented by an `FS2State1D N`. -/
def fs2StateMatrix {N : ℕ} (s : FS2State1D N) : Matrix (Fin N) (Fin N) ℝ :=
  coltMatrix s.γ s.γ' s.r s.r'

/-- Definitional expansion of `fs2StateMatrix`. -/
theorem fs2StateMatrix_def {N : ℕ} (s : FS2State1D N) :
    fs2StateMatrix s = coltMatrix s.γ s.γ' s.r s.r' := by rfl

/-- Transpose transport plan $\Gamma^\top$ represented by an `FS2State1D N`. -/
def fs2TransposeMatrix {N : ℕ} (s : FS2State1D N) : Matrix (Fin N) (Fin N) ℝ :=
  coltMatrix s.γ s.γT' s.rT s.rT'

/-- Definitional expansion of `fs2TransposeMatrix`. -/
theorem fs2TransposeMatrix_def {N : ℕ} (s : FS2State1D N) :
    fs2TransposeMatrix s = coltMatrix s.γ s.γT' s.rT s.rT' := by rfl

/-- Initial state of repaired 1D FS-2 matching `ipotInit (Fin N) (Fin N)`. -/
noncomputable def fs2Init1D (N : ℕ) : FS2State1D N where
  φ := fun _ ↦ (1 : ℝ) / N
  ψ := fun _ ↦ (1 : ℝ) / N
  γ := 1
  γ' := 1
  r := 1
  r' := 1
  γT' := 1
  rT := 1
  rT' := 1

/-- The initial 1D FS-2 state represents the all-ones initial IPOT transport plan. -/
theorem fs2StateMatrix_fs2Init1D (N : ℕ) :
    fs2StateMatrix (fs2Init1D N) = (ipotInit (Fin N) (Fin N)).Γ := by
  rw [fs2StateMatrix_def, fs2Init1D, coltMatrix_def, ipotInit_Γ]
  simpa [lColtOne_def, uColtOne_def] using lColtOne_add_uColtOne N

/-- The initial 1D FS-2 transpose matrix agrees with the transpose of the initial IPOT plan. -/
theorem fs2TransposeMatrix_fs2Init1D (N : ℕ) :
    fs2TransposeMatrix (fs2Init1D N) = (ipotInit (Fin N) (Fin N)).Γᵀ := by
  rw [fs2TransposeMatrix_def, fs2Init1D, coltMatrix_def, ipotInit_Γ]
  have h1 : (Matrix.of 1 : Matrix (Fin N) (Fin N) ℝ)ᵀ = Matrix.of 1 := by ext i j; simp
  rw [h1]
  simpa [lColtOne_def, uColtOne_def] using lColtOne_add_uColtOne N

/-- One repaired inner Sinkhorn vector update in 1D FS-2 using `cmv` on both $Q^\top$ and $Q$. -/
noncomputable def fs2InnerStep1D {N : ℕ} (u v : Fin N → ℝ) (d : Fin N → ℝ)
    (d' qL dT' pL : Fin (N - 1) → ℝ) (qU pU : Fin (N - 2) → ℝ)
    (φψ : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  let ψ' := vecDiv v (cmv φψ.1 d dT' pL pU)
  let φ' := vecDiv u (cmv ψ' d d' qL qU)
  (φ', ψ')

/-- Definitional expansion of `fs2InnerStep1D`. -/
theorem fs2InnerStep1D_def {N : ℕ} (u v : Fin N → ℝ) (d : Fin N → ℝ)
    (d' qL dT' pL : Fin (N - 1) → ℝ) (qU pU : Fin (N - 2) → ℝ)
    (φψ : (Fin N → ℝ) × (Fin N → ℝ)) :
    fs2InnerStep1D u v d d' qL dT' pL qU pU φψ =
      (vecDiv u (cmv (vecDiv v (cmv φψ.1 d dT' pL pU)) d d' qL qU),
        vecDiv v (cmv φψ.1 d dT' pL pU)) := by rfl

/-- When `coltMatrix d dT' pL pU = (coltMatrix d d' qL qU)ᵀ`, `fs2InnerStep1D` agrees identically
with `ipotInnerStep u v (coltMatrix d d' qL qU)`. -/
theorem fs2InnerStep1D_eq_ipotInnerStep {N : ℕ} (u v : Fin N → ℝ) (d : Fin N → ℝ)
    (d' qL dT' pL : Fin (N - 1) → ℝ) (qU pU : Fin (N - 2) → ℝ)
    (htrans : coltMatrix d dT' pL pU = (coltMatrix d d' qL qU)ᵀ)
    (φψ : (Fin N → ℝ) × (Fin N → ℝ)) :
    fs2InnerStep1D u v d d' qL dT' pL qU pU φψ =
      ipotInnerStep u v (coltMatrix d d' qL qU) φψ := by
  rw [fs2InnerStep1D_def, ipotInnerStep_def, cmv_eq_mulVec, cmv_eq_mulVec, htrans]

/-- Repaired $O(N)$ outer step of 1D FS-2 for `grid1DKernel N h δ`. -/
noncomputable def fs2OuterStep1D {N : ℕ} (u v : Fin N → ℝ) (h δ : ℝ) (L : ℕ)
    (s : FS2State1D N) : FS2State1D N :=
  let lam := Real.exp (-h / δ)
  let d := s.γ
  let d' := fun i : Fin (N - 1) ↦ lam * s.γ' i
  let qL := fun i : Fin (N - 1) ↦ lam * s.r i
  let qU := fun i : Fin (N - 2) ↦ lam * s.r' i
  let dT' := fun i : Fin (N - 1) ↦ lam * s.γT' i
  let pL := fun i : Fin (N - 1) ↦ lam * s.rT i
  let pU := fun i : Fin (N - 2) ↦ lam * s.rT' i
  let φψ := (fs2InnerStep1D u v d d' qL dT' pL qU pU)^[L] (s.φ, s.ψ)
  let φ' := φψ.1
  let ψ' := φψ.2
  { φ := φ'
    ψ := ψ'
    γ := φ' * d * ψ'
    γ' := fun i : Fin (N - 1) ↦ φ' ⟨i.1, by omega⟩ * d' i * ψ' ⟨i.1 + 1, by omega⟩
    r := fun i : Fin (N - 1) ↦ (φ' ⟨i.1 + 1, by omega⟩ / φ' ⟨i.1, by omega⟩) * qL i
    r' := fun i : Fin (N - 2) ↦ (φ' ⟨i.1, by omega⟩ / φ' ⟨i.1 + 1, by omega⟩) * qU i
    γT' := fun i : Fin (N - 1) ↦ ψ' ⟨i.1, by omega⟩ * dT' i * φ' ⟨i.1 + 1, by omega⟩
    rT := fun i : Fin (N - 1) ↦ (ψ' ⟨i.1 + 1, by omega⟩ / ψ' ⟨i.1, by omega⟩) * pL i
    rT' := fun i : Fin (N - 2) ↦ (ψ' ⟨i.1, by omega⟩ / ψ' ⟨i.1 + 1, by omega⟩) * pU i }

/-- Repaired 1D FS-2 algorithm iterating `fs2OuterStep1D` `t` times from `fs2Init1D N`. -/
noncomputable def fs2Run1D (N : ℕ) (u v : Fin N → ℝ) (h δ : ℝ) (L t : ℕ) : FS2State1D N :=
  (fs2OuterStep1D u v h δ L)^[t] (fs2Init1D N)

/-- Zero outer iterations of `fs2Run1D` return `fs2Init1D N`. -/
@[simp]
theorem fs2Run1D_zero (N : ℕ) (u v : Fin N → ℝ) (h δ : ℝ) (L : ℕ) :
    fs2Run1D N u v h δ L 0 = fs2Init1D N := by rfl

/-- Unfolding of `fs2Run1D` at `t + 1` outer iterations. -/
@[simp]
theorem fs2Run1D_succ (N : ℕ) (u v : Fin N → ℝ) (h δ : ℝ) (L t : ℕ) :
    fs2Run1D N u v h δ L (t + 1) = fs2OuterStep1D u v h δ L (fs2Run1D N u v h δ L t) := by
  rw [fs2Run1D, Function.iterate_succ_apply', ← fs2Run1D]

private lemma fs2InnerStep1D_iterate_eq {N : ℕ} (u v : Fin N → ℝ) (d : Fin N → ℝ)
    (d' qL dT' pL : Fin (N - 1) → ℝ) (qU pU : Fin (N - 2) → ℝ)
    (htrans : coltMatrix d dT' pL pU = (coltMatrix d d' qL qU)ᵀ)
    (L : ℕ) (φψ : (Fin N → ℝ) × (Fin N → ℝ)) :
    (fs2InnerStep1D u v d d' qL dT' pL qU pU)^[L] φψ =
      (ipotInnerStep u v (coltMatrix d d' qL qU))^[L] φψ := by
  have hfun : fs2InnerStep1D u v d d' qL dT' pL qU pU =
      ipotInnerStep u v (coltMatrix d d' qL qU) :=
    funext (fs2InnerStep1D_eq_ipotInnerStep u v d d' qL dT' pL qU pU htrans)
  rw [hfun]

/-- Exact equivalence between the repaired $O(N)$ 1D FS-2 algorithm (`fs2Run1D`) and IPOT
(`ipotRun`) at every outer iteration `t`, whenever `u, v > 0`: `φ`, `ψ`, the represented transport
plan `fs2StateMatrix`, and `fs2TransposeMatrix` match `ipotRun` identically. -/
theorem fs2Run1D_eq_ipotRun {N : ℕ} [NeZero N] {u v : Fin N → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (h δ : ℝ) (L t : ℕ) :
    let fs := fs2Run1D N u v h δ L t
    let ip := ipotRun u v (grid1DKernel N h δ) L t
    fs.φ = ip.φ ∧ fs.ψ = ip.ψ ∧ fs2StateMatrix fs = ip.Γ ∧ fs2TransposeMatrix fs = ip.Γᵀ := by
  induction t with
  | zero =>
    rw [fs2Run1D_zero, ipotRun_zero]
    refine ⟨?_, ?_, fs2StateMatrix_fs2Init1D N, fs2TransposeMatrix_fs2Init1D N⟩
    · rw [ipotInit_φ, Fintype.card_fin]; rfl
    · rw [ipotInit_ψ, Fintype.card_fin]; rfl
  | succ k ih =>
    rcases ih with ⟨ihφ, ihψ, ihΓ, ihΓT⟩
    let ipk := ipotRun u v (grid1DKernel N h δ) L k
    let fsk := fs2Run1D N u v h δ L k
    let lam := Real.exp (-h / δ)
    let d := fsk.γ
    let d' := fun i : Fin (N - 1) ↦ lam * fsk.γ' i
    let qL := fun i : Fin (N - 1) ↦ lam * fsk.r i
    let qU := fun i : Fin (N - 2) ↦ lam * fsk.r' i
    let dT' := fun i : Fin (N - 1) ↦ lam * fsk.γT' i
    let pL := fun i : Fin (N - 1) ↦ lam * fsk.rT i
    let pU := fun i : Fin (N - 2) ↦ lam * fsk.rT' i
    have hQeq : coltMatrix d d' qL qU = grid1DKernel N h δ ⊙ ipk.Γ := by
      rw [← ihΓ, fs2StateMatrix_def, grid1DKernel_eq_coltMatrix N h δ, coltMatrix_hadamard]
      congr 1
      ext i; simp [d, fsk]
    have hQTeq : coltMatrix d dT' pL pU = (coltMatrix d d' qL qU)ᵀ := by
      have h1 : coltMatrix d dT' pL pU = grid1DKernel N h δ ⊙ ipk.Γᵀ := by
        rw [← ihΓT, fs2TransposeMatrix_def, grid1DKernel_eq_coltMatrix N h δ, coltMatrix_hadamard]
        congr 1
        ext i; simp [d, fsk]
      rw [h1, hQeq, hadamard_transpose, grid1DKernel_transpose]
    have hinner :
        (fs2InnerStep1D u v d d' qL dT' pL qU pU)^[L] (fsk.φ, fsk.ψ) =
          (ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L] (ipk.φ, ipk.ψ) := by
      rw [fs2InnerStep1D_iterate_eq u v d d' qL dT' pL qU pU hQTeq L (fsk.φ, fsk.ψ),
        ihφ, ihψ, hQeq]
    have hpos_ip := ipotRun_pos hu hv (grid1DKernel_pos N h δ) L k
    have hQpos : ∀ i j, 0 < (grid1DKernel N h δ ⊙ ipk.Γ) i j :=
      fun i j ↦ mul_pos (grid1DKernel_pos N h δ i j) (hpos_ip.2.2 i j)
    have hφ'pos : ∀ i, 0 < ((ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L]
        (ipk.φ, ipk.ψ)).1 i :=
      (iterate_ipotInnerStep_pos hu hv hQpos hpos_ip.1 hpos_ip.2.1 L).1
    have hψ'pos : ∀ j, 0 < ((ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L]
        (ipk.φ, ipk.ψ)).2 j :=
      (iterate_ipotInnerStep_pos hu hv hQpos hpos_ip.1 hpos_ip.2.1 L).2
    have hfst : ((fs2InnerStep1D u v d d' qL dT' pL qU pU)^[L] (fsk.φ, fsk.ψ)).1 =
        ((ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L] (ipk.φ, ipk.ψ)).1 :=
      congrArg Prod.fst hinner
    have hsnd : ((fs2InnerStep1D u v d d' qL dT' pL qU pU)^[L] (fsk.φ, fsk.ψ)).2 =
        ((ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L] (ipk.φ, ipk.ψ)).2 :=
      congrArg Prod.snd hinner
    have hΓeq : fs2StateMatrix (fs2Run1D N u v h δ L (k + 1)) =
        (ipotRun u v (grid1DKernel N h δ) L (k + 1)).Γ := by
      rw [fs2Run1D_succ, ipotRun_succ, ipotOuterStep_Γ, fs2StateMatrix_def]
      dsimp only [fs2OuterStep1D]
      rw [hfst, hsnd]
      exact (diagonal_mul_coltMatrix_mul_diagonal (fun i ↦ (hφ'pos i).ne') _ d d' qL qU).symm.trans
        (by rw [hQeq])
    have hΓTeq : fs2TransposeMatrix (fs2Run1D N u v h δ L (k + 1)) =
        (ipotRun u v (grid1DKernel N h δ) L (k + 1)).Γᵀ := by
      rw [fs2Run1D_succ, ipotRun_succ, ipotOuterStep_Γ, fs2TransposeMatrix_def]
      dsimp only [fs2OuterStep1D]
      rw [hfst, hsnd]
      have hscale := diagonal_mul_coltMatrix_mul_diagonal (fun j ↦ (hψ'pos j).ne')
        ((ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L] (ipk.φ, ipk.ψ)).1 d dT' pL pU
      have hmul_comm : ((ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L] (ipk.φ, ipk.ψ)).2 *
          d * ((ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L] (ipk.φ, ipk.ψ)).1 =
          ((ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L] (ipk.φ, ipk.ψ)).1 * d *
            ((ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L] (ipk.φ, ipk.ψ)).2 := by
        ext i; simp only [Pi.mul_apply]; ring
      have hT : (Matrix.diagonal ((ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L]
            (ipk.φ, ipk.ψ)).1 * (grid1DKernel N h δ ⊙ ipk.Γ) *
          Matrix.diagonal ((ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L]
            (ipk.φ, ipk.ψ)).2)ᵀ =
          Matrix.diagonal ((ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L]
            (ipk.φ, ipk.ψ)).2 * (coltMatrix d d' qL qU)ᵀ *
          Matrix.diagonal ((ipotInnerStep u v (grid1DKernel N h δ ⊙ ipk.Γ))^[L]
            (ipk.φ, ipk.ψ)).1 := by
        rw [hQeq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [hT, ← hQTeq, hscale, hmul_comm]
    refine ⟨?_, ?_, hΓeq, hΓTeq⟩
    · rw [fs2Run1D_succ, ipotRun_succ, ipotOuterStep_φ]; exact hfst
    · rw [fs2Run1D_succ, ipotRun_succ, ipotOuterStep_ψ]; exact hsnd

/-- State of the literal 1D FS-2 pseudocode storing scaling vectors `φ, ψ`, diagonal `γ`, a single
shared superdiagonal `γ'`, lower and upper ratios `αL, αU` of $Q$, and lower and upper ratios
`βL, βU` of $Q^\top$. -/
structure FS2LiteralState1D (N : ℕ) where
  /-- Row scaling vector `φ`. -/
  φ : Fin N → ℝ
  /-- Column scaling vector `ψ`. -/
  ψ : Fin N → ℝ
  /-- Diagonal `γ`. -/
  γ : Fin N → ℝ
  /-- Shared superdiagonal `γ'`. -/
  γ' : Fin (N - 1) → ℝ
  /-- Lower ratio `α^L` of `Q`. -/
  αL : Fin (N - 1) → ℝ
  /-- Upper ratio `α^U` of `Q`. -/
  αU : Fin (N - 2) → ℝ
  /-- Lower ratio `β^L` of `Qᵀ`. -/
  βL : Fin (N - 1) → ℝ
  /-- Upper ratio `β^U` of `Qᵀ`. -/
  βU : Fin (N - 2) → ℝ

/-- Initialization of the literal 1D FS-2 pseudocode setting `φ = ψ = 1 / N`, `γ = 1`, and
`γ', αL, αU, βL, βU` to the constant vector $\lambda = e^{-h/\delta}$. -/
noncomputable def fs2LiteralInit1D (N : ℕ) (h δ : ℝ) : FS2LiteralState1D N :=
  let lam := Real.exp (-h / δ)
  { φ := fun _ ↦ (1 : ℝ) / N
    ψ := fun _ ↦ (1 : ℝ) / N
    γ := 1
    γ' := fun _ ↦ lam
    αL := fun _ ↦ lam
    αU := fun _ ↦ lam
    βL := fun _ ↦ lam
    βU := fun _ ↦ lam }

/-- Inner Sinkhorn step of the literal 1D FS-2 pseudocode passing the shared superdiagonal `γ'` to
both `cmv φ γ γ' βL βU` and `cmv ψ γ γ' αL αU`. -/
noncomputable def fs2LiteralInnerStep {N : ℕ} (u v : Fin N → ℝ) (γ : Fin N → ℝ)
    (γ' αL βL : Fin (N - 1) → ℝ) (αU βU : Fin (N - 2) → ℝ)
    (φψ : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  let ψ' := vecDiv v (cmv φψ.1 γ γ' βL βU)
  let φ' := vecDiv u (cmv ψ' γ γ' αL αU)
  (φ', ψ')

/-- Outer update of the literal 1D FS-2 pseudocode, running `L` literal inner steps and updating
`γ` by `φ * ψ` while multiplying `γ', αL, αU, βL, βU` by $\lambda = e^{-h/\delta}$ and the
diagonal scaling ratios. -/
noncomputable def fs2LiteralOuterStep {N : ℕ} (u v : Fin N → ℝ) (h δ : ℝ) (L : ℕ)
    (s : FS2LiteralState1D N) : FS2LiteralState1D N :=
  let lam := Real.exp (-h / δ)
  let φψ := (fs2LiteralInnerStep u v s.γ s.γ' s.αL s.βL s.αU s.βU)^[L] (s.φ, s.ψ)
  let φ' := φψ.1
  let ψ' := φψ.2
  { φ := φ'
    ψ := ψ'
    γ := φ' * ψ' * s.γ
    γ' := fun i ↦ lam * s.γ' i * φ' ⟨i.1, by omega⟩ * ψ' ⟨i.1 + 1, by omega⟩
    αL := fun i ↦ lam * s.αL i * (φ' ⟨i.1 + 1, by omega⟩ / φ' ⟨i.1, by omega⟩)
    αU := fun i ↦ lam * s.αU i * (φ' ⟨i.1, by omega⟩ / φ' ⟨i.1 + 1, by omega⟩)
    βL := fun i ↦ lam * s.βL i * (ψ' ⟨i.1 + 1, by omega⟩ / ψ' ⟨i.1, by omega⟩)
    βU := fun i ↦ lam * s.βU i * (ψ' ⟨i.1, by omega⟩ / ψ' ⟨i.1 + 1, by omega⟩) }

/-- Result of iterating `fs2LiteralOuterStep` `t` times from `fs2LiteralInit1D N h δ`. -/
noncomputable def fs2LiteralRun (N : ℕ) (u v : Fin N → ℝ) (h δ : ℝ) (L t : ℕ) :
    FS2LiteralState1D N :=
  (fs2LiteralOuterStep u v h δ L)^[t] (fs2LiteralInit1D N h δ)

private lemma cmv_fin2_zero (b g0 : Fin 2 → ℝ) (g' r0 : Fin 1 → ℝ) (r' : Fin 0 → ℝ) :
    cmv b g0 g' r0 r' 0 = g0 0 * b 0 + g' 0 * b 1 := by
  rw [cmv_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h00 : coltMatrix g0 g' r0 r' 0 0 = g0 0 := coltMatrix_apply_diag g0 g' r0 r' 0
  have h01 : coltMatrix g0 g' r0 r' 0 1 = g' 0 := coltMatrix_apply_superdiag g0 g' r0 r' 0
  rw [h00, h01]

private lemma cmv_fin2_one (b g0 : Fin 2 → ℝ) (g' r0 : Fin 1 → ℝ) (r' : Fin 0 → ℝ) :
    cmv b g0 g' r0 r' 1 = (g0 0 * r0 0) * b 0 + g0 1 * b 1 := by
  rw [cmv_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h10 : coltMatrix g0 g' r0 r' 1 0 = g0 0 * r0 0 := coltMatrix_apply_subdiag g0 g' r0 r' 0
  have h11 : coltMatrix g0 g' r0 r' 1 1 = g0 1 := coltMatrix_apply_diag g0 g' r0 r' 1
  rw [h10, h11]

/-- Explicit counterexample for the literal 1D FS-2 pseudocode (`fs2LiteralRun`) at $N = 2$ with
strictly positive discrete probability distributions $u = (1/4, 3/4)$ and $v = (1/2, 1/2)$ and
parameters $h = 1$, $\delta = 1$, $L = 1$:
1. After one outer step, `coltMatrix fs1.γ fs1.γ' fs1.αL fs1.αU` has $(0, 1)$-entry
   $\lambda^2 / (4(1 + \lambda))$ (representing $K \odot \Gamma^{(1)}$ rather than $\Gamma^{(1)}$,
   whose $(0, 1)$-entry is $\lambda / (4(1 + \lambda))$).
2. At the second outer step, reusing `γ'` inside `cmv φ γ γ' βL βU` makes `fs2.ψ 0` differ
   strictly from `ip2.ψ 0`. -/
theorem fs2Literal_ne_ipot_at_step_two :
    let u : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let v : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let fs1 := fs2LiteralRun 2 u v 1 1 1 1
    let fs2 := fs2LiteralRun 2 u v 1 1 1 2
    let ip1 := ipotRun u v (grid1DKernel 2 1 1) 1 1
    let ip2 := ipotRun u v (grid1DKernel 2 1 1) 1 2
    IsProbVec u ∧ IsProbVec v ∧ (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      coltMatrix fs1.γ fs1.γ' fs1.αL fs1.αU 0 1 ≠ ip1.Γ 0 1 ∧ fs2.ψ 0 ≠ ip2.ψ 0 := by
  intro u v fs1 fs2 ip1 ip2
  have hu_pos : ∀ i : Fin 2, 0 < u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hv_pos : ∀ j : Fin 2, 0 < v j := fun j ↦ by fin_cases j <;> norm_num [v]
  have hu_prob : IsProbVec u :=
    (isProbVec_iff u).mpr ⟨fun i ↦ (hu_pos i).le, by simp [Fin.sum_univ_two, u]; norm_num⟩
  have hv_prob : IsProbVec v :=
    (isProbVec_iff v).mpr ⟨fun j ↦ (hv_pos j).le, by simp [Fin.sum_univ_two, v]; norm_num⟩
  set lam := Real.exp (-1) with hlam_def
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have h1lam_ne : 1 + lam ≠ 0 := by positivity
  have hψ1_fs : fs1.ψ = fun _ ↦ 1 / (1 + lam) := by
    ext j
    have hj : fs1.ψ j = (fs2LiteralInnerStep u v (fs2LiteralInit1D 2 1 1).γ
        (fs2LiteralInit1D 2 1 1).γ' (fs2LiteralInit1D 2 1 1).αL (fs2LiteralInit1D 2 1 1).βL
        (fs2LiteralInit1D 2 1 1).αU (fs2LiteralInit1D 2 1 1).βU
        ((fs2LiteralInit1D 2 1 1).φ, (fs2LiteralInit1D 2 1 1).ψ)).2 j := rfl
    rw [hj]; dsimp only [fs2LiteralInnerStep]; rw [vecDiv_apply]
    fin_cases j
    · change v 0 / cmv (fs2LiteralInit1D 2 1 1).φ (fs2LiteralInit1D 2 1 1).γ
        (fs2LiteralInit1D 2 1 1).γ' (fs2LiteralInit1D 2 1 1).βL (fs2LiteralInit1D 2 1 1).βU 0 =
        1 / (1 + lam)
      rw [cmv_fin2_zero]
      simp only [fs2LiteralInit1D, Pi.one_apply, Nat.cast_ofNat, div_one, ← hlam_def, v,
        Matrix.cons_val_zero]
      field_simp
    · change v 1 / cmv (fs2LiteralInit1D 2 1 1).φ (fs2LiteralInit1D 2 1 1).γ
        (fs2LiteralInit1D 2 1 1).γ' (fs2LiteralInit1D 2 1 1).βL (fs2LiteralInit1D 2 1 1).βU 1 =
        1 / (1 + lam)
      rw [cmv_fin2_one]
      have hv1 : v 1 = 1 / 2 := by simp [v]
      have h1 : (fs2LiteralInit1D 2 1 1).φ 0 = 1 / 2 := by norm_num [fs2LiteralInit1D]
      have h2 : (fs2LiteralInit1D 2 1 1).φ 1 = 1 / 2 := by norm_num [fs2LiteralInit1D]
      have hg0 : (fs2LiteralInit1D 2 1 1).γ 0 = 1 := rfl
      have hg1 : (fs2LiteralInit1D 2 1 1).γ 1 = 1 := rfl
      have hbl : (fs2LiteralInit1D 2 1 1).βL 0 = lam := by simp [fs2LiteralInit1D, ← hlam_def]
      rw [hv1, h1, h2, hg0, hg1, hbl]
      field_simp; ring
  have hφ1_fs : fs1.φ = u := by
    have hψeq : vecDiv v (cmv (fs2LiteralInit1D 2 1 1).φ (fs2LiteralInit1D 2 1 1).γ
        (fs2LiteralInit1D 2 1 1).γ' (fs2LiteralInit1D 2 1 1).βL (fs2LiteralInit1D 2 1 1).βU) =
        fun _ ↦ 1 / (1 + lam) := hψ1_fs
    ext i
    have hi : fs1.φ i = (fs2LiteralInnerStep u v (fs2LiteralInit1D 2 1 1).γ
        (fs2LiteralInit1D 2 1 1).γ' (fs2LiteralInit1D 2 1 1).αL (fs2LiteralInit1D 2 1 1).βL
        (fs2LiteralInit1D 2 1 1).αU (fs2LiteralInit1D 2 1 1).βU
        ((fs2LiteralInit1D 2 1 1).φ, (fs2LiteralInit1D 2 1 1).ψ)).1 i := rfl
    rw [hi]; dsimp only [fs2LiteralInnerStep]; rw [hψeq, vecDiv_apply]
    fin_cases i
    · change u 0 / cmv (fun _ ↦ 1 / (1 + lam)) (fs2LiteralInit1D 2 1 1).γ
        (fs2LiteralInit1D 2 1 1).γ' (fs2LiteralInit1D 2 1 1).αL (fs2LiteralInit1D 2 1 1).αU 0 = u 0
      rw [cmv_fin2_zero]
      have hg0 : (fs2LiteralInit1D 2 1 1).γ 0 = 1 := rfl
      have hg' : (fs2LiteralInit1D 2 1 1).γ' 0 = lam := by simp [fs2LiteralInit1D, ← hlam_def]
      rw [hg0, hg']
      field_simp
    · change u 1 / cmv (fun _ ↦ 1 / (1 + lam)) (fs2LiteralInit1D 2 1 1).γ
        (fs2LiteralInit1D 2 1 1).γ' (fs2LiteralInit1D 2 1 1).αL (fs2LiteralInit1D 2 1 1).αU 1 = u 1
      rw [cmv_fin2_one]
      have hg0 : (fs2LiteralInit1D 2 1 1).γ 0 = 1 := rfl
      have hg1 : (fs2LiteralInit1D 2 1 1).γ 1 = 1 := rfl
      have hal : (fs2LiteralInit1D 2 1 1).αL 0 = lam := by simp [fs2LiteralInit1D, ← hlam_def]
      rw [hg0, hg1, hal]
      field_simp; ring
  have hfs_ip_1 : fs1.φ = ip1.φ ∧ fs1.ψ = ip1.ψ := by
    have hK0 : grid1DKernel 2 1 1 ⊙ (ipotInit (Fin 2) (Fin 2)).Γ =
        coltMatrix (fun _ : Fin 2 ↦ 1) (fun _ : Fin 1 ↦ lam) (fun _ : Fin 1 ↦ lam)
          (fun _ : Fin 0 ↦ lam) := by
      rw [ipotInit_Γ, Matrix.hadamard_of_one, grid1DKernel_eq_coltMatrix 2 1 1]
      simp [← hlam_def]
    have hK0T : (coltMatrix (fun _ : Fin 2 ↦ 1) (fun _ : Fin 1 ↦ lam) (fun _ : Fin 1 ↦ lam)
        (fun _ : Fin 0 ↦ lam))ᵀ =
        coltMatrix (fun _ : Fin 2 ↦ 1) (fun _ : Fin 1 ↦ lam) (fun _ : Fin 1 ↦ lam)
          (fun _ : Fin 0 ↦ lam) := by
      rw [← hK0, hadamard_transpose, grid1DKernel_transpose, ipotInit_Γ]
      ext i j; rfl
    have hstep1 : fs2LiteralInnerStep u v 1 (fun _ ↦ lam) (fun _ ↦ lam) (fun _ ↦ lam)
          (fun _ ↦ lam) (fun _ ↦ lam) (fun _ ↦ 1 / 2, fun _ ↦ 1 / 2) =
        ipotInnerStep u v (grid1DKernel 2 1 1 ⊙ (ipotInit (Fin 2) (Fin 2)).Γ)
          (fun _ ↦ 1 / 2, fun _ ↦ 1 / 2) := by
      rw [fs2LiteralInnerStep, ipotInnerStep_def, hK0, cmv_eq_mulVec, cmv_eq_mulVec, hK0T]; rfl
    have hip_init_φ : (ipotInit (Fin 2) (Fin 2)).φ = fun _ ↦ 1 / 2 := by
      rw [ipotInit_φ]; norm_num
    have hip_init_ψ : (ipotInit (Fin 2) (Fin 2)).ψ = fun _ ↦ 1 / 2 := by
      rw [ipotInit_ψ]; norm_num
    have hip_eq : (ipotInnerStep u v (grid1DKernel 2 1 1 ⊙ (ipotInit (Fin 2) (Fin 2)).Γ)
        ((ipotInit (Fin 2) (Fin 2)).φ, (ipotInit (Fin 2) (Fin 2)).ψ)) =
        (fs2LiteralInnerStep u v 1 (fun _ ↦ lam) (fun _ ↦ lam) (fun _ ↦ lam) (fun _ ↦ lam)
          (fun _ ↦ lam) (fun _ ↦ 1 / 2, fun _ ↦ 1 / 2)) := by
      rw [hip_init_φ, hip_init_ψ, ← hstep1]
    have hinit_eq : fs2LiteralInnerStep u v (fs2LiteralInit1D 2 1 1).γ
        (fs2LiteralInit1D 2 1 1).γ' (fs2LiteralInit1D 2 1 1).αL (fs2LiteralInit1D 2 1 1).βL
        (fs2LiteralInit1D 2 1 1).αU (fs2LiteralInit1D 2 1 1).βU
        ((fs2LiteralInit1D 2 1 1).φ, (fs2LiteralInit1D 2 1 1).ψ) =
        fs2LiteralInnerStep u v 1 (fun _ ↦ lam) (fun _ ↦ lam) (fun _ ↦ lam) (fun _ ↦ lam)
          (fun _ ↦ lam) (fun _ ↦ 1 / 2, fun _ ↦ 1 / 2) := by
      simp [fs2LiteralInit1D, ← hlam_def]
    have hip1_φ : ip1.φ = fs1.φ := by
      have h1 : ip1.φ = (ipotInnerStep u v (grid1DKernel 2 1 1 ⊙ (ipotInit (Fin 2) (Fin 2)).Γ)
          ((ipotInit (Fin 2) (Fin 2)).φ, (ipotInit (Fin 2) (Fin 2)).ψ)).1 := by
        simp [ip1, ipotRun_succ, ipotRun_zero, ipotOuterStep_φ]
      rw [h1, hip_eq, ← hinit_eq]; rfl
    have hip1_ψ : ip1.ψ = fs1.ψ := by
      have h1 : ip1.ψ = (ipotInnerStep u v (grid1DKernel 2 1 1 ⊙ (ipotInit (Fin 2) (Fin 2)).Γ)
          ((ipotInit (Fin 2) (Fin 2)).φ, (ipotInit (Fin 2) (Fin 2)).ψ)).2 := by
        simp [ip1, ipotRun_succ, ipotRun_zero, ipotOuterStep_ψ]
      rw [h1, hip_eq, ← hinit_eq]; rfl
    exact ⟨hip1_φ.symm, hip1_ψ.symm⟩
  have h1neq : coltMatrix fs1.γ fs1.γ' fs1.αL fs1.αU 0 1 ≠ ip1.Γ 0 1 := by
    have hL : coltMatrix fs1.γ fs1.γ' fs1.αL fs1.αU 0 1 = lam ^ 2 * (1 / 4) / (1 + lam) := by
      have hsup : coltMatrix fs1.γ fs1.γ' fs1.αL fs1.αU ⟨(0 : Fin 1).1, by omega⟩
          ⟨(0 : Fin 1).1 + 1, by omega⟩ = fs1.γ' 0 :=
        coltMatrix_apply_superdiag fs1.γ fs1.γ' fs1.αL fs1.αU 0
      change coltMatrix fs1.γ fs1.γ' fs1.αL fs1.αU ⟨(0 : Fin 1).1, by omega⟩
          ⟨(0 : Fin 1).1 + 1, by omega⟩ = _
      rw [hsup]
      have hγ' : fs1.γ' 0 = lam * lam * fs1.φ 0 * fs1.ψ 1 := by
        simp [fs1, fs2LiteralRun, fs2LiteralOuterStep, fs2LiteralInit1D, ← hlam_def]
      rw [hγ', hφ1_fs, hψ1_fs]; simp only [u, Matrix.cons_val_zero]; ring
    have hR : ip1.Γ 0 1 = lam * (1 / 4) / (1 + lam) := by
      have hG : ip1.Γ = Matrix.diagonal ip1.φ *
          (grid1DKernel 2 1 1 ⊙ (ipotInit (Fin 2) (Fin 2)).Γ) * Matrix.diagonal ip1.ψ := by
        simp only [ip1, ipotRun_succ, ipotRun_zero]
        exact ipotOuterStep_Γ_eq u v (grid1DKernel 2 1 1) 1 (ipotInit (Fin 2) (Fin 2))
      rw [hG, Matrix.mul_diagonal, Matrix.diagonal_mul, ← hfs_ip_1.1, ← hfs_ip_1.2, hφ1_fs, hψ1_fs]
      simp only [Matrix.hadamard_apply, ipotInit_Γ, Matrix.of_apply, Pi.one_apply, mul_one,
        grid1DKernel_apply, Fin.val_zero, Fin.val_one, u, Matrix.cons_val_zero]
      have hexp : Real.exp (-1 / 1) ^ (max 0 1 - min 0 1) = lam := by
        rw [hlam_def]; norm_num
      rw [hexp]; ring
    rw [hL, hR]; intro heq
    have hlam1 : lam = 1 := by
      have hmul : lam ^ 2 * (1 / 4) = lam * (1 / 4) := by
        have := congr_arg (· * (1 + lam)) heq
        simpa [div_mul_cancel₀ _ h1lam_ne] using this
      have hsq : lam * lam = lam := by linarith
      exact mul_right_cancel₀ hlam_ne (by linarith)
    have : Real.exp (-1) < Real.exp 0 := Real.exp_strictMono (by norm_num)
    rw [Real.exp_zero, ← hlam_def, hlam1] at this; exact lt_irrefl 1 this
  have h2neq : fs2.ψ 0 ≠ ip2.ψ 0 := by
    have hfs2ψ : fs2.ψ 0 = (1 / 2) / ((1 + 3 * lam ^ 2) / (16 * (1 + lam))) := by
      have h2 : fs2.ψ 0 = (fs2LiteralInnerStep u v fs1.γ fs1.γ' fs1.αL fs1.βL fs1.αU fs1.βU
          (fs1.φ, fs1.ψ)).2 0 := rfl
      rw [h2]; dsimp only [fs2LiteralInnerStep]; rw [vecDiv_apply, cmv_fin2_zero]
      have hγ0 : fs1.γ 0 = (1 / 4) / (1 + lam) := by
        have h : fs1.γ 0 = fs1.φ 0 * fs1.ψ 0 * 1 := by
          simp [fs1, fs2LiteralRun, fs2LiteralOuterStep, fs2LiteralInit1D]
        rw [h, hφ1_fs, hψ1_fs]; simp only [u, Matrix.cons_val_zero]; ring
      have hγ'0 : fs1.γ' 0 = lam ^ 2 * (1 / 4) / (1 + lam) := by
        have h : fs1.γ' 0 = lam * lam * fs1.φ 0 * fs1.ψ 1 := by
          simp [fs1, fs2LiteralRun, fs2LiteralOuterStep, fs2LiteralInit1D, ← hlam_def]
        rw [h, hφ1_fs, hψ1_fs]; simp only [u, Matrix.cons_val_zero]; ring
      rw [hγ0, hγ'0, hφ1_fs]
      have hu0 : u 0 = 1 / 4 := by simp [u]
      have hu1 : u 1 = 3 / 4 := by simp [u]
      have hv0 : v 0 = 1 / 2 := by simp [v]
      rw [hu0, hu1, hv0]
      have hsum : (1 / 4) / (1 + lam) * (1 / 4) + lam ^ 2 * (1 / 4) / (1 + lam) * (3 / 4) =
          (1 + 3 * lam ^ 2) / (16 * (1 + lam)) := by
        field_simp; ring
      rw [hsum]
    have hip2ψ : ip2.ψ 0 = (1 / 2) / ((1 + 9 * lam ^ 2) / (16 * (1 + lam))) := by
      have h2 : ip2.ψ 0 = (ipotInnerStep u v (grid1DKernel 2 1 1 ⊙ ip1.Γ) (ip1.φ, ip1.ψ)).2 0 := by
        simp [ip2, ip1, ipotRun_succ, ipotOuterStep_ψ]
      rw [h2, ipotInnerStep_snd, vecDiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.transpose_apply]
      have hG1 : ip1.Γ = Matrix.diagonal ip1.φ *
          (grid1DKernel 2 1 1 ⊙ (ipotInit (Fin 2) (Fin 2)).Γ) * Matrix.diagonal ip1.ψ := by
        simp only [ip1, ipotRun_succ, ipotRun_zero]
        exact ipotOuterStep_Γ_eq u v (grid1DKernel 2 1 1) 1 (ipotInit (Fin 2) (Fin 2))
      have hQ00 : (grid1DKernel 2 1 1 ⊙ ip1.Γ) 0 0 = (1 / 4) / (1 + lam) := by
        rw [Matrix.hadamard_apply, hG1, Matrix.mul_diagonal, Matrix.diagonal_mul,
          ← hfs_ip_1.1, ← hfs_ip_1.2, hφ1_fs, hψ1_fs]
        simp only [Matrix.hadamard_apply, ipotInit_Γ, Matrix.of_apply, Pi.one_apply, mul_one,
          grid1DKernel_apply, Fin.val_zero, max_self, min_self, Nat.sub_self, pow_zero, one_mul,
          u, Matrix.cons_val_zero]
        ring
      have hQ10 : (grid1DKernel 2 1 1 ⊙ ip1.Γ) 1 0 = lam ^ 2 * (3 / 4) / (1 + lam) := by
        rw [Matrix.hadamard_apply, hG1, Matrix.mul_diagonal, Matrix.diagonal_mul,
          ← hfs_ip_1.1, ← hfs_ip_1.2, hφ1_fs, hψ1_fs]
        have hu1 : u 1 = 3 / 4 := by simp [u]
        simp only [Matrix.hadamard_apply, ipotInit_Γ, Matrix.of_apply, Pi.one_apply, mul_one,
          grid1DKernel_apply, Fin.val_one, Fin.val_zero, hu1]
        have hexp : Real.exp (-1 / 1) ^ (max 1 0 - min 1 0) = lam := by
          rw [hlam_def]; norm_num
        rw [hexp]; ring
      rw [hQ00, hQ10, ← hfs_ip_1.1, hφ1_fs]
      dsimp only
      have hu0 : u 0 = 1 / 4 := by simp [u]
      have hu1 : u 1 = 3 / 4 := by simp [u]
      have hv0 : v 0 = 1 / 2 := by simp [v]
      rw [hu0, hu1, hv0]
      have hsum : (1 / 4) / (1 + lam) * (1 / 4) + lam ^ 2 * (3 / 4) / (1 + lam) * (3 / 4) =
          (1 + 9 * lam ^ 2) / (16 * (1 + lam)) := by
        field_simp; ring
      rw [hsum]
    rw [hfs2ψ, hip2ψ]; intro heq
    have hden : (1 + 3 * lam ^ 2) / (16 * (1 + lam)) = (1 + 9 * lam ^ 2) / (16 * (1 + lam)) := by
      have hd1 : (1 + 3 * lam ^ 2) / (16 * (1 + lam)) ≠ 0 := by positivity
      have hd2 : (1 + 9 * lam ^ 2) / (16 * (1 + lam)) ≠ 0 := by positivity
      have hinv := congr_arg (· * (1 / 2)⁻¹) heq
      simp only [div_eq_mul_inv] at hinv ⊢
      have : ((1 + 3 * lam ^ 2) * (16 * (1 + lam))⁻¹)⁻¹ =
          ((1 + 9 * lam ^ 2) * (16 * (1 + lam))⁻¹)⁻¹ := by linarith
      exact inv_inj.mp this
    have hnum : 1 + 3 * lam ^ 2 = 1 + 9 * lam ^ 2 := by
      have := congr_arg (· * (16 * (1 + lam))) hden
      simpa [div_mul_cancel₀ _ (by positivity : (16 * (1 + lam)) ≠ 0)] using this
    linarith [sq_pos_of_pos hlam_pos]
  exact ⟨hu_prob, hv_prob, hu_pos, hv_pos, h1neq, h2neq⟩

/-! ### $O(N)$ Wasserstein-1 cost summation and upper-recurrence discrepancy -/

private def coltLowerRecAux {N : ℕ} (h : ℝ) (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) :
    (k : ℕ) → k < N → ℝ × ℝ
  | 0, hk => (0, h * γ ⟨0, hk⟩)
  | k + 1, hk =>
    let prev := coltLowerRecAux h γ r k (by omega)
    (r ⟨k, by omega⟩ * (prev.1 + prev.2), r ⟨k, by omega⟩ * prev.2 + h * γ ⟨k + 1, hk⟩)

/-- $O(N)$ forward linear recurrence computing the lower-triangular row cost sums $p_i$ of
`grid1DCost N h ⊙ coltMatrix γ γ' r r'`. -/
def coltLowerRowCost {N : ℕ} (h : ℝ) (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) (i : Fin N) : ℝ :=
  (coltLowerRecAux h γ r i.1 i.2).1

/-- Auxiliary $O(N)$ forward sequence $p'_i = \sum_{j=0}^{i} h \gamma_j \prod_{m=j}^{i-1} r_m$. -/
def coltLowerAuxCost {N : ℕ} (h : ℝ) (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) (i : Fin N) : ℝ :=
  (coltLowerRecAux h γ r i.1 i.2).2

/-- Initial value `coltLowerRowCost h γ r ⟨0, hN⟩ = 0` at row `0`. -/
@[simp]
theorem coltLowerRowCost_zero {N : ℕ} (hN : 0 < N) (h : ℝ) (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) :
    coltLowerRowCost h γ r ⟨0, hN⟩ = 0 := by rfl

/-- Initial value `coltLowerAuxCost h γ r ⟨0, hN⟩ = h * γ ⟨0, hN⟩` at row `0`. -/
@[simp]
theorem coltLowerAuxCost_zero {N : ℕ} (hN : 0 < N) (h : ℝ) (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) :
    coltLowerAuxCost h γ r ⟨0, hN⟩ = h * γ ⟨0, hN⟩ := by rfl

/-- Forward recurrence step for `coltLowerRowCost`. -/
@[simp]
theorem coltLowerRowCost_succ {N : ℕ} (h : ℝ) (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ)
    (i : Fin (N - 1)) :
    coltLowerRowCost h γ r ⟨i.1 + 1, by omega⟩ =
      r i * (coltLowerRowCost h γ r ⟨i.1, by omega⟩ + coltLowerAuxCost h γ r ⟨i.1, by omega⟩) := by
  rfl

/-- Forward recurrence step for `coltLowerAuxCost`. -/
@[simp]
theorem coltLowerAuxCost_succ {N : ℕ} (h : ℝ) (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ)
    (i : Fin (N - 1)) :
    coltLowerAuxCost h γ r ⟨i.1 + 1, by omega⟩ =
      r i * coltLowerAuxCost h γ r ⟨i.1, by omega⟩ + h * γ ⟨i.1 + 1, by omega⟩ := by rfl

/-- Exactness of the lower-triangular $O(N)$ cost summation for all `N : ℕ` and `0 ≤ h`. -/
theorem coltLowerRowCost_eq_sum {N : ℕ} {h : ℝ} (hh : 0 ≤ h) (γ : Fin N → ℝ)
    (γ' : Fin (N - 1) → ℝ) (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) (i : Fin N) :
    coltLowerRowCost h γ r i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ i.1),
        grid1DCost N h i j * coltMatrix γ γ' r r' i j := by
  let L : Fin N → ℝ := fun k ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ k.1),
      grid1DCost N h k j * coltMatrix γ γ' r r' k j
  let A : Fin N → ℝ := fun k ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ k.1), h * lColtMatrix γ r k j
  have haux : ∀ (k : ℕ) (hk : k < N),
      coltLowerRecAux h γ r k hk = (L ⟨k, hk⟩, A ⟨k, hk⟩) := by
    intro k; induction k with
    | zero =>
      intro hk
      have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ 0) = {⟨0, hk⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      refine Prod.ext ?_ ?_
      · dsimp only [coltLowerRecAux, L]; rw [hfilt, Finset.sum_singleton, grid1DCost_diag, zero_mul]
      · dsimp only [coltLowerRecAux, A]
        rw [hfilt, Finset.sum_singleton, lColtMatrix_apply_diag]
    | succ k ih =>
      intro hk
      let i₀ : Fin (N - 1) := ⟨k, by omega⟩
      let i₁ : Fin N := ⟨k + 1, hk⟩
      have hprev := ih (by omega)
      set s := Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ k)
      have hi₁_notMem : i₁ ∉ s := by simp [s, i₁]
      have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ k + 1) = insert i₁ s := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s, i₁,
          Fin.ext_iff]; omega
      have hL : r i₀ * (L ⟨k, by omega⟩ + A ⟨k, by omega⟩) = L i₁ := by
        dsimp only [L, A]
        rw [hfilt, Finset.sum_insert hi₁_notMem, grid1DCost_diag, zero_mul, zero_add,
          mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j.1 ≤ i₀.1 := (Finset.mem_filter.mp hj).2
        have hjk_le : (j : Fin N) ≤ ⟨k, by omega⟩ := Fin.mk_le_mk.mpr hjk
        have hj1_le : (j : Fin N) ≤ i₁ := Fin.mk_le_mk.mpr (Nat.le_succ_of_le hjk)
        rw [coltMatrix_apply_of_le _ _ _ _ hjk_le, coltMatrix_apply_of_le _ _ _ _ hj1_le,
          lColtMatrix_succ_row γ r i₀ j hjk, grid1DCost_apply_nat_of_nonneg N hh ⟨k, by omega⟩ j,
          grid1DCost_apply_nat_of_nonneg N hh i₁ j]
        have hm1 : max k j.1 - min k j.1 = k - j.1 := by rw [max_eq_left hjk, min_eq_right hjk]
        have hm2 : max (k + 1) j.1 - min (k + 1) j.1 = k + 1 - j.1 := by
          rw [max_eq_left (Nat.le_succ_of_le hjk), min_eq_right (Nat.le_succ_of_le hjk)]
        rw [hm1, hm2, show k + 1 - j.1 = (k - j.1) + 1 by omega, Nat.cast_add, Nat.cast_one]
        change r i₀ * (↑(k - j.1) * h * lColtMatrix γ r ⟨k, _⟩ j) +
            r i₀ * (h * lColtMatrix γ r ⟨k, _⟩ j) =
          (↑(k - j.1) + 1) * h * (r i₀ * lColtMatrix γ r ⟨k, _⟩ j)
        ring
      have hA : r i₀ * A ⟨k, by omega⟩ + h * γ i₁ = A i₁ := by
        dsimp only [A]
        rw [hfilt, Finset.sum_insert hi₁_notMem, lColtMatrix_apply_diag, add_comm]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j.1 ≤ i₀.1 := (Finset.mem_filter.mp hj).2
        change r i₀ * (h * lColtMatrix γ r ⟨i₀.1, _⟩ j) = h * lColtMatrix γ r ⟨i₀.1 + 1, hk⟩ j
        rw [lColtMatrix_succ_row γ r i₀ j hjk]; ring
      rw [coltLowerRecAux, hprev]
      exact Prod.ext hL hA
  exact congrArg Prod.fst (haux i.1 i.2)

private def coltUpperRecAux {N : ℕ} (h : ℝ) (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    (k : ℕ) → k < N → ℝ × ℝ
  | 0, _ => (0, 0)
  | 1, _ => (h * γ' ⟨N - 2, by omega⟩, h * γ' ⟨N - 2, by omega⟩)
  | m + 2, _ =>
    let prev := coltUpperRecAux h γ' r' (m + 1) (by omega)
    let j : Fin (N - 2) := ⟨N - 1 - (m + 2), by omega⟩
    let g : Fin (N - 1) := ⟨N - 1 - (m + 2), by omega⟩
    (r' j * (prev.1 + prev.2) + h * γ' g, r' j * prev.2 + h * γ' g)

private lemma coltUpperRecAux_congr {N : ℕ} (h : ℝ) (γ' : Fin (N - 1) → ℝ)
    (r' : Fin (N - 2) → ℝ) {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : k₁ < N) (h₂ : k₂ < N) :
    coltUpperRecAux h γ' r' k₁ h₁ = coltUpperRecAux h γ' r' k₂ h₂ := by subst hk; rfl

/-- Repaired $O(N)$ backward linear recurrence computing the strictly-upper-triangular row cost
sums $q_j = \sum_{k=j+1}^{N-1} (k - j) h \gamma'_{k-1} \prod_{m=j}^{k-2} r'_m$ of
`grid1DCost N h ⊙ coltMatrix γ γ' r r'`. -/
def coltUpperRowCost {N : ℕ} (h : ℝ) (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    (i : Fin N) : ℝ :=
  (coltUpperRecAux h γ' r' (N - 1 - i.1) (by omega)).1

/-- Auxiliary $O(N)$ backward sequence $q'_j = \sum_{k=j+1}^{N-1} h \gamma'_{k-1}
\prod_{m=j}^{k-2} r'_m$. -/
def coltUpperAuxCost {N : ℕ} (h : ℝ) (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    (i : Fin N) : ℝ :=
  (coltUpperRecAux h γ' r' (N - 1 - i.1) (by omega)).2

/-- Boundary value `coltUpperRowCost h γ' r' ⟨N - 1, _⟩ = 0` at the last row. -/
@[simp]
theorem coltUpperRowCost_last {N : ℕ} (hN : 0 < N) (h : ℝ) (γ' : Fin (N - 1) → ℝ)
    (r' : Fin (N - 2) → ℝ) : coltUpperRowCost h γ' r' ⟨N - 1, by omega⟩ = 0 :=
  congrArg Prod.fst (coltUpperRecAux_congr h γ' r' (Nat.sub_self (N - 1)) _ hN)

/-- Penultimate row value `coltUpperRowCost h γ' r' ⟨N - 2, _⟩ = h * γ' ⟨N - 2, _⟩`. -/
@[simp]
theorem coltUpperRowCost_penultimate {N : ℕ} (hN : 2 ≤ N) (h : ℝ) (γ' : Fin (N - 1) → ℝ)
    (r' : Fin (N - 2) → ℝ) :
    coltUpperRowCost h γ' r' ⟨N - 2, by omega⟩ = h * γ' ⟨N - 2, by omega⟩ := by
  have h1 := congrArg Prod.fst (coltUpperRecAux_congr h γ' r' (k₁ := N - 1 - (N - 2)) (k₂ := 1)
    (by omega) (by omega) (by omega))
  exact h1

/-- Penultimate row value `coltUpperAuxCost h γ' r' ⟨N - 2, _⟩ = h * γ' ⟨N - 2, _⟩`. -/
@[simp]
theorem coltUpperAuxCost_penultimate {N : ℕ} (hN : 2 ≤ N) (h : ℝ) (γ' : Fin (N - 1) → ℝ)
    (r' : Fin (N - 2) → ℝ) :
    coltUpperAuxCost h γ' r' ⟨N - 2, by omega⟩ = h * γ' ⟨N - 2, by omega⟩ := by
  have h1 := congrArg Prod.snd (coltUpperRecAux_congr h γ' r' (k₁ := N - 1 - (N - 2)) (k₂ := 1)
    (by omega) (by omega) (by omega))
  exact h1

/-- Backward recurrence step for `coltUpperRowCost`. -/
@[simp]
theorem coltUpperRowCost_pred {N : ℕ} (h : ℝ) (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    (j : Fin (N - 2)) :
    coltUpperRowCost h γ' r' ⟨j.1, by omega⟩ =
      r' j * (coltUpperRowCost h γ' r' ⟨j.1 + 1, by omega⟩ +
        coltUpperAuxCost h γ' r' ⟨j.1 + 1, by omega⟩) + h * γ' ⟨j.1, by omega⟩ := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ N - 1 - j.1)
  have hL := coltUpperRecAux_congr h γ' r' hm (by omega) (by omega)
  have hR := coltUpperRecAux_congr h γ' r' (k₁ := N - 1 - (j.1 + 1)) (k₂ := m + 1)
    (by omega) (by omega) (by omega)
  have hj1 : (⟨N - 1 - (m + 2), by omega⟩ : Fin (N - 2)) = j :=
    Fin.ext (by change N - 1 - (m + 2) = j.1; omega)
  have hj2 : (⟨N - 1 - (m + 2), by omega⟩ : Fin (N - 1)) = ⟨j.1, by omega⟩ :=
    Fin.ext (by change N - 1 - (m + 2) = j.1; omega)
  have heq := congrArg Prod.fst hL
  rw [coltUpperRecAux, hj1, hj2, ← hR] at heq
  exact heq

/-- Backward recurrence step for `coltUpperAuxCost`. -/
@[simp]
theorem coltUpperAuxCost_pred {N : ℕ} (h : ℝ) (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    (j : Fin (N - 2)) :
    coltUpperAuxCost h γ' r' ⟨j.1, by omega⟩ =
      r' j * coltUpperAuxCost h γ' r' ⟨j.1 + 1, by omega⟩ + h * γ' ⟨j.1, by omega⟩ := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ N - 1 - j.1)
  have hL := coltUpperRecAux_congr h γ' r' hm (by omega) (by omega)
  have hR := coltUpperRecAux_congr h γ' r' (k₁ := N - 1 - (j.1 + 1)) (k₂ := m + 1)
    (by omega) (by omega) (by omega)
  have hj1 : (⟨N - 1 - (m + 2), by omega⟩ : Fin (N - 2)) = j :=
    Fin.ext (by change N - 1 - (m + 2) = j.1; omega)
  have hj2 : (⟨N - 1 - (m + 2), by omega⟩ : Fin (N - 1)) = ⟨j.1, by omega⟩ :=
    Fin.ext (by change N - 1 - (m + 2) = j.1; omega)
  have heq := congrArg Prod.snd hL
  rw [coltUpperRecAux, hj1, hj2, ← hR] at heq
  exact heq

/-- Exactness of the repaired upper-triangular $O(N)$ cost summation for all `N : ℕ` and `0 ≤ h`. -/
theorem coltUpperRowCost_eq_sum {N : ℕ} {h : ℝ} (hh : 0 ≤ h) (γ : Fin N → ℝ)
    (γ' : Fin (N - 1) → ℝ) (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) (i : Fin N) :
    coltUpperRowCost h γ' r' i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.1 < j.1),
        grid1DCost N h i j * coltMatrix γ γ' r r' i j := by
  let Q : Fin N → ℝ := fun a ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a.1 < j.1),
      grid1DCost N h a j * coltMatrix γ γ' r r' a j
  let B : Fin N → ℝ := fun a ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a.1 < j.1), h * uColtMatrix γ' r' a j
  have haux : ∀ (k : ℕ) (hk : k < N),
      coltUpperRecAux h γ' r' k hk = (Q ⟨N - 1 - k, by omega⟩, B ⟨N - 1 - k, by omega⟩) := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk; match k with
      | 0 =>
        have hemp : Finset.univ.filter (fun j : Fin N ↦ (⟨N - 1 - 0, by omega⟩ : Fin N).1 < j.1) =
            ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; change ¬ (N - 1 < j.1); omega
        rw [coltUpperRecAux]
        refine Prod.ext ?_ ?_
        · dsimp only [Q]; rw [hemp, Finset.sum_empty]
        · dsimp only [B]; rw [hemp, Finset.sum_empty]
      | 1 =>
        let j₁ : Fin N := ⟨N - 1, by omega⟩
        let i₀ : Fin (N - 1) := ⟨N - 2, by omega⟩
        have hfilt : Finset.univ.filter (fun j : Fin N ↦ (⟨N - 1 - 1, by omega⟩ : Fin N).1 < j.1) =
            {j₁} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; change N - 1 - 1 < j.1 ↔ j.1 = N - 1; omega
        have hi₀ : (⟨N - 1 - 1, by omega⟩ : Fin N) = ⟨i₀.1, by omega⟩ :=
          Fin.ext (by change N - 1 - 1 = N - 2; omega)
        have hj₁ : j₁ = ⟨i₀.1 + 1, by omega⟩ := Fin.ext (by change N - 1 = N - 2 + 1; omega)
        have hC : grid1DCost N h ⟨N - 1 - 1, by omega⟩ j₁ = h := by
          rw [grid1DCost_apply_nat_of_nonneg N hh]
          have h1 : max (N - 1 - 1) (N - 1) - min (N - 1 - 1) (N - 1) = 1 := by omega
          change ((max (N - 1 - 1) j₁.1 - min (N - 1 - 1) j₁.1 : ℕ) : ℝ) * h = h
          rw [show j₁.1 = N - 1 from rfl, h1, Nat.cast_one, one_mul]
        have hG : coltMatrix γ γ' r r' ⟨N - 1 - 1, by omega⟩ j₁ = γ' i₀ := by
          rw [hi₀, hj₁, coltMatrix_apply_superdiag]
        have hU : uColtMatrix γ' r' ⟨N - 1 - 1, by omega⟩ j₁ = γ' i₀ := by
          rw [hi₀, hj₁, uColtMatrix_apply_superdiag]
        rw [coltUpperRecAux]
        refine Prod.ext ?_ ?_
        · dsimp only [Q]; rw [hfilt, Finset.sum_singleton, hC, hG, mul_comm]
        · dsimp only [B]; rw [hfilt, Finset.sum_singleton, hU]
      | m + 2 =>
        have hprev := ih (m + 1) (Nat.lt_succ_self (m + 1)) (by omega)
        let r₀ : Fin (N - 2) := ⟨N - 1 - (m + 2), by omega⟩
        let g₀ : Fin (N - 1) := ⟨N - 1 - (m + 2), by omega⟩
        let i₀ : Fin N := ⟨r₀.1, by omega⟩
        let i₁ : Fin N := ⟨r₀.1 + 1, by omega⟩
        have hi₀_eq : (⟨N - 1 - (m + 2), by omega⟩ : Fin N) = i₀ := Fin.ext rfl
        have hi₁_eq : (⟨N - 1 - (m + 1), by omega⟩ : Fin N) = i₁ :=
          Fin.ext (by change N - 1 - (m + 1) = N - 1 - (m + 2) + 1; omega)
        rw [hi₁_eq] at hprev
        set s := Finset.univ.filter (fun j : Fin N ↦ i₁.1 < j.1)
        have hi₁_notMem : i₁ ∉ s := by simp [s, i₁]
        have hfilt : Finset.univ.filter (fun j : Fin N ↦ i₀.1 < j.1) = insert i₁ s := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
            Fin.ext_iff]; change r₀.1 < j.1 ↔ j.1 = r₀.1 + 1 ∨ r₀.1 + 1 < j.1; omega
        have hCi : grid1DCost N h i₀ i₁ = h := by
          rw [grid1DCost_apply_nat_of_nonneg N hh]
          have : max r₀.1 (r₀.1 + 1) - min r₀.1 (r₀.1 + 1) = 1 := by omega
          change ((max r₀.1 (r₀.1 + 1) - min r₀.1 (r₀.1 + 1) : ℕ) : ℝ) * h = h
          rw [this, Nat.cast_one, one_mul]
        have hGi : coltMatrix γ γ' r r' i₀ i₁ = γ' g₀ := coltMatrix_apply_superdiag _ _ _ _ g₀
        have hUi : uColtMatrix γ' r' i₀ i₁ = γ' g₀ := uColtMatrix_apply_superdiag _ _ g₀
        have hQ : r' r₀ * (Q i₁ + B i₁) + h * γ' g₀ = Q i₀ := by
          dsimp only [Q, B]
          rw [hfilt, Finset.sum_insert hi₁_notMem, hCi, hGi, add_comm (h * γ' g₀)]
          congr 1
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have h1j : r₀.1 + 1 < j.1 := (Finset.mem_filter.mp hj).2
          have hi₀j : i₀ < j := Fin.mk_lt_mk.mpr (by omega)
          have hi₁j : i₁ < j := Fin.mk_lt_mk.mpr h1j
          rw [coltMatrix_apply_of_lt _ _ _ _ hi₀j, coltMatrix_apply_of_lt _ _ _ _ hi₁j,
            uColtMatrix_pred_row γ' r' r₀ j h1j, grid1DCost_apply_nat_of_nonneg N hh i₁ j,
            grid1DCost_apply_nat_of_nonneg N hh i₀ j]
          have hm1 : max (r₀.1 + 1) j.1 - min (r₀.1 + 1) j.1 = j.1 - (r₀.1 + 1) := by
            rw [max_eq_right h1j.le, min_eq_left h1j.le]
          have hm2 : max r₀.1 j.1 - min r₀.1 j.1 = j.1 - r₀.1 := by
            rw [max_eq_right (by omega : r₀.1 ≤ j.1), min_eq_left (by omega : r₀.1 ≤ j.1)]
          change r' r₀ * (↑(max (r₀.1 + 1) j.1 - min (r₀.1 + 1) j.1) * h *
              uColtMatrix γ' r' ⟨r₀.1 + 1, _⟩ j) + r' r₀ * (h * uColtMatrix γ' r' ⟨r₀.1 + 1, _⟩ j) =
            ↑(max r₀.1 j.1 - min r₀.1 j.1) * h * (r' r₀ * uColtMatrix γ' r' ⟨r₀.1 + 1, _⟩ j)
          rw [hm1, hm2, show j.1 - r₀.1 = (j.1 - (r₀.1 + 1)) + 1 by omega, Nat.cast_add,
            Nat.cast_one]; ring
        have hB : r' r₀ * B i₁ + h * γ' g₀ = B i₀ := by
          dsimp only [B]
          rw [hfilt, Finset.sum_insert hi₁_notMem, hUi, add_comm (h * γ' g₀)]
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have h1j : r₀.1 + 1 < j.1 := (Finset.mem_filter.mp hj).2
          change r' r₀ * (h * uColtMatrix γ' r' i₁ j) = h * uColtMatrix γ' r' i₀ j
          rw [uColtMatrix_pred_row γ' r' r₀ j h1j]; ring
        rw [coltUpperRecAux, hprev, hi₀_eq]
        exact Prod.ext hQ hB
  have h := congrArg Prod.fst (haux (N - 1 - i.1) (by omega))
  have hi : (⟨N - 1 - (N - 1 - i.1), by omega⟩ : Fin N) = i :=
    Fin.ext (by change N - 1 - (N - 1 - i.1) = i.1; omega)
  rwa [hi] at h

/-- Total $O(N)$ Wasserstein-1 cost inner product `⟪grid1DCost N h, coltMatrix γ γ' r r'⟫_ℝ =
∑ i, (coltLowerRowCost h γ r i + coltUpperRowCost h γ' r' i)` for all `N : ℕ` and `0 ≤ h`. -/
theorem coltCostInner_eq_sum {N : ℕ} {h : ℝ} (hh : 0 ≤ h) (γ : Fin N → ℝ)
    (γ' : Fin (N - 1) → ℝ) (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    ⟪grid1DCost N h, coltMatrix γ γ' r r'⟫_ℝ =
      ∑ i : Fin N, (coltLowerRowCost h γ r i + coltUpperRowCost h γ' r' i) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_add_distrib]
  simp only [coltLowerRowCost_eq_sum hh γ γ' r r', coltUpperRowCost_eq_sum hh γ γ' r r',
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  symm
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ i.1))
      (Finset.univ.filter (fun j : Fin N ↦ i.1 < j.1)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd h1 (not_le_of_gt h2)
  have hunion : Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ i.1) ∪
      Finset.univ.filter (fun j : Fin N ↦ i.1 < j.1) = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [← Finset.sum_union hdisj, hunion]

private def coltUpperLiteralAux {N : ℕ} (h : ℝ) (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    (k : ℕ) → k < N → ℝ × ℝ
  | 0, _ => (0, 0)
  | 1, _ => (h * γ' ⟨N - 2, by omega⟩, h * γ' ⟨N - 2, by omega⟩ + h)
  | m + 2, _ =>
    let prev := coltUpperLiteralAux h γ' r' (m + 1) (by omega)
    let j : Fin (N - 2) := ⟨N - 1 - (m + 2), by omega⟩
    (r' j * (prev.1 + prev.2), r' j * prev.2 + h)

/-- Unmodified backward upper-triangular cost sequence defined in 0-based indexing by
$q_{N-1} = 0$, $q_{N-2} = h\gamma'_{N-2}$, $q'_{N-2} = h\gamma'_{N-2} + h$, and
$q_j = r'_j (q_{j+1} + q'_{j+1})$, $q'_j = r'_j q'_{j+1} + h$. -/
def coltUpperLiteralRowCost {N : ℕ} (h : ℝ) (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    (i : Fin N) : ℝ :=
  (coltUpperLiteralAux h γ' r' (N - 1 - i.1) (by omega)).1

/-- Counterexample on `Fin 3` with grid spacing `h = 1`, strictly positive uniform probability
distributions `u = v = (1 / 3, 1 / 3, 1 / 3)`, and the strictly positive unit-probability CoLT
transport plan `Γ = coltMatrix γ γ' r r' ∈ Matrix.transportPolytope u v ∩ coltUnitSet 3` (with all
entries equal to `1 / 9`), showing that `coltUpperLiteralRowCost` disagrees with both the exact
upper row cost sum at row `0` (`11 / 9 ≠ 3 / 9`) and the total Wasserstein-1 inner product
`⟪grid1DCost 3 1, Γ⟫_ℝ` (`16 / 9 ≠ 8 / 9`). -/
theorem coltUpperLiteral_counterexample :
    let u : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let v : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let γ : Fin 3 → ℝ := ![1 / 9, 1 / 9, 1 / 9]
    let γ' : Fin 2 → ℝ := ![1 / 9, 1 / 9]
    let r : Fin 2 → ℝ := ![1, 1]
    let r' : Fin 1 → ℝ := ![1]
    let Γ := coltMatrix γ γ' r r'
    IsProbVec u ∧ IsProbVec v ∧ (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      Γ ∈ Matrix.transportPolytope u v ∧ Γ ∈ coltUnitSet 3 ∧ (∀ i j, 0 < Γ i j) ∧
      coltUpperLiteralRowCost (N := 3) 1 γ' r' 0 ≠
        (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (0 : ℕ) < j.1),
          grid1DCost 3 1 0 j * Γ 0 j) ∧
      (∑ i : Fin 3, (coltLowerRowCost 1 γ r i + coltUpperLiteralRowCost 1 γ' r' i)) ≠
        ⟪grid1DCost 3 1, Γ⟫_ℝ := by
  intro u v γ γ' r r' Γ
  have hu_pos : ∀ i : Fin 3, 0 < u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hv_pos : ∀ j : Fin 3, 0 < v j := fun j ↦ by fin_cases j <;> norm_num [v]
  have hu_prob : IsProbVec u :=
    (isProbVec_iff u).mpr ⟨fun i ↦ (hu_pos i).le, by simp [Fin.sum_univ_three, u]; norm_num⟩
  have hv_prob : IsProbVec v :=
    (isProbVec_iff v).mpr ⟨fun j ↦ (hv_pos j).le, by simp [Fin.sum_univ_three, v]; norm_num⟩
  have hγ : ∀ i : Fin 3, γ i = 1 / 9 := fun i ↦ by fin_cases i <;> rfl
  have hγ' : ∀ i : Fin 2, γ' i = 1 / 9 := fun i ↦ by fin_cases i <;> rfl
  have hr : ∀ i : Fin 2, r i = 1 := fun i ↦ by fin_cases i <;> rfl
  have hr' : ∀ i : Fin 1, r' i = 1 := fun i ↦ by fin_cases i; rfl
  have hΓ_val : ∀ i j : Fin 3, Γ i j = 1 / 9 := fun i j ↦ by
    dsimp only [Γ]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [coltMatrix_apply_of_lt _ _ _ _ hij, uColtMatrix_apply_of_lt _ _ hij, hγ',
        Finset.prod_eq_one (fun k _ ↦ hr' k), mul_one]
    · rw [coltMatrix_apply_diag, hγ]
    · rw [coltMatrix_apply_of_le _ _ _ _ hji.le, lColtMatrix_apply_of_le _ _ hji.le, hγ,
        Finset.prod_eq_one (fun k _ ↦ hr k), mul_one]
  have hΓ_pos : ∀ i j : Fin 3, 0 < Γ i j := fun i j ↦ by rw [hΓ_val i j]; norm_num
  have hΓ_tp : Γ ∈ Matrix.transportPolytope u v := by
    rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
    refine ⟨fun i j ↦ (hΓ_pos i j).le, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [hΓ_val, Fin.sum_univ_three]; fin_cases i <;> norm_num [u]
    · simp only [hΓ_val, Fin.sum_univ_three]; fin_cases j <;> norm_num [v]
  have hΓ_unit : Γ ∈ coltUnitSet 3 :=
    coltMatrix_mem_coltUnitSet (fun i ↦ by rw [hγ i]; norm_num)
      (fun i ↦ by rw [hγ' i]; norm_num) (fun i ↦ by rw [hr i]; norm_num)
      (fun i ↦ by rw [hr' i]; norm_num)
  have hrow0 : coltUpperLiteralRowCost (N := 3) 1 γ' r' 0 ≠
      (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (0 : ℕ) < j.1),
        grid1DCost 3 1 0 j * Γ 0 j) := by
    have hsum := coltUpperRowCost_eq_sum (N := 3) (by norm_num : (0 : ℝ) ≤ 1) γ γ' r r' 0
    change coltUpperRowCost (N := 3) 1 γ' r' 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (0 : ℕ) < j.1),
        grid1DCost 3 1 0 j * Γ 0 j at hsum
    rw [← hsum]
    have hlit : coltUpperLiteralRowCost (N := 3) 1 γ' r' 0 = 11 / 9 := by
      change (coltUpperLiteralAux (N := 3) 1 γ' r' 2 (by decide)).1 = 11 / 9
      simp [coltUpperLiteralAux, γ', r']; norm_num
    have hexact : coltUpperRowCost (N := 3) 1 γ' r' 0 = 3 / 9 := by
      change (coltUpperRecAux (N := 3) 1 γ' r' 2 (by decide)).1 = 3 / 9
      simp [coltUpperRecAux, γ', r']; norm_num
    rw [hlit, hexact]; norm_num
  have htot : (∑ i : Fin 3, (coltLowerRowCost 1 γ r i + coltUpperLiteralRowCost 1 γ' r' i)) ≠
      ⟪grid1DCost 3 1, Γ⟫_ℝ := by
    have hcost : ⟪grid1DCost 3 1, Γ⟫_ℝ =
        ∑ i : Fin 3, (coltLowerRowCost 1 γ r i + coltUpperRowCost 1 γ' r' i) :=
      coltCostInner_eq_sum (by norm_num : (0 : ℝ) ≤ 1) γ γ' r r'
    rw [hcost]
    have hlow0 : coltLowerRowCost 1 γ r 0 = 0 := rfl
    have hlow1 : coltLowerRowCost 1 γ r 1 = 1 / 9 := by
      change (coltLowerRecAux 1 γ r 1 (by decide)).1 = 1 / 9
      simp [coltLowerRecAux, γ, r]
    have hlow2 : coltLowerRowCost 1 γ r 2 = 3 / 9 := by
      change (coltLowerRecAux 1 γ r 2 (by decide)).1 = 3 / 9
      simp [coltLowerRecAux, γ, r]; norm_num
    have hlit0 : coltUpperLiteralRowCost (N := 3) 1 γ' r' 0 = 11 / 9 := by
      change (coltUpperLiteralAux (N := 3) 1 γ' r' 2 (by decide)).1 = 11 / 9
      simp [coltUpperLiteralAux, γ', r']; norm_num
    have hlit1 : coltUpperLiteralRowCost (N := 3) 1 γ' r' 1 = 1 / 9 := by
      change (coltUpperLiteralAux (N := 3) 1 γ' r' 1 (by decide)).1 = 1 / 9
      simp [coltUpperLiteralAux, γ']
    have hlit2 : coltUpperLiteralRowCost (N := 3) 1 γ' r' 2 = 0 := rfl
    have hex0 : coltUpperRowCost (N := 3) 1 γ' r' 0 = 3 / 9 := by
      change (coltUpperRecAux (N := 3) 1 γ' r' 2 (by decide)).1 = 3 / 9
      simp [coltUpperRecAux, γ', r']; norm_num
    have hex1 : coltUpperRowCost (N := 3) 1 γ' r' 1 = 1 / 9 := by
      change (coltUpperRecAux (N := 3) 1 γ' r' 1 (by decide)).1 = 1 / 9
      simp [coltUpperRecAux, γ']
    have hex2 : coltUpperRowCost (N := 3) 1 γ' r' 2 = 0 := rfl
    simp only [Fin.sum_univ_three, hlow0, hlow1, hlow2, hlit0, hlit1, hlit2, hex0, hex1, hex2]
    norm_num
  exact ⟨hu_prob, hv_prob, hu_pos, hv_pos, hΓ_tp, hΓ_unit, hΓ_pos, hrow0, htot⟩

/-- Total $O(N)$ Wasserstein-1 cost computed from the final `FS2State1D N` after `t` outer
iterations with grid spacing `h`. -/
noncomputable def fs2Cost1D (N : ℕ) (u v : Fin N → ℝ) (h δ : ℝ) (L t : ℕ) : ℝ :=
  let s := fs2Run1D N u v h δ L t
  ∑ i : Fin N, (coltLowerRowCost h s.γ s.r i + coltUpperRowCost h s.γ' s.r' i)

/-- Exact equivalence between the $O(N)$ 1D FS-2 transport cost `fs2Cost1D` and the IPOT
Frobenius inner product `⟪grid1DCost N h, (ipotRun u v (grid1DKernel N h δ) L t).Γ⟫_ℝ` for
every iteration `t` and every `h ≥ 0`. -/
theorem fs2Cost1D_eq_ipotRun {N : ℕ} [NeZero N] {u v : Fin N → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) {h : ℝ} (hh : 0 ≤ h) (δ : ℝ) (L t : ℕ) :
    fs2Cost1D N u v h δ L t =
      ⟪grid1DCost N h, (ipotRun u v (grid1DKernel N h δ) L t).Γ⟫_ℝ := by
  have heq := (fs2Run1D_eq_ipotRun hu hv h δ L t).2.2.1
  rw [fs2Cost1D, ← coltCostInner_eq_sum hh, ← fs2StateMatrix_def, heq]

/-! ### Joint non-vacuity witness -/

/-- Joint non-vacuity witness on `Fin 3` with asymmetric probability distributions `u ≠ v`,
positive grid spacing `h = 1 / 2`, and `δ = 1`: `fs2Run1D` matches `ipotRun` identically in
`φ`, `ψ`, `Γ`, `Γᵀ`, and Wasserstein-1 cost, and preserves exact row marginals. -/
theorem exists_fs2_1D_witness :
    let u : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
    let v : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let fs := fs2Run1D 3 u v (1 / 2) 1 2 2
    let ip := ipotRun u v (grid1DKernel 3 (1 / 2) 1) 2 2
    IsProbVec u ∧ IsProbVec v ∧
      fs.φ = ip.φ ∧ fs.ψ = ip.ψ ∧ fs2StateMatrix fs = ip.Γ ∧
      fs2Cost1D 3 u v (1 / 2) 1 2 2 = ⟪grid1DCost 3 (1 / 2), ip.Γ⟫_ℝ ∧
      fs2StateMatrix fs *ᵥ 1 = u := by
  intro u v fs ip
  have hu0 : ∀ i : Fin 3, 0 ≤ u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hv0 : ∀ j : Fin 3, 0 ≤ v j := fun j ↦ by fin_cases j <;> norm_num [v]
  have hu_pos : ∀ i : Fin 3, 0 < u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hv_pos : ∀ j : Fin 3, 0 < v j := fun j ↦ by fin_cases j <;> norm_num [v]
  have hu_prob : IsProbVec u :=
    (isProbVec_iff u).mpr ⟨hu0, by simp [Fin.sum_univ_three, u]; norm_num⟩
  have hv_prob : IsProbVec v :=
    (isProbVec_iff v).mpr ⟨hv0, by simp [Fin.sum_univ_three, v]; norm_num⟩
  have hrun := fs2Run1D_eq_ipotRun hu_pos hv_pos (1 / 2) 1 2 2
  have hcost := fs2Cost1D_eq_ipotRun hu_pos hv_pos (by norm_num : (0 : ℝ) ≤ 1 / 2) 1 2 2
  have hmarg := ipotRun_Γ_mulVec_one hu_pos hv_pos (grid1DKernel_pos 3 (1 / 2) 1)
    (L := 2) (t := 2) (by decide) (by decide)
  exact ⟨hu_prob, hv_prob, hrun.1, hrun.2.1, hrun.2.2.1, hcost, hrun.2.2.1.symm ▸ hmarg⟩

end Papers.arxiv_2206_09049
