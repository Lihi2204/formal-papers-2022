module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bian Li, Yi-An Ma, J. Nathan Kutz, Xiu
   Yang, "The Adaptive Spectral Koopman Method for Dynamical Systems", arXiv:2202.09501,
   https://arxiv.org/abs/2202.09501. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import Papers.arxiv_2202_09501.Defs

/-!
# Gauss–Lobatto Collocation Nodes, Differentiation Matrices, and Discretized Koopman Generators

Formalization of the spatial discretization machinery for the Adaptive Spectral Koopman (ASK)
method (`method.tex` §§3.1, 3.3, 3.6):
1. **Gauss–Lobatto node geometry & even-`N` midpoint property**: endpoints, strict monotonicity,
   injectivity, interval containment, interval affine scaling
   `ξ ↦ ((U - L) / 2) * (ξ + 1) + L`, reflection symmetry, and exact center identity
   `ξ_{N/2} = x₀` on `[x₀ - r, x₀ + r]` for even `N = 2 * m` (`1 ≤ m`) across both Chebyshev–Lobatto
   and Legendre–Lobatto families.
2. **Differentiation matrix bridges**: identification `diffMatrix1D = fornbergDiffMatrix · 1`,
   affine scaling `D_{[L,U]} = (2 / (U - L)) • D_{[-1,1]}`, polynomial exactness up to degree `N`,
   and `(N + 1)`-nilpotency.
3. **Discretized Koopman generator matrices (`d = 1, 2, 3`)**: matrix/tensor operator formulas and
   exact vectorization identities (`vec (F₁ ⊙ (D₁ Φ) + F₂ ⊙ (Φ D₂ᵀ)) = K₂ *ᵥ vec Φ` in 2D, and
   `vecTensor3 (F₁ ⊙ (Φ ×₁ D₁) + F₂ ⊙ (Φ ×₂ D₂) + F₃ ⊙ (Φ ×₃ D₃)) = K₃ *ᵥ vecTensor3 Φ` in 3D),
   plus real-to-complex lifting and polynomial exactness `K *ᵥ φ(Ξ) = (f · ∇φ)(Ξ)`.

## Main declarations

* `Papers.arxiv_2202_09501.chebLobattoRefNode_symm`,
  `Papers.arxiv_2202_09501.gaussLobattoUnitNodes_symm`,
  `Papers.arxiv_2202_09501.collocNode_mid`: reflection symmetry and even-`N` midpoint
  identities across both Gauss–Lobatto families.
* `Papers.arxiv_2202_09501.collocNode_scale`,
  `Papers.arxiv_2202_09501.diffMatrix1D_affine_interval`: interval scaling of collocation
  nodes and differentiation matrices from `[-1, 1]` to `[L, U]`.
* `Papers.arxiv_2202_09501.diffMatrix1D_mulVec_eval_poly`,
  `Papers.arxiv_2202_09501.diffMatrix1D_pow_eq_zero`: polynomial differentiation
  exactness and `(N + 1)`-nilpotency via `NumericalAnalysis.fornbergDiffMatrix`.
* `Papers.arxiv_2202_09501.midIdx1D`, `Papers.arxiv_2202_09501.midIdx2D`,
  `Papers.arxiv_2202_09501.midIdx3D`: center indices selecting `(x₀^1, ..., x₀^d)` when
  `N = 2 * m` (`1 ≤ m`).
* `Papers.arxiv_2202_09501.koopmanMat1D`,
  `Papers.arxiv_2202_09501.koopmanOp2DMat`,
  `Papers.arxiv_2202_09501.koopmanMat2D`,
  `Papers.arxiv_2202_09501.koopmanGen2D`,
  `Papers.arxiv_2202_09501.koopmanOp3DTensor`,
  `Papers.arxiv_2202_09501.koopmanMat3D`,
  `Papers.arxiv_2202_09501.koopmanGen3D`: 1D/2D/3D discretized Koopman generator
  operators, exact Kronecker vectorization theorems (`vec_koopmanOp2DMat`,
  `vecTensor3_koopmanOp3DTensor`), and polynomial action theorems.

## Source correspondence

* `method.tex` (Section 3):
  - Section 3.1:
    - `d = 1`: `koopmanMat1D`, `koopmanMat1D_mulVec_eval_poly`.
    - `d = 2`: `evalGrid2D`, `koopmanOp2DMat`, `koopmanMat2D`,
      `vec_koopmanOp2DMat`, `koopmanGen2D`, `koopmanGen2D_mulVec_eval_poly`.
    - `d = 3`: `evalGrid3D`, `koopmanOp3DTensor`, `koopmanMat3D`,
      `vecTensor3_koopmanOp3DTensor`, `koopmanGen3D`, `koopmanGen3D_mulVec_eval_poly`.
  - Section 3.3:
    `collocNode_zero`, `collocNode_last`, `strictMono_collocNode`, `collocNode_mid`,
    `midIdx1D`, `midIdx2D`, `midIdx3D`.
  - Section 3.6:
    `collocNode_scale`, `diffMatrix1D_affine_interval`.
-/

@[expose] public section

namespace Papers.arxiv_2202_09501

open NumericalAnalysis NumericalAnalysis.DiscontinuousGalerkin
open scoped Kronecker Matrix Polynomial

/-! ### 1. Reference Chebyshev–Lobatto and Legendre–Lobatto Node Symmetry -/

section NodeGeometry

/-- Leftmost reference Chebyshev–Lobatto node is `-1`. -/
@[grind =]
theorem chebLobattoRefNode_zero (N : ℕ) : chebLobattoRefNode N 0 = -1 := by
  simp [chebLobattoRefNode_apply]

/-- For `1 ≤ N`, the rightmost reference Chebyshev–Lobatto node is `1`. -/
theorem chebLobattoRefNode_last {N : ℕ} (hN : 1 ≤ N) :
    chebLobattoRefNode N (Fin.last N) = 1 := by
  have hN0 : N ≠ 0 := by omega
  simp [chebLobattoRefNode_apply, Polynomial.Chebyshev.clenshawCurtisNode_def,
    Polynomial.Chebyshev.node_eq_neg_one hN0]

/-- Every reference Chebyshev–Lobatto node lies in `[-1, 1]`. -/
theorem chebLobattoRefNode_mem_Icc (N : ℕ) (j : Fin (N + 1)) :
    chebLobattoRefNode N j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hmem := Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc N j
  rw [chebLobattoRefNode_apply]
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- The reference Chebyshev–Lobatto nodes are strictly increasing. -/
theorem strictMono_chebLobattoRefNode (N : ℕ) : StrictMono (chebLobattoRefNode N) :=
  (Polynomial.Chebyshev.strictAnti_clenshawCurtisNode N).neg

/-- The reference Chebyshev–Lobatto nodes are pairwise distinct. -/
theorem injective_chebLobattoRefNode (N : ℕ) : Function.Injective (chebLobattoRefNode N) :=
  (strictMono_chebLobattoRefNode N).injective

/-- Reflection symmetry of reference Chebyshev–Lobatto nodes for `1 ≤ N`:
`chebLobattoRefNode N j + chebLobattoRefNode N (Fin.rev j) = 0`. -/
theorem chebLobattoRefNode_symm {N : ℕ} (hN : 1 ≤ N) (j : Fin (N + 1)) :
    chebLobattoRefNode N j + chebLobattoRefNode N (Fin.rev j) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrev_val : ((Fin.rev j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := by
    have hle : (j : ℕ) + 1 ≤ N + 1 := j.isLt
    rw [Fin.val_rev, Nat.cast_sub hle]
    push_cast
    ring
  have hang : ((Fin.rev j : ℕ) : ℝ) * Real.pi / N =
      Real.pi - (j : ℝ) * Real.pi / N := by
    rw [hrev_val]
    field_simp
  simp only [chebLobattoRefNode_apply, Polynomial.Chebyshev.clenshawCurtisNode_eq_cos,
    hang, Real.cos_pi_sub]
  ring

/-- For even order `N = 2 * m` (`1 ≤ m`), the center Chebyshev–Lobatto node is `0`. -/
theorem chebLobattoRefNode_mid {m : ℕ} (hm : 1 ≤ m) :
    chebLobattoRefNode (2 * m) ⟨m, by omega⟩ = 0 := by
  have hrev : Fin.rev (⟨m, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ := by
    ext
    simp [Fin.val_rev]
    omega
  have hsym := chebLobattoRefNode_symm (N := 2 * m) (by omega) ⟨m, by omega⟩
  rw [hrev] at hsym
  linarith

private theorem derivative_iterate_comp_one_sub :
    ∀ (k : ℕ) (p : ℝ[X]),
      Polynomial.derivative^[k] (p.comp (1 - Polynomial.X)) =
        Polynomial.C ((-1 : ℝ) ^ k) *
          (Polynomial.derivative^[k] p).comp (1 - Polynomial.X)
  | 0, p => by simp
  | k + 1, p => by
    rw [Function.iterate_succ_apply', derivative_iterate_comp_one_sub k p,
      Polynomial.derivative_C_mul, Polynomial.derivative_comp, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.derivative_X, zero_sub,
      Function.iterate_succ_apply', pow_succ]
    simp only [Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_1]
    ring

private theorem shiftedLegendreReal_derivative_eval_one_sub (M : ℕ) (x : ℝ) :
    (Quadrature.shiftedLegendreReal M).derivative.eval x =
      -((-1 : ℝ) ^ M) * (Quadrature.shiftedLegendreReal M).derivative.eval (1 - x) := by
  let R : ℝ[X] := Polynomial.X ^ M * (1 - Polynomial.X) ^ M
  have hR : R.comp (1 - Polynomial.X) = R := by
    simp only [R, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.one_comp, Polynomial.X_comp]
    rw [sub_sub_cancel, mul_comm]
  have hfac_ne : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hfac_poly : Polynomial.C (M.factorial : ℝ) * Quadrature.shiftedLegendreReal M =
      Polynomial.C ((-1 : ℝ) ^ M) *
        (Polynomial.C (M.factorial : ℝ) * Quadrature.shiftedLegendreReal M).comp
          (1 - Polynomial.X) := by
    have h1 := Quadrature.factorial_mul_shiftedLegendreReal_eq M
    have h2 : Polynomial.derivative^[M] (R.comp (1 - Polynomial.X)) =
        Polynomial.C ((-1 : ℝ) ^ M) * (Polynomial.derivative^[M] R).comp (1 - Polynomial.X) :=
      derivative_iterate_comp_one_sub M R
    rw [hR] at h2
    calc
      Polynomial.C (M.factorial : ℝ) * Quadrature.shiftedLegendreReal M
          = Polynomial.derivative^[M] R := h1
      _ = Polynomial.C ((-1 : ℝ) ^ M) * (Polynomial.derivative^[M] R).comp (1 - Polynomial.X) :=
            h2
      _ = Polynomial.C ((-1 : ℝ) ^ M) *
            (Polynomial.C (M.factorial : ℝ) * Quadrature.shiftedLegendreReal M).comp
              (1 - Polynomial.X) := by rw [← h1]
  have hinv : Polynomial.C (M.factorial : ℝ)⁻¹ * Polynomial.C (M.factorial : ℝ) =
      (1 : ℝ[X]) := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hfac_ne, Polynomial.C_1]
  have hscaled := congrArg (fun q ↦ Polynomial.C (M.factorial : ℝ)⁻¹ * q) hfac_poly
  have hpoly : Quadrature.shiftedLegendreReal M =
      Polynomial.C ((-1 : ℝ) ^ M) *
        (Quadrature.shiftedLegendreReal M).comp (1 - Polynomial.X) := by
    calc
      Quadrature.shiftedLegendreReal M
          = Polynomial.C (M.factorial : ℝ)⁻¹ *
              (Polynomial.C (M.factorial : ℝ) * Quadrature.shiftedLegendreReal M) := by
                rw [← mul_assoc, hinv, one_mul]
      _ = Polynomial.C (M.factorial : ℝ)⁻¹ *
            (Polynomial.C ((-1 : ℝ) ^ M) *
              (Polynomial.C (M.factorial : ℝ) * Quadrature.shiftedLegendreReal M).comp
                (1 - Polynomial.X)) := hscaled
      _ = Polynomial.C ((-1 : ℝ) ^ M) *
            (Quadrature.shiftedLegendreReal M).comp (1 - Polynomial.X) := by
              simp only [Polynomial.mul_comp, Polynomial.C_comp]
              rw [mul_left_comm (Polynomial.C (M.factorial : ℝ)⁻¹) (Polynomial.C ((-1 : ℝ) ^ M)),
                ← mul_assoc (Polynomial.C (M.factorial : ℝ)⁻¹), hinv, one_mul]
  have hderiv := congrArg Polynomial.derivative hpoly
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_comp, Polynomial.derivative_sub,
    Polynomial.derivative_one, Polynomial.derivative_X, zero_sub] at hderiv
  have heval := congrArg (Polynomial.eval x) hderiv
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_neg,
    mul_neg, neg_mul, one_mul] using heval

/-- Reflection symmetry of Gauss–Lobatto–Legendre unit nodes on `[0, 1]` for `1 ≤ M`:
`gaussLobattoUnitNodes M j + gaussLobattoUnitNodes M (Fin.rev j) = 1`. -/
theorem gaussLobattoUnitNodes_symm {M : ℕ} (hM : 1 ≤ M) (j : Fin (M + 1)) :
    Quadrature.gaussLobattoUnitNodes M j +
      Quadrature.gaussLobattoUnitNodes M (Fin.rev j) = 1 := by
  by_cases hj0 : j = 0
  · subst hj0
    have hrev : Fin.rev (0 : Fin (M + 1)) = Fin.last M := by ext; simp
    rw [hrev, Quadrature.gaussLobattoUnitNodes_zero,
      Quadrature.gaussLobattoUnitNodes_last hM, zero_add]
  · by_cases hjl : j = Fin.last M
    · subst hjl
      have hrev : Fin.rev (Fin.last M) = (0 : Fin (M + 1)) := by ext; simp
      rw [hrev, Quadrature.gaussLobattoUnitNodes_last hM,
        Quadrature.gaussLobattoUnitNodes_zero, add_zero]
    · have hMono := Quadrature.strictMono_gaussLobattoUnitNodes hM
      have hzero_lt : ∀ k : Fin (M - 1),
          0 < Quadrature.gaussLobattoUnitNodes M ⟨k.val + 1, by omega⟩ := fun k ↦ by
        rw [← Quadrature.gaussLobattoUnitNodes_zero M]
        exact hMono (Fin.mk_lt_mk.mpr (Nat.succ_pos _))
      have hlt_one : ∀ k : Fin (M - 1),
          Quadrature.gaussLobattoUnitNodes M ⟨k.val + 1, by omega⟩ < 1 := fun k ↦ by
        rw [← Quadrature.gaussLobattoUnitNodes_last hM]
        exact hMono (Fin.mk_lt_mk.mpr (by omega))
      have hint_root : ∀ k : Fin (M - 1),
          (Quadrature.shiftedLegendreReal M).derivative.eval
            (Quadrature.gaussLobattoUnitNodes M ⟨k.val + 1, by omega⟩) = 0 := by
        intro k
        have hl := Quadrature.eval_lobattoPoly_gaussLobattoUnitNodes hM ⟨k.val + 1, by omega⟩
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_X] at hl
        have hx0 : Quadrature.gaussLobattoUnitNodes M ⟨k.val + 1, by omega⟩ ≠ 0 :=
          (hzero_lt k).ne'
        have hx1 : 1 - Quadrature.gaussLobattoUnitNodes M ⟨k.val + 1, by omega⟩ ≠ 0 :=
          sub_ne_zero.mpr (hlt_one k).ne'
        exact (mul_eq_zero.mp hl).resolve_left (mul_ne_zero hx0 hx1)
      let ζ₁ : Fin (M - 1) → ℝ := fun k ↦
        Quadrature.gaussLobattoUnitNodes M ⟨k.val + 1, by omega⟩
      let ζ₂ : Fin (M - 1) → ℝ := fun k ↦
        1 - Quadrature.gaussLobattoUnitNodes M ⟨(Fin.rev k).val + 1, by omega⟩
      have hζ₁ : StrictMono ζ₁ ∧ (∀ k, ζ₁ k ∈ Set.Ioo (0 : ℝ) 1) ∧
          ∀ k, (Quadrature.shiftedLegendreReal M).derivative.eval (ζ₁ k) = 0 := by
        refine ⟨fun a b hab ↦ hMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hab 1)),
          fun k ↦ ⟨hzero_lt k, hlt_one k⟩, hint_root⟩
      have hζ₂ : StrictMono ζ₂ ∧ (∀ k, ζ₂ k ∈ Set.Ioo (0 : ℝ) 1) ∧
          ∀ k, (Quadrature.shiftedLegendreReal M).derivative.eval (ζ₂ k) = 0 := by
        refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
        · have hrev : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.mpr hab
          have hnode : Quadrature.gaussLobattoUnitNodes M ⟨(Fin.rev b).val + 1, by omega⟩ <
              Quadrature.gaussLobattoUnitNodes M ⟨(Fin.rev a).val + 1, by omega⟩ :=
            hMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hrev 1))
          dsimp only [ζ₂]
          linarith
        · exact ⟨sub_pos.mpr (hlt_one (Fin.rev k)), sub_lt_self 1 (hzero_lt (Fin.rev k))⟩
        · have hsym := shiftedLegendreReal_derivative_eval_one_sub M
            (Quadrature.gaussLobattoUnitNodes M ⟨(Fin.rev k).val + 1, by omega⟩)
          rw [hint_root (Fin.rev k), zero_eq_mul] at hsym
          have hne : -((-1 : ℝ) ^ M) ≠ 0 := by simp
          simpa only [ζ₂] using hsym.resolve_left hne
      have huniq := (Quadrature.existsUnique_strictMono_roots_derivative_shiftedLegendreReal
        hM).unique hζ₁ hζ₂
      have hjv1 : 0 < j.val := Fin.pos_of_ne_zero hj0
      have hjv2 : j.val < M := by
        have hle : j.val ≤ M := Nat.lt_succ_iff.mp j.isLt
        exact lt_of_le_of_ne hle fun heq ↦ hjl (Fin.ext heq)
      have hidx := congrFun huniq ⟨j.val - 1, by omega⟩
      have hidx1 : (⟨(j.val - 1) + 1, by omega⟩ : Fin (M + 1)) = j := by
        ext; simp; omega
      have hidx2 : (⟨(Fin.rev (⟨j.val - 1, by omega⟩ : Fin (M - 1))).val + 1, by omega⟩ :
          Fin (M + 1)) = Fin.rev j := by
        ext
        simp only [Fin.val_rev]
        omega
      dsimp only [ζ₁, ζ₂] at hidx
      rw [hidx1, hidx2] at hidx
      linarith

/-- For even order `N = 2 * m` (`1 ≤ m`), the center Gauss–Lobatto–Legendre unit node is `1 / 2`.
-/
theorem gaussLobattoUnitNodes_mid {m : ℕ} (hm : 1 ≤ m) :
    Quadrature.gaussLobattoUnitNodes (2 * m) ⟨m, by omega⟩ = 1 / 2 := by
  have hrev : Fin.rev (⟨m, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ := by
    ext
    simp [Fin.val_rev]
    omega
  have hsym := gaussLobattoUnitNodes_symm (M := 2 * m) (by omega) ⟨m, by omega⟩
  rw [hrev] at hsym
  linarith

/-! ### 2. Physical Collocation Nodes, Interval Scaling, and Midpoints -/

/-- The initial physical collocation node on `[L, U]` equals `L`. -/
@[simp, grind =]
theorem collocNode_zero (kind : CollocKind) (L U : ℝ) (N : ℕ) :
    collocNode kind L U N 0 = L := by
  cases kind <;> simp

/-- For `1 ≤ N`, the final physical collocation node on `[L, U]` equals `U`. -/
theorem collocNode_last (kind : CollocKind) (L U : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    collocNode kind L U N (Fin.last N) = U := by
  cases kind with
  | chebyshevLobatto =>
    rw [collocNode_chebyshevLobatto, chebLobattoRefNode_last hN, affineFromRef_one]
  | legendreLobatto =>
    rw [collocNode_legendreLobatto, gllPhysNodes_last L U hN]

/-- For `L < U` and `1 ≤ N`, physical collocation nodes on `[L, U]` are strictly increasing. -/
theorem strictMono_collocNode (kind : CollocKind) {L U : ℝ} (hLU : L < U) {N : ℕ} (hN : 1 ≤ N) :
    StrictMono (collocNode kind L U N) := by
  cases kind with
  | chebyshevLobatto =>
    exact (strictMono_affineFromRef hLU).comp (strictMono_chebLobattoRefNode N)
  | legendreLobatto =>
    exact strictMono_gllPhysNodes hLU hN

/-- For `L < U`, physical collocation nodes on `[L, U]` are pairwise distinct. -/
theorem injective_collocNode (kind : CollocKind) {L U : ℝ} (hLU : L < U) (N : ℕ) :
    Function.Injective (collocNode kind L U N) := by
  cases kind with
  | chebyshevLobatto =>
    exact (injective_affineFromRef hLU).comp (injective_chebLobattoRefNode N)
  | legendreLobatto =>
    exact injective_gllPhysNodes hLU N

/-- For `L ≤ U`, every physical collocation node lies in `[L, U]`. -/
theorem collocNode_mem_Icc (kind : CollocKind) {L U : ℝ} (hLU : L ≤ U) (N : ℕ)
    (j : Fin (N + 1)) : collocNode kind L U N j ∈ Set.Icc L U := by
  cases kind with
  | chebyshevLobatto =>
    exact affineFromRef_mem_Icc hLU (chebLobattoRefNode_mem_Icc N j)
  | legendreLobatto =>
    exact gllPhysNodes_mem_Icc hLU N j

/-- Reference Chebyshev–Lobatto nodes match `collocNode .chebyshevLobatto (-1) 1 N j`. -/
theorem collocNode_chebyshevLobatto_unit (N : ℕ) (j : Fin (N + 1)) :
    collocNode .chebyshevLobatto (-1) 1 N j = chebLobattoRefNode N j := by
  simp only [collocNode_chebyshevLobatto, affineFromRef_apply]
  ring

/-- Affine scaling representation from `[-1, 1]` to `[L, U]`:
`collocNode kind L U N j = affineFromRef L U (collocNode kind (-1) 1 N j)`. -/
theorem collocNode_eq_affineFromRef (kind : CollocKind) (L U : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    collocNode kind L U N j = affineFromRef L U (collocNode kind (-1) 1 N j) := by
  cases kind with
  | chebyshevLobatto =>
    rw [collocNode_chebyshevLobatto_unit, collocNode_chebyshevLobatto]
  | legendreLobatto =>
    simp only [collocNode_legendreLobatto, gllPhysNodes_apply, affineFromUnit_apply,
      affineFromRef_apply]
    ring

/-- Explicit affine interval rescaling formula for physical collocation nodes:
`collocNode kind L U N j = ((U - L) / 2) * (collocNode kind (-1) 1 N j + 1) + L`. -/
theorem collocNode_scale (kind : CollocKind) (L U : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    collocNode kind L U N j =
      ((U - L) / 2) * (collocNode kind (-1) 1 N j + 1) + L := by
  rw [collocNode_eq_affineFromRef, affineFromRef_apply]
  ring

/-- Reflection symmetry of physical collocation nodes about `x₀` on `[x₀ - r, x₀ + r]` for
`1 ≤ N`. -/
theorem collocNode_symm (kind : CollocKind) (x₀ r : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (j : Fin (N + 1)) :
    (collocNode kind (x₀ - r) (x₀ + r) N j +
      collocNode kind (x₀ - r) (x₀ + r) N (Fin.rev j)) / 2 = x₀ := by
  cases kind with
  | chebyshevLobatto =>
    have hsym := chebLobattoRefNode_symm hN j
    simp only [collocNode_chebyshevLobatto, affineFromRef_apply]
    linear_combination (r / 2) * hsym
  | legendreLobatto =>
    have hsym := gaussLobattoUnitNodes_symm hN j
    simp only [collocNode_legendreLobatto, gllPhysNodes_apply, affineFromUnit_apply]
    linear_combination r * hsym

/-- Exact center collocation property: for even order `2 * m` (`1 ≤ m`), the middle node of index
`m` on `[x₀ - r, x₀ + r]` equals `x₀` for both Chebyshev–Lobatto and Legendre–Lobatto families. -/
theorem collocNode_mid (kind : CollocKind) (x₀ r : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    collocNode kind (x₀ - r) (x₀ + r) (2 * m) ⟨m, by omega⟩ = x₀ := by
  have hrev : Fin.rev (⟨m, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have hsym := collocNode_symm kind x₀ r (N := 2 * m) (by omega) ⟨m, by omega⟩
  rw [hrev] at hsym
  linarith

end NodeGeometry

/-! ### 3. Differentiation Matrix Bridges and Affine Scaling -/

section DiffMatrix

/-- Identification between `DiscontinuousGalerkin.diffMatrix1D` and first-order
`NumericalAnalysis.fornbergDiffMatrix`. -/
theorem diffMatrix1D_eq_fornbergDiffMatrix {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    diffMatrix1D ξ = fornbergDiffMatrix ξ 1 := by
  ext i j
  simp [diffMatrix1D_apply, fornbergDiffMatrix_apply]

/-- Interval rescaling law for the 1D Lagrange differentiation matrix: for `L ≠ U`,
`diffMatrix1D (collocNode kind L U N)` equals
`(2 / (U - L)) • diffMatrix1D (collocNode kind (-1) 1 N)`. -/
theorem diffMatrix1D_affine_interval (kind : CollocKind) {L U : ℝ} (hLU : L ≠ U) (N : ℕ) :
    diffMatrix1D (collocNode kind L U N) =
      (2 / (U - L)) • diffMatrix1D (collocNode kind (-1) 1 N) := by
  have hdt : (U - L) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hLU.symm) two_ne_zero
  have hnodes : collocNode kind L U N =
      fun j ↦ ((U + L) / 2) + ((U - L) / 2) * collocNode kind (-1) 1 N j := by
    ext j
    rw [collocNode_scale]
    ring
  rw [hnodes, diffMatrix1D_affine _ hdt, inv_div]

/-- Exact polynomial differentiation by `diffMatrix1D`: for pairwise distinct nodes `ξ` and any
polynomial `p : ℝ[X]` of degree at most `N`,
`(diffMatrix1D ξ *ᵥ fun j ↦ p.eval (ξ j)) i = p.derivative.eval (ξ i)`. -/
theorem diffMatrix1D_mulVec_eval_poly {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ)
    (p : ℝ[X]) (hp : p.natDegree ≤ N) (i : Fin (N + 1)) :
    (diffMatrix1D ξ *ᵥ fun j ↦ p.eval (ξ j)) i = p.derivative.eval (ξ i) := by
  have hdeg : p.degree < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  simpa only [diffMatrix1D_eq_fornbergDiffMatrix, Function.iterate_one] using
    fornbergDiffMatrix_mulVec_eval hξ 1 p hdeg i

/-- The `(N + 1)`-th power of `diffMatrix1D ξ` vanishes identically on any injective `(N + 1)`-node
stencil. -/
theorem diffMatrix1D_pow_eq_zero {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ) :
    (diffMatrix1D ξ) ^ (N + 1) = 0 := by
  rw [diffMatrix1D_eq_fornbergDiffMatrix, fornbergDiffMatrix_one_pow hξ,
    fornbergDiffMatrix_eq_zero_of_card_le hξ (by simp)]

/-- Every 1D Lagrange differentiation matrix on pairwise distinct nodes is nilpotent. -/
theorem isNilpotent_diffMatrix1D {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ) :
    IsNilpotent (diffMatrix1D ξ) :=
  ⟨N + 1, diffMatrix1D_pow_eq_zero hξ⟩

end DiffMatrix

/-! ### 4. Midpoint Indexing for `d = 1, 2, 3` (`N = 2 * m`) -/

section MidpointIndices

/-- Center index `m : Fin (2 * m + 1)` selecting `x₀` in 1D. -/
def midIdx1D (m : ℕ) : Fin (2 * m + 1) := ⟨m, by omega⟩

/-- Definitional expansion of `midIdx1D`. -/
theorem midIdx1D_def (m : ℕ) : midIdx1D m = ⟨m, by omega⟩ := rfl

/-- Underlying natural value of `midIdx1D m`. -/
@[simp, grind =]
theorem val_midIdx1D (m : ℕ) : (midIdx1D m).val = m := rfl

/-- Center index `(m, m) : Fin (2 * m + 1) × Fin (2 * m + 1)` selecting `(x₀^1, x₀^2)` in 2D.
-/
def midIdx2D (m : ℕ) : Fin (2 * m + 1) × Fin (2 * m + 1) := (midIdx1D m, midIdx1D m)

/-- Definitional expansion of `midIdx2D`. -/
theorem midIdx2D_def (m : ℕ) : midIdx2D m = (midIdx1D m, midIdx1D m) := rfl

/-- First coordinate of `midIdx2D m`. -/
@[simp, grind =]
theorem fst_midIdx2D (m : ℕ) : (midIdx2D m).1 = midIdx1D m := rfl

/-- Second coordinate of `midIdx2D m`. -/
@[simp, grind =]
theorem snd_midIdx2D (m : ℕ) : (midIdx2D m).2 = midIdx1D m := rfl

/-- Flat column-major midpoint identity `2 * ((2 * m + 1) * m + m) = (2 * m + 1) ^ 2 - 1` for
`midIdx2D m`. -/
theorem flat_midIdx2D (m : ℕ) :
    2 * ((2 * m + 1) * (midIdx2D m).1.val + (midIdx2D m).2.val) = (2 * m + 1) ^ 2 - 1 := by
  simp only [fst_midIdx2D, snd_midIdx2D, val_midIdx1D]
  exact Nat.eq_sub_of_add_eq (by ring)

/-- Center index `(m, (m, m)) : Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1))` selecting
`(x₀^1, x₀^2, x₀^3)` in 3D slice-by-slice vectorization. -/
def midIdx3D (m : ℕ) : Fin (2 * m + 1) × (Fin (2 * m + 1) × Fin (2 * m + 1)) :=
  (midIdx1D m, (midIdx1D m, midIdx1D m))

/-- Definitional expansion of `midIdx3D`. -/
theorem midIdx3D_def (m : ℕ) : midIdx3D m = (midIdx1D m, (midIdx1D m, midIdx1D m)) := rfl

/-- Flat slice-by-slice midpoint identity
`2 * ((2 * m + 1) ^ 2 * m + ((2 * m + 1) * m + m)) = (2 * m + 1) ^ 3 - 1` for `midIdx3D m`. -/
theorem flat_midIdx3D (m : ℕ) :
    2 * ((2 * m + 1) ^ 2 * (midIdx3D m).1.val +
      ((2 * m + 1) * (midIdx3D m).2.1.val + (midIdx3D m).2.2.val)) = (2 * m + 1) ^ 3 - 1 := by
  simp only [midIdx3D_def, val_midIdx1D]
  exact Nat.eq_sub_of_add_eq (by ring)

/-- Evaluating any function `g` on the 1D collocation grid at `midIdx1D m` (`1 ≤ m`) recovers
`g x₀`. -/
theorem eval_collocNode_midIdx1D (kind : CollocKind) (g : ℝ → ℝ) (x₀ r : ℝ) {m : ℕ}
    (hm : 1 ≤ m) :
    g (collocNode kind (x₀ - r) (x₀ + r) (2 * m) (midIdx1D m)) = g x₀ := by
  rw [midIdx1D_def, collocNode_mid kind x₀ r hm]

/-- Evaluating any function `g` on the 2D tensor collocation grid at `midIdx2D m` (`1 ≤ m`)
recovers `g x₀`. -/
theorem eval_collocNode_midIdx2D (kind : CollocKind) (g : (Fin 2 → ℝ) → ℝ) (x₀ r : Fin 2 → ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    g ![collocNode kind (x₀ 0 - r 0) (x₀ 0 + r 0) (2 * m) (midIdx2D m).2,
      collocNode kind (x₀ 1 - r 1) (x₀ 1 + r 1) (2 * m) (midIdx2D m).1] = g x₀ := by
  simp only [fst_midIdx2D, snd_midIdx2D, midIdx1D_def, collocNode_mid kind _ _ hm]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Evaluating any function `g` on the 3D tensor collocation grid at `midIdx3D m` (`1 ≤ m`)
recovers `g x₀`. -/
theorem eval_collocNode_midIdx3D (kind : CollocKind) (g : (Fin 3 → ℝ) → ℝ) (x₀ r : Fin 3 → ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    g ![collocNode kind (x₀ 0 - r 0) (x₀ 0 + r 0) (2 * m) (midIdx3D m).2.2,
      collocNode kind (x₀ 1 - r 1) (x₀ 1 + r 1) (2 * m) (midIdx3D m).2.1,
      collocNode kind (x₀ 2 - r 2) (x₀ 2 + r 2) (2 * m) (midIdx3D m).1] = g x₀ := by
  simp only [midIdx3D_def, midIdx1D_def, collocNode_mid kind _ _ hm]
  congr 1
  ext i
  fin_cases i <;> rfl

end MidpointIndices

/-! ### 5. Discretized Koopman Generator Matrices for `d = 1, 2, 3` -/

section DiscretizedKoopman

/-- Discretized 1D Koopman generator matrix `Matrix.diagonal (f ∘ ξ) * diffMatrix1D ξ` on nodes
`ξ : Fin (N + 1) → ℝ`. -/
noncomputable def koopmanMat1D {N : ℕ} (f : ℝ → ℝ) (ξ : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (f ∘ ξ) * diffMatrix1D ξ

/-- Definitional expansion of `koopmanMat1D`. -/
theorem koopmanMat1D_def {N : ℕ} (f : ℝ → ℝ) (ξ : Fin (N + 1) → ℝ) :
    koopmanMat1D f ξ = Matrix.diagonal (f ∘ ξ) * diffMatrix1D ξ := rfl

/-- Entrywise evaluation of `koopmanMat1D`. -/
@[simp, grind =]
theorem koopmanMat1D_apply {N : ℕ} (f : ℝ → ℝ) (ξ : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    koopmanMat1D f ξ i j = f (ξ i) * diffMatrix1D ξ i j := by
  simp [koopmanMat1D_def]

/-- Row-sum vanishing: constant observables lie in the kernel of `koopmanMat1D f ξ` whenever `ξ` is
injective. -/
theorem sum_koopmanMat1D_row {N : ℕ} (f : ℝ → ℝ) {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (i : Fin (N + 1)) :
    ∑ j : Fin (N + 1), koopmanMat1D f ξ i j = 0 := by
  simp only [koopmanMat1D_apply, ← Finset.mul_sum, sum_diffMatrix1D_row hξ i, mul_zero]

/-- **1D polynomial generator exactness**: on pairwise distinct nodes `ξ`, for every polynomial
`p : ℝ[X]` of degree at most `N`, `(koopmanMat1D f ξ *ᵥ fun j ↦ p.eval (ξ j)) i` equals the exact
analytic Koopman generator `f (ξ i) * p'(ξ i)`. -/
theorem koopmanMat1D_mulVec_eval_poly {N : ℕ} (f : ℝ → ℝ) {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (p : ℝ[X]) (hp : p.natDegree ≤ N) (i : Fin (N + 1)) :
    (koopmanMat1D f ξ *ᵥ fun j ↦ p.eval (ξ j)) i = f (ξ i) * p.derivative.eval (ξ i) := by
  rw [koopmanMat1D_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Function.comp_apply,
    diffMatrix1D_mulVec_eval_poly hξ p hp i]

/-- Evaluating a scalar function `g : ℝ → ℝ → ℝ` on the 2D tensor grid `ξ × η`. -/
def evalGrid2D {N : ℕ} (g : ℝ → ℝ → ℝ) (ξ η : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ g (ξ i) (η j)

/-- Definitional expansion of `evalGrid2D`. -/
theorem evalGrid2D_def {N : ℕ} (g : ℝ → ℝ → ℝ) (ξ η : Fin (N + 1) → ℝ) :
    evalGrid2D g ξ η = Matrix.of fun i j ↦ g (ξ i) (η j) := rfl

/-- Entrywise evaluation of `evalGrid2D`. -/
@[simp, grind =]
theorem evalGrid2D_apply {N : ℕ} (g : ℝ → ℝ → ℝ) (ξ η : Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) : evalGrid2D g ξ η i j = g (ξ i) (η j) := rfl

/-- Matrix-form 2D discretized Koopman operator `F₁ ⊙ (D₁ * Φ) + F₂ ⊙ (Φ * D₂ᵀ)` over a
commutative ring `R`. -/
def koopmanOp2DMat {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (F₁ F₂ : Matrix m n R) (D₁ : Matrix m m R) (D₂ : Matrix n n R)
    (Φ : Matrix m n R) : Matrix m n R :=
  F₁ ⊙ (D₁ * Φ) + F₂ ⊙ (Φ * D₂ᵀ)

/-- Definitional expansion of `koopmanOp2DMat`. -/
theorem koopmanOp2DMat_def {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (F₁ F₂ : Matrix m n R) (D₁ : Matrix m m R) (D₂ : Matrix n n R)
    (Φ : Matrix m n R) :
    koopmanOp2DMat F₁ F₂ D₁ D₂ Φ = F₁ ⊙ (D₁ * Φ) + F₂ ⊙ (Φ * D₂ᵀ) := rfl

/-- Entrywise evaluation of `koopmanOp2DMat`. -/
@[simp, grind =]
theorem koopmanOp2DMat_apply {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (F₁ F₂ : Matrix m n R) (D₁ : Matrix m m R) (D₂ : Matrix n n R)
    (Φ : Matrix m n R) (i : m) (j : n) :
    koopmanOp2DMat F₁ F₂ D₁ D₂ Φ i j =
      F₁ i j * ∑ r : m, D₁ i r * Φ r j + F₂ i j * ∑ r : n, Φ i r * D₂ j r := by
  simp [koopmanOp2DMat_def, Matrix.mul_apply]

/-- Kronecker-vectorized 2D discretized Koopman generator matrix
`diagonal F₁.vec * (1 ⊗ₖ D₁) + diagonal F₂.vec * (D₂ ⊗ₖ 1)` over a commutative ring `R`. -/
def koopmanMat2D {m n R : Type*} [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    [CommRing R] (F₁ F₂ : Matrix m n R) (D₁ : Matrix m m R) (D₂ : Matrix n n R) :
    Matrix (n × m) (n × m) R :=
  Matrix.diagonal F₁.vec * ((1 : Matrix n n R) ⊗ₖ D₁) +
    Matrix.diagonal F₂.vec * (D₂ ⊗ₖ (1 : Matrix m m R))

/-- Definitional expansion of `koopmanMat2D`. -/
theorem koopmanMat2D_def {m n R : Type*} [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    [CommRing R] (F₁ F₂ : Matrix m n R) (D₁ : Matrix m m R) (D₂ : Matrix n n R) :
    koopmanMat2D F₁ F₂ D₁ D₂ =
      Matrix.diagonal F₁.vec * ((1 : Matrix n n R) ⊗ₖ D₁) +
        Matrix.diagonal F₂.vec * (D₂ ⊗ₖ (1 : Matrix m m R)) := rfl

/-- **Exact 2D Kronecker vectorization identity**: column-major vectorization intertwines
`koopmanOp2DMat` with multiplication by `koopmanMat2D`, i.e.,
`(koopmanOp2DMat F₁ F₂ D₁ D₂ Φ).vec = koopmanMat2D F₁ F₂ D₁ D₂ *ᵥ Φ.vec`. -/
theorem vec_koopmanOp2DMat {m n R : Type*} [DecidableEq m] [DecidableEq n]
    [Fintype m] [Fintype n] [CommRing R]
    (F₁ F₂ : Matrix m n R) (D₁ : Matrix m m R) (D₂ : Matrix n n R)
    (Φ : Matrix m n R) :
    (koopmanOp2DMat F₁ F₂ D₁ D₂ Φ).vec = koopmanMat2D F₁ F₂ D₁ D₂ *ᵥ Φ.vec := by
  have hk2 : (D₂ ⊗ₖ (1 : Matrix m m R)) *ᵥ Φ.vec = (Φ * D₂ᵀ).vec := by
    rw [Matrix.kronecker_mulVec_vec (1 : Matrix m m R) Φ D₂, Matrix.one_mul]
  ext ⟨j, i⟩
  rw [koopmanMat2D_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.vec_mul_eq_mulVec D₁ Φ, hk2]
  simp only [Matrix.vec, koopmanOp2DMat_apply, Pi.add_apply, Matrix.mulVec_diagonal,
    Matrix.mul_apply, Matrix.transpose_apply]

/-- Specialized 2D discretized Koopman matrix for a vector field `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)`
on tensor collocation nodes `ξ × η`. -/
noncomputable def koopmanGen2D {N : ℕ} (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (ξ η : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  koopmanMat2D
    (evalGrid2D (fun x y ↦ f ![x, y] 0) ξ η)
    (evalGrid2D (fun x y ↦ f ![x, y] 1) ξ η)
    (diffMatrix1D ξ)
    (diffMatrix1D η)

/-- Definitional expansion of `koopmanGen2D`. -/
theorem koopmanGen2D_def {N : ℕ} (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (ξ η : Fin (N + 1) → ℝ) :
    koopmanGen2D f ξ η =
      koopmanMat2D
        (evalGrid2D (fun x y ↦ f ![x, y] 0) ξ η)
        (evalGrid2D (fun x y ↦ f ![x, y] 1) ξ η)
        (diffMatrix1D ξ)
        (diffMatrix1D η) := rfl

/-- **2D separable polynomial generator exactness**: for injective grids `ξ`, `η` and polynomials
`p, q : ℝ[X]` of degree at most `N`, acting by `koopmanGen2D f ξ η` on `vec (p(ξ) q(η))` reproduces
`f₁(ξ_i, η_j) p'(ξ_i) q(η_j) + f₂(ξ_i, η_j) p(ξ_i) q'(η_j)`. -/
theorem koopmanGen2D_mulVec_eval_poly {N : ℕ} (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    {ξ η : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (p q : ℝ[X]) (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N) (i j : Fin (N + 1)) :
    (koopmanGen2D f ξ η *ᵥ
      (Matrix.of fun a b ↦ p.eval (ξ a) * q.eval (η b)).vec) (j, i) =
      f ![ξ i, η j] 0 * p.derivative.eval (ξ i) * q.eval (η j) +
        f ![ξ i, η j] 1 * p.eval (ξ i) * q.derivative.eval (η j) := by
  let Φ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.of fun a b ↦ p.eval (ξ a) * q.eval (η b)
  rw [koopmanGen2D_def, ← vec_koopmanOp2DMat, Matrix.vec, koopmanOp2DMat_apply,
    evalGrid2D_apply, evalGrid2D_apply]
  have hd1 : ∑ r : Fin (N + 1), diffMatrix1D ξ i r * Φ r j =
      p.derivative.eval (ξ i) * q.eval (η j) := by
    have hmul := diffMatrix1D_mulVec_eval_poly hξ p hp i
    simp only [Matrix.mulVec, dotProduct] at hmul
    calc
      ∑ r : Fin (N + 1), diffMatrix1D ξ i r * Φ r j
          = ∑ r : Fin (N + 1), (diffMatrix1D ξ i r * p.eval (ξ r)) * q.eval (η j) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Φ, Matrix.of_apply]
            ring
      _ = (∑ r : Fin (N + 1), diffMatrix1D ξ i r * p.eval (ξ r)) * q.eval (η j) := by
            rw [← Finset.sum_mul]
      _ = p.derivative.eval (ξ i) * q.eval (η j) := by rw [hmul]
  have hd2 : ∑ r : Fin (N + 1), Φ i r * diffMatrix1D η j r =
      p.eval (ξ i) * q.derivative.eval (η j) := by
    have hmul := diffMatrix1D_mulVec_eval_poly hη q hq j
    simp only [Matrix.mulVec, dotProduct] at hmul
    calc
      ∑ r : Fin (N + 1), Φ i r * diffMatrix1D η j r
          = ∑ r : Fin (N + 1), p.eval (ξ i) * (diffMatrix1D η j r * q.eval (η r)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Φ, Matrix.of_apply]
            ring
      _ = p.eval (ξ i) * ∑ r : Fin (N + 1), diffMatrix1D η j r * q.eval (η r) := by
            rw [← Finset.mul_sum]
      _ = p.eval (ξ i) * q.derivative.eval (η j) := by rw [hmul]
  rw [hd1, hd2]
  ring

/-- Evaluating a scalar function `g : ℝ → ℝ → ℝ → ℝ` on the 3D tensor grid `ξ × η × ζ`. -/
def evalGrid3D {N : ℕ} (g : ℝ → ℝ → ℝ → ℝ) (ξ η ζ : Fin (N + 1) → ℝ) :
    Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → ℝ :=
  fun i j k ↦ g (ξ i) (η j) (ζ k)

/-- Definitional expansion of `evalGrid3D`. -/
theorem evalGrid3D_def {N : ℕ} (g : ℝ → ℝ → ℝ → ℝ) (ξ η ζ : Fin (N + 1) → ℝ) :
    evalGrid3D g ξ η ζ = fun i j k ↦ g (ξ i) (η j) (ζ k) := rfl

/-- Entrywise evaluation of `evalGrid3D`. -/
@[simp, grind =]
theorem evalGrid3D_apply {N : ℕ} (g : ℝ → ℝ → ℝ → ℝ) (ξ η ζ : Fin (N + 1) → ℝ)
    (i j k : Fin (N + 1)) : evalGrid3D g ξ η ζ i j k = g (ξ i) (η j) (ζ k) := rfl

/-- Tensor-form 3D discretized Koopman operator
`F₁ ⊙ (Φ ×₁ D₁) + F₂ ⊙ (Φ ×₂ D₂) + F₃ ⊙ (Φ ×₃ D₃)` over a commutative ring `R`. -/
def koopmanOp3DTensor {l m n R : Type*} [Fintype l] [Fintype m] [Fintype n] [CommRing R]
    (F₁ F₂ F₃ : l → m → n → R) (D₁ : Matrix l l R) (D₂ : Matrix m m R) (D₃ : Matrix n n R)
    (Φ : l → m → n → R) : l → m → n → R :=
  fun i j k ↦
    hadamard3 F₁ (mode1Mul Φ D₁) i j k + hadamard3 F₂ (mode2Mul Φ D₂) i j k +
      hadamard3 F₃ (mode3Mul Φ D₃) i j k

/-- Definitional expansion of `koopmanOp3DTensor`. -/
theorem koopmanOp3DTensor_def {l m n R : Type*} [Fintype l] [Fintype m] [Fintype n]
    [CommRing R] (F₁ F₂ F₃ : l → m → n → R) (D₁ : Matrix l l R) (D₂ : Matrix m m R)
    (D₃ : Matrix n n R) (Φ : l → m → n → R) :
    koopmanOp3DTensor F₁ F₂ F₃ D₁ D₂ D₃ Φ = fun i j k ↦
      hadamard3 F₁ (mode1Mul Φ D₁) i j k + hadamard3 F₂ (mode2Mul Φ D₂) i j k +
        hadamard3 F₃ (mode3Mul Φ D₃) i j k := rfl

/-- Entrywise evaluation of `koopmanOp3DTensor`. -/
@[simp, grind =]
theorem koopmanOp3DTensor_apply {l m n R : Type*} [Fintype l] [Fintype m] [Fintype n]
    [CommRing R] (F₁ F₂ F₃ : l → m → n → R) (D₁ : Matrix l l R) (D₂ : Matrix m m R)
    (D₃ : Matrix n n R) (Φ : l → m → n → R) (i : l) (j : m) (k : n) :
    koopmanOp3DTensor F₁ F₂ F₃ D₁ D₂ D₃ Φ i j k =
      F₁ i j k * ∑ r : l, D₁ i r * Φ r j k +
        F₂ i j k * ∑ r : m, D₂ j r * Φ i r k +
        F₃ i j k * ∑ r : n, D₃ k r * Φ i j r := rfl

/-- Kronecker-vectorized 3D discretized Koopman generator matrix
`diagonal (vec F₁) * (1 ⊗ₖ (1 ⊗ₖ D₁)) + diagonal (vec F₂) * (1 ⊗ₖ (D₂ ⊗ₖ 1)) +
diagonal (vec F₃) * (D₃ ⊗ₖ (1 ⊗ₖ 1))` over a commutative ring `R`. -/
def koopmanMat3D {l m n R : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] [DecidableEq n] [CommRing R]
    (F₁ F₂ F₃ : l → m → n → R) (D₁ : Matrix l l R) (D₂ : Matrix m m R)
    (D₃ : Matrix n n R) : Matrix (n × (m × l)) (n × (m × l)) R :=
  Matrix.diagonal (vecTensor3 l m n R F₁) *
      ((1 : Matrix n n R) ⊗ₖ ((1 : Matrix m m R) ⊗ₖ D₁)) +
    Matrix.diagonal (vecTensor3 l m n R F₂) *
      ((1 : Matrix n n R) ⊗ₖ (D₂ ⊗ₖ (1 : Matrix l l R))) +
    Matrix.diagonal (vecTensor3 l m n R F₃) *
      (D₃ ⊗ₖ ((1 : Matrix m m R) ⊗ₖ (1 : Matrix l l R)))

/-- Definitional expansion of `koopmanMat3D`. -/
theorem koopmanMat3D_def {l m n R : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq l] [DecidableEq m] [DecidableEq n] [CommRing R]
    (F₁ F₂ F₃ : l → m → n → R) (D₁ : Matrix l l R) (D₂ : Matrix m m R)
    (D₃ : Matrix n n R) :
    koopmanMat3D F₁ F₂ F₃ D₁ D₂ D₃ =
      Matrix.diagonal (vecTensor3 l m n R F₁) *
          ((1 : Matrix n n R) ⊗ₖ ((1 : Matrix m m R) ⊗ₖ D₁)) +
        Matrix.diagonal (vecTensor3 l m n R F₂) *
          ((1 : Matrix n n R) ⊗ₖ (D₂ ⊗ₖ (1 : Matrix l l R))) +
        Matrix.diagonal (vecTensor3 l m n R F₃) *
          (D₃ ⊗ₖ ((1 : Matrix m m R) ⊗ₖ (1 : Matrix l l R))) := rfl

private theorem kronecker_one_one_left_mulVec_vecTensor3 {l m n R : Type*}
    [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] (D₁ : Matrix l l R) (Φ : l → m → n → R) (k : n) (j : m) (i : l) :
    (((1 : Matrix n n R) ⊗ₖ ((1 : Matrix m m R) ⊗ₖ D₁)) *ᵥ vecTensor3 l m n R Φ) (k, (j, i)) =
      mode1Mul Φ D₁ i j k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    vecTensor3_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k (fun k' _ hk ↦ by simp [hk.symm]) (by simp)]
  rw [Finset.sum_eq_single j (fun j' _ hj ↦ by simp [hj.symm]) (by simp)]
  simp [mode1Mul_apply]

private theorem kronecker_one_mid_one_mulVec_vecTensor3 {l m n R : Type*}
    [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq n]
    [CommRing R] (D₂ : Matrix m m R) (Φ : l → m → n → R) (k : n) (j : m) (i : l) :
    (((1 : Matrix n n R) ⊗ₖ (D₂ ⊗ₖ (1 : Matrix l l R))) *ᵥ vecTensor3 l m n R Φ) (k, (j, i)) =
      mode2Mul Φ D₂ i j k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    vecTensor3_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k (fun k' _ hk ↦ by simp [hk.symm]) (by simp)]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i (fun i' _ hi ↦ by simp [hi.symm]) (by simp)]
  simp [mode2Mul_apply]

private theorem kronecker_right_one_one_mulVec_vecTensor3 {l m n R : Type*}
    [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m]
    [CommRing R] (D₃ : Matrix n n R) (Φ : l → m → n → R) (k : n) (j : m) (i : l) :
    ((D₃ ⊗ₖ ((1 : Matrix m m R) ⊗ₖ (1 : Matrix l l R))) *ᵥ vecTensor3 l m n R Φ) (k, (j, i)) =
      mode3Mul Φ D₃ i j k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single (j, i) (fun p _ hp ↦ by
    rcases p with ⟨j', i'⟩
    have hji : j ≠ j' ∨ i ≠ i' := by
      by_contra h
      push Not at h
      exact hp (Prod.ext h.1.symm h.2.symm)
    rcases hji with h | h <;> simp [h]) (by simp)]
  simp [mode3Mul_apply]

/-- **Exact 3D Kronecker vectorization identity**: slice-by-slice vectorization `vecTensor3`
intertwines `koopmanOp3DTensor` with multiplication by `koopmanMat3D`. -/
theorem vecTensor3_koopmanOp3DTensor {l m n R : Type*}
    [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m] [DecidableEq n]
    [CommRing R] (F₁ F₂ F₃ : l → m → n → R) (D₁ : Matrix l l R) (D₂ : Matrix m m R)
    (D₃ : Matrix n n R) (Φ : l → m → n → R) :
    vecTensor3 l m n R (koopmanOp3DTensor F₁ F₂ F₃ D₁ D₂ D₃ Φ) =
      koopmanMat3D F₁ F₂ F₃ D₁ D₂ D₃ *ᵥ vecTensor3 l m n R Φ := by
  ext ⟨k, ⟨j, i⟩⟩
  rw [vecTensor3_apply, koopmanMat3D_def, Matrix.add_mulVec, Matrix.add_mulVec,
    Pi.add_apply, Pi.add_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal]
  simp only [vecTensor3_apply, kronecker_one_one_left_mulVec_vecTensor3,
    kronecker_one_mid_one_mulVec_vecTensor3, kronecker_right_one_one_mulVec_vecTensor3]
  rfl

/-- Specialized 3D discretized Koopman matrix for a vector field `f : (Fin 3 → ℝ) → (Fin 3 → ℝ)`
on tensor collocation nodes `ξ × η × ζ`. -/
noncomputable def koopmanGen3D {N : ℕ} (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ξ η ζ : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × (Fin (N + 1) × Fin (N + 1)))
      (Fin (N + 1) × (Fin (N + 1) × Fin (N + 1))) ℝ :=
  koopmanMat3D
    (evalGrid3D (fun x y z ↦ f ![x, y, z] 0) ξ η ζ)
    (evalGrid3D (fun x y z ↦ f ![x, y, z] 1) ξ η ζ)
    (evalGrid3D (fun x y z ↦ f ![x, y, z] 2) ξ η ζ)
    (diffMatrix1D ξ)
    (diffMatrix1D η)
    (diffMatrix1D ζ)

/-- Definitional expansion of `koopmanGen3D`. -/
theorem koopmanGen3D_def {N : ℕ} (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ξ η ζ : Fin (N + 1) → ℝ) :
    koopmanGen3D f ξ η ζ =
      koopmanMat3D
        (evalGrid3D (fun x y z ↦ f ![x, y, z] 0) ξ η ζ)
        (evalGrid3D (fun x y z ↦ f ![x, y, z] 1) ξ η ζ)
        (evalGrid3D (fun x y z ↦ f ![x, y, z] 2) ξ η ζ)
        (diffMatrix1D ξ)
        (diffMatrix1D η)
        (diffMatrix1D ζ) := rfl

private theorem sum_diffMatrix1D_mul_const {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (p : ℝ[X]) (hp : p.natDegree ≤ N) (c : ℝ)
    (i : Fin (N + 1)) :
    ∑ r : Fin (N + 1), diffMatrix1D ξ i r * (p.eval (ξ r) * c) =
      p.derivative.eval (ξ i) * c := by
  have hmul := diffMatrix1D_mulVec_eval_poly hξ p hp i
  simp only [Matrix.mulVec, dotProduct] at hmul
  simp_rw [← mul_assoc, ← Finset.sum_mul, hmul]

/-- **3D separable polynomial generator exactness**: for injective grids `ξ`, `η`, `ζ` and
polynomials `p, q, s : ℝ[X]` of degree at most `N`, acting by `koopmanGen3D f ξ η ζ` on
`vecTensor3 (p(ξ) q(η) s(ζ))` reproduces `f · ∇(p q s)` at every grid node `(ξ_i, η_j, ζ_k)`. -/
theorem koopmanGen3D_mulVec_eval_poly {N : ℕ} (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {ξ η ζ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (hζ : Function.Injective ζ) (p q s : ℝ[X]) (hp : p.natDegree ≤ N)
    (hq : q.natDegree ≤ N) (hs : s.natDegree ≤ N) (i j k : Fin (N + 1)) :
    (koopmanGen3D f ξ η ζ *ᵥ
      vecTensor3 (Fin (N + 1)) (Fin (N + 1)) (Fin (N + 1)) ℝ
        (fun a b c ↦ p.eval (ξ a) * q.eval (η b) * s.eval (ζ c))) (k, (j, i)) =
      f ![ξ i, η j, ζ k] 0 * (p.derivative.eval (ξ i) * q.eval (η j) * s.eval (ζ k)) +
        f ![ξ i, η j, ζ k] 1 * (p.eval (ξ i) * q.derivative.eval (η j) * s.eval (ζ k)) +
        f ![ξ i, η j, ζ k] 2 * (p.eval (ξ i) * q.eval (η j) * s.derivative.eval (ζ k)) := by
  let Φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → ℝ :=
    fun a b c ↦ p.eval (ξ a) * q.eval (η b) * s.eval (ζ c)
  rw [koopmanGen3D_def, ← vecTensor3_koopmanOp3DTensor, vecTensor3_apply,
    koopmanOp3DTensor_apply, evalGrid3D_apply, evalGrid3D_apply, evalGrid3D_apply]
  have hd1 : ∑ r : Fin (N + 1), diffMatrix1D ξ i r * Φ r j k =
      p.derivative.eval (ξ i) * (q.eval (η j) * s.eval (ζ k)) := by
    simpa only [Φ, mul_assoc] using
      sum_diffMatrix1D_mul_const hξ p hp (q.eval (η j) * s.eval (ζ k)) i
  have hd2 : ∑ r : Fin (N + 1), diffMatrix1D η j r * Φ i r k =
      q.derivative.eval (η j) * (p.eval (ξ i) * s.eval (ζ k)) := by
    have hcongr : ∑ r : Fin (N + 1), diffMatrix1D η j r * Φ i r k =
        ∑ r : Fin (N + 1), diffMatrix1D η j r * (q.eval (η r) * (p.eval (ξ i) * s.eval (ζ k))) :=
      Finset.sum_congr rfl fun r _ ↦ by dsimp only [Φ]; ring
    rw [hcongr, sum_diffMatrix1D_mul_const hη q hq _ j]
  have hd3 : ∑ r : Fin (N + 1), diffMatrix1D ζ k r * Φ i j r =
      s.derivative.eval (ζ k) * (p.eval (ξ i) * q.eval (η j)) := by
    have hcongr : ∑ r : Fin (N + 1), diffMatrix1D ζ k r * Φ i j r =
        ∑ r : Fin (N + 1), diffMatrix1D ζ k r * (s.eval (ζ r) * (p.eval (ξ i) * q.eval (η j))) :=
      Finset.sum_congr rfl fun r _ ↦ by dsimp only [Φ]; ring
    rw [hcongr, sum_diffMatrix1D_mul_const hζ s hs _ k]
  rw [hd1, hd2, hd3]
  ring

/-- Lifting a real matrix `K` entrywise to `ℂ` via `Complex.ofReal` preserves real entries
(`im = 0`). -/
@[simp, grind =]
theorem im_map_ofReal {m n : Type*} (K : Matrix m n ℝ) (i : m) (j : n) :
    (K.map Complex.ofReal i j).im = 0 :=
  Complex.ofReal_im (K i j)

end DiscretizedKoopman

end Papers.arxiv_2202_09501
