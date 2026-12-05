module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Babbar, Sudarshan Kumar Kenettinkara,
   Praveen Chandrashekar, "Lax-Wendroff flux reconstruction method for hyperbolic conservation
   laws", arXiv:2207.02954, https://arxiv.org/abs/2207.02954, DOI:
   https://doi.org/10.1016/j.jcp.2022.111423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2207_02954.ElementCorrection

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Direct Flux Reconstruction (DFR) and Equivalence with Radau FR

Formalizes the Direct Flux Reconstruction (DFR) scheme on the reference unit interval `[0, 1]`
and its algebraic equivalence with the Flux Reconstruction (FR) scheme using Gauss–Legendre
solution points and Radau correction functions.

## Main declarations

* `Papers.«arxiv-2207.02954».dfrNodes`: the extended `(N + 3)`-point DFR node tuple
  `0, ξ₀, ..., ξ_N, 1`, with strict monotonicity and injectivity for Gauss–Legendre nodes
  (`strictMono_dfrNodes_gaussLegendre`, `injective_dfrNodes_gaussLegendre`) and failure of
  injectivity for Gauss–Lobatto–Legendre nodes (`not_injective_dfrNodes_gaussLobatto`).
* `Papers.«arxiv-2207.02954».dfrBasis`,
  `Papers.«arxiv-2207.02954».dfrContinuousFluxPoly`,
  `Papers.«arxiv-2207.02954».dfrDiffMatrix`,
  `Papers.«arxiv-2207.02954».dfrLeftCorrVec`,
  `Papers.«arxiv-2207.02954».dfrRightCorrVec`,
  `Papers.«arxiv-2207.02954».dfrInteriorDiffMatrix`,
  `Papers.«arxiv-2207.02954».dfrContinuousFluxPoly_deriv_eq`: the `(N + 3)`-point DFR
  Lagrange basis, continuous flux polynomial, differentiation matrix $\tilde{\mathbf{D}}$, extracted
  boundary/interior operators, and exact derivative identity.
* `Papers.«arxiv-2207.02954».one_sub_X_sq_mul_derivative_legendre_succ`,
  `Papers.«arxiv-2207.02954».one_sub_X_sq_mul_derivative_legendre`,
  `Papers.«arxiv-2207.02954».radau_dfr_residual`: classical Legendre derivative
  recurrences proved via `Polynomial.shiftedLegendre` binomial identities and the Radau–DFR
  derivative residual identity.
* `Papers.«arxiv-2207.02954».dfrBasis_zero_gaussLegendre_eq`,
  `Papers.«arxiv-2207.02954».dfrBasis_last_gaussLegendre_eq`,
  `Papers.«arxiv-2207.02954».dfrLeftCorrVec_gaussLegendre_eq`,
  `Papers.«arxiv-2207.02954».dfrRightCorrVec_gaussLegendre_eq`,
  `Papers.«arxiv-2207.02954».dfrInteriorDiffMatrix_gaussLegendre_eq`,
  `Papers.«arxiv-2207.02954».dfrContinuousFluxPoly_deriv_eq_fr`: explicit boundary basis
  formulas on Gauss–Legendre nodes, equality of $\mathbf{b}_L, \mathbf{b}_R, \mathbf{D}_1$
  between DFR and Radau FR, pointwise equality of flux derivatives at solution points, and a
  concrete non-vacuity witness for `N = 2`.

## Source correspondence

* `paper.tex`:
  - `\label{sec:DFR}`: `dfrNodes`, `strictMono_dfrNodes_gaussLegendre`,
    `injective_dfrNodes_gaussLegendre`, `not_injective_dfrNodes_gaussLobatto`, `dfrBasis`,
    `dfrContinuousFluxPoly`, `dfrDiffMatrix`, `dfrLeftCorrVec`, `dfrRightCorrVec`,
    `dfrInteriorDiffMatrix`, `dfrContinuousFluxPoly_deriv_eq`.
  - `\label{sec:frdfr}`: `one_sub_X_sq_mul_derivative_legendre_succ`,
    `one_sub_X_sq_mul_derivative_legendre`, `eval_legendre_gaussLegendreUnitNodes`,
    `dfrBasis_zero_gaussLegendre_eq`, `dfrBasis_last_gaussLegendre_eq`, `radau_dfr_residual`,
    `dfrLeftCorrVec_gaussLegendre_eq`, `dfrRightCorrVec_gaussLegendre_eq`,
    `dfrInteriorDiffMatrix_gaussLegendre_eq`, `dfrContinuousFluxPoly_deriv_eq_fr`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2207_02954

/-! ### 1. Extended DFR Nodes and GLL Impossibility -/

section DfrNodes

/-- Extended `(N + 3)`-point DFR node tuple on `[0, 1]` obtained by prepending `0` and appending
`1` to interior nodes `ξ : Fin (N + 1) → ℝ`. -/
def dfrNodes {N : ℕ} (ξ : Fin (N + 1) → ℝ) (j : Fin (N + 3)) : ℝ :=
  if hj0 : j.val = 0 then 0
  else if hjl : j.val = N + 2 then 1
  else ξ ⟨j.val - 1, by omega⟩

theorem dfrNodes_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    dfrNodes ξ = fun j : Fin (N + 3) ↦
      if hj0 : j.val = 0 then 0
      else if hjl : j.val = N + 2 then 1
      else ξ ⟨j.val - 1, by omega⟩ := rfl

theorem dfrNodes_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (j : Fin (N + 3)) :
    dfrNodes ξ j =
      if hj0 : j.val = 0 then 0
      else if hjl : j.val = N + 2 then 1
      else ξ ⟨j.val - 1, by omega⟩ := rfl

@[simp, grind =]
theorem dfrNodes_zero {N : ℕ} (ξ : Fin (N + 1) → ℝ) : dfrNodes ξ 0 = 0 := by
  simp [dfrNodes_apply]

@[simp, grind =]
theorem dfrNodes_last {N : ℕ} (ξ : Fin (N + 1) → ℝ) : dfrNodes ξ (Fin.last (N + 2)) = 1 := by
  simp [dfrNodes_apply]

@[simp, grind =]
theorem dfrNodes_castSucc_succ {N : ℕ} (ξ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    dfrNodes ξ i.castSucc.succ = ξ i := by
  have h1 : i.castSucc.succ.val ≠ 0 := by simp
  have h2 : i.castSucc.succ.val ≠ N + 2 := by simp; omega
  simp only [dfrNodes_apply, h1, h2, ↓reduceDIte]
  rfl

theorem dfrNodes_succ_castSucc {N : ℕ} (ξ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    dfrNodes ξ i.succ.castSucc = ξ i := by
  rw [Fin.castSucc_succ, dfrNodes_castSucc_succ]

/-- Extended DFR nodes stay in `[0, 1]` whenever all interior nodes `ξ i` lie in `[0, 1]`. -/
theorem dfrNodes_mem_Icc {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : ∀ i : Fin (N + 1), ξ i ∈ Set.Icc (0 : ℝ) 1) (j : Fin (N + 3)) :
    dfrNodes ξ j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [dfrNodes_apply]
  split_ifs
  · exact Set.left_mem_Icc.mpr zero_le_one
  · exact Set.right_mem_Icc.mpr zero_le_one
  · exact hξ _

/-- Extended DFR nodes are strictly increasing whenever the interior nodes `ξ` are strictly
increasing in `(0, 1)`. -/
theorem strictMono_dfrNodes {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hmono : StrictMono ξ)
    (hIoo : ∀ i : Fin (N + 1), ξ i ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMono (dfrNodes ξ) := by
  intro j k hjk
  simp only [dfrNodes_apply]
  split_ifs with hj0 hjl hk0 hkl
  · omega
  · exact zero_lt_one
  · exact (hIoo _).1
  · omega
  · omega
  · omega
  · omega
  · exact (hIoo _).2
  · exact hmono (by simp only [Fin.lt_def] at hjk ⊢; omega)

/-- Extended DFR nodes on `(N + 1)`-point Gauss–Legendre nodes are strictly increasing. -/
theorem strictMono_dfrNodes_gaussLegendre (N : ℕ) :
    StrictMono (dfrNodes (Quadrature.gaussLegendreUnitNodes N)) :=
  strictMono_dfrNodes (Quadrature.strictMono_gaussLegendreUnitNodes N)
    (Quadrature.gaussLegendreUnitNodes_mem_Ioo N)

/-- Extended DFR nodes on `(N + 1)`-point Gauss–Legendre nodes are pairwise distinct. -/
theorem injective_dfrNodes_gaussLegendre (N : ℕ) :
    Function.Injective (dfrNodes (Quadrature.gaussLegendreUnitNodes N)) :=
  (strictMono_dfrNodes_gaussLegendre N).injective

/-- Gauss–Lobatto–Legendre nodes cannot be used for DFR when `1 ≤ N`, since the boundary nodes
repeat (`ξ_{-1} = ξ_0 = 0` and `ξ_{N+1} = ξ_N = 1`) and `dfrNodes` fails injectivity. -/
theorem not_injective_dfrNodes_gaussLobatto {N : ℕ} (hN : 1 ≤ N) :
    ¬ Function.Injective (dfrNodes (Quadrature.gaussLobattoUnitNodes N)) := by
  intro hinj
  have heq : dfrNodes (Quadrature.gaussLobattoUnitNodes N) (Fin.last N).castSucc.succ =
      dfrNodes (Quadrature.gaussLobattoUnitNodes N) (Fin.last (N + 2)) := by
    rw [dfrNodes_castSucc_succ, dfrNodes_last, Quadrature.gaussLobattoUnitNodes_last hN]
  have hfin := hinj heq
  have hval := congrArg Fin.val hfin
  simp at hval

end DfrNodes

/-! ### 2. DFR Lagrange Basis, Continuous Flux Polynomial, and Operators -/

section DfrOperators

/-- Lagrange basis polynomial $\tilde\ell_j \in \mathbb{R}[X]$ on the extended DFR node set
`dfrNodes ξ`. -/
noncomputable def dfrBasis {N : ℕ} (ξ : Fin (N + 1) → ℝ) (j : Fin (N + 3)) : ℝ[X] :=
  Lagrange.basis Finset.univ (dfrNodes ξ) j

theorem dfrBasis_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    dfrBasis ξ = fun j ↦ Lagrange.basis Finset.univ (dfrNodes ξ) j := rfl

theorem dfrBasis_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (j : Fin (N + 3)) :
    dfrBasis ξ j = Lagrange.basis Finset.univ (dfrNodes ξ) j := rfl

@[simp, grind =]
theorem dfrBasis_eval_self {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective (dfrNodes ξ))
    (j : Fin (N + 3)) : (dfrBasis ξ j).eval (dfrNodes ξ j) = 1 := by
  rw [dfrBasis_apply]
  exact Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ j)

@[simp, grind =]
theorem dfrBasis_eval_of_ne {N : ℕ} (ξ : Fin (N + 1) → ℝ) {j k : Fin (N + 3)} (hjk : j ≠ k) :
    (dfrBasis ξ j).eval (dfrNodes ξ k) = 0 := by
  rw [dfrBasis_apply]
  exact Lagrange.eval_basis_of_ne hjk (Finset.mem_univ k)

/-- Each extended DFR Lagrange basis polynomial has degree `N + 2` when `dfrNodes ξ` is
injective. -/
theorem natDegree_dfrBasis {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective (dfrNodes ξ))
    (j : Fin (N + 3)) : (dfrBasis ξ j).natDegree = N + 2 := by
  rw [dfrBasis_apply]
  have hd := Lagrange.natDegree_basis hξ.injOn (Finset.mem_univ j)
  simp only [Finset.card_univ, Fintype.card_fin] at hd
  exact hd.trans (by omega)

/-- The extended DFR Lagrange basis polynomials form a partition of unity when `dfrNodes ξ` is
injective. -/
theorem sum_dfrBasis {N : ℕ} {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective (dfrNodes ξ)) :
    ∑ j : Fin (N + 3), dfrBasis ξ j = 1 := by
  simp_rw [dfrBasis_apply]
  exact Lagrange.sum_basis hξ.injOn Finset.univ_nonempty

/-- Continuous DFR flux polynomial of degree at most `N + 2`:
$F_h(\xi) = F_L \tilde\ell_{-1}(\xi) + \sum_{j=0}^N F_j \tilde\ell_j(\xi) +
F_R \tilde\ell_{N+1}(\xi)$. -/
noncomputable def dfrContinuousFluxPoly {N : ℕ} (ξ : Fin (N + 1) → ℝ) (fL fR : ℝ)
    (F : Fin (N + 1) → ℝ) : ℝ[X] :=
  Polynomial.C fL * dfrBasis ξ 0 +
    (∑ j : Fin (N + 1), Polynomial.C (F j) * dfrBasis ξ j.castSucc.succ) +
    Polynomial.C fR * dfrBasis ξ (Fin.last (N + 2))

theorem dfrContinuousFluxPoly_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (fL fR : ℝ)
    (F : Fin (N + 1) → ℝ) :
    dfrContinuousFluxPoly ξ fL fR F =
      Polynomial.C fL * dfrBasis ξ 0 +
        (∑ j : Fin (N + 1), Polynomial.C (F j) * dfrBasis ξ j.castSucc.succ) +
        Polynomial.C fR * dfrBasis ξ (Fin.last (N + 2)) := rfl

@[simp, grind =]
theorem dfrContinuousFluxPoly_eval {N : ℕ} (ξ : Fin (N + 1) → ℝ) (fL fR : ℝ)
    (F : Fin (N + 1) → ℝ) (t : ℝ) :
    (dfrContinuousFluxPoly ξ fL fR F).eval t =
      fL * (dfrBasis ξ 0).eval t +
        (∑ j : Fin (N + 1), F j * (dfrBasis ξ j.castSucc.succ).eval t) +
        fR * (dfrBasis ξ (Fin.last (N + 2))).eval t := by
  simp only [dfrContinuousFluxPoly_def, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_finsetSum]

/-- Continuous DFR flux reconstruction attains the left boundary flux `fL` at `0`. -/
theorem dfrContinuousFluxPoly_eval_zero {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective (dfrNodes ξ)) (fL fR : ℝ) (F : Fin (N + 1) → ℝ) :
    (dfrContinuousFluxPoly ξ fL fR F).eval 0 = fL := by
  have h0 : (0 : ℝ) = dfrNodes ξ 0 := (dfrNodes_zero ξ).symm
  rw [h0, dfrContinuousFluxPoly_eval, dfrBasis_eval_self hξ 0,
    dfrBasis_eval_of_ne ξ (Fin.ne_of_val_ne (by simp)), mul_one, mul_zero, add_zero]
  have hsum : ∑ j : Fin (N + 1), F j * (dfrBasis ξ j.castSucc.succ).eval (dfrNodes ξ 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [dfrBasis_eval_of_ne ξ (Fin.ne_of_val_ne (by simp)), mul_zero]
  rw [hsum, add_zero]

/-- Continuous DFR flux reconstruction attains the right boundary flux `fR` at `1`. -/
theorem dfrContinuousFluxPoly_eval_one {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective (dfrNodes ξ)) (fL fR : ℝ) (F : Fin (N + 1) → ℝ) :
    (dfrContinuousFluxPoly ξ fL fR F).eval 1 = fR := by
  have h1 : (1 : ℝ) = dfrNodes ξ (Fin.last (N + 2)) := (dfrNodes_last ξ).symm
  rw [h1, dfrContinuousFluxPoly_eval, dfrBasis_eval_self hξ (Fin.last (N + 2)),
    dfrBasis_eval_of_ne ξ (Fin.ne_of_val_ne (by simp)), mul_zero, zero_add, mul_one]
  have hsum : ∑ j : Fin (N + 1),
      F j * (dfrBasis ξ j.castSucc.succ).eval (dfrNodes ξ (Fin.last (N + 2))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [dfrBasis_eval_of_ne ξ (Fin.ne_of_val_ne (by simp; omega)), mul_zero]
  rw [hsum, zero_add]

/-- Continuous DFR flux reconstruction interpolates the nodal flux `F i` at each interior
solution point `ξ i`. -/
theorem dfrContinuousFluxPoly_eval_node {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective (dfrNodes ξ)) (fL fR : ℝ) (F : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) :
    (dfrContinuousFluxPoly ξ fL fR F).eval (ξ i) = F i := by
  have hi : ξ i = dfrNodes ξ i.castSucc.succ := (dfrNodes_castSucc_succ ξ i).symm
  rw [hi, dfrContinuousFluxPoly_eval,
    dfrBasis_eval_of_ne ξ (Fin.ne_of_val_ne (by simp)),
    dfrBasis_eval_of_ne ξ (Fin.ne_of_val_ne (by simp; omega)),
    mul_zero, zero_add, mul_zero, add_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    dfrBasis_eval_self hξ i.castSucc.succ, mul_one]
  have hsum : ∑ j ∈ Finset.univ.erase i,
      F j * (dfrBasis ξ j.castSucc.succ).eval (dfrNodes ξ i.castSucc.succ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hij : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [dfrBasis_eval_of_ne ξ (Fin.ne_of_val_ne (by simp [Fin.ext_iff] at hij ⊢; omega)),
        mul_zero]
  rw [hsum, add_zero]

/-- The continuous DFR flux polynomial has degree at most `N + 2`. -/
theorem natDegree_dfrContinuousFluxPoly_le {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective (dfrNodes ξ)) (fL fR : ℝ) (F : Fin (N + 1) → ℝ) :
    (dfrContinuousFluxPoly ξ fL fR F).natDegree ≤ N + 2 := by
  rw [dfrContinuousFluxPoly_def]
  have h0 : (Polynomial.C fL * dfrBasis ξ 0).natDegree ≤ N + 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_dfrBasis hξ 0).le
  have hm : (∑ j : Fin (N + 1), Polynomial.C (F j) * dfrBasis ξ j.castSucc.succ).natDegree ≤
      N + 2 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_dfrBasis hξ j.castSucc.succ).le
  have h1 : (Polynomial.C fR * dfrBasis ξ (Fin.last (N + 2))).natDegree ≤ N + 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_dfrBasis hξ (Fin.last (N + 2))).le
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le h0 hm)) h1)

/-- Any polynomial of degree at most `N + 2` is reproduced by `dfrContinuousFluxPoly` from its
boundary values `p.eval 0`, `p.eval 1` and interior nodal samples `p.eval (ξ j)`. -/
theorem eq_dfrContinuousFluxPoly_of_natDegree_le {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective (dfrNodes ξ)) {p : ℝ[X]} (hp : p.natDegree ≤ N + 2) :
    p = dfrContinuousFluxPoly ξ (p.eval 0) (p.eval 1) (fun j ↦ p.eval (ξ j)) := by
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hξ.injOn ?_ ?_ ?_
  · rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  · rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (natDegree_dfrContinuousFluxPoly_le hξ _ _ _)))
  · intro j _
    by_cases hj0 : j.val = 0
    · have hj : j = 0 := Fin.ext hj0
      rw [hj, dfrNodes_zero, dfrContinuousFluxPoly_eval_zero hξ]
    · by_cases hjl : j.val = N + 2
      · have hj : j = Fin.last (N + 2) := Fin.ext hjl
        rw [hj, dfrNodes_last, dfrContinuousFluxPoly_eval_one hξ]
      · let i : Fin (N + 1) := ⟨j.val - 1, by omega⟩
        have hj : j = i.castSucc.succ := Fin.ext (by simp [i]; omega)
        rw [hj, dfrNodes_castSucc_succ, dfrContinuousFluxPoly_eval_node hξ]

/-- Rectangular DFR differentiation matrix $\tilde{\mathbf{D}} \in \mathbb{R}^{(N+1)\times(N+3)}$
with entries $\tilde D_{ij} = \tilde\ell_j'(\xi_i)$. -/
noncomputable def dfrDiffMatrix {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 3)) ℝ :=
  Matrix.of fun i j ↦ (dfrBasis ξ j).derivative.eval (ξ i)

theorem dfrDiffMatrix_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    dfrDiffMatrix ξ = Matrix.of fun i j ↦ (dfrBasis ξ j).derivative.eval (ξ i) := rfl

@[simp, grind =]
theorem dfrDiffMatrix_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (j : Fin (N + 3)) :
    dfrDiffMatrix ξ i j = (dfrBasis ξ j).derivative.eval (ξ i) := rfl

/-- Left DFR boundary correction vector $\mathbf{b}_L = \tilde{\mathbf{D}}(:, -1)$ (column `0`). -/
noncomputable def dfrLeftCorrVec {N : ℕ} (ξ : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun i ↦ dfrDiffMatrix ξ i 0

theorem dfrLeftCorrVec_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    dfrLeftCorrVec ξ = fun i ↦ dfrDiffMatrix ξ i 0 := rfl

theorem dfrLeftCorrVec_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    dfrLeftCorrVec ξ i = dfrDiffMatrix ξ i 0 := rfl

@[simp, grind =]
theorem dfrLeftCorrVec_eq_deriv {N : ℕ} (ξ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    dfrLeftCorrVec ξ i = (dfrBasis ξ 0).derivative.eval (ξ i) := rfl

/-- Right DFR boundary correction vector $\mathbf{b}_R = \tilde{\mathbf{D}}(:, N + 1)$
(column `Fin.last (N + 2)`). -/
noncomputable def dfrRightCorrVec {N : ℕ} (ξ : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun i ↦ dfrDiffMatrix ξ i (Fin.last (N + 2))

theorem dfrRightCorrVec_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    dfrRightCorrVec ξ = fun i ↦ dfrDiffMatrix ξ i (Fin.last (N + 2)) := rfl

theorem dfrRightCorrVec_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    dfrRightCorrVec ξ i = dfrDiffMatrix ξ i (Fin.last (N + 2)) := rfl

@[simp, grind =]
theorem dfrRightCorrVec_eq_deriv {N : ℕ} (ξ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    dfrRightCorrVec ξ i = (dfrBasis ξ (Fin.last (N + 2))).derivative.eval (ξ i) := rfl

/-- Interior `(N + 1) × (N + 1)` DFR differentiation matrix
$\mathbf{D}_1^{\mathrm{DFR}} = \tilde{\mathbf{D}}(0:N, 0:N)$. -/
noncomputable def dfrInteriorDiffMatrix {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ dfrDiffMatrix ξ i j.castSucc.succ

theorem dfrInteriorDiffMatrix_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) :
    dfrInteriorDiffMatrix ξ = Matrix.of fun i j ↦ dfrDiffMatrix ξ i j.castSucc.succ := rfl

theorem dfrInteriorDiffMatrix_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    dfrInteriorDiffMatrix ξ i j = dfrDiffMatrix ξ i j.castSucc.succ := rfl

@[simp, grind =]
theorem dfrInteriorDiffMatrix_eq_deriv {N : ℕ} (ξ : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    dfrInteriorDiffMatrix ξ i j = (dfrBasis ξ j.castSucc.succ).derivative.eval (ξ i) := rfl

/-- **DFR flux-derivative operator identity**:
$\partial_\xi F_h(\xi_i) = (F_L \mathbf{b}_L + \mathbf{D}_1^{\mathrm{DFR}} \mathbf{F} +
F_R \mathbf{b}_R)_i$. -/
theorem dfrContinuousFluxPoly_deriv_eq {N : ℕ} (ξ : Fin (N + 1) → ℝ) (fL fR : ℝ)
    (F : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (dfrContinuousFluxPoly ξ fL fR F).derivative.eval (ξ i) =
      (fL • dfrLeftCorrVec ξ + dfrInteriorDiffMatrix ξ *ᵥ F + fR • dfrRightCorrVec ξ) i := by
  rw [dfrContinuousFluxPoly_def, Polynomial.derivative_add, Polynomial.derivative_add,
    Polynomial.derivative_C_mul, Polynomial.derivative_sum, Polynomial.derivative_C_mul]
  simp only [Polynomial.derivative_C_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_finsetSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, dfrLeftCorrVec_eq_deriv, dfrRightCorrVec_eq_deriv,
    dfrInteriorDiffMatrix_eq_deriv]
  have hsum : (∑ x : Fin (N + 1), F x * (dfrBasis ξ x.castSucc.succ).derivative.eval (ξ i)) =
      ∑ x : Fin (N + 1), (dfrBasis ξ x.castSucc.succ).derivative.eval (ξ i) * F x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hsum]

/-- Analytic `deriv` counterpart of `dfrContinuousFluxPoly_deriv_eq` at interior solution points. -/
theorem deriv_dfrContinuousFluxPoly_eq {N : ℕ} (ξ : Fin (N + 1) → ℝ) (fL fR : ℝ)
    (F : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    deriv (fun t ↦ (dfrContinuousFluxPoly ξ fL fR F).eval t) (ξ i) =
      (fL • dfrLeftCorrVec ξ + dfrInteriorDiffMatrix ξ *ᵥ F + fR • dfrRightCorrVec ξ) i := by
  rw [((dfrContinuousFluxPoly ξ fL fR F).hasDerivAt (ξ i)).deriv,
    dfrContinuousFluxPoly_deriv_eq]

/-- General DFR–Lagrange matrix relation for any `ξ` whose extended nodes `dfrNodes ξ` are
injective:
$\mathbf{D}_1^{\mathrm{DFR}} = \mathbf{D} - \mathbf{b}_L^{\mathrm{DFR}} \mathbf{V}_L^\top -
\mathbf{b}_R^{\mathrm{DFR}} \mathbf{V}_R^\top$. -/
theorem dfrInteriorDiffMatrix_eq_derivMatrix_sub {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective (dfrNodes ξ)) :
    dfrInteriorDiffMatrix ξ =
      Lagrange.derivMatrix ξ -
        Matrix.vecMulVec (dfrLeftCorrVec ξ) (vandermondeLeft ξ) -
        Matrix.vecMulVec (dfrRightCorrVec ξ) (vandermondeRight ξ) := by
  have hξ_inj : Function.Injective ξ := fun i j hij ↦ by
    have h := hξ (by simpa [dfrNodes_castSucc_succ] using hij :
      dfrNodes ξ i.castSucc.succ = dfrNodes ξ j.castSucc.succ)
    exact Fin.ext (by simpa [Fin.ext_iff] using h)
  ext i k
  set p : ℝ[X] := Lagrange.basis Finset.univ ξ k
  have hp_deg : p.natDegree ≤ N + 2 := by
    have hd := Lagrange.natDegree_basis hξ_inj.injOn (Finset.mem_univ k)
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd
    exact hd.le.trans (by omega)
  have hp_eq := eq_dfrContinuousFluxPoly_of_natDegree_le hξ hp_deg
  have hderiv := congrArg (fun q : ℝ[X] ↦ q.derivative.eval (ξ i)) hp_eq
  rw [dfrContinuousFluxPoly_deriv_eq] at hderiv
  change Lagrange.derivMatrix ξ i k =
    (p.eval 0 • dfrLeftCorrVec ξ + dfrInteriorDiffMatrix ξ *ᵥ (fun j ↦ p.eval (ξ j)) +
      p.eval 1 • dfrRightCorrVec ξ) i at hderiv
  have hp0 : p.eval 0 = vandermondeLeft ξ k := rfl
  have hp1 : p.eval 1 = vandermondeRight ξ k := rfl
  have hmul : (dfrInteriorDiffMatrix ξ *ᵥ (fun j ↦ p.eval (ξ j))) i =
      dfrInteriorDiffMatrix ξ i k := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Lagrange.eval_basis_self hξ_inj.injOn (Finset.mem_univ k), mul_one]
    have hzero : ∑ j ∈ Finset.univ.erase k,
        dfrInteriorDiffMatrix ξ i j * p.eval (ξ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hj).1.symm (Finset.mem_univ j),
          mul_zero]
    rw [hzero, add_zero]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmul, hp0, hp1] at hderiv
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
  linarith

end DfrOperators

/-! ### 3. Legendre Derivative Recurrences and Appendix C FR=DFR Equivalence -/

section LegendreRecurrences

private lemma coeff_shiftedLegendre_recurrence_step (n k : ℕ) :
    (2 * (k : ℤ) + 1 - n) * (Polynomial.shiftedLegendre (n + 1)).coeff (k + 1) +
      2 * ((n : ℤ) + 1 - k) * (Polynomial.shiftedLegendre (n + 1)).coeff k +
      ((n : ℤ) + 1) * (Polynomial.shiftedLegendre n).coeff (k + 1) = 0 := by
  rcases lt_or_ge n k with hnk | hkn
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hnk) with hkeq | hkgt
    · have c1 : (n + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have c3 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [Polynomial.coeff_shiftedLegendre, Polynomial.coeff_shiftedLegendre,
        Polynomial.coeff_shiftedLegendre, c1, c3]
      subst hkeq
      push_cast
      ring
    · have c1 : (n + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have c2 : (n + 1).choose k = 0 := Nat.choose_eq_zero_of_lt hkgt
      have c3 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [Polynomial.coeff_shiftedLegendre, Polynomial.coeff_shiftedLegendre,
        Polynomial.coeff_shiftedLegendre, c1, c2, c3]
      simp
  · rw [Polynomial.coeff_shiftedLegendre, Polynomial.coeff_shiftedLegendre,
      Polynomial.coeff_shiftedLegendre]
    have h1a : (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k :=
      (Nat.add_one_mul_choose_eq n k).symm
    have h1b : (n + k + 2).choose (n + 1) * (n + 1) =
        (n + k + 2) * (n + k + 1).choose n := by
      simpa [add_assoc] using (Nat.add_one_mul_choose_eq (n + k + 1) n).symm
    have h2a : (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k :=
      (Nat.choose_mul_succ_eq n k).symm.trans (Nat.mul_comm _ _)
    have h2b : (n + k + 1).choose (n + 1) * (n + 1) =
        (n + k + 1).choose n * (k + 1) := by
      simpa [show n + k + 1 - n = k + 1 by omega] using
        Nat.choose_succ_right_eq (n + k + 1) n
    have h3a : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
      Nat.choose_succ_right_eq n k
    set B : ℕ := n.choose k * (n + k + 1).choose n
    have hb1 : (k + 1) * (n + 1) * ((n + 1).choose (k + 1) * (n + k + 2).choose (n + 1)) =
        (n + 1) * (n + k + 2) * B := by
      calc
        (k + 1) * (n + 1) * ((n + 1).choose (k + 1) * (n + k + 2).choose (n + 1))
            = ((n + 1).choose (k + 1) * (k + 1)) * ((n + k + 2).choose (n + 1) * (n + 1)) := by
              ring
        _ = ((n + 1) * n.choose k) * ((n + k + 2) * (n + k + 1).choose n) := by rw [h1a, h1b]
        _ = (n + 1) * (n + k + 2) * B := by dsimp [B]; ring
    have hb2 : (k + 1) * (n + 1) *
          ((n + 1 - k) * ((n + 1).choose k * (n + k + 1).choose (n + 1))) =
        (n + 1) * (k + 1) ^ 2 * B := by
      calc
        (k + 1) * (n + 1) * ((n + 1 - k) * ((n + 1).choose k * (n + k + 1).choose (n + 1)))
            = (k + 1) * ((n + 1).choose k * (n + 1 - k)) *
                ((n + k + 1).choose (n + 1) * (n + 1)) := by ring
        _ = (k + 1) * ((n + 1) * n.choose k) * ((n + k + 1).choose n * (k + 1)) := by
              rw [h2a, h2b]
        _ = (n + 1) * (k + 1) ^ 2 * B := by dsimp [B]; ring
    have hb3 : (k + 1) * (n + 1) * ((n + 1) * (n.choose (k + 1) * (n + k + 1).choose n)) =
        (n + 1) ^ 2 * (n - k) * B := by
      calc
        (k + 1) * (n + 1) * ((n + 1) * (n.choose (k + 1) * (n + k + 1).choose n))
            = (n + 1) ^ 2 * ((n.choose (k + 1) * (k + 1)) * (n + k + 1).choose n) := by ring
        _ = (n + 1) ^ 2 * (n.choose k * (n - k) * (n + k + 1).choose n) := by rw [h3a]
        _ = (n + 1) ^ 2 * (n - k) * B := by dsimp [B]; ring
    have hz1 := congr_arg (Nat.cast : ℕ → ℤ) hb1
    have hz2 := congr_arg (Nat.cast : ℕ → ℤ) hb2
    have hz3 := congr_arg (Nat.cast : ℕ → ℤ) hb3
    push_cast [hkn, Nat.le_succ_of_le hkn] at hz1 hz2 hz3
    have hmul : ((k : ℤ) + 1) * ((n : ℤ) + 1) *
        ((2 * (k : ℤ) + 1 - n) * ((-1 : ℤ) ^ (k + 1) * ↑((n + 1).choose (k + 1)) *
            ↑((n + 1 + (k + 1)).choose (n + 1))) +
          2 * ((n : ℤ) + 1 - k) * ((-1 : ℤ) ^ k * ↑((n + 1).choose k) *
            ↑((n + 1 + k).choose (n + 1))) +
          ((n : ℤ) + 1) * ((-1 : ℤ) ^ (k + 1) * ↑(n.choose (k + 1)) *
            ↑((n + (k + 1)).choose n))) = 0 := by
      have hid1 : n + 1 + (k + 1) = n + k + 2 := by omega
      have hid2 : n + 1 + k = n + k + 1 := by omega
      have hid3 : n + (k + 1) = n + k + 1 := by omega
      rw [hid1, hid2, hid3]
      have hpow : (-1 : ℤ) ^ k = -(-1 : ℤ) ^ (k + 1) := by rw [pow_succ, mul_neg_one, neg_neg]
      rw [hpow]
      linear_combination (2 * (k : ℤ) + 1 - n) * (-1 : ℤ) ^ (k + 1) * hz1 -
        2 * (-1 : ℤ) ^ (k + 1) * hz2 + (-1 : ℤ) ^ (k + 1) * hz3
    have hne : ((k : ℤ) + 1) * ((n : ℤ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hmul).resolve_left hne

private theorem shiftedLegendre_recurrence (n : ℕ) :
    2 * (Polynomial.X - Polynomial.X ^ 2) * (Polynomial.shiftedLegendre (n + 1)).derivative +
      Polynomial.C ((n : ℤ) + 1) *
        (Polynomial.shiftedLegendre n -
          (1 - 2 * Polynomial.X) * Polynomial.shiftedLegendre (n + 1)) = 0 := by
  ext m
  have hX (q : ℤ[X]) (r : ℕ) : (Polynomial.X * q).coeff r =
      if 1 ≤ r then q.coeff (r - 1) else 0 := by
    rw [← pow_one (Polynomial.X : ℤ[X]), Polynomial.coeff_X_pow_mul']
  rcases m with _ | k
  · simp only [sub_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_zero, Polynomial.coeff_C_mul, Polynomial.coeff_ofNat_mul, hX,
      Polynomial.coeff_X_pow_mul']
    norm_num [Polynomial.coeff_shiftedLegendre]
  · have hstep := coeff_shiftedLegendre_recurrence_step n k
    simp only [sub_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_zero, Polynomial.coeff_C_mul, Polynomial.coeff_ofNat_mul, hX,
      Polynomial.coeff_X_pow_mul']
    rcases k with _ | k
    · simp only [zero_add, le_refl, ↓reduceIte, Nat.sub_self, show ¬2 ≤ 1 by omega,
        Polynomial.coeff_derivative]
      push_cast at hstep ⊢
      linear_combination hstep
    · simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ↓reduceIte,
        show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
        Polynomial.coeff_derivative]
      push_cast at hstep ⊢
      linear_combination hstep

/-- Legendre derivative recurrence for `N + 1`:
$(1 - X^2) P_{N+1}' = (N + 1)(P_N - X P_{N+1})$. -/
theorem one_sub_X_sq_mul_derivative_legendre_succ (N : ℕ) :
    (1 - Polynomial.X ^ 2) * (Polynomial.legendre (N + 1)).derivative =
      Polynomial.C ((N : ℝ) + 1) *
        (Polynomial.legendre N - Polynomial.X * Polynomial.legendre (N + 1)) := by
  set q : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  have hq : q.derivative = Polynomial.C (-1 / 2 : ℝ) := by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, mul_neg_one, ← Polynomial.C_neg, neg_div]
  have hd1 : (Polynomial.legendre (N + 1)).derivative =
      Polynomial.C (-1 / 2 : ℝ) *
        ((Polynomial.shiftedLegendre (N + 1)).map (algebraMap ℤ ℝ)).derivative.comp q := by
    rw [Polynomial.legendre_def, Polynomial.derivative_comp, hq]
  apply Polynomial.funext
  intro t
  have hqt : q.eval t = (1 - t) / 2 := by
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    ring
  have heval1 : Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre (N + 1)).derivative =
      -2 * (Polynomial.legendre (N + 1)).derivative.eval t := by
    have h := congr_arg (Polynomial.eval t) hd1
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hqt,
      Polynomial.derivative_map, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at h
    linarith [h]
  have hrec := congr_arg (Polynomial.aeval ((1 - t) / 2)) (shiftedLegendre_recurrence N)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_natCast,
    Polynomial.aeval_X, map_zero] at hrec
  rw [← Polynomial.legendre_eval N t, ← Polynomial.legendre_eval (N + 1) t, heval1] at hrec
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C]
  linear_combination -hrec

/-- Radau–DFR derivative residual polynomial identity on `[-1, 1]`:
$P_N' - P_{N+1} - X P_{N+1}' = -(N + 2) P_{N+1}$. -/
theorem radau_dfr_residual (N : ℕ) :
    (Polynomial.legendre N).derivative - Polynomial.legendre (N + 1) -
        Polynomial.X * (Polynomial.legendre (N + 1)).derivative =
      -Polynomial.C ((N : ℝ) + 2) * Polynomial.legendre (N + 1) := by
  have hd := congrArg Polynomial.derivative (one_sub_X_sq_mul_derivative_legendre_succ N)
  have hode := Polynomial.legendre_ode (N + 1)
  have hL : ((1 - Polynomial.X ^ 2) * (Polynomial.legendre (N + 1)).derivative).derivative =
      -Polynomial.C (2 : ℝ) * Polynomial.X * (Polynomial.legendre (N + 1)).derivative +
        (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] (Polynomial.legendre (N + 1)) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X_sq, zero_sub, Function.iterate_succ_apply', Function.iterate_one]
    simp only [Polynomial.C_ofNat]
    ring
  have hR : (Polynomial.C ((N : ℝ) + 1) *
        (Polynomial.legendre N - Polynomial.X * Polynomial.legendre (N + 1))).derivative =
      Polynomial.C ((N : ℝ) + 1) *
        ((Polynomial.legendre N).derivative - Polynomial.legendre (N + 1) -
          Polynomial.X * (Polynomial.legendre (N + 1)).derivative) := by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul]
    ring
  rw [hL, hR] at hd
  have hode_sub : -Polynomial.C (2 : ℝ) * Polynomial.X * (Polynomial.legendre (N + 1)).derivative +
        (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] (Polynomial.legendre (N + 1)) =
      -Polynomial.C (((N : ℝ) + 1) * ((N : ℝ) + 2)) * Polynomial.legendre (N + 1) := by
    push_cast at hode
    rw [show ((N : ℝ) + 1) * ((N : ℝ) + 1 + 1) = ((N : ℝ) + 1) * ((N : ℝ) + 2) by ring] at hode
    linear_combination hode
  rw [hode_sub] at hd
  have hc : Polynomial.C ((N : ℝ) + 1) ≠ 0 := by
    exact Polynomial.C_ne_zero.mpr (by positivity)
  refine mul_left_cancel₀ hc ?_
  rw [← hd]
  simp only [Polynomial.C_mul]
  ring

/-- Legendre derivative recurrence for `N`:
$(1 - X^2) P_N' = (N + 1)(X P_N - P_{N+1})$. -/
theorem one_sub_X_sq_mul_derivative_legendre (N : ℕ) :
    (1 - Polynomial.X ^ 2) * (Polynomial.legendre N).derivative =
      Polynomial.C ((N : ℝ) + 1) *
        (Polynomial.X * Polynomial.legendre N - Polynomial.legendre (N + 1)) := by
  have hres := congrArg (fun q : ℝ[X] ↦ (1 - Polynomial.X ^ 2) * q) (radau_dfr_residual N)
  have hsucc := one_sub_X_sq_mul_derivative_legendre_succ N
  have hlhs : (1 - Polynomial.X ^ 2) *
        ((Polynomial.legendre N).derivative - Polynomial.legendre (N + 1) -
          Polynomial.X * (Polynomial.legendre (N + 1)).derivative) =
      (1 - Polynomial.X ^ 2) * (Polynomial.legendre N).derivative -
        (1 - Polynomial.X ^ 2) * Polynomial.legendre (N + 1) -
        Polynomial.X * ((1 - Polynomial.X ^ 2) * (Polynomial.legendre (N + 1)).derivative) := by
    ring
  rw [hlhs, hsucc] at hres
  have hC1 : Polynomial.C ((N : ℝ) + 1) = Polynomial.C (N : ℝ) + 1 := by
    rw [Polynomial.C_add, map_one]
  have hC2 : Polynomial.C ((N : ℝ) + 2) = Polynomial.C (N : ℝ) + 2 := by
    rw [Polynomial.C_add, Polynomial.C_ofNat]
  rw [hC1] at hres ⊢
  rw [hC2] at hres
  linear_combination hres

/-- Every `(N + 1)`-point Gauss–Legendre node `ξ_i` on `[0, 1]` maps to a root of
`Polynomial.legendre (N + 1)` under `ξ ↦ 2 * ξ - 1`. -/
theorem eval_legendre_gaussLegendreUnitNodes (N : ℕ) (i : Fin (N + 1)) :
    (Polynomial.legendre (N + 1)).eval (2 * Quadrature.gaussLegendreUnitNodes N i - 1) = 0 := by
  rw [Polynomial.legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two]
  have harg : (2 * Quadrature.gaussLegendreUnitNodes N i - 1 + 1) / 2 =
      Quadrature.gaussLegendreUnitNodes N i := by ring
  rw [harg, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hroot := Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes N i
  rw [Quadrature.shiftedLegendreReal_def] at hroot
  change (-1 : ℝ) ^ (N + 1) *
      ((Polynomial.shiftedLegendre (N + 1)).map (Int.castRingHom ℝ)).eval
        (Quadrature.gaussLegendreUnitNodes N i) = 0
  rw [hroot, mul_zero]

private lemma degree_legendre_comp_affine (k : ℕ) :
    ((Polynomial.legendre k).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)).natDegree = k := by
  have hlin : (Polynomial.C (2 : ℝ) * Polynomial.X - 1).natDegree = 1 := by
    rw [show Polynomial.C (2 : ℝ) * Polynomial.X - 1 =
        Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C (-1 : ℝ) by simp; ring]
    exact Polynomial.natDegree_linear (by norm_num)
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_legendre, hlin, mul_one]

/-- Explicit closed form for the left DFR boundary Lagrange basis polynomial on `(N + 1)`-point
Gauss–Legendre nodes: $\tilde\ell_{-1}(\xi) = (-1)^N (\xi - 1) L_{N+1}(2\xi - 1)$. -/
theorem dfrBasis_zero_gaussLegendre_eq (N : ℕ) :
    dfrBasis (Quadrature.gaussLegendreUnitNodes N) 0 =
      Polynomial.C ((-1 : ℝ) ^ N) * (Polynomial.X - 1) *
        (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) := by
  let p : ℝ[X] :=
    Polynomial.C ((-1 : ℝ) ^ N) * (Polynomial.X - 1) *
      (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)
  have hp_deg : p.natDegree ≤ N + 2 := by
    have h1 : (Polynomial.C ((-1 : ℝ) ^ N) * (Polynomial.X - 1)).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (by simp))
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [degree_legendre_comp_affine (N + 1)]
    omega
  have hξ := injective_dfrNodes_gaussLegendre N
  have h0_deg : (dfrBasis (Quadrature.gaussLegendreUnitNodes N) 0).degree <
      (Finset.univ : Finset (Fin (N + 3))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (by rw [natDegree_dfrBasis hξ 0]; exact Nat.lt_succ_self (N + 2)))
  have hp_lt : p.degree < (Finset.univ : Finset (Fin (N + 3))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp_deg))
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hξ.injOn h0_deg hp_lt ?_
  intro j _
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    rw [hj, dfrBasis_eval_self hξ 0, dfrNodes_zero]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    rw [mul_zero, zero_sub, Polynomial.legendre_eval_neg_one]
    have hpow : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by
      rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
    symm
    calc (-1 : ℝ) ^ N * -1 * (-1 : ℝ) ^ (N + 1)
        = (-1 : ℝ) ^ N * (-1 : ℝ) ^ N := by rw [pow_succ]; ring
      _ = 1 := hpow
  · by_cases hjl : j.val = N + 2
    · have hj : j = Fin.last (N + 2) := Fin.ext hjl
      rw [hj, dfrBasis_eval_of_ne _ (Fin.ne_of_val_ne (by simp)), dfrNodes_last]
      simp
    · let i : Fin (N + 1) := ⟨j.val - 1, by omega⟩
      have hj : j = i.castSucc.succ := Fin.ext (by simp [i]; omega)
      rw [hj, dfrBasis_eval_of_ne _ (Fin.ne_of_val_ne (by simp)), dfrNodes_castSucc_succ]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_comp]
      rw [eval_legendre_gaussLegendreUnitNodes N i, mul_zero]

/-- Explicit closed form for the right DFR boundary Lagrange basis polynomial on `(N + 1)`-point
Gauss–Legendre nodes: $\tilde\ell_{N+1}(\xi) = \xi L_{N+1}(2\xi - 1)$. -/
theorem dfrBasis_last_gaussLegendre_eq (N : ℕ) :
    dfrBasis (Quadrature.gaussLegendreUnitNodes N) (Fin.last (N + 2)) =
      Polynomial.X *
        (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) := by
  let p : ℝ[X] :=
    Polynomial.X * (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)
  have hp_deg : p.natDegree ≤ N + 2 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X, degree_legendre_comp_affine (N + 1)]
    omega
  have hξ := injective_dfrNodes_gaussLegendre N
  have hl_deg : (dfrBasis (Quadrature.gaussLegendreUnitNodes N) (Fin.last (N + 2))).degree <
      (Finset.univ : Finset (Fin (N + 3))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (by
        rw [natDegree_dfrBasis hξ (Fin.last (N + 2))]; exact Nat.lt_succ_self (N + 2)))
  have hp_lt : p.degree < (Finset.univ : Finset (Fin (N + 3))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp_deg))
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hξ.injOn hl_deg hp_lt ?_
  intro j _
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    rw [hj, dfrBasis_eval_of_ne _ (Fin.ne_of_val_ne (by simp)), dfrNodes_zero]
    simp
  · by_cases hjl : j.val = N + 2
    · have hj : j = Fin.last (N + 2) := Fin.ext hjl
      rw [hj, dfrBasis_eval_self hξ (Fin.last (N + 2)), dfrNodes_last]
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_one]
      rw [mul_one, show (2 : ℝ) - 1 = 1 by norm_num, Polynomial.legendre_eval_one, mul_one]
    · let i : Fin (N + 1) := ⟨j.val - 1, by omega⟩
      have hj : j = i.castSucc.succ := Fin.ext (by simp [i]; omega)
      rw [hj, dfrBasis_eval_of_ne _ (Fin.ne_of_val_ne (by simp; omega)), dfrNodes_castSucc_succ]
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_one]
      rw [eval_legendre_gaussLegendreUnitNodes N i, mul_zero]

/-- **Equivalence of left correction vectors ($\mathbf{b}_L^{\mathrm{DFR}} =
\mathbf{b}_L^{\mathrm{FR}}$)** on `(N + 1)`-point Gauss–Legendre nodes with Radau correction. -/
theorem dfrLeftCorrVec_gaussLegendre_eq (N : ℕ) :
    dfrLeftCorrVec (Quadrature.gaussLegendreUnitNodes N) =
      corrDerivVec (Quadrature.gaussLegendreUnitNodes N) (radauLeftPoly N) := by
  ext i
  rw [dfrLeftCorrVec_eq_deriv, corrDerivVec_apply, dfrBasis_zero_gaussLegendre_eq,
    radauLeftPoly_def]
  set q : ℝ[X] := Polynomial.C (2 : ℝ) * Polynomial.X - 1
  have hq_deriv : q.derivative = Polynomial.C (2 : ℝ) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X,
      Polynomial.derivative_one, mul_one, sub_zero]
  have hd_fr : (Polynomial.C ((-1 : ℝ) ^ N / 2) *
        ((Polynomial.legendre N).comp q - (Polynomial.legendre (N + 1)).comp q)).derivative =
      Polynomial.C ((-1 : ℝ) ^ N) *
        (((Polynomial.legendre N).derivative).comp q -
          ((Polynomial.legendre (N + 1)).derivative).comp q) := by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_comp,
      Polynomial.derivative_comp, hq_deriv]
    have hcoeff : Polynomial.C ((-1 : ℝ) ^ N / 2) * Polynomial.C (2 : ℝ) =
        Polynomial.C ((-1 : ℝ) ^ N) := by
      rw [← Polynomial.C_mul]; congr 1; ring
    rw [← hcoeff]
    ring
  have hd_dfr : (Polynomial.C ((-1 : ℝ) ^ N) * (Polynomial.X - 1) *
        (Polynomial.legendre (N + 1)).comp q).derivative =
      Polynomial.C ((-1 : ℝ) ^ N) *
        ((Polynomial.legendre (N + 1)).comp q +
          (Polynomial.C (2 : ℝ) * Polynomial.X - Polynomial.C (2 : ℝ)) *
            ((Polynomial.legendre (N + 1)).derivative).comp q) := by
    rw [mul_assoc, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one, sub_zero,
      one_mul, Polynomial.derivative_comp, hq_deriv]
    ring
  rw [hd_fr, hd_dfr]
  have hres := congrArg (fun r : ℝ[X] ↦ (r.comp q).eval (Quadrature.gaussLegendreUnitNodes N i))
    (radau_dfr_residual N)
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.neg_comp,
    Polynomial.C_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_C, Polynomial.eval_comp] at hres
  have hq_eval : q.eval (Quadrature.gaussLegendreUnitNodes N i) =
      2 * Quadrature.gaussLegendreUnitNodes N i - 1 := by
    simp [q]
  rw [hq_eval, eval_legendre_gaussLegendreUnitNodes N i, mul_zero] at hres
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp, hq_eval,
    eval_legendre_gaussLegendreUnitNodes N i, zero_add]
  linear_combination -((-1 : ℝ) ^ N * hres)

/-- **Equivalence of right correction vectors ($\mathbf{b}_R^{\mathrm{DFR}} =
\mathbf{b}_R^{\mathrm{FR}}$)** on `(N + 1)`-point Gauss–Legendre nodes with Radau correction. -/
theorem dfrRightCorrVec_gaussLegendre_eq (N : ℕ) :
    dfrRightCorrVec (Quadrature.gaussLegendreUnitNodes N) =
      corrDerivVec (Quadrature.gaussLegendreUnitNodes N) (radauRightPoly N) := by
  ext i
  rw [dfrRightCorrVec_eq_deriv, corrDerivVec_apply, dfrBasis_last_gaussLegendre_eq,
    radauRightPoly_def]
  set q : ℝ[X] := Polynomial.C (2 : ℝ) * Polynomial.X - 1
  have hq_deriv : q.derivative = Polynomial.C (2 : ℝ) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X,
      Polynomial.derivative_one, mul_one, sub_zero]
  have hd_fr : (Polynomial.C (1 / 2 : ℝ) *
        ((Polynomial.legendre N).comp q + (Polynomial.legendre (N + 1)).comp q)).derivative =
      ((Polynomial.legendre N).derivative).comp q +
        ((Polynomial.legendre (N + 1)).derivative).comp q := by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_add, Polynomial.derivative_comp,
      Polynomial.derivative_comp, hq_deriv]
    have hcoeff : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (2 : ℝ) = 1 := by
      rw [← Polynomial.C_mul]; norm_num
    have hmul : Polynomial.C (1 / 2 : ℝ) *
          (Polynomial.C (2 : ℝ) * ((Polynomial.legendre N).derivative).comp q +
            Polynomial.C (2 : ℝ) * ((Polynomial.legendre (N + 1)).derivative).comp q) =
        (Polynomial.C (1 / 2 : ℝ) * Polynomial.C (2 : ℝ)) *
          (((Polynomial.legendre N).derivative).comp q +
            ((Polynomial.legendre (N + 1)).derivative).comp q) := by
      ring
    rw [hmul, hcoeff, one_mul]
  have hd_dfr : (Polynomial.X * (Polynomial.legendre (N + 1)).comp q).derivative =
      (Polynomial.legendre (N + 1)).comp q +
        Polynomial.C (2 : ℝ) * Polynomial.X *
          ((Polynomial.legendre (N + 1)).derivative).comp q := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.derivative_comp,
      hq_deriv]
    ring
  rw [hd_fr, hd_dfr]
  have hres := congrArg (fun r : ℝ[X] ↦ (r.comp q).eval (Quadrature.gaussLegendreUnitNodes N i))
    (radau_dfr_residual N)
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.neg_comp,
    Polynomial.C_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_C, Polynomial.eval_comp] at hres
  have hq_eval : q.eval (Quadrature.gaussLegendreUnitNodes N i) =
      2 * Quadrature.gaussLegendreUnitNodes N i - 1 := by
    simp [q]
  rw [hq_eval, eval_legendre_gaussLegendreUnitNodes N i, mul_zero] at hres
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_comp, hq_eval, eval_legendre_gaussLegendreUnitNodes N i, zero_add]
  linear_combination -hres

/-- **Equivalence of interior differentiation matrices ($\mathbf{D}_1^{\mathrm{DFR}} =
\mathbf{D}_1^{\mathrm{FR}}$)** on `(N + 1)`-point Gauss–Legendre nodes with Radau correction. -/
theorem dfrInteriorDiffMatrix_gaussLegendre_eq (N : ℕ) :
    dfrInteriorDiffMatrix (Quadrature.gaussLegendreUnitNodes N) =
      frDiffMatrix (Quadrature.gaussLegendreUnitNodes N) (radauLeftPoly N) (radauRightPoly N) := by
  rw [dfrInteriorDiffMatrix_eq_derivMatrix_sub (injective_dfrNodes_gaussLegendre N),
    frDiffMatrix_def, dfrLeftCorrVec_gaussLegendre_eq, dfrRightCorrVec_gaussLegendre_eq]

/-- **Equivalence of continuous flux derivatives at Gauss–Legendre solution points**:
for every `N : ℕ`, boundary fluxes `fL, fR`, and interior nodal fluxes `F`, the DFR and Radau FR
flux polynomials have identical derivatives at every Gauss–Legendre node `ξ_i`. -/
theorem dfrContinuousFluxPoly_deriv_eq_fr (N : ℕ) (fL fR : ℝ) (F : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) :
    (dfrContinuousFluxPoly (Quadrature.gaussLegendreUnitNodes N) fL fR F).derivative.eval
        (Quadrature.gaussLegendreUnitNodes N i) =
      (continuousFluxPoly (Quadrature.gaussLegendreUnitNodes N)
          (radauLeftPoly N) (radauRightPoly N) fL fR F).derivative.eval
        (Quadrature.gaussLegendreUnitNodes N i) := by
  rw [dfrContinuousFluxPoly_deriv_eq, continuousFluxPoly_deriv_eq_frDiffMatrix,
    dfrLeftCorrVec_gaussLegendre_eq, dfrRightCorrVec_gaussLegendre_eq,
    dfrInteriorDiffMatrix_gaussLegendre_eq]

end LegendreRecurrences

/-! ### 4. Concrete Non-Vacuity Witness for `N = 2` -/

section Witnesses

/-- Concrete non-vacuity witness at `N = 2` (3-point Gauss–Legendre and 5-point DFR nodes):
strict monotonicity of `dfrNodes` on GL nodes, failure of injectivity on 3-point GLL nodes,
exact equality of `b_L`, `b_R`, `D_1`, and pointwise flux-derivative equality across generic
boundary and nodal fluxes `fL, fR, F`. -/
theorem dfr_two_radau_witness :
    let ξ := Quadrature.gaussLegendreUnitNodes 2
    StrictMono (dfrNodes ξ) ∧
      ¬ Function.Injective (dfrNodes (Quadrature.gaussLobattoUnitNodes 2)) ∧
      dfrLeftCorrVec ξ = corrDerivVec ξ (radauLeftPoly 2) ∧
      dfrRightCorrVec ξ = corrDerivVec ξ (radauRightPoly 2) ∧
      dfrInteriorDiffMatrix ξ = frDiffMatrix ξ (radauLeftPoly 2) (radauRightPoly 2) ∧
      ∀ fL fR : ℝ, ∀ F : Fin 3 → ℝ,
        (dfrContinuousFluxPoly ξ fL fR F).eval 0 = fL ∧
        (dfrContinuousFluxPoly ξ fL fR F).eval 1 = fR ∧
        (∀ i : Fin 3, (dfrContinuousFluxPoly ξ fL fR F).eval (ξ i) = F i) ∧
        (dfrContinuousFluxPoly ξ fL fR F).natDegree ≤ 4 ∧
        ∀ i : Fin 3,
          (dfrContinuousFluxPoly ξ fL fR F).derivative.eval (ξ i) =
            (continuousFluxPoly ξ (radauLeftPoly 2) (radauRightPoly 2) fL fR F).derivative.eval
              (ξ i) := by
  refine ⟨strictMono_dfrNodes_gaussLegendre 2,
    not_injective_dfrNodes_gaussLobatto (by omega),
    dfrLeftCorrVec_gaussLegendre_eq 2,
    dfrRightCorrVec_gaussLegendre_eq 2,
    dfrInteriorDiffMatrix_gaussLegendre_eq 2, ?_⟩
  intro fL fR F
  have hξ := injective_dfrNodes_gaussLegendre 2
  exact ⟨dfrContinuousFluxPoly_eval_zero hξ fL fR F,
    dfrContinuousFluxPoly_eval_one hξ fL fR F,
    dfrContinuousFluxPoly_eval_node hξ fL fR F,
    natDegree_dfrContinuousFluxPoly_le hξ fL fR F,
    dfrContinuousFluxPoly_deriv_eq_fr 2 fL fR F⟩

/-- Counterexample to the literal index typo in `paper.tex` lines 2050–2052 (Appendix C), which
writes $\sum_{j=0}^N p(\xi_0)\tilde\ell_j'(\xi_0)$ and $\sum_{j=0}^N p(\xi_N)\tilde\ell_j'(\xi_N)$
in place of $\sum_{j=0}^N p(\xi_j)\tilde\ell_j'(\xi_i)$: for `N = 1` on `2`-point Gauss–Legendre
nodes and `p = Polynomial.X` (with `p'(ξ₀) = 1`), the literal row-`0` expression differs from
`p'(ξ₀)` by `dfrInteriorDiffMatrix ξ 0 1 * (ξ 0 - ξ 1) ≠ 0`. -/
theorem dfrInterior_literal_2050_ne_deriv_witness :
    let ξ := Quadrature.gaussLegendreUnitNodes 1
    let p : ℝ[X] := Polynomial.X
    (∑ j : Fin 2, p.eval (ξ 0) * dfrInteriorDiffMatrix ξ 0 j) +
        p.eval 0 * dfrLeftCorrVec ξ 0 + p.eval 1 * dfrRightCorrVec ξ 0 ≠
      p.derivative.eval (ξ 0) := by
  intro ξ p
  have hξ := injective_dfrNodes_gaussLegendre 1
  have hdiff_one : (dfrInteriorDiffMatrix ξ 0 1 * (ξ 0 - ξ 1)) ≠ 0 := by
    have hD : dfrInteriorDiffMatrix ξ 0 1 =
        (dfrBasis ξ (1 : Fin 2).castSucc.succ).derivative.eval (ξ 0) := rfl
    have hbasis : (dfrBasis ξ (1 : Fin 2).castSucc.succ).derivative.eval (ξ 0) =
        Lagrange.derivMatrix (dfrNodes ξ) (0 : Fin 2).castSucc.succ (1 : Fin 2).castSucc.succ := by
      rw [Lagrange.derivMatrix_apply, dfrNodes_castSucc_succ]; rfl
    have hoff := derivMatrix_offDiag_eq_barycentric hξ
      (i := (0 : Fin 2).castSucc.succ) (j := (1 : Fin 2).castSucc.succ)
      (by decide)
    have hW0 : barycentricWeight (dfrNodes ξ) (0 : Fin 2).castSucc.succ ≠ 0 := by
      rw [barycentricWeight_apply]
      refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr ?_)
      exact hξ.ne (Finset.ne_of_mem_erase hk).symm
    have hW1 : barycentricWeight (dfrNodes ξ) (1 : Fin 2).castSucc.succ ≠ 0 := by
      rw [barycentricWeight_apply]
      refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr ?_)
      exact hξ.ne (Finset.ne_of_mem_erase hk).symm
    have h01 : ξ 0 - ξ 1 ≠ 0 := sub_ne_zero.mpr
      ((Quadrature.strictMono_gaussLegendreUnitNodes 1 (by decide : (0 : Fin 2) < 1)).ne)
    rw [hD, hbasis, hoff]
    rw [dfrNodes_castSucc_succ, dfrNodes_castSucc_succ]
    have hfac : (barycentricWeight (dfrNodes ξ) (1 : Fin 2).castSucc.succ /
        barycentricWeight (dfrNodes ξ) (0 : Fin 2).castSucc.succ *
        (ξ 0 - ξ 1)⁻¹) * (ξ 0 - ξ 1) =
        barycentricWeight (dfrNodes ξ) (1 : Fin 2).castSucc.succ /
        barycentricWeight (dfrNodes ξ) (0 : Fin 2).castSucc.succ := by
      field_simp [h01]
    rw [hfac]
    exact div_ne_zero hW1 hW0
  have htrue : (∑ j : Fin 2, p.eval (ξ j) * dfrInteriorDiffMatrix ξ 0 j) +
      p.eval 0 * dfrLeftCorrVec ξ 0 + p.eval 1 * dfrRightCorrVec ξ 0 =
      p.derivative.eval (ξ 0) := by
    have hp : p = dfrContinuousFluxPoly ξ (p.eval 0) (p.eval 1) (fun j ↦ p.eval (ξ j)) :=
      eq_dfrContinuousFluxPoly_of_natDegree_le hξ (by simp [p])
    have hderiv :=
      dfrContinuousFluxPoly_deriv_eq ξ (p.eval 0) (p.eval 1) (fun j ↦ p.eval (ξ j)) 0
    rw [← hp] at hderiv
    rw [hderiv]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  intro hlit
  have hsub : (∑ j : Fin 2, p.eval (ξ 0) * dfrInteriorDiffMatrix ξ 0 j) +
        p.eval 0 * dfrLeftCorrVec ξ 0 + p.eval 1 * dfrRightCorrVec ξ 0 -
      ((∑ j : Fin 2, p.eval (ξ j) * dfrInteriorDiffMatrix ξ 0 j) +
        p.eval 0 * dfrLeftCorrVec ξ 0 + p.eval 1 * dfrRightCorrVec ξ 0) = 0 := by
    rw [hlit, htrue, sub_self]
  have hdiff_eq : (∑ j : Fin 2, p.eval (ξ 0) * dfrInteriorDiffMatrix ξ 0 j) +
        p.eval 0 * dfrLeftCorrVec ξ 0 + p.eval 1 * dfrRightCorrVec ξ 0 -
      ((∑ j : Fin 2, p.eval (ξ j) * dfrInteriorDiffMatrix ξ 0 j) +
        p.eval 0 * dfrLeftCorrVec ξ 0 + p.eval 1 * dfrRightCorrVec ξ 0) =
      dfrInteriorDiffMatrix ξ 0 1 * (ξ 0 - ξ 1) := by
    simp only [Fin.sum_univ_two, p, Polynomial.eval_X]
    ring
  exact hdiff_one (hdiff_eq ▸ hsub)

end Witnesses

end Papers.arxiv_2207_02954
