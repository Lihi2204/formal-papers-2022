module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa Donat, Sergio López Ureña, "A
   Multiresolution approach to solve large-scale optimization problems", arXiv:2207.12136,
   https://arxiv.org/abs/2207.12136. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12136.MRFramework
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# 1D Interpolatory Multiresolution Framework

Harten's 1D interpolatory MRF (, `arXiv:2207.12136`) for odd polynomial
degrees $n \in \{1, 3, 5\}$ on dyadic grids $\mathcal{G}^k = \{i h_k\}_{i=0}^{J_k}$ on $[0, 1]$
with $J_k = J_0 2^k$, $h_k = 1 / J_k$, $N_k = J_k + 1$, and $J_0 \ge n$.

## Source correspondence

`MRoptimization_final.tex`:
* , , : `interp1DDecim`,
  `interp1DExtract`, `interp1DLiftDetail`.
* : `interp1DMRF_decimIter_eval`, `interp1D_detailMap_eq_extract`.
* , , , :
  `interp1DOddVal`, `interp1DPred`.
*  and Section 4 $C^2$ remark: `interp1D_detailMap_norm_le_of_contDiffOn`,
  `interp1D_detailMap_norm_le_of_contDiffOn_two`.

## Formalization Notes

In , the source writes $z_{i+\ell}^{k-1} + z_{i+1-\ell}^{k-1}$, shifted by one
coarse index relative to $2i - 1$ (1-based) and inconsistent with . Here
`interp1DOddVal` uses $(9/16)(z_{i+1}+z_i) - (1/16)(z_{i+2}+z_{i-1})$ ($n=3$) and
$(150/256)(z_{i+1}+z_i) - (25/256)(z_{i+2}+z_{i-1}) + (3/256)(z_{i+3}+z_{i-2})$ ($n=5$).
-/

public section

namespace Papers.arxiv_2207_12136

open scoped Polynomial

section OrderAndGrid

/-- Interpolation polynomial degree `n ∈ {1, 3, 5}` in Harten's 1D interpolatory MRF. -/
inductive InterpOrder | deg1 | deg3 | deg5 deriving DecidableEq, Repr

/-- Numerical polynomial degree `n` (`1`, `3`, or `5`) associated to an `InterpOrder`. -/
@[expose] def InterpOrder.deg : InterpOrder → ℕ | .deg1 => 1 | .deg3 => 3 | .deg5 => 5
/-- Degree value for `InterpOrder.deg1`. -/
@[simp, grind =] theorem InterpOrder.deg_deg1 : InterpOrder.deg .deg1 = 1 := rfl
/-- Degree value for `InterpOrder.deg3`. -/
@[simp, grind =] theorem InterpOrder.deg_deg3 : InterpOrder.deg .deg3 = 3 := rfl
/-- Degree value for `InterpOrder.deg5`. -/
@[simp, grind =] theorem InterpOrder.deg_deg5 : InterpOrder.deg .deg5 = 5 := rfl
/-- Every `InterpOrder` has strictly positive degree. -/
theorem InterpOrder.deg_pos (ord : InterpOrder) : 0 < ord.deg := by cases ord <;> decide
/-- Every `InterpOrder` has an odd polynomial degree. -/
theorem InterpOrder.deg_odd (ord : InterpOrder) : Odd ord.deg := by
  cases ord <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]

/-- Number of grid intervals `J_k = J₀ * 2 ^ k` at resolution level `k`. -/
@[expose] def gridCount (J₀ k : ℕ) : ℕ := J₀ * 2 ^ k
/-- Definitional unfolding of `gridCount`. -/
theorem gridCount_def (J₀ : ℕ) : gridCount J₀ = fun k ↦ J₀ * 2 ^ k := rfl
/-- Evaluation of `gridCount`. -/
theorem gridCount_apply (J₀ k : ℕ) : gridCount J₀ k = J₀ * 2 ^ k := rfl
/-- At level `0`, the grid count equals `J₀`. -/
theorem gridCount_zero (J₀ : ℕ) : gridCount J₀ 0 = J₀ := mul_one J₀
/-- Dyadic refinement recurrence `J_{k+1} = 2 * J_k`. -/
theorem gridCount_succ (J₀ k : ℕ) : gridCount J₀ (k + 1) = 2 * gridCount J₀ k := by
  simp only [gridCount_apply, pow_succ]; ring
/-- Every level grid count is at least the coarsest count `J₀`. -/
theorem le_gridCount (J₀ k : ℕ) : J₀ ≤ gridCount J₀ k :=
  Nat.le_mul_of_pos_right J₀ (Nat.pow_pos (by decide : 0 < 2))
/-- Positivity of `gridCount J₀ k` whenever `0 < J₀`. -/
theorem gridCount_pos_of_pos {J₀ : ℕ} (hJ : 0 < J₀) (k : ℕ) : 0 < gridCount J₀ k :=
  Nat.mul_pos hJ (Nat.pow_pos (by decide : 0 < 2))

/-- Grid spacing `h_k = 1 / J_k` at resolution level `k`. -/
noncomputable def gridStep (J₀ k : ℕ) : ℝ := (gridCount J₀ k : ℝ)⁻¹
/-- Definitional unfolding of `gridStep`. -/
theorem gridStep_def (J₀ : ℕ) : gridStep J₀ = fun k ↦ (gridCount J₀ k : ℝ)⁻¹ := by rfl
/-- Evaluation of `gridStep`. -/
@[simp, grind =]
theorem gridStep_apply (J₀ k : ℕ) : gridStep J₀ k = (gridCount J₀ k : ℝ)⁻¹ := by rfl
/-- Positivity of `gridStep J₀ k` whenever `0 < J₀`. -/
theorem gridStep_pos {J₀ : ℕ} (hJ : 0 < J₀) (k : ℕ) : 0 < gridStep J₀ k := by
  rw [gridStep_apply]; exact inv_pos.mpr (Nat.cast_pos.mpr (gridCount_pos_of_pos hJ k))
/-- Dyadic grid spacing halving `h_{k+1} = h_k / 2`. -/
theorem gridStep_succ (J₀ k : ℕ) : gridStep J₀ (k + 1) = gridStep J₀ k / 2 := by
  rw [gridStep_apply, gridStep_apply, gridCount_succ, Nat.cast_mul, Nat.cast_ofNat, mul_inv,
    div_eq_inv_mul]

/-- The `i`-th grid point `x_i^k = i / J_k` of the `k`-th level mesh on `[0, 1]`. -/
noncomputable def gridPoint (J₀ k : ℕ) (i : Fin (gridCount J₀ k + 1)) : ℝ :=
  (i : ℝ) / (gridCount J₀ k : ℝ)
/-- Definitional unfolding of `gridPoint`. -/
theorem gridPoint_def (J₀ k : ℕ) :
    gridPoint J₀ k = fun i : Fin (gridCount J₀ k + 1) ↦ (i : ℝ) / (gridCount J₀ k : ℝ) := by rfl
/-- Evaluation of `gridPoint`. -/
@[simp, grind =] theorem gridPoint_apply (J₀ k : ℕ) (i : Fin (gridCount J₀ k + 1)) :
    gridPoint J₀ k i = (i : ℝ) / (gridCount J₀ k : ℝ) := by rfl
/-- Expression of `gridPoint` as a multiple of `gridStep`. -/
theorem gridPoint_eq_mul_gridStep (J₀ k : ℕ) (i : Fin (gridCount J₀ k + 1)) :
    gridPoint J₀ k i = (i : ℝ) * gridStep J₀ k := by
  rw [gridPoint_apply, gridStep_apply, div_eq_mul_inv]
/-- Every dyadic grid point lies in `[0, 1]`. -/
theorem gridPoint_mem_Icc (J₀ k : ℕ) (i : Fin (gridCount J₀ k + 1)) :
    gridPoint J₀ k i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hJ : gridCount J₀ k = 0
  · rw [gridPoint_apply, Nat.cast_eq_zero.mpr hJ, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · have hpos : (0 : ℝ) < (gridCount J₀ k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ)
    rw [gridPoint_apply]; exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
      (div_le_one hpos).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩
/-- Even fine grid points coincide with coarse grid points: `x_{2i}^{k+1} = x_i^k`. -/
theorem gridPoint_even (J₀ k : ℕ) (i : Fin (gridCount J₀ k + 1)) :
    gridPoint J₀ (k + 1) ⟨2 * i.1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ =
      gridPoint J₀ k i := by
  rw [gridPoint_eq_mul_gridStep, gridPoint_eq_mul_gridStep, gridStep_succ]; push_cast; ring
/-- Odd fine grid points sit at coarse half-steps: `x_{2i+1}^{k+1} = (i + 1/2) * h_k`. -/
theorem gridPoint_odd (J₀ k : ℕ) (i : Fin (gridCount J₀ k)) :
    gridPoint J₀ (k + 1) ⟨2 * i.1 + 1, by
      have := i.isLt; have := gridCount_succ J₀ k; omega⟩ =
      ((i : ℝ) + 1 / 2) * gridStep J₀ k := by
  rw [gridPoint_eq_mul_gridStep, gridStep_succ]; push_cast; ring

end OrderAndGrid

section OddPrediction

/-- Starting coarse index `s_i` of the `(ord.deg + 1)`-point stencil `[s_i, ..., s_i + ord.deg]`
used to predict `2i + 1` on a coarse grid with `J` intervals (`ord.deg ≤ J`). -/
def interp1DStencilStart (ord : InterpOrder) (J : ℕ) (i : Fin J) : ℕ :=
  match ord with
  | .deg1 => i.1
  | .deg3 => if i.1 = 0 then 0 else if i.1 = J - 1 then J - 3 else i.1 - 1
  | .deg5 => if i.1 = 0 then 0 else if i.1 = 1 then 0
    else if i.1 = J - 2 then J - 5 else if i.1 = J - 1 then J - 5 else i.1 - 2
/-- Definitional unfolding of `interp1DStencilStart`. -/
theorem interp1DStencilStart_def (ord : InterpOrder) (J : ℕ) :
    interp1DStencilStart ord J = fun i : Fin J ↦ match ord with
      | .deg1 => i.1
      | .deg3 => if i.1 = 0 then 0 else if i.1 = J - 1 then J - 3 else i.1 - 1
      | .deg5 => if i.1 = 0 then 0 else if i.1 = 1 then 0
        else if i.1 = J - 2 then J - 5 else if i.1 = J - 1 then J - 5 else i.1 - 2 := by rfl
/-- The stencil starting index never exceeds `i`. -/
theorem interp1DStencilStart_le {ord : InterpOrder} {J : ℕ} (hJ : ord.deg ≤ J) (i : Fin J) :
    interp1DStencilStart ord J i ≤ i.1 := by
  have hi := i.isLt; cases ord <;> simp only [interp1DStencilStart] <;>
    [rfl; (change 3 ≤ J at hJ; split_ifs <;> omega); (change 5 ≤ J at hJ; split_ifs <;> omega)]
/-- The `(ord.deg + 1)`-point stencil stays within `0, ..., J`. -/
theorem interp1DStencilStart_add_deg_le {ord : InterpOrder} {J : ℕ} (hJ : ord.deg ≤ J)
    (i : Fin J) : interp1DStencilStart ord J i + ord.deg ≤ J := by
  have hi := i.isLt; cases ord <;> simp only [interp1DStencilStart,
    InterpOrder.deg_deg1, InterpOrder.deg_deg3, InterpOrder.deg_deg5] <;>
    [omega; (change 3 ≤ J at hJ; split_ifs <;> omega); (change 5 ≤ J at hJ; split_ifs <;> omega)]
/-- The right endpoint of the `(ord.deg + 1)`-point stencil lies strictly past `i`. -/
theorem lt_interp1DStencilStart_add_deg {ord : InterpOrder} {J : ℕ} (hJ : ord.deg ≤ J)
    (i : Fin J) : i.1 + 1 ≤ interp1DStencilStart ord J i + ord.deg := by
  have hi := i.isLt; cases ord <;> simp only [interp1DStencilStart,
    InterpOrder.deg_deg1, InterpOrder.deg_deg3, InterpOrder.deg_deg5] <;>
    [omega; (change 3 ≤ J at hJ; split_ifs <;> omega); (change 5 ≤ J at hJ; split_ifs <;> omega)]
/-- Every offset `m : Fin (ord.deg + 1)` from `interp1DStencilStart` is in `Fin (J + 1)`. -/
theorem interp1DStencilStart_add_fin_lt {ord : InterpOrder} {J : ℕ} (hJ : ord.deg ≤ J)
    (i : Fin J) (m : Fin (ord.deg + 1)) : interp1DStencilStart ord J i + m.1 < J + 1 := by
  have hs := interp1DStencilStart_add_deg_le hJ i; have hm := m.isLt; omega

/-- Local Lagrange weights for predicting `2i + 1` from the `(ord.deg + 1)`-point stencil. -/
noncomputable def interp1DOddWeights (ord : InterpOrder) (J : ℕ) (i : Fin J) :
    Fin (ord.deg + 1) → ℝ := match ord with
  | .deg1 => ![(1 / 2 : ℝ), 1 / 2]
  | .deg3 => if i.1 = 0 then ![(5 / 16 : ℝ), 15 / 16, -(5 / 16), 1 / 16]
    else if i.1 = J - 1 then ![(1 / 16 : ℝ), -(5 / 16), 15 / 16, 5 / 16]
    else ![-(1 / 16 : ℝ), 9 / 16, 9 / 16, -(1 / 16)]
  | .deg5 =>
    if i.1 = 0 then ![(63 / 256 : ℝ), 315 / 256, -(105 / 128), 63 / 128, -(45 / 256), 7 / 256]
    else if i.1 = 1 then
      ![-(7 / 256 : ℝ), 105 / 256, 105 / 128, -(35 / 128), 21 / 256, -(3 / 256)]
    else if i.1 = J - 2 then
      ![-(3 / 256 : ℝ), 21 / 256, -(35 / 128), 105 / 128, 105 / 256, -(7 / 256)]
    else if i.1 = J - 1 then
      ![(7 / 256 : ℝ), -(45 / 256), 63 / 128, -(105 / 128), 315 / 256, 63 / 256]
    else ![(3 / 256 : ℝ), -(25 / 256), 150 / 256, 150 / 256, -(25 / 256), 3 / 256]

/-- The `ℓ¹` sum of prediction weights at every odd index is at most `3`. -/
theorem sum_abs_interp1DOddWeights_le (ord : InterpOrder) (J : ℕ) (i : Fin J) :
    ∑ m : Fin (ord.deg + 1), |interp1DOddWeights ord J i m| ≤ 3 := by
  cases ord <;> simp only [interp1DOddWeights]
  · change (∑ m : Fin 2, _) ≤ 3; rw [Fin.sum_univ_two]; norm_num
  · split_ifs <;> (change (∑ m : Fin 4, _) ≤ 3; rw [Fin.sum_univ_four]; norm_num)
  · split_ifs <;> (change (∑ m : Fin 6, _) ≤ 3; rw [Fin.sum_univ_six]; norm_num)

/-- Odd-index prediction continuous linear functional for row `i`. -/
noncomputable def interp1DOddCLM (ord : InterpOrder) (J : ℕ) (hJ : ord.deg ≤ J) (i : Fin J) :
    (Fin (J + 1) → ℝ) →L[ℝ] ℝ :=
  ∑ m : Fin (ord.deg + 1), interp1DOddWeights ord J i m •
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (J + 1)) (φ := fun _ ↦ ℝ)
      ⟨interp1DStencilStart ord J i + m.1, interp1DStencilStart_add_fin_lt hJ i m⟩

/-- Odd-index prediction row formula `(P_{k}^{k+1} z)_{2i+1}` for `z : Fin (J + 1) → ℝ` with
`ord.deg ≤ J`. -/
noncomputable def interp1DOddVal (ord : InterpOrder) (J : ℕ) (hJ : ord.deg ≤ J)
    (z : Fin (J + 1) → ℝ) (i : Fin J) : ℝ := interp1DOddCLM ord J hJ i z
/-- Definitional unfolding of `interp1DOddVal`. -/
theorem interp1DOddVal_def (ord : InterpOrder) (J : ℕ) (hJ : ord.deg ≤ J) :
    interp1DOddVal ord J hJ = fun z i ↦ interp1DOddCLM ord J hJ i z := by rfl
/-- Expansion of `interp1DOddVal` as a stencil weighted sum. -/
theorem interp1DOddVal_eq_sum (ord : InterpOrder) (J : ℕ) (hJ : ord.deg ≤ J)
    (z : Fin (J + 1) → ℝ) (i : Fin J) :
    interp1DOddVal ord J hJ z i = ∑ m : Fin (ord.deg + 1), interp1DOddWeights ord J i m *
      z ⟨interp1DStencilStart ord J i + m.1, interp1DStencilStart_add_fin_lt hJ i m⟩ := by
  simp [interp1DOddVal, interp1DOddCLM]
/-- Odd-index prediction vanishes on the zero vector. -/
@[simp] theorem interp1DOddVal_zero (ord : InterpOrder) (J : ℕ) (hJ : ord.deg ≤ J) (i : Fin J) :
    interp1DOddVal ord J hJ (0 : Fin (J + 1) → ℝ) i = 0 := map_zero (interp1DOddCLM ord J hJ i)
/-- Additivity of `interp1DOddVal`. -/
@[simp] theorem interp1DOddVal_add (ord : InterpOrder) (J : ℕ) (hJ : ord.deg ≤ J)
    (z w : Fin (J + 1) → ℝ) (i : Fin J) : interp1DOddVal ord J hJ (z + w) i =
      interp1DOddVal ord J hJ z i + interp1DOddVal ord J hJ w i :=
  map_add (interp1DOddCLM ord J hJ i) z w
/-- Subtractivity of `interp1DOddVal`. -/
@[simp] theorem interp1DOddVal_sub (ord : InterpOrder) (J : ℕ) (hJ : ord.deg ≤ J)
    (z w : Fin (J + 1) → ℝ) (i : Fin J) : interp1DOddVal ord J hJ (z - w) i =
      interp1DOddVal ord J hJ z i - interp1DOddVal ord J hJ w i :=
  map_sub (interp1DOddCLM ord J hJ i) z w
/-- Scalar homogeneity of `interp1DOddVal`. -/
@[simp] theorem interp1DOddVal_smul (ord : InterpOrder) (J : ℕ) (hJ : ord.deg ≤ J) (c : ℝ)
    (z : Fin (J + 1) → ℝ) (i : Fin J) :
    interp1DOddVal ord J hJ (c • z) i = c * interp1DOddVal ord J hJ z i :=
  map_smul (interp1DOddCLM ord J hJ i) c z

/-- Explicit row formula for `ord = .deg1`. -/
@[simp] theorem interp1DOddVal_deg1 (J : ℕ) (hJ : InterpOrder.deg1.deg ≤ J)
    (z : Fin (J + 1) → ℝ) (i : Fin J) :
    interp1DOddVal .deg1 J hJ z i = (1 / 2 : ℝ) *
      (z ⟨i.1, by have := i.isLt; omega⟩ + z ⟨i.1 + 1, by have := i.isLt; omega⟩) := by
  rw [interp1DOddVal_eq_sum]
  change (∑ m : Fin 2, interp1DOddWeights .deg1 J i m *
    z ⟨interp1DStencilStart .deg1 J i + m.1, interp1DStencilStart_add_fin_lt hJ i m⟩) = _
  rw [Fin.sum_univ_two]; simp [interp1DOddWeights, interp1DStencilStart]; ring

private theorem fin_stencil_eq (ord : InterpOrder) {J : ℕ} (hJ : ord.deg ≤ J) (i : Fin J)
    (m : Fin (ord.deg + 1)) {s0 s : ℕ} (hs : interp1DStencilStart ord J i = s0)
    (hm : s0 + m.1 = s) (hsm : s < J + 1) :
    (⟨interp1DStencilStart ord J i + m.1, interp1DStencilStart_add_fin_lt hJ i m⟩ :
      Fin (J + 1)) = ⟨s, hsm⟩ := Fin.ext (by simp [hs, hm])

private theorem sum_fin4_eq (f : Fin (InterpOrder.deg3.deg + 1) → ℝ) :
    ∑ m : Fin (InterpOrder.deg3.deg + 1), f m = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
private theorem interp1DOddVal_deg3_eq {J : ℕ} (hJ : 3 ≤ J) (z : Fin (J + 1) → ℝ) (i : Fin J)
    (w0 w1 w2 w3 : ℝ) (s0 s1 s2 s3 : ℕ)
    (hw : interp1DOddWeights .deg3 J i = ![w0, w1, w2, w3])
    (hs : interp1DStencilStart .deg3 J i = s0)
    (h1 : s0 + 1 = s1 := by omega) (h2 : s0 + 2 = s2 := by omega) (h3 : s0 + 3 = s3 := by omega)
    (hs0 : s0 < J + 1 := by omega) (hs1 : s1 < J + 1 := by omega)
    (hs2 : s2 < J + 1 := by omega) (hs3 : s3 < J + 1 := by omega) :
    interp1DOddVal .deg3 J hJ z i =
      w0 * z ⟨s0, hs0⟩ + w1 * z ⟨s1, hs1⟩ + w2 * z ⟨s2, hs2⟩ + w3 * z ⟨s3, hs3⟩ := by
  let hJ' : InterpOrder.deg3.deg ≤ J := hJ
  change interp1DOddVal .deg3 J hJ' z i = _
  rw [interp1DOddVal_eq_sum .deg3 J hJ', sum_fin4_eq, hw,
    fin_stencil_eq .deg3 hJ' i 0 hs rfl hs0, fin_stencil_eq .deg3 hJ' i 1 hs h1 hs1,
    fin_stencil_eq .deg3 hJ' i 2 hs h2 hs2, fin_stencil_eq .deg3 hJ' i 3 hs h3 hs3]
  change w0 * z ⟨s0, hs0⟩ + w1 * z ⟨s1, hs1⟩ + w2 * z ⟨s2, hs2⟩ + w3 * z ⟨s3, hs3⟩ = _; ring

/-- Left boundary row formula for `ord = .deg3` at any index `i` with `i.1 = 0`. -/
theorem interp1DOddVal_deg3_of_zero {J : ℕ} (hJ : 3 ≤ J) (z : Fin (J + 1) → ℝ)
    {i : Fin J} (hi : i.1 = 0) : interp1DOddVal .deg3 J hJ z i =
      (5 / 16 : ℝ) * z ⟨0, by omega⟩ + (15 / 16 : ℝ) * z ⟨1, by omega⟩ -
        (5 / 16 : ℝ) * z ⟨2, by omega⟩ + (1 / 16 : ℝ) * z ⟨3, by omega⟩ :=
  (interp1DOddVal_deg3_eq hJ z i (5 / 16) (15 / 16) (-(5 / 16)) (1 / 16) 0 1 2 3
    (by simp [interp1DOddWeights, hi]) (by simp [interp1DStencilStart, hi])).trans (by ring)
/-- Right boundary row formula for `ord = .deg3` at any index `i` with `i.1 = J - 1`. -/
theorem interp1DOddVal_deg3_of_last {J : ℕ} (hJ : 3 ≤ J) (z : Fin (J + 1) → ℝ)
    {i : Fin J} (hi : i.1 = J - 1) : interp1DOddVal .deg3 J hJ z i =
      (1 / 16 : ℝ) * z ⟨J - 3, by omega⟩ - (5 / 16 : ℝ) * z ⟨J - 2, by omega⟩ +
        (15 / 16 : ℝ) * z ⟨J - 1, by omega⟩ + (5 / 16 : ℝ) * z ⟨J, by omega⟩ :=
  (interp1DOddVal_deg3_eq hJ z i (1 / 16) (-(5 / 16)) (15 / 16) (5 / 16) (J - 3) (J - 2)
    (J - 1) J (by simp only [interp1DOddWeights, hi]; split_ifs <;> first | rfl | omega)
    (by simp only [interp1DStencilStart, hi]; split_ifs <;> omega)).trans (by ring)
/-- Centered interior row formula for `ord = .deg3` (`1 ≤ i ≤ J - 2`). -/
theorem interp1DOddVal_deg3_of_interior {J : ℕ} (hJ : 3 ≤ J) (z : Fin (J + 1) → ℝ)
    {i : Fin J} (h1 : 1 ≤ i.1) (h2 : i.1 + 2 ≤ J) : interp1DOddVal .deg3 J hJ z i =
      (9 / 16 : ℝ) * (z ⟨i.1 + 1, by omega⟩ + z ⟨i.1, by omega⟩) -
        (1 / 16 : ℝ) * (z ⟨i.1 + 2, by omega⟩ + z ⟨i.1 - 1, by omega⟩) :=
  (interp1DOddVal_deg3_eq hJ z i (-(1 / 16)) (9 / 16) (9 / 16) (-(1 / 16)) (i.1 - 1) i.1
    (i.1 + 1) (i.1 + 2) (by simp only [interp1DOddWeights]; split_ifs <;> first | rfl | omega)
    (by simp only [interp1DStencilStart]; split_ifs <;> omega)).trans (by ring)

private theorem sum_fin6_eq (f : Fin (InterpOrder.deg5.deg + 1) → ℝ) :
    ∑ m : Fin (InterpOrder.deg5.deg + 1), f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 :=
  Fin.sum_univ_six f
private theorem interp1DOddVal_deg5_eq {J : ℕ} (hJ : 5 ≤ J) (z : Fin (J + 1) → ℝ) (i : Fin J)
    (w0 w1 w2 w3 w4 w5 : ℝ) (s0 s1 s2 s3 s4 s5 : ℕ)
    (hw : interp1DOddWeights .deg5 J i = ![w0, w1, w2, w3, w4, w5])
    (hs : interp1DStencilStart .deg5 J i = s0)
    (h1 : s0 + 1 = s1 := by omega) (h2 : s0 + 2 = s2 := by omega) (h3 : s0 + 3 = s3 := by omega)
    (h4 : s0 + 4 = s4 := by omega) (h5 : s0 + 5 = s5 := by omega)
    (hs0 : s0 < J + 1 := by omega) (hs1 : s1 < J + 1 := by omega) (hs2 : s2 < J + 1 := by omega)
    (hs3 : s3 < J + 1 := by omega) (hs4 : s4 < J + 1 := by omega) (hs5 : s5 < J + 1 := by omega) :
    interp1DOddVal .deg5 J hJ z i =
      w0 * z ⟨s0, hs0⟩ + w1 * z ⟨s1, hs1⟩ + w2 * z ⟨s2, hs2⟩ +
        w3 * z ⟨s3, hs3⟩ + w4 * z ⟨s4, hs4⟩ + w5 * z ⟨s5, hs5⟩ := by
  let hJ' : InterpOrder.deg5.deg ≤ J := hJ
  change interp1DOddVal .deg5 J hJ' z i = _
  rw [interp1DOddVal_eq_sum .deg5 J hJ', sum_fin6_eq, hw,
    fin_stencil_eq .deg5 hJ' i 0 hs rfl hs0, fin_stencil_eq .deg5 hJ' i 1 hs h1 hs1,
    fin_stencil_eq .deg5 hJ' i 2 hs h2 hs2, fin_stencil_eq .deg5 hJ' i 3 hs h3 hs3,
    fin_stencil_eq .deg5 hJ' i 4 hs h4 hs4, fin_stencil_eq .deg5 hJ' i 5 hs h5 hs5]
  change w0 * z ⟨s0, hs0⟩ + w1 * z ⟨s1, hs1⟩ + w2 * z ⟨s2, hs2⟩ + w3 * z ⟨s3, hs3⟩ +
    w4 * z ⟨s4, hs4⟩ + w5 * z ⟨s5, hs5⟩ = _; ring

/-- Left boundary row formula for `ord = .deg5` at any index `i` with `i.1 = 0`. -/
theorem interp1DOddVal_deg5_of_zero {J : ℕ} (hJ : 5 ≤ J) (z : Fin (J + 1) → ℝ)
    {i : Fin J} (hi : i.1 = 0) : interp1DOddVal .deg5 J hJ z i =
      (63 / 256 : ℝ) * z ⟨0, by omega⟩ + (315 / 256 : ℝ) * z ⟨1, by omega⟩ -
        (105 / 128 : ℝ) * z ⟨2, by omega⟩ + (63 / 128 : ℝ) * z ⟨3, by omega⟩ -
        (45 / 256 : ℝ) * z ⟨4, by omega⟩ + (7 / 256 : ℝ) * z ⟨5, by omega⟩ :=
  (interp1DOddVal_deg5_eq hJ z i (63 / 256) (315 / 256) (-(105 / 128)) (63 / 128)
    (-(45 / 256)) (7 / 256) 0 1 2 3 4 5
    (by simp [interp1DOddWeights, hi]) (by simp [interp1DStencilStart, hi])).trans (by ring)
/-- Left boundary row formula for `ord = .deg5` at any index `i` with `i.1 = 1`. -/
theorem interp1DOddVal_deg5_of_one {J : ℕ} (hJ : 5 ≤ J) (z : Fin (J + 1) → ℝ)
    {i : Fin J} (hi : i.1 = 1) : interp1DOddVal .deg5 J hJ z i =
      -(7 / 256 : ℝ) * z ⟨0, by omega⟩ + (105 / 256 : ℝ) * z ⟨1, by omega⟩ +
        (105 / 128 : ℝ) * z ⟨2, by omega⟩ - (35 / 128 : ℝ) * z ⟨3, by omega⟩ +
        (21 / 256 : ℝ) * z ⟨4, by omega⟩ - (3 / 256 : ℝ) * z ⟨5, by omega⟩ :=
  (interp1DOddVal_deg5_eq hJ z i (-(7 / 256)) (105 / 256) (105 / 128) (-(35 / 128))
    (21 / 256) (-(3 / 256)) 0 1 2 3 4 5
    (by simp [interp1DOddWeights, hi]) (by simp [interp1DStencilStart, hi])).trans (by ring)
/-- Right boundary row formula for `ord = .deg5` at any index `i` with `i.1 = J - 2`. -/
theorem interp1DOddVal_deg5_of_penult {J : ℕ} (hJ : 5 ≤ J) (z : Fin (J + 1) → ℝ)
    {i : Fin J} (hi : i.1 = J - 2) : interp1DOddVal .deg5 J hJ z i =
      -(3 / 256 : ℝ) * z ⟨J - 5, by omega⟩ + (21 / 256 : ℝ) * z ⟨J - 4, by omega⟩ -
        (35 / 128 : ℝ) * z ⟨J - 3, by omega⟩ + (105 / 128 : ℝ) * z ⟨J - 2, by omega⟩ +
        (105 / 256 : ℝ) * z ⟨J - 1, by omega⟩ - (7 / 256 : ℝ) * z ⟨J, by omega⟩ :=
  (interp1DOddVal_deg5_eq hJ z i (-(3 / 256)) (21 / 256) (-(35 / 128)) (105 / 128)
    (105 / 256) (-(7 / 256)) (J - 5) (J - 4) (J - 3) (J - 2) (J - 1) J
    (by simp only [interp1DOddWeights, hi]; split_ifs <;> first | rfl | omega)
    (by simp only [interp1DStencilStart, hi]; split_ifs <;> omega)).trans (by ring)
/-- Right boundary row formula for `ord = .deg5` at any index `i` with `i.1 = J - 1`. -/
theorem interp1DOddVal_deg5_of_last {J : ℕ} (hJ : 5 ≤ J) (z : Fin (J + 1) → ℝ)
    {i : Fin J} (hi : i.1 = J - 1) : interp1DOddVal .deg5 J hJ z i =
      (7 / 256 : ℝ) * z ⟨J - 5, by omega⟩ - (45 / 256 : ℝ) * z ⟨J - 4, by omega⟩ +
        (63 / 128 : ℝ) * z ⟨J - 3, by omega⟩ - (105 / 128 : ℝ) * z ⟨J - 2, by omega⟩ +
        (315 / 256 : ℝ) * z ⟨J - 1, by omega⟩ + (63 / 256 : ℝ) * z ⟨J, by omega⟩ :=
  (interp1DOddVal_deg5_eq hJ z i (7 / 256) (-(45 / 256)) (63 / 128) (-(105 / 128))
    (315 / 256) (63 / 256) (J - 5) (J - 4) (J - 3) (J - 2) (J - 1) J
    (by simp only [interp1DOddWeights, hi]; split_ifs <;> first | rfl | omega)
    (by simp only [interp1DStencilStart, hi]; split_ifs <;> omega)).trans (by ring)
/-- Centered interior row formula for `ord = .deg5` (`2 ≤ i ≤ J - 3`). -/
theorem interp1DOddVal_deg5_of_interior {J : ℕ} (hJ : 5 ≤ J) (z : Fin (J + 1) → ℝ)
    {i : Fin J} (h1 : 2 ≤ i.1) (h2 : i.1 + 3 ≤ J) : interp1DOddVal .deg5 J hJ z i =
      (150 / 256 : ℝ) * (z ⟨i.1 + 1, by omega⟩ + z ⟨i.1, by omega⟩) -
        (25 / 256 : ℝ) * (z ⟨i.1 + 2, by omega⟩ + z ⟨i.1 - 1, by omega⟩) +
        (3 / 256 : ℝ) * (z ⟨i.1 + 3, by omega⟩ + z ⟨i.1 - 2, by omega⟩) :=
  (interp1DOddVal_deg5_eq hJ z i (3 / 256) (-(25 / 256)) (150 / 256) (150 / 256) (-(25 / 256))
    (3 / 256) (i.1 - 2) (i.1 - 1) i.1 (i.1 + 1) (i.1 + 2) (i.1 + 3)
    (by simp only [interp1DOddWeights]; split_ifs <;> first | rfl | omega)
    (by simp only [interp1DStencilStart]; split_ifs <;> omega)).trans (by ring)

/-- Stencilwise bound on `|interp1DOddVal ord J hJ z i|` from a bound `M` on stencil entries. -/
theorem abs_interp1DOddVal_le_of_bound (ord : InterpOrder) (J : ℕ) (hJ : ord.deg ≤ J)
    (z : Fin (J + 1) → ℝ) (i : Fin J) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ m : Fin (ord.deg + 1),
      |z ⟨interp1DStencilStart ord J i + m.1, interp1DStencilStart_add_fin_lt hJ i m⟩| ≤ M) :
    |interp1DOddVal ord J hJ z i| ≤ 3 * M := by
  rw [interp1DOddVal_eq_sum]
  calc |∑ m : Fin (ord.deg + 1), interp1DOddWeights ord J i m * _|
      ≤ ∑ m : Fin (ord.deg + 1), |interp1DOddWeights ord J i m| * M :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ by
            rw [abs_mul]; gcongr; exact hM m)
    _ = (∑ m : Fin (ord.deg + 1), |interp1DOddWeights ord J i m|) * M := (Finset.sum_mul ..).symm
    _ ≤ 3 * M := by gcongr; exact sum_abs_interp1DOddWeights_le ord J i

/-- Global `ℓ_∞` row bound `|interp1DOddVal ord J hJ z i| ≤ 3 * ‖z‖`. -/
theorem abs_interp1DOddVal_le (ord : InterpOrder) (J : ℕ) (hJ : ord.deg ≤ J)
    (z : Fin (J + 1) → ℝ) (i : Fin J) : |interp1DOddVal ord J hJ z i| ≤ 3 * ‖z‖ :=
  abs_interp1DOddVal_le_of_bound ord J hJ z i (norm_nonneg z) fun m ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm z
      ⟨interp1DStencilStart ord J i + m.1, interp1DStencilStart_add_fin_lt hJ i m⟩

end OddPrediction

section MRFOperators

/-- 1D interpolatory decimation operator `(D_{k+1}^k z)_i = z_{2i}`. -/
noncomputable def interp1DDecim (J₀ k : ℕ) :
    (Fin (gridCount J₀ (k + 1) + 1) → ℝ) →L[ℝ] (Fin (gridCount J₀ k + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (gridCount J₀ (k + 1) + 1)) (φ := fun _ ↦ ℝ)
      ⟨2 * i.1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩
/-- Definitional unfolding of `interp1DDecim`. -/
theorem interp1DDecim_def (J₀ k : ℕ) : interp1DDecim J₀ k = ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (gridCount J₀ (k + 1) + 1)) (φ := fun _ ↦ ℝ)
      ⟨2 * i.1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ := by rfl
/-- Pointwise evaluation of `interp1DDecim`: `(D_{k+1}^k z)_i = z_{2i}`. -/
@[simp, grind =] theorem interp1DDecim_apply (J₀ k : ℕ)
    (z : Fin (gridCount J₀ (k + 1) + 1) → ℝ) (i : Fin (gridCount J₀ k + 1)) :
    interp1DDecim J₀ k z i =
      z ⟨2 * i.1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ := by rfl
/-- Decimation restricts grid point evaluations cleanly: `D_{k+1}^k (eval_{k+1} u) = eval_k u`. -/
theorem interp1DDecim_eval (J₀ k : ℕ) (u : ℝ → ℝ) :
    interp1DDecim J₀ k (fun j ↦ u (gridPoint J₀ (k + 1) j)) =
      fun i ↦ u (gridPoint J₀ k i) := by ext i; rw [interp1DDecim_apply, gridPoint_even]

/-- 1D interpolatory prediction operator `P_k^{k+1}` of order `ord`. -/
noncomputable def interp1DPred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (Fin (gridCount J₀ k + 1) → ℝ) →L[ℝ] (Fin (gridCount J₀ (k + 1) + 1) → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ if hj : j.1 % 2 = 0 then
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (gridCount J₀ k + 1)) (φ := fun _ ↦ ℝ)
      ⟨j.1 / 2, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩
  else interp1DOddCLM ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k))
    ⟨j.1 / 2, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩
/-- Definitional unfolding of `interp1DPred`. -/
theorem interp1DPred_def (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    interp1DPred ord J₀ hJ k = ContinuousLinearMap.pi fun j ↦ if hj : j.1 % 2 = 0 then
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin (gridCount J₀ k + 1)) (φ := fun _ ↦ ℝ)
        ⟨j.1 / 2, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩
    else interp1DOddCLM ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k))
      ⟨j.1 / 2, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩ := by rfl
/-- Pointwise evaluation of `interp1DPred` at an arbitrary fine index `j`. -/
theorem interp1DPred_apply (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin (gridCount J₀ k + 1) → ℝ) (j : Fin (gridCount J₀ (k + 1) + 1)) :
    interp1DPred ord J₀ hJ k z j =
      if hj : j.1 % 2 = 0 then z ⟨j.1 / 2, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩
      else interp1DOddVal ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k)) z
        ⟨j.1 / 2, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩ := by
  rw [interp1DPred_def, ContinuousLinearMap.pi_apply]; split_ifs with hj <;> rfl
/-- Even-index interpolation property `(P_k^{k+1} z)_{2i} = z_i`. -/
@[simp, grind =] theorem interp1DPred_even (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (z : Fin (gridCount J₀ k + 1) → ℝ) (i : Fin (gridCount J₀ k + 1)) :
    interp1DPred ord J₀ hJ k z
        ⟨2 * i.1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ = z i := by
  rw [interp1DPred_apply]; simp only [show (2 * i.1) % 2 = 0 from by omega, ↓reduceDIte]
  exact congrArg z (Fin.ext (by dsimp; omega))
/-- Odd-index prediction value `(P_k^{k+1} z)_{2i+1} = interp1DOddVal ... z i`. -/
@[simp, grind =] theorem interp1DPred_odd (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (z : Fin (gridCount J₀ k + 1) → ℝ) (i : Fin (gridCount J₀ k)) :
    interp1DPred ord J₀ hJ k z
        ⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ =
      interp1DOddVal ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k)) z i := by
  rw [interp1DPred_apply]; simp only [show (2 * i.1 + 1) % 2 ≠ 0 from by omega, ↓reduceDIte]
  exact congrArg _ (Fin.ext (by dsimp; omega))

/-- 1D detail-extraction operator `(G_{k+1}^k z)_i = z_{2i+1} - (P_k^{k+1} D_{k+1}^k z)_{2i+1}`. -/
noncomputable def interp1DExtract (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (Fin (gridCount J₀ (k + 1) + 1) → ℝ) →L[ℝ] (Fin (gridCount J₀ k) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin (gridCount J₀ (k + 1) + 1)) (φ := fun _ ↦ ℝ)
        ⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ -
      (interp1DOddCLM ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k)) i).comp
        (interp1DDecim J₀ k)
/-- Definitional unfolding of `interp1DExtract`. -/
theorem interp1DExtract_def (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    interp1DExtract ord J₀ hJ k = ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin (gridCount J₀ (k + 1) + 1)) (φ := fun _ ↦ ℝ)
          ⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ -
        (interp1DOddCLM ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k)) i).comp
          (interp1DDecim J₀ k) := by rfl
/-- Pointwise evaluation of `interp1DExtract`. -/
@[simp, grind =] theorem interp1DExtract_apply (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (z : Fin (gridCount J₀ (k + 1) + 1) → ℝ) (i : Fin (gridCount J₀ k)) :
    interp1DExtract ord J₀ hJ k z i =
      z ⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ -
        interp1DOddVal ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k))
          (interp1DDecim J₀ k z) i := by rfl
/-- Expression of `interp1DExtract` in terms of `interp1DPred` at odd indices. -/
theorem interp1DExtract_eq_sub_pred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin (gridCount J₀ (k + 1) + 1) → ℝ) (i : Fin (gridCount J₀ k)) :
    interp1DExtract ord J₀ hJ k z i =
      z ⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ -
        interp1DPred ord J₀ hJ k (interp1DDecim J₀ k z)
          ⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ := by
  rw [interp1DExtract_apply, interp1DPred_odd]

/-- 1D detail-lifting operator `E_k^{k+1}` placing zeros on even indices and `d_i` at `2i + 1`. -/
noncomputable def interp1DLiftDetail (J₀ k : ℕ) :
    (Fin (gridCount J₀ k) → ℝ) →L[ℝ] (Fin (gridCount J₀ (k + 1) + 1) → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ if hj : j.1 % 2 = 0 then 0
    else ContinuousLinearMap.proj (R := ℝ) (ι := Fin (gridCount J₀ k)) (φ := fun _ ↦ ℝ)
      ⟨j.1 / 2, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩
/-- Definitional unfolding of `interp1DLiftDetail`. -/
theorem interp1DLiftDetail_def (J₀ k : ℕ) :
    interp1DLiftDetail J₀ k = ContinuousLinearMap.pi fun j ↦ if hj : j.1 % 2 = 0 then 0
      else ContinuousLinearMap.proj (R := ℝ) (ι := Fin (gridCount J₀ k)) (φ := fun _ ↦ ℝ)
        ⟨j.1 / 2, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩ := by rfl
/-- Pointwise evaluation of `interp1DLiftDetail` at an arbitrary fine index `j`. -/
theorem interp1DLiftDetail_apply (J₀ k : ℕ) (d : Fin (gridCount J₀ k) → ℝ)
    (j : Fin (gridCount J₀ (k + 1) + 1)) :
    interp1DLiftDetail J₀ k d j = if hj : j.1 % 2 = 0 then 0
      else d ⟨j.1 / 2, by have := j.isLt; have := gridCount_succ J₀ k; omega⟩ := by
  rw [interp1DLiftDetail_def, ContinuousLinearMap.pi_apply]; split_ifs with hj <;> rfl
/-- Detail lifting vanishes on even indices. -/
@[simp, grind =] theorem interp1DLiftDetail_even (J₀ k : ℕ) (d : Fin (gridCount J₀ k) → ℝ)
    (i : Fin (gridCount J₀ k + 1)) :
    interp1DLiftDetail J₀ k d
        ⟨2 * i.1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ = 0 := by
  rw [interp1DLiftDetail_apply]; simp [show (2 * i.1) % 2 = 0 from by omega]
/-- Detail lifting places `d_i` at odd index `2i + 1`. -/
@[simp, grind =] theorem interp1DLiftDetail_odd (J₀ k : ℕ) (d : Fin (gridCount J₀ k) → ℝ)
    (i : Fin (gridCount J₀ k)) :
    interp1DLiftDetail J₀ k d
        ⟨2 * i.1 + 1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩ = d i := by
  rw [interp1DLiftDetail_apply]; simp only [show (2 * i.1 + 1) % 2 ≠ 0 from by omega, ↓reduceDIte]
  exact congrArg d (Fin.ext (by dsimp; omega))

/-- Consistency `D_{k+1}^k P_k^{k+1} = I_k`. -/
theorem interp1DDecim_comp_pred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin (gridCount J₀ k + 1) → ℝ) :
    interp1DDecim J₀ k (interp1DPred ord J₀ hJ k z) = z := by
  ext i; rw [interp1DDecim_apply, interp1DPred_even]
/-- Decimation kills lifted details: `D_{k+1}^k E_k^{k+1} = 0`. -/
theorem interp1DDecim_comp_liftDetail (J₀ k : ℕ) (d : Fin (gridCount J₀ k) → ℝ) :
    interp1DDecim J₀ k (interp1DLiftDetail J₀ k d) = 0 := by
  ext i; rw [interp1DDecim_apply, interp1DLiftDetail_even, Pi.zero_apply]
/-- Predictions carry zero details: `G_{k+1}^k P_k^{k+1} = 0`. -/
theorem interp1DExtract_comp_pred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin (gridCount J₀ k + 1) → ℝ) :
    interp1DExtract ord J₀ hJ k (interp1DPred ord J₀ hJ k z) = 0 := by
  ext i; rw [interp1DExtract_apply, interp1DPred_odd, interp1DDecim_comp_pred, sub_self,
    Pi.zero_apply]
/-- Detail extraction recovers lifted details: `G_{k+1}^k E_k^{k+1} = I`. -/
theorem interp1DExtract_comp_liftDetail (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (d : Fin (gridCount J₀ k) → ℝ) :
    interp1DExtract ord J₀ hJ k (interp1DLiftDetail J₀ k d) = d := by
  ext i; rw [interp1DExtract_apply, interp1DLiftDetail_odd, interp1DDecim_comp_liftDetail,
    interp1DOddVal_zero, sub_zero]
/-- Exact two-scale reconstruction `P_k^{k+1} D_{k+1}^k z + E_k^{k+1} G_{k+1}^k z = z`. -/
theorem interp1D_reconstruct_eq (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin (gridCount J₀ (k + 1) + 1) → ℝ) :
    interp1DPred ord J₀ hJ k (interp1DDecim J₀ k z) +
        interp1DLiftDetail J₀ k (interp1DExtract ord J₀ hJ k z) = z := by
  ext j; simp only [Pi.add_apply]; have := j.isLt; have := gridCount_succ J₀ k
  by_cases hj : j.1 % 2 = 0
  · let i : Fin (gridCount J₀ k + 1) := ⟨j.1 / 2, by omega⟩
    rw [show j = ⟨2 * i.1, by have := i.isLt; omega⟩ from Fin.ext (by simp [i]; omega),
      interp1DPred_even, interp1DLiftDetail_even, add_zero, interp1DDecim_apply]
  · let i : Fin (gridCount J₀ k) := ⟨j.1 / 2, by omega⟩
    rw [show j = ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ from Fin.ext (by simp [i]; omega),
      interp1DPred_odd, interp1DLiftDetail_odd, interp1DExtract_apply]; ring
/-- Strict dimension increase `N_k < N_{k+1}` for the 1D dyadic grids. -/
theorem interp1D_dim_lt (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    gridCount J₀ k + 1 < gridCount J₀ (k + 1) + 1 := by
  have := gridCount_pos_of_pos (lt_of_lt_of_le ord.deg_pos hJ) k; rw [gridCount_succ]; omega
/-- Exact dimension split `N_{k+1} = N_k + J_k` for the 1D dyadic grids. -/
theorem interp1D_dim_succ_eq (J₀ k : ℕ) :
    gridCount J₀ (k + 1) + 1 = (gridCount J₀ k + 1) + gridCount J₀ k := by
  rw [gridCount_succ]; omega

/-- Harten's 1D interpolatory MRF bundled as a `LinearMultiresolution`. -/
@[expose] noncomputable def interp1DMRF (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) :
    LinearMultiresolution where
  dim k := gridCount J₀ k + 1
  detailDim k := gridCount J₀ k
  dim_lt := interp1D_dim_lt ord J₀ hJ
  dim_succ_eq := interp1D_dim_succ_eq J₀
  decim := interp1DDecim J₀
  pred := interp1DPred ord J₀ hJ
  extract := interp1DExtract ord J₀ hJ
  liftDetail := interp1DLiftDetail J₀
  decim_comp_pred := interp1DDecim_comp_pred ord J₀ hJ
  decim_comp_liftDetail := interp1DDecim_comp_liftDetail J₀
  extract_comp_pred := interp1DExtract_comp_pred ord J₀ hJ
  extract_comp_liftDetail := interp1DExtract_comp_liftDetail ord J₀ hJ
  reconstruct_eq := interp1D_reconstruct_eq ord J₀ hJ

/-- Dimension `dim k` of `interp1DMRF`. -/
theorem interp1DMRF_dim (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp1DMRF ord J₀ hJ).dim k = gridCount J₀ k + 1 := rfl
/-- Detail dimension `detailDim k` of `interp1DMRF`. -/
theorem interp1DMRF_detailDim (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp1DMRF ord J₀ hJ).detailDim k = gridCount J₀ k := rfl
/-- Decimation operator of `interp1DMRF`. -/
theorem interp1DMRF_decim (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp1DMRF ord J₀ hJ).decim k = interp1DDecim J₀ k := rfl
/-- Prediction operator of `interp1DMRF`. -/
theorem interp1DMRF_pred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp1DMRF ord J₀ hJ).pred k = interp1DPred ord J₀ hJ k := rfl
/-- Detail-extraction operator of `interp1DMRF`. -/
theorem interp1DMRF_extract (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp1DMRF ord J₀ hJ).extract k = interp1DExtract ord J₀ hJ k := rfl
/-- Detail-lifting operator of `interp1DMRF`. -/
theorem interp1DMRF_liftDetail (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ) :
    (interp1DMRF ord J₀ hJ).liftDetail k = interp1DLiftDetail J₀ k := rfl

/-- Lower norm bound `‖z‖ ≤ ‖P_k^{k+1} z‖` from interpolation at even indices. -/
@[simp] theorem norm_le_interp1DPred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin (gridCount J₀ k + 1) → ℝ) : ‖z‖ ≤ ‖interp1DPred ord J₀ hJ k z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
    have h := norm_le_pi_norm (interp1DPred ord J₀ hJ k z)
      ⟨2 * i.1, by have := i.isLt; have := gridCount_succ J₀ k; omega⟩
    rwa [interp1DPred_even] at h
/-- Upper norm bound `‖P_k^{k+1} z‖ ≤ 3 * ‖z‖`. -/
@[simp] theorem interp1DPred_norm_le (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin (gridCount J₀ k + 1) → ℝ) : ‖interp1DPred ord J₀ hJ k z‖ ≤ 3 * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  rw [interp1DPred_apply]; split_ifs with hj
  · exact (norm_le_pi_norm z _).trans (by linarith [norm_nonneg z])
  · rw [Real.norm_eq_abs]; exact abs_interp1DOddVal_le ord _ _ z _
/-- Upper norm bound `‖E_k^{k+1} d‖ ≤ ‖d‖`. -/
@[simp] theorem interp1DLiftDetail_norm_le (J₀ k : ℕ) (d : Fin (gridCount J₀ k) → ℝ) :
    ‖interp1DLiftDetail J₀ k d‖ ≤ ‖d‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg d)).mpr fun j ↦ by
    rw [interp1DLiftDetail_apply]; split_ifs
    · rw [norm_zero]; exact norm_nonneg d
    · exact norm_le_pi_norm d _

end MRFOperators

section LagrangeAndDecay

private noncomputable def interp1DLocalOffset (ord : InterpOrder) (J : ℕ) (i : Fin J) : ℝ :=
  (i.1 : ℝ) + 1 / 2 - (interp1DStencilStart ord J i : ℝ)

private theorem interp1DLocalOffset_eq {ord : InterpOrder} {J : ℕ} (i : Fin J) (k : ℕ)
    (hk : interp1DStencilStart ord J i + k = i.1 := by
      simp only [interp1DStencilStart]; (try split_ifs) <;> omega) :
    interp1DLocalOffset ord J i = (k : ℝ) + 1 / 2 := by
  simp only [interp1DLocalOffset, ← hk, Nat.cast_add]; ring
private theorem eval_lagrange_basis_natCast {M : ℕ} (j : Fin (M + 1)) (τ : ℝ) :
    (Lagrange.basis Finset.univ (fun m : Fin (M + 1) ↦ (m : ℝ)) j).eval τ =
      ∏ m : Fin (M + 1),
        if m = j then (1 : ℝ) else (((j : ℝ) - (m : ℝ))⁻¹ * (τ - (m : ℝ))) := by
  let f : Fin (M + 1) → ℝ := fun m ↦
    if m = j then (1 : ℝ) else (((j : ℝ) - (m : ℝ))⁻¹ * (τ - (m : ℝ)))
  have hcongr : ∏ m ∈ Finset.univ.erase j, (Lagrange.basisDivisor (j : ℝ) (m : ℝ)).eval τ =
      ∏ m ∈ Finset.univ.erase j, f m := Finset.prod_congr rfl fun m hm ↦ by
    simp [f, (Finset.mem_erase.mp hm).1, Lagrange.basisDivisor]
  rw [Lagrange.basis, Polynomial.eval_prod, hcongr,
    ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j), show f j = 1 by simp [f], one_mul]
private theorem eval_basis_eq_of {M : ℕ} {w : Fin (M + 1) → ℝ} {τ : ℝ}
    (h : ∀ j : Fin (M + 1), w j = ∏ k : Fin (M + 1),
      if k = j then (1 : ℝ) else (((j : ℝ) - (k : ℝ))⁻¹ * (τ - (k : ℝ))))
    (m : Fin (M + 1)) :
    w m = (Lagrange.basis Finset.univ (fun r : Fin (M + 1) ↦ (r : ℝ)) m).eval τ :=
  (h m).trans (eval_lagrange_basis_natCast m τ).symm
private theorem interp1DOddWeights_eq_lagrange_basis {ord : InterpOrder} {J : ℕ}
    (hJ : ord.deg ≤ J) (i : Fin J) (m : Fin (ord.deg + 1)) :
    interp1DOddWeights ord J i m =
      (Lagrange.basis Finset.univ (fun r : Fin (ord.deg + 1) ↦ (r : ℝ)) m).eval
        (interp1DLocalOffset ord J i) := by
  have hi := i.isLt; cases ord with
  | deg1 =>
    rw [interp1DLocalOffset_eq i 0]
    exact eval_basis_eq_of (M := 1)
      (fun j ↦ by fin_cases j <;> simp [interp1DOddWeights, Fin.prod_univ_two]; norm_num) m
  | deg3 =>
    change 3 ≤ J at hJ
    (by_cases hi0 : i.1 = 0 <;>
      [ (rw [interp1DLocalOffset_eq i 0]; simp only [interp1DOddWeights, hi0, ↓reduceIte]);
        (by_cases hiR : i.1 = J - 1 <;>
          [ (rw [interp1DLocalOffset_eq i 2]; simp only [interp1DOddWeights, hiR];
             split_ifs <;> try omega);
            (rw [interp1DLocalOffset_eq i 1];
             simp only [interp1DOddWeights, hi0, hiR, ↓reduceIte]) ]) ]) <;>
      exact eval_basis_eq_of (M := 3)
        (fun j ↦ by fin_cases j <;> simp [Fin.prod_univ_four] <;> norm_num) m
  | deg5 =>
    change 5 ≤ J at hJ
    (by_cases hi0 : i.1 = 0 <;>
      [ (rw [interp1DLocalOffset_eq i 0]; simp only [interp1DOddWeights, hi0, ↓reduceIte]);
        (by_cases hi1 : i.1 = 1 <;>
          [ (rw [interp1DLocalOffset_eq i 1];
             simp only [interp1DOddWeights, hi1, one_ne_zero, ↓reduceIte]);
            (by_cases hiR2 : i.1 = J - 2 <;>
              [ (rw [interp1DLocalOffset_eq i 3]; simp only [interp1DOddWeights, hiR2];
                 split_ifs <;> try omega);
                (by_cases hiR1 : i.1 = J - 1 <;>
                  [ (rw [interp1DLocalOffset_eq i 4]; simp only [interp1DOddWeights, hiR1];
                     split_ifs <;> try omega);
                    (rw [interp1DLocalOffset_eq i 2];
                     simp only [interp1DOddWeights, hi0, hi1, hiR2, hiR1,
                       ↓reduceIte]) ]) ]) ]) ]) <;>
      exact eval_basis_eq_of (M := 5)
        (fun j ↦ by fin_cases j <;> simp [Fin.prod_univ_six] <;> norm_num) m

/-- Every odd-index prediction value equals `Lagrange.nodalReconstruct` on the `ord.deg + 1`
consecutive coarse grid nodes `[s_i * h_k, (s_i + ord.deg) * h_k]` evaluated at
`(2i + 1) * h_{k+1}`. -/
theorem interp1DOddVal_eq_nodalReconstruct (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (z : Fin (gridCount J₀ k + 1) → ℝ) (i : Fin (gridCount J₀ k)) :
    interp1DOddVal ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k)) z i =
      Lagrange.nodalReconstruct
        (fun m : Fin (ord.deg + 1) ↦
          gridPoint J₀ k ⟨interp1DStencilStart ord (gridCount J₀ k) i + m.1,
            interp1DStencilStart_add_fin_lt (hJ.trans (le_gridCount J₀ k)) i m⟩)
        (fun m : Fin (ord.deg + 1) ↦
          z ⟨interp1DStencilStart ord (gridCount J₀ k) i + m.1,
            interp1DStencilStart_add_fin_lt (hJ.trans (le_gridCount J₀ k)) i m⟩)
        (gridPoint J₀ (k + 1) ⟨2 * i.1 + 1, by
          have := i.isLt; have := gridCount_succ J₀ k; omega⟩) := by
  have hk_pos : gridStep J₀ k ≠ 0 := (gridStep_pos (lt_of_lt_of_le ord.deg_pos hJ) k).ne'
  let J := gridCount J₀ k; let hJk : ord.deg ≤ J := hJ.trans (le_gridCount J₀ k)
  let s := interp1DStencilStart ord J i; let dt := gridStep J₀ k; let t₀ := (s : ℝ) * dt
  let v : Fin (ord.deg + 1) → ℝ := fun m ↦ z ⟨s + m.1, interp1DStencilStart_add_fin_lt hJk i m⟩
  have hnodes : (fun m : Fin (ord.deg + 1) ↦ gridPoint J₀ k
      ⟨s + m.1, interp1DStencilStart_add_fin_lt hJk i m⟩) =
      fun m : Fin (ord.deg + 1) ↦ t₀ + dt * (m : ℝ) := by
    ext m; rw [gridPoint_eq_mul_gridStep]; simp only [t₀, dt, Nat.cast_add]; ring
  have ht : gridPoint J₀ (k + 1) ⟨2 * i.1 + 1, by
      have := i.isLt; have := gridCount_succ J₀ k; omega⟩ =
      t₀ + dt * interp1DLocalOffset ord J i := by
    rw [gridPoint_odd]; simp only [t₀, dt, interp1DLocalOffset, s, J]; ring
  rw [hnodes, ht, Lagrange.nodalReconstruct_affine hk_pos v, interp1DOddVal_eq_sum,
    Lagrange.nodalReconstruct_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [smul_eq_mul, interp1DOddWeights_eq_lagrange_basis hJk i m]

private theorem gridPoint_stencil_inj {ord : InterpOrder} {J₀ : ℕ} (hJ : ord.deg ≤ J₀)
    (k : ℕ) (i : Fin (gridCount J₀ k)) : Function.Injective fun m : Fin (ord.deg + 1) ↦
      gridPoint J₀ k ⟨interp1DStencilStart ord (gridCount J₀ k) i + m.1,
        interp1DStencilStart_add_fin_lt (hJ.trans (le_gridCount J₀ k)) i m⟩ := fun a b hab ↦ by
  have hk_pos : 0 < gridStep J₀ k := gridStep_pos (lt_of_lt_of_le ord.deg_pos hJ) k
  simp only [gridPoint_eq_mul_gridStep] at hab
  exact Fin.ext (Nat.add_left_cancel (by exact_mod_cast mul_right_cancel₀ hk_pos.ne' hab))

/-- Odd-index prediction reproduces every real polynomial `p` of degree at most `ord.deg`. -/
theorem interp1DOddVal_eval_poly (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    {p : ℝ[X]} (hp : p.natDegree ≤ ord.deg) (i : Fin (gridCount J₀ k)) :
    interp1DOddVal ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k))
        (fun j ↦ p.eval (gridPoint J₀ k j)) i =
      p.eval (gridPoint J₀ (k + 1) ⟨2 * i.1 + 1, by
        have := i.isLt; have := gridCount_succ J₀ k; omega⟩) := by
  rw [interp1DOddVal_eq_nodalReconstruct ord J₀ hJ]
  exact Lagrange.nodalReconstruct_eval_poly (gridPoint_stencil_inj hJ k i) hp _

/-- Iterated decimation restricts fine-grid evaluations directly to coarse-grid evaluations:
`D_L^k (eval_L u) = eval_k u`. -/
theorem interp1DMRF_decimIter_eval (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {k L : ℕ} (hkL : k ≤ L) (u : ℝ → ℝ) :
    (interp1DMRF ord J₀ hJ).decimIter k L hkL (fun j ↦ u (gridPoint J₀ L j)) =
      fun i ↦ u (gridPoint J₀ k i) := by
  induction L with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkL
    simp only [LinearMultiresolution.decimIter_self, ContinuousLinearMap.id_apply]; rfl
  | succ L ih =>
    rcases eq_or_lt_of_le hkL with rfl | hlt
    · simp only [LinearMultiresolution.decimIter_self, ContinuousLinearMap.id_apply]; rfl
    · rw [LinearMultiresolution.decimIter_succ_right _ (Nat.lt_succ_iff.mp hlt),
        ContinuousLinearMap.comp_apply]
      exact (congrArg _ (interp1DDecim_eval J₀ L u)).trans (ih _)

/-- Multiscale detail extraction on fine-grid evaluations `eval_L u` reduces to single-step
extraction on level `k + 1`. -/
theorem interp1D_detailMap_eq_extract (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {k L : ℕ} (hkL : k + 1 ≤ L) (u : ℝ → ℝ) :
    (interp1DMRF ord J₀ hJ).detailMap k L hkL (fun j ↦ u (gridPoint J₀ L j)) =
      interp1DExtract ord J₀ hJ k (fun j ↦ u (gridPoint J₀ (k + 1) j)) := by
  rw [LinearMultiresolution.detailMap_apply, interp1DMRF_decimIter_eval]; rfl

/-- Exact vanishing of multiresolution details on evaluations of polynomials of degree at most
`ord.deg`: `detailMap k L (eval_L p) = 0` for all `k + 1 ≤ L`. -/
theorem interp1D_detailMap_poly_eq_zero (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {k L : ℕ} (hkL : k + 1 ≤ L) {p : ℝ[X]} (hp : p.natDegree ≤ ord.deg) :
    (interp1DMRF ord J₀ hJ).detailMap k L hkL (fun j ↦ p.eval (gridPoint J₀ L j)) = 0 := by
  refine (interp1D_detailMap_eq_extract ord J₀ hJ hkL (fun x ↦ p.eval x)).trans ?_
  change interp1DExtract ord J₀ hJ k (fun j ↦ p.eval (gridPoint J₀ (k + 1) j)) =
    (0 : Fin (gridCount J₀ k) → ℝ)
  ext i; rw [interp1DExtract_apply, interp1DDecim_eval J₀ k (fun x ↦ p.eval x),
    interp1DOddVal_eval_poly ord J₀ hJ k hp i, sub_self, Pi.zero_apply]

private theorem stencil_interval_props (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (i : Fin (gridCount J₀ k)) :
    let J := gridCount J₀ k; let hJk : ord.deg ≤ J := hJ.trans (le_gridCount J₀ k)
    let s := interp1DStencilStart ord J i
    let a := gridPoint J₀ k ⟨s, by have := interp1DStencilStart_add_deg_le hJk i; omega⟩
    let b := gridPoint J₀ k ⟨s + ord.deg, by have := interp1DStencilStart_add_deg_le hJk i; omega⟩
    a < b ∧ Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 ∧ b - a = (2 * ord.deg : ℝ) * gridStep J₀ (k + 1) ∧
      (∀ m : Fin (ord.deg + 1),
        gridPoint J₀ k ⟨s + m.1, interp1DStencilStart_add_fin_lt hJk i m⟩ ∈ Set.Icc a b) ∧
      gridPoint J₀ (k + 1) ⟨2 * i.1 + 1, by
        have := i.isLt; have := gridCount_succ J₀ k; omega⟩ ∈ Set.Icc a b := by
  intro J hJk s a b
  have hk_pos : 0 < gridStep J₀ k := gridStep_pos (lt_of_lt_of_le ord.deg_pos hJ) k
  refine ⟨?_, Set.Icc_subset_Icc (gridPoint_mem_Icc J₀ k _).1 (gridPoint_mem_Icc J₀ k _).2,
    ?_, fun m ↦ ?_, ?_⟩
  · simp only [a, b, gridPoint_eq_mul_gridStep, Nat.cast_add]
    nlinarith [(Nat.cast_pos (α := ℝ)).mpr ord.deg_pos]
  · simp only [a, b, gridPoint_eq_mul_gridStep, gridStep_succ, Nat.cast_add]; ring
  · simp only [a, b, gridPoint_eq_mul_gridStep, Set.mem_Icc, Nat.cast_add]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) m.1,
      show (m.1 : ℝ) ≤ ord.deg from by exact_mod_cast Nat.le_of_lt_succ m.isLt]
  · rw [gridPoint_odd]; simp only [a, b, gridPoint_eq_mul_gridStep, Set.mem_Icc, Nat.cast_add]
    have h1 : (s : ℝ) ≤ i.1 := by exact_mod_cast interp1DStencilStart_le hJk i
    have h2 : (i.1 : ℝ) + 1 ≤ s + ord.deg := by
      exact_mod_cast lt_interp1DStencilStart_add_deg hJk i
    constructor <;> nlinarith

private theorem norm_iteratedDerivWithin_Icc_le {u : ℝ → ℝ} {a b B : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1) {n : ℕ} (hu : ContDiffOn ℝ n u (Set.Icc (0 : ℝ) 1))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin n u (Set.Icc (0 : ℝ) 1) t| ≤ B) :
    ∀ r ∈ Set.Icc a b, ‖iteratedDerivWithin n u (Set.Icc a b) r‖ ≤ B := fun r hr ↦ by
  rw [Real.norm_eq_abs, show iteratedDerivWithin n u (Set.Icc a b) r =
    iteratedDerivWithin n u (Set.Icc (0 : ℝ) 1) r from congrArg (· fun _ ↦ 1)
      (iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab)
        (uniqueDiffOn_Icc zero_lt_one) hu hr)]
  exact hB r (hsub hr)

/-- High-order detail decay: for `u ∈ C^{n+1}([0, 1])` with
`|u^{(n+1)}| ≤ B`, the level-`k` detail coefficients of `eval_L u` satisfy
`‖d^k‖ ≤ (B / (n + 1)! * (2n)^{n+1}) * h_{k+1}^{n+1}` for all `k + 1 ≤ L`. -/
theorem interp1D_detailMap_norm_le_of_contDiffOn (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) {k L : ℕ} (hkL : k + 1 ≤ L) {u : ℝ → ℝ} {B : ℝ}
    (hu : ContDiffOn ℝ (ord.deg + 1 : ℕ) u (Set.Icc (0 : ℝ) 1))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin (ord.deg + 1) u (Set.Icc (0 : ℝ) 1) t| ≤ B) :
    ‖(interp1DMRF ord J₀ hJ).detailMap k L hkL (fun j ↦ u (gridPoint J₀ L j))‖ ≤
      (B / ((ord.deg + 1).factorial : ℝ) * (2 * ord.deg : ℝ) ^ (ord.deg + 1)) *
        (gridStep J₀ (k + 1)) ^ (ord.deg + 1) := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Set.left_mem_Icc.mpr zero_le_one))
  have hk1 := (gridStep_pos (lt_of_lt_of_le ord.deg_pos hJ) (k + 1)).le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun (i : Fin (gridCount J₀ k)) ↦ ?_
  have hpt := congrFun (interp1D_detailMap_eq_extract ord J₀ hJ hkL u) i
  rw [Real.norm_eq_abs, hpt, interp1DExtract_apply, interp1DDecim_eval,
    interp1DOddVal_eq_nodalReconstruct ord J₀ hJ]
  obtain ⟨hab, hsub, hdiff, hnodes, ht_mem⟩ := stencil_interval_props ord J₀ hJ k i
  have hrem := Lagrange.norm_sub_nodalReconstruct_le_pow hab (gridPoint_stencil_inj hJ k i)
    hnodes (hu.mono hsub) (norm_iteratedDerivWithin_Icc_le hab hsub hu hB) ht_mem
  rw [Real.norm_eq_abs, hdiff, mul_pow] at hrem; linarith

/-- Quadratic (`O(h_{k+1}^2)`) detail decay for functions merely in `C^2([0, 1])`, holding
uniformly for all interpolation degrees `ord ∈ {deg1, deg3, deg5}`. -/
theorem interp1D_detailMap_norm_le_of_contDiffOn_two (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) {k L : ℕ} (hkL : k + 1 ≤ L) {u : ℝ → ℝ} {B : ℝ}
    (hu : ContDiffOn ℝ (2 : ℕ) u (Set.Icc (0 : ℝ) 1))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin 2 u (Set.Icc (0 : ℝ) 1) t| ≤ B) :
    ‖(interp1DMRF ord J₀ hJ).detailMap k L hkL (fun j ↦ u (gridPoint J₀ L j))‖ ≤
      (2 * B * (2 * ord.deg : ℝ) ^ 2) * (gridStep J₀ (k + 1)) ^ 2 := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Set.left_mem_Icc.mpr zero_le_one))
  have hk1 := (gridStep_pos (lt_of_lt_of_le ord.deg_pos hJ) (k + 1)).le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun (i : Fin (gridCount J₀ k)) ↦ ?_
  have hpt := congrFun (interp1D_detailMap_eq_extract ord J₀ hJ hkL u) i
  rw [Real.norm_eq_abs, hpt, interp1DExtract_apply, interp1DDecim_eval]
  let J := gridCount J₀ k; let hJk : ord.deg ≤ J := hJ.trans (le_gridCount J₀ k)
  let s := interp1DStencilStart ord J i
  let a := gridPoint J₀ k ⟨s, by have := interp1DStencilStart_add_deg_le hJk i; omega⟩
  let b := gridPoint J₀ k ⟨s + ord.deg, by have := interp1DStencilStart_add_deg_le hJk i; omega⟩
  let t := gridPoint J₀ (k + 1) ⟨2 * i.1 + 1, by
    have := i.isLt; have := gridCount_succ J₀ k; omega⟩
  obtain ⟨hab, hsub, hdiff, hnodes, ht_mem⟩ := stencil_interval_props ord J₀ hJ k i
  let ξ₂ : Fin 2 → ℝ := ![a, b]
  have hξ₂_inj : Function.Injective ξ₂ := fun r₁ r₂ hr ↦ by
    fin_cases r₁ <;> fin_cases r₂ <;>
      first | rfl | exact absurd hr hab.ne | exact absurd hr.symm hab.ne
  have hξ₂_mem : ∀ r : Fin 2, ξ₂ r ∈ Set.Icc a b := fun r ↦ by
    fin_cases r <;> [exact Set.left_mem_Icc.mpr hab.le; exact Set.right_mem_Icc.mpr hab.le]
  let p₁ : ℝ[X] := Lagrange.interpolate Finset.univ ξ₂ (fun r ↦ u (ξ₂ r))
  have hp₁_deg : p₁.natDegree ≤ ord.deg := by
    have hlt := Lagrange.degree_interpolate_lt (s := Finset.univ)
      (fun r ↦ u (ξ₂ r)) hξ₂_inj.injOn
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    by_cases hp0 : p₁ = 0; · simp [hp0]
    rw [Polynomial.degree_eq_natDegree hp0] at hlt
    exact (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)).trans ord.deg_pos
  have hp₁_eval (x : ℝ) : p₁.eval x = Lagrange.nodalReconstruct ξ₂ (fun r ↦ u (ξ₂ r)) x := by
    dsimp only [p₁]; rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      Lagrange.nodalReconstruct_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul]; ring
  have hrem : ∀ x ∈ Set.Icc a b, |u x - p₁.eval x| ≤ B / 2 * (b - a) ^ 2 := fun x hx ↦ by
    have hr := Lagrange.norm_sub_nodalReconstruct_le_pow (M := 1) hab hξ₂_inj hξ₂_mem
      (hu.mono hsub) (norm_iteratedDerivWithin_Icc_le hab hsub hu hB) hx
    rw [Real.norm_eq_abs, ← hp₁_eval x] at hr
    exact hr.trans_eq (by dsimp only [a, b, s, J]; norm_num)
  have hsplit : u t - interp1DOddVal ord J hJk (fun j ↦ u (gridPoint J₀ k j)) i =
      (u t - p₁.eval t) - interp1DOddVal ord J hJk
        ((fun j ↦ u (gridPoint J₀ k j)) - fun j ↦ p₁.eval (gridPoint J₀ k j)) i := by
    rw [interp1DOddVal_sub, interp1DOddVal_eval_poly ord J₀ hJ k hp₁_deg i]; ring
  have htri := (abs_sub _ _).trans (add_le_add (hrem t ht_mem)
    (abs_interp1DOddVal_le_of_bound ord J hJk
      ((fun j ↦ u (gridPoint J₀ k j)) - fun j ↦ p₁.eval (gridPoint J₀ k j)) i
      (by positivity) fun m ↦ hrem _ (hnodes m)))
  rw [← hsplit] at htri; exact htri.trans_eq (by rw [hdiff, mul_pow]; ring)

end LagrangeAndDecay

end Papers.arxiv_2207_12136
