module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Tsygvintsev, "On some collinear
   configurations in the planar three-body problem", arXiv:2211.02512 (v1),
   https://arxiv.org/abs/2211.02512v1, DOI: https://doi.org/10.1088/1361-6544/ad073d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NBodyConservation.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Planar Three-Body Wintner–Conley Coordinates and Syzygies

Foundational Wintner–Conley coordinates $w_k = m_k z_k = X_k + i Y_k$, position matrix $X$,
planar area determinant $\Delta_1$, syzygy/collinearity equivalences, and the linear matrix ODE
$\ddot X = A X$ for the planar Newtonian three-body problem, supporting Tsygvintsev's *On some
collinear configurations in the planar three-body problem*.

## Main declarations

- `invCubeDist`, `isCollisionFree_fin_three_of_norm_pos`, `wintnerCoord`, `wintnerMat`,
  `posAreaDet`, `hasDerivAt_matrix_iff`, `hasDerivWithinAt_matrix_iff`, `hasDerivAt_wintnerMat`,
  `hasDerivAt_posAreaDet`.
- `IsSyzygy`, `IsCollinearOrigin`, `IsGeneralisedSyzygy`, `IsGeneralisedSyzygy.wintnerCoord_iff`,
  `posAreaDet_eq_zero_iff_isCollinearOrigin`, `posAreaDet_eq_zero_iff_isSyzygy`,
  `isGeneralisedSyzygy_iff_posAreaDet_eq_zero`.
- `isNewtonianSolutionOn_fin_three_complex_iff`, `wintnerForceMat`, `wintnerForceBasis`,
  `wintnerForceMat_eq_sum`, `linearIndependent_wintnerForceBasis`, `neg_sum_wintnerForceBasis`,
  `trace_wintnerForceMat`, `hasDerivAt_deriv_wintnerMat`.

## Source correspondence

From `arxiv29sep.tex`: `\eqref{PLC}`–`\eqref{EQ}` (`Def \ref{D}`,
`\eqref{bnb}`–`\eqref{EQ}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_02512

open Dynamics PaperLib.Dynamics

/-! ### Inverse-cubed distances and Wintner–Conley coordinates -/

section InvCubeDistAndWintnerCoord

/-- Inverse-cubed mutual distances $(\|z_2 - z_1\|^{-3}, \|z_0 - z_2\|^{-3}, \|z_1 - z_0\|^{-3})$
of $z : \mathrm{Fin}\, 3 \to \mathbb{C}$. -/
noncomputable def invCubeDist (z : Fin 3 → ℂ) : Fin 3 → ℝ :=
  ![1 / ‖z 2 - z 1‖ ^ 3, 1 / ‖z 0 - z 2‖ ^ 3, 1 / ‖z 1 - z 0‖ ^ 3]

lemma invCubeDist_def (z : Fin 3 → ℂ) :
    invCubeDist z = ![1 / ‖z 2 - z 1‖ ^ 3, 1 / ‖z 0 - z 2‖ ^ 3, 1 / ‖z 1 - z 0‖ ^ 3] := by rfl
@[simp, grind =] lemma invCubeDist_apply_zero (z : Fin 3 → ℂ) :
    invCubeDist z 0 = 1 / ‖z 2 - z 1‖ ^ 3 := by rfl
@[simp, grind =] lemma invCubeDist_apply_one (z : Fin 3 → ℂ) :
    invCubeDist z 1 = 1 / ‖z 0 - z 2‖ ^ 3 := by rfl
@[simp, grind =] lemma invCubeDist_apply_two (z : Fin 3 → ℂ) :
    invCubeDist z 2 = 1 / ‖z 1 - z 0‖ ^ 3 := by rfl

lemma invCubeDist_pos {z : Fin 3 → ℂ} (hz : IsCollisionFree z) (k : Fin 3) :
    0 < invCubeDist z k := by
  fin_cases k <;> exact div_pos one_pos (pow_pos (hz.norm_sub_pos (by decide)) 3)

lemma invCubeDist_ne_zero {z : Fin 3 → ℂ} (hz : IsCollisionFree z) (k : Fin 3) :
    invCubeDist z k ≠ 0 := (invCubeDist_pos hz k).ne'

/-- A planar three-body configuration $z : \mathrm{Fin}\, 3 \to \mathbb{C}$ is collision-free
whenever all three pairwise distances are strictly positive. -/
theorem isCollisionFree_fin_three_of_norm_pos {z : Fin 3 → ℂ}
    (h21 : 0 < ‖z 2 - z 1‖) (h02 : 0 < ‖z 0 - z 2‖) (h10 : 0 < ‖z 1 - z 0‖) :
    IsCollisionFree z := by
  rw [isCollisionFree_iff]
  intro a b hab heq
  have hzero : ‖z a - z b‖ = 0 := by rw [heq, sub_self, norm_zero]
  match a, b with
  | 0, 0 | 1, 1 | 2, 2 => exact hab rfl
  | 0, 1 => rw [norm_sub_rev] at hzero; linarith
  | 1, 0 => linarith
  | 0, 2 => linarith
  | 2, 0 => rw [norm_sub_rev] at hzero; linarith
  | 1, 2 => rw [norm_sub_rev] at hzero; linarith
  | 2, 1 => linarith

lemma continuousOn_invCubeDist_of_isNewtonianSolutionOn {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    {I : Set ℝ} (hsol : IsNewtonianSolutionOn m z I) (k : Fin 3) :
    ContinuousOn (fun s ↦ invCubeDist (z s) k) I := fun t ht ↦ by
  have hc (j : Fin 3) := (hsol.differentiableAt ht j).continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  fin_cases k <;> exact continuousAt_const.div (((hc _).sub (hc _)).norm.pow 3)
    (pow_ne_zero 3 ((hsol.isCollisionFree ht).norm_sub_ne_zero (by decide)))

/-- Mass-weighted Wintner–Conley coordinates $w_k = m_k z_k$ for $k \in \mathrm{Fin}\, 3$. -/
noncomputable def wintnerCoord (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ := fun k ↦ m k • z k

lemma wintnerCoord_def (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    wintnerCoord m z = fun k ↦ m k • z k := by rfl
@[simp, grind =] lemma wintnerCoord_apply (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) (k : Fin 3) :
    wintnerCoord m z k = m k • z k := by rfl
@[simp, grind =] lemma wintnerCoord_one (z : Fin 3 → ℂ) :
    wintnerCoord (fun _ ↦ (1 : ℝ)) z = z := by ext k; simp

lemma sum_wintnerCoord_eq_linearMomentum (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    ∑ k, wintnerCoord m z k = linearMomentum m z := by rw [linearMomentum_def]; rfl

lemma wintnerCoord_two_eq_neg {m : Fin 3 → ℝ} {z : Fin 3 → ℂ} (hP : linearMomentum m z = 0) :
    wintnerCoord m z 2 = -(wintnerCoord m z 0 + wintnerCoord m z 1) :=
  eq_neg_of_add_eq_zero_right <| by
    simpa only [Fin.sum_univ_three, add_assoc] using
      (sum_wintnerCoord_eq_linearMomentum m z).trans hP

lemma hasDerivAt_wintnerCoord (m : Fin 3 → ℝ) {z : ℝ → Fin 3 → ℂ} {v : ℂ} {t : ℝ} {k : Fin 3}
    (hz : HasDerivAt (fun s ↦ z s k) v t) :
    HasDerivAt (fun s ↦ wintnerCoord m (z s) k) (m k • v) t := hz.const_smul (m k)

lemma deriv_wintnerCoord (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) (t : ℝ) (k : Fin 3) :
    deriv (fun s ↦ wintnerCoord m (z s) k) t =
      wintnerCoord m (fun j ↦ deriv (fun u ↦ z u j) t) k := by
  simpa only [wintnerCoord_apply] using deriv_fun_const_smul_field (m k) (fun s ↦ z s k) (x := t)

lemma hasDerivAt_deriv_wintnerCoord {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I) (k : Fin 3) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ wintnerCoord m (z u) k) s)
      (m k • newtonianGrad m (z t) k) t :=
  ((hsol.hasDerivAt_deriv ht k).const_smul (m k)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      change deriv (fun u ↦ wintnerCoord m (z u) k) s = m k • deriv (fun u ↦ z u k) s
      rw [deriv_wintnerCoord, wintnerCoord_apply])

/-- Vanishing mass moment along an order-connected interval forces vanishing linear momentum at
every point in $I$ when $I$ is nontrivial at $t$. -/
theorem linearMomentum_deriv_eq_zero_of_linearMomentum_eq_zero {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hI : I.OrdConnected) (hsol : IsNewtonianSolutionOn m q I)
    (hP : ∀ s ∈ I, linearMomentum m (q s) = 0) {t : ℝ} (ht : t ∈ I) (hnt : ∃ s ∈ I, s ≠ t) :
    linearMomentum m (fun k ↦ deriv (fun u ↦ q u k) t) = 0 := by
  obtain ⟨s, hs, hst⟩ := hnt
  have heq := linearMomentum_pos_eq_of_isNewtonianSolutionOn hI hsol hs ht
  rw [hP s hs, hP t ht, zero_add] at heq
  exact (smul_eq_zero.mp heq.symm).resolve_left (sub_ne_zero.mpr hst)

end InvCubeDistAndWintnerCoord

/-! ### Wintner–Conley position matrix and planar area determinant -/

section WintnerMatrixAndAreaDet

/-- The $2 \times 2$ real Wintner–Conley position matrix
$\begin{bmatrix} X_0 & Y_0 \\ X_1 & Y_1 \end{bmatrix}$ with $w_k = X_k + i Y_k = m_k z_k$. -/
noncomputable def wintnerMat (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(wintnerCoord m z 0).re, (wintnerCoord m z 0).im],
              ![(wintnerCoord m z 1).re, (wintnerCoord m z 1).im]]

lemma wintnerMat_def (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    wintnerMat m z =
      Matrix.of ![![(wintnerCoord m z 0).re, (wintnerCoord m z 0).im],
                  ![(wintnerCoord m z 1).re, (wintnerCoord m z 1).im]] := by rfl
@[simp, grind =] lemma wintnerMat_zero_zero (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    wintnerMat m z 0 0 = (wintnerCoord m z 0).re := by rfl
@[simp, grind =] lemma wintnerMat_zero_one (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    wintnerMat m z 0 1 = (wintnerCoord m z 0).im := by rfl
@[simp, grind =] lemma wintnerMat_one_zero (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    wintnerMat m z 1 0 = (wintnerCoord m z 1).re := by rfl
@[simp, grind =] lemma wintnerMat_one_one (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    wintnerMat m z 1 1 = (wintnerCoord m z 1).im := by rfl

lemma wintnerMat_wintnerCoord_one (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    wintnerMat (fun _ ↦ (1 : ℝ)) (wintnerCoord m z) = wintnerMat m z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Characterization of `HasDerivAt` for matrix-valued curves by entrywise differentiation. -/
theorem hasDerivAt_matrix_iff {α β : Type*}
    {M : ℝ → Matrix α β ℝ} {M' : Matrix α β ℝ} {t : ℝ} :
    HasDerivAt M M' t ↔ ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  exact Asymptotics.isLittleOTVS_pi.trans (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi)

/-- Characterization of `HasDerivWithinAt` for matrix-valued curves by entrywise
differentiation. -/
theorem hasDerivWithinAt_matrix_iff {α β : Type*}
    {M : ℝ → Matrix α β ℝ} {M' : Matrix α β ℝ} {I : Set ℝ} {t : ℝ} :
    HasDerivWithinAt M M' I t ↔ ∀ i j, HasDerivWithinAt (fun s ↦ M s i j) (M' i j) I t := by
  simp only [HasDerivWithinAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  exact Asymptotics.isLittleOTVS_pi.trans (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi)

/-- Entrywise differentiation of the Wintner–Conley position matrix `wintnerMat`. -/
theorem hasDerivAt_wintnerMat (m : Fin 3 → ℝ) {z : ℝ → Fin 3 → ℂ} {v : Fin 3 → ℂ} {t : ℝ}
    (hz0 : HasDerivAt (fun s ↦ z s 0) (v 0) t) (hz1 : HasDerivAt (fun s ↦ z s 1) (v 1) t) :
    HasDerivAt (fun s ↦ wintnerMat m (z s)) (wintnerMat m v) t := by
  have hw0 := hasDerivAt_wintnerCoord m hz0; have hw1 := hasDerivAt_wintnerCoord m hz1
  rw [hasDerivAt_matrix_iff]; intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, wintnerMat_zero_zero,
    wintnerMat_zero_one, wintnerMat_one_zero, wintnerMat_one_one]
  exacts [Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw0,
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw0,
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw1,
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw1]

/-- Determinant $\Delta_1(m, z) = \det X = X_0 Y_1 - Y_0 X_1$ of the Wintner–Conley matrix. -/
noncomputable def posAreaDet (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) : ℝ := (wintnerMat m z).det

lemma posAreaDet_def (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) : posAreaDet m z = (wintnerMat m z).det := by
  rfl

/-- Exact algebraic relation $\Delta_1(m, z) = m_0 m_1\,\omega(z_0, z_1)$ between `posAreaDet` and
`Dynamics.complexAreaCLM`. -/
theorem posAreaDet_eq_complexAreaCLM (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    posAreaDet m z = m 0 * m 1 * complexAreaCLM (z 0) (z 1) := by
  rw [posAreaDet_def, Matrix.det_fin_two, wintnerMat_zero_zero, wintnerMat_one_one,
    wintnerMat_zero_one, wintnerMat_one_zero]
  simp only [wintnerCoord_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, complexAreaCLM_apply]; ring

@[simp, grind =] lemma posAreaDet_wintnerCoord_one (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    posAreaDet (fun _ ↦ (1 : ℝ)) (wintnerCoord m z) = posAreaDet m z := by
  rw [posAreaDet_def, posAreaDet_def, wintnerMat_wintnerCoord_one]

/-- Time derivative of $s \mapsto \Delta_1(m, z(s))$ as $\mathrm{Tr}(X(v) \widetilde{X(z(t))})$. -/
theorem hasDerivAt_posAreaDet (m : Fin 3 → ℝ) {z : ℝ → Fin 3 → ℂ} {v : Fin 3 → ℂ} {t : ℝ}
    (hz0 : HasDerivAt (fun s ↦ z s 0) (v 0) t) (hz1 : HasDerivAt (fun s ↦ z s 1) (v 1) t) :
    HasDerivAt (fun s ↦ posAreaDet m (z s))
      ((wintnerMat m v * (wintnerMat m (z t)).adjugate).trace) t := by
  have hX := hasDerivAt_matrix_iff.mp (hasDerivAt_wintnerMat m hz0 hz1)
  have hdet : HasDerivAt (fun s ↦ posAreaDet m (z s))
      ((wintnerMat m v 0 0 * wintnerMat m (z t) 1 1 +
          wintnerMat m (z t) 0 0 * wintnerMat m v 1 1) -
        (wintnerMat m v 0 1 * wintnerMat m (z t) 1 0 +
          wintnerMat m (z t) 0 1 * wintnerMat m v 1 0)) t := by
    simpa only [posAreaDet_def, Matrix.det_fin_two] using
      ((hX 0 0).fun_mul (hX 1 1)).fun_sub ((hX 0 1).fun_mul (hX 1 0))
  refine hdet.congr_deriv ?_
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; ring

lemma continuousOn_posAreaDet_of_isNewtonianSolutionOn {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    {I : Set ℝ} (hsol : IsNewtonianSolutionOn m z I) :
    ContinuousOn (fun s ↦ posAreaDet m (z s)) I := fun t ht ↦
  (hasDerivAt_posAreaDet m (v := fun k ↦ deriv (fun u ↦ z u k) t)
    (hsol.differentiableAt ht 0).hasDerivAt
    (hsol.differentiableAt ht 1).hasDerivAt).continuousAt.continuousWithinAt

end WintnerMatrixAndAreaDet

/-! ### Syzygies, collinearity with the origin, and generalised syzygies -/

section SyzygyAndCollinearity

/-- A planar configuration $q : \mathrm{Fin}\, 3 \to \mathbb{C}$ forms a **syzygy** if its three
positions are $\mathbb{R}$-collinear. -/
def IsSyzygy (q : Fin 3 → ℂ) : Prop := Collinear ℝ (Set.range q)
lemma isSyzygy_def (q : Fin 3 → ℂ) : IsSyzygy q = Collinear ℝ (Set.range q) := by rfl
@[simp, grind =] lemma isSyzygy_iff {q : Fin 3 → ℂ} :
    IsSyzygy q ↔ Collinear ℝ (Set.range q) := by rfl

/-- A planar triplet $q : \mathrm{Fin}\, 3 \to \mathbb{C}$ is **collinear with the origin** if
`insert (0 : ℂ) (Set.range q)` is $\mathbb{R}$-collinear. -/
def IsCollinearOrigin (q : Fin 3 → ℂ) : Prop := Collinear ℝ (insert (0 : ℂ) (Set.range q))
lemma isCollinearOrigin_def (q : Fin 3 → ℂ) :
    IsCollinearOrigin q = Collinear ℝ (insert (0 : ℂ) (Set.range q)) := by rfl
@[simp, grind =] lemma isCollinearOrigin_iff {q : Fin 3 → ℂ} :
    IsCollinearOrigin q ↔ Collinear ℝ (insert (0 : ℂ) (Set.range q)) := by rfl

lemma IsCollinearOrigin.isSyzygy {q : Fin 3 → ℂ} (hq : IsCollinearOrigin q) : IsSyzygy q :=
  hq.subset (Set.subset_insert _ _)

/-- Characterization of origin collinearity via vanishing pairwise complex areas on
$\mathrm{Fin}\, 3$. -/
theorem isCollinearOrigin_iff_complexAreaCLM {q : Fin 3 → ℂ} :
    IsCollinearOrigin q ↔ ∀ i j : Fin 3, complexAreaCLM (q i) (q j) = 0 := by
  rw [isCollinearOrigin_iff, collinear_insert_zero_iff_complexAreaCLM_eq_zero]
  exact ⟨fun h i j ↦ h (q i) (Set.mem_range_self i) (q j) (Set.mem_range_self j),
    fun h _ ⟨i, hi⟩ _ ⟨j, hj⟩ ↦ hi ▸ hj ▸ h i j⟩

/-- Invariance of `IsCollinearOrigin` under mass scaling `wintnerCoord` for nonzero masses. -/
@[grind =] theorem isCollinearOrigin_wintnerCoord_iff {m : Fin 3 → ℝ}
    (hm : ∀ k, m k ≠ 0) {q : Fin 3 → ℂ} :
    IsCollinearOrigin (wintnerCoord m q) ↔ IsCollinearOrigin q := by
  simp only [isCollinearOrigin_iff_complexAreaCLM, wintnerCoord_apply, map_smul, smul_apply,
    smul_eq_mul]
  exact forall₂_congr fun i j ↦ by
    rw [mul_eq_zero, mul_eq_zero, or_iff_right (hm i), or_iff_right (hm j)]

/-- When `totalMass m ≠ 0` and `linearMomentum m q = 0`, collinearity is equivalent to collinearity
with the origin. -/
theorem isSyzygy_iff_isCollinearOrigin_of_linearMomentum_eq_zero {m : Fin 3 → ℝ}
    (hM : totalMass m ≠ 0) {q : Fin 3 → ℂ} (hP : linearMomentum m q = 0) :
    IsSyzygy q ↔ IsCollinearOrigin q := by
  refine ⟨fun hsyz ↦ ?_, IsCollinearOrigin.isSyzygy⟩
  rw [isSyzygy_iff, collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3))] at hsyz
  obtain ⟨v, hv⟩ := hsyz; choose r hr using fun k : Fin 3 ↦ hv (q k) (Set.mem_range_self k)
  have hcomb : (∑ k : Fin 3, m k * r k) • v + totalMass m • q 0 = 0 := by
    calc (∑ k : Fin 3, m k * r k) • v + totalMass m • q 0
        = ∑ k : Fin 3, m k • (r k • v +ᵥ q 0) := by
            simp only [vadd_eq_add, smul_add, Finset.sum_add_distrib, Finset.sum_smul,
              totalMass_def, smul_smul]
      _ = ∑ k : Fin 3, m k • q k := Finset.sum_congr rfl fun k _ ↦ by rw [← hr k]
      _ = 0 := by rwa [← linearMomentum_def]
  have hq0 : q 0 = (-((∑ k : Fin 3, m k * r k) / totalMass m)) • v := by
    rw [← inv_smul_smul₀ hM (q 0), eq_neg_of_add_eq_zero_right hcomb, smul_neg, smul_smul,
      ← neg_smul, div_eq_inv_mul]
  rw [isCollinearOrigin_iff, collinear_iff_of_mem (Set.mem_insert (0 : ℂ) (Set.range q))]
  refine ⟨v, fun p hp ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hp with rfl | ⟨k, rfl⟩
  · exact ⟨0, by simp⟩
  · exact ⟨r k - (∑ j : Fin 3, m j * r j) / totalMass m, by
      rw [hr k, vadd_eq_add, vadd_eq_add, add_zero, hq0, sub_smul, neg_smul, ← sub_eq_add_neg]⟩

/-- When all masses are nonzero and `linearMomentum m q = 0`, collinearity with the origin is
equivalent to vanishing of `posAreaDet m q`. -/
theorem posAreaDet_eq_zero_iff_isCollinearOrigin {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    {q : Fin 3 → ℂ} (hP : linearMomentum m q = 0) :
    posAreaDet m q = 0 ↔ IsCollinearOrigin q := by
  rw [posAreaDet_eq_complexAreaCLM, mul_assoc, mul_eq_zero, or_iff_right (hm 0), mul_eq_zero,
    or_iff_right (hm 1), isCollinearOrigin_iff_complexAreaCLM]
  refine ⟨fun h01 i j ↦ ?_, fun h ↦ h 0 1⟩
  have h10 : complexAreaCLM (q 1) (q 0) = 0 := by rw [complexAreaCLM_swap, h01, neg_zero]
  have h2_eq : m 2 • q 2 = -(m 0 • q 0 + m 1 • q 1) := by
    simpa only [wintnerCoord_apply] using wintnerCoord_two_eq_neg hP
  have hpair (k : Fin 2) : complexAreaCLM (q k.castSucc) (q 2) = 0 := (mul_eq_zero.mp <| by
    rw [← smul_eq_mul, ← map_smul, h2_eq, map_neg, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero, Fin.castSucc_one,
      complexAreaCLM_self, h01, h10, mul_zero, add_zero, neg_zero]).resolve_left (hm 2)
  have h02 : complexAreaCLM (q 0) (q 2) = 0 := hpair 0
  have h12 : complexAreaCLM (q 1) (q 2) = 0 := hpair 1
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, complexAreaCLM_self]
  exacts [h01, h02, h10, h12, by rw [complexAreaCLM_swap, h02, neg_zero],
    by rw [complexAreaCLM_swap, h12, neg_zero]]

/-- When all masses are nonzero, `totalMass m ≠ 0`, and `linearMomentum m q = 0`, `q` is a syzygy
if and only if `posAreaDet m q = 0`. -/
theorem posAreaDet_eq_zero_iff_isSyzygy {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0) (hM : totalMass m ≠ 0)
    {q : Fin 3 → ℂ} (hP : linearMomentum m q = 0) :
    posAreaDet m q = 0 ↔ IsSyzygy q :=
  (posAreaDet_eq_zero_iff_isCollinearOrigin hm hP).trans
    (isSyzygy_iff_isCollinearOrigin_of_linearMomentum_eq_zero hM hP).symm

/-- A planar three-body trajectory $z$ forms a **generalised syzygy** at $t_0$ if either $z(t_0)$
or $\dot z(t_0)$ is collinear with the origin. -/
noncomputable def IsGeneralisedSyzygy (z : ℝ → Fin 3 → ℂ) (t₀ : ℝ) : Prop :=
  IsCollinearOrigin (z t₀) ∨ IsCollinearOrigin (fun k ↦ deriv (fun u ↦ z u k) t₀)
lemma isGeneralisedSyzygy_def (z : ℝ → Fin 3 → ℂ) (t₀ : ℝ) :
    IsGeneralisedSyzygy z t₀ =
      (IsCollinearOrigin (z t₀) ∨ IsCollinearOrigin (fun k ↦ deriv (fun u ↦ z u k) t₀)) := by rfl
@[simp, grind =] lemma isGeneralisedSyzygy_iff {z : ℝ → Fin 3 → ℂ} {t₀ : ℝ} :
    IsGeneralisedSyzygy z t₀ ↔
      IsCollinearOrigin (z t₀) ∨ IsCollinearOrigin (fun k ↦ deriv (fun u ↦ z u k) t₀) := by rfl

/-- Invariance of `IsGeneralisedSyzygy` under passage to Wintner–Conley coordinates when all
masses are nonzero. -/
theorem IsGeneralisedSyzygy.wintnerCoord_iff {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    (z : ℝ → Fin 3 → ℂ) (t₀ : ℝ) :
    IsGeneralisedSyzygy (fun t ↦ wintnerCoord m (z t)) t₀ ↔ IsGeneralisedSyzygy z t₀ := by
  have hvel : (fun k ↦ deriv (fun u ↦ wintnerCoord m (z u) k) t₀) =
      wintnerCoord m (fun k ↦ deriv (fun u ↦ z u k) t₀) := funext (deriv_wintnerCoord m z t₀)
  rw [isGeneralisedSyzygy_iff, isGeneralisedSyzygy_iff, hvel,
    isCollinearOrigin_wintnerCoord_iff hm, isCollinearOrigin_wintnerCoord_iff hm]

/-- Determinant characterization of `IsGeneralisedSyzygy` when both position and velocity mass
moments vanish at $t_0$. -/
theorem isGeneralisedSyzygy_iff_posAreaDet_eq_zero {m : Fin 3 → ℝ} (hm : ∀ k, m k ≠ 0)
    {z : ℝ → Fin 3 → ℂ} {t₀ : ℝ} (hP : linearMomentum m (z t₀) = 0)
    (hPd : linearMomentum m (fun k ↦ deriv (fun u ↦ z u k) t₀) = 0) :
    IsGeneralisedSyzygy z t₀ ↔
      posAreaDet m (z t₀) = 0 ∨ posAreaDet m (fun k ↦ deriv (fun u ↦ z u k) t₀) = 0 := by
  rw [isGeneralisedSyzygy_iff, posAreaDet_eq_zero_iff_isCollinearOrigin hm hP,
    posAreaDet_eq_zero_iff_isCollinearOrigin hm hPd]

end SyzygyAndCollinearity

/-! ### Planar three-body ODE and Wintner–Conley force matrix -/

section PlanarThreeBodyODE

private lemma newtonianGrad_fin_three (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    newtonianGrad m z 0 =
        (m 1 * invCubeDist z 2) • (z 1 - z 0) - (m 2 * invCubeDist z 1) • (z 0 - z 2) ∧
      newtonianGrad m z 1 =
        (m 2 * invCubeDist z 0) • (z 2 - z 1) - (m 0 * invCubeDist z 2) • (z 1 - z 0) ∧
      newtonianGrad m z 2 =
        (m 0 * invCubeDist z 1) • (z 0 - z 2) - (m 1 * invCubeDist z 0) • (z 2 - z 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [newtonianGrad_apply, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
      Finset.sum_pair (by decide), invCubeDist_apply_two, invCubeDist_apply_one, norm_sub_rev (z 0)]
    simp only [← mul_div_assoc, mul_one, ← neg_sub (z 0) (z 2), smul_neg, sub_eq_add_neg]
  · rw [newtonianGrad_apply, show Finset.univ.erase (1 : Fin 3) = {2, 0} by decide,
      Finset.sum_pair (by decide), invCubeDist_apply_zero, invCubeDist_apply_two,
      norm_sub_rev (z 1)]
    simp only [← mul_div_assoc, mul_one, ← neg_sub (z 1) (z 0), smul_neg, sub_eq_add_neg]
  · rw [newtonianGrad_apply, show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
      Finset.sum_pair (by decide), invCubeDist_apply_one, invCubeDist_apply_zero,
      norm_sub_rev (z 2)]
    simp only [← mul_div_assoc, mul_one, ← neg_sub (z 2) (z 1), smul_neg, sub_eq_add_neg]

/-- Equivalence between `Dynamics.IsNewtonianSolutionOn` for $N = 3$ in $\mathbb{C}$ and the
explicit three-body complex differential system. -/
theorem isNewtonianSolutionOn_fin_three_complex_iff (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ)
    (I : Set ℝ) :
    IsNewtonianSolutionOn m z I ↔
      ∀ t ∈ I, IsCollisionFree (z t) ∧ (∀ k : Fin 3, DifferentiableAt ℝ (fun s ↦ z s k) t) ∧
        HasDerivAt (fun s ↦ deriv (fun u ↦ z u 0) s)
          ((m 1 * invCubeDist (z t) 2) • (z t 1 - z t 0) -
            (m 2 * invCubeDist (z t) 1) • (z t 0 - z t 2)) t ∧
        HasDerivAt (fun s ↦ deriv (fun u ↦ z u 1) s)
          ((m 2 * invCubeDist (z t) 0) • (z t 2 - z t 1) -
            (m 0 * invCubeDist (z t) 2) • (z t 1 - z t 0)) t ∧
        HasDerivAt (fun s ↦ deriv (fun u ↦ z u 2) s)
          ((m 0 * invCubeDist (z t) 1) • (z t 0 - z t 2) -
            (m 1 * invCubeDist (z t) 0) • (z t 2 - z t 1)) t := by
  rw [isNewtonianSolutionOn_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨h0, h1, h2⟩ := newtonianGrad_fin_three m (z t); rw [← h0, ← h1, ← h2]
  exact ⟨fun h ↦ ⟨fun k ↦ (h k).1, (h 0).2, (h 1).2, (h 2).2⟩,
    fun ⟨h1, h20, h21, h22⟩ k ↦ ⟨h1 k, by fin_cases k <;> assumption⟩⟩

/-- The $2 \times 2$ Wintner–Conley force matrix
$A = \begin{bmatrix} -m_1 \rho_2 - m_{02} \rho_1 & m_0(\rho_2 - \rho_1) \\
m_1(\rho_2 - \rho_0) & -m_0 \rho_2 - m_{21} \rho_0 \end{bmatrix}$ (in 0-based indices, with
$m_{ij} = m_i + m_j$). -/
noncomputable def wintnerForceMat (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![-(m 1 * invCubeDist z 2) - (m 0 + m 2) * invCubeDist z 1,
        m 0 * (invCubeDist z 2 - invCubeDist z 1)],
      ![m 1 * (invCubeDist z 2 - invCubeDist z 0),
        -(m 0 * invCubeDist z 2) - (m 2 + m 1) * invCubeDist z 0]]

lemma wintnerForceMat_def (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    wintnerForceMat m z =
      Matrix.of
        ![![-(m 1 * invCubeDist z 2) - (m 0 + m 2) * invCubeDist z 1,
            m 0 * (invCubeDist z 2 - invCubeDist z 1)],
          ![m 1 * (invCubeDist z 2 - invCubeDist z 0),
            -(m 0 * invCubeDist z 2) - (m 2 + m 1) * invCubeDist z 0]] := by rfl
@[simp, grind =] lemma wintnerForceMat_zero_zero (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    wintnerForceMat m z 0 0 = -(m 1 * invCubeDist z 2) - (m 0 + m 2) * invCubeDist z 1 := by rfl
@[simp, grind =] lemma wintnerForceMat_zero_one (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    wintnerForceMat m z 0 1 = m 0 * (invCubeDist z 2 - invCubeDist z 1) := by rfl
@[simp, grind =] lemma wintnerForceMat_one_zero (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    wintnerForceMat m z 1 0 = m 1 * (invCubeDist z 2 - invCubeDist z 0) := by rfl
@[simp, grind =] lemma wintnerForceMat_one_one (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    wintnerForceMat m z 1 1 = -(m 0 * invCubeDist z 2) - (m 2 + m 1) * invCubeDist z 0 := by rfl

/-- Constant basis matrices $A_0, A_1, A_2$ in $A = \sum_{k=0}^2 \rho_k A_k$. -/
noncomputable def wintnerForceBasis (m : Fin 3 → ℝ) (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  match k with
  | 0 => Matrix.of ![![0, 0], ![-m 1, -(m 2 + m 1)]]
  | 1 => Matrix.of ![![-(m 0 + m 2), -m 0], ![0, 0]]
  | 2 => Matrix.of ![![-m 1, m 0], ![m 1, -m 0]]

lemma wintnerForceBasis_def (m : Fin 3 → ℝ) (k : Fin 3) :
    wintnerForceBasis m k = match k with
      | 0 => Matrix.of ![![0, 0], ![-m 1, -(m 2 + m 1)]]
      | 1 => Matrix.of ![![-(m 0 + m 2), -m 0], ![0, 0]]
      | 2 => Matrix.of ![![-m 1, m 0], ![m 1, -m 0]] := by rfl
@[simp, grind =] lemma wintnerForceBasis_zero (m : Fin 3 → ℝ) :
    wintnerForceBasis m 0 = Matrix.of ![![0, 0], ![-m 1, -(m 2 + m 1)]] := by rfl
@[simp, grind =] lemma wintnerForceBasis_one (m : Fin 3 → ℝ) :
    wintnerForceBasis m 1 = Matrix.of ![![-(m 0 + m 2), -m 0], ![0, 0]] := by rfl
@[simp, grind =] lemma wintnerForceBasis_two (m : Fin 3 → ℝ) :
    wintnerForceBasis m 2 = Matrix.of ![![-m 1, m 0], ![m 1, -m 0]] := by rfl

/-- Basis decomposition $A = \sum_{k=0}^2 \rho_k A_k$ of `wintnerForceMat`. -/
theorem wintnerForceMat_eq_sum (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    wintnerForceMat m z = ∑ k : Fin 3, invCubeDist z k • wintnerForceBasis m k := by
  ext i j; rw [Matrix.sum_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Identity $-\sum_{k=0}^2 A_k = M I_2$ for `wintnerForceBasis`. -/
theorem neg_sum_wintnerForceBasis (m : Fin 3 → ℝ) :
    -(∑ k : Fin 3, wintnerForceBasis m k) = totalMass m • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; rw [Matrix.neg_apply, Matrix.sum_apply, Fin.sum_univ_three, totalMass_def,
    Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Linear independence of the constant force basis matrices $A_0, A_1, A_2$ when $m_0 \ne 0$,
$m_1 \ne 0$, and total mass $M \ne 0$. -/
theorem linearIndependent_wintnerForceBasis {m : Fin 3 → ℝ} (hm0 : m 0 ≠ 0) (hm1 : m 1 ≠ 0)
    (hM : totalMass m ≠ 0) : LinearIndependent ℝ (wintnerForceBasis m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h01 := congr_fun (congr_fun hc 0) 1
  have h10 := congr_fun (congr_fun hc 1) 0
  have h00 := congr_fun (congr_fun hc 0) 0
  simp only [Fin.sum_univ_three, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply, wintnerForceBasis_zero, wintnerForceBasis_one, wintnerForceBasis_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_add, add_zero] at h01 h10 h00
  have hc12 : c 1 = c 2 := by
    have : (c 2 - c 1) * m 0 = 0 := by linarith
    exact ((mul_eq_zero.mp this).resolve_right hm0 |> sub_eq_zero.mp).symm
  have hc02 : c 0 = c 2 := by
    have : (c 2 - c 0) * m 1 = 0 := by linarith
    exact ((mul_eq_zero.mp this).resolve_right hm1 |> sub_eq_zero.mp).symm
  have hc2 : c 2 = 0 := by
    have hM2 : c 2 * totalMass m = 0 := by
      rw [totalMass_def, Fin.sum_univ_three]
      rw [hc12] at h00
      linarith
    exact (mul_eq_zero.mp hM2).resolve_right hM
  intro k
  fin_cases k
  · exact hc02.trans hc2
  · exact hc12.trans hc2
  · exact hc2

/-- Trace formula $\mathrm{Tr}(A) = -(m_{21}\rho_0 + m_{02}\rho_1 + m_{10}\rho_2)$. -/
theorem trace_wintnerForceMat (m : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    (wintnerForceMat m z).trace =
      -((m 2 + m 1) * invCubeDist z 0 + (m 0 + m 2) * invCubeDist z 1 +
        (m 1 + m 0) * invCubeDist z 2) := by
  rw [Matrix.trace_fin_two, wintnerForceMat_zero_zero, wintnerForceMat_one_one]; ring

/-- Continuity of $s \mapsto \mathrm{Tr}(A(z(s)))$ along a Newtonian solution on $I$. -/
theorem continuousOn_wintnerForceMat_trace_of_isNewtonianSolutionOn {m : Fin 3 → ℝ}
    {z : ℝ → Fin 3 → ℂ} {I : Set ℝ} (hsol : IsNewtonianSolutionOn m z I) :
    ContinuousOn (fun s ↦ (wintnerForceMat m (z s)).trace) I := by
  have hc (k : Fin 3) := continuousOn_invCubeDist_of_isNewtonianSolutionOn hsol k
  exact ((((continuousOn_const.mul (hc 0)).add (continuousOn_const.mul (hc 1))).add
    (continuousOn_const.mul (hc 2))).neg).congr fun s _ ↦ trace_wintnerForceMat m (z s)

/-- **Wintner–Conley linear matrix ODE** $\ddot X = A X$ at any $t \in I$ with
`linearMomentum m (z t) = 0`. -/
theorem hasDerivAt_deriv_wintnerMat {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m z I) {t : ℝ} (ht : t ∈ I)
    (hP : linearMomentum m (z t) = 0) :
    HasDerivAt (fun s ↦ wintnerMat m (fun k ↦ deriv (fun u ↦ z u k) s))
      (wintnerForceMat m (z t) * wintnerMat m (z t)) t := by
  have hw2 : m 2 • z t 2 = -(m 0 • z t 0 + m 1 • z t 1) := by
    simpa only [wintnerCoord_apply] using wintnerCoord_two_eq_neg hP
  simp only [Complex.real_smul] at hw2
  obtain ⟨hg0, hg1, _⟩ := newtonianGrad_fin_three m (z t)
  have hd (k : Fin 2) : HasDerivAt
      (fun s ↦ wintnerCoord m (fun j ↦ deriv (fun u ↦ z u j) s) k.castSucc)
      (wintnerForceMat m (z t) k 0 • wintnerCoord m (z t) 0 +
        wintnerForceMat m (z t) k 1 • wintnerCoord m (z t) 1) t := by
    refine ((hasDerivAt_deriv_wintnerCoord hsol ht k.castSucc).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [deriv_wintnerCoord])).congr_deriv ?_
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero, Fin.castSucc_one]
    · rw [hg0, wintnerForceMat_zero_zero, wintnerForceMat_zero_one]
      simp only [wintnerCoord_apply, Complex.real_smul]; push_cast
      linear_combination (↑(invCubeDist (z t) 1) * ↑(m 0) : ℂ) * hw2
    · rw [hg1, wintnerForceMat_one_zero, wintnerForceMat_one_one]
      simp only [wintnerCoord_apply, Complex.real_smul]; push_cast
      linear_combination (↑(invCubeDist (z t) 0) * ↑(m 1) : ℂ) * hw2
  have hre (k : Fin 2) : HasDerivAt (fun s ↦ (wintnerCoord m (fun j ↦ deriv (fun u ↦ z u j) s)
      k.castSucc).re) ((wintnerForceMat m (z t) * wintnerMat m (z t)) k 0) t :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd k)).congr_deriv <| by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, wintnerMat_zero_zero, wintnerMat_one_zero,
        Complex.reCLM_apply, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
  have him (k : Fin 2) : HasDerivAt (fun s ↦ (wintnerCoord m (fun j ↦ deriv (fun u ↦ z u j) s)
      k.castSucc).im) ((wintnerForceMat m (z t) * wintnerMat m (z t)) k 1) t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd k)).congr_deriv <| by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, wintnerMat_zero_one, wintnerMat_one_one,
        Complex.imCLM_apply, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
  rw [hasDerivAt_matrix_iff]; intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, wintnerMat_zero_zero,
    wintnerMat_zero_one, wintnerMat_one_zero, wintnerMat_one_one]
  exacts [hre 0, him 0, hre 1, him 1]

end PlanarThreeBodyODE

end Papers.arxiv_2211_02512
