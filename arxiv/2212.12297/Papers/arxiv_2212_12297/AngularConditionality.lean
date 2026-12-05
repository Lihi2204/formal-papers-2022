module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Solution of Linear Systems
   of Equations Ax=b and Ax=0 using Unifying Approach with Geometric Algebra: Outer Product
   Application and Angular Conditionality", arXiv:2212.12297 (v1),
   https://arxiv.org/abs/2212.12297. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2212_12297.TransformationsAndGeometry

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular Conditionality Criterion for Linear Systems

Formalization of Section 7.1 ("Conditionality - Angular criterion", Eqs. (37)–(38)) of
`arXiv:2212.12297v1`:
- Pairwise acute row angle $\gamma_{ij}(\mathbf{M}) = \arccos \frac{|\mathbf{r}_i \cdot
  \mathbf{r}_j|}{\|\mathbf{r}_i\| \, \|\mathbf{r}_j\|} \in [0, \pi/2]$ on Euclidean space
  `EuclideanSpace ℝ (Fin k)` and its bridge to `InnerProductGeometry.angle`.
- Angular conditionality number
  $\kappa_{\mathrm{ang}}(\mathbf{M}) = \frac{\min_{i \ne j} \gamma_{ij}(\mathbf{M})}
  {\max_{k \ne l} \gamma_{kl}(\mathbf{M})} \in [0, 1]$, defined uniformly for both $n \times n$
  matrices $\mathbf{A}$ and $n \times (n + 1)$ augmented matrices $[\mathbf{A} \mid -\mathbf{b}]$.
- Bounds $0 \le \kappa_{\mathrm{ang}}(\mathbf{M}) \le 1$, characterization of $\gamma_{ij} = 0$
  by row collinearity (implying $\det(\mathbf{A}) = 0$ for square matrices), and optimality
  $\kappa_{\mathrm{ang}}(\mathbf{M}) = 1$ for orthogonal rows.
- Row-scaling invariance $\kappa_{\mathrm{ang}}(\mathrm{diag}(c_1, \dots, c_m) \mathbf{M}) =
  \kappa_{\mathrm{ang}}(\mathbf{M})$ for all $c_i \ne 0$, column-scaling non-invariance witness,
  and evaluation on the diagonal example $\mathbf{A} = \mathrm{diag}(10^2, 1, 10^{-2})$.
- Joint intended-domain non-vacuity check uniting the outer-product linear system solver,
  projective geometric duality, and angular conditionality on a concrete 3D/4D system.

## Main declarations
- `Papers.«arxiv-2212.12297».acuteAngle`,
  `Papers.«arxiv-2212.12297».rowAcuteAngle`,
  `Papers.«arxiv-2212.12297».angularCond`: acute line angle and angular conditionality number
  $\kappa_{\mathrm{ang}}(\mathbf{M})$ (Section 7.1, Eq. (38)).
- `Papers.«arxiv-2212.12297».acuteAngle_eq_min_angle`,
  `Papers.«arxiv-2212.12297».acuteAngle_eq_zero_iff`: bridge to `InnerProductGeometry.angle` and
  collinearity characterization of zero acute angle.
- `Papers.«arxiv-2212.12297».angularCond_nonneg`,
  `Papers.«arxiv-2212.12297».angularCond_le_one`,
  `Papers.«arxiv-2212.12297».det_eq_zero_of_angularCond_eq_zero`,
  `Papers.«arxiv-2212.12297».angularCond_of_pairwise_orthogonal`: range $[0, 1]$, singularity
  criterion, and orthogonal optimality.
- `Papers.«arxiv-2212.12297».rowAcuteAngle_diagonal_mul`,
  `Papers.«arxiv-2212.12297».angularCond_diagonal_mul`,
  `Papers.«arxiv-2212.12297».exists_angularCond_mul_diagonal_ne`: row-scaling invariance and
  column-scaling sensitivity (Section 7.1, line 921).
- `Papers.«arxiv-2212.12297».diagonal_example_angularCond_eq_one`,
  `Papers.«arxiv-2212.12297».intended_domain_joint_consistency`: Section 7.1 diagonal example
  (Eq. (37)) and joint intended-domain check.

## Source correspondence
- Section 7.1 (`\label{fig:Fig-3}`, `\label{eq:diagonal-1}`, Eqs. (37)–(38)): `acuteAngle`,
  `rowAcuteAngle`, `angularCond`, `acuteAngle_eq_min_angle`, `acuteAngle_eq_zero_iff`,
  `angularCond_nonneg`, `angularCond_le_one`, `det_eq_zero_of_angularCond_eq_zero`,
  `angularCond_of_pairwise_orthogonal`, `rowAcuteAngle_diagonal_mul`, `angularCond_diagonal_mul`,
  `exists_angularCond_mul_diagonal_ne`, `diagonal_example_angularCond_eq_one`,
  `intended_domain_joint_consistency`.
-/

@[expose] public section

namespace Papers.arxiv_2212_12297

open Matrix
open scoped RealInnerProductSpace

section AcuteAngleAndConditionality

/-- Pairwise acute (unoriented line) angle $\arccos \frac{|\langle u, v \rangle|}{\|u\| \|v\|}
\in [0, \pi/2]$ between two vectors in a real inner product space. -/
noncomputable def acuteAngle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) : ℝ :=
  Real.arccos (|⟪u, v⟫| / (‖u‖ * ‖v‖))

/-- Definitional unfolding of `acuteAngle`. -/
theorem acuteAngle_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V) :
    acuteAngle u v = Real.arccos (|⟪u, v⟫| / (‖u‖ * ‖v‖)) := rfl

/-- `acuteAngle u v` is nonnegative. -/
theorem acuteAngle_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V) :
    0 ≤ acuteAngle u v :=
  Real.arccos_nonneg _

/-- `acuteAngle u v` lies in $[0, \pi/2]$. -/
theorem acuteAngle_le_pi_div_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) :
    acuteAngle u v ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (by positivity)

/-- `acuteAngle` is symmetric: `acuteAngle u v = acuteAngle v u`. -/
theorem acuteAngle_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V) :
    acuteAngle u v = acuteAngle v u := by
  simp only [acuteAngle_def, real_inner_comm, mul_comm]

/-- Bridge to `InnerProductGeometry.angle`: `acuteAngle u v = min (angle u v) (π - angle u v)`. -/
theorem acuteAngle_eq_min_angle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) :
    acuteAngle u v =
      min (InnerProductGeometry.angle u v) (Real.pi - InnerProductGeometry.angle u v) := by
  have hcos : |⟪u, v⟫| / (‖u‖ * ‖v‖) = |Real.cos (InnerProductGeometry.angle u v)| := by
    rw [InnerProductGeometry.cos_angle, abs_div, abs_mul, abs_of_nonneg (norm_nonneg u),
      abs_of_nonneg (norm_nonneg v)]
  rw [acuteAngle_def, hcos]
  rcases le_total 0 (Real.cos (InnerProductGeometry.angle u v)) with hpos | hneg
  · rw [abs_of_nonneg hpos,
      Real.arccos_cos (InnerProductGeometry.angle_nonneg u v)
        (InnerProductGeometry.angle_le_pi u v)]
    have hle : InnerProductGeometry.angle u v ≤ Real.pi / 2 := by
      rw [InnerProductGeometry.angle, Real.arccos_le_pi_div_two]
      rwa [← InnerProductGeometry.cos_angle]
    exact (min_eq_left (by linarith)).symm
  · rw [abs_of_nonpos hneg, ← Real.cos_pi_sub,
      Real.arccos_cos (sub_nonneg.mpr (InnerProductGeometry.angle_le_pi u v))
        (sub_le_self Real.pi (InnerProductGeometry.angle_nonneg u v))]
    have hge : Real.pi / 2 ≤ InnerProductGeometry.angle u v := by
      by_contra! hlt
      have hlt' := Real.cos_lt_cos_of_nonneg_of_le_pi
        (InnerProductGeometry.angle_nonneg u v) (by linarith [Real.pi_pos]) hlt
      rw [Real.cos_pi_div_two] at hlt'
      linarith
    exact (min_eq_right (by linarith)).symm

/-- Nonzero scalar invariance of `acuteAngle`: `acuteAngle (c • u) (d • v) = acuteAngle u v`
for all `c ≠ 0` and `d ≠ 0`. -/
theorem acuteAngle_smul_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (u v : V) :
    acuteAngle (c • u) (d • v) = acuteAngle u v := by
  simp only [acuteAngle_def, real_inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_mul]
  congr 1
  have habs : |c| * |d| ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hc) (abs_ne_zero.mpr hd)
  field_simp [habs]

/-- For nonzero vectors `u, v : V`, `acuteAngle u v = 0` if and only if `u` and `v` are
collinear (`∃ c ≠ 0, v = c • u`). -/
theorem acuteAngle_eq_zero_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    acuteAngle u v = 0 ↔ ∃ c : ℝ, c ≠ 0 ∧ v = c • u := by
  rw [acuteAngle_eq_min_angle, min_eq_iff]
  constructor
  · rintro (⟨h0, _⟩ | ⟨hpi, _⟩)
    · obtain ⟨_, c, hc_pos, rfl⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0
      exact ⟨c, hc_pos.ne', rfl⟩
    · have hpi' : InnerProductGeometry.angle u v = Real.pi := by linarith
      obtain ⟨_, c, hc_neg, rfl⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hpi'
      exact ⟨c, hc_neg.ne, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · right
      have hpi := InnerProductGeometry.angle_eq_pi_iff.mpr ⟨hu, c, hc_neg, rfl⟩
      refine ⟨by linarith, by linarith [Real.pi_pos]⟩
    · left
      have h0 := InnerProductGeometry.angle_eq_zero_iff.mpr ⟨hu, c, hc_pos, rfl⟩
      refine ⟨h0, by linarith [Real.pi_pos]⟩

/-- Pairwise acute angle $\gamma_{ij}(\mathbf{M})$ between row `i` and row `j` of a real
matrix `M : Matrix (Fin m) (Fin k) ℝ` embedded in `EuclideanSpace ℝ (Fin k)` (Section 7.1,
Eq. (38)). -/
noncomputable def rowAcuteAngle {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) (i j : Fin m) : ℝ :=
  acuteAngle (WithLp.toLp 2 (M i)) (WithLp.toLp 2 (M j))

/-- Finset of off-diagonal row index pairs `{(i, j) | i ≠ j}` for `Fin m`. -/
def offDiagPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

/-- Angular conditionality number $\kappa_{\mathrm{ang}}(\mathbf{M}) =
\frac{\min_{i \ne j} \gamma_{ij}(\mathbf{M})}{\max_{k \ne l} \gamma_{kl}(\mathbf{M})}$ of a
matrix `M : Matrix (Fin m) (Fin k) ℝ` with $m \ge 2$ rows (Section 7.1, Eq. (38)). -/
noncomputable def angularCond {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  if h : (offDiagPairs m).Nonempty then
    ((offDiagPairs m).inf' h (fun p => rowAcuteAngle M p.1 p.2)) /
      ((offDiagPairs m).sup' h (fun p => rowAcuteAngle M p.1 p.2))
  else
    0

/-- `offDiagPairs m` is nonempty whenever `2 ≤ m`. -/
theorem offDiagPairs_nonempty {m : ℕ} (hm : 2 ≤ m) : (offDiagPairs m).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [offDiagPairs, Fin.ext_iff]

/-- Angular conditionality is always nonnegative: $0 \le \kappa_{\mathrm{ang}}(\mathbf{M})$
(Section 7.1, Eq. (38)). -/
theorem angularCond_nonneg {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    0 ≤ angularCond M := by
  dsimp only [angularCond]
  split_ifs with h
  · have ⟨p₀, hp₀⟩ := h
    refine div_nonneg ?_ ?_
    · rw [Finset.le_inf'_iff h]
      intro p _
      exact acuteAngle_nonneg _ _
    · exact le_trans (acuteAngle_nonneg _ _)
        (Finset.le_sup' (fun p : Fin m × Fin m => rowAcuteAngle M p.1 p.2) hp₀)
  · exact le_rfl

/-- Angular conditionality is bounded above by $1$: $\kappa_{\mathrm{ang}}(\mathbf{M}) \le 1$
(Section 7.1, Eq. (38)). -/
theorem angularCond_le_one {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    angularCond M ≤ 1 := by
  dsimp only [angularCond]
  split_ifs with h
  · have ⟨p₀, hp₀⟩ := h
    have hinf_le : (offDiagPairs m).inf' h (fun p => rowAcuteAngle M p.1 p.2) ≤
        (offDiagPairs m).sup' h (fun p => rowAcuteAngle M p.1 p.2) :=
      le_trans (Finset.inf'_le (fun p : Fin m × Fin m => rowAcuteAngle M p.1 p.2) hp₀)
        (Finset.le_sup' (fun p : Fin m × Fin m => rowAcuteAngle M p.1 p.2) hp₀)
    have hsup_nonneg : 0 ≤ (offDiagPairs m).sup' h (fun p => rowAcuteAngle M p.1 p.2) :=
      le_trans (acuteAngle_nonneg _ _)
        (Finset.le_sup' (fun p : Fin m × Fin m => rowAcuteAngle M p.1 p.2) hp₀)
    rcases eq_or_lt_of_le hsup_nonneg with hsup0 | hsup_pos
    · rw [← hsup0, div_zero]
      exact zero_le_one
    · exact (div_le_one hsup_pos).mpr hinf_le
  · exact zero_le_one

/-- Singularity criterion (Section 7.1, line 834): for an $n \times n$ matrix `A` ($n \ge 2$) with
nonzero rows and at least one non-orthogonal row pair ($\max_{k \ne l} \gamma_{kl} > 0$), if
$\kappa_{\mathrm{ang}}(\mathbf{A}) = 0$ then two rows of `A` are linearly dependent and hence
$\det(\mathbf{A}) = 0$. -/
theorem det_eq_zero_of_angularCond_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hrows : ∀ i : Fin n, A i ≠ 0)
    (hmax : 0 < (offDiagPairs n).sup' (offDiagPairs_nonempty hn) (fun p => rowAcuteAngle A p.1 p.2))
    (hcond : angularCond A = 0) :
    A.det = 0 := by
  have hne := offDiagPairs_nonempty hn
  simp only [angularCond, hne, ↓reduceDIte, div_eq_zero_iff] at hcond
  have hinf0 : (offDiagPairs n).inf' hne (fun p => rowAcuteAngle A p.1 p.2) = 0 :=
    hcond.resolve_right hmax.ne'
  obtain ⟨p, hp, hp0⟩ := Finset.exists_mem_eq_inf' hne (fun p => rowAcuteAngle A p.1 p.2)
  rw [hp0] at hinf0
  have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  have hu : WithLp.toLp 2 (A p.1) ≠ 0 := by
    intro h
    exact hrows p.1 (congrArg WithLp.ofLp h)
  have hv : WithLp.toLp 2 (A p.2) ≠ 0 := by
    intro h
    exact hrows p.2 (congrArg WithLp.ofLp h)
  obtain ⟨c, _, hcol⟩ := (acuteAngle_eq_zero_iff hu hv).mp hinf0
  have hrow_eq : A p.2 = c • A p.1 := congrArg WithLp.ofLp hcol
  have hA_upd :
      A = (A.updateRow p.2 (A p.1)).updateRow p.2 (c • (A.updateRow p.2 (A p.1)) p.2) := by
    ext r k
    simp only [Matrix.updateRow_apply]
    split_ifs with hr
    · subst hr; simp [hrow_eq]
    · rfl
  rw [hA_upd, Matrix.det_updateRow_smul]
  have hzero : (A.updateRow p.2 (A p.1)).det = 0 :=
    Matrix.det_zero_of_row_eq hij.symm (by simp [hij])
  simp [hzero]

/-- For any matrix `M` ($m \ge 2$) whose distinct rows are pairwise orthogonal, every pairwise
acute angle equals $\pi/2$ and $\kappa_{\mathrm{ang}}(\mathbf{M}) = 1$. -/
theorem angularCond_of_pairwise_orthogonal {m k : ℕ} (hm : 2 ≤ m)
    {M : Matrix (Fin m) (Fin k) ℝ}
    (horth : ∀ i j : Fin m, i ≠ j → M i ⬝ᵥ M j = 0) :
    angularCond M = 1 := by
  have hne := offDiagPairs_nonempty hm
  have hpi2 : ∀ p ∈ offDiagPairs m, rowAcuteAngle M p.1 p.2 = Real.pi / 2 := by
    intro p hp
    have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hinner : ⟪WithLp.toLp 2 (M p.1), WithLp.toLp 2 (M p.2)⟫ = 0 := by
      simpa [PiLp.inner_apply, dotProduct, mul_comm] using horth p.1 p.2 hij
    simp [rowAcuteAngle, acuteAngle_def, hinner]
  simp only [angularCond, hne, ↓reduceDIte]
  have hinf : (offDiagPairs m).inf' hne (fun p => rowAcuteAngle M p.1 p.2) = Real.pi / 2 := by
    apply le_antisymm
    · obtain ⟨p₀, hp₀⟩ := hne
      exact le_trans
        (Finset.inf'_le (fun p : Fin m × Fin m => rowAcuteAngle M p.1 p.2) hp₀)
        (hpi2 p₀ hp₀).le
    · rw [Finset.le_inf'_iff]
      intro p hp
      exact (hpi2 p hp).ge
  have hsup : (offDiagPairs m).sup' hne (fun p => rowAcuteAngle M p.1 p.2) = Real.pi / 2 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro p hp
      exact (hpi2 p hp).le
    · obtain ⟨p₀, hp₀⟩ := hne
      exact le_trans (hpi2 p₀ hp₀).ge
        (Finset.le_sup' (fun p : Fin m × Fin m => rowAcuteAngle M p.1 p.2) hp₀)
  rw [hinf, hsup, div_self Real.pi_div_two_pos.ne']

/-- Row-scaling invariance of pairwise acute angles (Section 7.1, line 921): multiplying the rows
of `M` on the left by `Matrix.diagonal c` with nonzero entries $c_i \ne 0$ leaves every
$\gamma_{ij}$ unchanged. -/
theorem rowAcuteAngle_diagonal_mul {m k : ℕ} {c : Fin m → ℝ} (hc : ∀ i, c i ≠ 0)
    (M : Matrix (Fin m) (Fin k) ℝ) (i j : Fin m) :
    rowAcuteAngle (Matrix.diagonal c * M) i j = rowAcuteAngle M i j := by
  have hrow (r : Fin m) :
      WithLp.toLp 2 ((Matrix.diagonal c * M) r) = c r • WithLp.toLp 2 (M r) := by
    ext l
    simp [Matrix.diagonal_mul]
  simp only [rowAcuteAngle, hrow]
  exact acuteAngle_smul_smul (hc i) (hc j) _ _

/-- Row-scaling invariance of angular conditionality (Section 7.1, line 921):
$\kappa_{\mathrm{ang}}(\mathrm{diag}(c_1, \dots, c_m)\mathbf{M}) =
\kappa_{\mathrm{ang}}(\mathbf{M})$ for any nonzero row multipliers $c_i \ne 0$. -/
theorem angularCond_diagonal_mul {m k : ℕ} {c : Fin m → ℝ} (hc : ∀ i, c i ≠ 0)
    (M : Matrix (Fin m) (Fin k) ℝ) :
    angularCond (Matrix.diagonal c * M) = angularCond M := by
  dsimp only [angularCond]
  split_ifs with h
  · have hfn : (fun p : Fin m × Fin m => rowAcuteAngle (Matrix.diagonal c * M) p.1 p.2) =
        (fun p : Fin m × Fin m => rowAcuteAngle M p.1 p.2) := by
      ext p
      exact rowAcuteAngle_diagonal_mul hc M p.1 p.2
    rw [hfn]
  · rfl

/-- Column-scaling sensitivity (Section 7.1, line 921): unlike row scaling, right multiplication
by a nonsingular diagonal matrix $\mathrm{diag}(d_1, \dots, d_k)$ can alter $\kappa_{\mathrm{ang}}$
(demonstrated on a $3 \times 2$ system matrix with rows $(1, 0)$, $(0, 1)$, $(1, 1)$). -/
theorem exists_angularCond_mul_diagonal_ne :
    ∃ (M : Matrix (Fin 3) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      (∀ j, d j ≠ 0) ∧ angularCond (M * Matrix.diagonal d) ≠ angularCond M := by
  let M : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![1, 1]]
  let d : Fin 2 → ℝ := ![1, 2]
  refine ⟨M, d, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [d]
  · have hM_01 : rowAcuteAngle M 0 1 = Real.pi / 2 := by
      simp [M, rowAcuteAngle, acuteAngle_def, PiLp.inner_apply, Fin.sum_univ_two]
    have hM_02 : rowAcuteAngle M 0 2 = Real.pi / 4 := by
      have hcos :
          |⟪WithLp.toLp 2 (M 0), WithLp.toLp 2 (M 2)⟫| /
            (‖WithLp.toLp 2 (M 0)‖ * ‖WithLp.toLp 2 (M 2)‖) = Real.sqrt 2 / 2 := by
        have hinner : ⟪WithLp.toLp 2 (M 0), WithLp.toLp 2 (M 2)⟫ = 1 := by
          simp [M, PiLp.inner_apply, Fin.sum_univ_two]
        have hn0 : ‖WithLp.toLp 2 (M 0)‖ = 1 := by
          rw [EuclideanSpace.norm_eq]
          simp [M, Fin.sum_univ_two]
        have hn2 : ‖WithLp.toLp 2 (M 2)‖ = Real.sqrt 2 := by
          rw [EuclideanSpace.norm_eq]
          simp [M, Fin.sum_univ_two]
          norm_num
        rw [hinner, hn0, hn2, abs_one, one_mul]
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
        rw [Real.sq_sqrt (by norm_num)]
      rw [rowAcuteAngle, acuteAngle_def, hcos, ← Real.cos_pi_div_four,
        Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    have hM_12 : rowAcuteAngle M 1 2 = Real.pi / 4 := by
      have hcos :
          |⟪WithLp.toLp 2 (M 1), WithLp.toLp 2 (M 2)⟫| /
            (‖WithLp.toLp 2 (M 1)‖ * ‖WithLp.toLp 2 (M 2)‖) = Real.sqrt 2 / 2 := by
        have hinner : ⟪WithLp.toLp 2 (M 1), WithLp.toLp 2 (M 2)⟫ = 1 := by
          simp [M, PiLp.inner_apply, Fin.sum_univ_two]
        have hn1 : ‖WithLp.toLp 2 (M 1)‖ = 1 := by
          rw [EuclideanSpace.norm_eq]
          simp [M, Fin.sum_univ_two]
        have hn2 : ‖WithLp.toLp 2 (M 2)‖ = Real.sqrt 2 := by
          rw [EuclideanSpace.norm_eq]
          simp [M, Fin.sum_univ_two]
          norm_num
        rw [hinner, hn1, hn2, abs_one, one_mul]
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
        rw [Real.sq_sqrt (by norm_num)]
      rw [rowAcuteAngle, acuteAngle_def, hcos, ← Real.cos_pi_div_four,
        Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    have hne := offDiagPairs_nonempty (m := 3) (by decide)
    have hM_cond : angularCond M = 1 / 2 := by
      simp only [angularCond, hne, ↓reduceDIte]
      have hinf : (offDiagPairs 3).inf' hne (fun p => rowAcuteAngle M p.1 p.2) = Real.pi / 4 := by
        apply le_antisymm
        · exact le_trans
            (Finset.inf'_le _ (by decide : ((0 : Fin 3), (2 : Fin 3)) ∈ offDiagPairs 3))
            hM_02.le
        · rw [Finset.le_inf'_iff]
          intro p hp
          have hp_cases :
              p = (0, 1) ∨ p = (0, 2) ∨ p = (1, 0) ∨
              p = (1, 2) ∨ p = (2, 0) ∨ p = (2, 1) := by
            revert p
            decide
          rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
          · rw [hM_01]; linarith [Real.pi_pos]
          · exact le_of_eq hM_02.symm
          · rw [rowAcuteAngle, acuteAngle_comm]
            change _ ≤ rowAcuteAngle M 0 1
            rw [hM_01]; linarith [Real.pi_pos]
          · exact le_of_eq hM_12.symm
          · rw [rowAcuteAngle, acuteAngle_comm]; exact le_of_eq hM_02.symm
          · rw [rowAcuteAngle, acuteAngle_comm]; exact le_of_eq hM_12.symm
      have hsup : (offDiagPairs 3).sup' hne (fun p => rowAcuteAngle M p.1 p.2) = Real.pi / 2 := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro p _
          exact acuteAngle_le_pi_div_two _ _
        · exact le_trans hM_01.ge
            (Finset.le_sup' (fun p : Fin 3 × Fin 3 => rowAcuteAngle M p.1 p.2)
              (by decide : ((0 : Fin 3), (1 : Fin 3)) ∈ offDiagPairs 3))
      rw [hinf, hsup]
      field_simp [Real.pi_pos.ne']
      ring
    let Md : Matrix (Fin 3) (Fin 2) ℝ := M * Matrix.diagonal d
    have hMd : Md = Matrix.of ![![(1 : ℝ), 0], ![0, 2], ![1, 2]] := by
      ext r k
      fin_cases r <;> fin_cases k <;>
        simp [Md, M, d, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hMd_01 : rowAcuteAngle Md 0 1 = Real.pi / 2 := by
      rw [hMd]
      simp [rowAcuteAngle, acuteAngle_def, PiLp.inner_apply, Fin.sum_univ_two]
    have hMd_sup : (offDiagPairs 3).sup' hne (fun p => rowAcuteAngle Md p.1 p.2) = Real.pi / 2 := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro p _
        exact acuteAngle_le_pi_div_two _ _
      · exact le_trans hMd_01.ge
          (Finset.le_sup' (fun p : Fin 3 × Fin 3 => rowAcuteAngle Md p.1 p.2)
            (by decide : ((0 : Fin 3), (1 : Fin 3)) ∈ offDiagPairs 3))
    have hMd_12 : rowAcuteAngle Md 1 2 = Real.arccos (2 / Real.sqrt 5) := by
      have hcos :
          |⟪WithLp.toLp 2 (Md 1), WithLp.toLp 2 (Md 2)⟫| /
            (‖WithLp.toLp 2 (Md 1)‖ * ‖WithLp.toLp 2 (Md 2)‖) = 2 / Real.sqrt 5 := by
        have hinner : ⟪WithLp.toLp 2 (Md 1), WithLp.toLp 2 (Md 2)⟫ = 4 := by
          rw [hMd]
          simp [PiLp.inner_apply, Fin.sum_univ_two]
          norm_num
        have hn1 : ‖WithLp.toLp 2 (Md 1)‖ = 2 := by
          rw [EuclideanSpace.norm_eq, hMd]
          simp [Fin.sum_univ_two]
        have hn2 : ‖WithLp.toLp 2 (Md 2)‖ = Real.sqrt 5 := by
          rw [EuclideanSpace.norm_eq, hMd]
          simp [Fin.sum_univ_two]
          norm_num
        rw [hinner, hn1, hn2, abs_of_pos (by norm_num)]
        ring
      rw [rowAcuteAngle, acuteAngle_def, hcos]
    intro hcontra
    rw [hM_cond] at hcontra
    simp only [angularCond, hne, ↓reduceDIte] at hcontra
    change ((offDiagPairs 3).inf' hne fun p => rowAcuteAngle Md p.1 p.2) /
      ((offDiagPairs 3).sup' hne fun p => rowAcuteAngle Md p.1 p.2) = 1 / 2 at hcontra
    rw [hMd_sup] at hcontra
    have hinf_eq : (offDiagPairs 3).inf' hne (fun p => rowAcuteAngle Md p.1 p.2) = Real.pi / 4 := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi_ne] at hcontra
      linarith
    have hpi4_le : Real.pi / 4 ≤ Real.arccos (2 / Real.sqrt 5) := by
      have hle := Finset.inf'_le (fun p : Fin 3 × Fin 3 => rowAcuteAngle Md p.1 p.2)
        (by decide : ((1 : Fin 3), (2 : Fin 3)) ∈ offDiagPairs 3)
      change _ ≤ rowAcuteAngle Md 1 2 at hle
      linarith [hinf_eq, hMd_12, hle]
    have hcos_le : 2 / Real.sqrt 5 ≤ Real.cos (Real.pi / 4) := by
      have h0 : (0 : ℝ) ≤ 2 / Real.sqrt 5 := div_nonneg (by norm_num) (Real.sqrt_nonneg 5)
      have h1 : (2 / Real.sqrt 5 : ℝ) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
        calc
          (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt 5 := Real.sqrt_le_sqrt (by norm_num)
      have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (Real.arccos_le_pi _) hpi4_le
      rwa [Real.cos_arccos (by linarith) h1] at h2
    rw [Real.cos_pi_div_four] at hcos_le
    have hsq : (2 / Real.sqrt 5) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcos_le 2
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Section 7.1 diagonal scaling example (Eq. (37)): the ill-conditioned diagonal matrix
$\mathbf{A} = \mathrm{diag}(10^2, 1, 10^{-2})$ has spectral condition ratio $10^2 / 10^{-2} = 10^4$
while its angular conditionality is already $\kappa_{\mathrm{ang}}(\mathbf{A}) = 1$ (and remains
$1$ after row scaling to the identity matrix). -/
theorem diagonal_example_angularCond_eq_one :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![10 ^ 2, 1, (10 : ℝ) ^ (-2 : ℤ)]
    angularCond A = 1 ∧ (10 : ℝ) ^ (2 : ℤ) / (10 : ℝ) ^ (-2 : ℤ) = 10 ^ 4 := by
  intro A
  refine ⟨?_, by norm_num⟩
  apply angularCond_of_pairwise_orthogonal (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [A, Matrix.diagonal, dotProduct]

/-- Joint intended-domain consistency witness uniting the unified outer-product linear solver
(`augNegMatrix_extCross_solves`), projective 3-plane intersection (`plane3D_intersection_euclid`),
outer-product barycentric coordinates (`barycentricOuter_reproduces`), Plücker line reconstruction
(`pluckerLineParam_passes_through`), and angular conditionality (`angularCond`) on concrete
non-degenerate 3D/4D geometric data. -/
theorem intended_domain_joint_consistency :
    let A : Matrix (Fin 3) (Fin 3) ℝ := ![![2, 1, 0], ![0, 3, 1], ![1, 0, 2]]
    let b : Fin 3 → ℝ := ![4, 7, 5]
    let x := homogToEuclid (extCross (augNegMatrix A b))
    let x₁ : Fin 4 → ℝ := ![1, 0, 0, 1]
    let x₂ : Fin 4 → ℝ := ![1, 2, 1, 1]
    let q := pluckerLineParam x₁ x₂
    A.mulVec x = b ∧
    0 < angularCond (augNegMatrix A b) ∧
    angularCond (augNegMatrix A b) ≤ 1 ∧
    barycentricOuter (![0, 0, 1] : Fin 3 → ℝ) ![2, 0, 1] ![0, 2, 1] ![1, 1, 1] =
      (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∧
    q ((pluckerDirection x₁ x₂ ⬝ᵥ ![1, 0, 0]) /
        (pluckerDirection x₁ x₂ ⬝ᵥ pluckerDirection x₁ x₂)) = ![1, 0, 0] := by
  intro A b x x₁ x₂ q
  have hdet : A.det = 13 := by
    rw [Matrix.det_fin_three A]
    dsimp only [A]
    norm_num
  have hdet_ne : A.det ≠ 0 := by rw [hdet]; norm_num
  have haug :
      augNegMatrix A b =
        Matrix.of ![![(2 : ℝ), 1, 0, -4], ![0, 3, 1, -7], ![1, 0, 2, -5]] := by
    ext r k
    fin_cases r <;> fin_cases k <;> rfl
  have hrow_pos (r : Fin 3) : 0 < ‖WithLp.toLp 2 (augNegMatrix A b r)‖ := by
    rw [haug, norm_pos_iff]
    intro h0
    have h3 := congrArg (fun v => (WithLp.ofLp v) 3) h0
    fin_cases r <;> simp at h3
  refine ⟨augNegMatrix_extCross_solves hdet_ne b, ?_, angularCond_le_one _, ?_, ?_⟩
  · have hne := offDiagPairs_nonempty (m := 3) (by decide)
    simp only [angularCond, hne, ↓reduceDIte]
    refine div_pos ?_ ?_
    · rw [Finset.lt_inf'_iff]
      intro p hp
      have hij : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      rw [rowAcuteAngle, acuteAngle_def, Real.arccos_pos, div_lt_one]
      · rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow,
          PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, haug]
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp at hij <;>
          simp [PiLp.inner_apply, Fin.sum_univ_four] <;>
          norm_num
      · exact mul_pos (hrow_pos p.1) (hrow_pos p.2)
    · have h01_pos : 0 < rowAcuteAngle (augNegMatrix A b) 0 1 := by
        rw [rowAcuteAngle, acuteAngle_def, Real.arccos_pos, div_lt_one]
        · rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow,
            PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, haug]
          simp [PiLp.inner_apply, Fin.sum_univ_four]
          norm_num
        · exact mul_pos (hrow_pos 0) (hrow_pos 1)
      exact lt_of_lt_of_le h01_pos
        (Finset.le_sup' (fun p : Fin 3 × Fin 3 => rowAcuteAngle (augNegMatrix A b) p.1 p.2)
          (by decide : ((0 : Fin 3), (1 : Fin 3)) ∈ offDiagPairs 3))
  · have hD :
        (![![(![0, 0, 1] : Fin 3 → ℝ) 0, (![2, 0, 1] : Fin 3 → ℝ) 0,
            (![0, 2, 1] : Fin 3 → ℝ) 0, (![1, 1, 1] : Fin 3 → ℝ) 0],
          ![(![0, 0, 1] : Fin 3 → ℝ) 1, (![2, 0, 1] : Fin 3 → ℝ) 1,
            (![0, 2, 1] : Fin 3 → ℝ) 1, (![1, 1, 1] : Fin 3 → ℝ) 1],
          ![(![0, 0, 1] : Fin 3 → ℝ) 2, (![2, 0, 1] : Fin 3 → ℝ) 2,
            (![0, 2, 1] : Fin 3 → ℝ) 2, (![1, 1, 1] : Fin 3 → ℝ) 2]] :
          Matrix (Fin 3) (Fin 4) ℝ) =
          Matrix.of ![![(0 : ℝ), 2, 0, 1], ![0, 0, 2, 1], ![1, 1, 1, 1]] := by
      ext r k
      fin_cases r <;> fin_cases k <;> rfl
    ext i
    fin_cases i <;>
      simp only [barycentricOuter_apply, barycentricOuterHomog_apply] <;>
      rw [hD, extCross_apply, extCross_apply, Matrix.det_fin_three, Matrix.det_fin_three] <;>
      simp [Fin.succAbove] <;>
      norm_num
  · have hpl := pluckerLineParam_passes_through (x₁ := x₁) (x₂ := x₂)
      (by norm_num [x₁]) (by norm_num [x₂])
      (by simp [x₁, x₂, dotProduct, Fin.sum_univ_three]; norm_num)
    have hx1 : homogToEuclid x₁ = ![1, 0, 0] := by
      ext i
      fin_cases i <;> simp [x₁, homogToEuclid_apply]
    have hpl1 := hpl.1
    rw [hx1] at hpl1
    exact hpl1

end AcuteAngleAndConditionality

end Papers.arxiv_2212_12297
