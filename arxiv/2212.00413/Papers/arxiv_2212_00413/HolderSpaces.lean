/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.HolderNorms
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Closed-Ball Hölder Spaces, Symmetries, and Boundary-Value Problem Predicates

This module defines the integer-plus-Hölder spaces `MemCkHolderClosedBall` and norms `ckHolderNorm`
($C^{k+\alpha}(\overline{B}_R)$, $\alpha \in [0, 1)$), the real-order Hölder spaces
`MemRealHolderClosedBall` and norms `realHolderNorm` ($C^s(\overline{B}_R)$, handling
$C^{3/2+\alpha}(\overline{D})$ uniformly across all $\alpha \in (0, 1)$), the symmetry predicates
`IsEvenLast`, `IsOddLast`, and `IsAxiallySymmetric`, the space `MemC1LastClosedBall`
($C^1_N(\overline{B})$), and the PDE solution predicates for equations (1.1), (1.5)–(1.6), (2.1),
and (2.5).

## Main declarations

* `Papers.arxiv_2212_00413.MemCkHolderClosedBall`, `Papers.arxiv_2212_00413.ckHolderNorm`,
  `Papers.arxiv_2212_00413.MemRealHolderClosedBall`, `Papers.arxiv_2212_00413.realHolderNorm`.
* `Papers.arxiv_2212_00413.IsEvenLast`, `Papers.arxiv_2212_00413.IsOddLast`,
  `Papers.arxiv_2212_00413.IsAxiallySymmetric`.
* `Papers.arxiv_2212_00413.weightedEqHessExt`,
  `Papers.arxiv_2212_00413.weightedEqHessHolderNorm`,
  `Papers.arxiv_2212_00413.weightedEqGradExt`,
  `Papers.arxiv_2212_00413.weightedEqGradHolderNorm`.
* `Papers.arxiv_2212_00413.MemC1LastClosedBall`,
  `Papers.arxiv_2212_00413.partialLastClosedBall`,
  `Papers.arxiv_2212_00413.IsInteriorBackusSolution`,
  `Papers.arxiv_2212_00413.IsObliqueEquatorSolution`,
  `Papers.arxiv_2212_00413.IsBallDirichletSolution`,
  `Papers.arxiv_2212_00413.IsEquatorialPoissonSolution`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Sections 1–4
definitions of $|\cdot|_{k+\alpha,\overline{B}}$, $C^{k+\alpha}_{\mathrm{even}}(\overline{B})$,
$C^{k+\alpha}_{\mathrm{odd}}(\overline{B})$, $C^{k+\alpha}_{\mathrm{ax}}(\overline{B})$,
$C^1_N(\overline{B})$, and problems (1.1), (1.5)–(1.6), (2.1), and (2.5).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped ContDiff Laplacian NNReal

variable {N : ℕ}

/-! ### $C^{k+\alpha}(\overline{B}_R)$ and Real-Order $C^s(\overline{B}_R)$ Spaces -/

/-- Membership in $C^{k+\alpha}(\overline{B}_R)$ for $k \in \mathbb{N}$ and $\alpha \in [0, 1)$:
`ContDiffOn ℝ k u (closedBall 0 R)` together with $\alpha$-Hölder continuity of all $k$-th order
closed-ball partial derivatives when $\alpha > 0$. -/
def MemCkHolderClosedBall (R : ℝ) (k : ℕ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  0 ≤ α ∧ α < 1 ∧ ContDiffOn ℝ k u (Metric.closedBall 0 R) ∧
    ∀ hα : 0 < α, ∀ γ ∈ multiIndicesEq N k, ∃ K : ℝ≥0,
      HolderOnWith K ⟨α, hα.le⟩ (multiDerivWithin γ u (Metric.closedBall 0 R))
        (Metric.closedBall 0 R)

/-- The $C^{k+\alpha}(\overline{B}_R)$ norm
$|u|_{k+\alpha,\overline{B}_R} = \sum_{|\gamma| \le k} |D^\gamma u|_{0,\overline{B}_R}
+ \mathbf{1}_{\alpha > 0} \sum_{|\gamma| = k} [D^\gamma u]_{\alpha,\overline{B}_R}$. -/
def ckHolderNorm (R : ℝ) (k : ℕ) (α : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  (∑ γ ∈ multiIndicesLe N k,
      supNormOn (Metric.closedBall 0 R) (multiDerivWithin γ u (Metric.closedBall 0 R))) +
    if 0 < α then
      ∑ γ ∈ multiIndicesEq N k,
        holderSeminormOn α (Metric.closedBall 0 R)
          (multiDerivWithin γ u (Metric.closedBall 0 R))
    else 0

/-- Real-order Hölder membership $u \in C^s(\overline{B}_R)$ ($s \ge 0$), setting
$k = \lfloor s \rfloor_+$ and $\beta = s - \lfloor s \rfloor_+ \in [0, 1)$. -/
def MemRealHolderClosedBall (R : ℝ) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  0 ≤ s ∧ MemCkHolderClosedBall R ⌊s⌋₊ (s - ⌊s⌋₊) u

/-- Real-order Hölder norm
$|u|_{s,\overline{B}_R} = |u|_{\lfloor s \rfloor_+ + (s - \lfloor s \rfloor_+), \overline{B}_R}$. -/
def realHolderNorm (R : ℝ) (s : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ckHolderNorm R ⌊s⌋₊ (s - ⌊s⌋₊) u

theorem memCkHolderClosedBall_def (R : ℝ) (k : ℕ) (α : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    MemCkHolderClosedBall R k α u ↔
      0 ≤ α ∧ α < 1 ∧ ContDiffOn ℝ k u (Metric.closedBall 0 R) ∧
        ∀ hα : 0 < α, ∀ γ ∈ multiIndicesEq N k, ∃ K : ℝ≥0,
          HolderOnWith K ⟨α, hα.le⟩ (multiDerivWithin γ u (Metric.closedBall 0 R))
            (Metric.closedBall 0 R) := by rfl

theorem ckHolderNorm_def (R : ℝ) (k : ℕ) (α : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    ckHolderNorm R k α u =
      (∑ γ ∈ multiIndicesLe N k,
          supNormOn (Metric.closedBall 0 R) (multiDerivWithin γ u (Metric.closedBall 0 R))) +
        if 0 < α then
          ∑ γ ∈ multiIndicesEq N k,
            holderSeminormOn α (Metric.closedBall 0 R)
              (multiDerivWithin γ u (Metric.closedBall 0 R))
        else 0 := by rfl

theorem memRealHolderClosedBall_def (R : ℝ) (s : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    MemRealHolderClosedBall R s u ↔ 0 ≤ s ∧ MemCkHolderClosedBall R ⌊s⌋₊ (s - ⌊s⌋₊) u := by rfl

theorem realHolderNorm_def (R : ℝ) (s : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    realHolderNorm R s u = ckHolderNorm R ⌊s⌋₊ (s - ⌊s⌋₊) u := by rfl

theorem ckHolderNorm_nonneg (R : ℝ) (k : ℕ) (α : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    0 ≤ ckHolderNorm R k α u := by
  rw [ckHolderNorm_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ supNormOn_nonneg _ _) ?_
  split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ holderSeminormOn_nonneg _ _ _
  · exact le_rfl

theorem realHolderNorm_nonneg (R : ℝ) (s : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    0 ≤ realHolderNorm R s u :=
  ckHolderNorm_nonneg _ _ _ _

theorem ckHolderNorm_zero_order_of_pos (R : ℝ) {α : ℝ} (hα : 0 < α)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    ckHolderNorm R 0 α u = holderNormOn α (Metric.closedBall 0 R) u := by
  simp only [ckHolderNorm_def, hα, ↓reduceIte, multiIndicesLe_zero, multiIndicesEq_zero,
    Finset.sum_singleton, holderNormOn_def]
  have heq : multiDerivWithin 0 u (Metric.closedBall 0 R) = u :=
    funext fun x ↦ multiDerivWithin_zero u _ x
  rw [heq]

theorem memCkHolderClosedBall_zero_iff {R : ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    MemCkHolderClosedBall R 0 α u ↔
      ∃ K : ℝ≥0, HolderOnWith K ⟨α, hα0.le⟩ u (Metric.closedBall 0 R) := by
  constructor
  · rintro ⟨_, _, _, hH⟩
    obtain ⟨K, hK⟩ := hH hα0 0 (by simp)
    refine ⟨K, ?_⟩
    simpa [show multiDerivWithin 0 u (Metric.closedBall 0 R) = u from
      funext (multiDerivWithin_zero u _)] using hK
  · rintro ⟨K, hK⟩
    refine ⟨hα0.le, hα1, contDiffOn_zero.mpr (hK.continuousOn hα0), fun _ γ hγ ↦ ?_⟩
    rw [multiIndicesEq_zero, Finset.mem_singleton] at hγ
    subst hγ
    refine ⟨K, ?_⟩
    simpa [show multiDerivWithin 0 u (Metric.closedBall 0 R) = u from
      funext (multiDerivWithin_zero u _)] using hK

theorem multiIndicesEq_one_eq_image (N : ℕ) :
    multiIndicesEq N 1 = Finset.univ.image (fun i : Fin N ↦ Pi.single i 1) := by
  ext γ
  simp only [mem_multiIndicesEq, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hsum
    have hex : ∃ i : Fin N, 0 < γ i := by
      by_contra! h0
      have hz : multiOrder γ = 0 := by
        rw [multiOrder_def]
        exact Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h0 i)
      omega
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      have hle : γ j ≤ multiOrder γ := by
        rw [multiOrder_def]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      simp only [Pi.single_eq_same]; omega
    · simp only [Pi.single_eq_of_ne hji]
      have hsub : γ i + γ j ≤ multiOrder γ := by
        rw [multiOrder_def]
        simpa [Finset.sum_pair (Ne.symm hji)] using
          Finset.sum_le_sum_of_subset_of_nonneg (s := {i, j}) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ ↦ Nat.zero_le _)
      omega
  · rintro ⟨i, rfl⟩
    exact multiOrder_single i 1

theorem ckHolderNorm_one_order_of_pos (R : ℝ) {α : ℝ} (hα : 0 < α)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    ckHolderNorm R 1 α u =
      supNormOn (Metric.closedBall 0 R) u +
        ∑ i : Fin N, holderNormOn α (Metric.closedBall 0 R)
          (multiDerivWithin (Pi.single i 1) u (Metric.closedBall 0 R)) := by
  have hinj : Function.Injective (fun i : Fin N ↦ (Pi.single i 1 : Fin N → ℕ)) := fun i j hij ↦ by
    by_contra hne
    have h1 := congrFun hij i
    dsimp only at h1
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    exact one_ne_zero h1
  have heq0 : multiDerivWithin 0 u (Metric.closedBall 0 R) = u :=
    funext fun x ↦ multiDerivWithin_zero u _ x
  rw [ckHolderNorm_def]
  simp only [hα, ↓reduceIte]
  rw [multiIndicesLe_succ N 0, Finset.sum_union (disjoint_multiIndicesLe_multiIndicesEq N 0),
    multiIndicesLe_zero, Finset.sum_singleton, heq0, Nat.zero_add,
    multiIndicesEq_one_eq_image, Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h), add_assoc, ← Finset.sum_add_distrib]
  simp_rw [holderNormOn_def]

theorem memRealHolderClosedBall_nat_add {R : ℝ} (k : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    MemRealHolderClosedBall R ((k : ℝ) + α) u ↔ MemCkHolderClosedBall R k α u := by
  have hs0 : 0 ≤ (k : ℝ) + α := by positivity
  have hfl : ⌊(k : ℝ) + α⌋₊ = k := by
    rw [Nat.floor_eq_iff hs0]
    exact ⟨by linarith, by linarith⟩
  simp [memRealHolderClosedBall_def, hs0, hfl]

theorem realHolderNorm_nat_add (R : ℝ) (k : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    realHolderNorm R ((k : ℝ) + α) u = ckHolderNorm R k α u := by
  have hs0 : 0 ≤ (k : ℝ) + α := by positivity
  have hfl : ⌊(k : ℝ) + α⌋₊ = k := by
    rw [Nat.floor_eq_iff hs0]
    exact ⟨by linarith, by linarith⟩
  simp [realHolderNorm_def, hfl]

/-! ### Symmetries on $\overline{B}$ -/

/-- Evenness with respect to $x_N$: $u(x', -x_N) = u(x', x_N)$ on $\overline{B}$. -/
def IsEvenLast (hN : 1 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x ∈ Metric.closedBall 0 1, u (reflectLast hN x) = u x

/-- Oddness with respect to $x_N$: $u(x', -x_N) = -u(x', x_N)$ on $\overline{B}$. -/
def IsOddLast (hN : 1 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x ∈ Metric.closedBall 0 1, u (reflectLast hN x) = -u x

/-- Axial symmetry around the $x_N$-axis: $u(x', x_N) = u(\|x'\| e_1', x_N)$ on $\overline{B}$. -/
def IsAxiallySymmetric (hN : 2 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x ∈ Metric.closedBall 0 1, u x = u (axialProj hN x)

theorem isEvenLast_def (hN : 1 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsEvenLast hN u ↔ ∀ x ∈ Metric.closedBall 0 1, u (reflectLast hN x) = u x := by rfl

theorem isOddLast_def (hN : 1 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsOddLast hN u ↔ ∀ x ∈ Metric.closedBall 0 1, u (reflectLast hN x) = -u x := by rfl

theorem isAxiallySymmetric_def (hN : 2 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsAxiallySymmetric hN u ↔ ∀ x ∈ Metric.closedBall 0 1, u x = u (axialProj hN x) := by rfl

theorem isOddLast_eq_zero_of_lastCoord_eq_zero (hN : 1 ≤ N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsOddLast hN u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1)
    (hxN : lastCoord hN x = 0) : u x = 0 := by
  have href : reflectLast hN x = x := by
    rw [reflectLast_def, hxN, neg_zero, ← hxN, equatorialJoin_equatorialProj_lastCoord]
  have h := hu x hx
  rw [href] at h
  linarith

theorem isOddLast_eq_zero_on_unitEquator (hN : 1 ≤ N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsOddLast hN u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ unitEquator hN) :
    u x = 0 := by
  obtain ⟨hx1, hx2⟩ := (mem_unitEquator_iff hN).mp hx
  exact isOddLast_eq_zero_of_lastCoord_eq_zero hN hu (sphere_subset_closedBall hx1) hx2

/-! ### Equatorial Pullback/Restriction and Weighted Derivative Extensions -/

/-- Pull back an equatorial function $\psi : \mathbb{R}^{N-1} \to \mathbb{R}$ to $\mathbb{R}^N$
via `equatorialProj`. -/
def liftEquatorialFn (ψ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ψ (equatorialProj x)

/-- Restrict a function $\psi : \mathbb{R}^N \to \mathbb{R}$ to the equatorial hyperplane
$\mathbb{R}^{N-1} \times \{0\}$. -/
def restrictEquatorialFn (ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x' : EuclideanSpace ℝ (Fin (N - 1))) : ℝ :=
  ψ (equatorialJoin x' 0)

@[simp]
theorem liftEquatorialFn_apply (ψ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    liftEquatorialFn ψ x = ψ (equatorialProj x) := by rfl

@[simp]
theorem restrictEquatorialFn_apply (ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x' : EuclideanSpace ℝ (Fin (N - 1))) :
    restrictEquatorialFn ψ x' = ψ (equatorialJoin x' 0) := by rfl

theorem restrictEquatorialFn_liftEquatorialFn (ψ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ)
    (x' : EuclideanSpace ℝ (Fin (N - 1))) :
    restrictEquatorialFn (liftEquatorialFn ψ) x' = ψ x' := by
  simp

theorem liftEquatorialFn_restrictEquatorialFn_of_mem_unitEquator (hN : 1 ≤ N)
    (ψ : EuclideanSpace ℝ (Fin N) → ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ unitEquator hN) :
    liftEquatorialFn (restrictEquatorialFn ψ) x = ψ x := by
  obtain ⟨_, hx2⟩ := (mem_unitEquator_iff hN).mp hx
  simp only [liftEquatorialFn, restrictEquatorialFn]
  rw [← hx2, equatorialJoin_equatorialProj_lastCoord hN x]

/-- Closed-ball extension of the weighted equatorial second partial derivative
$x_N \partial^2_{x_i x_j} v$ ($i, j \in \mathrm{Fin}\,(N - 1)$). -/
def weightedEqHessExt (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N) → ℝ)
    (i j : Fin (N - 1)) : EuclideanSpace ℝ (Fin N) → ℝ :=
  closedBallExt fun x ↦
    lastCoord hN x * multiDeriv (Pi.single ⟨i.1, by omega⟩ 1 + Pi.single ⟨j.1, by omega⟩ 1) v x

/-- Total $C^\alpha(\overline{B})$ norm $|x_N D^2_{x'} v|_{\alpha,\overline{B}}
= \sum_{i,j=1}^{N-1} |x_N \partial^2_{x_i x_j} v|_{\alpha,\overline{B}}$. -/
def weightedEqHessHolderNorm (hN : 1 ≤ N) (α : ℝ) (v : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
    holderNormOn α (Metric.closedBall 0 1) (weightedEqHessExt hN v i j)

/-- Closed-ball extension of the weighted equatorial first partial derivative
$x_N \partial_{x_j} \phi$ ($j \in \mathrm{Fin}\,(N - 1)$). -/
def weightedEqGradExt (hN : 1 ≤ N) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ)
    (j : Fin (N - 1)) : EuclideanSpace ℝ (Fin N) → ℝ :=
  closedBallExt fun x ↦
    lastCoord hN x * fderiv ℝ ϕ x (EuclideanSpace.single ⟨j.1, by omega⟩ 1)

/-- Total $C^\alpha(\overline{B})$ norm $|x_N \nabla_{x'} \phi|_{\alpha,\overline{B}}
= \sum_{j=1}^{N-1} |x_N \partial_{x_j} \phi|_{\alpha,\overline{B}}$. -/
def weightedEqGradHolderNorm (hN : 1 ≤ N) (α : ℝ) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∑ j : Fin (N - 1), holderNormOn α (Metric.closedBall 0 1) (weightedEqGradExt hN ϕ j)

/-- Closed-ball extension of the interior directional derivative $\partial_{x_N} \phi$. -/
def partialLastIntExt (hN : 1 ≤ N) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ) :
    EuclideanSpace ℝ (Fin N) → ℝ :=
  closedBallExt fun x ↦ fderiv ℝ ϕ x (eLast hN)

theorem weightedEqHessExt_def (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N) → ℝ)
    (i j : Fin (N - 1)) :
    weightedEqHessExt hN v i j = closedBallExt fun x ↦
      lastCoord hN x *
        multiDeriv (Pi.single ⟨i.1, by omega⟩ 1 + Pi.single ⟨j.1, by omega⟩ 1) v x := by rfl

theorem weightedEqHessHolderNorm_def (hN : 1 ≤ N) (α : ℝ) (v : EuclideanSpace ℝ (Fin N) → ℝ) :
    weightedEqHessHolderNorm hN α v = ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
      holderNormOn α (Metric.closedBall 0 1) (weightedEqHessExt hN v i j) := by rfl

theorem weightedEqGradExt_def (hN : 1 ≤ N) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ)
    (j : Fin (N - 1)) :
    weightedEqGradExt hN ϕ j = closedBallExt fun x ↦
      lastCoord hN x * fderiv ℝ ϕ x (EuclideanSpace.single ⟨j.1, by omega⟩ 1) := by rfl

theorem weightedEqGradHolderNorm_def (hN : 1 ≤ N) (α : ℝ) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ) :
    weightedEqGradHolderNorm hN α ϕ =
      ∑ j : Fin (N - 1), holderNormOn α (Metric.closedBall 0 1) (weightedEqGradExt hN ϕ j) := by rfl

theorem partialLastIntExt_def (hN : 1 ≤ N) (ϕ : EuclideanSpace ℝ (Fin N) → ℝ) :
    partialLastIntExt hN ϕ = closedBallExt fun x ↦ fderiv ℝ ϕ x (eLast hN) := by rfl

/-! ### $C^1_N(\overline{B})$ and Boundary-Value Problem Predicates -/

/-- Membership in $C^1_N(\overline{B})$: $v \in C(\overline{B})$ such that the directional
derivative $\partial_{x_N} v(x)$ exists for all $x \in B$ and extends continuously to
$\overline{B}$. -/
def MemC1LastClosedBall (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContinuousOn v (Metric.closedBall 0 1) ∧
    (∀ x ∈ Metric.ball 0 1, DifferentiableAt ℝ (fun t : ℝ ↦ v (x + t • eLast hN)) 0) ∧
    ∃ g : EuclideanSpace ℝ (Fin N) → ℝ,
      ContinuousOn g (Metric.closedBall 0 1) ∧
        ∀ x ∈ Metric.ball 0 1, deriv (fun t : ℝ ↦ v (x + t • eLast hN)) 0 = g x

/-- The canonical continuous normal-axis derivative $\partial_{x_N} v$ on $\overline{B}$ for
$v \in C^1_N(\overline{B})$. -/
def partialLastClosedBall (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N) → ℝ) :
    EuclideanSpace ℝ (Fin N) → ℝ :=
  closedBallExt fun x ↦ deriv (fun t : ℝ ↦ v (x + t • eLast hN)) 0

theorem memC1LastClosedBall_def (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N) → ℝ) :
    MemC1LastClosedBall hN v ↔
      ContinuousOn v (Metric.closedBall 0 1) ∧
        (∀ x ∈ Metric.ball 0 1, DifferentiableAt ℝ (fun t : ℝ ↦ v (x + t • eLast hN)) 0) ∧
        ∃ g : EuclideanSpace ℝ (Fin N) → ℝ,
          ContinuousOn g (Metric.closedBall 0 1) ∧
            ∀ x ∈ Metric.ball 0 1, deriv (fun t : ℝ ↦ v (x + t • eLast hN)) 0 = g x := by rfl

theorem partialLastClosedBall_def (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N) → ℝ) :
    partialLastClosedBall hN v =
      closedBallExt fun x ↦ deriv (fun t : ℝ ↦ v (x + t • eLast hN)) 0 := by rfl

theorem partialLastClosedBall_of_mem_ball (hN : 1 ≤ N) (v : EuclideanSpace ℝ (Fin N) → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    partialLastClosedBall hN v x = deriv (fun t : ℝ ↦ v (x + t • eLast hN)) 0 :=
  closedBallExt_of_mem_ball _ hx

theorem continuousOn_partialLastClosedBall (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : MemC1LastClosedBall hN v) :
    ContinuousOn (partialLastClosedBall hN v) (Metric.closedBall 0 1) := by
  obtain ⟨_, _, g, hg_cont, hg_eq⟩ := hv
  exact hg_cont.congr fun x hx ↦
    eqOn_closedBallExt_of_continuousOn hg_cont (fun y hy ↦ (hg_eq y hy).symm) hx

theorem memC1LastClosedBall_of_contDiffOn (hN : 1 ≤ N) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiffOn ℝ 1 v (Metric.closedBall 0 1)) :
    MemC1LastClosedBall hN v ∧
      Set.EqOn (partialLastClosedBall hN v) (partialLastExt hN v) (Metric.closedBall 0 1) := by
  have hv_ball : ContDiffOn ℝ 1 v (Metric.ball 0 1) := hv.mono ball_subset_closedBall
  have hdiff_ball : ∀ x ∈ Metric.ball 0 1, DifferentiableAt ℝ v x := fun x hx ↦
    (hv_ball.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hline_diff : ∀ x ∈ Metric.ball 0 1,
      DifferentiableAt ℝ (fun t : ℝ ↦ v (x + t • eLast hN)) 0 := fun x hx ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • eLast hN) (eLast hN) (0 : ℝ) := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (eLast hN)).const_add x
    have hv0 : DifferentiableAt ℝ v (x + (0 : ℝ) • eLast hN) := by simpa using hdiff_ball x hx
    exact (hv0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).differentiableAt
  have heq_ball : ∀ x ∈ Metric.ball 0 1,
      deriv (fun t : ℝ ↦ v (x + t • eLast hN)) 0 = partialLastExt hN v x := fun x hx ↦ by
    rw [deriv_add_smul_eLast_eq_fderiv hN (hdiff_ball x hx), partialLastExt_eq_of_mem_ball hN hx]
  have hcont_ext := partialLastExt_eqOn_closedBall hN hv
  refine ⟨⟨hv.continuousOn, hline_diff, partialLastExt hN v, hcont_ext, heq_ball⟩, ?_⟩
  exact eqOn_closedBallExt_of_continuousOn hcont_ext fun y hy ↦ (heq_ball y hy).symm

/-- Classical solution $u \in C^1(\overline{B}) \cap C^2(B)$ of the interior Backus problem (1.1):
$\Delta u = 0$ in $B$ and $\|\nabla u\| = g$ on $\mathcal{S}$. -/
def IsInteriorBackusSolution (g u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Metric.closedBall 0 1) ∧
    ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧
    (∀ x ∈ Metric.ball 0 1, Δ u x = 0) ∧
    ∀ x ∈ Metric.sphere 0 1, ‖fderivWithin ℝ u (Metric.closedBall 0 1) x‖ = g x

/-- Classical solution $v \in C^1_N(\overline{B}) \cap C^2(B)$ of the linearized oblique-derivative
equator problem (1.5)–(1.6): $\Delta v = 0$ in $B$, $\partial_{x_N} v = \varphi$ on $\mathcal{S}$,
and $v = \psi$ on $\mathcal{E}$. -/
def IsObliqueEquatorSolution (hN : 1 ≤ N)
    (φ ψ v : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  MemC1LastClosedBall hN v ∧
    ContDiffOn ℝ 2 v (Metric.ball 0 1) ∧
    (∀ x ∈ Metric.ball 0 1, Δ v x = 0) ∧
    (∀ x ∈ Metric.sphere 0 1, partialLastClosedBall hN v x = φ x) ∧
    ∀ x ∈ unitEquator hN, v x = ψ x

/-- Classical solution $w \in C(\overline{B}) \cap C^2(B)$ of the Laplace–Dirichlet problem (2.1):
$\Delta w = 0$ in $B$ and $w = \varphi$ on $\mathcal{S}$. -/
def IsBallDirichletSolution (φ w : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContinuousOn w (Metric.closedBall 0 1) ∧
    ContDiffOn ℝ 2 w (Metric.ball 0 1) ∧
    (∀ x ∈ Metric.ball 0 1, Δ w x = 0) ∧
    ∀ x ∈ Metric.sphere 0 1, w x = φ x

/-- Classical solution $Z \in C(\overline{D}) \cap C^2(D)$ of the equatorial Poisson problem (2.5):
$-\Delta_{x'} Z = f$ in $D$ and $Z = \psi$ on $\partial D$. -/
def IsEquatorialPoissonSolution
    (f ψ Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) : Prop :=
  ContinuousOn Z (Metric.closedBall 0 1) ∧
    ContDiffOn ℝ 2 Z (Metric.ball 0 1) ∧
    (∀ x' ∈ Metric.ball 0 1, -Δ Z x' = f x') ∧
    ∀ x' ∈ Metric.sphere 0 1, Z x' = ψ x'

theorem isInteriorBackusSolution_def (g u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsInteriorBackusSolution g u ↔
      ContDiffOn ℝ 1 u (Metric.closedBall 0 1) ∧
        ContDiffOn ℝ 2 u (Metric.ball 0 1) ∧
        (∀ x ∈ Metric.ball 0 1, Δ u x = 0) ∧
        ∀ x ∈ Metric.sphere 0 1, ‖fderivWithin ℝ u (Metric.closedBall 0 1) x‖ = g x := by rfl

theorem isObliqueEquatorSolution_def (hN : 1 ≤ N)
    (φ ψ v : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsObliqueEquatorSolution hN φ ψ v ↔
      MemC1LastClosedBall hN v ∧
        ContDiffOn ℝ 2 v (Metric.ball 0 1) ∧
        (∀ x ∈ Metric.ball 0 1, Δ v x = 0) ∧
        (∀ x ∈ Metric.sphere 0 1, partialLastClosedBall hN v x = φ x) ∧
        ∀ x ∈ unitEquator hN, v x = ψ x := by rfl

theorem isBallDirichletSolution_def (φ w : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsBallDirichletSolution φ w ↔
      ContinuousOn w (Metric.closedBall 0 1) ∧
        ContDiffOn ℝ 2 w (Metric.ball 0 1) ∧
        (∀ x ∈ Metric.ball 0 1, Δ w x = 0) ∧
        ∀ x ∈ Metric.sphere 0 1, w x = φ x := by rfl

theorem isEquatorialPoissonSolution_def
    (f ψ Z : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) :
    IsEquatorialPoissonSolution f ψ Z ↔
      ContinuousOn Z (Metric.closedBall 0 1) ∧
        ContDiffOn ℝ 2 Z (Metric.ball 0 1) ∧
        (∀ x' ∈ Metric.ball 0 1, -Δ Z x' = f x') ∧
        ∀ x' ∈ Metric.sphere 0 1, Z x' = ψ x' := by rfl

/-- Baseline witness: the laminar height potential $f(x) = x_N$ solves the interior Backus problem
(1.1) on $B$ with constant boundary data $g \equiv 1$. -/
theorem isInteriorBackusSolution_heightPotential (hN : 1 ≤ N) :
    IsInteriorBackusSolution (fun _ ↦ (1 : ℝ)) (heightPotential hN) := by
  have heq : heightPotential hN = ⇑(lastCoordCLM hN) :=
    funext fun x ↦ (heightPotential_apply hN x).trans (lastCoordCLM_apply hN x).symm
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (heightPotential hN) := by
    rw [heq]; exact (lastCoordCLM hN).contDiff
  refine ⟨(hcd.of_le (by norm_num)).contDiffOn, (hcd.of_le (by norm_num)).contDiffOn,
    fun x _ ↦ laplacian_heightPotential hN x, fun x hx ↦ ?_⟩
  rw [(hasFDerivAt_heightPotential hN x).hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_closedBall one_pos x (sphere_subset_closedBall hx))]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_clm_eq_sum_single, one_pow]
  rw [Finset.sum_eq_single (lastIdx hN)]
  · simp
  · intro i _ hi
    simp [lastCoord_single_ne hN hi]
  · intro h; exact absurd (Finset.mem_univ _) h

end Papers.arxiv_2212_00413
