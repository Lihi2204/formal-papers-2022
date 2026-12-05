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

public import Papers.arxiv_2212_00413.EuclideanSplitting
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Multi-Index Definitions and Closed-Ball $C^k$ Jet Extension

This module defines multi-index orders (`multiOrder`), factorials (`multiFactorial`), monomials
(`multiMonomial`), finite index sets (`multiIndicesEq`, `multiIndicesLe`), multi-index partial
derivatives (`multiDeriv`, `multiDerivWithin`) on `EuclideanSpace ℝ (Fin N)`,
`UniqueDiffOn ℝ (closedBall x₀ R)` (`uniqueDiffOn_closedBall`), and the closed-ball derivative
extension criterion (`contDiffOn_closedBall_of_continuous_iteratedFDeriv`).

## Main declarations

* `Papers.arxiv_2212_00413.multiOrder`, `Papers.arxiv_2212_00413.multiFactorial`,
  `Papers.arxiv_2212_00413.multiMonomial`.
* `Papers.arxiv_2212_00413.multiIndicesEq`, `Papers.arxiv_2212_00413.multiIndicesLe`.
* `Papers.arxiv_2212_00413.multiIndexCoord`, `Papers.arxiv_2212_00413.multiIndexTuple`,
  `Papers.arxiv_2212_00413.coordHist`.
* `Papers.arxiv_2212_00413.multiDeriv`, `Papers.arxiv_2212_00413.multiDerivWithin`.
* `Papers.arxiv_2212_00413.uniqueDiffOn_closedBall`,
  `Papers.arxiv_2212_00413.eqOn_closedBall_of_ball`,
  `Papers.arxiv_2212_00413.hasFTaylorSeriesUpToOn_closedBall_of_contDiffOn`,
  `Papers.arxiv_2212_00413.contDiffOn_closedBall_of_continuous_iteratedFDeriv`,
  `Papers.arxiv_2212_00413.iteratedFDerivWithin_closedBall_eq_of_continuous_jet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Sections 1–4
multi-index notation ($|\gamma|$, $\gamma!$, $z^\gamma$, $D^\gamma u$) and continuous boundary
extension of derivatives on $\overline{B}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped ContDiff

variable {N : ℕ}

/-- Total order $|\gamma| = \sum_i \gamma_i$ of a multi-index
$\gamma : \mathrm{Fin}\,N \to \mathbb{N}$. -/
def multiOrder (γ : Fin N → ℕ) : ℕ := ∑ i : Fin N, γ i

/-- Multi-index factorial $\gamma! = \prod_i \gamma_i!$. -/
def multiFactorial (γ : Fin N → ℕ) : ℕ := ∏ i : Fin N, (γ i).factorial

/-- Multi-index monomial $z^\gamma = \prod_i z_i^{\gamma_i}$ for $z \in \mathbb{R}^N$. -/
def multiMonomial (z : EuclideanSpace ℝ (Fin N)) (γ : Fin N → ℕ) : ℝ :=
  ∏ i : Fin N, z i ^ γ i

/-- Finset of all multi-indices $\gamma : \mathrm{Fin}\,N \to \mathbb{N}$ of exact order
$|\gamma| = k$. -/
def multiIndicesEq (N k : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N ↦ Finset.range (k + 1)).filter fun γ ↦ multiOrder γ = k

/-- Finset of all multi-indices $\gamma : \mathrm{Fin}\,N \to \mathbb{N}$ of order
$|\gamma| \le k$. -/
def multiIndicesLe (N k : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N ↦ Finset.range (k + 1)).filter fun γ ↦ multiOrder γ ≤ k

private def multiIndexList (γ : Fin N → ℕ) : List (Fin N) :=
  (List.finRange N).flatMap fun i ↦ List.replicate (γ i) i

private theorem multiIndexList_length (γ : Fin N → ℕ) :
    (multiIndexList γ).length = multiOrder γ := by
  simp only [multiIndexList, List.length_flatMap, List.length_replicate, multiOrder]
  rw [← Fin.sum_univ_def]

private theorem count_flatMap_replicate {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (γ : α → ℕ) (a : α) :
    (l.flatMap fun i ↦ List.replicate (γ i) i).count a = if a ∈ l then γ a else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.count_append, ih hl.2, List.count_replicate]
    by_cases hxa : x = a
    · subst hxa
      simp [hl.1]
    · simp [hxa, List.mem_cons, Ne.symm hxa]

private theorem multiIndexList_count (γ : Fin N → ℕ) (i : Fin N) :
    (multiIndexList γ).count i = γ i := by
  simpa [multiIndexList, List.mem_finRange] using
    count_flatMap_replicate (List.finRange N) (List.nodup_finRange N) γ i

/-- Canonical coordinate sequence `Fin (multiOrder γ) → Fin N` listing `i` with multiplicity
`γ i`. -/
def multiIndexCoord (γ : Fin N → ℕ) : Fin (multiOrder γ) → Fin N :=
  fun m ↦ (multiIndexList γ)[m.1]'(by rw [multiIndexList_length]; exact m.2)

/-- Canonical `multiOrder γ`-tuple of standard unit vectors `EuclideanSpace.single i 1` with
multiplicity `γ i` for each `i : Fin N`. -/
def multiIndexTuple (γ : Fin N → ℕ) : Fin (multiOrder γ) → EuclideanSpace ℝ (Fin N) :=
  fun m ↦ EuclideanSpace.single (multiIndexCoord γ m) 1

/-- Multi-index partial derivative $D^\gamma u(x)$ via `iteratedFDeriv`. -/
def multiDeriv (γ : Fin N → ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  iteratedFDeriv ℝ (multiOrder γ) u x (multiIndexTuple γ)

/-- Within-set multi-index partial derivative $D^\gamma_S u(x)$ via `iteratedFDerivWithin`. -/
def multiDerivWithin (γ : Fin N → ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  iteratedFDerivWithin ℝ (multiOrder γ) u s x (multiIndexTuple γ)

/-- Multiplicity histogram of a tuple `f : Fin m → Fin N`. -/
def coordHist {m : ℕ} (f : Fin m → Fin N) : Fin N → ℕ :=
  fun i ↦ (Finset.univ.filter fun r : Fin m ↦ f r = i).card

theorem multiOrder_zero : multiOrder (0 : Fin N → ℕ) = 0 := by simp [multiOrder]

theorem multiOrder_add (γ₁ γ₂ : Fin N → ℕ) :
    multiOrder (γ₁ + γ₂) = multiOrder γ₁ + multiOrder γ₂ := by
  simp [multiOrder, Finset.sum_add_distrib]

@[simp]
theorem multiOrder_single (i : Fin N) (k : ℕ) :
    multiOrder (Pi.single i k) = k := by
  simp [multiOrder]

theorem multiFactorial_pos (γ : Fin N → ℕ) : 0 < multiFactorial γ :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

@[simp]
theorem multiFactorial_zero : multiFactorial (0 : Fin N → ℕ) = 1 := by
  simp [multiFactorial]

@[simp]
theorem multiMonomial_zero_index (z : EuclideanSpace ℝ (Fin N)) :
    multiMonomial z 0 = 1 := by
  simp [multiMonomial]

@[simp]
theorem multiMonomial_zero_point {γ : Fin N → ℕ} (hγ : multiOrder γ ≠ 0) :
    multiMonomial 0 γ = 0 := by
  have hex : ∃ i : Fin N, 0 < γ i := by
    by_contra! h
    exact hγ (Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i))
  obtain ⟨i, hi⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi.ne'])

@[simp]
theorem mem_multiIndicesEq {N k : ℕ} {γ : Fin N → ℕ} :
    γ ∈ multiIndicesEq N k ↔ multiOrder γ = k := by
  simp only [multiIndicesEq, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : γ i ≤ multiOrder γ :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

@[simp]
theorem mem_multiIndicesLe {N k : ℕ} {γ : Fin N → ℕ} :
    γ ∈ multiIndicesLe N k ↔ multiOrder γ ≤ k := by
  simp only [multiIndicesLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : γ i ≤ multiOrder γ :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

@[simp]
theorem multiIndicesEq_zero (N : ℕ) : multiIndicesEq N 0 = {0} := by
  ext γ
  simp only [mem_multiIndicesEq, Finset.mem_singleton, multiOrder]
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h; ext i; exact h i (Finset.mem_univ i)
  · rintro rfl i _; rfl

@[simp]
theorem multiIndicesLe_zero (N : ℕ) : multiIndicesLe N 0 = {0} := by
  ext γ
  simp only [mem_multiIndicesLe, Finset.mem_singleton, Nat.le_zero, ← mem_multiIndicesEq]
  simp [multiIndicesEq_zero]

theorem multiIndicesLe_succ (N k : ℕ) :
    multiIndicesLe N (k + 1) = multiIndicesLe N k ∪ multiIndicesEq N (k + 1) := by
  ext γ
  simp only [mem_multiIndicesLe, Finset.mem_union, mem_multiIndicesEq]
  omega

theorem disjoint_multiIndicesLe_multiIndicesEq (N k : ℕ) :
    Disjoint (multiIndicesLe N k) (multiIndicesEq N (k + 1)) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_multiIndicesLe] at h1; rw [mem_multiIndicesEq] at h2; omega

theorem sum_multiIndicesLe_eq_sum_range {M : Type*} [AddCommMonoid M] (N k : ℕ)
    (f : (Fin N → ℕ) → M) :
    ∑ γ ∈ multiIndicesLe N k, f γ =
      ∑ m ∈ Finset.range (k + 1), ∑ γ ∈ multiIndicesEq N m, f γ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [multiIndicesLe_succ, Finset.sum_union (disjoint_multiIndicesLe_multiIndicesEq N k), ih]
    conv_rhs => rw [Finset.sum_range_succ]

private theorem list_ofFn_multiIndexCoord (γ : Fin N → ℕ) :
    List.ofFn (multiIndexCoord γ) = multiIndexList γ := by
  refine List.ext_getElem (by rw [List.length_ofFn, multiIndexList_length]) fun i hi _ ↦ ?_
  simp [multiIndexCoord]

theorem list_ofFn_multiIndexCoord_count (γ : Fin N → ℕ) (i : Fin N) :
    (List.ofFn (multiIndexCoord γ)).count i = γ i := by
  rw [list_ofFn_multiIndexCoord, multiIndexList_count]

@[simp]
theorem norm_multiIndexTuple (γ : Fin N → ℕ) (m : Fin (multiOrder γ)) :
    ‖multiIndexTuple γ m‖ = 1 := by
  simp [multiIndexTuple]

theorem multiOrder_def (γ : Fin N → ℕ) : multiOrder γ = ∑ i : Fin N, γ i := by rfl

theorem multiFactorial_def (γ : Fin N → ℕ) :
    multiFactorial γ = ∏ i : Fin N, (γ i).factorial := by rfl

theorem coordHist_def {m : ℕ} (f : Fin m → Fin N) :
    coordHist f = fun i ↦ (Finset.univ.filter fun r : Fin m ↦ f r = i).card := by rfl

theorem multiMonomial_def (z : EuclideanSpace ℝ (Fin N)) (γ : Fin N → ℕ) :
    multiMonomial z γ = ∏ i : Fin N, z i ^ γ i := by rfl

theorem multiIndexTuple_apply (γ : Fin N → ℕ) (m : Fin (multiOrder γ)) :
    multiIndexTuple γ m = EuclideanSpace.single (multiIndexCoord γ m) 1 := by rfl

theorem multiDeriv_def (γ : Fin N → ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    multiDeriv γ u x = iteratedFDeriv ℝ (multiOrder γ) u x (multiIndexTuple γ) := by rfl

theorem multiDerivWithin_def (γ : Fin N → ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    multiDerivWithin γ u s x =
      iteratedFDerivWithin ℝ (multiOrder γ) u s x (multiIndexTuple γ) := by rfl

@[simp]
theorem multiDeriv_zero (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    multiDeriv 0 u x = u x := by
  have hz : multiOrder (0 : Fin N → ℕ) = 0 := multiOrder_zero
  have h0 : multiIndexTuple (0 : Fin N → ℕ) = Fin.elim0 ∘ Fin.cast hz := by
    funext r; exact absurd r.2 (by simp [hz])
  rw [multiDeriv_def, h0]
  have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (v : Fin n₂ → EuclideanSpace ℝ (Fin N)),
      iteratedFDeriv ℝ n₁ u x (v ∘ Fin.cast h) = iteratedFDeriv ℝ n₂ u x v := fun h v ↦ by
    subst h; rfl
  rw [hcast hz]; simp

@[simp]
theorem multiDerivWithin_zero (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    multiDerivWithin 0 u s x = u x := by
  have hz : multiOrder (0 : Fin N → ℕ) = 0 := multiOrder_zero
  have h0 : multiIndexTuple (0 : Fin N → ℕ) = Fin.elim0 ∘ Fin.cast hz := by
    funext r; exact absurd r.2 (by simp [hz])
  rw [multiDerivWithin_def, h0]
  have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (v : Fin n₂ → EuclideanSpace ℝ (Fin N)),
      iteratedFDerivWithin ℝ n₁ u s x (v ∘ Fin.cast h) =
        iteratedFDerivWithin ℝ n₂ u s x v := fun h v ↦ by
    subst h; rfl
  rw [hcast hz]; simp

/-- Any closed ball of positive radius in a real normed space has unique derivatives. -/
theorem uniqueDiffOn_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {R : ℝ} (hR : 0 < R) : UniqueDiffOn ℝ (Metric.closedBall x₀ R) :=
  uniqueDiffOn_convex (convex_closedBall x₀ R)
    (by rw [interior_closedBall x₀ hR.ne']; exact ⟨x₀, mem_ball_self hR⟩)

theorem continuousOn_multiDerivWithin {k : ℕ} (γ : Fin N → ℕ) (hγ : multiOrder γ ≤ k)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (hu : ContDiffOn ℝ k u (Metric.closedBall x₀ R)) :
    ContinuousOn (fun z ↦ multiDerivWithin γ u (Metric.closedBall x₀ R) z)
      (Metric.closedBall x₀ R) := by
  have hc : ContinuousOn (iteratedFDerivWithin ℝ (multiOrder γ) u (Metric.closedBall x₀ R))
      (Metric.closedBall x₀ R) :=
    hu.continuousOn_iteratedFDerivWithin (by exact_mod_cast hγ) (uniqueDiffOn_closedBall hR)
  exact ((ContinuousMultilinearMap.apply ℝ _ ℝ (multiIndexTuple γ)).continuous.comp_continuousOn
    hc).congr fun _ _ ↦ by rw [multiDerivWithin_def]; rfl

theorem iteratedFDerivWithin_closedBall_of_mem_ball {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {f : E → F}
    {x₀ x : E} {R : ℝ} (hx : x ∈ Metric.ball x₀ R) :
    iteratedFDerivWithin ℝ m f (Metric.closedBall x₀ R) x = iteratedFDeriv ℝ m f x := by
  rw [iteratedFDerivWithin_congr_set
    (Filter.eventuallyEqSet_univ.mpr (Metric.closedBall_mem_nhds_of_mem hx)) m,
    iteratedFDerivWithin_univ]

/-- Two continuous maps into a Hausdorff space agreeing on `ball x₀ R` (`0 < R`) agree on
`closedBall x₀ R`. -/
theorem eqOn_closedBall_of_ball {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] [T2Space Y] {f g : E → Y} {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Metric.closedBall x₀ R))
    (hg : ContinuousOn g (Metric.closedBall x₀ R))
    (heq : Set.EqOn f g (Metric.ball x₀ R)) :
    Set.EqOn f g (Metric.closedBall x₀ R) := by
  intro x hx
  have hx' : x ∈ closure (Metric.ball x₀ R) := (closure_ball x₀ hR.ne').symm ▸ hx
  have : (𝓝[Metric.ball x₀ R] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx'
  have h1 : Tendsto f (𝓝[Metric.ball x₀ R] x) (𝓝 (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono x ball_subset_closedBall)
  have h2 : Tendsto g (𝓝[Metric.ball x₀ R] x) (𝓝 (g x)) :=
    (hg x hx).mono_left (nhdsWithin_mono x ball_subset_closedBall)
  exact tendsto_nhds_unique h1
    (h2.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (heq hy).symm))

/-- **Closed-ball $C^k$ jet extension criterion.** If `u` is `C^k` on `ball x₀ R` (`0 < R`),
continuous on `closedBall x₀ R`, and each `iteratedFDeriv ℝ m u` (`m ≤ k`) extends continuously
to `closedBall x₀ R`, then `ContDiffOn ℝ k u (closedBall x₀ R)`. -/
theorem hasFTaylorSeriesUpToOn_closedBall_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {x₀ : E} {R : ℝ}
    (hR : 0 < R) {u : E → F} {J : E → FormalMultilinearSeries ℝ E F}
    (hu_cd : ContDiffOn ℝ k u (Metric.ball x₀ R))
    (hu_c : ContinuousOn u (Metric.closedBall x₀ R))
    (hJ_c : ∀ m ≤ k, ContinuousOn (fun x ↦ J x m) (Metric.closedBall x₀ R))
    (hJ_eq : ∀ m ≤ k, Set.EqOn (fun x ↦ J x m) (iteratedFDeriv ℝ m u) (Metric.ball x₀ R)) :
    HasFTaylorSeriesUpToOn (k : ℕ∞ω) u J (Metric.closedBall x₀ R) := by
  have hcl : closure (Metric.ball x₀ R) = Metric.closedBall x₀ R := closure_ball x₀ hR.ne'
  have hzero : ∀ x ∈ Metric.closedBall x₀ R, (J x 0).curry0 = u x := by
    have h1 : ContinuousOn (fun y ↦ (J y 0).curry0) (Metric.closedBall x₀ R) :=
      (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn (hJ_c 0 (Nat.zero_le k))
    have heq : Set.EqOn (fun y ↦ (J y 0).curry0) u (Metric.ball x₀ R) := fun y hy ↦ by
      have h0 : J y 0 = iteratedFDeriv ℝ 0 u y := hJ_eq 0 (Nat.zero_le k) hy
      change (J y 0).curry0 = u y
      rw [h0]
      simp [iteratedFDeriv_zero_eq_comp]
    exact fun x hx ↦ eqOn_closedBall_of_ball hR h1 hu_c heq hx
  refine ⟨hzero, fun m hm x hx ↦ ?_, fun m hm ↦ hJ_c m (by exact_mod_cast hm)⟩
  have hmk : m < k := by exact_mod_cast hm
  have hdiff : DifferentiableOn ℝ (fun y ↦ J y m) (Metric.ball x₀ R) := by
    refine (hu_cd.differentiableOn_iteratedFDerivWithin (m := m) (by exact_mod_cast hmk)
      isOpen_ball.uniqueDiffOn).congr fun y hy ↦ ?_
    have hy0 : J y m = iteratedFDeriv ℝ m u y := hJ_eq m hmk.le hy
    rw [hy0, iteratedFDerivWithin_of_isOpen m isOpen_ball hy]
  have hfderiv : Set.EqOn (fderiv ℝ (fun y ↦ J y m)) (fun y ↦ (J y (m + 1)).curryLeft)
      (Metric.ball x₀ R) := by
    intro y hy
    have hcongr : (fun z ↦ J z m) =ᶠ[𝓝 y] iteratedFDeriv ℝ m u :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ hJ_eq m hmk.le hz
    rw [hcongr.fderiv_eq, fderiv_iteratedFDeriv]
    have hy1 : J y (m + 1) = iteratedFDeriv ℝ (m + 1) u y := hJ_eq (m + 1) hmk hy
    change (iteratedFDeriv ℝ (m + 1) u y).curryLeft = (J y (m + 1)).curryLeft
    rw [hy1]
  have htend : Tendsto (fderiv ℝ (fun y ↦ J y m)) (𝓝[Metric.ball x₀ R] x)
      (𝓝 ((J x (m + 1)).curryLeft)) := by
    have hcont : ContinuousOn (fun y ↦ (J y (m + 1)).curryLeft) (Metric.closedBall x₀ R) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F
        ).continuous.comp_continuousOn (hJ_c (m + 1) hmk)
    refine ((hcont x hx).mono_left (nhdsWithin_mono x ball_subset_closedBall)).congr' ?_
    exact eventually_nhdsWithin_of_forall fun y hy ↦ (hfderiv hy).symm
  rw [← hcl]
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff (convex_ball x₀ R) isOpen_ball
    (fun y hy ↦ (hJ_c m hmk.le y (hcl ▸ hy)).mono ball_subset_closedBall) htend

/-- **Closed-ball $C^k$ regularity from continuous derivative extensions.** -/
theorem contDiffOn_closedBall_of_continuous_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {x₀ : E} {R : ℝ}
    (hR : 0 < R) {u : E → F} (hu_cd : ContDiffOn ℝ k u (Metric.ball x₀ R))
    (hu_c : ContinuousOn u (Metric.closedBall x₀ R))
    (h_ext : ∀ m ≤ k, ∃ Jm : E → (E [×m]→L[ℝ] F),
      ContinuousOn Jm (Metric.closedBall x₀ R) ∧
        Set.EqOn Jm (iteratedFDeriv ℝ m u) (Metric.ball x₀ R)) :
    ContDiffOn ℝ k u (Metric.closedBall x₀ R) := by
  classical
  let J : E → FormalMultilinearSeries ℝ E F := fun x m ↦
    if hm : m ≤ k then (h_ext m hm).choose x else 0
  have hJ_c : ∀ m ≤ k, ContinuousOn (fun x ↦ J x m) (Metric.closedBall x₀ R) := fun m hm ↦ by
    simpa only [J, hm, ↓reduceDIte] using (h_ext m hm).choose_spec.1
  have hJ_eq : ∀ m ≤ k, Set.EqOn (fun x ↦ J x m) (iteratedFDeriv ℝ m u) (Metric.ball x₀ R) :=
    fun m hm ↦ by simpa only [J, hm, ↓reduceDIte] using (h_ext m hm).choose_spec.2
  exact (hasFTaylorSeriesUpToOn_closedBall_of_contDiffOn hR hu_cd hu_c hJ_c hJ_eq).contDiffOn

theorem iteratedFDerivWithin_closedBall_eq_of_continuous_jet {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {x₀ : E} {R : ℝ}
    (hR : 0 < R) {u : E → F} {J : E → FormalMultilinearSeries ℝ E F}
    (hu_cd : ContDiffOn ℝ k u (Metric.ball x₀ R))
    (hu_c : ContinuousOn u (Metric.closedBall x₀ R))
    (hJ_c : ∀ m ≤ k, ContinuousOn (fun x ↦ J x m) (Metric.closedBall x₀ R))
    (hJ_eq : ∀ m ≤ k, Set.EqOn (fun x ↦ J x m) (iteratedFDeriv ℝ m u) (Metric.ball x₀ R))
    {m : ℕ} (hm : m ≤ k) {x : E} (hx : x ∈ Metric.closedBall x₀ R) :
    iteratedFDerivWithin ℝ m u (Metric.closedBall x₀ R) x = J x m :=
  ((hasFTaylorSeriesUpToOn_closedBall_of_contDiffOn hR hu_cd hu_c hJ_c hJ_eq
      ).eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hm)
      (uniqueDiffOn_closedBall hR) hx).symm

end Papers.arxiv_2212_00413
