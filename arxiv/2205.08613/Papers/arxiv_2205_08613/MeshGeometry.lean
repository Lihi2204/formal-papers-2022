module

/- Source paper attribution (adapted work):
   Adapted from: Lucian Nita, Eduardo M. G. Vila, Marta A. Zagorowska, Eric C. Kerrigan,
   Yuanbo Nie, Ian McInerney, and Paola Falugi, "Fast and accurate method for computing
   non-smooth solutions to constrained control problems", arXiv:2205.08613 (v1),
   https://arxiv.org/abs/2205.08613 (DOI: 10.23919/ECC55457.2022.9838569).
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original authors is implied.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time-Mesh Partitioning, Uniform Meshes, and Flexible-Mesh Geometry

This module formalizes the one-dimensional time-mesh discretizations, uniform meshes,
quasi-flexible mesh interval-length constraints, and affine reference-to-panel maps used in
integrated residual methods for constrained control and differential-algebraic problems,
following Nita et al., `arXiv:2205.08613v1`. All results are proved under standard Lean axioms.

Given a horizon $[t_0, t_f] \subset \mathbb{R}$ partitioned by $N + 1$ time-mesh nodes
$t : \mathrm{Fin}\,(N + 1) \to \mathbb{R}$ with fixed endpoints $t_0$ and $t_f$, we establish:
1. Subinterval containment, exact horizon covering $\bigcup_i [t_i, t_{i+1}] = [t_0, t_f]$ for
   monotone meshes with $N > 0$, and pairwise disjointness of open subinterval interiors
   $(t_i, t_{i+1})$ under strict monotonicity.
2. Properties of the equidistant uniform mesh $t_i = t_0 + i (t_f - t_0) / N$, together with the
   parity characterization showing that a uniform mesh on $[0, t_f]$ ($t_f > 0$) contains $t_f / 2$
   if and only if $N$ is even, so for $N = 15$ the midpoint $t_f / 2$ lies strictly at the center
   of $(t_7, t_8)$ rather than at a mesh node.
3. Both the full-index flexible-mesh constraint (`IsFlexibleMesh`, bounding $t_{i+1} - t_i$ for
   $0 \le i < N$) and the literal printed constraint (`IsLiteralFlexibleMesh`, bounding
   $t_{i+1} - t_i$ for $1 \le i < N$): full-index constraints enforce strict node ordering for all
   $\phi < 1$, whereas literal constraints enforce strict node ordering across all feasible meshes
   if and only if $(N - 1)\phi < 1$.
4. Collapse of both flexible-mesh formulations at $\phi = 0$ to `uniformMesh`, and monotonicity,
   surjectivity onto $[t_i, t_{i+1}]$, and node-injectivity preservation of `affinePanelMap`.

## Main declarations

* `Papers.arxiv_2205_08613.meshSubinterval`,
  `Papers.arxiv_2205_08613.meshSubinterval_subset_Icc`,
  `Papers.arxiv_2205_08613.iUnion_meshSubinterval_eq_Icc`,
  `Papers.arxiv_2205_08613.disjoint_Ioo_of_strictMono`.
* `Papers.arxiv_2205_08613.uniformMesh`,
  `Papers.arxiv_2205_08613.exists_uniformMesh_eq_half_iff_even`,
  `Papers.arxiv_2205_08613.uniformMesh_fifteen_ne_half`,
  `Papers.arxiv_2205_08613.not_exists_uniformMesh_fifteen_eq_half`,
  `Papers.arxiv_2205_08613.uniformMesh_fifteen_midpoint_interval_seven`.
* `Papers.arxiv_2205_08613.IsFlexibleMesh`,
  `Papers.arxiv_2205_08613.IsLiteralFlexibleMesh`,
  `Papers.arxiv_2205_08613.erratum1_literal_flexible_mesh_counterexample`,
  `Papers.arxiv_2205_08613.not_forall_strictMono_of_isLiteralFlexibleMesh`,
  `Papers.arxiv_2205_08613.strictMono_of_isFlexibleMesh`,
  `Papers.arxiv_2205_08613.forall_isLiteralFlexibleMesh_strictMono_iff`.
* `Papers.arxiv_2205_08613.isFlexibleMesh_uniformMesh`,
  `Papers.arxiv_2205_08613.isFlexibleMesh_zero_iff_eq_uniformMesh`,
  `Papers.arxiv_2205_08613.isLiteralFlexibleMesh_zero_iff_eq_uniformMesh`.
* `Papers.arxiv_2205_08613.affinePanelMap`,
  `Papers.arxiv_2205_08613.affinePanelMap_mem_meshSubinterval`,
  `Papers.arxiv_2205_08613.image_affinePanelMap_Icc`,
  `Papers.arxiv_2205_08613.strictMono_affinePanelMap`,
  `Papers.arxiv_2205_08613.injective_affinePanelMap_comp`.

## Source correspondence

* `Problem/numsol.tex`, Eq. (3): `meshSubinterval`,
  `meshSubinterval_subset_Icc`, `iUnion_meshSubinterval_eq_Icc`.
* `Problem/numsol.tex`, Eq. (7): `uniformMesh`, `strictMono_uniformMesh`,
  `monotone_uniformMesh`, `uniformMesh_mem_Icc`.
* `QuasiFlexibleMesh/quasiFlexibleMesh.tex`, Eq. (12a)–(12b) and line 25: `IsFlexibleMesh`,
  `IsLiteralFlexibleMesh`, `strictMono_of_isFlexibleMesh`, `disjoint_Ioo_of_strictMono`,
  `disjoint_Ioo_of_isFlexibleMesh`, `forall_isLiteralFlexibleMesh_strictMono_iff`.
* `QuasiFlexibleMesh/quasiFlexibleMesh.tex`, lines 36–37: `affinePanelMap`,
  `affinePanelMap_mem_meshSubinterval`, `image_affinePanelMap_Icc`, `strictMono_affinePanelMap`,
  `injective_affinePanelMap_comp`.
* `QuasiFlexibleMesh/perf.tex`, line 3: `isFlexibleMesh_uniformMesh`,
  `isFlexibleMesh_zero_iff_eq_uniformMesh`, `isLiteralFlexibleMesh_zero_iff_eq_uniformMesh`.
* `Results/solution1.tex`, lines 4, 8, and 13, and `Results/performance2.tex`, line 8:
  `exists_uniformMesh_eq_half_iff_even`, `uniformMesh_fifteen_ne_half`,
  `not_exists_uniformMesh_fifteen_eq_half`, `uniformMesh_fifteen_satellite_ne_half`,
  `uniformMesh_fifteen_midpoint_interval_seven`, `erratum1_literal_flexible_mesh_counterexample`,
  `not_forall_strictMono_of_isLiteralFlexibleMesh`.

## Formalization Notes

Two minor statement discrepancies in `arXiv:2205.08613v1` are recorded and resolved here:
1. In `QuasiFlexibleMesh/quasiFlexibleMesh.tex`, lines 18–25, the panel
   bounds are indexed over $i \in \{1, \dots, N - 1\}$ rather than $i \in \{0, \dots, N - 1\}$,
   followed by the claim that $\phi \in (0, 1)$ implies $t_0 < t_1 < \dots < t_N$. Omitting
   $i = 0$ leaves $t_1 - t_0$ constrained only by $t_N - t_0 = t_f - t_0$; whenever
   $(N - 1)\phi \ge 1$ (e.g. $N = 4$, $\phi = 0.5$ from Figure 4), feasible meshes admit
   $t_1 \le t_0$ (`erratum1_literal_flexible_mesh_counterexample`,
   `not_forall_strictMono_of_isLiteralFlexibleMesh`,
   `forall_isLiteralFlexibleMesh_strictMono_iff`). Indexing $0 \le i < N$ (`IsFlexibleMesh`)
   restores strict monotonicity for all $\phi < 1$ (`strictMono_of_isFlexibleMesh`).
2. In `Results/solution1.tex`, lines 8 and 13, the $15$-interval uniform mesh on $[0, t_f]$
   ($t_f = 28.630408\,\mathrm{s}$) is described as having a node coinciding with $t = t_f / 2$.
   Since $N = 15$ is odd, no node of `uniformMesh 0 tf 15` equals $t_f / 2$
   (`exists_uniformMesh_eq_half_iff_even`, `uniformMesh_fifteen_ne_half`,
   `not_exists_uniformMesh_fifteen_eq_half`); instead, $t_f / 2$ is
   the midpoint of $[t_7, t_8]$ (`uniformMesh_fifteen_midpoint_interval_seven`,
   `uniformMesh_fifteen_half_mem_Ioo`).
-/

@[expose] public section

namespace Papers.arxiv_2205_08613

/-! ### Mesh Subintervals and Partition Geometry -/

/-- The $i$-th closed time-mesh subinterval $\mathcal{T}_i = [t_i, t_{i+1}] \subset \mathbb{R}$. -/
def meshSubinterval {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin N) : Set ℝ :=
  Set.Icc (t i.castSucc) (t i.succ)

/-- Definitional unfolding of `meshSubinterval`. -/
theorem meshSubinterval_def {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin N) :
    meshSubinterval t i = Set.Icc (t i.castSucc) (t i.succ) := rfl

/-- Membership characterization for `meshSubinterval t i`. -/
@[simp, grind =]
theorem mem_meshSubinterval_iff {N : ℕ} {t : Fin (N + 1) → ℝ} {i : Fin N} {τ : ℝ} :
    τ ∈ meshSubinterval t i ↔ t i.castSucc ≤ τ ∧ τ ≤ t i.succ := Set.mem_Icc

/-- Evaluation form of `meshSubinterval` as a closed interval. -/
theorem meshSubinterval_apply {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin N) :
    meshSubinterval t i = Set.Icc (t i.castSucc) (t i.succ) := rfl

/-- Left endpoint membership $t_i \in [t_i, t_{i+1}]$ when $t_i \le t_{i+1}$. -/
theorem left_mem_meshSubinterval {N : ℕ} {t : Fin (N + 1) → ℝ} {i : Fin N}
    (hti : t i.castSucc ≤ t i.succ) : t i.castSucc ∈ meshSubinterval t i :=
  Set.left_mem_Icc.mpr hti

/-- Right endpoint membership $t_{i+1} \in [t_i, t_{i+1}]$ when $t_i \le t_{i+1}$. -/
theorem right_mem_meshSubinterval {N : ℕ} {t : Fin (N + 1) → ℝ} {i : Fin N}
    (hti : t i.castSucc ≤ t i.succ) : t i.succ ∈ meshSubinterval t i :=
  Set.right_mem_Icc.mpr hti

/-- Every subinterval $[t_i, t_{i+1}]$ of a monotone mesh with endpoints $t_0$ and $t_f$ is
contained in $[t_0, t_f]$. -/
theorem meshSubinterval_subset_Icc {N : ℕ} {t : Fin (N + 1) → ℝ} {t₀ tf : ℝ}
    (ht : Monotone t) (h0 : t 0 = t₀) (htf : t (Fin.last N) = tf) (i : Fin N) :
    meshSubinterval t i ⊆ Set.Icc t₀ tf := fun _ hτ ↦
  ⟨h0 ▸ le_trans (ht (Fin.zero_le i.castSucc)) (mem_meshSubinterval_iff.mp hτ).1,
    htf ▸ le_trans (mem_meshSubinterval_iff.mp hτ).2 (ht (Fin.le_last i.succ))⟩

private lemma exists_mem_meshSubinterval :
    ∀ {N : ℕ} {t : Fin (N + 1) → ℝ} {τ : ℝ},
      0 < N → t 0 ≤ τ → τ ≤ t (Fin.last N) → ∃ i : Fin N, τ ∈ meshSubinterval t i
  | 0, _, _, hN, _, _ => absurd hN (Nat.lt_irrefl 0)
  | 1, _, _, _, h0, hlast => ⟨⟨0, Nat.zero_lt_one⟩, mem_meshSubinterval_iff.mpr ⟨h0, hlast⟩⟩
  | m + 2, t, τ, _, h0, hlast => by
    by_cases hmid : τ ≤ t (Fin.castSucc (Fin.last (m + 1)))
    · obtain ⟨j, hj⟩ :=
        exists_mem_meshSubinterval (t := t ∘ Fin.castSucc) (Nat.succ_pos m) h0 hmid
      rw [mem_meshSubinterval_iff] at hj
      exact ⟨j.castSucc, mem_meshSubinterval_iff.mpr
        (by simpa only [Function.comp_apply, Fin.succ_castSucc] using hj)⟩
    · exact ⟨Fin.last (m + 1), mem_meshSubinterval_iff.mpr
        ⟨le_of_not_ge hmid, by simpa only [Fin.succ_last] using hlast⟩⟩

/-- For $N > 0$ and a monotone mesh with endpoints $t_0$ and $t_f$, the union of the subintervals
$[t_i, t_{i+1}]$ equals $[t_0, t_f]$. -/
theorem iUnion_meshSubinterval_eq_Icc {N : ℕ} {t : Fin (N + 1) → ℝ} {t₀ tf : ℝ}
    (hN : 0 < N) (ht : Monotone t) (h0 : t 0 = t₀) (htf : t (Fin.last N) = tf) :
    (⋃ i : Fin N, meshSubinterval t i) = Set.Icc t₀ tf := by
  refine Set.Subset.antisymm
    (Set.iUnion_subset (meshSubinterval_subset_Icc ht h0 htf)) fun τ hτ ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_meshSubinterval hN (h0.symm ▸ hτ.1) (htf.symm ▸ hτ.2)
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- Distinct panels of a strictly monotone time mesh have disjoint open interiors. -/
theorem disjoint_Ioo_of_strictMono {N : ℕ} {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) {i j : Fin N} (hij : i ≠ j) :
    Disjoint (Set.Ioo (t i.castSucc) (t i.succ)) (Set.Ioo (t j.castSucc) (t j.succ)) := by
  rw [Set.disjoint_left]
  intro τ hτi hτj
  rcases hij.lt_or_gt with hlt | hgt
  · linarith [hτi.2, hτj.1, ht.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  · linarith [hτj.2, hτi.1, ht.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]

/-! ### Uniform Time-Mesh and Midpoint Node Parity -/

/-- The uniform time-mesh $t_i = t_0 + i \cdot (t_f - t_0) / N$ on $[t_0, t_f]$. -/
noncomputable def uniformMesh (t₀ tf : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  t₀ + (i : ℝ) * ((tf - t₀) / (N : ℝ))

/-- Definitional unfolding of `uniformMesh`. -/
theorem uniformMesh_def (t₀ tf : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    uniformMesh t₀ tf N i = t₀ + (i : ℝ) * ((tf - t₀) / (N : ℝ)) := rfl

/-- Evaluation formula for `uniformMesh` at node `i`. -/
@[simp, grind =]
theorem uniformMesh_apply (t₀ tf : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    uniformMesh t₀ tf N i = t₀ + (i : ℝ) * ((tf - t₀) / (N : ℝ)) := rfl

/-- The initial node of `uniformMesh` equals $t_0$. -/
@[simp high, grind =]
theorem uniformMesh_zero (t₀ tf : ℝ) (N : ℕ) : uniformMesh t₀ tf N 0 = t₀ := by simp

/-- For $N > 0$, the final node of `uniformMesh` equals $t_f$. -/
theorem uniformMesh_last {t₀ tf : ℝ} {N : ℕ} (hN : 0 < N) :
    uniformMesh t₀ tf N (Fin.last N) = tf := by
  rw [uniformMesh_def, Fin.val_last, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  ring

/-- Every panel of `uniformMesh` has constant length $(t_f - t_0) / N$. -/
@[grind =]
theorem uniformMesh_succ_sub_castSucc (t₀ tf : ℝ) {N : ℕ} (i : Fin N) :
    uniformMesh t₀ tf N i.succ - uniformMesh t₀ tf N i.castSucc = (tf - t₀) / (N : ℝ) := by
  simp only [uniformMesh_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- For $N > 0$ and $t_0 < t_f$, `uniformMesh t₀ tf N` is strictly monotone. -/
theorem strictMono_uniformMesh {t₀ tf : ℝ} {N : ℕ} (hN : 0 < N) (ht : t₀ < tf) :
    StrictMono (uniformMesh t₀ tf N) := fun i j hij ↦ by
  have hstep : 0 < (tf - t₀) / (N : ℝ) := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr hN)
  rw [uniformMesh_def, uniformMesh_def]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij : ((i : ℕ) : ℝ) < (j : ℕ)) hstep]

/-- For $t_0 \le t_f$, `uniformMesh t₀ tf N` is monotone. -/
theorem monotone_uniformMesh {t₀ tf : ℝ} {N : ℕ} (ht : t₀ ≤ tf) :
    Monotone (uniformMesh t₀ tf N) := fun i j hij ↦ by
  have hstep : 0 ≤ (tf - t₀) / (N : ℝ) := div_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg N)
  rw [uniformMesh_def, uniformMesh_def]
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij : ((i : ℕ) : ℝ) ≤ (j : ℕ)) hstep]

/-- For $N > 0$ and $t_0 \le t_f$, every node of `uniformMesh t₀ tf N` lies in $[t_0, t_f]$. -/
theorem uniformMesh_mem_Icc {t₀ tf : ℝ} {N : ℕ} (hN : 0 < N) (ht : t₀ ≤ tf) (i : Fin (N + 1)) :
    uniformMesh t₀ tf N i ∈ Set.Icc t₀ tf :=
  ⟨by simpa only [uniformMesh_zero] using monotone_uniformMesh ht (Fin.zero_le i),
    by simpa only [uniformMesh_last hN] using monotone_uniformMesh ht (Fin.le_last i)⟩

/-- On $[0, t_f]$ with $N > 0$ and $t_f > 0$, `uniformMesh 0 tf N` contains $t_f / 2$ if and only
if $N$ is even. -/
theorem exists_uniformMesh_eq_half_iff_even {N : ℕ} {tf : ℝ} (hN : 0 < N) (htf : 0 < tf) :
    (∃ i : Fin (N + 1), uniformMesh 0 tf N i = tf / 2) ↔ Even N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  constructor
  · rintro ⟨i, hi⟩
    rw [uniformMesh_def, zero_add, sub_zero] at hi
    have hdiv : (tf / (N : ℝ)) * (N : ℝ) = tf := div_mul_cancel₀ tf hN0
    have hmul : (i : ℝ) * tf * 2 = tf * (N : ℝ) := calc
      (i : ℝ) * tf * 2 = (i : ℝ) * ((tf / (N : ℝ)) * (N : ℝ)) * 2 := by rw [hdiv]
      _ = ((i : ℝ) * (tf / (N : ℝ))) * ((N : ℝ) * 2) := by ring
      _ = (tf / 2) * ((N : ℝ) * 2) := by rw [hi]
      _ = tf * (N : ℝ) := by ring
    have hcast : ((2 * (i : ℕ) : ℕ) : ℝ) = (N : ℝ) := by
      push_cast; exact mul_left_cancel₀ htf.ne' (by linarith)
    exact ⟨i, by have := Nat.cast_injective hcast; omega⟩
  · rintro ⟨k, rfl⟩
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨⟨k, by omega⟩, ?_⟩
    rw [uniformMesh_def, zero_add, sub_zero]
    push_cast
    have h2k : (k : ℝ) + (k : ℝ) = (k : ℝ) * 2 := by ring
    rw [h2k, ← div_div, ← mul_div_assoc, mul_div_cancel₀ tf hk0]

/-- For $t_f > 0$, no node of the $15$-panel uniform mesh on $[0, t_f]$ equals $t_f / 2$. -/
theorem uniformMesh_fifteen_ne_half {tf : ℝ} (htf : 0 < tf) (i : Fin 16) :
    uniformMesh 0 tf 15 i ≠ tf / 2 := fun hi ↦ by
  have heven : Even 15 := (exists_uniformMesh_eq_half_iff_even (by decide) htf).mp ⟨i, hi⟩
  revert heven; decide

/-- For $t_f > 0$, there does not exist a node of the $15$-panel uniform mesh on $[0, t_f]$
equal to $t_f / 2$. -/
theorem not_exists_uniformMesh_fifteen_eq_half {tf : ℝ} (htf : 0 < tf) :
    ¬ ∃ i : Fin 16, uniformMesh 0 tf 15 i = tf / 2 :=
  fun ⟨i, hi⟩ ↦ uniformMesh_fifteen_ne_half htf i hi

/-- At the satellite reorientation horizon $t_f = 28.630408\,\mathrm{s}$, none of the $16$ uniform
mesh nodes equals $t_f / 2$. -/
theorem uniformMesh_fifteen_satellite_ne_half (i : Fin 16) :
    uniformMesh 0 (28630408 / 1000000) 15 i ≠ (28630408 / 1000000) / 2 :=
  uniformMesh_fifteen_ne_half (by linarith) i

/-- For $N = 15$ on $[0, t_f]$, the average of $t_7$ and $t_8$ equals $t_f / 2$. -/
theorem uniformMesh_fifteen_midpoint_interval_seven (tf : ℝ) :
    (uniformMesh 0 tf 15 7 + uniformMesh 0 tf 15 8) / 2 = tf / 2 := by
  simp only [uniformMesh_def, Fin.isValue, Fin.coe_ofNat_eq_mod]; ring

/-- For $t_f > 0$ and $N = 15$, $t_f / 2$ lies strictly inside $(t_7, t_8)$. -/
theorem uniformMesh_fifteen_half_mem_Ioo {tf : ℝ} (htf : 0 < tf) :
    tf / 2 ∈ Set.Ioo (uniformMesh 0 tf 15 7) (uniformMesh 0 tf 15 8) := by
  simp only [Set.mem_Ioo, uniformMesh_def, Fin.isValue, Fin.coe_ofNat_eq_mod]
  exact ⟨by linarith, by linarith⟩

/-! ### Flexible-Mesh Constraints, Index-Bound Discrepancy, and Sharp Monotonicity -/

/-- Full-index quasi-flexible mesh constraints on $[t_0, t_f]$ with flexibility parameter $\phi$:
fixed endpoints $t_0, t_f$ and panel bounds $[(1 - \phi)(t_f - t_0)/N, (1 + \phi)(t_f - t_0)/N]$
for all $0 \le i < N$. -/
def IsFlexibleMesh (t₀ tf φ : ℝ) (N : ℕ) (t : Fin (N + 1) → ℝ) : Prop :=
  t 0 = t₀ ∧ t (Fin.last N) = tf ∧
    ∀ i : Fin N,
      (1 - φ) * ((tf - t₀) / (N : ℝ)) ≤ t i.succ - t i.castSucc ∧
        t i.succ - t i.castSucc ≤ (1 + φ) * ((tf - t₀) / (N : ℝ))

/-- Definitional unfolding of `IsFlexibleMesh`. -/
theorem isFlexibleMesh_def (t₀ tf φ : ℝ) (N : ℕ) (t : Fin (N + 1) → ℝ) :
    IsFlexibleMesh t₀ tf φ N t =
      (t 0 = t₀ ∧ t (Fin.last N) = tf ∧ ∀ i : Fin N,
        (1 - φ) * ((tf - t₀) / (N : ℝ)) ≤ t i.succ - t i.castSucc ∧
          t i.succ - t i.castSucc ≤ (1 + φ) * ((tf - t₀) / (N : ℝ))) := rfl

/-- Logical characterization of `IsFlexibleMesh`. -/
@[simp, grind =]
theorem isFlexibleMesh_iff {t₀ tf φ : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ} :
    IsFlexibleMesh t₀ tf φ N t ↔
      t 0 = t₀ ∧ t (Fin.last N) = tf ∧ ∀ i : Fin N,
        (1 - φ) * ((tf - t₀) / (N : ℝ)) ≤ t i.succ - t i.castSucc ∧
          t i.succ - t i.castSucc ≤ (1 + φ) * ((tf - t₀) / (N : ℝ)) := Iff.rfl

/-- Literal printed flexible-mesh constraints restricting panel length bounds to $1 \le i < N$. -/
def IsLiteralFlexibleMesh (t₀ tf φ : ℝ) (N : ℕ) (t : Fin (N + 1) → ℝ) : Prop :=
  t 0 = t₀ ∧ t (Fin.last N) = tf ∧
    ∀ i : Fin N, 1 ≤ i.val →
      (1 - φ) * ((tf - t₀) / (N : ℝ)) ≤ t i.succ - t i.castSucc ∧
        t i.succ - t i.castSucc ≤ (1 + φ) * ((tf - t₀) / (N : ℝ))

/-- Definitional unfolding of `IsLiteralFlexibleMesh`. -/
theorem isLiteralFlexibleMesh_def (t₀ tf φ : ℝ) (N : ℕ) (t : Fin (N + 1) → ℝ) :
    IsLiteralFlexibleMesh t₀ tf φ N t =
      (t 0 = t₀ ∧ t (Fin.last N) = tf ∧ ∀ i : Fin N, 1 ≤ i.val →
        (1 - φ) * ((tf - t₀) / (N : ℝ)) ≤ t i.succ - t i.castSucc ∧
          t i.succ - t i.castSucc ≤ (1 + φ) * ((tf - t₀) / (N : ℝ))) := rfl

/-- Logical characterization of `IsLiteralFlexibleMesh`. -/
@[simp, grind =]
theorem isLiteralFlexibleMesh_iff {t₀ tf φ : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ} :
    IsLiteralFlexibleMesh t₀ tf φ N t ↔
      t 0 = t₀ ∧ t (Fin.last N) = tf ∧ ∀ i : Fin N, 1 ≤ i.val →
        (1 - φ) * ((tf - t₀) / (N : ℝ)) ≤ t i.succ - t i.castSucc ∧
          t i.succ - t i.castSucc ≤ (1 + φ) * ((tf - t₀) / (N : ℝ)) := Iff.rfl

/-- Every full-index flexible mesh satisfies the literal restricted-index constraints. -/
theorem IsFlexibleMesh.toLiteral {t₀ tf φ : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ}
    (h : IsFlexibleMesh t₀ tf φ N t) : IsLiteralFlexibleMesh t₀ tf φ N t :=
  ⟨h.1, h.2.1, fun i _ ↦ h.2.2 i⟩

/-- Enlarging $\phi_1 \le \phi_2$ preserves `IsFlexibleMesh` when $t_0 \le t_f$. -/
theorem IsFlexibleMesh.mono {t₀ tf φ₁ φ₂ : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ}
    (h : IsFlexibleMesh t₀ tf φ₁ N t) (hφ : φ₁ ≤ φ₂) (ht : t₀ ≤ tf) :
    IsFlexibleMesh t₀ tf φ₂ N t := by
  refine ⟨h.1, h.2.1, fun i ↦ ?_⟩
  have hstep : 0 ≤ (tf - t₀) / (N : ℝ) := div_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg N)
  obtain ⟨hlo, hhi⟩ := h.2.2 i
  exact ⟨by nlinarith, by nlinarith⟩

/-- Concrete counterexample under the literal index range $1 \le i \le N - 1$ at $N = 4$,
$\phi = 1/2$, $[t_0, t_f] = [0, 4]$: $t = [0, -1/2, 1, 5/2, 4]$ satisfies
`IsLiteralFlexibleMesh 0 4 (1 / 2) 4 t` yet $t_1 < t_0$ and `¬ StrictMono t`. -/
theorem erratum1_literal_flexible_mesh_counterexample :
    let t : Fin 5 → ℝ := ![0, -1 / 2, 1, 5 / 2, 4]
    IsLiteralFlexibleMesh 0 4 (1 / 2) 4 t ∧ t 1 < t 0 ∧ ¬ StrictMono t := by
  dsimp only
  refine ⟨⟨rfl, rfl, fun i hi ↦ ?_⟩, ?_, fun hsm ↦ ?_⟩
  · rw [Nat.cast_ofNat]
    fin_cases i
    · simp at hi
    · change (1 - 1 / 2 : ℝ) * ((4 - 0) / 4) ≤ 1 - (-1 / 2) ∧
        1 - (-1 / 2) ≤ (1 + 1 / 2) * ((4 - 0) / 4)
      exact ⟨by linarith, by linarith⟩
    · change (1 - 1 / 2 : ℝ) * ((4 - 0) / 4) ≤ 5 / 2 - 1 ∧
        5 / 2 - 1 ≤ (1 + 1 / 2) * ((4 - 0) / 4)
      exact ⟨by linarith, by linarith⟩
    · change (1 - 1 / 2 : ℝ) * ((4 - 0) / 4) ≤ 4 - 5 / 2 ∧
        4 - 5 / 2 ≤ (1 + 1 / 2) * ((4 - 0) / 4)
      exact ⟨by linarith, by linarith⟩
  · change (-1 / 2 : ℝ) < 0
    linarith
  · have hlt : (0 : ℝ) < -1 / 2 := hsm (by decide : (0 : Fin 5) < 1)
    linarith

/-- Negation of the literal flexible-mesh strict-monotonicity claim across all $N > 0$,
$t_0 < t_f$, and $\phi \in (0, 1)$. -/
theorem not_forall_strictMono_of_isLiteralFlexibleMesh :
    ¬ ∀ (N : ℕ) (t₀ tf φ : ℝ) (t : Fin (N + 1) → ℝ),
      0 < N → t₀ < tf → φ ∈ Set.Ioo (0 : ℝ) 1 →
        IsLiteralFlexibleMesh t₀ tf φ N t → StrictMono t := by
  intro hall
  obtain ⟨hlit, _, hnsm⟩ := erratum1_literal_flexible_mesh_counterexample
  exact hnsm (hall 4 0 4 (1 / 2) ![0, -1 / 2, 1, 5 / 2, 4]
    (by decide) (by linarith) ⟨by linarith, by linarith⟩ hlit)

private lemma strictMono_of_lt_succ {N : ℕ} {t : Fin (N + 1) → ℝ}
    (h : ∀ i : Fin N, t i.castSucc < t i.succ) : StrictMono t := by
  have hstep : ∀ (a k : ℕ) (hk : a + k + 1 < N + 1), t ⟨a, by omega⟩ < t ⟨a + k + 1, hk⟩ := by
    intro a k
    induction k with
    | zero => exact fun hk ↦ h ⟨a, Nat.lt_of_succ_lt_succ hk⟩
    | succ k ih =>
      exact fun hk ↦ lt_trans (ih (by omega)) (h ⟨a + k + 1, Nat.lt_of_succ_lt_succ hk⟩)
  intro i j hij
  obtain ⟨k, hk⟩ : ∃ k, j.val = i.val + k + 1 := ⟨j.val - i.val - 1, by omega⟩
  have hj : j = ⟨i.val + k + 1, hk ▸ j.isLt⟩ := Fin.ext hk
  exact hj ▸ hstep i.val k (hk ▸ j.isLt)

/-- Under full-index flexible-mesh constraints (`0 ≤ i < N`), if $N > 0$, $t_0 < t_f$, and
$\phi < 1$, then $t$ is strictly monotone. -/
theorem strictMono_of_isFlexibleMesh {t₀ tf φ : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ}
    (hN : 0 < N) (htf : t₀ < tf) (hφ : φ < 1) (ht : IsFlexibleMesh t₀ tf φ N t) :
    StrictMono t := by
  have hstep : 0 < (tf - t₀) / (N : ℝ) := div_pos (sub_pos.mpr htf) (Nat.cast_pos.mpr hN)
  exact strictMono_of_lt_succ fun i ↦ by have := (ht.2.2 i).1; nlinarith

private lemma monotone_of_le_succ {N : ℕ} {t : Fin (N + 1) → ℝ}
    (h : ∀ i : Fin N, t i.castSucc ≤ t i.succ) : Monotone t := by
  have hstep : ∀ (a k : ℕ) (hk : a + k < N + 1), t ⟨a, by omega⟩ ≤ t ⟨a + k, hk⟩ := by
    intro a k
    induction k with
    | zero => exact fun _ ↦ le_rfl
    | succ k ih =>
      exact fun hk ↦ le_trans (ih (by omega)) (h ⟨a + k, Nat.lt_of_succ_lt_succ hk⟩)
  intro i j hij
  obtain ⟨k, hk⟩ : ∃ k, j.val = i.val + k := ⟨j.val - i.val, by omega⟩
  have hj : j = ⟨i.val + k, hk ▸ j.isLt⟩ := Fin.ext hk
  exact hj ▸ hstep i.val k (hk ▸ j.isLt)

/-- Under full-index flexible-mesh constraints with $t_0 \le t_f$ and $\phi \le 1$, $t$ is
monotone. -/
theorem monotone_of_isFlexibleMesh {t₀ tf φ : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ}
    (htf : t₀ ≤ tf) (hφ : φ ≤ 1) (ht : IsFlexibleMesh t₀ tf φ N t) : Monotone t := by
  have hstep : 0 ≤ (tf - t₀) / (N : ℝ) := div_nonneg (sub_nonneg.mpr htf) (Nat.cast_nonneg N)
  exact monotone_of_le_succ fun j ↦ by have := (ht.2.2 j).1; nlinarith

/-- Distinct panels of a full-index flexible mesh ($N > 0$, $t_0 < t_f$, $\phi < 1$) have
pairwise disjoint open interiors. -/
theorem disjoint_Ioo_of_isFlexibleMesh {t₀ tf φ : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ}
    (hN : 0 < N) (htf : t₀ < tf) (hφ : φ < 1) (ht : IsFlexibleMesh t₀ tf φ N t)
    {i j : Fin N} (hij : i ≠ j) :
    Disjoint (Set.Ioo (t i.castSucc) (t i.succ)) (Set.Ioo (t j.castSucc) (t j.succ)) :=
  disjoint_Ioo_of_strictMono (strictMono_of_isFlexibleMesh hN htf hφ ht) hij

private lemma sum_succ_sub_castSucc :
    ∀ {N : ℕ} (t : Fin (N + 1) → ℝ), (∑ i : Fin N, (t i.succ - t i.castSucc)) = t (Fin.last N) - t 0
  | 0, _ => by simp
  | m + 1, t => by
    have ih := sum_succ_sub_castSucc (t ∘ Fin.castSucc)
    simp only [Function.comp_apply, Fin.castSucc_zero] at ih
    rw [Fin.sum_univ_castSucc]; simp only [Fin.succ_castSucc, ih, Fin.succ_last]; ring

private lemma fin_sum_le_const :
    ∀ {m : ℕ} {f : Fin m → ℝ} {c : ℝ}, (∀ j : Fin m, f j ≤ c) → (∑ j : Fin m, f j) ≤ (m : ℝ) * c
  | 0, _, _, _ => by simp
  | k + 1, f, c, hf => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_le_const (f := fun j : Fin k ↦ f j.castSucc) (fun j ↦ hf j.castSucc)
    have hlast := hf (Fin.last k); push_cast; linarith

private lemma fin_sum_eq_const :
    ∀ {m : ℕ} {f : Fin m → ℝ} {c : ℝ}, (∀ j : Fin m, f j = c) → (∑ j : Fin m, f j) = (m : ℝ) * c
  | 0, _, _, _ => by simp
  | k + 1, f, c, hf => by
    rw [Fin.sum_univ_castSucc,
      fin_sum_eq_const (f := fun j : Fin k ↦ f j.castSucc) (fun j ↦ hf j.castSucc),
      hf (Fin.last k)]
    push_cast; ring

/-- Sharp characterization of node monotonicity under the literal flexible-mesh constraints:
for $N > 0$, $t_0 < t_f$, and $\phi \in [0, 1)$, every mesh satisfying
`IsLiteralFlexibleMesh t₀ tf φ N t` is strictly monotone if and only if $(N - 1)\phi < 1$. -/
theorem forall_isLiteralFlexibleMesh_strictMono_iff {t₀ tf φ : ℝ} {N : ℕ}
    (hN : 0 < N) (htf : t₀ < tf) (hφ : φ ∈ Set.Ico (0 : ℝ) 1) :
    (∀ t : Fin (N + 1) → ℝ, IsLiteralFlexibleMesh t₀ tf φ N t → StrictMono t) ↔
      ((N : ℝ) - 1) * φ < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hN0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  set h : ℝ := (tf - t₀) / ((m + 1 : ℕ) : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr htf) (Nat.cast_pos.mpr (Nat.succ_pos m))
  have hh_sum : ((m + 1 : ℕ) : ℝ) * h = tf - t₀ := mul_div_cancel₀ _ hN0
  constructor
  · intro hall
    let t : Fin (m + 2) → ℝ := fun k ↦
      if k = 0 then t₀ else tf - (((m + 1 : ℕ) : ℝ) - (k.val : ℝ)) * ((1 + φ) * h)
    have hlit : IsLiteralFlexibleMesh t₀ tf φ (m + 1) t := by
      refine ⟨by simp [t], ?_, fun i hi ↦ ?_⟩
      · have hlast : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.ne_of_val_ne (Nat.succ_ne_zero m)
        simp [t, hlast]
      · have hcs : i.castSucc ≠ (0 : Fin (m + 2)) := Fin.ne_of_val_ne (Nat.ne_of_gt hi)
        have hs : i.succ ≠ (0 : Fin (m + 2)) := Fin.ne_of_val_ne (Nat.succ_ne_zero i.val)
        have hdiff : t i.succ - t i.castSucc = (1 + φ) * h := by
          simp only [t, hcs, hs, ↓reduceIte, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
            Nat.cast_one]; ring
        exact hdiff ▸ ⟨by nlinarith [hφ.1, hh_pos], le_rfl⟩
    have h01 : t 0 < t (Fin.succ 0) := hall t hlit (Fin.succ_pos 0)
    simp only [t, Fin.succ_ne_zero 0, ↓reduceIte, Fin.val_succ, Fin.val_zero, zero_add,
      Nat.cast_one, Nat.cast_add] at h01
    push_cast at hh_sum ⊢
    have h1 : 0 < 1 - (m : ℝ) * φ := pos_of_mul_pos_left (by nlinarith [hh_sum, h01]) hh_pos.le
    linarith
  · intro hbound t hlit
    refine strictMono_of_lt_succ fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
    · have htel := sum_succ_sub_castSucc t
      rw [Fin.sum_univ_succ, Fin.castSucc_zero, hlit.1, hlit.2.1] at htel
      have htail : (∑ j : Fin m, (t j.succ.succ - t j.succ.castSucc)) ≤ (m : ℝ) * ((1 + φ) * h) :=
        fin_sum_le_const fun j ↦ (hlit.2.2 j.succ (Nat.succ_le_succ (Nat.zero_le j.val))).2
      push_cast at hbound hh_sum
      have hfirst : (1 - (m : ℝ) * φ) * h ≤ t (Fin.succ 0) - t 0 := by linarith [hlit.1]
      simpa only [Fin.castSucc_zero] using
        sub_pos.mp (lt_of_lt_of_le (mul_pos (by linarith) hh_pos) hfirst)
    · exact sub_pos.mp (lt_of_lt_of_le (mul_pos (sub_pos.mpr hφ.2) hh_pos)
        (hlit.2.2 j.succ (Nat.succ_le_succ (Nat.zero_le j.val))).1)

/-! ### Uniform Collapse at $\phi = 0$ and Affine Panel Rescaling -/

/-- For $N > 0$, $t_0 \le t_f$, and $\phi \ge 0$, `uniformMesh t₀ tf N` satisfies
`IsFlexibleMesh`. -/
theorem isFlexibleMesh_uniformMesh {t₀ tf φ : ℝ} {N : ℕ}
    (hN : 0 < N) (htf : t₀ ≤ tf) (hφ : 0 ≤ φ) :
    IsFlexibleMesh t₀ tf φ N (uniformMesh t₀ tf N) := by
  refine ⟨uniformMesh_zero t₀ tf N, uniformMesh_last hN, fun i ↦ ?_⟩
  rw [uniformMesh_succ_sub_castSucc]
  have hstep : 0 ≤ (tf - t₀) / (N : ℝ) := div_nonneg (sub_nonneg.mpr htf) (Nat.cast_nonneg N)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma eq_uniformMesh_of_succ_sub_castSucc {t₀ tf : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ}
    (h0 : t 0 = t₀) (hstep : ∀ i : Fin N, t i.succ - t i.castSucc = (tf - t₀) / (N : ℝ)) :
    t = uniformMesh t₀ tf N := by
  funext k
  induction k using Fin.induction with
  | zero => simp [h0]
  | succ i ih =>
    have heq : t i.succ = t i.castSucc + (tf - t₀) / (N : ℝ) := by linarith [hstep i]
    rw [heq, ih, uniformMesh_def, uniformMesh_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
      Nat.cast_one]; ring

/-- At $\phi = 0$ with $N > 0$, the literal flexible-mesh constraints hold if and only if $t$
equals `uniformMesh t₀ tf N`. -/
theorem isLiteralFlexibleMesh_zero_iff_eq_uniformMesh {t₀ tf : ℝ} {N : ℕ}
    {t : Fin (N + 1) → ℝ} (hN : 0 < N) :
    IsLiteralFlexibleMesh t₀ tf 0 N t ↔ t = uniformMesh t₀ tf N := by
  constructor
  · intro hlit
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    set h : ℝ := (tf - t₀) / ((m + 1 : ℕ) : ℝ)
    have htail : ∀ j : Fin m, t j.succ.succ - t j.succ.castSucc = h := fun j ↦ by
      obtain ⟨hlo, hhi⟩ := hlit.2.2 j.succ (Nat.succ_le_succ (Nat.zero_le j.val)); linarith
    have htel := sum_succ_sub_castSucc t
    rw [Fin.sum_univ_succ, Fin.castSucc_zero, hlit.1, hlit.2.1, fin_sum_eq_const htail] at htel
    have hh_sum : ((m + 1 : ℕ) : ℝ) * h = tf - t₀ :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    push_cast at hh_sum
    refine eq_uniformMesh_of_succ_sub_castSucc hlit.1 fun i ↦ Fin.cases ?_ htail i
    simpa only [Fin.castSucc_zero] using (by linarith [hlit.1] : t (Fin.succ 0) - t 0 = h)
  · rintro rfl
    refine ⟨uniformMesh_zero t₀ tf N, uniformMesh_last hN, fun i _ ↦ ?_⟩
    rw [uniformMesh_succ_sub_castSucc]; simp

/-- At $\phi = 0$ with $N > 0$, `IsFlexibleMesh t₀ tf 0 N t` holds if and only if $t$ equals
`uniformMesh t₀ tf N`. -/
theorem isFlexibleMesh_zero_iff_eq_uniformMesh {t₀ tf : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ}
    (hN : 0 < N) : IsFlexibleMesh t₀ tf 0 N t ↔ t = uniformMesh t₀ tf N := by
  refine ⟨fun h ↦ (isLiteralFlexibleMesh_zero_iff_eq_uniformMesh hN).mp h.toLiteral, ?_⟩
  rintro rfl
  refine ⟨uniformMesh_zero t₀ tf N, uniformMesh_last hN, fun i ↦ ?_⟩
  rw [uniformMesh_succ_sub_castSucc]; simp

/-- The affine reference-to-panel map $\xi \mapsto t_i + (t_{i+1} - t_i)\xi$. -/
def affinePanelMap {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin N) (ξ : ℝ) : ℝ :=
  t i.castSucc + (t i.succ - t i.castSucc) * ξ

/-- Definitional unfolding of `affinePanelMap`. -/
theorem affinePanelMap_def {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin N) (ξ : ℝ) :
    affinePanelMap t i ξ = t i.castSucc + (t i.succ - t i.castSucc) * ξ := rfl

/-- Evaluation formula for `affinePanelMap`. -/
@[simp, grind =]
theorem affinePanelMap_apply {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin N) (ξ : ℝ) :
    affinePanelMap t i ξ = t i.castSucc + (t i.succ - t i.castSucc) * ξ := rfl

/-- `affinePanelMap t i` maps $0$ to the left panel endpoint $t_i$. -/
@[simp high, grind =]
theorem affinePanelMap_zero {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin N) :
    affinePanelMap t i 0 = t i.castSucc := by simp

/-- `affinePanelMap t i` maps $1$ to the right panel endpoint $t_{i+1}$. -/
@[simp high, grind =]
theorem affinePanelMap_one {N : ℕ} (t : Fin (N + 1) → ℝ) (i : Fin N) :
    affinePanelMap t i 1 = t i.succ := by simp

/-- For $t_i \le t_{i+1}$ and $\xi \in [0, 1]$, `affinePanelMap t i ξ` lies in
`meshSubinterval t i`. -/
theorem affinePanelMap_mem_meshSubinterval {N : ℕ} {t : Fin (N + 1) → ℝ} {i : Fin N} {ξ : ℝ}
    (hti : t i.castSucc ≤ t i.succ) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    affinePanelMap t i ξ ∈ meshSubinterval t i := by
  rw [mem_meshSubinterval_iff, affinePanelMap_def]
  have hlen : 0 ≤ t i.succ - t i.castSucc := sub_nonneg.mpr hti
  exact ⟨by nlinarith [hξ.1], by nlinarith [hξ.2]⟩

/-- For $t_i \le t_{i+1}$, the image of $[0, 1]$ under `affinePanelMap t i` equals
`meshSubinterval t i`. -/
theorem image_affinePanelMap_Icc {N : ℕ} {t : Fin (N + 1) → ℝ} {i : Fin N}
    (hti : t i.castSucc ≤ t i.succ) :
    affinePanelMap t i '' Set.Icc (0 : ℝ) 1 = meshSubinterval t i := by
  refine Set.Subset.antisymm
    (by rintro _ ⟨ξ, hξ, rfl⟩; exact affinePanelMap_mem_meshSubinterval hti hξ)
    fun τ hτ ↦ ?_
  rw [mem_meshSubinterval_iff] at hτ
  rcases eq_or_lt_of_le hti with heq | hlt
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [show τ = t i.castSucc by linarith [hτ.1, hτ.2]]⟩
  · have hlen : 0 < t i.succ - t i.castSucc := sub_pos.mpr hlt
    refine ⟨(τ - t i.castSucc) / (t i.succ - t i.castSucc),
      ⟨div_nonneg (sub_nonneg.mpr hτ.1) hlen.le, (div_le_one hlen).mpr (by linarith [hτ.2])⟩, ?_⟩
    rw [affinePanelMap_def, mul_div_cancel₀ _ hlen.ne']; ring

/-- When $t_i < t_{i+1}$, `affinePanelMap t i` is strictly monotone. -/
theorem strictMono_affinePanelMap {N : ℕ} {t : Fin (N + 1) → ℝ} {i : Fin N}
    (hti : t i.castSucc < t i.succ) : StrictMono (affinePanelMap t i) := fun _ _ hξ ↦ by
  rw [affinePanelMap_def, affinePanelMap_def]
  linarith [mul_lt_mul_of_pos_left hξ (sub_pos.mpr hti)]

/-- When $t_i \ne t_{i+1}$, `affinePanelMap t i` is injective. -/
theorem injective_affinePanelMap {N : ℕ} {t : Fin (N + 1) → ℝ} {i : Fin N}
    (hti : t i.castSucc ≠ t i.succ) : Function.Injective (affinePanelMap t i) := fun _ _ hξ ↦ by
  rw [affinePanelMap_def, affinePanelMap_def] at hξ
  exact mul_left_cancel₀ (sub_ne_zero.mpr hti.symm) (by linarith)

/-- Composing `affinePanelMap t i` ($t_i \ne t_{i+1}$) with an injective family
$\xi : \alpha \to \mathbb{R}$ preserves injectivity. -/
theorem injective_affinePanelMap_comp {α : Type*} {N : ℕ} {t : Fin (N + 1) → ℝ} {i : Fin N}
    {ξ : α → ℝ} (hti : t i.castSucc ≠ t i.succ) (hξ : Function.Injective ξ) :
    Function.Injective (affinePanelMap t i ∘ ξ) :=
  (injective_affinePanelMap hti).comp hξ

end Papers.arxiv_2205_08613
