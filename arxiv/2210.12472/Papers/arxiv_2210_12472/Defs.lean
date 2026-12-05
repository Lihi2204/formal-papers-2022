module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Optimal Antipodal
   Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering", arXiv:2210.12472,
   https://arxiv.org/abs/2210.12472. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Definitions for Spherical Covering and Polarization of Antipodal $2d$-Point Configurations

Core definitions and elementary equivalences for Sergiy Borodachov's paper
*Optimal Antipodal Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering*
(`arXiv:2210.12472v1`), stated on canonical Mathlib and PaperLib carriers.

## Main declarations

* `Papers.«arxiv-2210.12472».meshNorm`, `optimalCoveringRadius`, `IsOptimalCovering`:
  mesh norm and best-covering problem on $S^{d-1}$.
* `Papers.«arxiv-2210.12472».dotCovering`, `IsMaxDotCovering`, `remark_covering_iff_dotCovering`:
  inner-product covering quantity $\eta(\omega_N, S^{d-1})$ and its equivalence with best covering.
* `Papers.«arxiv-2210.12472».IsAntipodal`, `InGeneralPosition`, `IsRegularCrossPolytope`,
  `stdCrossPolytope`, `IsCentered`: configuration properties and the regular cross-polytope.
* `Papers.«arxiv-2210.12472».IsPotentialFun`, `IsDotPotentialFun`, `distPolarization`,
  `configPolarization`, `optimalDistPolarization`, `optimalDotPolarization`: polarization setup.
* `Papers.«arxiv-2210.12472».radialProj`, `radialProjImage`, `coneHull`, `coneBall`,
  `IsRegularSimplex`: radial projection onto $S^{d-1}$, conical hulls in $B^d$, and regular
  $(d-1)$-simplices.

## Source correspondence

* Problem `\ref{covering'}` (`main.tex:71-78`): `meshNorm`, `optimalCoveringRadius`,
  `IsOptimalCovering`.
* Remark (`main.tex:101-109`): `dotCovering`, `remark_covering_iff_dotCovering`.
* Section 2 definitions (`main.tex:85,99`): `IsAntipodal`, `InGeneralPosition`,
  `IsRegularCrossPolytope`, `stdCrossPolytope`.
* Section 3 definitions (`main.tex:133-170`): `IsPotentialFun`, `IsDotPotentialFun`,
  `IsCentered`, `distPolarization`, `configPolarization`, `distPolarization_eq_configPolarization`.
* Section 4 & Appendix definitions (`main.tex:200-220,364`): `radialProj`, `radialProjImage`,
  `coneHull`, `coneBall`, `IsRegularSimplex`.
-/

public section

namespace Papers.arxiv_2210_12472

open scoped InnerProductSpace
open Metric Set Filter Topology

section GeometryDefs

/-- The Euclidean space $\mathbb{R}^d$ modeled canonically via `EuclideanSpace ℝ (Fin d)`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The unit sphere $S^{d-1} \subset \mathbb{R}^d$. -/
abbrev UnitSphere (d : ℕ) : Type := Metric.sphere (0 : Euc d) 1

/-- Any `d ≥ 1` gives a nonempty unit sphere $S^{d-1}$. -/
theorem unitSphere_nonempty {d : ℕ} (hd : 1 ≤ d) : Nonempty (UnitSphere d) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩⟩
  simp

/-- The unit sphere $S^{d-1}$ is compact. -/
theorem isCompact_unitSphere (d : ℕ) : IsCompact (Metric.sphere (0 : Euc d) 1) :=
  isCompact_sphere (0 : Euc d) 1

/-- The $N$-point mesh norm $\rho(\omega_N, S^{d-1}) = \max_{x \in S^{d-1}} \min_i \|x - x_i\|$. -/
noncomputable def meshNorm {d N : ℕ} (ω : Fin N → UnitSphere d) : ℝ :=
  sSup (Set.range fun x : UnitSphere d ↦ ⨅ i : Fin N, dist (x : Euc d) (ω i : Euc d))

/-- Unfolding equality for `meshNorm`. -/
theorem meshNorm_def {d N : ℕ} (ω : Fin N → UnitSphere d) :
    meshNorm ω =
      sSup (Set.range fun x : UnitSphere d ↦ ⨅ i : Fin N, dist (x : Euc d) (ω i : Euc d)) := by
  rfl

/-- The optimal $N$-point covering radius $\rho_N(S^{d-1})$. -/
noncomputable def optimalCoveringRadius (d N : ℕ) : ℝ :=
  sInf (Set.range (meshNorm (d := d) (N := N)))

/-- Unfolding equality for `optimalCoveringRadius`. -/
theorem optimalCoveringRadius_def (d N : ℕ) :
    optimalCoveringRadius d N = sInf (Set.range (meshNorm (d := d) (N := N))) := by
  rfl

/-- A configuration $\omega_N$ is optimal-covering if it attains $\rho_N(S^{d-1})$. -/
def IsOptimalCovering {d N : ℕ} (ω : Fin N → UnitSphere d) : Prop :=
  meshNorm ω = optimalCoveringRadius d N

/-- Unfolding equality for `IsOptimalCovering`. -/
theorem isOptimalCovering_def {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsOptimalCovering ω = (meshNorm ω = optimalCoveringRadius d N) := by
  rfl

/-- Characterization of `IsOptimalCovering`. -/
@[simp, grind =]
theorem isOptimalCovering_iff {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsOptimalCovering ω ↔ meshNorm ω = optimalCoveringRadius d N := by
  rfl

/-- The inner-product covering quantity
$\eta(\omega_N, S^{d-1}) = \min_{x \in S^{d-1}} \max_{i=1,\dots,N} \langle x, x_i \rangle$. -/
noncomputable def dotCovering {d N : ℕ} (ω : Fin N → UnitSphere d) : ℝ :=
  sInf (Set.range fun x : UnitSphere d ↦ ⨆ i : Fin N, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ)

/-- Unfolding equality for `dotCovering`. -/
theorem dotCovering_def {d N : ℕ} (ω : Fin N → UnitSphere d) :
    dotCovering ω =
      sInf (Set.range fun x : UnitSphere d ↦ ⨆ i : Fin N, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ) := by
  rfl

/-- A configuration maximizes $\eta(\cdot, S^{d-1})$ over all $N$-point configurations. -/
def IsMaxDotCovering {d N : ℕ} (ω : Fin N → UnitSphere d) : Prop :=
  ∀ ω' : Fin N → UnitSphere d, dotCovering ω' ≤ dotCovering ω

/-- Unfolding equality for `IsMaxDotCovering`. -/
theorem isMaxDotCovering_def {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsMaxDotCovering ω = ∀ ω' : Fin N → UnitSphere d, dotCovering ω' ≤ dotCovering ω := by
  rfl

/-- Characterization of `IsMaxDotCovering`. -/
@[simp, grind =]
theorem isMaxDotCovering_iff {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsMaxDotCovering ω ↔ ∀ ω' : Fin N → UnitSphere d, dotCovering ω' ≤ dotCovering ω := by
  rfl

private theorem continuous_finset_inf'_aux {ι α : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : α → ι → ℝ}
    (hf : ∀ j ∈ s, Continuous (fun a ↦ f a j)) :
    Continuous (fun a ↦ s.inf' hs (f a)) := by
  classical
  induction s using Finset.induction with
  | empty => cases Finset.not_nonempty_empty hs
  | @insert j t hj ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hf j (Finset.mem_singleton_self j)
      · have hfun : (fun a ↦ (insert j t).inf' hs (f a)) =
            (fun a ↦ f a j) ⊓ (fun a ↦ t.inf' ht (f a)) := by
          ext a
          apply le_antisymm
          · exact le_inf (Finset.inf'_le _ (Finset.mem_insert_self j t))
              (Finset.le_inf' _ _ fun k hk ↦
                Finset.inf'_le _ (Finset.mem_insert_of_mem hk))
          · rw [Finset.le_inf'_iff]
            intro k hk
            rcases Finset.mem_insert.mp hk with rfl | hkt
            · exact inf_le_left
            · exact inf_le_right.trans (Finset.inf'_le _ hkt)
        rw [hfun]
        exact (hf j (Finset.mem_insert_self j t)).inf'
          (ih ht fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private theorem continuous_finset_sup'_aux {ι α : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : α → ι → ℝ}
    (hf : ∀ j ∈ s, Continuous (fun a ↦ f a j)) :
    Continuous (fun a ↦ s.sup' hs (f a)) := by
  classical
  induction s using Finset.induction with
  | empty => cases Finset.not_nonempty_empty hs
  | @insert j t hj ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hf j (Finset.mem_singleton_self j)
      · have hfun : (fun a ↦ (insert j t).sup' hs (f a)) =
            (fun a ↦ f a j) ⊔ (fun a ↦ t.sup' ht (f a)) := by
          ext a
          apply le_antisymm
          · rw [Finset.sup'_le_iff]
            intro k hk
            rcases Finset.mem_insert.mp hk with rfl | hkt
            · exact le_sup_left
            · exact (Finset.le_sup' _ hkt).trans le_sup_right
          · exact sup_le (Finset.le_sup' _ (Finset.mem_insert_self j t))
              (Finset.sup'_le _ _ fun k hk ↦
                Finset.le_sup' _ (Finset.mem_insert_of_mem hk))
        rw [hfun]
        exact (hf j (Finset.mem_insert_self j t)).sup'
          (ih ht fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private theorem finset_inf'_eq_ciInf {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = ⨅ i : ι, f i := by
  apply le_antisymm
  · exact le_ciInf fun i ↦ Finset.inf'_le f (Finset.mem_univ i)
  · rw [Finset.le_inf'_iff]
    intro i _
    exact ciInf_le (Finite.bddBelow_range f) i

private theorem finset_sup'_eq_ciSup {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = ⨆ i : ι, f i := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    exact le_ciSup (Finite.bddAbove_range f) i
  · exact ciSup_le fun i ↦ Finset.le_sup' f (Finset.mem_univ i)

private theorem continuous_iInf_dist {d N : ℕ} (ω : Fin N → UnitSphere d) :
    Continuous fun x : UnitSphere d ↦ ⨅ i : Fin N, dist (x : Euc d) (ω i : Euc d) := by
  by_cases hN : N = 0
  · subst hN
    have hempty : (fun x : UnitSphere d ↦ ⨅ i : Fin 0, dist (x : Euc d) (ω i : Euc d)) =
        fun _ ↦ (0 : ℝ) := by
      ext x
      exact Real.sInf_empty ▸ (by simp)
    rw [hempty]
    exact continuous_const
  · have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    have hcont : ∀ i : Fin N, Continuous fun x : UnitSphere d ↦ dist (x : Euc d) (ω i : Euc d) :=
      fun i ↦ continuous_subtype_val.dist continuous_const
    rw [show (fun x : UnitSphere d ↦ ⨅ i : Fin N, dist (x : Euc d) (ω i : Euc d)) =
        fun x : UnitSphere d ↦ Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ dist (x : Euc d) (ω i : Euc d)) by
        ext x; exact (finset_inf'_eq_ciInf _).symm]
    exact continuous_finset_inf'_aux Finset.univ_nonempty fun i _ ↦ hcont i

private theorem continuous_iSup_inner {d N : ℕ} (ω : Fin N → UnitSphere d) :
    Continuous fun x : UnitSphere d ↦ ⨆ i : Fin N, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ := by
  by_cases hN : N = 0
  · subst hN
    have hempty : (fun x : UnitSphere d ↦ ⨆ i : Fin 0, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ) =
        fun _ ↦ (0 : ℝ) := by
      ext x
      exact Real.sSup_empty ▸ (by simp)
    rw [hempty]
    exact continuous_const
  · have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    have hcont : ∀ i : Fin N,
        Continuous fun x : UnitSphere d ↦ ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ :=
      fun i ↦ continuous_subtype_val.inner continuous_const
    rw [show (fun x : UnitSphere d ↦ ⨆ i : Fin N, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ) =
        fun x : UnitSphere d ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ) by
        ext x; exact (finset_sup'_eq_ciSup _).symm]
    exact continuous_finset_sup'_aux Finset.univ_nonempty fun i _ ↦ hcont i

/-- For `d ≥ 1`, `meshNorm ω` is attained at some point `x ∈ S^{d-1}`. -/
theorem exists_meshNorm_eq {d N : ℕ} (hd : 1 ≤ d) (ω : Fin N → UnitSphere d) :
    ∃ x : UnitSphere d, (⨅ i : Fin N, dist (x : Euc d) (ω i : Euc d)) = meshNorm ω := by
  have : Nonempty (UnitSphere d) := unitSphere_nonempty hd
  have hcomp : CompactSpace (UnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_unitSphere d)
  have him : IsCompact (Set.range fun x : UnitSphere d ↦
      ⨅ i : Fin N, dist (x : Euc d) (ω i : Euc d)) :=
    isCompact_range (continuous_iInf_dist ω)
  obtain ⟨y, hy⟩ := him.exists_isGreatest (Set.range_nonempty _)
  obtain ⟨x, rfl⟩ := hy.1
  refine ⟨x, ?_⟩
  rw [meshNorm_def]
  exact hy.csSup_eq.symm

/-- For `d ≥ 1`, `dotCovering ω` is attained at some point `x ∈ S^{d-1}`. -/
theorem exists_dotCovering_eq {d N : ℕ} (hd : 1 ≤ d) (ω : Fin N → UnitSphere d) :
    ∃ x : UnitSphere d, (⨆ i : Fin N, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ) = dotCovering ω := by
  have : Nonempty (UnitSphere d) := unitSphere_nonempty hd
  have hcomp : CompactSpace (UnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_unitSphere d)
  have him : IsCompact (Set.range fun x : UnitSphere d ↦
      ⨆ i : Fin N, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ) :=
    isCompact_range (continuous_iSup_inner ω)
  obtain ⟨y, hy⟩ := him.exists_isLeast (Set.range_nonempty _)
  obtain ⟨x, rfl⟩ := hy.1
  refine ⟨x, ?_⟩
  rw [dotCovering_def]
  exact hy.csInf_eq.symm

/-- Upper bound on `dotCovering ω` by evaluating at any `x ∈ S^{d-1}`. -/
theorem dotCovering_le {d N : ℕ} (ω : Fin N → UnitSphere d) (x : UnitSphere d) :
    dotCovering ω ≤ ⨆ i : Fin N, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ := by
  rw [dotCovering_def]
  apply csInf_le
  · refine ⟨-1, ?_⟩
    rintro _ ⟨y, rfl⟩
    by_cases hN : N = 0
    · subst hN; simp
    · have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
      refine le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, Nat.pos_of_ne_zero hN⟩ ?_
      have hcs := abs_real_inner_le_norm (y : Euc d) (ω ⟨0, Nat.pos_of_ne_zero hN⟩ : Euc d)
      rw [mem_sphere_zero_iff_norm.mp y.2,
        mem_sphere_zero_iff_norm.mp (ω ⟨0, Nat.pos_of_ne_zero hN⟩).2, mul_one] at hcs
      linarith [(abs_le.mp hcs).1]
  · exact ⟨x, rfl⟩

/-- Lower bound on `dotCovering ω` from a uniform lower bound on `⨆ i, ⟪x, ω i⟫_ℝ`. -/
theorem le_dotCovering {d N : ℕ} (hd : 1 ≤ d) (ω : Fin N → UnitSphere d) {c : ℝ}
    (hc : ∀ x : UnitSphere d, c ≤ ⨆ i : Fin N, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ) :
    c ≤ dotCovering ω := by
  obtain ⟨x, hx⟩ := exists_dotCovering_eq hd ω
  exact hx ▸ hc x

/-- `c ≤ dotCovering ω` holds iff every point `x ∈ S^{d-1}` has inner product `≥ c` with some
point of `ω`. -/
theorem le_dotCovering_iff {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {ω : Fin N → UnitSphere d} {c : ℝ} :
    c ≤ dotCovering ω ↔
      ∀ x : UnitSphere d, ∃ i : Fin N, c ≤ ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  constructor
  · intro h x
    have hx : c ≤ ⨆ i : Fin N, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ := h.trans (dotCovering_le ω x)
    rw [← finset_sup'_eq_ciSup] at hx
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ
    exact ⟨i, hi ▸ hx⟩
  · intro h
    refine le_dotCovering hd ω fun x ↦ ?_
    obtain ⟨i, hi⟩ := h x
    exact le_ciSup_of_le (Finite.bddAbove_range _) i hi

/-- Strict upper bound `dotCovering ω < c` iff some `x ∈ S^{d-1}` has `⟪x, ω i⟫_ℝ < c`
for all `i`. -/
theorem dotCovering_lt_iff {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {ω : Fin N → UnitSphere d} {c : ℝ} :
    dotCovering ω < c ↔
      ∃ x : UnitSphere d, ∀ i : Fin N, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ < c := by
  rw [← not_le, le_dotCovering_iff hd hN]
  push Not
  rfl

/-- For `d, N ≥ 1`, `|dotCovering ω| ≤ 1`. -/
theorem abs_dotCovering_le_one {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (ω : Fin N → UnitSphere d) :
    |dotCovering ω| ≤ 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨x, hx⟩ := exists_dotCovering_eq hd ω
  rw [← hx, ← finset_sup'_eq_ciSup]
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ
  rw [hi]
  have hcs := abs_real_inner_le_norm (x : Euc d) (ω i : Euc d)
  rw [mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp (ω i).2, mul_one] at hcs
  exact hcs

/-- Squared Euclidean distance on $S^{d-1}$ equals $2 - 2\langle x, y \rangle$. -/
theorem dist_sq_eq_two_sub_two_inner {d : ℕ} (x y : UnitSphere d) :
    dist (x : Euc d) (y : Euc d) ^ 2 = 2 - 2 * ⟪(x : Euc d), (y : Euc d)⟫_ℝ := by
  rw [dist_eq_norm, norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.2,
    mem_sphere_zero_iff_norm.mp y.2]
  ring

/-- Euclidean distance on $S^{d-1}$ equals $\sqrt{2 - 2\langle x, y \rangle}$. -/
theorem dist_eq_sqrt_two_sub_two_inner {d : ℕ} (x y : UnitSphere d) :
    dist (x : Euc d) (y : Euc d) = Real.sqrt (2 - 2 * ⟪(x : Euc d), (y : Euc d)⟫_ℝ) := by
  rw [← dist_sq_eq_two_sub_two_inner, Real.sqrt_sq dist_nonneg]

/-- $\rho(\omega_N, S^{d-1}) = \sqrt{2 - 2 \eta(\omega_N, S^{d-1})}$ for $d, N \ge 1$. -/
theorem meshNorm_eq_sqrt_two_sub_two_mul_dotCovering {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (ω : Fin N → UnitSphere d) :
    meshNorm ω = Real.sqrt (2 - 2 * dotCovering ω) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hpt (x : UnitSphere d) :
      (⨅ i : Fin N, dist (x : Euc d) (ω i : Euc d)) =
        Real.sqrt (2 - 2 * ⨆ i : Fin N, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ) := by
    rw [← finset_inf'_eq_ciInf, ← finset_sup'_eq_ciSup]
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i ↦ dist (x : Euc d) (ω i : Euc d)
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ
    rw [hi₀, hj₀]
    have hle1 : Real.sqrt (2 - 2 * ⟪(x : Euc d), (ω j₀ : Euc d)⟫_ℝ) ≤
        dist (x : Euc d) (ω i₀ : Euc d) := by
      rw [dist_eq_sqrt_two_sub_two_inner]
      refine Real.sqrt_le_sqrt ?_
      have hsub : ⟪(x : Euc d), (ω i₀ : Euc d)⟫_ℝ ≤ ⟪(x : Euc d), (ω j₀ : Euc d)⟫_ℝ :=
        hj₀ ▸ Finset.le_sup' (fun i ↦ ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ) (Finset.mem_univ i₀)
      linarith
    have hle2 : dist (x : Euc d) (ω i₀ : Euc d) ≤
        Real.sqrt (2 - 2 * ⟪(x : Euc d), (ω j₀ : Euc d)⟫_ℝ) := by
      have hsub : dist (x : Euc d) (ω i₀ : Euc d) ≤ dist (x : Euc d) (ω j₀ : Euc d) :=
        hi₀ ▸ Finset.inf'_le (fun i ↦ dist (x : Euc d) (ω i : Euc d)) (Finset.mem_univ j₀)
      rwa [← dist_eq_sqrt_two_sub_two_inner]
    exact le_antisymm hle2 hle1
  have hge : Real.sqrt (2 - 2 * dotCovering ω) ≤ meshNorm ω := by
    obtain ⟨x₀, hx₀⟩ := exists_dotCovering_eq hd ω
    rw [← hx₀, ← hpt x₀, meshNorm_def]
    refine le_csSup ?_ ⟨x₀, rfl⟩
    refine ⟨2, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [hpt x]
    have hcs := abs_real_inner_le_norm (x : Euc d) (ω ⟨0, hN⟩ : Euc d)
    rw [mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp (ω ⟨0, hN⟩).2, mul_one] at hcs
    have hj : -1 ≤ ⨆ i : Fin N, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ :=
      (abs_le.mp hcs).1.trans
        (le_ciSup (Finite.bddAbove_range (fun i : Fin N ↦ ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ))
          ⟨0, hN⟩)
    calc
      Real.sqrt (2 - 2 * ⨆ i : Fin N, ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ)
          ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hle : meshNorm ω ≤ Real.sqrt (2 - 2 * dotCovering ω) := by
    obtain ⟨x₁, hx₁⟩ := exists_meshNorm_eq hd ω
    rw [← hx₁, hpt x₁]
    exact Real.sqrt_le_sqrt (by linarith [dotCovering_le ω x₁])
  exact le_antisymm hle hge

/-- Remark (`main.tex:101-109`): A configuration $\omega_N$ solves the best-covering problem iff
it maximizes $\eta(\omega_N, S^{d-1})$. -/
theorem remark_covering_iff_dotCovering {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (ω : Fin N → UnitSphere d) :
    IsOptimalCovering ω ↔ IsMaxDotCovering ω := by
  rw [isOptimalCovering_iff, isMaxDotCovering_iff, optimalCoveringRadius_def]
  have hmono : ∀ ω₁ ω₂ : Fin N → UnitSphere d,
      meshNorm ω₁ ≤ meshNorm ω₂ ↔ dotCovering ω₂ ≤ dotCovering ω₁ := by
    intro ω₁ ω₂
    rw [meshNorm_eq_sqrt_two_sub_two_mul_dotCovering hd hN ω₁,
      meshNorm_eq_sqrt_two_sub_two_mul_dotCovering hd hN ω₂]
    have h1 := (abs_le.mp (abs_dotCovering_le_one hd hN ω₁)).2
    have h2 := (abs_le.mp (abs_dotCovering_le_one hd hN ω₂)).2
    rw [Real.sqrt_le_sqrt_iff (by linarith)]
    constructor <;> intro h <;> linarith
  constructor
  · intro hω ω'
    have hle : meshNorm ω ≤ meshNorm ω' := by
      rw [hω]
      refine csInf_le ?_ ⟨ω', rfl⟩
      refine ⟨0, ?_⟩
      rintro _ ⟨ω'', rfl⟩
      rw [meshNorm_eq_sqrt_two_sub_two_mul_dotCovering hd hN]
      exact Real.sqrt_nonneg _
    exact (hmono ω ω').mp hle
  · intro hω
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨meshNorm ω, ω, rfl⟩ ?_
      rintro _ ⟨ω', rfl⟩
      exact (hmono ω ω').mpr (hω ω')
    · refine csInf_le ?_ ⟨ω, rfl⟩
      refine ⟨0, ?_⟩
      rintro _ ⟨ω'', rfl⟩
      rw [meshNorm_eq_sqrt_two_sub_two_mul_dotCovering hd hN]
      exact Real.sqrt_nonneg _

/-- A configuration on $S^{d-1}$ is antipodal if whenever it contains $x$, it also contains $-x$. -/
def IsAntipodal {d N : ℕ} (ω : Fin N → UnitSphere d) : Prop :=
  ∀ i : Fin N, ∃ j : Fin N, (ω j : Euc d) = -(ω i : Euc d)

/-- Unfolding equality for `IsAntipodal`. -/
theorem isAntipodal_def {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsAntipodal ω = ∀ i : Fin N, ∃ j : Fin N, (ω j : Euc d) = -(ω i : Euc d) := by
  rfl

/-- Characterization of `IsAntipodal`. -/
@[simp, grind =]
theorem isAntipodal_iff {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsAntipodal ω ↔ ∀ i : Fin N, ∃ j : Fin N, (ω j : Euc d) = -(ω i : Euc d) := by
  rfl

/-- A set in $\mathbb{R}^d$ is in general position if it is not contained in any proper affine
subspace. -/
def InGeneralPosition {d : ℕ} (S : Set (Euc d)) : Prop :=
  ∀ H : AffineSubspace ℝ (Euc d), H ≠ ⊤ → ¬ S ⊆ (H : Set (Euc d))

/-- Unfolding equality for `InGeneralPosition`. -/
theorem inGeneralPosition_def {d : ℕ} (S : Set (Euc d)) :
    InGeneralPosition S =
      ∀ H : AffineSubspace ℝ (Euc d), H ≠ ⊤ → ¬ S ⊆ (H : Set (Euc d)) := by
  rfl

/-- Characterization of `InGeneralPosition`. -/
@[simp, grind =]
theorem inGeneralPosition_iff {d : ℕ} (S : Set (Euc d)) :
    InGeneralPosition S ↔
      ∀ H : AffineSubspace ℝ (Euc d), H ≠ ⊤ → ¬ S ⊆ (H : Set (Euc d)) := by
  rfl

/-- A set is in general position if and only if its affine span is the whole space. -/
theorem inGeneralPosition_iff_affineSpan_eq_top {d : ℕ} (S : Set (Euc d)) :
    InGeneralPosition S ↔ affineSpan ℝ S = ⊤ := by
  constructor
  · intro h
    by_contra hne
    exact h (affineSpan ℝ S) hne (subset_affineSpan ℝ S)
  · intro h H hH hSH
    apply hH
    rw [eq_top_iff, ← h]
    exact affineSpan_le.mpr hSH

/-- Equivalence between `InGeneralPosition` and not lying in any affine hyperplane. -/
theorem inGeneralPosition_iff_not_subset_hyperplane {d : ℕ} (hd : 1 ≤ d) (S : Set (Euc d)) :
    InGeneralPosition S ↔
      ∀ (v : Euc d) (c : ℝ), v ≠ 0 → ¬ S ⊆ {x : Euc d | ⟪v, x⟫_ℝ = c} := by
  constructor
  · intro hS v c hv hsub
    let H : AffineSubspace ℝ (Euc d) :=
      { carrier := {x : Euc d | ⟪v, x⟫_ℝ = c}
        smul_vsub_vadd_mem' := by
          intro k p₁ p₂ p₃ hp₁ hp₂ p₃_mem
          change ⟪v, k • (p₁ -ᵥ p₂) +ᵥ p₃⟫_ℝ = c
          rw [vadd_eq_add, vsub_eq_sub, inner_add_right, inner_smul_right, inner_sub_right]
          rw [Set.mem_ofPred_eq] at hp₁ hp₂ p₃_mem
          rw [hp₁, hp₂, p₃_mem]
          ring }
    have hH : H ≠ ⊤ := by
      intro htop
      have h0 : (0 : Euc d) ∈ H := htop.symm ▸ trivial
      have hv0 : v ∈ H := htop.symm ▸ trivial
      change ⟪v, (0 : Euc d)⟫_ℝ = c at h0
      change ⟪v, v⟫_ℝ = c at hv0
      rw [inner_zero_right] at h0
      rw [real_inner_self_eq_norm_sq, ← h0] at hv0
      exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp hv0))
    exact hS H hH hsub
  · intro h H hH hSH
    rcases Set.eq_empty_or_nonempty (H : Set (Euc d)) with hem | ⟨p, hp⟩
    · have hS_empty : S = ∅ := Set.eq_empty_of_subset hSH hem
      let v : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
      have hv : v ≠ 0 := by
        intro hv0
        have := congrArg (fun u : Euc d ↦ u ⟨0, hd⟩) hv0
        simp [v] at this
      exact h v 0 hv (by simp [hS_empty])
    · have hdir : H.direction ≠ ⊤ := by
        intro htop
        apply hH
        rw [AffineSubspace.ext_iff]
        ext x
        simp only [AffineSubspace.top_coe, Set.mem_univ, iff_true]
        have hx : x -ᵥ p ∈ H.direction := htop.symm ▸ trivial
        simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hx hp
      have horth : H.directionᗮ ≠ ⊥ := by
        intro hbot
        apply hdir
        rw [← H.direction.orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top]
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
      refine h v ⟪v, p⟫_ℝ hv_ne (hSH.trans fun x hx ↦ ?_)
      change ⟪v, x⟫_ℝ = ⟪v, p⟫_ℝ
      have hsub : x - p ∈ H.direction := AffineSubspace.vsub_mem_direction hx hp
      have horth_eq : ⟪x - p, v⟫_ℝ = 0 := hv_mem (x - p) hsub
      rw [inner_sub_left, real_inner_comm v x, real_inner_comm v p] at horth_eq
      linarith

/-- A set in $\mathbb{R}^d$ is the vertex set of a regular cross-polytope inscribed in $S^{d-1}$
iff it is $\{\pm a_1, \dots, \pm a_d\}$ for some orthonormal basis $\{a_1, \dots, a_d\}$. -/
def IsRegularCrossPolytope {d : ℕ} (S : Set (Euc d)) : Prop :=
  ∃ b : OrthonormalBasis (Fin d) ℝ (Euc d),
    S = Set.range (fun i ↦ (b i : Euc d)) ∪ Set.range (fun i ↦ -(b i : Euc d))

/-- Unfolding equality for `IsRegularCrossPolytope`. -/
theorem isRegularCrossPolytope_def {d : ℕ} (S : Set (Euc d)) :
    IsRegularCrossPolytope S =
      (∃ b : OrthonormalBasis (Fin d) ℝ (Euc d),
        S = Set.range (fun i ↦ (b i : Euc d)) ∪ Set.range (fun i ↦ -(b i : Euc d))) := by
  rfl

/-- Characterization of `IsRegularCrossPolytope`. -/
@[simp, grind =]
theorem isRegularCrossPolytope_iff {d : ℕ} (S : Set (Euc d)) :
    IsRegularCrossPolytope S ↔
      ∃ b : OrthonormalBasis (Fin d) ℝ (Euc d),
        S = Set.range (fun i ↦ (b i : Euc d)) ∪ Set.range (fun i ↦ -(b i : Euc d)) := by
  rfl

/-- The standard cross-polytope configuration $\{\pm e_1, \dots, \pm e_d\}$ on $S^{d-1}$. -/
noncomputable def stdCrossPolytope (d : ℕ) : Fin (2 * d) → UnitSphere d :=
  fun k ↦ Sum.elim
    (fun j : Fin d ↦ (⟨EuclideanSpace.single j 1, by simp⟩ : UnitSphere d))
    (fun j : Fin d ↦ (⟨-EuclideanSpace.single j 1, by simp⟩ : UnitSphere d))
    ((finSumFinEquiv (m := d) (n := d)).symm (k.cast (by omega)))

/-- Unfolding lemma for `stdCrossPolytope` on the first `d` indices. -/
theorem stdCrossPolytope_inl {d : ℕ} (j : Fin d) :
    (stdCrossPolytope d (((finSumFinEquiv (m := d) (n := d)) (Sum.inl j)).cast (by omega)) :
        Euc d) = EuclideanSpace.single j 1 := by
  simp [stdCrossPolytope]

/-- Unfolding lemma for `stdCrossPolytope` on the second `d` indices. -/
theorem stdCrossPolytope_inr {d : ℕ} (j : Fin d) :
    (stdCrossPolytope d (((finSumFinEquiv (m := d) (n := d)) (Sum.inr j)).cast (by omega)) :
        Euc d) = -EuclideanSpace.single j 1 := by
  dsimp [stdCrossPolytope]
  have hcast : Fin.natAdd d j = finSumFinEquiv (m := d) (n := d) (Sum.inr j) := by
    ext; simp
  rw [hcast, Equiv.symm_apply_apply]
  rfl

/-- The standard cross-polytope is antipodal. -/
theorem isAntipodal_stdCrossPolytope (d : ℕ) : IsAntipodal (stdCrossPolytope d) := by
  intro k
  cases hs : (finSumFinEquiv (m := d) (n := d)).symm (k.cast (by omega)) with
  | inl j =>
      refine ⟨((finSumFinEquiv (m := d) (n := d)) (Sum.inr j)).cast (by omega), ?_⟩
      rw [stdCrossPolytope_inr, stdCrossPolytope, hs]
      rfl
  | inr j =>
      refine ⟨((finSumFinEquiv (m := d) (n := d)) (Sum.inl j)).cast (by omega), ?_⟩
      rw [stdCrossPolytope_inl, stdCrossPolytope, hs]
      simp

/-- The range of `stdCrossPolytope d` is a regular cross-polytope. -/
theorem isRegularCrossPolytope_stdCrossPolytope (d : ℕ) :
    IsRegularCrossPolytope (Set.range fun k ↦ (stdCrossPolytope d k : Euc d)) := by
  refine ⟨EuclideanSpace.basisFun (Fin d) ℝ, ?_⟩
  ext x
  simp only [Set.mem_range, Set.mem_union, EuclideanSpace.basisFun_apply]
  constructor
  · rintro ⟨k, rfl⟩
    cases hs : (finSumFinEquiv (m := d) (n := d)).symm (k.cast (by omega)) with
    | inl j =>
        left
        refine ⟨j, ?_⟩
        simp [stdCrossPolytope, hs]
    | inr j =>
        right
        refine ⟨j, ?_⟩
        simp [stdCrossPolytope, hs]
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨((finSumFinEquiv (m := d) (n := d)) (Sum.inl j)).cast (by omega),
        stdCrossPolytope_inl j⟩
    · refine ⟨((finSumFinEquiv (m := d) (n := d)) (Sum.inr j)).cast (by omega),
        stdCrossPolytope_inr j⟩

/-- A configuration $\omega_{2d} \subset S^{d-1}$ is centered (`main.tex:154`) if there exists
$y \in S^{d-1}$ with $-1/\sqrt{d} \le \langle y, x_i \rangle \le 1/\sqrt{d}$ for all $i$. -/
def IsCentered {d N : ℕ} (ω : Fin N → UnitSphere d) : Prop :=
  ∃ y : UnitSphere d, ∀ i : Fin N,
    -(1 / Real.sqrt d) ≤ ⟪(y : Euc d), (ω i : Euc d)⟫_ℝ ∧
      ⟪(y : Euc d), (ω i : Euc d)⟫_ℝ ≤ 1 / Real.sqrt d

/-- Unfolding equality for `IsCentered`. -/
theorem isCentered_def {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsCentered ω =
      (∃ y : UnitSphere d, ∀ i : Fin N,
        -(1 / Real.sqrt d) ≤ ⟪(y : Euc d), (ω i : Euc d)⟫_ℝ ∧
          ⟪(y : Euc d), (ω i : Euc d)⟫_ℝ ≤ 1 / Real.sqrt d) := by
  rfl

/-- Absolute-value characterization of `IsCentered`. -/
@[simp, grind =]
theorem isCentered_iff {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsCentered ω ↔
      ∃ y : UnitSphere d, ∀ i : Fin N, |⟪(y : Euc d), (ω i : Euc d)⟫_ℝ| ≤ 1 / Real.sqrt d := by
  simp [IsCentered, abs_le]

end GeometryDefs

section PolarizationDefs

/-- Distance-squared potential function (`main.tex:133`): $f : [0, 4] \to (-\infty, \infty]$ finite
and continuous on $(0, 4]$ with $f(0) = \lim_{t \to 0^+} f(t)$. -/
def IsPotentialFun (f : ℝ → EReal) : Prop :=
  (∀ t ∈ Set.Ioc (0 : ℝ) 4, f t ≠ ⊥ ∧ f t ≠ ⊤) ∧
    f 0 ≠ ⊥ ∧
    ContinuousOn f (Set.Ioc 0 4) ∧
    Tendsto f (𝓝[>] 0) (𝓝 (f 0))

/-- Unfolding equality for `IsPotentialFun`. -/
theorem isPotentialFun_def (f : ℝ → EReal) :
    IsPotentialFun f =
      ((∀ t ∈ Set.Ioc (0 : ℝ) 4, f t ≠ ⊥ ∧ f t ≠ ⊤) ∧
        f 0 ≠ ⊥ ∧
        ContinuousOn f (Set.Ioc 0 4) ∧
        Tendsto f (𝓝[>] 0) (𝓝 (f 0))) := by
  rfl

/-- Characterization of `IsPotentialFun`. -/
@[simp, grind =]
theorem isPotentialFun_iff (f : ℝ → EReal) :
    IsPotentialFun f ↔
      (∀ t ∈ Set.Ioc (0 : ℝ) 4, f t ≠ ⊥ ∧ f t ≠ ⊤) ∧
        f 0 ≠ ⊥ ∧
        ContinuousOn f (Set.Ioc 0 4) ∧
        Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  rfl

/-- Dot-product potential function (`main.tex:166`): $g : [-1, 1] \to (-\infty, \infty]$ finite
and continuous on $[-1, 1)$ with $g(1) = \lim_{t \to 1^-} g(t)$. -/
def IsDotPotentialFun (g : ℝ → EReal) : Prop :=
  (∀ t ∈ Set.Ico (-1 : ℝ) 1, g t ≠ ⊥ ∧ g t ≠ ⊤) ∧
    g 1 ≠ ⊥ ∧
    ContinuousOn g (Set.Ico (-1) 1) ∧
    Tendsto g (𝓝[<] 1) (𝓝 (g 1))

/-- Unfolding equality for `IsDotPotentialFun`. -/
theorem isDotPotentialFun_def (g : ℝ → EReal) :
    IsDotPotentialFun g =
      ((∀ t ∈ Set.Ico (-1 : ℝ) 1, g t ≠ ⊥ ∧ g t ≠ ⊤) ∧
        g 1 ≠ ⊥ ∧
        ContinuousOn g (Set.Ico (-1) 1) ∧
        Tendsto g (𝓝[<] 1) (𝓝 (g 1))) := by
  rfl

/-- Characterization of `IsDotPotentialFun`. -/
@[simp, grind =]
theorem isDotPotentialFun_iff (g : ℝ → EReal) :
    IsDotPotentialFun g ↔
      (∀ t ∈ Set.Ico (-1 : ℝ) 1, g t ≠ ⊥ ∧ g t ≠ ⊤) ∧
        g 1 ≠ ⊥ ∧
        ContinuousOn g (Set.Ico (-1) 1) ∧
        Tendsto g (𝓝[<] 1) (𝓝 (g 1)) := by
  rfl

/-- Reparametrizing $g(t) := f(2 - 2t)$ preserves potential admissibility (`main.tex:166`). -/
theorem isPotentialFun_iff_isDotPotentialFun (f : ℝ → EReal) :
    IsPotentialFun f ↔ IsDotPotentialFun (fun t ↦ f (2 - 2 * t)) := by
  let φ : ℝ → ℝ := fun t ↦ 2 - 2 * t
  let ψ : ℝ → ℝ := fun u ↦ 1 - u / 2
  have hφ_cont : Continuous φ := by fun_prop
  have hψ_cont : Continuous ψ := by fun_prop
  have hφ_maps : Set.MapsTo φ (Set.Ico (-1) 1) (Set.Ioc 0 4) := fun t ht ↦ by
    constructor <;> linarith [ht.1, ht.2]
  have hψ_maps : Set.MapsTo ψ (Set.Ioc 0 4) (Set.Ico (-1) 1) := fun u hu ↦ by
    dsimp [ψ]
    constructor <;> linarith [hu.1, hu.2]
  have hφψ (u : ℝ) : φ (ψ u) = u := by dsimp [φ, ψ]; ring
  have hφ_lim : Tendsto φ (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : φ 1 = 0 := by norm_num [φ]
      rw [← this]
      exact hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change (0 : ℝ) < 2 - 2 * t
      linarith [Set.mem_Iio.mp ht]
  have hψ_lim : Tendsto ψ (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : ψ 0 = 1 := by norm_num [ψ]
      rw [← this]
      exact hψ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change 1 - u / 2 < (1 : ℝ)
      linarith [Set.mem_Ioi.mp hu]
  constructor
  · rintro ⟨hfin, h0, hcont, hlim⟩
    refine ⟨fun t ht ↦ hfin _ (hφ_maps ht), ?_, hcont.comp hφ_cont.continuousOn hφ_maps, ?_⟩
    · simpa [φ] using h0
    · simpa [Function.comp_def, φ] using hlim.comp hφ_lim
  · rintro ⟨hfin, h1, hcont, hlim⟩
    refine ⟨fun u hu ↦ ?_, ?_, ?_, ?_⟩
    · have h := hfin (ψ u) (hψ_maps hu)
      dsimp only at h
      rwa [show 2 - 2 * ψ u = u from hφψ u] at h
    · simpa [φ] using h1
    · have hcomp := hcont.comp hψ_cont.continuousOn hψ_maps
      have hfun : (fun x ↦ f (2 - 2 * ψ x)) = f := funext fun x ↦ congrArg f (hφψ x)
      change ContinuousOn (fun x ↦ f (2 - 2 * ψ x)) (Set.Ioc 0 4) at hcomp
      rwa [hfun] at hcomp
    · have hcomp := hlim.comp hψ_lim
      have hfun : (fun x ↦ f (2 - 2 * ψ x)) = f := funext fun x ↦ congrArg f (hφψ x)
      change Tendsto (fun x ↦ f (2 - 2 * ψ x)) (𝓝[>] 0) (𝓝 (f (2 - 2 * 1))) at hcomp
      rw [hfun, show (2 - 2 * 1 : ℝ) = 0 by norm_num] at hcomp
      exact hcomp

/-- Potential $\sum_{i=1}^N f(\|x - x_i\|^2)$ at $x \in S^{d-1}$. -/
noncomputable def distPointPotential (f : ℝ → EReal) {d N : ℕ}
    (ω : Fin N → UnitSphere d) (x : UnitSphere d) : EReal :=
  ∑ i : Fin N, f (dist (x : Euc d) (ω i : Euc d) ^ 2)

/-- Unfolding equality for `distPointPotential`. -/
theorem distPointPotential_def (f : ℝ → EReal) {d N : ℕ}
    (ω : Fin N → UnitSphere d) (x : UnitSphere d) :
    distPointPotential f ω x = ∑ i : Fin N, f (dist (x : Euc d) (ω i : Euc d) ^ 2) := by
  rfl

/-- Polarization $P_f(\omega_N, S^{d-1}) = \inf_{x \in S^{d-1}} \sum_{i=1}^N f(\|x - x_i\|^2)$. -/
noncomputable def distPolarization (f : ℝ → EReal) {d N : ℕ}
    (ω : Fin N → UnitSphere d) : EReal :=
  ⨅ x : UnitSphere d, distPointPotential f ω x

/-- Unfolding equality for `distPolarization`. -/
theorem distPolarization_def (f : ℝ → EReal) {d N : ℕ} (ω : Fin N → UnitSphere d) :
    distPolarization f ω = ⨅ x : UnitSphere d, distPointPotential f ω x := by
  rfl

/-- Optimal polarization $\mathcal P_f(S^{d-1}, N) = \sup_{\omega_N} P_f(\omega_N, S^{d-1})$. -/
noncomputable def optimalDistPolarization (f : ℝ → EReal) (d N : ℕ) : EReal :=
  ⨆ ω : Fin N → UnitSphere d, distPolarization f ω

/-- Unfolding equality for `optimalDistPolarization`. -/
theorem optimalDistPolarization_def (f : ℝ → EReal) (d N : ℕ) :
    optimalDistPolarization f d N = ⨆ ω : Fin N → UnitSphere d, distPolarization f ω := by
  rfl

/-- Potential $p^g(\omega_N, x) = \sum_{i=1}^N g(\langle x, x_i \rangle)$ at $x \in S^{d-1}$. -/
noncomputable def pointPotential (g : ℝ → EReal) {d N : ℕ}
    (ω : Fin N → UnitSphere d) (x : UnitSphere d) : EReal :=
  ∑ i : Fin N, g ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ

/-- Unfolding equality for `pointPotential`. -/
theorem pointPotential_def (g : ℝ → EReal) {d N : ℕ}
    (ω : Fin N → UnitSphere d) (x : UnitSphere d) :
    pointPotential g ω x = ∑ i : Fin N, g ⟪(x : Euc d), (ω i : Euc d)⟫_ℝ := by
  rfl

/-- Dot-product polarization $P^g(\omega_N, S^{d-1}) = \inf_{x \in S^{d-1}} p^g(\omega_N, x)$. -/
noncomputable def configPolarization (g : ℝ → EReal) {d N : ℕ}
    (ω : Fin N → UnitSphere d) : EReal :=
  ⨅ x : UnitSphere d, pointPotential g ω x

/-- Unfolding equality for `configPolarization`. -/
theorem configPolarization_def (g : ℝ → EReal) {d N : ℕ} (ω : Fin N → UnitSphere d) :
    configPolarization g ω = ⨅ x : UnitSphere d, pointPotential g ω x := by
  rfl

/-- Optimal dot-product polarization $\sup_{\omega_N} P^g(\omega_N, S^{d-1})$. -/
noncomputable def optimalDotPolarization (g : ℝ → EReal) (d N : ℕ) : EReal :=
  ⨆ ω : Fin N → UnitSphere d, configPolarization g ω

/-- Unfolding equality for `optimalDotPolarization`. -/
theorem optimalDotPolarization_def (g : ℝ → EReal) (d N : ℕ) :
    optimalDotPolarization g d N = ⨆ ω : Fin N → UnitSphere d, configPolarization g ω := by
  rfl

/-- Equivalence $P^g(\omega_N, S^{d-1}) = P_f(\omega_N, S^{d-1})$ for $g(t) = f(2 - 2t)$
(`main.tex:166-170`). -/
theorem distPolarization_eq_configPolarization (f : ℝ → EReal) {d N : ℕ}
    (ω : Fin N → UnitSphere d) :
    distPolarization f ω = configPolarization (fun t ↦ f (2 - 2 * t)) ω := by
  simp only [distPolarization_def, configPolarization_def, distPointPotential_def,
    pointPotential_def]
  congr 1
  ext x
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dist_sq_eq_two_sub_two_inner]

/-- Equivalence of optimal polarization quantities (`main.tex:170`). -/
theorem optimalDistPolarization_eq_optimalDotPolarization (f : ℝ → EReal) (d N : ℕ) :
    optimalDistPolarization f d N = optimalDotPolarization (fun t ↦ f (2 - 2 * t)) d N := by
  simp only [optimalDistPolarization_def, optimalDotPolarization_def,
    distPolarization_eq_configPolarization]

end PolarizationDefs

section SimplexConeDefs

/-- Radial projection $r(x) = x / \|x\|$ on $\mathbb{R}^d \setminus \{0\}$ (`main.tex:200`). -/
noncomputable def radialProj {d : ℕ} (x : Euc d) : Euc d :=
  ‖x‖⁻¹ • x

/-- Unfolding equality for `radialProj`. -/
theorem radialProj_def {d : ℕ} (x : Euc d) : radialProj x = ‖x‖⁻¹ • x := by
  rfl

/-- For `x ≠ 0`, `radialProj x` has norm `1`. -/
theorem norm_radialProj_of_ne_zero {d : ℕ} {x : Euc d} (hx : x ≠ 0) : ‖radialProj x‖ = 1 := by
  rw [radialProj_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- The radial projection image $r(K) \subseteq S^{d-1}$ of the nonzero points of
$K \subseteq \mathbb{R}^d$. -/
def radialProjImage {d : ℕ} (K : Set (Euc d)) : Set (UnitSphere d) :=
  {u : UnitSphere d | ∃ x ∈ K, x ≠ 0 ∧ radialProj x = (u : Euc d)}

/-- Unfolding equality for `radialProjImage`. -/
theorem radialProjImage_def {d : ℕ} (K : Set (Euc d)) :
    radialProjImage K = {u : UnitSphere d | ∃ x ∈ K, x ≠ 0 ∧ radialProj x = (u : Euc d)} := by
  rfl

/-- Characterization of membership in `radialProjImage`. -/
@[simp, grind =]
theorem mem_radialProjImage_iff {d : ℕ} {K : Set (Euc d)} {u : UnitSphere d} :
    u ∈ radialProjImage K ↔ ∃ x ∈ K, x ≠ 0 ∧ radialProj x = (u : Euc d) := by
  rfl

/-- Positive ray cone $\{t y : t \ge 0, y \in S\}$ generated by $S \subseteq \mathbb{R}^d$
(`main.tex:364`). -/
def coneHull {d : ℕ} (S : Set (Euc d)) : Set (Euc d) :=
  {x : Euc d | ∃ (t : ℝ) (y : Euc d), 0 ≤ t ∧ y ∈ S ∧ x = t • y}

/-- Unfolding equality for `coneHull`. -/
theorem coneHull_def {d : ℕ} (S : Set (Euc d)) :
    coneHull S = {x : Euc d | ∃ (t : ℝ) (y : Euc d), 0 ≤ t ∧ y ∈ S ∧ x = t • y} := by
  rfl

/-- Characterization of membership in `coneHull`. -/
@[simp, grind =]
theorem mem_coneHull_iff {d : ℕ} {S : Set (Euc d)} {x : Euc d} :
    x ∈ coneHull S ↔ ∃ (t : ℝ) (y : Euc d), 0 ≤ t ∧ y ∈ S ∧ x = t • y := by
  rfl

/-- Intersection $\Omega(S) = \mathrm{cone}(S) \cap B^d$ with the closed unit ball
(`main.tex:364`). -/
noncomputable def coneBall {d : ℕ} (S : Set (Euc d)) : Set (Euc d) :=
  coneHull S ∩ Metric.closedBall 0 1

/-- Unfolding equality for `coneBall`. -/
theorem coneBall_def {d : ℕ} (S : Set (Euc d)) :
    coneBall S = coneHull S ∩ Metric.closedBall 0 1 := by
  rfl

/-- Characterization of membership in `coneBall`. -/
@[simp, grind =]
theorem mem_coneBall_iff {d : ℕ} {S : Set (Euc d)} {x : Euc d} :
    x ∈ coneBall S ↔ x ∈ coneHull S ∧ ‖x‖ ≤ 1 := by
  simp [coneBall, Metric.mem_closedBall, dist_zero_right]

/-- A $(d-1)$-simplex $Y$ in $\mathbb{R}^d$ is regular if all pairs of distinct vertices have
equal positive distance. -/
def IsRegularSimplex {d : ℕ} (Y : Affine.Simplex ℝ (Euc d) (d - 1)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ i j : Fin ((d - 1) + 1), i ≠ j → dist (Y.points i) (Y.points j) = c

/-- Unfolding equality for `IsRegularSimplex`. -/
theorem isRegularSimplex_def {d : ℕ} (Y : Affine.Simplex ℝ (Euc d) (d - 1)) :
    IsRegularSimplex Y =
      (∃ c : ℝ, 0 < c ∧ ∀ i j : Fin ((d - 1) + 1), i ≠ j → dist (Y.points i) (Y.points j) = c) := by
  rfl

/-- Characterization of `IsRegularSimplex`. -/
@[simp, grind =]
theorem isRegularSimplex_iff {d : ℕ} (Y : Affine.Simplex ℝ (Euc d) (d - 1)) :
    IsRegularSimplex Y ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i j : Fin ((d - 1) + 1), i ≠ j → dist (Y.points i) (Y.points j) = c := by
  rfl

end SimplexConeDefs

end Papers.arxiv_2210_12472
