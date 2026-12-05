module

public import PaperLib.Analysis.NormedSpace.WeakDualityMap
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Papers.arxiv_2202_12728.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Ambient Walk-Length Counterexample and Infinite-Product Parameter Obstruction

This module formalizes two concrete counterexample constructions accompanying the formalization of
Section 3 of Asrifa Sultana, *Weak convergence of the iterations for asymptotically
$G$-nonexpansive maps on Banach spaces with a graph* (`arXiv:2202.12728v1`):

1. **Ambient walk-length counterexample on the real Hilbert space $\mathbb{C}$**:
   We equip $\mathbb{C}$ with its canonical real Hilbert space structure (`UniformConvexSpace ℂ`,
   `NormedSpace.HasWeaklyContinuousDualityMap ℂ`), take $K$ to be the closed unit disk
   `walkCexSet = Metric.closedBall 0 1`, define the continuous, asymptotically regular outward
   spiral map `walkCexSpiral` on $\mathbb{C}$ by
   $$T(z) = \left(1 + \frac{1}{2}(1 - \|z\|)^2\right) e^{i(1 - \|z\|)} z,$$
   and construct the reflexive digraph `walkCexDigraph` adjoining to the diagonal the two-step
   exterior bridge $\frac{1}{2} \to 2 \to T(\frac{1}{2})$ passing through $2 \notin K$. Because
   every edge with both endpoints in $K$ lies on the diagonal, $T$ is asymptotically
   $G$-nonexpansive on $K$. At $L = 2$ and $x_0 = \frac{1}{2}$, $T(x_0) \in [x_0]_G^2$ via the
   exterior vertex $2 \notin K$, whereas $T^2(x_0) \notin [T(x_0)]_G^2$, so the universal orbit
   walk premise $\forall n \ge 1,\, T^n(x_0) \in [T^{n - 1}(x_0)]_G^2$ fails at $n = 2$ and
   the conditional weak-cluster-edge hypothesis holds vacuously. Meanwhile, the cumulative argument
   $\Theta_n = \sum_{k = 0}^{n - 1} (1 - \|T^k(x_0)\|)$ diverges to $+\infty$ with increments in
   $(0, \frac{1}{2}]$, preventing $\{T^n(x_0)\}_n$ from converging weakly in $\mathbb{C}$.

2. **Strict open-interval infinite-product obstruction**:
   We prove `not_exists_seq_Ioo_tendsto_prod_one`, showing that no sequence $b : \mathbb{N} \to
   \mathbb{R}$ can simultaneously satisfy $0 < b_n < 1$ for all $n \ge 2$ and
   $\lim_{N \to \infty} \prod_{n = 2}^N b_n = 1$.

## Main declarations

- `walkCexSet`, `walkCexSet_def`, `mem_walkCexSet_iff`, `walkCexSet_nonempty`,
  `isClosed_walkCexSet`, `convex_walkCexSet`, `isBounded_walkCexSet`
- `walkCexSpiral`, `walkCexSpiral_def`, `walkCexSpiral_zero`, `norm_walkCexSpiral`,
  `mapsTo_walkCexSpiral_walkCexSet`, `continuous_walkCexSpiral`,
  `continuousOn_walkCexSpiral_walkCexSet`, `fixedPointsOn_walkCexSpiral_nonempty`,
  `isAsymptoticallyRegularOn_walkCexSpiral`
- `walkCexStart`, `walkCexStart_def`, `norm_walkCexStart`, `walkCexStart_mem_walkCexSet`,
  `walkCexBridge`, `walkCexBridge_def`, `norm_walkCexBridge`, `walkCexBridge_notMem_walkCexSet`
- `walkCexDigraph`, `walkCexDigraph_def`, `walkCexDigraph_adj`, `isReflexive_walkCexDigraph`,
  `walkCexDigraph_adj_iff_eq_of_mem_walkCexSet`, `isAsymptoticallyGNonexpansiveOn_walkCexSpiral`,
  `walkCexSpiral_walkCexStart_mem_walkLengthSet_two`,
  `walkCexSpiral_walkCexStart_notMem_walkLengthSetOn_two`,
  `iterate_two_walkCexSpiral_notMem_walkLengthSet_two`,
  `not_forall_ge_one_iterate_mem_walkLengthSet_two`,
  `not_forall_succ_iterate_mem_walkLengthSet_two`,
  `walkCexSpiral_orbit_weakLimit_adj_of_forall_ge_one`,
  `walkCexSpiral_orbit_weakLimit_adj_of_forall_succ`
- `walkCexAngle`, `walkCexAngle_def`, `walkCexAngle_zero`, `walkCexAngle_succ`,
  `one_div_add_two_le_one_sub_norm_iterate_walkCexStart`, `tendsto_walkCexAngle_atTop`,
  `walkCexAngle_succ_sub_mem_Ioc`, `iterate_walkCexSpiral_walkCexStart_eq`,
  `not_exists_tendsto_toWeakSpace_iterate_walkCexSpiral`,
  `not_exists_fixedPoint_tendsto_toWeakSpace_iterate_walkCexSpiral`,
  `walkCexSpiral_counterexample`
- `not_exists_seq_Ioo_tendsto_prod_one`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2202.12728v1`).
- Section 3, Example 3.1 (lines 219–227): `not_exists_seq_Ioo_tendsto_prod_one`.
- Section 3, Theorem 3.2 (lines 322–335): `walkCexSet`, `walkCexSpiral`,
  `walkCexDigraph`, `walkCexSpiral_walkCexStart_mem_walkLengthSet_two`,
  `walkCexSpiral_walkCexStart_notMem_walkLengthSetOn_two`,
  `iterate_two_walkCexSpiral_notMem_walkLengthSet_two`,
  `not_exists_tendsto_toWeakSpace_iterate_walkCexSpiral`, `walkCexSpiral_counterexample`.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2202_12728

section SpiralDisk

/-- The closed unit disk `{z : ℂ | ‖z‖ ≤ 1}` serving as the nonempty, closed, convex, bounded
domain `K` in the ambient walk-length counterexample on `ℂ`. -/
noncomputable def walkCexSet : Set ℂ := Metric.closedBall (0 : ℂ) 1

/-- Definitional equality for `walkCexSet`. -/
theorem walkCexSet_def : walkCexSet = Metric.closedBall (0 : ℂ) 1 := rfl

@[simp, grind =]
theorem mem_walkCexSet_iff {z : ℂ} : z ∈ walkCexSet ↔ ‖z‖ ≤ 1 := by simp [walkCexSet_def]

/-- The closed unit disk `walkCexSet` is nonempty. -/
theorem walkCexSet_nonempty : walkCexSet.Nonempty := ⟨0, by simp⟩

/-- The closed unit disk `walkCexSet` is closed in `ℂ`. -/
theorem isClosed_walkCexSet : IsClosed walkCexSet := Metric.isClosed_closedBall

/-- The closed unit disk `walkCexSet` is convex over `ℝ`. -/
theorem convex_walkCexSet : Convex ℝ walkCexSet := convex_closedBall (0 : ℂ) 1

/-- The closed unit disk `walkCexSet` is metrically bounded. -/
theorem isBounded_walkCexSet : Bornology.IsBounded walkCexSet := Metric.isBounded_closedBall

/-- Outward spiral self-map on `ℂ` given by
`z ↦ (1 + (1 / 2) * (1 - ‖z‖)^2) * exp ((1 - ‖z‖) * I) * z`. -/
noncomputable def walkCexSpiral (z : ℂ) : ℂ :=
  ((1 + (1 / 2 : ℝ) * (1 - ‖z‖) ^ 2 : ℝ) : ℂ) *
    Complex.exp (((1 - ‖z‖ : ℝ) : ℂ) * Complex.I) * z

/-- Definitional formula for `walkCexSpiral`. -/
theorem walkCexSpiral_def (z : ℂ) :
    walkCexSpiral z =
      ((1 + (1 / 2 : ℝ) * (1 - ‖z‖) ^ 2 : ℝ) : ℂ) *
        Complex.exp (((1 - ‖z‖ : ℝ) : ℂ) * Complex.I) * z := rfl

@[simp, grind =]
theorem walkCexSpiral_zero : walkCexSpiral 0 = 0 := by simp [walkCexSpiral_def]

@[simp, grind =]
theorem norm_walkCexSpiral (z : ℂ) :
    ‖walkCexSpiral z‖ = (1 + (1 / 2 : ℝ) * (1 - ‖z‖) ^ 2) * ‖z‖ := by
  have hpos : 0 ≤ 1 + (1 / 2 : ℝ) * (1 - ‖z‖) ^ 2 := by positivity
  rw [walkCexSpiral_def, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Initial point `1 / 2 ∈ walkCexSet` for the outward spiral orbit. -/
noncomputable def walkCexStart : ℂ := (1 / 2 : ℂ)

/-- Definitional equality for `walkCexStart`. -/
theorem walkCexStart_def : walkCexStart = (1 / 2 : ℂ) := rfl

@[simp, grind =]
theorem norm_walkCexStart : ‖walkCexStart‖ = 1 / 2 := by rw [walkCexStart_def]; norm_num

/-- The starting point `walkCexStart = 1 / 2` belongs to `walkCexSet`. -/
theorem walkCexStart_mem_walkCexSet : walkCexStart ∈ walkCexSet := by
  rw [mem_walkCexSet_iff, norm_walkCexStart]; norm_num

/-- Exterior bridge vertex `2 ∉ walkCexSet` used to join `walkCexStart` to
`walkCexSpiral walkCexStart` by a directed walk of length `2` in `ℂ`. -/
def walkCexBridge : ℂ := (2 : ℂ)

/-- Definitional equality for `walkCexBridge`. -/
theorem walkCexBridge_def : walkCexBridge = (2 : ℂ) := rfl

@[simp, grind =]
theorem norm_walkCexBridge : ‖walkCexBridge‖ = 2 := by rw [walkCexBridge_def]; norm_num

/-- The exterior bridge vertex `walkCexBridge = 2` lies outside `walkCexSet`. -/
theorem walkCexBridge_notMem_walkCexSet : walkCexBridge ∉ walkCexSet := by
  rw [mem_walkCexSet_iff, norm_walkCexBridge]; norm_num

/-- The spiral map `walkCexSpiral` maps the closed unit disk `walkCexSet` into itself. -/
theorem mapsTo_walkCexSpiral_walkCexSet : Set.MapsTo walkCexSpiral walkCexSet walkCexSet := by
  intro z hz
  rw [mem_walkCexSet_iff] at hz ⊢
  rw [norm_walkCexSpiral]
  have hid : 1 - (1 + (1 / 2 : ℝ) * (1 - ‖z‖) ^ 2) * ‖z‖ =
      (1 - ‖z‖) * (7 / 8 + (1 / 2 : ℝ) * (‖z‖ - 1 / 2) ^ 2) := by ring
  have hnonneg : 0 ≤ (1 - ‖z‖) * (7 / 8 + (1 / 2 : ℝ) * (‖z‖ - 1 / 2) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hz) (by positivity)
  linarith

/-- The spiral map `walkCexSpiral` is continuous on all of `ℂ`. -/
theorem continuous_walkCexSpiral : Continuous walkCexSpiral := by
  have h1 : Continuous (fun z : ℂ ↦ ((1 + (1 / 2 : ℝ) * (1 - ‖z‖) ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_const.mul ((continuous_const.sub continuous_norm).pow 2)))
  have h2 : Continuous (fun z : ℂ ↦ Complex.exp (((1 - ‖z‖ : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_norm)).mul continuous_const)
  exact (h1.mul h2).mul continuous_id

/-- The spiral map `walkCexSpiral` is continuous on `walkCexSet`. -/
theorem continuousOn_walkCexSpiral_walkCexSet : ContinuousOn walkCexSpiral walkCexSet :=
  continuous_walkCexSpiral.continuousOn

/-- The fixed-point set of `walkCexSpiral` in `walkCexSet` is nonempty (containing `0` as well as
the unit circle). -/
theorem fixedPointsOn_walkCexSpiral_nonempty :
    (fixedPointsOn walkCexSet walkCexSpiral).Nonempty := ⟨0, by simp [Function.IsFixedPt]⟩

private lemma tendsto_norm_iterate_walkCexSpiral_one {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ∈ walkCexSet) :
    Tendsto (fun n ↦ ‖walkCexSpiral^[n] z‖) atTop (𝓝 1) := by
  let r : ℕ → ℝ := fun n ↦ ‖walkCexSpiral^[n] z‖
  have hr_succ (n : ℕ) : r (n + 1) = (1 + (1 / 2 : ℝ) * (1 - r n) ^ 2) * r n := by
    simp only [r, Function.iterate_succ_apply', norm_walkCexSpiral]
  have hr_le_one (n : ℕ) : r n ≤ 1 :=
    mem_walkCexSet_iff.mp (mapsTo_walkCexSpiral_walkCexSet.iterate n hz1)
  have hr_mono : Monotone r := monotone_nat_of_le_succ fun n ↦ by
    rw [hr_succ]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [sq_nonneg (1 - r n)])
  have hr_bdd : BddAbove (range r) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hr_le_one n⟩
  have hlim : Tendsto r atTop (𝓝 (⨆ n, r n)) := tendsto_atTop_ciSup hr_mono hr_bdd
  let L : ℝ := ⨆ n, r n
  have hL_pos : 0 < L := lt_of_lt_of_le (norm_pos_iff.mpr hz0) (le_ciSup hr_bdd 0)
  have hlim_rhs : Tendsto (fun n ↦ (1 + (1 / 2 : ℝ) * (1 - r n) ^ 2) * r n) atTop
      (𝓝 ((1 + (1 / 2 : ℝ) * (1 - L) ^ 2) * L)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hlim).pow 2))).mul hlim
  have heq : L = (1 + (1 / 2 : ℝ) * (1 - L) ^ 2) * L :=
    tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hlim)
      (by simpa only [hr_succ] using hlim_rhs)
  have hL1 : L = 1 := by
    have hsq : (1 - L) ^ 2 = 0 := by nlinarith
    nlinarith [sq_eq_zero_iff.mp hsq]
  change Tendsto r atTop (𝓝 1); rwa [← hL1]

/-- The spiral map `walkCexSpiral` is asymptotically regular on the closed unit disk
`walkCexSet`: for every `z ∈ walkCexSet`, `‖walkCexSpiral^[n + 1] z - walkCexSpiral^[n] z‖ → 0`
as `n → ∞`. -/
theorem isAsymptoticallyRegularOn_walkCexSpiral :
    IsAsymptoticallyRegularOn walkCexSet walkCexSpiral := by
  rw [isAsymptoticallyRegularOn_iff]
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    simp [Function.iterate_fixed walkCexSpiral_zero]
  · let g : ℝ → ℂ := fun u ↦
      ((1 + (1 / 2 : ℝ) * u ^ 2 : ℝ) : ℂ) * Complex.exp ((u : ℂ) * Complex.I) - 1
    have hg_cont : Continuous (fun u : ℝ ↦ ‖g u‖) :=
      continuous_norm.comp (((Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).sub
        continuous_const)
    have hu : Tendsto (fun n ↦ 1 - ‖walkCexSpiral^[n] z‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_norm_iterate_walkCexSpiral_one hz0 hz)
    have hgn : Tendsto (fun n ↦ ‖g (1 - ‖walkCexSpiral^[n] z‖)‖) atTop (𝓝 0) :=
      (hg_cont.tendsto' 0 0 (by simp [g])).comp hu
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgn
    have hstep : walkCexSpiral^[n + 1] z - walkCexSpiral^[n] z =
        g (1 - ‖walkCexSpiral^[n] z‖) * walkCexSpiral^[n] z := by
      rw [Function.iterate_succ_apply', walkCexSpiral_def]; dsimp only [g]; ring
    rw [hstep, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (mem_walkCexSet_iff.mp (mapsTo_walkCexSpiral_walkCexSet.iterate n hz))

end SpiralDisk

section ExteriorBridgeDigraph

/-- Reflexive digraph on `ℂ` whose edges consist of the diagonal together with the two directed
bridge arcs `walkCexStart → walkCexBridge` and `walkCexBridge → walkCexSpiral walkCexStart`
through the exterior vertex `walkCexBridge = 2 ∉ walkCexSet`. -/
noncomputable def walkCexDigraph : Digraph ℂ where
  Adj x y :=
    x = y ∨ (x = walkCexStart ∧ y = walkCexBridge) ∨
      (x = walkCexBridge ∧ y = walkCexSpiral walkCexStart)

/-- Definitional equality for `walkCexDigraph`. -/
theorem walkCexDigraph_def :
    walkCexDigraph =
      ⟨fun x y ↦ x = y ∨ (x = walkCexStart ∧ y = walkCexBridge) ∨
        (x = walkCexBridge ∧ y = walkCexSpiral walkCexStart)⟩ := rfl

@[simp, grind =]
theorem walkCexDigraph_adj {x y : ℂ} :
    walkCexDigraph.Adj x y ↔
      x = y ∨ (x = walkCexStart ∧ y = walkCexBridge) ∨
        (x = walkCexBridge ∧ y = walkCexSpiral walkCexStart) := .rfl

/-- Every vertex of `ℂ` has a self-loop in `walkCexDigraph`. -/
@[simp]
theorem isReflexive_walkCexDigraph : walkCexDigraph.IsReflexive := fun _ ↦ .inl rfl

/-- Restricted to points of `walkCexSet`, adjacency in `walkCexDigraph` reduces to equality
because `walkCexBridge ∉ walkCexSet`. -/
theorem walkCexDigraph_adj_iff_eq_of_mem_walkCexSet {x y : ℂ} (hx : x ∈ walkCexSet)
    (hy : y ∈ walkCexSet) : walkCexDigraph.Adj x y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ .inl h⟩
  rcases h with h | ⟨_, rfl⟩ | ⟨rfl, _⟩
  · exact h
  · exact False.elim (walkCexBridge_notMem_walkCexSet hy)
  · exact False.elim (walkCexBridge_notMem_walkCexSet hx)

/-- Because every edge of `walkCexDigraph` inside `walkCexSet` lies on the diagonal,
`walkCexSpiral` is asymptotically `walkCexDigraph`-nonexpansive on `walkCexSet` with constant
modulus `1`. -/
theorem isAsymptoticallyGNonexpansiveOn_walkCexSpiral :
    IsAsymptoticallyGNonexpansiveOn walkCexDigraph walkCexSet walkCexSpiral := by
  rw [isAsymptoticallyGNonexpansiveOn_iff]
  refine ⟨fun x hx y hy hxy ↦ ?_, ⟨fun _ ↦ 1, tendsto_const_nhds, fun n _ x hx y hy hxy ↦ ?_⟩⟩
  · obtain rfl := (walkCexDigraph_adj_iff_eq_of_mem_walkCexSet hx hy).mp hxy
    exact isReflexive_walkCexDigraph _
  · obtain rfl := (walkCexDigraph_adj_iff_eq_of_mem_walkCexSet hx hy).mp hxy; simp

/-- In the ambient digraph `walkCexDigraph`, `walkCexSpiral walkCexStart` is reachable from
`walkCexStart` by a directed walk of length `2` passing through `walkCexBridge = 2`. -/
theorem walkCexSpiral_walkCexStart_mem_walkLengthSet_two :
    walkCexSpiral walkCexStart ∈ Digraph.walkLengthSet walkCexDigraph 2 walkCexStart := by
  rw [Digraph.mem_walkLengthSet_iff_exists_fin]
  refine ⟨fun i : Fin 3 ↦
      if i.1 = 0 then walkCexStart else if i.1 = 1 then walkCexBridge
      else walkCexSpiral walkCexStart,
    rfl, rfl, fun i ↦ ?_⟩
  rcases i with ⟨_ | _ | i, hi⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)
  · omega

private lemma norm_walkCexSpiral_walkCexStart : ‖walkCexSpiral walkCexStart‖ = 9 / 16 := by
  rw [norm_walkCexSpiral, norm_walkCexStart]; norm_num

private lemma walkCexSpiral_walkCexStart_ne_walkCexStart :
    walkCexSpiral walkCexStart ≠ walkCexStart := by
  intro h; have hn := congrArg norm h
  rw [norm_walkCexSpiral_walkCexStart, norm_walkCexStart] at hn; norm_num at hn

private lemma walkCexSpiral_walkCexStart_ne_walkCexBridge :
    walkCexSpiral walkCexStart ≠ walkCexBridge := by
  intro h; have hn := congrArg norm h
  rw [norm_walkCexSpiral_walkCexStart, norm_walkCexBridge] at hn; norm_num at hn

/-- When intermediate walk vertices are required to stay inside `walkCexSet`,
`walkCexSpiral walkCexStart` is **not** reachable from `walkCexStart` by a walk of length `2`. -/
theorem walkCexSpiral_walkCexStart_notMem_walkLengthSetOn_two :
    walkCexSpiral walkCexStart ∉
      Digraph.walkLengthSetOn walkCexDigraph walkCexSet 2 walkCexStart := by
  rw [Digraph.mem_walkLengthSetOn_iff]
  rintro ⟨p, hp0, hp2, hpK, hp⟩
  have h01 : p 0 = p 1 :=
    (walkCexDigraph_adj_iff_eq_of_mem_walkCexSet (hpK 0) (hpK 1)).mp (hp 0)
  have h12 : p 1 = p 2 :=
    (walkCexDigraph_adj_iff_eq_of_mem_walkCexSet (hpK 1) (hpK 2)).mp (hp 1)
  exact walkCexSpiral_walkCexStart_ne_walkCexStart
    (hp2.symm.trans (h12.symm.trans (h01.symm.trans hp0)))

/-- The second iterate `walkCexSpiral^[2] walkCexStart` does **not** belong to
`Digraph.walkLengthSet walkCexDigraph 2 (walkCexSpiral walkCexStart)`, showing that ambient
length-`2` reachability is not preserved along the orbit. -/
theorem iterate_two_walkCexSpiral_notMem_walkLengthSet_two :
    walkCexSpiral^[2] walkCexStart ∉
      Digraph.walkLengthSet walkCexDigraph 2 (walkCexSpiral walkCexStart) := by
  rw [Digraph.mem_walkLengthSet_iff_exists_fin]
  rintro ⟨p, hp0, hp2, hp⟩
  have hadj_x1 {w : ℂ} (hw : walkCexDigraph.Adj (walkCexSpiral walkCexStart) w) :
      w = walkCexSpiral walkCexStart := by
    rcases hw with hw | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hw.symm
    · exact False.elim (walkCexSpiral_walkCexStart_ne_walkCexStart h1)
    · exact False.elim (walkCexSpiral_walkCexStart_ne_walkCexBridge h1)
  have hp1 : p 1 = walkCexSpiral walkCexStart := by
    have h0 := hp 0; rw [Fin.castSucc_zero, hp0] at h0; exact hadj_x1 h0
  have hp2_eq : p (Fin.last 2) = walkCexSpiral walkCexStart := by
    have h1 : walkCexDigraph.Adj (p 1) (p (Fin.last 2)) := hp 1
    rw [hp1] at h1; exact hadj_x1 h1
  have hn := congrArg norm (hp2.symm.trans hp2_eq)
  rw [Function.iterate_succ_apply', Function.iterate_one, norm_walkCexSpiral,
    norm_walkCexSpiral_walkCexStart] at hn
  norm_num at hn

/-- The universal orbit walk premise
`∀ n ≥ 1, T^[n] x₀ ∈ Digraph.walkLengthSet G 2 (T^[n - 1] x₀)` fails at `n = 2` for
`(walkCexDigraph, walkCexSpiral, walkCexStart)`. -/
theorem not_forall_ge_one_iterate_mem_walkLengthSet_two :
    ¬ ∀ n ≥ 1, walkCexSpiral^[n] walkCexStart ∈
        Digraph.walkLengthSet walkCexDigraph 2 (walkCexSpiral^[n - 1] walkCexStart) :=
  fun h ↦ iterate_two_walkCexSpiral_notMem_walkLengthSet_two (h 2 (by omega))

/-- The shifted universal orbit walk premise
`∀ n : ℕ, T^[n + 1] x₀ ∈ Digraph.walkLengthSet G 2 (T^[n] x₀)` fails at `n = 1` for
`(walkCexDigraph, walkCexSpiral, walkCexStart)`. -/
theorem not_forall_succ_iterate_mem_walkLengthSet_two :
    ¬ ∀ n : ℕ, walkCexSpiral^[n + 1] walkCexStart ∈
        Digraph.walkLengthSet walkCexDigraph 2 (walkCexSpiral^[n] walkCexStart) :=
  fun h ↦ iterate_two_walkCexSpiral_notMem_walkLengthSet_two (h 1)

/-- Because the premise `∀ n ≥ 1, T^[n] x₀ ∈ Digraph.walkLengthSet G 2 (T^[n - 1] x₀)` is false,
the conditional weak-subsequence edge implication holds on the orbit of `walkCexStart`. -/
theorem walkCexSpiral_orbit_weakLimit_adj_of_forall_ge_one
    (horbit : ∀ n ≥ 1, walkCexSpiral^[n] walkCexStart ∈
      Digraph.walkLengthSet walkCexDigraph 2 (walkCexSpiral^[n - 1] walkCexStart)) :
    ∀ (φ : ℕ → ℕ) (y : ℂ),
      Tendsto (fun k ↦ toWeakSpace ℝ ℂ (walkCexSpiral^[φ k] walkCexStart))
        atTop (𝓝 (toWeakSpace ℝ ℂ y)) →
      ∀ k, walkCexDigraph.Adj (walkCexSpiral^[φ k] walkCexStart) y :=
  False.elim (not_forall_ge_one_iterate_mem_walkLengthSet_two horbit)

/-- Because the premise `∀ n : ℕ, T^[n + 1] x₀ ∈ Digraph.walkLengthSet G 2 (T^[n] x₀)` is false,
the shifted conditional weak-subsequence edge implication holds on the orbit of `walkCexStart`. -/
theorem walkCexSpiral_orbit_weakLimit_adj_of_forall_succ
    (horbit : ∀ n : ℕ, walkCexSpiral^[n + 1] walkCexStart ∈
      Digraph.walkLengthSet walkCexDigraph 2 (walkCexSpiral^[n] walkCexStart)) :
    ∀ (φ : ℕ → ℕ) (y : ℂ),
      Tendsto (fun k ↦ toWeakSpace ℝ ℂ (walkCexSpiral^[φ k] walkCexStart))
        atTop (𝓝 (toWeakSpace ℝ ℂ y)) →
      ∀ k, walkCexDigraph.Adj (walkCexSpiral^[φ k] walkCexStart) y :=
  False.elim (not_forall_succ_iterate_mem_walkLengthSet_two horbit)

end ExteriorBridgeDigraph

section HarmonicSpiralDivergence

/-- Cumulative angular rotation `∑ k ∈ Finset.range n, (1 - ‖walkCexSpiral^[k] walkCexStart‖)`
accumulated after `n` steps of `walkCexSpiral` from `walkCexStart`. -/
noncomputable def walkCexAngle (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (1 - ‖walkCexSpiral^[k] walkCexStart‖)

/-- Definitional formula for `walkCexAngle`. -/
theorem walkCexAngle_def (n : ℕ) :
    walkCexAngle n = ∑ k ∈ Finset.range n, (1 - ‖walkCexSpiral^[k] walkCexStart‖) := rfl

@[simp, grind =]
theorem walkCexAngle_zero : walkCexAngle 0 = 0 := by simp [walkCexAngle_def]

@[simp, grind =]
theorem walkCexAngle_succ (n : ℕ) :
    walkCexAngle (n + 1) = walkCexAngle n + (1 - ‖walkCexSpiral^[n] walkCexStart‖) := by
  rw [walkCexAngle_def, walkCexAngle_def, Finset.sum_range_succ]

private lemma one_sub_norm_iterate_walkCexStart_mem_Ioc (k : ℕ) :
    1 - ‖walkCexSpiral^[k] walkCexStart‖ ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, norm_walkCexStart]; constructor <;> norm_num
  | succ k ih =>
    rcases ih with ⟨hpos, hle⟩
    rw [Function.iterate_succ_apply', norm_walkCexSpiral]
    set u : ℝ := 1 - ‖walkCexSpiral^[k] walkCexStart‖
    have hrec : 1 - (1 + (1 / 2 : ℝ) * u ^ 2) * ‖walkCexSpiral^[k] walkCexStart‖ =
        u - (1 / 2 : ℝ) * u ^ 2 * (1 - u) := by
      have hr : ‖walkCexSpiral^[k] walkCexStart‖ = 1 - u := by simp [u]
      rw [hr]; ring
    rw [hrec]; constructor <;> nlinarith [sq_pos_of_pos hpos]

/-- Harmonic lower bound on the radial defect along the spiral orbit: for every `k : ℕ`,
`1 / (k + 2) ≤ 1 - ‖walkCexSpiral^[k] walkCexStart‖`. -/
theorem one_div_add_two_le_one_sub_norm_iterate_walkCexStart (k : ℕ) :
    1 / ((k : ℝ) + 2) ≤ 1 - ‖walkCexSpiral^[k] walkCexStart‖ := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, norm_walkCexStart]; norm_num
  | succ k ih =>
    obtain ⟨_, hle⟩ := one_sub_norm_iterate_walkCexStart_mem_Ioc k
    rw [Function.iterate_succ_apply', norm_walkCexSpiral]
    set u : ℝ := 1 - ‖walkCexSpiral^[k] walkCexStart‖
    have hrec : 1 - (1 + (1 / 2 : ℝ) * u ^ 2) * ‖walkCexSpiral^[k] walkCexStart‖ =
        u - (1 / 2 : ℝ) * u ^ 2 * (1 - u) := by
      have hr : ‖walkCexSpiral^[k] walkCexStart‖ = 1 - u := by simp [u]
      rw [hr]; ring
    rw [hrec]
    let m : ℝ := (k : ℝ) + 2
    have hm2 : (2 : ℝ) ≤ m := by dsimp only [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hm_pos : 0 < m := by linarith
    have ha_le : 1 / m ≤ (1 / 2 : ℝ) := by rw [div_le_div_iff₀ hm_pos two_pos]; linarith
    have hstep1 : 1 / m - (1 / 2 : ℝ) * (1 / m) ^ 2 ≤ u - (1 / 2 : ℝ) * u ^ 2 := by
      have hdiff : (u - (1 / 2 : ℝ) * u ^ 2) - (1 / m - (1 / 2 : ℝ) * (1 / m) ^ 2) =
          (u - 1 / m) * (1 - (u + 1 / m) / 2) := by ring
      linarith [mul_nonneg (sub_nonneg.mpr ih) (by linarith : 0 ≤ 1 - (u + 1 / m) / 2)]
    have hstep2 : u - (1 / 2 : ℝ) * u ^ 2 ≤ u - (1 / 2 : ℝ) * u ^ 2 * (1 - u) := by
      nlinarith [sq_nonneg u]
    have hstep0 : 1 / (((k + 1 : ℕ) : ℝ) + 2) ≤ 1 / m - (1 / 2 : ℝ) * (1 / m) ^ 2 := by
      have hcast : ((k + 1 : ℕ) : ℝ) + 2 = m + 1 := by dsimp only [m]; push_cast; ring
      rw [hcast]
      have hident : (1 / m - (1 / 2 : ℝ) * (1 / m) ^ 2) - 1 / (m + 1) =
          (m - 1) / (2 * m ^ 2 * (m + 1)) := by field_simp; ring
      linarith [div_nonneg (by linarith : 0 ≤ m - 1) (by positivity : 0 ≤ 2 * m ^ 2 * (m + 1))]
    linarith

/-- Each angular step `walkCexAngle (n + 1) - walkCexAngle n` belongs to `(0, 1 / 2]`. -/
theorem walkCexAngle_succ_sub_mem_Ioc (n : ℕ) :
    walkCexAngle (n + 1) - walkCexAngle n ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
  simpa only [walkCexAngle_succ, add_sub_cancel_left] using
    one_sub_norm_iterate_walkCexStart_mem_Ioc n

/-- The cumulative rotation `walkCexAngle n` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_walkCexAngle_atTop : Tendsto walkCexAngle atTop atTop := by
  have hlog_le (n : ℕ) : Real.log ((n : ℝ) + 2) - Real.log 2 ≤ walkCexAngle n := by
    have htel : ∑ k ∈ Finset.range n, (Real.log (((k + 1 : ℕ) : ℝ) + 2) - Real.log ((k : ℝ) + 2)) =
        Real.log ((n : ℝ) + 2) - Real.log 2 := by
      simpa using Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 2)) n
    rw [← htel, walkCexAngle_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 2 := by positivity
    have hlog : Real.log (((k + 1 : ℕ) : ℝ) + 2) - Real.log ((k : ℝ) + 2) ≤
        1 / ((k : ℝ) + 2) := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)).trans_eq ?_
      push_cast; field_simp; ring
    exact hlog.trans (one_div_add_two_le_one_sub_norm_iterate_walkCexStart k)
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) - Real.log 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono hlog_le hlog_atTop

/-- Polar representation of the spiral iterates starting from `walkCexStart`:
`walkCexSpiral^[n] walkCexStart = ‖walkCexSpiral^[n] walkCexStart‖ * exp (walkCexAngle n * I)`. -/
theorem iterate_walkCexSpiral_walkCexStart_eq (n : ℕ) :
    walkCexSpiral^[n] walkCexStart =
      (‖walkCexSpiral^[n] walkCexStart‖ : ℂ) * Complex.exp ((walkCexAngle n : ℂ) * Complex.I) := by
  induction n with
  | zero => simp [walkCexStart_def]
  | succ n ih =>
    rw [Function.iterate_succ_apply', norm_walkCexSpiral, walkCexAngle_succ, walkCexSpiral_def]
    nth_rw 3 [ih]
    have hexp :
        Complex.exp
            (((walkCexAngle n + (1 - ‖walkCexSpiral^[n] walkCexStart‖) : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((walkCexAngle n : ℂ) * Complex.I) *
            Complex.exp (((1 - ‖walkCexSpiral^[n] walkCexStart‖ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hexp]; push_cast; ring

private lemma exists_ge_and_mem_Ioc_of_tendsto_atTop {Θ : ℕ → ℝ}
    (hΘ : Tendsto Θ atTop atTop) (hstep : ∀ n, Θ (n + 1) - Θ n ≤ 1 / 2)
    (N : ℕ) {T : ℝ} (hT : Θ N ≤ T) :
    ∃ n ≥ N, T - 1 / 2 < Θ n ∧ Θ n ≤ T := by
  classical
  have hex : ∃ m, N ≤ m ∧ T < Θ m :=
    ((eventually_ge_atTop N).and (hΘ.eventually_gt_atTop T)).exists
  let m : ℕ := Nat.find hex
  obtain ⟨hmN, hmT⟩ : N ≤ m ∧ T < Θ m := Nat.find_spec hex
  have hm_gt : N < m := lt_of_le_of_ne hmN fun hEq ↦ by linarith [hEq ▸ hmT]
  let n : ℕ := m - 1
  have hmn : n + 1 = m := Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le N) hm_gt)
  have hnN : N ≤ n := Nat.le_sub_one_of_lt hm_gt
  have hn_le : Θ n ≤ T := not_lt.mp fun hlt ↦ Nat.find_min hex (by omega : n < m) ⟨hnN, hlt⟩
  exact ⟨n, hnN, by have hst := hstep n; rw [hmn] at hst; linarith, hn_le⟩

private lemma exists_ge_half_lt_cos_walkCexAngle (N : ℕ) :
    ∃ n ≥ N, (1 / 2 : ℝ) < Real.cos (walkCexAngle n) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (walkCexAngle N / (2 * Real.pi))
  have hT : walkCexAngle N ≤ 2 * Real.pi * (k : ℝ) := by
    linarith [(div_lt_iff₀ h2pi_pos).mp hk]
  obtain ⟨n, hnN, hn_gt, hn_le⟩ :=
    exists_ge_and_mem_Ioc_of_tendsto_atTop tendsto_walkCexAngle_atTop
      (fun m ↦ (walkCexAngle_succ_sub_mem_Ioc m).2) N hT
  refine ⟨n, hnN, ?_⟩
  let δ : ℝ := 2 * Real.pi * (k : ℝ) - walkCexAngle n
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr hn_le
  have hδ_lt : δ < Real.pi / 3 := by dsimp only [δ]; linarith [Real.pi_gt_three]
  have hcos_eq : Real.cos (walkCexAngle n) = Real.cos δ := by
    have hθ : walkCexAngle n = -δ + (k : ℤ) * (2 * Real.pi) := by
      dsimp only [δ]; push_cast; ring
    rw [hθ, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  rw [hcos_eq, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos ⟨hδ0, by linarith [Real.pi_gt_three]⟩
    ⟨by positivity, by linarith [Real.pi_gt_three]⟩ hδ_lt

private lemma exists_ge_cos_walkCexAngle_lt_neg_half (N : ℕ) :
    ∃ n ≥ N, Real.cos (walkCexAngle n) < -(1 / 2 : ℝ) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (walkCexAngle N / (2 * Real.pi))
  have hT : walkCexAngle N ≤ (2 * (k : ℝ) + 1) * Real.pi := by
    linarith [(div_lt_iff₀ h2pi_pos).mp hk, Real.pi_gt_three]
  obtain ⟨n, hnN, hn_gt, hn_le⟩ :=
    exists_ge_and_mem_Ioc_of_tendsto_atTop tendsto_walkCexAngle_atTop
      (fun m ↦ (walkCexAngle_succ_sub_mem_Ioc m).2) N hT
  refine ⟨n, hnN, ?_⟩
  let δ : ℝ := (2 * (k : ℝ) + 1) * Real.pi - walkCexAngle n
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr hn_le
  have hδ_lt : δ < Real.pi / 3 := by dsimp only [δ]; linarith [Real.pi_gt_three]
  have hcos_eq : Real.cos (walkCexAngle n) = -Real.cos δ := by
    have hθ : walkCexAngle n = (Real.pi - δ) + (k : ℤ) * (2 * Real.pi) := by
      dsimp only [δ]; push_cast; ring
    rw [hθ, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
  have hgt : (1 / 2 : ℝ) < Real.cos δ := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨hδ0, by linarith [Real.pi_gt_three]⟩
      ⟨by positivity, by linarith [Real.pi_gt_three]⟩ hδ_lt
  linarith

/-- The Picard orbit `walkCexSpiral^[n] walkCexStart` does **not** converge weakly in `ℂ` to any
point `x_star : ℂ`. -/
theorem not_exists_tendsto_toWeakSpace_iterate_walkCexSpiral :
    ¬ ∃ x_star : ℂ,
        Tendsto (fun n ↦ toWeakSpace ℝ ℂ (walkCexSpiral^[n] walkCexStart))
          atTop (𝓝 (toWeakSpace ℝ ℂ x_star)) := by
  rintro ⟨x_star, hw⟩
  have hre : Tendsto (fun n ↦ Complex.reCLM (walkCexSpiral^[n] walkCexStart))
      atTop (𝓝 (Complex.reCLM x_star)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw Complex.reCLM
  have hre_eq (n : ℕ) :
      Complex.reCLM (walkCexSpiral^[n] walkCexStart) =
        ‖walkCexSpiral^[n] walkCexStart‖ * Real.cos (walkCexAngle n) := by
    rw [Complex.reCLM_apply]
    nth_rw 1 [iterate_walkCexSpiral_walkCexStart_eq]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero]
  simp_rw [hre_eq] at hre
  have hstart_ne : walkCexStart ≠ 0 := by
    intro h0; have hn := congrArg norm h0
    rw [norm_walkCexStart, norm_zero] at hn; norm_num at hn
  have hr_lim : Tendsto (fun n ↦ ‖walkCexSpiral^[n] walkCexStart‖) atTop (𝓝 1) :=
    tendsto_norm_iterate_walkCexSpiral_one hstart_ne walkCexStart_mem_walkCexSet
  have hcos : Tendsto (fun n ↦ Real.cos (walkCexAngle n)) atTop (𝓝 (Complex.reCLM x_star)) := by
    have hdiv := hre.div hr_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hr_lim.eventually_ne one_ne_zero] with n hn
    exact mul_div_cancel_left₀ _ hn
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hcos (1 / 2) (by norm_num)
  obtain ⟨n₁, hn₁N, hn₁⟩ := exists_ge_half_lt_cos_walkCexAngle N
  obtain ⟨n₂, hn₂N, hn₂⟩ := exists_ge_cos_walkCexAngle_lt_neg_half N
  have hb₁ := abs_lt.mp (Real.dist_eq _ _ ▸ hN n₁ hn₁N)
  have hb₂ := abs_lt.mp (Real.dist_eq _ _ ▸ hN n₂ hn₂N)
  linarith

/-- Consequently, `walkCexSpiral^[n] walkCexStart` does **not** converge weakly to any fixed point
of `walkCexSpiral` in `walkCexSet`. -/
theorem not_exists_fixedPoint_tendsto_toWeakSpace_iterate_walkCexSpiral :
    ¬ ∃ x_star ∈ fixedPointsOn walkCexSet walkCexSpiral,
        Tendsto (fun n ↦ toWeakSpace ℝ ℂ (walkCexSpiral^[n] walkCexStart))
          atTop (𝓝 (toWeakSpace ℝ ℂ x_star)) :=
  fun ⟨x_star, _, hw⟩ ↦ not_exists_tendsto_toWeakSpace_iterate_walkCexSpiral ⟨x_star, hw⟩

/-- Comprehensive counterexample on the uniformly convex real Banach space `ℂ` (admitting a weakly
continuous duality mapping): the tuple `(ℂ, walkCexDigraph, walkCexSet, walkCexSpiral, 2,
walkCexStart)` satisfies reflexivity of `walkCexDigraph`, nonemptiness, closedness, convexity,
boundedness, and `walkCexSpiral`-invariance of `walkCexSet`, asymptotic
`walkCexDigraph`-nonexpansiveness, continuity, and asymptotic regularity of `walkCexSpiral`,
ambient length-`2` reachability `walkCexSpiral walkCexStart ∈ walkCexDigraph.walkLengthSet 2
walkCexStart`, and the conditional orbit weak-limit edge property (under both `n ≥ 1` and `n + 1`
indexings), yet `{walkCexSpiral^[n] walkCexStart}` fails to converge weakly in `ℂ` (and in
particular fails to converge weakly to a fixed point in `walkCexSet`). -/
theorem walkCexSpiral_counterexample :
    UniformConvexSpace ℂ ∧
    NormedSpace.HasWeaklyContinuousDualityMap ℂ ∧
    walkCexDigraph.IsReflexive ∧
    walkCexSet.Nonempty ∧ IsClosed walkCexSet ∧ Convex ℝ walkCexSet ∧
      Bornology.IsBounded walkCexSet ∧
    Set.MapsTo walkCexSpiral walkCexSet walkCexSet ∧
    IsAsymptoticallyGNonexpansiveOn walkCexDigraph walkCexSet walkCexSpiral ∧
    ContinuousOn walkCexSpiral walkCexSet ∧
    IsAsymptoticallyRegularOn walkCexSet walkCexSpiral ∧
    walkCexStart ∈ walkCexSet ∧
    walkCexSpiral walkCexStart ∈ Digraph.walkLengthSet walkCexDigraph 2 walkCexStart ∧
    ((∀ n ≥ 1, walkCexSpiral^[n] walkCexStart ∈
        Digraph.walkLengthSet walkCexDigraph 2 (walkCexSpiral^[n - 1] walkCexStart)) →
      ∀ (φ : ℕ → ℕ) (y : ℂ),
        Tendsto (fun k ↦ toWeakSpace ℝ ℂ (walkCexSpiral^[φ k] walkCexStart))
          atTop (𝓝 (toWeakSpace ℝ ℂ y)) →
        ∀ k, walkCexDigraph.Adj (walkCexSpiral^[φ k] walkCexStart) y) ∧
    ((∀ n : ℕ, walkCexSpiral^[n + 1] walkCexStart ∈
        Digraph.walkLengthSet walkCexDigraph 2 (walkCexSpiral^[n] walkCexStart)) →
      ∀ (φ : ℕ → ℕ) (y : ℂ),
        Tendsto (fun k ↦ toWeakSpace ℝ ℂ (walkCexSpiral^[φ k] walkCexStart))
          atTop (𝓝 (toWeakSpace ℝ ℂ y)) →
        ∀ k, walkCexDigraph.Adj (walkCexSpiral^[φ k] walkCexStart) y) ∧
    (¬ ∃ x_star : ℂ,
        Tendsto (fun n ↦ toWeakSpace ℝ ℂ (walkCexSpiral^[n] walkCexStart))
          atTop (𝓝 (toWeakSpace ℝ ℂ x_star))) ∧
    (¬ ∃ x_star ∈ fixedPointsOn walkCexSet walkCexSpiral,
        Tendsto (fun n ↦ toWeakSpace ℝ ℂ (walkCexSpiral^[n] walkCexStart))
          atTop (𝓝 (toWeakSpace ℝ ℂ x_star))) :=
  ⟨inferInstance, inferInstance, isReflexive_walkCexDigraph, walkCexSet_nonempty,
    isClosed_walkCexSet, convex_walkCexSet, isBounded_walkCexSet,
    mapsTo_walkCexSpiral_walkCexSet, isAsymptoticallyGNonexpansiveOn_walkCexSpiral,
    continuousOn_walkCexSpiral_walkCexSet, isAsymptoticallyRegularOn_walkCexSpiral,
    walkCexStart_mem_walkCexSet, walkCexSpiral_walkCexStart_mem_walkLengthSet_two,
    walkCexSpiral_orbit_weakLimit_adj_of_forall_ge_one,
    walkCexSpiral_orbit_weakLimit_adj_of_forall_succ,
    not_exists_tendsto_toWeakSpace_iterate_walkCexSpiral,
    not_exists_fixedPoint_tendsto_toWeakSpace_iterate_walkCexSpiral⟩

end HarmonicSpiralDivergence

section InfiniteProductObstruction

/-- No real sequence `b : ℕ → ℝ` satisfies `b n ∈ (0, 1)` for all `n ≥ 2` while its partial
products `∏ n ∈ Finset.Icc 2 N, b n` converge to `1` as `N → ∞`. -/
theorem not_exists_seq_Ioo_tendsto_prod_one :
    ¬ ∃ b : ℕ → ℝ, (∀ n ≥ 2, b n ∈ Set.Ioo 0 1) ∧
        Tendsto (fun N ↦ ∏ n ∈ Finset.Icc 2 N, b n) atTop (𝓝 1) := by
  rintro ⟨b, hb, hlim⟩
  obtain ⟨hb2_pos, hb2_lt⟩ := hb 2 le_rfl
  have hle : ∀ᶠ N in atTop, (∏ n ∈ Finset.Icc 2 N, b n) ≤ b 2 := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hmem : (2 : ℕ) ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    rw [← Finset.mul_prod_erase (Finset.Icc 2 N) b hmem]
    have hrest : (∏ n ∈ (Finset.Icc 2 N).erase 2, b n) ≤ 1 := by
      have hsub : ∀ s : Finset ℕ, (∀ n ∈ s, 0 ≤ b n ∧ b n ≤ 1) → (∏ n ∈ s, b n) ≤ 1 := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert m s hms ih =>
          intro hs; rw [Finset.prod_insert hms]
          have hm := hs m (Finset.mem_insert_self m s)
          have hs' : ∀ n ∈ s, 0 ≤ b n ∧ b n ≤ 1 := fun n hn ↦ hs n (Finset.mem_insert_of_mem hn)
          nlinarith [hm.1, hm.2, Finset.prod_nonneg fun n hn ↦ (hs' n hn).1, ih hs']
      refine hsub _ fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hn)).1
      exact ⟨(hb n hn2).1.le, (hb n hn2).2.le⟩
    exact mul_le_of_le_one_right hb2_pos.le hrest
  linarith [le_of_tendsto hlim hle]

end InfiniteProductObstruction

end Papers.arxiv_2202_12728

end
