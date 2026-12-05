module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Donoso, Alejandro Maass, Samuel
   Petite, "A geometric framework for asymptoticity and expansivity in topological dynamics",
   arXiv:2210.00115v2, https://arxiv.org/abs/2210.00115v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00115.Asymptotics
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Nonexpansive Horoballs and Nondeterministic Vectors for $\mathbb{Z}^d$-Actions

This module formalizes Section 5 (and Theorem 1.3) of Sebastián Donoso, Alejandro Maass, and
Samuel Petite, *A geometric framework for asymptoticity and expansivity in topological dynamics*
(`arXiv:2210.00115`):

1. **Nonexpansive horoballs and expansivity along a subset** (`def:NDhoroball`, Definition in
   Section 5): `Papers.arxiv_2210_00115.IsNonexpansiveHoroballRel`,
   `Papers.arxiv_2210_00115.IsNonexpansiveHoroball`, `Papers.arxiv_2210_00115.IsExpansiveAlong`.
2. **Euclidean $\ell_2$ metric and horofunctions on $\mathbb{Z}^d$**: the multiplicative lattice
   `Papers.arxiv_2210_00115.IntLattice d` endowed with the induced $\ell_2$ metric from
   `EuclideanSpace ℝ (Fin d)`, its properness and bi-invariance, and the exact identification of
   its $\ell_2$ horofunctions (`groupHoroboundary`) with unit outward normal vectors
   $v \in \mathbb{S}^{d-1}$ (`exists_unit_vec_horofunction_eq_inner`).
3. **Closedness of nondeterministic vectors** (`lem:BLclosdness`): `ndEps`
   ($\mathrm{ND}_{\ell_2}(X, \varepsilon, \pi)$) and `ndSet` ($\mathrm{ND}_{\ell_2}(X, \pi)$) are
   closed (hence compact) subsets of the unit sphere (`isClosed_ndEps`, `isClosed_ndSet`).
4. **Non-$H$-expansivity on $\mathbb{Z}^d$** (Corollary in Section 5): every infinite
   $\mathbb{Z}^d$-action ($d \ge 1$) is non-$H$-expansive for some $\ell_2$ open half-space $H$
   (`exists_nonexpansive_l2_halfSpace`).
5. **Half-space intersection and empty intersection theorems** (`theo:half_space_nonexpansive`,
   `cor:half_space_Z2`, `Thm:intro2`): if $\pi : (X, T, \mathbb{Z}^d) \to (Y, S, \mathbb{Z}^d)$
   is not bounded to one, then every closed half-space
   $\{x \in \mathbb{R}^d : \langle x, c \rangle \ge 0\}$ ($c \neq 0$) meets
   $\mathrm{ND}_{\ell_2}(X, \pi)$, the origin belongs to
   $\mathrm{conv}(\mathrm{ND}_{\ell_2}(X, \pi))$, and the intersection of all
   $\pi$-nonexpansive $\ell_2$ open half-spaces is empty.

## Main declarations

- `Papers.arxiv_2210_00115.IsNonexpansiveHoroballRel`,
  `Papers.arxiv_2210_00115.IsNonexpansiveHoroball`,
  `Papers.arxiv_2210_00115.IsExpansiveAlong`.
- `Papers.arxiv_2210_00115.IntLattice`, `Papers.arxiv_2210_00115.intLatticeToEuclidean`,
  `Papers.arxiv_2210_00115.openHalfSpace`, `Papers.arxiv_2210_00115.ndEps`,
  `Papers.arxiv_2210_00115.ndSet`.
- `Papers.arxiv_2210_00115.isClosed_ndEps`, `Papers.arxiv_2210_00115.isClosed_ndSet` (Lemma 5.2).
- `Papers.arxiv_2210_00115.exists_nonexpansive_l2_halfSpace` (Corollary 5.4).
- `Papers.arxiv_2210_00115.ndSet_inter_closedHalfSpace_nonempty` (Theorem 5.5).
- `Papers.arxiv_2210_00115.zero_mem_convexHull_ndSet` (Corollary 5.6, first part).
- `Papers.arxiv_2210_00115.iInter_openHalfSpace_ndSet_eq_empty` (Corollary 5.6, second part).
- `Papers.arxiv_2210_00115.iInter_openHalfSpace_ndSet_trivial_eq_empty` (Theorem 1.3).

## Source correspondence

In `main.tex` (`arXiv:2210.00115`):
- Theorem 1.3 (`\label{Thm:intro2}`): `iInter_openHalfSpace_ndSet_trivial_eq_empty`.
- Definition 5.1 (`\label{def:NDhoroball}`): `IsNonexpansiveHoroballRel`,
  `IsNonexpansiveHoroball`, `ndEps`, `ndSet`.
- Lemma 5.2 (`\label{lem:BLclosdness}`): `isClosed_ndEps`, `isClosed_ndSet`.
- Definition (Section 5, line 752): `IsExpansiveAlong`.
- Corollary 5.4 (Section 5, line 759): `exists_nonexpansive_l2_halfSpace`.
- Theorem 5.5 (`\label{theo:half_space_nonexpansive}`): `ndSet_inter_closedHalfSpace_nonempty`.
- Corollary 5.6 (`\label{cor:half_space_Z2}`): `zero_mem_convexHull_ndSet`,
  `iInter_openHalfSpace_ndSet_eq_empty`.
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalGroup
open scoped Pointwise Topology RealInnerProductSpace

namespace Papers.arxiv_2210_00115

/-! ### Nonexpansive Horoballs and Expansivity Along a Subset -/

section NonexpansiveDefs

variable (G : Type*) {X Y : Type*} [MetricSpace X] [SMul G X]

/-- **Definition 5.1 (`def:NDhoroball`)**: A subset (in particular, a horoball) $H \subseteq G$
is $(\varepsilon, \pi)$-nonexpansive if there exist distinct points $x, y \in X$ with
$\pi(x) = \pi(y)$ and $d(g \cdot x, g \cdot y) \le \varepsilon$ for all $g \in H$. -/
def IsNonexpansiveHoroballRel (π : X → Y) (ε : ℝ) (H : Set G) : Prop :=
  ∃ x y : X, IsAsymptoticPairRel G π ε H x y

/-- Definitional unfolding of `Papers.arxiv_2210_00115.IsNonexpansiveHoroballRel`. -/
lemma isNonexpansiveHoroballRel_def (π : X → Y) (ε : ℝ) (H : Set G) :
    IsNonexpansiveHoroballRel G π ε H = ∃ x y : X, IsAsymptoticPairRel G π ε H x y := rfl

@[simp, grind =]
theorem isNonexpansiveHoroballRel_iff {π : X → Y} {ε : ℝ} {H : Set G} :
    IsNonexpansiveHoroballRel G π ε H ↔
      ∃ x y : X, x ≠ y ∧ π x = π y ∧ ∀ g ∈ H, dist (g • x) (g • y) ≤ ε := Iff.rfl

/-- A subset $H \subseteq G$ is $\varepsilon$-nonexpansive if it admits an
$(\varepsilon, H)$-asymptotic pair (the trivial-factor specialization of
`IsNonexpansiveHoroballRel`). -/
def IsNonexpansiveHoroball (ε : ℝ) (H : Set G) : Prop :=
  ∃ x y : X, IsAsymptoticPair G ε H x y

/-- Definitional unfolding of `Papers.arxiv_2210_00115.IsNonexpansiveHoroball`. -/
lemma isNonexpansiveHoroball_def (ε : ℝ) (H : Set G) :
    IsNonexpansiveHoroball G (X := X) ε H = ∃ x y : X, IsAsymptoticPair G ε H x y := rfl

@[simp, grind =]
theorem isNonexpansiveHoroball_iff {ε : ℝ} {H : Set G} :
    IsNonexpansiveHoroball G (X := X) ε H ↔
      ∃ x y : X, x ≠ y ∧ ∀ g ∈ H, dist (g • x) (g • y) ≤ ε := Iff.rfl

/-- **Definition (Section 5, line 752)**: A topological dynamical system $(X, T, G)$ is
**expansive along $H \subseteq G$** if there exists $\varepsilon_0 > 0$ such that
$d(g \cdot x, g \cdot y) \le \varepsilon_0$ for all $g \in H$ implies $x = y$. -/
def IsExpansiveAlong (H : Set G) : Prop :=
  ∃ ε₀ > 0, ∀ x y : X, (∀ g ∈ H, dist (g • x) (g • y) ≤ ε₀) → x = y

/-- Definitional unfolding of `Papers.arxiv_2210_00115.IsExpansiveAlong`. -/
lemma isExpansiveAlong_def (H : Set G) :
    IsExpansiveAlong G (X := X) H =
      ∃ ε₀ > 0, ∀ x y : X, (∀ g ∈ H, dist (g • x) (g • y) ≤ ε₀) → x = y := rfl

@[simp, grind =]
theorem isExpansiveAlong_iff {H : Set G} :
    IsExpansiveAlong G (X := X) H ↔
      ∃ ε₀ > 0, ∀ x y : X, (∀ g ∈ H, dist (g • x) (g • y) ≤ ε₀) → x = y := Iff.rfl

/-- A system is non-$H$-expansive if and only if $H$ is $\varepsilon$-nonexpansive for every
$\varepsilon > 0$. -/
theorem not_isExpansiveAlong_iff {H : Set G} :
    ¬ IsExpansiveAlong G (X := X) H ↔ ∀ ε > 0, IsNonexpansiveHoroball G (X := X) ε H := by
  simp only [isExpansiveAlong_iff, isNonexpansiveHoroball_iff, not_exists, not_and, not_forall]
  constructor
  · intro h ε hε
    obtain ⟨x, y, hle, hne⟩ := h ε hε
    exact ⟨x, y, hne, hle⟩
  · intro h ε hε
    obtain ⟨x, y, hne, hle⟩ := h ε hε
    exact ⟨x, y, hle, hne⟩

end NonexpansiveDefs

/-! ### The Euclidean $\ell_2$ Lattice $\mathbb{Z}^d$ and Its Horofunctions -/

section IntLatticeGeometry

/-- The abelian group $\mathbb{Z}^d$ written multiplicatively (for compatibility with the
multiplicative group-action framework of Sections 2–4), endowed with the Euclidean $\ell_2$
metric induced by the canonical embedding into `EuclideanSpace ℝ (Fin d)`. -/
structure IntLattice (d : ℕ) where
  /-- The underlying coordinate vector in `Fin d → ℤ`. -/
  toFun : Fin d → ℤ

instance instDecidableEqIntLattice (d : ℕ) : DecidableEq (IntLattice d) := fun a b ↦
  decidable_of_iff (a.toFun = b.toFun) ⟨fun h ↦ by cases a; cases b; congr, fun h ↦ by cases h; rfl⟩

@[ext]
theorem IntLattice.ext {d : ℕ} {g h : IntLattice d} (heq : ∀ i, g.toFun i = h.toFun i) :
    g = h := by
  cases g; cases h; congr; ext i; exact heq i

/-- Multiplicative abelian group structure on `IntLattice d` corresponding to coordinatewise
addition on $\mathbb{Z}^d$. -/
instance instCommGroupIntLattice (d : ℕ) : CommGroup (IntLattice d) where
  one := ⟨0⟩
  mul g h := ⟨g.toFun + h.toFun⟩
  inv g := ⟨-g.toFun⟩
  mul_assoc a b c := by ext i; exact add_assoc _ _ _
  one_mul a := by ext i; exact zero_add _
  mul_one a := by ext i; exact add_zero _
  inv_mul_cancel a := by ext i; exact neg_add_cancel _
  mul_comm a b := by ext i; exact add_comm _ _

@[simp] theorem IntLattice.one_toFun (d : ℕ) (i : Fin d) : (1 : IntLattice d).toFun i = 0 := rfl
@[simp] theorem IntLattice.mul_toFun {d : ℕ} (g h : IntLattice d) (i : Fin d) :
    (g * h).toFun i = g.toFun i + h.toFun i := rfl
@[simp] theorem IntLattice.inv_toFun {d : ℕ} (g : IntLattice d) (i : Fin d) :
    g⁻¹.toFun i = -g.toFun i := rfl
@[simp] theorem IntLattice.npow_toFun {d : ℕ} (n : ℕ) (g : IntLattice d) (i : Fin d) :
    (g ^ n).toFun i = (n : ℤ) * g.toFun i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, IntLattice.mul_toFun, ih]
    push_cast
    ring

@[simp] theorem IntLattice.zpow_toFun {d : ℕ} (z : ℤ) (g : IntLattice d) (i : Fin d) :
    (g ^ z).toFun i = z * g.toFun i := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, IntLattice.inv_toFun, IntLattice.npow_toFun]
    simp [Int.negSucc_eq]
    ring

/-- Canonical embedding of `IntLattice d` ($\mathbb{Z}^d$) into `EuclideanSpace ℝ (Fin d)`. -/
def intLatticeToEuclidean {d : ℕ} (g : IntLattice d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (g.toFun i : ℝ))

@[simp]
theorem intLatticeToEuclidean_apply {d : ℕ} (g : IntLattice d) (i : Fin d) :
    intLatticeToEuclidean g i = (g.toFun i : ℝ) := rfl

@[simp]
theorem intLatticeToEuclidean_one (d : ℕ) :
    intLatticeToEuclidean (1 : IntLattice d) = 0 := by
  ext i
  simp [intLatticeToEuclidean]

@[simp]
theorem intLatticeToEuclidean_mul {d : ℕ} (g h : IntLattice d) :
    intLatticeToEuclidean (g * h) = intLatticeToEuclidean g + intLatticeToEuclidean h := by
  ext i
  simp [intLatticeToEuclidean]

@[simp]
theorem intLatticeToEuclidean_inv {d : ℕ} (g : IntLattice d) :
    intLatticeToEuclidean g⁻¹ = -intLatticeToEuclidean g := by
  ext i
  simp [intLatticeToEuclidean]

@[simp]
theorem intLatticeToEuclidean_zpow {d : ℕ} (g : IntLattice d) (z : ℤ) :
    intLatticeToEuclidean (g ^ z) = (z : ℝ) • intLatticeToEuclidean g := by
  ext i
  simp [intLatticeToEuclidean]

theorem intLatticeToEuclidean_injective (d : ℕ) :
    Injective (intLatticeToEuclidean (d := d)) := by
  intro g h hEq
  ext i
  have hi : (g.toFun i : ℝ) = (h.toFun i : ℝ) :=
    congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hEq
  exact Int.cast_injective hi

/-- The Euclidean $\ell_2$ metric space structure on `IntLattice d` ($\mathbb{Z}^d$), induced
from `EuclideanSpace ℝ (Fin d)`. -/
noncomputable instance instMetricSpaceIntLattice (d : ℕ) : MetricSpace (IntLattice d) :=
  MetricSpace.induced intLatticeToEuclidean (intLatticeToEuclidean_injective d) inferInstance

@[simp]
theorem intLattice_dist_eq {d : ℕ} (g h : IntLattice d) :
    dist g h = dist (intLatticeToEuclidean g) (intLatticeToEuclidean h) := rfl

theorem intLattice_dist_eq_norm_sub {d : ℕ} (g h : IntLattice d) :
    dist g h = ‖intLatticeToEuclidean g - intLatticeToEuclidean h‖ := by
  rw [intLattice_dist_eq, dist_eq_norm]

theorem intLattice_dist_one_eq_norm {d : ℕ} (g : IntLattice d) :
    dist g (1 : IntLattice d) = ‖intLatticeToEuclidean g‖ := by
  rw [intLattice_dist_eq_norm_sub, intLatticeToEuclidean_one, sub_zero]

theorem intLattice_isRightInvariantDist (d : ℕ) :
    IsRightInvariantDist (dist : IntLattice d → IntLattice d → ℝ) := by
  intro g h f
  simp only [intLattice_dist_eq_norm_sub, intLatticeToEuclidean_mul, add_sub_add_right_eq_sub]

theorem intLattice_dist_inv (d : ℕ) (g h : IntLattice d) :
    dist g⁻¹ h⁻¹ = dist g h := by
  simp only [intLattice_dist_eq_norm_sub, intLatticeToEuclidean_inv]
  rw [show -intLatticeToEuclidean g - -intLatticeToEuclidean h =
    -(intLatticeToEuclidean g - intLatticeToEuclidean h) by abel, norm_neg]

/-- The discrete topology on `IntLattice d` coincides with the $\ell_2$ metric topology. -/
instance instDiscreteTopologyIntLattice (d : ℕ) : DiscreteTopology (IntLattice d) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro g
  rw [Metric.isOpen_singleton_iff]
  refine ⟨1, zero_lt_one, fun h hlt ↦ ?_⟩
  ext i
  have hnorm : ‖intLatticeToEuclidean h - intLatticeToEuclidean g‖ < 1 := by
    simpa only [intLattice_dist_eq_norm_sub] using hlt
  have hcoord : |(h.toFun i : ℝ) - (g.toFun i : ℝ)| < 1 := by
    have hle : ‖(intLatticeToEuclidean h - intLatticeToEuclidean g) i‖ ≤
        ‖intLatticeToEuclidean h - intLatticeToEuclidean g‖ :=
      PiLp.norm_apply_le (intLatticeToEuclidean h - intLatticeToEuclidean g) i
    simpa only [PiLp.sub_apply, intLatticeToEuclidean_apply, Real.norm_eq_abs] using
      lt_of_le_of_lt hle hnorm
  have hint : |h.toFun i - g.toFun i| < 1 := by
    exact_mod_cast hcoord
  have hzero : h.toFun i - g.toFun i = 0 := by
    rw [abs_lt] at hint
    omega
  omega

/-- Every closed $\ell_2$ ball in `IntLattice d` is finite, hence compact. -/
instance instProperSpaceIntLattice (d : ℕ) : ProperSpace (IntLattice d) := by
  refine ⟨fun g r ↦ ?_⟩
  have hfin : (Metric.closedBall g r).Finite := by
    let B : Set (Fin d → ℤ) := Set.pi Set.univ fun i ↦
      Set.Icc (g.toFun i - (⌈max r 0⌉₊ : ℤ)) (g.toFun i + (⌈max r 0⌉₊ : ℤ))
    have hBfin : B.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
    have hsub : IntLattice.toFun '' Metric.closedBall g r ⊆ B := by
      rintro _ ⟨h, hh, rfl⟩ i _
      have hnorm : ‖intLatticeToEuclidean h - intLatticeToEuclidean g‖ ≤ r := by
        simpa only [Metric.mem_closedBall, intLattice_dist_eq_norm_sub] using hh
      have hle : ‖(intLatticeToEuclidean h - intLatticeToEuclidean g) i‖ ≤ r :=
        (PiLp.norm_apply_le _ i).trans hnorm
      have habs : |((h.toFun i - g.toFun i : ℤ) : ℝ)| ≤ max r 0 := by
        have h1 : |(h.toFun i : ℝ) - (g.toFun i : ℝ)| ≤ r := by
          simpa only [PiLp.sub_apply, intLatticeToEuclidean_apply, Real.norm_eq_abs] using hle
        exact_mod_cast h1.trans (le_max_left r 0)
      have hceil : |((h.toFun i - g.toFun i : ℤ) : ℝ)| ≤ ((⌈max r 0⌉₊ : ℤ) : ℝ) := by
        have hc : max r 0 ≤ (⌈max r 0⌉₊ : ℝ) := Nat.le_ceil (max r 0)
        simpa only [Int.cast_natCast] using habs.trans hc
      have hint : |h.toFun i - g.toFun i| ≤ (⌈max r 0⌉₊ : ℤ) := by
        exact_mod_cast hceil
      rw [abs_le] at hint
      exact ⟨by linarith, by linarith⟩
    have hinj : Injective (IntLattice.toFun (d := d)) := fun a b hab ↦ by
      ext i; exact congr_fun hab i
    exact (hBfin.subset hsub).of_finite_image hinj.injOn
  exact hfin.isCompact

instance instIsTopologicalGroupIntLattice (d : ℕ) : IsTopologicalGroup (IntLattice d) :=
  ⟨⟩

/-- The open half-space $\{x \in \mathbb{R}^d : \langle x, v \rangle < 0\}$ associated to a vector
$v \in \mathbb{R}^d$. -/
def openHalfSpace {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ⟪x, v⟫ < 0}

/-- Definitional unfolding of `Papers.arxiv_2210_00115.openHalfSpace`. -/
lemma openHalfSpace_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    openHalfSpace v = {x | ⟪x, v⟫ < 0} := rfl

@[simp, grind =]
theorem mem_openHalfSpace_iff {d : ℕ} {v x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openHalfSpace v ↔ ⟪x, v⟫ < 0 := Iff.rfl

/-- The lattice open half-space $\{g \in \mathbb{Z}^d : \langle g, v \rangle < 0\}$ associated to
an outward normal vector $v \in \mathbb{R}^d$. -/
def latticeHalfSpace {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Set (IntLattice d) :=
  {g | ⟪intLatticeToEuclidean g, v⟫ < 0}

/-- Definitional unfolding of `Papers.arxiv_2210_00115.latticeHalfSpace`. -/
lemma latticeHalfSpace_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    latticeHalfSpace v = {g | ⟪intLatticeToEuclidean g, v⟫ < 0} := rfl

@[simp, grind =]
theorem mem_latticeHalfSpace_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {g : IntLattice d} :
    g ∈ latticeHalfSpace v ↔ ⟪intLatticeToEuclidean g, v⟫ < 0 := Iff.rfl

/-- Elementary asymptotic identity for Euclidean Busemann functions: if `‖y_n‖ → ∞` and
`-y_n / ‖y_n‖ → v`, then `‖x - y_n‖ - ‖y_n‖ → ⟪x, v⟫` for every `x : EuclideanSpace ℝ (Fin d)`. -/
private lemma tendsto_norm_sub_sub_norm_inner {d : ℕ}
    {y : ℕ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hdiv : Tendsto (fun n ↦ ‖y n‖) atTop atTop)
    (hdir : Tendsto (fun n ↦ -(‖y n‖⁻¹ • y n)) atTop (𝓝 v))
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ ‖x - y n‖ - ‖y n‖) atTop (𝓝 ⟪x, v⟫) := by
  have hev_pos : ∀ᶠ n in atTop, 0 < ‖y n‖ :=
    hdiv.eventually (Filter.eventually_gt_atTop (0 : ℝ))
  have hinv_zero : Tendsto (fun n ↦ ‖y n‖⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hdiv
  have hinner_lim : Tendsto (fun n ↦ ⟪x, -(‖y n‖⁻¹ • y n)⟫) atTop (𝓝 ⟪x, v⟫) :=
    (Continuous.tendsto (continuous_const.inner continuous_id) v).comp hdir
  have hratio : Tendsto (fun n ↦ ‖x - y n‖ / ‖y n‖) atTop (𝓝 (1 : ℝ)) := by
    have hbound : ∀ᶠ n in atTop, |‖x - y n‖ / ‖y n‖ - 1| ≤ ‖x‖ * ‖y n‖⁻¹ := by
      filter_upwards [hev_pos] with n hn
      have htri : |‖x - y n‖ - ‖y n‖| ≤ ‖x‖ := by
        have h := abs_norm_sub_norm_le (x - y n) (-y n)
        simpa only [norm_neg, sub_neg_eq_add, sub_add_cancel] using h
      rw [show ‖x - y n‖ / ‖y n‖ - 1 = (‖x - y n‖ - ‖y n‖) / ‖y n‖ by field_simp [hn.ne'],
        abs_div, abs_of_pos hn, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right htri (inv_nonneg.mpr hn.le)
    have hzero : Tendsto (fun n ↦ ‖x‖ * ‖y n‖⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using hinv_zero.const_mul ‖x‖
    rw [Metric.tendsto_atTop] at hzero ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hzero ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp hbound
    refine ⟨max N M, fun n hn ↦ ?_⟩
    have h1 := hM n (le_of_max_le_right hn)
    have h2 := hN n (le_of_max_le_left hn)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))] at h2
    rw [Real.dist_eq]
    exact lt_of_le_of_lt h1 h2
  have hnum : Tendsto (fun n ↦ ‖x‖ ^ 2 * ‖y n‖⁻¹ + 2 * ⟪x, -(‖y n‖⁻¹ • y n)⟫) atTop
      (𝓝 (2 * ⟪x, v⟫)) := by
    have h1 : Tendsto (fun n ↦ ‖x‖ ^ 2 * ‖y n‖⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using hinv_zero.const_mul (‖x‖ ^ 2)
    have h2 : Tendsto (fun n ↦ 2 * ⟪x, -(‖y n‖⁻¹ • y n)⟫) atTop (𝓝 (2 * ⟪x, v⟫)) :=
      hinner_lim.const_mul 2
    simpa only [zero_add] using h1.add h2
  have hden : Tendsto (fun n ↦ ‖x - y n‖ / ‖y n‖ + 1) atTop (𝓝 (2 : ℝ)) := by
    simpa only [one_add_one_eq_two] using hratio.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hquot : Tendsto (fun n ↦ (‖x‖ ^ 2 * ‖y n‖⁻¹ + 2 * ⟪x, -(‖y n‖⁻¹ • y n)⟫) /
      (‖x - y n‖ / ‖y n‖ + 1)) atTop (𝓝 ⟪x, v⟫) := by
    have h := hnum.div hden two_ne_zero
    rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
    exact h
  refine hquot.congr' ?_
  filter_upwards [hev_pos] with n hn
  have hsum_pos : 0 < ‖x - y n‖ + ‖y n‖ := add_pos_of_nonneg_of_pos (norm_nonneg _) hn
  have hsq : ‖x - y n‖ ^ 2 - ‖y n‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y n⟫ := by
    rw [norm_sub_sq_real]
    ring
  have hinner_neg : ⟪x, -(‖y n‖⁻¹ • y n)⟫ = -(‖y n‖⁻¹ * ⟪x, y n⟫) := by
    rw [inner_neg_right, inner_smul_right]
  rw [hinner_neg]
  have hfactor : ‖x - y n‖ - ‖y n‖ = (‖x‖ ^ 2 - 2 * ⟪x, y n⟫) / (‖x - y n‖ + ‖y n‖) := by
    rw [eq_div_iff hsum_pos.ne']
    linarith [hsq]
  rw [hfactor]
  have hden_ne : ‖x - y n‖ / ‖y n‖ + 1 ≠ 0 := by positivity
  field_simp [hn.ne', hsum_pos.ne', hden_ne]
  ring

/-- Every $\ell_2$ horofunction $j \in \partial \mathbb{Z}^d$ is of the form
$j(g) = \langle g, v \rangle$ for a unique unit outward normal vector $v \in \mathbb{S}^{d-1}$,
and hence its horoball is the open half-space `latticeHalfSpace v`. -/
theorem exists_unit_vec_horofunction_eq_inner {d : ℕ}
    {j : Metric.HorofunctionCompactification (1 : IntLattice d)}
    (hj : j ∈ groupHoroboundary (IntLattice d)) :
    ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∀ g : IntLattice d, j.1 g = ⟪intLatticeToEuclidean g, v⟫) ∧
      horoball j = latticeHalfSpace v := by
  obtain ⟨g, hdiv, hlim⟩ := mem_groupHoroboundary_iff.mp hj
  have hnorm_div : Tendsto (fun n ↦ ‖intLatticeToEuclidean (g n)‖) atTop atTop := by
    simpa only [intLattice_dist_one_eq_norm] using hdiv
  have hev_pos : ∀ᶠ n in atTop, 0 < ‖intLatticeToEuclidean (g n)‖ :=
    hnorm_div.eventually (Filter.eventually_gt_atTop (0 : ℝ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_pos
  let u : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
    -(‖intLatticeToEuclidean (g (n + N₀))‖⁻¹ • intLatticeToEuclidean (g (n + N₀)))
  have hu_sphere : ∀ n, u n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro n
    simp only [u, mem_sphere_zero_iff_norm, norm_neg, norm_smul, norm_inv, norm_norm]
    have hpos : 0 < ‖intLatticeToEuclidean (g (n + N₀))‖ := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    exact inv_mul_cancel₀ hpos.ne'
  obtain ⟨v, hv, φ, hφ, hlim_u⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).tendsto_subseq hu_sphere
  have hshift_div : Tendsto (fun n ↦ ‖intLatticeToEuclidean (g (φ n + N₀))‖) atTop atTop :=
    hnorm_div.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)
  have hlim_sub : Tendsto (fun n ↦ Metric.horofunctionEmb (1 : IntLattice d) (g (φ n + N₀)))
      atTop (𝓝 j) :=
    hlim.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)
  have hval : ∀ x : IntLattice d, j.1 x = ⟪intLatticeToEuclidean x, v⟫ := by
    intro x
    have h1 : Tendsto (fun n ↦ (Metric.horofunctionEmb (1 : IntLattice d) (g (φ n + N₀))).1 x)
        atTop (𝓝 (j.1 x)) :=
      tendsto_eval_of_tendsto hlim_sub x
    have h2 : Tendsto (fun n ↦ ‖intLatticeToEuclidean x - intLatticeToEuclidean (g (φ n + N₀))‖ -
        ‖intLatticeToEuclidean (g (φ n + N₀))‖) atTop (𝓝 ⟪intLatticeToEuclidean x, v⟫) :=
      tendsto_norm_sub_sub_norm_inner hshift_div hlim_u (intLatticeToEuclidean x)
    have heq_fn : ∀ n, (Metric.horofunctionEmb (1 : IntLattice d) (g (φ n + N₀))).1 x =
        ‖intLatticeToEuclidean x - intLatticeToEuclidean (g (φ n + N₀))‖ -
        ‖intLatticeToEuclidean (g (φ n + N₀))‖ := by
      intro n
      simp only [Metric.horofunctionEmb_apply, intLattice_dist_eq_norm_sub,
        intLatticeToEuclidean_one, zero_sub, norm_neg]
    simp only [heq_fn] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨v, hv, hval, ?_⟩
  ext x
  simp only [mem_horoball_iff, mem_latticeHalfSpace_iff, hval x]

/-- Conversely, every unit vector $v \in \mathbb{S}^{d-1}$ defines an $\ell_2$ horofunction
$j \in \partial \mathbb{Z}^d$ with $j(g) = \langle g, v \rangle$ and horoball
`latticeHalfSpace v`. -/
theorem exists_horofunction_eq_inner_of_mem_sphere {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ j ∈ groupHoroboundary (IntLattice d),
      (∀ g : IntLattice d, j.1 g = ⟪intLatticeToEuclidean g, v⟫) ∧
      horoball j = latticeHalfSpace v := by
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  let g : ℕ → IntLattice d := fun n ↦
    ⟨fun i : Fin d ↦ ⌊-(((n : ℝ) + 1) * v i)⌋⟩
  have herr : ∀ n : ℕ, ‖intLatticeToEuclidean (g n) - (-(((n : ℝ) + 1) • v))‖ ≤ Real.sqrt d := by
    intro n
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : Fin d, ‖(intLatticeToEuclidean (g n) - -(((n : ℝ) + 1) • v)) i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcoord : (intLatticeToEuclidean (g n) - -(((n : ℝ) + 1) • v)) i =
              (⌊-(((n : ℝ) + 1) * v i)⌋ : ℝ) - (-(((n : ℝ) + 1) * v i)) := by
            simp [g, intLatticeToEuclidean_apply, PiLp.smul_apply]
          rw [hcoord, Real.norm_eq_abs, sq_abs]
          have h1 : -1 < (⌊-(((n : ℝ) + 1) * v i)⌋ : ℝ) - (-(((n : ℝ) + 1) * v i)) := by
            linarith [Int.sub_one_lt_floor (-(((n : ℝ) + 1) * v i))]
          have h2 : (⌊-(((n : ℝ) + 1) * v i)⌋ : ℝ) - (-(((n : ℝ) + 1) * v i)) ≤ 0 := by
            linarith [Int.floor_le (-(((n : ℝ) + 1) * v i))]
          nlinarith
      _ = d := by simp
  have hdiv : Tendsto (fun n ↦ dist (g n) (1 : IntLattice d)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt (R + Real.sqrt d)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [intLattice_dist_one_eq_norm]
    have htri := norm_sub_norm_le (-(((n : ℝ) + 1) • v)) (intLatticeToEuclidean (g n))
    have hneg : ‖-(((n : ℝ) + 1) • v)‖ = (n : ℝ) + 1 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hv_norm, mul_one]
    have herr' : ‖-(((n : ℝ) + 1) • v) - intLatticeToEuclidean (g n)‖ ≤ Real.sqrt d := by
      simpa only [norm_sub_rev] using herr n
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  obtain ⟨φ, j, hφ, hj, hlim⟩ := exists_subseq_tendsto_subsetHoroboundary
    (G₀ := (Set.univ : Set (IntLattice d))) (fun _ ↦ mem_univ _) hdiv
  have hnorm_div : Tendsto (fun n ↦ ‖intLatticeToEuclidean (g (φ n))‖) atTop atTop := by
    have h := hdiv.comp hφ.tendsto_atTop
    simpa only [Function.comp_def, intLattice_dist_one_eq_norm] using h
  have hdir : Tendsto (fun n ↦ -(‖intLatticeToEuclidean (g (φ n))‖⁻¹ •
      intLatticeToEuclidean (g (φ n)))) atTop (𝓝 v) := by
    have hinv_zero : Tendsto (fun n ↦ ‖intLatticeToEuclidean (g (φ n))‖⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hnorm_div
    have hratio : Tendsto (fun n ↦ ((φ n : ℝ) + 1) / ‖intLatticeToEuclidean (g (φ n))‖)
        atTop (𝓝 (1 : ℝ)) := by
      have hbound : ∀ᶠ n in atTop,
          |((φ n : ℝ) + 1) / ‖intLatticeToEuclidean (g (φ n))‖ - 1| ≤
            Real.sqrt d * ‖intLatticeToEuclidean (g (φ n))‖⁻¹ := by
        filter_upwards [hnorm_div.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with n hn
        have htri : |((φ n : ℝ) + 1) - ‖intLatticeToEuclidean (g (φ n))‖| ≤ Real.sqrt d := by
          have h1 : ‖-(((φ n : ℝ) + 1) • v)‖ = (φ n : ℝ) + 1 := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hv_norm, mul_one]
          rw [← h1]
          exact (abs_norm_sub_norm_le _ _).trans (by simpa only [norm_sub_rev] using herr (φ n))
        rw [show ((φ n : ℝ) + 1) / ‖intLatticeToEuclidean (g (φ n))‖ - 1 =
          (((φ n : ℝ) + 1) - ‖intLatticeToEuclidean (g (φ n))‖) /
            ‖intLatticeToEuclidean (g (φ n))‖ by field_simp [hn.ne'],
          abs_div, abs_of_pos hn, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right htri (inv_nonneg.mpr hn.le)
      have hzero : Tendsto (fun n ↦ Real.sqrt d * ‖intLatticeToEuclidean (g (φ n))‖⁻¹)
          atTop (𝓝 (0 : ℝ)) := by
        simpa only [mul_zero] using hinv_zero.const_mul (Real.sqrt d)
      rw [Metric.tendsto_atTop] at hzero ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hzero ε hε
      obtain ⟨M, hM⟩ := eventually_atTop.mp hbound
      refine ⟨max N M, fun n hn ↦ ?_⟩
      have h1 := hM n (le_of_max_le_right hn)
      have h2 := hN n (le_of_max_le_left hn)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))] at h2
      rw [Real.dist_eq]
      exact lt_of_le_of_lt h1 h2
    have hmain : Tendsto (fun n ↦ (((φ n : ℝ) + 1) / ‖intLatticeToEuclidean (g (φ n))‖) • v)
        atTop (𝓝 v) := by
      simpa only [one_smul] using hratio.smul_const v
    have herr_lim : Tendsto (fun n ↦ -(‖intLatticeToEuclidean (g (φ n))‖⁻¹ •
        (intLatticeToEuclidean (g (φ n)) - (-(((φ n : ℝ) + 1) • v))))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hzero : Tendsto (fun n ↦ ‖intLatticeToEuclidean (g (φ n))‖⁻¹ * Real.sqrt d)
          atTop (𝓝 (0 : ℝ)) := by
        simpa only [zero_mul] using hinv_zero.mul_const (Real.sqrt d)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (herr (φ n)) (inv_nonneg.mpr (norm_nonneg _))
    have hsum := hmain.add herr_lim
    rw [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    rw [div_eq_mul_inv, mul_comm, mul_smul, smul_sub, smul_neg, sub_neg_eq_add, neg_add_rev]
    abel
  have hval : ∀ x : IntLattice d, j.1 x = ⟪intLatticeToEuclidean x, v⟫ := by
    intro x
    have h1 := tendsto_eval_of_tendsto hlim x
    have h2 := tendsto_norm_sub_sub_norm_inner hnorm_div hdir (intLatticeToEuclidean x)
    have heq_fn : ∀ n, (Metric.horofunctionEmb (1 : IntLattice d) (g (φ n))).1 x =
        ‖intLatticeToEuclidean x - intLatticeToEuclidean (g (φ n))‖ -
        ‖intLatticeToEuclidean (g (φ n))‖ := by
      intro n
      simp only [Metric.horofunctionEmb_apply, intLattice_dist_eq_norm_sub,
        intLatticeToEuclidean_one, zero_sub, norm_neg]
    simp only [heq_fn] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨j, hj, hval, ?_⟩
  ext x
  simp only [mem_horoball_iff, mem_latticeHalfSpace_iff, hval x]

end IntLatticeGeometry

/-! ### Nondeterministic Vectors and Closedness (`lem:BLclosdness`) -/

section NdDefs

variable {d : ℕ} {X Y : Type*} [MetricSpace X] [SMul (IntLattice d) X]

/-- **Equation (5.1) (`eq:NDdef`)**: The set $\mathrm{ND}_{\ell_2}(X, \varepsilon, \pi)$ of unit
outward normal vectors $v \in \mathbb{S}^{d-1}$ whose open $\ell_2$ half-space
$\{g \in \mathbb{Z}^d : \langle g, v \rangle < 0\}$ is $(\varepsilon, \pi)$-nonexpansive. -/
def ndEps (π : X → Y) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
    IsNonexpansiveHoroballRel (IntLattice d) π ε (latticeHalfSpace v)}

/-- Definitional unfolding of `Papers.arxiv_2210_00115.ndEps`. -/
lemma ndEps_def (π : X → Y) (ε : ℝ) :
    ndEps (d := d) π ε = {v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      IsNonexpansiveHoroballRel (IntLattice d) π ε (latticeHalfSpace v)} := rfl

@[simp, grind =]
theorem mem_ndEps_iff {π : X → Y} {ε : ℝ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ ndEps (d := d) π ε ↔ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      IsNonexpansiveHoroballRel (IntLattice d) π ε (latticeHalfSpace v) := Iff.rfl

/-- **Equation (5.2) (`eq:NDdef`)**: The set
$\mathrm{ND}_{\ell_2}(X, \pi) = \bigcap_{\varepsilon > 0} \mathrm{ND}_{\ell_2}(X, \varepsilon, \pi)$
of $\pi$-nondeterministic unit vectors in $\mathbb{S}^{d-1}$. -/
def ndSet (π : X → Y) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋂ ε : {r : ℝ // 0 < r}, ndEps (d := d) π ε.1

/-- Definitional unfolding of `Papers.arxiv_2210_00115.ndSet`. -/
lemma ndSet_def (π : X → Y) :
    ndSet (d := d) π = ⋂ ε : {r : ℝ // 0 < r}, ndEps (d := d) π ε.1 := rfl

@[simp, grind =]
theorem mem_ndSet_iff {π : X → Y} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ ndSet (d := d) π ↔ ∀ ε > 0, v ∈ ndEps (d := d) π ε := by
  simp [ndSet]

theorem ndSet_subset_sphere (π : X → Y) :
    ndSet (d := d) π ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  intro v hv
  exact ((mem_ndSet_iff.mp hv) 1 zero_lt_one).1

theorem ndEps_mono {π : X → Y} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    ndEps (d := d) π ε₁ ⊆ ndEps (d := d) π ε₂ := by
  rintro v ⟨hv, x, y, hne, hπ, hle⟩
  exact ⟨hv, x, y, hne, hπ, fun g hg ↦ (hle g hg).trans h⟩

end NdDefs

section Closedness

variable {d : ℕ} {X Y : Type*} [MetricSpace X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y]
  [MulAction (IntLattice d) X] [ContinuousConstSMul (IntLattice d) X]
  [MulAction (IntLattice d) Y]

/-- Key compactness characterization of `ndEps`: if every distinct pair in the same $\pi$-fiber
eventually separates strictly beyond $\varepsilon$, then
$v \in \mathrm{ND}_{\ell_2}(X, \varepsilon, \pi)$ if and only if there exist $x, y \in X$ with
$\pi(x) = \pi(y)$, $d(x, y) \ge \varepsilon$, and $d(g \cdot x, g \cdot y) \le \varepsilon$ for
all $g \in \mathbb{Z}^d$ with $\langle g, v \rangle < 0$. -/
private lemma mem_ndEps_iff_exists_ge_eps
    {π : X → Y} (hπ : IsFactorMap (IntLattice d) π) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x y : X, x ≠ y → π x = π y → ∃ g : IntLattice d, ε < dist (g • x) (g • y))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    v ∈ ndEps (d := d) π ε ↔
      ∃ x y : X, π x = π y ∧ ε ≤ dist x y ∧
        ∀ g : IntLattice d, ⟪intLatticeToEuclidean g, v⟫ < 0 → dist (g • x) (g • y) ≤ ε := by
  constructor
  · rintro ⟨-, x, y, hne, hπxy, hle⟩
    let S : Set ℝ := {t | ∃ g : IntLattice d, ε < dist (g • x) (g • y) ∧
      t = ⟪intLatticeToEuclidean g, v⟫}
    have hSne : S.Nonempty := by
      obtain ⟨g, hg⟩ := hsep x y hne hπxy
      exact ⟨⟪intLatticeToEuclidean g, v⟫, g, hg, rfl⟩
    have hSbdd : BddBelow S := by
      refine ⟨0, ?_⟩
      rintro t ⟨g, hgt, rfl⟩
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge (hle g hlt) hgt
    set c : ℝ := sInf S
    have hex_seq : ∀ n : ℕ, ∃ g : IntLattice d, ε < dist (g • x) (g • y) ∧
        ⟪intLatticeToEuclidean g, v⟫ < c + 1 / ((n : ℝ) + 1) := by
      intro n
      have hlt : c < c + 1 / ((n : ℝ) + 1) := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      obtain ⟨t, ⟨g, hgt, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hSne hlt
      exact ⟨g, hgt, ht⟩
    choose gseq hg_gt hg_lt using hex_seq
    obtain ⟨⟨x', y'⟩, -, φ, hφ, hlim⟩ :=
      (isCompact_univ (X := X × X)).tendsto_subseq
        (x := fun n ↦ (gseq n • x, gseq n • y)) (fun _ ↦ mem_univ _)
    have hlim_x : Tendsto (fun n ↦ gseq (φ n) • x) atTop (𝓝 x') :=
      (continuous_fst.tendsto _).comp hlim
    have hlim_y : Tendsto (fun n ↦ gseq (φ n) • y) atTop (𝓝 y') :=
      (continuous_snd.tendsto _).comp hlim
    refine ⟨x', y', ?_, ?_, ?_⟩
    · have h1 : Tendsto (fun n ↦ π (gseq (φ n) • x)) atTop (𝓝 (π x')) :=
        (hπ.1.tendsto _).comp hlim_x
      have h2 : Tendsto (fun n ↦ π (gseq (φ n) • y)) atTop (𝓝 (π y')) :=
        (hπ.1.tendsto _).comp hlim_y
      have hEq : ∀ n, π (gseq (φ n) • x) = π (gseq (φ n) • y) := fun n ↦ by
        rw [hπ.2.2, hπ.2.2, hπxy]
      simp only [hEq] at h1
      exact tendsto_nhds_unique h1 h2
    · have hdist : Tendsto (fun n ↦ dist (gseq (φ n) • x) (gseq (φ n) • y))
          atTop (𝓝 (dist x' y')) :=
        hlim_x.dist hlim_y
      exact ge_of_tendsto hdist (Eventually.of_forall fun n ↦ (hg_gt (φ n)).le)
    · intro g hg
      have hdist_g : Tendsto (fun n ↦ dist (g • (gseq (φ n) • x)) (g • (gseq (φ n) • y)))
          atTop (𝓝 (dist (g • x') (g • y'))) :=
        ((continuous_const_smul g).tendsto _ |>.comp hlim_x).dist
          ((continuous_const_smul g).tendsto _ |>.comp hlim_y)
      have hpos : 0 < -⟪intLatticeToEuclidean g, v⟫ := neg_pos.mpr hg
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-⟪intLatticeToEuclidean g, v⟫))
      refine le_of_tendsto hdist_g ?_
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hφn : (N : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (hn.trans (hφ.id_le n))
      have hsmall : 1 / ((φ n : ℝ) + 1) < -⟪intLatticeToEuclidean g, v⟫ := by
        have hpos1 : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos1]
        have h1 : 1 / (-⟪intLatticeToEuclidean g, v⟫) < (φ n : ℝ) + 1 := by linarith
        have h2 := (div_lt_iff₀ hpos).mp h1
        linarith
      have hinner_lt : ⟪intLatticeToEuclidean (g * gseq (φ n)), v⟫ < c := by
        rw [intLatticeToEuclidean_mul, inner_add_left]
        linarith [hg_lt (φ n)]
      by_contra hgt
      push Not at hgt
      rw [← mul_smul, ← mul_smul] at hgt
      have hmemS : ⟪intLatticeToEuclidean (g * gseq (φ n)), v⟫ ∈ S :=
        ⟨g * gseq (φ n), hgt, rfl⟩
      exact not_lt_of_ge (csInf_le hSbdd hmemS) hinner_lt
  · rintro ⟨x, y, hπxy, hge, hle⟩
    refine ⟨hv, x, y, ?_, hπxy, hle⟩
    intro heq
    subst heq
    rw [dist_self] at hge
    linarith

/-- **Lemma 5.2 (`lem:BLclosdness`), first part**: For every $\varepsilon > 0$ and every factor
map $\pi : (X, T, \mathbb{Z}^d) \to (Y, S, \mathbb{Z}^d)$, the set
$\mathrm{ND}_{\ell_2}(X, \varepsilon, \pi)$ is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_ndEps
    {π : X → Y} (hπ : IsFactorMap (IntLattice d) π) {ε : ℝ} (hε : 0 < ε) :
    IsClosed (ndEps (d := d) π ε) := by
  by_cases hsep : ∀ x y : X, x ≠ y → π x = π y → ∃ g : IntLattice d, ε < dist (g • x) (g • y)
  · rw [← isSeqClosed_iff_isClosed]
    intro vseq v hvseq hlim_v
    have hv_sphere : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      (isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := 1)).isSeqClosed
        (fun n ↦ (hvseq n).1) hlim_v
    rw [mem_ndEps_iff_exists_ge_eps hπ hε hsep hv_sphere]
    have hex : ∀ n : ℕ, ∃ x y : X, π x = π y ∧ ε ≤ dist x y ∧
        ∀ g : IntLattice d, ⟪intLatticeToEuclidean g, vseq n⟫ < 0 → dist (g • x) (g • y) ≤ ε :=
      fun n ↦ (mem_ndEps_iff_exists_ge_eps hπ hε hsep (hvseq n).1).mp (hvseq n)
    choose xseq yseq hπseq hgeseq hleseq using hex
    obtain ⟨⟨x, y⟩, -, φ, hφ, hlim_xy⟩ :=
      (isCompact_univ (X := X × X)).tendsto_subseq
        (x := fun n ↦ (xseq n, yseq n)) (fun _ ↦ mem_univ _)
    have hlim_x : Tendsto (fun n ↦ xseq (φ n)) atTop (𝓝 x) :=
      (continuous_fst.tendsto _).comp hlim_xy
    have hlim_y : Tendsto (fun n ↦ yseq (φ n)) atTop (𝓝 y) :=
      (continuous_snd.tendsto _).comp hlim_xy
    refine ⟨x, y, ?_, ?_, ?_⟩
    · have h1 : Tendsto (fun n ↦ π (xseq (φ n))) atTop (𝓝 (π x)) := (hπ.1.tendsto _).comp hlim_x
      have h2 : Tendsto (fun n ↦ π (yseq (φ n))) atTop (𝓝 (π y)) := (hπ.1.tendsto _).comp hlim_y
      simp only [hπseq] at h1
      exact tendsto_nhds_unique h1 h2
    · exact ge_of_tendsto (hlim_x.dist hlim_y) (Eventually.of_forall fun n ↦ hgeseq (φ n))
    · intro g hg
      have hinner_lim : Tendsto (fun n ↦ ⟪intLatticeToEuclidean g, vseq (φ n)⟫) atTop
          (𝓝 ⟪intLatticeToEuclidean g, v⟫) :=
        (Continuous.tendsto (continuous_const.inner continuous_id) v).comp
          (hlim_v.comp hφ.tendsto_atTop)
      have hev_lt : ∀ᶠ n in atTop, ⟪intLatticeToEuclidean g, vseq (φ n)⟫ < 0 :=
        hinner_lim.eventually (Iio_mem_nhds hg)
      have hdist_lim : Tendsto (fun n ↦ dist (g • xseq (φ n)) (g • yseq (φ n))) atTop
          (𝓝 (dist (g • x) (g • y))) :=
        ((continuous_const_smul g).tendsto _ |>.comp hlim_x).dist
          ((continuous_const_smul g).tendsto _ |>.comp hlim_y)
      refine le_of_tendsto hdist_lim ?_
      filter_upwards [hev_lt] with n hn
      exact hleseq (φ n) g hn
  · push Not at hsep
    obtain ⟨x, y, hne, hπxy, hle⟩ := hsep
    have heq : ndEps (d := d) π ε = Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      ext v
      exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, x, y, hne, hπxy, fun g _ ↦ hle g⟩⟩
    rw [heq]
    exact isClosed_sphere

/-- **Lemma 5.2 (`lem:BLclosdness`), second part**: The set $\mathrm{ND}_{\ell_2}(X, \pi)$ of
$\pi$-nondeterministic unit vectors is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_ndSet
    {π : X → Y} (hπ : IsFactorMap (IntLattice d) π) :
    IsClosed (ndSet (d := d) π) := by
  exact isClosed_iInter fun ε ↦ isClosed_ndEps hπ ε.2

/-- The set $\mathrm{ND}_{\ell_2}(X, \pi)$ is compact. -/
theorem isCompact_ndSet
    {π : X → Y} (hπ : IsFactorMap (IntLattice d) π) :
    IsCompact (ndSet (d := d) π) :=
  (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset
    (isClosed_ndSet hπ) (ndSet_subset_sphere π)

end Closedness

section NonExpansiveCorollary

variable {d : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
  [MulAction (IntLattice d) X] [ContinuousConstSMul (IntLattice d) X]

/-- **Corollary (Section 5, line 759)**: Every infinite topological dynamical system
$(X, T, \mathbb{Z}^d)$ with $d \ge 1$ is non-$H$-expansive for some $\ell_2$ open half-space
$H = \{g \in \mathbb{Z}^d : \langle g, v \rangle < 0\}$. -/
theorem exists_nonexpansive_l2_halfSpace (hd : 0 < d) [Infinite X] :
    ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ¬ IsExpansiveAlong (IntLattice d) (X := X) (latticeHalfSpace v) := by
  let _ : MulAction (IntLattice d) Unit :=
    { smul := fun _ _ ↦ ()
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have hπ : IsFactorMap (IntLattice d) (fun _ : X ↦ ()) :=
    ⟨continuous_const, fun () ↦ let ⟨x⟩ := (inferInstance : Nonempty X); ⟨x, rfl⟩,
      fun _ _ ↦ rfl⟩
  have hnotbd : ¬ IsBoundedToOne (fun _ : X ↦ ()) := by
    rintro ⟨N, hN⟩
    have hfin : (Set.univ : Set X).Finite := by
      simpa only [Set.preimage_const_of_mem (Set.mem_singleton ())] using (hN ()).1
    exact Set.infinite_univ hfin
  have hnoncomp : ¬ CompactSpace (IntLattice d) := by
    intro hcomp
    have hfin : (Set.univ : Set (IntLattice d)).Finite :=
      isCompact_univ.finite_of_discrete
    have hinf : Infinite (IntLattice d) := by
      refine Infinite.of_injective (fun n : ℕ ↦
        (⟨Pi.single ⟨0, hd⟩ (n : ℤ)⟩ : IntLattice d)) ?_
      intro m n hEq
      have h1 := congr_arg (fun g : IntLattice d ↦ g.toFun ⟨0, hd⟩) hEq
      simp only [Pi.single_eq_same] at h1
      exact_mod_cast h1
    exact Set.infinite_univ hfin
  have : ContinuousSMul (IntLattice d) X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g ↦ continuous_const_smul g⟩
  have hne_eps : ∀ n : ℕ, (ndEps (d := d) (fun _ : X ↦ ()) (1 / ((n : ℝ) + 1))).Nonempty := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hres := isBoundedToOne_or_exists_asymptotic_pair_rel (G := IntLattice d)
      (intLattice_isRightInvariantDist d) hnoncomp hπ
    rcases hres with hbd | hall
    · exact (hnotbd hbd).elim
    · obtain ⟨j, hj, x, y, hpair⟩ := hall (1 / ((n : ℝ) + 1)) hpos
      obtain ⟨v, hv, -, hhb⟩ := exists_unit_vec_horofunction_eq_inner hj
      rw [hhb] at hpair
      exact ⟨v, hv, x, y, hpair⟩
  have hcompact_0 : IsCompact (ndEps (d := d) (fun _ : X ↦ ()) (1 / ((0 : ℕ) + 1 : ℝ))) :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset
      (isClosed_ndEps hπ (by positivity)) (fun _ hv ↦ hv.1)
  have hanti : ∀ i : ℕ, ndEps (d := d) (fun _ : X ↦ ()) (1 / (((i + 1 : ℕ) : ℝ) + 1)) ⊆
      ndEps (d := d) (fun _ : X ↦ ()) (1 / ((i : ℝ) + 1)) := by
    intro i
    refine ndEps_mono ?_
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ ↦ ndEps (d := d) (fun _ : X ↦ ()) (1 / ((n : ℝ) + 1)))
    hanti hne_eps hcompact_0 (fun n ↦ isClosed_ndEps hπ (by positivity))
  have hv_mem : ∀ n : ℕ, v ∈ ndEps (d := d) (fun _ : X ↦ ()) (1 / ((n : ℝ) + 1)) :=
    mem_iInter.mp hv
  refine ⟨v, (hv_mem 0).1, ?_⟩
  rw [not_isExpansiveAlong_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨-, x, y, hne, -, hle⟩ := hv_mem n
  exact ⟨x, y, hne, fun g hg ↦ (hle g hg).trans hn.le⟩

end NonExpansiveCorollary

/-! ### Half-Space and Empty Intersection Theorems (`theo:half_space_nonexpansive`) -/

section HalfSpaceTheorem

variable {d : ℕ} {X Y : Type*} [MetricSpace X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y]
  [MulAction (IntLattice d) X] [ContinuousConstSMul (IntLattice d) X]
  [MulAction (IntLattice d) Y]

/-- **Theorem 5.5 (`theo:half_space_nonexpansive`)**: Let
$\pi : (X, T, \mathbb{Z}^d) \to (Y, S, \mathbb{Z}^d)$ be a factor map that is not bounded to one.
Then for every nonzero $c \in \mathbb{R}^d$, the closed half-space
$\{x \in \mathbb{R}^d : \langle x, c \rangle \ge 0\}$ contains a $\pi$-nondeterministic vector
$v \in \mathrm{ND}_{\ell_2}(X, \pi)$. -/
theorem ndSet_inter_closedHalfSpace_nonempty
    {π : X → Y} (hπ : IsFactorMap (IntLattice d) π) (hnotbd : ¬ IsBoundedToOne π)
    {c : EuclideanSpace ℝ (Fin d)} (hc : c ≠ 0) :
    (ndSet (d := d) π ∩ {x : EuclideanSpace ℝ (Fin d) | 0 ≤ ⟪x, c⟫}).Nonempty := by
  have : ContinuousSMul (IntLattice d) X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g ↦ continuous_const_smul g⟩
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let Hc : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 ≤ ⟪x, c⟫}
  have hHc_closed : IsClosed Hc :=
    isClosed_le continuous_const (continuous_id.inner continuous_const)
  have hne_eps : ∀ ε : ℝ, 0 < ε → (ndEps (d := d) π ε ∩ Hc).Nonempty := by
    intro ε hε
    let kseq : ℕ → IntLattice d := fun n ↦
      ⟨fun i : Fin d ↦ ⌊((n : ℝ) + 1) * c i⌋⟩
    have herr : ∀ n : ℕ,
        ‖intLatticeToEuclidean (kseq n) - (((n : ℝ) + 1) • c)‖ ≤ Real.sqrt d := by
      intro n
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ i : Fin d, ‖(intLatticeToEuclidean (kseq n) - (((n : ℝ) + 1) • c)) i‖ ^ 2
          ≤ ∑ _i : Fin d, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hcoord : (intLatticeToEuclidean (kseq n) - (((n : ℝ) + 1) • c)) i =
                (⌊((n : ℝ) + 1) * c i⌋ : ℝ) - (((n : ℝ) + 1) * c i) := by
              simp [kseq, PiLp.sub_apply, intLatticeToEuclidean_apply, PiLp.smul_apply]
            rw [hcoord, Real.norm_eq_abs, sq_abs]
            have h1 : -1 < (⌊((n : ℝ) + 1) * c i⌋ : ℝ) - (((n : ℝ) + 1) * c i) := by
              linarith [Int.sub_one_lt_floor (((n : ℝ) + 1) * c i)]
            have h2 : (⌊((n : ℝ) + 1) * c i⌋ : ℝ) - (((n : ℝ) + 1) * c i) ≤ 0 := by
              linarith [Int.floor_le (((n : ℝ) + 1) * c i)]
            nlinarith
        _ = d := by simp
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.sqrt d / ‖c‖)
    have hk_ne : ∀ n ≥ N₀, kseq n ≠ (1 : IntLattice d) := by
      intro n hn heq
      have hzero : intLatticeToEuclidean (kseq n) = 0 := by
        rw [heq, intLatticeToEuclidean_one]
      have hnorm : ‖intLatticeToEuclidean (kseq n) - (((n : ℝ) + 1) • c)‖ =
          ((n : ℝ) + 1) * ‖c‖ := by
        rw [hzero, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : Real.sqrt d < ((n : ℝ) + 1) * ‖c‖ := by
        have hNn : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hlt : Real.sqrt d / ‖c‖ < (n : ℝ) + 1 := by linarith
        exact (div_lt_iff₀ hc_pos).mp hlt
      linarith [herr n]
    have hk_unbdd : ∀ n ≥ N₀,
        ¬ Bornology.IsBounded (Subgroup.zpowers (kseq n) : Set (IntLattice d)) := by
      intro n hn hbdd
      rw [Metric.isBounded_iff_subset_closedBall (1 : IntLattice d)] at hbdd
      obtain ⟨R, hR⟩ := hbdd
      have hknorm : 0 < ‖intLatticeToEuclidean (kseq n)‖ := by
        rw [norm_pos_iff]
        intro h0
        exact hk_ne n hn (intLatticeToEuclidean_injective d (by simpa using h0))
      obtain ⟨m, hm⟩ := exists_nat_gt (R / ‖intLatticeToEuclidean (kseq n)‖)
      have hmem : kseq n ^ (m : ℤ) ∈ (Subgroup.zpowers (kseq n) : Set (IntLattice d)) := ⟨m, rfl⟩
      have hle : dist (kseq n ^ (m : ℤ)) (1 : IntLattice d) ≤ R :=
        Metric.mem_closedBall.mp (hR hmem)
      rw [intLattice_dist_one_eq_norm, intLatticeToEuclidean_zpow, norm_smul,
        Real.norm_of_nonneg (by positivity)] at hle
      have hlt : R < (m : ℝ) * ‖intLatticeToEuclidean (kseq n)‖ := (div_lt_iff₀ hknorm).mp hm
      have hcast : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
      rw [hcast] at hle
      linarith
    have hex_v : ∀ n : ℕ, ∃ v ∈ ndEps (d := d) π ε,
        0 ≤ ⟪intLatticeToEuclidean (kseq (n + N₀)), v⟫ := by
      intro n
      obtain ⟨j, hj, hknot, x, y, hpair⟩ :=
        exists_directed_asymptotic_pair_rel (G := IntLattice d)
          (intLattice_isRightInvariantDist d) (intLattice_dist_inv d) hπ hnotbd
          (hk_unbdd (n + N₀) (Nat.le_add_left N₀ n)) hε
      obtain ⟨v, hv, -, hhb⟩ := exists_unit_vec_horofunction_eq_inner hj
      rw [hhb] at hknot hpair
      simp only [mem_latticeHalfSpace_iff, not_lt] at hknot
      exact ⟨v, ⟨hv, x, y, hpair⟩, hknot⟩
    choose vseq hv_nd hv_inner using hex_v
    obtain ⟨v, -, φ, hφ, hlim_v⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).tendsto_subseq (fun n ↦ (hv_nd n).1)
    have hv_mem : v ∈ ndEps (d := d) π ε :=
      (isClosed_ndEps hπ hε).isSeqClosed (fun n ↦ hv_nd (φ n)) hlim_v
    have hscaled : Tendsto (fun n ↦ (((φ n + N₀ : ℕ) : ℝ) + 1)⁻¹ •
        intLatticeToEuclidean (kseq (φ n + N₀))) atTop (𝓝 c) := by
      have hinv_zero : Tendsto (fun n ↦ (((φ n + N₀ : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        have hnat : Tendsto (fun n ↦ ((φ n + N₀ : ℕ) : ℝ) + 1) atTop atTop :=
          (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).comp
            ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)
        exact tendsto_inv_atTop_zero.comp hnat
      have herr_lim : Tendsto (fun n ↦ (((φ n + N₀ : ℕ) : ℝ) + 1)⁻¹ •
          (intLatticeToEuclidean (kseq (φ n + N₀)) -
            (((φ n + N₀ : ℕ) : ℝ) + 1) • c)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hzero : Tendsto (fun n ↦ (((φ n + N₀ : ℕ) : ℝ) + 1)⁻¹ * Real.sqrt d)
            atTop (𝓝 0) := by
          simpa only [zero_mul] using hinv_zero.mul_const (Real.sqrt d)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (herr (φ n + N₀)) (by positivity)
      have hsum := herr_lim.add (tendsto_const_nhds (x := c))
      rw [zero_add] at hsum
      refine hsum.congr fun n ↦ ?_
      have hne : (((φ n + N₀ : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      rw [smul_sub, inv_smul_smul₀ hne, sub_add_cancel]
    have hinner_lim : Tendsto (fun n ↦ ⟪(((φ n + N₀ : ℕ) : ℝ) + 1)⁻¹ •
        intLatticeToEuclidean (kseq (φ n + N₀)), vseq (φ n)⟫) atTop (𝓝 ⟪c, v⟫) :=
      hscaled.inner hlim_v
    have hcv_nonneg : 0 ≤ ⟪c, v⟫ := by
      refine ge_of_tendsto hinner_lim (Eventually.of_forall fun n ↦ ?_)
      rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_nonneg (by positivity) (hv_inner (φ n))
    refine ⟨v, hv_mem, ?_⟩
    change 0 ≤ ⟪v, c⟫
    rwa [real_inner_comm]
  have hanti : ∀ i : ℕ, ndEps (d := d) π (1 / (((i + 1 : ℕ) : ℝ) + 1)) ∩ Hc ⊆
      ndEps (d := d) π (1 / ((i : ℝ) + 1)) ∩ Hc := by
    intro i
    refine Set.inter_subset_inter_left Hc (ndEps_mono ?_)
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hclosed_n : ∀ n : ℕ, IsClosed (ndEps (d := d) π (1 / ((n : ℝ) + 1)) ∩ Hc) :=
    fun n ↦ (isClosed_ndEps hπ (by positivity)).inter hHc_closed
  have hcomp0 : IsCompact (ndEps (d := d) π (1 / ((0 : ℕ) + 1 : ℝ)) ∩ Hc) :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset
      (hclosed_n 0) (fun _ h ↦ h.1.1)
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ ↦ ndEps (d := d) π (1 / ((n : ℝ) + 1)) ∩ Hc)
    hanti (fun n ↦ hne_eps (1 / ((n : ℝ) + 1)) (by positivity)) hcomp0 hclosed_n
  have hv_all : ∀ n : ℕ, v ∈ ndEps (d := d) π (1 / ((n : ℝ) + 1)) ∧ v ∈ Hc :=
    fun n ↦ mem_iInter.mp hv n
  refine ⟨v, ?_, (hv_all 0).2⟩
  rw [mem_ndSet_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ndEps_mono hn.le (hv_all n).1

/-- **Corollary 5.6 (`cor:half_space_Z2`), first part**: If
$\pi : (X, T, \mathbb{Z}^d) \to (Y, S, \mathbb{Z}^d)$ is not bounded to one ($d \ge 1$), then
the origin $0 \in \mathbb{R}^d$ belongs to the convex hull of $\mathrm{ND}_{\ell_2}(X, \pi)$. -/
theorem zero_mem_convexHull_ndSet
    (hd : 0 < d) {π : X → Y} (hπ : IsFactorMap (IntLattice d) π) (hnotbd : ¬ IsBoundedToOne π) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (ndSet (d := d) π) := by
  by_contra hnot
  have hcomp : IsCompact (convexHull ℝ (ndSet (d := d) π)) := (isCompact_ndSet hπ).convexHull
  have hconv : Convex ℝ (convexHull ℝ (ndSet (d := d) π)) := convex_convexHull ℝ _
  obtain ⟨f, u, hfu, hf_gt⟩ := geometric_hahn_banach_point_closed hconv hcomp.isClosed hnot
  let c : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (-f)
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hf0 : f = 0 := by
      have h1 := congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) hc0
      simp only [c, LinearIsometryEquiv.apply_symm_apply, map_zero, neg_eq_zero] at h1
      exact h1
    have hnd_ne : (ndSet (d := d) π).Nonempty := by
      let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
      have he0 : e0 ≠ 0 := by
        intro h0
        have := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w ⟨0, hd⟩) h0
        simp [e0] at this
      obtain ⟨v, hv, -⟩ := ndSet_inter_closedHalfSpace_nonempty hπ hnotbd he0
      exact ⟨v, hv⟩
    obtain ⟨v, hv⟩ := hnd_ne
    have hlt := hf_gt v (subset_convexHull ℝ _ hv)
    simp only [hf0, zero_apply] at hfu hlt
    linarith
  obtain ⟨v, hv, hv_ge⟩ := ndSet_inter_closedHalfSpace_nonempty hπ hnotbd hc_ne
  have hv_ge' : 0 ≤ ⟪v, c⟫ := hv_ge
  have hlt := hf_gt v (subset_convexHull ℝ _ hv)
  have hinner : ⟪v, c⟫ = -f v := by
    rw [real_inner_comm]
    simpa only [c, neg_apply] using
      InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
        (x := v) (y := -f)
  have hf0 : f 0 = 0 := map_zero f
  linarith

/-- **Corollary 5.6 (`cor:half_space_Z2`), second part**: Under the hypotheses of
`zero_mem_convexHull_ndSet`, the intersection of all $\pi$-nonexpansive $\ell_2$ open
half-spaces is empty:
$$\bigcap_{v \in \mathrm{ND}_{\ell_2}(X, \pi)} \{y \in \mathbb{R}^d : \langle y, v \rangle < 0\}
= \emptyset.$$ -/
theorem iInter_openHalfSpace_ndSet_eq_empty
    (hd : 0 < d) {π : X → Y} (hπ : IsFactorMap (IntLattice d) π) (hnotbd : ¬ IsBoundedToOne π) :
    (⋂ v ∈ ndSet (d := d) π, openHalfSpace v) = ∅ := by
  ext y
  simp only [mem_iInter, mem_openHalfSpace_iff, mem_empty_iff_false, iff_false, not_forall]
  by_contra h
  push Not at h
  have hzero := zero_mem_convexHull_ndSet hd hπ hnotbd
  have hsub : ndSet (d := d) π ⊆ {v : EuclideanSpace ℝ (Fin d) | ⟪y, v⟫ < 0} :=
    fun v hv ↦ h v hv
  have hconv_half : Convex ℝ {v : EuclideanSpace ℝ (Fin d) | ⟪y, v⟫ < 0} := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, inner_add_right, inner_smul_right] at hv₁ hv₂ ⊢
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hv₂
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * ⟪y, v₁⟫ < 0 := mul_neg_of_pos_of_neg ha_pos hv₁
      have h2 : b * ⟪y, v₂⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hv₂.le
      linarith
  have hmem : (0 : EuclideanSpace ℝ (Fin d)) ∈ {v : EuclideanSpace ℝ (Fin d) | ⟪y, v⟫ < 0} :=
    convexHull_min hsub hconv_half hzero
  simp only [Set.mem_ofPred_eq, inner_zero_right, lt_self_iff_false] at hmem

end HalfSpaceTheorem

section TrivialHalfSpaceTheorem

variable {d : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
  [MulAction (IntLattice d) X] [ContinuousConstSMul (IntLattice d) X]

/-- **Theorem 1.3 (`Thm:intro2`)**: For any infinite topological dynamical system
$(X, T, \mathbb{Z}^d)$ ($d \ge 1$), the intersection of all its nonexpansive $\ell_2$ open
half-spaces is empty. -/
theorem iInter_openHalfSpace_ndSet_trivial_eq_empty (hd : 0 < d) [Infinite X] :
    let _ : MulAction (IntLattice d) Unit :=
      { smul := fun _ _ ↦ ()
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    (⋂ v ∈ ndSet (d := d) (fun _ : X ↦ ()), openHalfSpace v) = ∅ := by
  intro _
  have hπ : IsFactorMap (IntLattice d) (fun _ : X ↦ ()) :=
    ⟨continuous_const, fun () ↦ let ⟨x⟩ := (inferInstance : Nonempty X); ⟨x, rfl⟩,
      fun _ _ ↦ rfl⟩
  have hnotbd : ¬ IsBoundedToOne (fun _ : X ↦ ()) := by
    rintro ⟨N, hN⟩
    have hfin : (Set.univ : Set X).Finite := by
      simpa only [Set.preimage_const_of_mem (Set.mem_singleton ())] using (hN ()).1
    exact Set.infinite_univ hfin
  exact iInter_openHalfSpace_ndSet_eq_empty hd hπ hnotbd

end TrivialHalfSpaceTheorem

end Papers.arxiv_2210_00115
