module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.Geometry.Sphere.Covering
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import PaperLib.Geometry.Sphere.Slerp
import PaperLib.Topology.BorsukUlam.KuhnParity

/-!
# Borsuk Graphs, $\delta$-Approximations, and Borsuk Walks

Under standard Lean axioms, this module formalizes the Borsuk graph
$\mathrm{BG}(n, \varepsilon)$, its $\delta$-approximations, its chromatic number and
odd-cycle-freeness properties, and Borsuk walks from Maya Sankar, *Homotopy and the Homomorphism
Threshold of Odd Cycles* (`arXiv:2206.07525v1`), §1.2 (lines 199–204) and §5 (lines 729–766).

## Main declarations

* Spherical metric: `Sphere`, `sphereAngle`, `sphereAngle_triangle`, and metric/continuity API.
* Borsuk graph & odd-cycle freeness: `borsukGraph`, `borsukAlt`,
  `sphereAngle_borsukAlt_lt_of_pos`, `borsukGraph_not_exists_odd_walk_le`,
  `borsukGraph_cycleFree_of_le`, `borsukGraph_induce_cycleFree_of_le`,
  `borsukGraph_eq_top_of_pi_lt`.
* $\delta$-approximations (`\label{dfn:BG-approx}`): `IsBorsukApproxSet`, `nearestApproxVertex`.
* Chromatic bounds (`\label{prop:approx-chi}`): `borsukGraph_not_colorable`,
  `borsukGraph_chromaticNumber_ge`, `isBorsukApprox_not_colorable`,
  `isBorsukApprox_chromaticNumber_ge`, `prop_approx_chi_counterexample_of_two_pi`.
* Borsuk walks (`\label{dfn:borsuk-walk}`): `borsukWalk`, `borsukWalkOfAngle`, `borsukApproxWalk`,
  `borsukApproxWalkOfAngle`, `unflipWalk`, `exists_unflipWalk`.

## Formalization notes

* Proposition 5.2 (§5, lines 742–754 of `arXiv:2206.07525v1`): sending $x \in S^n$ to a
  closest vertex $\phi(x) \in V$ and concluding adjacency from
  $d(\phi(x), -\phi(y)) < \varepsilon$ fails when $\phi(x) = \phi(y)$ and $\varepsilon > \pi$
  (simple graphs have no loops). At $n = 2$, $\varepsilon = 2\pi$, $\delta = 3\pi / 4$,
  $V = \{e_0, -e_0\}$, all stated hypotheses hold while $\chi(G) = 2 < 4$
  (`prop_approx_chi_counterexample_of_two_pi`). Adding $\varepsilon \le \pi$ repairs the bound
  (`isBorsukApprox_chromaticNumber_ge`).
-/

public section

namespace Papers.arxiv_2206_07525

open SimpleGraph
open scoped RealInnerProductSpace

noncomputable section

/-! ### 1. Unit Sphere Carrier and Spherical Metric -/

/-- The `n`-dimensional Euclidean unit sphere $S^n \subset \mathbb{R}^{n + 1}$. -/
abbrev Sphere (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Canonical basepoint `(1, 0, ..., 0)` on `Sphere n`. -/
def sphereBasePoint (n : ℕ) : Sphere n := ⟨EuclideanSpace.single 0 1, by simp⟩

lemma sphereBasePoint_def (n : ℕ) :
    sphereBasePoint n = ⟨EuclideanSpace.single 0 1, by simp⟩ := by rfl

@[simp] lemma coe_sphereBasePoint (n : ℕ) :
    ((sphereBasePoint n : Sphere n) : EuclideanSpace ℝ (Fin (n + 1))) =
      EuclideanSpace.single 0 1 := by rfl

/-- Every unit sphere `Sphere n` is nonempty. -/
lemma sphere_nonempty (n : ℕ) : Nonempty (Sphere n) := ⟨sphereBasePoint n⟩

section SphereAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spherical geodesic distance `sphereAngle x y` equal to
`InnerProductGeometry.angle (x : E) (y : E)`. -/
def sphereAngle (x y : Metric.sphere (0 : E) 1) : ℝ := InnerProductGeometry.angle (x : E) (y : E)

lemma sphereAngle_def (x y : Metric.sphere (0 : E) 1) :
    sphereAngle x y = InnerProductGeometry.angle (x : E) (y : E) := by rfl

omit [InnerProductSpace ℝ E] in
private lemma coe_unitSphere_ne_zero (x : Metric.sphere (0 : E) 1) : (x : E) ≠ 0 := fun h ↦ by
  have hnorm := norm_eq_of_mem_sphere x; rw [h, norm_zero] at hnorm; exact zero_ne_one hnorm

@[simp] lemma sphereAngle_self (x : Metric.sphere (0 : E) 1) : sphereAngle x x = 0 :=
  InnerProductGeometry.angle_self (coe_unitSphere_ne_zero x)
@[simp] lemma sphereAngle_neg_neg (x y : Metric.sphere (0 : E) 1) :
    sphereAngle (-x) (-y) = sphereAngle x y := by
  simp [sphereAngle, coe_neg_sphere, InnerProductGeometry.angle_neg_neg]
lemma sphereAngle_comm (x y : Metric.sphere (0 : E) 1) : sphereAngle x y = sphereAngle y x :=
  InnerProductGeometry.angle_comm _ _
lemma sphereAngle_nonneg (x y : Metric.sphere (0 : E) 1) : 0 ≤ sphereAngle x y :=
  InnerProductGeometry.angle_nonneg _ _
lemma sphereAngle_le_pi (x y : Metric.sphere (0 : E) 1) : sphereAngle x y ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi _ _
lemma sphereAngle_neg_right (x y : Metric.sphere (0 : E) 1) :
    sphereAngle x (-y) = Real.pi - sphereAngle x y := by
  simp [sphereAngle, coe_neg_sphere, InnerProductGeometry.angle_neg_right]
lemma sphereAngle_neg_left (x y : Metric.sphere (0 : E) 1) :
    sphereAngle (-x) y = Real.pi - sphereAngle x y := by
  simp [sphereAngle, coe_neg_sphere, InnerProductGeometry.angle_neg_left]
@[simp] lemma sphereAngle_self_neg (x : Metric.sphere (0 : E) 1) :
    sphereAngle x (-x) = Real.pi := by rw [sphereAngle_neg_right, sphereAngle_self, sub_zero]
@[simp] lemma sphereAngle_neg_self (x : Metric.sphere (0 : E) 1) :
    sphereAngle (-x) x = Real.pi := by rw [sphereAngle_neg_left, sphereAngle_self, sub_zero]

lemma sphereAngle_eq_arccos_inner (x y : Metric.sphere (0 : E) 1) :
    sphereAngle x y = Real.arccos ⟪(x : E), (y : E)⟫ := by
  rw [sphereAngle, InnerProductGeometry.angle, norm_eq_of_mem_sphere x,
    norm_eq_of_mem_sphere y, mul_one, div_one]

lemma cos_sphereAngle (x y : Metric.sphere (0 : E) 1) :
    Real.cos (sphereAngle x y) = ⟪(x : E), (y : E)⟫ := by
  rw [sphereAngle_eq_arccos_inner]
  exact Real.cos_arccos (Metric.inner_unitSphere_mem_Icc x y).1
    (Metric.inner_unitSphere_mem_Icc x y).2

lemma sphereAngle_eq_zero_iff (x y : Metric.sphere (0 : E) 1) : sphereAngle x y = 0 ↔ x = y := by
  rw [sphereAngle_eq_arccos_inner, Metric.arccos_inner_eq_zero_iff]
lemma sphereAngle_eq_pi_iff (x y : Metric.sphere (0 : E) 1) :
    sphereAngle x y = Real.pi ↔ x = -y := by
  rw [sphereAngle_eq_arccos_inner, Metric.arccos_inner_eq_pi_iff]
lemma sphereAngle_le_pi_div_two_mul_norm_sub (x y : Metric.sphere (0 : E) 1) :
    sphereAngle x y ≤ (Real.pi / 2) * ‖(x : E) - (y : E)‖ :=
  sphereAngle_eq_arccos_inner x y ▸ Metric.arccos_inner_le_pi_div_two_mul_norm_sub x y
lemma norm_sub_le_sphereAngle (x y : Metric.sphere (0 : E) 1) :
    ‖(x : E) - (y : E)‖ ≤ sphereAngle x y :=
  InnerProductGeometry.norm_sub_le_angle (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)

lemma continuous_sphereAngle :
    Continuous fun p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
      sphereAngle p.1 p.2 := by
  simp_rw [sphereAngle_eq_arccos_inner]
  exact Real.continuous_arccos.comp
    ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))

/-- Spherical triangle inequality: `sphereAngle x z ≤ sphereAngle x y + sphereAngle y z`. -/
theorem sphereAngle_triangle (x y z : Metric.sphere (0 : E) 1) :
    sphereAngle x z ≤ sphereAngle x y + sphereAngle y z := by
  set α := sphereAngle x y; set β := sphereAngle y z; set γ := sphereAngle x z
  rcases le_or_gt Real.pi (α + β) with hpi | hlt
  · exact (sphereAngle_le_pi x z).trans hpi
  · have hIcc (a b : Metric.sphere (0 : E) 1) : sphereAngle a b ∈ Set.Icc 0 Real.pi :=
      ⟨sphereAngle_nonneg a b, sphereAngle_le_pi a b⟩
    have hunit (w : Metric.sphere (0 : E) 1) : ⟪(w : E), (w : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere w, one_pow]
    have hproj (a : Metric.sphere (0 : E) 1) :
        ‖(a : E) - ⟪(a : E), (y : E)⟫ • (y : E)‖ = Real.sin (sphereAngle a y) := by
      rw [← sq_eq_sq₀ (norm_nonneg _)
        (Real.sin_nonneg_of_nonneg_of_le_pi (hIcc a y).1 (hIcc a y).2),
        ← real_inner_self_eq_norm_sq]
      have hay : ⟪(a : E), (y : E)⟫ = Real.cos (sphereAngle a y) := (cos_sphereAngle a y).symm
      have hya : ⟪(y : E), (a : E)⟫ = Real.cos (sphereAngle a y) := by
        rw [real_inner_comm, cos_sphereAngle]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hunit a, hunit y, hay, hya]
      linarith [Real.sin_sq_add_cos_sq (sphereAngle a y)]
    let u : E := (x : E) - ⟪(x : E), (y : E)⟫ • (y : E)
    let v : E := (z : E) - ⟪(z : E), (y : E)⟫ • (y : E)
    have huv : ⟪u, v⟫ = Real.cos γ - Real.cos α * Real.cos β := by
      have hxy : ⟪(x : E), (y : E)⟫ = Real.cos α := (cos_sphereAngle x y).symm
      have hyz : ⟪(y : E), (z : E)⟫ = Real.cos β := (cos_sphereAngle y z).symm
      have hzy : ⟪(z : E), (y : E)⟫ = Real.cos β := by rw [real_inner_comm, cos_sphereAngle]
      have hxz : ⟪(x : E), (z : E)⟫ = Real.cos γ := (cos_sphereAngle x z).symm
      simp only [u, v, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hunit y, hxy, hyz, hzy, hxz]
      ring
    have hcs : -(Real.sin α * Real.sin β) ≤ Real.cos γ - Real.cos α * Real.cos β := by
      have h1 := (abs_le.mp (abs_real_inner_le_norm u v)).1
      rwa [hproj x, hproj z, sphereAngle_comm z y, huv] at h1
    have hcos : Real.cos (α + β) ≤ Real.cos γ := by rw [Real.cos_add]; linarith
    by_contra! hgt
    exact not_le_of_gt
      (Real.strictAntiOn_cos ⟨add_nonneg (hIcc x y).1 (hIcc y z).1, hlt.le⟩ (hIcc x z) hgt) hcos

end SphereAngle

/-! ### 2. The Borsuk Graph `BG(n, ε)` and Odd-Cycle Freeness -/

/-- The Borsuk graph $\mathrm{BG}(n, \varepsilon)$ on `Sphere n`: distinct vertices `x, y` are
adjacent iff `sphereAngle x (-y) < ε`. -/
def borsukGraph (n : ℕ) (ε : ℝ) : SimpleGraph (Sphere n) where
  Adj x y := x ≠ y ∧ sphereAngle x (-y) < ε
  symm := ⟨fun x y h ↦ ⟨h.1.symm, by
    rw [← sphereAngle_neg_neg x (-y), neg_neg, sphereAngle_comm] at h; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma borsukGraph_def (n : ℕ) (ε : ℝ) :
    (borsukGraph n ε).Adj = fun x y ↦ x ≠ y ∧ sphereAngle x (-y) < ε := by rfl

@[simp, grind =] lemma borsukGraph_adj (n : ℕ) (ε : ℝ) (x y : Sphere n) :
    (borsukGraph n ε).Adj x y ↔ x ≠ y ∧ sphereAngle x (-y) < ε := by rfl

lemma borsukGraph_adj_iff_of_le_pi {n : ℕ} {ε : ℝ} (hε : ε ≤ Real.pi) {x y : Sphere n} :
    (borsukGraph n ε).Adj x y ↔ sphereAngle x (-y) < ε := by
  rw [borsukGraph_adj, and_iff_right_iff_imp]
  intro hlt heq; subst heq; rw [sphereAngle_self_neg] at hlt; linarith

lemma borsukGraph_adj_neg_symm (n : ℕ) (ε : ℝ) (x y : Sphere n) :
    (borsukGraph n ε).Adj (-x) (-y) ↔ (borsukGraph n ε).Adj x y := by
  simp only [borsukGraph_adj, ne_eq, neg_inj, neg_neg]; rw [← sphereAngle_neg_neg (-x) y, neg_neg]

lemma borsukGraph_eq_top_of_pi_lt {n : ℕ} {ε : ℝ} (hε : Real.pi < ε) : borsukGraph n ε = ⊤ := by
  ext x y; simp only [borsukGraph_adj, top_adj, and_iff_left_iff_imp]
  exact fun _ ↦ (sphereAngle_le_pi x (-y)).trans_lt hε

/-- Alternating antipodal flip `(-1)^i • x` on `Metric.sphere (0 : E) 1`. -/
def borsukAlt {E : Type*} [NormedAddCommGroup E] (i : ℕ) (x : Metric.sphere (0 : E) 1) :
    Metric.sphere (0 : E) 1 := if i % 2 = 0 then x else -x

lemma borsukAlt_def {E : Type*} [NormedAddCommGroup E] (i : ℕ) (x : Metric.sphere (0 : E) 1) :
    borsukAlt i x = if i % 2 = 0 then x else -x := by rfl

section BorsukAlt
variable {E : Type*} [NormedAddCommGroup E]

@[simp] lemma borsukAlt_zero (x : Metric.sphere (0 : E) 1) : borsukAlt 0 x = x := by rfl
@[simp] lemma borsukAlt_one (x : Metric.sphere (0 : E) 1) : borsukAlt 1 x = -x := by rfl
lemma borsukAlt_succ (i : ℕ) (x : Metric.sphere (0 : E) 1) :
    borsukAlt (i + 1) x = -borsukAlt i x := by
  simp only [borsukAlt]; rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [Nat.add_mod, h]
@[simp] lemma borsukAlt_neg (i : ℕ) (x : Metric.sphere (0 : E) 1) :
    borsukAlt i (-x) = -borsukAlt i x := by simp only [borsukAlt]; split_ifs <;> rfl
lemma borsukAlt_add (i j : ℕ) (x : Metric.sphere (0 : E) 1) :
    borsukAlt (i + j) x = borsukAlt i (borsukAlt j x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.add_right_comm, borsukAlt_succ, borsukAlt_succ, ih]
@[simp] lemma borsukAlt_borsukAlt (i : ℕ) (x : Metric.sphere (0 : E) 1) :
    borsukAlt i (borsukAlt i x) = x := by simp only [borsukAlt]; split_ifs <;> simp
lemma borsukAlt_even {i : ℕ} (hi : Even i) (x : Metric.sphere (0 : E) 1) : borsukAlt i x = x := by
  simp [borsukAlt, Nat.even_iff.mp hi]
lemma borsukAlt_odd {i : ℕ} (hi : Odd i) (x : Metric.sphere (0 : E) 1) : borsukAlt i x = -x := by
  simp [borsukAlt, Nat.odd_iff.mp hi]
lemma borsukAlt_injective (i : ℕ) :
    Function.Injective (borsukAlt i : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) :=
  fun _ _ h ↦ by simpa using congrArg (borsukAlt i) h
@[simp] lemma sphereAngle_borsukAlt_borsukAlt [InnerProductSpace ℝ E]
    (i : ℕ) (x y : Metric.sphere (0 : E) 1) :
    sphereAngle (borsukAlt i x) (borsukAlt i y) = sphereAngle x y := by
  simp only [borsukAlt]; split_ifs <;> simp
end BorsukAlt

lemma borsukGraph_adj_borsukAlt_iff (n : ℕ) (ε : ℝ) (i : ℕ) (x y : Sphere n) :
    (borsukGraph n ε).Adj (borsukAlt i x) (borsukAlt (i + 1) y) ↔
      x ≠ -y ∧ sphereAngle x y < ε := by
  rw [borsukAlt_succ, borsukGraph_adj, neg_neg, ← borsukAlt_neg i y,
    (borsukAlt_injective i).ne_iff, sphereAngle_borsukAlt_borsukAlt]

/-- Along any nonempty walk `P` from `x` to `y` in `borsukGraph n ε`,
`sphereAngle x (borsukAlt P.length y) < P.length * ε`. -/
theorem sphereAngle_borsukAlt_lt_of_pos {n : ℕ} {ε : ℝ} {x y : Sphere n}
    (P : (borsukGraph n ε).Walk x y) (hpos : 0 < P.length) :
    sphereAngle x (borsukAlt P.length y) < (P.length : ℝ) * ε := by
  induction P with
  | nil => simp at hpos
  | @cons x z y hxz Q ih =>
    rw [borsukGraph_adj] at hxz
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, borsukAlt_succ]
    have htri := sphereAngle_triangle x (-z) (-borsukAlt Q.length y)
    rw [sphereAngle_neg_neg] at htri
    rcases Q with _ | ⟨_, _⟩
    · simp only [Walk.length_nil, Nat.cast_zero, zero_mul, add_zero, borsukAlt_zero,
        sphereAngle_self] at htri ⊢
      simpa using htri.trans_lt hxz.2
    · have hih := ih (by simp); linarith [hxz.2]

/-- Along any walk `P` from `x` to `y` in `borsukGraph n ε`,
`sphereAngle x (borsukAlt P.length y) ≤ P.length * ε`. -/
theorem sphereAngle_borsukAlt_le {n : ℕ} {ε : ℝ} {x y : Sphere n}
    (P : (borsukGraph n ε).Walk x y) :
    sphereAngle x (borsukAlt P.length y) ≤ (P.length : ℝ) * ε := by
  cases P with
  | nil => simp
  | cons _ _ => exact (sphereAngle_borsukAlt_lt_of_pos _ (by simp)).le

/-- Every closed walk of odd length in `borsukGraph n ε` satisfies `π < P.length * ε`. -/
theorem borsukGraph_odd_walk_pi_lt {n : ℕ} {ε : ℝ} {x : Sphere n}
    (P : (borsukGraph n ε).Walk x x) (hodd : Odd P.length) : Real.pi < (P.length : ℝ) * ε := by
  have hlt := sphereAngle_borsukAlt_lt_of_pos P hodd.pos
  rwa [borsukAlt_odd hodd, sphereAngle_self_neg] at hlt

/-- If `m * ε ≤ π`, then `borsukGraph n ε` has no closed walk of odd length `≤ m`. -/
theorem borsukGraph_not_exists_odd_walk_le {n : ℕ} {ε : ℝ} {m : ℕ} (hm : (m : ℝ) * ε ≤ Real.pi) :
    ¬ ∃ (x : Sphere n) (P : (borsukGraph n ε).Walk x x), Odd P.length ∧ P.length ≤ m := by
  rintro ⟨x, P, hodd, hle⟩
  have hpi := borsukGraph_odd_walk_pi_lt P hodd
  rcases le_or_gt ε 0 with hε0 | hε0
  · have : (P.length : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hε0
    linarith [Real.pi_pos]
  · linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hε0.le]

/-- For `r ≥ 1` and `ε ≤ π / (2 * r + 1)`, `borsukGraph n ε` is `C_{2r+1}`-free. -/
theorem borsukGraph_cycleFree_of_le (n : ℕ) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε : ε ≤ Real.pi / (2 * r + 1)) : (cycleGraph (2 * r + 1)).Free (borsukGraph n ε) := by
  rw [SimpleGraph.Free, cycleGraph_isContained_iff (by omega : 2 < 2 * r + 1)]
  rintro ⟨x, P, _, hlen⟩
  have hm : ((2 * r + 1 : ℕ) : ℝ) * ε ≤ Real.pi := by
    push_cast
    exact (mul_le_mul_of_nonneg_left hε (by positivity)).trans_eq
      (mul_div_cancel₀ Real.pi (by positivity))
  exact borsukGraph_not_exists_odd_walk_le hm ⟨x, P, hlen ▸ ⟨r, by omega⟩, hlen.le⟩

/-- For `r ≥ 1` and `ε ≤ π / (2 * r + 1)`, `(borsukGraph n ε).induce V` is `C_{2r+1}`-free. -/
theorem borsukGraph_induce_cycleFree_of_le (n : ℕ) (V : Set (Sphere n)) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : ε ≤ Real.pi / (2 * r + 1)) :
    (cycleGraph (2 * r + 1)).Free ((borsukGraph n ε).induce V) := fun ⟨e⟩ ↦
  borsukGraph_cycleFree_of_le n hr hε
    ⟨⟨⟨fun i ↦ (e i).1, fun h ↦ e.toHom.map_rel h⟩, Subtype.val_injective.comp e.injective'⟩⟩

/-- For `r ≥ 1` and `ε ≤ 1 / (2 * r + 1)`, `borsukGraph n ε` is `C_{2r+1}`-free. -/
theorem borsukGraph_cycleFree_of_le_one_div (n : ℕ) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε : ε ≤ 1 / (2 * r + 1)) : (cycleGraph (2 * r + 1)).Free (borsukGraph n ε) :=
  borsukGraph_cycleFree_of_le n hr <|
    hε.trans (div_le_div_of_nonneg_right (by linarith [Real.two_le_pi]) (by positivity))

/-- For `r ≥ 1` and `ε ≤ 1 / (2 * r + 1)`, `(borsukGraph n ε).induce V` is `C_{2r+1}`-free. -/
theorem borsukGraph_induce_cycleFree_of_le_one_div (n : ℕ) (V : Set (Sphere n)) {r : ℕ}
    (hr : 1 ≤ r) {ε : ℝ} (hε : ε ≤ 1 / (2 * r + 1)) :
    (cycleGraph (2 * r + 1)).Free ((borsukGraph n ε).induce V) :=
  borsukGraph_induce_cycleFree_of_le n V hr <|
    hε.trans (div_le_div_of_nonneg_right (by linarith [Real.two_le_pi]) (by positivity))

/-- If `(2 * r + 1) * ε ≤ π`, then `(borsukGraph n ε).eoddGirth ≥ 2 * r + 3`. -/
theorem borsukGraph_le_eoddGirth (n : ℕ) (r : ℕ) {ε : ℝ}
    (hε : ((2 * r + 1 : ℕ) : ℝ) * ε ≤ Real.pi) :
    ((2 * r + 3 : ℕ) : ℕ∞) ≤ (borsukGraph n ε).eoddGirth := by
  rw [SimpleGraph.le_eoddGirth]; intro x P _ hodd
  have hgt : 2 * r + 1 < P.length := by
    by_contra! hle; exact borsukGraph_not_exists_odd_walk_le hε ⟨x, P, hodd, hle⟩
  obtain ⟨_, _⟩ := hodd; exact ENat.natCast_le_natCast.mpr (by omega)

/-! ### 3. `δ`-Approximations to `BG(n, ε)` -/

/-- A set `V : Set (Sphere n)` is a `δ`-approximation to `borsukGraph n ε` (`dfn:BG-approx`). -/
def IsBorsukApproxSet (n : ℕ) (δ ε : ℝ) (V : Set (Sphere n)) : Prop :=
  1 ≤ n ∧ 0 < δ ∧ δ < ε ∧ V.Finite ∧ (∀ v ∈ V, -v ∈ V) ∧
    ∀ x : Sphere n, ∃ v ∈ V, sphereAngle v x < δ

lemma isBorsukApproxSet_def (n : ℕ) (δ ε : ℝ) (V : Set (Sphere n)) :
    IsBorsukApproxSet n δ ε V ↔
      1 ≤ n ∧ 0 < δ ∧ δ < ε ∧ V.Finite ∧ (∀ v ∈ V, -v ∈ V) ∧
        ∀ x : Sphere n, ∃ v ∈ V, sphereAngle v x < δ := by rfl

namespace IsBorsukApproxSet
variable {n : ℕ} {δ ε : ℝ} {V : Set (Sphere n)}
lemma one_le (h : IsBorsukApproxSet n δ ε V) : 1 ≤ n := h.1
lemma delta_pos (h : IsBorsukApproxSet n δ ε V) : 0 < δ := h.2.1
lemma delta_lt_eps (h : IsBorsukApproxSet n δ ε V) : δ < ε := h.2.2.1
lemma finite (h : IsBorsukApproxSet n δ ε V) : V.Finite := h.2.2.2.1
lemma neg_mem (h : IsBorsukApproxSet n δ ε V) {v : Sphere n} (hv : v ∈ V) : -v ∈ V :=
  h.2.2.2.2.1 v hv
lemma exists_close (h : IsBorsukApproxSet n δ ε V) (x : Sphere n) :
    ∃ v ∈ V, sphereAngle v x < δ := h.2.2.2.2.2 x
lemma nonempty (h : IsBorsukApproxSet n δ ε V) : V.Nonempty :=
  let ⟨v, hv, _⟩ := h.exists_close (sphereBasePoint n); ⟨v, hv⟩
end IsBorsukApproxSet

private lemma exists_nearestApproxVertex {n : ℕ} {δ ε : ℝ} {V : Set (Sphere n)}
    (h : IsBorsukApproxSet n δ ε V) (x : Sphere n) :
    ∃ v ∈ h.finite.toFinset, ∀ w ∈ h.finite.toFinset, sphereAngle v x ≤ sphereAngle w x :=
  h.finite.toFinset.exists_min_image (fun v ↦ sphereAngle v x)
    (h.finite.toFinset_nonempty.mpr h.nonempty)

/-- A vertex in `V` minimizing `sphereAngle · x` for a `δ`-approximation `V`. -/
def nearestApproxVertex {n : ℕ} {δ ε : ℝ} {V : Set (Sphere n)}
    (h : IsBorsukApproxSet n δ ε V) (x : Sphere n) : V :=
  ⟨Classical.choose (exists_nearestApproxVertex h x),
    h.finite.mem_toFinset.mp (Classical.choose_spec (exists_nearestApproxVertex h x)).1⟩

lemma nearestApproxVertex_le {n : ℕ} {δ ε : ℝ} {V : Set (Sphere n)}
    (h : IsBorsukApproxSet n δ ε V) (x : Sphere n) {w : Sphere n} (hw : w ∈ V) :
    sphereAngle (nearestApproxVertex h x).1 x ≤ sphereAngle w x :=
  (Classical.choose_spec (exists_nearestApproxVertex h x)).2 w (h.finite.mem_toFinset.mpr hw)

lemma nearestApproxVertex_lt {n : ℕ} {δ ε : ℝ} {V : Set (Sphere n)}
    (h : IsBorsukApproxSet n δ ε V) (x : Sphere n) :
    sphereAngle (nearestApproxVertex h x).1 x < δ :=
  let ⟨_, hw, hwx⟩ := h.exists_close x; (nearestApproxVertex_le h x hw).trans_lt hwx

lemma nearestApproxVertex_eq_of_mem {n : ℕ} {δ ε : ℝ} {V : Set (Sphere n)}
    (h : IsBorsukApproxSet n δ ε V) {x : Sphere n} (hx : x ∈ V) :
    nearestApproxVertex h x = ⟨x, hx⟩ := by
  apply Subtype.ext; rw [← sphereAngle_eq_zero_iff]
  exact le_antisymm ((nearestApproxVertex_le h x hx).trans_eq (sphereAngle_self x))
    (sphereAngle_nonneg _ _)

/-! ### 4. Chromatic Number Lower Bounds and `prop:approx-chi` -/

private def closedColorClass {n : ℕ} {η : ℝ}
    (c : (borsukGraph n η).Coloring (Fin (n + 1))) (i : Fin (n + 1)) : Set (Sphere n) :=
  closure {x : Sphere n | c x = i}

private lemma not_neg_mem_closedColorClass {n : ℕ} {η : ℝ} (hη : 0 < η)
    (c : (borsukGraph n η).Coloring (Fin (n + 1))) (i : Fin (n + 1))
    {x : Sphere n} (hx : x ∈ closedColorClass c i) : -x ∉ closedColorClass c i := by
  intro hnx
  set ρ : ℝ := min (η / (Real.pi + 1)) (1 / 2)
  have hρ_pos : 0 < ρ := lt_min (div_pos hη (by linarith [Real.pi_pos])) (by norm_num)
  obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.mp hx ρ hρ_pos
  obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp hnx ρ hρ_pos
  have hu_ang : sphereAngle u x < (Real.pi / 2) * ρ := by
    have := sphereAngle_le_pi_div_two_mul_norm_sub u x
    rw [Subtype.dist_eq, _root_.dist_comm, dist_eq_norm] at hu_dist; nlinarith [Real.pi_pos]
  have hv_ang : sphereAngle x (-v) < (Real.pi / 2) * ρ := by
    have := sphereAngle_le_pi_div_two_mul_norm_sub x (-v)
    have h2 : ‖(x : EuclideanSpace ℝ (Fin (n + 1))) -
        ((-v : Sphere n) : EuclideanSpace ℝ (Fin (n + 1)))‖ < ρ := by
      rw [Subtype.dist_eq, dist_eq_norm] at hv_dist
      rwa [coe_neg_sphere, sub_neg_eq_add, ← norm_neg, neg_add, ← sub_eq_add_neg]
    nlinarith [Real.pi_pos]
  have huv_lt : sphereAngle u (-v) < Real.pi * ρ := by linarith [sphereAngle_triangle u x (-v)]
  have huv_lt_pi : sphereAngle u (-v) < Real.pi := by
    nlinarith [min_le_right (η / (Real.pi + 1)) (1 / 2), Real.pi_pos]
  have huv_lt_eta : sphereAngle u (-v) < η :=
    huv_lt.trans_le <| (mul_le_mul_of_nonneg_left (min_le_left _ _) Real.pi_pos.le).trans <|
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
        (mul_div_cancel₀ η (by linarith [Real.pi_pos]))
  have huv_ne : u ≠ v := fun heq ↦ by
    subst heq; rw [sphereAngle_self_neg] at huv_lt_pi; exact lt_irrefl _ huv_lt_pi
  exact c.valid ⟨huv_ne, huv_lt_eta⟩ ((hu_mem : c u = i).trans (hv_mem : c v = i).symm)

/-- For every `n : ℕ` and `η > 0`, `borsukGraph n η` is not `(n + 1)`-colorable. -/
theorem borsukGraph_not_colorable (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ¬ (borsukGraph n η).Colorable (n + 1) := by
  classical
  rintro ⟨c⟩
  let F : Fin (n + 1) → Set (Sphere n) := closedColorClass c
  let φ : Fin (n + 1) → Sphere n → ℝ := fun i x ↦
    if (F i).Nonempty then Metric.infDist x (F i) else 1
  have hφ_cont : ∀ i, Continuous (φ i) := fun i ↦ by
    dsimp only [φ]; split_ifs; exacts [Metric.continuous_infDist_pt _, continuous_const]
  have hφ_zero : ∀ i x, φ i x = 0 ↔ x ∈ F i := fun i x ↦ by
    dsimp only [φ]; split_ifs with hne
    · exact (IsClosed.mem_iff_infDist_zero isClosed_closure hne).symm
    · exact ⟨fun h ↦ absurd h one_ne_zero, fun hx ↦ absurd ⟨x, hx⟩ hne⟩
  let toSphere : AntipodalSphere (n + 1) → Sphere n := fun x ↦
    ⟨x.1, mem_sphere_zero_iff_norm.mpr (AntipodalSphere.norm_val x)⟩
  have htoSphere_cont : Continuous toSphere :=
    Continuous.subtype_mk AntipodalSphere.continuous_val _
  have htoSphere_neg : ∀ x : AntipodalSphere (n + 1),
      toSphere (Multiplicative.ofAdd (1 : ZMod 2) • x) = -toSphere x := fun x ↦
    Subtype.ext <| by ext i; simp [toSphere, coe_neg_sphere, zmod2Sign_gen]
  let g : AntipodalSphere (n + 1) → EuclideanSpace ℝ (Fin n) := fun x ↦
    WithLp.toLp 2 (fun j : Fin n ↦ φ j.castSucc (toSphere x) - φ j.castSucc (-toSphere x))
  have hg_cont : Continuous g := by
    rw [← (EuclideanSpace.equiv (Fin n) ℝ).comp_continuous_iff, continuous_pi_iff]
    exact fun j ↦ ((hφ_cont j.castSucc).comp htoSphere_cont).sub
      ((hφ_cont j.castSucc).comp (continuous_neg.comp htoSphere_cont))
  have hg_odd : ∀ (q : Multiplicative (ZMod 2)) (x : AntipodalSphere (n + 1)),
      g (q • x) = zmod2Sign q • g x := fun q x ↦ by
    rcases (by revert q; decide : q = 1 ∨ q = Multiplicative.ofAdd (1 : ZMod 2)) with rfl | rfl
    · simp
    · ext j; simp only [PiLp.smul_apply, smul_eq_mul, zmod2Sign_gen, neg_one_mul]
      change φ j.castSucc (toSphere (Multiplicative.ofAdd (1 : ZMod 2) • x)) -
          φ j.castSucc (-toSphere (Multiplicative.ofAdd (1 : ZMod 2) • x)) =
        -(φ j.castSucc (toSphere x) - φ j.castSucc (-toSphere x))
      rw [htoSphere_neg x, neg_neg]; ring
  have hg_ne : ∀ x : AntipodalSphere (n + 1), g x ≠ 0 := fun x hgx ↦ by
    set y := toSphere x
    have hnot : ∀ j : Fin n, y ∉ F j.castSucc ∧ -y ∉ F j.castSucc := fun j ↦ by
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hgx
      change φ j.castSucc y - φ j.castSucc (-y) = 0 at hj; rw [sub_eq_zero] at hj
      exact ⟨fun hy ↦ not_neg_mem_closedColorClass hη c j.castSucc hy <|
          (hφ_zero j.castSucc (-y)).mp (hj.symm.trans ((hφ_zero j.castSucc y).mpr hy)),
        fun hny ↦ not_neg_mem_closedColorClass hη c j.castSucc
          ((hφ_zero j.castSucc y).mp (hj.trans ((hφ_zero j.castSucc (-y)).mpr hny))) hny⟩
    have hy_mem : y ∈ F (c y) := subset_closure rfl
    have hny_mem : -y ∈ F (c (-y)) := subset_closure rfl
    have hcy : c y = Fin.last n :=
      Fin.eq_castSucc_or_eq_last (c y) |>.elim (fun ⟨j, hj⟩ ↦ absurd (hj ▸ hy_mem) (hnot j).1) id
    have hcny : c (-y) = Fin.last n := Fin.eq_castSucc_or_eq_last (c (-y)) |>.elim
      (fun ⟨j, hj⟩ ↦ absurd (hj ▸ hny_mem) (hnot j).2) id
    exact not_neg_mem_closedColorClass hη c (Fin.last n) (hcy ▸ hy_mem) (hcny ▸ hny_mem)
  let f : AntipodalSphere (n + 1) → AntipodalSphere n := fun x ↦
    ⟨‖g x‖⁻¹ • g x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hg_ne x))])⟩
  have hf_cont : Continuous f := Continuous.subtype_mk
    (((continuous_norm.comp hg_cont).inv₀ fun x ↦ norm_ne_zero_iff.mpr (hg_ne x)).smul hg_cont) _
  have hf_anti : ∀ (q : Multiplicative (ZMod 2)) (x : AntipodalSphere (n + 1)),
      f (q • x) = q • f x := fun q x ↦ Subtype.ext <| by
    rw [AntipodalSphere.val_smul]; dsimp only [f]
    rw [hg_odd q x, norm_smul, Real.norm_eq_abs, abs_zmod2Sign, one_mul, smul_comm]
  exact no_antipodal_map_sphere_succ n f hf_cont hf_anti

/-- For every `n : ℕ` and `η > 0`, `(borsukGraph n η).chromaticNumber ≥ n + 2`. -/
theorem borsukGraph_chromaticNumber_ge (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ((n + 2 : ℕ) : ℕ∞) ≤ (borsukGraph n η).chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm; by_contra! hlt; exact borsukGraph_not_colorable n hη (hm.mono (by omega))

/-- Repaired `prop:approx-chi`: any `δ`-approximation to `BG(n, ε)` with `ε ≤ π` and `δ < ε / 2`
is not `(n + 1)`-colorable. -/
theorem isBorsukApprox_not_colorable {n : ℕ} {δ ε : ℝ} {V : Set (Sphere n)}
    (h : IsBorsukApproxSet n δ ε V) (hε : ε ≤ Real.pi) (hδε : δ < ε / 2) :
    ¬ ((borsukGraph n ε).induce V).Colorable (n + 1) := by
  let φ : borsukGraph n (ε - 2 * δ) →g (borsukGraph n ε).induce V :=
    { toFun := nearestApproxVertex h
      map_rel' := fun {x y} hxy ↦ by
        rw [borsukGraph_adj] at hxy
        change (borsukGraph n ε).Adj (nearestApproxVertex h x).1 (nearestApproxVertex h y).1
        rw [borsukGraph_adj_iff_of_le_pi hε]
        have h1 := nearestApproxVertex_lt h x
        have h2 : sphereAngle (-y) (-(nearestApproxVertex h y).1) < δ := by
          rw [sphereAngle_neg_neg, sphereAngle_comm]; exact nearestApproxVertex_lt h y
        linarith [hxy.2, sphereAngle_triangle (nearestApproxVertex h x).1 x
            (-(nearestApproxVertex h y).1),
          sphereAngle_triangle x (-y) (-(nearestApproxVertex h y).1)] }
  intro hc; exact borsukGraph_not_colorable n (by linarith : 0 < ε - 2 * δ) (hc.of_hom φ)

/-- Repaired `prop:approx-chi`: any `δ`-approximation to `BG(n, ε)` with `ε ≤ π` and `δ < ε / 2`
has chromatic number at least `n + 2`. -/
theorem isBorsukApprox_chromaticNumber_ge {n : ℕ} {δ ε : ℝ} {V : Set (Sphere n)}
    (h : IsBorsukApproxSet n δ ε V) (hε : ε ≤ Real.pi) (hδε : δ < ε / 2) :
    ((n + 2 : ℕ) : ℕ∞) ≤ ((borsukGraph n ε).induce V).chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm; by_contra! hlt; exact isBorsukApprox_not_colorable h hε hδε (hm.mono (by omega))

/-- Counterexample when `ε > π` is omitted from the Borsuk-approximation chromatic bound: for
`n = 2`, `ε = 2 * π`, `δ = 3 * π / 4`, and `V = {e₀, -e₀}`, `V` is a valid `δ`-approximation
with `δ < ε / 2` whose induced subgraph is `2`-colorable (`χ(G) ≤ 2 < 4`). -/
theorem prop_approx_chi_counterexample_of_two_pi :
    let e₀ : Sphere 2 := sphereBasePoint 2
    let V : Set (Sphere 2) := {e₀, -e₀}
    IsBorsukApproxSet 2 (3 * Real.pi / 4) (2 * Real.pi) V ∧
      (0 : ℝ) < 3 * Real.pi / 4 ∧ 3 * Real.pi / 4 < (2 * Real.pi) / 2 ∧
      ((borsukGraph 2 (2 * Real.pi)).induce V).Colorable 2 := by
  intro e₀ V
  refine ⟨⟨by omega, by positivity, by linarith [Real.pi_pos],
      (Set.finite_singleton (-e₀)).insert e₀, ?_, ?_⟩,
    by positivity, by linarith [Real.pi_pos], ?_⟩
  · rintro v (rfl | hv)
    · exact Or.inr rfl
    · rw [Set.mem_singleton_iff] at hv; subst hv; rw [neg_neg]; exact Or.inl rfl
  · intro x; rcases le_or_gt (sphereAngle e₀ x) (Real.pi / 2) with hle | hgt
    · exact ⟨e₀, Or.inl rfl, hle.trans_lt (by linarith [Real.pi_pos])⟩
    · refine ⟨-e₀, Or.inr rfl, ?_⟩; rw [sphereAngle_neg_left]; linarith [Real.pi_pos]
  · classical
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if v.1 = e₀ then (0 : Fin 2) else 1) ?_⟩
    intro u v huv heq
    have hne : u ≠ v := ((borsukGraph 2 (2 * Real.pi)).induce V).ne_of_adj huv
    rcases u.2 with hu | hu <;> rcases v.2 with hv | hv <;>
      (try rw [Set.mem_singleton_iff] at hu) <;> (try rw [Set.mem_singleton_iff] at hv)
    · exact hne (Subtype.ext (hu.trans hv.symm))
    · simp [hu, hv, (Metric.unitSphere_ne_neg_self e₀).symm] at heq
    · simp [hu, hv, (Metric.unitSphere_ne_neg_self e₀).symm] at heq
    · exact hne (Subtype.ext (hu.trans hv.symm))

/-! ### 5. Borsuk Walks (`dfn:borsuk-walk`) -/

section AltWalkFrom
variable {α : Type*} {G : SimpleGraph α} (alt : ℕ → α → α)

private def altWalkFrom : ∀ (m k : ℕ) (v : Fin (k + 1) → α),
    (∀ i : Fin k, G.Adj (alt (m + i.1) (v i.castSucc)) (alt (m + i.1 + 1) (v i.succ))) →
    G.Walk (alt m (v 0)) (alt (m + k) (v (Fin.last k)))
  | m, 0, v, _ => Walk.nil.copy rfl (congrArg (alt m) (congrArg v (Fin.eq_zero _).symm))
  | m, k + 1, v, h =>
    have h0 : G.Adj (alt m (v 0)) (alt (m + 1) (v (0 : Fin (k + 1)).succ)) := by simpa using h 0
    have hrest : ∀ i : Fin k, G.Adj (alt (m + 1 + i.1) (v i.succ.castSucc))
        (alt (m + 1 + i.1 + 1) (v i.succ.succ)) := fun i ↦ by
      simpa only [Fin.val_succ, Fin.castSucc_succ, Nat.add_assoc,
        show 1 + i.1 = i.1 + 1 by omega] using h i.succ
    (Walk.cons h0 (altWalkFrom (m + 1) k (fun j ↦ v j.succ) hrest)).copy rfl
      (by rw [show (m + 1) + k = m + (k + 1) by omega, Fin.succ_last])

private lemma altWalkFrom_length : ∀ (m k : ℕ) (v : Fin (k + 1) → α)
    (h : ∀ i : Fin k, G.Adj (alt (m + i.1) (v i.castSucc)) (alt (m + i.1 + 1) (v i.succ))),
    (altWalkFrom alt m k v h).length = k
  | _, 0, _, _ => rfl
  | m, k + 1, v, h => by rw [altWalkFrom, Walk.length_copy, Walk.length_cons, altWalkFrom_length]

private lemma altWalkFrom_getVert : ∀ (m k : ℕ) (v : Fin (k + 1) → α)
    (h : ∀ i : Fin k, G.Adj (alt (m + i.1) (v i.castSucc)) (alt (m + i.1 + 1) (v i.succ)))
    (j : ℕ) (hj : j ≤ k),
    (altWalkFrom alt m k v h).getVert j = alt (m + j) (v ⟨j, Nat.lt_succ_of_le hj⟩)
  | m, 0, v, _, j, hj => by obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; simp [altWalkFrom]
  | m, k + 1, v, h, 0, _ => by simp [altWalkFrom]
  | m, k + 1, v, h, j + 1, hj => by
    simp only [altWalkFrom, Walk.getVert_copy, Walk.getVert_cons_succ]
    refine (altWalkFrom_getVert (m + 1) k (fun i ↦ v i.succ) _ j
      (Nat.le_of_succ_le_succ hj)).trans ?_
    rw [show m + 1 + j = m + (j + 1) by omega]; rfl
end AltWalkFrom

private lemma walk_support_subset_of_getVert {α : Type*} {G : SimpleGraph α} {a b : α}
    {P : G.Walk a b} {k : ℕ} (hlen : P.length = k) (f : Fin (k + 1) → α)
    (hget : ∀ {j : ℕ} (hj : j ≤ k), P.getVert j = f ⟨j, Nat.lt_succ_of_le hj⟩) :
    {x | x ∈ P.support} ⊆ {x | ∃ j : Fin (k + 1), x = f j} := fun x hx ↦ by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj' : j ≤ k := by have := P.length_support; omega
  exact ⟨⟨j, Nat.lt_succ_of_le hj'⟩, (Walk.support_getElem_eq_getVert P hj).trans (hget hj')⟩

private lemma walk_eq_of_length_eq_of_getVert_eq {α : Type*} {G : SimpleGraph α} {a b : α} :
    ∀ {w₁ w₂ : G.Walk a b}, w₁.length = w₂.length →
      (∀ i ≤ w₁.length, w₁.getVert i = w₂.getVert i) → w₁ = w₂
  | .nil, .nil, _, _ => rfl
  | .nil, .cons _ _, hlen, _ | .cons _ _, .nil, hlen, _ => by simp at hlen
  | .cons h₁ q₁, .cons h₂ q₂, hlen, hget => by
    have hv : (Walk.cons h₁ q₁).getVert 1 = (Walk.cons h₂ q₂).getVert 1 := hget 1 (by simp)
    simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hv; subst hv
    have hq : q₁ = q₂ := walk_eq_of_length_eq_of_getVert_eq (by simpa using hlen)
      fun i hi ↦ by simpa using hget (i + 1) (Nat.succ_le_succ hi)
    subst hq; rfl

private lemma walk_copy_heq {α : Type*} {G : SimpleGraph α} {a b a' b' : α}
    (w : G.Walk a b) (ha : a = a') (hb : b = b') : HEq (w.copy ha hb) w := by
  cases ha; cases hb; rfl

section BorsukWalk
variable {n : ℕ} {ε : ℝ}

/-- The Borsuk walk `[v₀, ..., vₖ]` = `v₀ (-v₁) v₂ (-v₃) ... (±vₖ)` in `borsukGraph n ε`
(`dfn:borsuk-walk`). -/
def borsukWalk {k : ℕ} (v : Fin (k + 1) → Sphere n) (h : ∀ i : Fin k,
      (borsukGraph n ε).Adj (borsukAlt i.1 (v i.castSucc)) (borsukAlt (i.1 + 1) (v i.succ))) :
    (borsukGraph n ε).Walk (v 0) (borsukAlt k (v (Fin.last k))) :=
  (altWalkFrom borsukAlt 0 k v (by simpa using h)).copy (by simp) (by simp)

section BorsukWalkAPI
variable {k : ℕ} {v : Fin (k + 1) → Sphere n} {h : ∀ i : Fin k,
  (borsukGraph n ε).Adj (borsukAlt i.1 (v i.castSucc)) (borsukAlt (i.1 + 1) (v i.succ))}
@[simp] lemma borsukWalk_length : (borsukWalk v h).length = k := by
  simp [borsukWalk, altWalkFrom_length]
lemma borsukWalk_getVert {j : ℕ} (hj : j ≤ k) :
    (borsukWalk v h).getVert j = borsukAlt j (v ⟨j, Nat.lt_succ_of_le hj⟩) := by
  simp only [borsukWalk, Walk.getVert_copy]; rw [altWalkFrom_getVert _ 0 k _ _ j hj, zero_add]
@[simp] lemma borsukWalk_getVert_fin (j : Fin (k + 1)) :
    (borsukWalk v h).getVert j.1 = borsukAlt j.1 (v j) :=
  borsukWalk_getVert (Nat.le_of_lt_succ j.isLt)
end BorsukWalkAPI

lemma borsukWalk_support_subset {k : ℕ} (v : Fin (k + 1) → Sphere n) (h : ∀ i : Fin k,
      (borsukGraph n ε).Adj (borsukAlt i.1 (v i.castSucc)) (borsukAlt (i.1 + 1) (v i.succ))) :
    {x | x ∈ (borsukWalk v h).support} ⊆
      {x | ∃ j : Fin (k + 1), x = borsukAlt j.1 (v j)} :=
  walk_support_subset_of_getVert (borsukWalk_length (v := v) (h := h))
    (fun j ↦ borsukAlt j.1 (v j)) fun hj ↦ borsukWalk_getVert hj

/-- Borsuk walk in `borsukGraph n ε` from `sphereAngle (v i) (v (i+1)) < ε` when `ε ≤ π`. -/
def borsukWalkOfAngle (hε : ε ≤ Real.pi) {k : ℕ} (v : Fin (k + 1) → Sphere n)
    (h : ∀ i : Fin k, sphereAngle (v i.castSucc) (v i.succ) < ε) :
    (borsukGraph n ε).Walk (v 0) (borsukAlt k (v (Fin.last k))) :=
  borsukWalk v fun i ↦ by
    rw [borsukGraph_adj_iff_of_le_pi hε, borsukAlt_succ, neg_neg, sphereAngle_borsukAlt_borsukAlt]
    exact h i
@[simp] lemma borsukWalkOfAngle_length {hε : ε ≤ Real.pi} {k : ℕ} {v : Fin (k + 1) → Sphere n}
    {h : ∀ i : Fin k, sphereAngle (v i.castSucc) (v i.succ) < ε} :
    (borsukWalkOfAngle hε v h).length = k := borsukWalk_length
lemma borsukWalkOfAngle_getVert (hε : ε ≤ Real.pi) {k : ℕ} {v : Fin (k + 1) → Sphere n}
    {h : ∀ i : Fin k, sphereAngle (v i.castSucc) (v i.succ) < ε} {j : ℕ} (hj : j ≤ k) :
    (borsukWalkOfAngle hε v h).getVert j = borsukAlt j (v ⟨j, Nat.lt_succ_of_le hj⟩) :=
  borsukWalk_getVert hj
end BorsukWalk

section BorsukAltSub
variable {n : ℕ} {V : Set (Sphere n)} (hV : ∀ v ∈ V, -v ∈ V)

/-- Alternating antipodal flip restricted to an antipodally closed subset `V ⊆ Sphere n`. -/
def borsukAltSub (i : ℕ) (x : V) : V :=
  ⟨borsukAlt i x.1, by by_cases hi : i % 2 = 0 <;> simp [borsukAlt, hi, hV x.1 x.2]⟩
lemma borsukAltSub_def (i : ℕ) (x : V) : borsukAltSub hV i x =
    ⟨borsukAlt i x.1, by by_cases hi : i % 2 = 0 <;> simp [borsukAlt, hi, hV x.1 x.2]⟩ := by rfl
@[simp] lemma coe_borsukAltSub (i : ℕ) (x : V) :
    (borsukAltSub hV i x).1 = borsukAlt i x.1 := by rfl
@[simp] lemma borsukAltSub_zero (x : V) : borsukAltSub hV 0 x = x := Subtype.ext (by simp)
@[simp] lemma borsukAltSub_borsukAltSub (i : ℕ) (x : V) :
    borsukAltSub hV i (borsukAltSub hV i x) = x := Subtype.ext (by simp)
lemma borsukAltSub_add (i j : ℕ) (x : V) :
    borsukAltSub hV (i + j) x = borsukAltSub hV i (borsukAltSub hV j x) :=
  Subtype.ext (by simp [borsukAlt_add])
end BorsukAltSub

section BorsukApproxWalk
variable {n : ℕ} {ε : ℝ} {V : Set (Sphere n)} (hV : ∀ v ∈ V, -v ∈ V)

/-- The Borsuk walk `[v₀, ..., vₖ]` inside `(borsukGraph n ε).induce V`. -/
def borsukApproxWalk {k : ℕ} (v : Fin (k + 1) → V)
    (h : ∀ i : Fin k, ((borsukGraph n ε).induce V).Adj
      (borsukAltSub hV i.1 (v i.castSucc)) (borsukAltSub hV (i.1 + 1) (v i.succ))) :
    ((borsukGraph n ε).induce V).Walk (v 0) (borsukAltSub hV k (v (Fin.last k))) :=
  (altWalkFrom (borsukAltSub hV) 0 k v (by simpa using h)).copy (by simp) (by simp)

section BorsukApproxWalkAPI
variable {k : ℕ} {v : Fin (k + 1) → V}
  {h : ∀ i : Fin k, ((borsukGraph n ε).induce V).Adj
    (borsukAltSub hV i.1 (v i.castSucc)) (borsukAltSub hV (i.1 + 1) (v i.succ))}
@[simp] lemma borsukApproxWalk_length : (borsukApproxWalk hV v h).length = k := by
  simp [borsukApproxWalk, altWalkFrom_length]
lemma borsukApproxWalk_getVert {j : ℕ} (hj : j ≤ k) :
    (borsukApproxWalk hV v h).getVert j = borsukAltSub hV j (v ⟨j, Nat.lt_succ_of_le hj⟩) := by
  simp only [borsukApproxWalk, Walk.getVert_copy]
  rw [altWalkFrom_getVert _ 0 k _ _ j hj, zero_add]
@[simp] lemma borsukApproxWalk_getVert_fin (j : Fin (k + 1)) :
    (borsukApproxWalk hV v h).getVert j.1 = borsukAltSub hV j.1 (v j) :=
  borsukApproxWalk_getVert hV (Nat.le_of_lt_succ j.isLt)
end BorsukApproxWalkAPI

lemma borsukApproxWalk_support_subset {k : ℕ} (v : Fin (k + 1) → V)
    (h : ∀ i : Fin k, ((borsukGraph n ε).induce V).Adj
      (borsukAltSub hV i.1 (v i.castSucc)) (borsukAltSub hV (i.1 + 1) (v i.succ))) :
    {x | x ∈ (borsukApproxWalk hV v h).support} ⊆
      {x | ∃ j : Fin (k + 1), x = borsukAltSub hV j.1 (v j)} :=
  walk_support_subset_of_getVert (borsukApproxWalk_length hV (v := v) (h := h))
    (fun j ↦ borsukAltSub hV j.1 (v j)) fun hj ↦ borsukApproxWalk_getVert hV hj

/-- Borsuk walk in `(borsukGraph n ε).induce V` from `sphereAngle (v i).1 (v (i+1)).1 < ε` when
`ε ≤ π`. -/
def borsukApproxWalkOfAngle (hε : ε ≤ Real.pi) {k : ℕ} (v : Fin (k + 1) → V)
    (h : ∀ i : Fin k, sphereAngle (v i.castSucc).1 (v i.succ).1 < ε) :
    ((borsukGraph n ε).induce V).Walk (v 0) (borsukAltSub hV k (v (Fin.last k))) :=
  borsukApproxWalk hV v fun i ↦ by
    change (borsukGraph n ε).Adj
      (borsukAlt i.1 (v i.castSucc).1) (borsukAlt (i.1 + 1) (v i.succ).1)
    rw [borsukGraph_adj_iff_of_le_pi hε, borsukAlt_succ, neg_neg, sphereAngle_borsukAlt_borsukAlt]
    exact h i
@[simp] lemma borsukApproxWalkOfAngle_length {hε : ε ≤ Real.pi} {k : ℕ} {v : Fin (k + 1) → V}
    {h : ∀ i : Fin k, sphereAngle (v i.castSucc).1 (v i.succ).1 < ε} :
    (borsukApproxWalkOfAngle hV hε v h).length = k := borsukApproxWalk_length hV
lemma borsukApproxWalkOfAngle_getVert (hε : ε ≤ Real.pi) {k : ℕ} {v : Fin (k + 1) → V}
    {h : ∀ i : Fin k, sphereAngle (v i.castSucc).1 (v i.succ).1 < ε} {j : ℕ} (hj : j ≤ k) :
    (borsukApproxWalkOfAngle hV hε v h).getVert j =
      borsukAltSub hV j (v ⟨j, Nat.lt_succ_of_le hj⟩) :=
  borsukApproxWalk_getVert hV hj
lemma borsukApproxWalkOfAngle_support_subset (hε : ε ≤ Real.pi) {k : ℕ} (v : Fin (k + 1) → V)
    (h : ∀ i : Fin k, sphereAngle (v i.castSucc).1 (v i.succ).1 < ε) :
    {x | x ∈ (borsukApproxWalkOfAngle hV hε v h).support} ⊆
      {x | ∃ j : Fin (k + 1), x = borsukAltSub hV j.1 (v j)} :=
  borsukApproxWalk_support_subset hV v _

section UnflipWalk
variable {a b : V} (P : ((borsukGraph n ε).induce V).Walk a b)

/-- Unflip a walk `P` in `(borsukGraph n ε).induce V` into vertices `v₀, ..., vₖ ∈ V`. -/
def unflipWalk : Fin (P.length + 1) → V := fun i ↦ borsukAltSub hV i.1 (P.getVert i.1)
lemma unflipWalk_def : unflipWalk hV P = fun i ↦ borsukAltSub hV i.1 (P.getVert i.1) := by rfl
@[simp] lemma unflipWalk_apply (i : Fin (P.length + 1)) :
    unflipWalk hV P i = borsukAltSub hV i.1 (P.getVert i.1) := by rfl
lemma unflipWalk_zero : unflipWalk hV P 0 = a := by simp
lemma borsukAltSub_unflipWalk_last :
    borsukAltSub hV P.length (unflipWalk hV P (Fin.last P.length)) = b := by simp
lemma borsukAlt_unflipWalk_last :
    borsukAlt P.length (unflipWalk hV P (Fin.last P.length)).1 = b.1 :=
  congrArg Subtype.val (borsukAltSub_unflipWalk_last hV P)
lemma unflipWalk_adj (i : Fin P.length) : ((borsukGraph n ε).induce V).Adj
    (borsukAltSub hV i.1 (unflipWalk hV P i.castSucc))
    (borsukAltSub hV (i.1 + 1) (unflipWalk hV P i.succ)) := by
  simpa using P.adj_getVert_succ i.isLt
lemma unflipWalk_step_prop (i : Fin P.length) :
    (unflipWalk hV P i.castSucc).1 ≠ -(unflipWalk hV P i.succ).1 ∧
      sphereAngle (unflipWalk hV P i.castSucc).1 (unflipWalk hV P i.succ).1 < ε := by
  have hadj : (borsukGraph n ε).Adj
      (borsukAlt i.1 (unflipWalk hV P i.castSucc).1)
      (borsukAlt (i.1 + 1) (unflipWalk hV P i.succ).1) := unflipWalk_adj hV P i
  rwa [borsukGraph_adj_borsukAlt_iff] at hadj
lemma borsukApproxWalk_unflipWalk_copy :
    (borsukApproxWalk hV (unflipWalk hV P) (unflipWalk_adj hV P)).copy
      (unflipWalk_zero hV P) (borsukAltSub_unflipWalk_last hV P) = P := by
  apply walk_eq_of_length_eq_of_getVert_eq (by simp)
  intro i hi; rw [Walk.getVert_copy, borsukApproxWalk_getVert hV (by simpa using hi)]; simp
lemma borsukApproxWalk_unflipWalk_heq :
    HEq (borsukApproxWalk hV (unflipWalk hV P) (unflipWalk_adj hV P)) P :=
  (walk_copy_heq _ _ _).symm.trans (heq_of_eq (borsukApproxWalk_unflipWalk_copy hV P))

/-- Every walk `P` in `(borsukGraph n ε).induce V` is a Borsuk walk `[v₀, ..., vₖ]` for a
sequence `v : Fin (P.length + 1) → V` with consecutive angles `< ε`. -/
theorem exists_unflipWalk :
    ∃ (v : Fin (P.length + 1) → V)
      (h : ∀ i : Fin P.length, ((borsukGraph n ε).induce V).Adj
        (borsukAltSub hV i.1 (v i.castSucc)) (borsukAltSub hV (i.1 + 1) (v i.succ))),
      v 0 = a ∧ borsukAlt P.length (v (Fin.last P.length)).1 = b.1 ∧
      (∀ i : Fin P.length,
        sphereAngle (v i.castSucc).1 (v i.succ).1 < ε ∧ (v i.castSucc).1 ≠ -(v i.succ).1) ∧
      (∀ i ≤ P.length, ((borsukApproxWalk hV v h).getVert i).1 = (P.getVert i).1) ∧
      HEq (borsukApproxWalk hV v h) P :=
  ⟨unflipWalk hV P, unflipWalk_adj hV P, unflipWalk_zero hV P, borsukAlt_unflipWalk_last hV P,
    fun i ↦ ⟨(unflipWalk_step_prop hV P i).2, (unflipWalk_step_prop hV P i).1⟩,
    fun i hi ↦ by rw [borsukApproxWalk_getVert hV hi]; simp,
    borsukApproxWalk_unflipWalk_heq hV P⟩
end UnflipWalk
end BorsukApproxWalk

end

end Papers.arxiv_2206_07525
