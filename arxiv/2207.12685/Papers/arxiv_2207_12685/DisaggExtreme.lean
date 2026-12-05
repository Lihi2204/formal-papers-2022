module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bai Cui, Ahmed Zamzam, Andrey Bernstein,
   "Enabling Grid-Aware Market Participation of Aggregate Flexible Resources", arXiv:2207.12685
   (v1), https://arxiv.org/abs/2207.12685. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LineFreePolyhedron
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2207_12685.LinearCostCurve

import Mathlib.Analysis.Convex.Topology

/-!
# Extreme Points, Recession Rays, and Concave Quadratic Minimization on $\mathcal{D}$

This module formalizes the polyhedral geometry and concave quadratic extreme-point reduction of the
disaggregation uncertainty set $\mathcal{D}$ (`polyDisaggSet`) for Section III-B of Bai Cui, Ahmed
Zamzam, and Andrey Bernstein, *"Enabling Grid-Aware Market Participation of Aggregate Flexible
Resources"* (`arXiv:2207.12685v1`, lines 690–707), proved under standard Lean axioms on top of
`PaperLib.Analysis.Convex.LineFreePolyhedron`:

1. **Line-free polyhedral representation and extreme points of $\mathcal{D}$**:
   - `disaggDual`, `disaggRHS`, `polyDisaggSet_eq_tauCeti_polyhedron`, and `disaggDual_line_free`:
     exact representation of `polyDisaggSet D b W u` as a line-free `TauCeti.polyhedron`.
   - `finite_extremePoints_polyDisaggSet` and `extremePoints_polyDisaggSet_subset_orthogDisaggSet`:
     finiteness of $\mathcal{I} = \mathrm{extremePoints}(\mathcal{D})$ and preservation of
     elementwise orthogonality $\mathbf{p}^g \perp \mathbf{p}^\ell$ at every extreme point.
2. **Boundedness of the DER polyhedron and recession cone of $\mathcal{D}$**:
   - `eq_zero_of_mulVec_le_zero_of_isBounded`,
     `isBounded_matrixPolyhedron_of_forall_mulVec_le_zero`, and
     `isBounded_matrixPolyhedron_iff_forall_mulVec_le_zero`: equivalence of
     `Bornology.IsBounded (Matrix.matrixPolyhedron W u)` and trivial recession cone
     `∀ r, W *ᵥ r ≤ 0 → r = 0` when nonempty.
   - `mem_recessionCone_polyDisaggSet_iff_of_bounded`: every recession ray of $\mathcal{D}$ has the
     form $(0, v, v)$ with $v \ge 0$ when `{p | W *ᵥ p ≤ u}` has trivial recession cone.
3. **Concave quadratic extreme-point reduction and boundedness sharpness**:
   - `innerQuadSlack`, `concaveOn_innerQuadSlack`,
     `forall_mem_polyDisaggSet_innerQuadSlack_iff_extremePoints`, and
     `exists_isMinOn_polyDisaggSet_innerQuadSlack_extremePoints`: exact reduction of nonnegativity
     and minimization of concave quadratic functionals on $\mathcal{D}$ to $\mathcal{I}$.
   - `exists_unbounded_extremePoint_nonneg_not_forall`: sharpness witness showing that if
     `{p | W *ᵥ p ≤ u}` is unbounded, nonnegativity of `innerQuadSlack` at all extreme points of
     $\mathcal{D}$ does not imply nonnegativity on $\mathcal{D}$.

## Main declarations

- `Papers.arxiv_2207_12685.disaggDual`, `Papers.arxiv_2207_12685.disaggRHS`,
  `Papers.arxiv_2207_12685.polyDisaggSet_eq_tauCeti_polyhedron`,
  `Papers.arxiv_2207_12685.disaggDual_line_free`
- `Papers.arxiv_2207_12685.finite_extremePoints_polyDisaggSet`,
  `Papers.arxiv_2207_12685.extremePoints_polyDisaggSet_subset_orthogDisaggSet`
- `Papers.arxiv_2207_12685.isBounded_matrixPolyhedron_iff_forall_mulVec_le_zero`,
  `Papers.arxiv_2207_12685.mem_recessionCone_polyDisaggSet_iff_of_bounded`
- `Papers.arxiv_2207_12685.innerQuadSlack`,
  `Papers.arxiv_2207_12685.concaveOn_innerQuadSlack`,
  `Papers.arxiv_2207_12685.forall_mem_polyDisaggSet_innerQuadSlack_iff_extremePoints`,
  `Papers.arxiv_2207_12685.exists_isMinOn_polyDisaggSet_innerQuadSlack_extremePoints`,
  `Papers.arxiv_2207_12685.exists_unbounded_extremePoint_nonneg_not_forall`

## Source correspondence

- `irep2022_market.tex`, Section III-B, lines 690–707, Equations
  (29)–(31): concave QP minimization over
  $\mathcal{D}$ and equivalence with the finite extreme-point constraint system over $\mathcal{I}$.

## Formalization Notes

None (note that $\mathcal{D}$ is unbounded along $(0, v, v)$ for $v \ge 0$, so extreme-point
reduction uses both $c_b \le c_s$ and boundedness of $\{p \mid \mathbf{W}p \le \mathbf{u}\}$,
shown sharp in `exists_unbounded_extremePoint_nonneg_not_forall`).
-/

public section

namespace Papers.arxiv_2207_12685

open Matrix Set
open scoped Pointwise

/-! ### 1. Line-free polyhedral representation and extreme points of `polyDisaggSet` -/

/-- Linear functionals defining `polyDisaggSet D b W u` as a `TauCeti.polyhedron`. -/
def disaggDual {T_idx m n : Type*} [Fintype n] (D : Matrix T_idx n ℝ) (W : Matrix m n ℝ) :
    (T_idx ⊕ T_idx) ⊕ m ⊕ (n ⊕ n) → Module.Dual ℝ ((T_idx → ℝ) × (n → ℝ) × (n → ℝ))
  | Sum.inl (Sum.inl t) =>
      { toFun := fun w ↦ w.1 t - (D *ᵥ (w.2.1 - w.2.2)) t
        map_add' := fun x y ↦ by
          have hsub : (x.2.1 + y.2.1) - (x.2.2 + y.2.2) = (x.2.1 - x.2.2) + (y.2.1 - y.2.2) := by
            abel
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hsub, mulVec_add]; ring
        map_smul' := fun r x ↦ by
          have hsub : r • x.2.1 - r • x.2.2 = r • (x.2.1 - x.2.2) := (smul_sub r x.2.1 x.2.2).symm
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            hsub, mulVec_smul]; ring }
  | Sum.inl (Sum.inr t) =>
      { toFun := fun w ↦ (D *ᵥ (w.2.1 - w.2.2)) t - w.1 t
        map_add' := fun x y ↦ by
          have hsub : (x.2.1 + y.2.1) - (x.2.2 + y.2.2) = (x.2.1 - x.2.2) + (y.2.1 - y.2.2) := by
            abel
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hsub, mulVec_add]; ring
        map_smul' := fun r x ↦ by
          have hsub : r • x.2.1 - r • x.2.2 = r • (x.2.1 - x.2.2) := (smul_sub r x.2.1 x.2.2).symm
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            hsub, mulVec_smul]; ring }
  | Sum.inr (Sum.inl i) =>
      { toFun := fun w ↦ -(W *ᵥ (w.2.1 - w.2.2)) i
        map_add' := fun x y ↦ by
          have hsub : ((x + y).2.1 - (x + y).2.2) = (x.2.1 - x.2.2) + (y.2.1 - y.2.2) := by
            ext j; simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Pi.sub_apply]; ring
          rw [hsub, mulVec_add, Pi.add_apply]; ring
        map_smul' := fun r x ↦ by
          have hsub : ((r • x).2.1 - (r • x).2.2) = r • (x.2.1 - x.2.2) := by
            ext j; simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, Pi.sub_apply,
              smul_eq_mul]; ring
          rw [hsub, mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  | Sum.inr (Sum.inr (Sum.inl j)) =>
      { toFun := fun w ↦ w.2.1 j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | Sum.inr (Sum.inr (Sum.inr j)) =>
      { toFun := fun w ↦ w.2.2 j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }

/-- Right-hand side bounds defining `polyDisaggSet D b W u` as a `TauCeti.polyhedron`. -/
def disaggRHS {T_idx m n : Type*} (b : T_idx → ℝ) (u : m → ℝ) :
    (T_idx ⊕ T_idx) ⊕ m ⊕ (n ⊕ n) → ℝ
  | Sum.inl (Sum.inl t) => b t
  | Sum.inl (Sum.inr t) => -b t
  | Sum.inr (Sum.inl i) => -u i
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr _)) => 0

/-- Exact representation of `polyDisaggSet D b W u` as a `TauCeti.polyhedron`. -/
theorem polyDisaggSet_eq_tauCeti_polyhedron {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    polyDisaggSet D b W u = TauCeti.polyhedron (disaggDual D W) (disaggRHS b u) := by
  ext ⟨p0, pG, pL⟩
  simp only [mem_polyDisaggSet_iff, TauCeti.mem_polyhedron, Sum.forall, disaggDual, disaggRHS,
    LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨fun t ↦ by have ht := congrFun h1 t; simp only [Pi.add_apply] at ht; linarith,
      fun t ↦ by have ht := congrFun h1 t; simp only [Pi.add_apply] at ht; linarith⟩,
      ⟨fun i ↦ neg_le_neg (h2 i), ⟨fun j ↦ h3 j, fun j ↦ h4 j⟩⟩⟩
  · rintro ⟨⟨h1a, h1b⟩, ⟨h2, ⟨h3, h4⟩⟩⟩
    refine ⟨funext fun t ↦ ?_, fun i ↦ ?_, fun j ↦ h3 j, fun j ↦ h4 j⟩
    · have ha := h1a t; have hb := h1b t; simp only [Pi.add_apply]; linarith
    · exact neg_le_neg_iff.mp (h2 i)

/-- The defining linear functionals `disaggDual D W` have trivial common kernel, so
`polyDisaggSet D b W u` is always a line-free polyhedron. -/
theorem disaggDual_line_free {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (W : Matrix m n ℝ) :
    ∀ w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ),
      (∀ j, disaggDual D W j w = 0) → w = 0 := by
  intro ⟨w0, wG, wL⟩ hw
  have hwG : wG = 0 := funext fun j ↦ hw (Sum.inr (Sum.inr (Sum.inl j)))
  have hwL : wL = 0 := funext fun j ↦ hw (Sum.inr (Sum.inr (Sum.inr j)))
  have hw0 : w0 = 0 := funext fun t ↦ by
    have ht := hw (Sum.inl (Sum.inl t))
    simp only [disaggDual, LinearMap.coe_mk, AddHom.coe_mk, hwG, hwL, sub_self, mulVec_zero,
      Pi.zero_apply, sub_zero] at ht
    exact ht
  simp [hw0, hwG, hwL]

/-- The polyhedral disaggregation uncertainty set $\mathcal{D}$ has finitely many extreme points. -/
theorem finite_extremePoints_polyDisaggSet {T_idx m n : Type*} [Finite T_idx] [Finite m]
    [Fintype n] (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    (Set.extremePoints ℝ (polyDisaggSet D b W u)).Finite := by
  rw [polyDisaggSet_eq_tauCeti_polyhedron]
  exact Convex.finite_extremePoints_polyhedron _ _

/-- Every extreme point of $\mathcal{D}$ automatically satisfies elementwise orthogonality
$\mathbf{p}^g \perp \mathbf{p}^\ell$ and therefore belongs to $\mathcal{D}^+$. -/
theorem extremePoints_polyDisaggSet_subset_orthogDisaggSet {T_idx m n : Type*} [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) :
    Set.extremePoints ℝ (polyDisaggSet D b W u) ⊆ orthogDisaggSet D b W u := by
  classical
  rintro ⟨p0, pG, pL⟩ hmem
  obtain ⟨h1, h2, hpG_nn, hpL_nn⟩ := mem_polyDisaggSet_iff.mp (extremePoints_subset hmem)
  dsimp only at h1 h2 hpG_nn hpL_nn
  refine mem_orthogDisaggSet_iff.mpr ⟨h1, h2, hpG_nn, hpL_nn, isElementwiseOrthogonal_iff.mpr
    fun i ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  have hpG_pos : 0 < pG i := lt_of_le_of_ne (hpG_nn i) hboth.1.symm
  have hpL_pos : 0 < pL i := lt_of_le_of_ne (hpL_nn i) hboth.2.symm
  let δ : ℝ := min (pG i) (pL i)
  have hδ_pos : 0 < δ := lt_min hpG_pos hpL_pos
  let e : n → ℝ := Pi.single i δ
  let w₁ : (T_idx → ℝ) × (n → ℝ) × (n → ℝ) := (p0, pG + e, pL + e)
  let w₂ : (T_idx → ℝ) × (n → ℝ) × (n → ℝ) := (p0, pG - e, pL - e)
  have hsub₁ : (pG + e) - (pL + e) = pG - pL := by ext j; simp [e]
  have hsub₂ : (pG - e) - (pL - e) = pG - pL := by ext j; simp [e]
  have hw₁ : w₁ ∈ polyDisaggSet D b W u := mem_polyDisaggSet_iff.mpr
    ⟨by simpa [w₁, hsub₁] using h1, by simpa [w₁, hsub₁] using h2, fun j ↦ by
      change 0 ≤ pG j + e j; have hGj : 0 ≤ pG j := hpG_nn j; simp only [e, Pi.single_apply]
      split_ifs <;> linarith, fun j ↦ by
      change 0 ≤ pL j + e j; have hLj : 0 ≤ pL j := hpL_nn j; simp only [e, Pi.single_apply]
      split_ifs <;> linarith⟩
  have hw₂ : w₂ ∈ polyDisaggSet D b W u := mem_polyDisaggSet_iff.mpr
    ⟨by simpa [w₂, hsub₂] using h1, by simpa [w₂, hsub₂] using h2, fun j ↦ by
      change 0 ≤ pG j - e j; have hGj : 0 ≤ pG j := hpG_nn j
      have hmin : δ ≤ pG i := min_le_left _ _
      simp only [e, Pi.single_apply]; split_ifs with hji
      · subst hji; linarith
      · linarith, fun j ↦ by
      change 0 ≤ pL j - e j; have hLj : 0 ≤ pL j := hpL_nn j
      have hmin : δ ≤ pL i := min_le_right _ _
      simp only [e, Pi.single_apply]; split_ifs with hji
      · subst hji; linarith
      · linarith⟩
  have hseg : (p0, pG, pL) ∈ openSegment ℝ w₁ w₂ := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> simp [w₁, w₂] <;> ring
  have heq := (mem_extremePoints.mp hmem).2 w₁ hw₁ w₂ hw₂ hseg
  have hG_eq := congrFun (congrArg (fun w ↦ w.2.1) heq.1) i
  simp [w₁, e] at hG_eq
  linarith

/-! ### 2. Boundedness of the DER polyhedron and recession cone of `polyDisaggSet` -/

/-- If `Matrix.matrixPolyhedron W u` is nonempty and bounded, then `W *ᵥ r ≤ 0 → r = 0`. -/
theorem eq_zero_of_mulVec_le_zero_of_isBounded {m n : Type*} [Fintype n]
    {W : Matrix m n ℝ} {u : m → ℝ} (hne : (Matrix.matrixPolyhedron W u).Nonempty)
    (hbdd : Bornology.IsBounded (Matrix.matrixPolyhedron W u))
    {r : n → ℝ} (hr : W *ᵥ r ≤ 0) : r = 0 := by
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hray : ∀ t : ℝ, 0 ≤ t → p₀ + t • r ∈ Matrix.matrixPolyhedron W u := by
    intro t ht i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hp₀ i, mul_nonpos_of_nonneg_of_nonpos ht (hr i)]
  ext i
  by_contra hri
  have hnorm_pos : 0 < |r i| := abs_pos.mpr hri
  let t : ℝ := (|p₀ i| + R + 1) / |r i|
  have hR_nonneg : 0 ≤ R := by
    have hp₀_ball := hR hp₀
    rw [Metric.mem_closedBall, dist_zero_right] at hp₀_ball
    exact le_trans (norm_nonneg p₀) hp₀_ball
  have ht_nonneg : 0 ≤ t := div_nonneg (by positivity) hnorm_pos.le
  have hmem := hR (hray t ht_nonneg)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg] at hmem
  have hi := hmem i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] at hi
  have htri : |t * r i| ≤ |p₀ i + t * r i| + |p₀ i| := by
    have heq : t * r i = (p₀ i + t * r i) - p₀ i := by ring
    calc |t * r i| = |(p₀ i + t * r i) - p₀ i| := congrArg abs heq
      _ ≤ |p₀ i + t * r i| + |p₀ i| := abs_sub _ _
  have htr : |t * r i| = |p₀ i| + R + 1 := by
    rw [abs_mul, abs_of_nonneg ht_nonneg]; dsimp [t]; field_simp [hnorm_pos.ne']
  linarith

/-- Converse via Minkowski–Weyl decomposition: if `[Finite m]` and `∀ r, W *ᵥ r ≤ 0 → r = 0`, then
`Matrix.matrixPolyhedron W u` is bounded. -/
theorem isBounded_matrixPolyhedron_of_forall_mulVec_le_zero {m n : Type*} [Finite m] [Fintype n]
    {W : Matrix m n ℝ} (u : m → ℝ) (hW_bdd : ∀ r : n → ℝ, W *ᵥ r ≤ 0 → r = 0) :
    Bornology.IsBounded (Matrix.matrixPolyhedron W u) := by
  by_cases hne : (Matrix.matrixPolyhedron W u).Nonempty
  · let f : m → Module.Dual ℝ (n → ℝ) := fun i ↦
      { toFun := fun p ↦ -(W *ᵥ p) i
        map_add' := fun x y ↦ by rw [mulVec_add, Pi.add_apply]; ring
        map_smul' := fun r x ↦ by rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]; simp }
    have hP_eq : Matrix.matrixPolyhedron W u = TauCeti.polyhedron f (-u) := by
      ext p
      simp only [Matrix.mem_matrixPolyhedron_iff, TauCeti.mem_polyhedron, Pi.le_def, Pi.neg_apply,
        f, LinearMap.coe_mk, AddHom.coe_mk, neg_le_neg_iff]
    have hline : ∀ r : n → ℝ, (∀ i : m, f i r = 0) → r = 0 := fun r hr ↦
      hW_bdd r fun i ↦ by
        have hi : -(W *ᵥ r) i = 0 := hr i
        change (W *ᵥ r) i ≤ 0; linarith
    have hne' : (TauCeti.polyhedron f (-u)).Nonempty := hP_eq ▸ hne
    have hrec_zero : (Set.recessionCone ℝ (TauCeti.polyhedron f (-u)) : Set (n → ℝ)) = {0} := by
      ext r
      rw [SetLike.mem_coe, Convex.mem_recessionCone_polyhedron_iff hne', Set.mem_singleton_iff]
      refine ⟨fun hr ↦ hW_bdd r fun i ↦ ?_, fun hr i ↦ by simp [hr]⟩
      have hi : 0 ≤ -(W *ᵥ r) i := hr i
      change (W *ᵥ r) i ≤ 0; linarith
    have hdecomp := Convex.polyhedron_eq_convexHull_extremePoints_add_recessionCone f (-u) hline
    have hdecomp' : TauCeti.polyhedron f (-u) =
        convexHull ℝ (Set.extremePoints ℝ (TauCeti.polyhedron f (-u))) := by
      conv_lhs => rw [hdecomp, hrec_zero]
      ext x
      simp
    rw [hP_eq, hdecomp']
    exact ((Convex.finite_extremePoints_polyhedron f (-u)).isCompact_convexHull (𝕜 := ℝ)).isBounded
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Bornology.isBounded_empty

/-- For a nonempty polyhedron `Matrix.matrixPolyhedron W u` with finitely many rows,
metric boundedness is equivalent to trivial recession cone `∀ r, W *ᵥ r ≤ 0 → r = 0`. -/
theorem isBounded_matrixPolyhedron_iff_forall_mulVec_le_zero {m n : Type*} [Finite m] [Fintype n]
    {W : Matrix m n ℝ} {u : m → ℝ} (hne : (Matrix.matrixPolyhedron W u).Nonempty) :
    Bornology.IsBounded (Matrix.matrixPolyhedron W u) ↔ ∀ r : n → ℝ, W *ᵥ r ≤ 0 → r = 0 :=
  ⟨fun hbdd _ hr ↦ eq_zero_of_mulVec_le_zero_of_isBounded hne hbdd hr,
    isBounded_matrixPolyhedron_of_forall_mulVec_le_zero u⟩

/-- Characterization of the recession cone of $\mathcal{D}$ when `W *ᵥ r ≤ 0 → r = 0`: every
recession ray has the form `(0, v, v)` with `0 ≤ v`. -/
theorem mem_recessionCone_polyDisaggSet_iff_of_bounded {T_idx m n : Type*} [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hne : (polyDisaggSet D b W u).Nonempty) (hW_bdd : ∀ r : n → ℝ, W *ᵥ r ≤ 0 → r = 0)
    {r : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)} :
    r ∈ Set.recessionCone ℝ (polyDisaggSet D b W u) ↔
      r.1 = 0 ∧ r.2.1 = r.2.2 ∧ 0 ≤ r.2.1 := by
  have hne' : (TauCeti.polyhedron (disaggDual D W) (disaggRHS b u)).Nonempty := by
    rwa [← polyDisaggSet_eq_tauCeti_polyhedron]
  rw [polyDisaggSet_eq_tauCeti_polyhedron, Convex.mem_recessionCone_polyhedron_iff hne']
  simp only [Sum.forall, disaggDual, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨⟨h1a, h1b⟩, ⟨h2, ⟨h3, _⟩⟩⟩
    have hW : W *ᵥ (r.2.1 - r.2.2) ≤ 0 := fun i ↦ by
      have hi : (0 : ℝ) ≤ -(W *ᵥ (r.2.1 - r.2.2)) i := h2 i
      change (W *ᵥ (r.2.1 - r.2.2)) i ≤ (0 : ℝ); linarith
    have hdiff : r.2.1 - r.2.2 = 0 := hW_bdd _ hW
    have hGL : r.2.1 = r.2.2 := sub_eq_zero.mp hdiff
    have hr1 : r.1 = 0 := funext fun t ↦ by
      have ha : (0 : ℝ) ≤ r.1 t - (D *ᵥ (r.2.1 - r.2.2)) t := h1a t
      have hb : (0 : ℝ) ≤ (D *ᵥ (r.2.1 - r.2.2)) t - r.1 t := h1b t
      rw [hdiff, mulVec_zero, Pi.zero_apply] at ha hb
      change r.1 t = (0 : ℝ); linarith
    exact ⟨hr1, hGL, fun j ↦ h3 j⟩
  · rintro ⟨hr1, hGL, hrG⟩
    have hrL : 0 ≤ r.2.2 := hGL ▸ hrG
    refine ⟨⟨fun t ↦ by simp [hr1, hGL], fun t ↦ by simp [hr1, hGL]⟩,
      ⟨fun i ↦ by simp [hGL], ⟨fun j ↦ hrG j, fun j ↦ hrL j⟩⟩⟩

/-! ### 3. Concave quadratic extreme-point reduction and boundedness sharpness -/

/-- The inner quadratic slack functional
$(\mathbf{p}^0)^\top \mathbf{Q} \mathbf{p}^0 + \mathbf{y}^\top \mathbf{p}^0 + z -
c_b (\mathbf{p}^g)^\top \mathbf{1} + c_s (\mathbf{p}^\ell)^\top \mathbf{1}$
minimized over $(\mathbf{p}^0, \mathbf{p}^g, \mathbf{p}^\ell) \in \mathcal{D}$ in Equation (29). -/
def innerQuadSlack {T_idx n : Type*} [Fintype T_idx] [Fintype n] (cb cs : ℝ)
    (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ)
    (w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)) : ℝ :=
  w.1 ⬝ᵥ (Q *ᵥ w.1) + w.1 ⬝ᵥ y + z - cb * (w.2.1 ⬝ᵥ onesVec n) + cs * (w.2.2 ⬝ᵥ onesVec n)

lemma innerQuadSlack_def {T_idx n : Type*} [Fintype T_idx] [Fintype n] (cb cs : ℝ)
    (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ)
    (w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)) :
    innerQuadSlack cb cs Q y z w =
      w.1 ⬝ᵥ (Q *ᵥ w.1) + w.1 ⬝ᵥ y + z - cb * (w.2.1 ⬝ᵥ onesVec n) +
        cs * (w.2.2 ⬝ᵥ onesVec n) := by rfl

@[simp, grind =]
lemma innerQuadSlack_apply {T_idx n : Type*} [Fintype T_idx] [Fintype n] (cb cs : ℝ)
    (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ)
    (w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)) :
    innerQuadSlack cb cs Q y z w =
      w.1 ⬝ᵥ (Q *ᵥ w.1) + w.1 ⬝ᵥ y + z - cb * (w.2.1 ⬝ᵥ onesVec n) +
        cs * (w.2.2 ⬝ᵥ onesVec n) := by rfl

/-- Adding a ray `(0, v, v)` shifts `innerQuadSlack` by `(cs - cb) * (v ⬝ᵥ onesVec n)`. -/
theorem innerQuadSlack_add_zero_ray {T_idx n : Type*} [Fintype T_idx] [Fintype n]
    (cb cs : ℝ) (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ)
    (w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)) (v : n → ℝ) :
    innerQuadSlack cb cs Q y z (w + (0, v, v)) =
      innerQuadSlack cb cs Q y z w + (cs - cb) * (v ⬝ᵥ onesVec n) := by
  simp only [innerQuadSlack_apply, Prod.fst_add, add_zero, Prod.snd_add, add_dotProduct]
  ring

/-- When `-Q` is positive semidefinite, `innerQuadSlack cb cs Q y z` is concave on any convex
subset `S`. -/
theorem concaveOn_innerQuadSlack {T_idx n : Type*} [Fintype T_idx] [Fintype n]
    (cb cs : ℝ) {Q : Matrix T_idx T_idx ℝ} (hQ : (-Q).PosSemidef)
    (y : T_idx → ℝ) (z : ℝ) {S : Set ((T_idx → ℝ) × (n → ℝ) × (n → ℝ))} (hS : Convex ℝ S) :
    ConcaveOn ℝ S (innerQuadSlack cb cs Q y z) := by
  refine ⟨hS, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  have hQsym : (-Q).IsSymm := by
    ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hQ.isHermitian.eq i) j
  have hnegQ : ∀ u v : T_idx → ℝ, u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
    intro u v
    have h1 : u ⬝ᵥ ((-Q) *ᵥ v) = v ⬝ᵥ ((-Q) *ᵥ u) := by
      calc u ⬝ᵥ ((-Q) *ᵥ v) = (u ᵥ* (-Q)) ⬝ᵥ v := dotProduct_mulVec u (-Q) v
        _ = ((-Q)ᵀ *ᵥ u) ⬝ᵥ v := by rw [← mulVec_transpose]
        _ = ((-Q) *ᵥ u) ⬝ᵥ v := by rw [hQsym.eq]
        _ = v ⬝ᵥ ((-Q) *ᵥ u) := dotProduct_comm _ _
    simp only [neg_mulVec, dotProduct_neg] at h1; linarith
  have hpsd_diff : 0 ≤ (w₁.1 - w₂.1) ⬝ᵥ ((-Q) *ᵥ (w₁.1 - w₂.1)) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (w₁.1 - w₂.1)
  have hquad_le :
      a * (w₁.1 ⬝ᵥ (Q *ᵥ w₁.1)) + b * (w₂.1 ⬝ᵥ (Q *ᵥ w₂.1)) ≤
        (a • w₁.1 + b • w₂.1) ⬝ᵥ (Q *ᵥ (a • w₁.1 + b • w₂.1)) := by
    have hid :
        (a • w₁.1 + b • w₂.1) ⬝ᵥ (Q *ᵥ (a • w₁.1 + b • w₂.1)) -
          (a * (w₁.1 ⬝ᵥ (Q *ᵥ w₁.1)) + b * (w₂.1 ⬝ᵥ (Q *ᵥ w₂.1))) =
          a * b * ((w₁.1 - w₂.1) ⬝ᵥ ((-Q) *ᵥ (w₁.1 - w₂.1))) := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      simp only [dotProduct_add, dotProduct_smul, mulVec_add, mulVec_smul, add_dotProduct,
        smul_dotProduct, smul_eq_mul, neg_mulVec, mulVec_sub, dotProduct_sub, sub_dotProduct,
        dotProduct_neg, hnegQ w₂.1 w₁.1]
      ring
    have hnn : 0 ≤ a * b * ((w₁.1 - w₂.1) ⬝ᵥ ((-Q) *ᵥ (w₁.1 - w₂.1))) := by positivity
    linarith
  have hlin_comb :
      (a • w₁.1 + b • w₂.1) ⬝ᵥ y + z - cb * ((a • w₁.2.1 + b • w₂.2.1) ⬝ᵥ onesVec n) +
        cs * ((a • w₁.2.2 + b • w₂.2.2) ⬝ᵥ onesVec n) =
      a * (w₁.1 ⬝ᵥ y + z - cb * (w₁.2.1 ⬝ᵥ onesVec n) + cs * (w₁.2.2 ⬝ᵥ onesVec n)) +
        b * (w₂.1 ⬝ᵥ y + z - cb * (w₂.2.1 ⬝ᵥ onesVec n) + cs * (w₂.2.2 ⬝ᵥ onesVec n)) := by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    calc _ = (a * (w₁.1 ⬝ᵥ y) + b * (w₂.1 ⬝ᵥ y)) + (a + b) * z -
          cb * (a * (w₁.2.1 ⬝ᵥ onesVec n) + b * (w₂.2.1 ⬝ᵥ onesVec n)) +
          cs * (a * (w₁.2.2 ⬝ᵥ onesVec n) + b * (w₂.2.2 ⬝ᵥ onesVec n)) := by rw [hab, one_mul]
      _ = _ := by ring
  calc
    a • innerQuadSlack cb cs Q y z w₁ + b • innerQuadSlack cb cs Q y z w₂
      = a * (w₁.1 ⬝ᵥ (Q *ᵥ w₁.1)) + b * (w₂.1 ⬝ᵥ (Q *ᵥ w₂.1)) +
          (a * (w₁.1 ⬝ᵥ y + z - cb * (w₁.2.1 ⬝ᵥ onesVec n) + cs * (w₁.2.2 ⬝ᵥ onesVec n)) +
            b * (w₂.1 ⬝ᵥ y + z - cb * (w₂.2.1 ⬝ᵥ onesVec n) + cs * (w₂.2.2 ⬝ᵥ onesVec n))) := by
        simp only [innerQuadSlack_apply, smul_eq_mul]; ring
    _ ≤ (a • w₁.1 + b • w₂.1) ⬝ᵥ (Q *ᵥ (a • w₁.1 + b • w₂.1)) +
          ((a • w₁.1 + b • w₂.1) ⬝ᵥ y + z - cb * ((a • w₁.2.1 + b • w₂.2.1) ⬝ᵥ onesVec n) +
            cs * ((a • w₁.2.2 + b • w₂.2.2) ⬝ᵥ onesVec n)) := by
        rw [← hlin_comb]; linarith
    _ = innerQuadSlack cb cs Q y z (a • w₁ + b • w₂) := by
        simp only [innerQuadSlack_apply, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add]
        ring

private lemma innerQuadSlack_recession_nondecreasing
    {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hne : (polyDisaggSet D b W u).Nonempty)
    (hW_bdd : ∀ r : n → ℝ, W *ᵥ r ≤ 0 → r = 0)
    {cb cs : ℝ} (hcbcs : cb ≤ cs) (Q : Matrix T_idx T_idx ℝ) (y : T_idx → ℝ) (z : ℝ)
    (w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ))
    (_ : w ∈ TauCeti.polyhedron (disaggDual D W) (disaggRHS b u))
    (r : (T_idx → ℝ) × (n → ℝ) × (n → ℝ))
    (hr : r ∈ Set.recessionCone ℝ (TauCeti.polyhedron (disaggDual D W) (disaggRHS b u))) :
    innerQuadSlack cb cs Q y z w ≤ innerQuadSlack cb cs Q y z (w + r) := by
  rw [← polyDisaggSet_eq_tauCeti_polyhedron] at hr
  obtain ⟨hr1, hrGL, hrG⟩ := (mem_recessionCone_polyDisaggSet_iff_of_bounded hne hW_bdd).mp hr
  have hr_eq : r = (0, r.2.1, r.2.1) := by ext <;> simp [hr1, hrGL]
  rw [hr_eq, innerQuadSlack_add_zero_ray]
  have hdot : 0 ≤ r.2.1 ⬝ᵥ onesVec n := by
    rw [dotProduct_onesVec]; exact Finset.sum_nonneg fun i _ ↦ hrG i
  linarith [mul_nonneg (sub_nonneg.mpr hcbcs) hdot]

/-- **Extreme-point reformulation of concave quadratic feasibility over $\mathcal{D}$**
(Equations (29)–(31)): assuming $c_b \le c_s$, $-\mathbf{Q} \succeq 0$, and bounded net DER
polyhedron ($\mathbf{W}\mathbf{r} \le \mathbf{0} \implies \mathbf{r} = \mathbf{0}$), nonnegativity
of `innerQuadSlack` over $\mathcal{D}$ is equivalent to nonnegativity over
$\mathcal{I} = \mathrm{extremePoints}(\mathcal{D})$. -/
theorem forall_mem_polyDisaggSet_innerQuadSlack_iff_extremePoints
    {T_idx m n : Type*} [Fintype T_idx] [Finite m] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hW_bdd : ∀ r : n → ℝ, W *ᵥ r ≤ 0 → r = 0)
    {cb cs : ℝ} (hcbcs : cb ≤ cs) {Q : Matrix T_idx T_idx ℝ} (hQ : (-Q).PosSemidef)
    (y : T_idx → ℝ) (z : ℝ) :
    (∀ w ∈ polyDisaggSet D b W u, 0 ≤ innerQuadSlack cb cs Q y z w) ↔
      ∀ w ∈ Set.extremePoints ℝ (polyDisaggSet D b W u), 0 ≤ innerQuadSlack cb cs Q y z w := by
  by_cases hne : (polyDisaggSet D b W u).Nonempty
  · rw [polyDisaggSet_eq_tauCeti_polyhedron]
    exact (concaveOn_innerQuadSlack cb cs hQ y z
      TauCeti.convex_polyhedron).forall_mem_polyhedron_iff_extremePoints
      (disaggDual_line_free D W)
      (innerQuadSlack_recession_nondecreasing hne hW_bdd hcbcs Q y z) 0
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- **Extreme-point attainment for the concave QP subproblem over $\mathcal{D}$**
(Section III-B, lines 695–699): assuming $\mathcal{D}$ is nonempty, $c_b \le c_s$,
$-\mathbf{Q} \succeq 0$, and bounded net DER polyhedron, `innerQuadSlack` attains its global
minimum on $\mathcal{D}$ at an extreme point of $\mathcal{D}$. -/
theorem exists_isMinOn_polyDisaggSet_innerQuadSlack_extremePoints
    {T_idx m n : Type*} [Fintype T_idx] [Finite m] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hne : (polyDisaggSet D b W u).Nonempty)
    (hW_bdd : ∀ r : n → ℝ, W *ᵥ r ≤ 0 → r = 0)
    {cb cs : ℝ} (hcbcs : cb ≤ cs) {Q : Matrix T_idx T_idx ℝ} (hQ : (-Q).PosSemidef)
    (y : T_idx → ℝ) (z : ℝ) :
    ∃ w ∈ Set.extremePoints ℝ (polyDisaggSet D b W u),
      IsMinOn (innerQuadSlack cb cs Q y z) (polyDisaggSet D b W u) w := by
  rw [polyDisaggSet_eq_tauCeti_polyhedron]
  have hne' : (TauCeti.polyhedron (disaggDual D W) (disaggRHS b u)).Nonempty := by
    rwa [← polyDisaggSet_eq_tauCeti_polyhedron]
  exact (concaveOn_innerQuadSlack cb cs hQ y z
    TauCeti.convex_polyhedron).exists_isMinOn_polyhedron_extremePoints
    (disaggDual_line_free D W) hne'
    (innerQuadSlack_recession_nondecreasing hne hW_bdd hcbcs Q y z)

/-- **Sharpness of boundedness of $\{p \mid \mathbf{W}p \le \mathbf{u}\}$**: on the unbounded
ray polyhedron $-p \le 0$ ($p \ge 0$) with $p^0 = p$, $0 < c_b = 1 < c_s = 2$, $\mathbf{Q} = [-1]
\preceq 0$, $\mathbf{y} = [2]$, and $z = 0$, the concave quadratic slack is nonnegative at every
extreme point of $\mathcal{D}$ (namely $(0, 0, 0)$) yet takes value $-2 < 0$ at $(2, 2, 0) \in
\mathcal{D}^+$. -/
theorem exists_unbounded_extremePoint_nonneg_not_forall :
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := 0
    let W : Matrix (Fin 1) (Fin 1) ℝ := -1
    let u : Fin 1 → ℝ := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := -1
    (-Q).PosSemidef ∧
      (∀ w ∈ Set.extremePoints ℝ (polyDisaggSet D b W u),
        0 ≤ innerQuadSlack 1 2 Q ![2] 0 w) ∧
      ∃ w ∈ orthogDisaggSet D b W u, innerQuadSlack 1 2 Q ![2] 0 w < 0 := by
  intro D b W u Q
  have hQ : (-Q).PosSemidef := by
    have heq : -Q = (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴴ * 1 := by simp [Q]
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self 1
  refine ⟨hQ, ?_, ?_⟩
  · intro w hw
    have hw_orth := extremePoints_polyDisaggSet_subset_orthogDisaggSet D b W u hw
    obtain ⟨hp0, hW, hpG, hpL, horth⟩ := mem_orthogDisaggSet_iff.mp hw_orth
    have hw_zero : w = (0, 0, 0) := by
      have hpG_eq : w.2.1 0 = 0 := by
        by_contra hne
        have hpG_pos : 0 < w.2.1 0 := lt_of_le_of_ne (hpG 0) (Ne.symm hne)
        have hpL_eq : w.2.2 0 = 0 := (isElementwiseOrthogonal_iff.mp horth 0).resolve_left hne
        let w₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, 0, 0)
        let w₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := ((2 : ℝ) • w.1, (2 : ℝ) • w.2.1, 0)
        have hw₁ : w₁ ∈ polyDisaggSet D b W u := (zero_mem_polyDisaggSet_iff).mpr le_rfl
        have hw₂ : w₂ ∈ polyDisaggSet D b W u := by
          refine mem_polyDisaggSet_iff.mpr ⟨?_, ?_, fun i ↦ ?_, fun _ ↦ le_rfl⟩
          · ext i; fin_cases i
            have ht := congrFun hp0 0
            simp only [D, b, Matrix.one_mulVec, Pi.sub_apply, hpL_eq, sub_zero, add_zero] at ht
            simp [w₂, D, b, Matrix.one_mulVec, ht]
          · intro i; fin_cases i
            change (W *ᵥ ((2 : ℝ) • w.2.1 - 0)) 0 ≤ u 0
            simp only [W, u, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.smul_apply,
              Pi.zero_apply, sub_zero, smul_eq_mul]
            linarith
          · fin_cases i
            change (0 : ℝ) ≤ ((2 : ℝ) • w.2.1) 0
            simp only [Pi.smul_apply, smul_eq_mul]; linarith
        have hseg : w ∈ openSegment ℝ w₁ w₂ := by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          ext i <;> fin_cases i
          · simp [w₁, w₂]
          · simp [w₁, w₂]
          · simp [w₁, w₂, hpL_eq]
        have heq := (mem_extremePoints.mp hw).2 w₁ hw₁ w₂ hw₂ hseg
        have h0 := congrFun (congrArg (fun x ↦ x.2.1) heq.1) 0
        simp [w₁] at h0; linarith
      have hpL_eq : w.2.2 0 = 0 := by
        have h0 := hW 0
        simp only [W, u, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.sub_apply, hpG_eq,
          zero_sub, neg_neg, Pi.zero_apply] at h0
        exact le_antisymm h0 (hpL 0)
      have hp0_eq : w.1 0 = 0 := by
        have ht := congrFun hp0 0
        simpa [D, b, Matrix.one_mulVec, hpG_eq, hpL_eq] using ht
      ext i <;> fin_cases i <;> simp [hp0_eq, hpG_eq, hpL_eq]
    rw [hw_zero]
    simp [innerQuadSlack_apply]
  · refine ⟨(![2], ![2], 0), ?_, ?_⟩
    · refine mem_orthogDisaggSet_iff.mpr
        ⟨?_, ?_, ?_, fun _ ↦ le_rfl, isElementwiseOrthogonal_zero_right _⟩
      · ext i; fin_cases i; simp [D, b, Matrix.one_mulVec]
      · intro i; fin_cases i; norm_num [W, u, Matrix.neg_mulVec, Matrix.one_mulVec]
      · intro i; fin_cases i; norm_num
    · norm_num [innerQuadSlack_apply, Q, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct,
        Fin.sum_univ_one, onesVec_apply]

end Papers.arxiv_2207_12685
