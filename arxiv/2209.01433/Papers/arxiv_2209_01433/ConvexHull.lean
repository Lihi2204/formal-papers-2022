module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Gomez, Weijun Xie, "A note on
   quadratic constraints with indicator variables: Convex hull description and perspective
   relaxation", arXiv:2209.01433, https://arxiv.org/abs/2209.01433. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import Papers.arxiv_2209_01433.Projection

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Structure of the Convex Hull and Submodular Facet Inequalities

Formalizes Section 3 (Propositions 2–3, Theorem 1, and Examples 1–2) and Section 4.1 (submodular
valid inequalities and the facet-defining base inequality) of Gómez and Xie (`arXiv:2209.01433`),
using only standard Lean axioms.

## Main declarations

- **Section 3 — Validity, optimality, and convex-hull characterization**:
  `indicatorQuadSet_subset_polyBaseSet`, `convexHull_indicatorQuadSet_subset_polyHullSet`
  (Proposition 2), `isLeast_linObj_polyBaseSet_iff`, `isLeast_linObj_polyHullSet_iff`,
  `prop_optD` (Proposition 3), and `convexHull_indicatorQuadSet_eq_iInter_polyHullSet`
  (Theorem 1).
- **Section 3 — Examples 1 and 2**:
  `stdBasisVec`, `polyHullSet_stdBasisVec` (Example 1), `convexHull_cardEqBinarySet`,
  `polyHullSet_onesVec_cardEqBinarySet`, and `sum_abs_le_sqrt_of_mem_convexHull_cardEqBinarySet`
  (Example 2).
- **Section 4.1 — Submodular inequalities and base facet**:
  `sqrtWeightFn`, `isPolymatroidFn_sqrtWeightFn`, `marginalSqrt`, `submodular_ineq1_valid`,
  `submodular_ineq2_valid`, `polyRestrictedSet`, `base_ineq_valid`, `baseIneqFace`,
  `baseIneqFace_isExposed`, and `base_ineq_facet_defining`.

## Source correspondence

- `main.tex` (`arXiv:2209.01433`):
  Section 3 (Proposition 2 `prop:valid`, Proposition 3 `prop:optD`, Theorem 1 `theo:hull`,
  Example 1 `ex:bigM`, Example 2 `ex:card`),
  Section 4.1 (`\eqref{eq:submodular1}`, `\eqref{eq:submodular2}`, `\eqref{eq:base}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_01433

open scoped InnerProductSpace BigOperators

/-! ### Helper vectors and convexity lemmas -/

/-- The $i$-th standard basis vector $\bm{e}_i \in \mathbb{R}^n$. -/
noncomputable def stdBasisVec (n : ℕ) (i : Fin n) : Euc n :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

lemma stdBasisVec_def (n : ℕ) (i : Fin n) :
    stdBasisVec n i = WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by rfl

@[simp, grind =]
lemma stdBasisVec_apply (n : ℕ) (i j : Fin n) :
    stdBasisVec n i j = if j = i then 1 else 0 := by
  simp [stdBasisVec]

private lemma linObj_add {n : ℕ} (a c : Euc n) (p q : Euc n × Euc n) :
    linObj a c (p + q) = linObj a c p + linObj a c q := by
  rcases p with ⟨x, z⟩; rcases q with ⟨y, w⟩
  simp only [Prod.mk_add_mk, linObj_apply, inner_add_right]
  ring

private lemma linObj_smul {n : ℕ} (a c : Euc n) (r : ℝ) (p : Euc n × Euc n) :
    linObj a c (r • p) = r * linObj a c p := by
  rcases p with ⟨x, z⟩
  simp only [Prod.smul_mk, linObj_apply, inner_smul_right]
  ring

private lemma convex_linObj_ge {n : ℕ} (a c : Euc n) (v : ℝ) :
    Convex ℝ {p : Euc n × Euc n | v ≤ linObj a c p} := by
  intro p hp q hq r s hr hs hrs
  change v ≤ linObj a c (r • p + s • q)
  rw [linObj_add, linObj_smul, linObj_smul]
  have hp' : v ≤ linObj a c p := hp
  have hq' : v ≤ linObj a c q := hq
  calc v = r * v + s * v := by rw [← add_mul, hrs, one_mul]
    _ ≤ r * linObj a c p + s * linObj a c q :=
        add_le_add (mul_le_mul_of_nonneg_left hp' hr) (mul_le_mul_of_nonneg_left hq' hs)

private lemma convex_abs_sum_le_affine {n : ℕ} (α d : Euc n) (b : ℝ) :
    Convex ℝ {p : Euc n × Euc n |
      ∑ i : Fin n, |α i * p.1 i| ≤ b + ∑ i : Fin n, d i * p.2 i} := by
  rintro ⟨x, z⟩ hx ⟨y, w⟩ hy r s hr hs hrs
  have hx' : ∑ i : Fin n, |α i * x i| ≤ b + ∑ i : Fin n, d i * z i := hx
  have hy' : ∑ i : Fin n, |α i * y i| ≤ b + ∑ i : Fin n, d i * w i := hy
  change ∑ i : Fin n, |α i * (r • x + s • y) i| ≤ b + ∑ i : Fin n, d i * (r • z + s • w) i
  have htri : ∑ i : Fin n, |α i * (r • x + s • y) i| ≤
      r * (∑ i : Fin n, |α i * x i|) + s * (∑ i : Fin n, |α i * y i|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : α i * (r • x + s • y) i = r * (α i * x i) + s * (α i * y i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1]
    calc |r * (α i * x i) + s * (α i * y i)|
        ≤ |r * (α i * x i)| + |s * (α i * y i)| := abs_add_le _ _
      _ = r * |α i * x i| + s * |α i * y i| := by
          rw [abs_mul r, abs_mul s, abs_of_nonneg hr, abs_of_nonneg hs]
  have hlin : b + ∑ i : Fin n, d i * (r • z + s • w) i =
      r * (b + ∑ i : Fin n, d i * z i) + s * (b + ∑ i : Fin n, d i * w i) := by
    have hsum : ∑ i : Fin n, d i * (r • z + s • w) i =
        r * (∑ i : Fin n, d i * z i) + s * (∑ i : Fin n, d i * w i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hb : r * b + s * b = b := by rw [← add_mul, hrs, one_mul]
    rw [hsum]; linarith
  rw [hlin]
  exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left hx' hr)
    (mul_le_mul_of_nonneg_left hy' hs))

private lemma exists_isLeast_discreteObj {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (hZne : Z.Nonempty) (a c : Euc n) : ∃ v : ℝ, IsLeast (discreteObj a c '' Z) v := by
  have hfin : Z.Finite := (finite_binaryCube n).subset hZ
  have hne : hfin.toFinset.Nonempty := by
    rcases hZne with ⟨z, hz⟩
    exact ⟨z, hfin.mem_toFinset.mpr hz⟩
  obtain ⟨z, hz, hmin⟩ := hfin.toFinset.exists_min_image (discreteObj a c) hne
  refine ⟨discreteObj a c z, ⟨z, hfin.mem_toFinset.mp hz, rfl⟩, ?_⟩
  rintro _ ⟨z', hz', rfl⟩
  exact hmin z' (hfin.mem_toFinset.mpr hz')

/-! ### Section 3: Validity, optimality, and convex hull characterization -/

/-- **Proposition 2** (`prop:valid`, `main.tex` lines 157–168), base-set inclusion:
for $Z \subseteq \{0, 1\}^n$ and any $\bm{\alpha} \in \mathbb{R}^n$,
$X(Z) \subseteq P_0(\bm{\alpha})$. -/
theorem indicatorQuadSet_subset_polyBaseSet {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (α : Euc n) : indicatorQuadSet Z ⊆ polyBaseSet Z α := by
  rintro ⟨x, z⟩ hxz
  rcases mem_indicatorQuadSet_iff.mp hxz with ⟨hz, hnorm, hcomp⟩
  rw [mem_polyBaseSet_iff]
  refine ⟨hz, ?_⟩
  have hrewrite : ∑ i : Fin n, |α i * x i| =
      ∑ i : Fin n, |α i * Real.sqrt (z i)| * |x i| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases mem_binaryCube_iff.mp (hZ hz) i with hz0 | hz1
    · have hx0 : x i = 0 := by have hc := hcomp i; rw [hz0] at hc; linarith
      simp [hx0]
    · simp [hz1, abs_mul]
  rw [hrewrite]
  calc ∑ i : Fin n, |α i * Real.sqrt (z i)| * |x i|
      ≤ Real.sqrt (∑ i : Fin n, |α i * Real.sqrt (z i)| ^ 2) *
          Real.sqrt (∑ i : Fin n, |x i| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = Real.sqrt (∑ i : Fin n, (α i) ^ 2 * z i) * Real.sqrt (∑ i : Fin n, (x i) ^ 2) := by
        congr 2
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq_abs, mul_pow, Real.sq_sqrt (binary_coord_props (hZ hz) i).1]
        · refine Finset.sum_congr rfl fun i _ ↦ sq_abs (x i)
    _ ≤ Real.sqrt (∑ i : Fin n, (α i) ^ 2 * z i) * 1 := by
        gcongr; rw [← norm_sq_eq_sum]; exact Real.sqrt_le_one.mpr hnorm
    _ = Real.sqrt (∑ i : Fin n, (α i) ^ 2 * z i) := mul_one _

/-- **Proposition 2** (`prop:valid`, `main.tex` lines 157–168):
for $Z \subseteq \{0, 1\}^n$ and any $\bm{\alpha} \in \mathbb{R}^n$,
$\mathrm{conv}(X(Z)) \subseteq P(\bm{\alpha})$. -/
theorem convexHull_indicatorQuadSet_subset_polyHullSet {n : ℕ} {Z : Set (Euc n)}
    (hZ : Z ⊆ binaryCube n) (α : Euc n) :
    convexHull ℝ (indicatorQuadSet Z) ⊆ polyHullSet Z α := by
  rw [polyHullSet_def]
  exact convexHull_mono (indicatorQuadSet_subset_polyBaseSet hZ α)

/-- **Proposition 3** (`prop:optD`, `main.tex` lines 171–196), mixed-integer step:
minimizing $\bm{a}'\bm{x} + \bm{c}'\bm{z}$ over $P_0(\bm{a})$ has the same optimal value as
minimizing it over $X(Z)$. -/
theorem isLeast_linObj_polyBaseSet_iff {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (a c : Euc n) (v : ℝ) :
    IsLeast (linObj a c '' polyBaseSet Z a) v ↔
      IsLeast (linObj a c '' indicatorQuadSet Z) v := by
  rw [isLeast_linObj_indicatorQuadSet_iff hZ a c v]
  constructor
  · rintro ⟨⟨⟨x, z⟩, hxz, rfl⟩, hlb⟩
    rcases mem_polyBaseSet_iff.mp hxz with ⟨hz, hle⟩
    have h1 := discreteObj_le_linObj_of_abs_sum_le a c hle
    have hopt := optPolyVec_abs_sum_and_obj a c (binaryCube_subset_unitCube n (hZ hz))
    have h2 : linObj a c (x, z) ≤ discreteObj a c z :=
      hlb ⟨(optPolyVec a z, z), mem_polyBaseSet_iff.mpr ⟨hz, hopt.1⟩, hopt.2⟩
    refine ⟨⟨z, hz, (le_antisymm h2 h1).symm⟩, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    have hopt' := optPolyVec_abs_sum_and_obj a c (binaryCube_subset_unitCube n (hZ hz'))
    exact hlb ⟨(optPolyVec a z', z'), mem_polyBaseSet_iff.mpr ⟨hz', hopt'.1⟩, hopt'.2⟩
  · rintro ⟨⟨z, hz, rfl⟩, hlb⟩
    have hopt := optPolyVec_abs_sum_and_obj a c (binaryCube_subset_unitCube n (hZ hz))
    refine ⟨⟨(optPolyVec a z, z), mem_polyBaseSet_iff.mpr ⟨hz, hopt.1⟩, hopt.2⟩, ?_⟩
    rintro _ ⟨⟨x', z'⟩, hxz', rfl⟩
    rcases mem_polyBaseSet_iff.mp hxz' with ⟨hz', hle'⟩
    exact (hlb ⟨z', hz', rfl⟩).trans (discreteObj_le_linObj_of_abs_sum_le a c hle')

/-- **Proposition 3** (`prop:optD`, `main.tex` lines 171–196), convex-hull step:
minimizing $\bm{a}'\bm{x} + \bm{c}'\bm{z}$ over $P(\bm{a})$ has the same optimal value as
minimizing it over $X(Z)$. -/
theorem isLeast_linObj_polyHullSet_iff {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (a c : Euc n) (v : ℝ) :
    IsLeast (linObj a c '' polyHullSet Z a) v ↔
      IsLeast (linObj a c '' indicatorQuadSet Z) v := by
  rw [← isLeast_linObj_polyBaseSet_iff hZ a c v]
  have hback : ∀ w : ℝ, IsLeast (linObj a c '' polyBaseSet Z a) w →
      IsLeast (linObj a c '' polyHullSet Z a) w := by
    rintro w ⟨⟨p, hp, hpw⟩, hlb⟩
    refine ⟨⟨p, by rw [polyHullSet_def]; exact subset_convexHull ℝ _ hp, hpw⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    rw [polyHullSet_def] at hq
    exact convexHull_min (fun r hr ↦ hlb ⟨r, hr, rfl⟩) (convex_linObj_ge a c w) hq
  refine ⟨fun hv ↦ ?_, hback v⟩
  have hPne : (polyHullSet Z a).Nonempty := by
    rcases hv.1 with ⟨p, hp, -⟩; exact ⟨p, hp⟩
  have hZne : Z.Nonempty := by
    by_contra hZe
    rw [Set.not_nonempty_iff_eq_empty] at hZe
    have hbase : polyBaseSet Z a = ∅ := by ext ⟨x, z⟩; simp [hZe]
    rw [polyHullSet_def, hbase, convexHull_empty] at hPne
    exact hPne.ne_empty rfl
  obtain ⟨w, hw⟩ := exists_isLeast_discreteObj hZ hZne a c
  have hw_base : IsLeast (linObj a c '' polyBaseSet Z a) w :=
    (isLeast_linObj_polyBaseSet_iff hZ a c w).mpr
      ((isLeast_linObj_indicatorQuadSet_iff hZ a c w).mpr hw)
  rwa [hv.unique (hback w hw_base)]

/-- **Proposition 3** (`prop:optD`, `main.tex` lines 171–196): for nonempty
$Z \subseteq \{0, 1\}^n$ and any $\bm{a}, \bm{c} \in \mathbb{R}^n$, Problems `\eqref{eq:optDiag}`
and `\eqref{eq:hull_diag}` attain the same optimal objective value $v$, and there exists a point
$(\bm{x}, \bm{z}) \in X(Z) \subseteq P(\bm{a})$ simultaneously optimal for both. -/
theorem prop_optD {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n) (hZne : Z.Nonempty)
    (a c : Euc n) :
    ∃ (v : ℝ) (p : Euc n × Euc n),
      IsLeast (linObj a c '' indicatorQuadSet Z) v ∧
      IsLeast (linObj a c '' polyHullSet Z a) v ∧
      p ∈ indicatorQuadSet Z ∧ p ∈ polyHullSet Z a ∧ linObj a c p = v := by
  obtain ⟨v, hv_disc⟩ := exists_isLeast_discreteObj hZ hZne a c
  have hv_ind := (isLeast_linObj_indicatorQuadSet_iff hZ a c v).mpr hv_disc
  have hv_hull := (isLeast_linObj_polyHullSet_iff hZ a c v).mpr hv_ind
  rcases hv_ind.1 with ⟨p, hp, hval⟩
  have hp_hull : p ∈ polyHullSet Z a := by
    rw [polyHullSet_def]
    exact subset_convexHull ℝ _ (indicatorQuadSet_subset_polyBaseSet hZ a hp)
  exact ⟨v, p, hv_ind, hv_hull, hp, hp_hull, hval⟩

/-- **Theorem 1** (`theo:hull`, `main.tex` lines 199–214): for any $Z \subseteq \{0, 1\}^n$,
$\mathrm{conv}(X(Z)) = \bigcap_{\bm{\alpha} \in \mathbb{R}^n} P(\bm{\alpha})$. -/
theorem convexHull_indicatorQuadSet_eq_iInter_polyHullSet {n : ℕ} {Z : Set (Euc n)}
    (hZ : Z ⊆ binaryCube n) :
    convexHull ℝ (indicatorQuadSet Z) = ⋂ α : Euc n, polyHullSet Z α := by
  refine Set.Subset.antisymm
    (Set.subset_iInter fun α ↦ convexHull_indicatorQuadSet_subset_polyHullSet hZ α) ?_
  by_cases hZne : Z.Nonempty
  · intro p hp
    by_contra hp_not
    have hK_closed : IsClosed (convexHull ℝ (indicatorQuadSet Z)) :=
      (isCompact_indicatorQuadSet hZ).convexHull.isClosed
    obtain ⟨L, u, hLp, hLu⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hK_closed hp_not
    let a : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ L (stdBasisVec n i, 0))
    let c : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ L (0, stdBasisVec n i))
    have hL_eq : ∀ q : Euc n × Euc n, L q = linObj a c q := by
      rintro ⟨x, z⟩
      have hdecomp : (x, z) =
          (∑ i : Fin n, x i • (stdBasisVec n i, (0 : Euc n))) +
            (∑ i : Fin n, z i • ((0 : Euc n), stdBasisVec n i)) := by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, stdBasisVec_apply]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum, map_sum]
      simp_rw [map_smul, smul_eq_mul]
      rw [linObj_apply, inner_eq_sum, inner_eq_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    obtain ⟨v, q0, -, hv_hull, hq0_ind, -, hq0_val⟩ := prop_optD hZ hZne a c
    have huv : u < v := by
      have h1 := hLu q0 (subset_convexHull ℝ _ hq0_ind)
      rwa [hL_eq q0, hq0_val] at h1
    have hvp : v ≤ linObj a c p := hv_hull.2 ⟨p, Set.mem_iInter.mp hp a, rfl⟩
    rw [hL_eq p] at hLp
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hZne
    intro p hp
    have hp0 : p ∈ polyHullSet Z 0 := Set.mem_iInter.mp hp 0
    have hbase : polyBaseSet Z 0 = ∅ := by ext ⟨x, z⟩; simp [hZne]
    rw [polyHullSet_def, hbase, convexHull_empty] at hp0
    exact False.elim hp0

/-! ### Section 3: Examples 1 and 2 -/

/-- **Example 1** (`ex:bigM`, `main.tex` lines 218–223): for $Z \subseteq \{0, 1\}^n$ and any
standard basis vector $\bm{e}_i$,
$P(\bm{e}_i) = \{(\bm{x}, \bm{z}) \in \mathbb{R}^n \times \mathrm{conv}(Z) : |x_i| \le z_i\}$. -/
theorem polyHullSet_stdBasisVec {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n) (i : Fin n) :
    polyHullSet Z (stdBasisVec n i) =
      {p : Euc n × Euc n | p.2 ∈ convexHull ℝ Z ∧ |p.1 i| ≤ p.2 i} := by
  have hbase : polyBaseSet Z (stdBasisVec n i) =
      {p : Euc n × Euc n | p.2 ∈ Z ∧ |p.1 i| ≤ p.2 i} := by
    ext ⟨x, z⟩
    simp only [mem_polyBaseSet_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun hz ↦ ?_
    have hsum1 : ∑ j : Fin n, |stdBasisVec n i j * x j| = |x i| := by
      rw [Finset.sum_eq_single i]
      · simp [stdBasisVec_apply]
      · intro j _ hji; simp [stdBasisVec_apply, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum2 : ∑ j : Fin n, (stdBasisVec n i j) ^ 2 * z j = z i := by
      rw [Finset.sum_eq_single i]
      · simp [stdBasisVec_apply]
      · intro j _ hji; simp [stdBasisVec_apply, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum1, hsum2, (binary_coord_props (hZ hz) i).2.2.2.2]
  rw [polyHullSet_def, hbase]
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min (fun ⟨x, z⟩ ⟨hz, hle⟩ ↦ ⟨subset_convexHull ℝ Z hz, hle⟩) ?_
    rintro ⟨x, z⟩ ⟨hz, hxz⟩ ⟨y, w⟩ ⟨hw, hyw⟩ a b ha hb hab
    refine ⟨convex_convexHull ℝ Z hz hw ha hb hab, ?_⟩
    change |a * x i + b * y i| ≤ a * z i + b * w i
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * z i + b * w i :=
          add_le_add (mul_le_mul_of_nonneg_left hxz ha) (mul_le_mul_of_nonneg_left hyw hb)
  · rintro ⟨x, z⟩ ⟨hz, hle⟩
    rw [convexHull_eq] at hz
    rcases hz with ⟨ι, t, w, v, hw_nonneg, hw_sum, hv_mem, hz_eq⟩
    rw [t.centerMass_eq_of_sum_1 v hw_sum] at hz_eq
    by_cases hzi : z i = 0
    · have hxi : x i = 0 := abs_nonpos_iff.mp (hzi ▸ hle)
      let pts : ι → Euc n × Euc n := fun k ↦ (x, v k)
      have hcomb : t.centerMass w pts = (x, z) := by
        rw [t.centerMass_eq_of_sum_1 pts hw_sum]
        ext j
        · simp only [pts, Prod.fst_sum, Prod.smul_fst, WithLp.ofLp_sum, Finset.sum_apply,
            PiLp.smul_apply, smul_eq_mul, ← Finset.sum_mul, hw_sum, one_mul]
        · simpa only [pts, Prod.snd_sum, Prod.smul_snd] using congrArg (fun u : Euc n ↦ u j) hz_eq
      rw [← hcomb]
      refine (convex_convexHull ℝ _).centerMass_mem hw_nonneg (by linarith) fun k hk ↦
        subset_convexHull ℝ _ ⟨hv_mem k hk, ?_⟩
      rw [hxi, abs_zero]
      exact (binary_coord_props (hZ (hv_mem k hk)) i).1
    · have hzi_pos : 0 < z i := lt_of_le_of_ne ((abs_nonneg (x i)).trans hle) (Ne.symm hzi)
      let pts : ι → Euc n × Euc n := fun k ↦
        (WithLp.toLp 2 (fun j : Fin n ↦ if j = i then (x i / z i) * v k i else x j), v k)
      have hcomb : t.centerMass w pts = (x, z) := by
        rw [t.centerMass_eq_of_sum_1 pts hw_sum]
        ext j
        · simp only [pts, Prod.fst_sum, Prod.smul_fst, WithLp.ofLp_sum, Finset.sum_apply,
            PiLp.smul_apply, smul_eq_mul]
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte]
            have hfac : ∑ k ∈ t, w k * ((x j / z j) * v k j) =
                (x j / z j) * ∑ k ∈ t, w k * v k j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
            have hzj : ∑ k ∈ t, w k * v k j = z j := by
              simpa [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using
                congrArg (fun u : Euc n ↦ u j) hz_eq
            rw [hfac, hzj, div_mul_cancel₀ _ hzi]
          · simp only [hji, ↓reduceIte, ← Finset.sum_mul, hw_sum, one_mul]
        · simpa only [pts, Prod.snd_sum, Prod.smul_snd] using congrArg (fun u : Euc n ↦ u j) hz_eq
      rw [← hcomb]
      refine (convex_convexHull ℝ _).centerMass_mem hw_nonneg (by linarith) fun k hk ↦
        subset_convexHull ℝ _ ⟨hv_mem k hk, ?_⟩
      have hv_nn : 0 ≤ v k i := (binary_coord_props (hZ (hv_mem k hk)) i).1
      simp only [pts, ↓reduceIte, abs_mul, abs_div, abs_of_pos hzi_pos, abs_of_nonneg hv_nn]
      have hratio : |x i| / z i ≤ 1 := (div_le_one hzi_pos).mpr hle
      nlinarith

private lemma hypersimplex_step {n k : ℕ} {z : Euc n} (hzc : z ∈ unitCube n)
    (hzsum : ∑ i : Fin n, z i = (k : ℝ)) {i0 i1 : Fin n} (hne : i0 ≠ i1)
    (hi0 : 0 < z i0 ∧ z i0 < 1) (hi1 : 0 < z i1 ∧ z i1 < 1) :
    let d : ℝ := min (1 - z i0) (z i1)
    let z' : Euc n := z + d • stdBasisVec n i0 - d • stdBasisVec n i1
    0 < d ∧ z' ∈ unitCube n ∧ ∑ j : Fin n, z' j = (k : ℝ) ∧
      Finset.univ.filter (fun j : Fin n ↦ 0 < z' j ∧ z' j < 1) ⊂
        Finset.univ.filter (fun j : Fin n ↦ 0 < z j ∧ z j < 1) := by
  classical
  dsimp only
  set d : ℝ := min (1 - z i0) (z i1) with hd_def
  set z' : Euc n := z + d • stdBasisVec n i0 - d • stdBasisVec n i1 with hz'_def
  have hd_pos : 0 < d := lt_min (by linarith) hi1.1
  have hz'_app : ∀ j : Fin n,
      z' j = z j + (if j = i0 then d else 0) - (if j = i1 then d else 0) := fun j ↦ by
    simp [hz'_def, stdBasisVec_apply]
  refine ⟨hd_pos, ?_, ?_, ?_⟩
  · rw [mem_unitCube_iff]
    intro j
    rw [hz'_app j]
    by_cases hj0 : j = i0
    · subst hj0
      have h1 : d ≤ 1 - z j := min_le_left _ _
      simp only [↓reduceIte, hne, sub_zero]
      exact ⟨by linarith, by linarith⟩
    · by_cases hj1 : j = i1
      · subst hj1
        have h1 : d ≤ z j := min_le_right _ _
        simp only [hne.symm, ↓reduceIte, add_zero]
        exact ⟨by linarith, by linarith⟩
      · simp only [hj0, hj1, ↓reduceIte, add_zero, sub_zero]
        exact mem_unitCube_iff.mp hzc j
  · simp_rw [hz'_app]
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, hzsum]
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro j hj
      have hjp := (Finset.mem_filter.mp hj).2
      by_cases hj0 : j = i0
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0 ▸ hi0⟩
      · by_cases hj1 : j = i1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1 ▸ hi1⟩
        · rw [hz'_app j] at hjp
          simp only [hj0, hj1, ↓reduceIte, add_zero, sub_zero] at hjp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjp⟩
    · intro heq
      rcases min_cases (1 - z i0) (z i1) with ⟨hd_eq, -⟩ | ⟨hd_eq, -⟩
      · have hmem : i0 ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < z' j ∧ z' j < 1) := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩
        have hlt := (Finset.mem_filter.mp hmem).2.2
        rw [hz'_app i0] at hlt
        simp only [↓reduceIte, hne, sub_zero] at hlt
        linarith
      · have hmem : i1 ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < z' j ∧ z' j < 1) := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i1, hi1⟩
        have hpos := (Finset.mem_filter.mp hmem).2.1
        rw [hz'_app i1] at hpos
        simp only [hne.symm, ↓reduceIte, add_zero] at hpos
        linarith

/-- The hypersimplex characterization of the convex hull of cardinality-$k$ binary vectors:
$\mathrm{conv}(\{\bm{z} \in \{0, 1\}^n : \|\bm{z}\|_1 = k\}) =
\{\bm{z} \in [0, 1]^n : \sum_{i=1}^n z_i = k\}$. -/
theorem convexHull_cardEqBinarySet (n k : ℕ) :
    convexHull ℝ (cardEqBinarySet n k) =
      {z : Euc n | z ∈ unitCube n ∧ ∑ i : Fin n, z i = (k : ℝ)} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ ?_
    · intro z hz
      rcases mem_cardEqBinarySet_iff.mp hz with ⟨hbin, hsum⟩
      refine ⟨binaryCube_subset_unitCube n hbin, ?_⟩
      have hEq : ∑ i : Fin n, z i = ∑ i : Fin n, |z i| :=
        Finset.sum_congr rfl fun i _ ↦ (binary_coord_props hbin i).2.2.1.symm
      rw [hEq, hsum]
    · intro x hx y hy a b ha hb hab
      refine ⟨convex_unitCube n hx.1 hy.1 ha hb hab, ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2, hy.2]
      rw [← add_mul, hab, one_mul]
  · intro z hz
    classical
    suffices haux : ∀ m : ℕ, ∀ z : Euc n,
        z ∈ unitCube n → ∑ i : Fin n, z i = (k : ℝ) →
        (Finset.univ.filter fun i : Fin n ↦ 0 < z i ∧ z i < 1).card ≤ m →
        z ∈ convexHull ℝ (cardEqBinarySet n k) by
      exact haux _ z hz.1 hz.2 le_rfl
    intro m
    induction m with
    | zero =>
      intro z hzc hzsum hcard
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      have hbin : z ∈ binaryCube n := by
        rw [mem_binaryCube_iff]
        intro i
        have hmem := mem_unitCube_iff.mp hzc i
        rcases hmem.1.eq_or_lt with h0 | hpos
        · exact Or.inl h0.symm
        · rcases hmem.2.eq_or_lt with h1 | hlt
          · exact Or.inr h1
          · exact False.elim (hcard (Finset.mem_univ i) ⟨hpos, hlt⟩)
      refine subset_convexHull ℝ _ (mem_cardEqBinarySet_iff.mpr ⟨hbin, ?_⟩)
      have hEq : ∑ i : Fin n, |z i| = ∑ i : Fin n, z i :=
        Finset.sum_congr rfl fun i _ ↦ (binary_coord_props hbin i).2.2.1
      rw [hEq, hzsum]
    | succ m ih =>
      intro z hzc hzsum hcard
      set F := Finset.univ.filter (fun i : Fin n ↦ 0 < z i ∧ z i < 1) with hF_def
      by_cases hFempty : F = ∅
      · exact ih z hzc hzsum (by rw [← hF_def, hFempty]; simp)
      · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
        have hi0_p : 0 < z i0 ∧ z i0 < 1 := (Finset.mem_filter.mp hi0).2
        have hF_two : ∃ i1 ∈ F, i1 ≠ i0 := by
          by_contra hnone
          push Not at hnone
          have hrest : ∀ j ∈ Finset.univ.erase i0, z j = 0 ∨ z j = 1 := by
            intro j hj
            have hjnot : j ∉ F := fun hmem ↦ (Finset.mem_erase.mp hj).1 (hnone j hmem)
            have hmem := mem_unitCube_iff.mp hzc j
            rcases hmem.1.eq_or_lt with h0 | hpos
            · exact Or.inl h0.symm
            · rcases hmem.2.eq_or_lt with h1 | hlt
              · exact Or.inr h1
              · exact False.elim (hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos, hlt⟩))
          let c : ℕ := ((Finset.univ.erase i0).filter fun j ↦ z j = 1).card
          have hc : ∑ j ∈ Finset.univ.erase i0, z j = (c : ℝ) := by
            calc ∑ j ∈ Finset.univ.erase i0, z j
                = ∑ j ∈ Finset.univ.erase i0, if z j = 1 then (1 : ℝ) else 0 := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  rcases hrest j hj with h | h <;> simp [h]
              _ = ∑ _j ∈ (Finset.univ.erase i0).filter (fun j ↦ z j = 1), (1 : ℝ) := by
                  rw [Finset.sum_filter]
              _ = (c : ℝ) := by simp [c]
          have hsplit : z i0 + (c : ℝ) = (k : ℝ) := by
            rw [← hc, Finset.add_sum_erase Finset.univ (fun j ↦ z j) (Finset.mem_univ i0), hzsum]
          by_cases hkc : k ≤ c
          · have hkc' : (k : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hkc; linarith
          · have hck' : (c : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hkc
            linarith
        obtain ⟨i1, hi1, hne10⟩ := hF_two
        have hi1_p : 0 < z i1 ∧ z i1 < 1 := (Finset.mem_filter.mp hi1).2
        have hs1 := hypersimplex_step hzc hzsum hne10.symm hi0_p hi1_p
        have hs2 := hypersimplex_step hzc hzsum hne10 hi1_p hi0_p
        dsimp only at hs1 hs2
        set d1 : ℝ := min (1 - z i0) (z i1)
        set d2 : ℝ := min (1 - z i1) (z i0)
        set z1 : Euc n := z + d1 • stdBasisVec n i0 - d1 • stdBasisVec n i1
        set z2 : Euc n := z + d2 • stdBasisVec n i1 - d2 • stdBasisVec n i0
        have hz1_mem : z1 ∈ convexHull ℝ (cardEqBinarySet n k) :=
          ih z1 hs1.2.1 hs1.2.2.1
            (Nat.lt_succ_iff.mp ((Finset.card_lt_card hs1.2.2.2).trans_le hcard))
        have hz2_mem : z2 ∈ convexHull ℝ (cardEqBinarySet n k) :=
          ih z2 hs2.2.1 hs2.2.2.1
            (Nat.lt_succ_iff.mp ((Finset.card_lt_card hs2.2.2.2).trans_le hcard))
        have hden : 0 < d1 + d2 := by linarith [hs1.1, hs2.1]
        have hw1 : 0 ≤ d2 / (d1 + d2) := div_nonneg hs2.1.le hden.le
        have hw2 : 0 ≤ d1 / (d1 + d2) := div_nonneg hs1.1.le hden.le
        have hwsum : d2 / (d1 + d2) + d1 / (d1 + d2) = 1 := by
          rw [← add_div, add_comm, div_self hden.ne']
        have hcomb : (d2 / (d1 + d2)) • z1 + (d1 / (d1 + d2)) • z2 = z := by
          ext j
          simp only [z1, z2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            stdBasisVec_apply]
          have hne : d1 + d2 ≠ 0 := hden.ne'
          by_cases hj0 : j = i0 <;> by_cases hj1 : j = i1 <;>
            simp [hj0, hj1, hne10, hne10.symm] <;> field_simp [hne] <;> ring
        rw [← hcomb]
        exact convex_convexHull ℝ _ hz1_mem hz2_mem hw1 hw2 hwsum

/-- **Example 2** (`ex:card`, `main.tex` lines 225–231): for $Z = \{\bm{z} \in \{0, 1\}^n :
\|\bm{z}\|_1 = k\}$ and $\bm{\alpha} = \mathbf{e}$,
$P(\mathbf{e}) = \{(\bm{x}, \bm{z}) \in \mathbb{R}^n \times [0, 1]^n :
\|\bm{x}\|_1 \le \sqrt{k},\; \sum_{i=1}^n z_i = k\}$. -/
theorem polyHullSet_onesVec_cardEqBinarySet (n k : ℕ) :
    polyHullSet (cardEqBinarySet n k) (onesVec n) =
      {p : Euc n × Euc n | p.2 ∈ unitCube n ∧
        ∑ i : Fin n, |p.1 i| ≤ Real.sqrt (k : ℝ) ∧ ∑ i : Fin n, p.2 i = (k : ℝ)} := by
  have hsum_eq : ∀ {z : Euc n}, z ∈ cardEqBinarySet n k → ∑ i : Fin n, z i = (k : ℝ) := by
    intro z hz
    have h1 : ∑ i : Fin n, z i = ∑ i : Fin n, |z i| :=
      Finset.sum_congr rfl fun i _ ↦
        (binary_coord_props (mem_cardEqBinarySet_iff.mp hz).1 i).2.2.1.symm
    rw [h1, (mem_cardEqBinarySet_iff.mp hz).2]
  have hbase : polyBaseSet (cardEqBinarySet n k) (onesVec n) =
      {x : Euc n | ∑ i : Fin n, |x i| ≤ Real.sqrt (k : ℝ)} ×ˢ cardEqBinarySet n k := by
    ext ⟨x, z⟩
    simp only [mem_polyBaseSet_iff, Set.mem_prod, Set.mem_ofPred_eq, onesVec_apply, one_mul,
      one_pow]
    exact ⟨fun ⟨hz, hle⟩ ↦ ⟨hsum_eq hz ▸ hle, hz⟩, fun ⟨hle, hz⟩ ↦ ⟨hz, hsum_eq hz ▸ hle⟩⟩
  rw [polyHullSet_def, hbase]
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ ?_
    · rintro ⟨x, z⟩ ⟨hx, hz⟩
      have hz' := subset_convexHull ℝ _ hz
      rw [convexHull_cardEqBinarySet] at hz'
      exact ⟨hz'.1, hx, hz'.2⟩
    · rintro ⟨x, z⟩ ⟨hz, hx, hzsum⟩ ⟨y, w⟩ ⟨hw, hy, hwsum⟩ a b ha hb hab
      refine ⟨convex_unitCube n hz hw ha hb hab, ?_, ?_⟩
      · change ∑ i : Fin n, |(a • x + b • y) i| ≤ Real.sqrt (k : ℝ)
        calc ∑ i : Fin n, |a * x i + b * y i|
            ≤ ∑ i : Fin n, (a * |x i| + b * |y i|) := Finset.sum_le_sum fun i _ ↦ by
              calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
                _ = a * |x i| + b * |y i| := by
                    rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb]
          _ = a * (∑ i : Fin n, |x i|) + b * (∑ i : Fin n, |y i|) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ a * Real.sqrt (k : ℝ) + b * Real.sqrt (k : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
          _ = Real.sqrt (k : ℝ) := by rw [← add_mul, hab, one_mul]
      · change ∑ i : Fin n, (a • z + b • w) i = (k : ℝ)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hzsum, hwsum]
        rw [← add_mul, hab, one_mul]
  · rintro ⟨x, z⟩ ⟨hz_cube, hx_norm, hz_sum⟩
    have hz_hull : z ∈ convexHull ℝ (cardEqBinarySet n k) := by
      rw [convexHull_cardEqBinarySet]; exact ⟨hz_cube, hz_sum⟩
    rw [convexHull_eq] at hz_hull
    rcases hz_hull with ⟨ι, t, w, v, hw_nonneg, hw_sum, hv_mem, hz_eq⟩
    rw [t.centerMass_eq_of_sum_1 v hw_sum] at hz_eq
    let pts : ι → Euc n × Euc n := fun j ↦ (x, v j)
    have hcomb : t.centerMass w pts = (x, z) := by
      rw [t.centerMass_eq_of_sum_1 pts hw_sum]
      ext i
      · simp only [pts, Prod.fst_sum, Prod.smul_fst, WithLp.ofLp_sum, Finset.sum_apply,
          PiLp.smul_apply, smul_eq_mul, ← Finset.sum_mul, hw_sum, one_mul]
      · simpa only [pts, Prod.snd_sum, Prod.smul_snd] using congrArg (fun u : Euc n ↦ u i) hz_eq
    rw [← hcomb]
    exact (convex_convexHull ℝ _).centerMass_mem hw_nonneg (by linarith) fun j hj ↦
      subset_convexHull ℝ _ ⟨hx_norm, hv_mem j hj⟩

/-- Corollary of **Example 2** (`ex:card`, `main.tex` line 229): every point
$(\bm{x}, \bm{z}) \in \mathrm{conv}(X(\{\bm{z} \in \{0, 1\}^n : \|\bm{z}\|_1 = k\}))$ satisfies
$\|\bm{x}\|_1 \le \sqrt{k}$. -/
theorem sum_abs_le_sqrt_of_mem_convexHull_cardEqBinarySet {n k : ℕ} {x z : Euc n}
    (hxz : (x, z) ∈ convexHull ℝ (indicatorQuadSet (cardEqBinarySet n k))) :
    ∑ i : Fin n, |x i| ≤ Real.sqrt (k : ℝ) := by
  have hsub : cardEqBinarySet n k ⊆ binaryCube n := fun _ hz ↦ (mem_cardEqBinarySet_iff.mp hz).1
  have hp := convexHull_indicatorQuadSet_subset_polyHullSet hsub (onesVec n) hxz
  rw [polyHullSet_onesVec_cardEqBinarySet] at hp
  exact hp.2.1

/-! ### Section 4.1: Submodular valid inequalities and base facet -/

/-- The set function $g(S) = \sqrt{\sum_{i \in S} \alpha_i^2}$ (`main.tex` line 251). -/
noncomputable def sqrtWeightFn {n : ℕ} (α : Euc n) (S : Finset (Fin n)) : ℝ :=
  Real.sqrt (∑ i ∈ S, (α i) ^ 2)

lemma sqrtWeightFn_def {n : ℕ} (α : Euc n) (S : Finset (Fin n)) :
    sqrtWeightFn α S = Real.sqrt (∑ i ∈ S, (α i) ^ 2) := by rfl

@[simp, grind =]
lemma sqrtWeightFn_empty {n : ℕ} (α : Euc n) : sqrtWeightFn α ∅ = 0 := by
  simp [sqrtWeightFn]

lemma sqrtWeightFn_nonneg {n : ℕ} (α : Euc n) (S : Finset (Fin n)) : 0 ≤ sqrtWeightFn α S :=
  Real.sqrt_nonneg _

/-- $g(S) = \sqrt{\sum_{i \in S} \alpha_i^2}$ is a polymatroid rank function: normalized, monotone,
and submodular (`main.tex` line 251). -/
theorem isPolymatroidFn_sqrtWeightFn {n : ℕ} (α : Euc n) :
    IsPolymatroidFn (sqrtWeightFn α) := by
  refine ⟨sqrtWeightFn_empty α, ?_, ?_⟩
  · intro A B hAB
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ ↦ sq_nonneg _)
  · rw [isSubmodular_iff_marginalReturn_antitone]
    intro A B hAB e heB
    have heA : e ∉ A := fun h ↦ heB (hAB h)
    set x := ∑ i ∈ A, (α i) ^ 2 with hx_def
    set y := ∑ i ∈ B, (α i) ^ 2 with hy_def
    set d := (α e) ^ 2 with hd_def
    have hx_nn : 0 ≤ x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hy_nn : 0 ≤ y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hd_nn : 0 ≤ d := sq_nonneg _
    have hxy : x ≤ y := Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ ↦ sq_nonneg _
    rw [marginalReturn_def, marginalReturn_def, sqrtWeightFn, sqrtWeightFn, sqrtWeightFn,
      sqrtWeightFn, Finset.sum_insert heB, Finset.sum_insert heA, ← hx_def, ← hy_def, ← hd_def]
    suffices hle : Real.sqrt (d + y) + Real.sqrt x ≤ Real.sqrt (d + x) + Real.sqrt y by linarith
    have hsqrt_prod : Real.sqrt (d + y) * Real.sqrt x ≤ Real.sqrt (d + x) * Real.sqrt y := by
      rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hsq : (Real.sqrt (d + y) + Real.sqrt x) ^ 2 ≤ (Real.sqrt (d + x) + Real.sqrt y) ^ 2 := by
      have h1 : (Real.sqrt (d + y) + Real.sqrt x) ^ 2 =
          (d + y) + x + 2 * (Real.sqrt (d + y) * Real.sqrt x) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ d + y by linarith), Real.sq_sqrt hx_nn]
      have h2 : (Real.sqrt (d + x) + Real.sqrt y) ^ 2 =
          (d + x) + y + 2 * (Real.sqrt (d + x) * Real.sqrt y) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ d + x by linarith), Real.sq_sqrt hy_nn]
      linarith
    have hnn1 : 0 ≤ Real.sqrt (d + y) + Real.sqrt x :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hnn2 : 0 ≤ Real.sqrt (d + x) + Real.sqrt y :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith

/-- Discrete marginal return $\rho_i(S) = g(S \cup \{i\}) - g(S)$ of `sqrtWeightFn α`
(`main.tex` line 251). -/
noncomputable def marginalSqrt {n : ℕ} (α : Euc n) (i : Fin n) (S : Finset (Fin n)) : ℝ :=
  marginalReturn (sqrtWeightFn α) i S

lemma marginalSqrt_def {n : ℕ} (α : Euc n) (i : Fin n) (S : Finset (Fin n)) :
    marginalSqrt α i S = marginalReturn (sqrtWeightFn α) i S := by rfl

private lemma polymatroid_sdiff_lower {n : ℕ} {g : Finset (Fin n) → ℝ} (hg : IsPolymatroidFn g)
    (S : Finset (Fin n)) :
    ∀ D : Finset (Fin n), D ⊆ S →
      g (S \ D) + ∑ i ∈ D, marginalReturn g i (S.erase i) ≤ g S := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | @insert e D' heD ih =>
    intro hsub
    have heS : e ∈ S := hsub (Finset.mem_insert_self e D')
    have hD'sub : D' ⊆ S := (Finset.subset_insert e D').trans hsub
    have hSD' : S \ insert e D' = (S \ D').erase e := by
      ext j; by_cases hje : j = e <;> simp [hje]
    have hmono : marginalReturn g e (S.erase e) ≤ marginalReturn g e ((S \ D').erase e) :=
      hg.marginalReturn_le_of_subset (Finset.erase_subset_erase e Finset.sdiff_subset) e
    have hins : insert e ((S \ D').erase e) = S \ D' :=
      Finset.insert_erase (Finset.mem_sdiff.mpr ⟨heS, heD⟩)
    nth_rw 2 [marginalReturn_def] at hmono
    rw [hins] at hmono
    rw [hSD', Finset.sum_insert heD]
    linarith [ih hD'sub]

private lemma polymatroid_union_upper {n : ℕ} {g : Finset (Fin n) → ℝ} (hg : IsPolymatroidFn g)
    (A : Finset (Fin n)) :
    ∀ D : Finset (Fin n), Disjoint A D →
      g (A ∪ D) - g A ≤ ∑ i ∈ D, marginalReturn g i A := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | @insert e D' heD ih =>
    intro hdisj
    rw [Finset.disjoint_insert_right] at hdisj
    have hmono := hg.marginalReturn_le_of_subset (S := A) (T := A ∪ D') Finset.subset_union_left e
    rw [marginalReturn_def] at hmono
    rw [Finset.union_insert, Finset.sum_insert heD]
    linarith [ih hdisj.2]

private lemma sqrt_sum_eq_sqrtWeightFn_support {n : ℕ} (α : Euc n) {z : Euc n}
    (hz : z ∈ binaryCube n) :
    Real.sqrt (∑ i : Fin n, (α i) ^ 2 * z i) =
      sqrtWeightFn α (Finset.univ.filter fun i : Fin n ↦ z i = 1) := by
  rw [sqrtWeightFn]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases mem_binaryCube_iff.mp hz i with h | h <;> simp [h]

private lemma submodular_ineq_lift {n : ℕ} (α : Euc n) (S : Finset (Fin n))
    (uS uSc : Fin n → ℝ)
    (hset : ∀ T : Finset (Fin n),
      sqrtWeightFn α T ≤ sqrtWeightFn α S - ∑ i ∈ S \ T, uS i + ∑ i ∈ T \ S, uSc i)
    {x z : Euc n} (hxz : (x, z) ∈ polyHullSet (binaryCube n) α) :
    ∑ i : Fin n, |α i * x i| ≤
      sqrtWeightFn α S - ∑ i ∈ S, uS i * (1 - z i) + ∑ i ∈ Sᶜ, uSc i * z i := by
  let d : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ S then uS i else uSc i)
  let b : ℝ := sqrtWeightFn α S - ∑ i ∈ S, uS i
  have hrhs_eq : ∀ u : Euc n,
      sqrtWeightFn α S - ∑ i ∈ S, uS i * (1 - u i) + ∑ i ∈ Sᶜ, uSc i * u i =
        b + ∑ i : Fin n, d i * u i := by
    intro u
    have hsplit : ∑ i : Fin n, d i * u i =
        (∑ i ∈ S, uS i * u i) + ∑ i ∈ Sᶜ, uSc i * u i := by
      rw [← Finset.sum_add_sum_compl S (fun i ↦ d i * u i)]
      congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [d, hi]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [d, Finset.mem_compl.mp hi]
    have hsub : ∑ i ∈ S, uS i * (1 - u i) = (∑ i ∈ S, uS i) - ∑ i ∈ S, uS i * u i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hsub]; dsimp only [b]; ring
  rw [hrhs_eq z]
  rw [polyHullSet_def] at hxz
  refine convexHull_min ?_ (convex_abs_sum_le_affine α d b) hxz
  rintro ⟨x', z'⟩ hmem
  rcases mem_polyBaseSet_iff.mp hmem with ⟨hz', hle⟩
  change ∑ i : Fin n, |α i * x' i| ≤ b + ∑ i : Fin n, d i * z' i
  rw [← hrhs_eq z']
  rw [sqrt_sum_eq_sqrtWeightFn_support α hz'] at hle
  set T := Finset.univ.filter (fun i : Fin n ↦ z' i = 1) with hT_def
  have hsum_S : ∑ i ∈ S, uS i * (1 - z' i) = ∑ i ∈ S \ T, uS i := by
    refine (Finset.sum_subset (Finset.sdiff_subset (s := S) (t := T)) ?_).symm.trans ?_
    · intro i hiS hi_not
      have hiT : i ∈ T := by by_contra hnot; exact hi_not (Finset.mem_sdiff.mpr ⟨hiS, hnot⟩)
      simp [(Finset.mem_filter.mp hiT).2]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_notT : i ∉ T := (Finset.mem_sdiff.mp hi).2
      rcases mem_binaryCube_iff.mp hz' i with h0 | h1
      · simp [h0]
      · exact False.elim (hi_notT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩))
  have hsum_Sc : ∑ i ∈ Sᶜ, uSc i * z' i = ∑ i ∈ T \ S, uSc i := by
    have hsub : T \ S ⊆ Sᶜ := fun i hi ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    refine (Finset.sum_subset hsub ?_).symm.trans ?_
    · intro i hiSc hi_not
      have hi_notT : i ∉ T := fun hiT ↦
        hi_not (Finset.mem_sdiff.mpr ⟨hiT, Finset.mem_compl.mp hiSc⟩)
      rcases mem_binaryCube_iff.mp hz' i with h0 | h1
      · simp [h0]
      · exact False.elim (hi_notT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩))
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2]
  rw [hsum_S, hsum_Sc]
  exact hle.trans (hset T)

/-- Validity of the first submodular inequality `\eqref{eq:submodular1}` (`main.tex` line 254)
for all $(\bm{x}, \bm{z}) \in P(\bm{\alpha})$ when $Z = \{0, 1\}^n$. -/
theorem submodular_ineq1_valid {n : ℕ} (α : Euc n) (S : Finset (Fin n)) {x z : Euc n}
    (hxz : (x, z) ∈ polyHullSet (binaryCube n) α) :
    ∑ i : Fin n, |α i * x i| ≤
      sqrtWeightFn α S - ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - z i) +
        ∑ i ∈ Sᶜ, marginalSqrt α i ∅ * z i := by
  refine submodular_ineq_lift α S (fun i ↦ marginalSqrt α i (S.erase i))
    (fun i ↦ marginalSqrt α i ∅) (fun T ↦ ?_) hxz
  have hg := isPolymatroidFn_sqrtWeightFn α
  have h1 := polymatroid_sdiff_lower hg S (S \ T) Finset.sdiff_subset
  have hS_inter : S \ (S \ T) = S ∩ T := by ext i; by_cases hi : i ∈ S <;> simp [hi]
  rw [hS_inter] at h1
  have h2 := polymatroid_union_upper hg (S ∩ T) (T \ S) (Finset.disjoint_left.mpr fun i hi1 hi2 ↦
    (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).1)
  have hT_eq : (S ∩ T) ∪ (T \ S) = T := by ext i; by_cases hi : i ∈ S <;> simp [hi]
  rw [hT_eq] at h2
  have h3 : ∑ i ∈ T \ S, marginalReturn (sqrtWeightFn α) i (S ∩ T) ≤
      ∑ i ∈ T \ S, marginalReturn (sqrtWeightFn α) i ∅ :=
    Finset.sum_le_sum fun i _ ↦ hg.marginalReturn_le_of_subset (Finset.empty_subset _) i
  simp only [marginalSqrt_def]
  linarith

/-- Validity of the second submodular inequality `\eqref{eq:submodular2}` (`main.tex` line 255)
for all $(\bm{x}, \bm{z}) \in P(\bm{\alpha})$ when $Z = \{0, 1\}^n$. -/
theorem submodular_ineq2_valid {n : ℕ} (α : Euc n) (S : Finset (Fin n)) {x z : Euc n}
    (hxz : (x, z) ∈ polyHullSet (binaryCube n) α) :
    ∑ i : Fin n, |α i * x i| ≤
      sqrtWeightFn α S - ∑ i ∈ S, marginalSqrt α i (Finset.univ.erase i) * (1 - z i) +
        ∑ i ∈ Sᶜ, marginalSqrt α i S * z i := by
  refine submodular_ineq_lift α S (fun i ↦ marginalSqrt α i (Finset.univ.erase i))
    (fun i ↦ marginalSqrt α i S) (fun T ↦ ?_) hxz
  have hg := isPolymatroidFn_sqrtWeightFn α
  have h1 := polymatroid_sdiff_lower hg (S ∪ T) (S \ T)
    (Finset.sdiff_subset.trans Finset.subset_union_left)
  have hST_diff : (S ∪ T) \ (S \ T) = T := by ext i; by_cases hi : i ∈ T <;> simp [hi]
  rw [hST_diff] at h1
  have hmono : ∑ i ∈ S \ T, marginalReturn (sqrtWeightFn α) i (Finset.univ.erase i) ≤
      ∑ i ∈ S \ T, marginalReturn (sqrtWeightFn α) i ((S ∪ T).erase i) :=
    Finset.sum_le_sum fun i _ ↦
      hg.marginalReturn_le_of_subset (Finset.erase_subset_erase i (Finset.subset_univ _)) i
  have h2 := polymatroid_union_upper hg S (T \ S) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_self_eq_union] at h2
  simp only [marginalSqrt_def]
  linarith

/-- The restricted polyhedron (`main.tex` line 260) obtained from $P_0(\bm{\alpha})$ on
$Z = \{0, 1\}^n$ by fixing $z_i = 0$ for all $i \notin S$:
$\mathrm{conv}(\{(\bm{x}, \bm{z}) \in P_0(\bm{\alpha}) : z_i = 0 \;\forall i \notin S\})$. -/
def polyRestrictedSet {n : ℕ} (α : Euc n) (S : Finset (Fin n)) : Set (Euc n × Euc n) :=
  convexHull ℝ {p ∈ polyBaseSet (binaryCube n) α | ∀ i ∉ S, p.2 i = 0}

lemma polyRestrictedSet_def {n : ℕ} (α : Euc n) (S : Finset (Fin n)) :
    polyRestrictedSet α S =
      convexHull ℝ {p ∈ polyBaseSet (binaryCube n) α | ∀ i ∉ S, p.2 i = 0} := by rfl

private lemma polyRestrictedSet_zero_outside {n : ℕ} (α : Euc n) (S : Finset (Fin n))
    {p : Euc n × Euc n} (hp : p ∈ polyRestrictedSet α S) {i : Fin n} (hi : i ∉ S) :
    p.2 i = 0 := by
  have hconv : Convex ℝ {q : Euc n × Euc n | ∀ j ∉ S, q.2 j = 0} := by
    intro q1 hq1 q2 hq2 a b _ _ _ j hj
    change a * q1.2 j + b * q2.2 j = 0
    rw [hq1 j hj, hq2 j hj]; ring
  rw [polyRestrictedSet_def] at hp
  have hsub : convexHull ℝ {p ∈ polyBaseSet (binaryCube n) α | ∀ i ∉ S, p.2 i = 0} ⊆
      {q : Euc n × Euc n | ∀ j ∉ S, q.2 j = 0} :=
    convexHull_min (fun _ h ↦ h.2) hconv
  exact hsub hp i hi

/-- Validity of the base inequality `\eqref{eq:base}` (`main.tex` line 259) on
`polyRestrictedSet α S`. -/
theorem base_ineq_valid {n : ℕ} (α : Euc n) (S : Finset (Fin n)) {x z : Euc n}
    (hxz : (x, z) ∈ polyRestrictedSet α S) :
    ∑ i : Fin n, |α i * x i| ≤
      sqrtWeightFn α S - ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - z i) := by
  have hph : (x, z) ∈ polyHullSet (binaryCube n) α := by
    rw [polyHullSet_def]
    rw [polyRestrictedSet_def] at hxz
    have hsub : {p ∈ polyBaseSet (binaryCube n) α | ∀ i ∉ S, p.2 i = 0} ⊆
        polyBaseSet (binaryCube n) α := fun _ h ↦ h.1
    exact convexHull_mono hsub hxz
  have h1 := submodular_ineq1_valid α S hph
  have hzero : ∑ i ∈ Sᶜ, marginalSqrt α i ∅ * z i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [polyRestrictedSet_zero_outside α S hxz (Finset.mem_compl.mp hi), mul_zero]
  linarith

/-- The face of `polyRestrictedSet α S` cut out by the signed base inequality `\eqref{eq:base}`
with sign vector $\sigma \in \{-1, 1\}^n$. -/
def baseIneqFace {n : ℕ} (α : Euc n) (S : Finset (Fin n)) (σ : Fin n → ℝ) :
    Set (Euc n × Euc n) :=
  {p ∈ polyRestrictedSet α S |
    ∑ i : Fin n, σ i * α i * p.1 i =
      sqrtWeightFn α S - ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - p.2 i)}

lemma baseIneqFace_def {n : ℕ} (α : Euc n) (S : Finset (Fin n)) (σ : Fin n → ℝ) :
    baseIneqFace α S σ =
      {p ∈ polyRestrictedSet α S |
        ∑ i : Fin n, σ i * α i * p.1 i =
          sqrtWeightFn α S - ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - p.2 i)} := by rfl

@[simp, grind =]
lemma mem_baseIneqFace_iff {n : ℕ} {α : Euc n} {S : Finset (Fin n)} {σ : Fin n → ℝ}
    {p : Euc n × Euc n} :
    p ∈ baseIneqFace α S σ ↔
      p ∈ polyRestrictedSet α S ∧
        ∑ i : Fin n, σ i * α i * p.1 i =
          sqrtWeightFn α S - ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - p.2 i) := by rfl

private lemma signed_base_ineq_valid {n : ℕ} (α : Euc n) (S : Finset (Fin n)) {σ : Fin n → ℝ}
    (hσ : ∀ i : Fin n, σ i = 1 ∨ σ i = -1) {p : Euc n × Euc n}
    (hp : p ∈ polyRestrictedSet α S) :
    ∑ i : Fin n, σ i * α i * p.1 i ≤
      sqrtWeightFn α S - ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - p.2 i) := by
  have h1 : ∑ i : Fin n, σ i * α i * p.1 i ≤ ∑ i : Fin n, |α i * p.1 i| :=
    Finset.sum_le_sum fun i _ ↦ by
      rcases hσ i with h | h
      · rw [h, one_mul]; exact le_abs_self _
      · rw [h, neg_one_mul, neg_mul]; exact neg_le_abs _
  exact h1.trans (base_ineq_valid α S hp)

/-- `baseIneqFace α S σ` is an exposed face of `polyRestrictedSet α S`: any strict convex
combination lying in `baseIneqFace α S σ` has both endpoints in `baseIneqFace α S σ`. -/
theorem baseIneqFace_isExposed {n : ℕ} (α : Euc n) (S : Finset (Fin n)) {σ : Fin n → ℝ}
    (hσ : ∀ i : Fin n, σ i = 1 ∨ σ i = -1) {p q : Euc n × Euc n}
    (hp : p ∈ polyRestrictedSet α S) (hq : q ∈ polyRestrictedSet α S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hmem : a • p + b • q ∈ baseIneqFace α S σ) :
    p ∈ baseIneqFace α S σ ∧ q ∈ baseIneqFace α S σ := by
  have hp_le := signed_base_ineq_valid α S hσ hp
  have hq_le := signed_base_ineq_valid α S hσ hq
  have heq := (mem_baseIneqFace_iff.mp hmem).2
  have hlhs : ∑ i : Fin n, σ i * α i * (a • p + b • q).1 i =
      a * (∑ i : Fin n, σ i * α i * p.1 i) + b * (∑ i : Fin n, σ i * α i * q.1 i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hrhs : sqrtWeightFn α S -
        ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - (a • p + b • q).2 i) =
      a * (sqrtWeightFn α S - ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - p.2 i)) +
        b * (sqrtWeightFn α S - ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - q.2 i)) := by
    have hsum : ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - (a • p + b • q).2 i) =
        a * (∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - p.2 i)) +
          b * (∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - q.2 i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : 1 - (a * p.2 i + b * q.2 i) = a * (1 - p.2 i) + b * (1 - q.2 i) := by
        have h1' : a * 1 + b * 1 = 1 := by linarith
        linarith
      rw [h1]; ring
    have hg : a * sqrtWeightFn α S + b * sqrtWeightFn α S = sqrtWeightFn α S := by
      rw [← add_mul, hab, one_mul]
    rw [hsum]; linarith
  rw [hlhs, hrhs] at heq
  exact ⟨⟨hp, by nlinarith⟩, ⟨hq, by nlinarith⟩⟩

private noncomputable def finsetIndVec {n : ℕ} (T : Finset (Fin n)) : Euc n :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i ∈ T then (1 : ℝ) else 0)

private lemma finsetIndVec_apply {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    finsetIndVec T i = if i ∈ T then 1 else 0 := by rfl

private lemma finsetIndVec_mem_binaryCube {n : ℕ} (T : Finset (Fin n)) :
    finsetIndVec T ∈ binaryCube n := by
  rw [mem_binaryCube_iff]
  intro i
  by_cases hi : i ∈ T <;> simp [finsetIndVec_apply, hi]

private lemma sqrt_sum_finsetIndVec {n : ℕ} (α : Euc n) (T : Finset (Fin n)) :
    Real.sqrt (∑ i : Fin n, (α i) ^ 2 * finsetIndVec T i) = sqrtWeightFn α T := by
  rw [sqrtWeightFn]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ T)]
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [finsetIndVec_apply, hi]
  · intro i _ hi; simp [finsetIndVec_apply, hi]

/-- **Facet-defining property of the base inequality `\eqref{eq:base}`** (`main.tex` lines
259–260): when $S \neq \emptyset$, $\alpha_i \ne 0$ for all $i$, and $\sigma \in \{-1, 1\}^n$,
the signed base inequality cuts out a nonempty proper face `baseIneqFace α S σ` of
`polyRestrictedSet α S` of codimension $1$
($\dim(\mathrm{polyRestrictedSet}(\bm{\alpha}, S)) = n + |S|$ and
$\dim(\mathrm{baseIneqFace}(\bm{\alpha}, S, \sigma)) = n + |S| - 1$). -/
theorem base_ineq_facet_defining {n : ℕ} (α : Euc n) (S : Finset (Fin n)) (σ : Fin n → ℝ)
    (hS : S.Nonempty) (hα : ∀ i : Fin n, α i ≠ 0) (hσ : ∀ i : Fin n, σ i = 1 ∨ σ i = -1) :
    (∀ p ∈ polyRestrictedSet α S,
      ∑ i : Fin n, σ i * α i * p.1 i ≤
        sqrtWeightFn α S - ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - p.2 i)) ∧
    (baseIneqFace α S σ).Nonempty ∧
    baseIneqFace α S σ ⊂ polyRestrictedSet α S ∧
    Module.finrank ℝ (vectorSpan ℝ (polyRestrictedSet α S)) = n + S.card ∧
    Module.finrank ℝ (vectorSpan ℝ (baseIneqFace α S σ)) = n + S.card - 1 ∧
    Module.finrank ℝ (vectorSpan ℝ (baseIneqFace α S σ)) + 1 =
      Module.finrank ℝ (vectorSpan ℝ (polyRestrictedSet α S)) := by
  classical
  have hvalid : ∀ p ∈ polyRestrictedSet α S,
      ∑ i : Fin n, σ i * α i * p.1 i ≤
        sqrtWeightFn α S - ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - p.2 i) :=
    fun _ hp ↦ signed_base_ineq_valid α S hσ hp
  obtain ⟨j0, hj0⟩ := hS
  have hσ_ne : ∀ i : Fin n, σ i ≠ 0 := fun i ↦ by rcases hσ i with h | h <;> simp [h]
  have hσ_abs : ∀ i : Fin n, |σ i| = 1 := fun i ↦ by rcases hσ i with h | h <;> simp [h]
  have hgS_pos : 0 < sqrtWeightFn α S := by
    rw [sqrtWeightFn, Real.sqrt_pos]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (hα j0))
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hj0)
  -- Shared membership & LHS evaluation for tight points `(g(T)/(σ_j α_j) e_j, 1_T)` with `T ⊆ S`
  have htight_aux : ∀ (T : Finset (Fin n)), T ⊆ S → ∀ j : Fin n,
      let p : Euc n × Euc n :=
        ((sqrtWeightFn α T / (σ j * α j)) • stdBasisVec n j, finsetIndVec T)
      p ∈ polyRestrictedSet α S ∧ ∑ i : Fin n, σ i * α i * p.1 i = sqrtWeightFn α T := by
    intro T hTS j
    have hden : σ j * α j ≠ 0 := mul_ne_zero (hσ_ne j) (hα j)
    refine ⟨?_, ?_⟩
    · rw [polyRestrictedSet_def]
      refine subset_convexHull ℝ _ ⟨mem_polyBaseSet_iff.mpr ⟨finsetIndVec_mem_binaryCube T, ?_⟩,
        fun i hi ↦ by simp [finsetIndVec_apply, show i ∉ T from fun h ↦ hi (hTS h)]⟩
      rw [sqrt_sum_finsetIndVec]
      have hsum : ∑ i : Fin n, |α i * ((sqrtWeightFn α T / (σ j * α j)) • stdBasisVec n j) i| =
          sqrtWeightFn α T := by
        rw [Finset.sum_eq_single j]
        · simp only [PiLp.smul_apply, smul_eq_mul, stdBasisVec_apply, ↓reduceIte, mul_one]
          have h1 : α j * (sqrtWeightFn α T / (σ j * α j)) = sqrtWeightFn α T / σ j := by
            field_simp [hα j, hσ_ne j]
          rw [h1, abs_div, hσ_abs j, div_one, abs_of_nonneg (sqrtWeightFn_nonneg α T)]
        · intro i _ hij; simp [stdBasisVec_apply, hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      exact hsum.le
    · rw [Finset.sum_eq_single j]
      · simp only [PiLp.smul_apply, smul_eq_mul, stdBasisVec_apply, ↓reduceIte, mul_one]
        exact mul_div_cancel₀ _ hden
      · intro i _ hij; simp [stdBasisVec_apply, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  -- Construct the `n + S.card` affinely independent tight points in `baseIneqFace α S σ`
  let qPt : Fin n → Euc n × Euc n := fun j ↦
    ((sqrtWeightFn α S / (σ j * α j)) • stdBasisVec n j, finsetIndVec S)
  let rPt : {k : Fin n // k ∈ S} → Euc n × Euc n := fun k ↦
    ((sqrtWeightFn α (S.erase k.1) / (σ j0 * α j0)) • stdBasisVec n j0,
      finsetIndVec (S.erase k.1))
  let pts : Fin n ⊕ {k : Fin n // k ∈ S} → Euc n × Euc n := Sum.elim qPt rPt
  have hq_mem : ∀ j : Fin n, qPt j ∈ baseIneqFace α S σ := fun j ↦ by
    have haux := htight_aux S Finset.Subset.rfl j
    refine ⟨haux.1, ?_⟩
    have hrhs : ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - (qPt j).2 i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [qPt, finsetIndVec_apply, hi]
    rw [haux.2, hrhs, sub_zero]
  have hr_mem : ∀ k : {k : Fin n // k ∈ S}, rPt k ∈ baseIneqFace α S σ := fun ⟨k, hk⟩ ↦ by
    have haux := htight_aux (S.erase k) (Finset.erase_subset k S) j0
    refine ⟨haux.1, ?_⟩
    have hrhs : ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - (rPt ⟨k, hk⟩).2 i) =
        marginalSqrt α k (S.erase k) := by
      rw [Finset.sum_eq_single k]
      · simp [rPt, finsetIndVec_apply]
      · intro i hi hik; simp [rPt, finsetIndVec_apply, Finset.mem_erase.mpr ⟨hik, hi⟩]
      · intro hk'; exact absurd hk hk'
    rw [haux.2, hrhs, marginalSqrt_def, marginalReturn_def, Finset.insert_erase hk]; ring
  have hpts_mem : Set.range pts ⊆ baseIneqFace α S σ := by
    rintro _ ⟨u, rfl⟩; cases u with | inl j => exact hq_mem j | inr k => exact hr_mem k
  have hF_ne : (baseIneqFace α S σ).Nonempty := ⟨qPt j0, hq_mem j0⟩
  -- Witness `p0 = (0, 1_S) ∈ polyRestrictedSet α S \ baseIneqFace α S σ`
  let p0 : Euc n × Euc n := (0, finsetIndVec S)
  have hp0_P : p0 ∈ polyRestrictedSet α S := by
    rw [polyRestrictedSet_def]
    refine subset_convexHull ℝ _ ⟨mem_polyBaseSet_iff.mpr ⟨finsetIndVec_mem_binaryCube S, ?_⟩,
      fun i hi ↦ by simp [p0, finsetIndVec_apply, hi]⟩
    simp only [PiLp.zero_apply, mul_zero, abs_zero, Finset.sum_const_zero]
    exact Real.sqrt_nonneg _
  have hp0_notF : p0 ∉ baseIneqFace α S σ := by
    intro hmem
    have heq := (mem_baseIneqFace_iff.mp hmem).2
    have hrhs : ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - p0.2 i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [p0, finsetIndVec_apply, hi]
    simp only [p0, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, hrhs, sub_zero] at heq
    linarith
  have hF_ssub : baseIneqFace α S σ ⊂ polyRestrictedSet α S :=
    Set.ssubset_iff_subset_ne.mpr ⟨fun _ h ↦ h.1, fun heq ↦ hp0_notF (heq.symm ▸ hp0_P)⟩
  -- Affine independence of `pts` via basepoint `Sum.inl j0`
  have hpts_indep : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts (Sum.inl j0),
      Fintype.linearIndependent_iff]
    intro coeff hsum
    have hcoeff_inr : ∀ k : {k : Fin n // k ∈ S},
        coeff ⟨Sum.inr k, Sum.inr_ne_inl⟩ = 0 := by
      intro k
      have hcoord := congrArg (fun p : Euc n × Euc n ↦ p.2 k.1) hsum
      simp only [Prod.snd_sum, Prod.smul_snd, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul, Prod.snd_zero, PiLp.zero_apply] at hcoord
      have hsingle : ∑ u : {u : Fin n ⊕ {k : Fin n // k ∈ S} // u ≠ Sum.inl j0},
          coeff u * (pts u.1 -ᵥ pts (Sum.inl j0)).2 k.1 =
            -(coeff ⟨Sum.inr k, Sum.inr_ne_inl⟩) := by
        rw [Finset.sum_eq_single (⟨Sum.inr k, Sum.inr_ne_inl⟩ :
            {u : Fin n ⊕ {k : Fin n // k ∈ S} // u ≠ Sum.inl j0})]
        · simp [pts, qPt, rPt, finsetIndVec_apply, k.2]
        · intro u _ hune
          rcases u with ⟨u, hu⟩
          cases u with
          | inl j => simp [pts, qPt]
          | inr k' =>
            have hkne : k.1 ≠ k'.1 := fun heq ↦
              hune (Subtype.ext (congrArg Sum.inr (Subtype.ext heq.symm)))
            simp [pts, qPt, rPt, finsetIndVec_apply, k.2, Finset.mem_erase.mpr ⟨hkne, k.2⟩]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsingle] at hcoord; linarith
    intro u
    rcases u with ⟨u, hu⟩
    cases u with
    | inr k => exact hcoeff_inr k
    | inl j =>
      have hjne : j ≠ j0 := fun h ↦ hu (congrArg Sum.inl h)
      have hcoord := congrArg (fun p : Euc n × Euc n ↦ p.1 j) hsum
      simp only [Prod.fst_sum, Prod.smul_fst, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul, Prod.fst_zero, PiLp.zero_apply] at hcoord
      have hsingle : ∑ u' : {u : Fin n ⊕ {k : Fin n // k ∈ S} // u ≠ Sum.inl j0},
          coeff u' * (pts u'.1 -ᵥ pts (Sum.inl j0)).1 j =
            coeff ⟨Sum.inl j, hu⟩ * (sqrtWeightFn α S / (σ j * α j)) := by
        rw [Finset.sum_eq_single (⟨Sum.inl j, hu⟩ :
            {u : Fin n ⊕ {k : Fin n // k ∈ S} // u ≠ Sum.inl j0})]
        · simp [pts, qPt, stdBasisVec_apply, hjne]
        · intro u' _ hu'ne
          rcases u' with ⟨u', hu'⟩
          cases u' with
          | inr k => rw [hcoeff_inr k, zero_mul]
          | inl j' =>
            have hjj' : j ≠ j' := fun heq ↦
              hu'ne (Subtype.ext (congrArg Sum.inl heq.symm))
            simp [pts, qPt, stdBasisVec_apply, hjj', hjne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsingle] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_right
        (div_ne_zero hgS_pos.ne' (mul_ne_zero (hσ_ne j) (hα j)))
  -- Lower bound on `finrank (vectorSpan F)`
  have hS_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨j0, hj0⟩
  have hcard : Fintype.card (Fin n ⊕ {k : Fin n // k ∈ S}) = (n + S.card - 1) + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]; omega
  have hF_lower : n + S.card - 1 ≤ Module.finrank ℝ (vectorSpan ℝ (baseIneqFace α S σ)) := by
    rw [← (affineIndependent_iff_finrank_vectorSpan_eq ℝ pts hcard).mp hpts_indep]
    exact Submodule.finrank_mono (vectorSpan_mono ℝ hpts_mem)
  -- Strict inclusion `vectorSpan F < vectorSpan P_S`
  have hF_lt_P : vectorSpan ℝ (baseIneqFace α S σ) < vectorSpan ℝ (polyRestrictedSet α S) := by
    refine lt_of_le_of_ne (vectorSpan_mono ℝ hF_ssub.subset) fun heq ↦ ?_
    let φ : Euc n × Euc n →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦
          ∑ i : Fin n, σ i * α i * p.1 i - ∑ i ∈ S, marginalSqrt α i (S.erase i) * p.2 i
        map_add' := fun p q ↦ by
          simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        map_smul' := fun r p ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          have h1 : ∑ i : Fin n, σ i * α i * (r * p.1 i) =
              r * ∑ i : Fin n, σ i * α i * p.1 i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          have h2 : ∑ i ∈ S, marginalSqrt α i (S.erase i) * (r * p.2 i) =
              r * ∑ i ∈ S, marginalSqrt α i (S.erase i) * p.2 i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [h1, h2]; ring }
    have hφ_const : ∀ p ∈ baseIneqFace α S σ,
        φ p = sqrtWeightFn α S - ∑ i ∈ S, marginalSqrt α i (S.erase i) := fun p hp ↦ by
      have h1 := (mem_baseIneqFace_iff.mp hp).2
      have h2 : ∑ i ∈ S, marginalSqrt α i (S.erase i) * (1 - p.2 i) =
          (∑ i ∈ S, marginalSqrt α i (S.erase i)) -
            ∑ i ∈ S, marginalSqrt α i (S.erase i) * p.2 i := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]; linarith
    have hF_ker : vectorSpan ℝ (baseIneqFace α S σ) ≤ LinearMap.ker φ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨p, hp, q, hq, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only
      rw [vsub_eq_sub, map_sub, hφ_const p hp, hφ_const q hq, sub_self]
    have hdiff_in : p0 -ᵥ qPt j0 ∈ vectorSpan ℝ (polyRestrictedSet α S) :=
      vsub_mem_vectorSpan ℝ hp0_P (hq_mem j0).1
    rw [← heq] at hdiff_in
    have hzero : φ (p0 -ᵥ qPt j0) = 0 := LinearMap.mem_ker.mp (hF_ker hdiff_in)
    have hφ_p0 : φ p0 = -(∑ i ∈ S, marginalSqrt α i (S.erase i)) := by
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, p0]
      have h1 : ∑ i ∈ S, marginalSqrt α i (S.erase i) * finsetIndVec S i =
          ∑ i ∈ S, marginalSqrt α i (S.erase i) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [finsetIndVec_apply, hi]
      simp [h1]
    rw [vsub_eq_sub, map_sub, hφ_p0, hφ_const (qPt j0) (hq_mem j0)] at hzero
    linarith
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt hF_lt_P
  -- Upper bound `finrank (vectorSpan P_S) ≤ n + S.card` via the ambient subspace `W`
  let W : Submodule ℝ (Euc n × Euc n) :=
    { carrier := {p | ∀ i ∉ S, p.2 i = 0}
      add_mem' := fun {p q} hp hq i hi ↦ by
        change p.2 i + q.2 i = 0; rw [hp i hi, hq i hi, add_zero]
      zero_mem' := fun i _ ↦ rfl
      smul_mem' := fun r {p} hp i hi ↦ by
        change r * p.2 i = 0; rw [hp i hi, mul_zero] }
  have hP_le_W : vectorSpan ℝ (polyRestrictedSet α S) ≤ W := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨p, hp, q, hq, rfl⟩ i hi
    change p.2 i - q.2 i = 0
    rw [polyRestrictedSet_zero_outside α S hp hi, polyRestrictedSet_zero_outside α S hq hi,
      sub_self]
  let eW : W ≃ₗ[ℝ] (Fin n → ℝ) × ({i : Fin n // i ∈ S} → ℝ) :=
    { toFun := fun ⟨p, _⟩ ↦ (p.1.ofLp, fun i ↦ p.2 i.1)
      invFun := fun q ↦
        ⟨(WithLp.toLp 2 q.1, WithLp.toLp 2 (fun i : Fin n ↦ if hi : i ∈ S then q.2 ⟨i, hi⟩ else 0)),
          fun i hi ↦ by simp [hi]⟩
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext i <;> rfl
      map_smul' := fun r ⟨_, _⟩ ↦ by ext i <;> rfl
      left_inv := fun ⟨⟨x, z⟩, hz⟩ ↦ by
        refine Subtype.ext (Prod.ext (by ext i; rfl) ?_)
        ext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          exact (hz i hi).symm
      right_inv := fun ⟨x, zS⟩ ↦ Prod.ext (by ext i; rfl) (by ext ⟨i, hi⟩; simp [hi]) }
  have hW_fin : Module.finrank ℝ W = n + S.card := by
    rw [eW.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_coe]
  have hP_upper : Module.finrank ℝ (vectorSpan ℝ (polyRestrictedSet α S)) ≤ n + S.card := by
    rw [← hW_fin]
    exact Submodule.finrank_mono hP_le_W
  refine ⟨hvalid, hF_ne, hF_ssub, ?_, ?_, ?_⟩ <;> omega

end Papers.arxiv_2209_01433
