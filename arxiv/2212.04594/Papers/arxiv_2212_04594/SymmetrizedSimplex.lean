module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of a Certain Class of Spherical Designs", arXiv:2212.04594,
   https://arxiv.org/abs/2212.04594. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.SphericalEnergy
public import Papers.arxiv_2212_04594.MainTheorems

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Symmetrized Regular Simplex and Its Dual Configuration

Formalization of Section 8 of Sergiy Borodachov, *Absolute Minima of Potentials
of a Certain Class of Spherical Designs* (`arXiv:2212.04594`):

1. **Symmetrized regular $d$-simplex $\overline{\omega}_{2d+2}$ and its dual
   $\overline{\omega}_{\kappa(d)}$**: for any regular $d$-simplex $\omega_{d+1}^* = \{x_0, \dots,
   x_d\} \subset S^{d-1}$, construction of the centrally symmetric $3$-design
   $\overline{\omega}_{2d+2} = \omega_{d+1}^* \cup (-\omega_{d+1}^*)$ (cardinality $2d + 2$ for
   $d \ge 2$) and, for odd $d \ge 3$, the centrally symmetric $\binom{d+1}{(d+1)/2}$-point
   configuration $\overline{\omega}_{\kappa(d)}$ of normalized half-sums (equation
   `\eqref{SymSimp}`), together with existence of regular spherical simplices for every $d \ge 1$.
2. **Non-stiffness in even dimensions (Proposition 8.1)**: for even $d \ge 4$,
   $\mathcal{D}_2(\overline{\omega}_{2d+2}) = \emptyset$, $\overline{\omega}_{2d+2}$ is not a
   spherical $4$-design (established via $P_4^{(d-1)}$ for all $d \ge 3$), and hence
   $\overline{\omega}_{2d+2}$ is not $m$-stiff for any $m \in \mathbb{N}$.
3. **Dual of $\overline{\omega}_{2d+2}$ in odd dimensions (Lemma 8.2)**: for odd $d \ge 3$,
   $\mathcal{D}_2(\overline{\omega}_{2d+2}) = \overline{\omega}_{\kappa(d)}$ and
   $\overline{\omega}_{2d+2}$ is $2$-stiff.
4. **Spherical $3$-design property of $\overline{\omega}_{\kappa(d)}$ (Lemma 8.3)**: for odd
   $d \ge 3$, $\overline{\omega}_{\kappa(d)}$ is a spherical $3$-design.
5. **Dual of $\overline{\omega}_{\kappa(d)}$ in odd dimensions (Lemma 8.4)**: for odd $d \ge 3$,
   $\mathcal{D}_2(\overline{\omega}_{\kappa(d)}) = \overline{\omega}_{2d+2}$ and
   $\overline{\omega}_{\kappa(d)}$ is $2$-stiff.
6. **Universal minimization on $S^{d-1}$ (Theorem 8.5)**: for odd $d \ge 3$ and any potential
   function $f$ with (strictly) convex $f''$ on $(0, 4)$, $p_f(\cdot, \overline{\omega}_{2d+2})$
   attains its absolute minimum on (and strictly uniquely on) $\overline{\omega}_{\kappa(d)}$, and
   $p_f(\cdot, \overline{\omega}_{\kappa(d)})$ attains its absolute minimum on (and strictly
   uniquely on) $\overline{\omega}_{2d+2}$.

## Main declarations

* `Papers.arxiv_2212_04594.exists_regularSphericalSimplex`,
  `Papers.arxiv_2212_04594.simplexPoint`, `Papers.arxiv_2212_04594.simplexSet`,
  `Papers.arxiv_2212_04594.isSphericalDesignSet_simplexSet`.
* `Papers.arxiv_2212_04594.symmSimplex`, `Papers.arxiv_2212_04594.card_symmSimplex`,
  `Papers.arxiv_2212_04594.antipodalConfig_symmSimplex`,
  `Papers.arxiv_2212_04594.isSphericalDesignSet_symmSimplex`.
* `Papers.arxiv_2212_04594.dualSymmSimplexPoint`, `Papers.arxiv_2212_04594.dualSymmSimplex`,
  `Papers.arxiv_2212_04594.card_dualSymmSimplex`,
  `Papers.arxiv_2212_04594.antipodalConfig_dualSymmSimplex`.
* `Papers.arxiv_2212_04594.dualConfig_symmSimplex_eq_empty_of_even`,
  `Papers.arxiv_2212_04594.not_isSphericalDesignSet_four_symmSimplex`,
  `Papers.arxiv_2212_04594.not_isStiffConfig_symmSimplex_of_even`.
* `Papers.arxiv_2212_04594.dualConfig_symmSimplex_of_odd`,
  `Papers.arxiv_2212_04594.isStiffConfig_symmSimplex_of_odd`.
* `Papers.arxiv_2212_04594.isSphericalDesignSet_dualSymmSimplex`.
* `Papers.arxiv_2212_04594.dualConfig_dualSymmSimplex`,
  `Papers.arxiv_2212_04594.isStiffConfig_dualSymmSimplex`.
* `Papers.arxiv_2212_04594.sphericalPotential_le_symmSimplex`,
  `Papers.arxiv_2212_04594.eq_minPotential_iff_mem_dualSymmSimplex`,
  `Papers.arxiv_2212_04594.isUniversalMinimum_symmSimplex`,
  `Papers.arxiv_2212_04594.sphericalPotential_le_dualSymmSimplex`,
  `Papers.arxiv_2212_04594.eq_minPotential_iff_mem_symmSimplex`,
  `Papers.arxiv_2212_04594.isUniversalMinimum_dualSymmSimplex`.

## Source correspondence

* `main.tex` (`arXiv:2212.04594`):
  - Section 8 (, equation `\eqref{SymSimp}`): `symmSimplex`, `dualSymmSimplexPoint`,
    `dualSymmSimplex`, `isSphericalDesignSet_symmSimplex`.
  - Proposition 8.1: `dualConfig_symmSimplex_eq_empty_of_even`,
    `not_isSphericalDesignSet_four_symmSimplex`, `not_isStiffConfig_symmSimplex_of_even`.
  - Lemma 8.2 (, equations `\eqref{pmd}`, `\eqref{pnd}`, `\eqref{cij}`):
    `dualConfig_symmSimplex_of_odd`, `isStiffConfig_symmSimplex_of_odd`.
  - Lemma 8.3 (, equations `\eqref{symmodd}`, `\eqref{M2}`):
    `isSphericalDesignSet_dualSymmSimplex`.
  - Lemma 8.4: `dualConfig_dualSymmSimplex`,
    `isStiffConfig_dualSymmSimplex`.
  - Theorem 8.5: `sphericalPotential_le_symmSimplex`,
    `eq_minPotential_iff_mem_dualSymmSimplex`, `isUniversalMinimum_symmSimplex`,
    `sphericalPotential_le_dualSymmSimplex`, `eq_minPotential_iff_mem_symmSimplex`,
    `isUniversalMinimum_dualSymmSimplex`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_04594

open Finset InnerProductGeometry Metric Polynomial Set
open scoped InnerProductSpace

/-! ### 1. Regular Spherical Simplex, Symmetrization $\overline{\omega}_{2d+2}$, and Dual
$\overline{\omega}_{\kappa(d)}$ -/

/-- For every dimension $d \ge 1$, there exists a regular $d$-simplex inscribed in $S^{d-1}$. -/
theorem exists_regularSphericalSimplex (d : ℕ) (hd : 1 ≤ d) :
    ∃ x : Fin (d + 1) → EuclideanSpace ℝ (Fin d), IsRegularSphericalSimplex x :=
  exists_isRegularSphericalSimplex (by omega) (by simp)

private lemma simplex_inner_self {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) (i : Fin (d + 1)) : ⟪x i, x i⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, (isRegularSphericalSimplex_iff.mp hx).1 i, one_pow]

private lemma simplex_inner_of_ne {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) {i j : Fin (d + 1)} (hij : i ≠ j) :
    ⟪x i, x j⟫_ℝ = -1 / (d : ℝ) := by
  simpa [Fintype.card_fin] using (isRegularSphericalSimplex_iff.mp hx).2 i j hij

private lemma simplex_sum_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    ∑ i : Fin (d + 1), x i = 0 :=
  hx.sum_eq_zero (by rw [Fintype.card_fin]; omega)

private lemma simplex_span_eq_top {d : ℕ} (hd : 1 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    Submodule.span ℝ (Set.range x) = ⊤ :=
  Submodule.eq_top_of_finrank_eq <| by
    rw [hx.finrank_span (by rw [Fintype.card_fin]; omega), Fintype.card_fin,
      finrank_euclideanSpace_fin]
    omega

/-- The $i$-th vertex of a regular spherical $d$-simplex viewed on `EuclideanSphere d`. -/
def simplexPoint {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) (i : Fin (d + 1)) : EuclideanSphere d :=
  ⟨x i, mem_sphere_zero_iff_norm.mpr ((isRegularSphericalSimplex_iff.mp hx).1 i)⟩

/-- Definitional unfolding of `simplexPoint`. -/
theorem simplexPoint_def {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) (i : Fin (d + 1)) :
    simplexPoint hx i =
      ⟨x i, mem_sphere_zero_iff_norm.mpr ((isRegularSphericalSimplex_iff.mp hx).1 i)⟩ := by rfl

@[simp, grind =]
theorem coe_simplexPoint {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) (i : Fin (d + 1)) :
    (simplexPoint hx i : EuclideanSpace ℝ (Fin d)) = x i := by rfl

/-- Distinct indices yield distinct vertices on `EuclideanSphere d`. -/
theorem simplexPoint_injective {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) : Function.Injective (simplexPoint hx) :=
  fun _ _ h ↦ hx.injective (congrArg Subtype.val h)

/-- The finite vertex set $\omega_{d+1}^* = \{x_0, \dots, x_d\} \subset S^{d-1}$ of a regular
spherical $d$-simplex. -/
def simplexSet {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) : Finset (EuclideanSphere d) :=
  Finset.univ.map ⟨simplexPoint hx, simplexPoint_injective hx⟩

/-- Definitional unfolding of `simplexSet`. -/
theorem simplexSet_def {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) :
    simplexSet hx = Finset.univ.map ⟨simplexPoint hx, simplexPoint_injective hx⟩ := by rfl

@[simp, grind =]
theorem mem_simplexSet {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) {u : EuclideanSphere d} :
    u ∈ simplexSet hx ↔ ∃ i : Fin (d + 1), simplexPoint hx i = u := by
  rw [simplexSet_def, Finset.mem_map]; simp

/-- Cardinality $|\omega_{d+1}^*| = d + 1$. -/
@[simp, grind =]
theorem card_simplexSet {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) : (simplexSet hx).card = d + 1 := by
  rw [simplexSet_def, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For $d \ge 2$, the regular $d$-simplex $\omega_{d+1}^*$ is disjoint from its antipodal copy
$-\omega_{d+1}^*$. -/
theorem disjoint_simplexSet_antipodalConfig {d : ℕ} (hd : 2 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    Disjoint (simplexSet hx) (antipodalConfig (simplexSet hx)) := by
  rw [Finset.disjoint_left]
  intro u hu hneg
  obtain ⟨i, rfl⟩ := (mem_simplexSet hx).mp hu
  obtain ⟨j, hj⟩ := (mem_simplexSet hx).mp (mem_antipodalConfig.mp hneg)
  have heq : x j = -x i := by
    simpa [coe_simplexPoint, coe_antipodalPoint] using congrArg Subtype.val hj
  by_cases hij : i = j
  · subst hij
    have h1 := simplex_inner_self hx i
    have h2 : ⟪x i, x i⟫_ℝ = -⟪x i, x i⟫_ℝ := by nth_rw 2 [heq]; rw [inner_neg_right]
    linarith
  · have hin := simplex_inner_of_ne hx hij
    rw [heq, inner_neg_right, simplex_inner_self hx i] at hin
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    field_simp [hd_pos.ne'] at hin
    linarith

/-- For $d \ge 2$, the regular $d$-simplex $\omega_{d+1}^* \subset S^{d-1}$ is a spherical
$2$-design. -/
theorem isSphericalDesignSet_simplexSet {d : ℕ} (hd : 2 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    IsSphericalDesignSet 2 (simplexSet hx) := by
  rcases d with _ | d'
  · omega
  have hd' : 1 ≤ d' := by omega
  have hne : (simplexSet hx).Nonempty := ⟨simplexPoint hx 0, (mem_simplexSet hx).mpr ⟨0, rfl⟩⟩
  rw [isSphericalDesignSet_iff_sum_gegenbauer_eq_zero hd' hne]
  intro k hk1 hk2
  simp only [simplexSet_def, Finset.sum_map, Function.Embedding.coeFn_mk, coe_simplexPoint]
  interval_cases k
  · simp only [sphericalGegenbauerPoly_one, eval_X]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← inner_sum, simplex_sum_eq_zero (by omega) hx, inner_zero_right]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [eval_sphericalGegenbauerPoly_two hd']
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), simplex_inner_self hx i]
    have hcongr : ∑ j ∈ Finset.univ.erase i,
        (((d' : ℝ) + 1) / (d' : ℝ) * ⟪x i, x j⟫_ℝ ^ 2 - 1 / (d' : ℝ)) =
        ((d' : ℝ) + 1) * (((d' : ℝ) + 1) / (d' : ℝ) * (-1 / ((d' : ℝ) + 1)) ^ 2 -
          1 / (d' : ℝ)) := by
      have hc : ∀ j ∈ Finset.univ.erase i,
          (((d' : ℝ) + 1) / (d' : ℝ) * ⟪x i, x j⟫_ℝ ^ 2 - 1 / (d' : ℝ)) =
          ((d' : ℝ) + 1) / (d' : ℝ) * (-1 / ((d' : ℝ) + 1)) ^ 2 - 1 / (d' : ℝ) := fun j hj ↦ by
        rw [simplex_inner_of_ne hx (Finset.mem_erase.mp hj).1.symm]; push_cast; rfl
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hcongr]
    have hd'_ne : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd'1_ne : (d' : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd'_ne, hd'1_ne]; ring

/-- The symmetrized regular $d$-simplex
$\overline{\omega}_{2d+2} = \omega_{d+1}^* \cup (-\omega_{d+1}^*) \subset S^{d-1}$. -/
def symmSimplex {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) : Finset (EuclideanSphere d) := by
  classical
  exact simplexSet hx ∪ antipodalConfig (simplexSet hx)

/-- Definitional unfolding of `symmSimplex`. -/
theorem symmSimplex_def {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) :
    symmSimplex hx = by
      classical
      exact simplexSet hx ∪ antipodalConfig (simplexSet hx) := by rfl

@[simp, grind =]
theorem mem_symmSimplex {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) {u : EuclideanSphere d} :
    u ∈ symmSimplex hx ↔
      (∃ i : Fin (d + 1), simplexPoint hx i = u) ∨
        (∃ i : Fin (d + 1), antipodalPoint (simplexPoint hx i) = u) := by
  classical
  rw [symmSimplex_def, Finset.mem_union, mem_simplexSet, mem_antipodalConfig, mem_simplexSet]
  constructor
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, by rw [hi, antipodalPoint_antipodalPoint]⟩
  · rintro (h | ⟨i, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, by simp⟩

/-- Cardinality $|\overline{\omega}_{2d+2}| = 2d + 2$ for $d \ge 2$. -/
theorem card_symmSimplex {d : ℕ} (hd : 2 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    (symmSimplex hx).card = 2 * d + 2 := by
  classical
  rw [symmSimplex_def, Finset.card_union_of_disjoint (disjoint_simplexSet_antipodalConfig hd hx),
    card_antipodalConfig, card_simplexSet]
  omega

/-- Central symmetry $-\overline{\omega}_{2d+2} = \overline{\omega}_{2d+2}$. -/
@[simp, grind =]
theorem antipodalConfig_symmSimplex {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hx : IsRegularSphericalSimplex x) :
    antipodalConfig (symmSimplex hx) = symmSimplex hx := by
  ext u
  rw [mem_antipodalConfig, mem_symmSimplex, mem_symmSimplex]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inr ⟨i, by rw [hi, antipodalPoint_antipodalPoint]⟩
    · exact Or.inl ⟨i, antipodalPoint_injective hi⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl ⟨i, by simp⟩

/-- For $d \ge 2$, the symmetrized regular $d$-simplex $\overline{\omega}_{2d+2}$ is a spherical
$3$-design. -/
theorem isSphericalDesignSet_symmSimplex {d : ℕ} (hd : 2 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    IsSphericalDesignSet 3 (symmSimplex hx) := by
  classical
  simpa [symmSimplex_def] using
    IsSphericalDesignSet.union_antipodalConfig (k := 1) (isSphericalDesignSet_simplexSet hd hx)
      (disjoint_simplexSet_antipodalConfig hd hx)

private def dualSymmSimplexVec {d : ℕ} (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  (2 * Real.sqrt (d : ℝ) / ((d : ℝ) + 1)) • ∑ i ∈ I, x i

/-- Equation `\eqref{pmd}`: for odd $d \ge 3$, an $\frac{d+1}{2}$-subset $I$, and $k \in I$,
$\langle x_I, x_k \rangle = 1/\sqrt{d}$. -/
private lemma inner_dualSymmSimplexVec_of_mem {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    {I : Finset (Fin (d + 1))} (hI : I.card = (d + 1) / 2) {k : Fin (d + 1)} (hk : k ∈ I) :
    ⟪dualSymmSimplexVec x I, x k⟫_ℝ = 1 / Real.sqrt (d : ℝ) := by
  rcases hodd with ⟨r, rfl⟩
  have hI_eq : I.card = r + 1 := by omega
  have hd_pos : (0 : ℝ) < (2 * r + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt ((2 * r + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hd1_ne : ((2 * r + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [dualSymmSimplexVec, real_inner_smul_left, sum_inner,
    ← Finset.add_sum_erase _ _ hk, simplex_inner_self hx k,
    Finset.sum_congr rfl fun i hi ↦ simplex_inner_of_ne hx (Finset.mem_erase.mp hi).1,
    Finset.sum_const, Finset.card_erase_of_mem hk, hI_eq, Nat.add_sub_cancel, nsmul_eq_mul]
  have hsq : Real.sqrt ((2 * r + 1 : ℕ) : ℝ) ^ 2 = ((2 * r + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt hd_pos.le
  field_simp [hsqrt_pos.ne', hd_pos.ne', hd1_ne]
  push_cast at hsq ⊢
  nlinarith [hsq]

/-- Equation `\eqref{pnd}`: for odd $d \ge 3$, an $\frac{d+1}{2}$-subset $I$, and $k \notin I$,
$\langle x_I, x_k \rangle = -1/\sqrt{d}$. -/
private lemma inner_dualSymmSimplexVec_of_notMem {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    {I : Finset (Fin (d + 1))} (hI : I.card = (d + 1) / 2) {k : Fin (d + 1)} (hk : k ∉ I) :
    ⟪dualSymmSimplexVec x I, x k⟫_ℝ = -1 / Real.sqrt (d : ℝ) := by
  rcases hodd with ⟨r, rfl⟩
  have hI_eq : I.card = r + 1 := by omega
  have hd_pos : (0 : ℝ) < (2 * r + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt ((2 * r + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hd1_ne : ((2 * r + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hsum : ∑ i ∈ I, ⟪x i, x k⟫_ℝ = ((r + 1 : ℕ) : ℝ) * (-1 / ((2 * r + 1 : ℕ) : ℝ)) := by
    have hc : ∑ i ∈ I, ⟪x i, x k⟫_ℝ = ∑ _i ∈ I, (-1 / ((2 * r + 1 : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi ↦ simplex_inner_of_ne hx fun h ↦ hk (h ▸ hi)
    rw [hc, Finset.sum_const, hI_eq, nsmul_eq_mul]
  rw [dualSymmSimplexVec, real_inner_smul_left, sum_inner, hsum]
  have hsq : Real.sqrt ((2 * r + 1 : ℕ) : ℝ) ^ 2 = ((2 * r + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt hd_pos.le
  field_simp [hsqrt_pos.ne', hd_pos.ne', hd1_ne]
  push_cast at hsq ⊢
  nlinarith [hsq]

/-- Pairwise inner product $\langle x_I, x_J \rangle = \frac{2 |I \cap J|}{\ell} - 1$ for
$\ell$-subsets $I, J \subset \{0, \dots, d\}$ where $\ell = (d + 1)/2$. -/
private lemma inner_dualSymmSimplexVec_dualSymmSimplexVec {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    {I J : Finset (Fin (d + 1))} (hI : I.card = (d + 1) / 2) (hJ : J.card = (d + 1) / 2) :
    ⟪dualSymmSimplexVec x I, dualSymmSimplexVec x J⟫_ℝ =
      2 * ((I ∩ J).card : ℝ) / (((d + 1) / 2 : ℕ) : ℝ) - 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have h2l : 2 * ((d + 1) / 2) = d + 1 := by rcases hodd with ⟨r, rfl⟩; omega
  have hl_pos : (0 : ℝ) < (((d + 1) / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2l_real : (2 : ℝ) * (((d + 1) / 2 : ℕ) : ℝ) = (d : ℝ) + 1 := by exact_mod_cast h2l
  nth_rw 2 [dualSymmSimplexVec]
  rw [real_inner_smul_right, inner_sum,
    ← Finset.sum_filter_add_sum_filter_not J (· ∈ I),
    show J.filter (· ∈ I) = I ∩ J by ext j; simp [and_comm],
    show J.filter (· ∉ I) = J \ I by ext j; simp]
  have hsum_in : ∑ j ∈ I ∩ J, ⟪dualSymmSimplexVec x I, x j⟫_ℝ =
      ((I ∩ J).card : ℝ) * (1 / Real.sqrt (d : ℝ)) := by
    have hc : ∑ j ∈ I ∩ J, ⟪dualSymmSimplexVec x I, x j⟫_ℝ =
        ∑ _j ∈ I ∩ J, (1 / Real.sqrt (d : ℝ)) :=
      Finset.sum_congr rfl fun j hj ↦
        inner_dualSymmSimplexVec_of_mem hd hodd hx hI (Finset.mem_inter.mp hj).1
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hsum_out : ∑ j ∈ J \ I, ⟪dualSymmSimplexVec x I, x j⟫_ℝ =
      ((J \ I).card : ℝ) * (-1 / Real.sqrt (d : ℝ)) := by
    have hc : ∑ j ∈ J \ I, ⟪dualSymmSimplexVec x I, x j⟫_ℝ =
        ∑ _j ∈ J \ I, (-1 / Real.sqrt (d : ℝ)) :=
      Finset.sum_congr rfl fun j hj ↦
        inner_dualSymmSimplexVec_of_notMem hd hodd hx hI (Finset.mem_sdiff.mp hj).2
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  have hcard_sdiff : ((J \ I).card : ℝ) = (((d + 1) / 2 : ℕ) : ℝ) - ((I ∩ J).card : ℝ) := by
    have hadd : (I ∩ J).card + (J \ I).card = (d + 1) / 2 := by
      rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff, hJ]
    have hadd_r : ((I ∩ J).card : ℝ) + ((J \ I).card : ℝ) = (((d + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hadd
    linarith
  rw [hsum_in, hsum_out, hcard_sdiff]
  field_simp [hsqrt_pos.ne', hd1_ne, hl_pos.ne']
  nlinarith [h2l_real]

/-- For odd $d \ge 3$ and any $\frac{d+1}{2}$-subset $I \subset \{0, \dots, d\}$, the normalized
half-sum $\frac{2\sqrt{d}}{d+1} \sum_{i \in I} x_i$ lies on the unit sphere $S^{d-1}$. -/
theorem norm_dualSymmSimplex_sum {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    {I : Finset (Fin (d + 1))} (hI : I.card = (d + 1) / 2) :
    ‖(2 * Real.sqrt (d : ℝ) / ((d : ℝ) + 1)) • ∑ i ∈ I, x i‖ = 1 := by
  have hl_ne : (((d + 1) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ‖dualSymmSimplexVec x I‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,
      inner_dualSymmSimplexVec_dualSymmSimplexVec hd hodd hx hI hI, Finset.inter_self, hI]
    field_simp [hl_ne]; ring
  change ‖dualSymmSimplexVec x I‖ = 1
  nlinarith [norm_nonneg (dualSymmSimplexVec x I)]

/-- For odd $d \ge 3$ and an $\frac{d+1}{2}$-subset $I \subset \{0, \dots, d\}$, the point
$x_I = \frac{2\sqrt{d}}{d+1} \sum_{i \in I} x_i \in S^{d-1}$ of equation `\eqref{SymSimp}`. -/
def dualSymmSimplexPoint {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    (I : Finset (Fin (d + 1))) (hI : I.card = (d + 1) / 2) : EuclideanSphere d :=
  ⟨(2 * Real.sqrt (d : ℝ) / ((d : ℝ) + 1)) • ∑ i ∈ I, x i,
    mem_sphere_zero_iff_norm.mpr (norm_dualSymmSimplex_sum hd hodd hx hI)⟩

/-- Definitional unfolding of `dualSymmSimplexPoint`. -/
theorem dualSymmSimplexPoint_def {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    (I : Finset (Fin (d + 1))) (hI : I.card = (d + 1) / 2) :
    dualSymmSimplexPoint hd hodd hx I hI =
      ⟨(2 * Real.sqrt (d : ℝ) / ((d : ℝ) + 1)) • ∑ i ∈ I, x i,
        mem_sphere_zero_iff_norm.mpr (norm_dualSymmSimplex_sum hd hodd hx hI)⟩ := by rfl

@[simp, grind =]
theorem coe_dualSymmSimplexPoint {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    (I : Finset (Fin (d + 1))) (hI : I.card = (d + 1) / 2) :
    (dualSymmSimplexPoint hd hodd hx I hI : EuclideanSpace ℝ (Fin d)) =
      (2 * Real.sqrt (d : ℝ) / ((d : ℝ) + 1)) • ∑ i ∈ I, x i := by rfl

/-- Distinct $\frac{d+1}{2}$-subsets produce distinct points of $\overline{\omega}_{\kappa(d)}$. -/
theorem dualSymmSimplexPoint_injective {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    {I J : Finset (Fin (d + 1))} (hI : I.card = (d + 1) / 2) (hJ : J.card = (d + 1) / 2)
    (heq : dualSymmSimplexPoint hd hodd hx I hI = dualSymmSimplexPoint hd hodd hx J hJ) :
    I = J := by
  have hin : ⟪dualSymmSimplexVec x I, dualSymmSimplexVec x J⟫_ℝ = 1 :=
    (inner_eq_one_iff (dualSymmSimplexPoint hd hodd hx I hI)
      (dualSymmSimplexPoint hd hodd hx J hJ)).mpr heq
  rw [inner_dualSymmSimplexVec_dualSymmSimplexVec hd hodd hx hI hJ] at hin
  have hl_ne : (((d + 1) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : (I ∩ J).card = (d + 1) / 2 := by
    have : ((I ∩ J).card : ℝ) = (((d + 1) / 2 : ℕ) : ℝ) := by field_simp [hl_ne] at hin; linarith
    exact_mod_cast this
  exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))

/-- Complementing an $\frac{d+1}{2}$-subset negates the corresponding point of
$\overline{\omega}_{\kappa(d)}$. -/
theorem dualSymmSimplexPoint_compl {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    (I : Finset (Fin (d + 1))) (hI : I.card = (d + 1) / 2) :
    have hIc : Iᶜ.card = (d + 1) / 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hI]; rcases hodd with ⟨r, rfl⟩; omega
    dualSymmSimplexPoint hd hodd hx Iᶜ hIc =
      antipodalPoint (dualSymmSimplexPoint hd hodd hx I hI) := by
  intro hIc
  apply Subtype.ext
  rw [coe_dualSymmSimplexPoint, coe_antipodalPoint, coe_dualSymmSimplexPoint, ← smul_neg]
  congr 1
  have hsum := Finset.sum_add_sum_compl I x
  rw [simplex_sum_eq_zero (by omega) hx] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

/-- The dual configuration $\overline{\omega}_{\kappa(d)}$ of equation `\eqref{SymSimp}` for odd
$d \ge 3$, consisting of all normalized half-sums $x_I$ with $|I| = (d + 1)/2$. -/
def dualSymmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    Finset (EuclideanSphere d) :=
  (Finset.powersetCard ((d + 1) / 2) (Finset.univ : Finset (Fin (d + 1)))).attach.map
    ⟨fun I ↦ dualSymmSimplexPoint hd hodd hx I.1 (Finset.mem_powersetCard.mp I.2).2,
      fun _ _ heq ↦ Subtype.ext (dualSymmSimplexPoint_injective hd hodd hx _ _ heq)⟩

/-- Definitional unfolding of `dualSymmSimplex`. -/
theorem dualSymmSimplex_def {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    dualSymmSimplex hd hodd hx =
      (Finset.powersetCard ((d + 1) / 2) (Finset.univ : Finset (Fin (d + 1)))).attach.map
        ⟨fun I ↦ dualSymmSimplexPoint hd hodd hx I.1 (Finset.mem_powersetCard.mp I.2).2,
          fun _ _ heq ↦ Subtype.ext (dualSymmSimplexPoint_injective hd hodd hx _ _ heq)⟩ := by rfl

@[simp, grind =]
theorem mem_dualSymmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    {u : EuclideanSphere d} :
    u ∈ dualSymmSimplex hd hodd hx ↔
      ∃ (I : Finset (Fin (d + 1))) (hI : I.card = (d + 1) / 2),
        dualSymmSimplexPoint hd hodd hx I hI = u := by
  rw [dualSymmSimplex_def, Finset.mem_map]
  exact ⟨fun ⟨I, _, h⟩ ↦ ⟨I.1, (Finset.mem_powersetCard.mp I.2).2, h⟩,
    fun ⟨I, hI, h⟩ ↦ ⟨⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩⟩,
      Finset.mem_attach _ _, h⟩⟩

/-- Cardinality $|\overline{\omega}_{\kappa(d)}| = \kappa(d) = \binom{d+1}{(d+1)/2}$. -/
@[simp, grind =]
theorem card_dualSymmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    (dualSymmSimplex hd hodd hx).card = (d + 1).choose ((d + 1) / 2) := by
  rw [dualSymmSimplex_def, Finset.card_map, Finset.card_attach, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Central symmetry $-\overline{\omega}_{\kappa(d)} = \overline{\omega}_{\kappa(d)}$. -/
@[simp, grind =]
theorem antipodalConfig_dualSymmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    antipodalConfig (dualSymmSimplex hd hodd hx) = dualSymmSimplex hd hodd hx := by
  ext u
  rw [mem_antipodalConfig, mem_dualSymmSimplex, mem_dualSymmSimplex]
  have hcompl : ∀ I : Finset (Fin (d + 1)), I.card = (d + 1) / 2 → Iᶜ.card = (d + 1) / 2 := by
    intro I hI; rw [Finset.card_compl, Fintype.card_fin, hI]; rcases hodd with ⟨r, rfl⟩; omega
  constructor
  · rintro ⟨I, hI, hu⟩
    refine ⟨Iᶜ, hcompl I hI, ?_⟩
    rw [dualSymmSimplexPoint_compl hd hodd hx I hI, hu, antipodalPoint_antipodalPoint]
  · rintro ⟨I, hI, rfl⟩
    exact ⟨Iᶜ, hcompl I hI, dualSymmSimplexPoint_compl hd hodd hx I hI⟩

/-- Nonemptiness of $\overline{\omega}_{\kappa(d)}$ for odd $d \ge 3$. -/
theorem dualSymmSimplex_nonempty {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    (dualSymmSimplex hd hodd hx).Nonempty :=
  Finset.card_pos.mp (by rw [card_dualSymmSimplex]; exact Nat.choose_pos (by omega))

/-! ### 2. Proposition 8.1 (Non-Stiffness of $\overline{\omega}_{2d+2}$ in Even Dimensions) -/

/-- Shared dot-product sign balance for any $y \in \mathcal{D}_2(\overline{\omega}_{2d+2})$
($d \ge 2$): every $\langle y, x_i \rangle$ equals $\pm 1/\sqrt{d}$ and the positive set $I$
satisfies $2 |I| = d + 1$. -/
private lemma dualConfig_two_symmSimplex_balance {d' : ℕ} (hd' : 1 ≤ d')
    {x : Fin (d' + 2) → EuclideanSpace ℝ (Fin (d' + 1))} (hx : IsRegularSphericalSimplex x)
    {y : EuclideanSphere (d' + 1)} (hy : y ∈ dualConfig 2 (symmSimplex hx)) :
    let I : Finset (Fin (d' + 2)) := by
      classical
      exact Finset.univ.filter fun i : Fin (d' + 2) ↦
        ⟪(y : EuclideanSpace ℝ (Fin (d' + 1))), x i⟫_ℝ = 1 / Real.sqrt ((d' : ℝ) + 1)
    (∀ i ∈ I, ⟪(y : EuclideanSpace ℝ (Fin (d' + 1))), x i⟫_ℝ = 1 / Real.sqrt ((d' : ℝ) + 1)) ∧
    (∀ i ∉ I, ⟪(y : EuclideanSpace ℝ (Fin (d' + 1))), x i⟫_ℝ = -1 / Real.sqrt ((d' : ℝ) + 1)) ∧
    2 * I.card = d' + 2 := by
  classical
  have hstiff : IsStiffConfig 2 (symmSimplex hx) :=
    (isStiffConfig_iff 2 (symmSimplex hx)).mpr
      ⟨by omega, isSphericalDesignSet_symmSimplex (by omega) hx, ⟨y, hy⟩⟩
  have hdot := dotProductSet_eq_of_isStiffConfig_two hd' hstiff hy
  have hpm : ∀ i : Fin (d' + 2),
      ⟪(y : EuclideanSpace ℝ (Fin (d' + 1))), x i⟫_ℝ = -1 / Real.sqrt ((d' : ℝ) + 1) ∨
        ⟪(y : EuclideanSpace ℝ (Fin (d' + 1))), x i⟫_ℝ = 1 / Real.sqrt ((d' : ℝ) + 1) := fun i ↦ by
    have hmem : ⟪(y : EuclideanSpace ℝ (Fin (d' + 1))), x i⟫_ℝ ∈
        dotProductSet y (symmSimplex hx) :=
      mem_dotProductSet.mpr ⟨simplexPoint hx i, (mem_symmSimplex hx).mpr (Or.inl ⟨i, rfl⟩), rfl⟩
    rwa [hdot, Finset.mem_insert, Finset.mem_singleton] at hmem
  set I : Finset (Fin (d' + 2)) := Finset.univ.filter fun i ↦
    ⟪(y : EuclideanSpace ℝ (Fin (d' + 1))), x i⟫_ℝ = 1 / Real.sqrt ((d' : ℝ) + 1)
  have hI_in : ∀ i ∈ I,
      ⟪(y : EuclideanSpace ℝ (Fin (d' + 1))), x i⟫_ℝ = 1 / Real.sqrt ((d' : ℝ) + 1) :=
    fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hI_out : ∀ i ∉ I,
      ⟪(y : EuclideanSpace ℝ (Fin (d' + 1))), x i⟫_ℝ = -1 / Real.sqrt ((d' : ℝ) + 1) :=
    fun i hi ↦ (hpm i).resolve_right fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  refine ⟨hI_in, hI_out, ?_⟩
  have hsum0 : ∑ i : Fin (d' + 2), ⟪(y : EuclideanSpace ℝ (Fin (d' + 1))), x i⟫_ℝ = 0 := by
    rw [← inner_sum, simplex_sum_eq_zero (by omega) hx, inner_zero_right]
  have hsplit : (I.card : ℝ) * (1 / Real.sqrt ((d' : ℝ) + 1)) +
      (Iᶜ.card : ℝ) * (-1 / Real.sqrt ((d' : ℝ) + 1)) = 0 := by
    calc (I.card : ℝ) * (1 / Real.sqrt ((d' : ℝ) + 1)) +
          (Iᶜ.card : ℝ) * (-1 / Real.sqrt ((d' : ℝ) + 1))
        = ∑ i ∈ I, ⟪(y : EuclideanSpace ℝ (Fin (d' + 1))), x i⟫_ℝ +
            ∑ i ∈ Iᶜ, ⟪(y : EuclideanSpace ℝ (Fin (d' + 1))), x i⟫_ℝ := by
          rw [Finset.sum_congr rfl hI_in,
            Finset.sum_congr rfl fun i hi ↦ hI_out i (Finset.mem_compl.mp hi),
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ = 0 := by rw [Finset.sum_add_sum_compl, hsum0]
  have hsqrt_ne : Real.sqrt ((d' : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have heq_r : (I.card : ℝ) = (Iᶜ.card : ℝ) := by
    have hdiff : ((I.card : ℝ) - (Iᶜ.card : ℝ)) / Real.sqrt ((d' : ℝ) + 1) = 0 := by
      linarith [show ((I.card : ℝ) - (Iᶜ.card : ℝ)) / Real.sqrt ((d' : ℝ) + 1) =
          (I.card : ℝ) * (1 / Real.sqrt ((d' : ℝ) + 1)) +
            (Iᶜ.card : ℝ) * (-1 / Real.sqrt ((d' : ℝ) + 1)) by ring]
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hdiff).resolve_right hsqrt_ne)
  have heq : I.card = Iᶜ.card := by exact_mod_cast heq_r
  have htot := Finset.card_add_card_compl I
  rw [Fintype.card_fin] at htot
  omega

/-- **Proposition 8.1 (Part 1)**: for even $d \ge 4$, $\mathcal{D}_2(\overline{\omega}_{2d+2}) =
\emptyset$. -/
theorem dualConfig_symmSimplex_eq_empty_of_even {d : ℕ} (hd : 4 ≤ d) (heven : Even d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    dualConfig 2 (symmSimplex hx) = ∅ := by
  rcases d with _ | d'
  · omega
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hbal := (dualConfig_two_symmSimplex_balance (by omega : 1 ≤ d') hx hy).2.2
  rcases heven with ⟨r, hr⟩
  omega

/-- For every $d \ge 3$, the symmetrized regular $d$-simplex $\overline{\omega}_{2d+2}$ is not a
spherical $4$-design (its $P_4^{(d-1)}$ double sum is strictly positive). -/
theorem not_isSphericalDesignSet_four_symmSimplex {d : ℕ} (hd : 3 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    ¬ IsSphericalDesignSet 4 (symmSimplex hx) := by
  classical
  rcases d with _ | d'
  · omega
  have hd' : 1 ≤ d' := by omega
  intro hdes
  have hne : (symmSimplex hx).Nonempty := hdes.nonempty
  have hzero := (isSphericalDesignSet_iff_sum_gegenbauer_eq_zero hd' hne).mp hdes 4
    (by omega) le_rfl
  set P4 : ℝ → ℝ := fun t ↦ (sphericalGegenbauerPoly ℝ (d' + 1) 4).eval t
  have hP4_even : ∀ t : ℝ, P4 (-t) = P4 t := fun t ↦ by
    simp only [P4, eval_sphericalGegenbauerPoly_four hd']; ring
  have hP4_one : P4 1 = 1 := by
    simp only [P4, eval_sphericalGegenbauerPoly_four hd']
    have h1 : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (d' : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  have hinner_val : ∀ i : Fin (d' + 2),
      ∑ v ∈ symmSimplex hx,
        P4 ⟪(simplexPoint hx i : EuclideanSpace ℝ (Fin (d' + 1))),
          (v : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ =
        2 * (1 + ((d' : ℝ) + 1) * P4 (1 / ((d' : ℝ) + 1))) := fun i ↦ by
    rw [symmSimplex_def, Finset.sum_union (disjoint_simplexSet_antipodalConfig (by omega) hx),
      sum_antipodalConfig]
    have hsym_eq : ∑ v ∈ simplexSet hx,
        P4 ⟪(simplexPoint hx i : EuclideanSpace ℝ (Fin (d' + 1))),
          (antipodalPoint v : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ =
        ∑ v ∈ simplexSet hx,
          P4 ⟪(simplexPoint hx i : EuclideanSpace ℝ (Fin (d' + 1))),
            (v : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ :=
      Finset.sum_congr rfl fun v _ ↦ by rw [coe_antipodalPoint, inner_neg_right, hP4_even]
    rw [hsym_eq, ← two_mul, simplexSet_def, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, coe_simplexPoint]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), simplex_inner_self hx i, hP4_one]
    congr 1
    have hcongr : ∀ j ∈ Finset.univ.erase i, P4 ⟪x i, x j⟫_ℝ = P4 (1 / ((d' : ℝ) + 1)) := by
      intro j hj
      rw [simplex_inner_of_ne hx (Finset.mem_erase.mp hj).1.symm]
      push_cast
      rw [show (-1 : ℝ) / ((d' : ℝ) + 1) = -(1 / ((d' : ℝ) + 1)) by ring, hP4_even]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  have hconst_sum : ∀ u ∈ symmSimplex hx,
      ∑ v ∈ symmSimplex hx,
        P4 ⟪(u : EuclideanSpace ℝ (Fin (d' + 1))), (v : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ =
        2 * (1 + ((d' : ℝ) + 1) * P4 (1 / ((d' : ℝ) + 1))) := fun u hu ↦ by
    rcases (mem_symmSimplex hx).mp hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hinner_val i
    · rw [← hinner_val i]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [coe_antipodalPoint, inner_neg_left, hP4_even]
  have hval_pos : 0 < 1 + ((d' : ℝ) + 1) * P4 (1 / ((d' : ℝ) + 1)) := by
    have hd'_ge2 : (2 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast (by omega : 2 ≤ d')
    have h1 : (0 : ℝ) < (d' : ℝ) := by linarith
    have h2 : (0 : ℝ) < (d' : ℝ) + 1 := by linarith
    have h3 : (0 : ℝ) < (d' : ℝ) + 2 := by linarith
    have hclosed : 1 + ((d' : ℝ) + 1) * P4 (1 / ((d' : ℝ) + 1)) =
        (((d' : ℝ) - 1) * ((d' : ℝ) + 2) * ((d' : ℝ) + 5)) / ((d' : ℝ) + 1) ^ 3 := by
      simp only [P4, eval_sphericalGegenbauerPoly_four hd']
      field_simp [h1.ne', h2.ne', h3.ne']; ring
    rw [hclosed]
    have hnum : 0 < ((d' : ℝ) - 1) * ((d' : ℝ) + 2) * ((d' : ℝ) + 5) := by
      have : 0 < (d' : ℝ) - 1 := by linarith
      positivity
    exact div_pos hnum (pow_pos h2 3)
  have hcard_pos : (0 : ℝ) < ((symmSimplex hx).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hdouble : ∑ u ∈ symmSimplex hx, ∑ v ∈ symmSimplex hx,
      P4 ⟪(u : EuclideanSpace ℝ (Fin (d' + 1))), (v : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ =
      ((symmSimplex hx).card : ℝ) * (2 * (1 + ((d' : ℝ) + 1) * P4 (1 / ((d' : ℝ) + 1)))) := by
    rw [Finset.sum_congr rfl hconst_sum, Finset.sum_const, nsmul_eq_mul]
  change ∑ u ∈ symmSimplex hx, ∑ v ∈ symmSimplex hx,
      P4 ⟪(u : EuclideanSpace ℝ (Fin (d' + 1))), (v : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ = 0
    at hzero
  rw [hdouble] at hzero
  have : 0 < ((symmSimplex hx).card : ℝ) *
      (2 * (1 + ((d' : ℝ) + 1) * P4 (1 / ((d' : ℝ) + 1)))) := by positivity
  linarith

/-- **Proposition 8.1 (Part 2)**: for even $d \ge 4$, the symmetrized regular $d$-simplex
$\overline{\omega}_{2d+2}$ is not $m$-stiff for any $m \in \mathbb{N}$. -/
theorem not_isStiffConfig_symmSimplex_of_even {d : ℕ} (hd : 4 ≤ d) (heven : Even d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    (m : ℕ) : ¬ IsStiffConfig m (symmSimplex hx) := by
  intro hstiff
  have hm1 : 1 ≤ m := hstiff.one_le
  by_cases hm2 : m ≤ 2
  · obtain ⟨y, hy⟩ := hstiff.dualConfig_nonempty
    have hy2 : y ∈ dualConfig 2 (symmSimplex hx) := dualConfig_mono hm2 hy
    rw [dualConfig_symmSimplex_eq_empty_of_even hd heven hx] at hy2
    exact hy2
  · exact not_isSphericalDesignSet_four_symmSimplex (by omega) hx
      (hstiff.isSphericalDesignSet.mono (by omega))

/-! ### 3. Lemma 8.2 ($\mathcal{D}_2(\overline{\omega}_{2d+2}) = \overline{\omega}_{\kappa(d)}$
and $2$-Stiffness of $\overline{\omega}_{2d+2}$) -/

/-- Shared dot-product bound from equations `\eqref{pmd}` and `\eqref{pnd}`: any
$u \in \overline{\omega}_{\kappa(d)}$ and $w \in \overline{\omega}_{2d+2}$ satisfy
$\langle u, w \rangle \in \{-1/\sqrt{d}, 1/\sqrt{d}\}$. -/
private lemma inner_dualSymmSimplex_symmSimplex_mem {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    {u w : EuclideanSphere d} (hu : u ∈ dualSymmSimplex hd hodd hx) (hw : w ∈ symmSimplex hx) :
    ⟪(u : EuclideanSpace ℝ (Fin d)), (w : EuclideanSpace ℝ (Fin d))⟫_ℝ ∈
      ({-1 / Real.sqrt (d : ℝ), 1 / Real.sqrt (d : ℝ)} : Finset ℝ) := by
  obtain ⟨I, hI, rfl⟩ := (mem_dualSymmSimplex hd hodd hx).mp hu
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases (mem_symmSimplex hx).mp hw with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · by_cases hk : k ∈ I
    · exact Or.inr (inner_dualSymmSimplexVec_of_mem hd hodd hx hI hk)
    · exact Or.inl (inner_dualSymmSimplexVec_of_notMem hd hodd hx hI hk)
  · rw [coe_antipodalPoint, inner_neg_right]
    by_cases hk : k ∈ I
    · left
      have h := inner_dualSymmSimplexVec_of_mem hd hodd hx hI hk
      change -⟪dualSymmSimplexVec x I, x k⟫_ℝ = _; rw [h]; ring
    · right
      have h := inner_dualSymmSimplexVec_of_notMem hd hodd hx hI hk
      change -⟪dualSymmSimplexVec x I, x k⟫_ℝ = _; rw [h]; ring

private lemma dualSymmSimplex_subset_dualConfig {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    (dualSymmSimplex hd hodd hx : Set (EuclideanSphere d)) ⊆ dualConfig 2 (symmSimplex hx) := by
  intro u hu
  rw [mem_dualConfig]
  refine (Finset.card_le_card
    (t := {-1 / Real.sqrt (d : ℝ), 1 / Real.sqrt (d : ℝ)}) fun t ht ↦ ?_).trans Finset.card_le_two
  obtain ⟨w, hw, rfl⟩ := mem_dotProductSet.mp ht
  exact inner_dualSymmSimplex_symmSimplex_mem hd hodd hx hu hw

/-- **Lemma 8.2 (stiffness)**: for every odd $d \ge 3$, $\overline{\omega}_{2d+2}$ is $2$-stiff. -/
theorem isStiffConfig_symmSimplex_of_odd {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    IsStiffConfig 2 (symmSimplex hx) := by
  rw [isStiffConfig_iff]
  obtain ⟨u, hu⟩ := dualSymmSimplex_nonempty hd hodd hx
  exact ⟨by omega, isSphericalDesignSet_symmSimplex (by omega) hx,
    ⟨u, dualSymmSimplex_subset_dualConfig hd hodd hx hu⟩⟩

/-- Linear independence of $\{x_i - x_m : i \ne m\}$ for a regular $d$-simplex. -/
private lemma linearIndependent_simplex_sub {d : ℕ} (hd : 1 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    (m : Fin (d + 1)) :
    LinearIndependent ℝ (fun i : {j : Fin (d + 1) // j ≠ m} ↦ x i.1 - x m) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let a : Fin (d + 1) → ℝ := fun j ↦
    if hj : j = m then -(∑ i : {j : Fin (d + 1) // j ≠ m}, c i) else c ⟨j, hj⟩
  have hbij_erase : ∀ {M : Type} [AddCommMonoid M] (f : Fin (d + 1) → M),
      ∑ j ∈ Finset.univ.erase m, f j = ∑ i : {j : Fin (d + 1) // j ≠ m}, f i.1 := by
    intro M _ f
    refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩) (fun _ _ ↦ rfl)
  have hsum : ∑ j : Fin (d + 1), a j • x j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hbij_erase (fun j ↦ a j • x j)]
    have ha_m : a m = -(∑ i : {j : Fin (d + 1) // j ≠ m}, c i) := by simp [a]
    have hcongr : ∑ i : {j : Fin (d + 1) // j ≠ m}, a i.1 • x i.1 =
        ∑ i : {j : Fin (d + 1) // j ≠ m}, c i • x i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [a, i.2]
    rw [ha_m, hcongr, neg_smul, Finset.sum_smul, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    simpa only [smul_sub] using hc
  have hconst := (hx.sum_smul_eq_zero_iff (by rw [Fintype.card_fin]; omega)).mp hsum
  have hsum_a : ∑ j : Fin (d + 1), a j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hbij_erase a]
    have ha_m : a m = -(∑ i : {j : Fin (d + 1) // j ≠ m}, c i) := by simp [a]
    have hcongr : ∑ i : {j : Fin (d + 1) // j ≠ m}, a i.1 =
        ∑ i : {j : Fin (d + 1) // j ≠ m}, c i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [a, i.2]
    rw [ha_m, hcongr, neg_add_cancel]
  have ham0 : a m = 0 := by
    have hmul : ((d + 1 : ℕ) : ℝ) * a m = 0 := by
      calc ((d + 1 : ℕ) : ℝ) * a m = ∑ _j : Fin (d + 1), a m := by simp [nsmul_eq_mul]
        _ = ∑ j : Fin (d + 1), a j := Finset.sum_congr rfl fun j _ ↦ (hconst j m).symm
        _ = 0 := hsum_a
    exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  intro ⟨j, hj⟩
  simpa [a, hj] using (hconst j m).trans ham0

/-- **Lemma 8.2**: for every odd $d \ge 3$,
$\mathcal{D}_2(\overline{\omega}_{2d+2}) = \overline{\omega}_{\kappa(d)}$. -/
theorem dualConfig_symmSimplex_of_odd {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    dualConfig 2 (symmSimplex hx) = (dualSymmSimplex hd hodd hx : Set (EuclideanSphere d)) := by
  classical
  refine Set.Subset.antisymm ?_ (dualSymmSimplex_subset_dualConfig hd hodd hx)
  rcases d with _ | d'
  · omega
  intro y hy
  have ⟨hI_in, hI_out, hI_dbl⟩ := dualConfig_two_symmSimplex_balance (by omega : 1 ≤ d') hx hy
  set I : Finset (Fin (d' + 2)) := Finset.univ.filter fun i ↦
    ⟪(y : EuclideanSpace ℝ (Fin (d' + 1))), x i⟫_ℝ = 1 / Real.sqrt ((d' : ℝ) + 1)
  have hI_card : I.card = (d' + 2) / 2 := by omega
  have hIc_card : Iᶜ.card = (d' + 2) / 2 := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨m, hmI⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k, hkIc⟩ : Iᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hkm : k ≠ m := fun h ↦ (Finset.mem_compl.mp hkIc) (h ▸ hmI)
  -- Orthogonal family T = {x_i - x_m}_{i ∈ I\{m}} ∪ {x_i - x_k}_{i ∈ J\{k}} of size d - 1
  let S : Type := {i : Fin (d' + 2) // i ≠ m ∧ i ≠ k}
  let v : S → EuclideanSpace ℝ (Fin (d' + 1)) := fun i ↦
    if i.1 ∈ I then x i.1 - x m else x i.1 - x k
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let b : {j : Fin (d' + 2) // j ≠ m} → ℝ := fun j ↦
      if hjk : j.1 = k then -(∑ i : S, if i.1 ∈ I then 0 else c i) else c ⟨j.1, j.2, hjk⟩
    have hcij : ∑ j : {j : Fin (d' + 2) // j ≠ m}, b j • (x j.1 - x m) = 0 := by
      let km : {j : Fin (d' + 2) // j ≠ m} := ⟨k, hkm⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ km)]
      have hbk : b km = -(∑ i : S, if i.1 ∈ I then 0 else c i) := by simp [b, km]
      have herase : ∑ j ∈ Finset.univ.erase km, b j • (x j.1 - x m) =
          ∑ i : S, c i • (x i.1 - x m) := by
        refine Finset.sum_bij (fun j hj ↦ ⟨j.1, j.2, fun h ↦
            (Finset.mem_erase.mp hj).1 (Subtype.ext h)⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (fun p : S ↦ p.1) heq))
          (fun ⟨j, hjm, hjk⟩ _ ↦ ⟨⟨j, hjm⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ hjk (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
          (fun j hj ↦ by
            have hjk : j.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h)
            simp [b, hjk])
      rw [hbk, herase, neg_smul, Finset.sum_smul, neg_add_eq_sub, ← Finset.sum_sub_distrib]
      convert hc using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 ∈ I
      · simp [v, hi]
      · simp only [v, hi, ↓reduceIte, ← smul_sub]; congr 1; abel
    have hb0 := (Fintype.linearIndependent_iff.mp (linearIndependent_simplex_sub (by omega) hx m))
      b hcij
    intro ⟨i, him, hik⟩
    simpa [b, hik] using hb0 ⟨i, him⟩
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (d' + 1))) := Submodule.span ℝ (Set.range v)
  have hS_card : Fintype.card S = d' := by
    have hbij : Fintype.card S = ((Finset.univ.erase m).erase k).card := by
      rw [Fintype.card_subtype]; congr 1; ext i; simp [and_comm]
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkm, Finset.mem_univ k⟩),
      Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
    omega
  have hWperp_dim : Module.finrank ℝ Wᗮ = 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_span_eq_card hv_li, hS_card, finrank_euclideanSpace_fin] at hadd
    omega
  let u : EuclideanSphere (d' + 1) := dualSymmSimplexPoint hd hodd hx I hI_card
  have hmem_Wperp : ∀ w : EuclideanSpace ℝ (Fin (d' + 1)),
      (∀ i : S, ⟪w, v i⟫_ℝ = 0) → w ∈ Wᗮ := fun w hw ↦ by
    rw [Submodule.mem_orthogonal]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; rw [real_inner_comm]; exact hw i
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul _ _ _ ha => rw [real_inner_smul_left, ha, mul_zero]
  have hy_mem : (y : EuclideanSpace ℝ (Fin (d' + 1))) ∈ Wᗮ := hmem_Wperp _ fun i ↦ by
    by_cases hi : i.1 ∈ I
    · simp only [v, hi, ↓reduceIte, inner_sub_right, hI_in i.1 hi, hI_in m hmI, sub_self]
    · simp only [v, hi, ↓reduceIte, inner_sub_right, hI_out i.1 hi,
        hI_out k (Finset.mem_compl.mp hkIc), sub_self]
  have hu_mem : (u : EuclideanSpace ℝ (Fin (d' + 1))) ∈ Wᗮ := hmem_Wperp _ fun i ↦ by
    change ⟪dualSymmSimplexVec x I, v i⟫_ℝ = 0
    by_cases hi : i.1 ∈ I
    · simp only [v, hi, ↓reduceIte, inner_sub_right,
        inner_dualSymmSimplexVec_of_mem hd hodd hx hI_card hi,
        inner_dualSymmSimplexVec_of_mem hd hodd hx hI_card hmI, sub_self]
    · simp only [v, hi, ↓reduceIte, inner_sub_right,
        inner_dualSymmSimplexVec_of_notMem hd hodd hx hI_card hi,
        inner_dualSymmSimplexVec_of_notMem hd hodd hx hI_card (Finset.mem_compl.mp hkIc),
        sub_self]
  have hu_ne : (⟨(u : EuclideanSpace ℝ (Fin (d' + 1))), hu_mem⟩ : Wᗮ) ≠ 0 := fun h0 ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp u.2
    have h0' : (u : EuclideanSpace ℝ (Fin (d' + 1))) = 0 := congrArg Subtype.val h0
    rw [h0', norm_zero] at h1
    norm_num at h1
  have hspan_u : Submodule.span ℝ {(⟨(u : EuclideanSpace ℝ (Fin (d' + 1))), hu_mem⟩ : Wᗮ)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu_ne, hWperp_dim])
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (show (⟨(y : EuclideanSpace ℝ (Fin (d' + 1))), hy_mem⟩ : Wᗮ) ∈ _ by
      rw [hspan_u]; exact Submodule.mem_top)
  have hyt : (y : EuclideanSpace ℝ (Fin (d' + 1))) = t • (u : EuclideanSpace ℝ (Fin (d' + 1))) :=
    (congrArg Subtype.val ht).symm
  have ht_abs : |t| = 1 := by
    have hny := mem_sphere_zero_iff_norm.mp y.2
    rw [hyt, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp u.2, mul_one] at hny
    exact hny
  change y ∈ dualSymmSimplex hd hodd hx
  rcases eq_or_eq_neg_of_abs_eq ht_abs with rfl | rfl
  · rw [show y = u from Subtype.ext (by simpa using hyt)]
    exact (mem_dualSymmSimplex hd hodd hx).mpr ⟨I, hI_card, rfl⟩
  · rw [show y = antipodalPoint u from Subtype.ext (by simpa [coe_antipodalPoint] using hyt),
      ← dualSymmSimplexPoint_compl hd hodd hx I hI_card]
    exact (mem_dualSymmSimplex hd hodd hx).mpr ⟨Iᶜ, hIc_card, rfl⟩

/-! ### 4. Lemma 8.3 ($\overline{\omega}_{\kappa(d)}$ Is a Spherical $3$-Design) -/

/-- Fiber cardinality: in a $2\ell$-element type, for any $\ell$-subset $I$ and $k \le \ell$, the
number of $\ell$-subsets $J$ with $|I \cap J| = k$ equals $\binom{\ell}{k}^2$. -/
private lemma card_powersetCard_inter_eq {α : Type*} [Fintype α] [DecidableEq α] {ℓ : ℕ}
    (hcard : Fintype.card α = 2 * ℓ) {I : Finset α} (hI : I.card = ℓ) {k : ℕ} (hk : k ≤ ℓ) :
    ((Finset.powersetCard ℓ (Finset.univ : Finset α)).filter
      fun J ↦ (I ∩ J).card = k).card = (ℓ.choose k) ^ 2 := by
  have hIc : Iᶜ.card = ℓ := by rw [Finset.card_compl, hcard, hI]; omega
  have hbij : ((Finset.powersetCard ℓ (Finset.univ : Finset α)).filter
      fun J ↦ (I ∩ J).card = k).card =
      ((Finset.powersetCard k I) ×ˢ (Finset.powersetCard (ℓ - k) Iᶜ)).card := by
    refine Finset.card_bij (fun J _ ↦ (I ∩ J, Iᶜ ∩ J)) ?_ ?_ ?_
    · intro J hJ
      obtain ⟨hJ_pc, hJ_k⟩ := Finset.mem_filter.mp hJ
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_left, hJ_k⟩, ⟨Finset.inter_subset_left, ?_⟩⟩
      dsimp only
      have hdisj : Disjoint (I ∩ J) (Iᶜ ∩ J) := Finset.disjoint_left.mpr fun a ha hb ↦
        (Finset.mem_compl.mp (Finset.mem_inter.mp hb).1) (Finset.mem_inter.mp ha).1
      have hunion : (I ∩ J) ∪ (Iᶜ ∩ J) = J := by
        ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, (Finset.mem_powersetCard.mp hJ_pc).2, hJ_k] at hsum
      omega
    · intro J₁ _ J₂ _ heq
      ext a
      by_cases ha : a ∈ I
      · simpa [ha] using Finset.ext_iff.mp (congrArg Prod.fst heq) a
      · simpa [ha] using Finset.ext_iff.mp (congrArg Prod.snd heq) a
    · intro ⟨A, B⟩ hAB
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
      obtain ⟨⟨hAI, hAc⟩, ⟨hBIc, hBc⟩⟩ := hAB
      have hdisj : Disjoint A B :=
        Finset.disjoint_left.mpr fun a ha hb ↦ (Finset.mem_compl.mp (hBIc hb)) (hAI ha)
      have hIA : I ∩ (A ∪ B) = A := by
        ext a; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨haI, h⟩ ↦ h.elim id fun haB ↦ absurd haI (Finset.mem_compl.mp (hBIc haB)),
          fun haA ↦ ⟨hAI haA, Or.inl haA⟩⟩
      have hIcB : Iᶜ ∩ (A ∪ B) = B := by
        ext a; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨haIc, h⟩ ↦ h.elim (fun haA ↦ absurd (hAI haA) (Finset.mem_compl.mp haIc)) id,
          fun haB ↦ ⟨hBIc haB, Or.inr haB⟩⟩
      exact ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]; omega⟩,
        by rw [hIA, hAc]⟩, Prod.ext hIA hIcB⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    hI, hIc, Nat.choose_symm hk, sq]

private lemma sum_choose_sq_eq (ℓ : ℕ) :
    ∑ k ∈ Finset.range (ℓ + 1), (ℓ.choose k) ^ 2 = (2 * ℓ).choose ℓ := by
  have hle : ℓ ≤ (Finset.univ : Finset (Fin (2 * ℓ))).card := by simp; omega
  obtain ⟨I, _, hI⟩ := Finset.exists_subset_card_eq hle
  have hmaps : ∀ J ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin (2 * ℓ))),
      (I ∩ J).card ∈ Finset.range (ℓ + 1) := fun J _ ↦ by
    rw [Finset.mem_range]
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := I) (s₂ := J))
    omega
  have htot := Finset.sum_fiberwise_of_maps_to hmaps (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at htot
  rw [← htot]
  exact Finset.sum_congr rfl fun k hk ↦
    (card_powersetCard_inter_eq (Fintype.card_fin (2 * ℓ)) hI
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm

private lemma sum_mul_sq_choose_sq_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ k ∈ Finset.range (ℓ + 1), k ^ 2 * (ℓ.choose k) ^ 2 =
      ℓ ^ 2 * (2 * (ℓ - 1)).choose (ℓ - 1) := by
  rcases ℓ with _ | m
  · omega
  rw [Finset.sum_range_succ']
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero, Nat.add_sub_cancel]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (k + 1) ^ 2 * ((m + 1).choose (k + 1)) ^ 2 = (m + 1) ^ 2 * (m.choose k) ^ 2 := fun k _ ↦ by
    have habs := Nat.add_one_mul_choose_eq m k
    calc (k + 1) ^ 2 * ((m + 1).choose (k + 1)) ^ 2
        = ((m + 1).choose (k + 1) * (k + 1)) ^ 2 := by ring
      _ = ((m + 1) * m.choose k) ^ 2 := by rw [← habs]
      _ = (m + 1) ^ 2 * (m.choose k) ^ 2 := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_sq_eq m]

private lemma two_mul_central_binom_rel (m : ℕ) :
    2 * (2 * m + 1) * (2 * m).choose m = (m + 1) * (2 * (m + 1)).choose (m + 1) := by
  have h1 := Nat.add_one_mul_choose_eq (2 * m) m
  have h2 := Nat.add_one_mul_choose_eq (2 * m + 1) m
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    simpa [show 2 * m + 1 - (m + 1) = m by omega] using
      (Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega)).symm
  rw [show 2 * (m + 1) = 2 * m + 2 by ring]
  calc 2 * (2 * m + 1) * (2 * m).choose m
      = 2 * ((2 * m + 1) * (2 * m).choose m) := by ring
    _ = 2 * ((2 * m + 1).choose (m + 1) * (m + 1)) := by rw [h1]
    _ = (2 * m + 2) * (2 * m + 1).choose m := by rw [hsym]; ring
    _ = (m + 1) * (2 * m + 2).choose (m + 1) := by rw [h2]; ring

/-- **Lemma 8.3**: for every odd $d \ge 3$, the dual configuration
$\overline{\omega}_{\kappa(d)} \subset S^{d-1}$ is a spherical $3$-design. -/
theorem isSphericalDesignSet_dualSymmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    IsSphericalDesignSet 3 (dualSymmSimplex hd hodd hx) := by
  obtain ⟨r, hr⟩ := hodd
  subst hr
  have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
  set ℓ : ℕ := r + 1
  have hd' : 1 ≤ 2 * r := by omega
  have hne := dualSymmSimplex_nonempty hd hodd hx
  rw [isSphericalDesignSet_iff_sum_gegenbauer_eq_zero hd' hne]
  have hodd1 : ∑ u ∈ dualSymmSimplex hd hodd hx, ∑ v ∈ dualSymmSimplex hd hodd hx,
      (sphericalGegenbauerPoly ℝ (2 * r + 1) 1).eval
        ⟪(u : EuclideanSpace ℝ (Fin (2 * r + 1))), (v : EuclideanSpace ℝ (Fin (2 * r + 1)))⟫_ℝ =
      0 :=
    sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd (k := 1) ⟨0, rfl⟩
      (antipodalConfig_dualSymmSimplex hd hodd hx)
  -- Express any inner sum over `dualSymmSimplex` via fiberwise grouping by k = |I ∩ J|
  have hinner_gen : ∀ (φ : ℝ → ℝ) (I : Finset (Fin (2 * r + 2))) (hI : I.card = (2 * r + 2) / 2),
      ∑ v ∈ dualSymmSimplex hd hodd hx,
        φ ⟪(dualSymmSimplexPoint hd hodd hx I hI : EuclideanSpace ℝ (Fin (2 * r + 1))),
          (v : EuclideanSpace ℝ (Fin (2 * r + 1)))⟫_ℝ =
        ∑ k ∈ Finset.range (ℓ + 1), ((ℓ.choose k : ℝ) ^ 2) * φ (2 * (k : ℝ) / (ℓ : ℝ) - 1) := by
    intro φ I hI
    have hdiv : (2 * r + 2) / 2 = ℓ := by omega
    rw [dualSymmSimplex_def, Finset.sum_map]
    have hrew : ∑ J ∈ (Finset.powersetCard ((2 * r + 2) / 2)
        (Finset.univ : Finset (Fin (2 * r + 2)))).attach,
        φ ⟪(dualSymmSimplexPoint hd hodd hx I hI : EuclideanSpace ℝ (Fin (2 * r + 1))),
          (dualSymmSimplexPoint hd hodd hx J.1 (Finset.mem_powersetCard.mp J.2).2 :
            EuclideanSpace ℝ (Fin (2 * r + 1)))⟫_ℝ =
        ∑ J ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin (2 * r + 2))),
          φ (2 * ((I ∩ J).card : ℝ) / (ℓ : ℝ) - 1) := by
      have hcongr : ∑ J ∈ (Finset.powersetCard ((2 * r + 2) / 2)
          (Finset.univ : Finset (Fin (2 * r + 2)))).attach,
          φ ⟪(dualSymmSimplexPoint hd hodd hx I hI : EuclideanSpace ℝ (Fin (2 * r + 1))),
            (dualSymmSimplexPoint hd hodd hx J.1 (Finset.mem_powersetCard.mp J.2).2 :
              EuclideanSpace ℝ (Fin (2 * r + 1)))⟫_ℝ =
          ∑ J ∈ (Finset.powersetCard ((2 * r + 2) / 2)
            (Finset.univ : Finset (Fin (2 * r + 2)))).attach,
            φ (2 * ((I ∩ J.1).card : ℝ) / (ℓ : ℝ) - 1) := by
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        change φ ⟪dualSymmSimplexVec x I, dualSymmSimplexVec x J.1⟫_ℝ = _
        rw [inner_dualSymmSimplexVec_dualSymmSimplexVec hd hodd hx hI
          (Finset.mem_powersetCard.mp J.2).2]
        congr 3
        exact_mod_cast (by omega : (2 * r + 1 + 1) / 2 = ℓ)
      rw [hcongr, Finset.sum_attach _ (fun J ↦ φ (2 * ((I ∩ J).card : ℝ) / (ℓ : ℝ) - 1)), hdiv]
    change ∑ J ∈ (Finset.powersetCard ((2 * r + 2) / 2)
        (Finset.univ : Finset (Fin (2 * r + 2)))).attach,
        φ ⟪(dualSymmSimplexPoint hd hodd hx I hI : EuclideanSpace ℝ (Fin (2 * r + 1))),
          (dualSymmSimplexPoint hd hodd hx J.1 (Finset.mem_powersetCard.mp J.2).2 :
            EuclideanSpace ℝ (Fin (2 * r + 1)))⟫_ℝ = _
    rw [hrew]
    have hmaps : ∀ J ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin (2 * r + 2))),
        (I ∩ J).card ∈ Finset.range (ℓ + 1) := fun J _ ↦ by
      rw [Finset.mem_range]
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := I) (s₂ := J))
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_congr : ∑ J ∈ (Finset.powersetCard ℓ (Finset.univ : Finset (Fin (2 * r + 2)))).filter
        (fun J ↦ (I ∩ J).card = k), φ (2 * ((I ∩ J).card : ℝ) / (ℓ : ℝ) - 1) =
        ∑ _J ∈ (Finset.powersetCard ℓ (Finset.univ : Finset (Fin (2 * r + 2)))).filter
          (fun J ↦ (I ∩ J).card = k), φ (2 * (k : ℝ) / (ℓ : ℝ) - 1) :=
      Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_filter.mp hJ).2]
    rw [hk_congr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard := card_powersetCard_inter_eq (α := Fin (2 * r + 2)) (ℓ := ℓ) (I := I)
      (by rw [Fintype.card_fin]; omega) (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    exact_mod_cast hcard
  have hsum0 : ∑ k ∈ Finset.range (ℓ + 1), (ℓ.choose k : ℝ) ^ 2 = ((2 * ℓ).choose ℓ : ℝ) := by
    exact_mod_cast sum_choose_sq_eq ℓ
  -- From M₁ = 0 deduce ∑ k C(ℓ, k)^2 = (ℓ / 2) * C(2ℓ, ℓ)
  have hsum_k : ∑ k ∈ Finset.range (ℓ + 1), (k : ℝ) * (ℓ.choose k : ℝ) ^ 2 =
      ((ℓ : ℝ) / 2) * ((2 * ℓ).choose ℓ : ℝ) := by
    have hM1 : ∑ u ∈ dualSymmSimplex hd hodd hx, ∑ v ∈ dualSymmSimplex hd hodd hx,
        (sphericalGegenbauerPoly ℝ (2 * r + 1) 1).eval
          ⟪(u : EuclideanSpace ℝ (Fin (2 * r + 1))), (v : EuclideanSpace ℝ (Fin (2 * r + 1)))⟫_ℝ =
        ((dualSymmSimplex hd hodd hx).card : ℝ) *
          ∑ k ∈ Finset.range (ℓ + 1), ((ℓ.choose k : ℝ) ^ 2) * (2 * (k : ℝ) / (ℓ : ℝ) - 1) := by
      have hcongr : ∀ u ∈ dualSymmSimplex hd hodd hx,
          ∑ v ∈ dualSymmSimplex hd hodd hx,
            (sphericalGegenbauerPoly ℝ (2 * r + 1) 1).eval
              ⟪(u : EuclideanSpace ℝ (Fin (2 * r + 1))),
                (v : EuclideanSpace ℝ (Fin (2 * r + 1)))⟫_ℝ =
            ∑ k ∈ Finset.range (ℓ + 1),
              ((ℓ.choose k : ℝ) ^ 2) * (2 * (k : ℝ) / (ℓ : ℝ) - 1) := by
        intro u hu
        obtain ⟨I, hI, rfl⟩ := (mem_dualSymmSimplex hd hodd hx).mp hu
        simpa [sphericalGegenbauerPoly_one] using hinner_gen id I hI
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hM1] at hodd1
    have h0 : ∑ k ∈ Finset.range (ℓ + 1),
        ((ℓ.choose k : ℝ) ^ 2) * (2 * (k : ℝ) / (ℓ : ℝ) - 1) = 0 :=
      (mul_eq_zero.mp hodd1).resolve_left (Nat.cast_ne_zero.mpr hne.card_pos.ne')
    have hexpand : ∑ k ∈ Finset.range (ℓ + 1),
        ((ℓ.choose k : ℝ) ^ 2) * (2 * (k : ℝ) / (ℓ : ℝ) - 1) =
        (2 / (ℓ : ℝ)) * (∑ k ∈ Finset.range (ℓ + 1), (k : ℝ) * (ℓ.choose k : ℝ) ^ 2) -
          ((2 * ℓ).choose ℓ : ℝ) := by
      rw [← hsum0, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexpand] at h0
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hℓ_ne] at h0 ⊢; linarith
  intro k hk1 hk3
  interval_cases k
  · exact hodd1
  · -- k = 2: Equation \eqref{M2}
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    obtain ⟨I, hI, rfl⟩ := (mem_dualSymmSimplex hd hodd hx).mp hu
    rw [hinner_gen (fun t ↦ (sphericalGegenbauerPoly ℝ (2 * r + 1) 2).eval t) I hI]
    simp only [eval_sphericalGegenbauerPoly_two hd']
    have hsum2 : ∑ k ∈ Finset.range (ℓ + 1), (k : ℝ) ^ 2 * (ℓ.choose k : ℝ) ^ 2 =
        (ℓ : ℝ) ^ 2 * ((2 * r).choose r : ℝ) := by
      have h := sum_mul_sq_choose_sq_eq (ℓ := ℓ) (by omega)
      rw [show ℓ - 1 = r by omega] at h
      exact_mod_cast h
    have hrel : (2 : ℝ) * (2 * (r : ℝ) + 1) * ((2 * r).choose r : ℝ) =
        (ℓ : ℝ) * ((2 * ℓ).choose ℓ : ℝ) := by exact_mod_cast two_mul_central_binom_rel r
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2r_ne : ((2 * r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2r1_ne : ((2 * r : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hsplit : ∑ k ∈ Finset.range (ℓ + 1),
        (ℓ.choose k : ℝ) ^ 2 *
          ((((2 * r : ℕ) : ℝ) + 1) / ((2 * r : ℕ) : ℝ) * (2 * (k : ℝ) / (ℓ : ℝ) - 1) ^ 2 -
            1 / ((2 * r : ℕ) : ℝ)) =
        ((((2 * r : ℕ) : ℝ) + 1) / ((2 * r : ℕ) : ℝ)) *
          ((4 / (ℓ : ℝ) ^ 2) *
              (∑ k ∈ Finset.range (ℓ + 1), (k : ℝ) ^ 2 * (ℓ.choose k : ℝ) ^ 2) -
            (4 / (ℓ : ℝ)) *
              (∑ k ∈ Finset.range (ℓ + 1), (k : ℝ) * (ℓ.choose k : ℝ) ^ 2) +
            (((2 * r : ℕ) : ℝ) / (((2 * r : ℕ) : ℝ) + 1)) *
              (∑ k ∈ Finset.range (ℓ + 1), (ℓ.choose k : ℝ) ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hℓ_ne, h2r_ne, h2r1_ne]; ring
    rw [hsplit, hsum2, hsum_k, hsum0]
    have hℓ_cast : (ℓ : ℝ) = (r : ℝ) + 1 := by exact_mod_cast rfl
    field_simp [hℓ_ne, h2r_ne, h2r1_ne]
    push_cast at hrel ⊢
    nlinarith [hrel, hℓ_cast]
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd (k := 3) ⟨1, rfl⟩
      (antipodalConfig_dualSymmSimplex hd hodd hx)

/-! ### 5. Lemma 8.4 ($\mathcal{D}_2(\overline{\omega}_{\kappa(d)}) = \overline{\omega}_{2d+2}$
and $2$-Stiffness of $\overline{\omega}_{\kappa(d)}$) -/

private lemma symmSimplex_subset_dualConfig_dualSymmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    (symmSimplex hx : Set (EuclideanSphere d)) ⊆ dualConfig 2 (dualSymmSimplex hd hodd hx) := by
  intro w hw
  rw [mem_dualConfig]
  refine (Finset.card_le_card
    (t := {-1 / Real.sqrt (d : ℝ), 1 / Real.sqrt (d : ℝ)}) fun t ht ↦ ?_).trans Finset.card_le_two
  obtain ⟨u, hu, rfl⟩ := mem_dotProductSet.mp ht
  rw [real_inner_comm]
  exact inner_dualSymmSimplex_symmSimplex_mem hd hodd hx hu hw

/-- **Lemma 8.4 (stiffness)**: for every odd $d \ge 3$, $\overline{\omega}_{\kappa(d)}$ is
$2$-stiff. -/
theorem isStiffConfig_dualSymmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    IsStiffConfig 2 (dualSymmSimplex hd hodd hx) := by
  rw [isStiffConfig_iff]
  exact ⟨by omega, isSphericalDesignSet_dualSymmSimplex hd hodd hx,
    ⟨simplexPoint hx 0, symmSimplex_subset_dualConfig_dualSymmSimplex hd hodd hx
      ((mem_symmSimplex hx).mpr (Or.inl ⟨0, rfl⟩))⟩⟩

/-- Explicit barycentric coordinates for any vector $z \in \mathbb{R}^d$ with respect to the
vertices of a regular spherical $d$-simplex. -/
private lemma exists_barycentric_coords_simplex {d : ℕ} (hd : 1 ≤ d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∃ α : Fin (d + 1) → ℝ, (∑ i, α i = 1) ∧ z = ∑ i, α i • x i := by
  let α : Fin (d + 1) → ℝ := fun i ↦ ((d : ℝ) * ⟪z, x i⟫_ℝ + 1) / ((d : ℝ) + 1)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hsum_α : ∑ i : Fin (d + 1), α i = 1 := by
    have hrew : ∑ i : Fin (d + 1), α i =
        ((d : ℝ) * (∑ i : Fin (d + 1), ⟪z, x i⟫_ℝ) + ((d + 1 : ℕ) : ℝ)) / ((d : ℝ) + 1) := by
      simp only [α, ← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hrew, ← inner_sum, simplex_sum_eq_zero hd hx, inner_zero_right, mul_zero, zero_add]
    push_cast; exact div_self hd1_ne
  refine ⟨α, hsum_α, ?_⟩
  have hinner_eq : ∀ k : Fin (d + 1), ⟪z - ∑ i, α i • x i, x k⟫_ℝ = 0 := fun k ↦ by
    rw [inner_sub_left, sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      real_inner_smul_left, simplex_inner_self hx k, mul_one]
    have herase : ∑ i ∈ Finset.univ.erase k, ⟪α i • x i, x k⟫_ℝ = (-1 / (d : ℝ)) * (1 - α k) := by
      rw [Finset.sum_congr rfl fun i hi ↦ by
            rw [real_inner_smul_left, simplex_inner_of_ne hx (Finset.mem_erase.mp hi).1, mul_comm],
        ← Finset.mul_sum]
      congr 1
      linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1))) α (Finset.mem_univ k)]
    rw [herase]; dsimp only [α]; field_simp [hd_ne, hd1_ne]; ring
  have horth : z - ∑ i, α i • x i ∈ (Submodule.span ℝ (Set.range x))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨k, rfl⟩ := h; rw [real_inner_comm]; exact hinner_eq k
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul _ _ _ ha => rw [real_inner_smul_left, ha, mul_zero]
  rw [simplex_span_eq_top hd hx, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
  exact sub_eq_zero.mp horth

/-- **Lemma 8.4**: for every odd $d \ge 3$,
$\mathcal{D}_2(\overline{\omega}_{\kappa(d)}) = \overline{\omega}_{2d+2}$. -/
theorem dualConfig_dualSymmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x) :
    dualConfig 2 (dualSymmSimplex hd hodd hx) = (symmSimplex hx : Set (EuclideanSphere d)) := by
  classical
  refine Set.Subset.antisymm ?_ (symmSimplex_subset_dualConfig_dualSymmSimplex hd hodd hx)
  rcases d with _ | d'
  · omega
  intro z hz
  have hstiff := isStiffConfig_dualSymmSimplex hd hodd hx
  have hdot := dotProductSet_eq_of_isStiffConfig_two (by omega : 1 ≤ d') hstiff hz
  obtain ⟨α, hα_sum, hz_eq⟩ := exists_barycentric_coords_simplex (by omega) hx
    (z : EuclideanSpace ℝ (Fin (d' + 1)))
  have hsqrt_ne : Real.sqrt ((d' : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  -- Step 1: ∑_{i ∈ I} α_i ∈ {0, 1} for every (d + 1)/2-subset I
  have hsub_01 : ∀ (I : Finset (Fin (d' + 2))), I.card = (d' + 2) / 2 →
      ∑ i ∈ I, α i = 1 ∨ ∑ i ∈ I, α i = 0 := fun I hI ↦ by
    have hmem : ⟪(z : EuclideanSpace ℝ (Fin (d' + 1))),
        (dualSymmSimplexPoint hd hodd hx I hI : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ ∈
        dotProductSet z (dualSymmSimplex hd hodd hx) :=
      mem_dotProductSet.mpr ⟨dualSymmSimplexPoint hd hodd hx I hI,
        (mem_dualSymmSimplex hd hodd hx).mpr ⟨I, hI, rfl⟩, rfl⟩
    rw [hdot, Finset.mem_insert, Finset.mem_singleton] at hmem
    have hθ : ⟪(z : EuclideanSpace ℝ (Fin (d' + 1))),
        (dualSymmSimplexPoint hd hodd hx I hI : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ =
        (1 / Real.sqrt ((d' : ℝ) + 1)) * (∑ j ∈ I, α j - ∑ j ∈ Iᶜ, α j) := by
      rw [real_inner_comm, hz_eq, inner_sum]
      change ∑ j : Fin (d' + 2), ⟪dualSymmSimplexVec x I, α j • x j⟫_ℝ = _
      rw [← Finset.sum_add_sum_compl I]
      have h1 : ∑ j ∈ I, ⟪dualSymmSimplexVec x I, α j • x j⟫_ℝ =
          (∑ j ∈ I, α j) * (1 / Real.sqrt ((d' : ℝ) + 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [real_inner_smul_right, inner_dualSymmSimplexVec_of_mem hd hodd hx hI hj]
        push_cast; rfl
      have h2 : ∑ j ∈ Iᶜ, ⟪dualSymmSimplexVec x I, α j • x j⟫_ℝ =
          (∑ j ∈ Iᶜ, α j) * (-1 / Real.sqrt ((d' : ℝ) + 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [real_inner_smul_right,
          inner_dualSymmSimplexVec_of_notMem hd hodd hx hI (Finset.mem_compl.mp hj)]
        push_cast; rfl
      rw [h1, h2]; ring
    rw [hθ] at hmem
    have hadd : ∑ j ∈ I, α j + ∑ j ∈ Iᶜ, α j = 1 := by rw [Finset.sum_add_sum_compl, hα_sum]
    rcases hmem with hneg | hpos
    · right; have : ∑ j ∈ I, α j - ∑ j ∈ Iᶜ, α j = -1 := by field_simp [hsqrt_ne] at hneg; linarith
      linarith
    · left; have : ∑ j ∈ I, α j - ∑ j ∈ Iᶜ, α j = 1 := by field_simp [hsqrt_ne] at hpos; linarith
      linarith
  -- Step 2: ∑ α_i^2 = 1 from ‖z‖^2 = 1
  have hα_sq : ∑ i : Fin (d' + 2), α i ^ 2 = 1 := by
    have hnorm : ⟪(z : EuclideanSpace ℝ (Fin (d' + 1))),
        (z : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.2, one_pow]
    conv_lhs at hnorm => rw [hz_eq]
    rw [sum_inner] at hnorm
    have hrow : ∀ i : Fin (d' + 2),
        ⟪α i • x i, ∑ j : Fin (d' + 2), α j • x j⟫_ℝ =
          (1 + 1 / ((d' : ℝ) + 1)) * α i ^ 2 - (1 / ((d' : ℝ) + 1)) * α i := fun i ↦ by
      rw [real_inner_smul_left, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        real_inner_smul_right, simplex_inner_self hx i, mul_one]
      have herase : ∑ j ∈ Finset.univ.erase i, ⟪x i, α j • x j⟫_ℝ =
          (-1 / ((d' : ℝ) + 1)) * (1 - α i) := by
        have hcongr : ∑ j ∈ Finset.univ.erase i, ⟪x i, α j • x j⟫_ℝ =
            ∑ j ∈ Finset.univ.erase i, (-1 / ((d' : ℝ) + 1)) * α j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [real_inner_smul_right, simplex_inner_of_ne hx (Finset.mem_erase.mp hj).1.symm]
          push_cast; ring
        rw [hcongr, ← Finset.mul_sum]
        congr 1
        linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin (d' + 2))) α (Finset.mem_univ i)]
      rw [herase]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hα_sum, mul_one] at hnorm
    have hfac : (1 + 1 / ((d' : ℝ) + 1)) * (∑ i : Fin (d' + 2), α i ^ 2 - 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (by positivity))
  -- Step 3: pairwise differences α_j - α_k ∈ {-1, 0, 1}
  have hdiff_set : ∀ j k : Fin (d' + 2), j ≠ k →
      α j - α k = 1 ∨ α j - α k = -1 ∨ α j - α k = 0 := fun j k hjk ↦ by
    have hcard_rem : ((Finset.univ.erase j).erase k).card = d' := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ.erase j).erase k) (show (d' + 2) / 2 - 1 ≤ _ by omega)
    have hjA : j ∉ A := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hA_sub h)).2).1 rfl
    have hkA : k ∉ A := fun h ↦ (Finset.mem_erase.mp (hA_sub h)).1 rfl
    have hvalJ := hsub_01 (insert k A) (by rw [Finset.card_insert_of_notMem hkA, hA_card]; omega)
    have hvalJ1 := hsub_01 (insert j A) (by rw [Finset.card_insert_of_notMem hjA, hA_card]; omega)
    have heq : α j - α k = ∑ i ∈ insert j A, α i - ∑ i ∈ insert k A, α i := by
      rw [Finset.sum_insert hjA, Finset.sum_insert hkA]; ring
    rcases hvalJ1 with h1 | h1 <;> rcases hvalJ with h2 | h2 <;> rw [heq, h1, h2]
    · exact Or.inr (Or.inr (by norm_num))
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inr (Or.inr (by norm_num))
  -- Step 4: α_i ∈ {a, a - 1} where a = max_i α_i
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d' + 2))) α
    Finset.univ_nonempty
  set a : ℝ := α m
  have hval_a : ∀ i : Fin (d' + 2), α i = a ∨ α i = a - 1 := fun i ↦ by
    by_cases him : i = m
    · exact Or.inl (him ▸ rfl)
    · have hle : α i ≤ a := hm_max i (Finset.mem_univ i)
      rcases hdiff_set m i (Ne.symm him) with h1 | h1 | h1
      · exact Or.inr (by linarith)
      · linarith
      · exact Or.inl (by linarith)
  set S : Finset (Fin (d' + 2)) := Finset.univ.filter fun i ↦ α i = a
  set n : ℕ := S.card
  have hSc_val : ∀ i ∈ Sᶜ, α i = a - 1 := fun i hi ↦
    (hval_a i).resolve_left fun h ↦
      (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  -- Step 5: solve n a + (d + 1 - n)(a - 1) = 1 and n a^2 + (d + 1 - n)(a - 1)^2 = 1
  have heq1 : (n : ℝ) * a + (Sᶜ.card : ℝ) * (a - 1) = 1 := by
    have h1 : ∑ i ∈ S, α i = (n : ℝ) * a := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        nsmul_eq_mul]
    have h2 : ∑ i ∈ Sᶜ, α i = (Sᶜ.card : ℝ) * (a - 1) := by
      rw [Finset.sum_congr rfl hSc_val, Finset.sum_const, nsmul_eq_mul]
    rw [← h1, ← h2, Finset.sum_add_sum_compl, hα_sum]
  have heq2 : (n : ℝ) * a ^ 2 + (Sᶜ.card : ℝ) * (a - 1) ^ 2 = 1 := by
    have h1 : ∑ i ∈ S, α i ^ 2 = (n : ℝ) * a ^ 2 := by
      have hc : ∀ i ∈ S, α i ^ 2 = a ^ 2 := fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Sᶜ, α i ^ 2 = (Sᶜ.card : ℝ) * (a - 1) ^ 2 := by
      have hc : ∀ i ∈ Sᶜ, α i ^ 2 = (a - 1) ^ 2 := fun i hi ↦ by rw [hSc_val i hi]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    rw [← h1, ← h2, Finset.sum_add_sum_compl, hα_sq]
  have hfactor : ((Sᶜ.card : ℝ) - 1) * (1 - a) = 0 := by nlinarith [heq1, heq2]
  change z ∈ symmSimplex hx
  rcases mul_eq_zero.mp hfactor with hSc1 | ha1
  · -- Case 2: Sᶜ.card = 1, n = d, giving z = -x_{ℓ₀}
    have hSc_one : Sᶜ.card = 1 := by
      have : (Sᶜ.card : ℝ) = 1 := sub_eq_zero.mp hSc1
      exact_mod_cast this
    obtain ⟨ℓ₀, hℓ₀⟩ := Finset.card_eq_one.mp hSc_one
    have hz_neg : (z : EuclideanSpace ℝ (Fin (d' + 1))) = -x ℓ₀ := by
      rw [hz_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ₀)]
      have hα_ℓ₀ : α ℓ₀ = a - 1 := hSc_val ℓ₀ (by rw [hℓ₀]; exact Finset.mem_singleton_self ℓ₀)
      have hα_ne : ∀ i ∈ Finset.univ.erase ℓ₀, α i = a := fun i hi ↦ by
        have hnot : i ∉ Sᶜ := by rw [hℓ₀, Finset.mem_singleton]; exact (Finset.mem_erase.mp hi).1
        rw [Finset.mem_compl, not_not] at hnot
        exact (Finset.mem_filter.mp hnot).2
      have hsum_x : ∑ i ∈ Finset.univ.erase ℓ₀, x i = -x ℓ₀ := by
        have h := Finset.add_sum_erase (Finset.univ : Finset (Fin (d' + 2))) x (Finset.mem_univ ℓ₀)
        rw [simplex_sum_eq_zero (by omega) hx] at h
        exact eq_neg_of_add_eq_zero_right h
      rw [hα_ℓ₀, Finset.sum_congr rfl fun i hi ↦ by rw [hα_ne i hi], ← Finset.smul_sum, hsum_x,
        smul_neg, sub_smul, one_smul]
      abel
    exact (mem_symmSimplex hx).mpr
      (Or.inr ⟨ℓ₀, Subtype.ext (by rw [coe_antipodalPoint, coe_simplexPoint, hz_neg])⟩)
  · -- Case 1: a = 1, n = 1, giving z = x_m
    have ha_eq : a = 1 := by linarith
    have hn_one : n = 1 := by
      rw [ha_eq, sub_self, mul_zero, add_zero, mul_one] at heq1
      exact_mod_cast heq1
    have hS_eq : S = {m} := by
      have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, rfl⟩
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hn_one
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmS, fun i hi ↦ by
        rw [hj, Finset.mem_singleton] at hi hmS; exact hi.trans hmS.symm⟩
    have hz_pos : (z : EuclideanSpace ℝ (Fin (d' + 1))) = x m := by
      rw [hz_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      have herase : ∑ i ∈ Finset.univ.erase m, α i • x i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hiSc : i ∈ Sᶜ := by
            rw [Finset.mem_compl, hS_eq, Finset.mem_singleton]
            exact (Finset.mem_erase.mp hi).1
          rw [hSc_val i hiSc, ha_eq, sub_self, zero_smul]
      rw [show α m = 1 from ha_eq, one_smul, herase, add_zero]
    exact (mem_symmSimplex hx).mpr (Or.inl ⟨m, Subtype.ext hz_pos.symm⟩)

/-! ### 6. Theorem 8.5 (Universal Minima for $\overline{\omega}_{2d+2}$ and
$\overline{\omega}_{\kappa(d)}$) -/

/-- **Theorem 8.5(i) (existence of minima on $\overline{\omega}_{\kappa(d)}$)**: for odd $d \ge 3$
and every potential function $f$ differentiable up to order $1$ on $(0, 4)$ with convex $f''$ on
$(0, 4)$, $p_f(\cdot, \overline{\omega}_{2d+2})$ attains its absolute minimum over $S^{d-1}$ at
every point of $\overline{\omega}_{\kappa(d)}$. -/
theorem sphericalPotential_le_symmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 2 (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere d} (hy : y ∈ dualSymmSimplex hd hodd hx) (z : EuclideanSphere d) :
    sphericalPotential f (symmSimplex hx) y ≤ sphericalPotential f (symmSimplex hx) z := by
  rcases d with _ | d'
  · omega
  exact sphericalPotential_le_of_isStiffConfig (d := d') (m := 2) (by omega) hf hf_diff hf_conv
    (isStiffConfig_symmSimplex_of_odd hd hodd hx)
    ((dualConfig_symmSimplex_of_odd hd hodd hx).symm ▸ hy) z

/-- **Theorem 8.5(i) (strict uniqueness)**: for odd $d \ge 3$, when $f''$ is strictly convex on
$(0, 4)$, a point $z \in S^{d-1}$ attains `minPotential f (symmSimplex hx)` iff
$z \in \overline{\omega}_{\kappa(d)}$. -/
theorem eq_minPotential_iff_mem_dualSymmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 2 (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere d) :
    sphericalPotential f (symmSimplex hx) z = minPotential f (symmSimplex hx) ↔
      z ∈ dualSymmSimplex hd hodd hx := by
  rcases d with _ | d'
  · omega
  simpa [dualConfig_symmSimplex_of_odd hd hodd hx] using
    eq_minPotential_iff_mem_dualConfig_of_isStiffConfig (d := d') (m := 2) (by omega) hf hf_diff
      hf_sconv (isStiffConfig_symmSimplex_of_odd hd hodd hx) z

/-- **Theorem 8.5(i) (universal minima)**: for odd $d \ge 3$, every point of
$\overline{\omega}_{\kappa(d)}$ is a universal minimum of $\overline{\omega}_{2d+2}$ on
$S^{d-1}$. -/
theorem isUniversalMinimum_symmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    {y : EuclideanSphere d} (hy : y ∈ dualSymmSimplex hd hodd hx) :
    IsUniversalMinimum (symmSimplex hx) y := by
  rcases d with _ | d'
  · omega
  exact isUniversalMinimum_of_isStiffConfig (d := d') (m := 2) (by omega)
    (isStiffConfig_symmSimplex_of_odd hd hodd hx)
    ((dualConfig_symmSimplex_of_odd hd hodd hx).symm ▸ hy)

/-- **Theorem 8.5(ii) (existence of minima on $\overline{\omega}_{2d+2}$)**: for odd $d \ge 3$ and
every potential function $f$ differentiable up to order $1$ on $(0, 4)$ with convex $f''$ on
$(0, 4)$, $p_f(\cdot, \overline{\omega}_{\kappa(d)})$ attains its absolute minimum over $S^{d-1}$
at every point of $\overline{\omega}_{2d+2}$. -/
theorem sphericalPotential_le_dualSymmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 2 (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere d} (hy : y ∈ symmSimplex hx) (z : EuclideanSphere d) :
    sphericalPotential f (dualSymmSimplex hd hodd hx) y ≤
      sphericalPotential f (dualSymmSimplex hd hodd hx) z := by
  rcases d with _ | d'
  · omega
  exact sphericalPotential_le_of_isStiffConfig (d := d') (m := 2) (by omega) hf hf_diff hf_conv
    (isStiffConfig_dualSymmSimplex hd hodd hx)
    ((dualConfig_dualSymmSimplex hd hodd hx).symm ▸ hy) z

/-- **Theorem 8.5(ii) (strict uniqueness)**: for odd $d \ge 3$, when $f''$ is strictly convex on
$(0, 4)$, a point $z \in S^{d-1}$ attains `minPotential f (dualSymmSimplex hd hodd hx)` iff
$z \in \overline{\omega}_{2d+2}$. -/
theorem eq_minPotential_iff_mem_symmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 2 (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere d) :
    sphericalPotential f (dualSymmSimplex hd hodd hx) z =
        minPotential f (dualSymmSimplex hd hodd hx) ↔
      z ∈ symmSimplex hx := by
  rcases d with _ | d'
  · omega
  simpa [dualConfig_dualSymmSimplex hd hodd hx] using
    eq_minPotential_iff_mem_dualConfig_of_isStiffConfig (d := d') (m := 2) (by omega) hf hf_diff
      hf_sconv (isStiffConfig_dualSymmSimplex hd hodd hx) z

/-- **Theorem 8.5(ii) (universal minima)**: for odd $d \ge 3$, every point of
$\overline{\omega}_{2d+2}$ is a universal minimum of $\overline{\omega}_{\kappa(d)}$ on
$S^{d-1}$. -/
theorem isUniversalMinimum_dualSymmSimplex {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hx : IsRegularSphericalSimplex x)
    {y : EuclideanSphere d} (hy : y ∈ symmSimplex hx) :
    IsUniversalMinimum (dualSymmSimplex hd hodd hx) y := by
  rcases d with _ | d'
  · omega
  exact isUniversalMinimum_of_isStiffConfig (d := d') (m := 2) (by omega)
    (isStiffConfig_dualSymmSimplex hd hodd hx)
    ((dualConfig_dualSymmSimplex hd hodd hx).symm ▸ hy)

end Papers.arxiv_2212_04594

end
