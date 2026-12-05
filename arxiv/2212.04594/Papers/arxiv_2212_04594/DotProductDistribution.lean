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

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2212_04594.DesignGegenbauer

/-!
# Dot-Product Distributions of Stiff and Sharp Spherical Designs

Formalization of the dot-product distribution and structural exclusion results from Sergiy
Borodachov, *Absolute Minima of Potentials of a Certain Class of Spherical Designs*
(`arXiv:2212.04594`):

1. **Frequency counting and positivity exclusion**: `dotProductFreq`, fiberwise sum identities, and
   the polynomial-method obstruction ruling out nonnegative nonzero polynomials of degree at most
   design strength that vanish on `dotProductSet z ω`.
2. **Exact dot-product counts and boundary exclusion (Remark 4.2, Lemma 6.2)**: every point in
   $\mathcal{D}_m(\omega)$ for an $m$-stiff configuration forms exactly $m$ distinct dot products
   strictly inside $(-1, 1)$ (in particular, $\omega \cup (-\omega)$ is disjoint from
   $\mathcal{D}_m(\omega)$); every strongly $m$-sharp configuration has no antipodal pair and
   satisfies $\mathcal{D}_m(\omega) = \emptyset$.
3. **Gauss–Gegenbauer and Gauss–Jacobi dot-product distributions (Remark 2.1, Remark 2.2,
   Proposition 7.2)**: for $m$-stiff $\omega$, $D(z, \omega)$ consists of the $m$ zeros of
   $P_m^{(d)}$ with universal frequencies $a_0(\varphi_j) |\omega|$ (explicitly
   $\{\pm 1/\sqrt{d+1}\}$ for $m = 2$ and $\{\pm\sqrt{3/(d+3)}, 0\}$ for $m = 3$); for strongly
   $m$-sharp $\omega$, the off-diagonal dot products are the $m$ zeros of $J_m^{(d/2, d/2 - 1)}$
   with universal Lagrange-basis frequencies; for $m$-sharp antipodal $\omega$, they are $-1$
   (with frequency $1$) together with the zeros of $P_{m-1}^{(d+2)}$, all with universal
   Lagrange-basis frequencies.
4. **Disjointness of stiff and strongly sharp classes (Proposition 7.3)**: no spherical
   configuration is simultaneously $k$-stiff and strongly $m$-sharp.

## Main declarations

* `Papers.arxiv_2212_04594.dotProductFreq`,
  `Papers.arxiv_2212_04594.card_dotProductSet_eq_of_mem_dualConfig`.
* `Papers.arxiv_2212_04594.dotProductSet_subset_Ioo_of_isStiffConfig`,
  `Papers.arxiv_2212_04594.no_antipodal_pair_of_isStronglySharpConfig`,
  `Papers.arxiv_2212_04594.dualConfig_eq_empty_of_isStronglySharpConfig`.
* `Papers.arxiv_2212_04594.dotProductSet_eq_gegenbauerRoots_of_isStiffConfig`,
  `Papers.arxiv_2212_04594.dotProductFreq_eq_lagrangeBasis_of_isStiffConfig`,
  `Papers.arxiv_2212_04594.dotProductSet_eq_of_isStiffConfig_two`,
  `Papers.arxiv_2212_04594.dotProductSet_eq_of_isStiffConfig_three`.
* `Papers.arxiv_2212_04594.not_isStiffConfig_and_isStronglySharpConfig`.
* `Papers.arxiv_2212_04594.offDiagDotProducts_eq_jacobiZeros_of_isStronglySharpConfig`,
  `Papers.arxiv_2212_04594.dotProductFreq_eq_of_isStronglySharpConfig`,
  `Papers.arxiv_2212_04594.offDiagDotProducts_eq_gegenbauerRoots_of_isSharpConfig_antipodal`,
  `Papers.arxiv_2212_04594.dotProductFreq_neg_one_of_antipodal`,
  `Papers.arxiv_2212_04594.dotProductFreq_eq_of_isSharpConfig_antipodal`.

## Source correspondence

* `main.tex` (`arXiv:2212.04594`):
  - Section 2 (, Remarks  and ):
    `dotProductSet_eq_gegenbauerRoots_of_isStiffConfig`,
    `dotProductFreq_eq_lagrangeBasis_of_isStiffConfig`,
    `offDiagDotProducts_eq_jacobiZeros_of_isStronglySharpConfig`,
    `dotProductFreq_eq_of_isStronglySharpConfig`,
    `offDiagDotProducts_eq_gegenbauerRoots_of_isSharpConfig_antipodal`,
    `dotProductFreq_neg_one_of_antipodal`,
    `dotProductFreq_eq_of_isSharpConfig_antipodal`.
  - Section 4 (, Remark ):
    `card_dotProductSet_eq_of_mem_dualConfig`, `mem_dualConfig_iff_card_dotProductSet_eq`.
  - Section 6 (, Lemma ):
    `dotProductSet_subset_Ioo_of_isStiffConfig`,
    `no_antipodal_pair_of_isStronglySharpConfig`,
    `dualConfig_eq_empty_of_isStronglySharpConfig`.
  - Section 7 (, Propositions  and ):
    `dotProductSet_eq_gegenbauerRoots_of_isStiffConfig`,
    `dotProductSet_eq_of_isStiffConfig_two`, `dotProductSet_eq_of_isStiffConfig_three`,
    `not_isStiffConfig_and_isStronglySharpConfig`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_04594

open Finset MeasureTheory Polynomial Set
open scoped InnerProductSpace

/-! ### 1. Dot-Product Frequencies and Polynomial-Method Obstruction -/

/-- Number of points $x \in \omega$ with inner product $\langle z, x \rangle = t$. -/
def dotProductFreq {D : ℕ} (z : EuclideanSphere D) (ω : Finset (EuclideanSphere D))
    (t : ℝ) : ℕ := by
  classical
  exact (ω.filter fun x : EuclideanSphere D ↦
    ⟪(z : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ = t).card

/-- Definitional unfolding of `dotProductFreq`. -/
theorem dotProductFreq_def {D : ℕ} (z : EuclideanSphere D) (ω : Finset (EuclideanSphere D))
    (t : ℝ) :
    dotProductFreq z ω t = by
      classical
      exact (ω.filter fun x : EuclideanSphere D ↦
        ⟪(z : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ = t).card := by rfl

/-- `dotProductFreq z ω t` is strictly positive iff `t ∈ dotProductSet z ω`. -/
theorem dotProductFreq_pos_iff {D : ℕ} {z : EuclideanSphere D}
    {ω : Finset (EuclideanSphere D)} {t : ℝ} :
    0 < dotProductFreq z ω t ↔ t ∈ dotProductSet z ω := by
  classical
  rw [dotProductFreq_def, Finset.card_pos, Finset.filter_nonempty_iff, mem_dotProductSet]

/-- Fiberwise grouping of any additive sum over `ω` by inner products with `z`. -/
theorem sum_comp_inner_eq_sum_dotProductFreq {D : ℕ} {β : Type*} [AddCommMonoid β]
    (z : EuclideanSphere D) (ω : Finset (EuclideanSphere D)) (φ : ℝ → β) :
    ∑ x ∈ ω, φ ⟪(z : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ =
      ∑ t ∈ dotProductSet z ω, dotProductFreq z ω t • φ t := by
  classical
  have hmaps : ∀ x ∈ ω,
      ⟪(z : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ ∈
        dotProductSet z ω := fun x hx ↦ mem_dotProductSet.mpr ⟨x, hx, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  calc ∑ x ∈ ω.filter (fun x : EuclideanSphere D ↦
          ⟪(z : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ = t),
          φ ⟪(z : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ
      = ∑ _x ∈ ω.filter (fun x : EuclideanSphere D ↦
          ⟪(z : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ = t), φ t := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]
    _ = dotProductFreq z ω t • φ t := by rw [Finset.sum_const, dotProductFreq_def]

/-- Real-valued fiberwise grouping of `∑ x ∈ ω, φ ⟪z, x⟫` by `dotProductFreq`. -/
theorem sum_comp_inner_real_eq_sum_dotProductFreq {D : ℕ}
    (z : EuclideanSphere D) (ω : Finset (EuclideanSphere D)) (φ : ℝ → ℝ) :
    ∑ x ∈ ω, φ ⟪(z : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ =
      ∑ t ∈ dotProductSet z ω, (dotProductFreq z ω t : ℝ) * φ t := by
  simpa [nsmul_eq_mul] using sum_comp_inner_eq_sum_dotProductFreq z ω φ

/-- The frequency of inner product `1` with `z ∈ ω` is `1`. -/
theorem dotProductFreq_self_eq_one {D : ℕ} {ω : Finset (EuclideanSphere D)}
    {z : EuclideanSphere D} (hz : z ∈ ω) : dotProductFreq z ω 1 = 1 := by
  classical
  rw [dotProductFreq_def]
  have hfilt : ω.filter (fun x : EuclideanSphere D ↦
      ⟪(z : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ = 1) = {z} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, inner_eq_one_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ hz, h.symm⟩⟩
  rw [hfilt, Finset.card_singleton]

/-- The frequency of inner product `-1` with `z` when `-z ∈ ω` is `1`. -/
theorem dotProductFreq_neg_self_eq_one {D : ℕ} {ω : Finset (EuclideanSphere D)}
    {z : EuclideanSphere D} (hz : antipodalPoint z ∈ ω) : dotProductFreq z ω (-1) = 1 := by
  classical
  rw [dotProductFreq_def]
  have hfilt : ω.filter (fun x : EuclideanSphere D ↦
      ⟪(z : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ = -1) =
      {antipodalPoint z} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, inner_eq_neg_one_iff_antipodalPoint]
    exact ⟨fun ⟨_, h⟩ ↦ by rw [h, antipodalPoint_antipodalPoint],
      fun h ↦ ⟨h ▸ hz, by rw [h, antipodalPoint_antipodalPoint]⟩⟩
  rw [hfilt, Finset.card_singleton]

private lemma false_of_nonneg_poly_vanishing_on_dotProductSet {d M : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsSphericalDesignSet M ω)
    (z : EuclideanSphere (d + 1)) {p : ℝ[X]} (hp_ne : p ≠ 0) (hp_deg : p.natDegree ≤ M)
    (hp_nonneg : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ p.eval t)
    (hp_zero : ∀ t ∈ dotProductSet z ω, p.eval t = 0) : False := by
  have hconst := (isSphericalDesignSet_iff_innerPotential_eq_const hd hω.nonempty).mp hω
    p hp_deg z
  have hsum0 : ∑ x ∈ ω, p.eval
      ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun x hx ↦ hp_zero _ (mem_dotProductSet.mpr ⟨x, hx, rfl⟩)
  rw [hsum0] at hconst
  have hcard_ne : (ω.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hω.card_pos.ne'
  have ha0 : zerothGegenbauerCoeff d p = 0 :=
    (mul_eq_zero.mp hconst.symm).resolve_right hcard_ne
  have hfin : (p.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  have hinf : (Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨t₀, ht₀_oo, ht₀_not⟩ := (hinf.sdiff hfin).nonempty
  have hp_t₀_ne : p.eval t₀ ≠ 0 := fun h0 ↦
    ht₀_not (Multiset.mem_toFinset.mpr ((mem_roots hp_ne).mpr h0))
  have hp_t₀_pos : 0 < p.eval t₀ :=
    lt_of_le_of_ne (hp_nonneg t₀ (Ioo_subset_Icc_self ht₀_oo)) hp_t₀_ne.symm
  have hpos := zerothGegenbauerCoeff_pos_of_nonneg hd hp_nonneg ht₀_oo hp_t₀_pos
  linarith

private lemma prod_sq_sub_ne_zero (S : Finset ℝ) :
    (∏ t ∈ S, (X - C t) ^ 2 : ℝ[X]) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun t _ ↦ pow_ne_zero 2 (X_sub_C_ne_zero t)

private lemma natDegree_prod_sq_sub_le (S : Finset ℝ) :
    (∏ t ∈ S, (X - C t) ^ 2 : ℝ[X]).natDegree ≤ 2 * S.card := by
  refine (natDegree_prod_le S _).trans ?_
  calc ∑ t ∈ S, ((X - C t) ^ 2 : ℝ[X]).natDegree
      ≤ ∑ _t ∈ S, 2 := Finset.sum_le_sum fun t _ ↦ by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    _ = 2 * S.card := by simp [mul_comm]

private lemma eval_prod_sq_sub_nonneg (S : Finset ℝ) (u : ℝ) :
    0 ≤ (∏ t ∈ S, (X - C t) ^ 2 : ℝ[X]).eval u := by
  rw [eval_prod]
  exact Finset.prod_nonneg fun t _ ↦ by simp [sq_nonneg]

private lemma eval_prod_sq_sub_eq_zero {S : Finset ℝ} {u : ℝ} (hu : u ∈ S) :
    (∏ t ∈ S, (X - C t) ^ 2 : ℝ[X]).eval u = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero hu (by simp)

/-! ### 2. Remark 4.2 and Lemma 6.2 (Exact Dot-Product Counts & Boundary Exclusion) -/

/-- Every point on $S^d$ ($d \ge 1$) forms at least $m$ distinct dot products with any spherical
$(2m - 1)$-design. -/
theorem card_dotProductSet_ge_of_design {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsSphericalDesignSet (2 * m - 1) ω)
    (z : EuclideanSphere (d + 1)) : m ≤ (dotProductSet z ω).card := by
  by_contra hlt
  push Not at hlt
  let S := dotProductSet z ω
  let p : ℝ[X] := ∏ t ∈ S, (X - C t) ^ 2
  have hS_lt : S.card < m := hlt
  have hdeg : p.natDegree ≤ 2 * m - 1 :=
    (natDegree_prod_sq_sub_le S).trans (by omega)
  exact false_of_nonneg_poly_vanishing_on_dotProductSet hd hω z (prod_sq_sub_ne_zero S) hdeg
    (fun u _ ↦ eval_prod_sq_sub_nonneg S u) (fun u hu ↦ eval_prod_sq_sub_eq_zero hu)

/-- **Remark 4.2**: every point in $\mathcal{D}_m(\omega)$ for an $m$-stiff configuration $\omega$
on $S^d$ ($d \ge 1$) forms **exactly** $m$ distinct dot products with $\omega$. -/
theorem card_dotProductSet_eq_of_mem_dualConfig {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig m ω)
    {z : EuclideanSphere (d + 1)} (hz : z ∈ dualConfig m ω) :
    (dotProductSet z ω).card = m :=
  le_antisymm (mem_dualConfig.mp hz)
    (card_dotProductSet_ge_of_design hd hω.isSphericalDesignSet z)

/-- For an $m$-stiff configuration $\omega$ on $S^d$ ($d \ge 1$), membership in
$\mathcal{D}_m(\omega)$ is equivalent to forming exactly $m$ distinct dot products with $\omega$. -/
theorem mem_dualConfig_iff_card_dotProductSet_eq {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig m ω)
    (z : EuclideanSphere (d + 1)) :
    z ∈ dualConfig m ω ↔ (dotProductSet z ω).card = m :=
  ⟨card_dotProductSet_eq_of_mem_dualConfig hd hω, fun h ↦ mem_dualConfig.mpr h.le⟩

/-- **Lemma 6.2 (Part 1)**: no point in $\mathcal{D}_m(\omega)$ for an $m$-stiff configuration
$\omega \subset S^d$ ($d, m \ge 1$) forms dot product $1$ or $-1$ with any point of $\omega$;
equivalently, every $t \in D(z, \omega)$ lies strictly in $(-1, 1)$. -/
theorem dotProductSet_subset_Ioo_of_isStiffConfig {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig m ω)
    {z : EuclideanSphere (d + 1)} (hz : z ∈ dualConfig m ω) :
    ∀ t ∈ dotProductSet z ω, t ∈ Ioo (-1 : ℝ) 1 := by
  classical
  have hcard : (dotProductSet z ω).card = m := card_dotProductSet_eq_of_mem_dualConfig hd hω hz
  have h1_not : (1 : ℝ) ∉ dotProductSet z ω := by
    intro h1
    let S' := (dotProductSet z ω).erase 1
    have hS'_card : S'.card = m - 1 := by rw [Finset.card_erase_of_mem h1, hcard]
    let p : ℝ[X] := (1 - X) * ∏ t ∈ S', (X - C t) ^ 2
    have h1X_ne : (1 - X : ℝ[X]) ≠ 0 := by
      intro h0
      have := congrArg (eval (0 : ℝ)) h0
      simp at this
    have hp_ne : p ≠ 0 := mul_ne_zero h1X_ne (prod_sq_sub_ne_zero S')
    have h1X_deg : (1 - X : ℝ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      simp
    have hp_deg : p.natDegree ≤ 2 * m - 1 := by
      have hle : p.natDegree ≤ 1 + 2 * S'.card :=
        (natDegree_mul_le (p := 1 - X) (q := ∏ t ∈ S', (X - C t) ^ 2)).trans
          (Nat.add_le_add h1X_deg (natDegree_prod_sq_sub_le S'))
      have hm1 := hω.one_le
      omega
    have hp_nonneg : ∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ p.eval u := fun u hu ↦ by
      rw [eval_mul, eval_sub, eval_one, eval_X]
      exact mul_nonneg (by linarith [hu.2]) (eval_prod_sq_sub_nonneg S' u)
    have hp_zero : ∀ u ∈ dotProductSet z ω, p.eval u = 0 := fun u hu ↦ by
      rw [eval_mul]
      by_cases hu1 : u = 1
      · subst hu1; simp
      · rw [eval_prod_sq_sub_eq_zero (Finset.mem_erase.mpr ⟨hu1, hu⟩), mul_zero]
    exact false_of_nonneg_poly_vanishing_on_dotProductSet hd hω.isSphericalDesignSet z
      hp_ne hp_deg hp_nonneg hp_zero
  have hm1_not : (-1 : ℝ) ∉ dotProductSet z ω := by
    intro hm1
    let S' := (dotProductSet z ω).erase (-1)
    have hS'_card : S'.card = m - 1 := by rw [Finset.card_erase_of_mem hm1, hcard]
    let p : ℝ[X] := (X + 1) * ∏ t ∈ S', (X - C t) ^ 2
    have hX1_ne : (X + 1 : ℝ[X]) ≠ 0 := by
      intro h0
      have := congrArg (eval (0 : ℝ)) h0
      simp at this
    have hp_ne : p ≠ 0 := mul_ne_zero hX1_ne (prod_sq_sub_ne_zero S')
    have hX1_deg : (X + 1 : ℝ[X]).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans ?_
      simp
    have hp_deg : p.natDegree ≤ 2 * m - 1 := by
      have hle : p.natDegree ≤ 1 + 2 * S'.card :=
        (natDegree_mul_le (p := X + 1) (q := ∏ t ∈ S', (X - C t) ^ 2)).trans
          (Nat.add_le_add hX1_deg (natDegree_prod_sq_sub_le S'))
      have hm1 := hω.one_le
      omega
    have hp_nonneg : ∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ p.eval u := fun u hu ↦ by
      rw [eval_mul, eval_add, eval_X, eval_one]
      exact mul_nonneg (by linarith [hu.1]) (eval_prod_sq_sub_nonneg S' u)
    have hp_zero : ∀ u ∈ dotProductSet z ω, p.eval u = 0 := fun u hu ↦ by
      rw [eval_mul]
      by_cases hum1 : u = -1
      · subst hum1; simp
      · rw [eval_prod_sq_sub_eq_zero (Finset.mem_erase.mpr ⟨hum1, hu⟩), mul_zero]
    exact false_of_nonneg_poly_vanishing_on_dotProductSet hd hω.isSphericalDesignSet z
      hp_ne hp_deg hp_nonneg hp_zero
  intro t ht
  obtain ⟨x, _, rfl⟩ := mem_dotProductSet.mp ht
  have hIcc := inner_mem_Icc z x
  exact ⟨lt_of_le_of_ne hIcc.1 fun h ↦ hm1_not (h ▸ ht),
    lt_of_le_of_ne hIcc.2 fun h ↦ h1_not (h ▸ ht)⟩

/-- No point of an $m$-stiff configuration $\omega \subset S^d$ lies in $\mathcal{D}_m(\omega)$. -/
theorem not_mem_dualConfig_of_mem_of_isStiffConfig {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig m ω)
    {x : EuclideanSphere (d + 1)} (hx : x ∈ ω) : x ∉ dualConfig m ω := fun hdual ↦ by
  have h1 : (1 : ℝ) ∈ dotProductSet x ω :=
    mem_dotProductSet.mpr ⟨x, hx, (inner_eq_one_iff x x).mpr rfl⟩
  exact (dotProductSet_subset_Ioo_of_isStiffConfig hd hω hdual 1 h1).2.ne rfl

/-- No point of $-\omega$ for an $m$-stiff configuration $\omega \subset S^d$ lies in
$\mathcal{D}_m(\omega)$. -/
theorem not_mem_dualConfig_of_mem_antipodal_of_isStiffConfig {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig m ω)
    {x : EuclideanSphere (d + 1)} (hx : x ∈ antipodalConfig ω) : x ∉ dualConfig m ω :=
  fun hdual ↦ by
    have hm1 : (-1 : ℝ) ∈ dotProductSet x ω :=
      mem_dotProductSet.mpr ⟨antipodalPoint x, mem_antipodalConfig.mp hx,
        (inner_eq_neg_one_iff_antipodalPoint x (antipodalPoint x)).mpr
          (antipodalPoint_antipodalPoint x).symm⟩
    exact (dotProductSet_subset_Ioo_of_isStiffConfig hd hω hdual (-1) hm1).1.ne' rfl

/-- **Lemma 6.2 (Part 2)**: a strongly $m$-sharp configuration on $S^d$ ($d, m \ge 1$) contains
no antipodal pair. -/
theorem no_antipodal_pair_of_isStronglySharpConfig {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig m ω) :
    ∀ x ∈ ω, ∀ y ∈ ω, x ≠ antipodalPoint y := by
  classical
  intro x hx y hy hxy
  have hm1_mem : (-1 : ℝ) ∈ offDiagDotProducts ω := by
    refine mem_offDiagDotProducts.mpr ⟨x, hx, y, hy, ?_,
      (inner_eq_neg_one_iff_antipodalPoint x y).mpr hxy⟩
    intro heq
    have h1 := (inner_eq_one_iff x y).mpr heq
    have h2 := (inner_eq_neg_one_iff_antipodalPoint x y).mpr hxy
    linarith
  let A' := (offDiagDotProducts ω).erase (-1)
  have hA'_card : A'.card = m - 1 := by
    rw [Finset.card_erase_of_mem hm1_mem, hω.isSharpConfig.card_offDiagDotProducts]
  let p : ℝ[X] := (1 - X) * (X + 1) * ∏ t ∈ A', (X - C t) ^ 2
  have h1X_ne : (1 - X : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (eval (0 : ℝ)) h0; simp at this
  have hX1_ne : (X + 1 : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (eval (0 : ℝ)) h0; simp at this
  have hp_ne : p ≠ 0 := mul_ne_zero (mul_ne_zero h1X_ne hX1_ne) (prod_sq_sub_ne_zero A')
  have h1X_deg : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hX1_deg : (X + 1 : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  have hp_deg : p.natDegree ≤ 2 * m := by
    have h12 : ((1 - X) * (X + 1) : ℝ[X]).natDegree ≤ 2 :=
      (natDegree_mul_le).trans (Nat.add_le_add h1X_deg hX1_deg)
    have hle : p.natDegree ≤ 2 + 2 * A'.card :=
      (natDegree_mul_le (p := (1 - X) * (X + 1)) (q := ∏ t ∈ A', (X - C t) ^ 2)).trans
        (Nat.add_le_add h12 (natDegree_prod_sq_sub_le A'))
    have hm1 := hω.isSharpConfig.one_le
    omega
  have hp_nonneg : ∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ p.eval u := fun u hu ↦ by
    rw [eval_mul, eval_mul, eval_sub, eval_add, eval_one, eval_X]
    exact mul_nonneg (mul_nonneg (by linarith [hu.2]) (by linarith [hu.1]))
      (eval_prod_sq_sub_nonneg A' u)
  have hp_zero : ∀ u ∈ dotProductSet x ω, p.eval u = 0 := fun u hu ↦ by
    obtain ⟨w, hw, rfl⟩ := mem_dotProductSet.mp hu
    by_cases hwx : x = w
    · subst hwx
      rw [show ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 1
        from (inner_eq_one_iff x x).mpr rfl]
      simp [p]
    · have hoff : ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ∈ offDiagDotProducts ω :=
        mem_offDiagDotProducts.mpr ⟨x, hx, w, hw, hwx, rfl⟩
      by_cases hm1 : ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (w : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = -1
      · rw [hm1]; simp [p]
      · rw [eval_mul, eval_prod_sq_sub_eq_zero (Finset.mem_erase.mpr ⟨hm1, hoff⟩), mul_zero]
  exact false_of_nonneg_poly_vanishing_on_dotProductSet hd hω.isSphericalDesignSet x
    hp_ne hp_deg hp_nonneg hp_zero

/-- Disjointness form of `no_antipodal_pair_of_isStronglySharpConfig`. -/
theorem disjoint_antipodalConfig_of_isStronglySharpConfig {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig m ω) :
    Disjoint ω (antipodalConfig ω) :=
  Finset.disjoint_left.mpr fun x hx hxa ↦
    no_antipodal_pair_of_isStronglySharpConfig hd hω x hx (antipodalPoint x)
      (mem_antipodalConfig.mp hxa) (antipodalPoint_antipodalPoint x).symm

/-- **Lemma 6.2 (Part 3)**: for every strongly $m$-sharp configuration $\omega \subset S^d$
($d, m \ge 1$), $\mathcal{D}_m(\omega) = \emptyset$. -/
theorem dualConfig_eq_empty_of_isStronglySharpConfig {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig m ω) :
    dualConfig m ω = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  let S := dotProductSet z ω
  let p : ℝ[X] := ∏ t ∈ S, (X - C t) ^ 2
  have hdeg : p.natDegree ≤ 2 * m :=
    (natDegree_prod_sq_sub_le S).trans (Nat.mul_le_mul_left 2 (mem_dualConfig.mp hz))
  exact false_of_nonneg_poly_vanishing_on_dotProductSet hd hω.isSphericalDesignSet z
    (prod_sq_sub_ne_zero S) hdeg (fun u _ ↦ eval_prod_sq_sub_nonneg S u)
    (fun u hu ↦ eval_prod_sq_sub_eq_zero hu)

/-! ### 3. Proposition 7.2 & Remark 2.1 (Gauss–Gegenbauer Distribution for Stiff Designs) -/

private lemma eq_C_mul_sphericalGegenbauerPoly_of_monic_orth {d m : ℕ} (hd : 1 ≤ d)
    {P : ℝ[X]} (hP_monic : P.Monic) (hP_deg : P.natDegree = m)
    (hP_orth : ∀ q : ℝ[X], q.degree < m → zerothGegenbauerCoeff d (q * P) = 0) :
    ∃ α : ℝ, α ≠ 0 ∧ P = C α * sphericalGegenbauerPoly ℝ (d + 1) m := by
  set G := sphericalGegenbauerPoly ℝ (d + 1) m
  have hG_deg : G.natDegree = m := natDegree_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1) m
  have hG_ne : G ≠ 0 := fun h0 ↦ by
    have := congrArg (eval (1 : ℝ)) h0
    rw [eval_one_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1), eval_zero] at this
    exact one_ne_zero this
  have hG_lc : G.coeff m ≠ 0 := by
    rw [← hG_deg]; exact leadingCoeff_ne_zero.mpr hG_ne
  set α := P.coeff m / G.coeff m
  have hα_ne : α ≠ 0 := by
    have hP_lc : P.coeff m = 1 := by rw [← hP_deg]; exact hP_monic.leadingCoeff
    exact div_ne_zero (by rw [hP_lc]; exact one_ne_zero) hG_lc
  set R := P - C α * G
  have hR_deg : R.degree < m := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · rw [degree_eq_natDegree hR0, Nat.cast_lt]
      have hR_le : R.natDegree ≤ m :=
        (natDegree_sub_le _ _).trans (max_le hP_deg.le ((natDegree_C_mul_le _ _).trans hG_deg.le))
      refine lt_of_le_of_ne hR_le fun heq ↦ ?_
      have hcoeff : R.coeff m = 0 := by
        simp only [R, coeff_sub, coeff_C_mul, α, div_mul_cancel₀ _ hG_lc, sub_self]
      exact (leadingCoeff_ne_zero.mpr hR0) (by rw [leadingCoeff, heq]; exact hcoeff)
  have hR_sq : zerothGegenbauerCoeff d (R * R) = 0 := by
    have hsplit : R * R = R * P - C α * (R * G) := by dsimp only [R]; ring
    rw [hsplit, zerothGegenbauerCoeff_def]
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (R * P).eval t * sphereWeight d t) volume (-1) 1 :=
      intervalIntegrable_mul_sphereWeight hd (R * P).continuous.continuousOn
    have h2 : IntervalIntegrable (fun t : ℝ ↦ α * ((R * G).eval t * sphereWeight d t))
        volume (-1) 1 :=
      (intervalIntegrable_mul_sphereWeight hd (R * G).continuous.continuousOn).const_mul α
    have heq : ∫ t in (-1 : ℝ)..1, (R * P - C α * (R * G)).eval t * sphereWeight d t =
        (∫ t in (-1 : ℝ)..1, (R * P).eval t * sphereWeight d t) -
          α * (∫ t in (-1 : ℝ)..1, (R * G).eval t * sphereWeight d t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [eval_sub, eval_mul]; ring
    rw [heq, ← zerothGegenbauerCoeff_def, ← zerothGegenbauerCoeff_def, hP_orth R hR_deg,
      zerothGegenbauerCoeff_mul_sphericalGegenbauerPoly_eq_zero hd hR_deg, mul_zero, sub_zero]
  have hR_zero : R = 0 := by
    by_contra hRne
    have hfin : (R.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    have hinf : (Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
    obtain ⟨t₀, ht₀_oo, ht₀_not⟩ := (hinf.sdiff hfin).nonempty
    have hRt₀ : R.eval t₀ ≠ 0 := fun h0 ↦
      ht₀_not (Multiset.mem_toFinset.mpr ((mem_roots hRne).mpr h0))
    have hpos : 0 < zerothGegenbauerCoeff d (R * R) :=
      zerothGegenbauerCoeff_pos_of_nonneg hd
        (fun t _ ↦ by simpa [eval_mul] using mul_self_nonneg (R.eval t))
        ht₀_oo (by simpa [eval_mul] using mul_self_pos.mpr hRt₀)
    linarith
  exact ⟨α, hα_ne, sub_eq_zero.mp hR_zero⟩

/-- **Proposition 7.2 (Part 1) & Remark 2.1**: if $\omega \subset S^d$ ($d \ge 1$) is $m$-stiff,
then for every $z \in \mathcal{D}_m(\omega)$, the dot-product set $D(z, \omega)$ is precisely the
set of zeros $\{\kappa_1^m, \dots, \kappa_m^m\}$ of the Gegenbauer polynomial $P_m^{(d)}$. -/
theorem dotProductSet_eq_gegenbauerRoots_of_isStiffConfig {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig m ω)
    {z : EuclideanSphere (d + 1)} (hz : z ∈ dualConfig m ω) :
    dotProductSet z ω = Finset.univ.image (gegenbauerRoot d m) := by
  let S := dotProductSet z ω
  have hS_card : S.card = m := card_dotProductSet_eq_of_mem_dualConfig hd hω hz
  let P : ℝ[X] := ∏ t ∈ S, (X - C t)
  have hP_monic : P.Monic := monic_prod_of_monic S _ fun t _ ↦ monic_X_sub_C t
  have hP_deg : P.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun t _ ↦ monic_X_sub_C t]
    simp [hS_card]
  have hP_orth : ∀ q : ℝ[X], q.degree < m → zerothGegenbauerCoeff d (q * P) = 0 := by
    intro q hq
    have hq_nat : q.natDegree ≤ m - 1 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hlt := (natDegree_lt_iff_degree_lt hq0).mpr hq
        omega
    have hdeg : (q * P).natDegree ≤ 2 * m - 1 := by
      have hm1 := hω.one_le
      exact (natDegree_mul_le).trans (by omega)
    have hconst := (isSphericalDesignSet_iff_innerPotential_eq_const hd
      hω.isSphericalDesignSet.nonempty).mp hω.isSphericalDesignSet (q * P) hdeg z
    have hsum0 : ∑ x ∈ ω, (q * P).eval
        ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [eval_mul, eval_prod, Finset.prod_eq_zero (mem_dotProductSet.mpr ⟨x, hx, rfl⟩) (by simp),
        mul_zero]
    rw [hsum0] at hconst
    exact (mul_eq_zero.mp hconst.symm).resolve_right
      (Nat.cast_ne_zero.mpr hω.isSphericalDesignSet.card_pos.ne')
  obtain ⟨α, hα_ne, hP_eq⟩ :=
    eq_C_mul_sphericalGegenbauerPoly_of_monic_orth hd hP_monic hP_deg hP_orth
  ext t
  rw [Finset.mem_image]
  have hroot : P.eval t = 0 ↔ t ∈ S := by
    rw [eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  rw [← hroot, hP_eq, eval_mul, eval_C, mul_eq_zero, or_iff_right hα_ne,
    eval_sphericalGegenbauerPoly_eq_zero_iff hd]
  simp

/-- **Proposition 7.2 (Part 2) & Remark 2.1**: for an $m$-stiff configuration $\omega \subset S^d$
($d \ge 1$) and every $z \in \mathcal{D}_m(\omega)$, the frequency of the $j$-th Gegenbauer root
$\kappa_j^m$ in $D(z, \omega)$ is independent of $z$ and equals
$a_0(\varphi_j) |\omega|$, where $\varphi_j$ is the $j$-th fundamental Lagrange polynomial for the
Gegenbauer nodes `gegenbauerRoot d m`. -/
theorem dotProductFreq_eq_lagrangeBasis_of_isStiffConfig {d m : ℕ}
    (hd : 1 ≤ d) {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig m ω)
    {z : EuclideanSphere (d + 1)} (hz : z ∈ dualConfig m ω) (j : Fin m) :
    (dotProductFreq z ω (gegenbauerRoot d m j) : ℝ) =
      zerothGegenbauerCoeff d (Lagrange.basis Finset.univ (gegenbauerRoot d m) j) *
        (ω.card : ℝ) := by
  let φ := Lagrange.basis (Finset.univ : Finset (Fin m)) (gegenbauerRoot d m) j
  have hinj : Set.InjOn (gegenbauerRoot d m) (Finset.univ : Finset (Fin m)) :=
    (strictMono_gegenbauerRoot hd m).injective.injOn
  have hdeg : φ.natDegree ≤ 2 * m - 1 := by
    rw [Lagrange.natDegree_basis hinj (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hm1 := hω.one_le
    omega
  have hconst := (isSphericalDesignSet_iff_innerPotential_eq_const hd
    hω.isSphericalDesignSet.nonempty).mp hω.isSphericalDesignSet φ hdeg z
  rw [sum_comp_inner_real_eq_sum_dotProductFreq z ω (fun t ↦ φ.eval t),
    dotProductSet_eq_gegenbauerRoots_of_isStiffConfig hd hω hz,
    Finset.sum_image (fun a _ b _ hab ↦ (strictMono_gegenbauerRoot hd m).injective hab)] at hconst
  rw [← hconst, Finset.sum_eq_single j]
  · rw [Lagrange.eval_basis_self hinj (Finset.mem_univ j), mul_one]
  · intro i _ hij
    rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i), mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Proposition 7.2 ($m = 2$ specialization)**: for any $2$-stiff configuration on $S^d$
($d \ge 1$) and any $z \in \mathcal{D}_2(\omega)$,
$D(z, \omega) = \{-1/\sqrt{d + 1}, 1/\sqrt{d + 1}\}$. -/
theorem dotProductSet_eq_of_isStiffConfig_two {d : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig 2 ω)
    {z : EuclideanSphere (d + 1)} (hz : z ∈ dualConfig 2 ω) :
    dotProductSet z ω = {-1 / Real.sqrt ((d : ℝ) + 1), 1 / Real.sqrt ((d : ℝ) + 1)} := by
  rw [dotProductSet_eq_gegenbauerRoots_of_isStiffConfig hd hω hz]
  ext t
  rw [Finset.mem_image]
  have hiff : (∃ a ∈ (Finset.univ : Finset (Fin 2)), gegenbauerRoot d 2 a = t) ↔
      (sphericalGegenbauerPoly ℝ (d + 1) 2).eval t = 0 := by
    rw [eval_sphericalGegenbauerPoly_eq_zero_iff hd]
    simp
  rw [hiff, eval_sphericalGegenbauerPoly_two hd t, Finset.mem_insert, Finset.mem_singleton]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsq : t ^ 2 = (1 / Real.sqrt ((d : ℝ) + 1)) ^ 2 ↔
      t = -1 / Real.sqrt ((d : ℝ) + 1) ∨ t = 1 / Real.sqrt ((d : ℝ) + 1) := by
    rw [sq_eq_sq_iff_eq_or_eq_neg, or_comm, neg_div]
  rw [← hsq, div_pow, one_pow, Real.sq_sqrt hd1_pos.le]
  constructor
  · intro h
    have hmul : ((d : ℝ) + 1) * t ^ 2 = 1 := by
      have h0 : (((d : ℝ) + 1) * t ^ 2 - 1) / (d : ℝ) = 0 := by
        convert h using 1; ring
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hd_pos.ne')
    exact eq_div_of_mul_eq hd1_pos.ne' (by linarith)
  · intro h
    rw [h]
    field_simp [hd_pos.ne', hd1_pos.ne']
    ring

/-- **Proposition 7.2 ($m = 3$ specialization)**: for any $3$-stiff configuration on $S^d$
($d \ge 1$) and any $z \in \mathcal{D}_3(\omega)$,
$D(z, \omega) = \{-\sqrt{3 / (d + 3)}, 0, \sqrt{3 / (d + 3)}\}$. -/
theorem dotProductSet_eq_of_isStiffConfig_three {d : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig 3 ω)
    {z : EuclideanSphere (d + 1)} (hz : z ∈ dualConfig 3 ω) :
    dotProductSet z ω =
      {-Real.sqrt (3 / ((d : ℝ) + 3)), 0, Real.sqrt (3 / ((d : ℝ) + 3))} := by
  rw [dotProductSet_eq_gegenbauerRoots_of_isStiffConfig hd hω hz]
  ext t
  rw [Finset.mem_image]
  have hiff : (∃ a ∈ (Finset.univ : Finset (Fin 3)), gegenbauerRoot d 3 a = t) ↔
      (sphericalGegenbauerPoly ℝ (d + 1) 3).eval t = 0 := by
    rw [eval_sphericalGegenbauerPoly_eq_zero_iff hd]
    simp
  rw [hiff, eval_sphericalGegenbauerPoly_three hd t, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd3_pos : (0 : ℝ) < (d : ℝ) + 3 := by positivity
  have hfac : ((d : ℝ) + 3) / (d : ℝ) * t ^ 3 - 3 / (d : ℝ) * t =
      t * (((d : ℝ) + 3) * t ^ 2 - 3) / (d : ℝ) := by ring
  rw [hfac, div_eq_zero_iff, or_iff_left hd_pos.ne', mul_eq_zero]
  have hsq : ((d : ℝ) + 3) * t ^ 2 - 3 = 0 ↔
      t = -Real.sqrt (3 / ((d : ℝ) + 3)) ∨ t = Real.sqrt (3 / ((d : ℝ) + 3)) := by
    have h1 : ((d : ℝ) + 3) * t ^ 2 - 3 = 0 ↔ t ^ 2 = (Real.sqrt (3 / ((d : ℝ) + 3))) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      constructor
      · intro h; exact eq_div_of_mul_eq hd3_pos.ne' (by linarith)
      · intro h; rw [h]; field_simp [hd3_pos.ne']; ring
    rw [h1, sq_eq_sq_iff_eq_or_eq_neg, or_comm]
  rw [hsq]
  tauto

/-! ### 4. Proposition 7.3 (Disjointness of Stiff and Strongly Sharp Configurations) -/

/-- **Proposition 7.3**: the classes of stiff configurations and strongly sharp configurations on
$S^d$ ($d \ge 1$) are disjoint. -/
theorem not_isStiffConfig_and_isStronglySharpConfig {d k m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} :
    ¬ (IsStiffConfig k ω ∧ IsStronglySharpConfig m ω) := by
  rintro ⟨hk, hm⟩
  have hempty : dualConfig m ω = ∅ := dualConfig_eq_empty_of_isStronglySharpConfig hd hm
  have hmk : m + 1 ≤ k := by
    by_contra hle
    push Not at hle
    obtain ⟨z, hz⟩ := hk.dualConfig_nonempty
    have hz_m : z ∈ dualConfig m ω := dualConfig_mono (by omega) hz
    rw [hempty] at hz_m
    exact hz_m
  have hdes_m1 : IsSphericalDesignSet (2 * (m + 1) - 1) ω :=
    hk.isSphericalDesignSet.mono (by omega)
  obtain ⟨x, hx⟩ := hm.isSphericalDesignSet.nonempty
  have hsub : dotProductSet x ω ⊆ insert (1 : ℝ) (offDiagDotProducts ω) := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_dotProductSet.mp ht
    by_cases hxy : x = y
    · subst hxy
      rw [(inner_eq_one_iff x x).mpr rfl]
      exact Finset.mem_insert_self 1 _
    · exact Finset.mem_insert_of_mem (mem_offDiagDotProducts.mpr ⟨x, hx, y, hy, hxy, rfl⟩)
  have hx_dual : x ∈ dualConfig (m + 1) ω := by
    rw [mem_dualConfig]
    calc (dotProductSet x ω).card
        ≤ (insert (1 : ℝ) (offDiagDotProducts ω)).card := Finset.card_le_card hsub
      _ ≤ (offDiagDotProducts ω).card + 1 := Finset.card_insert_le _ _
      _ = m + 1 := by rw [hm.isSharpConfig.card_offDiagDotProducts]
  have hstiff_m1 : IsStiffConfig (m + 1) ω :=
    (isStiffConfig_iff (m + 1) ω).mpr ⟨by omega, hdes_m1, ⟨x, hx_dual⟩⟩
  exact not_mem_dualConfig_of_mem_of_isStiffConfig hd hstiff_m1 hx hx_dual

/-! ### 5. Remark 2.2 (Gauss–Jacobi and Shifted-Gegenbauer Distributions for Sharp Designs) -/

private lemma eq_C_mul_jacobiPoly_of_monic_orth {d m : ℕ} (hd : 1 ≤ d)
    {P : ℝ[X]} (hP_monic : P.Monic) (hP_deg : P.natDegree = m)
    (hP_orth : ∀ q : ℝ[X], q.degree < m →
      zerothGegenbauerCoeff d (q * (1 - X) * P) = 0) :
    ∃ α : ℝ, α ≠ 0 ∧ P = C α * jacobiPoly ℝ ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m := by
  set αp : ℝ := (d : ℝ) / 2
  set βp : ℝ := (d : ℝ) / 2 - 1
  have hαp : -1 < αp := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    dsimp only [αp]; linarith
  have hβp : -1 < βp := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    dsimp only [βp]; linarith
  set J := jacobiPoly ℝ αp βp m
  have hJ_deg : J.natDegree = m := natDegree_jacobiPoly αp βp m fun k _ ↦ by
    have hd_pos : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    dsimp only [αp, βp]
    linarith
  have hJ_ne : J ≠ 0 := fun h0 ↦ by
    have hpos := eval_one_jacobiPoly_pos hαp βp m
    rw [show jacobiPoly ℝ αp βp m = 0 from h0, eval_zero] at hpos
    exact lt_irrefl 0 hpos
  have hJ_lc : J.coeff m ≠ 0 := by rw [← hJ_deg]; exact leadingCoeff_ne_zero.mpr hJ_ne
  set c := P.coeff m / J.coeff m
  have hc_ne : c ≠ 0 := by
    have hP_lc : P.coeff m = 1 := by rw [← hP_deg]; exact hP_monic.leadingCoeff
    exact div_ne_zero (by rw [hP_lc]; exact one_ne_zero) hJ_lc
  set R := P - C c * J
  have hR_deg : R.degree < m := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · rw [degree_eq_natDegree hR0, Nat.cast_lt]
      have hR_le : R.natDegree ≤ m :=
        (natDegree_sub_le _ _).trans (max_le hP_deg.le ((natDegree_C_mul_le _ _).trans hJ_deg.le))
      refine lt_of_le_of_ne hR_le fun heq ↦ ?_
      have hcoeff : R.coeff m = 0 := by
        simp only [R, coeff_sub, coeff_C_mul, c, div_mul_cancel₀ _ hJ_lc, sub_self]
      exact (leadingCoeff_ne_zero.mpr hR0) (by rw [leadingCoeff, heq]; exact hcoeff)
  have hJ_orth : zerothGegenbauerCoeff d (R * (1 - X) * J) = 0 := by
    rw [zerothGegenbauerCoeff_def]
    have hj := integral_jacobiWeight_mul_poly_eq_zero hαp hβp m hR_deg
    have hconst : ∫ t in (-1 : ℝ)..1, (R * (1 - X) * J).eval t * sphereWeight d t =
        (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) *
          ∫ t in (-1 : ℝ)..1, (1 - t) ^ αp * (1 + t) ^ βp * R.eval t * J.eval t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(volume : Measure ℝ).ae_ne (-1), (volume : Measure ℝ).ae_ne 1] with t _ h1 ht
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have ht_oo : t ∈ Ioo (-1 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
      have h1mt : 0 < 1 - t := by linarith [ht_oo.2]
      have h1pt : 0 < 1 + t := by linarith [ht_oo.1]
      have hpow : (1 - t) * (1 - t ^ 2) ^ βp = (1 - t) ^ αp * (1 + t) ^ βp := by
        rw [show (1 : ℝ) - t ^ 2 = (1 - t) * (1 + t) by ring,
          Real.mul_rpow h1mt.le h1pt.le, ← mul_assoc,
          show (1 - t) * (1 - t) ^ βp = (1 - t) ^ (1 : ℝ) * (1 - t) ^ βp by rw [Real.rpow_one],
          ← Real.rpow_add h1mt]
        have hexp : (1 : ℝ) + βp = αp := by dsimp only [αp, βp]; ring
        rw [hexp]
      have hβ_eq : ((d : ℝ) - 2) / 2 = βp := by dsimp only [βp]; ring
      have h1mX : (1 - X : ℝ[X]).eval t = 1 - t := by simp
      rw [eval_mul, eval_mul, h1mX, sphereWeight_def, hβ_eq]
      calc R.eval t * (1 - t) * J.eval t *
              (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d *
                (1 - t ^ 2) ^ βp)
          = TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d *
              (((1 - t) * (1 - t ^ 2) ^ βp) * R.eval t * J.eval t) := by ring
        _ = _ := by rw [hpow]
    rw [hconst, hj, mul_zero]
  have hR_sq : zerothGegenbauerCoeff d (R * (1 - X) * R) = 0 := by
    have hsplit : R * (1 - X) * R = R * (1 - X) * P - C c * (R * (1 - X) * J) := by
      dsimp only [R]; ring
    rw [hsplit, zerothGegenbauerCoeff_def]
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (R * (1 - X) * P).eval t * sphereWeight d t)
        volume (-1) 1 :=
      intervalIntegrable_mul_sphereWeight hd (R * (1 - X) * P).continuous.continuousOn
    have h2 : IntervalIntegrable (fun t : ℝ ↦ c * ((R * (1 - X) * J).eval t * sphereWeight d t))
        volume (-1) 1 :=
      (intervalIntegrable_mul_sphereWeight hd (R * (1 - X) * J).continuous.continuousOn).const_mul c
    have heq : ∫ t in (-1 : ℝ)..1, (R * (1 - X) * P - C c * (R * (1 - X) * J)).eval t *
          sphereWeight d t =
        (∫ t in (-1 : ℝ)..1, (R * (1 - X) * P).eval t * sphereWeight d t) -
          c * (∫ t in (-1 : ℝ)..1, (R * (1 - X) * J).eval t * sphereWeight d t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [eval_sub, eval_mul]; ring
    rw [heq, ← zerothGegenbauerCoeff_def, ← zerothGegenbauerCoeff_def, hP_orth R hR_deg,
      hJ_orth, mul_zero, sub_zero]
  have hR_zero : R = 0 := by
    by_contra hRne
    have hfin : (R.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    have hinf : (Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
    obtain ⟨t₀, ht₀_oo, ht₀_not⟩ := (hinf.sdiff hfin).nonempty
    have hRt₀ : R.eval t₀ ≠ 0 := fun h0 ↦
      ht₀_not (Multiset.mem_toFinset.mpr ((mem_roots hRne).mpr h0))
    have h1mX : ∀ u : ℝ, (1 - X : ℝ[X]).eval u = 1 - u := fun u ↦ by simp
    have hpos : 0 < zerothGegenbauerCoeff d (R * (1 - X) * R) :=
      zerothGegenbauerCoeff_pos_of_nonneg hd
        (fun t ht ↦ by
          rw [eval_mul, eval_mul, h1mX]
          have : R.eval t * (1 - t) * R.eval t = (1 - t) * (R.eval t * R.eval t) := by ring
          rw [this]
          exact mul_nonneg (by linarith [ht.2]) (mul_self_nonneg _))
        ht₀_oo
        (by
          rw [eval_mul, eval_mul, h1mX]
          have : R.eval t₀ * (1 - t₀) * R.eval t₀ = (1 - t₀) * (R.eval t₀ * R.eval t₀) := by ring
          rw [this]
          exact mul_pos (by linarith [ht₀_oo.2]) (mul_self_pos.mpr hRt₀))
    linarith
  exact ⟨c, hc_ne, sub_eq_zero.mp hR_zero⟩

/-- **Remark 2.2 (Part 1, strongly $m$-sharp)**: for every strongly $m$-sharp configuration
$\omega \subset S^d$ ($d \ge 1$) and every $z \in \omega$, the off-diagonal dot products formed by
$z$ with $\omega \setminus \{z\}$ coincide with `offDiagDotProducts ω` and are precisely the $m$
zeros of the Jacobi polynomial $J_m^{(d/2, d/2 - 1)}$. -/
theorem offDiagDotProducts_eq_jacobiZeros_of_isStronglySharpConfig {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig m ω)
    {z : EuclideanSphere (d + 1)} (hz : z ∈ ω) :
    (dotProductSet z ω).erase 1 = Finset.univ.image (jacobiZero ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m) ∧
      offDiagDotProducts ω = Finset.univ.image (jacobiZero ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m) := by
  classical
  let A := (dotProductSet z ω).erase 1
  have hA_sub : A ⊆ offDiagDotProducts ω := by
    intro t ht
    obtain ⟨ht1, ht_mem⟩ := Finset.mem_erase.mp ht
    obtain ⟨x, hx, rfl⟩ := mem_dotProductSet.mp ht_mem
    refine mem_offDiagDotProducts.mpr ⟨z, hz, x, hx, ?_, rfl⟩
    intro hzx
    exact ht1 ((inner_eq_one_iff z x).mpr hzx)
  have hA_card : A.card = m := by
    refine le_antisymm ((Finset.card_le_card hA_sub).trans
      hω.isSharpConfig.card_offDiagDotProducts.le) ?_
    by_contra hlt
    push Not at hlt
    let p : ℝ[X] := (1 - X) * ∏ t ∈ A, (X - C t) ^ 2
    have h1X_ne : (1 - X : ℝ[X]) ≠ 0 := fun h0 ↦ by
      have := congrArg (eval (0 : ℝ)) h0; simp at this
    have h1X_deg : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hp_deg : p.natDegree ≤ 2 * m := by
      have hle : p.natDegree ≤ 1 + 2 * A.card :=
        (natDegree_mul_le (p := 1 - X) (q := ∏ t ∈ A, (X - C t) ^ 2)).trans
          (Nat.add_le_add h1X_deg (natDegree_prod_sq_sub_le A))
      omega
    exact false_of_nonneg_poly_vanishing_on_dotProductSet hd hω.isSphericalDesignSet z
      (mul_ne_zero h1X_ne (prod_sq_sub_ne_zero A)) hp_deg
      (fun u hu ↦ by
        rw [eval_mul, eval_sub, eval_one, eval_X]
        exact mul_nonneg (by linarith [hu.2]) (eval_prod_sq_sub_nonneg A u))
      (fun u hu ↦ by
        rw [eval_mul]
        by_cases hu1 : u = 1
        · subst hu1; simp
        · rw [eval_prod_sq_sub_eq_zero (Finset.mem_erase.mpr ⟨hu1, hu⟩), mul_zero])
  have hA_eq_off : A = offDiagDotProducts ω :=
    Finset.eq_of_subset_of_card_le hA_sub
      (by rw [hA_card, hω.isSharpConfig.card_offDiagDotProducts])
  let P : ℝ[X] := ∏ t ∈ A, (X - C t)
  have hP_monic : P.Monic := monic_prod_of_monic A _ fun t _ ↦ monic_X_sub_C t
  have hP_deg : P.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun t _ ↦ monic_X_sub_C t]
    simp [hA_card]
  have hP_orth : ∀ q : ℝ[X], q.degree < m → zerothGegenbauerCoeff d (q * (1 - X) * P) = 0 := by
    intro q hq
    have hq_nat : q.natDegree ≤ m - 1 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hlt := (natDegree_lt_iff_degree_lt hq0).mpr hq
        omega
    have h1X_deg : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hdeg : (q * (1 - X) * P).natDegree ≤ 2 * m := by
      have h1 := (natDegree_mul_le (p := q) (q := 1 - X)).trans (Nat.add_le_add hq_nat h1X_deg)
      have h2 := (natDegree_mul_le (p := q * (1 - X)) (q := P)).trans (Nat.add_le_add h1 hP_deg.le)
      have hm1 := hω.isSharpConfig.one_le
      omega
    have hconst := (isSphericalDesignSet_iff_innerPotential_eq_const hd
      hω.isSphericalDesignSet.nonempty).mp hω.isSphericalDesignSet (q * (1 - X) * P) hdeg z
    have hsum0 : ∑ x ∈ ω, (q * (1 - X) * P).eval
        ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      by_cases hzx : z = x
      · subst hzx
        rw [show ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (z : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 1
          from (inner_eq_one_iff z z).mpr rfl]
        simp
      · have hne1 : ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
            (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ≠ 1 := fun h1 ↦
          hzx ((inner_eq_one_iff z x).mp h1)
        have hmemA : ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
            (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ∈ A :=
          Finset.mem_erase.mpr ⟨hne1, mem_dotProductSet.mpr ⟨x, hx, rfl⟩⟩
        rw [eval_mul, eval_prod, Finset.prod_eq_zero hmemA (by simp), mul_zero]
    rw [hsum0] at hconst
    exact (mul_eq_zero.mp hconst.symm).resolve_right
      (Nat.cast_ne_zero.mpr hω.isSphericalDesignSet.card_pos.ne')
  obtain ⟨c, hc_ne, hP_eq⟩ := eq_C_mul_jacobiPoly_of_monic_orth hd hP_monic hP_deg hP_orth
  have hαp : -1 < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  have hβp : -1 < (d : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  have hJ_ne : jacobiPoly ℝ ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m ≠ 0 := fun h0 ↦ by
    have hpos := eval_one_jacobiPoly_pos hαp ((d : ℝ) / 2 - 1) m
    rw [h0, eval_zero] at hpos; exact lt_irrefl 0 hpos
  have hA_eq : A = Finset.univ.image (jacobiZero ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m) := by
    ext t
    rw [Finset.mem_image]
    have hroot : P.eval t = 0 ↔ t ∈ A := by
      rw [eval_prod, Finset.prod_eq_zero_iff]; simp [sub_eq_zero]
    rw [← hroot, hP_eq, eval_mul, eval_C, mul_eq_zero, or_iff_right hc_ne]
    change (jacobiPoly ℝ ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m).IsRoot t ↔ _
    rw [← mem_roots hJ_ne, mem_roots_jacobiPoly_iff_exists_jacobiZero hαp hβp]
    simp
  exact ⟨hA_eq, hA_eq_off.symm.trans hA_eq⟩

/-- **Remark 2.2 (frequency universality for strongly $m$-sharp configurations)**: for every
strongly $m$-sharp configuration $\omega \subset S^d$ ($d \ge 1$) and every $z \in \omega$, the
frequency of each off-diagonal dot product $t_j = \text{jacobiZero}(d/2, d/2 - 1, m, j)$ is
independent of $z$ and equals $a_0(\varphi_j) |\omega|$ for the Lagrange fundamental polynomial
$\varphi_j$ on $\{1\} \cup \{t_0, \dots, t_{m-1}\}$. -/
theorem dotProductFreq_eq_of_isStronglySharpConfig {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig m ω)
    {z : EuclideanSphere (d + 1)} (hz : z ∈ ω) (j : Fin m) :
    (dotProductFreq z ω (jacobiZero ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m j) : ℝ) =
      zerothGegenbauerCoeff d
        (Lagrange.basis
          (insert (1 : ℝ) (Finset.univ.image (jacobiZero ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m)))
          id (jacobiZero ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m j)) * (ω.card : ℝ) := by
  classical
  set J := Finset.univ.image (jacobiZero ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m)
  set S := insert (1 : ℝ) J
  set tj := jacobiZero ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m j
  have hαp : -1 < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  have hβp : -1 < (d : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  have h1_not_J : (1 : ℝ) ∉ J := by
    intro h1
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
    exact (jacobiZero_mem_Ioo hαp hβp m k).2.ne hk
  have hdot : dotProductSet z ω = S := by
    have h1_mem : (1 : ℝ) ∈ dotProductSet z ω :=
      mem_dotProductSet.mpr ⟨z, hz, (inner_eq_one_iff z z).mpr rfl⟩
    rw [← Finset.insert_erase h1_mem,
      (offDiagDotProducts_eq_jacobiZeros_of_isStronglySharpConfig hd hω hz).1]
  have hS_card : S.card = m + 1 := by
    rw [Finset.card_insert_of_notMem h1_not_J,
      Finset.card_image_of_injective _ (strictMono_jacobiZero hαp hβp m).injective,
      Finset.card_univ, Fintype.card_fin]
  have htj_mem : tj ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let φ := Lagrange.basis S id tj
  have hdeg : φ.natDegree ≤ 2 * m := by
    rw [Lagrange.natDegree_basis (Function.injective_id.injOn) htj_mem, hS_card]
    omega
  have hconst := (isSphericalDesignSet_iff_innerPotential_eq_const hd
    hω.isSphericalDesignSet.nonempty).mp hω.isSphericalDesignSet φ hdeg z
  rw [sum_comp_inner_real_eq_sum_dotProductFreq z ω (fun t ↦ φ.eval t), hdot] at hconst
  rw [← hconst, Finset.sum_eq_single tj]
  · have hself : φ.eval tj = 1 := by
      simpa [φ] using Lagrange.eval_basis_self (v := id) Function.injective_id.injOn htj_mem
    rw [hself, mul_one]
  · intro u hu huj
    have hne : φ.eval u = 0 := by
      simpa [φ] using Lagrange.eval_basis_of_ne (v := id) (Ne.symm huj) hu
    rw [hne, mul_zero]
  · intro hnot; exact absurd htj_mem hnot

/-- **Remark 2.2 (Part 2, $m$-sharp antipodal)**: for every $m$-sharp antipodal configuration
$\omega = -\omega \subset S^d$ ($d \ge 1$) and every $z \in \omega$, the off-diagonal dot products
formed by $z$ coincide with `offDiagDotProducts ω` and consist of $-1$ together with the $m - 1$
zeros of the shifted Gegenbauer polynomial $P_{m - 1}^{(d + 2)}$. -/
theorem offDiagDotProducts_eq_gegenbauerRoots_of_isSharpConfig_antipodal {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsSharpConfig m ω)
    (hsym : antipodalConfig ω = ω) {z : EuclideanSphere (d + 1)} (hz : z ∈ ω) :
    (dotProductSet z ω).erase 1 =
        insert (-1 : ℝ) (Finset.univ.image (gegenbauerRoot (d + 2) (m - 1))) ∧
      offDiagDotProducts ω =
        insert (-1 : ℝ) (Finset.univ.image (gegenbauerRoot (d + 2) (m - 1))) := by
  classical
  have hnegz_mem : antipodalPoint z ∈ ω := by
    rw [← hsym, mem_antipodalConfig, antipodalPoint_antipodalPoint]; exact hz
  have hm1_dot : (-1 : ℝ) ∈ dotProductSet z ω :=
    mem_dotProductSet.mpr ⟨antipodalPoint z, hnegz_mem,
      (inner_eq_neg_one_iff_antipodalPoint z (antipodalPoint z)).mpr
        (antipodalPoint_antipodalPoint z).symm⟩
  have hm1_off : (-1 : ℝ) ∈ offDiagDotProducts ω := by
    refine mem_offDiagDotProducts.mpr ⟨z, hz, antipodalPoint z, hnegz_mem, ?_,
      (inner_eq_neg_one_iff_antipodalPoint z (antipodalPoint z)).mpr
        (antipodalPoint_antipodalPoint z).symm⟩
    intro heq
    have h1 := (inner_eq_one_iff z (antipodalPoint z)).mpr heq
    have h2 := (inner_eq_neg_one_iff_antipodalPoint z (antipodalPoint z)).mpr
      (antipodalPoint_antipodalPoint z).symm
    linarith
  let A := ((dotProductSet z ω).erase 1).erase (-1)
  have hA_sub : A ⊆ (offDiagDotProducts ω).erase (-1) := by
    intro t ht
    obtain ⟨htm1, ht'⟩ := Finset.mem_erase.mp ht
    obtain ⟨ht1, ht_mem⟩ := Finset.mem_erase.mp ht'
    obtain ⟨x, hx, rfl⟩ := mem_dotProductSet.mp ht_mem
    refine Finset.mem_erase.mpr ⟨htm1, mem_offDiagDotProducts.mpr ⟨z, hz, x, hx, ?_, rfl⟩⟩
    intro hzx
    exact ht1 ((inner_eq_one_iff z x).mpr hzx)
  have hoff_erase_card : ((offDiagDotProducts ω).erase (-1)).card = m - 1 := by
    rw [Finset.card_erase_of_mem hm1_off, hω.card_offDiagDotProducts]
  have hA_card : A.card = m - 1 := by
    refine le_antisymm ((Finset.card_le_card hA_sub).trans hoff_erase_card.le) ?_
    by_contra hlt
    push Not at hlt
    let p : ℝ[X] := (1 - X) * (X + 1) * ∏ t ∈ A, (X - C t) ^ 2
    have h1X_ne : (1 - X : ℝ[X]) ≠ 0 := fun h0 ↦ by
      have := congrArg (eval (0 : ℝ)) h0; simp at this
    have hX1_ne : (X + 1 : ℝ[X]) ≠ 0 := fun h0 ↦ by
      have := congrArg (eval (0 : ℝ)) h0; simp at this
    have h1X_deg : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hX1_deg : (X + 1 : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
    have hp_deg : p.natDegree ≤ 2 * m - 1 := by
      have h12 : ((1 - X) * (X + 1) : ℝ[X]).natDegree ≤ 2 :=
        (natDegree_mul_le).trans (Nat.add_le_add h1X_deg hX1_deg)
      have hle : p.natDegree ≤ 2 + 2 * A.card :=
        (natDegree_mul_le (p := (1 - X) * (X + 1)) (q := ∏ t ∈ A, (X - C t) ^ 2)).trans
          (Nat.add_le_add h12 (natDegree_prod_sq_sub_le A))
      have hm1 := hω.one_le
      omega
    exact false_of_nonneg_poly_vanishing_on_dotProductSet hd hω.isSphericalDesignSet z
      (mul_ne_zero (mul_ne_zero h1X_ne hX1_ne) (prod_sq_sub_ne_zero A)) hp_deg
      (fun u hu ↦ by
        rw [eval_mul, eval_mul, eval_sub, eval_add, eval_one, eval_X]
        exact mul_nonneg (mul_nonneg (by linarith [hu.2]) (by linarith [hu.1]))
          (eval_prod_sq_sub_nonneg A u))
      (fun u hu ↦ by
        by_cases hu1 : u = 1
        · subst hu1; simp
        · by_cases hum1 : u = -1
          · subst hum1; simp
          · rw [eval_mul,
              eval_prod_sq_sub_eq_zero
                (Finset.mem_erase.mpr ⟨hum1, Finset.mem_erase.mpr ⟨hu1, hu⟩⟩),
              mul_zero])
  have hA_eq_off : A = (offDiagDotProducts ω).erase (-1) :=
    Finset.eq_of_subset_of_card_le hA_sub (by rw [hA_card, hoff_erase_card])
  have hA_eq_roots : A = Finset.univ.image (gegenbauerRoot (d + 2) (m - 1)) := by
    let P : ℝ[X] := ∏ t ∈ A, (X - C t)
    have hP_monic : P.Monic := monic_prod_of_monic A _ fun t _ ↦ monic_X_sub_C t
    have hP_deg : P.natDegree = m - 1 := by
      rw [natDegree_prod_of_monic _ _ fun t _ ↦ monic_X_sub_C t]
      simp [hA_card]
    have hP_orth : ∀ q : ℝ[X], q.degree < (m - 1 : ℕ) →
        zerothGegenbauerCoeff (d + 2) (q * P) = 0 := by
      intro q hq
      have hq_nat : q.natDegree ≤ m - 2 := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · have hlt := (natDegree_lt_iff_degree_lt hq0).mpr hq
          omega
      have h1X_deg : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      have hX1_deg : (X + 1 : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
      have h12 : ((1 - X) * (X + 1) : ℝ[X]).natDegree ≤ 2 :=
        (natDegree_mul_le).trans (Nat.add_le_add h1X_deg hX1_deg)
      have hdeg : (q * ((1 - X) * (X + 1)) * P).natDegree ≤ 2 * m - 1 := by
        have h1 := (natDegree_mul_le (p := q) (q := (1 - X) * (X + 1))).trans
          (Nat.add_le_add hq_nat h12)
        have h2 := (natDegree_mul_le (p := q * ((1 - X) * (X + 1))) (q := P)).trans
          (Nat.add_le_add h1 hP_deg.le)
        by_cases hm2 : 2 ≤ m
        · omega
        · have hm1 : m - 1 = 0 := by have := hω.one_le; omega
          rw [hm1] at hq
          have hq0 : q = 0 := by
            by_contra hne
            have h0 := (natDegree_lt_iff_degree_lt hne).mpr hq
            omega
          simp [hq0]
      have hconst := (isSphericalDesignSet_iff_innerPotential_eq_const hd
        hω.isSphericalDesignSet.nonempty).mp hω.isSphericalDesignSet
        (q * ((1 - X) * (X + 1)) * P) hdeg z
      have hsum0 : ∑ x ∈ ω, (q * ((1 - X) * (X + 1)) * P).eval
          ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        set t := ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ
        by_cases ht1 : t = 1
        · rw [ht1]; simp
        · by_cases htm1 : t = -1
          · rw [htm1]; simp
          · have htA : t ∈ A :=
              Finset.mem_erase.mpr ⟨htm1, Finset.mem_erase.mpr ⟨ht1,
                mem_dotProductSet.mpr ⟨x, hx, rfl⟩⟩⟩
            rw [eval_mul, eval_prod, Finset.prod_eq_zero htA (by simp), mul_zero]
      rw [hsum0] at hconst
      have ha0 : zerothGegenbauerCoeff d (q * ((1 - X) * (X + 1)) * P) = 0 :=
        (mul_eq_zero.mp hconst.symm).resolve_right
          (Nat.cast_ne_zero.mpr hω.isSphericalDesignSet.card_pos.ne')
      rw [zerothGegenbauerCoeff_def] at ha0 ⊢
      set c_ratio : ℝ :=
        (TauCeti.roundSphereVolume (d + 1) / TauCeti.roundSphereVolume (d + 2)) /
          (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d)
      have hlink : ∫ t in (-1 : ℝ)..1, (q * P).eval t * sphereWeight (d + 2) t =
          c_ratio * ∫ t in (-1 : ℝ)..1, (q * ((1 - X) * (X + 1)) * P).eval t * sphereWeight d t :=
        by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(volume : Measure ℝ).ae_ne (-1), (volume : Measure ℝ).ae_ne 1]
          with t _ h1 ht
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        have ht_oo : t ∈ Ioo (-1 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
        have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht_oo.1, ht_oo.2]
        have hpow : (1 - t ^ 2) ^ ((((d + 2 : ℕ) : ℝ) - 2) / 2) =
            (1 - t ^ 2) * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2) := by
          rw [show (1 - t ^ 2) * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2) =
                (1 - t ^ 2) ^ (1 : ℝ) * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2) by rw [Real.rpow_one],
            ← Real.rpow_add hpos]
          congr 1; push_cast; ring
        have hden1 : TauCeti.roundSphereVolume (d - 1) ≠ 0 :=
          (TauCeti.roundSphereVolume_pos (d - 1)).ne'
        have hden2 : TauCeti.roundSphereVolume d ≠ 0 :=
          (TauCeti.roundSphereVolume_pos d).ne'
        have hden3 : TauCeti.roundSphereVolume (d + 2) ≠ 0 :=
          (TauCeti.roundSphereVolume_pos (d + 2)).ne'
        rw [sphereWeight_def, sphereWeight_def, show d + 2 - 1 = d + 1 by omega, hpow]
        simp only [eval_mul, eval_sub, eval_add, eval_one, eval_X, c_ratio]
        field_simp [hden1, hden2, hden3]
        ring
      rw [hlink, ha0, mul_zero]
    obtain ⟨α, hα_ne, hP_eq⟩ :=
      eq_C_mul_sphericalGegenbauerPoly_of_monic_orth (by omega : 1 ≤ d + 2)
        hP_monic hP_deg hP_orth
    ext t
    rw [Finset.mem_image]
    have hroot : P.eval t = 0 ↔ t ∈ A := by
      rw [eval_prod, Finset.prod_eq_zero_iff]; simp [sub_eq_zero]
    rw [← hroot, hP_eq, eval_mul, eval_C, mul_eq_zero, or_iff_right hα_ne,
      eval_sphericalGegenbauerPoly_eq_zero_iff (by omega : 1 ≤ d + 2)]
    simp
  have hm1_in_erase1 : (-1 : ℝ) ∈ (dotProductSet z ω).erase 1 :=
    Finset.mem_erase.mpr ⟨by norm_num, hm1_dot⟩
  refine ⟨?_, ?_⟩
  · rw [← Finset.insert_erase hm1_in_erase1]
    exact congrArg (insert (-1 : ℝ)) hA_eq_roots
  · rw [← Finset.insert_erase hm1_off, ← hA_eq_off, hA_eq_roots]

/-- In any antipodal spherical configuration $\omega = -\omega$, every $z \in \omega$ has a unique
antipodal partner in $\omega$, so the inner product $-1$ occurs with frequency $1$. -/
theorem dotProductFreq_neg_one_of_antipodal {D : ℕ} {ω : Finset (EuclideanSphere D)}
    (hsym : antipodalConfig ω = ω) {z : EuclideanSphere D} (hz : z ∈ ω) :
    dotProductFreq z ω (-1) = 1 := by
  have hnegz : antipodalPoint z ∈ ω := by
    rw [← hsym, mem_antipodalConfig, antipodalPoint_antipodalPoint]
    exact hz
  exact dotProductFreq_neg_self_eq_one hnegz

/-- **Remark 2.2 (frequency universality for $m$-sharp antipodal configurations)**: for every
$m$-sharp antipodal configuration $\omega = -\omega \subset S^d$ ($d \ge 1$) and every
$z \in \omega$, the dot product $-1$ occurs with frequency $1$, and the frequencies of $-1$ and of
each Gegenbauer zero $t_j = \text{gegenbauerRoot}(d + 2, m - 1, j)$ are independent of $z$ and
equal $a_0(\varphi_t) |\omega|$ for the corresponding Lagrange fundamental polynomial $\varphi_t$
on $\{1, -1\} \cup \{t_0, \dots, t_{m-2}\}$. -/
theorem dotProductFreq_eq_of_isSharpConfig_antipodal {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsSharpConfig m ω)
    (hsym : antipodalConfig ω = ω) {z : EuclideanSphere (d + 1)} (hz : z ∈ ω) :
    dotProductFreq z ω (-1) = 1 ∧
      (dotProductFreq z ω (-1) : ℝ) =
        zerothGegenbauerCoeff d
          (Lagrange.basis
            (insert (1 : ℝ)
              (insert (-1 : ℝ) (Finset.univ.image (gegenbauerRoot (d + 2) (m - 1)))))
            id (-1)) * (ω.card : ℝ) ∧
      ∀ j : Fin (m - 1),
        (dotProductFreq z ω (gegenbauerRoot (d + 2) (m - 1) j) : ℝ) =
          zerothGegenbauerCoeff d
            (Lagrange.basis
              (insert (1 : ℝ)
                (insert (-1 : ℝ) (Finset.univ.image (gegenbauerRoot (d + 2) (m - 1)))))
              id (gegenbauerRoot (d + 2) (m - 1) j)) * (ω.card : ℝ) := by
  classical
  set G := Finset.univ.image (gegenbauerRoot (d + 2) (m - 1))
  set S := insert (1 : ℝ) (insert (-1 : ℝ) G)
  have hd2 : 1 ≤ d + 2 := by omega
  have h1_not_G : (1 : ℝ) ∉ G := by
    intro h1
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
    exact (gegenbauerRoot_mem_Ioo hd2 (m - 1) k).2.ne hk
  have hm1_not_G : (-1 : ℝ) ∉ G := by
    intro hm1
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm1
    exact (gegenbauerRoot_mem_Ioo hd2 (m - 1) k).1.ne' hk
  have h1_not_ins : (1 : ℝ) ∉ insert (-1 : ℝ) G := by
    intro h1
    rcases Finset.mem_insert.mp h1 with h1 | h1
    · norm_num at h1
    · exact h1_not_G h1
  have hdot : dotProductSet z ω = S := by
    have h1_mem : (1 : ℝ) ∈ dotProductSet z ω :=
      mem_dotProductSet.mpr ⟨z, hz, (inner_eq_one_iff z z).mpr rfl⟩
    rw [← Finset.insert_erase h1_mem,
      (offDiagDotProducts_eq_gegenbauerRoots_of_isSharpConfig_antipodal hd hω hsym hz).1]
  have hS_card : S.card = m + 1 := by
    rw [Finset.card_insert_of_notMem h1_not_ins, Finset.card_insert_of_notMem hm1_not_G,
      Finset.card_image_of_injective _ (strictMono_gegenbauerRoot hd2 (m - 1)).injective,
      Finset.card_univ, Fintype.card_fin]
    have hm1 := hω.one_le
    omega
  have hfreq : ∀ t ∈ S, (dotProductFreq z ω t : ℝ) =
      zerothGegenbauerCoeff d (Lagrange.basis S id t) * (ω.card : ℝ) := by
    intro t ht
    let φ := Lagrange.basis S id t
    have hdeg : φ.natDegree ≤ 2 * m - 1 := by
      rw [Lagrange.natDegree_basis Function.injective_id.injOn ht, hS_card]
      have hm1 := hω.one_le
      omega
    have hconst := (isSphericalDesignSet_iff_innerPotential_eq_const hd
      hω.isSphericalDesignSet.nonempty).mp hω.isSphericalDesignSet φ hdeg z
    rw [sum_comp_inner_real_eq_sum_dotProductFreq z ω (fun u ↦ φ.eval u), hdot] at hconst
    rw [← hconst, Finset.sum_eq_single t]
    · have hself : φ.eval t = 1 := by
        simpa [φ] using Lagrange.eval_basis_self (v := id) Function.injective_id.injOn ht
      rw [hself, mul_one]
    · intro u hu hut
      have hne : φ.eval u = 0 := by
        simpa [φ] using Lagrange.eval_basis_of_ne (v := id) (Ne.symm hut) hu
      rw [hne, mul_zero]
    · intro hnot; exact absurd ht hnot
  refine ⟨dotProductFreq_neg_one_of_antipodal hsym hz,
    hfreq (-1) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
    fun j ↦ hfreq _ (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))⟩

end Papers.arxiv_2212_04594

end
