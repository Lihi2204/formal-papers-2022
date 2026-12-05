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

public import Papers.arxiv_2212_04594.DotProductDistribution
public import Papers.arxiv_2212_04594.HermiteBound

/-!
# General Universal-Minimum Theorems for Stiff and Strongly Sharp Designs

Formalization of the main linear-programming minimization theorems from Sergiy Borodachov,
*Absolute Minima of Potentials of a Certain Class of Spherical Designs* (`arXiv:2212.04594`):

1. **Delsarte–Yudin linear-programming bound (Lemma 6.3)**: if a polynomial $q$ of degree at most
   $M$ lies below $g : [-1, 1] \to (-\infty, \infty]$ on $[-1, 1]$ and agrees with $g$ on a finite
   set $A$, then every $y \in S^d$ with $D(y, \omega) \subseteq A$ minimizes $p^g(\cdot, \omega)$
   for any spherical $M$-design $\omega$; if $q < g$ off $A$, no point with
   $D(z, \omega) \not\subseteq A$ is a minimizer.
2. **Stiff configurations (Theorem 4.3, Equation `\eqref{e1}`)**: for every $m$-stiff
   configuration $\omega \subset S^d$ and potential function $f$ with convex $f^{(2m - 2)}$ on
   $(0, 4)$, $p_f(\cdot, \omega)$ attains its absolute minimum at every point of
   $\mathcal{D}_m(\omega)$ (and nowhere else when $f^{(2m - 2)}$ is strictly convex); in
   particular, every point of $\mathcal{D}_m(\omega)$ is a universal minimum, with minimum value
   $\sum_{j} M_j f(2 - 2\kappa_j^m)$.
3. **Strongly sharp configurations (Theorem 4.5, Equation `\eqref{e2}`)**: for every strongly
   $m$-sharp configuration $\omega \subset S^d$ and potential function $f$ with concave
   $f^{(2m - 1)}$ on $(0, 4)$, $p_f(\cdot, \omega)$ attains its absolute minimum at every point of
   $-\omega$ (and nowhere else when $f^{(2m - 1)}$ is strictly concave); in particular, every point
   of $-\omega$ is a universal minimum, with minimum value
   $f(4) + \sum_{j} M_j f(2 + 2t_j)$.

## Main declarations

* `Papers.arxiv_2212_04594.innerPotential_le_of_poly_le`,
  `Papers.arxiv_2212_04594.innerPotential_lt_of_poly_lt`.
* `Papers.arxiv_2212_04594.sphericalPotential_le_of_isStiffConfig`,
  `Papers.arxiv_2212_04594.mem_dualConfig_of_isMin_of_isStiffConfig`,
  `Papers.arxiv_2212_04594.eq_minPotential_iff_mem_dualConfig_of_isStiffConfig`,
  `Papers.arxiv_2212_04594.isUniversalMinimum_of_isStiffConfig`,
  `Papers.arxiv_2212_04594.minPotential_eq_sum_gegenbauerRoots_of_isStiffConfig`.
* `Papers.arxiv_2212_04594.sphericalPotential_le_of_isStronglySharpConfig`,
  `Papers.arxiv_2212_04594.mem_antipodalConfig_of_isMin_of_isStronglySharpConfig`,
  `Papers.arxiv_2212_04594.eq_minPotential_iff_mem_antipodalConfig_of_isStronglySharpConfig`,
  `Papers.arxiv_2212_04594.isUniversalMinimum_of_isStronglySharpConfig`,
  `Papers.arxiv_2212_04594.minPotential_eq_sum_jacobiZeros_of_isStronglySharpConfig`.

## Source correspondence

* `main.tex` (`arXiv:2212.04594`):
  - Section 3 (, equations `\eqref{e1}` and `\eqref{e2}`):
    `minPotential_eq_sum_gegenbauerRoots_of_isStiffConfig`,
    `minPotential_eq_sum_jacobiZeros_of_isStronglySharpConfig`.
  - Section 4 (, Theorems  and ):
    `sphericalPotential_le_of_isStiffConfig`, `mem_dualConfig_of_isMin_of_isStiffConfig`,
    `isUniversalMinimum_of_isStiffConfig`, `sphericalPotential_le_of_isStronglySharpConfig`,
    `mem_antipodalConfig_of_isMin_of_isStronglySharpConfig`,
    `isUniversalMinimum_of_isStronglySharpConfig`.
  - Section 6 (, Lemma ):
    `innerPotential_le_of_poly_le`, `innerPotential_lt_of_poly_lt`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_04594

open Finset Polynomial Set
open scoped InnerProductSpace

/-! ### 1. Lemma 6.3 (Delsarte–Yudin Linear-Programming Minimization Principle) -/

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ((∑ i ∈ s, a i : ℝ) : EReal) = ∑ i ∈ s, ((a i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma ereal_sum_lt_sum_of_coe_le {ι : Type*} {s : Finset ι} {a : ι → ℝ} {b : ι → EReal}
    (hle : ∀ i ∈ s, ((a i : ℝ) : EReal) ≤ b i)
    (hlt : ∃ i ∈ s, ((a i : ℝ) : EReal) < b i) :
    ((∑ i ∈ s, a i : ℝ) : EReal) < ∑ i ∈ s, b i := by
  classical
  have hne_bot : ∀ i ∈ s, b i ≠ ⊥ := fun i hi hbot ↦ by
    have h := hle i hi
    rw [hbot] at h
    exact EReal.coe_ne_bot (a i) (le_bot_iff.mp h)
  by_cases htop : ∃ i ∈ s, b i = ⊤
  · obtain ⟨i₀, hi₀, hb₀⟩ := htop
    have hsum_top : ∑ i ∈ s, b i = ⊤ := by
      rw [← Finset.add_sum_erase s b hi₀, hb₀]
      have hrest_ne_bot : ∑ i ∈ s.erase i₀, b i ≠ ⊥ := by
        refine ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (∑ i ∈ s.erase i₀, a i)) ?_)
        rw [ereal_coe_sum]
        exact Finset.sum_le_sum fun i hi ↦ hle i (Finset.mem_of_mem_erase hi)
      exact EReal.top_add_of_ne_bot hrest_ne_bot
    rw [hsum_top]
    exact EReal.coe_lt_top _
  · push Not at htop
    have hbeq : ∑ i ∈ s, b i = ((∑ i ∈ s, (b i).toReal : ℝ) : EReal) := by
      rw [ereal_coe_sum]
      exact Finset.sum_congr rfl fun i hi ↦ (EReal.coe_toReal (htop i hi) (hne_bot i hi)).symm
    rw [hbeq, EReal.coe_lt_coe_iff]
    refine Finset.sum_lt_sum (fun i hi ↦ ?_) ?_
    · have h := hle i hi
      rw [← EReal.coe_toReal (htop i hi) (hne_bot i hi), EReal.coe_le_coe_iff] at h
      exact h
    · obtain ⟨i₀, hi₀, hlt₀⟩ := hlt
      refine ⟨i₀, hi₀, ?_⟩
      rw [← EReal.coe_toReal (htop i₀ hi₀) (hne_bot i₀ hi₀), EReal.coe_lt_coe_iff] at hlt₀
      exact hlt₀

/-- **Lemma 6.3 (Part 1, minimization)**: if $\omega \subset S^d$ ($d \ge 1$) is a spherical
$M$-design, $q \in \mathbb{R}[X]$ has `natDegree ≤ M`, $q(t) \le g(t)$ for all $t \in [-1, 1]$
with equality on $A$, and $D(y, \omega) \subseteq A$, then $y$ minimizes $p^g(\cdot, \omega)$ over
$S^d$. -/
theorem innerPotential_le_of_poly_le {d M : ℕ} (hd : 1 ≤ d)
    {g : ℝ → EReal} {A : Finset ℝ} {q : ℝ[X]}
    (hq_eq : ∀ t ∈ A, ((q.eval t : ℝ) : EReal) = g t)
    (hq_le : ∀ t ∈ Icc (-1 : ℝ) 1, ((q.eval t : ℝ) : EReal) ≤ g t)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsSphericalDesignSet M ω)
    (hM : q.natDegree ≤ M) {y : EuclideanSphere (d + 1)} (hy : dotProductSet y ω ⊆ A)
    (x : EuclideanSphere (d + 1)) :
    innerPotential g ω y ≤ innerPotential g ω x := by
  have hconst := (isSphericalDesignSet_iff_innerPotential_eq_const hd hω.nonempty).mp hω q hM
  have hy_eq : innerPotential g ω y = ((zerothGegenbauerCoeff d q * (ω.card : ℝ) : ℝ) : EReal) :=
    by
    rw [← hconst y, ereal_coe_sum, innerPotential_def]
    exact Finset.sum_congr rfl fun w hw ↦ (hq_eq _ (hy (mem_dotProductSet.mpr ⟨w, hw, rfl⟩))).symm
  rw [hy_eq, ← hconst x, ereal_coe_sum, innerPotential_def]
  exact Finset.sum_le_sum fun w _ ↦ hq_le _ (inner_mem_Icc x w)

/-- **Lemma 6.3 (Part 2, strict non-minimality off $A$)**: under the hypotheses of
`innerPotential_le_of_poly_le`, if $q(t) < g(t)$ for every $t \in [-1, 1] \setminus A$, then any
point $z \in S^d$ with $D(z, \omega) \not\subseteq A$ satisfies
$p^g(y, \omega) < p^g(z, \omega)$ and therefore cannot minimize $p^g(\cdot, \omega)$. -/
theorem innerPotential_lt_of_poly_lt {d M : ℕ} (hd : 1 ≤ d)
    {g : ℝ → EReal} {A : Finset ℝ} {q : ℝ[X]}
    (hq_eq : ∀ t ∈ A, ((q.eval t : ℝ) : EReal) = g t)
    (hq_le : ∀ t ∈ Icc (-1 : ℝ) 1, ((q.eval t : ℝ) : EReal) ≤ g t)
    (hq_lt : ∀ t ∈ Icc (-1 : ℝ) 1, t ∉ A → ((q.eval t : ℝ) : EReal) < g t)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsSphericalDesignSet M ω)
    (hM : q.natDegree ≤ M) {y : EuclideanSphere (d + 1)} (hy : dotProductSet y ω ⊆ A)
    {z : EuclideanSphere (d + 1)} (hz : ¬ dotProductSet z ω ⊆ A) :
    innerPotential g ω y < innerPotential g ω z := by
  have hconst := (isSphericalDesignSet_iff_innerPotential_eq_const hd hω.nonempty).mp hω q hM
  have hy_eq : innerPotential g ω y = ((zerothGegenbauerCoeff d q * (ω.card : ℝ) : ℝ) : EReal) :=
    by
    rw [← hconst y, ereal_coe_sum, innerPotential_def]
    exact Finset.sum_congr rfl fun w hw ↦ (hq_eq _ (hy (mem_dotProductSet.mpr ⟨w, hw, rfl⟩))).symm
  rw [Finset.not_subset] at hz
  obtain ⟨t₀, ht₀_dot, ht₀_notA⟩ := hz
  obtain ⟨w₀, hw₀, rfl⟩ := mem_dotProductSet.mp ht₀_dot
  rw [hy_eq, ← hconst z, innerPotential_def]
  exact ereal_sum_lt_sum_of_coe_le (fun w _ ↦ hq_le _ (inner_mem_Icc z w))
    ⟨w₀, hw₀, hq_lt _ (inner_mem_Icc z w₀) ht₀_notA⟩

/-! ### 2. Theorem 4.3 (Universal Minima of $m$-Stiff Configurations) -/

private lemma stiff_hermite_poly_props {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 2),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 2) (fun u ↦ (f u).toReal))) :
    let t : Fin m → ℝ := gegenbauerRoot d m
    let g : ℝ → EReal := fun u ↦ f (2 - 2 * u)
    let q : ℝ[X] := endpointHermitePoly 0 t (fun u ↦ (g u).toReal)
    q.natDegree ≤ 2 * m - 1 ∧
      (∀ u ∈ Finset.univ.image t, ((q.eval u : ℝ) : EReal) = g u) ∧
      (∀ u ∈ Icc (-1 : ℝ) 1, ((q.eval u : ℝ) : EReal) ≤ g u) ∧
      (StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 2) (fun u ↦ (f u).toReal)) →
        ∀ u ∈ Icc (-1 : ℝ) 1, u ∉ Finset.univ.image t → ((q.eval u : ℝ) : EReal) < g u) := by
  set g : ℝ → EReal := fun u ↦ f (2 - 2 * u)
  obtain ⟨hf0, hf_fin, hf_cont, hf_lim⟩ := (isPotentialFunction_iff f).mp hf
  obtain ⟨hg1, hg_fin, hg_cont, hg_lim⟩ :=
    ereal_comp_two_sub_two_mul_props hf0 hf_fin hf_cont hf_lim
  have hg_toReal : (fun u ↦ (g u).toReal) = fun u ↦ (f (2 - 2 * u)).toReal := rfl
  have hg_diff : ∀ k < max 1 (2 * m - 2 - 0),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (g u).toReal)) (Ioo (-1 : ℝ) 1) := by
    simpa [Nat.sub_zero, hg_toReal] using
      differentiableOn_iteratedDeriv_comp_two_sub_two_mul hf_diff
  have heven : Even (2 * m - 2) := ⟨m - 1, by omega⟩
  have hg_conv : ConvexOn ℝ (Ioo (-1 : ℝ) 1)
      (iteratedDeriv (2 * m - 2 - 0) (fun u ↦ (g u).toReal)) := by
    simpa [Nat.sub_zero, hg_toReal] using
      convexOn_iteratedDeriv_comp_two_sub_two_mul_of_even heven hf_conv
  let t : Fin m → ℝ := gegenbauerRoot d m
  have ht_mono : StrictMono t := strictMono_gegenbauerRoot hd m
  have ht_upper : t ⟨m - 1, by omega⟩ < 1 := (gegenbauerRoot_mem_Ioo hd m _).2
  have ht_lower : (0 : ℕ) = 0 → -1 < t ⟨0, by omega⟩ := fun _ ↦
    (gegenbauerRoot_mem_Ioo hd m _).1
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Nat.sub_zero] using
      natDegree_endpointHermitePoly_le (ν := 0) (n := m) (Or.inl rfl) (by omega) t
        (fun u ↦ (g u).toReal)
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    have hi_Ico : t i ∈ Ico (-1 : ℝ) 1 := Ioo_subset_Ico_self (gegenbauerRoot_mem_Ioo hd m i)
    rw [eval_endpointHermitePoly 0 t _ i,
      EReal.coe_toReal (hg_fin _ hi_Ico).2 (hg_fin _ hi_Ico).1]
  · exact endpointHermitePoly_le_of_convexOn_iteratedDeriv (Or.inl rfl) (by omega) ht_mono
      ht_upper ht_lower (fun h ↦ absurd h (by omega)) hg1 hg_fin hg_cont hg_lim hg_diff hg_conv
  · intro hf_sconv u hu huA
    have hg_sconv : StrictConvexOn ℝ (Ioo (-1 : ℝ) 1)
        (iteratedDeriv (2 * m - 2 - 0) (fun u ↦ (g u).toReal)) := by
      simpa [Nat.sub_zero, hg_toReal] using
        strictConvexOn_iteratedDeriv_comp_two_sub_two_mul_of_even heven hf_sconv
    refine endpointHermitePoly_lt_of_strictConvexOn_iteratedDeriv (Or.inl rfl) (by omega) ht_mono
      ht_upper ht_lower (fun h ↦ absurd h (by omega)) hg1 hg_fin hg_cont hg_lim hg_diff hg_sconv
      u hu ?_
    rintro ⟨i, rfl⟩
    exact huA (Finset.mem_image_of_mem t (Finset.mem_univ i))

/-- **Theorem 4.3 (Part 1, existence of minima on $\mathcal{D}_m(\omega)$)**: for $d, m \ge 1$, a
potential function $f$ differentiable on $(0, 4)$ with convex derivative $f^{(2m - 2)}$ on
$(0, 4)$, and an $m$-stiff configuration $\omega \subset S^d$, the potential $p_f(\cdot, \omega)$
attains its absolute minimum over $S^d$ at every point $y \in \mathcal{D}_m(\omega)$. -/
theorem sphericalPotential_le_of_isStiffConfig {d m : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 2),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 2) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig m ω)
    {y : EuclideanSphere (d + 1)} (hy : y ∈ dualConfig m ω)
    (x : EuclideanSphere (d + 1)) :
    sphericalPotential f ω y ≤ sphericalPotential f ω x := by
  obtain ⟨hq_deg, hq_eq, hq_le, _⟩ := stiff_hermite_poly_props hd hω.one_le hf hf_diff hf_conv
  rw [sphericalPotential_eq_innerPotential, sphericalPotential_eq_innerPotential]
  exact innerPotential_le_of_poly_le hd hq_eq hq_le hω.isSphericalDesignSet hq_deg
    (dotProductSet_eq_gegenbauerRoots_of_isStiffConfig hd hω hy).subset x

/-- **Theorem 4.3 (Part 2, strict uniqueness)**: under the hypotheses of Theorem 4.3, if
$f^{(2m - 2)}$ is strictly convex on $(0, 4)$, then any point $z \notin \mathcal{D}_m(\omega)$ has
strictly larger potential than every $y \in \mathcal{D}_m(\omega)$. -/
theorem sphericalPotential_lt_of_not_mem_dualConfig_of_isStiffConfig {d m : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 2),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 2) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig m ω)
    {y : EuclideanSphere (d + 1)} (hy : y ∈ dualConfig m ω)
    {z : EuclideanSphere (d + 1)} (hz : z ∉ dualConfig m ω) :
    sphericalPotential f ω y < sphericalPotential f ω z := by
  obtain ⟨hq_deg, hq_eq, hq_le, hq_lt⟩ :=
    stiff_hermite_poly_props hd hω.one_le hf hf_diff hf_sconv.convexOn
  have hz_not_sub : ¬ dotProductSet z ω ⊆ Finset.univ.image (gegenbauerRoot d m) := by
    intro hsub
    have hcard_A : (Finset.univ.image (gegenbauerRoot d m)).card = m := by
      rw [Finset.card_image_of_injective _ (strictMono_gegenbauerRoot hd m).injective,
        Finset.card_univ, Fintype.card_fin]
    exact hz (mem_dualConfig.mpr (hcard_A ▸ Finset.card_le_card hsub))
  rw [sphericalPotential_eq_innerPotential, sphericalPotential_eq_innerPotential]
  exact innerPotential_lt_of_poly_lt hd hq_eq hq_le (hq_lt hf_sconv) hω.isSphericalDesignSet
    hq_deg (dotProductSet_eq_gegenbauerRoots_of_isStiffConfig hd hω hy).subset hz_not_sub

/-- **Theorem 4.3 (Part 2, minimizer characterization)**: when $f^{(2m - 2)}$ is strictly convex on
$(0, 4)$, every global minimizer of $p_f(\cdot, \omega)$ for an $m$-stiff configuration $\omega$
belongs to $\mathcal{D}_m(\omega)$. -/
theorem mem_dualConfig_of_isMin_of_isStiffConfig {d m : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 2),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 2) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig m ω)
    {z : EuclideanSphere (d + 1)}
    (hmin : ∀ x : EuclideanSphere (d + 1), sphericalPotential f ω z ≤ sphericalPotential f ω x) :
    z ∈ dualConfig m ω := by
  by_contra hz
  obtain ⟨y, hy⟩ := hω.dualConfig_nonempty
  have hlt := sphericalPotential_lt_of_not_mem_dualConfig_of_isStiffConfig hd hf hf_diff hf_sconv
    hω hy hz
  exact not_lt_of_ge (hmin y) hlt

/-- **Theorem 4.3 (exact minimizer set equivalence)**: under strict convexity of $f^{(2m - 2)}$,
a point $z \in S^d$ attains `minPotential f ω` iff $z \in \mathcal{D}_m(\omega)$. -/
theorem eq_minPotential_iff_mem_dualConfig_of_isStiffConfig {d m : ℕ}
    (hd : 1 ≤ d) {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 2),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 2) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig m ω)
    (z : EuclideanSphere (d + 1)) :
    sphericalPotential f ω z = minPotential f ω ↔ z ∈ dualConfig m ω := by
  rw [sphericalPotential_eq_minPotential_iff]
  exact ⟨mem_dualConfig_of_isMin_of_isStiffConfig hd hf hf_diff hf_sconv hω,
    fun hz ↦ sphericalPotential_le_of_isStiffConfig hd hf hf_diff hf_sconv.convexOn hω hz⟩

/-- Every point in $\mathcal{D}_m(\omega)$ for an $m$-stiff configuration $\omega \subset S^d$
($d \ge 1$) is a universal minimum of $\omega$. -/
theorem isUniversalMinimum_of_isStiffConfig {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig m ω)
    {y : EuclideanSphere (d + 1)} (hy : y ∈ dualConfig m ω) :
    IsUniversalMinimum ω y := by
  rw [isUniversalMinimum_iff]
  intro f hf x
  have hm1 := hω.one_le
  have hconv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 2) (fun u ↦ (f u).toReal)) := by
    rw [show 2 * m - 2 = 2 * (m - 1) by omega]
    exact hf.convexOn_iteratedDeriv_even (m - 1)
  exact sphericalPotential_le_of_isStiffConfig hd hf.isPotentialFunction
    (fun k _ ↦ hf.differentiableOn_iteratedDeriv k) hconv hω hy x

/-- **Equation `\eqref{e1}`**: under the hypotheses of Theorem 4.3, the global minimum value of
$p_f(\cdot, \omega)$ for an $m$-stiff configuration $\omega \subset S^d$ equals
$\sum_{j : \mathrm{Fin}\,m} M_j f(2 - 2\kappa_j^m)$ (evaluated at any $y \in \mathcal{D}_m(\omega)$,
where $M_j = a_0(\varphi_j)|\omega|$ is independent of $y$). -/
theorem minPotential_eq_sum_gegenbauerRoots_of_isStiffConfig {d m : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 2),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 2) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStiffConfig m ω)
    {y : EuclideanSphere (d + 1)} (hy : y ∈ dualConfig m ω) :
    minPotential f ω =
      ∑ j : Fin m, dotProductFreq y ω (gegenbauerRoot d m j) •
        f (2 - 2 * gegenbauerRoot d m j) := by
  have hmin : sphericalPotential f ω y = minPotential f ω :=
    (sphericalPotential_eq_minPotential_iff f ω y).mpr
      (sphericalPotential_le_of_isStiffConfig hd hf hf_diff hf_conv hω hy)
  rw [← hmin, sphericalPotential_eq_innerPotential, innerPotential_def,
    sum_comp_inner_eq_sum_dotProductFreq y ω (fun t ↦ f (2 - 2 * t)),
    dotProductSet_eq_gegenbauerRoots_of_isStiffConfig hd hω hy,
    Finset.sum_image (fun a _ b _ hab ↦ (strictMono_gegenbauerRoot hd m).injective hab)]

/-! ### 3. Theorem 4.5 (Universal Minima of Strongly $m$-Sharp Configurations) -/

private lemma neg_offDiag_insert_neg_one_setup {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig m ω) :
    let S := insert (-1 : ℝ) ((offDiagDotProducts ω).image Neg.neg)
    S.card = m + 1 ∧ (-1 : ℝ) ∈ S ∧ (∀ u ∈ S, -1 ≤ u ∧ u < 1) := by
  classical
  have hm1_not : (-1 : ℝ) ∉ offDiagDotProducts ω := by
    intro hm1
    obtain ⟨x, hx, y, hy, _, hxy⟩ := mem_offDiagDotProducts.mp hm1
    exact no_antipodal_pair_of_isStronglySharpConfig hd hω x hx y hy
      ((inner_eq_neg_one_iff_antipodalPoint x y).mp hxy)
  have h1_not : (1 : ℝ) ∉ offDiagDotProducts ω := by
    intro h1
    obtain ⟨x, _, y, _, hne, hxy⟩ := mem_offDiagDotProducts.mp h1
    exact hne ((inner_eq_one_iff x y).mp hxy)
  have hoff_Ioo : ∀ τ ∈ offDiagDotProducts ω, τ ∈ Ioo (-1 : ℝ) 1 := by
    intro τ hτ
    obtain ⟨x, _, y, _, _, rfl⟩ := mem_offDiagDotProducts.mp hτ
    have hIcc := inner_mem_Icc x y
    exact ⟨lt_of_le_of_ne hIcc.1 fun h ↦ hm1_not (h ▸ hτ),
      lt_of_le_of_ne hIcc.2 fun h ↦ h1_not (h ▸ hτ)⟩
  have hm1_not_img : (-1 : ℝ) ∉ (offDiagDotProducts ω).image Neg.neg := by
    intro hm1
    obtain ⟨τ, hτ, hneg⟩ := Finset.mem_image.mp hm1
    have h1 : τ = 1 := by linarith
    exact h1_not (h1 ▸ hτ)
  dsimp only
  refine ⟨?_, Finset.mem_insert_self (-1 : ℝ) _, ?_⟩
  · rw [Finset.card_insert_of_notMem hm1_not_img,
      Finset.card_image_of_injective _ neg_injective,
      hω.isSharpConfig.card_offDiagDotProducts]
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu_img
    · exact ⟨le_rfl, by norm_num⟩
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hu_img
      have hτ_oo := hoff_Ioo τ hτ
      exact ⟨by linarith [hτ_oo.2], by linarith [hτ_oo.1]⟩

private lemma dotProductSet_antipodal_subset {D : ℕ} {ω : Finset (EuclideanSphere D)}
    {y : EuclideanSphere D} (hy : y ∈ antipodalConfig ω) :
    dotProductSet y ω ⊆ insert (-1 : ℝ) ((offDiagDotProducts ω).image Neg.neg) := by
  classical
  have hy' : antipodalPoint y ∈ ω := mem_antipodalConfig.mp hy
  intro t ht
  obtain ⟨x, hx, rfl⟩ := mem_dotProductSet.mp ht
  by_cases hxy : antipodalPoint y = x
  · have hneg1 : ⟪(y : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ = -1 := by
      rw [inner_eq_neg_one_iff_antipodalPoint, ← hxy, antipodalPoint_antipodalPoint]
    rw [hneg1]
    exact Finset.mem_insert_self (-1 : ℝ) _
  · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
    refine ⟨⟪(antipodalPoint y : EuclideanSpace ℝ (Fin D)),
      (x : EuclideanSpace ℝ (Fin D))⟫_ℝ,
      mem_offDiagDotProducts.mpr ⟨antipodalPoint y, hy', x, hx, hxy, rfl⟩, ?_⟩
    rw [coe_antipodalPoint, inner_neg_left, neg_neg]

private lemma stronglySharp_hermite_poly_props {d m : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 1),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 1) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig m ω) :
    let S : Finset ℝ := insert (-1 : ℝ) ((offDiagDotProducts ω).image Neg.neg)
    let g : ℝ → EReal := fun u ↦ f (2 - 2 * u)
    ∃ q : ℝ[X], q.natDegree ≤ 2 * m ∧
      (∀ u ∈ S, ((q.eval u : ℝ) : EReal) = g u) ∧
      (∀ u ∈ Icc (-1 : ℝ) 1, ((q.eval u : ℝ) : EReal) ≤ g u) ∧
      (StrictConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 1) (fun u ↦ (f u).toReal)) →
        ∀ u ∈ Icc (-1 : ℝ) 1, u ∉ S → ((q.eval u : ℝ) : EReal) < g u) := by
  classical
  have hm1 : 1 ≤ m := hω.isSharpConfig.one_le
  set g : ℝ → EReal := fun u ↦ f (2 - 2 * u)
  obtain ⟨hf0, hf_fin, hf_cont, hf_lim⟩ := (isPotentialFunction_iff f).mp hf
  obtain ⟨hg1, hg_fin, hg_cont, hg_lim⟩ :=
    ereal_comp_two_sub_two_mul_props hf0 hf_fin hf_cont hf_lim
  have hg_toReal : (fun u ↦ (g u).toReal) = fun u ↦ (f (2 - 2 * u)).toReal := rfl
  have hL_eq : 2 * (m + 1) - 2 - 1 = 2 * m - 1 := by omega
  have hg_diff : ∀ k < max 1 (2 * (m + 1) - 2 - 1),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (g u).toReal)) (Ioo (-1 : ℝ) 1) := by
    rw [hL_eq]
    simpa [hg_toReal] using differentiableOn_iteratedDeriv_comp_two_sub_two_mul hf_diff
  have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
  have hg_conv : ConvexOn ℝ (Ioo (-1 : ℝ) 1)
      (iteratedDeriv (2 * (m + 1) - 2 - 1) (fun u ↦ (g u).toReal)) := by
    rw [hL_eq]
    simpa [hg_toReal] using convexOn_iteratedDeriv_comp_two_sub_two_mul_of_odd hodd hf_conc
  let S : Finset ℝ := insert (-1 : ℝ) ((offDiagDotProducts ω).image Neg.neg)
  obtain ⟨hS_card, hm1_S, hS_bounds⟩ := neg_offDiag_insert_neg_one_setup hd hω
  let e := S.orderEmbOfFin hS_card
  let t : Fin (m + 1) → ℝ := fun i ↦ e i
  have ht_mono : StrictMono t := e.strictMono
  have ht_mem : ∀ i : Fin (m + 1), t i ∈ S := fun i ↦ S.orderEmbOfFin_mem hS_card i
  have ht_upper : t ⟨m + 1 - 1, by omega⟩ < 1 := (hS_bounds _ (ht_mem _)).2
  have ht_lower : (1 : ℕ) = 1 → t ⟨0, by omega⟩ = -1 := fun _ ↦ by
    have hge : (-1 : ℝ) ≤ t ⟨0, by omega⟩ := (hS_bounds _ (ht_mem _)).1
    have hrange : (-1 : ℝ) ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin S hS_card]; exact hm1_S
    obtain ⟨i, hi⟩ := hrange
    have hle : t ⟨0, by omega⟩ ≤ t i := ht_mono.monotone (Fin.zero_le i)
    have hti : t i = -1 := hi
    linarith
  refine ⟨endpointHermitePoly 1 t (fun u ↦ (g u).toReal), ?_, ?_, ?_, ?_⟩
  · have h : (endpointHermitePoly 1 t (fun u ↦ (g u).toReal)).natDegree ≤ 2 * (m + 1) - 1 - 1 :=
      natDegree_endpointHermitePoly_le (ν := 1) (n := m + 1) (Or.inr rfl) (by omega) t
        (fun u ↦ (g u).toReal)
    omega
  · intro u hu
    have hrange : u ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S hS_card]; exact hu
    obtain ⟨i, rfl⟩ := hrange
    have hi_Ico : t i ∈ Ico (-1 : ℝ) 1 := hS_bounds _ (ht_mem i)
    change (((endpointHermitePoly 1 t (fun u ↦ (g u).toReal)).eval (t i) : ℝ) : EReal) = g (t i)
    rw [eval_endpointHermitePoly 1 t _ i,
      EReal.coe_toReal (hg_fin _ hi_Ico).2 (hg_fin _ hi_Ico).1]
  · exact endpointHermitePoly_le_of_convexOn_iteratedDeriv (Or.inr rfl) (by omega) ht_mono
      ht_upper (fun h ↦ absurd h (by omega)) ht_lower hg1 hg_fin hg_cont hg_lim hg_diff hg_conv
  · intro hf_sconc u hu huS
    have hg_sconv : StrictConvexOn ℝ (Ioo (-1 : ℝ) 1)
        (iteratedDeriv (2 * (m + 1) - 2 - 1) (fun u ↦ (g u).toReal)) := by
      rw [hL_eq]
      simpa [hg_toReal] using
        strictConvexOn_iteratedDeriv_comp_two_sub_two_mul_of_odd hodd hf_sconc
    refine endpointHermitePoly_lt_of_strictConvexOn_iteratedDeriv (Or.inr rfl) (by omega) ht_mono
      ht_upper (fun h ↦ absurd h (by omega)) ht_lower hg1 hg_fin hg_cont hg_lim hg_diff hg_sconv
      u hu ?_
    rintro ⟨i, rfl⟩
    exact huS (ht_mem i)

/-- **Theorem 4.5 (Part 1, existence of minima on $-\omega$)**: for $d, m \ge 1$, a potential
function $f$ differentiable on $(0, 4)$ with concave derivative $f^{(2m - 1)}$ on $(0, 4)$, and a
strongly $m$-sharp configuration $\omega \subset S^d$, the potential $p_f(\cdot, \omega)$ attains
its absolute minimum over $S^d$ at every point $y \in -\omega$. -/
theorem sphericalPotential_le_of_isStronglySharpConfig {d m : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 1),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 1) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig m ω)
    {y : EuclideanSphere (d + 1)} (hy : y ∈ antipodalConfig ω)
    (x : EuclideanSphere (d + 1)) :
    sphericalPotential f ω y ≤ sphericalPotential f ω x := by
  obtain ⟨q, hq_deg, hq_eq, hq_le, _⟩ :=
    stronglySharp_hermite_poly_props hd hf hf_diff hf_conc hω
  rw [sphericalPotential_eq_innerPotential, sphericalPotential_eq_innerPotential]
  exact innerPotential_le_of_poly_le hd hq_eq hq_le hω.isSphericalDesignSet hq_deg
    (dotProductSet_antipodal_subset hy) x

/-- **Theorem 4.5 (Part 2, strict uniqueness)**: under the hypotheses of Theorem 4.5, if
$f^{(2m - 1)}$ is strictly concave on $(0, 4)$, then any point $z \notin -\omega$ has strictly
larger potential than every $y \in -\omega$. -/
theorem sphericalPotential_lt_of_not_mem_antipodalConfig_of_isStronglySharpConfig {d m : ℕ}
    (hd : 1 ≤ d) {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 1),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconc : StrictConcaveOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 1) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig m ω)
    {y : EuclideanSphere (d + 1)} (hy : y ∈ antipodalConfig ω)
    {z : EuclideanSphere (d + 1)} (hz : z ∉ antipodalConfig ω) :
    sphericalPotential f ω y < sphericalPotential f ω z := by
  classical
  obtain ⟨q, hq_deg, hq_eq, hq_le, hq_lt⟩ :=
    stronglySharp_hermite_poly_props hd hf hf_diff hf_sconc.concaveOn hω
  let S : Finset ℝ := insert (-1 : ℝ) ((offDiagDotProducts ω).image Neg.neg)
  obtain ⟨hS_card, hm1_S, _⟩ := neg_offDiag_insert_neg_one_setup hd hω
  have hz_not_sub : ¬ dotProductSet z ω ⊆ S := by
    intro hsub
    have hm1_not_z : (-1 : ℝ) ∉ dotProductSet z ω := by
      intro hm1
      obtain ⟨w, hw, hzw⟩ := mem_dotProductSet.mp hm1
      have hzeq : antipodalPoint z = w := by
        rw [(inner_eq_neg_one_iff_antipodalPoint z w).mp hzw, antipodalPoint_antipodalPoint]
      exact hz (mem_antipodalConfig.mpr (hzeq ▸ hw))
    have hsub_erase : dotProductSet z ω ⊆ S.erase (-1 : ℝ) :=
      Finset.subset_erase.mpr ⟨hsub, hm1_not_z⟩
    have hz_dual : z ∈ dualConfig m ω := by
      rw [mem_dualConfig]
      calc (dotProductSet z ω).card
          ≤ (S.erase (-1 : ℝ)).card := Finset.card_le_card hsub_erase
        _ = m := by rw [Finset.card_erase_of_mem hm1_S, hS_card]; omega
    have hempty := dualConfig_eq_empty_of_isStronglySharpConfig hd hω
    rw [hempty] at hz_dual
    exact hz_dual
  rw [sphericalPotential_eq_innerPotential, sphericalPotential_eq_innerPotential]
  exact innerPotential_lt_of_poly_lt hd hq_eq hq_le (hq_lt hf_sconc) hω.isSphericalDesignSet
    hq_deg (dotProductSet_antipodal_subset hy) hz_not_sub

/-- **Theorem 4.5 (Part 2, minimizer characterization)**: when $f^{(2m - 1)}$ is strictly concave
on $(0, 4)$, every global minimizer of $p_f(\cdot, \omega)$ for a strongly $m$-sharp configuration
$\omega$ belongs to $-\omega$. -/
theorem mem_antipodalConfig_of_isMin_of_isStronglySharpConfig {d m : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 1),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconc : StrictConcaveOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 1) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig m ω)
    {z : EuclideanSphere (d + 1)}
    (hmin : ∀ x : EuclideanSphere (d + 1), sphericalPotential f ω z ≤ sphericalPotential f ω x) :
    z ∈ antipodalConfig ω := by
  by_contra hz
  obtain ⟨w, hw⟩ := hω.isSphericalDesignSet.nonempty
  have hy : antipodalPoint w ∈ antipodalConfig ω :=
    mem_antipodalConfig.mpr (by simpa using hw)
  have hlt := sphericalPotential_lt_of_not_mem_antipodalConfig_of_isStronglySharpConfig hd hf
    hf_diff hf_sconc hω hy hz
  exact not_lt_of_ge (hmin (antipodalPoint w)) hlt

/-- **Theorem 4.5 (exact minimizer set equivalence)**: under strict concavity of $f^{(2m - 1)}$,
a point $z \in S^d$ attains `minPotential f ω` iff $z \in -\omega$. -/
theorem eq_minPotential_iff_mem_antipodalConfig_of_isStronglySharpConfig
    {d m : ℕ} (hd : 1 ≤ d) {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 1),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconc : StrictConcaveOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 1) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig m ω)
    (z : EuclideanSphere (d + 1)) :
    sphericalPotential f ω z = minPotential f ω ↔ z ∈ antipodalConfig ω := by
  rw [sphericalPotential_eq_minPotential_iff]
  exact ⟨mem_antipodalConfig_of_isMin_of_isStronglySharpConfig hd hf hf_diff hf_sconc hω,
    fun hz ↦ sphericalPotential_le_of_isStronglySharpConfig hd hf hf_diff hf_sconc.concaveOn hω hz⟩

/-- Every point of $-\omega$ for a strongly $m$-sharp configuration $\omega \subset S^d$ ($d \ge 1$)
is a universal minimum of $\omega$. -/
theorem isUniversalMinimum_of_isStronglySharpConfig {d m : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig m ω)
    {y : EuclideanSphere (d + 1)} (hy : y ∈ antipodalConfig ω) :
    IsUniversalMinimum ω y := by
  rw [isUniversalMinimum_iff]
  intro f hf x
  have hm1 := hω.isSharpConfig.one_le
  have hconc : ConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 1) (fun u ↦ (f u).toReal)) := by
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega]
    exact hf.concaveOn_iteratedDeriv_odd (m - 1)
  exact sphericalPotential_le_of_isStronglySharpConfig hd hf.isPotentialFunction
    (fun k _ ↦ hf.differentiableOn_iteratedDeriv k) hconc hω hy x

/-- **Equation `\eqref{e2}`**: under the hypotheses of Theorem 4.5, the global minimum value of
$p_f(\cdot, \omega)$ for a strongly $m$-sharp configuration $\omega \subset S^d$ equals
$f(4) + \sum_{j : \mathrm{Fin}\,m} M_j f(2 + 2 t_j)$, where $t_j$ are the zeros of
$J_m^{(d/2, d/2 - 1)}$ and $M_j$ are their universal frequencies in $D(z, \omega)$ for any
$z \in \omega$. -/
theorem minPotential_eq_sum_jacobiZeros_of_isStronglySharpConfig {d m : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 1),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 1) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig m ω)
    {z : EuclideanSphere (d + 1)} (hz : z ∈ ω) :
    minPotential f ω =
      f 4 + ∑ j : Fin m,
        dotProductFreq z ω (jacobiZero ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m j) •
          f (2 + 2 * jacobiZero ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m j) := by
  classical
  have hy : antipodalPoint z ∈ antipodalConfig ω :=
    mem_antipodalConfig.mpr (by simpa using hz)
  have hmin : sphericalPotential f ω (antipodalPoint z) = minPotential f ω :=
    (sphericalPotential_eq_minPotential_iff f ω (antipodalPoint z)).mpr
      (sphericalPotential_le_of_isStronglySharpConfig hd hf hf_diff hf_conc hω hy)
  have hαp : -1 < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith
  have hβp : -1 < (d : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith
  have hdot : dotProductSet z ω =
      insert (1 : ℝ) (Finset.univ.image (jacobiZero ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m)) := by
    have h1 : (1 : ℝ) ∈ dotProductSet z ω :=
      mem_dotProductSet.mpr ⟨z, hz, (inner_eq_one_iff z z).mpr rfl⟩
    rw [← Finset.insert_erase h1,
      (offDiagDotProducts_eq_jacobiZeros_of_isStronglySharpConfig hd hω hz).1]
  have h1_not : (1 : ℝ) ∉ Finset.univ.image (jacobiZero ((d : ℝ) / 2) ((d : ℝ) / 2 - 1) m) := by
    intro h1
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
    exact (jacobiZero_mem_Ioo hαp hβp m k).2.ne hk
  rw [← hmin, sphericalPotential_eq_innerPotential, innerPotential_def]
  have hinner : ∑ x ∈ ω, f (2 - 2 * ⟪(antipodalPoint z : EuclideanSpace ℝ (Fin (d + 1))),
        (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ) =
      ∑ x ∈ ω, f (2 + 2 * ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
        (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [coe_antipodalPoint, inner_neg_left]; congr 1; ring
  rw [hinner, sum_comp_inner_eq_sum_dotProductFreq z ω (fun t ↦ f (2 + 2 * t)), hdot,
    Finset.sum_insert h1_not, dotProductFreq_self_eq_one hz, one_smul,
    show (2 : ℝ) + 2 * 1 = 4 by ring,
    Finset.sum_image (fun a _ b _ hab ↦ (strictMono_jacobiZero hαp hβp m).injective hab)]

end Papers.arxiv_2212_04594

end
