module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. V. Dovbush, "Schottky's theorem in
   $\mathbb{C}^n$", arXiv:2212.14579 (v1), https://arxiv.org/abs/2212.14579v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14579.Defs
public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicSpace

import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.Analysis.SeveralComplexVariables.Marty

/-!
# Normal Families and Schottky's Theorem in Bounded Domains of $\mathbb{C}^n$

Formalization of P. V. Dovbush, *"Schottky's theorem in $\mathbb{C}^n$"* (`arXiv:2212.14579v1`,
lines 56–108), establishing under standard Lean axioms the qualitative several-complex-variables
Schottky theorem on bounded domains $\Omega \subset \mathbb{C}^n$ via Montel's normality
criterion and compact-exhaustion properties of normal families.

## Main declarations

* `mem_holomorphicFunctionsOn_of_mem_omittingTwoFamily`,
  `IsNormalFamilyIn.subset_holomorphicFunctionsOn`, `infDist_frontier_eq_boundaryDist`,
  `mem_innerThickening_iff_infDist_frontier`: bridges to `Complex.holomorphicFunctionsOn` and
  equality `Metric.infDist z (frontier Ω) = Metric.boundaryDist Ω z` on open sets.
* `subsingleton_compl_range_of_differentiable_normed`, `isNormalFamilyOn_of_omits_two`,
  `isNormalFamilyIn_of_omits_two`, `isNormalFamilyIn_omittingTwoFamily`: multivariate Picard's
  Little Theorem and Montel's Great Theorem (`[DP1, Theorem 1.4]`).
* `uniformlyBoundedOn_isCompact_of_isNormalFamilyIn`: Lemma 0.2 (`\label{lem}`, lines 80–99).
* `schottky_bounded_domain`, `schottky_bounded_domain_infDist_frontier`,
  `schottky_bounded_domain_of_val`, `nonempty_frontier_of_isOpen_isBounded`,
  `boundaryDist_pos_of_mem`, `schottky_bounded_domain_nonempty_locus`: Theorem 0.1
  (`\label{shottkygf}`, eq. `(0.1)` `\label{eq1}`, lines 66–77 & 101–106).
* `not_schottky_unbounded_upperHalfPlane`, `exists_schottky_bounded_domain_witness_finTwo`:
  sharpness of boundedness on the upper half-plane and non-vacuity witness on the unit ball of
  $\mathbb{C}^2$.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2212_14579

/-! ### Holomorphic space and frontier-distance bridges -/

section HolomorphicSpaceAndFrontierDist

/-- Every function in `omittingTwoFamily Ω` restricts to an element of the canonical holomorphic
function space `Complex.holomorphicFunctionsOn E Ω`. -/
theorem mem_holomorphicFunctionsOn_of_mem_omittingTwoFamily
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {f : E → ℂ} (hf : f ∈ omittingTwoFamily Ω) :
    (⟨fun z : Ω ↦ f z, (mem_omittingTwoFamily_iff.mp hf).1.continuousOn.domRestrict⟩ : C(Ω, ℂ)) ∈
      Complex.holomorphicFunctionsOn E Ω :=
  (Complex.mem_holomorphicFunctionsOn_iff_of_eqOn fun _ ↦ rfl).mpr
    (mem_omittingTwoFamily_iff.mp hf).1

/-- Every member of a normal family `ℱ` on `Ω` restricts to an element of the canonical
holomorphic function space `Complex.holomorphicFunctionsOn E Ω`. -/
theorem IsNormalFamilyIn.subset_holomorphicFunctionsOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ℱ : Set (E → ℂ)} {Ω : Set E} (hℱ : IsNormalFamilyIn ℱ Ω) :
    ∀ f ∈ ℱ, ∃ g ∈ Complex.holomorphicFunctionsOn E Ω, ∀ z : Ω, g.1 z = f z := by
  intro f hf
  have hdiff : DifferentiableOn ℂ f Ω := ((isNormalFamilyIn_iff ℱ Ω).mp hℱ).1 f hf
  exact ⟨⟨fun z : Ω ↦ f z, hdiff.continuousOn.domRestrict⟩,
    (Complex.mem_holomorphicFunctionsOn_iff_of_eqOn fun _ ↦ rfl).mpr hdiff, fun _ ↦ rfl⟩

private lemma exists_frontier_on_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {z w : E} (hz : z ∈ Ω) (hw : w ∉ Ω) :
    ∃ p ∈ frontier Ω, dist z p ≤ dist z w := by
  let γ : ℝ → E := fun t ↦ z + t • (w - z)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ Ω}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hz⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_nonneg : 0 ≤ t₀ := le_csSup hS_bdd h0S
  have ht₀_le_one : t₀ ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ ht ↦ ht.1.2
  refine ⟨γ t₀, ⟨Metric.mem_closure_iff.mpr fun r hr ↦ ?_, ?_⟩, ?_⟩
  · rcases eq_or_lt_of_le ht₀_nonneg with ht₀_zero | ht₀_pos
    · refine ⟨z, hz, ?_⟩
      have hpz : γ t₀ = z := by simp [γ, ← ht₀_zero]
      rwa [hpz, dist_self]
    · have hwz_pos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hw (h ▸ hz))
      obtain ⟨t, htS, ht_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩
        (sub_lt_self t₀ (lt_min ht₀_pos (div_pos hr hwz_pos)))
      have ht_le : t ≤ t₀ := le_csSup hS_bdd htS
      refine ⟨γ t, htS.2, ?_⟩
      have hsub : γ t₀ - γ t = (t₀ - t) • (w - z) := by dsimp [γ]; rw [sub_smul]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_le)]
      have hdiff_lt : t₀ - t < r / ‖w - z‖ := by linarith [min_le_right t₀ (r / ‖w - z‖)]
      exact (mul_lt_mul_of_pos_right hdiff_lt hwz_pos).trans_eq (div_mul_cancel₀ r hwz_pos.ne')
  · rw [hΩ.interior_eq]
    intro hpΩ
    have ht₀_lt_one : t₀ < 1 := lt_of_le_of_ne ht₀_le_one fun h ↦ hw (by simpa [γ, h] using hpΩ)
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp
      (hγ_cont.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hpΩ))
    let δ : ℝ := min (ε / 2) ((1 - t₀) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr ht₀_lt_one))
    have ht₁_dist : dist (t₀ + δ) t₀ < ε := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      linarith [min_le_left (ε / 2) ((1 - t₀) / 2)]
    have ht₁S : t₀ + δ ∈ S :=
      ⟨⟨by linarith, by linarith [min_le_right (ε / 2) ((1 - t₀) / 2)]⟩, hε_ball ht₁_dist⟩
    linarith [le_csSup hS_bdd ht₁S]
  · have hsub : z - γ t₀ = (-t₀) • (w - z) := by dsimp [γ]; rw [neg_smul]; abel
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg ht₀_nonneg, norm_sub_rev]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₀_le_one

/-- For any open set `Ω` in a real normed space `E` and any `z ∈ Ω`, the metric infimum distance
`Metric.infDist z (frontier Ω)` coincides with the canonical boundary distance
`Metric.boundaryDist Ω z = Metric.infDist z Ωᶜ`. -/
theorem infDist_frontier_eq_boundaryDist
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {z : E} (hz : z ∈ Ω) :
    Metric.infDist z (frontier Ω) = Metric.boundaryDist Ω z := by
  by_cases hΩc : Ωᶜ.Nonempty
  · have ⟨w₀, hw₀⟩ := hΩc
    obtain ⟨p₀, hp₀, _⟩ := exists_frontier_on_segment hΩ hz hw₀
    have hfr_sub : frontier Ω ⊆ Ωᶜ := fun y hy hyΩ ↦ hy.2 (hΩ.interior_eq.symm ▸ hyΩ)
    refine le_antisymm ?_ ?_
    · rw [Metric.boundaryDist_def, Metric.le_infDist hΩc]
      intro w hw
      obtain ⟨p, hp, hdist⟩ := exists_frontier_on_segment hΩ hz hw
      exact (Metric.infDist_le_dist_of_mem hp).trans hdist
    · rw [Metric.boundaryDist_def]
      exact Metric.infDist_le_infDist_of_subset hfr_sub ⟨p₀, hp₀⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hΩc
    have hΩ_univ : Ω = Set.univ := Set.compl_empty_iff.mp hΩc
    subst hΩ_univ
    simp

/-- On an open set `Ω` in a real normed space `E`, membership in `innerThickening Ω ε` is
equivalent to `z ∈ Ω` and `ε ≤ Metric.infDist z (frontier Ω)`. -/
theorem mem_innerThickening_iff_infDist_frontier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ε : ℝ} {z : E} :
    z ∈ innerThickening Ω ε ↔ z ∈ Ω ∧ ε ≤ Metric.infDist z (frontier Ω) := by
  rw [mem_innerThickening_iff]
  exact and_congr_right fun hz ↦ by rw [infDist_frontier_eq_boundaryDist hΩ hz]

end HolomorphicSpaceAndFrontierDist

/-! ### Multivariate Picard's Little Theorem and Montel's Great Theorem -/

section MontelGreatTheorem

/-- **Multivariate Picard's Little Theorem**: for any non-constant entire scalar function
`g : E → ℂ` on a complex normed space `E`, the complement `(Set.range g)ᶜ` of its range contains at
most one complex value. -/
theorem subsingleton_compl_range_of_differentiable_normed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} (hg : Differentiable ℂ g) (hnc : ∃ z w : E, g z ≠ g w) :
    (Set.range g)ᶜ.Subsingleton := by
  obtain ⟨z, w, hzw⟩ := hnc
  let φ : ℂ → E := fun t ↦ z + t • (w - z)
  have hφ : Differentiable ℂ φ := (differentiable_id.smul_const (w - z)).const_add z
  have hsub := Complex.subsingleton_compl_range_of_differentiable (hg.comp hφ)
    ⟨0, 1, by simpa [φ] using hzw⟩
  exact fun a ha b hb ↦ hsub (fun ⟨t, ht⟩ ↦ ha ⟨φ t, ht⟩) (fun ⟨t, ht⟩ ↦ hb ⟨φ t, ht⟩)

private lemma rescaled_limit_omits_value
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    {φ : ℕ → ℕ} {ζ : ℕ → E} {ρ : ℕ → ℝ} {g : E → ℂ}
    (hmaps : ∀ R > 0, ∀ᶠ k in atTop, ∀ z ∈ ball (0 : E) R, ζ k + (ρ k : ℂ) • z ∈ U)
    (hg_diff : Differentiable ℂ g)
    (hg_nonconst : ¬ (∃ c : ℂ, ∀ z, g z = c))
    (hconv : TendstoLocallyUniformlyOn (fun k z ↦ f (φ k) (ζ k + (ρ k : ℂ) • z)) g atTop Set.univ)
    {v : ℂ} (homit_v : ∀ n, ∀ w ∈ U, f n w ≠ v) :
    ∀ z : E, g z ≠ v := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  have hz_ball : z ∈ ball (0 : E) R := by rw [mem_ball_zero_iff]; dsimp only [R]; linarith
  let F : ℕ → E → ℂ := fun k y ↦ f (φ k) (ζ k + (ρ k : ℂ) • y)
  have hF_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : E) R) := by
    filter_upwards [hmaps R hR] with k hk y hy
    have hyU : ζ k + (ρ k : ℂ) • y ∈ U := hk y hy
    exact (((hf (φ k)) _ hyU).differentiableAt (hU.mem_nhds hyU) |>.comp y
      ((differentiableAt_id.const_smul (ρ k : ℂ)).const_add (ζ k))).differentiableWithinAt
  have hF_ne : ∃ᶠ k in atTop, ∀ y ∈ ball (0 : E) R, F k y ≠ v :=
    ((hmaps R hR).mono fun k hk y hy ↦ homit_v (φ k) _ (hk y hy)).frequently
  rcases Complex.hurwitz_forall_ne_or_forall_eq isOpen_ball
    (convex_ball (0 : E) R).isPreconnected hF_diff (hconv.mono (subset_univ _)) hF_ne with
      havoid | hconst_ball
  · exact havoid z hz_ball
  · have hev : g =ᶠ[𝓝 (0 : E)] fun _ ↦ v :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR)) hconst_ball
    have hall := Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn isOpen_univ
      isPreconnected_univ hg_diff.differentiableOn (mem_univ 0) hev
    exact (hg_nonconst ⟨v, fun y ↦ hall y (mem_univ y)⟩).elim

/-- **Montel's Great Theorem on Proper Complex Normed Spaces**: any sequence `f : ℕ → E → ℂ` of
scalar holomorphic functions on an open preconnected subset `U` of a proper complex normed space `E`
omitting two distinct complex values `w₀ ≠ w₁` on `U` forms a normal family on `U`. -/
theorem isNormalFamilyOn_of_omits_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    {f : ℕ → E → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    {w₀ w₁ : ℂ} (hw : w₀ ≠ w₁)
    (homit : ∀ n, ∀ z ∈ U, f n z ≠ w₀ ∧ f n z ≠ w₁) :
    Complex.IsNormalFamilyOn f U := by
  by_contra hnot
  obtain ⟨_, φ, ζ, ρ, g, _, _, _, _, _, hmaps, hg_diff, hg_nonconst, hconv, _, _⟩ :=
    Complex.zalcman_lemma hU hconn hf hnot
  have hg_ne₀ := rescaled_limit_omits_value hU hf hmaps hg_diff hg_nonconst hconv
    (fun n w hwU ↦ (homit n w hwU).1)
  have hg_ne₁ := rescaled_limit_omits_value hU hf hmaps hg_diff hg_nonconst hconv
    (fun n w hwU ↦ (homit n w hwU).2)
  have hnc : ∃ z w : E, g z ≠ g w := by
    by_contra hall; push Not at hall; exact hg_nonconst ⟨g 0, fun z ↦ hall z 0⟩
  have hsub := subsingleton_compl_range_of_differentiable_normed hg_diff hnc
  exact hw (hsub (fun ⟨z, hz⟩ ↦ hg_ne₀ z hz) (fun ⟨z, hz⟩ ↦ hg_ne₁ z hz))

/-- Set-based form of Montel's Great Theorem on any open preconnected subset `U` of a proper complex
normed space `E`: a family `ℱ` of holomorphic functions on `U` omitting two distinct complex values
`w₀ ≠ w₁` is normal in `U`. -/
theorem isNormalFamilyIn_of_omits_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {ℱ : Set (E → ℂ)} {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hholo : ∀ f ∈ ℱ, DifferentiableOn ℂ f U) {w₀ w₁ : ℂ} (hw : w₀ ≠ w₁)
    (homit : ∀ f ∈ ℱ, ∀ z ∈ U, f z ≠ w₀ ∧ f z ≠ w₁) :
    IsNormalFamilyIn ℱ U :=
  isNormalFamilyIn_of_forall_isNormalFamilyOn hholo fun u hu ↦
    isNormalFamilyOn_of_omits_two hU hconn (fun j ↦ hholo (u j) (hu j)) hw
      fun j ↦ homit (u j) (hu j)

/-- **Montel's Normality Theorem on Domains in $\mathbb{C}^n$**: on any open preconnected domain
`Ω ⊆ EuclideanSpace ℂ (Fin n)`, the family `omittingTwoFamily Ω` of scalar holomorphic functions
omitting `0` and `1` is normal in `Ω`. -/
theorem isNormalFamilyIn_omittingTwoFamily {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) :
    IsNormalFamilyIn (omittingTwoFamily Ω) Ω :=
  isNormalFamilyIn_of_omits_two hΩ_open hΩ_conn
    (fun _ hf ↦ (mem_omittingTwoFamily_iff.mp hf).1) zero_ne_one
    (fun _ hf ↦ (mem_omittingTwoFamily_iff.mp hf).2)

end MontelGreatTheorem

/-! ### Pointwise-bounded normal families and Schottky's theorem on bounded domains -/

section SchottkyBoundedDomain

/-- **Uniform boundedness on compact subsets for pointwise-bounded normal families**: if `ℱ` is a
normal family of holomorphic functions in `Ω ⊆ E` and `‖f a‖ < M` at a point `a ∈ Ω` for every
`f ∈ ℱ`, then `ℱ` is uniformly bounded on every compact subset `K ⊆ Ω`. -/
theorem uniformlyBoundedOn_isCompact_of_isNormalFamilyIn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ℱ : Set (E → ℂ)} {Ω : Set E}
    (hℱ : IsNormalFamilyIn ℱ Ω) {a : E} (ha : a ∈ Ω)
    {M : ℝ} (hpt : ∀ f ∈ ℱ, ‖f a‖ < M)
    {K : Set E} (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∃ C > 0, ∀ f ∈ ℱ, ∀ z ∈ K, ‖f z‖ < C := by
  by_contra hunb
  push Not at hunb
  choose u hu_mem z hzK hnorm_ge using fun k : ℕ ↦ hunb ((k : ℝ) + 1) (by positivity)
  let K' : Set E := insert a K
  have hK'Ω : K' ⊆ Ω := insert_subset ha hKΩ
  have hK'_cpt : IsCompact K' := hK.insert a
  obtain ⟨hholo, hnorm⟩ := (isNormalFamilyIn_iff ℱ Ω).mp hℱ
  obtain ⟨φ, hφ, ⟨g, _, hconv⟩ | hdiv⟩ := hnorm u hu_mem
  · obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      Metric.tendstoUniformlyOn_iff.mp (hconv K' hK'Ω hK'_cpt) 1 zero_lt_one
    obtain ⟨B, hB⟩ := hK'_cpt.exists_bound_of_continuousOn
      ((hholo _ (hu_mem (φ N))).continuousOn.mono hK'Ω)
    let k : ℕ := max N (Nat.ceil (max (B + 2) 0))
    have hzk' : z (φ k) ∈ K' := subset_insert a K (hzK (φ k))
    have hdN := hN N le_rfl _ hzk'
    have hdk := hN k (le_max_left _ _) _ hzk'
    have hub : ‖u (φ k) (z (φ k))‖ < B + 2 := by
      have htri : ‖u (φ k) (z (φ k))‖ ≤
          ‖u (φ N) (z (φ k))‖ + dist (u (φ k) (z (φ k))) (u (φ N) (z (φ k))) := by
        simpa [dist_eq_norm] using
          norm_add_le (u (φ N) (z (φ k))) (u (φ k) (z (φ k)) - u (φ N) (z (φ k)))
      have hd_sub : dist (u (φ k) (z (φ k))) (u (φ N) (z (φ k))) < 2 :=
        lt_of_le_of_lt (dist_triangle_left _ _ (g (z (φ k)))) (by linarith)
      linarith [hB (z (φ k)) hzk']
    have hceil : B + 2 ≤ (k : ℝ) := by
      calc B + 2 ≤ max (B + 2) 0 := le_max_left _ _
        _ ≤ (Nat.ceil (max (B + 2) 0) : ℝ) := Nat.le_ceil _
        _ ≤ (k : ℝ) := by exact_mod_cast le_max_right N _
    have hid_le : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
    linarith [hnorm_ge (φ k)]
  · obtain ⟨k, hk⟩ := eventually_atTop.mp (hdiv M K' hK'Ω hK'_cpt)
    linarith [hk k le_rfl a (mem_insert a K), hpt (u (φ k)) (hu_mem (φ k))]

/-- **Schottky's Theorem on Bounded Domains in $\mathbb{C}^n$**: let `Ω` be a bounded open connected
domain in `EuclideanSpace ℂ (Fin n)`, `a ∈ Ω`, `M : ℝ`, and `0 < ε`. There exists a constant
`C > 0` (depending only on `Ω`, `a`, `M`, and `ε`) such that every holomorphic function
`f : EuclideanSpace ℂ (Fin n) → ℂ` on `Ω` omitting `0` and `1` with `‖f a‖ < M` satisfies
`‖f z‖ < C` for all `z ∈ Ω` with `ε ≤ Metric.boundaryDist Ω z`. -/
theorem schottky_bounded_domain {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Ω) (M : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ f : EuclideanSpace ℂ (Fin n) → ℂ,
      DifferentiableOn ℂ f Ω → (∀ z ∈ Ω, f z ≠ 0 ∧ f z ≠ 1) → ‖f a‖ < M →
        ∀ z ∈ Ω, ε ≤ Metric.boundaryDist Ω z → ‖f z‖ < C := by
  let ℱ : Set (EuclideanSpace ℂ (Fin n) → ℂ) := {f ∈ omittingTwoFamily Ω | ‖f a‖ < M}
  have hℱ : IsNormalFamilyIn ℱ Ω :=
    (isNormalFamilyIn_omittingTwoFamily hΩ_open hΩ_conn.isPreconnected).mono_family
      fun _ hf ↦ hf.1
  obtain ⟨C, hC_pos, hC⟩ := uniformlyBoundedOn_isCompact_of_isNormalFamilyIn hℱ ha
    (fun _ hf ↦ hf.2) (innerThickening_subset Ω ε)
    (isCompact_innerThickening hΩ_bdd hε)
  exact ⟨C, hC_pos, fun f hf_diff hf_omit hfa z hzΩ hzε ↦
    hC f ⟨mem_omittingTwoFamily_iff.mpr ⟨hf_diff, hf_omit⟩, hfa⟩ z
      (mem_innerThickening_iff.mpr ⟨hzΩ, hzε⟩)⟩

/-- Frontier-distance formulation of `schottky_bounded_domain`: under `ε ≤ Metric.infDist z
(frontier Ω)`, every holomorphic function `f` on `Ω` omitting `0` and `1` with `‖f a‖ < M`
satisfies `‖f z‖ < C`. -/
theorem schottky_bounded_domain_infDist_frontier {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Ω) (M : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ f : EuclideanSpace ℂ (Fin n) → ℂ,
      DifferentiableOn ℂ f Ω → (∀ z ∈ Ω, f z ≠ 0 ∧ f z ≠ 1) → ‖f a‖ < M →
        ∀ z ∈ Ω, ε ≤ Metric.infDist z (frontier Ω) → ‖f z‖ < C := by
  obtain ⟨C, hC_pos, hC⟩ := schottky_bounded_domain hΩ_open hΩ_conn hΩ_bdd ha M hε
  refine ⟨C, hC_pos, fun f hf homit hfa z hzΩ hzε ↦ hC f hf homit hfa z hzΩ ?_⟩
  rwa [← infDist_frontier_eq_boundaryDist hΩ_open hzΩ]

/-- Pointwise-value specialization of `schottky_bounded_domain`: for fixed `w₀ : ℂ`, there exists a
constant `C > 0` depending only on `Ω`, `a`, `w₀`, and `ε` bounding `‖f z‖` on
`innerThickening Ω ε` for every holomorphic `f` on `Ω` omitting `0` and `1` with `f a = w₀`. -/
theorem schottky_bounded_domain_of_val {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Ω) (w₀ : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ f : EuclideanSpace ℂ (Fin n) → ℂ,
      DifferentiableOn ℂ f Ω → (∀ z ∈ Ω, f z ≠ 0 ∧ f z ≠ 1) → f a = w₀ →
        ∀ z ∈ Ω, ε ≤ Metric.boundaryDist Ω z → ‖f z‖ < C := by
  obtain ⟨C, hC_pos, hC⟩ :=
    schottky_bounded_domain hΩ_open hΩ_conn hΩ_bdd ha (‖w₀‖ + 1) hε
  exact ⟨C, hC_pos, fun f hf homit hfa ↦ hC f hf homit (by rw [hfa]; linarith)⟩

/-- In positive dimension `1 ≤ n`, every nonempty bounded open subset `Ω ⊆ EuclideanSpace ℂ (Fin n)`
has a nonempty frontier `frontier Ω`. -/
theorem nonempty_frontier_of_isOpen_isBounded {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Ω) :
    (frontier Ω).Nonempty := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hΩ_bdd
  let r : ℝ := max R 0 + 1
  have hr_pos : 0 < r := by positivity
  let y : EuclideanSpace ℂ (Fin n) := (r : ℂ) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hy_not_mem : y ∉ Ω := fun hyΩ ↦ by
    have hy_norm : ‖y‖ = r := by
      simp [y, norm_smul, abs_of_pos hr_pos]
    have hle := hR y hyΩ
    dsimp only [r] at hy_norm
    linarith [le_max_left R 0]
  obtain ⟨p, hp, _⟩ := exists_frontier_on_segment hΩ_open ha hy_not_mem
  exact ⟨p, hp⟩

/-- In positive dimension `1 ≤ n`, every point `a` of a bounded open set
`Ω ⊆ EuclideanSpace ℂ (Fin n)` lies at strictly positive boundary distance
`0 < Metric.boundaryDist Ω a`. -/
theorem boundaryDist_pos_of_mem {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Ω) :
    0 < Metric.boundaryDist Ω a := by
  have hfr_ne := nonempty_frontier_of_isOpen_isBounded hn hΩ_open hΩ_bdd ha
  have ha_not_fr : a ∉ frontier Ω := fun hfr ↦ hfr.2 (hΩ_open.interior_eq.symm ▸ ha)
  rw [← infDist_frontier_eq_boundaryDist hΩ_open ha]
  exact (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp ha_not_fr

/-- **Schottky's Theorem with Nonempty Interior Locus (`1 ≤ n`)**: on a bounded open connected
domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` with `1 ≤ n` and `a ∈ Ω`, `0 < Metric.boundaryDist Ω a` holds,
and for every sufficiently small `ε` (`0 < ε ≤ Metric.boundaryDist Ω a`), the locus
`innerThickening Ω ε` is nonempty (containing `a`) and admits a uniform Schottky bound `C > 0`. -/
theorem schottky_bounded_domain_nonempty_locus {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Ω) (M : ℝ) :
    0 < Metric.boundaryDist Ω a ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ Metric.boundaryDist Ω a →
        (innerThickening Ω ε).Nonempty ∧
          ∃ C > 0, ∀ f : EuclideanSpace ℂ (Fin n) → ℂ,
            DifferentiableOn ℂ f Ω → (∀ z ∈ Ω, f z ≠ 0 ∧ f z ≠ 1) → ‖f a‖ < M →
              ∀ z ∈ innerThickening Ω ε, ‖f z‖ < C := by
  refine ⟨boundaryDist_pos_of_mem hn hΩ_open hΩ_bdd ha, fun ε hε_pos hε_le ↦
    ⟨⟨a, mem_innerThickening_iff.mpr ⟨ha, hε_le⟩⟩, ?_⟩⟩
  obtain ⟨C, hC_pos, hC⟩ := schottky_bounded_domain hΩ_open hΩ_conn hΩ_bdd ha M hε_pos
  exact ⟨C, hC_pos, fun f hf homit hfa z hz ↦
    hC f hf homit hfa z (mem_innerThickening_iff.mp hz).1 (mem_innerThickening_iff.mp hz).2⟩

end SchottkyBoundedDomain

/-! ### Sharpness of boundedness and non-vacuity witness on $\mathbb{C}^2$ -/

section SharpnessAndWitnesses

/-- **Sharpness of the bounded-domain hypothesis**: on the unbounded upper half-plane
`Ω = {z : EuclideanSpace ℂ (Fin 1) | 0 < (z 0).im}`, the holomorphic function
`f z = Complex.exp (-π i z₀)` omits `0` and `1` everywhere on `Ω` and satisfies
`‖f (i e₀)‖ = Real.exp π`, yet `f` is unbounded on `innerThickening Ω 1 = {z ∈ Ω | 1 ≤ δ(z)}`. -/
theorem not_schottky_unbounded_upperHalfPlane :
    let Ω : Set (EuclideanSpace ℂ (Fin 1)) := {z | 0 < (z 0).im}
    let a : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 Complex.I
    let f : EuclideanSpace ℂ (Fin 1) → ℂ :=
      fun z ↦ Complex.exp (-(Real.pi : ℂ) * Complex.I * z 0)
    IsOpen Ω ∧ IsConnected Ω ∧ ¬ Bornology.IsBounded Ω ∧
      a ∈ Ω ∧ DifferentiableOn ℂ f Ω ∧
      (∀ z ∈ Ω, f z ≠ 0 ∧ f z ≠ 1) ∧
      ‖f a‖ = Real.exp Real.pi ∧
      ¬ ∃ C > 0, ∀ z ∈ innerThickening Ω 1, ‖f z‖ < C := by
  let Ω : Set (EuclideanSpace ℂ (Fin 1)) := {z | 0 < (z 0).im}
  let a : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 Complex.I
  let f : EuclideanSpace ℂ (Fin 1) → ℂ :=
    fun z ↦ Complex.exp (-(Real.pi : ℂ) * Complex.I * z 0)
  have hΩ_open : IsOpen Ω :=
    isOpen_Ioi.preimage (Complex.continuous_im.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℂ) 0))
  have ha : a ∈ Ω := by simp [Ω, a]
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
    change 0 < ((t₁ • x + t₂ • y) 0).im
    have him : ((t₁ • x + t₂ • y) 0).im = t₁ * (x 0).im + t₂ * (y 0).im := by
      simp [Complex.real_smul]
    rw [him]
    change 0 < (x 0).im at hx
    change 0 < (y 0).im at hy
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
    · simp only [zero_add] at hsum; subst hsum; simpa using hy
    · linarith [mul_pos ht₁_pos hx, mul_nonneg ht₂ (le_of_lt hy)]
  have hΩ_unb : ¬ Bornology.IsBounded Ω := by
    intro hbdd
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    let t : ℝ := max R 0 + 1
    have ht_pos : 0 < t := by positivity
    let zt : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 ((t : ℂ) * Complex.I)
    have hzt_norm : ‖zt‖ = t := by simp [zt, abs_of_pos ht_pos]
    have hle := hR zt (by simpa [Ω, zt] using ht_pos)
    dsimp only [t] at hzt_norm
    linarith [le_max_left R 0]
  have hf_diff : DifferentiableOn ℂ f Ω :=
    (Complex.differentiable_exp.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).differentiable.const_mul _)).differentiableOn
  have hf_norm : ∀ z : EuclideanSpace ℂ (Fin 1), ‖f z‖ = Real.exp (Real.pi * (z 0).im) := by
    intro z
    have hre : (-(Real.pi : ℂ) * Complex.I * z 0).re = Real.pi * (z 0).im := by simp [mul_assoc]
    rw [Complex.norm_exp, hre]
  have hf_omit : ∀ z ∈ Ω, f z ≠ 0 ∧ f z ≠ 1 := by
    intro z hz
    have hgt1 : 1 < ‖f z‖ := by rw [hf_norm z, Real.one_lt_exp_iff]; exact mul_pos Real.pi_pos hz
    exact ⟨fun h0 ↦ by rw [h0, norm_zero] at hgt1; linarith,
      fun h1 ↦ by rw [h1, norm_one] at hgt1; linarith⟩
  have hunb_thick : ¬ ∃ C > 0, ∀ z ∈ innerThickening Ω 1, ‖f z‖ < C := by
    rintro ⟨C, _, hC⟩
    let t : ℝ := max 1 (Real.log (max C 1) / Real.pi)
    have ht1 : 1 ≤ t := le_max_left _ _
    let zt : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 ((t : ℂ) * Complex.I)
    have hzt_bd : 1 ≤ Metric.boundaryDist Ω zt := by
      rw [Metric.boundaryDist_def, Metric.le_infDist ⟨0, by simp [Ω]⟩]
      intro y hy
      have hy_im : (y 0).im ≤ 0 := not_lt.mp hy
      have him_sub : ((zt - y) 0).im = t - (y 0).im := by simp [zt]
      have h1 : t - (y 0).im ≤ |((zt - y) 0).im| := him_sub ▸ le_abs_self _
      rw [dist_eq_norm]
      linarith [Complex.abs_im_le_norm ((zt - y) 0), PiLp.norm_apply_le (zt - y) 0]
    have hlt := hC zt (mem_innerThickening_iff.mpr
      ⟨by simpa [Ω, zt] using lt_of_lt_of_le zero_lt_one ht1, hzt_bd⟩)
    have hlog_le : Real.log (max C 1) ≤ Real.pi * t := by
      linarith [(div_le_iff₀ Real.pi_pos).mp (le_max_right (1 : ℝ) (Real.log (max C 1) / Real.pi))]
    have hge : C ≤ ‖f zt‖ := by
      rw [hf_norm zt, show (zt 0).im = t by simp [zt]]
      calc C ≤ max C 1 := le_max_left _ _
        _ = Real.exp (Real.log (max C 1)) :=
          (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C 1))).symm
        _ ≤ Real.exp (Real.pi * t) := Real.exp_le_exp.mpr hlog_le
    linarith
  exact ⟨hΩ_open, ⟨⟨a, ha⟩, hΩ_conv.isPreconnected⟩, hΩ_unb, ha, hf_diff, hf_omit,
    by rw [hf_norm a]; simp [a], hunb_thick⟩

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hlt : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
  have hpow : (5 / 6 : ℝ) ^ 6 < Real.exp (-1) := by
    calc (5 / 6 : ℝ) ^ 6 < Real.exp (-1 / 6) ^ 6 :=
          pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
      _ = Real.exp (6 * (-1 / 6)) := (Real.exp_nat_mul (-1 / 6) 6).symm
      _ = Real.exp (-1) := by norm_num
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)] at hpow
  exact hpow.trans (by norm_num)

/-- **Non-vacuity witness on the unit ball of $\mathbb{C}^2$**: on
`Ω = Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1`, the non-constant holomorphic function
`f z = Complex.exp (1 + (z 0 + z 1) / 2)` omits both `0` and `1` on `Ω` with
`‖f 0‖ = Real.exp 1 < 3`, while `innerThickening Ω (1 / 2)` contains the two distinct points `0`
and `(1 / 4, 1 / 4)`, jointly inhabiting all hypotheses and conclusions of
`schottky_bounded_domain`. -/
theorem exists_schottky_bounded_domain_witness_finTwo :
    let Ω : Set (EuclideanSpace ℂ (Fin 2)) := Metric.ball 0 1
    let w₁ : EuclideanSpace ℂ (Fin 2) :=
      (1 / 4 : ℂ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
    let f : EuclideanSpace ℂ (Fin 2) → ℂ :=
      fun z ↦ Complex.exp (1 + (z 0 + z 1) / 2)
    IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
      (0 : EuclideanSpace ℂ (Fin 2)) ∈ innerThickening Ω (1 / 2) ∧
      w₁ ∈ innerThickening Ω (1 / 2) ∧
      w₁ ≠ 0 ∧
      DifferentiableOn ℂ f Ω ∧
      f w₁ ≠ f 0 ∧
      (∀ z ∈ Ω, f z ≠ 0 ∧ f z ≠ 1) ∧
      ‖f 0‖ = Real.exp 1 ∧ Real.exp 1 < 3 ∧
      ∃ C > 0, ∀ g : EuclideanSpace ℂ (Fin 2) → ℂ,
        DifferentiableOn ℂ g Ω → (∀ z ∈ Ω, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ < 3 →
          ∀ z ∈ innerThickening Ω (1 / 2), ‖g z‖ < C := by
  let Ω : Set (EuclideanSpace ℂ (Fin 2)) := Metric.ball 0 1
  let w₁ : EuclideanSpace ℂ (Fin 2) :=
    (1 / 4 : ℂ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  let f : EuclideanSpace ℂ (Fin 2) → ℂ :=
    fun z ↦ Complex.exp (1 + (z 0 + z 1) / 2)
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have h0_Ω : (0 : EuclideanSpace ℂ (Fin 2)) ∈ Ω := Metric.mem_ball_self zero_lt_one
  have hΩ_conn : IsConnected Ω :=
    ⟨⟨0, h0_Ω⟩, (convex_ball (0 : EuclideanSpace ℂ (Fin 2)) 1).isPreconnected⟩
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hthick_of_norm : ∀ z : EuclideanSpace ℂ (Fin 2), ‖z‖ ≤ 1 / 2 →
      z ∈ innerThickening Ω (1 / 2) := by
    intro z hz_le
    have hz_lt : ‖z‖ < 1 := by linarith
    refine mem_innerThickening_iff.mpr ⟨mem_ball_zero_iff.mpr hz_lt, ?_⟩
    rw [Metric.boundaryDist_unitBall hz_lt]
    linarith
  have hw₁_norm : ‖w₁‖ ≤ 1 / 2 := by
    dsimp only [w₁]
    rw [norm_smul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    have hadd : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ)‖ ≤ 2 :=
      (norm_add_le _ _).trans_eq (by simp; norm_num)
    linarith
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ by
    have hval : w₁ 0 = 0 := by rw [h0]; simp
    simp [w₁] at hval
  let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
    (1 / 2 : ℂ) • (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) +
      EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2))
  have hlin : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ 1 + (z 0 + z 1) / 2) := by
    have heq : (fun z : EuclideanSpace ℂ (Fin 2) ↦ 1 + (z 0 + z 1) / 2) =
      fun z ↦ (1 : ℂ) + L z := by
      ext z; simp [L]; ring
    rw [heq]; exact L.differentiable.const_add (1 : ℂ)
  have hfw₁_ne : f w₁ ≠ f 0 := fun heq ↦ by
    have hn_eq := congrArg norm heq
    have hw₁_0 : w₁ 0 = 1 / 4 := by simp [w₁]
    have hw₁_1 : w₁ 1 = 1 / 4 := by simp [w₁]
    have hnorm_w₁ : ‖f w₁‖ = Real.exp (5 / 4) := by
      dsimp only [f]; rw [hw₁_0, hw₁_1, Complex.norm_exp]; norm_num
    have hnorm_0 : ‖f 0‖ = Real.exp 1 := by dsimp only [f]; simp [Complex.norm_exp]
    rw [hnorm_w₁, hnorm_0] at hn_eq
    linarith [Real.exp_injective hn_eq]
  have hf_omit : ∀ z ∈ Ω, f z ≠ 0 ∧ f z ≠ 1 := by
    intro z hz
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz0 : -1 < (z 0).re := by
      linarith [(abs_le.mp (Complex.abs_re_le_norm (z 0))).1, PiLp.norm_apply_le z 0]
    have hz1 : -1 < (z 1).re := by
      linarith [(abs_le.mp (Complex.abs_re_le_norm (z 1))).1, PiLp.norm_apply_le z 1]
    have hgt1 : 1 < ‖f z‖ := by
      dsimp only [f]
      rw [Complex.norm_exp, Real.one_lt_exp_iff,
        show (1 + (z 0 + z 1) / 2).re = 1 + ((z 0).re + (z 1).re) / 2 by simp]
      linarith
    exact ⟨fun h0 ↦ by rw [h0, norm_zero] at hgt1; linarith,
      fun h1 ↦ by rw [h1, norm_one] at hgt1; linarith⟩
  obtain ⟨C, hC_pos, hC⟩ :=
    schottky_bounded_domain hΩ_open hΩ_conn hΩ_bdd h0_Ω 3 (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨hΩ_open, hΩ_conn, hΩ_bdd, hthick_of_norm 0 (by simp), hthick_of_norm w₁ hw₁_norm,
    hw₁_ne, (Complex.differentiable_exp.comp hlin).differentiableOn, hfw₁_ne, hf_omit,
    by dsimp only [f]; simp [Complex.norm_exp], exp_one_lt_three,
    ⟨C, hC_pos, fun g hg homit hg0 z hz ↦
      hC g hg homit hg0 z (mem_innerThickening_iff.mp hz).1 (mem_innerThickening_iff.mp hz).2⟩⟩

end SharpnessAndWitnesses

end Papers.arxiv_2212_14579
