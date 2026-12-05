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

public import Papers.arxiv_2212_04594.MainTheorems

/-!
# Immediate Consequences: Cross-Polytope, Hypercube, 24-Cell, and Strongly 2-Sharp Designs

Formalization of the polytope and strongly $2$-sharp parts of Section 5 (Lemmas 5.2–5.4 and
Table 4, Rows 4–8) of Sergiy Borodachov, *Absolute Minima of Potentials of a Certain Class of
Spherical Designs* (`arXiv:2212.04594`), under standard Lean axioms:

1. **Regular cross-polytope $\omega_{2d}^*$ and hypercube $U_d$ on $S^{d-1}$ ($d \ge 2$)**:
   `crossPolytope` and `hypercube`, antipodal $3$-design proofs, Lemmas 5.2 and 5.3
   (`dualConfig_crossPolytope`, `dualConfig_hypercube`), $2$-stiffness, and Table 4, Rows 4–5.
2. **$24$-cell $\overline{\omega}_{24}$ and dual $24$-cell $\widetilde{\omega}_{24}$ on $S^3$**:
   `cell24` and `dualCell24`, antipodal $5$-design proof via explicit $P_2^{(3)}$ and $P_4^{(3)}$
   sums, Lemma 5.4 (`dualConfig_cell24`), $3$-stiffness, and Table 4, Row 6.
3. **Strongly $2$-sharp corollary (Table 4, Rows 7–8)**:
   specialization of Theorem 4.5 to $m = 2$ ($f'''$ concave / strictly concave), covering the
   Schläfli configuration $\overline{\omega}_{27} \subset S^5$ and the McLaughlin configuration
   $\overline{\omega}_{275} \subset S^{21}$.

## Main declarations

* Cross-polytope & hypercube: `crossPolytopePoint`, `crossPolytope`, `hypercubePoint`, `hypercube`,
  `isSphericalDesignSet_crossPolytope`, `isSphericalDesignSet_hypercube`,
  `dualConfig_crossPolytope`, `isStiffConfig_crossPolytope`, `dualConfig_hypercube`,
  `isStiffConfig_hypercube`, `sphericalPotential_le_crossPolytope`,
  `eq_minPotential_iff_mem_hypercube`, `isUniversalMinimum_crossPolytope`,
  `sphericalPotential_le_hypercube`, `eq_minPotential_iff_mem_crossPolytope`,
  `isUniversalMinimum_hypercube`.
* $24$-cell: `cell24Point`, `cell24`, `dualCell24`, `isSphericalDesignSet_cell24`,
  `dualConfig_cell24`, `isStiffConfig_cell24`, `sphericalPotential_le_cell24`,
  `eq_minPotential_iff_mem_dualCell24`, `isUniversalMinimum_cell24`.
* Strongly $2$-sharp: `sphericalPotential_le_of_isStronglySharpConfig_two`,
  `eq_minPotential_iff_mem_antipodal_of_isStronglySharpConfig_two`.

## Source correspondence

* `main.tex` (`arXiv:2212.04594`, Section 5 ):
  - Lemma 5.2: `dualConfig_crossPolytope`.
  - Lemma 5.3: `dualConfig_hypercube`.
  - Lemma 5.4: `dualConfig_cell24`.
  - Table 4, Rows 4–8: `sphericalPotential_le_crossPolytope`,
    `eq_minPotential_iff_mem_hypercube`, `isUniversalMinimum_crossPolytope`,
    `sphericalPotential_le_hypercube`, `eq_minPotential_iff_mem_crossPolytope`,
    `isUniversalMinimum_hypercube`, `sphericalPotential_le_cell24`,
    `eq_minPotential_iff_mem_dualCell24`, `isUniversalMinimum_cell24`,
    `sphericalPotential_le_of_isStronglySharpConfig_two`,
    `eq_minPotential_iff_mem_antipodal_of_isStronglySharpConfig_two`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_04594

open Finset Metric Polynomial Set
open scoped InnerProductSpace

/-! ### Shared Dimension-Transfer and Sign Helpers -/

private lemma stiff_le_of_dim_ge_two {d m : ℕ} (hd : 2 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 2),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 2) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere d)} (hω : IsStiffConfig m ω)
    {y : EuclideanSphere d} (hy : y ∈ dualConfig m ω) (x : EuclideanSphere d) :
    sphericalPotential f ω y ≤ sphericalPotential f ω x := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact sphericalPotential_le_of_isStiffConfig (by omega) hf hf_diff hf_conv hω hy x

private lemma stiff_eq_min_iff_of_dim_ge_two {d m : ℕ} (hd : 2 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < max 1 (2 * m - 2),
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4)
      (iteratedDeriv (2 * m - 2) (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere d)} (hω : IsStiffConfig m ω) (z : EuclideanSphere d) :
    sphericalPotential f ω z = minPotential f ω ↔ z ∈ dualConfig m ω := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact eq_minPotential_iff_mem_dualConfig_of_isStiffConfig (by omega) hf hf_diff hf_sconv hω z

private lemma stiff_universal_of_dim_ge_two {d m : ℕ} (hd : 2 ≤ d)
    {ω : Finset (EuclideanSphere d)} (hω : IsStiffConfig m ω)
    {y : EuclideanSphere d} (hy : y ∈ dualConfig m ω) : IsUniversalMinimum ω y := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact isUniversalMinimum_of_isStiffConfig (by omega) hω hy

private lemma norm_sq_eq_one_imp_mem_sphere {D : ℕ} {v : EuclideanSpace ℝ (Fin D)}
    (hsq : ‖v‖ ^ 2 = 1) : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 := by
  rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg v]

private lemma exists_coord_ne_zero {d : ℕ} (z : EuclideanSphere d) : ∃ i : Fin d, z.1 i ≠ 0 := by
  by_contra hall; push Not at hall
  have hz0 : (z : EuclideanSpace ℝ (Fin d)) = 0 := by ext i; exact hall i
  have h1 := mem_sphere_zero_iff_norm.mp z.2
  rw [hz0, norm_zero] at h1; norm_num at h1

private lemma sign_sq (b : Bool) : ((if b then (1 : ℝ) else -1)) ^ 2 = 1 := by cases b <;> norm_num
private lemma sign_neg (b : Bool) :
    (if !b then (1 : ℝ) else -1) = -(if b then (1 : ℝ) else -1) := by cases b <;> norm_num
private lemma sign_ne_zero (b : Bool) : (if b then (1 : ℝ) else -1) ≠ 0 := by cases b <;> norm_num
private lemma sign_abs (b : Bool) : |if b then (1 : ℝ) else -1| = 1 := by cases b <;> norm_num
private lemma sign_inj {b₁ b₂ : Bool}
    (h : (if b₁ then (1 : ℝ) else -1) = if b₂ then (1 : ℝ) else -1) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all <;> norm_num at h
private lemma sign_decide_mul (t : ℝ) : (if decide (0 ≤ t) then (1 : ℝ) else -1) * t = |t| := by
  by_cases ht : 0 ≤ t
  · simp [ht, abs_of_nonneg ht]
  · simp [ht, abs_of_neg (lt_of_not_ge ht)]

/-! ### 1. Regular Cross-Polytope $\omega_{2d}^*$ and Hypercube $U_d$ on $S^{d-1}$ ($d \ge 2$) -/

/-- The signed coordinate basis vector $\pm e_i \in S^{d-1}$ of the regular cross-polytope. -/
def crossPolytopePoint (d : ℕ) (i : Fin d) (b : Bool) : EuclideanSphere d :=
  ⟨EuclideanSpace.single i (if b then (1 : ℝ) else -1), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
      sign_abs]⟩

/-- Coordinate representation of `crossPolytopePoint d i b`. -/
theorem coe_crossPolytopePoint (d : ℕ) (i : Fin d) (b : Bool) :
    (crossPolytopePoint d i b : EuclideanSpace ℝ (Fin d)) =
      EuclideanSpace.single i (if b then (1 : ℝ) else -1) := by rfl

/-- The regular cross-polytope $\omega_{2d}^* = \{\pm e_1, \dots, \pm e_d\} \subset S^{d-1}$. -/
def crossPolytope (d : ℕ) : Finset (EuclideanSphere d) :=
  (Finset.univ : Finset (Fin d × Bool)).image fun p ↦ crossPolytopePoint d p.1 p.2

/-- Definitional unfolding of `crossPolytope`. -/
theorem crossPolytope_def (d : ℕ) :
    crossPolytope d =
      (Finset.univ : Finset (Fin d × Bool)).image fun p ↦ crossPolytopePoint d p.1 p.2 := by rfl

private lemma crossPolytopePoint_injective (d : ℕ) :
    Function.Injective (fun p : Fin d × Bool ↦ crossPolytopePoint d p.1 p.2) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hv := congrArg (fun z : EuclideanSphere d ↦ (z : EuclideanSpace ℝ (Fin d)) i₁) h
  simp only [coe_crossPolytopePoint, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at hv
  by_cases hi : i₁ = i₂
  · subst hi; simp only [↓reduceIte] at hv; exact Prod.ext rfl (sign_inj hv)
  · simp only [hi, ↓reduceIte] at hv; exact absurd hv (sign_ne_zero b₁)

/-- The regular cross-polytope $\omega_{2d}^*$ has cardinality $2d$. -/
@[simp]
theorem card_crossPolytope (d : ℕ) : (crossPolytope d).card = 2 * d := by
  rw [crossPolytope_def, Finset.card_image_of_injective _ (crossPolytopePoint_injective d),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- The regular cross-polytope $\omega_{2d}^*$ is centrally symmetric. -/
theorem antipodalConfig_crossPolytope (d : ℕ) :
    antipodalConfig (crossPolytope d) = crossPolytope d := by
  have hsub : antipodalConfig (crossPolytope d) ⊆ crossPolytope d := by
    intro z hz
    rw [mem_antipodalConfig, crossPolytope_def, Finset.mem_image] at hz
    obtain ⟨⟨i, b⟩, _, h⟩ := hz
    have hzeq : z = crossPolytopePoint d i (!b) := by
      have h1 : z = antipodalPoint (crossPolytopePoint d i b) := by
        rw [h, antipodalPoint_antipodalPoint]
      rw [h1]; apply Subtype.ext; ext j
      by_cases hj : j = i
      · subst hj; cases b <;>
          simp [coe_antipodalPoint, coe_crossPolytopePoint, EuclideanSpace.single]
      · simp [coe_antipodalPoint, coe_crossPolytopePoint, EuclideanSpace.single, hj]
    rw [hzeq, crossPolytope_def]
    exact Finset.mem_image.mpr ⟨(i, !b), Finset.mem_univ _, rfl⟩
  exact Finset.eq_of_subset_of_card_le hsub (by simp)

private lemma mem_crossPolytope_iff {d : ℕ} {z : EuclideanSphere d} :
    z ∈ crossPolytope d ↔ ∃ i : Fin d, ∀ j : Fin d, j ≠ i → z.1 j = 0 := by
  constructor
  · intro hz
    rw [crossPolytope_def, Finset.mem_image] at hz
    obtain ⟨⟨i, b⟩, _, rfl⟩ := hz
    exact ⟨i, fun j hj ↦ by
      simp [coe_crossPolytopePoint, EuclideanSpace.single, hj]⟩
  · rintro ⟨i, hi⟩
    have hsq : (z.1 i) ^ 2 = 1 := by
      have hnorm : ‖(z : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp z.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Finset.sum_eq_zero fun j hj ↦ by rw [hi j (Finset.ne_of_mem_erase hj), norm_zero, zero_pow
          (by norm_num)], add_zero, Real.norm_eq_abs, sq_abs] at hnorm
      exact hnorm
    have habs : |z.1 i| = 1 := by nlinarith [sq_abs (z.1 i), abs_nonneg (z.1 i)]
    let b : Bool := decide (0 ≤ z.1 i)
    have hzi : z.1 i = if b then (1 : ℝ) else -1 := by
      by_cases h0 : 0 ≤ z.1 i
      · simp [b, h0]; linarith [abs_of_nonneg h0]
      · simp [b, h0]; linarith [abs_of_neg (lt_of_not_ge h0)]
    rw [crossPolytope_def, Finset.mem_image]
    refine ⟨(i, b), Finset.mem_univ _, Subtype.ext ?_⟩
    ext j
    simp only [coe_crossPolytopePoint, EuclideanSpace.single, PiLp.single_apply]
    by_cases hj : j = i
    · subst hj; simpa using hzi.symm
    · simp [hj, hi j hj]

/-- The vertex $(\pm 1 / \sqrt{d}, \dots, \pm 1 / \sqrt{d}) \in S^{d-1}$ of the inscribed
hypercube $U_d$ ($d \ge 1$) indexed by signs `σ : Fin d → Bool`. -/
def hypercubePoint {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool) : EuclideanSphere d :=
  ⟨WithLp.toLp 2 fun i : Fin d ↦ (if σ i then (1 : ℝ) else -1) / Real.sqrt (d : ℝ),
    norm_sq_eq_one_imp_mem_sphere <| by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, div_pow, sign_sq,
        Real.sq_sqrt hd_pos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hd_pos.ne']⟩

/-- Coordinate representation of `hypercubePoint hd σ`. -/
theorem coe_hypercubePoint {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool) :
    (hypercubePoint hd σ : EuclideanSpace ℝ (Fin d)) =
      WithLp.toLp 2 fun i : Fin d ↦ (if σ i then (1 : ℝ) else -1) / Real.sqrt (d : ℝ) := by rfl

/-- The $d$-dimensional cube $U_d = \{(\pm 1 / \sqrt{d}, \dots, \pm 1 / \sqrt{d})\} \subset S^{d-1}$
(and $\emptyset$ for $d = 0$). -/
def hypercube (d : ℕ) : Finset (EuclideanSphere d) :=
  if hd : 1 ≤ d then Finset.univ.image (hypercubePoint hd) else ∅

/-- Definitional unfolding of `hypercube`. -/
theorem hypercube_def (d : ℕ) :
    hypercube d = if hd : 1 ≤ d then Finset.univ.image (hypercubePoint hd) else ∅ := by rfl

private lemma hypercubePoint_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (hypercubePoint hd) := by
  intro σ₁ σ₂ h
  have hsqrt : Real.sqrt (d : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  funext i
  have hi := congrArg (fun z : EuclideanSphere d ↦ (z : EuclideanSpace ℝ (Fin d)) i) h
  simp only [coe_hypercubePoint, WithLp.ofLp_toLp] at hi
  exact sign_inj ((div_left_inj₀ hsqrt).mp hi)

/-- For $d \ge 1$, the hypercube $U_d \subset S^{d-1}$ has cardinality $2^d$. -/
@[simp]
theorem card_hypercube {d : ℕ} (hd : 1 ≤ d) : (hypercube d).card = 2 ^ d := by
  rw [hypercube_def, dite_eq_left hd,
    Finset.card_image_of_injective _ (hypercubePoint_injective hd),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The hypercube $U_d$ is centrally symmetric. -/
theorem antipodalConfig_hypercube (d : ℕ) : antipodalConfig (hypercube d) = hypercube d := by
  by_cases hd : 1 ≤ d
  · have hsub : antipodalConfig (hypercube d) ⊆ hypercube d := by
      intro z hz
      rw [mem_antipodalConfig, hypercube_def, dite_eq_left hd, Finset.mem_image] at hz
      obtain ⟨σ, _, h⟩ := hz
      have hzeq : z = hypercubePoint hd (fun i ↦ !(σ i)) := by
        have h1 : z = antipodalPoint (hypercubePoint hd σ) := by
          rw [h, antipodalPoint_antipodalPoint]
        rw [h1]; apply Subtype.ext; ext i
        simp only [coe_antipodalPoint, PiLp.neg_apply, coe_hypercubePoint, WithLp.ofLp_toLp,
          sign_neg, neg_div]
      rw [hzeq, hypercube_def, dite_eq_left hd]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.eq_of_subset_of_card_le hsub (by simp)
  · simp [hypercube_def, hd, antipodalConfig_def]

private lemma mem_hypercube_iff {d : ℕ} (hd : 1 ≤ d) {z : EuclideanSphere d} :
    z ∈ hypercube d ↔ ∀ i : Fin d, |z.1 i| = 1 / Real.sqrt (d : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [hypercube_def, dite_eq_left hd, Finset.mem_image]
  constructor
  · rintro ⟨σ, _, rfl⟩ i
    simp [coe_hypercubePoint, abs_div, sign_abs, abs_of_pos hsqrt_pos]
  · intro habs
    refine ⟨fun i ↦ decide (0 ≤ z.1 i), Finset.mem_univ _, Subtype.ext ?_⟩
    ext i
    simp only [coe_hypercubePoint, WithLp.ofLp_toLp]
    by_cases h0 : 0 ≤ z.1 i
    · simp only [h0, decide_true, ↓reduceIte]; rw [← habs i, abs_of_nonneg h0]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h := habs i
      rw [abs_of_neg (lt_of_not_ge h0)] at h
      linarith [show (-1 : ℝ) / Real.sqrt (d : ℝ) = -(1 / Real.sqrt (d : ℝ)) by ring]

/-- For every $d \ge 2$, the regular cross-polytope $\omega_{2d}^* \subset S^{d-1}$ is a spherical
$3$-design. -/
theorem isSphericalDesignSet_crossPolytope {d : ℕ} (hd : 2 ≤ d) :
    IsSphericalDesignSet 3 (crossPolytope d) := by
  rcases d with _ | d'
  · omega
  have hne : (crossPolytope (d' + 1)).Nonempty :=
    Finset.card_pos.mp (by rw [card_crossPolytope]; omega)
  refine (isSphericalDesignSet_iff_sum_gegenbauer_eq_zero (d := d') (by omega) hne).mpr
    fun k hk1 hk3 ↦ ?_
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨0, by omega⟩
      (antipodalConfig_crossPolytope (d' + 1))
  · rw [crossPolytope_def,
      Finset.sum_image (fun _ _ _ _ h ↦ crossPolytopePoint_injective (d' + 1) h)]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ crossPolytopePoint_injective (d' + 1) h)]
    have hinner : ∀ q : Fin (d' + 1) × Bool,
        ⟪(crossPolytopePoint (d' + 1) p.1 p.2 : EuclideanSpace ℝ (Fin (d' + 1))),
          (crossPolytopePoint (d' + 1) q.1 q.2 : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ ^ 2 =
        if q.1 = p.1 then 1 else 0 := fun q ↦ by
      rw [coe_crossPolytopePoint, coe_crossPolytopePoint, EuclideanSpace.inner_single_left]
      simp only [EuclideanSpace.single, PiLp.single_apply, conj_trivial]
      by_cases h : q.1 = p.1
      · simp only [h, ↓reduceIte]
        rw [mul_pow, sign_sq, sign_sq, one_mul]
      · simp [h, Ne.symm h]
    simp only [eval_sphericalGegenbauerPoly_two (d := d') (by omega), hinner,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    have hsum_ite : ∑ q : Fin (d' + 1) × Bool, (if q.1 = p.1 then (1 : ℝ) else 0) = 2 := by
      rw [Fintype.sum_prod_type]
      dsimp only
      have hinner_bool : ∀ x : Fin (d' + 1),
          ∑ _b : Bool, (if x = p.1 then (1 : ℝ) else 0) = if x = p.1 then 2 else 0 := fun x ↦ by
        by_cases hx : x = p.1 <;> simp [hx]
      rw [Finset.sum_congr rfl fun x _ ↦ hinner_bool x]
      simp
    rw [hsum_ite]
    have hd'_ne : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hd'_ne]; ring
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨1, by omega⟩
      (antipodalConfig_crossPolytope (d' + 1))

private lemma sum_hypercube_sign_prod {d : ℕ} (i j : Fin d) :
    ∑ σ : Fin d → Bool,
        (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1) =
      if i = j then (2 ^ d : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← sq, sign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hij, ↓reduceIte]
    let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun σ ↦ Function.update σ i (!(σ i))
        invFun := fun σ ↦ Function.update σ i (!(σ i))
        left_inv := fun σ ↦ by ext k; by_cases hk : k = i <;> simp [Function.update, hk]
        right_inv := fun σ ↦ by ext k; by_cases hk : k = i <;> simp [Function.update, hk] }
    set S : ℝ := ∑ σ : Fin d → Bool,
      (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)
    have hS : S = -S := by
      calc S = ∑ σ : Fin d → Bool,
              (if flip σ i then (1 : ℝ) else -1) * (if flip σ j then (1 : ℝ) else -1) :=
            (Equiv.sum_comp flip _).symm
        _ = ∑ σ : Fin d → Bool,
              -((if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)) := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            have hfi : flip σ i = !(σ i) := by simp [flip]
            have hfj : flip σ j = σ j := by simp [flip, Ne.symm hij]
            rw [hfi, hfj, sign_neg, neg_mul]
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith

/-- For every $d \ge 2$, the hypercube $U_d \subset S^{d-1}$ is a spherical $3$-design. -/
theorem isSphericalDesignSet_hypercube {d : ℕ} (hd : 2 ≤ d) :
    IsSphericalDesignSet 3 (hypercube d) := by
  rcases d with _ | d'
  · omega
  have hd1 : 1 ≤ d' + 1 := by omega
  have hne : (hypercube (d' + 1)).Nonempty :=
    Finset.card_pos.mp (by rw [card_hypercube hd1]; positivity)
  refine (isSphericalDesignSet_iff_sum_gegenbauer_eq_zero (d := d') (by omega) hne).mpr
    fun k hk1 hk3 ↦ ?_
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨0, by omega⟩
      (antipodalConfig_hypercube (d' + 1))
  · rw [hypercube_def, dite_eq_left hd1,
      Finset.sum_image (fun _ _ _ _ h ↦ hypercubePoint_injective hd1 h)]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hypercubePoint_injective hd1 h)]
    have hD_pos : (0 : ℝ) < ((d' + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_sum : ∑ τ : Fin (d' + 1) → Bool,
        ⟪(hypercubePoint hd1 σ : EuclideanSpace ℝ (Fin (d' + 1))),
          (hypercubePoint hd1 τ : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ ^ 2 =
        (2 ^ (d' + 1) : ℝ) / ((d' + 1 : ℕ) : ℝ) := by
      have hterm : ∀ τ : Fin (d' + 1) → Bool,
          ⟪(hypercubePoint hd1 σ : EuclideanSpace ℝ (Fin (d' + 1))),
            (hypercubePoint hd1 τ : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ ^ 2 =
          ((1 / ((d' + 1 : ℕ) : ℝ) ^ 2) *
            ∑ i : Fin (d' + 1), ∑ j : Fin (d' + 1),
              ((if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)) *
              ((if τ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1))) := fun τ ↦ by
        have hdot : ⟪(hypercubePoint hd1 σ : EuclideanSpace ℝ (Fin (d' + 1))),
              (hypercubePoint hd1 τ : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ =
            (1 / ((d' + 1 : ℕ) : ℝ)) *
              ∑ i : Fin (d' + 1),
                (if σ i then (1 : ℝ) else -1) * (if τ i then (1 : ℝ) else -1) := by
          rw [PiLp.inner_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [coe_hypercubePoint, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
          rw [div_mul_div_comm, Real.mul_self_sqrt hD_pos.le]
          ring
        rw [hdot, mul_pow, div_pow, one_pow]
        congr 1
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, ← Finset.mul_sum, Finset.sum_comm]
      have hswap : ∑ i : Fin (d' + 1), ∑ τ : Fin (d' + 1) → Bool, ∑ j : Fin (d' + 1),
            ((if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)) *
            ((if τ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)) =
          ∑ i : Fin (d' + 1), (2 ^ (d' + 1) : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        have hinner : ∀ j : Fin (d' + 1),
            ∑ τ : Fin (d' + 1) → Bool,
              ((if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)) *
              ((if τ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)) =
            if i = j then (2 ^ (d' + 1) : ℝ) else 0 := fun j ↦ by
          rw [← Finset.mul_sum, sum_hypercube_sign_prod i j]
          by_cases h : i = j
          · subst h; simp only [↓reduceIte]; rw [← sq, sign_sq, one_mul]
          · simp only [h, ↓reduceIte, mul_zero]
        rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
        simp
      rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hD_pos.ne']
    simp only [eval_sphericalGegenbauerPoly_two (d := d') (by omega), Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hd'_ne : (d' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at hD_pos ⊢
    field_simp [hd'_ne, hD_pos.ne']; ring
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨1, by omega⟩
      (antipodalConfig_hypercube (d' + 1))

/-- For every $d \ge 2$, the dual configuration $\mathcal{D}_2(\omega_{2d}^*)$ of the regular
cross-polytope is the inscribed hypercube $U_d$. -/
theorem dualConfig_crossPolytope {d : ℕ} (hd : 2 ≤ d) :
    dualConfig 2 (crossPolytope d) = (hypercube d : Set (EuclideanSphere d)) := by
  have hd1 : 1 ≤ d := by omega
  have hD_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  ext z
  rw [mem_dualConfig, Finset.mem_coe, mem_hypercube_iff hd1]
  have hmem_pm : ∀ (i : Fin d) (b : Bool),
      (if b then (1 : ℝ) else -1) * z.1 i ∈ dotProductSet z (crossPolytope d) := fun i b ↦ by
    refine mem_dotProductSet.mpr ⟨crossPolytopePoint d i b,
      by rw [crossPolytope_def]; exact Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩, ?_⟩
    rw [coe_crossPolytopePoint, EuclideanSpace.inner_single_right]
    simp
  constructor
  · intro hcard
    obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero z
    have hpair_sub : ({z.1 i₀, -(z.1 i₀)} : Finset ℝ) ⊆ dotProductSet z (crossPolytope d) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · simpa using hmem_pm i₀ true
      · rw [Finset.mem_singleton.mp ht']
        simpa using hmem_pm i₀ false
    have hpair_card : ({z.1 i₀, -(z.1 i₀)} : Finset ℝ).card = 2 := by
      rw [Finset.card_pair]
      intro heq; apply hi₀; linarith
    have heq_set : ({z.1 i₀, -(z.1 i₀)} : Finset ℝ) = dotProductSet z (crossPolytope d) :=
      Finset.eq_of_subset_of_card_le hpair_sub (by linarith)
    have habs_eq : ∀ j : Fin d, |z.1 j| = |z.1 i₀| := fun j ↦ by
      have hj : z.1 j ∈ ({z.1 i₀, -(z.1 i₀)} : Finset ℝ) := by
        rw [heq_set]; simpa using hmem_pm j true
      rcases Finset.mem_insert.mp hj with h | h
      · rw [h]
      · rw [Finset.mem_singleton.mp h, abs_neg]
    have hsq_sum : (d : ℝ) * (z.1 i₀) ^ 2 = 1 := by
      have hnorm : ‖(z : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp z.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      have hterm : ∀ j : Fin d, ‖z.1 j‖ ^ 2 = (z.1 i₀) ^ 2 := fun j ↦ by
        rw [Real.norm_eq_abs, habs_eq j, sq_abs]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hnorm
      exact hnorm
    have hval : |z.1 i₀| = 1 / Real.sqrt (d : ℝ) := by
      have hsq : |z.1 i₀| ^ 2 = (1 / Real.sqrt (d : ℝ)) ^ 2 := by
        rw [sq_abs, div_pow, one_pow, Real.sq_sqrt hD_pos.le]
        exact eq_div_of_mul_eq hD_pos.ne' (by linarith)
      nlinarith [abs_nonneg (z.1 i₀), Real.sqrt_pos.mpr hD_pos,
        div_pos one_pos (Real.sqrt_pos.mpr hD_pos)]
    intro j
    rw [habs_eq j, hval]
  · intro habs
    have hsub : dotProductSet z (crossPolytope d) ⊆
        {-1 / Real.sqrt (d : ℝ), 1 / Real.sqrt (d : ℝ)} := by
      intro t ht
      obtain ⟨y, hy, rfl⟩ := mem_dotProductSet.mp ht
      rw [crossPolytope_def, Finset.mem_image] at hy
      obtain ⟨⟨i, b⟩, _, rfl⟩ := hy
      rw [coe_crossPolytopePoint, EuclideanSpace.inner_single_right, conj_trivial]
      have hti : |(if b then (1 : ℝ) else -1) * z.1 i| = 1 / Real.sqrt (d : ℝ) := by
        rw [abs_mul, sign_abs, one_mul, habs i]
      rcases eq_or_eq_neg_of_abs_eq hti with h | h
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h)
      · exact Finset.mem_insert.mpr (Or.inl (by linarith [neg_div (Real.sqrt (d : ℝ)) (1 : ℝ)]))
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- For every $d \ge 2$, the regular cross-polytope $\omega_{2d}^* \subset S^{d-1}$ is
$2$-stiff. -/
theorem isStiffConfig_crossPolytope {d : ℕ} (hd : 2 ≤ d) :
    IsStiffConfig 2 (crossPolytope d) := by
  refine (isStiffConfig_iff 2 _).mpr ⟨by omega, isSphericalDesignSet_crossPolytope hd, ?_⟩
  rw [dualConfig_crossPolytope hd]
  exact Finset.card_pos.mp (by rw [card_hypercube (by omega)]; positivity)

/-- For every $d \ge 2$, the dual configuration $\mathcal{D}_2(U_d)$ of the inscribed hypercube is
the regular cross-polytope $\omega_{2d}^*$. -/
theorem dualConfig_hypercube {d : ℕ} (hd : 2 ≤ d) :
    dualConfig 2 (hypercube d) = (crossPolytope d : Set (EuclideanSphere d)) := by
  have hd1 : 1 ≤ d := by omega
  have hD_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hD_pos
  ext z
  rw [mem_dualConfig, Finset.mem_coe, mem_crossPolytope_iff]
  constructor
  · intro hcard
    by_contra hnot
    push Not at hnot
    obtain ⟨i₁, hi₁⟩ := exists_coord_ne_zero z
    obtain ⟨i₂, hi₁₂, hi₂⟩ := hnot i₁
    let σ₀ : Fin d → Bool := fun j ↦ decide (0 ≤ z.1 j)
    let σ₁ : Fin d → Bool := Function.update σ₀ i₁ (!(σ₀ i₁))
    let σ₂ : Fin d → Bool := Function.update σ₁ i₂ (!(σ₁ i₂))
    let v : (Fin d → Bool) → ℝ := fun σ ↦
      ⟪(z : EuclideanSpace ℝ (Fin d)), (hypercubePoint hd1 σ : EuclideanSpace ℝ (Fin d))⟫_ℝ
    have hv_mem : ∀ σ : Fin d → Bool, v σ ∈ dotProductSet z (hypercube d) := fun σ ↦
      mem_dotProductSet.mpr ⟨hypercubePoint hd1 σ, by
        rw [hypercube_def, dite_eq_left hd1]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
    have hv_eq : ∀ σ : Fin d → Bool,
        v σ = ∑ j : Fin d, ((if σ j then (1 : ℝ) else -1) * z.1 j) / Real.sqrt (d : ℝ) :=
      fun σ ↦ by
        dsimp only [v]
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [coe_hypercubePoint, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
        ring
    have hv_flip : ∀ (σ : Fin d → Bool) (k : Fin d), σ k = decide (0 ≤ z.1 k) →
        v (Function.update σ k (!(σ k))) = v σ - 2 * |z.1 k| / Real.sqrt (d : ℝ) := by
      intro σ k hσk
      rw [hv_eq _, hv_eq σ, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hrest : ∑ j ∈ Finset.univ.erase k,
            ((if Function.update σ k (!(σ k)) j then (1 : ℝ) else -1) * z.1 j) /
              Real.sqrt (d : ℝ) =
          ∑ j ∈ Finset.univ.erase k,
            ((if σ j then (1 : ℝ) else -1) * z.1 j) / Real.sqrt (d : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]
      simp only [Function.update_self, hσk, sign_neg, neg_mul, sign_decide_mul]
      ring
    have hlt1 : v σ₁ < v σ₀ := by
      rw [hv_flip σ₀ i₁ rfl]
      have hpos : 0 < 2 * |z.1 i₁| / Real.sqrt (d : ℝ) := by
        have := abs_pos.mpr hi₁; positivity
      linarith
    have hlt2 : v σ₂ < v σ₁ := by
      rw [hv_flip σ₁ i₂ (by simp [σ₁, hi₁₂, σ₀])]
      have hpos : 0 < 2 * |z.1 i₂| / Real.sqrt (d : ℝ) := by
        have := abs_pos.mpr hi₂; positivity
      linarith
    have hsub : ({v σ₂, v σ₁, v σ₀} : Finset ℝ) ⊆ dotProductSet z (hypercube d) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hv_mem σ₂
      · rcases Finset.mem_insert.mp ht' with rfl | ht''
        · exact hv_mem σ₁
        · rw [Finset.mem_singleton.mp ht'']; exact hv_mem σ₀
    have hcard3 : ({v σ₂, v σ₁, v σ₀} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hlt1.ne]
      simp [hlt2.ne, (hlt2.trans hlt1).ne]
    have h3le : 3 ≤ (dotProductSet z (hypercube d)).card :=
      hcard3 ▸ Finset.card_le_card hsub
    omega
  · rintro ⟨i, hi⟩
    have hmem_cp : z ∈ crossPolytope d := mem_crossPolytope_iff.mpr ⟨i, hi⟩
    rw [crossPolytope_def, Finset.mem_image] at hmem_cp
    obtain ⟨⟨j, b⟩, _, rfl⟩ := hmem_cp
    have hsub : dotProductSet (crossPolytopePoint d j b) (hypercube d) ⊆
        {-1 / Real.sqrt (d : ℝ), 1 / Real.sqrt (d : ℝ)} := by
      intro t ht
      obtain ⟨y, hy, rfl⟩ := mem_dotProductSet.mp ht
      rw [hypercube_def, dite_eq_left hd1, Finset.mem_image] at hy
      obtain ⟨σ, _, rfl⟩ := hy
      rw [coe_crossPolytopePoint, EuclideanSpace.inner_single_left]
      simp only [coe_hypercubePoint, WithLp.ofLp_toLp, conj_trivial]
      cases b <;> cases σ j <;> simp [neg_div]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- For every $d \ge 2$, the inscribed hypercube $U_d \subset S^{d-1}$ is $2$-stiff. -/
theorem isStiffConfig_hypercube {d : ℕ} (hd : 2 ≤ d) :
    IsStiffConfig 2 (hypercube d) := by
  refine (isStiffConfig_iff 2 _).mpr ⟨by omega, isSphericalDesignSet_hypercube hd, ?_⟩
  rw [dualConfig_hypercube hd]
  exact Finset.card_pos.mp (by rw [card_crossPolytope]; omega)

/-- For $d \ge 2$ and any potential function $f$ with convex $f''$ on $(0, 4)$, the potential of
the regular cross-polytope $\omega_{2d}^*$ attains its absolute minimum on $S^{d-1}$ at every point
of the inscribed hypercube $U_d$. -/
theorem sphericalPotential_le_crossPolytope {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 2 (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere d} (hy : y ∈ hypercube d) (x : EuclideanSphere d) :
    sphericalPotential f (crossPolytope d) y ≤ sphericalPotential f (crossPolytope d) x :=
  stiff_le_of_dim_ge_two (m := 2) hd hf hf_diff hf_conv (isStiffConfig_crossPolytope hd)
    (by rwa [dualConfig_crossPolytope hd]) x

/-- When $f''$ is strictly convex on $(0, 4)$, the global minimizers of
$p_f(\cdot, \omega_{2d}^*)$ on $S^{d-1}$ are precisely the points of $U_d$. -/
theorem eq_minPotential_iff_mem_hypercube {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 2 (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere d) :
    sphericalPotential f (crossPolytope d) z = minPotential f (crossPolytope d) ↔
      z ∈ hypercube d := by
  rw [stiff_eq_min_iff_of_dim_ge_two (m := 2) hd hf hf_diff hf_sconv
    (isStiffConfig_crossPolytope hd), dualConfig_crossPolytope hd, Finset.mem_coe]

/-- Every point of $U_d$ is a universal minimum of the regular cross-polytope $\omega_{2d}^*$. -/
theorem isUniversalMinimum_crossPolytope {d : ℕ} (hd : 2 ≤ d)
    {y : EuclideanSphere d} (hy : y ∈ hypercube d) :
    IsUniversalMinimum (crossPolytope d) y :=
  stiff_universal_of_dim_ge_two (m := 2) hd (isStiffConfig_crossPolytope hd)
    (by rwa [dualConfig_crossPolytope hd])

/-- For $d \ge 2$ and any potential function $f$ with convex $f''$ on $(0, 4)$, the potential of
the hypercube $U_d$ attains its absolute minimum on $S^{d-1}$ at every point of the regular
cross-polytope $\omega_{2d}^*$. -/
theorem sphericalPotential_le_hypercube {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 2 (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere d} (hy : y ∈ crossPolytope d) (x : EuclideanSphere d) :
    sphericalPotential f (hypercube d) y ≤ sphericalPotential f (hypercube d) x :=
  stiff_le_of_dim_ge_two (m := 2) hd hf hf_diff hf_conv (isStiffConfig_hypercube hd)
    (by rwa [dualConfig_hypercube hd]) x

/-- When $f''$ is strictly convex on $(0, 4)$, the global minimizers of $p_f(\cdot, U_d)$ on
$S^{d-1}$ are precisely the points of $\omega_{2d}^*$. -/
theorem eq_minPotential_iff_mem_crossPolytope {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 2 (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere d) :
    sphericalPotential f (hypercube d) z = minPotential f (hypercube d) ↔
      z ∈ crossPolytope d := by
  rw [stiff_eq_min_iff_of_dim_ge_two (m := 2) hd hf hf_diff hf_sconv
    (isStiffConfig_hypercube hd), dualConfig_hypercube hd, Finset.mem_coe]

/-- Every point of $\omega_{2d}^*$ is a universal minimum of the hypercube $U_d$. -/
theorem isUniversalMinimum_hypercube {d : ℕ} (hd : 2 ≤ d)
    {y : EuclideanSphere d} (hy : y ∈ crossPolytope d) :
    IsUniversalMinimum (hypercube d) y :=
  stiff_universal_of_dim_ge_two (m := 2) hd (isStiffConfig_hypercube hd)
    (by rwa [dualConfig_hypercube hd])

/-! ### 2. The $24$-Cell $\overline{\omega}_{24}$ and Dual $24$-Cell $\widetilde{\omega}_{24}$ -/

/-- A vertex of the $24$-cell $\overline{\omega}_{24} \subset S^3$: two coordinates equal to $0$
and the two coordinates $i < j$ equal to $\pm 1 / \sqrt{2}$. -/
def cell24Point (i j : Fin 4) (hij : i < j) (b₁ b₂ : Bool) : EuclideanSphere 4 :=
  ⟨((if b₁ then (1 : ℝ) else -1) / Real.sqrt 2) • EuclideanSpace.single i 1 +
    ((if b₂ then (1 : ℝ) else -1) / Real.sqrt 2) • EuclideanSpace.single j 1,
    norm_sq_eq_one_imp_mem_sphere <| by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
        EuclideanSpace.single, PiLp.single_apply, conj_trivial, ↓reduceIte, hij.ne, hij.ne',
        mul_one, mul_zero]
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h1 := sign_sq b₁
      have h2 := sign_sq b₂
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      nlinarith⟩

/-- Coordinate representation of `cell24Point i j hij b₁ b₂`. -/
theorem coe_cell24Point (i j : Fin 4) (hij : i < j) (b₁ b₂ : Bool) :
    (cell24Point i j hij b₁ b₂ : EuclideanSpace ℝ (Fin 4)) =
      ((if b₁ then (1 : ℝ) else -1) / Real.sqrt 2) • EuclideanSpace.single i 1 +
        ((if b₂ then (1 : ℝ) else -1) / Real.sqrt 2) • EuclideanSpace.single j 1 := by rfl

/-- The $24$-cell $\overline{\omega}_{24} \subset S^3 = \mathrm{EuclideanSphere}\,4$. -/
def cell24 : Finset (EuclideanSphere 4) :=
  (Finset.univ : Finset ({p : Fin 4 × Fin 4 // p.1 < p.2} × Bool × Bool)).image fun q ↦
    cell24Point q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2

/-- Definitional unfolding of `cell24`. -/
theorem cell24_def :
    cell24 =
      (Finset.univ : Finset ({p : Fin 4 × Fin 4 // p.1 < p.2} × Bool × Bool)).image fun q ↦
        cell24Point q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2 := by rfl

/-- The dual $24$-cell $\widetilde{\omega}_{24} = \omega_8^* \cup U_4 \subset S^3$. -/
def dualCell24 : Finset (EuclideanSphere 4) :=
  crossPolytope 4 ∪ hypercube 4

/-- Definitional unfolding of `dualCell24`. -/
theorem dualCell24_def : dualCell24 = crossPolytope 4 ∪ hypercube 4 := by rfl

private abbrev Cell24Idx := {p : Fin 4 × Fin 4 // p.1 < p.2} × Bool × Bool

private lemma cell24Point_apply (i j : Fin 4) (hij : i < j) (b₁ b₂ : Bool) (k : Fin 4) :
    (cell24Point i j hij b₁ b₂ : EuclideanSpace ℝ (Fin 4)) k =
      (if k = i then (if b₁ then (1 : ℝ) else -1) / Real.sqrt 2 else 0) +
      (if k = j then (if b₂ then (1 : ℝ) else -1) / Real.sqrt 2 else 0) := by
  simp only [coe_cell24Point, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply]
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]

private lemma cell24Point_injective :
    Function.Injective (fun q : Cell24Idx ↦ cell24Point q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) := by
  rintro ⟨⟨⟨i₁, j₁⟩, h₁⟩, b₁, c₁⟩ ⟨⟨⟨i₂, j₂⟩, h₂⟩, b₂, c₂⟩ heq
  dsimp only at h₁ h₂ heq
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hnz : ∀ (i j : Fin 4) (hij : i < j) (b c : Bool) (k : Fin 4),
      (cell24Point i j hij b c : EuclideanSpace ℝ (Fin 4)) k ≠ 0 ↔ k = i ∨ k = j := by
    intro i j hij b c k
    rw [cell24Point_apply]
    by_cases hki : k = i
    · subst hki; simp [hij.ne, div_ne_zero (sign_ne_zero b) hsqrt]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.ne', div_ne_zero (sign_ne_zero c) hsqrt]
      · simp [hki, hkj]
  have hsupp : ∀ k : Fin 4, (k = i₁ ∨ k = j₁) ↔ (k = i₂ ∨ k = j₂) := fun k ↦ by
    rw [← hnz i₁ j₁ h₁ b₁ c₁ k, heq, hnz i₂ j₂ h₂ b₂ c₂ k]
  have hi_eq : i₁ = i₂ := by
    rcases (hsupp i₁).mp (Or.inl rfl) with h1 | h1 <;>
      rcases (hsupp i₂).mpr (Or.inl rfl) with h2 | h2 <;> first | exact h1 | omega
  have hj_eq : j₁ = j₂ := by
    rcases (hsupp j₁).mp (Or.inr rfl) with h1 | h1 <;> first | exact h1 | omega
  subst hi_eq; subst hj_eq
  have hb : b₁ = b₂ := by
    have hv := congrArg (fun z : EuclideanSphere 4 ↦ (z : EuclideanSpace ℝ (Fin 4)) i₁) heq
    rw [cell24Point_apply, cell24Point_apply] at hv
    simp only [↓reduceIte, h₁.ne, add_zero] at hv
    exact sign_inj ((div_left_inj₀ hsqrt).mp hv)
  have hc : c₁ = c₂ := by
    have hv := congrArg (fun z : EuclideanSphere 4 ↦ (z : EuclideanSpace ℝ (Fin 4)) j₁) heq
    rw [cell24Point_apply, cell24Point_apply] at hv
    simp only [↓reduceIte, h₁.ne', zero_add] at hv
    exact sign_inj ((div_left_inj₀ hsqrt).mp hv)
  subst hb; subst hc; rfl

/-- The $24$-cell $\overline{\omega}_{24}$ has cardinality $24$. -/
@[simp]
theorem card_cell24 : cell24.card = 24 := by
  rw [cell24_def, Finset.card_image_of_injective _ cell24Point_injective, Finset.card_univ]
  decide

/-- The dual $24$-cell $\widetilde{\omega}_{24}$ has cardinality $24$. -/
@[simp]
theorem card_dualCell24 : dualCell24.card = 24 := by
  have hdisj : Disjoint (crossPolytope 4) (hypercube 4) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨i, hi⟩ := mem_crossPolytope_iff.mp hz1
    have habs := (mem_hypercube_iff (by omega)).mp hz2
    let j : Fin 4 := ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
    have hji : j ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp only [j] at this; omega
    have h0 := hi j hji
    have hj := habs j
    rw [h0, abs_zero] at hj
    have hpos : (0 : ℝ) < 1 / Real.sqrt (4 : ℕ) := by positivity
    linarith
  rw [dualCell24_def, Finset.card_union_of_disjoint hdisj, card_crossPolytope,
    card_hypercube (by omega)]
  norm_num

/-- The $24$-cell $\overline{\omega}_{24}$ is centrally symmetric. -/
theorem antipodalConfig_cell24 : antipodalConfig cell24 = cell24 := by
  have hsub : antipodalConfig cell24 ⊆ cell24 := by
    intro z hz
    rw [mem_antipodalConfig, cell24_def, Finset.mem_image] at hz
    obtain ⟨⟨⟨⟨i, j⟩, hij⟩, b₁, b₂⟩, _, h⟩ := hz
    have hzeq : z = cell24Point i j hij (!b₁) (!b₂) := by
      have h1 : z = antipodalPoint (cell24Point i j hij b₁ b₂) := by
        rw [h, antipodalPoint_antipodalPoint]
      rw [h1]; apply Subtype.ext; ext k
      rw [coe_antipodalPoint, PiLp.neg_apply, cell24Point_apply, cell24Point_apply]
      simp only [sign_neg, neg_div]
      split_ifs <;> ring
    rw [hzeq, cell24_def]
    exact Finset.mem_image.mpr ⟨(⟨(i, j), hij⟩, !b₁, !b₂), Finset.mem_univ _, rfl⟩
  exact Finset.eq_of_subset_of_card_le hsub (by simp)

private def cell24InnerTwo (a b : Cell24Idx) : ℤ :=
  let s : Bool → ℤ := fun u ↦ if u then 1 else -1
  (if a.1.1.1 = b.1.1.1 then s a.2.1 * s b.2.1 else 0) +
  (if a.1.1.1 = b.1.1.2 then s a.2.1 * s b.2.2 else 0) +
  (if a.1.1.2 = b.1.1.1 then s a.2.2 * s b.2.1 else 0) +
  (if a.1.1.2 = b.1.1.2 then s a.2.2 * s b.2.2 else 0)

private lemma inner_cell24Point_eq_div_two (a b : Cell24Idx) :
    ⟪(cell24Point a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2 : EuclideanSpace ℝ (Fin 4)),
      (cell24Point b.1.1.1 b.1.1.2 b.1.2 b.2.1 b.2.2 : EuclideanSpace ℝ (Fin 4))⟫_ℝ =
      (cell24InnerTwo a b : ℝ) / 2 := by
  have hsingle : ∀ (p q : Fin 4),
      ⟪EuclideanSpace.single p (1 : ℝ), EuclideanSpace.single q (1 : ℝ)⟫_ℝ =
        if p = q then 1 else 0 := fun p q ↦ by
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single, PiLp.single_apply]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hterm : ∀ (p q : Fin 4) (u v : Bool),
      (if u then (1 : ℝ) else -1) / Real.sqrt 2 *
        ((if v then (1 : ℝ) else -1) / Real.sqrt 2 * (if p = q then (1 : ℝ) else 0)) =
      (((if p = q then (if v then (1 : ℤ) else -1) * (if u then (1 : ℤ) else -1) else 0) : ℤ) :
        ℝ) / 2 := by
    intro p q u v
    by_cases h : p = q
    · simp only [h, ↓reduceIte]
      rw [mul_one, div_mul_div_comm, hsq2]
      cases u <;> cases v <;> norm_num
    · simp [h]
  rw [coe_cell24Point, coe_cell24Point, inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, hsingle, cell24InnerTwo]
  rw [hterm, hterm, hterm, hterm]
  push_cast
  ring

private lemma sum_cell24InnerTwo_sq (a : Cell24Idx) :
    ∑ b : Cell24Idx, ((cell24InnerTwo a b) ^ 2 - 1) = 0 := by
  revert a; decide

private lemma sum_cell24InnerTwo_quartic (a : Cell24Idx) :
    ∑ b : Cell24Idx, ((cell24InnerTwo a b) ^ 4 - 3 * (cell24InnerTwo a b) ^ 2 + 1) = 0 := by
  revert a; decide

/-- The $24$-cell $\overline{\omega}_{24} \subset S^3$ is a spherical $5$-design. -/
theorem isSphericalDesignSet_cell24 : IsSphericalDesignSet 5 cell24 := by
  have hne : cell24.Nonempty := Finset.card_pos.mp (by rw [card_cell24]; norm_num)
  refine (isSphericalDesignSet_iff_sum_gegenbauer_eq_zero (d := 3) (by omega) hne).mpr
    fun k hk1 hk5 ↦ ?_
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨0, by omega⟩
      antipodalConfig_cell24
  · rw [cell24_def, Finset.sum_image (fun _ _ _ _ h ↦ cell24Point_injective h)]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ cell24Point_injective h)]
    have hrew : ∀ b : Cell24Idx,
        (sphericalGegenbauerPoly ℝ 4 2).eval
            ⟪(cell24Point a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2 : EuclideanSpace ℝ (Fin 4)),
              (cell24Point b.1.1.1 b.1.1.2 b.1.2 b.2.1 b.2.2 : EuclideanSpace ℝ (Fin 4))⟫_ℝ =
          (((cell24InnerTwo a b) ^ 2 - 1 : ℤ) : ℝ) / 3 := fun b ↦ by
      rw [eval_sphericalGegenbauerPoly_two (d := 3) (by omega), inner_cell24Point_eq_div_two]
      push_cast; ring
    rw [Finset.sum_congr rfl fun b _ ↦ hrew b, ← Finset.sum_div, ← Int.cast_sum,
      sum_cell24InnerTwo_sq a, Int.cast_zero, zero_div]
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨1, by omega⟩
      antipodalConfig_cell24
  · rw [cell24_def, Finset.sum_image (fun _ _ _ _ h ↦ cell24Point_injective h)]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ cell24Point_injective h)]
    have hrew : ∀ b : Cell24Idx,
        (sphericalGegenbauerPoly ℝ 4 4).eval
            ⟪(cell24Point a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2 : EuclideanSpace ℝ (Fin 4)),
              (cell24Point b.1.1.1 b.1.1.2 b.1.2 b.2.1 b.2.2 : EuclideanSpace ℝ (Fin 4))⟫_ℝ =
          (((cell24InnerTwo a b) ^ 4 - 3 * (cell24InnerTwo a b) ^ 2 + 1 : ℤ) : ℝ) / 5 := fun b ↦ by
      rw [eval_sphericalGegenbauerPoly_four (d := 3) (by omega), inner_cell24Point_eq_div_two]
      push_cast; ring
    rw [Finset.sum_congr rfl fun b _ ↦ hrew b, ← Finset.sum_div, ← Int.cast_sum,
      sum_cell24InnerTwo_quartic a, Int.cast_zero, zero_div]
  · exact sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd ⟨2, by omega⟩
      antipodalConfig_cell24

private lemma inner_cell24Point_eq (z : EuclideanSphere 4) (i j : Fin 4) (hij : i < j)
    (b₁ b₂ : Bool) :
    ⟪(z : EuclideanSpace ℝ (Fin 4)),
      (cell24Point i j hij b₁ b₂ : EuclideanSpace ℝ (Fin 4))⟫_ℝ =
      ((if b₁ then (1 : ℝ) else -1) * z.1 i + (if b₂ then (1 : ℝ) else -1) * z.1 j) /
        Real.sqrt 2 := by
  rw [coe_cell24Point, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp only [one_mul, conj_trivial]
  ring

private lemma dualCell24_subset_dualConfig_cell24 :
    (dualCell24 : Set (EuclideanSphere 4)) ⊆ dualConfig 3 cell24 := by
  intro z hz
  rw [mem_dualConfig]
  have hsub : dotProductSet z cell24 ⊆ {-1 / Real.sqrt 2, 0, 1 / Real.sqrt 2} := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_dotProductSet.mp ht
    rw [cell24_def, Finset.mem_image] at hy
    obtain ⟨⟨⟨⟨i, j⟩, hij⟩, b₁, b₂⟩, _, rfl⟩ := hy
    dsimp only at hij
    rw [inner_cell24Point_eq]
    rw [Finset.mem_coe, dualCell24_def, Finset.mem_union] at hz
    rcases hz with hcp | hcube
    · rw [crossPolytope_def, Finset.mem_image] at hcp
      obtain ⟨⟨k, c⟩, _, rfl⟩ := hcp
      simp only [coe_crossPolytopePoint, EuclideanSpace.single, PiLp.single_apply]
      by_cases hki : i = k
      · subst hki
        have hjk : j ≠ i := hij.ne'
        simp only [↓reduceIte, hjk, mul_zero, add_zero]
        cases b₁ <;> cases c <;> simp [neg_div]
      · by_cases hkj : j = k
        · subst hkj
          simp only [hki, ↓reduceIte, mul_zero, zero_add]
          cases b₂ <;> cases c <;> simp [neg_div]
        · simp [hki, hkj]
    · rw [hypercube_def, dite_eq_left (by omega), Finset.mem_image] at hcube
      obtain ⟨σ, _, rfl⟩ := hcube
      simp only [coe_hypercubePoint, WithLp.ofLp_toLp,
        show Real.sqrt ((4 : ℕ) : ℝ) = 2 by
          rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      cases b₁ <;> cases b₂ <;> cases σ i <;> cases σ j <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] <;>
        first | (left; ring1) | (right; left; ring1) | (right; right; ring1)
  calc (dotProductSet z cell24).card
      ≤ ({-1 / Real.sqrt 2, 0, 1 / Real.sqrt 2} : Finset ℝ).card := Finset.card_le_card hsub
    _ ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        exact Nat.add_le_add_right Finset.card_le_two 1

/-- The $24$-cell $\overline{\omega}_{24} \subset S^3$ is $3$-stiff. -/
theorem isStiffConfig_cell24 : IsStiffConfig 3 cell24 := by
  refine (isStiffConfig_iff 3 cell24).mpr ⟨by omega, isSphericalDesignSet_cell24, ?_⟩
  refine ⟨crossPolytopePoint 4 0 true, dualCell24_subset_dualConfig_cell24 ?_⟩
  rw [Finset.mem_coe, dualCell24_def, Finset.mem_union]
  left
  rw [crossPolytope_def]
  exact Finset.mem_image.mpr ⟨(0, true), Finset.mem_univ _, rfl⟩

/-- The dual configuration $\mathcal{D}_3(\overline{\omega}_{24})$ of the $24$-cell
$\overline{\omega}_{24} \subset S^3$ is the dual $24$-cell
$\widetilde{\omega}_{24} = \omega_8^* \cup U_4$. -/
theorem dualConfig_cell24 :
    dualConfig 3 cell24 = (dualCell24 : Set (EuclideanSphere 4)) := by
  refine Set.Subset.antisymm ?_ dualCell24_subset_dualConfig_cell24
  intro z hz
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdot : dotProductSet z cell24 = {-1 / Real.sqrt 2, 0, 1 / Real.sqrt 2} := by
    have h := dotProductSet_eq_of_isStiffConfig_three (d := 3) (by omega) isStiffConfig_cell24 hz
    have hval : Real.sqrt (3 / ((3 : ℕ) + 3 : ℝ)) = 1 / Real.sqrt 2 := by
      rw [show (3 : ℝ) / ((3 : ℕ) + 3 : ℝ) = 1 / 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_one]
    rw [hval, show -(1 / Real.sqrt 2) = -1 / Real.sqrt 2 by ring] at h
    exact h
  have hpair : ∀ (i j : Fin 4), i < j → ∀ b₁ b₂ : Bool,
      ((if b₁ then (1 : ℝ) else -1) * z.1 i + (if b₂ then (1 : ℝ) else -1) * z.1 j) ∈
        ({-1, 0, 1} : Set ℝ) := by
    intro i j hij b₁ b₂
    have hmem : ((if b₁ then (1 : ℝ) else -1) * z.1 i + (if b₂ then (1 : ℝ) else -1) * z.1 j) /
        Real.sqrt 2 ∈ ({-1 / Real.sqrt 2, 0, 1 / Real.sqrt 2} : Finset ℝ) := by
      rw [← hdot, ← inner_cell24Point_eq z i j hij b₁ b₂]
      refine mem_dotProductSet.mpr ⟨cell24Point i j hij b₁ b₂, ?_, rfl⟩
      rw [cell24_def]
      exact Finset.mem_image.mpr ⟨(⟨(i, j), hij⟩, b₁, b₂), Finset.mem_univ _, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hmem with h | h | h
    · left; exact (div_left_inj₀ hsqrt2.ne').mp h
    · right; left; exact (div_eq_zero_iff.mp h).resolve_right hsqrt2.ne'
    · right; right; exact (div_left_inj₀ hsqrt2.ne').mp h
  have habs_half : ∀ {i j : Fin 4}, i ≠ j → 0 < |z.1 i| → 0 < |z.1 j| →
      |z.1 i| = 1 / 2 ∧ |z.1 j| = 1 / 2 := by
    have hlt : ∀ {i j : Fin 4}, i < j → 0 < |z.1 i| → 0 < |z.1 j| →
        |z.1 i| = 1 / 2 ∧ |z.1 j| = 1 / 2 := by
      intro i j hij hi hj
      have hsum := hpair i j hij (decide (0 ≤ z.1 i)) (decide (0 ≤ z.1 j))
      have hdif := hpair i j hij (decide (0 ≤ z.1 i)) (!(decide (0 ≤ z.1 j)))
      rw [sign_decide_mul, sign_decide_mul] at hsum
      rw [sign_neg, neg_mul, sign_decide_mul, sign_decide_mul] at hdif
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsum hdif
      rcases hsum with h1 | h1 | h1 <;> rcases hdif with h2 | h2 | h2 <;>
        first | linarith | exact ⟨by linarith, by linarith⟩
    intro i j hij hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h hi hj
    · exact (hlt h hj hi).symm
  rw [Finset.mem_coe, dualCell24_def, Finset.mem_union]
  by_cases htwo : ∃ i₁ i₂ : Fin 4, i₁ ≠ i₂ ∧ 0 < |z.1 i₁| ∧ 0 < |z.1 i₂|
  · right
    obtain ⟨i₁, i₂, h12, hi₁, hi₂⟩ := htwo
    have hle_quarter : ∀ k : Fin 4, (z.1 k) ^ 2 ≤ 1 / 4 := fun k ↦ by
      by_cases hk0 : z.1 k = 0
      · rw [hk0]; norm_num
      · have hk_pos : 0 < |z.1 k| := abs_pos.mpr hk0
        have hk_half : |z.1 k| = 1 / 2 := by
          by_cases hk1 : k = i₁
          · subst hk1; exact (habs_half h12 hi₁ hi₂).1
          · exact (habs_half hk1 hk_pos hi₁).1
        rw [← sq_abs, hk_half]; norm_num
    have hsum1 : ∑ k : Fin 4, (z.1 k) ^ 2 = ∑ _k : Fin 4, (1 / 4 : ℝ) := by
      have hnorm : ‖(z : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp z.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simp only [Real.norm_eq_abs, sq_abs] at hnorm
      rw [hnorm]; norm_num
    have heq_quarter : ∀ k : Fin 4, (z.1 k) ^ 2 = 1 / 4 := fun k ↦ by
      by_contra hne
      have hlt : (z.1 k) ^ 2 < 1 / 4 := lt_of_le_of_ne (hle_quarter k) hne
      have hsum_lt : ∑ j : Fin 4, (z.1 j) ^ 2 < ∑ _j : Fin 4, (1 / 4 : ℝ) :=
        Finset.sum_lt_sum (fun j _ ↦ hle_quarter j) ⟨k, Finset.mem_univ k, hlt⟩
      linarith
    refine (mem_hypercube_iff (by omega)).mpr fun k ↦ ?_
    have hsq4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq4]
    have hqk := heq_quarter k
    nlinarith [sq_abs (z.1 k), abs_nonneg (z.1 k)]
  · left
    push Not at htwo
    obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero z
    refine mem_crossPolytope_iff.mpr ⟨i₀, fun j hji ↦ ?_⟩
    have hle := htwo i₀ j (Ne.symm hji) (abs_pos.mpr hi₀)
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

/-- For any potential function $f$ with convex $f^{(4)}$ on $(0, 4)$, the potential of the
$24$-cell $\overline{\omega}_{24}$ attains its absolute minimum on $S^3$ at every point of the dual
$24$-cell $\widetilde{\omega}_{24}$. -/
theorem sphericalPotential_le_cell24 {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 4,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 4 (fun u ↦ (f u).toReal)))
    {y : EuclideanSphere 4} (hy : y ∈ dualCell24) (x : EuclideanSphere 4) :
    sphericalPotential f cell24 y ≤ sphericalPotential f cell24 x :=
  sphericalPotential_le_of_isStiffConfig (d := 3) (m := 3) (by omega) hf hf_diff hf_conv
    isStiffConfig_cell24 (by rwa [dualConfig_cell24]) x

/-- When $f^{(4)}$ is strictly convex on $(0, 4)$, the global minimizers of
$p_f(\cdot, \overline{\omega}_{24})$ on $S^3$ are precisely the points of the dual $24$-cell
$\widetilde{\omega}_{24}$. -/
theorem eq_minPotential_iff_mem_dualCell24 {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 4,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 4 (fun u ↦ (f u).toReal)))
    (z : EuclideanSphere 4) :
    sphericalPotential f cell24 z = minPotential f cell24 ↔ z ∈ dualCell24 := by
  rw [eq_minPotential_iff_mem_dualConfig_of_isStiffConfig (d := 3) (m := 3) (by omega) hf hf_diff
    hf_sconv isStiffConfig_cell24, dualConfig_cell24, Finset.mem_coe]

/-- Every point of $\widetilde{\omega}_{24}$ is a universal minimum of the $24$-cell
$\overline{\omega}_{24}$. -/
theorem isUniversalMinimum_cell24 {y : EuclideanSphere 4} (hy : y ∈ dualCell24) :
    IsUniversalMinimum cell24 y :=
  isUniversalMinimum_of_isStiffConfig (d := 3) (m := 3) (by omega) isStiffConfig_cell24
    (by rwa [dualConfig_cell24])

/-! ### 3. Strongly $2$-Sharp Configurations -/

/-- For any strongly $2$-sharp configuration $\omega \subset S^d$ ($d \ge 1$, such as the Schläfli
configuration $\overline{\omega}_{27} \subset S^5$ or the McLaughlin configuration
$\overline{\omega}_{275} \subset S^{21}$) and any potential function $f$ with concave $f'''$ on
$(0, 4)$, $p_f(\cdot, \omega)$ attains its absolute minimum on $S^d$ at every point of
$-\omega$. -/
theorem sphericalPotential_le_of_isStronglySharpConfig_two {d : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 3,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 3 (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig 2 ω)
    {y : EuclideanSphere (d + 1)} (hy : y ∈ antipodalConfig ω) (x : EuclideanSphere (d + 1)) :
    sphericalPotential f ω y ≤ sphericalPotential f ω x :=
  sphericalPotential_le_of_isStronglySharpConfig (m := 2) hd hf hf_diff hf_conc hω hy x

/-- When $f'''$ is strictly concave on $(0, 4)$, the global minimizers of $p_f(\cdot, \omega)$ for
any strongly $2$-sharp configuration $\omega \subset S^d$ ($d \ge 1$) are precisely the points of
$-\omega$. -/
theorem eq_minPotential_iff_mem_antipodal_of_isStronglySharpConfig_two {d : ℕ} (hd : 1 ≤ d)
    {f : ℝ → EReal} (hf : IsPotentialFunction f)
    (hf_diff : ∀ k < 3,
      DifferentiableOn ℝ (iteratedDeriv k (fun u ↦ (f u).toReal)) (Ioo (0 : ℝ) 4))
    (hf_sconc : StrictConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv 3 (fun u ↦ (f u).toReal)))
    {ω : Finset (EuclideanSphere (d + 1))} (hω : IsStronglySharpConfig 2 ω)
    (z : EuclideanSphere (d + 1)) :
    sphericalPotential f ω z = minPotential f ω ↔ z ∈ antipodalConfig ω :=
  eq_minPotential_iff_mem_antipodalConfig_of_isStronglySharpConfig (m := 2) hd hf hf_diff
    hf_sconc hω z

end Papers.arxiv_2212_04594

end
