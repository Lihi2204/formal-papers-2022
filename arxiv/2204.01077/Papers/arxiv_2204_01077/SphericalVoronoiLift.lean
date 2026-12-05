module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.CrescentConfiguration

/-!
# Paraboloid Lifting and Spherical Voronoi Triple/Quadruple Algebra (`arXiv:2204.01077`, §2.4)

Develops the paraboloid lifting map `siteLiftVec : ℝ² → ℝ³` underlying the spherical order-$k$
Voronoi tessellation on $\mathbb{S}^2 \subset \mathbb{R}^3$, the northern inverse stereographic
lift `northernLift`, and general-position non-degeneracy for triples and quadruples of sites.

## Main declarations

- `siteLiftVec`, `siteLiftVec_injective`, `northernLift`, `inner_northernLift_siteLiftVec_lt_iff`
- `linearIndependent_siteLiftVec_sub`, `tripleEquidistantSet`, `tripleEquidistantSet_eq_pair`,
  `tripleEquidistantSet_coord_two_ne_zero`, `no_four_equal_score_of_generalPosition`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 412–425).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Paraboloid Lifting Map and Inner-Product Identities -/

section Lifting

/-- Paraboloid lifting of a planar site `a ∈ ℝ²` to `(-2 a₀, -2 a₁, ‖a‖²) ∈ ℝ³`. -/
noncomputable def siteLiftVec (a : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-2 * a 0, -2 * a 1, ‖a‖ ^ 2]

theorem siteLiftVec_def (a : EuclideanSpace ℝ (Fin 2)) :
    siteLiftVec a = WithLp.toLp 2 ![-2 * a 0, -2 * a 1, ‖a‖ ^ 2] := by rfl

@[simp, grind =]
theorem siteLiftVec_apply (a : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    siteLiftVec a i = ![-2 * a 0, -2 * a 1, ‖a‖ ^ 2] i := by rfl

theorem siteLiftVec_injective : Function.Injective siteLiftVec := by
  intro a b hab
  have h0 : siteLiftVec a 0 = siteLiftVec b 0 := congrArg (fun v ↦ v 0) hab
  have h1 : siteLiftVec a 1 = siteLiftVec b 1 := congrArg (fun v ↦ v 1) hab
  simp only [siteLiftVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  ext i
  rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi | hi
  · rw [show i = 0 from Fin.ext hi]; linarith
  · rw [show i = 1 from Fin.ext hi]; linarith

theorem inner_siteLiftVec_eq (p : EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ p (siteLiftVec a) = -2 * (p 0 * a 0 + p 1 * a 1) + p 2 * ‖a‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, siteLiftVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem inner_siteLiftVec_eq_of_coord_two_ne_zero {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 2 ≠ 0) (a : EuclideanSpace ℝ (Fin 2)) :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p 0 / p 2, p 1 / p 2]
    inner ℝ p (siteLiftVec a) = p 2 * (dist x a ^ 2 - ‖x‖ ^ 2) := by
  intro x
  rw [inner_siteLiftVec_eq, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, x, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

theorem inner_siteLiftVec_eq_of_coord_two_eq_zero {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 2 = 0) (a : EuclideanSpace ℝ (Fin 2)) :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p 0, p 1]
    inner ℝ p (siteLiftVec a) = -2 * inner ℝ u a := by
  intro u
  rw [inner_siteLiftVec_eq, hp, zero_mul, add_zero, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, u, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Inverse stereographic lift of `x ∈ ℝ²` into the northern hemisphere of `S²`. -/
noncomputable def northernLift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • WithLp.toLp 2 ![x 0, x 1, 1]

theorem northernLift_def (x : EuclideanSpace ℝ (Fin 2)) :
    northernLift x = (Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • WithLp.toLp 2 ![x 0, x 1, 1] := by rfl

@[simp, grind =]
theorem northernLift_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    northernLift x i = (Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ * ![x 0, x 1, 1] i := by rfl

private lemma norm_toLp_liftVec_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(WithLp.toLp 2 ![x 0, x 1, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖x‖ ^ 2 + 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem northernLift_mem_sphere (x : EuclideanSpace ℝ (Fin 2)) :
    northernLift x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hpos : 0 < Real.sqrt (‖x‖ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hnorm : ‖(WithLp.toLp 2 ![x 0, x 1, 1] : EuclideanSpace ℝ (Fin 3))‖ =
      Real.sqrt (‖x‖ ^ 2 + 1) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_liftVec_sq]
  rw [Metric.mem_sphere, dist_zero_right, northernLift_def, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hpos, hnorm]
  exact inv_mul_cancel₀ hpos.ne'

theorem northernLift_coord_two_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < northernLift x 2 := by
  simp only [northernLift_apply, Matrix.cons_val]
  rw [mul_one, inv_pos]
  exact Real.sqrt_pos.2 (by positivity)

theorem inner_northernLift_siteLiftVec (x a : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (northernLift x) (siteLiftVec a) =
      (Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ * (dist x a ^ 2 - ‖x‖ ^ 2) := by
  have h2 : northernLift x 2 ≠ 0 := (northernLift_coord_two_pos x).ne'
  have h := inner_siteLiftVec_eq_of_coord_two_ne_zero h2 a
  have hsqrt : Real.sqrt (‖x‖ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hx : WithLp.toLp 2 ![northernLift x 0 / northernLift x 2,
      northernLift x 1 / northernLift x 2] = x := by
    ext i
    rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi | hi
    · rw [show i = 0 from Fin.ext hi]
      simp only [northernLift_apply, Matrix.cons_val_zero, Matrix.cons_val, mul_one,
        div_eq_mul_inv, inv_inv]
      field_simp [hsqrt]
    · rw [show i = 1 from Fin.ext hi]
      simp only [northernLift_apply, Matrix.cons_val_one, Matrix.cons_val, mul_one,
        div_eq_mul_inv, inv_inv]
      field_simp [hsqrt]
  rw [hx] at h
  simpa [northernLift_apply] using h

theorem inner_northernLift_siteLiftVec_lt_iff (x a b : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (northernLift x) (siteLiftVec a) < inner ℝ (northernLift x) (siteLiftVec b) ↔
      dist x a < dist x b := by
  rw [inner_northernLift_siteLiftVec, inner_northernLift_siteLiftVec]
  have hinv : 0 < (Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  rw [mul_lt_mul_iff_right₀ hinv, sub_lt_sub_iff_right]
  exact ⟨fun h ↦ by nlinarith [dist_nonneg (x := x) (y := a), dist_nonneg (x := x) (y := b)],
    fun h ↦ by nlinarith [dist_nonneg (x := x) (y := a), dist_nonneg (x := x) (y := b)]⟩

theorem inner_northernLift_siteLiftVec_le_iff (x a b : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (northernLift x) (siteLiftVec a) ≤ inner ℝ (northernLift x) (siteLiftVec b) ↔
      dist x a ≤ dist x b := by
  rw [← not_lt, ← not_lt, inner_northernLift_siteLiftVec_lt_iff]

end Lifting

/-! ### Three-Point and Four-Point Lifting Algebra -/

section TripleQuadruple

private noncomputable def cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma cross3_apply (u v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    cross3 u v i = ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] i :=
  rfl

private lemma inner_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (cross3 u v) u = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, cross3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma inner_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (cross3 u v) v = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, cross3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma inner_cross3_self_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [star_trivial, cross3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma cross3_eq_zero_iff_not_linearIndependent (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = 0 ↔ ¬ LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hcr hli
    by_cases hu : u = 0
    · have hc := hli ![1, 0] (by simp [Fin.sum_univ_two, hu]) 0
      simp at hc
    · obtain ⟨k, hk⟩ : ∃ k : Fin 3, u k ≠ 0 := by
        by_contra! hall
        exact hu (by ext i; exact hall i)
      have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by
        simpa [cross3_apply] using congrArg (fun x ↦ x 0) hcr
      have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by
        simpa [cross3_apply] using congrArg (fun x ↦ x 1) hcr
      have h2 : u 0 * v 1 - u 1 * v 0 = 0 := by
        simpa [cross3_apply] using congrArg (fun x ↦ x 2) hcr
      have hk0 : k = 0 ∨ k = 1 ∨ k = 2 := by
        rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2) with h' | h' | h'
        · exact Or.inl (Fin.ext h')
        · exact Or.inr (Or.inl (Fin.ext h'))
        · exact Or.inr (Or.inr (Fin.ext h'))
      have hcomb : v k • u + (-u k) • v = 0 := by
        ext i
        have hi0 : i = 0 ∨ i = 1 ∨ i = 2 := by
          rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h' | h' | h'
          · exact Or.inl (Fin.ext h')
          · exact Or.inr (Or.inl (Fin.ext h'))
          · exact Or.inr (Or.inr (Fin.ext h'))
        rcases hk0 with rfl | rfl | rfl <;> rcases hi0 with rfl | rfl | rfl <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
            linarith
      have hc := hli ![v k, -u k] (by simpa [Fin.sum_univ_two] using hcomb) 1
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hc
      exact hk (neg_eq_zero.1 hc)
  · intro hnot
    push Not at hnot
    obtain ⟨c, hsum, i, hi⟩ := hnot
    rw [Fin.sum_univ_two] at hsum
    have hcr_inner : inner ℝ (cross3 u v) (cross3 u v) = 0 := by
      have hsq := inner_cross3_self_sq u v
      have hcs : |inner ℝ u v| = ‖u‖ * ‖v‖ := by
        have hc0 : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
          by_contra! h
          rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi' | hi'
          · rw [show i = 0 from Fin.ext hi'] at hi; exact hi h.1
          · rw [show i = 1 from Fin.ext hi'] at hi; exact hi h.2
        rcases hc0 with hc0 | hc1
        · have hu : u = (-(c 1 / c 0)) • v := by
            apply smul_right_injective (EuclideanSpace ℝ (Fin 3)) hc0
            calc c 0 • u = -(c 1 • v) := eq_neg_of_add_eq_zero_left hsum
              _ = (-c 1) • v := (neg_smul (c 1) v).symm
              _ = c 0 • (-(c 1 / c 0)) • v := by
                rw [smul_smul]; congr 1; field_simp
          rw [hu, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_mul,
            real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖v‖)]
          ring
        · have hv : v = (-(c 0 / c 1)) • u := by
            apply smul_right_injective (EuclideanSpace ℝ (Fin 3)) hc1
            calc c 1 • v = -(c 0 • u) := eq_neg_of_add_eq_zero_right hsum
              _ = (-c 0) • u := (neg_smul (c 0) u).symm
              _ = c 1 • (-(c 0 / c 1)) • u := by
                rw [smul_smul]; congr 1; field_simp
          rw [hv, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_mul,
            real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖u‖)]
          ring
      have hsq0 : ‖cross3 u v‖ ^ 2 = 0 := by
        rw [hsq, ← sq_abs (inner ℝ u v), hcs]; ring
      rwa [real_inner_self_eq_norm_sq]
    exact inner_self_eq_zero.1 hcr_inner

/-- For any three distinct planar sites `a, b, c`, the lifted difference vectors
`siteLiftVec b - siteLiftVec a` and `siteLiftVec c - siteLiftVec a` are linearly independent
in `ℝ³`. -/
theorem linearIndependent_siteLiftVec_sub {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    LinearIndependent ℝ ![siteLiftVec b - siteLiftVec a, siteLiftVec c - siteLiftVec a] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have hg0 : g 0 * (-2 * b 0 - -2 * a 0) + g 1 * (-2 * c 0 - -2 * a 0) = 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, siteLiftVec_apply] using congrArg (fun v ↦ v 0) hg
  have hg1 : g 0 * (-2 * b 1 - -2 * a 1) + g 1 * (-2 * c 1 - -2 * a 1) = 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, siteLiftVec_apply] using congrArg (fun v ↦ v 1) hg
  have hg2 : g 0 * (‖b‖ ^ 2 - ‖a‖ ^ 2) + g 1 * (‖c‖ ^ 2 - ‖a‖ ^ 2) = 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, siteLiftVec_apply] using congrArg (fun v ↦ v 2) hg
  have hxy : g 0 • (b - a) + g 1 • (c - a) = 0 := by
    ext i
    rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi' | hi'
    · rw [show i = 0 from Fin.ext hi']
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
      linarith
    · rw [show i = 1 from Fin.ext hi']
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
      linarith
  by_cases hsum : g 0 + g 1 = 0
  · have hbc_smul : g 0 • (b - c) = 0 := by
      have h1 : g 1 = -g 0 := by linarith
      calc g 0 • (b - c) = g 0 • (b - a) + g 1 • (c - a) := by rw [h1]; module
        _ = 0 := hxy
    rcases smul_eq_zero.1 hbc_smul with hg0' | hbc'
    · intro i
      rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi' | hi'
      · rw [show i = 0 from Fin.ext hi']; exact hg0'
      · rw [show i = 1 from Fin.ext hi']; linarith
    · exact False.elim (hbc (sub_eq_zero.1 hbc'))
  · let α : ℝ := g 0 / (g 0 + g 1)
    let β : ℝ := g 1 / (g 0 + g 1)
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp
    have ha_comb : α • b + β • c = a := by
      have h1 : (g 0 + g 1) • (α • b + β • c) = (g 0 + g 1) • a := by
        have h2 : g 0 • b + g 1 • c = (g 0 + g 1) • a := by
          have : g 0 • b + g 1 • c - (g 0 + g 1) • a = g 0 • (b - a) + g 1 • (c - a) := by
            module
          rw [hxy] at this
          exact sub_eq_zero.1 this
        calc (g 0 + g 1) • (α • b + β • c)
            = ((g 0 + g 1) * α) • b + ((g 0 + g 1) * β) • c := by
              rw [smul_add, smul_smul, smul_smul]
          _ = g 0 • b + g 1 • c := by
              dsimp [α, β]; rw [mul_div_cancel₀ _ hsum, mul_div_cancel₀ _ hsum]
          _ = (g 0 + g 1) • a := h2
      exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) hsum h1
    have hnorm_comb : α * ‖b‖ ^ 2 + β * ‖c‖ ^ 2 = ‖a‖ ^ 2 := by
      have h1 : (g 0 + g 1) * (α * ‖b‖ ^ 2 + β * ‖c‖ ^ 2) = (g 0 + g 1) * ‖a‖ ^ 2 := by
        have h2 : g 0 * ‖b‖ ^ 2 + g 1 * ‖c‖ ^ 2 = (g 0 + g 1) * ‖a‖ ^ 2 := by linarith
        calc (g 0 + g 1) * (α * ‖b‖ ^ 2 + β * ‖c‖ ^ 2)
            = ((g 0 + g 1) * α) * ‖b‖ ^ 2 + ((g 0 + g 1) * β) * ‖c‖ ^ 2 := by ring
          _ = g 0 * ‖b‖ ^ 2 + g 1 * ‖c‖ ^ 2 := by
              dsimp [α, β]; rw [mul_div_cancel₀ _ hsum, mul_div_cancel₀ _ hsum]
          _ = (g 0 + g 1) * ‖a‖ ^ 2 := h2
      exact mul_left_cancel₀ hsum h1
    have hdiff : α * β * ‖b - c‖ ^ 2 = 0 := by
      have hsq_b := EuclideanSpace.real_norm_sq_eq b
      have hsq_c := EuclideanSpace.real_norm_sq_eq c
      have hsq_a := EuclideanSpace.real_norm_sq_eq a
      have hsq_bc := EuclideanSpace.real_norm_sq_eq (b - c)
      have ha0 : a 0 = α * b 0 + β * c 0 :=
        (congrArg (fun v ↦ v 0) ha_comb).symm
      have ha1 : a 1 = α * b 1 + β * c 1 :=
        (congrArg (fun v ↦ v 1) ha_comb).symm
      rw [Fin.sum_univ_two] at hsq_b hsq_c hsq_a hsq_bc
      simp only [PiLp.sub_apply] at hsq_bc
      rw [hsq_b, hsq_c, hsq_a, ha0, ha1] at hnorm_comb
      rw [hsq_bc]
      have hβ : β = 1 - α := by linarith
      rw [hβ] at hnorm_comb ⊢
      nlinarith
    have hbc_pos : ‖b - c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hbc))
    rcases mul_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right hbc_pos) with hα0 | hβ0
    · have hc : c = a := by
        have hβ1 : β = 1 := by linarith
        rw [hα0, zero_smul, zero_add, hβ1, one_smul] at ha_comb
        exact ha_comb
      exact False.elim (hac hc.symm)
    · have hb : b = a := by
        have hα1 : α = 1 := by linarith
        rw [hβ0, zero_smul, add_zero, hα1, one_smul] at ha_comb
        exact ha_comb
      exact False.elim (hab hb.symm)

private lemma orthog_eq_smul_cross3 {u v p : EuclideanSpace ℝ (Fin 3)}
    (hcr : cross3 u v ≠ 0) (hpu : inner ℝ p u = 0) (hpv : inner ℝ p v = 0) :
    ∃ t : ℝ, p = t • cross3 u v := by
  have hp_u : p 0 * u 0 + p 1 * u 1 + p 2 * u 2 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      mul_comm] using hpu
  have hp_v : p 0 * v 0 + p 1 * v 1 + p 2 * v 2 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      mul_comm] using hpv
  have hcw : cross3 (cross3 u v) p = 0 := by
    ext i
    have hi0 : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h' | h' | h'
      · exact Or.inl (Fin.ext h')
      · exact Or.inr (Or.inl (Fin.ext h'))
      · exact Or.inr (Or.inr (Fin.ext h'))
    rcases hi0 with rfl | rfl | rfl <;>
      simp only [cross3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        PiLp.zero_apply]
    · linear_combination v 0 * hp_u - u 0 * hp_v
    · linear_combination v 1 * hp_u - u 1 * hp_v
    · linear_combination v 2 * hp_u - u 2 * hp_v
  have hnot := (cross3_eq_zero_iff_not_linearIndependent (cross3 u v) p).1 hcw
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨c, hsum, i, hi⟩ := hnot
  rw [Fin.sum_univ_two] at hsum
  by_cases hc1 : c 1 = 0
  · have hc0 : c 0 ≠ 0 := by
      rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi' | hi'
      · rw [show i = 0 from Fin.ext hi'] at hi; exact hi
      · rw [show i = 1 from Fin.ext hi'] at hi; exact False.elim (hi hc1)
    rw [hc1, zero_smul, add_zero] at hsum
    exact False.elim (hcr (smul_eq_zero.1 hsum |>.resolve_left hc0))
  · refine ⟨-(c 0 / c 1), ?_⟩
    apply smul_right_injective (EuclideanSpace ℝ (Fin 3)) hc1
    calc c 1 • p = -(c 0 • cross3 u v) := eq_neg_of_add_eq_zero_right hsum
      _ = (-c 0) • cross3 u v := (neg_smul (c 0) (cross3 u v)).symm
      _ = c 1 • (-(c 0 / c 1)) • cross3 u v := by rw [smul_smul]; congr 1; field_simp

/-- The set of points on `S²` giving equal lifting score to all sites in `T`. -/
noncomputable def tripleEquidistantSet (T : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
    ∀ x ∈ T, ∀ y ∈ T, inner ℝ p (siteLiftVec x) = inner ℝ p (siteLiftVec y)}

theorem tripleEquidistantSet_def (T : Finset (EuclideanSpace ℝ (Fin 2))) :
    tripleEquidistantSet T =
      {p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ∀ x ∈ T, ∀ y ∈ T, inner ℝ p (siteLiftVec x) = inner ℝ p (siteLiftVec y)} := by rfl

@[simp, grind =]
theorem mem_tripleEquidistantSet_iff {T : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ tripleEquidistantSet T ↔
      p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
        ∀ x ∈ T, ∀ y ∈ T, inner ℝ p (siteLiftVec x) = inner ℝ p (siteLiftVec y) := Iff.rfl

theorem tripleEquidistantSet_eq_pair {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ p₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      tripleEquidistantSet ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) = {p₀, -p₀} := by
  let u := siteLiftVec b - siteLiftVec a
  let v := siteLiftVec c - siteLiftVec a
  let w := cross3 u v
  have hli := linearIndependent_siteLiftVec_sub hab hbc hac
  have hw_ne : w ≠ 0 := fun h ↦
    (cross3_eq_zero_iff_not_linearIndependent u v).1 h hli
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  let p₀ := (‖w‖)⁻¹ • w
  have hp₀_sphere : p₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hw_norm_pos, inv_mul_cancel₀ hw_norm_pos.ne']
  have hp₀_eq : ∀ x ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))),
      inner ℝ p₀ (siteLiftVec x) = inner ℝ p₀ (siteLiftVec a) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | hxb | hxc
    · rfl
    · rw [hxb, ← sub_eq_zero, ← inner_sub_right, real_inner_smul_left,
        show siteLiftVec b - siteLiftVec a = u from rfl,
        inner_cross3_left, mul_zero]
    · rw [hxc, ← sub_eq_zero, ← inner_sub_right, real_inner_smul_left,
        show siteLiftVec c - siteLiftVec a = v from rfl,
        inner_cross3_right, mul_zero]
  refine ⟨p₀, hp₀_sphere, Set.Subset.antisymm ?_ ?_⟩
  · intro p ⟨hp_sp, hp_eq⟩
    have hpu : inner ℝ p u = 0 := by
      rw [inner_sub_right, sub_eq_zero]
      exact hp_eq b (by simp) a (by simp)
    have hpv : inner ℝ p v = 0 := by
      rw [inner_sub_right, sub_eq_zero]
      exact hp_eq c (by simp) a (by simp)
    obtain ⟨t, rfl⟩ := orthog_eq_smul_cross3 hw_ne hpu hpv
    have hp_norm : ‖t • w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp_sp
    rw [norm_smul, Real.norm_eq_abs] at hp_norm
    have htabs : |t| = (‖w‖)⁻¹ := eq_inv_of_mul_eq_one_left hp_norm
    rcases abs_eq (inv_nonneg.2 hw_norm_pos.le) |>.1 htabs with ht | ht
    · exact Or.inl (by rw [ht])
    · exact Or.inr (by rw [ht, neg_smul]; rfl)
  · rintro p (rfl | rfl)
    · exact ⟨hp₀_sphere, fun x hx y hy ↦ (hp₀_eq x hx).trans (hp₀_eq y hy).symm⟩
    · refine ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hp₀_sphere, fun x hx y hy ↦ ?_⟩
      simp only [inner_neg_left]
      congr 1
      exact (hp₀_eq x hx).trans (hp₀_eq y hy).symm

theorem tripleEquidistantSet_eq_pair_of_card_three
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hT : T.card = 3) :
    ∃ p₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      tripleEquidistantSet T = {p₀, -p₀} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hT
  exact tripleEquidistantSet_eq_pair hab hbc hac

theorem finite_tripleEquidistantSet_of_card_three
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hT : T.card = 3) :
    (tripleEquidistantSet T).Finite := by
  obtain ⟨p₀, -, hpair⟩ := tripleEquidistantSet_eq_pair_of_card_three hT
  rw [hpair]
  exact Set.toFinite _

theorem tripleEquidistantSet_coord_two_ne_zero
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hTA : T ⊆ A) (hT : T.card = 3)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ tripleEquidistantSet T) :
    p 2 ≠ 0 := by
  intro hp2
  obtain ⟨hp_sp, hp_eq⟩ := hp
  have hp_norm : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp_sp
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p 0, p 1]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_three]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, hp2]
      ring
    nlinarith [norm_nonneg u, hp_norm]
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hT
  have hinner : ∀ x ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))),
      inner ℝ u x = inner ℝ u a := by
    intro x hx
    have heq := hp_eq x hx a (by simp)
    rw [inner_siteLiftVec_eq_of_coord_two_eq_zero hp2 x,
      inner_siteLiftVec_eq_of_coord_two_eq_zero hp2 a] at heq
    linarith
  have hle := (EuclideanSpace.inAffineGeneralPosition_iff_forall_inner _).1 hgp.1 u hu_ne
    (inner ℝ u a) {a, b, c} (Finset.coe_subset.2 hTA) hinner
  have hcard : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  omega

theorem no_four_equal_score_of_generalPosition
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hTA : T ⊆ A) (hT : 4 ≤ T.card)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {c : ℝ} (hscore : ∀ x ∈ T, inner ℝ p (siteLiftVec x) = c) : False := by
  obtain ⟨T₃, hT₃T, hT₃card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ T.card)
  have hp_tri : p ∈ tripleEquidistantSet T₃ := ⟨hp, fun x hx y hy ↦ by
    rw [hscore x (hT₃T hx), hscore y (hT₃T hy)]⟩
  have hp2 := tripleEquidistantSet_coord_two_ne_zero hgp (hT₃T.trans hTA) hT₃card hp_tri
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p 0 / p 2, p 1 / p 2]
  have hdist : ∀ a ∈ T, dist x₀ a ^ 2 = c / p 2 + ‖x₀‖ ^ 2 := by
    intro a ha
    have ha' := hscore a ha
    rw [inner_siteLiftVec_eq_of_coord_two_ne_zero hp2 a] at ha'
    have hdiv : dist x₀ a ^ 2 - ‖x₀‖ ^ 2 = c / p 2 := (eq_div_iff hp2).2 (by linarith)
    linarith
  have hnonneg : 0 ≤ c / p 2 + ‖x₀‖ ^ 2 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
    rw [← hdist a ha]
    exact sq_nonneg _
  let r := Real.sqrt (c / p 2 + ‖x₀‖ ^ 2)
  have hcosph : EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨x₀, r, fun a ha ↦ ?_⟩
    rw [dist_comm]
    dsimp [r]
    rw [← Real.sqrt_sq dist_nonneg, hdist a ha]
  have hle := hgp.2 T (Finset.coe_subset.2 hTA) hcosph
  omega

end TripleQuadruple

end Papers.arxiv_2204_01077

end
