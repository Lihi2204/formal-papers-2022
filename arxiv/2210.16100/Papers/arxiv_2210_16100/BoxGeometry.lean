module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob van den Berg, Henk Don, "An OSSS-type
   inequality for uniformly drawn subsets of fixed size", arXiv:2210.16100,
   https://arxiv.org/abs/2210.16100. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16100.Defs
public import PaperLib.Probability.SpinGlassConformalKPZ.TriangularArm
public import PaperLib.Probability.SpinGlassConformalKPZ.TriangularRSW

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# $R \times R$ Triangular-Lattice Box Geometry, Crossing Duality, and Percolation Bounds

Geometric, combinatorial, and Bernoulli percolation foundations on the $R \times R$
triangular-lattice box in $\mathbb{C}$ (Sections 3.0, 3.1, and Subsection 3.3.3 of
`arXiv:2210.16100`, compiled under standard Lean axioms):

1. **Box embedding and rhombus isomorphism**: `boxEmbed`, `boxSet`, `boxGraph`, and the explicit
   graph isomorphism `boxGraphIsoRhombus` onto `hexRhombus (R - 1)` induced by
   `triangularVertReflAt (R - 1)`.
2. **Horizontal box crossings and exact self-duality**: `horizCrossingEvent`, monotonicity
   `isUpperSet_horizCrossingEvent`, rhombus transfer equivalences, and exact $1/2$ crossing
   probabilities `halfBernoulliProb_horizCrossingEvent` and `kOutOfEProb_horizCrossingEvent`.
3. **Remark 3.1 four-arm characterization**: equivalence
   `isZeroPivotal_horizCrossingEvent_iff_four_arms` between $0$-pivotality at an interior site and
   four vertex-disjoint monochromatic neighbor arms to the four box sides, together with the
   boundary counterexample `exists_boundary_zeroPivotal_no_neighbor_arms` on $R = 2$.
4. **Section 3.1 percolation bounds and Subsection 3.3.3 KKL comparison**: RSW strip and annulus
   bounds (`rsw_horiz_crossing_eight_ge`, `rsw_vert_crossing_three_lt`, `annulus_crossing_bound`),
   polynomial one-arm decay (`triangular_one_arm_decay`), and the KKL $0$-pivotal influence upper
   bound `zeroPivotalInfluence_horizCrossing_le`.

## Main declarations

- `Papers.arxiv_2210_16100.boxEmbed`, `Papers.arxiv_2210_16100.boxSet`,
  `Papers.arxiv_2210_16100.boxGraph`, `Papers.arxiv_2210_16100.boxGraphIsoRhombus`.
- `Papers.arxiv_2210_16100.horizCrossingEvent`,
  `Papers.arxiv_2210_16100.isUpperSet_horizCrossingEvent`,
  `Papers.arxiv_2210_16100.halfBernoulliProb_horizCrossingEvent`,
  `Papers.arxiv_2210_16100.kOutOfEProb_horizCrossingEvent`.
- `Papers.arxiv_2210_16100.isZeroPivotal_horizCrossingEvent_iff_four_arms`,
  `Papers.arxiv_2210_16100.exists_boundary_zeroPivotal_no_neighbor_arms`.
- `Papers.arxiv_2210_16100.rsw_horiz_crossing_eight_ge`,
  `Papers.arxiv_2210_16100.rsw_vert_crossing_three_lt`,
  `Papers.arxiv_2210_16100.annulus_crossing_bound`,
  `Papers.arxiv_2210_16100.triangular_one_arm_decay`,
  `Papers.arxiv_2210_16100.zeroPivotalInfluence_horizCrossing_le`.

## Source correspondence

- Section 3.0: `boxEmbed`, `boxSet`, `boxGraph`, `boxGraphIsoRhombus`,
  `horizCrossingEvent`, `halfBernoulliProb_horizCrossingEvent`, `kOutOfEProb_horizCrossingEvent`.
- Remark 3.1: `IsInteriorBoxVertex`, `HasFourNeighborArms`,
  `isZeroPivotal_horizCrossingEvent_iff_four_arms`, `exists_boundary_zeroPivotal_no_neighbor_arms`.
- Section 3.1:
  `rsw_horiz_crossing_eight_ge`, `rsw_vert_crossing_three_lt`, `annulus_crossing_bound`,
  `oneArmConst`, `oneArmExp`, `triangular_one_arm_decay`.
- Subsection 3.3.3: `zeroPivotalInfluence_horizCrossing_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_16100

open Complex MeasureTheory ProbabilityTheory Set Finset

/-! ### Section 1: The $R \times R$ Triangular-Lattice Box and Rhombus Graph Isomorphism -/

section BoxAndRhombus

private lemma exp_I_pi_div_three :
    Complex.exp (Complex.I * Real.pi / 3) = ⟨(1 : ℝ) / 2, Real.sqrt 3 / 2⟩ := by
  have harg : Complex.I * Real.pi / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp

/-- Standard embedding of the $R \times R$ triangular-lattice box into $\mathbb{C}$, sending
$(x, y) \mapsto x + y e^{i \pi / 3}$. -/
noncomputable def boxEmbed (R : ℕ) (p : Fin R × Fin R) : ℂ :=
  (p.1.1 : ℂ) + (p.2.1 : ℂ) * Complex.exp (Complex.I * Real.pi / 3)

/-- Definitional expansion of `boxEmbed`. -/
theorem boxEmbed_def (R : ℕ) (p : Fin R × Fin R) :
    boxEmbed R p = (p.1.1 : ℂ) + (p.2.1 : ℂ) * Complex.exp (Complex.I * Real.pi / 3) := rfl

/-- Real part of `boxEmbed R p`. -/
@[simp, grind =]
theorem re_boxEmbed (R : ℕ) (p : Fin R × Fin R) :
    (boxEmbed R p).re = (p.1.1 : ℝ) + (p.2.1 : ℝ) / 2 := by
  rw [boxEmbed_def, exp_I_pi_div_three]
  simp only [add_re, natCast_re, mul_re, natCast_im, zero_mul, sub_zero]; ring

/-- Imaginary part of `boxEmbed R p`. -/
@[simp, grind =]
theorem im_boxEmbed (R : ℕ) (p : Fin R × Fin R) :
    (boxEmbed R p).im = Real.sqrt 3 / 2 * (p.2.1 : ℝ) := by
  rw [boxEmbed_def, exp_I_pi_div_three]
  simp only [add_im, natCast_im, mul_im, natCast_re, zero_mul, add_zero, zero_add]; ring

/-- Relation between `boxEmbed R (x, y)` and the Eisenstein embedding `triangularEmbed`. -/
theorem boxEmbed_eq_triangularEmbed (R : ℕ) (p : Fin R × Fin R) :
    boxEmbed R p = triangularEmbed ((p.1.1 : ℤ) + (p.2.1 : ℤ), (p.2.1 : ℤ)) := by
  apply Complex.ext <;> simp [triangularEmbed_def]; ring

/-- Relation between `boxEmbed R (x, y)` and `triangularEmbed` via
`triangularVertReflAt (R - 1)`. -/
theorem boxEmbed_eq_triangularEmbed_vertReflAt (R : ℕ) (p : Fin R × Fin R) :
    boxEmbed R p =
      triangularEmbed
        (triangularVertReflAt ((R - 1 : ℕ) : ℤ)
          (((R - 1 : ℕ) : ℤ) - (p.1.1 : ℤ), (p.2.1 : ℤ))) := by
  rw [boxEmbed_eq_triangularEmbed]; congr 1
  simp only [triangularVertReflAt_def]; exact Prod.ext (by omega) rfl

/-- Injectivity of `boxEmbed R`. -/
theorem boxEmbed_injective (R : ℕ) : Function.Injective (boxEmbed R) := by
  intro p q hpq
  rw [boxEmbed_eq_triangularEmbed, boxEmbed_eq_triangularEmbed] at hpq
  have hprod := triangularEmbed_injective hpq
  simp only [Prod.mk.injEq] at hprod
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Vertex set $V_R = \{x + y e^{i\pi/3} : 0 \le x, y \le R - 1\} \subset \mathbb{C}$ of the
$R \times R$ triangular-lattice box. -/
noncomputable def boxSet (R : ℕ) : Finset ℂ := Finset.univ.image (boxEmbed R)

/-- Definitional expansion of `boxSet`. -/
theorem boxSet_def (R : ℕ) : boxSet R = Finset.univ.image (boxEmbed R) := rfl

/-- Membership characterization for `boxSet R`. -/
@[simp, grind =]
theorem mem_boxSet_iff {R : ℕ} {z : ℂ} : z ∈ boxSet R ↔ ∃ p : Fin R × Fin R, boxEmbed R p = z := by
  simp [boxSet_def]

/-- Cardinality of `boxSet R` equals $R^2$. -/
@[simp, grind =]
theorem card_boxSet (R : ℕ) : (boxSet R).card = R ^ 2 := by
  rw [boxSet_def, Finset.card_image_of_injective _ (boxEmbed_injective R), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, sq]

/-- `Fintype.card` of `boxSet R` equals $R^2$. -/
theorem fintypeCard_boxSet (R : ℕ) : Fintype.card (boxSet R) = R ^ 2 := by
  rw [Fintype.card_coe, card_boxSet]

/-- Constructor mapping coordinates $(x, y) \in \mathrm{Fin}\, R \times \mathrm{Fin}\, R$ to
`boxSet R`. -/
noncomputable def boxVertex (R : ℕ) (p : Fin R × Fin R) : boxSet R :=
  ⟨boxEmbed R p, mem_boxSet_iff.mpr ⟨p, rfl⟩⟩

/-- Coordinate value of `boxVertex R p`. -/
@[simp, grind =]
theorem boxVertex_val (R : ℕ) (p : Fin R × Fin R) : (boxVertex R p).1 = boxEmbed R p := rfl

/-- Injectivity of `boxVertex R`. -/
theorem boxVertex_injective (R : ℕ) : Function.Injective (boxVertex R) := fun _ _ h ↦
  boxEmbed_injective R (congrArg Subtype.val h)

/-- Canonical coordinate equivalence between `boxSet R` and `Fin R × Fin R`. -/
noncomputable def boxCoord (R : ℕ) : boxSet R ≃ Fin R × Fin R where
  toFun v := (mem_boxSet_iff.mp v.2).choose
  invFun := boxVertex R
  left_inv v := Subtype.ext (mem_boxSet_iff.mp v.2).choose_spec
  right_inv p := boxEmbed_injective R (mem_boxSet_iff.mp (boxVertex R p).2).choose_spec

/-- `boxCoord R` recovers `p` from `boxVertex R p`. -/
@[simp, grind =]
theorem boxCoord_boxVertex (R : ℕ) (p : Fin R × Fin R) : boxCoord R (boxVertex R p) = p :=
  (boxCoord R).right_inv p

/-- `boxVertex R` reconstructs `v : boxSet R` from `boxCoord R v`. -/
@[simp, grind =]
theorem boxVertex_boxCoord (R : ℕ) (v : boxSet R) : boxVertex R (boxCoord R v) = v :=
  (boxCoord R).left_inv v

/-- The $R \times R$ triangular-lattice box graph with vertex set `boxSet R` and adjacency
$|v - w| = 1$. -/
noncomputable def boxGraph (R : ℕ) : SimpleGraph (boxSet R) where
  Adj v w := dist v.1 w.1 = 1
  symm := ⟨fun _ _ h ↦ by rwa [dist_comm]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Adjacency characterization in `boxGraph R`. -/
@[simp, grind =]
theorem boxGraph_adj (R : ℕ) (v w : boxSet R) : (boxGraph R).Adj v w ↔ dist v.1 w.1 = 1 :=
  Iff.rfl

/-- Explicit graph isomorphism between `boxGraph R` and the induced subgraph of
`SimpleGraph.triangularLatticeGraph` on `hexRhombus (R - 1)`, induced by
`triangularVertReflAt (R - 1)`. -/
noncomputable def boxGraphIsoRhombus {R : ℕ} (hR : 1 ≤ R) :
    boxGraph R ≃g
      (SimpleGraph.triangularLatticeGraph.induce
        (ProbabilityTheory.hexRhombus (R - 1) : Set (ℤ × ℤ))) where
  toFun v :=
    ⟨(((R - 1 : ℕ) : ℤ) - ((boxCoord R v).1.1 : ℤ), ((boxCoord R v).2.1 : ℤ)), by
      simp only [Finset.mem_coe, mem_hexRhombus_iff]; omega⟩
  invFun q :=
    have hq : 0 ≤ q.1.1 ∧ q.1.1 ≤ ((R - 1 : ℕ) : ℤ) ∧
        0 ≤ q.1.2 ∧ q.1.2 ≤ ((R - 1 : ℕ) : ℤ) := by
      simpa only [Finset.mem_coe, mem_hexRhombus_iff] using q.2
    boxVertex R (⟨(((R - 1 : ℕ) : ℤ) - q.1.1).toNat, by omega⟩, ⟨q.1.2.toNat, by omega⟩)
  left_inv v := by
    have h1 : (⟨(((R - 1 : ℕ) : ℤ) - (((R - 1 : ℕ) : ℤ) - ((boxCoord R v).1.1 : ℤ))).toNat,
        by omega⟩ : Fin R) = (boxCoord R v).1 := Fin.ext (by simp only; omega)
    have h2 : (⟨((boxCoord R v).2.1 : ℤ).toNat, by omega⟩ : Fin R) = (boxCoord R v).2 :=
      Fin.ext (by simp only; omega)
    dsimp only
    rw [h1, h2]
    exact boxVertex_boxCoord R v
  right_inv q := by
    have hq : 0 ≤ q.1.1 ∧ q.1.1 ≤ ((R - 1 : ℕ) : ℤ) ∧
        0 ≤ q.1.2 ∧ q.1.2 ≤ ((R - 1 : ℕ) : ℤ) := by
      simpa only [Finset.mem_coe, mem_hexRhombus_iff] using q.2
    apply Subtype.ext; simp only [boxCoord_boxVertex]; exact Prod.ext (by omega) (by omega)
  map_rel_iff' := by
    intro v w
    change SimpleGraph.triangularLatticeGraph.Adj
        (((R - 1 : ℕ) : ℤ) - ((boxCoord R v).1.1 : ℤ), ((boxCoord R v).2.1 : ℤ))
        (((R - 1 : ℕ) : ℤ) - ((boxCoord R w).1.1 : ℤ), ((boxCoord R w).2.1 : ℤ)) ↔
      dist v.1 w.1 = 1
    rw [triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one]
    have hrefl : ∀ u : boxSet R,
        triangularEmbed (triangularVertReflAt ((R - 1 : ℕ) : ℤ)
          (((R - 1 : ℕ) : ℤ) - ((boxCoord R u).1.1 : ℤ), ((boxCoord R u).2.1 : ℤ))) = u.1 := by
      intro u
      have heq := boxEmbed_eq_triangularEmbed_vertReflAt R (boxCoord R u)
      have hu : boxEmbed R (boxCoord R u) = u.1 := congrArg Subtype.val (boxVertex_boxCoord R u)
      rw [hu] at heq; exact heq.symm
    rw [Complex.dist_eq, Complex.dist_eq]
    have hv' := congrArg Complex.re (hrefl v); have hw' := congrArg Complex.re (hrefl w)
    have hvi := congrArg Complex.im (hrefl v); have hwi := congrArg Complex.im (hrefl w)
    rw [re_triangularEmbed_vertReflAt] at hv' hw'; rw [im_triangularEmbed_vertReflAt] at hvi hwi
    have hsq : ‖triangularEmbed (((R - 1 : ℕ) : ℤ) - ((boxCoord R v).1.1 : ℤ),
          ((boxCoord R v).2.1 : ℤ)) -
        triangularEmbed (((R - 1 : ℕ) : ℤ) - ((boxCoord R w).1.1 : ℤ),
          ((boxCoord R w).2.1 : ℤ))‖ ^ 2 = ‖v.1 - w.1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      linarith [show (v.1.re - w.1.re) ^ 2 + (v.1.im - w.1.im) ^ 2 =
        ((triangularEmbed (((R - 1 : ℕ) : ℤ) - ((boxCoord R v).1.1 : ℤ),
            ((boxCoord R v).2.1 : ℤ))).re -
          (triangularEmbed (((R - 1 : ℕ) : ℤ) - ((boxCoord R w).1.1 : ℤ),
            ((boxCoord R w).2.1 : ℤ))).re) ^ 2 +
        ((triangularEmbed (((R - 1 : ℕ) : ℤ) - ((boxCoord R v).1.1 : ℤ),
            ((boxCoord R v).2.1 : ℤ))).im -
          (triangularEmbed (((R - 1 : ℕ) : ℤ) - ((boxCoord R w).1.1 : ℤ),
            ((boxCoord R w).2.1 : ℤ))).im) ^ 2 by
        rw [← hv', ← hw', ← hvi, ← hwi]; ring]
    have heq : ‖triangularEmbed (((R - 1 : ℕ) : ℤ) - ((boxCoord R v).1.1 : ℤ),
          ((boxCoord R v).2.1 : ℤ)) -
        triangularEmbed (((R - 1 : ℕ) : ℤ) - ((boxCoord R w).1.1 : ℤ),
          ((boxCoord R w).2.1 : ℤ))‖ = ‖v.1 - w.1‖ := by
      nlinarith [norm_nonneg (triangularEmbed (((R - 1 : ℕ) : ℤ) - ((boxCoord R v).1.1 : ℤ),
            ((boxCoord R v).2.1 : ℤ)) -
          triangularEmbed (((R - 1 : ℕ) : ℤ) - ((boxCoord R w).1.1 : ℤ),
            ((boxCoord R w).2.1 : ℤ))), norm_nonneg (v.1 - w.1)]
    rw [heq]

/-- Image of a vertex `v : boxSet R` in `hexRhombus (R - 1)` under `boxGraphIsoRhombus hR`. -/
@[grind =]
theorem boxGraphIsoRhombus_apply_val {R : ℕ} (hR : 1 ≤ R) (v : boxSet R) :
    (boxGraphIsoRhombus hR v).1 =
      (((R - 1 : ℕ) : ℤ) - ((boxCoord R v).1.1 : ℤ), ((boxCoord R v).2.1 : ℤ)) := rfl

/-- Image of `boxVertex R (x, y)` under `boxGraphIsoRhombus hR`. -/
@[grind =]
theorem boxGraphIsoRhombus_boxVertex_val {R : ℕ} (hR : 1 ≤ R) (p : Fin R × Fin R) :
    (boxGraphIsoRhombus hR (boxVertex R p)).1 =
      (((R - 1 : ℕ) : ℤ) - (p.1.1 : ℤ), (p.2.1 : ℤ)) := by
  rw [boxGraphIsoRhombus_apply_val, boxCoord_boxVertex]

/-- Complex coordinate of `(boxGraphIsoRhombus hR).symm q` via `triangularEmbed`. -/
@[grind =]
theorem boxGraphIsoRhombus_symm_val {R : ℕ} (hR : 1 ≤ R)
    (q : (ProbabilityTheory.hexRhombus (R - 1) : Set (ℤ × ℤ))) :
    ((boxGraphIsoRhombus hR).symm q).1 =
      triangularEmbed (triangularVertReflAt ((R - 1 : ℕ) : ℤ) q.1) := by
  have hq : 0 ≤ q.1.1 ∧ q.1.1 ≤ ((R - 1 : ℕ) : ℤ) ∧
      0 ≤ q.1.2 ∧ q.1.2 ≤ ((R - 1 : ℕ) : ℤ) := by
    simpa only [Finset.mem_coe, mem_hexRhombus_iff] using q.2
  change (boxVertex R (⟨(((R - 1 : ℕ) : ℤ) - q.1.1).toNat, by omega⟩,
    ⟨q.1.2.toNat, by omega⟩)).1 = _
  rw [boxVertex_val, boxEmbed_eq_triangularEmbed]
  congr 1; simp only [triangularVertReflAt_def]; exact Prod.ext (by omega) (by omega)

/-- Left side (`x = 0`) of `boxSet R`. -/
noncomputable def boxLeft (R : ℕ) : Finset (boxSet R) :=
  Finset.univ.filter fun v ↦ (boxCoord R v).1.1 = 0

/-- Right side (`x = R - 1`) of `boxSet R`. -/
noncomputable def boxRight (R : ℕ) : Finset (boxSet R) :=
  Finset.univ.filter fun v ↦ (boxCoord R v).1.1 = R - 1

/-- Bottom side (`y = 0`) of `boxSet R`. -/
noncomputable def boxBottom (R : ℕ) : Finset (boxSet R) :=
  Finset.univ.filter fun v ↦ (boxCoord R v).2.1 = 0

/-- Top side (`y = R - 1`) of `boxSet R`. -/
noncomputable def boxTop (R : ℕ) : Finset (boxSet R) :=
  Finset.univ.filter fun v ↦ (boxCoord R v).2.1 = R - 1

@[simp, grind =] theorem mem_boxLeft_iff {R : ℕ} {v : boxSet R} :
    v ∈ boxLeft R ↔ (boxCoord R v).1.1 = 0 := by simp [boxLeft]
@[simp, grind =] theorem mem_boxRight_iff {R : ℕ} {v : boxSet R} :
    v ∈ boxRight R ↔ (boxCoord R v).1.1 = R - 1 := by simp [boxRight]
@[simp, grind =] theorem mem_boxBottom_iff {R : ℕ} {v : boxSet R} :
    v ∈ boxBottom R ↔ (boxCoord R v).2.1 = 0 := by simp [boxBottom]
@[simp, grind =] theorem mem_boxTop_iff {R : ℕ} {v : boxSet R} :
    v ∈ boxTop R ↔ (boxCoord R v).2.1 = R - 1 := by simp [boxTop]

theorem mem_boxLeft_iff_mem_rhombusRight {R : ℕ} (hR : 1 ≤ R) (v : boxSet R) :
    v ∈ boxLeft R ↔ (boxGraphIsoRhombus hR v).1 ∈ rhombusRight (R - 1) := by
  have hx := (boxCoord R v).1.2; have hy := (boxCoord R v).2.2
  simp only [mem_boxLeft_iff, mem_rhombusRight_iff, boxGraphIsoRhombus_apply_val]; omega

theorem mem_boxRight_iff_mem_rhombusLeft {R : ℕ} (hR : 1 ≤ R) (v : boxSet R) :
    v ∈ boxRight R ↔ (boxGraphIsoRhombus hR v).1 ∈ rhombusLeft (R - 1) := by
  have hx := (boxCoord R v).1.2; have hy := (boxCoord R v).2.2
  simp only [mem_boxRight_iff, mem_rhombusLeft_iff, boxGraphIsoRhombus_apply_val]; omega

theorem mem_boxBottom_iff_mem_rhombusBottom {R : ℕ} (hR : 1 ≤ R) (v : boxSet R) :
    v ∈ boxBottom R ↔ (boxGraphIsoRhombus hR v).1 ∈ rhombusBottom (R - 1) := by
  have hx := (boxCoord R v).1.2; have hy := (boxCoord R v).2.2
  simp only [mem_boxBottom_iff, mem_rhombusBottom_iff, boxGraphIsoRhombus_apply_val]; omega

theorem mem_boxTop_iff_mem_rhombusTop {R : ℕ} (hR : 1 ≤ R) (v : boxSet R) :
    v ∈ boxTop R ↔ (boxGraphIsoRhombus hR v).1 ∈ rhombusTop (R - 1) := by
  have hx := (boxCoord R v).1.2; have hy := (boxCoord R v).2.2
  simp only [mem_boxTop_iff, mem_rhombusTop_iff, boxGraphIsoRhombus_apply_val]; omega

end BoxAndRhombus

/-! ### Section 2: Horizontal Box Crossing Event and Exact Self-Duality ($1/2$) -/

section BoxCrossings

/-- Horizontal crossing event $A_R$: existence of an occupied (`true`) path in `boxGraph R` from
`boxLeft R` to `boxRight R`. -/
def horizCrossingEvent (R : ℕ) : Set (boxSet R → Bool) :=
  {ω | ∃ u ∈ boxLeft R, ∃ v ∈ boxRight R,
    ∃ w : (boxGraph R).Walk u v, ∀ z ∈ w.support, ω z = true}

/-- Definitional expansion of `horizCrossingEvent`. -/
theorem horizCrossingEvent_def (R : ℕ) :
    horizCrossingEvent R =
      {ω | ∃ u ∈ boxLeft R, ∃ v ∈ boxRight R,
        ∃ w : (boxGraph R).Walk u v, ∀ z ∈ w.support, ω z = true} := rfl

/-- Membership characterization for `horizCrossingEvent R`. -/
@[simp, grind =]
theorem mem_horizCrossingEvent_iff {R : ℕ} {ω : boxSet R → Bool} :
    ω ∈ horizCrossingEvent R ↔
      ∃ u ∈ boxLeft R, ∃ v ∈ boxRight R,
        ∃ w : (boxGraph R).Walk u v, ∀ z ∈ w.support, ω z = true := Iff.rfl

/-- `horizCrossingEvent R` is an increasing event (`IsUpperSet`). -/
theorem isUpperSet_horizCrossingEvent (R : ℕ) : IsUpperSet (horizCrossingEvent R) := by
  rintro ω₁ ω₂ hle ⟨u, hu, v, hv, w, hw⟩
  refine ⟨u, hu, v, hv, w, fun z hz ↦ ?_⟩
  have h1 := hw z hz; have h2 := hle z; rw [h1] at h2; exact Bool.eq_true_of_true_le h2

/-- Extension of `ω : boxSet R → Bool` to `(ℤ × ℤ) → Bool` via `boxGraphIsoRhombus hR`. -/
noncomputable def extendBoxConfig {R : ℕ} (hR : 1 ≤ R) (ω : boxSet R → Bool) : (ℤ × ℤ) → Bool :=
  fun p ↦ if hp : p ∈ hexRhombus (R - 1) then ω ((boxGraphIsoRhombus hR).symm ⟨p, hp⟩) else false

/-- Restriction of `σ : (ℤ × ℤ) → Bool` to `boxSet R → Bool` via `boxGraphIsoRhombus hR`. -/
noncomputable def restrictBoxConfig {R : ℕ} (hR : 1 ≤ R) (σ : (ℤ × ℤ) → Bool) : boxSet R → Bool :=
  fun v ↦ σ (boxGraphIsoRhombus hR v).1

@[simp, grind =]
theorem extendBoxConfig_of_mem {R : ℕ} (hR : 1 ≤ R) (ω : boxSet R → Bool) {p : ℤ × ℤ}
    (hp : p ∈ hexRhombus (R - 1)) :
    extendBoxConfig hR ω p = ω ((boxGraphIsoRhombus hR).symm ⟨p, hp⟩) := by
  simp only [extendBoxConfig, hp, ↓reduceDIte]

@[simp, grind =]
theorem restrictBoxConfig_apply {R : ℕ} (hR : 1 ≤ R) (σ : (ℤ × ℤ) → Bool) (v : boxSet R) :
    restrictBoxConfig hR σ v = σ (boxGraphIsoRhombus hR v).1 := rfl

@[grind =]
theorem extendBoxConfig_restrictBoxConfig_of_mem {R : ℕ} (hR : 1 ≤ R) (σ : (ℤ × ℤ) → Bool)
    {p : ℤ × ℤ} (hp : p ∈ hexRhombus (R - 1)) :
    extendBoxConfig hR (restrictBoxConfig hR σ) p = σ p := by
  rw [extendBoxConfig_of_mem hR _ hp, restrictBoxConfig_apply,
    (boxGraphIsoRhombus hR).apply_symm_apply]

private noncomputable def boxWalkToRhombus {R : ℕ} (hR : 1 ≤ R) {u v : boxSet R}
    (w : (boxGraph R).Walk u v) :
    SimpleGraph.triangularLatticeGraph.Walk
      (boxGraphIsoRhombus hR u).1 (boxGraphIsoRhombus hR v).1 :=
  (w.map (boxGraphIsoRhombus hR).toHom).map (SimpleGraph.Embedding.induce _).toHom

private lemma mem_boxWalkToRhombus_support {R : ℕ} (hR : 1 ≤ R) {u v : boxSet R}
    (w : (boxGraph R).Walk u v) {p : ℤ × ℤ} :
    p ∈ (boxWalkToRhombus hR w).support ↔ ∃ z ∈ w.support, (boxGraphIsoRhombus hR z).1 = p := by
  change p ∈ ((w.map (boxGraphIsoRhombus hR).toHom).map
    (SimpleGraph.Embedding.induce (hexRhombus (R - 1) : Set (ℤ × ℤ))).toHom).support ↔ _
  rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [List.mem_map] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨boxGraphIsoRhombus hR z, List.mem_map_of_mem hz, rfl⟩

private noncomputable def rhombusWalkToBox {R : ℕ} (hR : 1 ≤ R) {p q : ℤ × ℤ}
    (hp : p ∈ hexRhombus (R - 1)) (hq : q ∈ hexRhombus (R - 1))
    (w : SimpleGraph.triangularLatticeGraph.Walk p q)
    (hw : ∀ r ∈ w.support, r ∈ hexRhombus (R - 1)) :
    (boxGraph R).Walk
      ((boxGraphIsoRhombus hR).symm ⟨p, Finset.mem_coe.mpr hp⟩)
      ((boxGraphIsoRhombus hR).symm ⟨q, Finset.mem_coe.mpr hq⟩) :=
  (w.induce (hexRhombus (R - 1) : Set (ℤ × ℤ)) fun r hr ↦ Finset.mem_coe.mpr (hw r hr)).map
    (boxGraphIsoRhombus hR).symm.toHom

private lemma mem_rhombusWalkToBox_support {R : ℕ} (hR : 1 ≤ R) {p q : ℤ × ℤ}
    (hp : p ∈ hexRhombus (R - 1)) (hq : q ∈ hexRhombus (R - 1))
    (w : SimpleGraph.triangularLatticeGraph.Walk p q)
    (hw : ∀ r ∈ w.support, r ∈ hexRhombus (R - 1)) {z : boxSet R} :
    z ∈ (rhombusWalkToBox hR hp hq w hw).support → (boxGraphIsoRhombus hR z).1 ∈ w.support := by
  intro hz
  simp only [rhombusWalkToBox, SimpleGraph.Walk.support_map, List.mem_map] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have h := congrArg (List.map (fun x : (hexRhombus (R - 1) : Set (ℤ × ℤ)) ↦ (x : ℤ × ℤ)))
    (SimpleGraph.Walk.support_induce (s := (hexRhombus (R - 1) : Set (ℤ × ℤ))) w
      (fun x hx ↦ Finset.mem_coe.mpr (hw x hx)))
  simp only [List.map_attachWith] at h
  have hmem : (r : ℤ × ℤ) ∈ List.map
      (fun x : (hexRhombus (R - 1) : Set (ℤ × ℤ)) ↦ (x : ℤ × ℤ))
      (SimpleGraph.Walk.induce (s := (hexRhombus (R - 1) : Set (ℤ × ℤ))) w
        (fun x hx ↦ Finset.mem_coe.mpr (hw x hx))).support :=
    List.mem_map_of_mem hr
  rw [h] at hmem
  simpa [(boxGraphIsoRhombus hR).apply_symm_apply] using hmem

private lemma walk_box_iff_primalWalk_rhombus {R : ℕ} (hR : 1 ≤ R)
    (ω : boxSet R → Bool) (σ : (ℤ × ℤ) → Bool)
    (hagree : ∀ v : boxSet R, ω v = σ (boxGraphIsoRhombus hR v).1) (c : Bool) :
    (∃ u ∈ boxLeft R, ∃ v ∈ boxRight R,
      ∃ w : (boxGraph R).Walk u v, ∀ z ∈ w.support, ω z = c) ↔
    HasPrimalWalk (hexRhombus (R - 1)) σ c (rhombusLeft (R - 1)) (rhombusRight (R - 1)) := by
  let φ := boxGraphIsoRhombus hR
  constructor
  · rintro ⟨u, hu, v, hv, w, hw⟩
    refine ⟨(φ v).1, (mem_boxRight_iff_mem_rhombusLeft hR v).mp hv,
      (φ u).1, (mem_boxLeft_iff_mem_rhombusRight hR u).mp hu,
      boxWalkToRhombus hR w.reverse, fun p hp ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := (mem_boxWalkToRhombus_support hR w.reverse).mp hp
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    refine ⟨Finset.mem_coe.mp (φ z).2, ?_⟩
    change σ (φ z).1 = c; rw [← hagree z]; exact hw z hz
  · rintro ⟨pL, hpL, pR, hpR, w, hw⟩
    have hpL' : pL ∈ hexRhombus (R - 1) := (Finset.mem_filter.mp hpL).1
    have hpR' : pR ∈ hexRhombus (R - 1) := (Finset.mem_filter.mp hpR).1
    refine ⟨φ.symm ⟨pR, Finset.mem_coe.mpr hpR'⟩, ?_,
      φ.symm ⟨pL, Finset.mem_coe.mpr hpL'⟩, ?_,
      rhombusWalkToBox hR hpR' hpL' w.reverse (fun r hr ↦ by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hr; exact (hw r hr).1),
      fun z hz ↦ ?_⟩
    · rw [mem_boxLeft_iff_mem_rhombusRight hR]; simpa [φ] using hpR
    · rw [mem_boxRight_iff_mem_rhombusLeft hR]; simpa [φ] using hpL
    · have hmem := mem_rhombusWalkToBox_support hR hpR' hpL' w.reverse _ hz
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
      rw [hagree]; exact (hw _ hmem).2

/-- Equivalence between `ω ∈ horizCrossingEvent R` and `extendBoxConfig hR ω` having a horizontal
occupied crossing in `hexRhombus (R - 1)`. -/
theorem horizCrossingEvent_iff_walkEvent_extend {R : ℕ} (hR : 1 ≤ R) (ω : boxSet R → Bool) :
    ω ∈ horizCrossingEvent R ↔
      extendBoxConfig hR ω ∈
        walkEvent (hexRhombus (R - 1)) (rhombusLeft (R - 1)) (rhombusRight (R - 1)) true :=
  walk_box_iff_primalWalk_rhombus hR ω (extendBoxConfig hR ω)
    (fun v ↦ by
      rw [extendBoxConfig_of_mem hR ω (Finset.mem_coe.mp (boxGraphIsoRhombus hR v).2),
        (boxGraphIsoRhombus hR).symm_apply_apply]) true

/-- Equivalence between `restrictBoxConfig hR σ ∈ horizCrossingEvent R` and `σ` having a horizontal
occupied crossing in `hexRhombus (R - 1)`. -/
theorem restrictBoxConfig_mem_horizCrossingEvent_iff {R : ℕ} (hR : 1 ≤ R) (σ : (ℤ × ℤ) → Bool) :
    restrictBoxConfig hR σ ∈ horizCrossingEvent R ↔
      σ ∈ walkEvent (hexRhombus (R - 1)) (rhombusLeft (R - 1)) (rhombusRight (R - 1)) true :=
  walk_box_iff_primalWalk_rhombus hR (restrictBoxConfig hR σ) σ (fun _ ↦ rfl) true

/-- Measure-preserving bridge comparing `halfBernoulliProb (boxSet R) A` with `critProb` of its
pullback under `restrictBoxConfig hR`. -/
theorem halfBernoulliProb_eq_critProb_restrictBoxConfig {R : ℕ} (hR : 1 ≤ R)
    (A : Set (boxSet R → Bool)) :
    halfBernoulliProb (boxSet R) A = critProb {σ | restrictBoxConfig hR σ ∈ A} := by
  let S : Set (ℤ × ℤ) := (hexRhombus (R - 1) : Set (ℤ × ℤ))
  let φ : boxSet R ≃ S := (boxGraphIsoRhombus hR).toEquiv
  let e : (S → Bool) ≃ᵐ (boxSet R → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ : boxSet R ↦ Bool) φ.symm
  have hcomp : restrictBoxConfig hR = (e : (S → Bool) → (boxSet R → Bool)) ∘ S.domRestrict := by
    ext σ v
    have happ := MeasurableEquiv.piCongrLeft_apply_apply φ.symm (β := fun _ : boxSet R ↦ Bool)
      (S.domRestrict σ) (φ v)
    rw [Equiv.symm_apply_apply] at happ; exact happ.symm
  have hmap1 : critMeasure.map S.domRestrict =
      bernoulliHomMeasure S criticalTriangularSiteProb :=
    map_domRestrict_bernoulliProdMeasure (fun _ : ℤ × ℤ ↦ criticalTriangularSiteProb) S
  have hmap2 : (bernoulliHomMeasure S criticalTriangularSiteProb).map e =
      bernoulliHomMeasure (boxSet R) criticalTriangularSiteProb := by
    rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_piCongrLeft_bernoulliProdMeasure (fun _ : boxSet R ↦ criticalTriangularSiteProb)
      φ.symm
  have hp_eq : criticalTriangularSiteProb = ⟨1 / 2, by norm_num, by norm_num⟩ :=
    Subtype.ext criticalTriangularSiteProb_coe
  have hm_dom : Measurable (S.domRestrict : ((ℤ × ℤ) → Bool) → (S → Bool)) :=
    Measurable.of_eval fun u : S ↦ measurable_pi_apply (u : ℤ × ℤ)
  have hm_res : Measurable (restrictBoxConfig hR) := by
    rw [hcomp]; exact e.measurable.comp hm_dom
  have hmA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [halfBernoulliProb_def, ← hp_eq, ← hmap2, ← hmap1,
    Measure.map_map e.measurable hm_dom, ← hcomp, map_measureReal_apply hm_res hmA]; rfl

/-- Exact fair Bernoulli horizontal crossing probability $P_{1/2}(A_R) = 1/2$ for all $R \ge 1$. -/
theorem halfBernoulliProb_horizCrossingEvent {R : ℕ} (hR : 1 ≤ R) :
    halfBernoulliProb (boxSet R) (horizCrossingEvent R) = 1 / 2 := by
  rw [halfBernoulliProb_eq_critProb_restrictBoxConfig hR]
  have heq : {σ | restrictBoxConfig hR σ ∈ horizCrossingEvent R} =
      walkEvent (hexRhombus (R - 1)) (rhombusLeft (R - 1)) (rhombusRight (R - 1)) true := by
    ext σ; exact restrictBoxConfig_mem_horizCrossingEvent_iff hR σ
  rw [heq]; exact critProb_hexRhombus_eq_half (R - 1)

private noncomputable def boxSwapEquiv {R : ℕ} (hR : 1 ≤ R) : boxSet R ≃ boxSet R :=
  let φ := (boxGraphIsoRhombus hR).toEquiv
  let sw : (hexRhombus (R - 1) : Set (ℤ × ℤ)) ≃ (hexRhombus (R - 1) : Set (ℤ × ℤ)) :=
    { toFun := fun q ↦ ⟨Prod.swap q.1, Finset.mem_coe.mpr
        (swap_mem_hexRhombus_iff.mpr (Finset.mem_coe.mp q.2))⟩
      invFun := fun q ↦ ⟨Prod.swap q.1, Finset.mem_coe.mpr
        (swap_mem_hexRhombus_iff.mpr (Finset.mem_coe.mp q.2))⟩
      left_inv := fun q ↦ Subtype.ext (Prod.swap_swap q.1)
      right_inv := fun q ↦ Subtype.ext (Prod.swap_swap q.1) }
  φ.trans (sw.trans φ.symm)

private theorem boxSwapEquiv_symm_apply {R : ℕ} (hR : 1 ≤ R)
    {p : ℤ × ℤ} (hp : p ∈ hexRhombus (R - 1)) :
    (boxSwapEquiv hR).symm ((boxGraphIsoRhombus hR).symm ⟨p, hp⟩) =
      (boxGraphIsoRhombus hR).symm
        ⟨Prod.swap p, Finset.mem_coe.mpr (swap_mem_hexRhombus_iff.mpr hp)⟩ := by
  refine ((boxSwapEquiv hR).symm_apply_eq).mpr ?_
  dsimp only [boxSwapEquiv, Equiv.trans_apply, RelIso.coe_fn_toEquiv]
  rw [(boxGraphIsoRhombus hR).apply_symm_apply]
  exact congrArg (boxGraphIsoRhombus hR).symm (Subtype.ext (Prod.swap_swap p).symm)

private theorem boxSwap_flip_preimage_horizCrossingEvent {R : ℕ} (hR1 : 1 ≤ R) :
    ProbabilityTheory.flipConfig ⁻¹'
      ((MeasurableEquiv.piCongrLeft (fun _ : boxSet R ↦ Bool) (boxSwapEquiv hR1)) ⁻¹'
        horizCrossingEvent R) = (horizCrossingEvent R)ᶜ := by
  ext ω
  set π : boxSet R ≃ boxSet R := boxSwapEquiv hR1
  have hπ_symm : ∀ {p : ℤ × ℤ} (hp : p ∈ hexRhombus (R - 1)),
      π.symm ((boxGraphIsoRhombus hR1).symm ⟨p, hp⟩) =
        (boxGraphIsoRhombus hR1).symm
          ⟨Prod.swap p, Finset.mem_coe.mpr (swap_mem_hexRhombus_iff.mpr hp)⟩ :=
    fun hp ↦ boxSwapEquiv_symm_apply hR1 hp
  clear_value π
  set e : (boxSet R → Bool) ≃ᵐ (boxSet R → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ : boxSet R ↦ Bool) π
  have he_apply : ∀ (τ : boxSet R → Bool) (v : boxSet R), e τ v = τ (π.symm v) := by
    intro τ v
    have h := MeasurableEquiv.piCongrLeft_apply_apply π (β := fun _ : boxSet R ↦ Bool) τ (π.symm v)
    rwa [Equiv.apply_symm_apply] at h
  clear_value e
  have hL := horizCrossingEvent_iff_walkEvent_extend hR1 (e (ProbabilityTheory.flipConfig ω))
  have hR_eq := horizCrossingEvent_iff_walkEvent_extend hR1 ω
  simp only [Set.mem_preimage, Set.mem_compl_iff]
  set σ := extendBoxConfig hR1 ω
  have hagree_swap : ∀ p ∈ hexRhombus (R - 1),
      extendBoxConfig hR1 (e (ProbabilityTheory.flipConfig ω)) p =
        (ProbabilityTheory.flipConfig σ ∘ Prod.swap) p := by
    intro p hp
    rw [extendBoxConfig_of_mem hR1 _ hp, he_apply, hπ_symm hp]
    simp only [σ, Function.comp_apply, ProbabilityTheory.flipConfig_apply,
      extendBoxConfig_of_mem hR1 ω (swap_mem_hexRhombus_iff.mpr hp)]
  clear_value σ
  rw [hL, hR_eq,
    dependsOnlyOn_walkEvent (hexRhombus (R - 1)) (rhombusLeft (R - 1)) (rhombusRight (R - 1))
      true _ _ hagree_swap,
    mem_walkEvent_iff,
    ← hasPrimalWalk_hexRhombus_swap (R - 1) (ProbabilityTheory.flipConfig σ) true,
    hexRhombus_duality (R - 1) (ProbabilityTheory.flipConfig σ)]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, w, hw⟩
    refine ⟨v, hv, u, hu, w.reverse, fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp
    obtain ⟨hpD, hcol⟩ := hw p hp
    rw [ProbabilityTheory.flipConfig_apply] at hcol
    refine ⟨hpD, ?_⟩
    cases h : σ p <;> simp [h] at hcol ⊢
  · rintro ⟨u, hu, v, hv, w, hw⟩
    refine ⟨v, hv, u, hu, w.reverse, fun p hp ↦ ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp
    obtain ⟨hpD, hcol⟩ := hw p hp
    refine ⟨hpD, ?_⟩
    rw [ProbabilityTheory.flipConfig_apply, hcol, Bool.not_true]

/-- Exact fixed-density horizontal crossing probability $P_{R^2/2, V_R}(A_R) = 1/2$ for all
even $R \ge 2$, proved via global spin-flip and `Prod.swap` self-duality on `hexRhombus (R - 1)`. -/
theorem kOutOfEProb_horizCrossingEvent {R : ℕ} (hEven : Even R) (hR : 2 ≤ R) :
    kOutOfEProb (boxSet R) (R ^ 2 / 2) (horizCrossingEvent R) = 1 / 2 := by
  have hR1 : 1 ≤ R := by omega
  have hcard : Fintype.card (boxSet R) = R ^ 2 := fintypeCard_boxSet R
  have hk_le : R ^ 2 / 2 ≤ Fintype.card (boxSet R) := by rw [hcard]; exact Nat.div_le_self _ _
  have hsub : Fintype.card (boxSet R) - R ^ 2 / 2 = R ^ 2 / 2 := by
    rcases hEven with ⟨m, hm⟩; rw [hcard, hm]
    have hsq : (m + m) ^ 2 = 2 * (2 * m ^ 2) := by ring
    omega
  have hpre_swap : kOutOfEProb (boxSet R) (R ^ 2 / 2)
      ((MeasurableEquiv.piCongrLeft (fun _ : boxSet R ↦ Bool) (boxSwapEquiv hR1)) ⁻¹'
        horizCrossingEvent R) =
      kOutOfEProb (boxSet R) (R ^ 2 / 2) (horizCrossingEvent R) :=
    kOutOfEProb_preimage_piCongrLeft (boxSwapEquiv hR1) (R ^ 2 / 2) (horizCrossingEvent R)
  have hpre_flip : kOutOfEProb (boxSet R) (R ^ 2 / 2)
      (ProbabilityTheory.flipConfig ⁻¹'
        ((MeasurableEquiv.piCongrLeft (fun _ : boxSet R ↦ Bool) (boxSwapEquiv hR1)) ⁻¹'
          horizCrossingEvent R)) =
      kOutOfEProb (boxSet R) (R ^ 2 / 2)
        ((MeasurableEquiv.piCongrLeft (fun _ : boxSet R ↦ Bool) (boxSwapEquiv hR1)) ⁻¹'
          horizCrossingEvent R) := by
    rw [kOutOfEProb_preimage_flipConfig hk_le, hsub]
  have htot : kOutOfEProb (boxSet R) (R ^ 2 / 2) (horizCrossingEvent R) =
      1 - kOutOfEProb (boxSet R) (R ^ 2 / 2) (horizCrossingEvent R) := by
    calc kOutOfEProb (boxSet R) (R ^ 2 / 2) (horizCrossingEvent R)
        = kOutOfEProb (boxSet R) (R ^ 2 / 2)
            (ProbabilityTheory.flipConfig ⁻¹'
              ((MeasurableEquiv.piCongrLeft (fun _ : boxSet R ↦ Bool) (boxSwapEquiv hR1)) ⁻¹'
                horizCrossingEvent R)) := by
          rw [hpre_flip, hpre_swap]
      _ = kOutOfEProb (boxSet R) (R ^ 2 / 2) (horizCrossingEvent R)ᶜ := by
          rw [boxSwap_flip_preimage_horizCrossingEvent hR1]
      _ = 1 - kOutOfEProb (boxSet R) (R ^ 2 / 2) (horizCrossingEvent R) :=
          kOutOfEProb_compl hk_le _
  linarith

end BoxCrossings

/-! ### Section 3: Remark 3.1 — Interior Four-Arm Characterization and Boundary Counterexample -/

section Remark31

/-- Interior-vertex predicate $0 < x < R - 1$ and $0 < y < R - 1$ on `boxSet R`. -/
noncomputable def IsInteriorBoxVertex {R : ℕ} (v : boxSet R) : Prop :=
  0 < (boxCoord R v).1.1 ∧ (boxCoord R v).1.1 < R - 1 ∧
  0 < (boxCoord R v).2.1 ∧ (boxCoord R v).2.1 < R - 1

/-- Definitional expansion of `IsInteriorBoxVertex`. -/
theorem isInteriorBoxVertex_def {R : ℕ} (v : boxSet R) :
    IsInteriorBoxVertex v =
      (0 < (boxCoord R v).1.1 ∧ (boxCoord R v).1.1 < R - 1 ∧
       0 < (boxCoord R v).2.1 ∧ (boxCoord R v).2.1 < R - 1) := rfl

/-- Four pairwise vertex-disjoint monochromatic arms starting from neighbors of `v` to the left,
right, top, and bottom sides of `boxSet R` (`true` horizontally, `false` vertically). -/
def HasFourNeighborArms {R : ℕ} (ω : boxSet R → Bool) (v : boxSet R) : Prop :=
  ∃ (uL uR uT uB bL bR bT bB : boxSet R),
    (boxGraph R).Adj v uL ∧ (boxGraph R).Adj v uR ∧
    (boxGraph R).Adj v uT ∧ (boxGraph R).Adj v uB ∧
    bL ∈ boxLeft R ∧ bR ∈ boxRight R ∧ bT ∈ boxTop R ∧ bB ∈ boxBottom R ∧
    ∃ (wL : (boxGraph R).Walk uL bL) (wR : (boxGraph R).Walk uR bR)
      (wT : (boxGraph R).Walk uT bT) (wB : (boxGraph R).Walk uB bB),
      (∀ z ∈ wL.support, ω z = true) ∧ (∀ z ∈ wR.support, ω z = true) ∧
      (∀ z ∈ wT.support, ω z = false) ∧ (∀ z ∈ wB.support, ω z = false) ∧
      List.Disjoint wL.support wR.support ∧ List.Disjoint wL.support wT.support ∧
      List.Disjoint wL.support wB.support ∧ List.Disjoint wR.support wT.support ∧
      List.Disjoint wR.support wB.support ∧ List.Disjoint wT.support wB.support

private lemma split_walk_at_interior {V : Type*} {G : SimpleGraph V} {a b v : V}
    (w : G.Walk a b) (hav : a ≠ v) (hbv : b ≠ v) (hv : v ∈ w.support) :
    (∃ w' : G.Walk a b, ∀ z ∈ w'.support, z ∈ w.support ∧ z ≠ v) ∨
    ∃ (u₁ u₂ : V) (w₁ : G.Walk u₁ a) (w₂ : G.Walk u₂ b),
      G.Adj v u₁ ∧ G.Adj v u₂ ∧
      (∀ z ∈ w₁.support, z ∈ w.support ∧ z ≠ v) ∧
      (∀ z ∈ w₂.support, z ∈ w.support ∧ z ≠ v) ∧
      List.Disjoint w₁.support w₂.support := by
  classical
  have hlen : 0 < w.support.length := List.length_pos_iff.mpr (SimpleGraph.Walk.support_ne_nil w)
  have hL0 : w.support[0]'hlen = a := walk_support_zero w
  have hLlast : w.support[w.support.length - 1]'(by omega) = b := by
    rw [← List.getLast_eq_getElem (SimpleGraph.Walk.support_ne_nil w)]
    exact SimpleGraph.Walk.getLast_support w
  obtain ⟨k₀, hk₀, hvk₀⟩ := List.mem_iff_getElem.mp hv
  have hex_first : ∃ k : ℕ, ∃ hk : k < w.support.length, w.support[k]'hk = v := ⟨k₀, hk₀, hvk₀⟩
  let k₁ := Nat.find hex_first
  have hk₁_lt : k₁ < w.support.length := (Nat.find_spec hex_first).1
  have hvk₁ : w.support[k₁]'hk₁_lt = v := (Nat.find_spec hex_first).2
  have hk₁_min : ∀ i < k₁, ∀ hi : i < w.support.length, w.support[i]'hi ≠ v := fun i hi hil heq ↦
    Nat.find_min hex_first hi ⟨hil, heq⟩
  let S_v := (Finset.range w.support.length).filter fun k ↦
    if hk : k < w.support.length then w.support[k]'hk = v else False
  have hk₁_S : k₁ ∈ S_v := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hk₁_lt, by simp only [hk₁_lt, ↓reduceDIte, hvk₁]⟩
  let k₂ := S_v.max' ⟨k₁, hk₁_S⟩
  have hk₂_S : k₂ ∈ S_v := Finset.max'_mem S_v ⟨k₁, hk₁_S⟩
  have hk₂_lt : k₂ < w.support.length := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hk₂_S).1; omega
  have hvk₂ : w.support[k₂]'hk₂_lt = v := by
    have h := (Finset.mem_filter.mp hk₂_S).2; simpa only [hk₂_lt, ↓reduceDIte] using h
  have hk₂_max : ∀ i, k₂ < i → ∀ hi : i < w.support.length, w.support[i]'hi ≠ v :=
    fun i hi hil heq ↦ by
      have hiS : i ∈ S_v := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hil, by simp only [hil, ↓reduceDIte, heq]⟩
      have := Finset.le_max' S_v i hiS; omega
  have hk₁_pos : 0 < k₁ := by
    by_contra h0; have hk0 : k₁ = 0 := by omega
    have h := hvk₁; simp only [hk0, hL0] at h; exact hav h
  have hk₂_lt_last : k₂ < w.support.length - 1 := by
    by_contra hge; have hkl : k₂ = w.support.length - 1 := by omega
    have h := hvk₂; simp only [hkl, hLlast] at h; exact hbv h
  obtain ⟨w_pre, hw_pre⟩ := exists_subwalk_of_support w (Nat.zero_le (k₁ - 1)) (by omega)
  obtain ⟨w_suf, hw_suf⟩ := exists_subwalk_of_support w
    (show k₂ + 1 ≤ w.support.length - 1 by omega) (by omega)
  have hadj1 : G.Adj v (w.support[k₁ - 1]'(by omega)) := by
    have h := walk_support_adj w (k₁ - 1) (by omega)
    have hidx : k₁ - 1 + 1 = k₁ := by omega
    simp only [hidx, hvk₁] at h; exact h.symm
  have hadj2 : G.Adj v (w.support[k₂ + 1]'(by omega)) := by
    have h := walk_support_adj w k₂ (by omega)
    simpa only [hvk₂] using h
  let w₁ : G.Walk (w.support[k₁ - 1]'(by omega)) a := w_pre.reverse.copy rfl hL0
  let w₂ : G.Walk (w.support[k₂ + 1]'(by omega)) b := w_suf.copy rfl hLlast
  have hw1 : ∀ z ∈ w₁.support, z ∈ w.support ∧ z ≠ v := by
    intro z hz
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    obtain ⟨i, _, hik1, hil, rfl⟩ := hw_pre z hz
    exact ⟨List.getElem_mem hil, hk₁_min i (by omega) hil⟩
  have hw2 : ∀ z ∈ w₂.support, z ∈ w.support ∧ z ≠ v := by
    intro z hz
    rw [SimpleGraph.Walk.support_copy] at hz
    obtain ⟨i, hik2, _, hil, rfl⟩ := hw_suf z hz
    exact ⟨List.getElem_mem hil, hk₂_max i (by omega) hil⟩
  by_cases hdisj : List.Disjoint w₁.support w₂.support
  · exact Or.inr ⟨_, _, w₁, w₂, hadj1, hadj2, hw1, hw2, hdisj⟩
  · rw [List.disjoint_left] at hdisj; push Not at hdisj
    obtain ⟨z, hz1, hz2⟩ := hdisj
    obtain ⟨j₁, hj₁, hzj₁⟩ := List.mem_iff_getElem.mp hz1
    have h1last : w₁.support[w₁.support.length - 1]'(by omega) = a := by
      rw [← List.getLast_eq_getElem (SimpleGraph.Walk.support_ne_nil w₁)]
      exact SimpleGraph.Walk.getLast_support w₁
    obtain ⟨s₁, hs₁⟩ := exists_subwalk_of_support w₁
      (show j₁ ≤ w₁.support.length - 1 by omega) (by omega)
    obtain ⟨j₂, hj₂, hzj₂⟩ := List.mem_iff_getElem.mp hz2
    have h2last : w₂.support[w₂.support.length - 1]'(by omega) = b := by
      rw [← List.getLast_eq_getElem (SimpleGraph.Walk.support_ne_nil w₂)]
      exact SimpleGraph.Walk.getLast_support w₂
    obtain ⟨s₂, hs₂⟩ := exists_subwalk_of_support w₂
      (show j₂ ≤ w₂.support.length - 1 by omega) (by omega)
    refine Or.inl ⟨(s₁.copy hzj₁ h1last).reverse.append (s₂.copy hzj₂ h2last), fun y hy ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hy
    rcases hy with hy1 | hy2
    · have hy1' : y ∈ (s₁.copy hzj₁ h1last).support := by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy1; exact hy1
      rw [SimpleGraph.Walk.support_copy] at hy1'
      obtain ⟨i, _, _, hil, rfl⟩ := hs₁ y hy1'; exact hw1 _ (List.getElem_mem hil)
    · have hy2' : y ∈ (s₂.copy hzj₂ h2last).support := List.mem_of_mem_tail hy2
      rw [SimpleGraph.Walk.support_copy] at hy2'
      obtain ⟨i, _, _, hil, rfl⟩ := hs₂ y hy2'; exact hw2 _ (List.getElem_mem hil)

/-- **Remark 3.1**: for an interior vertex $v \in V_R$ ($0 < x < R - 1$
and $0 < y < R - 1$), $v$ is $0$-pivotal for the horizontal crossing event $A_R$ if and only if
$\omega(v) = 0$ and there exist four vertex-disjoint monochromatic paths starting from neighbors
of $v$ to the left, right, top, and bottom sides of the box. -/
theorem isZeroPivotal_horizCrossingEvent_iff_four_arms {R : ℕ} {v : boxSet R}
    (hv : IsInteriorBoxVertex v) (ω : boxSet R → Bool) :
    IsZeroPivotal (horizCrossingEvent R) ω v ↔ ω v = false ∧ HasFourNeighborArms ω v := by
  have hR : 1 ≤ R := by have := (boxCoord R v).1.2; omega
  rw [isZeroPivotal_of_isUpperSet_iff (isUpperSet_horizCrossingEvent R)]
  refine ⟨fun ⟨hnA, hfA, hv0⟩ ↦ ⟨hv0, ?_⟩, fun ⟨hv0, harms⟩ ↦ ?_⟩
  · have hnotL : v ∉ boxLeft R := by simp [IsInteriorBoxVertex] at hv ⊢; omega
    have hnotR : v ∉ boxRight R := by simp [IsInteriorBoxVertex] at hv ⊢; omega
    have hnotB : v ∉ boxBottom R := by simp [IsInteriorBoxVertex] at hv ⊢; omega
    have hnotT : v ∉ boxTop R := by simp [IsInteriorBoxVertex] at hv ⊢; omega
    obtain ⟨bL, hbL, bR, hbR, wH, hwH⟩ := hfA
    have hv_wH : v ∈ wH.support := by
      by_contra hnv
      refine hnA ⟨bL, hbL, bR, hbR, wH, fun z hz ↦ ?_⟩
      have hne : z ≠ v := fun h ↦ hnv (h ▸ hz)
      simpa [flipSite_of_ne ω hne] using hwH z hz
    rcases split_walk_at_interior wH
        (fun (h : bL = v) ↦ hnotL (by rw [← h]; exact hbL))
        (fun (h : bR = v) ↦ hnotR (by rw [← h]; exact hbR)) hv_wH with
      ⟨wH', hwH'⟩ | ⟨uL, uR, wL, wR, hadjL, hadjR, hwL_sub, hwR_sub, hdisj_LR⟩
    · exfalso; refine hnA ⟨bL, hbL, bR, hbR, wH', fun z hz ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hwH' z hz
      simpa [flipSite_of_ne ω h2] using hwH z h1
    let φ := boxGraphIsoRhombus hR
    let σ := extendBoxConfig hR ω
    have hswap2 : (σ ∘ Prod.swap) ∘ Prod.swap = σ :=
      funext fun _ ↦ congrArg σ (Prod.swap_swap _)
    have hno_LR : ¬ HasPrimalWalk (hexRhombus (R - 1)) σ true
        (rhombusLeft (R - 1)) (rhombusRight (R - 1)) := by
      rw [← mem_walkEvent_iff, ← horizCrossingEvent_iff_walkEvent_extend hR ω]; exact hnA
    have hno_BT_swap : ¬ HasPrimalWalk (hexRhombus (R - 1)) (σ ∘ Prod.swap) true
        (rhombusBottom (R - 1)) (rhombusTop (R - 1)) := by
      rw [hasPrimalWalk_hexRhombus_swap (R - 1) (σ ∘ Prod.swap) true, hswap2]; exact hno_LR
    have hex_RL_swap : HasPrimalWalk (hexRhombus (R - 1)) (σ ∘ Prod.swap) false
        (rhombusRight (R - 1)) (rhombusLeft (R - 1)) := by
      by_contra hno
      exact hno_BT_swap ((hexRhombus_duality (R - 1) (σ ∘ Prod.swap)).mpr hno)
    have hex_BT_false : HasPrimalWalk (hexRhombus (R - 1)) σ false
        (rhombusBottom (R - 1)) (rhombusTop (R - 1)) := by
      rw [hasPrimalWalk_hexRhombus_swap (R - 1) σ false]
      obtain ⟨p1, hp1, p2, hp2, w', hw'⟩ := hex_RL_swap
      exact ⟨p2, hp2, p1, hp1, w'.reverse, fun q hq ↦ hw' q (by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq; exact hq)⟩
    obtain ⟨pB, hpB, pT, hpT, wV_rh, hwV_rh⟩ := hex_BT_false
    have hpB' : pB ∈ hexRhombus (R - 1) := (Finset.mem_filter.mp hpB).1
    have hpT' : pT ∈ hexRhombus (R - 1) := (Finset.mem_filter.mp hpT).1
    let bB : boxSet R := φ.symm ⟨pB, Finset.mem_coe.mpr hpB'⟩
    let bT : boxSet R := φ.symm ⟨pT, Finset.mem_coe.mpr hpT'⟩
    let wV : (boxGraph R).Walk bB bT :=
      rhombusWalkToBox hR hpB' hpT' wV_rh (fun q hq ↦ (hwV_rh q hq).1)
    have hbB_mem : bB ∈ boxBottom R := by
      rw [mem_boxBottom_iff_mem_rhombusBottom hR]
      change ((boxGraphIsoRhombus hR) ((boxGraphIsoRhombus hR).symm ⟨pB, _⟩)).1 ∈ _
      rwa [(boxGraphIsoRhombus hR).apply_symm_apply]
    have hbT_mem : bT ∈ boxTop R := by
      rw [mem_boxTop_iff_mem_rhombusTop hR]
      change ((boxGraphIsoRhombus hR) ((boxGraphIsoRhombus hR).symm ⟨pT, _⟩)).1 ∈ _
      rwa [(boxGraphIsoRhombus hR).apply_symm_apply]
    have hwV_false : ∀ z ∈ wV.support, ω z = false := by
      intro z hz
      have hmem := mem_rhombusWalkToBox_support hR hpB' hpT' wV_rh _ hz
      have hcol := (hwV_rh _ hmem).2
      dsimp only [σ] at hcol
      rw [extendBoxConfig_of_mem hR ω (Finset.mem_coe.mp (φ z).2),
        (boxGraphIsoRhombus hR).symm_apply_apply] at hcol
      exact hcol
    have hno_BT_flip : ¬ HasPrimalWalk (hexRhombus (R - 1))
        (extendBoxConfig hR (flipSite ω v)) false
        (rhombusBottom (R - 1)) (rhombusTop (R - 1)) := by
      have hflip_LR : HasPrimalWalk (hexRhombus (R - 1)) (extendBoxConfig hR (flipSite ω v)) true
          (rhombusLeft (R - 1)) (rhombusRight (R - 1)) :=
        (horizCrossingEvent_iff_walkEvent_extend hR (flipSite ω v)).mp
          ⟨bL, hbL, bR, hbR, wH, hwH⟩
      have hflip_BT_swap : HasPrimalWalk (hexRhombus (R - 1))
          (extendBoxConfig hR (flipSite ω v) ∘ Prod.swap) true
          (rhombusBottom (R - 1)) (rhombusTop (R - 1)) := by
        rwa [hasPrimalWalk_hexRhombus_swap (R - 1) _ true]
      have hno_RL_flip : ¬ HasPrimalWalk (hexRhombus (R - 1))
          (extendBoxConfig hR (flipSite ω v) ∘ Prod.swap) false
          (rhombusRight (R - 1)) (rhombusLeft (R - 1)) :=
        (hexRhombus_duality (R - 1) _).mp hflip_BT_swap
      rw [hasPrimalWalk_hexRhombus_swap (R - 1) _ false]
      rintro ⟨q1, hq1, q2, hq2, wf, hwf⟩
      exact hno_RL_flip ⟨q2, hq2, q1, hq1, wf.reverse, fun q hq ↦ hwf q (by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq; exact hq)⟩
    have hv_wV : v ∈ wV.support := by
      by_contra hnv
      refine hno_BT_flip ⟨(φ bB).1, (mem_boxBottom_iff_mem_rhombusBottom hR bB).mp hbB_mem,
        (φ bT).1, (mem_boxTop_iff_mem_rhombusTop hR bT).mp hbT_mem,
        boxWalkToRhombus hR wV, fun q hq ↦ ?_⟩
      obtain ⟨z, hz, rfl⟩ := (mem_boxWalkToRhombus_support hR wV).mp hq
      refine ⟨Finset.mem_coe.mp (φ z).2, ?_⟩
      have hne : z ≠ v := fun h ↦ hnv (h ▸ hz)
      rw [extendBoxConfig_of_mem hR (flipSite ω v) (Finset.mem_coe.mp (φ z).2),
        (boxGraphIsoRhombus hR).symm_apply_apply, flipSite_of_ne ω hne]
      exact hwV_false z hz
    rcases split_walk_at_interior wV
        (fun (h : bB = v) ↦ hnotB (by rw [← h]; exact hbB_mem))
        (fun (h : bT = v) ↦ hnotT (by rw [← h]; exact hbT_mem)) hv_wV with
      ⟨wV', hwV'⟩ | ⟨uB, uT, wB, wT, hadjB, hadjT, hwB_sub, hwT_sub, hdisj_BT⟩
    · exfalso; refine hno_BT_flip ⟨(φ bB).1, (mem_boxBottom_iff_mem_rhombusBottom hR bB).mp hbB_mem,
        (φ bT).1, (mem_boxTop_iff_mem_rhombusTop hR bT).mp hbT_mem,
        boxWalkToRhombus hR wV', fun q hq ↦ ?_⟩
      obtain ⟨z, hz, rfl⟩ := (mem_boxWalkToRhombus_support hR wV').mp hq
      obtain ⟨h1, h2⟩ := hwV' z hz
      refine ⟨Finset.mem_coe.mp (φ z).2, ?_⟩
      rw [extendBoxConfig_of_mem hR (flipSite ω v) (Finset.mem_coe.mp (φ z).2),
        (boxGraphIsoRhombus hR).symm_apply_apply, flipSite_of_ne ω h2]
      exact hwV_false z h1
    have hwL_true : ∀ z ∈ wL.support, ω z = true := fun z hz ↦ by
      obtain ⟨h1, h2⟩ := hwL_sub z hz; simpa [flipSite_of_ne ω h2] using hwH z h1
    have hwR_true : ∀ z ∈ wR.support, ω z = true := fun z hz ↦ by
      obtain ⟨h1, h2⟩ := hwR_sub z hz; simpa [flipSite_of_ne ω h2] using hwH z h1
    have hwB_false : ∀ z ∈ wB.support, ω z = false := fun z hz ↦ hwV_false z (hwB_sub z hz).1
    have hwT_false : ∀ z ∈ wT.support, ω z = false := fun z hz ↦ hwV_false z (hwT_sub z hz).1
    refine ⟨uL, uR, uT, uB, bL, bR, bT, bB, hadjL, hadjR, hadjT, hadjB,
      hbL, hbR, hbT_mem, hbB_mem, wL, wR, wT, wB, hwL_true, hwR_true, hwT_false, hwB_false,
      hdisj_LR, ?_, ?_, ?_, ?_, hdisj_BT.symm⟩
    · intro z hz1 hz2; have := (hwL_true z hz1).symm.trans (hwT_false z hz2); cases this
    · intro z hz1 hz2; have := (hwL_true z hz1).symm.trans (hwB_false z hz2); cases this
    · intro z hz1 hz2; have := (hwR_true z hz1).symm.trans (hwT_false z hz2); cases this
    · intro z hz1 hz2; have := (hwR_true z hz1).symm.trans (hwB_false z hz2); cases this
  · obtain ⟨uL, uR, uT, uB, bL, bR, bT, bB, hadjL, hadjR, hadjT, hadjB,
      hbL, hbR, hbT, hbB, wL, wR, wT, wB, hwL, hwR, hwT, hwB, _⟩ := harms
    refine ⟨?_, ?_, hv0⟩
    · let wV : (boxGraph R).Walk bB bT :=
        wB.reverse.append (SimpleGraph.Walk.cons hadjB.symm (SimpleGraph.Walk.cons hadjT wT))
      have hwV_false : ∀ z ∈ wV.support, ω z = false := by
        intro z hz; dsimp only [wV] at hz; rw [SimpleGraph.Walk.support_append] at hz
        rcases List.mem_append.mp hz with h1 | h2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact hwB z h1
        · simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons] at h2
          rcases h2 with rfl | h3
          · exact hv0
          · exact hwT z h3
      let φ := boxGraphIsoRhombus hR
      let σ := extendBoxConfig hR ω
      have hBT_false : HasPrimalWalk (hexRhombus (R - 1)) σ false
          (rhombusBottom (R - 1)) (rhombusTop (R - 1)) := by
        refine ⟨(φ bB).1, (mem_boxBottom_iff_mem_rhombusBottom hR bB).mp hbB,
          (φ bT).1, (mem_boxTop_iff_mem_rhombusTop hR bT).mp hbT,
          boxWalkToRhombus hR wV, fun p hp ↦ ?_⟩
        obtain ⟨z, hz, rfl⟩ := (mem_boxWalkToRhombus_support hR wV).mp hp
        refine ⟨Finset.mem_coe.mp (φ z).2, ?_⟩
        dsimp only [σ]
        rw [extendBoxConfig_of_mem hR ω (Finset.mem_coe.mp (φ z).2),
          (boxGraphIsoRhombus hR).symm_apply_apply]
        exact hwV_false z hz
      have hRL_swap : HasPrimalWalk (hexRhombus (R - 1)) (σ ∘ Prod.swap) false
          (rhombusRight (R - 1)) (rhombusLeft (R - 1)) := by
        rw [hasPrimalWalk_hexRhombus_swap (R - 1) σ false] at hBT_false
        obtain ⟨p1, hp1, p2, hp2, w', hw'⟩ := hBT_false
        exact ⟨p2, hp2, p1, hp1, w'.reverse, fun q hq ↦ hw' q (by
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq; exact hq)⟩
      have hno_BT_swap : ¬ HasPrimalWalk (hexRhombus (R - 1)) (σ ∘ Prod.swap) true
          (rhombusBottom (R - 1)) (rhombusTop (R - 1)) := by
        rw [hexRhombus_duality (R - 1) (σ ∘ Prod.swap)]; exact not_not.mpr hRL_swap
      have hswap2 : (σ ∘ Prod.swap) ∘ Prod.swap = σ :=
        funext fun _ ↦ congrArg σ (Prod.swap_swap _)
      have hno_LR : ¬ HasPrimalWalk (hexRhombus (R - 1)) σ true
          (rhombusLeft (R - 1)) (rhombusRight (R - 1)) := by
        rw [← hswap2, ← hasPrimalWalk_hexRhombus_swap (R - 1) (σ ∘ Prod.swap) true]
        exact hno_BT_swap
      rw [horizCrossingEvent_iff_walkEvent_extend hR ω, mem_walkEvent_iff]; exact hno_LR
    · let wH : (boxGraph R).Walk bL bR :=
        wL.reverse.append (SimpleGraph.Walk.cons hadjL.symm (SimpleGraph.Walk.cons hadjR wR))
      refine ⟨bL, hbL, bR, hbR, wH, fun z hz ↦ ?_⟩
      dsimp only [wH] at hz; rw [SimpleGraph.Walk.support_append] at hz
      rcases List.mem_append.mp hz with h1 | h2
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
        have hne : z ≠ v := fun h ↦ by subst h; have := (hwL z h1).symm.trans hv0; cases this
        rw [flipSite_of_ne ω hne]; exact hwL z h1
      · simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons] at h2
        rcases h2 with rfl | h3
        · simp [hv0]
        · have hne : z ≠ v := fun h ↦ by subst h; have := (hwR z h3).symm.trans hv0; cases this
          rw [flipSite_of_ne ω hne]; exact hwR z h3

/-- **Boundary counterexample to Remark 3.1**: on $R = 2$, the bottom-left corner $v = (0, 0)$ is
$0$-pivotal for $A_2$ (when $(1, 0)$ is occupied and $(0, 0), (0, 1), (1, 1)$ are vacant), yet
there do not exist neighbor-started monochromatic paths to all four sides (every site on the left
side is vacant). -/
theorem exists_boundary_zeroPivotal_no_neighbor_arms :
    ∃ (R : ℕ) (ω : boxSet R → Bool) (v : boxSet R),
      IsZeroPivotal (horizCrossingEvent R) ω v ∧ ¬ HasFourNeighborArms ω v := by
  let v₀ : boxSet 2 := boxVertex 2 (⟨0, by omega⟩, ⟨0, by omega⟩)
  let v₁ : boxSet 2 := boxVertex 2 (⟨1, by omega⟩, ⟨0, by omega⟩)
  let ω : boxSet 2 → Bool := fun z ↦ decide ((boxCoord 2 z).1.1 = 1 ∧ (boxCoord 2 z).2.1 = 0)
  have hω_left : ∀ u ∈ boxLeft 2, ω u = false := by
    intro u hu; rw [mem_boxLeft_iff] at hu; simp [ω, hu]
  have hv₀_false : ω v₀ = false := hω_left v₀ (by simp [v₀])
  have hv₁_true : ω v₁ = true := by simp [ω, v₁]
  have hadj01 : (boxGraph 2).Adj v₀ v₁ := by
    rw [boxGraph_adj, Complex.dist_eq]
    have hdiff : v₀.1 - v₁.1 = (-1 : ℂ) := by apply Complex.ext <;> simp [v₀, v₁]
    rw [hdiff, norm_neg, norm_one]
  refine ⟨2, ω, v₀, ?_, ?_⟩
  · rw [isZeroPivotal_of_isUpperSet_iff (isUpperSet_horizCrossingEvent 2)]
    refine ⟨?_, ?_, hv₀_false⟩
    · rintro ⟨u, hu, _, _, w, hw⟩
      have h1 := hw u (SimpleGraph.Walk.start_mem_support w)
      have h2 := hω_left u hu; rw [h1] at h2; cases h2
    · refine ⟨v₀, by simp [v₀], v₁, by simp [v₁], .cons hadj01 .nil, fun z hz ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · simp [hv₀_false]
      · simp only [List.not_mem_nil, or_false] at hz'; subst hz'
        have hne : v₁ ≠ v₀ := fun h ↦ by
          have := congrArg (fun u ↦ (boxCoord 2 u).1.1) h; simp [v₀, v₁] at this
        rw [flipSite_of_ne ω hne, hv₁_true]
  · rintro ⟨_, _, _, _, bL, _, _, _, _, _, _, _, hbL, _, _, _, wL, _, _, _, hwL, _⟩
    have h1 := hwL bL (SimpleGraph.Walk.end_mem_support wL)
    have h2 := hω_left bL hbL; rw [h1] at h2; cases h2

end Remark31

/-! ### Section 4: Section 3.1 Percolation Bounds and Subsection 3.3.3 KKL Comparison -/

section PercolationIngredientsAndKKL

private lemma first_hit_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (f : V → ℤ) (T : ℤ) (h0 : f u < T) (hlast : T ≤ f v) :
    ∃ (j : ℕ) (hj : j < w.support.length),
      0 < j ∧ T ≤ f (w.support[j]'hj) ∧
      (∀ i < j, ∀ hi : i < w.support.length, f (w.support[i]'hi) < T) ∧
      ∃ w' : G.Walk u (w.support[j]'hj),
        ∀ p ∈ w'.support, ∃ i ≤ j, ∃ hi : i < w.support.length, w.support[i]'hi = p := by
  classical
  have hlen : 0 < w.support.length := List.length_pos_iff.mpr (SimpleGraph.Walk.support_ne_nil w)
  have hL0 : w.support[0]'hlen = u := walk_support_zero w
  have hLlast : w.support[w.support.length - 1]'(by omega) = v := by
    rw [← List.getLast_eq_getElem (SimpleGraph.Walk.support_ne_nil w)]
    exact SimpleGraph.Walk.getLast_support w
  have hexJ : ∃ k : ℕ, ∃ hk : k < w.support.length, T ≤ f (w.support[k]'hk) :=
    ⟨w.support.length - 1, by omega, hLlast.symm ▸ hlast⟩
  let j := Nat.find hexJ
  have hj_lt : j < w.support.length := (Nat.find_spec hexJ).1
  have hfj_lo : T ≤ f (w.support[j]'hj_lt) := (Nat.find_spec hexJ).2
  have hj_min : ∀ i < j, ∀ hi : i < w.support.length, f (w.support[i]'hi) < T := fun i hi hil ↦ by
    by_contra hge; exact Nat.find_min hexJ hi ⟨hil, not_lt.mp hge⟩
  have hj_pos : 0 < j := by
    by_contra h0'; have hj0 : j = 0 := by omega
    have h := hfj_lo; simp only [hj0, hL0] at h; omega
  obtain ⟨w', hw'⟩ := exists_subwalk_of_support w (Nat.zero_le j) hj_lt
  refine ⟨j, hj_lt, hj_pos, hfj_lo, hj_min, w'.copy hL0 rfl, fun p hp ↦ ?_⟩
  rw [SimpleGraph.Walk.support_copy] at hp
  obtain ⟨i, _, hij, hil, rfl⟩ := hw' p hp
  exact ⟨i, hij, hil, rfl⟩

/-- **RSW $8m \times m$ horizontal crossing lower bound** (`TriangularRSW`): for all $m \ge 1$, the
critical left-to-right crossing probability of `hexRect (8 * m) m` is at least $1 / 4194304$. -/
theorem rsw_horiz_crossing_eight_ge {m : ℕ} (hm : 1 ≤ m) :
    (1 / 4194304 : ℝ) ≤
      critProb (walkEvent (hexRect (8 * m) m) (rectLeft (8 * m) m) (rectRight (8 * m) m) true) :=
  critProb_hexRect_eight_ge hm

/-- **Section 3.1 RSW vertical strip upper bound**: there exists $c_1 \in (0, 1)$
such that for all $m \ge 1$, the critical vertical crossing probability of a $3m \times m$
triangular-lattice rectangle is at most $c_1$. -/
theorem rsw_vert_crossing_three_lt :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧
      ∀ (m : ℕ), 1 ≤ m →
        critProb (walkEvent (hexRect (3 * m) m) (rectBottom (3 * m) m) (rectTop (3 * m) m) true) ≤
          c₁ := by
  refine ⟨1 - 1 / 4194304, by norm_num, by norm_num, fun m hm ↦ ?_⟩
  have hsub : walkEvent (hexRect (8 * m) m) (rectLeft (8 * m) m) (rectRight (8 * m) m) true ⊆
      walkEvent (hexRect (3 * m) m) (rectLeft (3 * m) m) (rectRight (3 * m) m) true := by
    rintro σ ⟨u, hu, v, hv, w, hw⟩
    let f : ℤ × ℤ → ℤ := fun p ↦ 2 * p.1 - p.2
    have hu' := mem_rectLeft_iff.mp hu
    have hv' := mem_rectRight_iff.mp hv
    obtain ⟨j, hj_lt, hj_pos, hfj_lo, hj_min, w', hw'⟩ :=
      first_hit_walk w f (2 * ((3 * m : ℕ) : ℤ) - 1) (by dsimp only [f]; omega)
        (by dsimp only [f]; omega)
    have hfj_hi : f (w.support[j]'hj_lt) ≤ 2 * ((3 * m : ℕ) : ℤ) := by
      have hprev := hj_min (j - 1) (by omega) (by omega)
      have hstep := abs_two_fst_sub_snd_le_two (walk_support_adj w (j - 1) (by omega))
      have hidx : j - 1 + 1 = j := by omega
      simp only [hidx] at hstep
      have := abs_le.mp hstep
      dsimp only [f] at hprev hfj_lo ⊢; omega
    have hu_rect := mem_hexRect_iff.mp (hw u (SimpleGraph.Walk.start_mem_support w)).1
    have hj_rect := mem_hexRect_iff.mp (hw _ (List.getElem_mem hj_lt)).1
    refine ⟨u, ?_, w.support[j]'hj_lt, ?_, w', fun p hp ↦ ?_⟩
    · simp only [mem_rectLeft_iff]; omega
    · simp only [mem_rectRight_iff]; dsimp only [f] at hfj_lo hfj_hi; omega
    · obtain ⟨i, hij, hil, rfl⟩ := hw' p hp
      have hmem := hw _ (List.getElem_mem hil)
      have hfi_hi : f (w.support[i]'hil) ≤ 2 * ((3 * m : ℕ) : ℤ) := by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact hfj_hi
        · have := hj_min i hlt hil; dsimp only [f] at this ⊢; omega
      have hrect := mem_hexRect_iff.mp hmem.1
      refine ⟨?_, hmem.2⟩
      simp only [mem_hexRect_iff]; dsimp only [f] at hfi_hi; omega
  have hhoriz3 : (1 / 4194304 : ℝ) ≤
      critProb (walkEvent (hexRect (3 * m) m) (rectLeft (3 * m) m) (rectRight (3 * m) m) true) :=
    (critProb_hexRect_eight_ge hm).trans (critProb_mono hsub)
  have hduality : walkEvent (hexRect (3 * m) m) (rectBottom (3 * m) m) (rectTop (3 * m) m) true =
      (walkEvent (hexRect (3 * m) m) (rectLeft (3 * m) m) (rectRight (3 * m) m) false)ᶜ := by
    ext σ
    simp only [mem_walkEvent_iff, Set.mem_compl_iff, hexRect_duality (w := 3 * m) (by omega) m σ]
    refine not_congr ⟨?_, ?_⟩ <;>
    · rintro ⟨a, ha, b, hb, w, hw⟩
      exact ⟨b, hb, a, ha, w.reverse, fun p hp ↦ hw p (by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp; exact hp)⟩
  rw [hduality, critProb_compl (measurableSet_walkEvent _ _ _ _), critProb_walkEvent_false]
  linarith

/-- **Section 3.1 annulus crossing bound**: there exists $c_2 \in (0, 1)$ such that for every
center $c \in \mathbb{Z}^2$ and scale $m \ge 1$, the critical probability of an occupied crossing
across the hexagonal annulus between radii $2m$ and $4m$ is at most $c_2$. -/
theorem annulus_crossing_bound :
    ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ < 1 ∧
      ∀ (c : ℤ × ℤ) (m : ℕ), 1 ≤ m → critProb (hexArmEvent c (2 * m) (4 * m) true) ≤ c₂ := by
  refine ⟨1 - annulusProbLB, ?_, ?_, fun c m hm ↦ ?_⟩
  · linarith [annulusProbLB_lt_one]
  · linarith [annulusProbLB_pos]
  · simpa using critProb_hexArmEvent_pow_le c hm le_rfl (by omega : 4 ^ 1 * m ≤ 4 * m) true

/-- Universal one-arm decay prefactor $c_3 = \mathrm{armConst} \cdot 4^{\mathrm{armExp}} > 0$. -/
noncomputable def oneArmConst : ℝ := armConst * (4 : ℝ) ^ armExp

/-- Universal one-arm decay exponent $c_4 = \mathrm{armExp} > 0$. -/
noncomputable def oneArmExp : ℝ := armExp

theorem oneArmConst_pos : 0 < oneArmConst :=
  mul_pos armConst_pos (Real.rpow_pos_of_pos (by norm_num) _)

theorem oneArmExp_pos : 0 < oneArmExp := armExp_pos

/-- **Section 3.1 polynomial one-arm decay (`\label{1arm-bnd}`, Eq. 26)**: there exist
$c_3, c_4 > 0$ such that for all $M \ge 1$, the critical probability of an occupied path from $0$
to Euclidean distance at least $M$ from $0$ is at most $c_3 M^{-c_4}$. -/
theorem triangular_one_arm_decay :
    ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (M : ℕ), 1 ≤ M →
        critProb (euclideanArmEvent 1 0 0 (M : ℝ) true) ≤ c₃ * (M : ℝ) ^ (-c₄) := by
  refine ⟨oneArmConst, oneArmExp, oneArmConst_pos, oneArmExp_pos, fun M hM ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h := critProb_euclideanArmEvent_le (by norm_num : (0 : ℝ) < 1) 0 le_rfl hM_pos true
  have hrw : ((0 + 4 * (1 : ℝ)) / (M : ℝ)) ^ armExp = (4 : ℝ) ^ armExp * (M : ℝ) ^ (-armExp) := by
    rw [zero_add, mul_one, div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hM_pos.le),
      Real.inv_rpow hM_pos.le, Real.rpow_neg hM_pos.le]
  rw [hrw, ← mul_assoc] at h
  exact h

/-- Discrete `hexNorm` annulus one-arm decay bound
`critProb (hexArmEvent c 1 M true) ≤ oneArmConst * M ^ (-oneArmExp)` for all $M \ge 1$. -/
theorem critProb_hexArmEvent_one_le (c : ℤ × ℤ) {M : ℕ} (hM : 1 ≤ M) :
    critProb (hexArmEvent c 1 M true) ≤ oneArmConst * (M : ℝ) ^ (-oneArmExp) := by
  set q : ℝ := 1 - annulusProbLB
  have hq_pos : 0 < q := by linarith [annulusProbLB_lt_one]
  have hq_lt : q < 1 := by linarith [annulusProbLB_pos]
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  by_cases hM4 : M < 4
  · have hM_le : (M : ℝ) ≤ 4 := by exact_mod_cast hM4.le
    have hpow_ge : (4 : ℝ) ^ (-armExp) ≤ (M : ℝ) ^ (-armExp) :=
      Real.rpow_le_rpow_of_nonpos hM_pos hM_le (neg_nonpos.mpr armExp_pos.le)
    have h4_cancel : (4 : ℝ) ^ armExp * (4 : ℝ) ^ (-armExp) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero]
    have hq0 : critProb (hexArmEvent c 1 M true) ≤ 1 := by
      simpa using critProb_hexArmEvent_pow_le c (m₀ := 1) (K := 0) le_rfl (by omega)
        (by omega : 4 ^ 0 * 1 ≤ M) true
    have hqinv : (1 : ℝ) ≤ q⁻¹ := (one_le_inv₀ hq_pos).mpr hq_lt.le
    calc critProb (hexArmEvent c 1 M true) ≤ 1 := hq0
      _ ≤ q⁻¹ := hqinv
      _ = q⁻¹ * ((4 : ℝ) ^ armExp * (4 : ℝ) ^ (-armExp)) := by rw [h4_cancel, mul_one]
      _ = (q⁻¹ * (4 : ℝ) ^ armExp) * (4 : ℝ) ^ (-armExp) := by ring
      _ ≤ oneArmConst * (M : ℝ) ^ (-oneArmExp) := by
          have h4ge : 1 ≤ (4 : ℝ) ^ armExp := Real.one_le_rpow (by norm_num) armExp_pos.le
          have hcoeff : q⁻¹ * (4 : ℝ) ^ armExp ≤ oneArmConst := by
            have hle : q⁻¹ * (4 : ℝ) ^ armExp ≤ (q⁻¹ ^ 2) * (4 : ℝ) ^ armExp := by
              rw [sq]; nlinarith [mul_nonneg (inv_nonneg.mpr hq_pos.le) (zero_le_one.trans h4ge)]
            exact hle.trans_eq rfl
          exact mul_le_mul hcoeff hpow_ge (Real.rpow_nonneg (by norm_num) _) oneArmConst_pos.le
  · push Not at hM4
    have hM4_real : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
    let K : ℕ := Nat.floor (Real.log (M : ℝ) / Real.log 4)
    have hK_ge1 : 1 ≤ K := Nat.le_floor <| by
      rw [Nat.cast_one, le_div_iff₀ hlog4_pos, one_mul]
      exact Real.log_le_log (by norm_num) hM4_real
    have h4K_real : (4 : ℝ) ^ K ≤ (M : ℝ) := by
      have h1 : (K : ℝ) * Real.log 4 ≤ Real.log (M : ℝ) := (le_div_iff₀ hlog4_pos).mp
        (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog4_pos.le))
      calc (4 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 4) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
        _ ≤ Real.exp (Real.log (M : ℝ)) := Real.exp_le_exp.mpr h1
        _ = (M : ℝ) := Real.exp_log hM_pos
    have h4K_nat : 4 ^ K * 1 ≤ M := by rw [mul_one]; exact_mod_cast h4K_real
    have hK_gt : Real.log (M : ℝ) / Real.log 4 - 1 < (K : ℝ) :=
      Nat.sub_one_lt_floor (Real.log (M : ℝ) / Real.log 4)
    have hqK_le : q ^ K ≤ q⁻¹ * (M : ℝ) ^ (-armExp) := by
      have hexp : (Real.log (M : ℝ) / Real.log 4 - 1) * Real.log q =
          -Real.log q + Real.log (M : ℝ) * (-armExp) := by
        change (Real.log (M : ℝ) / Real.log 4 - 1) * Real.log (1 - annulusProbLB) =
          -Real.log (1 - annulusProbLB) +
            Real.log (M : ℝ) * (-(-Real.log (1 - annulusProbLB) / Real.log 4))
        field_simp [hlog4_pos.ne']; ring
      calc q ^ K = Real.exp ((K : ℝ) * Real.log q) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos, mul_comm]
        _ ≤ Real.exp ((Real.log (M : ℝ) / Real.log 4 - 1) * Real.log q) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (-Real.log q) * Real.exp (Real.log (M : ℝ) * (-armExp)) := by
            rw [hexp, Real.exp_add]
        _ = q⁻¹ * (M : ℝ) ^ (-armExp) := by
            rw [Real.exp_neg, Real.exp_log hq_pos, Real.rpow_def_of_pos hM_pos]
    have hcoeff : q⁻¹ ≤ oneArmConst := by
      have hqinv : 1 ≤ q⁻¹ := (one_le_inv₀ hq_pos).mpr hq_lt.le
      have h4ge : 1 ≤ (4 : ℝ) ^ armExp := Real.one_le_rpow (by norm_num) armExp_pos.le
      have hle : q⁻¹ ≤ (q⁻¹ ^ 2) * (4 : ℝ) ^ armExp := by rw [sq]; nlinarith
      exact hle.trans_eq rfl
    calc critProb (hexArmEvent c 1 M true)
        ≤ q ^ K := critProb_hexArmEvent_pow_le c (m₀ := 1) le_rfl (by omega) h4K_nat true
      _ ≤ q⁻¹ * (M : ℝ) ^ (-armExp) := hqK_le
      _ ≤ oneArmConst * (M : ℝ) ^ (-oneArmExp) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hM_pos.le _)

/-- Discrete `hexNorm` one-arm decay bound
`critProb (hexArmEvent c 0 M true) ≤ oneArmConst * M ^ (-oneArmExp)` for all $M \ge 1$. -/
theorem critProb_hexArmEvent_zero_le (c : ℤ × ℤ) {M : ℕ} (hM : 1 ≤ M) :
    critProb (hexArmEvent c 0 M true) ≤ oneArmConst * (M : ℝ) ^ (-oneArmExp) := by
  refine le_trans (critProb_mono ?_) (critProb_hexArmEvent_one_le c hM)
  rintro σ ⟨u, hu, v, hv, w, hw⟩
  refine ⟨u, ?_, v, hv, w, hw⟩
  rw [mem_hexBall_iff] at hu ⊢; omega

private noncomputable def boxHexArmEvent {R : ℕ} (_hR : 1 ≤ R) (c : ℤ × ℤ) (r K : ℕ) :
    Set ((ℤ × ℤ) → Bool) :=
  walkEvent (hexBall c K ∩ hexRhombus (R - 1)) (hexBall c r) (hexSphere c K) true

/-- **Subsection 3.3.3 KKL comparison bound**: for every even $R \ge 4$ and every vertex
$v \in V_R$, the $0$-pivotal influence of $v$ for the horizontal box crossing event $A_R$ under
$P_{R^2/2, V_R}$ satisfies
$I_{R^2/2, V_R}^{A_R}(v) \le 2 c_3 (R/2 - 1)^{-c_4}$. -/
theorem zeroPivotalInfluence_horizCrossing_le {R : ℕ} (hEven : Even R) (hR : 4 ≤ R)
    (v : boxSet R) :
    zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) v ≤
      2 * oneArmConst * ((R : ℝ) / 2 - 1) ^ (-oneArmExp) := by
  classical
  have hR1 : 1 ≤ R := by omega
  let φ := boxGraphIsoRhombus hR1
  let p_v : ℤ × ℤ := (φ v).1
  let K : ℕ := R / 2
  have hK1 : 1 ≤ K := by omega
  let B : Set (boxSet R → Bool) := {ω | extendBoxConfig hR1 ω ∈ boxHexArmEvent hR1 p_v 1 K}
  have hB_upper : IsUpperSet B := by
    intro ω₁ ω₂ hle h1
    refine isUpperSet_walkEvent_true _ _ _ (fun p ↦ ?_) h1
    by_cases hp : p ∈ hexRhombus (R - 1)
    · simp only [extendBoxConfig_of_mem hR1 _ hp]; exact hle _
    · simp [extendBoxConfig, hp]
  have hpiv_sub : {ω | IsZeroPivotal (horizCrossingEvent R) ω v} ⊆ B := by
    intro ω hpiv
    rw [Set.mem_ofPred_eq, isZeroPivotal_of_isUpperSet_iff (isUpperSet_horizCrossingEvent R)]
      at hpiv
    obtain ⟨hnA, hfA, _⟩ := hpiv
    obtain ⟨bL, hbL, bR, hbR, w, hw⟩ := hfA
    have hv_mem : v ∈ w.support := by
      by_contra hnv
      refine hnA ⟨bL, hbL, bR, hbR, w, fun z hz ↦ ?_⟩
      have hne : z ≠ v := fun h ↦ hnv (h ▸ hz)
      simpa [flipSite_of_ne ω hne] using hw z hz
    have hchoose_end : ∃ b : boxSet R,
        K ≤ hexNorm ((φ b).1 - p_v) ∧
        ∃ wb : (boxGraph R).Walk v b, ∀ z ∈ wb.support, flipSite ω v z = true := by
      have hx := (boxCoord R v).1.2
      rcases le_or_gt (R / 2) (boxCoord R v).1.1 with hge | hlt
      · have hdist_L : K ≤ hexNorm ((φ bL).1 - p_v) := by
          have hbLx := mem_boxLeft_iff.mp hbL
          by_contra hlt_k
          dsimp only [p_v, φ] at hlt_k
          simp only [boxGraphIsoRhombus_apply_val, hbLx, Nat.cast_zero] at hlt_k
          have hle := (hexNorm_le_iff
            (p := (((R - 1 : ℕ) : ℤ) - 0, ((boxCoord R bL).2.1 : ℤ)) -
              (((R - 1 : ℕ) : ℤ) - ((boxCoord R v).1.1 : ℤ), ((boxCoord R v).2.1 : ℤ)))
            (n := hexNorm ((((R - 1 : ℕ) : ℤ) - 0, ((boxCoord R bL).2.1 : ℤ)) -
              (((R - 1 : ℕ) : ℤ) - ((boxCoord R v).1.1 : ℤ), ((boxCoord R v).2.1 : ℤ))))).mp
            le_rfl
          simp only [Prod.fst_sub, Prod.snd_sub] at hle
          omega
        have hlen : 0 < w.support.length :=
          List.length_pos_iff.mpr (SimpleGraph.Walk.support_ne_nil w)
        have hL0 : w.support[0]'hlen = bL := walk_support_zero w
        obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hv_mem
        obtain ⟨w1, hw1⟩ := exists_subwalk_of_support w (Nat.zero_le k) hk
        refine ⟨bL, hdist_L, w1.reverse.copy hvk hL0, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
        obtain ⟨i, _, _, hil, rfl⟩ := hw1 z hz; exact hw _ (List.getElem_mem hil)
      · have hdist_R : K ≤ hexNorm ((φ bR).1 - p_v) := by
          have hbRx := mem_boxRight_iff.mp hbR
          by_contra hlt_k
          dsimp only [p_v, φ] at hlt_k
          simp only [boxGraphIsoRhombus_apply_val, hbRx] at hlt_k
          have hle := (hexNorm_le_iff
            (p := (((R - 1 : ℕ) : ℤ) - ((R - 1 : ℕ) : ℤ), ((boxCoord R bR).2.1 : ℤ)) -
              (((R - 1 : ℕ) : ℤ) - ((boxCoord R v).1.1 : ℤ), ((boxCoord R v).2.1 : ℤ)))
            (n := hexNorm ((((R - 1 : ℕ) : ℤ) - ((R - 1 : ℕ) : ℤ), ((boxCoord R bR).2.1 : ℤ)) -
              (((R - 1 : ℕ) : ℤ) - ((boxCoord R v).1.1 : ℤ), ((boxCoord R v).2.1 : ℤ))))).mp
            le_rfl
          simp only [Prod.fst_sub, Prod.snd_sub] at hle
          omega
        have hlen : 0 < w.support.length :=
          List.length_pos_iff.mpr (SimpleGraph.Walk.support_ne_nil w)
        have hLlast : w.support[w.support.length - 1]'(by omega) = bR := by
          rw [← List.getLast_eq_getElem (SimpleGraph.Walk.support_ne_nil w)]
          exact SimpleGraph.Walk.getLast_support w
        obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hv_mem
        obtain ⟨w2, hw2⟩ := exists_subwalk_of_support w (show k ≤ w.support.length - 1 by omega)
          (by omega)
        refine ⟨bR, hdist_R, w2.copy hvk hLlast, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_copy] at hz
        obtain ⟨i, _, _, hil, rfl⟩ := hw2 z hz; exact hw _ (List.getElem_mem hil)
    obtain ⟨b, hb_norm, wb, hwb⟩ := hchoose_end
    let wb_rh := boxWalkToRhombus hR1 wb
    have hwb_rh : ∀ q ∈ wb_rh.support,
        q ∈ hexRhombus (R - 1) ∧ extendBoxConfig hR1 (flipSite ω v) q = true := by
      intro q hq
      obtain ⟨z, hz, rfl⟩ := (mem_boxWalkToRhombus_support hR1 wb).mp hq
      refine ⟨Finset.mem_coe.mp (φ z).2, ?_⟩
      simpa [extendBoxConfig_of_mem hR1 (flipSite ω v) (Finset.mem_coe.mp (φ z).2)] using hwb z hz
    obtain ⟨j, hj_lt, hj_pos, hfj_lo, hj_min, _, _⟩ :=
      first_hit_walk wb_rh (fun q ↦ (hexNorm (q - p_v) : ℤ)) (K : ℤ)
        (by rw [sub_self]; change (hexNorm (0, 0) : ℤ) < _; rw [hexNorm_zero]; omega)
        (by exact_mod_cast hb_norm)
    have hj_eq : hexNorm (wb_rh.support[j]'hj_lt - p_v) = K := by
      have hprev := hj_min (j - 1) (by omega) (by omega)
      have hadj : SimpleGraph.triangularLatticeGraph.Adj
          (wb_rh.support[j - 1]'(by omega)) (wb_rh.support[j]'hj_lt) := by
        simpa only [Nat.sub_add_cancel hj_pos] using walk_support_adj wb_rh (j - 1) (by omega)
      have hstep := hexNorm_sub_le_succ_of_adj p_v hadj
      omega
    have hlen_rh : 0 < wb_rh.support.length :=
      List.length_pos_iff.mpr (SimpleGraph.Walk.support_ne_nil wb_rh)
    have h0_rh : wb_rh.support[0]'hlen_rh = p_v := walk_support_zero wb_rh
    let S₀ := (Finset.range (j + 1)).filter fun i ↦
      if hi : i < wb_rh.support.length then wb_rh.support[i]'hi = p_v else False
    have h0_S₀ : 0 ∈ S₀ := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ j), by simp only [hlen_rh, ↓reduceDIte, h0_rh]⟩
    let i₀ := S₀.max' ⟨0, h0_S₀⟩
    have hi₀_S₀ : i₀ ∈ S₀ := Finset.max'_mem S₀ ⟨0, h0_S₀⟩
    have hi₀_le_j : i₀ ≤ j := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi₀_S₀).1; omega
    have hi₀_lt : i₀ < wb_rh.support.length := by omega
    have hqi₀ : wb_rh.support[i₀]'hi₀_lt = p_v := by
      have h := (Finset.mem_filter.mp hi₀_S₀).2; simpa only [hi₀_lt, ↓reduceDIte] using h
    have hK2 : 2 ≤ K := by dsimp only [K]; omega
    have hi₀_lt_j : i₀ < j := by
      by_contra hge
      have hij_eq : i₀ = j := by omega
      have hnorm0 : hexNorm (wb_rh.support[j]'hj_lt - p_v) = 0 := by
        have h := hqi₀; simp only [hij_eq] at h
        rw [h, sub_self]; change hexNorm (0, 0) = 0; exact hexNorm_zero
      omega
    have hi₀_max : ∀ i, i₀ < i → i ≤ j → ∀ hi : i < wb_rh.support.length,
        wb_rh.support[i]'hi ≠ p_v := by
      intro i hi1 hi2 hil heq
      have hiS : i ∈ S₀ := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by simp only [hil, ↓reduceDIte, heq]⟩
      have := Finset.le_max' S₀ i hiS; omega
    obtain ⟨w'', hw''⟩ := exists_subwalk_of_support wb_rh (show i₀ + 1 ≤ j by omega) hj_lt
    have hadj_start : SimpleGraph.triangularLatticeGraph.Adj
        p_v (wb_rh.support[i₀ + 1]'(by omega)) := by
      have h := walk_support_adj wb_rh i₀ (by omega)
      simpa only [hqi₀] using h
    have hstart_ball : wb_rh.support[i₀ + 1]'(by omega) ∈ hexBall p_v 1 := by
      rw [mem_hexBall_iff]
      have hstep := hexNorm_sub_le_succ_of_adj p_v hadj_start
      have h0n : hexNorm (p_v - p_v) = 0 := by
        rw [sub_self]; change hexNorm (0, 0) = 0; exact hexNorm_zero
      omega
    refine ⟨wb_rh.support[i₀ + 1]'(by omega), hstart_ball,
      wb_rh.support[j]'hj_lt, mem_hexSphere_iff.mpr hj_eq, w'', fun q hq ↦ ?_⟩
    obtain ⟨i, hi_lo, hi_hi, hil, rfl⟩ := hw'' q hq
    have hprop := hwb_rh _ (List.getElem_mem hil)
    refine ⟨Finset.mem_inter.mpr ⟨mem_hexBall_iff.mpr ?_, hprop.1⟩, ?_⟩
    · rcases eq_or_lt_of_le hi_hi with rfl | hlt
      · exact hj_eq.le
      · have := hj_min i hlt hil; omega
    · have hne_pv : wb_rh.support[i]'hil ≠ p_v := hi₀_max i (by omega) hi_hi hil
      let z := φ.symm ⟨wb_rh.support[i]'hil, Finset.mem_coe.mpr hprop.1⟩
      have hφz : (φ z).1 = wb_rh.support[i]'hil :=
        congrArg Subtype.val
          (φ.apply_symm_apply ⟨wb_rh.support[i]'hil, Finset.mem_coe.mpr hprop.1⟩)
      have hzv : z ≠ v := fun h ↦ hne_pv (by rw [← hφz, h])
      have hcol := hprop.2
      rw [extendBoxConfig_of_mem hR1 (flipSite ω v) hprop.1, flipSite_of_ne ω hzv] at hcol
      rw [extendBoxConfig_of_mem hR1 ω hprop.1]
      exact hcol
  have hEven_sq : Even (Fintype.card (boxSet R)) := by
    rw [fintypeCard_boxSet]; rcases hEven with ⟨m, hm⟩; exact ⟨2 * m ^ 2, by rw [hm]; ring⟩
  have hCard_sq : 2 ≤ Fintype.card (boxSet R) := by rw [fintypeCard_boxSet]; nlinarith
  have hstep1 : zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) v ≤
      2 * halfBernoulliProb (boxSet R) B := by
    rw [zeroPivotalInfluence_def]
    calc kOutOfEProb (boxSet R) (R ^ 2 / 2) {ω | IsZeroPivotal (horizCrossingEvent R) ω v}
        ≤ kOutOfEProb (boxSet R) (R ^ 2 / 2) B := kOutOfEProb_mono _ hpiv_sub
      _ = kOutOfEProb (boxSet R) (Fintype.card (boxSet R) / 2) B := by rw [fintypeCard_boxSet]
      _ ≤ 2 * halfBernoulliProb (boxSet R) B :=
          kOutOfEProb_half_le_two_mul_bernoulli hEven_sq hCard_sq hB_upper
  have hstep2 : halfBernoulliProb (boxSet R) B ≤ critProb (hexArmEvent p_v 1 K true) := by
    rw [halfBernoulliProb_eq_critProb_restrictBoxConfig hR1 B]
    refine critProb_mono fun σ hσ ↦ ?_
    obtain ⟨u, hu, z, hz, w, hw⟩ := hσ
    refine ⟨u, hu, z, hz, w, fun p hp ↦ ⟨(Finset.mem_inter.mp (hw p hp).1).1, ?_⟩⟩
    have hpR : p ∈ hexRhombus (R - 1) := (Finset.mem_inter.mp (hw p hp).1).2
    have hcol := (hw p hp).2
    rwa [extendBoxConfig_restrictBoxConfig_of_mem hR1 σ hpR] at hcol
  have hstep3 : critProb (hexArmEvent p_v 1 K true) ≤
      oneArmConst * ((R : ℝ) / 2 - 1) ^ (-oneArmExp) := by
    have hK_eq : (K : ℝ) = (R : ℝ) / 2 := by
      rcases hEven with ⟨m, hm⟩
      have hK_nat : K = m := by dsimp only [K]; omega
      rw [hK_nat, hm]; push_cast; ring
    have hR2_le : (R : ℝ) / 2 - 1 ≤ (K : ℝ) := by linarith
    have hR2_pos : 0 < (R : ℝ) / 2 - 1 := by
      have : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      linarith
    have hpow : (K : ℝ) ^ (-oneArmExp) ≤ ((R : ℝ) / 2 - 1) ^ (-oneArmExp) :=
      Real.rpow_le_rpow_of_nonpos hR2_pos hR2_le (neg_nonpos.mpr oneArmExp_pos.le)
    calc critProb (hexArmEvent p_v 1 K true)
        ≤ oneArmConst * (K : ℝ) ^ (-oneArmExp) := critProb_hexArmEvent_one_le p_v hK1
      _ ≤ oneArmConst * ((R : ℝ) / 2 - 1) ^ (-oneArmExp) :=
          mul_le_mul_of_nonneg_left hpow oneArmConst_pos.le
  calc zeroPivotalInfluence (R ^ 2 / 2) (horizCrossingEvent R) v
      ≤ 2 * halfBernoulliProb (boxSet R) B := hstep1
    _ ≤ 2 * critProb (hexArmEvent p_v 1 K true) := by linarith
    _ ≤ 2 * (oneArmConst * ((R : ℝ) / 2 - 1) ^ (-oneArmExp)) := by linarith
    _ = 2 * oneArmConst * ((R : ℝ) / 2 - 1) ^ (-oneArmExp) := by ring

end PercolationIngredientsAndKKL

end Papers.arxiv_2210_16100
