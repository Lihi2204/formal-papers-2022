module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: V. Manuilov,
"Inverse semigroups of metrics on doubles related to certain subsets",
arXiv:2212.01863 (v1), https://arxiv.org/abs/2212.01863. Original paper
copyright (c) 2022 V. Manuilov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2212_01863.DoubleMetric

import Mathlib.Tactic

/-!
# Subset Double Metrics, Hausdorff Distance Equivalence, and $|M([0, \infty))| \ge \mathfrak{c}$

Formalization of subset double metrics $\rho_A$, finite Hausdorff distance equivalence,
zero-product and active-domain/unboundedness criteria on $M(X)$, and Lemma `\label{mnogo}`
from V. Manuilov, *Inverse semigroups of metrics on doubles related to certain subsets*
(`arXiv:2212.01863v1`).

## Main declarations

- `Papers.arxiv_2212_01863.subsetCross`,
  `Papers.arxiv_2212_01863.subsetDoubleMetric`,
  `Papers.arxiv_2212_01863.subsetDoubleMetricClass`: the compatible double metric $\rho_A$
  associated with a nonempty subset $A \subseteq X$ and its class $[\rho_A] \in M(X)$.
- `Papers.arxiv_2212_01863.subsetDoubleMetric_inv`,
  `Papers.arxiv_2212_01863.subsetDoubleMetric_comp_self_coarseEquiv`,
  `Papers.arxiv_2212_01863.subsetDoubleMetricClass_mem_idempotents`,
  `Papers.arxiv_2212_01863.subsetDoubleMetricClass_univ_eq_one`,
  `Papers.arxiv_2212_01863.subsetDoubleMetricClass_singleton_eq_zero`: self-adjointness,
  idempotency, and identification of $[\rho_X] = 1$ and $[\rho_{\{x_0\}}] = 0$.
- `Papers.arxiv_2212_01863.subsetDoubleMetricClass_eq_iff_hausdorffEDist_lt_top`:
  $[\rho_A] = [\rho_B]$ if and only if $d_H(A, B) < \infty$.
- `Papers.arxiv_2212_01863.doubleMetricSemigroup_mul_eq_zero_iff`,
  `Papers.arxiv_2212_01863.subsetDoubleMetricClass_ne_zero_iff_unbounded`: zero-product
  criterion and characterization of $[\rho_A] \ne 0$ by unboundedness of $A$.
- `Papers.arxiv_2212_01863.card_doubleMetricSemigroup_nonneg_ge_continuum`: Lemma `\label{mnogo}`
  proving $|M([0, \infty))| \ge \mathfrak{c}$.

## Source correspondence

- `main.tex` Section 1 (`\label{rho}`, line 135;
  Lemma `\label{mnogo}`, lines 139–146) and Section 3–4 zero-product / active-domain
  characterizations.
-/

@[expose] public section

open Papers.arxiv_2212_01863

section SubsetMetrics

variable {X : Type*} [MetricSpace X]

/-- Cross-distance for the subset double metric $\rho_A$ associated with a nonempty subset
$A \subseteq X$: $\rho_A(x, y') = \inf_{a \in A} [d_X(x, a) + 1 + d_X(a, y)]$. -/
noncomputable def Papers.arxiv_2212_01863.subsetCross (A : Set X) (x y : X) : ℝ :=
  sInf (Set.range fun a : A ↦ dist x a + 1 + dist (a : X) y)

private lemma subsetCross_bddBelow (A : Set X) (x y : X) :
    BddBelow (Set.range fun a : A ↦ dist x a + 1 + dist (a : X) y) :=
  ⟨1, by
    rintro _ ⟨a, rfl⟩
    linarith [dist_nonneg (x := x) (y := (a : X)), dist_nonneg (x := (a : X)) (y := y)]⟩

/-- Compatible double metric $\rho_A$ associated with a nonempty subset $A \subseteq X$, given by
$\rho_A(x, y') = \inf_{a \in A} [d_X(x, a) + 1 + d_X(a, y)]$. -/
noncomputable def Papers.arxiv_2212_01863.subsetDoubleMetric
    (A : Set X) (hA : A.Nonempty) : CompatibleDoubleMetric X :=
  let _ : Nonempty A := hA.to_subtype
  CompatibleDoubleMetric.ofCross (subsetCross A)
    (fun x y ↦ by
      have h1 : 1 ≤ subsetCross A x y :=
        le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ by
          rw [← ha]
          linarith [dist_nonneg (x := x) (y := (a : X)), dist_nonneg (x := (a : X)) (y := y)]
      linarith)
    (fun x z y ↦ by
      have hle' : subsetCross A x y - dist x z ≤ subsetCross A z y := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨a, rfl⟩
        have hcs := csInf_le (subsetCross_bddBelow A x y) ⟨a, rfl⟩
        dsimp only at hcs
        have htri := dist_triangle x z (a : X)
        change subsetCross A x y - dist x z ≤ dist z (a : X) + 1 + dist (a : X) y
        change subsetCross A x y ≤ dist x (a : X) + 1 + dist (a : X) y at hcs
        linarith
      linarith)
    (fun x z y ↦ by
      have hle' : subsetCross A x y - dist z y ≤ subsetCross A x z := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨a, rfl⟩
        have hcs := csInf_le (subsetCross_bddBelow A x y) ⟨a, rfl⟩
        dsimp only at hcs
        have htri := dist_triangle (a : X) z y
        change subsetCross A x y - dist z y ≤ dist x (a : X) + 1 + dist (a : X) z
        change subsetCross A x y ≤ dist x (a : X) + 1 + dist (a : X) y at hcs
        linarith
      linarith)
    (fun x y z ↦ by
      have h1 : ∀ a b : A,
          dist x y ≤ (dist x a + 1 + dist (a : X) z) + (dist y b + 1 + dist (b : X) z) :=
        fun a b ↦ by
          have hxz := dist_triangle x (a : X) z
          have hzy := dist_triangle z (b : X) y
          have hxy := dist_triangle x z y
          rw [dist_comm y (b : X), dist_comm z (b : X)] at *
          linarith [dist_nonneg (x := x) (y := (a : X)), dist_nonneg (x := y) (y := (b : X))]
      have h2 : ∀ a : A, dist x y - (dist x a + 1 + dist (a : X) z) ≤ subsetCross A y z :=
        fun a ↦ le_csInf (Set.range_nonempty _) fun _ ⟨b, hb⟩ ↦ by rw [← hb]; linarith [h1 a b]
      have h3 : dist x y - subsetCross A y z ≤ subsetCross A x z :=
        le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ by rw [← ha]; linarith [h2 a]
      linarith)
    (fun z x y ↦ by
      have h1 : ∀ a b : A,
          dist x y ≤ (dist z a + 1 + dist (a : X) x) + (dist z b + 1 + dist (b : X) y) :=
        fun a b ↦ by
          have hzx := dist_triangle z (a : X) x
          have hzy := dist_triangle z (b : X) y
          have hxy := dist_triangle x z y
          rw [dist_comm x z] at hxy
          linarith
      have h2 : ∀ a : A, dist x y - (dist z a + 1 + dist (a : X) x) ≤ subsetCross A z y :=
        fun a ↦ le_csInf (Set.range_nonempty _) fun _ ⟨b, hb⟩ ↦ by rw [← hb]; linarith [h1 a b]
      have h3 : dist x y - subsetCross A z y ≤ subsetCross A z x :=
        le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ by rw [← ha]; linarith [h2 a]
      linarith)

/-- Cross-distance formula for `subsetDoubleMetric A hA`. -/
@[simp]
theorem Papers.arxiv_2212_01863.cross_subsetDoubleMetric
    (A : Set X) (hA : A.Nonempty) (x y : X) :
    (subsetDoubleMetric A hA).cross x y =
      sInf (Set.range fun a : A ↦ dist x a + 1 + dist (a : X) y) := rfl

/-- Diagonal cross-distance of $\rho_A$ equals $2 \cdot d(x, A) + 1$. -/
theorem Papers.arxiv_2212_01863.cross_subsetDoubleMetric_self
    (A : Set X) (hA : A.Nonempty) (x : X) :
    (subsetDoubleMetric A hA).cross x x = 2 * Metric.infDist x A + 1 := by
  let _ : Nonempty A := hA.to_subtype
  rw [cross_subsetDoubleMetric, Metric.infDist_eq_iInf]
  have hbdd : BddBelow (Set.range fun a : A ↦ dist x (a : X)) :=
    ⟨0, by rintro _ ⟨a, rfl⟩; exact dist_nonneg⟩
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨a, ha⟩ := exists_lt_of_ciInf_lt
      (lt_add_of_pos_right (⨅ a : A, dist x (a : X)) (half_pos hε))
    have hcs := csInf_le (subsetCross_bddBelow A x x) ⟨a, rfl⟩
    dsimp only at hcs
    rw [dist_comm (a : X) x] at hcs
    linarith
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨a, rfl⟩
    have hle : (⨅ b : A, dist x (b : X)) ≤ dist x (a : X) := ciInf_le hbdd a
    dsimp only
    rw [dist_comm (a : X) x]
    linarith

/-- Every subset metric $\rho_A$ is self-adjoint: $\rho_A^* = \rho_A$. -/
@[simp]
theorem Papers.arxiv_2212_01863.subsetDoubleMetric_inv
    (A : Set X) (hA : A.Nonempty) : (subsetDoubleMetric A hA).inv = subsetDoubleMetric A hA := by
  apply CompatibleDoubleMetric.ext; intro x y
  rw [CompatibleDoubleMetric.cross_inv, cross_subsetDoubleMetric, cross_subsetDoubleMetric]
  congr 1; ext t; constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, by dsimp only; rw [dist_comm y (a : X), dist_comm (a : X) x]; ring⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, by dsimp only; rw [dist_comm x (a : X), dist_comm (a : X) y]; ring⟩

/-- Every subset metric $\rho_A$ is idempotent up to `DoubleCoarseEquiv`:
$\rho_A(x, y') \le (\rho_A \circ \rho_A)(x, y') \le \rho_A(x, y') + 2$. -/
theorem Papers.arxiv_2212_01863.subsetDoubleMetric_comp_self_coarseEquiv
    (A : Set X) (hA : A.Nonempty) [Nonempty X] :
    DoubleCoarseEquiv ((subsetDoubleMetric A hA).comp (subsetDoubleMetric A hA))
      (subsetDoubleMetric A hA) := by
  let _ : Nonempty A := hA.to_subtype
  rw [doubleCoarseEquiv_iff_cross]
  refine ⟨fun t ↦ t + 2, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [cross_subsetDoubleMetric] at *
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (csInf_lt_iff
      (subsetCross_bddBelow A x y) (Set.range_nonempty _)).mp (lt_add_of_pos_right _ hε)
    have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow
      (subsetDoubleMetric A hA) (subsetDoubleMetric A hA) x y) ⟨(a : X), rfl⟩
    rw [CompatibleDoubleMetric.cross_comp]; dsimp only at hcs ha
    have h1 : (subsetDoubleMetric A hA).cross x (a : X) ≤ dist x (a : X) + 1 := by
      have := csInf_le (subsetCross_bddBelow A x (a : X)) ⟨a, rfl⟩
      simpa [cross_subsetDoubleMetric, dist_self] using this
    have h2 : (subsetDoubleMetric A hA).cross (a : X) y ≤ 1 + dist (a : X) y := by
      have := csInf_le (subsetCross_bddBelow A (a : X) y) ⟨a, rfl⟩
      simpa [cross_subsetDoubleMetric, dist_self] using this
    linarith
  · have hle : (subsetDoubleMetric A hA).cross x y ≤
        ((subsetDoubleMetric A hA).comp (subsetDoubleMetric A hA)).cross x y := by
      rw [CompatibleDoubleMetric.cross_comp]
      refine le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ ?_
      rw [← hu]
      have h1 : (subsetDoubleMetric A hA).cross x y -
          (1 + (subsetDoubleMetric A hA).cross u y) ≤
          (subsetDoubleMetric A hA).cross x u := by
        rw [cross_subsetDoubleMetric]
        refine le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ ?_
        rw [← ha]
        have hxy := (subsetDoubleMetric A hA).cross_le_dist_add_cross x u y
        have hda := dist_triangle x (a : X) u
        have huy : 1 ≤ (subsetDoubleMetric A hA).cross u y := by
          rw [cross_subsetDoubleMetric]
          exact le_csInf (Set.range_nonempty _) fun _ ⟨b, hb⟩ ↦ by
            rw [← hb]; linarith [dist_nonneg (x := u) (y := (b : X)),
              dist_nonneg (x := (b : X)) (y := y)]
        dsimp only; rw [cross_subsetDoubleMetric] at hxy
        change _ ≤ dist x (a : X) + 1 + dist (a : X) u
        linarith [dist_nonneg (x := x) (y := (a : X)), dist_nonneg (x := (a : X)) (y := u)]
      linarith
    linarith

/-- Class of a subset metric $\rho_A$ in the inverse semigroup `DoubleMetricSemigroup X`. -/
noncomputable def Papers.arxiv_2212_01863.subsetDoubleMetricClass
    (A : Set X) (hA : A.Nonempty) : DoubleMetricSemigroup X :=
  Quotient.mk (doubleCoarseSetoid X) (subsetDoubleMetric A hA)

/-- Definitional formula for `subsetDoubleMetricClass A hA`. -/
theorem Papers.arxiv_2212_01863.subsetDoubleMetricClass_def
    (A : Set X) (hA : A.Nonempty) :
    subsetDoubleMetricClass A hA = Quotient.mk (doubleCoarseSetoid X) (subsetDoubleMetric A hA) :=
  rfl

/-- Every subset metric class $[\rho_A]$ is a self-adjoint idempotent in
`DoubleMetricSemigroup X`. -/
@[simp]
theorem Papers.arxiv_2212_01863.subsetDoubleMetricClass_star
    (A : Set X) (hA : A.Nonempty) :
    star (subsetDoubleMetricClass A hA) = subsetDoubleMetricClass A hA := by
  rw [subsetDoubleMetricClass_def, doubleMetricSemigroup_star_mk, subsetDoubleMetric_inv]

/-- The subset metric of `Set.univ` equals `idDoubleMetric X`. -/
theorem Papers.arxiv_2212_01863.subsetDoubleMetric_univ [Nonempty X] :
    subsetDoubleMetric (Set.univ : Set X) Set.univ_nonempty = idDoubleMetric X := by
  apply CompatibleDoubleMetric.ext; intro x y
  rw [cross_subsetDoubleMetric, cross_idDoubleMetric]
  apply le_antisymm
  · have hcs := csInf_le (subsetCross_bddBelow Set.univ x y) ⟨⟨x, Set.mem_univ x⟩, rfl⟩
    dsimp only at hcs; rw [dist_self, zero_add] at hcs
    change sInf (Set.range fun a : (Set.univ : Set X) ↦ dist x a + 1 + dist (a : X) y) ≤
      dist x y + 1
    linarith
  · refine le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ ?_
    rw [← ha]; dsimp only; linarith [dist_triangle x (a : X) y]

/-- The subset metric of a singleton `{x₀}` equals `ptDoubleMetric x₀`. -/
theorem Papers.arxiv_2212_01863.subsetDoubleMetric_singleton (x₀ : X) :
    subsetDoubleMetric {x₀} (Set.singleton_nonempty x₀) = ptDoubleMetric x₀ := by
  apply CompatibleDoubleMetric.ext; intro x y
  rw [cross_subsetDoubleMetric, cross_ptDoubleMetric]
  have hrange : (Set.range fun a : ({x₀} : Set X) ↦ dist x a + 1 + dist (a : X) y) =
      {dist x x₀ + 1 + dist x₀ y} := by
    ext t; constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩; have ha' := Set.mem_singleton_iff.mp ha; subst ha'; rfl
    · intro ht; rw [Set.mem_singleton_iff.mp ht]; exact ⟨⟨x₀, Set.mem_singleton x₀⟩, rfl⟩
  rw [hrange, csInf_singleton]

/-- Two nonempty subsets $A, B \subseteq X$ yield the same element in $M(X)$ if and only if they
have finite Hausdorff distance ($d_H(A, B) < \infty$). -/
theorem Papers.arxiv_2212_01863.subsetDoubleMetricClass_eq_iff_hausdorffEDist_lt_top
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    subsetDoubleMetricClass A hA = subsetDoubleMetricClass B hB ↔
      Metric.hausdorffEDist A B < ⊤ := by
  rw [subsetDoubleMetricClass_def, subsetDoubleMetricClass_def, Quotient.eq]
  change DoubleCoarseEquiv (subsetDoubleMetric A hA) (subsetDoubleMetric B hB) ↔ _
  rw [doubleCoarseEquiv_iff_cross]
  constructor
  · rintro ⟨φ, _, hbd⟩
    let C : ℝ := max 0 (φ 1)
    have hC0 : 0 ≤ C := le_max_left _ _
    have hA_to_B : ∀ a ∈ A, Metric.infEDist a B ≤ ENNReal.ofReal C := fun a ha ↦ by
      have h1 := (hbd a a).2
      rw [cross_subsetDoubleMetric_self A hA a, cross_subsetDoubleMetric_self B hB a,
        Metric.infDist_zero_of_mem ha, mul_zero, zero_add] at h1
      have hinf : Metric.infDist a B ≤ C :=
        (by linarith [Metric.infDist_nonneg (x := a) (s := B)] :
          Metric.infDist a B ≤ φ 1).trans (le_max_right _ _)
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε' : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
      have hlt_inf : Metric.infDist a B < C + (ε : ℝ) := by linarith
      obtain ⟨b, hbB, hb⟩ := (Metric.infDist_lt_iff hB).mp hlt_inf
      calc Metric.infEDist a B
          ≤ edist a b := Metric.infEDist_le_edist_of_mem hbB
        _ = ENNReal.ofReal (dist a b) := edist_dist a b
        _ ≤ ENNReal.ofReal (C + ε) := ENNReal.ofReal_le_ofReal hb.le
        _ ≤ ENNReal.ofReal C + (ε : ENNReal) := by
              rw [ENNReal.ofReal_add hC0 hε'.le, ENNReal.ofReal_coe_nnreal]
    have hB_to_A : ∀ b ∈ B, Metric.infEDist b A ≤ ENNReal.ofReal C := fun b hb ↦ by
      have h1 := (hbd b b).1
      rw [cross_subsetDoubleMetric_self B hB b, cross_subsetDoubleMetric_self A hA b,
        Metric.infDist_zero_of_mem hb, mul_zero, zero_add] at h1
      have hinf : Metric.infDist b A ≤ C :=
        (by linarith [Metric.infDist_nonneg (x := b) (s := A)] :
          Metric.infDist b A ≤ φ 1).trans (le_max_right _ _)
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε' : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
      have hlt_inf : Metric.infDist b A < C + (ε : ℝ) := by linarith
      obtain ⟨a, haA, ha⟩ := (Metric.infDist_lt_iff hA).mp hlt_inf
      calc Metric.infEDist b A
          ≤ edist b a := Metric.infEDist_le_edist_of_mem haA
        _ = ENNReal.ofReal (dist b a) := edist_dist b a
        _ ≤ ENNReal.ofReal (C + ε) := ENNReal.ofReal_le_ofReal ha.le
        _ ≤ ENNReal.ofReal C + (ε : ENNReal) := by
              rw [ENNReal.ofReal_add hC0 hε'.le, ENNReal.ofReal_coe_nnreal]
    exact (Metric.hausdorffEDist_le_of_infEDist hA_to_B hB_to_A).trans_lt ENNReal.ofReal_lt_top
  · intro hfin
    obtain ⟨C, hC0, hC⟩ : ∃ C ≥ 0, (∀ a ∈ A, Metric.infDist a B ≤ C) ∧
        (∀ b ∈ B, Metric.infDist b A ≤ C) := by
      have hne : Metric.hausdorffEDist A B ≠ ⊤ := hfin.ne
      refine ⟨Metric.hausdorffDist A B + 1,
        by linarith [Metric.hausdorffDist_nonneg (s := A) (t := B)], ?_, ?_⟩
      · intro a ha; linarith [Metric.infDist_le_hausdorffDist_of_mem ha hne]
      · intro b hb
        have hne' : Metric.hausdorffEDist B A ≠ ⊤ := by rwa [Metric.hausdorffEDist_comm]
        have hhd : Metric.hausdorffDist B A = Metric.hausdorffDist A B := Metric.hausdorffDist_comm
        linarith [Metric.infDist_le_hausdorffDist_of_mem hb hne']
    refine ⟨fun t ↦ t + 2 * C + 2, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩
    · let _ : Nonempty B := hB.to_subtype
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      rw [cross_subsetDoubleMetric, cross_subsetDoubleMetric]
      obtain ⟨_, ⟨b, rfl⟩, hb⟩ := (csInf_lt_iff (subsetCross_bddBelow B x y)
        (Set.range_nonempty _)).mp (lt_add_of_pos_right _ (by positivity : 0 < ε / 3))
      have hbA : Metric.infDist (b : X) A < C + ε / 3 := by linarith [hC.2 b b.prop]
      obtain ⟨a, haA, ha⟩ := (Metric.infDist_lt_iff hA).mp hbA
      have hcs := csInf_le (subsetCross_bddBelow A x y) ⟨⟨a, haA⟩, rfl⟩
      dsimp only at hcs hb
      have h1 := dist_triangle x (b : X) a
      have h2 := dist_triangle a (b : X) y
      rw [dist_comm a (b : X)] at h2
      change sInf (Set.range fun a : A ↦ dist x a + 1 + dist (a : X) y) <
        sInf (Set.range fun b : B ↦ dist x b + 1 + dist (b : X) y) + 2 * C + 2 + ε
      linarith
    · let _ : Nonempty A := hA.to_subtype
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      rw [cross_subsetDoubleMetric, cross_subsetDoubleMetric]
      obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (csInf_lt_iff (subsetCross_bddBelow A x y)
        (Set.range_nonempty _)).mp (lt_add_of_pos_right _ (by positivity : 0 < ε / 3))
      have haB : Metric.infDist (a : X) B < C + ε / 3 := by linarith [hC.1 a a.prop]
      obtain ⟨b, hbB, hb⟩ := (Metric.infDist_lt_iff hB).mp haB
      have hcs := csInf_le (subsetCross_bddBelow B x y) ⟨⟨b, hbB⟩, rfl⟩
      dsimp only at hcs ha
      have h1 := dist_triangle x (a : X) b
      have h2 := dist_triangle b (a : X) y
      rw [dist_comm b (a : X)] at h2
      change sInf (Set.range fun b : B ↦ dist x b + 1 + dist (b : X) y) <
        sInf (Set.range fun a : A ↦ dist x a + 1 + dist (a : X) y) + 2 * C + 2 + ε
      linarith

section SubsetSemigroupLemmas

variable [Nonempty X]

/-- Every subset metric class $[\rho_A]$ belongs to `InverseSemigroup.idempotents`. -/
theorem Papers.arxiv_2212_01863.subsetDoubleMetricClass_mem_idempotents
    (A : Set X) (hA : A.Nonempty) :
    subsetDoubleMetricClass A hA ∈ InverseSemigroup.idempotents (DoubleMetricSemigroup X) := by
  rw [InverseSemigroup.mem_idempotents_iff, subsetDoubleMetricClass_def,
    doubleMetricSemigroup_mul_mk]
  exact Quotient.sound (subsetDoubleMetric_comp_self_coarseEquiv A hA)

/-- $[\rho_X] = 1$ in `DoubleMetricSemigroup X`. -/
theorem Papers.arxiv_2212_01863.subsetDoubleMetricClass_univ_eq_one :
    subsetDoubleMetricClass (Set.univ : Set X) Set.univ_nonempty = 1 := by
  rw [subsetDoubleMetricClass_def, subsetDoubleMetric_univ, doubleMetricSemigroup_one_eq]

/-- $[\rho_{\{x_0\}}] = 0$ in `DoubleMetricSemigroup X` for every $x_0 \in X$. -/
theorem Papers.arxiv_2212_01863.subsetDoubleMetricClass_singleton_eq_zero (x₀ : X) :
    subsetDoubleMetricClass {x₀} (Set.singleton_nonempty x₀) = 0 := by
  rw [subsetDoubleMetricClass_def, subsetDoubleMetric_singleton, ptDoubleMetric_mk_eq_zero]

/-- Zero-product criterion on `DoubleMetricSemigroup X`: $[\rho] \cdot [\sigma] = 0$ if and only if
for some (equivalently any) basepoint $x_0 \in X$, $\sigma(x, u') + \rho(u, y')$ is bounded below
by $d_X(x, x_0) + d_X(x_0, y)$ up to monotone control, i.e.,
$\rho \circ \sigma \sim_c \rho_{\{x_0\}}$. -/
theorem Papers.arxiv_2212_01863.doubleMetricSemigroup_mul_eq_zero_iff
    (ρ σ : CompatibleDoubleMetric X) (x₀ : X) :
    Quotient.mk (doubleCoarseSetoid X) ρ * Quotient.mk (doubleCoarseSetoid X) σ = 0 ↔
      ∃ φ : ℝ → ℝ, Monotone φ ∧
        ∀ x y u : X, dist x x₀ + dist x₀ y ≤ φ (σ.cross x u + ρ.cross u y) := by
  have hzero : (0 : DoubleMetricSemigroup X) =
      Quotient.mk (doubleCoarseSetoid X) (ptDoubleMetric x₀) :=
    (ptDoubleMetric_mk_eq_zero x₀).symm
  rw [doubleMetricSemigroup_mul_mk, hzero, Quotient.eq]
  change DoubleCoarseEquiv (ρ.comp σ) (ptDoubleMetric x₀) ↔ _
  rw [doubleCoarseEquiv_iff_cross]
  constructor
  · rintro ⟨φ, hφ, hbd⟩
    refine ⟨fun t ↦ φ (t + 1), fun _ _ hab ↦ hφ (by linarith), fun x y u ↦ ?_⟩
    have h1 := (hbd x y).2
    rw [cross_ptDoubleMetric, CompatibleDoubleMetric.cross_comp] at h1
    have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ σ x y) ⟨u, rfl⟩
    dsimp only at hcs
    have h2 : sInf (Set.range fun v : X ↦ σ.cross x v + 1 + ρ.cross v y) ≤
        σ.cross x u + ρ.cross u y + 1 := by linarith
    exact (by linarith : dist x x₀ + dist x₀ y ≤ dist x x₀ + 1 + dist x₀ y).trans
      (h1.trans (hφ h2))
  · rintro ⟨φ, hφ, hbd⟩
    refine ⟨fun t ↦ max (t + σ.cross x₀ x₀ + ρ.cross x₀ x₀ + 1) (φ t + 1),
      fun _ _ hab ↦ max_le_max (by linarith) (by linarith [hφ hab]), fun x y ↦ ⟨?_, ?_⟩⟩
    · rw [cross_ptDoubleMetric, CompatibleDoubleMetric.cross_comp]
      have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ σ x y) ⟨x₀, rfl⟩
      dsimp only at hcs
      have h1 := σ.cross_le_dist_add_cross x x₀ x₀
      have h2 := ρ.cross_le_cross_add_dist x₀ x₀ y
      exact (by linarith : sInf (Set.range fun u : X ↦ σ.cross x u + 1 + ρ.cross u y) ≤
        (dist x x₀ + 1 + dist x₀ y) + σ.cross x₀ x₀ + ρ.cross x₀ x₀ + 1).trans (le_max_left _ _)
    · rw [cross_ptDoubleMetric, CompatibleDoubleMetric.cross_comp]
      have hlt : sInf (Set.range fun u : X ↦ σ.cross x u + 1 + ρ.cross u y) <
          sInf (Set.range fun u : X ↦ σ.cross x u + 1 + ρ.cross u y) + 1 := by linarith
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
        (csInf_lt_iff (CompatibleDoubleMetric.comp_bddBelow ρ σ x y) (Set.range_nonempty _)).mp hlt
      have h_u := hbd x y u
      have hm := hφ (show σ.cross x u + ρ.cross u y ≤
        sInf (Set.range fun v : X ↦ σ.cross x v + 1 + ρ.cross v y) by linarith)
      exact (by linarith : dist x x₀ + 1 + dist x₀ y ≤
        φ (sInf (Set.range fun u : X ↦ σ.cross x u + 1 + ρ.cross u y)) + 1).trans
        (le_max_right _ _)

/-- A subset metric class $[\rho_A]$ is non-zero in $M(X)$ if and only if $A$ is unbounded
($\forall R, \exists a \in A, R < d_X(x_0, a)$ for a basepoint $x_0 \in X$). -/
theorem Papers.arxiv_2212_01863.subsetDoubleMetricClass_ne_zero_iff_unbounded
    {A : Set X} (hA : A.Nonempty) (x₀ : X) :
    subsetDoubleMetricClass A hA ≠ 0 ↔ ¬ Bornology.IsBounded A := by
  rw [← subsetDoubleMetricClass_singleton_eq_zero x₀,
    ne_eq, subsetDoubleMetricClass_eq_iff_hausdorffEDist_lt_top hA (Set.singleton_nonempty x₀),
    not_lt, top_le_iff]
  constructor
  · intro htop hbdd
    obtain ⟨r, hr⟩ := hbdd.subset_closedBall x₀
    have hfin : Metric.hausdorffEDist A {x₀} ≤ ENNReal.ofReal (max r 0) := by
      refine Metric.hausdorffEDist_le_of_infEDist ?_ ?_
      · intro a ha
        have hda : dist a x₀ ≤ max r 0 := (Metric.mem_closedBall.mp (hr ha)).trans (le_max_left _ _)
        exact (Metric.infEDist_le_edist_of_mem (Set.mem_singleton x₀)).trans
          (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hda)
      · intro b hb
        rw [Set.mem_singleton_iff.mp hb]
        obtain ⟨a, ha⟩ := hA
        have hda : dist x₀ a ≤ max r 0 :=
          (Metric.mem_closedBall'.mp (hr ha)).trans (le_max_left _ _)
        exact (Metric.infEDist_le_edist_of_mem ha).trans
          (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hda)
    rw [htop] at hfin
    exact ENNReal.ofReal_ne_top (le_antisymm hfin le_top).symm
  · intro hunbdd
    by_contra hne
    have hlt : Metric.hausdorffEDist A {x₀} < ⊤ := lt_top_iff_ne_top.mpr hne
    apply hunbdd
    rw [Metric.isBounded_iff_subset_closedBall x₀]
    refine ⟨Metric.hausdorffDist A {x₀} + 1, fun a ha ↦ Metric.mem_closedBall.mpr ?_⟩
    have h1 := Metric.infDist_le_hausdorffDist_of_mem ha hne
    have h2 : Metric.infDist a {x₀} = dist a x₀ := Metric.infDist_singleton
    linarith

end SubsetSemigroupLemmas

end SubsetMetrics

section ContinuumCardinality

/-- Lemma `\label{mnogo}` of `arXiv:2212.01863`: the cardinality of $M([0, \infty))$ is at least
the continuum $\mathfrak{c}$. -/
theorem Papers.arxiv_2212_01863.card_doubleMetricSemigroup_nonneg_ge_continuum :
    Cardinal.continuum ≤ Cardinal.mk (DoubleMetricSemigroup (Set.Ici (0 : ℝ))) := by
  let pt : Set.Ioo (0 : ℝ) 1 → ℕ → ℝ :=
    fun α n ↦ (4 : ℝ) ^ n + (⌊(α : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) * (2 : ℝ) ^ n
  have hpt_nonneg : ∀ (α : Set.Ioo (0 : ℝ) 1) (n : ℕ), 0 ≤ pt α n := fun α n ↦ by
    dsimp [pt]; positivity
  have hpt_bounds : ∀ (α : Set.Ioo (0 : ℝ) 1) (n : ℕ),
      (4 : ℝ) ^ n ≤ pt α n ∧ pt α n < 2 * (4 : ℝ) ^ n := by
    intro α n; dsimp [pt]
    have hfl_nonneg : (0 : ℝ) ≤ (⌊(α : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) := Nat.cast_nonneg _
    have hfl_lt : (⌊(α : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) < (2 : ℝ) ^ n := by
      have hle : (⌊(α : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ (α : ℝ) * (2 : ℝ) ^ n :=
        Nat.floor_le (mul_nonneg α.prop.1.le (by positivity))
      have hlt : (α : ℝ) * (2 : ℝ) ^ n < 1 * (2 : ℝ) ^ n :=
        mul_lt_mul_of_pos_right α.prop.2 (by positivity)
      linarith
    have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    refine ⟨by linarith [mul_nonneg hfl_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity)], ?_⟩
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  let S : Set.Ioo (0 : ℝ) 1 → Set (Set.Ici (0 : ℝ)) :=
    fun α ↦ Set.range fun n : ℕ ↦ ⟨pt α n, hpt_nonneg α n⟩
  have hS_ne : ∀ α : Set.Ioo (0 : ℝ) 1, (S α).Nonempty :=
    fun α ↦ ⟨⟨pt α 0, hpt_nonneg α 0⟩, ⟨0, rfl⟩⟩
  let F : Set.Ioo (0 : ℝ) 1 → DoubleMetricSemigroup (Set.Ici (0 : ℝ)) :=
    fun α ↦ subsetDoubleMetricClass (S α) (hS_ne α)
  have hF_inj : Function.Injective F := by
    intro α β heq
    have hfin := (subsetDoubleMetricClass_eq_iff_hausdorffEDist_lt_top (hS_ne α) (hS_ne β)).mp heq
    by_contra hne
    wlog hlt : (α : ℝ) < (β : ℝ) generalizing α β
    · have hne' : β ≠ α := Ne.symm hne
      have hlt' : (β : ℝ) < (α : ℝ) := lt_of_le_of_ne (not_lt.mp hlt) (Subtype.coe_ne_coe.mpr hne')
      have hfin' : Metric.hausdorffEDist (S β) (S α) < ⊤ := by rwa [Metric.hausdorffEDist_comm]
      exact @this β α heq.symm hfin' hne' hlt'
    let C : ℝ := Metric.hausdorffDist (S α) (S β) + 1
    have hC0 : 0 ≤ C := by linarith [Metric.hausdorffDist_nonneg (s := S α) (t := S β)]
    have hdiff : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (max C (2 / ((β : ℝ) - (α : ℝ))))
    have hN_pow : (N : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2) (n := N)
    have h_diff_fl : 2 ≤ ((β : ℝ) - (α : ℝ)) * (2 : ℝ) ^ N := by
      have hN2 : 2 / ((β : ℝ) - (α : ℝ)) < (2 : ℝ) ^ N :=
        (le_max_right _ _).trans_lt (hN.trans hN_pow)
      have hmul := (div_lt_iff₀ hdiff).mp hN2
      linarith
    have h_fl_lt : ⌊(α : ℝ) * (2 : ℝ) ^ N⌋₊ + 1 ≤ ⌊(β : ℝ) * (2 : ℝ) ^ N⌋₊ := by
      rw [Nat.le_floor_iff (mul_nonneg β.prop.1.le (by positivity))]
      have h1 : (⌊(α : ℝ) * (2 : ℝ) ^ N⌋₊ : ℝ) ≤ (α : ℝ) * (2 : ℝ) ^ N :=
        Nat.floor_le (mul_nonneg α.prop.1.le (by positivity))
      push_cast; linarith
    have h_sep : (2 : ℝ) ^ N ≤
        Metric.infDist (⟨pt α N, hpt_nonneg α N⟩ : Set.Ici (0 : ℝ)) (S β) := by
      rw [Metric.infDist_eq_iInf]
      let _ : Nonempty (S β) := (hS_ne β).to_subtype
      refine le_ciInf ?_
      rintro ⟨_, ⟨m, rfl⟩⟩
      rw [Subtype.dist_eq, Real.dist_eq]; dsimp only
      rcases lt_trichotomy m N with hm_lt | rfl | hm_gt
      · have hbm := (hpt_bounds β m).2
        have han := (hpt_bounds α N).1
        have hpow : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hm_lt
        have h4m : 2 * (4 : ℝ) ^ m ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ N := by
          rw [pow_succ'] at hpow; linarith
        have h24 : (2 : ℝ) ^ N ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ N := by
          have h2N : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
            have hN1 : 1 ≤ N := by
              by_contra h0; have hN0 : N = 0 := by omega
              subst hN0
              have hC2 : (0 : ℝ) < max C (2 / ((β : ℝ) - (α : ℝ))) :=
                lt_of_lt_of_le (div_pos (by norm_num) hdiff) (le_max_right _ _)
              have hN_cast : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
              linarith [hN]
            exact le_self_pow₀ (by norm_num) (Nat.ne_zero_of_lt hN1)
          have h4N : (4 : ℝ) ^ N = (2 : ℝ) ^ N * (2 : ℝ) ^ N := by rw [← mul_pow]; norm_num
          nlinarith
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hfl_real : (⌊(α : ℝ) * (2 : ℝ) ^ m⌋₊ : ℝ) + 1 ≤ (⌊(β : ℝ) * (2 : ℝ) ^ m⌋₊ : ℝ) := by
          exact_mod_cast h_fl_lt
        have h_pt_lt : pt β m - pt α m ≥ (2 : ℝ) ^ m := by
          dsimp [pt]
          have hpow2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          nlinarith
        rw [abs_of_nonpos (by linarith)]; linarith
      · have han := (hpt_bounds α N).2
        have hbm := (hpt_bounds β m).1
        have hpow : (4 : ℝ) ^ (N + 1) ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_gt
        have h4n : 4 * (4 : ℝ) ^ N ≤ (4 : ℝ) ^ m := by rw [pow_succ'] at hpow; linarith
        have h24 : (2 : ℝ) ^ N ≤ 2 * (4 : ℝ) ^ N := by
          have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
          have h4N : (4 : ℝ) ^ N = (2 : ℝ) ^ N * (2 : ℝ) ^ N := by rw [← mul_pow]; norm_num
          nlinarith
        rw [abs_of_nonpos (by linarith)]; linarith
    have h_le_C : Metric.infDist (⟨pt α N, hpt_nonneg α N⟩ : Set.Ici (0 : ℝ)) (S β) ≤
        Metric.hausdorffDist (S α) (S β) :=
      Metric.infDist_le_hausdorffDist_of_mem ⟨N, rfl⟩ hfin.ne
    have hNC : C < (2 : ℝ) ^ N := (le_max_left _ _).trans_lt (hN.trans hN_pow)
    linarith
  have hcard : Cardinal.mk (Set.Ioo (0 : ℝ) 1) ≤
      Cardinal.mk (DoubleMetricSemigroup (Set.Ici (0 : ℝ))) :=
    Cardinal.mk_le_of_injective hF_inj
  rwa [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)] at hcard

end ContinuumCardinality
