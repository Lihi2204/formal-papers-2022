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

public import Papers.arxiv_2212_01863.TreeRayMaps

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Split Semigroup Surjection $M(X)_r \to \mathrm{PBLBL}(\partial X)$ for Rooted Trees

Formalization of Theorem 6.2 of V. Manuilov, *Inverse semigroups of metrics on doubles related to
certain subsets* (`arXiv:2212.01863v1`, standard Lean axioms):

- `Papers.arxiv_2212_01863.treeRayForwardHom`: canonical semigroup homomorphism
  $\psi : M(X)_r \to \mathrm{PBLBL}(\partial X)$ induced by the boundary action of $M(X)_r$ on
  unit-speed geodesic rays starting at the root.
- `Papers.arxiv_2212_01863.treeRayExhaustionDoubleMetric`: compatible double metric $\sigma$ on
  the rooted tree metric space $X$ defined by formula (6.1) from a monotone closed
  exhaustion $(A_m)_{m \in \mathbb{N}}$ of the $F_\sigma$ domain, bi-Lipschitz exponents
  $(C_m)_{m \in \mathbb{N}}$, boundary map $F : \partial X \to \partial X$, and ray selector
  `choice`.
- `Papers.arxiv_2212_01863.treeRaySection`: explicit right inverse
  $\chi : \mathrm{PBLBL}(\partial X) \to M(X)_r$.
- `Papers.arxiv_2212_01863.treeRayForwardHom_comp_section` and
  `Papers.arxiv_2212_01863.treeRayForwardHom_surjective`: the splitting identity
  $\psi(\chi(p)) = p$ and surjectivity of $\psi : M(X)_r \to \mathrm{PBLBL}(\partial X)$.

## Main declarations

- `Papers.arxiv_2212_01863.rayClassOfTreeBoundary`,
  `Papers.arxiv_2212_01863.rayIdempotentEquivTreeBoundary`,
  `Papers.arxiv_2212_01863.treeRayToPartialBijection`
- `Papers.arxiv_2212_01863.treeRayForwardHom`,
  `Papers.arxiv_2212_01863.coe_treeRayForwardHom`,
  `Papers.arxiv_2212_01863.treeRayForwardHom_star`,
  `Papers.arxiv_2212_01863.treeRayForwardHom_zero`,
  `Papers.arxiv_2212_01863.treeRayForwardHom_one`
- `Papers.arxiv_2212_01863.treeRayExhaustionDoubleMetric`,
  `Papers.arxiv_2212_01863.treeRaySection`,
  `Papers.arxiv_2212_01863.treeRayForwardHom_comp_section`,
  `Papers.arxiv_2212_01863.treeRayForwardHom_surjective`

## Source correspondence

- `main.tex`, Section 6 (lines 452–513, Theorem 6.2 and
  formula (6.1)).
-/

public section

namespace Papers.arxiv_2212_01863

section Theorem62

/-- Canonical map sending $r \in \partial X$ to the ray idempotent class
$[\rho_{r([0,\infty))}] \in \Phi$. -/
noncomputable def rayClassOfTreeBoundary {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (r : TreeBoundary hG o) :
    rayIdempotentFamily (RootedTreeSpace hG o) .root :=
  ⟨raySubsetDoubleMetricClass .root r.toGeodesicRay, ⟨_, rfl⟩⟩

private theorem rayClassOfTreeBoundary_bijective {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) : Function.Bijective (rayClassOfTreeBoundary hG o) := by
  refine ⟨fun r₁ r₂ h ↦ ?_, fun ⟨e, ⟨γ, hr⟩⟩ ↦ ?_⟩
  · have hray : r₁.toGeodesicRay = r₂.toGeodesicRay :=
      uniqueRayRepresentatives_rootedTreeSpace hG o _ _
        (rayEquiv_iff_raySubsetDoubleMetricClass_eq.mpr (congrArg Subtype.val h))
    rw [← treeRayEquivVertexRay_toGeodesicRay hG o r₁,
      ← treeRayEquivVertexRay_toGeodesicRay hG o r₂, hray]
  · refine ⟨treeRayEquivVertexRay hG o γ, Subtype.ext ?_⟩
    dsimp [rayClassOfTreeBoundary]
    rw [← treeRayEquivVertexRay_symm_apply, Equiv.symm_apply_apply, hr]

/-- Canonical equivalence $\Phi \simeq \partial X$ between ray idempotents at `.root` and
`TreeBoundary hG o`. -/
noncomputable def rayIdempotentEquivTreeBoundary {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) :
    rayIdempotentFamily (RootedTreeSpace hG o) .root ≃ TreeBoundary hG o :=
  (Equiv.ofBijective (rayClassOfTreeBoundary hG o) (rayClassOfTreeBoundary_bijective hG o)).symm

/-- Semigroup homomorphism $M(X)_r \to \mathrm{PB}(\partial X)$ obtained by transporting
$\alpha : M(X)_r \to \mathrm{PB}(\Phi)$ along $\Phi \simeq \partial X$. -/
noncomputable def treeRayToPartialBijection {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) :
    RayDoubleMetricSubsemigroup (RootedTreeSpace hG o) .root →ₙ*
      PartialBijection (TreeBoundary hG o) :=
  (PartialBijection.congr (rayIdempotentEquivTreeBoundary hG o)).toMulHom.comp
    (alphaHom (rayIdempotentFamily (RootedTreeSpace hG o) .root)
      (isIdempotentFamily_rayIdempotentFamily (RootedTreeSpace hG o) .root))

/-- Graph-membership characterization for `treeRayToPartialBijection hG o s`. -/
theorem mem_toPEquiv_treeRayToPartialBijection_iff {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V)
    {s : RayDoubleMetricSubsemigroup (RootedTreeSpace hG o) .root}
    {r t : TreeBoundary hG o} :
    t ∈ (treeRayToPartialBijection hG o s).toPEquiv r ↔
      raySubsetDoubleMetricClass .root r.toGeodesicRay * star s.1 * s.1 =
        raySubsetDoubleMetricClass .root r.toGeodesicRay ∧
      s.1 * raySubsetDoubleMetricClass .root r.toGeodesicRay =
        raySubsetDoubleMetricClass .root t.toGeodesicRay * s.1 ∧
      raySubsetDoubleMetricClass .root t.toGeodesicRay * s.1 * star s.1 =
        raySubsetDoubleMetricClass .root t.toGeodesicRay := by
  let α₀ := alphaHom (rayIdempotentFamily (RootedTreeSpace hG o) .root)
    (isIdempotentFamily_rayIdempotentFamily (RootedTreeSpace hG o) .root)
  let s' : idempotentSubsemigroup (rayIdempotentFamily (RootedTreeSpace hG o) .root)
      (isIdempotentFamily_rayIdempotentFamily (RootedTreeSpace hG o) .root) :=
    ⟨s.1, mem_idempotentSubsemigroup_iff.mpr (mem_rayDoubleMetricSemigroup_iff.mp s.2)⟩
  change t ∈ PEquiv.trans (rayIdempotentEquivTreeBoundary hG o).symm.toPEquiv
    (PEquiv.trans (α₀ s').toPEquiv (rayIdempotentEquivTreeBoundary hG o).toPEquiv) r ↔ _
  rw [PEquiv.mem_trans]
  simp only [Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq, exists_eq_left']
  rw [← Option.mem_def, PEquiv.mem_trans]
  simp only [Option.mem_def, Equiv.toPEquiv_apply, Option.some.injEq]
  refine ⟨fun ⟨b, hb, ht⟩ ↦ ?_, fun h ↦ ⟨(rayIdempotentEquivTreeBoundary hG o).symm t,
    mem_toPEquiv_alphaHom_iff.mpr h, Equiv.apply_symm_apply _ _⟩⟩
  have hb_eq : b = (rayIdempotentEquivTreeBoundary hG o).symm t := by
    rw [← ht, Equiv.symm_apply_apply]
  subst hb_eq; exact mem_toPEquiv_alphaHom_iff.mp hb

private lemma bddBelow_treeRayCross {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} (r : TreeBoundary hG o) (x y : RootedTreeSpace hG o) :
    BddBelow (Set.range fun a : rayRange r.toGeodesicRay ↦
      dist x a + 1 + dist (a : RootedTreeSpace hG o) y) :=
  ⟨1, by rintro _ ⟨a, rfl⟩; dsimp only; linarith [dist_nonneg (x := x) (y := a.1),
    dist_nonneg (x := a.1) (y := y)]⟩

private lemma tree_ray_conj_self_eq_of_cross_ray_le {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V)
    (ρ : CompatibleDoubleMetric (RootedTreeSpace hG o))
    (r r' : TreeBoundary hG o) {C : ℝ}
    (hcross : ∀ u : Set.Ici (0 : ℝ), ρ.cross (r.toGeodesicRay u) (r'.toGeodesicRay u) ≤ C) :
    raySubsetDoubleMetricClass .root r.toGeodesicRay *
      star (Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) ρ) *
        Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) ρ =
      raySubsetDoubleMetricClass .root r.toGeodesicRay := by
  let _ : Nonempty (RootedTreeSpace hG o) := ⟨.root⟩
  let _ : Nonempty (rayRange r.toGeodesicRay) := (rayRange_nonempty r.toGeodesicRay).to_subtype
  let ρ_r := subsetDoubleMetric (rayRange r.toGeodesicRay) (rayRange_nonempty r.toGeodesicRay)
  rw [mul_assoc]
  change Quotient.mk (doubleCoarseSetoid _) (ρ_r.comp (ρ.inv.comp ρ)) =
    Quotient.mk (doubleCoarseSetoid _) ρ_r
  refine Quotient.sound ?_; change DoubleCoarseEquiv (ρ_r.comp (ρ.inv.comp ρ)) ρ_r
  rw [doubleCoarseEquiv_iff_cross]
  have hC0 : 0 ≤ C := by
    linarith [ρ.cross_pos (r.toGeodesicRay ⟨0, le_rfl⟩) (r'.toGeodesicRay ⟨0, le_rfl⟩),
      hcross ⟨0, le_rfl⟩]
  refine ⟨fun u ↦ u + 2 * C + 2, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_; rw [cross_subsetDoubleMetric]
    obtain ⟨_, ⟨⟨_, t, rfl⟩, rfl⟩, ht⟩ := (csInf_lt_iff
      (bddBelow_treeRayCross r x y) (Set.range_nonempty _)).mp (lt_add_of_pos_right _ hε)
    dsimp only at ht
    have h1 := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ_r (ρ.inv.comp ρ) x y)
      ⟨r.toGeodesicRay t, rfl⟩
    have h2 := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ.inv ρ x (r.toGeodesicRay t))
      ⟨r'.toGeodesicRay t, rfl⟩
    have h3 : ρ_r.cross (r.toGeodesicRay t) y ≤ dist (r.toGeodesicRay t) y + 1 := by
      rw [cross_subsetDoubleMetric]
      have hcs := csInf_le (bddBelow_treeRayCross r (r.toGeodesicRay t) y)
        ⟨⟨r.toGeodesicRay t, t, rfl⟩, rfl⟩
      dsimp only at hcs; linarith [dist_self (r.toGeodesicRay t)]
    rw [CompatibleDoubleMetric.cross_comp]; dsimp only at h1 h2 ⊢
    rw [CompatibleDoubleMetric.cross_comp] at h1
    have h4 : ρ.cross x (r'.toGeodesicRay t) ≤ dist x (r.toGeodesicRay t) + C :=
      (ρ.cross_le_dist_add_cross x (r.toGeodesicRay t) (r'.toGeodesicRay t)).trans
        (by linarith [hcross t])
    have h5 : ρ.inv.cross (r'.toGeodesicRay t) (r.toGeodesicRay t) ≤ C := hcross t
    linarith
  · have hle : ρ_r.cross x y ≤ (ρ_r.comp (ρ.inv.comp ρ)).cross x y := by
      rw [CompatibleDoubleMetric.cross_comp]
      refine le_csInf (Set.range_nonempty _) fun _ ⟨w, hw⟩ ↦ ?_
      rw [← hw]; dsimp only
      rw [CompatibleDoubleMetric.cross_comp]
      have hle2 : ρ_r.cross x y -
          sInf (Set.range fun u ↦ ρ.cross x u + 1 + ρ.inv.cross u w) ≤
          ρ_r.cross w y := by
        rw [cross_subsetDoubleMetric, cross_subsetDoubleMetric]
        refine le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ ?_; rw [← ha]
        have hcs := csInf_le (bddBelow_treeRayCross r x y) ⟨a, rfl⟩
        dsimp only at hcs ⊢
        have hxw : dist x w ≤ sInf (Set.range fun u ↦ ρ.cross x u + 1 + ρ.inv.cross u w) :=
          le_csInf (Set.range_nonempty _) fun _ ⟨z, hz⟩ ↦ by
            rw [← hz]; dsimp only; have htri := ρ.dist_le_cross_add_cross_left x w z
            have hinv : ρ.inv.cross z w = ρ.cross w z := rfl; linarith
        linarith [dist_triangle x w a.1]
      linarith
    dsimp only; linarith

private lemma tree_ray_intertwine_of_cross_ray_le {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V)
    (ρ : CompatibleDoubleMetric (RootedTreeSpace hG o))
    (r r' : TreeBoundary hG o) {C : ℝ}
    (hcross : ∀ u : Set.Ici (0 : ℝ), ρ.cross (r.toGeodesicRay u) (r'.toGeodesicRay u) ≤ C) :
    Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) ρ *
      raySubsetDoubleMetricClass .root r.toGeodesicRay =
    raySubsetDoubleMetricClass .root r'.toGeodesicRay *
      Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) ρ := by
  let _ : Nonempty (RootedTreeSpace hG o) := ⟨.root⟩
  let _ : Nonempty (rayRange r.toGeodesicRay) := (rayRange_nonempty r.toGeodesicRay).to_subtype
  let _ : Nonempty (rayRange r'.toGeodesicRay) := (rayRange_nonempty r'.toGeodesicRay).to_subtype
  let ρ_r := subsetDoubleMetric (rayRange r.toGeodesicRay) (rayRange_nonempty r.toGeodesicRay)
  let ρ_r' := subsetDoubleMetric (rayRange r'.toGeodesicRay) (rayRange_nonempty r'.toGeodesicRay)
  have h1 : ∀ x y : RootedTreeSpace hG o,
      (ρ.comp ρ_r).cross x y ≤ (ρ_r'.comp ρ).cross x y + 2 * C + 2 := by
    intro x y
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_; rw [CompatibleDoubleMetric.cross_comp]
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (csInf_lt_iff
      (CompatibleDoubleMetric.comp_bddBelow ρ_r' ρ x y) (Set.range_nonempty _)).mp
      (lt_add_of_pos_right _ (half_pos hε))
    dsimp only at hw; rw [cross_subsetDoubleMetric] at hw
    obtain ⟨_, ⟨⟨_, u, rfl⟩, rfl⟩, hu⟩ := (csInf_lt_iff
      (bddBelow_treeRayCross r' w y) (Set.range_nonempty _)).mp
      (by linarith :
        sInf (Set.range fun b : rayRange r'.toGeodesicRay ↦
          dist w b + 1 + dist (b : RootedTreeSpace hG o) y) <
        sInf (Set.range fun b : rayRange r'.toGeodesicRay ↦
          dist w b + 1 + dist (b : RootedTreeSpace hG o) y) + ε / 2)
    dsimp only at hu
    have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ ρ_r x y)
      ⟨r.toGeodesicRay u, rfl⟩
    rw [CompatibleDoubleMetric.cross_comp]; dsimp only at hcs
    have ha1 : ρ_r.cross x (r.toGeodesicRay u) ≤ dist x (r.toGeodesicRay u) + 1 := by
      rw [cross_subsetDoubleMetric]
      have hcs1 := csInf_le (bddBelow_treeRayCross r x (r.toGeodesicRay u))
        ⟨⟨r.toGeodesicRay u, u, rfl⟩, rfl⟩
      dsimp only at hcs1; linarith [dist_self (r.toGeodesicRay u)]
    have ha2 : dist x (r.toGeodesicRay u) ≤
        ρ.cross x w + dist w (r'.toGeodesicRay u) + C := by
      have ha := ρ.dist_le_cross_add_cross_left x (r.toGeodesicRay u) (r'.toGeodesicRay u)
      have hb := ρ.cross_le_cross_add_dist x w (r'.toGeodesicRay u); linarith [hcross u]
    have ha3 : ρ.cross (r.toGeodesicRay u) y ≤ C + dist (r'.toGeodesicRay u) y :=
      (ρ.cross_le_cross_add_dist (r.toGeodesicRay u) (r'.toGeodesicRay u) y).trans
        (by linarith [hcross u])
    linarith
  have h2 : ∀ x y : RootedTreeSpace hG o,
      (ρ_r'.comp ρ).cross x y ≤ (ρ.comp ρ_r).cross x y + 2 * C + 2 := by
    intro x y
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_; rw [CompatibleDoubleMetric.cross_comp]
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (csInf_lt_iff
      (CompatibleDoubleMetric.comp_bddBelow ρ ρ_r x y) (Set.range_nonempty _)).mp
      (lt_add_of_pos_right _ (half_pos hε))
    dsimp only at hw; rw [cross_subsetDoubleMetric] at hw
    obtain ⟨_, ⟨⟨_, u, rfl⟩, rfl⟩, hu⟩ := (csInf_lt_iff
      (bddBelow_treeRayCross r x w) (Set.range_nonempty _)).mp
      (by linarith :
        sInf (Set.range fun b : rayRange r.toGeodesicRay ↦
          dist x b + 1 + dist (b : RootedTreeSpace hG o) w) <
        sInf (Set.range fun b : rayRange r.toGeodesicRay ↦
          dist x b + 1 + dist (b : RootedTreeSpace hG o) w) + ε / 2)
    dsimp only at hu
    have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ_r' ρ x y)
      ⟨r'.toGeodesicRay u, rfl⟩
    rw [CompatibleDoubleMetric.cross_comp]; dsimp only at hcs
    have hb1 : ρ_r'.cross (r'.toGeodesicRay u) y ≤ dist (r'.toGeodesicRay u) y + 1 := by
      rw [cross_subsetDoubleMetric]
      have hcs1 := csInf_le (bddBelow_treeRayCross r' (r'.toGeodesicRay u) y)
        ⟨⟨r'.toGeodesicRay u, u, rfl⟩, rfl⟩
      dsimp only at hcs1; linarith [dist_self (r'.toGeodesicRay u)]
    have hb2 : dist (r'.toGeodesicRay u) y ≤
        dist (r.toGeodesicRay u) w + ρ.cross w y + C := by
      have ha := ρ.dist_le_cross_add_cross_right (r.toGeodesicRay u) (r'.toGeodesicRay u) y
      have hb := ρ.cross_le_dist_add_cross (r.toGeodesicRay u) w y; linarith [hcross u]
    have hb3 : ρ.cross x (r'.toGeodesicRay u) ≤ dist x (r.toGeodesicRay u) + C :=
      (ρ.cross_le_dist_add_cross x (r.toGeodesicRay u) (r'.toGeodesicRay u)).trans
        (by linarith [hcross u])
    linarith
  have hC0 : 0 ≤ C := by
    linarith [ρ.cross_pos (r.toGeodesicRay ⟨0, le_rfl⟩) (r'.toGeodesicRay ⟨0, le_rfl⟩),
      hcross ⟨0, le_rfl⟩]
  refine Quotient.sound ?_; change DoubleCoarseEquiv _ _; rw [doubleCoarseEquiv_iff_cross]
  exact ⟨fun u ↦ u + 2 * C + 2, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨h1 x y, h2 x y⟩⟩

private lemma cross_ray_real_le_of_nat_le {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (ρ : CompatibleDoubleMetric (RootedTreeSpace hG o))
    (r t : TreeBoundary hG o) {C : ℝ}
    (hnat : ∀ R : ℕ, ρ.cross (r.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      (t.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) ≤ C)
    (u : Set.Ici (0 : ℝ)) :
    ρ.cross (r.toGeodesicRay u) (t.toGeodesicRay u) ≤ C + 2 := by
  let R : ℕ := Nat.ceil u.1
  have huR : |(u.1 - (R : ℝ))| ≤ 1 := by
    rw [abs_le]; constructor
    · linarith [Nat.ceil_lt_add_one u.2]
    · linarith [Nat.le_ceil u.1]
  have h1 : dist (r.toGeodesicRay u) (r.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) ≤ 1 := by
    rw [r.toGeodesicRay.dist_apply]
    change |u.1 - (R : ℝ)| ≤ 1
    exact huR
  have h2 : dist (t.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) (t.toGeodesicRay u) ≤ 1 := by
    rw [t.toGeodesicRay.dist_apply]
    change |(R : ℝ) - u.1| ≤ 1
    rw [abs_sub_comm]; exact huR
  have ha := ρ.cross_le_dist_add_cross (r.toGeodesicRay u)
    (r.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) (t.toGeodesicRay u)
  have hb := ρ.cross_le_cross_add_dist (r.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
    (t.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) (t.toGeodesicRay u)
  linarith [hnat R]

private def treePairedSublevel {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (ρ : CompatibleDoubleMetric (RootedTreeSpace hG o))
    (m : ℕ) : Set (TreeBoundary hG o) :=
  {r | ∃ t : TreeBoundary hG o, ∀ R : ℕ,
    ρ.cross (r.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      (t.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) ≤ (m : ℝ)}

private lemma isClosed_treePairedSublevel {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (ρ : CompatibleDoubleMetric (RootedTreeSpace hG o)) (m : ℕ) :
    IsClosed (treePairedSublevel hG o ρ m) := by
  classical
  rw [← isSeqClosed_iff_isClosed]; intro seq r₀ hseq htend
  have hseq_t : ∀ k : ℕ, ∃ t : TreeBoundary hG o, ∀ R : ℕ,
      ρ.cross ((seq k).toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
        (t.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) ≤ (m : ℝ) := fun k ↦ hseq k
  choose t_seq ht_seq using hseq_t
  let C : ℝ := (m : ℝ) + 1
  have hC : 0 < C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlip : ∀ j k : ℕ, dist (t_seq j) (t_seq k) ≤ Real.exp C * dist (seq j) (seq k) := fun j k ↦
    (treeBoundary_biLipschitz_of_cross_le hG o ρ
      (fun R ↦ (ht_seq j R).trans (by dsimp [C]; linarith))
      (fun R ↦ (ht_seq k R).trans (by dsimp [C]; linarith))).2
  rw [Metric.tendsto_atTop] at htend
  have hidx_ex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      dist (seq n) r₀ < Real.exp (-((k + m + 3 : ℕ) : ℝ)) := fun k ↦
    htend _ (Real.exp_pos _)
  choose Nfun hNfun using hidx_ex
  let idx : ℕ → ℕ := fun k ↦ Nat.recOn k (Nfun 0) fun k prev ↦ max (prev + 1) (Nfun (k + 1))
  have hidx_ge : ∀ k : ℕ, Nfun k ≤ idx k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hidx_mono : Monotone idx := monotone_nat_of_le_succ fun k ↦
    Nat.le_of_succ_le (le_max_left _ _)
  have ht_agree : ∀ {j k : ℕ}, j ≤ k → t_seq (idx k) (j + 1) = t_seq (idx j) (j + 1) := by
    intro j k hjk
    by_cases hteq : t_seq (idx k) = t_seq (idx j)
    · rw [hteq]
    · rw [← treeBoundary_dist_lt_exp_iff]
      have hseq_k := hNfun k (idx k) (hidx_ge k)
      have hseq_j := hNfun j (idx j) (hidx_ge j)
      have hmono_exp : Real.exp (-((k + m + 3 : ℕ) : ℝ)) ≤
          Real.exp (-((j + m + 3 : ℕ) : ℝ)) := by
        rw [Real.exp_le_exp]; push_cast; linarith [(Nat.cast_le.mpr hjk : (j : ℝ) ≤ k)]
      have hseq_dist : dist (seq (idx k)) (seq (idx j)) <
          2 * Real.exp (-((j + m + 3 : ℕ) : ℝ)) := by
        have htri := dist_triangle (seq (idx k)) r₀ (seq (idx j))
        rw [dist_comm r₀] at htri; linarith
      calc dist (t_seq (idx k)) (t_seq (idx j))
          ≤ Real.exp C * dist (seq (idx k)) (seq (idx j)) := hlip (idx k) (idx j)
        _ < Real.exp C * (2 * Real.exp (-((j + m + 3 : ℕ) : ℝ))) :=
          mul_lt_mul_of_pos_left hseq_dist (Real.exp_pos _)
        _ < Real.exp C * (Real.exp 1 * Real.exp (-((j + m + 3 : ℕ) : ℝ))) := by
          have h2e : (2 : ℝ) < Real.exp 1 := by
            linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
          exact mul_lt_mul_of_pos_left
            (mul_lt_mul_of_pos_right h2e (Real.exp_pos _)) (Real.exp_pos _)
        _ = Real.exp (C + 1 + -((j + m + 3 : ℕ) : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← add_assoc]
        _ ≤ Real.exp (-(j : ℝ)) := by
          rw [Real.exp_le_exp]; dsimp [C]; push_cast; linarith
  let t₀ : TreeVertexRay hG o :=
    { toFun := fun k ↦ t_seq (idx k) k
      map_zero' := (t_seq (idx 0)).apply_zero
      isChild_step' := fun k ↦ by
        rw [ht_agree (Nat.le_succ k)]
        exact (t_seq (idx k)).isChild_step k }
  refine ⟨t₀, fun R ↦ ?_⟩
  let k : ℕ := R
  have hseq_R : seq (idx k) R = r₀ R := by
    have hlt := hNfun k (idx k) (hidx_ge k)
    rw [treeBoundary_dist_lt_exp_iff] at hlt
    have hanc : hG.IsAncestor o (r₀ R) (seq (idx k) (k + m + 3 + 1)) :=
      hlt ▸ r₀.isAncestor_of_le (by dsimp [k]; omega)
    have hq := (seq (idx k)).eq_of_isAncestor hanc
    rw [r₀.vertexLength_apply] at hq
    exact hq.symm
  have hray_r : r₀.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩ =
      (seq (idx k)).toGeodesicRay ⟨R, Nat.cast_nonneg R⟩ := by
    rw [r₀.toGeodesicRay_nat, (seq (idx k)).toGeodesicRay_nat, hseq_R]
  have ht₀_R : t₀ R = (t_seq (idx k)) R := rfl
  have hray_t : t₀.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩ =
      (t_seq (idx k)).toGeodesicRay ⟨R, Nat.cast_nonneg R⟩ := by
    rw [t₀.toGeodesicRay_nat, (t_seq (idx k)).toGeodesicRay_nat, ht₀_R]
  rw [hray_r, hray_t]
  exact ht_seq (idx k) R

/-- **Theorem 6.2 (forward homomorphism)**: the canonical semigroup homomorphism
$\psi : M(X)_r \to \mathrm{PBLBL}(\partial X)$ for any rooted tree $(G, o)$. -/
noncomputable def treeRayForwardHom {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) :
    RayDoubleMetricSubsemigroup (RootedTreeSpace hG o) .root →ₙ*
      PartialLocallyBiLipschitz (TreeBoundary hG o) where
  toFun s :=
    ⟨treeRayToPartialBijection hG o s, by
      obtain ⟨ρ, hρ⟩ := Quotient.exists_rep s.1
      let A : ℕ → Set (TreeBoundary hG o) := treePairedSublevel hG o ρ
      let B : ℕ → Set (TreeBoundary hG o) := treePairedSublevel hG o ρ.inv
      have hAmono : Monotone A := fun m n hmn r ⟨t, ht⟩ ↦
        ⟨t, fun R ↦ (ht R).trans (Nat.cast_le.mpr hmn)⟩
      have hBmono : Monotone B := fun m n hmn t ⟨r, hr⟩ ↦
        ⟨r, fun R ↦ (hr R).trans (Nat.cast_le.mpr hmn)⟩
      have hrel_iff : ∀ (r t : TreeBoundary hG o) (m : ℕ),
          (∀ R : ℕ, ρ.cross (r.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
            (t.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) ≤ (m : ℝ)) →
          t ∈ (treeRayToPartialBijection hG o s).toPEquiv r := by
        intro r t m hnat
        rw [mem_toPEquiv_treeRayToPartialBijection_iff]
        have hcross := cross_ray_real_le_of_nat_le hG o ρ r t hnat
        have h1 := tree_ray_conj_self_eq_of_cross_ray_le hG o ρ r t hcross
        have h2 := tree_ray_intertwine_of_cross_ray_le hG o ρ r t hcross
        have h3_raw := tree_ray_conj_self_eq_of_cross_ray_le hG o ρ.inv t r
          fun u ↦ hcross u
        have hstar : star (Quotient.mk (doubleCoarseSetoid _) ρ.inv) = s.1 := by
          rw [← doubleMetricSemigroup_star_mk, star_star, hρ]
        have hinv_eq : Quotient.mk (doubleCoarseSetoid _) ρ.inv = star s.1 := by
          rw [← hρ, doubleMetricSemigroup_star_mk]
        rw [hstar, hinv_eq] at h3_raw
        rw [hρ] at h1 h2
        exact ⟨h1, h2, h3_raw⟩
      have hrel_inv_iff : ∀ (r t : TreeBoundary hG o) (m : ℕ),
          (∀ R : ℕ, ρ.inv.cross (t.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
            (r.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) ≤ (m : ℝ)) →
          t ∈ (treeRayToPartialBijection hG o s).toPEquiv r :=
        fun r t m hnat ↦ hrel_iff r t m hnat
      refine isLocallyBiLipschitz_iff.mpr
        ⟨A, B, hAmono, isClosed_treePairedSublevel hG o ρ, ?_,
          hBmono, isClosed_treePairedSublevel hG o ρ.inv, ?_, fun m ↦ ?_⟩
      · ext r; simp only [PartialBijection.mem_dom_iff, Set.mem_iUnion, A, treePairedSublevel]
        refine ⟨fun ⟨t, hrt⟩ ↦ ?_, fun ⟨m, t, hnat⟩ ↦ ⟨t, hrel_iff r t m hnat⟩⟩
        rcases (mem_toPEquiv_treeRayToPartialBijection_iff hG o).mp hrt with ⟨hv, hse, hfs⟩
        have hne : raySubsetDoubleMetricClass .root r.toGeodesicRay * star s.1 * s.1 ≠ 0 := by
          rw [hv]; exact raySubsetDoubleMetricClass_ne_zero _ _
        obtain ⟨C, _, hcross⟩ := exists_cross_ray_lt_of_action hG o s ρ hρ r t hne hse hfs
        exact ⟨Nat.ceil C, t, fun R ↦ (hcross ⟨R, Nat.cast_nonneg R⟩).le.trans (Nat.le_ceil C)⟩
      · ext t; simp only [PartialBijection.mem_ran_iff, Set.mem_iUnion, B, treePairedSublevel]
        refine ⟨fun ⟨r, hrt⟩ ↦ ?_, fun ⟨m, r, hnat⟩ ↦ ⟨r, hrel_inv_iff r t m hnat⟩⟩
        rcases (mem_toPEquiv_treeRayToPartialBijection_iff hG o).mp hrt with ⟨hv, hse, hfs⟩
        have hne : raySubsetDoubleMetricClass .root r.toGeodesicRay * star s.1 * s.1 ≠ 0 := by
          rw [hv]; exact raySubsetDoubleMetricClass_ne_zero _ _
        obtain ⟨C, _, hcross⟩ := exists_cross_ray_lt_of_action hG o s ρ hρ r t hne hse hfs
        exact ⟨Nat.ceil C, r, fun R ↦ (hcross ⟨R, Nat.cast_nonneg R⟩).le.trans (Nat.le_ceil C)⟩
      · let C : ℝ := (m : ℝ) + 1
        have hC : 0 < C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) m]
        let K : ℝ := Real.exp C
        have hK : 1 < K := Real.one_lt_exp_iff.mpr hC
        refine ⟨K, hK,
          fun r ⟨t, hnat⟩ ↦ ⟨t, ⟨r, hnat⟩, hrel_iff r t m hnat⟩,
          fun t ⟨r, hnat⟩ ↦ ⟨r, ⟨t, hnat⟩, hrel_inv_iff r t m hnat⟩,
          fun r₁ ⟨t₁', hnat₁⟩ t₁ ht₁ r₂ ⟨t₂', hnat₂⟩ t₂ ht₂ ↦ ?_⟩
        have ht₁_eq : t₁ = t₁' := Option.some.inj
          ((Option.mem_def.mp ht₁).symm.trans (Option.mem_def.mp (hrel_iff r₁ t₁' m hnat₁)))
        have ht₂_eq : t₂ = t₂' := Option.some.inj
          ((Option.mem_def.mp ht₂).symm.trans (Option.mem_def.mp (hrel_iff r₂ t₂' m hnat₂)))
        subst ht₁_eq; subst ht₂_eq
        have hC_pos : (m : ℝ) ≤ C := by dsimp [C]; linarith
        have hbi := treeBoundary_biLipschitz_of_cross_le hG o ρ
          (fun R ↦ (hnat₁ R).trans hC_pos) (fun R ↦ (hnat₂ R).trans hC_pos)
        simpa only [K, Real.exp_neg] using hbi⟩
  map_mul' s t := Subtype.ext (map_mul (treeRayToPartialBijection hG o) s t)

/-- Underlying `PartialBijection` of `treeRayForwardHom hG o s`. -/
@[simp] theorem coe_treeRayForwardHom {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V)
    (s : RayDoubleMetricSubsemigroup (RootedTreeSpace hG o) .root) :
    (treeRayForwardHom hG o s).1 = treeRayToPartialBijection hG o s := by
  rfl

/-- `treeRayForwardHom` preserves the inverse semigroup involution `star`. -/
@[simp] theorem treeRayForwardHom_star {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V)
    (s : RayDoubleMetricSubsemigroup (RootedTreeSpace hG o) .root) :
    treeRayForwardHom hG o (star s) = star (treeRayForwardHom hG o s) :=
  InverseSemigroup.map_star (treeRayForwardHom hG o) s

/-- `treeRayForwardHom` maps `0` to `0`. -/
@[simp] theorem treeRayForwardHom_zero {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) :
    treeRayForwardHom hG o
      (⟨0, zero_mem_idempotentSubsemigroup
        (rayIdempotentFamily (RootedTreeSpace hG o) .root)
        (isIdempotentFamily_rayIdempotentFamily (RootedTreeSpace hG o) .root)⟩ :
        RayDoubleMetricSubsemigroup (RootedTreeSpace hG o) .root) = 0 :=
  Subtype.ext <| by
    rw [coe_treeRayForwardHom]
    change (PartialBijection.congr (rayIdempotentEquivTreeBoundary hG o))
      (alphaHom (rayIdempotentFamily (RootedTreeSpace hG o) .root)
        (isIdempotentFamily_rayIdempotentFamily (RootedTreeSpace hG o) .root) 0) = 0
    rw [alphaHom_zero, PartialBijection.congr_zero]

/-- `treeRayForwardHom` maps `1` to `1`. -/
@[simp] theorem treeRayForwardHom_one {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) :
    treeRayForwardHom hG o
      (⟨1, one_mem_idempotentSubsemigroup
        (rayIdempotentFamily (RootedTreeSpace hG o) .root)
        (isIdempotentFamily_rayIdempotentFamily (RootedTreeSpace hG o) .root)⟩ :
        RayDoubleMetricSubsemigroup (RootedTreeSpace hG o) .root) = 1 :=
  Subtype.ext <| by
    rw [coe_treeRayForwardHom]
    change (PartialBijection.congr (rayIdempotentEquivTreeBoundary hG o))
      (alphaHom (rayIdempotentFamily (RootedTreeSpace hG o) .root)
        (isIdempotentFamily_rayIdempotentFamily (RootedTreeSpace hG o) .root) 1) = 1
    rw [alphaHom_one, PartialBijection.congr_one]

private def treeLevelWeight (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => 2 * C m

private noncomputable def treeExhaustionCross {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V}
    (f : RootedTreeSpace hG o → RootedTreeSpace hG o)
    (E_seq : ℕ → Set (RootedTreeSpace hG o))
    (W : ℕ → ℝ) (x y : RootedTreeSpace hG o) : ℝ :=
  sInf (Set.range fun p : Σ m : ℕ, E_seq m ↦ dist x p.2.1 + W p.1 + 1 + dist (f p.2.1) y)

private lemma treeExhaustionCross_bddBelow {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V}
    (f : RootedTreeSpace hG o → RootedTreeSpace hG o)
    (E_seq : ℕ → Set (RootedTreeSpace hG o))
    {W : ℕ → ℝ} (hW : ∀ m, 0 ≤ W m) (x y : RootedTreeSpace hG o) :
    BddBelow (Set.range fun p : Σ m : ℕ, E_seq m ↦
      dist x p.2.1 + W p.1 + 1 + dist (f p.2.1) y) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; dsimp only; linarith [dist_nonneg (x := x) (y := p.2.1),
    dist_nonneg (x := f p.2.1) (y := y), hW p.1]⟩

/-- Compatible double metric $\sigma$ on a rooted tree constructed via formula (6.1) from a
monotone closed exhaustion $(A_m)$, bi-Lipschitz exponents $(C_m)$, boundary map $F$, and ray
selector `choice`. -/
noncomputable def treeRayExhaustionDoubleMetric {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (A : ℕ → Set (TreeBoundary hG o))
    (hA_mono : Monotone A) (C : ℕ → ℝ) (hC_pos : ∀ m, 0 < C m) (hC_mono : Monotone C)
    (F : TreeBoundary hG o → TreeBoundary hG o)
    (hF : ∀ m, ∀ r₁ ∈ A m, ∀ r₂ ∈ A m,
      Real.exp (-C m) * dist r₁ r₂ ≤ dist (F r₁) (F r₂) ∧
        dist (F r₁) (F r₂) ≤ Real.exp (C m) * dist r₁ r₂)
    (choice : RootedTreeSpace hG o → TreeBoundary hG o)
    (hchoice : ∀ m, ∀ x ∈ treeBranchSubset hG o A (m + 1), x ≠ .root →
      choice x ∈ A m ∧ x ∈ rayRange (choice x).toGeodesicRay) :
    CompatibleDoubleMetric (RootedTreeSpace hG o) :=
  let E_seq := treeBranchSubset hG o A
  let W := treeLevelWeight C
  let f := treeRayPush F choice
  have hW_nonneg : ∀ m, 0 ≤ W m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ m => dsimp [W, treeLevelWeight]; linarith [hC_pos m]
  have hW_mono : Monotone W := monotone_nat_of_le_succ fun m ↦ by
    cases m with
    | zero => dsimp [W, treeLevelWeight]; linarith [hC_pos 0]
    | succ m => dsimp [W, treeLevelWeight]; linarith [hC_mono (Nat.le_succ m)]
  have hE_mono : Monotone E_seq := monotone_nat_of_le_succ fun m ↦ by
    cases m with
    | zero => intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact Or.inl rfl
    | succ m =>
      rintro x (rfl | ⟨r, hr, hxr⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨r, hA_mono (Nat.le_succ m) hr, hxr⟩
  have hf_root : f .root = .root := by
    dsimp [f]; rw [treeRayPush_def]
    exact (F (choice .root)).toGeodesicRay.apply_zero
  have hf_ai : ∀ (m : ℕ) {x y : RootedTreeSpace hG o},
      x ∈ E_seq m → y ∈ E_seq m → |dist (f x) (f y) - dist x y| ≤ W m := by
    intro m x y hx hy
    cases m with
    | zero =>
      rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, hf_root, dist_self,
        sub_self, abs_zero]
      exact hW_nonneg 0
    | succ m =>
      exact (treeRayMap_almostIsometric_on_branch hG o A F m (hC_pos m) (hF m)
        choice choice (hchoice m) (hchoice m)).1 x hx y hy
  let _ : Nonempty (Σ m : ℕ, E_seq m) := ⟨⟨0, ⟨.root, Set.mem_singleton _⟩⟩⟩
  CompatibleDoubleMetric.ofCross (treeExhaustionCross f E_seq W)
    (fun x y ↦ by
      have h1 : 1 ≤ treeExhaustionCross f E_seq W x y :=
        le_csInf (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦ by
          rw [← hp]; dsimp only; linarith [dist_nonneg (x := x) (y := p.2.1),
            dist_nonneg (x := f p.2.1) (y := y), hW_nonneg p.1]
      linarith)
    (fun x w y ↦ sub_le_iff_le_add'.mp <| le_csInf (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦ by
      rw [← hp]; have hcs := csInf_le (treeExhaustionCross_bddBelow f E_seq hW_nonneg x y) ⟨p, rfl⟩
      dsimp only [treeExhaustionCross] at hcs ⊢; linarith [dist_triangle x w p.2.1])
    (fun x w y ↦ sub_le_iff_le_add.mp <| le_csInf (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦ by
      rw [← hp]; have hcs := csInf_le (treeExhaustionCross_bddBelow f E_seq hW_nonneg x y) ⟨p, rfl⟩
      dsimp only [treeExhaustionCross] at hcs ⊢; linarith [dist_triangle (f p.2.1) w y])
    (fun x y w ↦ by
      have h1 : ∀ p q : Σ m : ℕ, E_seq m,
          dist x y ≤ (dist x p.2.1 + W p.1 + 1 + dist (f p.2.1) w) +
            (dist y q.2.1 + W q.1 + 1 + dist (f q.2.1) w) := fun p q ↦ by
        let m := max p.1 q.1
        have hp_mem : p.2.1 ∈ E_seq m := hE_mono (le_max_left _ _) p.2.2
        have hq_mem : q.2.1 ∈ E_seq m := hE_mono (le_max_right _ _) q.2.2
        have hpq_ai := abs_le.mp (hf_ai m hp_mem hq_mem)
        have hWm : W m ≤ W p.1 + W q.1 := by
          dsimp [m]
          rcases le_total p.1 q.1 with hle | hle
          · rw [max_eq_right hle]; linarith [hW_nonneg p.1]
          · rw [max_eq_left hle]; linarith [hW_nonneg q.1]
        have h1 := dist_triangle x p.2.1 q.2.1
        have h2 := dist_triangle x q.2.1 y
        have hfw := dist_triangle (f p.2.1) w (f q.2.1)
        rw [dist_comm q.2.1 y] at h2; rw [dist_comm w (f q.2.1)] at hfw
        linarith
      have h2 : ∀ p : Σ m : ℕ, E_seq m,
          dist x y - (dist x p.2.1 + W p.1 + 1 + dist (f p.2.1) w) ≤
            treeExhaustionCross f E_seq W y w :=
        fun p ↦ le_csInf (Set.range_nonempty _) fun _ ⟨q, hq⟩ ↦ by rw [← hq]; linarith [h1 p q]
      exact sub_le_iff_le_add.mp (le_csInf (Set.range_nonempty _)
        fun _ ⟨p, hp⟩ ↦ by rw [← hp]; dsimp only; linarith [h2 p]))
    (fun w x y ↦ by
      have h1 : ∀ p q : Σ m : ℕ, E_seq m,
          dist x y ≤ (dist w p.2.1 + W p.1 + 1 + dist (f p.2.1) x) +
            (dist w q.2.1 + W q.1 + 1 + dist (f q.2.1) y) := fun p q ↦ by
        let m := max p.1 q.1
        have hp_mem : p.2.1 ∈ E_seq m := hE_mono (le_max_left _ _) p.2.2
        have hq_mem : q.2.1 ∈ E_seq m := hE_mono (le_max_right _ _) q.2.2
        have hpq_ai := abs_le.mp (hf_ai m hp_mem hq_mem)
        have hWm : W m ≤ W p.1 + W q.1 := by
          dsimp [m]
          rcases le_total p.1 q.1 with hle | hle
          · rw [max_eq_right hle]; linarith [hW_nonneg p.1]
          · rw [max_eq_left hle]; linarith [hW_nonneg q.1]
        have h1 := dist_triangle x (f p.2.1) (f q.2.1)
        have h2 := dist_triangle x (f q.2.1) y
        have hpq := dist_triangle p.2.1 w q.2.1
        rw [dist_comm (f p.2.1) x]; rw [dist_comm p.2.1 w] at hpq
        linarith
      have h2 : ∀ p : Σ m : ℕ, E_seq m,
          dist x y - (dist w p.2.1 + W p.1 + 1 + dist (f p.2.1) x) ≤
            treeExhaustionCross f E_seq W w y :=
        fun p ↦ le_csInf (Set.range_nonempty _) fun _ ⟨q, hq⟩ ↦ by rw [← hq]; linarith [h1 p q]
      exact sub_le_iff_le_add.mp (le_csInf (Set.range_nonempty _)
        fun _ ⟨p, hp⟩ ↦ by rw [← hp]; dsimp only; linarith [h2 p]))

private lemma cross_treeRayExhaustionDoubleMetric {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (A : ℕ → Set (TreeBoundary hG o))
    (hA_mono : Monotone A) (C : ℕ → ℝ) (hC_pos : ∀ m, 0 < C m) (hC_mono : Monotone C)
    (F : TreeBoundary hG o → TreeBoundary hG o)
    (hF : ∀ m, ∀ r₁ ∈ A m, ∀ r₂ ∈ A m,
      Real.exp (-C m) * dist r₁ r₂ ≤ dist (F r₁) (F r₂) ∧
        dist (F r₁) (F r₂) ≤ Real.exp (C m) * dist r₁ r₂)
    (choice : RootedTreeSpace hG o → TreeBoundary hG o)
    (hchoice : ∀ m, ∀ x ∈ treeBranchSubset hG o A (m + 1), x ≠ .root →
      choice x ∈ A m ∧ x ∈ rayRange (choice x).toGeodesicRay)
    (x y : RootedTreeSpace hG o) :
    (treeRayExhaustionDoubleMetric hG o A hA_mono C hC_pos hC_mono F hF choice hchoice).cross x y =
      treeExhaustionCross (treeRayPush F choice) (treeBranchSubset hG o A)
        (treeLevelWeight C) x y := by
  rfl

private lemma tree_cross_ray_le_of_mem_exhaustion {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (A : ℕ → Set (TreeBoundary hG o))
    (hA_mono : Monotone A) (C : ℕ → ℝ) (hC_pos : ∀ m, 0 < C m) (hC_mono : Monotone C)
    (F : TreeBoundary hG o → TreeBoundary hG o)
    (hF : ∀ m, ∀ r₁ ∈ A m, ∀ r₂ ∈ A m,
      Real.exp (-C m) * dist r₁ r₂ ≤ dist (F r₁) (F r₂) ∧
        dist (F r₁) (F r₂) ≤ Real.exp (C m) * dist r₁ r₂)
    (choice : RootedTreeSpace hG o → TreeBoundary hG o)
    (hchoice : ∀ m, ∀ x ∈ treeBranchSubset hG o A (m + 1), x ≠ .root →
      choice x ∈ A m ∧ x ∈ rayRange (choice x).toGeodesicRay)
    {k : ℕ} {r : TreeBoundary hG o} (hrk : r ∈ A k) (u : Set.Ici (0 : ℝ)) :
    (treeRayExhaustionDoubleMetric hG o A hA_mono C hC_pos hC_mono F hF choice hchoice).cross
      (r.toGeodesicRay u) ((F r).toGeodesicRay u) ≤ 4 * C k + 1 := by
  classical
  let x := r.toGeodesicRay u
  have hx_mem : x ∈ treeBranchSubset hG o A (k + 1) := Or.inr ⟨r, hrk, ⟨u, rfl⟩⟩
  have hW_nonneg : ∀ m, 0 ≤ treeLevelWeight C m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ m => dsimp [treeLevelWeight]; linarith [hC_pos m]
  have hcs := csInf_le (treeExhaustionCross_bddBelow (treeRayPush F choice)
    (treeBranchSubset hG o A) hW_nonneg x ((F r).toGeodesicRay u))
    ⟨⟨k + 1, x, hx_mem⟩, rfl⟩
  rw [cross_treeRayExhaustionDoubleMetric]; dsimp only [treeExhaustionCross] at hcs ⊢
  let choice' : RootedTreeSpace hG o → TreeBoundary hG o := fun z ↦ if z = x then r else choice z
  have hchoice' : ∀ z ∈ treeBranchSubset hG o A (k + 1), z ≠ .root →
      choice' z ∈ A k ∧ z ∈ rayRange (choice' z).toGeodesicRay := by
    intro z hz hz0
    by_cases hzx : z = x
    · subst hzx
      simp only [choice', ite_true]
      exact ⟨hrk, ⟨u, rfl⟩⟩
    · simp only [choice', hzx, ite_false]
      exact hchoice k z hz hz0
  have hpush_eq : treeRayPush F choice' x = (F r).toGeodesicRay u := by
    rw [treeRayPush_def]
    dsimp [choice']
    rw [ite_eq_left rfl]
    have hd : x.depth = u.1 := by
      rw [← dist_root_eq_depth, r.toGeodesicRay.dist_base_apply u]
    have hu_eq : (⟨x.depth, x.depth_nonneg⟩ : Set.Ici (0 : ℝ)) = u := Subtype.ext hd
    rw [hu_eq]
  have hdisp := (treeRayMap_almostIsometric_on_branch hG o A F k (hC_pos k) (hF k)
    choice choice' (hchoice k) hchoice').2 x hx_mem
  rw [hpush_eq] at hdisp
  have hw_eq : treeLevelWeight C (k + 1) = 2 * C k := rfl
  have hdist_xx : dist x x = 0 := dist_self x
  linarith

private lemma dist_ray_real_ge_of_not_agree_prefix {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) {r r' : TreeVertexRay hG o} {N : ℕ}
    (hdiff : r' (N + 1) ≠ r (N + 1)) {z : RootedTreeSpace hG o}
    (hz : z ∈ rayRange r'.toGeodesicRay) (t : Set.Ici (0 : ℝ)) :
    t.1 - 2 * (N : ℝ) - 1 ≤ dist (r.toGeodesicRay t) z := by
  let R : ℕ := Nat.ceil t.1
  have ht_le_R : t.1 ≤ (R : ℝ) := Nat.le_ceil t.1
  have hne : r ≠ r' := fun h ↦ hdiff (h ▸ rfl)
  have hc_le : commonPrefixLen r r' ≤ N := by
    by_contra hgt
    push Not at hgt
    have heq := (le_commonPrefixLen_iff_apply_eq hne (N + 1)).mp hgt
    exact hdiff heq.symm
  have hz_eq := eq_toGeodesicRay_depth_of_mem_rayRange hz
  have hdist_R : dist (r.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) z =
      (R : ℝ) + z.depth - 2 * min (R : ℝ) (min z.depth (commonPrefixLen r r' : ℝ)) := by
    rw [← hz_eq, dist_toGeodesicRay_universal hG o hne]
    dsimp only
    rw [hz_eq]
  have hdist_tR : dist (r.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) (r.toGeodesicRay t) =
      (R : ℝ) - t.1 := by
    rw [r.toGeodesicRay.dist_apply]
    exact abs_of_nonneg (sub_nonneg.mpr ht_le_R)
  have htri := dist_triangle (r.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) (r.toGeodesicRay t) z
  rw [hdist_R, hdist_tR] at htri
  let c : ℝ := (commonPrefixLen r r' : ℝ)
  have hc_real : c ≤ (N : ℝ) := Nat.cast_le.mpr hc_le
  have hmin2 : min (R : ℝ) (min z.depth c) ≤ c :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hz0 : 0 ≤ z.depth := z.depth_nonneg
  have hc_def : c = (commonPrefixLen r r' : ℝ) := rfl
  linarith

private lemma tree_exhaustion_notMem_mul_star_mul_eq_zero {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (A : ℕ → Set (TreeBoundary hG o))
    (hA_mono : Monotone A) (hA_closed : ∀ m, IsClosed (A m))
    (C : ℕ → ℝ) (hC_pos : ∀ m, 0 < C m) (hC_mono : Monotone C)
    (hC_ge : ∀ m : ℕ, (m : ℝ) ≤ C m)
    (F : TreeBoundary hG o → TreeBoundary hG o)
    (hF : ∀ m, ∀ r₁ ∈ A m, ∀ r₂ ∈ A m,
      Real.exp (-C m) * dist r₁ r₂ ≤ dist (F r₁) (F r₂) ∧
        dist (F r₁) (F r₂) ≤ Real.exp (C m) * dist r₁ r₂)
    (choice : RootedTreeSpace hG o → TreeBoundary hG o)
    (hchoice : ∀ m, ∀ x ∈ treeBranchSubset hG o A (m + 1), x ≠ .root →
      choice x ∈ A m ∧ x ∈ rayRange (choice x).toGeodesicRay)
    {r : TreeBoundary hG o} (hr : ∀ m, r ∉ A m) :
    raySubsetDoubleMetricClass .root r.toGeodesicRay *
      star (Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o))
        (treeRayExhaustionDoubleMetric hG o A hA_mono C hC_pos hC_mono F hF choice hchoice)) *
      Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o))
        (treeRayExhaustionDoubleMetric hG o A hA_mono C hC_pos hC_mono F hF choice hchoice) =
        0 := by
  classical
  let _ : Nonempty (rayRange r.toGeodesicRay) :=
    (rayRange_nonempty r.toGeodesicRay).to_subtype
  let σ := treeRayExhaustionDoubleMetric hG o A hA_mono C hC_pos hC_mono F hF choice hchoice
  let ρ_r := subsetDoubleMetric (rayRange r.toGeodesicRay) (rayRange_nonempty r.toGeodesicRay)
  let τ : CompatibleDoubleMetric (RootedTreeSpace hG o) := ρ_r.comp σ.inv
  have hmul_eq : raySubsetDoubleMetricClass .root r.toGeodesicRay *
      star (Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) σ) *
      Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) σ =
      Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) τ *
        Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) σ := by
    rw [doubleMetricSemigroup_star_mk, show raySubsetDoubleMetricClass
        (RootedTreeSpace.root : RootedTreeSpace hG o) r.toGeodesicRay =
        Quotient.mk (doubleCoarseSetoid _) ρ_r from
      subsetDoubleMetricClass_def (rayRange r.toGeodesicRay) (rayRange_nonempty r.toGeodesicRay),
      doubleMetricSemigroup_mul_mk]
  rw [hmul_eq, doubleMetricSemigroup_mul_eq_zero_iff τ σ .root]
  have hN_ex : ∀ m : ℕ, ∃ N : ℕ, ∀ r' ∈ A m, r' (N + 1) ≠ r (N + 1) := by
    intro m
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hA_closed m).isOpen_compl r (hr m)
    obtain ⟨N, hN⟩ := exists_nat_gt (-Real.log δ)
    refine ⟨N, fun r' hr'A heq ↦ ?_⟩
    have hdist_lt : dist r' r < δ := by
      have hexp : Real.exp (-(N : ℝ)) < δ := by
        rw [← Real.log_lt_log_iff (Real.exp_pos _) hδ, Real.log_exp]; linarith
      exact ((treeBoundary_dist_lt_exp_iff r' r N).mpr heq).trans hexp
    exact hball (Metric.mem_ball.mpr hdist_lt) hr'A
  choose Nfun hNfun using hN_ex
  let Nbound : ℕ → ℕ := fun m ↦ Nat.recOn m (Nfun 0) fun k prev ↦ max prev (Nfun (k + 1))
  have hN_mono : Monotone Nbound := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
  have hN_ge : ∀ m : ℕ, Nfun m ≤ Nbound m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let φ : ℝ → ℝ := fun t ↦ 8 * max 0 t + 4 * ((Nat.cast (R := ℝ) (Nbound (⌊max 0 t + 1⌋₊ : ℕ)))) + 4
  refine ⟨φ, fun a b hab ↦ ?_, fun x y u ↦ ?_⟩
  · have hmax : max 0 a ≤ max 0 b := max_le_max le_rfl hab
    have hNstep : Nat.cast (R := ℝ) (Nbound (⌊max 0 a + 1⌋₊ : ℕ)) ≤
        Nat.cast (R := ℝ) (Nbound (⌊max 0 b + 1⌋₊ : ℕ)) :=
      Nat.cast_le.mpr (hN_mono (Nat.floor_mono (by linarith)))
    dsimp [φ]
    linarith
  · let M : ℝ := σ.cross x u + τ.cross u y
    have hM_def : M = σ.cross x u + τ.cross u y := rfl
    have hM_nonneg : 0 ≤ M := by linarith [σ.cross_pos x u, τ.cross_pos u y]
    have hM_eq : max 0 M = M := max_eq_right hM_nonneg
    have hlt1 : sInf (Set.range fun z : RootedTreeSpace hG o ↦
        σ.inv.cross u z + 1 + ρ_r.cross z y) < τ.cross u y + 1 / 2 := by
      have hτ : τ.cross u y = sInf (Set.range fun z : RootedTreeSpace hG o ↦
          σ.inv.cross u z + 1 + ρ_r.cross z y) := by
        dsimp [τ]; exact CompatibleDoubleMetric.cross_comp ρ_r σ.inv u y
      linarith
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (csInf_lt_iff
      (CompatibleDoubleMetric.comp_bddBelow ρ_r σ.inv u y) (Set.range_nonempty _)).mp hlt1
    dsimp only at hz
    have hlt2 : sInf (Set.range fun a : rayRange r.toGeodesicRay ↦
        dist z a + 1 + dist (a : RootedTreeSpace hG o) y) < ρ_r.cross z y + 1 / 2 := by
      rw [cross_subsetDoubleMetric]; linarith
    obtain ⟨_, ⟨⟨_, t, rfl⟩, rfl⟩, ht⟩ := (csInf_lt_iff
      (bddBelow_treeRayCross r z y) (Set.range_nonempty _)).mp hlt2
    dsimp only at ht
    have hinv_eq : σ.inv.cross u z = σ.cross z u := rfl
    rw [hinv_eq] at hz
    have hxz : dist x z ≤ M := by
      have := σ.dist_le_cross_add_cross_left x z u
      linarith [hM_def, ρ_r.cross_pos z y]
    have hzt : dist z (r.toGeodesicRay t) ≤ M := by
      linarith [hM_def, σ.cross_pos x u, σ.cross_pos z u,
        dist_nonneg (x := r.toGeodesicRay t) (y := y)]
    have hty : dist (r.toGeodesicRay t) y ≤ M := by
      linarith [hM_def, σ.cross_pos x u, σ.cross_pos z u,
        dist_nonneg (x := z) (y := r.toGeodesicRay t)]
    have hcross_zu : σ.cross z u ≤ M := by
      linarith [hM_def, σ.cross_pos x u, ρ_r.cross_pos z y]
    let m₀ : ℕ := ⌊M + 1⌋₊
    have hlt3 : sInf (Set.range fun p : Σ m : ℕ, treeBranchSubset hG o A m ↦
        dist z p.2.1 + treeLevelWeight C p.1 + 1 + dist (treeRayPush F choice p.2.1) u) <
        σ.cross z u + 1 / 2 := by
      dsimp [σ]; rw [cross_treeRayExhaustionDoubleMetric]
      dsimp only [treeExhaustionCross]; linarith
    have hW_nonneg : ∀ m, 0 ≤ treeLevelWeight C m := fun m ↦ by
      cases m with
      | zero => exact le_rfl
      | succ m => dsimp [treeLevelWeight]; linarith [hC_pos m]
    let _ : Nonempty (Σ m : ℕ, treeBranchSubset hG o A m) := ⟨⟨0, ⟨.root, Set.mem_singleton _⟩⟩⟩
    obtain ⟨_, ⟨⟨m, w, hw⟩, rfl⟩, hw_lt⟩ := (csInf_lt_iff
      (treeExhaustionCross_bddBelow (treeRayPush F choice) (treeBranchSubset hG o A)
        hW_nonneg z u) (Set.range_nonempty _)).mp hlt3
    dsimp only at hw_lt
    have hzw : dist z w ≤ M + 1 := by
      linarith [hcross_zu, hW_nonneg m, dist_nonneg (x := treeRayPush F choice w) (y := u)]
    have htw : dist (r.toGeodesicRay t) w ≤ 2 * M + 1 := by
      have htri := dist_triangle (r.toGeodesicRay t) z w
      rw [dist_comm (r.toGeodesicRay t) z] at htri; linarith
    have ht_le : t.1 ≤ 2 * M + 2 + 2 * Nat.cast (R := ℝ) (Nbound m₀) := by
      cases m with
      | zero =>
        rw [Set.mem_singleton_iff.mp hw, dist_comm, dist_root_eq_depth,
          ← dist_root_eq_depth, r.toGeodesicRay.dist_base_apply t] at htw
        linarith [Nat.cast_nonneg (α := ℝ) (Nbound m₀)]
      | succ i =>
        have hi_le : i ≤ m₀ := by
          have hWi : (i : ℝ) ≤ treeLevelWeight C (i + 1) := by
            dsimp [treeLevelWeight]; have := hC_ge i; have := hC_pos i; linarith
          have hi_lt : (i : ℝ) < M + 1 := by
            linarith [hcross_zu, dist_nonneg (x := z) (y := w),
              dist_nonneg (x := treeRayPush F choice w) (y := u)]
          exact Nat.le_floor hi_lt.le
        rcases hw with rfl | ⟨r', hr'A, hwr'⟩
        · rw [dist_comm, dist_root_eq_depth, ← dist_root_eq_depth,
            r.toGeodesicRay.dist_base_apply t] at htw
          linarith [Nat.cast_nonneg (α := ℝ) (Nbound m₀)]
        · have hr'm₀ : r' ∈ A m₀ := hA_mono hi_le hr'A
          have hd_ge := dist_ray_real_ge_of_not_agree_prefix hG o (hNfun m₀ r' hr'm₀) hwr' t
          have hN_cast : (Nfun m₀ : ℝ) ≤ Nat.cast (R := ℝ) (Nbound m₀) :=
            Nat.cast_le.mpr (hN_ge m₀)
          linarith
    have hx_root : dist x .root ≤ 2 * M + t.1 := by
      have h1 := dist_triangle x z (r.toGeodesicRay t)
      have h2 := dist_triangle x (r.toGeodesicRay t) .root
      rw [r.toGeodesicRay.dist_apply_base t] at h2; linarith
    have hy_root : dist .root y ≤ t.1 + M := by
      have h1 := dist_triangle .root (r.toGeodesicRay t) y
      rw [r.toGeodesicRay.dist_base_apply t] at h1; linarith
    dsimp only [φ]; rw [← hM_def, hM_eq]; dsimp [m₀] at ht_le; linarith

private lemma treeExhaustionDoubleMetric_mem_rightIdealizer {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (A : ℕ → Set (TreeBoundary hG o))
    (hA_mono : Monotone A) (hA_closed : ∀ m, IsClosed (A m))
    (C : ℕ → ℝ) (hC_pos : ∀ m, 0 < C m) (hC_mono : Monotone C)
    (hC_ge : ∀ m : ℕ, (m : ℝ) ≤ C m)
    (F : TreeBoundary hG o → TreeBoundary hG o)
    (hF : ∀ m, ∀ r₁ ∈ A m, ∀ r₂ ∈ A m,
      Real.exp (-C m) * dist r₁ r₂ ≤ dist (F r₁) (F r₂) ∧
        dist (F r₁) (F r₂) ≤ Real.exp (C m) * dist r₁ r₂)
    (choice : RootedTreeSpace hG o → TreeBoundary hG o)
    (hchoice : ∀ m, ∀ x ∈ treeBranchSubset hG o A (m + 1), x ≠ .root →
      choice x ∈ A m ∧ x ∈ rayRange (choice x).toGeodesicRay) :
    Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o))
      (treeRayExhaustionDoubleMetric hG o A hA_mono C hC_pos hC_mono F hF choice hchoice) ∈
      rightIdealizer (rayIdempotentFamily (RootedTreeSpace hG o) .root) := by
  let σ := treeRayExhaustionDoubleMetric hG o A hA_mono C hC_pos hC_mono F hF choice hchoice
  let s : DoubleMetricSemigroup (RootedTreeSpace hG o) := Quotient.mk (doubleCoarseSetoid _) σ
  rintro e ⟨γ, rfl⟩
  let r : TreeBoundary hG o := treeRayEquivVertexRay hG o γ
  have hγ_eq : γ = r.toGeodesicRay := by
    dsimp [r]
    rw [← treeRayEquivVertexRay_symm_apply, Equiv.symm_apply_apply]
  rw [hγ_eq]
  by_cases hr : r ∈ ⋃ m, A m
  · obtain ⟨k, hrk⟩ := Set.mem_iUnion.mp hr
    have hcross : ∀ u : Set.Ici (0 : ℝ),
        σ.cross (r.toGeodesicRay u) ((F r).toGeodesicRay u) ≤ 4 * C k + 1 :=
      tree_cross_ray_le_of_mem_exhaustion hG o A hA_mono C hC_pos hC_mono F hF choice hchoice hrk
    have h3_raw := tree_ray_conj_self_eq_of_cross_ray_le hG o σ.inv (F r) r hcross
    have h3 : raySubsetDoubleMetricClass .root (F r).toGeodesicRay * s * star s =
        raySubsetDoubleMetricClass .root (F r).toGeodesicRay := by
      have hstar_inv : star (Quotient.mk (doubleCoarseSetoid _) σ.inv) = s := star_star s
      rwa [hstar_inv] at h3_raw
    exact Or.inr ⟨tree_ray_conj_self_eq_of_cross_ray_le hG o σ r (F r) hcross,
      raySubsetDoubleMetricClass .root (F r).toGeodesicRay,
      raySubsetDoubleMetricClass_mem_rayIdempotentFamily
        (RootedTreeSpace.root : RootedTreeSpace hG o) (F r).toGeodesicRay,
      tree_ray_intertwine_of_cross_ray_le hG o σ r (F r) hcross, h3⟩
  · left
    exact tree_exhaustion_notMem_mul_star_mul_eq_zero hG o A hA_mono hA_closed
      C hC_pos hC_mono hC_ge F hF choice hchoice fun m hm ↦ hr (Set.mem_iUnion.mpr ⟨m, hm⟩)

private lemma quotient_mk_inv_treeRayExhaustionDoubleMetric {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (A B : ℕ → Set (TreeBoundary hG o))
    (hA_mono : Monotone A) (hB_mono : Monotone B)
    (C : ℕ → ℝ) (hC_pos : ∀ m, 0 < C m) (hC_mono : Monotone C)
    (F F_inv : TreeBoundary hG o → TreeBoundary hG o)
    (hF : ∀ m, ∀ r₁ ∈ A m, ∀ r₂ ∈ A m,
      Real.exp (-C m) * dist r₁ r₂ ≤ dist (F r₁) (F r₂) ∧
        dist (F r₁) (F r₂) ≤ Real.exp (C m) * dist r₁ r₂)
    (hF_inv : ∀ m, ∀ t₁ ∈ B m, ∀ t₂ ∈ B m,
      Real.exp (-C m) * dist t₁ t₂ ≤ dist (F_inv t₁) (F_inv t₂) ∧
        dist (F_inv t₁) (F_inv t₂) ≤ Real.exp (C m) * dist t₁ t₂)
    (hAB : ∀ m, ∀ r ∈ A m, F r ∈ B m ∧ F_inv (F r) = r)
    (hBA : ∀ m, ∀ t ∈ B m, F_inv t ∈ A m ∧ F (F_inv t) = t)
    (choice choice_inv : RootedTreeSpace hG o → TreeBoundary hG o)
    (hchoice : ∀ m, ∀ x ∈ treeBranchSubset hG o A (m + 1), x ≠ .root →
      choice x ∈ A m ∧ x ∈ rayRange (choice x).toGeodesicRay)
    (hchoice_inv : ∀ m, ∀ x ∈ treeBranchSubset hG o B (m + 1), x ≠ .root →
      choice_inv x ∈ B m ∧ x ∈ rayRange (choice_inv x).toGeodesicRay) :
    Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o))
      (treeRayExhaustionDoubleMetric hG o A hA_mono C hC_pos hC_mono F hF choice hchoice).inv =
    Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o))
      (treeRayExhaustionDoubleMetric hG o B hB_mono C hC_pos hC_mono
        F_inv hF_inv choice_inv hchoice_inv) := by
  classical
  let σ := treeRayExhaustionDoubleMetric hG o A hA_mono C hC_pos hC_mono F hF choice hchoice
  let σ' := treeRayExhaustionDoubleMetric hG o B hB_mono C hC_pos hC_mono
    F_inv hF_inv choice_inv hchoice_inv
  have hW_nonneg : ∀ m, 0 ≤ treeLevelWeight C m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ m => dsimp [treeLevelWeight]; linarith [hC_pos m]
  let _ : Nonempty (Σ m : ℕ, treeBranchSubset hG o A m) := ⟨⟨0, ⟨.root, Set.mem_singleton _⟩⟩⟩
  let _ : Nonempty (Σ m : ℕ, treeBranchSubset hG o B m) := ⟨⟨0, ⟨.root, Set.mem_singleton _⟩⟩⟩
  have h1 : ∀ x y : RootedTreeSpace hG o, σ'.cross x y ≤ 2 * σ.inv.cross x y := by
    intro x y
    rw [CompatibleDoubleMetric.cross_inv]
    dsimp [σ, σ']
    rw [cross_treeRayExhaustionDoubleMetric, cross_treeRayExhaustionDoubleMetric]
    dsimp only [treeExhaustionCross]
    have h_le : ∀ p : Σ m : ℕ, treeBranchSubset hG o A m,
        sInf (Set.range fun q : Σ m : ℕ, treeBranchSubset hG o B m ↦
          dist x q.2.1 + treeLevelWeight C q.1 + 1 + dist (treeRayPush F_inv choice_inv q.2.1) y) ≤
        2 * (dist y p.2.1 + treeLevelWeight C p.1 + 1 + dist (treeRayPush F choice p.2.1) x) := by
      intro p
      rcases p with ⟨m, w, hw⟩
      dsimp only
      cases m with
      | zero =>
        rw [Set.mem_singleton_iff.mp hw]
        have hcs := csInf_le (treeExhaustionCross_bddBelow (treeRayPush F_inv choice_inv)
          (treeBranchSubset hG o B) hW_nonneg x y) ⟨⟨0, .root, Set.mem_singleton _⟩, rfl⟩
        dsimp only at hcs
        have hroot1 : treeRayPush F choice .root = .root := treeRayPush_root F choice
        have hroot2 : treeRayPush F_inv choice_inv .root = .root :=
          treeRayPush_root F_inv choice_inv
        rw [hroot2] at hcs
        rw [hroot1]
        have hW0 : treeLevelWeight C 0 = 0 := rfl
        linarith [dist_comm x .root, dist_comm y .root,
          dist_nonneg (x := x) (y := .root), dist_nonneg (x := y) (y := .root)]
      | succ k =>
        by_cases hw0 : w = .root
        · subst hw0
          have hcs := csInf_le (treeExhaustionCross_bddBelow (treeRayPush F_inv choice_inv)
            (treeBranchSubset hG o B) hW_nonneg x y) ⟨⟨0, .root, Set.mem_singleton _⟩, rfl⟩
          dsimp only at hcs
          have hroot1 : treeRayPush F choice .root = .root := treeRayPush_root F choice
          have hroot2 : treeRayPush F_inv choice_inv .root = .root :=
            treeRayPush_root F_inv choice_inv
          rw [hroot2] at hcs
          rw [hroot1]
          have hW0 : treeLevelWeight C 0 = 0 := rfl
          linarith [dist_comm x .root, dist_comm y .root,
            dist_nonneg (x := x) (y := .root), dist_nonneg (x := y) (y := .root),
            hW_nonneg (k + 1)]
        · obtain ⟨hrA, hwr⟩ := hchoice k w hw hw0
          obtain ⟨hFrB, hFinvFr⟩ := hAB k (choice w) hrA
          let z := treeRayPush F choice w
          have hz_mem : z ∈ treeBranchSubset hG o B (k + 1) :=
            Or.inr ⟨F (choice w), hFrB,
              ⟨⟨w.depth, w.depth_nonneg⟩, (treeRayPush_def F choice w).symm⟩⟩
          have hz_depth : z.depth = w.depth := by
            dsimp [z]; rw [treeRayPush_def]
            rw [← dist_root_eq_depth, (F (choice w)).toGeodesicRay.dist_base_apply]
          let choice_inv' : RootedTreeSpace hG o → TreeBoundary hG o :=
            fun u ↦ if u = z then F (choice w) else choice_inv u
          have hchoice_inv' : ∀ u ∈ treeBranchSubset hG o B (k + 1), u ≠ .root →
              choice_inv' u ∈ B k ∧ u ∈ rayRange (choice_inv' u).toGeodesicRay := by
            intro u hu hu0
            by_cases huz : u = z
            · subst huz; simp only [choice_inv']
              exact ⟨hFrB, ⟨⟨w.depth, w.depth_nonneg⟩, (treeRayPush_def F choice w).symm⟩⟩
            · simp only [choice_inv', huz]
              exact hchoice_inv k u hu hu0
          have hpush_inv'_z : treeRayPush F_inv choice_inv' z = w := by
            rw [treeRayPush_def]
            dsimp [choice_inv']
            rw [ite_eq_left rfl, hFinvFr]
            have hu_eq : (⟨z.depth, z.depth_nonneg⟩ : Set.Ici (0 : ℝ)) =
                ⟨w.depth, w.depth_nonneg⟩ := Subtype.ext hz_depth
            rw [hu_eq]
            exact eq_toGeodesicRay_depth_of_mem_rayRange hwr
          have hdisp := (treeRayMap_almostIsometric_on_branch hG o B F_inv k (hC_pos k) (hF_inv k)
            choice_inv choice_inv' (hchoice_inv k) hchoice_inv').2 z hz_mem
          rw [hpush_inv'_z] at hdisp
          have hcs := csInf_le (treeExhaustionCross_bddBelow (treeRayPush F_inv choice_inv)
            (treeBranchSubset hG o B) hW_nonneg x y) ⟨⟨k + 1, z, hz_mem⟩, rfl⟩
          dsimp only at hcs
          have htri_y := dist_triangle (treeRayPush F_inv choice_inv z) w y
          have hW_eq : treeLevelWeight C (k + 1) = 2 * C k := rfl
          rw [dist_comm x z] at hcs
          change sInf (Set.range fun q : Σ m : ℕ, treeBranchSubset hG o B m ↦
            dist x q.2.1 + treeLevelWeight C q.1 + 1 +
              dist (treeRayPush F_inv choice_inv q.2.1) y) ≤
            2 * (dist y w + treeLevelWeight C (k + 1) + 1 + dist z x)
          rw [hW_eq] at hcs ⊢
          linarith [dist_comm w y, dist_nonneg (x := y) (y := w),
            dist_nonneg (x := z) (y := x), hC_pos k]
    have hmul : sInf (Set.range fun q : Σ m : ℕ, treeBranchSubset hG o B m ↦
          dist x q.2.1 + treeLevelWeight C q.1 + 1 +
            dist (treeRayPush F_inv choice_inv q.2.1) y) / 2 ≤
        sInf (Set.range fun p : Σ m : ℕ, treeBranchSubset hG o A m ↦
          dist y p.2.1 + treeLevelWeight C p.1 + 1 + dist (treeRayPush F choice p.2.1) x) :=
      le_csInf (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦ by
        rw [← hp]; have := h_le p; linarith
    linarith
  have h2 : ∀ x y : RootedTreeSpace hG o, σ.inv.cross x y ≤ 2 * σ'.cross x y := by
    intro x y
    rw [CompatibleDoubleMetric.cross_inv]
    dsimp [σ, σ']
    rw [cross_treeRayExhaustionDoubleMetric, cross_treeRayExhaustionDoubleMetric]
    dsimp only [treeExhaustionCross]
    have h_le : ∀ q : Σ m : ℕ, treeBranchSubset hG o B m,
        sInf (Set.range fun p : Σ m : ℕ, treeBranchSubset hG o A m ↦
          dist y p.2.1 + treeLevelWeight C p.1 + 1 + dist (treeRayPush F choice p.2.1) x) ≤
        2 * (dist x q.2.1 + treeLevelWeight C q.1 + 1 +
          dist (treeRayPush F_inv choice_inv q.2.1) y) := by
      intro q
      rcases q with ⟨m, z, hz⟩
      dsimp only
      cases m with
      | zero =>
        rw [Set.mem_singleton_iff.mp hz]
        have hcs := csInf_le (treeExhaustionCross_bddBelow (treeRayPush F choice)
          (treeBranchSubset hG o A) hW_nonneg y x) ⟨⟨0, .root, Set.mem_singleton _⟩, rfl⟩
        dsimp only at hcs
        have hroot1 : treeRayPush F choice .root = .root := treeRayPush_root F choice
        have hroot2 : treeRayPush F_inv choice_inv .root = .root :=
          treeRayPush_root F_inv choice_inv
        rw [hroot1] at hcs
        rw [hroot2]
        have hW0 : treeLevelWeight C 0 = 0 := rfl
        linarith [dist_comm x .root, dist_comm y .root,
          dist_nonneg (x := x) (y := .root), dist_nonneg (x := y) (y := .root)]
      | succ k =>
        by_cases hz0 : z = .root
        · subst hz0
          have hcs := csInf_le (treeExhaustionCross_bddBelow (treeRayPush F choice)
            (treeBranchSubset hG o A) hW_nonneg y x) ⟨⟨0, .root, Set.mem_singleton _⟩, rfl⟩
          dsimp only at hcs
          have hroot1 : treeRayPush F choice .root = .root := treeRayPush_root F choice
          have hroot2 : treeRayPush F_inv choice_inv .root = .root :=
            treeRayPush_root F_inv choice_inv
          rw [hroot1] at hcs
          rw [hroot2]
          have hW0 : treeLevelWeight C 0 = 0 := rfl
          linarith [dist_comm x .root, dist_comm y .root,
            dist_nonneg (x := x) (y := .root), dist_nonneg (x := y) (y := .root),
            hW_nonneg (k + 1)]
        · obtain ⟨htB, hzt⟩ := hchoice_inv k z hz hz0
          obtain ⟨hFinvtA, hFFinvt⟩ := hBA k (choice_inv z) htB
          let w := treeRayPush F_inv choice_inv z
          have hw_mem : w ∈ treeBranchSubset hG o A (k + 1) :=
            Or.inr ⟨F_inv (choice_inv z), hFinvtA,
              ⟨⟨z.depth, z.depth_nonneg⟩, (treeRayPush_def F_inv choice_inv z).symm⟩⟩
          have hw_depth : w.depth = z.depth := by
            dsimp [w]; rw [treeRayPush_def]
            rw [← dist_root_eq_depth, (F_inv (choice_inv z)).toGeodesicRay.dist_base_apply]
          let choice' : RootedTreeSpace hG o → TreeBoundary hG o :=
            fun u ↦ if u = w then F_inv (choice_inv z) else choice u
          have hchoice' : ∀ u ∈ treeBranchSubset hG o A (k + 1), u ≠ .root →
              choice' u ∈ A k ∧ u ∈ rayRange (choice' u).toGeodesicRay := by
            intro u hu hu0
            by_cases huw : u = w
            · subst huw; simp only [choice']
              exact ⟨hFinvtA, ⟨⟨z.depth, z.depth_nonneg⟩,
                (treeRayPush_def F_inv choice_inv z).symm⟩⟩
            · simp only [choice', huw]
              exact hchoice k u hu hu0
          have hpush'_w : treeRayPush F choice' w = z := by
            rw [treeRayPush_def]
            dsimp [choice']
            rw [ite_eq_left rfl, hFFinvt]
            have hu_eq : (⟨w.depth, w.depth_nonneg⟩ : Set.Ici (0 : ℝ)) =
                ⟨z.depth, z.depth_nonneg⟩ := Subtype.ext hw_depth
            rw [hu_eq]
            exact eq_toGeodesicRay_depth_of_mem_rayRange hzt
          have hdisp := (treeRayMap_almostIsometric_on_branch hG o A F k (hC_pos k) (hF k)
            choice choice' (hchoice k) hchoice').2 w hw_mem
          rw [hpush'_w] at hdisp
          have hcs := csInf_le (treeExhaustionCross_bddBelow (treeRayPush F choice)
            (treeBranchSubset hG o A) hW_nonneg y x) ⟨⟨k + 1, w, hw_mem⟩, rfl⟩
          dsimp only at hcs
          have htri_x := dist_triangle (treeRayPush F choice w) z x
          have hW_eq : treeLevelWeight C (k + 1) = 2 * C k := rfl
          rw [dist_comm y w] at hcs
          change sInf (Set.range fun p : Σ m : ℕ, treeBranchSubset hG o A m ↦
            dist y p.2.1 + treeLevelWeight C p.1 + 1 + dist (treeRayPush F choice p.2.1) x) ≤
            2 * (dist x z + treeLevelWeight C (k + 1) + 1 + dist w y)
          rw [hW_eq] at hcs ⊢
          linarith [dist_comm z x, dist_nonneg (x := x) (y := z),
            dist_nonneg (x := w) (y := y), hC_pos k]
    have hmul : sInf (Set.range fun p : Σ m : ℕ, treeBranchSubset hG o A m ↦
          dist y p.2.1 + treeLevelWeight C p.1 + 1 + dist (treeRayPush F choice p.2.1) x) / 2 ≤
        sInf (Set.range fun q : Σ m : ℕ, treeBranchSubset hG o B m ↦
          dist x q.2.1 + treeLevelWeight C q.1 + 1 + dist (treeRayPush F_inv choice_inv q.2.1) y) :=
      le_csInf (Set.range_nonempty _) fun _ ⟨q, hq⟩ ↦ by
        rw [← hq]; have := h_le q; linarith
    linarith
  refine Quotient.sound ?_; change DoubleCoarseEquiv σ.inv σ'
  rw [doubleCoarseEquiv_iff_cross]
  exact ⟨fun u ↦ 2 * u, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨h2 x y, h1 x y⟩⟩

private structure TreeRaySectionData {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (p : PartialLocallyBiLipschitz (TreeBoundary hG o)) where
  A : ℕ → Set (TreeBoundary hG o)
  B : ℕ → Set (TreeBoundary hG o)
  hA_mono : Monotone A
  hA_closed : ∀ m, IsClosed (A m)
  hdom_eq : p.1.dom = ⋃ m, A m
  hB_mono : Monotone B
  hB_closed : ∀ m, IsClosed (B m)
  C : ℕ → ℝ
  hC_pos : ∀ m, 0 < C m
  hC_mono : Monotone C
  hC_ge : ∀ m : ℕ, (m : ℝ) ≤ C m
  F : TreeBoundary hG o → TreeBoundary hG o
  F_inv : TreeBoundary hG o → TreeBoundary hG o
  hF : ∀ m, ∀ r₁ ∈ A m, ∀ r₂ ∈ A m,
    Real.exp (-C m) * dist r₁ r₂ ≤ dist (F r₁) (F r₂) ∧
      dist (F r₁) (F r₂) ≤ Real.exp (C m) * dist r₁ r₂
  hF_inv : ∀ m, ∀ t₁ ∈ B m, ∀ t₂ ∈ B m,
    Real.exp (-C m) * dist t₁ t₂ ≤ dist (F_inv t₁) (F_inv t₂) ∧
      dist (F_inv t₁) (F_inv t₂) ≤ Real.exp (C m) * dist t₁ t₂
  hAB : ∀ m, ∀ r ∈ A m, F r ∈ B m ∧ F_inv (F r) = r
  hBA : ∀ m, ∀ t ∈ B m, F_inv t ∈ A m ∧ F (F_inv t) = t
  hF_rel : ∀ {r t : TreeBoundary hG o}, t ∈ p.1.toPEquiv r → F r = t
  choice : RootedTreeSpace hG o → TreeBoundary hG o
  choice_inv : RootedTreeSpace hG o → TreeBoundary hG o
  hchoice : ∀ m, ∀ x ∈ treeBranchSubset hG o A (m + 1), x ≠ .root →
    choice x ∈ A m ∧ x ∈ rayRange (choice x).toGeodesicRay
  hchoice_inv : ∀ m, ∀ x ∈ treeBranchSubset hG o B (m + 1), x ≠ .root →
    choice_inv x ∈ B m ∧ x ∈ rayRange (choice_inv x).toGeodesicRay

private noncomputable def buildTreeRaySectionData {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (p : PartialLocallyBiLipschitz (TreeBoundary hG o))
    (hdom : p.1.dom.Nonempty) : TreeRaySectionData hG o p := by
  classical
  let r₀ : TreeBoundary hG o := Classical.choose hdom
  have hp_ex := isLocallyBiLipschitz_iff.mp p.2
  let A := Classical.choose hp_ex
  let B := Classical.choose (Classical.choose_spec hp_ex)
  have hspec := Classical.choose_spec (Classical.choose_spec hp_ex)
  obtain ⟨hA_mono, hA_closed, hdom_eq, hB_mono, hB_closed, _, hbiLip⟩ := hspec
  let K_raw : ℕ → ℝ := fun m ↦ Classical.choose (hbiLip m)
  have hK_spec : ∀ m, 1 < K_raw m ∧
      (∀ r ∈ A m, ∃ t ∈ B m, t ∈ p.1.toPEquiv r) ∧
      (∀ t ∈ B m, ∃ r ∈ A m, t ∈ p.1.toPEquiv r) ∧
      (∀ r₁ ∈ A m, ∀ t₁, t₁ ∈ p.1.toPEquiv r₁ →
        ∀ r₂ ∈ A m, ∀ t₂, t₂ ∈ p.1.toPEquiv r₂ →
          (K_raw m)⁻¹ * dist r₁ r₂ ≤ dist t₁ t₂ ∧ dist t₁ t₂ ≤ K_raw m * dist r₁ r₂) :=
    fun m ↦ Classical.choose_spec (hbiLip m)
  let C : ℕ → ℝ := fun m ↦ Nat.recOn m (max 1 (Real.log (K_raw 0)))
    fun k prev ↦ max (prev + 1) (Real.log (K_raw (k + 1)))
  have hC_ge_one : ∀ m : ℕ, 1 ≤ C m := fun m ↦ by
    induction m with
    | zero => exact le_max_left _ _
    | succ k ih => exact le_trans (by linarith) (le_max_left _ _)
  have hC_pos : ∀ m : ℕ, 0 < C m := fun m ↦ lt_of_lt_of_le zero_lt_one (hC_ge_one m)
  have hC_mono : Monotone C := monotone_nat_of_le_succ fun k ↦
    le_trans (by linarith) (le_max_left _ _)
  have hC_ge : ∀ m : ℕ, (m : ℝ) ≤ C m := fun m ↦ by
    induction m with
    | zero => push_cast; exact le_trans zero_le_one (hC_ge_one 0)
    | succ k ih =>
      have hstep : C k + 1 ≤ C (k + 1) := le_max_left _ _
      push_cast; linarith
  have hlog_le : ∀ m : ℕ, Real.log (K_raw m) ≤ C m := fun m ↦ by
    cases m with
    | zero => exact le_max_right _ _
    | succ k => exact le_max_right _ _
  let F : TreeBoundary hG o → TreeBoundary hG o := fun r ↦
    if hr : ∃ t, t ∈ p.1.toPEquiv r then Classical.choose hr else r₀
  let F_inv : TreeBoundary hG o → TreeBoundary hG o := fun t ↦
    if ht : ∃ r, t ∈ p.1.toPEquiv r then Classical.choose ht else r₀
  have hF_rel : ∀ {r t : TreeBoundary hG o}, t ∈ p.1.toPEquiv r → F r = t := fun {r t} hrt ↦ by
    have hex : ∃ t', t' ∈ p.1.toPEquiv r := ⟨t, hrt⟩
    dsimp [F]; rw [dite_eq_left hex]
    exact Option.some.inj ((Option.mem_def.mp (Classical.choose_spec hex)).symm.trans
      (Option.mem_def.mp hrt))
  have hFinv_rel : ∀ {r t : TreeBoundary hG o}, t ∈ p.1.toPEquiv r → F_inv t = r :=
    fun {r t} hrt ↦ by
      have hex : ∃ r', t ∈ p.1.toPEquiv r' := ⟨r, hrt⟩
      dsimp [F_inv]; rw [dite_eq_left hex]
      exact PEquiv.inj p.1.toPEquiv (Classical.choose_spec hex) hrt
  have hAB : ∀ m, ∀ r ∈ A m, F r ∈ B m ∧ F_inv (F r) = r := fun m r hrA ↦ by
    obtain ⟨t, htB, hrt⟩ := (hK_spec m).2.1 r hrA
    rw [hF_rel hrt, hFinv_rel hrt]; exact ⟨htB, rfl⟩
  have hBA : ∀ m, ∀ t ∈ B m, F_inv t ∈ A m ∧ F (F_inv t) = t := fun m t htB ↦ by
    obtain ⟨r, hrA, hrt⟩ := (hK_spec m).2.2.1 t htB
    rw [hFinv_rel hrt, hF_rel hrt]; exact ⟨hrA, rfl⟩
  have hF : ∀ m, ∀ r₁ ∈ A m, ∀ r₂ ∈ A m,
      Real.exp (-C m) * dist r₁ r₂ ≤ dist (F r₁) (F r₂) ∧
        dist (F r₁) (F r₂) ≤ Real.exp (C m) * dist r₁ r₂ := by
    intro m r₁ hr₁ r₂ hr₂
    obtain ⟨t₁, _, hrt₁⟩ := (hK_spec m).2.1 r₁ hr₁
    obtain ⟨t₂, _, hrt₂⟩ := (hK_spec m).2.1 r₂ hr₂
    rw [hF_rel hrt₁, hF_rel hrt₂]
    obtain ⟨hlo, hhi⟩ := (hK_spec m).2.2.2 r₁ hr₁ t₁ hrt₁ r₂ hr₂ t₂ hrt₂
    have hK_pos : 0 < K_raw m := lt_trans zero_lt_one (hK_spec m).1
    have hK_le : K_raw m ≤ Real.exp (C m) :=
      (Real.log_le_iff_le_exp hK_pos).mp (hlog_le m)
    have hK_inv_ge : Real.exp (-C m) ≤ (K_raw m)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ hK_pos hK_le
    exact ⟨(mul_le_mul_of_nonneg_right hK_inv_ge dist_nonneg).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right hK_le dist_nonneg)⟩
  have hF_inv : ∀ m, ∀ t₁ ∈ B m, ∀ t₂ ∈ B m,
      Real.exp (-C m) * dist t₁ t₂ ≤ dist (F_inv t₁) (F_inv t₂) ∧
        dist (F_inv t₁) (F_inv t₂) ≤ Real.exp (C m) * dist t₁ t₂ := by
    intro m t₁ ht₁ t₂ ht₂
    obtain ⟨r₁, hr₁, hrt₁⟩ := (hK_spec m).2.2.1 t₁ ht₁
    obtain ⟨r₂, hr₂, hrt₂⟩ := (hK_spec m).2.2.1 t₂ ht₂
    rw [hFinv_rel hrt₁, hFinv_rel hrt₂]
    obtain ⟨hlo, hhi⟩ := (hK_spec m).2.2.2 r₁ hr₁ t₁ hrt₁ r₂ hr₂ t₂ hrt₂
    have hK_pos : 0 < K_raw m := lt_trans zero_lt_one (hK_spec m).1
    have hK_le : K_raw m ≤ Real.exp (C m) :=
      (Real.log_le_iff_le_exp hK_pos).mp (hlog_le m)
    have hK_inv_ge : Real.exp (-C m) ≤ (K_raw m)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ hK_pos hK_le
    refine ⟨?_, ?_⟩
    · have h1 : (K_raw m)⁻¹ * dist t₁ t₂ ≤ dist r₁ r₂ := by
        have := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hK_pos.le)
        rwa [inv_mul_cancel_left₀ hK_pos.ne'] at this
      exact (mul_le_mul_of_nonneg_right hK_inv_ge dist_nonneg).trans h1
    · have h1 : dist r₁ r₂ ≤ K_raw m * dist t₁ t₂ := by
        have := mul_le_mul_of_nonneg_left hlo hK_pos.le
        rwa [mul_inv_cancel_left₀ hK_pos.ne'] at this
      exact h1.trans (mul_le_mul_of_nonneg_right hK_le dist_nonneg)
  let choice : RootedTreeSpace hG o → TreeBoundary hG o := fun x ↦
    if hx : ∃ m : ℕ, ∃ r ∈ A m, x ∈ rayRange r.toGeodesicRay then
      Classical.choose (Nat.find_spec hx)
    else r₀
  have hchoice : ∀ m, ∀ x ∈ treeBranchSubset hG o A (m + 1), x ≠ .root →
      choice x ∈ A m ∧ x ∈ rayRange (choice x).toGeodesicRay := by
    intro m x hx hx0
    rcases hx with rfl | ⟨r, hrA, hxr⟩
    · exact absurd rfl hx0
    · have hex : ∃ k : ℕ, ∃ r' ∈ A k, x ∈ rayRange r'.toGeodesicRay := ⟨m, r, hrA, hxr⟩
      dsimp [choice]; rw [dite_eq_left hex]
      have hm₀ : Nat.find hex ≤ m := Nat.find_min' hex ⟨r, hrA, hxr⟩
      obtain ⟨hr_m₀, hxr₀⟩ := Classical.choose_spec (Nat.find_spec hex)
      exact ⟨hA_mono hm₀ hr_m₀, hxr₀⟩
  let choice_inv : RootedTreeSpace hG o → TreeBoundary hG o := fun x ↦
    if hx : ∃ m : ℕ, ∃ t ∈ B m, x ∈ rayRange t.toGeodesicRay then
      Classical.choose (Nat.find_spec hx)
    else r₀
  have hchoice_inv : ∀ m, ∀ x ∈ treeBranchSubset hG o B (m + 1), x ≠ .root →
      choice_inv x ∈ B m ∧ x ∈ rayRange (choice_inv x).toGeodesicRay := by
    intro m x hx hx0
    rcases hx with rfl | ⟨t, htB, hxt⟩
    · exact absurd rfl hx0
    · have hex : ∃ k : ℕ, ∃ t' ∈ B k, x ∈ rayRange t'.toGeodesicRay := ⟨m, t, htB, hxt⟩
      dsimp [choice_inv]; rw [dite_eq_left hex]
      have hm₀ : Nat.find hex ≤ m := Nat.find_min' hex ⟨t, htB, hxt⟩
      obtain ⟨ht_m₀, hxt₀⟩ := Classical.choose_spec (Nat.find_spec hex)
      exact ⟨hB_mono hm₀ ht_m₀, hxt₀⟩
  exact ⟨A, B, hA_mono, hA_closed, hdom_eq, hB_mono, hB_closed, C, hC_pos, hC_mono, hC_ge,
    F, F_inv, hF, hF_inv, hAB, hBA, hF_rel, choice, choice_inv, hchoice, hchoice_inv⟩

private noncomputable def buildTreeRaySectionDoubleMetric {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (p : PartialLocallyBiLipschitz (TreeBoundary hG o))
    (hdom : p.1.dom.Nonempty) : CompatibleDoubleMetric (RootedTreeSpace hG o) :=
  let d := buildTreeRaySectionData hG o p hdom
  treeRayExhaustionDoubleMetric hG o d.A d.hA_mono d.C d.hC_pos d.hC_mono d.F d.hF
    d.choice d.hchoice

/-- **Theorem 6.2 (right inverse section)**: explicit right inverse
$\chi : \mathrm{PBLBL}(\partial X) \to M(X)_r$ constructed via formula (6.1) from the nested
closed exhaustions $(A_m)$, $(B_m)$ of a locally bi-Lipschitz partial bijection on
$\partial X$. -/
noncomputable def treeRaySection {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (p : PartialLocallyBiLipschitz (TreeBoundary hG o)) :
    RayDoubleMetricSubsemigroup (RootedTreeSpace hG o) .root := by
  classical
  by_cases hdom : p.1.dom.Nonempty
  · let d := buildTreeRaySectionData hG o p hdom
    refine ⟨Quotient.mk (doubleCoarseSetoid _) (buildTreeRaySectionDoubleMetric hG o p hdom), ?_⟩
    change Quotient.mk (doubleCoarseSetoid _)
      (buildTreeRaySectionDoubleMetric hG o p hdom) ∈
      rayDoubleMetricSemigroup (RootedTreeSpace hG o) .root
    rw [mem_rayDoubleMetricSemigroup_iff]
    refine ⟨treeExhaustionDoubleMetric_mem_rightIdealizer hG o d.A d.hA_mono d.hA_closed
      d.C d.hC_pos d.hC_mono d.hC_ge d.F d.hF d.choice d.hchoice, ?_⟩
    dsimp [buildTreeRaySectionDoubleMetric]
    rw [doubleMetricSemigroup_star_mk,
      quotient_mk_inv_treeRayExhaustionDoubleMetric hG o d.A d.B d.hA_mono d.hB_mono
        d.C d.hC_pos d.hC_mono d.F d.F_inv d.hF d.hF_inv d.hAB d.hBA
        d.choice d.choice_inv d.hchoice d.hchoice_inv]
    exact treeExhaustionDoubleMetric_mem_rightIdealizer hG o d.B d.hB_mono d.hB_closed
      d.C d.hC_pos d.hC_mono d.hC_ge d.F_inv d.hF_inv d.choice_inv d.hchoice_inv
  · exact ⟨0, zero_mem_idempotentSubsemigroup
      (rayIdempotentFamily (RootedTreeSpace hG o) .root)
      (isIdempotentFamily_rayIdempotentFamily (RootedTreeSpace hG o) .root)⟩

/-- **Theorem 6.2 (splitting identity)**: $\psi(\chi(p)) = p$ for every
$p \in \mathrm{PBLBL}(\partial X)$. -/
theorem treeRayForwardHom_comp_section {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (p : PartialLocallyBiLipschitz (TreeBoundary hG o)) :
    treeRayForwardHom hG o (treeRaySection hG o p) = p := by
  classical
  by_cases hdom : p.1.dom.Nonempty
  · obtain ⟨d, hd_def⟩ : ∃ d, d = buildTreeRaySectionData hG o p hdom := ⟨_, rfl⟩
    let σ := treeRayExhaustionDoubleMetric hG o d.A d.hA_mono d.C d.hC_pos d.hC_mono d.F d.hF
      d.choice d.hchoice
    have hσ_eq : buildTreeRaySectionDoubleMetric hG o p hdom = σ := by
      dsimp [buildTreeRaySectionDoubleMetric]; rw [← hd_def]
    have hsec_val : (treeRaySection hG o p).1 = Quotient.mk (doubleCoarseSetoid _) σ := by
      dsimp [treeRaySection]; rw [dite_eq_left hdom]; exact congrArg _ hσ_eq
    apply PartialLocallyBiLipschitz.ext
    apply PartialBijection.ext_mem_iff
    intro r t
    rw [coe_treeRayForwardHom, mem_toPEquiv_treeRayToPartialBijection_iff, hsec_val]
    constructor
    · rintro ⟨hv_act, hse, hfs⟩
      have hr_dom : r ∈ p.1.dom := by
        by_contra hr_not_dom
        have h0 : raySubsetDoubleMetricClass .root r.toGeodesicRay *
            star (Quotient.mk (doubleCoarseSetoid _) σ) *
            Quotient.mk (doubleCoarseSetoid _) σ = 0 :=
          tree_exhaustion_notMem_mul_star_mul_eq_zero hG o d.A d.hA_mono d.hA_closed
            d.C d.hC_pos d.hC_mono d.hC_ge d.F d.hF d.choice d.hchoice
            fun m hm ↦ hr_not_dom (d.hdom_eq ▸ Set.mem_iUnion.mpr ⟨m, hm⟩)
        rw [hv_act] at h0
        exact raySubsetDoubleMetricClass_ne_zero
          (RootedTreeSpace.root : RootedTreeSpace hG o) r.toGeodesicRay h0
      obtain ⟨t₀, ht₀⟩ := PartialBijection.mem_dom_iff.mp hr_dom
      obtain ⟨k, hrk⟩ := Set.mem_iUnion.mp (d.hdom_eq ▸ hr_dom)
      have hcross₀ : ∀ u : Set.Ici (0 : ℝ),
          σ.cross (r.toGeodesicRay u) (t₀.toGeodesicRay u) ≤ 4 * d.C k + 1 := by
        rw [← d.hF_rel ht₀]
        exact tree_cross_ray_le_of_mem_exhaustion hG o d.A d.hA_mono d.C d.hC_pos d.hC_mono
          d.F d.hF d.choice d.hchoice hrk
      have hfs₀_raw := tree_ray_conj_self_eq_of_cross_ray_le hG o σ.inv t₀ r hcross₀
      have hstar_inv : star (Quotient.mk (doubleCoarseSetoid _) σ.inv) =
          Quotient.mk (doubleCoarseSetoid _) σ :=
        star_star (Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) σ)
      rw [hstar_inv] at hfs₀_raw
      have h_id1 : raySubsetDoubleMetricClass
          (RootedTreeSpace.root : RootedTreeSpace hG o) t.toGeodesicRay ∈
          InverseSemigroup.idempotents (DoubleMetricSemigroup (RootedTreeSpace hG o)) :=
        raySubsetDoubleMetricClass_mem_idempotents
          (RootedTreeSpace.root : RootedTreeSpace hG o) t.toGeodesicRay
      have h_id2 : raySubsetDoubleMetricClass
          (RootedTreeSpace.root : RootedTreeSpace hG o) t₀.toGeodesicRay ∈
          InverseSemigroup.idempotents (DoubleMetricSemigroup (RootedTreeSpace hG o)) :=
        raySubsetDoubleMetricClass_mem_idempotents
          (RootedTreeSpace.root : RootedTreeSpace hG o) t₀.toGeodesicRay
      have hray_eq : t.toGeodesicRay = t₀.toGeodesicRay :=
        uniqueRayRepresentatives_rootedTreeSpace hG o t.toGeodesicRay t₀.toGeodesicRay
          (rayEquiv_iff_raySubsetDoubleMetricClass_eq.mpr
            (eq_of_mul_idempotent_eq h_id1 h_id2 ⟨hse, hfs⟩
              ⟨tree_ray_intertwine_of_cross_ray_le hG o σ r t₀ hcross₀, hfs₀_raw⟩))
      have ht_eq : t = t₀ := by
        rw [← treeRayEquivVertexRay_toGeodesicRay hG o t,
          ← treeRayEquivVertexRay_toGeodesicRay hG o t₀, hray_eq]
      rwa [ht_eq]
    · intro hrt
      have hr_dom : r ∈ p.1.dom := PartialBijection.mem_dom_iff.mpr ⟨t, hrt⟩
      obtain ⟨k, hrk⟩ := Set.mem_iUnion.mp (d.hdom_eq ▸ hr_dom)
      have hcross : ∀ u : Set.Ici (0 : ℝ),
          σ.cross (r.toGeodesicRay u) (t.toGeodesicRay u) ≤ 4 * d.C k + 1 := by
        rw [← d.hF_rel hrt]
        exact tree_cross_ray_le_of_mem_exhaustion hG o d.A d.hA_mono d.C d.hC_pos d.hC_mono
          d.F d.hF d.choice d.hchoice hrk
      refine ⟨tree_ray_conj_self_eq_of_cross_ray_le hG o σ r t hcross,
        tree_ray_intertwine_of_cross_ray_le hG o σ r t hcross, ?_⟩
      have hfs_raw := tree_ray_conj_self_eq_of_cross_ray_le hG o σ.inv t r hcross
      have hstar_inv : star (Quotient.mk (doubleCoarseSetoid _) σ.inv) =
          Quotient.mk (doubleCoarseSetoid _) σ :=
        star_star (Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) σ)
      rwa [hstar_inv] at hfs_raw
  · have hsec0 : treeRaySection hG o p =
        ⟨0, zero_mem_idempotentSubsemigroup
          (rayIdempotentFamily (RootedTreeSpace hG o) .root)
          (isIdempotentFamily_rayIdempotentFamily (RootedTreeSpace hG o) .root)⟩ := by
      dsimp [treeRaySection]; rw [dite_eq_right hdom]
    rw [hsec0, treeRayForwardHom_zero]
    apply PartialLocallyBiLipschitz.ext
    apply PartialBijection.ext_mem_iff
    intro r t
    simp only [PartialLocallyBiLipschitz.coe_zero, PartialBijection.toPEquiv_zero,
      PEquiv.bot_apply, Option.mem_def, reduceCtorEq, false_iff]
    intro hrt
    exact hdom ⟨r, PartialBijection.mem_dom_iff.mpr ⟨t, hrt⟩⟩

/-- **Theorem 6.2 (surjectivity)**: the semigroup homomorphism
$\psi : M(X)_r \to \mathrm{PBLBL}(\partial X)$ is surjective for every rooted tree $(G, o)$. -/
theorem treeRayForwardHom_surjective {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) :
    Function.Surjective (treeRayForwardHom hG o) :=
  fun p ↦ ⟨treeRaySection hG o p, treeRayForwardHom_comp_section hG o p⟩

end Theorem62

end Papers.arxiv_2212_01863
