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

public import PaperLib.Combinatorics.SimpleGraph.TreeBoundary
public import Papers.arxiv_2212_01863.TreeRayEvaluation

import Mathlib.Tactic

/-!
# Evaluation of $M([0, \infty))_r$ and $M(\mathbb{R})_r$

Formalization of Corollary 6.4 of V. Manuilov, *Inverse semigroups of metrics on doubles related
to certain subsets* (`arXiv:2212.01863v1`, standard Lean axioms):

- `Papers.arxiv_2212_01863.rayDoubleMetricSubsemigroup_Ici_zero_eq_zero_or_one` and
  `Papers.arxiv_2212_01863.rayDoubleMetricSubsemigroup_Ici_zero_zero_ne_one`:
  for $X = [0, \infty)$ with basepoint $0$, $M([0, \infty))_r = \{0, 1\}$ with `0 ≠ 1`.
- `Papers.arxiv_2212_01863.rootedTreeSpace_hasseInt_isometry_real`: basepoint-preserving
  isometry `RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ) ≃ᵢ ℝ`.
- `Papers.arxiv_2212_01863.rayDoubleMetricSubsemigroup_real_mulEquiv_partialBijection_bool` and
  `Papers.arxiv_2212_01863.rayDoubleMetricSubsemigroup_real_mulEquiv_partialBijection_fin_two`:
  multiplicative inverse semigroup isomorphism
  $M(\mathbb{R})_r \cong \mathrm{PB}(\mathrm{Bool}) \cong \mathrm{PB}(\{0, 1\})$.

## Main declarations

- `Papers.arxiv_2212_01863.geodesicRay_Ici_zero_unique`,
  `Papers.arxiv_2212_01863.rayRange_Ici_zero_eq_univ`,
  `Papers.arxiv_2212_01863.raySubsetDoubleMetricClass_Ici_zero_eq_one`,
  `Papers.arxiv_2212_01863.rayDoubleMetricSubsemigroup_Ici_zero_eq_zero_or_one`,
  `Papers.arxiv_2212_01863.rayDoubleMetricSubsemigroup_Ici_zero_zero_ne_one`
- `Papers.arxiv_2212_01863.rootedTreeSpace_hasseInt_isometry_real`
- `Papers.arxiv_2212_01863.rayDoubleMetricSubsemigroup_real_mulEquiv_partialBijection_bool`,
  `Papers.arxiv_2212_01863.rayDoubleMetricSubsemigroup_real_mulEquiv_partialBijection_fin_two`

## Source correspondence

- `main.tex`, Section 6 (lines 523–529, Corollary 6.4).
-/

public section

namespace Papers.arxiv_2212_01863

/-! ### 1. Ray Subsemigroup of $[0, \infty)$ -/

section HalfLineRaySemigroup

private lemma geodesicRay_Ici_zero_eq_id
    (r : Metric.GeodesicRay (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))) :
    ∀ t : Set.Ici (0 : ℝ), r t = t := by
  intro t
  have h1 : dist (r t) ⟨0, le_rfl⟩ = t.1 := by simp
  rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (r t).2] at h1
  exact Subtype.ext h1

/-- The half-line $[0, \infty)$ has a unique geodesic ray starting at `0`, namely the identity
map $t \mapsto t$. -/
theorem geodesicRay_Ici_zero_unique
    (r₁ r₂ : Metric.GeodesicRay (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))) :
    r₁ = r₂ :=
  Metric.GeodesicRay.ext fun t ↦
    (geodesicRay_Ici_zero_eq_id r₁ t).trans (geodesicRay_Ici_zero_eq_id r₂ t).symm

/-- Every geodesic ray from `0` in $[0, \infty)$ has range equal to `Set.univ`. -/
theorem rayRange_Ici_zero_eq_univ
    (r : Metric.GeodesicRay (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))) :
    rayRange r = Set.univ := by
  ext x; simp only [mem_rayRange_iff, Set.mem_univ, iff_true]
  exact ⟨x, geodesicRay_Ici_zero_eq_id r x⟩

/-- Every ray idempotent on $[0, \infty)$ at `0` equals `1 : DoubleMetricSemigroup [0, ∞)`. -/
theorem raySubsetDoubleMetricClass_Ici_zero_eq_one
    (r : Metric.GeodesicRay (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))) :
    raySubsetDoubleMetricClass (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) r = 1 := by
  rw [← subsetDoubleMetricClass_univ_eq_one (X := Set.Ici (0 : ℝ))]
  have h : rayRange r = Set.univ := rayRange_Ici_zero_eq_univ r
  have hne := rayRange_nonempty r
  change subsetDoubleMetricClass (rayRange r) hne =
    subsetDoubleMetricClass Set.univ Set.univ_nonempty
  revert hne
  rw [h]
  intro hne
  rfl

private lemma one_ne_zero_Ici_zero :
    (1 : DoubleMetricSemigroup (Set.Ici (0 : ℝ))) ≠ 0 := by
  let x₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
  let idRay : Metric.GeodesicRay x₀ :=
    ⟨ContinuousMap.id _, rfl, fun _ _ ↦ rfl⟩
  rw [← raySubsetDoubleMetricClass_Ici_zero_eq_one idRay]
  exact raySubsetDoubleMetricClass_ne_zero x₀ idRay

private lemma doubleMetric_eq_one_of_cross_diag_le {X : Type*} [MetricSpace X]
    (ρ : CompatibleDoubleMetric X) {C : ℝ} (hdiag : ∀ x : X, ρ.cross x x ≤ C) :
    Quotient.mk (doubleCoarseSetoid X) ρ = 1 := by
  rw [doubleMetricSemigroup_one_eq, Quotient.eq]
  change DoubleCoarseEquiv ρ (idDoubleMetric X)
  rw [doubleCoarseEquiv_iff_cross]
  refine ⟨fun t ↦ t + C + 1, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩
  · rw [cross_idDoubleMetric]
    have hle := ρ.cross_le_dist_add_cross x y y
    have hdiag_y := hdiag y
    linarith
  · rw [cross_idDoubleMetric]
    have hle := ρ.dist_le_cross_add_cross_left x y y
    have hdiag_y := hdiag y
    linarith

/-- **Corollary 6.4 (part 1)**: For $X = [0, \infty)$ with basepoint $0$, every element of the ray
inverse subsemigroup $M([0, \infty))_r$ equals `0` or `1` (embedded in $M([0, \infty))$). -/
theorem rayDoubleMetricSubsemigroup_Ici_zero_eq_zero_or_one
    (s : RayDoubleMetricSubsemigroup (Set.Ici (0 : ℝ)) ⟨0, le_rfl⟩) :
    s.1 = 0 ∨ s.1 = 1 := by
  let x₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
  let idRay : Metric.GeodesicRay x₀ := ⟨ContinuousMap.id _, rfl, fun _ _ ↦ rfl⟩
  have hid_mem : (1 : DoubleMetricSemigroup (Set.Ici (0 : ℝ))) ∈
      rayIdempotentFamily (Set.Ici (0 : ℝ)) x₀ :=
    ⟨idRay, raySubsetDoubleMetricClass_Ici_zero_eq_one idRay⟩
  rcases (mem_rayDoubleMetricSemigroup_iff.mp s.2).1 1 hid_mem with h0 | ⟨_, f, hf, _, hfs⟩
  · left
    rw [IsOneIdentity.one_mul] at h0
    calc s.1 = s.1 * (star s.1 * s.1) := by
          rw [← mul_assoc]; exact (InverseSemigroup.mul_star_mul_self s.1).symm
      _ = s.1 * 0 := by rw [h0]
      _ = 0 := IsZeroAbsorbing.mul_zero s.1
  · right
    rcases hf with ⟨r, rfl⟩
    rw [raySubsetDoubleMetricClass_Ici_zero_eq_one, IsOneIdentity.one_mul] at hfs
    obtain ⟨ρ, hρ⟩ := Quotient.exists_rep s.1
    have hne : raySubsetDoubleMetricClass x₀ idRay * star s.1 * s.1 ≠ 0 := by
      intro hzero
      have hss : s.1 * star s.1 = 1 := hfs
      rw [raySubsetDoubleMetricClass_Ici_zero_eq_one, IsOneIdentity.one_mul] at hzero
      have hs0 : s.1 = 0 := by
        calc s.1 = s.1 * (star s.1 * s.1) := by
              rw [← mul_assoc]; exact (InverseSemigroup.mul_star_mul_self s.1).symm
          _ = s.1 * 0 := by rw [hzero]
          _ = 0 := IsZeroAbsorbing.mul_zero s.1
      rw [hs0, IsZeroAbsorbing.zero_mul] at hss
      exact one_ne_zero_Ici_zero hss.symm
    have huniq : UniqueRayRepresentatives (Set.Ici (0 : ℝ)) x₀ :=
      fun r₁ r₂ _ ↦ geodesicRay_Ici_zero_unique r₁ r₂
    obtain ⟨C, _, hcross⟩ := exists_cross_geodesicRay_lt_of_action x₀ huniq s ρ hρ idRay idRay hne
      (by rw [raySubsetDoubleMetricClass_Ici_zero_eq_one,
        IsOneIdentity.mul_one, IsOneIdentity.one_mul])
      (by rw [raySubsetDoubleMetricClass_Ici_zero_eq_one, IsOneIdentity.one_mul, hfs])
    rw [← hρ]
    exact doubleMetric_eq_one_of_cross_diag_le ρ fun x ↦ (hcross x).le

/-- Non-degeneracy for Corollary 6.4 (part 1): `0 ≠ 1` in $M([0, \infty))$ and both lie in
$M([0, \infty))_r$. -/
theorem rayDoubleMetricSubsemigroup_Ici_zero_zero_ne_one :
    (0 : DoubleMetricSemigroup (Set.Ici (0 : ℝ))) ∈
        rayDoubleMetricSubsemigroup (Set.Ici (0 : ℝ)) ⟨0, le_rfl⟩ ∧
      (1 : DoubleMetricSemigroup (Set.Ici (0 : ℝ))) ∈
        rayDoubleMetricSubsemigroup (Set.Ici (0 : ℝ)) ⟨0, le_rfl⟩ ∧
      (0 : DoubleMetricSemigroup (Set.Ici (0 : ℝ))) ≠ 1 :=
  ⟨zero_mem_idempotentSubsemigroup _ _, one_mem_idempotentSubsemigroup _ _,
    one_ne_zero_Ici_zero.symm⟩

end HalfLineRaySemigroup

/-! ### 2. Isometry `RootedTreeSpace isTree_hasse_int 0 ≃ᵢ ℝ` and Boundary `TreeBoundary ≃ Bool` -/

section RealLineTree

private lemma isAncestor_hasseInt_iff (u v : ℤ) :
    SimpleGraph.isTree_hasse_int.IsAncestor (0 : ℤ) u v ↔
      (0 ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ 0) := by
  rw [SimpleGraph.isTree_hasse_int.isAncestor_iff_dist_add_dist_eq]
  simp only [SimpleGraph.dist_hasse_int]
  omega

private lemma vertexLength_hasseInt (v : ℤ) :
    (SimpleGraph.hasse ℤ).vertexLength 0 v = v.natAbs := by
  rw [SimpleGraph.vertexLength_def, SimpleGraph.dist_hasse_int]
  simp

private noncomputable def realToHasseTree (y : ℝ) :
    RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ) :=
  if hy0 : y = 0 then .root
  else if hy_pos : 0 < y then
    let n : ℕ := Nat.ceil y
    have hn_pos : 0 < n := Nat.ceil_pos.mpr hy_pos
    have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn_pos, Nat.cast_one]
    .branch ⟨(n : ℤ), by omega⟩
      ⟨y - ((n - 1 : ℕ) : ℝ),
        ⟨by linarith [Nat.ceil_lt_add_one hy_pos.le], by linarith [Nat.le_ceil y]⟩⟩
  else
    have hy_neg : 0 < -y := by
      have : y ≤ 0 := le_of_not_gt hy_pos
      exact neg_pos.mpr (lt_of_le_of_ne this hy0)
    let n : ℕ := Nat.ceil (-y)
    have hn_pos : 0 < n := Nat.ceil_pos.mpr hy_neg
    have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn_pos, Nat.cast_one]
    .branch ⟨-(n : ℤ), by omega⟩
      ⟨-y - ((n - 1 : ℕ) : ℝ),
        ⟨by linarith [Nat.ceil_lt_add_one hy_neg.le], by linarith [Nat.le_ceil (-y)]⟩⟩

private noncomputable def hasseTreeToReal :
    RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ) → ℝ
  | .root => 0
  | .branch v s =>
    if 0 < v.1 then (v.1 : ℝ) - 1 + s.1
    else (v.1 : ℝ) + 1 - s.1

private lemma hasseTreeToReal_root :
    hasseTreeToReal (.root : RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ)) = 0 := rfl

private lemma intCast_natAbs_of_neg {k : ℤ} (hk : k < 0) : (k.natAbs : ℝ) = -(k : ℝ) := by
  rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hk.le, Int.cast_neg]

private lemma intCast_natAbs_of_pos {k : ℤ} (hk : 0 < k) : (k.natAbs : ℝ) = (k : ℝ) := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hk.le]

private lemma realToHasseTree_left_inv (x : RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ)) :
    realToHasseTree (hasseTreeToReal x) = x := by
  cases x with
  | root =>
    dsimp [hasseTreeToReal, realToHasseTree]
    rw [dite_eq_left rfl]
  | branch v s =>
    rcases lt_trichotomy v.1 0 with hv_neg | hv_zero | hv_pos
    · have hv_not_pos : ¬ 0 < v.1 := not_lt.mpr hv_neg.le
      dsimp [hasseTreeToReal]
      rw [ite_eq_right hv_not_pos]
      have hy_neg : (v.1 : ℝ) + 1 - s.1 < 0 := by
        have hv1 : (v.1 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hv_neg
        linarith [s.2.1]
      have hy0 : (v.1 : ℝ) + 1 - s.1 ≠ 0 := hy_neg.ne
      have hy_not_pos : ¬ 0 < (v.1 : ℝ) + 1 - s.1 := not_lt.mpr hy_neg.le
      dsimp [realToHasseTree]
      rw [dite_eq_right hy0, dite_eq_right hy_not_pos]
      have hnat_r : (v.1.natAbs : ℝ) = -(v.1 : ℝ) := intCast_natAbs_of_neg hv_neg
      have hceil_eq : Nat.ceil (-((v.1 : ℝ) + 1 - s.1)) = v.1.natAbs := by
        rw [Nat.ceil_eq_iff (Int.natAbs_ne_zero.mpr v.2)]
        have hs1 : (0 : ℝ) < s.1 := s.2.1
        have hs2 : s.1 ≤ 1 := s.2.2
        have hsub : ((v.1.natAbs - 1 : ℕ) : ℝ) = (v.1.natAbs : ℝ) - 1 := by
          rw [Nat.cast_sub (Int.natAbs_pos.mpr v.2), Nat.cast_one]
        constructor <;> linarith
      have hv_eq_neg : -(Nat.ceil (-((v.1 : ℝ) + 1 - s.1)) : ℤ) = v.1 := by
        rw [hceil_eq, Int.ofNat_natAbs_of_nonpos hv_neg.le, neg_neg]
      congr 1
      · exact Subtype.ext hv_eq_neg
      · ext; dsimp only
        have hn_pos : 0 < Nat.ceil (-((v.1 : ℝ) + 1 - s.1)) :=
          Nat.ceil_pos.mpr (neg_pos.mpr hy_neg)
        rw [Nat.cast_sub hn_pos, Nat.cast_one, hceil_eq]
        linarith
    · exact absurd hv_zero v.2
    · dsimp [hasseTreeToReal]
      rw [ite_eq_left hv_pos]
      have hy_pos : 0 < (v.1 : ℝ) - 1 + s.1 := by
        have hv1 : (1 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hv_pos
        linarith [s.2.1]
      dsimp [realToHasseTree]
      rw [dite_eq_right hy_pos.ne', dite_eq_left hy_pos]
      have hnat_r : (v.1.natAbs : ℝ) = (v.1 : ℝ) := intCast_natAbs_of_pos hv_pos
      have hceil_eq : Nat.ceil ((v.1 : ℝ) - 1 + s.1) = v.1.natAbs := by
        rw [Nat.ceil_eq_iff (Int.natAbs_ne_zero.mpr v.2)]
        have hs1 : (0 : ℝ) < s.1 := s.2.1
        have hs2 : s.1 ≤ 1 := s.2.2
        have hsub : ((v.1.natAbs - 1 : ℕ) : ℝ) = (v.1.natAbs : ℝ) - 1 := by
          rw [Nat.cast_sub (Int.natAbs_pos.mpr v.2), Nat.cast_one]
        constructor <;> linarith
      have hv_eq_pos : (Nat.ceil ((v.1 : ℝ) - 1 + s.1) : ℤ) = v.1 := by
        rw [hceil_eq, Int.natAbs_of_nonneg hv_pos.le]
      congr 1
      · exact Subtype.ext hv_eq_pos
      · ext; dsimp only
        have hn_pos : 0 < Nat.ceil ((v.1 : ℝ) - 1 + s.1) := Nat.ceil_pos.mpr hy_pos
        rw [Nat.cast_sub hn_pos, Nat.cast_one, hceil_eq]
        linarith

private lemma realToHasseTree_right_inv (y : ℝ) :
    hasseTreeToReal (realToHasseTree y) = y := by
  by_cases hy0 : y = 0
  · subst hy0; dsimp [realToHasseTree, hasseTreeToReal]; rw [dite_eq_left rfl]
  · by_cases hy_pos : 0 < y
    · dsimp [realToHasseTree]
      rw [dite_eq_right hy0, dite_eq_left hy_pos]
      dsimp [hasseTreeToReal]
      have hn_pos : 0 < Nat.ceil y := Nat.ceil_pos.mpr hy_pos
      have hn_int : (0 : ℤ) < (Nat.ceil y : ℤ) := Int.natCast_pos.mpr hn_pos
      rw [ite_eq_left hn_int, Nat.cast_sub hn_pos, Nat.cast_one]
      push_cast; ring
    · have hy_neg : 0 < -y := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hy_pos) hy0)
      dsimp [realToHasseTree]
      rw [dite_eq_right hy0, dite_eq_right hy_pos]
      dsimp [hasseTreeToReal]
      have hn_pos : 0 < Nat.ceil (-y) := Nat.ceil_pos.mpr hy_neg
      have hn_not_pos : ¬ (0 : ℤ) < -(Nat.ceil (-y) : ℤ) := by omega
      rw [ite_eq_right hn_not_pos, Nat.cast_sub hn_pos, Nat.cast_one]
      push_cast; ring

private lemma dist_hasseTreeToReal (x₁ x₂ : RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ)) :
    dist (hasseTreeToReal x₁) (hasseTreeToReal x₂) = dist x₁ x₂ := by
  have hasse_depth_branch : ∀ (v : {v : ℤ // v ≠ 0}) (s : Set.Ioc (0 : ℝ) 1),
      (RootedTreeSpace.branch v s : RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ)).depth =
        if 0 < v.1 then (v.1 : ℝ) - 1 + s.1 else -(v.1 : ℝ) - 1 + s.1 := by
    intro v s
    rw [RootedTreeSpace.depth_branch, vertexLength_hasseInt]
    rcases lt_or_gt_of_ne v.2 with hv_neg | hv_pos
    · rw [ite_eq_right (not_lt.mpr hv_neg.le), intCast_natAbs_of_neg hv_neg]
    · rw [ite_eq_left hv_pos, intCast_natAbs_of_pos hv_pos]
  have hasse_lca : ∀ (u v : {v : ℤ // v ≠ 0}),
      (0 < u.1 ∧ v.1 < 0) ∨ (u.1 < 0 ∧ 0 < v.1) →
      (SimpleGraph.hasse ℤ).vertexLength 0
        (treeLCA SimpleGraph.isTree_hasse_int 0 u.1 v.1) = 0 := by
    intro u v huv
    rw [vertexLength_hasseInt]
    have hzero : treeLCA SimpleGraph.isTree_hasse_int 0 u.1 v.1 = 0 := by
      have ⟨hc_u, hc_v, _⟩ := treeLCA_spec SimpleGraph.isTree_hasse_int 0 u.1 v.1
      rw [isAncestor_hasseInt_iff] at hc_u hc_v
      omega
    rw [hzero]; simp
  cases x₁ with
  | root =>
    cases x₂ with
    | root => simp
    | branch v s =>
      rw [hasseTreeToReal_root, Real.dist_eq, zero_sub, abs_neg,
        dist_root_eq_depth, hasse_depth_branch]
      rcases lt_or_gt_of_ne v.2 with hv_neg | hv_pos
      · dsimp [hasseTreeToReal]
        rw [ite_eq_right (not_lt.mpr hv_neg.le), ite_eq_right (not_lt.mpr hv_neg.le)]
        have hneg : (v.1 : ℝ) + 1 - s.1 ≤ 0 := by
          have : (v.1 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hv_neg
          linarith [s.2.1]
        rw [abs_of_nonpos hneg]; ring
      · dsimp [hasseTreeToReal]
        rw [ite_eq_left hv_pos, ite_eq_left hv_pos]
        have hpos : 0 ≤ (v.1 : ℝ) - 1 + s.1 := by
          have : (1 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hv_pos
          linarith [s.2.1]
        rw [abs_of_nonneg hpos]
  | branch u s =>
    cases x₂ with
    | root =>
      rw [hasseTreeToReal_root, Real.dist_eq, sub_zero,
        dist_comm (RootedTreeSpace.branch u s) .root, dist_root_eq_depth, hasse_depth_branch]
      rcases lt_or_gt_of_ne u.2 with hu_neg | hu_pos
      · dsimp [hasseTreeToReal]
        rw [ite_eq_right (not_lt.mpr hu_neg.le), ite_eq_right (not_lt.mpr hu_neg.le)]
        have hneg : (u.1 : ℝ) + 1 - s.1 ≤ 0 := by
          have : (u.1 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hu_neg
          linarith [s.2.1]
        rw [abs_of_nonpos hneg]; ring
      · dsimp [hasseTreeToReal]
        rw [ite_eq_left hu_pos, ite_eq_left hu_pos]
        have hpos : 0 ≤ (u.1 : ℝ) - 1 + s.1 := by
          have : (1 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hu_pos
          linarith [s.2.1]
        rw [abs_of_nonneg hpos]
    | branch v t =>
      by_cases huv : u = v
      · subst huv
        rw [dist_branch_branch_of_eq]
        dsimp [hasseTreeToReal]
        rcases lt_or_gt_of_ne u.2 with hu_neg | hu_pos
        · simp only [ite_eq_right (not_lt.mpr hu_neg.le), Real.dist_eq]
          have heq : ((u.1 : ℝ) + 1 - s.1) - ((u.1 : ℝ) + 1 - t.1) = -(s.1 - t.1) := by ring
          rw [heq, abs_neg]
        · simp only [ite_eq_left hu_pos, Real.dist_eq]
          have heq : ((u.1 : ℝ) - 1 + s.1) - ((u.1 : ℝ) - 1 + t.1) = s.1 - t.1 := by ring
          rw [heq]
      · rcases lt_or_gt_of_ne u.2 with hu_neg | hu_pos <;>
          rcases lt_or_gt_of_ne v.2 with hv_neg | hv_pos
        · have huv_int : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
          have hvu_ne : v ≠ u := fun h ↦ huv h.symm
          dsimp [hasseTreeToReal]
          rw [ite_eq_right (not_lt.mpr hu_neg.le), ite_eq_right (not_lt.mpr hv_neg.le)]
          rcases lt_or_gt_of_ne huv_int with hlt | hgt
          · have hanc : SimpleGraph.isTree_hasse_int.IsAncestor (0 : ℤ) v.1 u.1 :=
              (isAncestor_hasseInt_iff v.1 u.1).mpr (Or.inr ⟨hlt.le, hv_neg.le⟩)
            rw [dist_comm (RootedTreeSpace.branch u s) (.branch v t),
              dist_branch_branch_of_isAncestor_ne _ _ hvu_ne hanc,
              hasse_depth_branch, hasse_depth_branch,
              ite_eq_right (not_lt.mpr hu_neg.le), ite_eq_right (not_lt.mpr hv_neg.le),
              Real.dist_eq]
            have hle : (u.1 : ℝ) + 1 - s.1 ≤ (v.1 : ℝ) + 1 - t.1 := by
              have : (u.1 : ℝ) + 1 ≤ (v.1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
              linarith [s.2.1, s.2.2, t.2.1, t.2.2]
            rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
          · have hanc : SimpleGraph.isTree_hasse_int.IsAncestor (0 : ℤ) u.1 v.1 :=
              (isAncestor_hasseInt_iff u.1 v.1).mpr (Or.inr ⟨hgt.le, hu_neg.le⟩)
            rw [dist_branch_branch_of_isAncestor_ne _ _ huv hanc,
              hasse_depth_branch, hasse_depth_branch,
              ite_eq_right (not_lt.mpr hu_neg.le), ite_eq_right (not_lt.mpr hv_neg.le),
              Real.dist_eq]
            have hge : (v.1 : ℝ) + 1 - t.1 ≤ (u.1 : ℝ) + 1 - s.1 := by
              have : (v.1 : ℝ) + 1 ≤ (u.1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
              linarith [s.2.1, s.2.2, t.2.1, t.2.2]
            rw [abs_of_nonneg (sub_nonneg.mpr hge)]; ring
        · have hnot1 : ¬ SimpleGraph.isTree_hasse_int.IsAncestor (0 : ℤ) u.1 v.1 := by
            rw [isAncestor_hasseInt_iff]; omega
          have hnot2 : ¬ SimpleGraph.isTree_hasse_int.IsAncestor (0 : ℤ) v.1 u.1 := by
            rw [isAncestor_hasseInt_iff]; omega
          rw [dist_branch_branch_of_not_isAncestor _ _ hnot1 hnot2,
            hasse_lca u v (Or.inr ⟨hu_neg, hv_pos⟩), hasse_depth_branch, hasse_depth_branch]
          dsimp [hasseTreeToReal]
          rw [ite_eq_right (not_lt.mpr hu_neg.le), ite_eq_left hv_pos,
            ite_eq_right (not_lt.mpr hu_neg.le), ite_eq_left hv_pos, Real.dist_eq]
          have hle : (u.1 : ℝ) + 1 - s.1 ≤ (v.1 : ℝ) - 1 + t.1 := by
            have : (u.1 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hu_neg
            have : (1 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hv_pos
            linarith [s.2.1, t.2.1]
          rw [abs_of_nonpos (sub_nonpos.mpr hle)]; simp; ring
        · have hnot1 : ¬ SimpleGraph.isTree_hasse_int.IsAncestor (0 : ℤ) u.1 v.1 := by
            rw [isAncestor_hasseInt_iff]; omega
          have hnot2 : ¬ SimpleGraph.isTree_hasse_int.IsAncestor (0 : ℤ) v.1 u.1 := by
            rw [isAncestor_hasseInt_iff]; omega
          rw [dist_branch_branch_of_not_isAncestor _ _ hnot1 hnot2,
            hasse_lca u v (Or.inl ⟨hu_pos, hv_neg⟩), hasse_depth_branch, hasse_depth_branch]
          dsimp [hasseTreeToReal]
          rw [ite_eq_left hu_pos, ite_eq_right (not_lt.mpr hv_neg.le),
            ite_eq_left hu_pos, ite_eq_right (not_lt.mpr hv_neg.le), Real.dist_eq]
          have hge : (v.1 : ℝ) + 1 - t.1 ≤ (u.1 : ℝ) - 1 + s.1 := by
            have : (v.1 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hv_neg
            have : (1 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hu_pos
            linarith [s.2.1, t.2.1]
          rw [abs_of_nonneg (sub_nonneg.mpr hge)]; simp; ring
        · have huv_int : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
          have hvu_ne : v ≠ u := fun h ↦ huv h.symm
          dsimp [hasseTreeToReal]
          rw [ite_eq_left hu_pos, ite_eq_left hv_pos]
          rcases lt_or_gt_of_ne huv_int with hlt | hgt
          · have hanc : SimpleGraph.isTree_hasse_int.IsAncestor (0 : ℤ) u.1 v.1 :=
              (isAncestor_hasseInt_iff u.1 v.1).mpr (Or.inl ⟨hu_pos.le, hlt.le⟩)
            rw [dist_branch_branch_of_isAncestor_ne _ _ huv hanc,
              hasse_depth_branch, hasse_depth_branch,
              ite_eq_left hu_pos, ite_eq_left hv_pos, Real.dist_eq]
            have hle : (u.1 : ℝ) - 1 + s.1 ≤ (v.1 : ℝ) - 1 + t.1 := by
              have : (u.1 : ℝ) + 1 ≤ (v.1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
              linarith [s.2.2, t.2.1]
            rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
          · have hanc : SimpleGraph.isTree_hasse_int.IsAncestor (0 : ℤ) v.1 u.1 :=
              (isAncestor_hasseInt_iff v.1 u.1).mpr (Or.inl ⟨hv_pos.le, hgt.le⟩)
            rw [dist_comm (RootedTreeSpace.branch u s) (.branch v t),
              dist_branch_branch_of_isAncestor_ne _ _ hvu_ne hanc,
              hasse_depth_branch, hasse_depth_branch,
              ite_eq_left hu_pos, ite_eq_left hv_pos, Real.dist_eq]
            have hge : (v.1 : ℝ) - 1 + t.1 ≤ (u.1 : ℝ) - 1 + s.1 := by
              have : (v.1 : ℝ) + 1 ≤ (u.1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
              linarith [s.2.1, t.2.2]
            rw [abs_of_nonneg (sub_nonneg.mpr hge)]

/-- Canonical basepoint-preserving isometry identifying the geometric realization of the rooted
integer-line tree `(SimpleGraph.hasse ℤ, 0)` with `ℝ`. -/
noncomputable def rootedTreeSpace_hasseInt_isometry_real :
    RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ) ≃ᵢ ℝ where
  toEquiv :=
    { toFun := hasseTreeToReal
      invFun := realToHasseTree
      left_inv := realToHasseTree_left_inv
      right_inv := realToHasseTree_right_inv }
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    exact dist_hasseTreeToReal

@[simp]
theorem rootedTreeSpace_hasseInt_isometry_real_root :
    rootedTreeSpace_hasseInt_isometry_real (.root :
      RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ)) = 0 := by
  rfl

end RealLineTree

/-! ### 3. Transport of $M(X)_r$ Along Isometries and
$M(\mathbb{R})_r \cong \mathrm{PB}(\{0, 1\})$ -/

section RealRaySemigroup

private noncomputable def mapCompatibleDoubleMetric {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (e : X ≃ᵢ Y) (ρ : CompatibleDoubleMetric X) :
    CompatibleDoubleMetric Y :=
  CompatibleDoubleMetric.ofCross (fun y₁ y₂ ↦ ρ.cross (e.symm y₁) (e.symm y₂))
    (fun y₁ y₂ ↦ ρ.cross_pos (e.symm y₁) (e.symm y₂))
    (fun y₁ z y₂ ↦ by
      simpa [e.symm.dist_eq] using ρ.cross_le_dist_add_cross (e.symm y₁) (e.symm z) (e.symm y₂))
    (fun y₁ z y₂ ↦ by
      simpa [e.symm.dist_eq] using ρ.cross_le_cross_add_dist (e.symm y₁) (e.symm z) (e.symm y₂))
    (fun y₁ y₂ z ↦ by
      simpa [e.symm.dist_eq] using
        ρ.dist_le_cross_add_cross_left (e.symm y₁) (e.symm y₂) (e.symm z))
    (fun z y₁ y₂ ↦ by
      simpa [e.symm.dist_eq] using
        ρ.dist_le_cross_add_cross_right (e.symm z) (e.symm y₁) (e.symm y₂))

@[simp]
private lemma mapCompatibleDoubleMetric_cross {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (ρ : CompatibleDoubleMetric X) (y₁ y₂ : Y) :
    (mapCompatibleDoubleMetric e ρ).cross y₁ y₂ = ρ.cross (e.symm y₁) (e.symm y₂) := rfl

private lemma mapCompatibleDoubleMetric_symm {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (ρ : CompatibleDoubleMetric X) :
    mapCompatibleDoubleMetric e.symm (mapCompatibleDoubleMetric e ρ) = ρ := by
  apply CompatibleDoubleMetric.ext; intro x₁ x₂
  simp

private lemma mapCompatibleDoubleMetric_comp {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] (e : X ≃ᵢ Y) (ρ σ : CompatibleDoubleMetric X) :
    mapCompatibleDoubleMetric e (ρ.comp σ) =
      (mapCompatibleDoubleMetric e ρ).comp (mapCompatibleDoubleMetric e σ) := by
  apply CompatibleDoubleMetric.ext; intro y₁ y₂
  simp only [mapCompatibleDoubleMetric_cross, CompatibleDoubleMetric.cross_comp]
  congr 1; ext t; constructor
  · rintro ⟨u, rfl⟩
    refine ⟨e u, ?_⟩
    dsimp only; rw [e.symm_apply_apply]
  · rintro ⟨v, rfl⟩
    exact ⟨e.symm v, rfl⟩

private lemma mapCompatibleDoubleMetric_doubleCoarseEquiv_iff {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (e : X ≃ᵢ Y) {ρ σ : CompatibleDoubleMetric X} :
    DoubleCoarseEquiv (mapCompatibleDoubleMetric e ρ) (mapCompatibleDoubleMetric e σ) ↔
      DoubleCoarseEquiv ρ σ := by
  rw [doubleCoarseEquiv_iff_cross, doubleCoarseEquiv_iff_cross]
  constructor
  · rintro ⟨φ, hφ, hbd⟩
    refine ⟨φ, hφ, fun x₁ x₂ ↦ ?_⟩
    simpa [mapCompatibleDoubleMetric_cross] using hbd (e x₁) (e x₂)
  · rintro ⟨φ, hφ, hbd⟩
    refine ⟨φ, hφ, fun y₁ y₂ ↦ hbd (e.symm y₁) (e.symm y₂)⟩

private noncomputable def isometryDoubleMetricSemigroupEquiv {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] (e : X ≃ᵢ Y) :
    DoubleMetricSemigroup X ≃* DoubleMetricSemigroup Y where
  toFun := Quotient.lift (fun ρ ↦ Quotient.mk (doubleCoarseSetoid Y)
      (mapCompatibleDoubleMetric e ρ))
    fun _ _ h ↦ Quotient.sound ((mapCompatibleDoubleMetric_doubleCoarseEquiv_iff e).mpr h)
  invFun := Quotient.lift (fun σ ↦ Quotient.mk (doubleCoarseSetoid X)
      (mapCompatibleDoubleMetric e.symm σ))
    fun _ _ h ↦ Quotient.sound ((mapCompatibleDoubleMetric_doubleCoarseEquiv_iff e.symm).mpr h)
  left_inv a := by
    induction a using Quotient.ind with | _ ρ =>
    exact congrArg (Quotient.mk _) (mapCompatibleDoubleMetric_symm e ρ)
  right_inv b := by
    induction b using Quotient.ind with | _ σ =>
    exact congrArg (Quotient.mk _) (mapCompatibleDoubleMetric_symm e.symm σ)
  map_mul' a b := by
    induction a using Quotient.ind with | _ ρ =>
    induction b using Quotient.ind with | _ σ =>
    exact congrArg (Quotient.mk _) (mapCompatibleDoubleMetric_comp e ρ σ)

private lemma isometryDoubleMetricSemigroupEquiv_zero {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] (e : X ≃ᵢ Y) :
    isometryDoubleMetricSemigroupEquiv e 0 = 0 := by
  rw [doubleMetricSemigroup_zero_eq]
  change Quotient.mk (doubleCoarseSetoid Y)
      (mapCompatibleDoubleMetric e (ptDoubleMetric (Classical.arbitrary X))) = 0
  have heq : mapCompatibleDoubleMetric e (ptDoubleMetric (Classical.arbitrary X)) =
      ptDoubleMetric (e (Classical.arbitrary X)) := by
    apply CompatibleDoubleMetric.ext; intro y₁ y₂
    simp only [mapCompatibleDoubleMetric_cross, cross_ptDoubleMetric]
    have h1 : dist (e.symm y₁) (Classical.arbitrary X) = dist y₁ (e (Classical.arbitrary X)) := by
      rw [← e.dist_eq, e.apply_symm_apply]
    have h2 : dist (Classical.arbitrary X) (e.symm y₂) = dist (e (Classical.arbitrary X)) y₂ := by
      rw [← e.dist_eq, e.apply_symm_apply]
    rw [h1, h2]
  rw [heq, ptDoubleMetric_mk_eq_zero]

private def mapGeodesicRayEquiv {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (x₀ : X) : Metric.GeodesicRay x₀ ≃ Metric.GeodesicRay (e x₀) where
  toFun r := ⟨⟨fun t ↦ e (r t), e.continuous.comp r.toContinuousMap.continuous⟩,
    by simp, fun s t ↦ by simp [e.dist_eq]⟩
  invFun r := ⟨⟨fun t ↦ e.symm (r t), e.symm.continuous.comp r.toContinuousMap.continuous⟩,
    by simp, fun s t ↦ by simp [e.symm.dist_eq]⟩
  left_inv r := Metric.GeodesicRay.ext fun t ↦ e.symm_apply_apply (r t)
  right_inv r := Metric.GeodesicRay.ext fun t ↦ e.apply_symm_apply (r t)

private lemma mapGeodesicRayEquiv_apply {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (x₀ : X) (r : Metric.GeodesicRay x₀) (u : Set.Ici (0 : ℝ)) :
    mapGeodesicRayEquiv e x₀ r u = e (r u) := rfl

private lemma isometryDoubleMetricSemigroupEquiv_rayClass {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] (e : X ≃ᵢ Y)
    (x₀ : X) (r : Metric.GeodesicRay x₀) :
    isometryDoubleMetricSemigroupEquiv e (raySubsetDoubleMetricClass x₀ r) =
      raySubsetDoubleMetricClass (e x₀) (mapGeodesicRayEquiv e x₀ r) := by
  have h1 : mapCompatibleDoubleMetric e (subsetDoubleMetric (rayRange r) (rayRange_nonempty r)) =
      subsetDoubleMetric (rayRange (mapGeodesicRayEquiv e x₀ r))
        (rayRange_nonempty (mapGeodesicRayEquiv e x₀ r)) := by
    apply CompatibleDoubleMetric.ext; intro y₁ y₂
    simp only [mapCompatibleDoubleMetric_cross, cross_subsetDoubleMetric]
    congr 1; ext t; constructor
    · rintro ⟨⟨a, u, rfl⟩, rfl⟩
      refine ⟨⟨(mapGeodesicRayEquiv e x₀ r) u, u, rfl⟩, ?_⟩
      dsimp only
      rw [mapGeodesicRayEquiv_apply, ← e.symm.dist_eq y₁ (e (r u)),
        ← e.symm.dist_eq (e (r u)) y₂, e.symm_apply_apply]
    · rintro ⟨⟨b, u, rfl⟩, rfl⟩
      refine ⟨⟨r u, u, rfl⟩, ?_⟩
      dsimp only
      rw [mapGeodesicRayEquiv_apply, ← e.symm.dist_eq y₁ (e (r u)),
        ← e.symm.dist_eq (e (r u)) y₂, e.symm_apply_apply]
  change Quotient.mk (doubleCoarseSetoid Y)
      (mapCompatibleDoubleMetric e (subsetDoubleMetric (rayRange r) (rayRange_nonempty r))) =
    Quotient.mk (doubleCoarseSetoid Y)
      (subsetDoubleMetric (rayRange (mapGeodesicRayEquiv e x₀ r))
        (rayRange_nonempty (mapGeodesicRayEquiv e x₀ r)))
  exact congrArg (Quotient.mk _) h1

private noncomputable def isometryDoubleMetricEquiv {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    (e : X ≃ᵢ Y) (x₀ : X) :
    RayDoubleMetricSubsemigroup X x₀ ≃* RayDoubleMetricSubsemigroup Y (e x₀) :=
  let ψ := isometryDoubleMetricSemigroupEquiv e
  have hψ_star : ∀ s : DoubleMetricSemigroup X, ψ (star s) = star (ψ s) :=
    fun s ↦ InverseSemigroup.map_star ψ.toMulHom s
  have h_mem_phi : ∀ u : DoubleMetricSemigroup X,
      u ∈ rayIdempotentFamily X x₀ ↔ ψ u ∈ rayIdempotentFamily Y (e x₀) := by
    intro u; simp only [mem_rayIdempotentFamily_iff]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨mapGeodesicRayEquiv e x₀ r, (isometryDoubleMetricSemigroupEquiv_rayClass e x₀ r).symm⟩
    · rintro ⟨r', hr'⟩
      refine ⟨(mapGeodesicRayEquiv e x₀).symm r', ψ.injective ?_⟩
      rw [isometryDoubleMetricSemigroupEquiv_rayClass, Equiv.apply_symm_apply, hr']
  have h_right : ∀ s : DoubleMetricSemigroup X,
      s ∈ rightIdealizer (rayIdempotentFamily X x₀) ↔
        ψ s ∈ rightIdealizer (rayIdempotentFamily Y (e x₀)) := by
    intro s; simp only [mem_rightIdealizer_iff]
    constructor
    · intro hs f hf
      obtain ⟨u, rfl⟩ : ∃ u, ψ u = f := ⟨ψ.symm f, ψ.apply_symm_apply f⟩
      have hu : u ∈ rayIdempotentFamily X x₀ := (h_mem_phi u).mpr hf
      rcases hs u hu with h0 | ⟨hu_eq, g, hg, hsg, hgs⟩
      · left
        have h0' := congrArg ψ h0
        rwa [map_mul, map_mul, hψ_star s, isometryDoubleMetricSemigroupEquiv_zero] at h0'
      · right
        refine ⟨?_, ψ g, (h_mem_phi g).mp hg, ?_, ?_⟩
        · have h := congrArg ψ hu_eq
          rwa [map_mul, map_mul, hψ_star s] at h
        · have h := congrArg ψ hsg
          rwa [map_mul, map_mul] at h
        · have h := congrArg ψ hgs
          rwa [map_mul, map_mul, hψ_star s] at h
    · intro hs u hu
      rcases hs (ψ u) ((h_mem_phi u).mp hu) with h0 | ⟨hu_eq, f, hf, hsf, hfs⟩
      · left
        apply ψ.injective
        rw [map_mul, map_mul, hψ_star s, isometryDoubleMetricSemigroupEquiv_zero]
        exact h0
      · obtain ⟨g, rfl⟩ : ∃ g, ψ g = f := ⟨ψ.symm f, ψ.apply_symm_apply f⟩
        have hg : g ∈ rayIdempotentFamily X x₀ := (h_mem_phi g).mpr hf
        right
        refine ⟨ψ.injective ?_, g, hg, ψ.injective ?_, ψ.injective ?_⟩
        · rwa [map_mul, map_mul, hψ_star s]
        · rwa [map_mul, map_mul]
        · rwa [map_mul, map_mul, hψ_star s]
  have h_sub : ∀ s : DoubleMetricSemigroup X,
      s ∈ rayDoubleMetricSubsemigroup X x₀ ↔ ψ s ∈ rayDoubleMetricSubsemigroup Y (e x₀) := by
    intro s
    simp only [mem_rayDoubleMetricSubsemigroup_iff, mem_rayDoubleMetricSemigroup_iff]
    rw [h_right s, ← hψ_star s, h_right (star s)]
  { toFun := fun s ↦ ⟨ψ s.1, (h_sub s.1).mp s.2⟩
    invFun := fun t ↦ ⟨ψ.symm t.1, (h_sub (ψ.symm t.1)).mpr
      (by rw [show ψ (ψ.symm t.1) = t.1 from ψ.apply_symm_apply t.1]; exact t.2)⟩
    left_inv := fun s ↦ Subtype.ext (ψ.symm_apply_apply s.1)
    right_inv := fun t ↦ Subtype.ext (ψ.apply_symm_apply t.1)
    map_mul' := fun s₁ s₂ ↦ Subtype.ext (map_mul ψ s₁.1 s₂.1) }

private noncomputable def posTreeBoundaryHasseInt :
    TreeBoundary SimpleGraph.isTree_hasse_int (0 : ℤ) where
  toFun n := (n : ℤ)
  map_zero' := rfl
  isChild_step' n := by
    rw [SimpleGraph.isTree_hasse_int.isChild_iff_adj_and_dist_eq, SimpleGraph.hasse_int_adj_iff,
      SimpleGraph.dist_hasse_int, SimpleGraph.dist_hasse_int]
    refine ⟨Or.inl (by push_cast; ring), by omega⟩

private noncomputable def negTreeBoundaryHasseInt :
    TreeBoundary SimpleGraph.isTree_hasse_int (0 : ℤ) where
  toFun n := -(n : ℤ)
  map_zero' := rfl
  isChild_step' n := by
    rw [SimpleGraph.isTree_hasse_int.isChild_iff_adj_and_dist_eq, SimpleGraph.hasse_int_adj_iff,
      SimpleGraph.dist_hasse_int, SimpleGraph.dist_hasse_int]
    refine ⟨Or.inr (by push_cast; ring), by omega⟩

private lemma eq_pos_or_neg_treeBoundaryHasseInt
    (r : TreeBoundary SimpleGraph.isTree_hasse_int (0 : ℤ)) :
    r = posTreeBoundaryHasseInt ∨ r = negTreeBoundaryHasseInt := by
  have hstep : ∀ n : ℕ,
      (r (n + 1) = r n + 1 ∨ r (n + 1) = r n - 1) ∧
        (0 - r (n + 1)).natAbs = (0 - r n).natAbs + 1 := by
    intro n
    have hc := SimpleGraph.isTree_hasse_int.isChild_iff_adj_and_dist_eq.mp (r.isChild_step n)
    rw [SimpleGraph.hasse_int_adj_iff, SimpleGraph.dist_hasse_int, SimpleGraph.dist_hasse_int] at hc
    refine ⟨?_, hc.2⟩
    rcases hc.1 with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr (by omega)
  have h01 : r 1 = 1 ∨ r 1 = -1 := by
    have h := (hstep 0).1
    rw [r.apply_zero] at h
    simpa using h
  rcases h01 with hpos | hneg
  · left
    ext n
    change r n = (n : ℤ)
    induction n with
    | zero => exact r.apply_zero
    | succ n ih =>
      rcases n with _ | n
      · simpa using hpos
      · obtain ⟨hadj, hdist⟩ := hstep (n + 1)
        rw [ih] at hadj hdist
        push_cast at hadj hdist ⊢
        rcases hadj with h1 | h2
        · exact h1
        · omega
  · right
    ext n
    change r n = -(n : ℤ)
    induction n with
    | zero => simp [r.apply_zero]
    | succ n ih =>
      rcases n with _ | n
      · simpa using hneg
      · obtain ⟨hadj, hdist⟩ := hstep (n + 1)
        rw [ih] at hadj hdist
        push_cast at hadj hdist ⊢
        rcases hadj with h1 | h2
        · omega
        · exact h2

@[simp]
private lemma posTreeBoundaryHasseInt_apply (n : ℕ) :
    posTreeBoundaryHasseInt n = (n : ℤ) := rfl

@[simp]
private lemma negTreeBoundaryHasseInt_apply (n : ℕ) :
    negTreeBoundaryHasseInt n = -(n : ℤ) := rfl

private noncomputable def treeBoundaryHasseIntEquivBool :
    TreeBoundary SimpleGraph.isTree_hasse_int (0 : ℤ) ≃ Bool where
  toFun r := decide (r 1 = 1)
  invFun b := if b then posTreeBoundaryHasseInt else negTreeBoundaryHasseInt
  left_inv r := by
    rcases eq_pos_or_neg_treeBoundaryHasseInt r with rfl | rfl <;> simp
  right_inv b := by
    cases b <;> simp

private noncomputable def hasseTreeRayChoice
    (x : RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ)) :
    TreeBoundary SimpleGraph.isTree_hasse_int (0 : ℤ) :=
  match x with
  | .root => posTreeBoundaryHasseInt
  | .branch v _ => if 0 < v.1 then posTreeBoundaryHasseInt else negTreeBoundaryHasseInt

private lemma hasseTreeRayChoice_eq_pos_or_neg
    (x : RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ)) :
    hasseTreeRayChoice x = posTreeBoundaryHasseInt ∨
      hasseTreeRayChoice x = negTreeBoundaryHasseInt := by
  cases x with
  | root => exact Or.inl rfl
  | branch v s =>
    dsimp [hasseTreeRayChoice]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma mem_rayRange_hasseTreeRayChoice
    (x : RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ)) :
    x ∈ rayRange (hasseTreeRayChoice x).toGeodesicRay := by
  cases x with
  | root => exact ⟨⟨0, le_rfl⟩, posTreeBoundaryHasseInt.toGeodesicRay.apply_zero⟩
  | branch v s =>
    let n : ℕ := v.1.natAbs
    have hn_pos : 0 < n := Int.natAbs_pos.mpr v.2
    let t : ℝ := (n - 1 : ℕ) + s.1
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) (n - 1), s.2.1]
    have ht_ne : t ≠ 0 := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) (n - 1), s.2.1]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn_pos, Nat.cast_one]
    have hceil : Nat.ceil t = n := by
      rw [Nat.ceil_eq_iff (Nat.pos_iff_ne_zero.mp hn_pos)]
      dsimp [t]; constructor <;> linarith [s.2.1, s.2.2]
    have hs_eq_of_br : ∀ (s' : Set.Ioc (0 : ℝ) 1),
        (hasseTreeRayChoice (.branch v s)).toGeodesicRay ⟨t, ht0⟩ = .branch v s' → s' = s := by
      intro s' hbr
      have hd := congrArg (RootedTreeSpace.depth SimpleGraph.isTree_hasse_int 0) hbr
      rw [← dist_root_eq_depth, (hasseTreeRayChoice (.branch v s)).toGeodesicRay.dist_base_apply,
        RootedTreeSpace.depth_branch, vertexLength_hasseInt] at hd
      ext; dsimp [t] at hd; linarith
    by_cases hv : 0 < v.1
    · have hchoice : hasseTreeRayChoice (.branch v s) = posTreeBoundaryHasseInt := by
        dsimp [hasseTreeRayChoice]; rw [ite_eq_left hv]
      obtain ⟨hn, s', hbr⟩ :=
        TreeVertexRay.toGeodesicRay_eq_branch (hasseTreeRayChoice (.branch v s))
          (t := ⟨t, ht0⟩) ht_ne
      have hv_eq : (⟨hasseTreeRayChoice (.branch v s) (Nat.ceil t),
          (hasseTreeRayChoice (.branch v s)).ne_root_of_pos hn⟩ : {w : ℤ // w ≠ 0}) = v := by
        apply Subtype.ext
        dsimp only
        rw [hchoice, hceil]
        change (n : ℤ) = v.1
        exact Int.natAbs_of_nonneg hv.le
      have hbr' : (hasseTreeRayChoice (.branch v s)).toGeodesicRay ⟨t, ht0⟩ = .branch v s' := by
        rw [hbr]; exact congrArg (fun u ↦ RootedTreeSpace.branch u s') hv_eq
      exact ⟨⟨t, ht0⟩, by rw [hbr', hs_eq_of_br s' hbr']⟩
    · have hv_neg : v.1 < 0 := lt_of_le_of_ne (not_lt.mp hv) v.2
      have hchoice : hasseTreeRayChoice (.branch v s) = negTreeBoundaryHasseInt := by
        dsimp [hasseTreeRayChoice]; rw [ite_eq_right hv]
      obtain ⟨hn, s', hbr⟩ :=
        TreeVertexRay.toGeodesicRay_eq_branch (hasseTreeRayChoice (.branch v s))
          (t := ⟨t, ht0⟩) ht_ne
      have hv_eq : (⟨hasseTreeRayChoice (.branch v s) (Nat.ceil t),
          (hasseTreeRayChoice (.branch v s)).ne_root_of_pos hn⟩ : {w : ℤ // w ≠ 0}) = v := by
        apply Subtype.ext
        dsimp only
        rw [hchoice, hceil]
        change -(n : ℤ) = v.1
        rw [Int.ofNat_natAbs_of_nonpos hv_neg.le, neg_neg]
      have hbr' : (hasseTreeRayChoice (.branch v s)).toGeodesicRay ⟨t, ht0⟩ = .branch v s' := by
        rw [hbr]; exact congrArg (fun u ↦ RootedTreeSpace.branch u s') hv_eq
      exact ⟨⟨t, ht0⟩, by rw [hbr', hs_eq_of_br s' hbr']⟩

private lemma partialLocallyBiLipschitz_of_finite
    {Y : Type*} [MetricSpace Y] [Finite Y] (p : PartialBijection Y) :
    IsLocallyBiLipschitz p := by
  classical
  refine isLocallyBiLipschitz_iff.mpr
    ⟨fun _ ↦ p.dom, fun _ ↦ p.ran,
      fun _ _ _ ↦ Set.Subset.rfl, fun _ ↦ (Set.toFinite _).isClosed, (Set.iUnion_const _).symm,
      fun _ _ _ ↦ Set.Subset.rfl, fun _ ↦ (Set.toFinite _).isClosed, (Set.iUnion_const _).symm,
      fun _ ↦ ?_⟩
  let ratios : Set ℝ :=
    {r : ℝ | ∃ x₁ x₂ y₁ y₂ : Y, x₁ ≠ x₂ ∧ y₁ ∈ p.toPEquiv x₁ ∧ y₂ ∈ p.toPEquiv x₂ ∧
      r = max (dist y₁ y₂ / dist x₁ x₂) (dist x₁ x₂ / dist y₁ y₂)}
  have hfin : ratios.Finite := by
    have hsub : ratios ⊆
        (fun q : (Y × Y) × (Y × Y) ↦
          max (dist q.2.1 q.2.2 / dist q.1.1 q.1.2)
            (dist q.1.1 q.1.2 / dist q.2.1 q.2.2)) '' Set.univ := by
      rintro r ⟨x₁, x₂, y₁, y₂, _, _, _, rfl⟩
      exact ⟨((x₁, x₂), (y₁, y₂)), Set.mem_univ _, rfl⟩
    exact Set.Finite.subset (Set.finite_univ.image _) hsub
  let K : ℝ := if h : ratios.Nonempty then max 2 (hfin.toFinset.max' (by simpa) + 1) else 2
  have hK : 1 < K := by
    dsimp [K]; split_ifs
    · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    · norm_num
  have hKpos : 0 < K := lt_trans zero_lt_one hK
  refine ⟨K, hK,
    fun x hx ↦ let ⟨y, hy⟩ := PartialBijection.mem_dom_iff.mp hx;
      ⟨y, PartialBijection.mem_ran_iff.mpr ⟨x, hy⟩, hy⟩,
    fun y hy ↦ let ⟨x, hx⟩ := PartialBijection.mem_ran_iff.mp hy;
      ⟨x, PartialBijection.mem_dom_iff.mpr ⟨y, hx⟩, hx⟩,
    fun x₁ _ y₁ hy₁ x₂ _ y₂ hy₂ ↦ ?_⟩
  by_cases hx12 : x₁ = x₂
  · subst hx12
    have hy12 : y₁ = y₂ := Option.some.inj
      ((Option.mem_def.mp hy₁).symm.trans (Option.mem_def.mp hy₂))
    subst hy12; simp [dist_self]
  · have hy12 : y₁ ≠ y₂ := fun h ↦ by subst h; exact hx12 (p.toPEquiv.inj hy₁ hy₂)
    have hdx : 0 < dist x₁ x₂ := dist_pos.mpr hx12
    have hdy : 0 < dist y₁ y₂ := dist_pos.mpr hy12
    have hr_mem : max (dist y₁ y₂ / dist x₁ x₂) (dist x₁ x₂ / dist y₁ y₂) ∈ ratios :=
      ⟨x₁, x₂, y₁, y₂, hx12, hy₁, hy₂, rfl⟩
    have hr_ne : ratios.Nonempty := ⟨_, hr_mem⟩
    have hr_le : max (dist y₁ y₂ / dist x₁ x₂) (dist x₁ x₂ / dist y₁ y₂) ≤ K := by
      have hmax : max (dist y₁ y₂ / dist x₁ x₂) (dist x₁ x₂ / dist y₁ y₂) ≤
          hfin.toFinset.max' (by simpa) :=
        Finset.le_max' _ _ (hfin.mem_toFinset.mpr hr_mem)
      dsimp [K]; rw [dite_eq_left hr_ne]
      exact (by linarith : _ ≤ hfin.toFinset.max' (by simpa) + 1).trans (le_max_right _ _)
    have h1 : dist y₁ y₂ / dist x₁ x₂ ≤ K := (le_max_left _ _).trans hr_le
    have h2 : dist x₁ x₂ / dist y₁ y₂ ≤ K := (le_max_right _ _).trans hr_le
    refine ⟨?_, ?_⟩
    · rw [inv_mul_le_iff₀ hKpos]
      have h2' := (div_le_iff₀ hdy).mp h2
      linarith
    · exact (div_le_iff₀ hdx).mp h1

private lemma not_mem_dom_mul_star_eq_zero {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (s : RayDoubleMetricSubsemigroup (RootedTreeSpace hG o) .root)
    {r : TreeBoundary hG o} (hr : r ∉ (treeRayForwardHom hG o s).1.dom) :
    raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o) r.toGeodesicRay *
      star s.1 * s.1 = 0 := by
  let e : DoubleMetricSemigroup (RootedTreeSpace hG o) :=
    raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o) r.toGeodesicRay
  rcases (mem_rayDoubleMetricSemigroup_iff.mp s.2).1 e
      (raySubsetDoubleMetricClass_mem_rayIdempotentFamily
        (RootedTreeSpace.root : RootedTreeSpace hG o) r.toGeodesicRay) with
    h0 | ⟨he, f, hf, hse, hfs⟩
  · exact h0
  · exfalso
    rcases hf with ⟨γ, rfl⟩
    let t : TreeBoundary hG o := treeRayEquivVertexRay hG o γ
    have ht_eq : t.toGeodesicRay = γ := by
      dsimp [t]; rw [← treeRayEquivVertexRay_symm_apply, Equiv.symm_apply_apply]
    have hmem : t ∈ (treeRayForwardHom hG o s).1.toPEquiv r := by
      rw [coe_treeRayForwardHom, mem_toPEquiv_treeRayToPartialBijection_iff]
      rw [ht_eq]; exact ⟨he, hse, hfs⟩
    exact hr (PartialBijection.mem_dom_iff.mpr ⟨t, hmem⟩)

private lemma not_mem_ran_mul_star_eq_zero {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (s : RayDoubleMetricSubsemigroup (RootedTreeSpace hG o) .root)
    {t : TreeBoundary hG o} (ht : t ∉ (treeRayForwardHom hG o s).1.ran) :
    raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o) t.toGeodesicRay *
      s.1 * star s.1 = 0 := by
  let e : DoubleMetricSemigroup (RootedTreeSpace hG o) :=
    raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o) t.toGeodesicRay
  rcases (mem_rayDoubleMetricSemigroup_iff.mp s.2).2 e
      (raySubsetDoubleMetricClass_mem_rayIdempotentFamily
        (RootedTreeSpace.root : RootedTreeSpace hG o) t.toGeodesicRay) with
    h0 | ⟨he, f, hf, hse, hfs⟩
  · simpa only [star_star] using h0
  · exfalso
    rcases hf with ⟨γ, rfl⟩
    let r : TreeBoundary hG o := treeRayEquivVertexRay hG o γ
    have hr_eq : r.toGeodesicRay = γ := by
      dsimp [r]; rw [← treeRayEquivVertexRay_symm_apply, Equiv.symm_apply_apply]
    have he_star : star e = e := raySubsetDoubleMetricClass_star _ _
    have hse' : s.1 * raySubsetDoubleMetricClass .root r.toGeodesicRay = e * s.1 := by
      have h := congrArg star hse
      simpa only [star_mul, star_star, raySubsetDoubleMetricClass_star,
        he_star, hr_eq] using h.symm
    have hmem : t ∈ (treeRayForwardHom hG o s).1.toPEquiv r := by
      rw [coe_treeRayForwardHom, mem_toPEquiv_treeRayToPartialBijection_iff]
      rw [hr_eq] at hse' ⊢
      exact ⟨by simpa only [star_star] using hfs, hse', by simpa only [star_star] using he⟩
    exact ht (PartialBijection.mem_ran_iff.mpr ⟨r, hmem⟩)

private lemma dist_root_le_of_mul_star_eq_zero {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (s : RayDoubleMetricSubsemigroup (RootedTreeSpace hG o) .root)
    (ρ : CompatibleDoubleMetric (RootedTreeSpace hG o))
    (hρ : Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) ρ = s.1)
    {r : TreeBoundary hG o}
    (h0 : raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o) r.toGeodesicRay *
      star s.1 * s.1 = 0) :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ ∀ x ∈ rayRange r.toGeodesicRay,
      ∀ y : RootedTreeSpace hG o, dist x .root ≤ φ (ρ.cross x y) := by
  let _ : Nonempty (RootedTreeSpace hG o) := ⟨.root⟩
  let A := rayRange r.toGeodesicRay
  let ρ_r := subsetDoubleMetric A (rayRange_nonempty r.toGeodesicRay)
  let τ : CompatibleDoubleMetric (RootedTreeSpace hG o) := ρ_r.comp ρ.inv
  have hτ0 : Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) τ *
      Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) ρ = 0 := by
    dsimp [τ]
    rw [← doubleMetricSemigroup_mul_mk, ← doubleMetricSemigroup_star_mk, hρ,
      ← subsetDoubleMetricClass_def]
    exact h0
  obtain ⟨φ₀, hφ₀, hbd⟩ := (doubleMetricSemigroup_mul_eq_zero_iff τ ρ .root).mp hτ0
  refine ⟨fun u ↦ max 0 (φ₀ (2 * u + 2) / 2), fun a b hab ↦
    max_le_max le_rfl (div_le_div_of_nonneg_right (hφ₀ (by linarith)) zero_le_two), fun x hx y ↦ ?_⟩
  have hτ_le : τ.cross y x ≤ ρ.cross x y + 2 := by
    dsimp [τ]
    rw [CompatibleDoubleMetric.cross_comp]
    have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ_r ρ.inv y x) ⟨x, rfl⟩
    dsimp only at hcs
    have hrx : (subsetDoubleMetric A (rayRange_nonempty r.toGeodesicRay)).cross x x = 1 := by
      rw [cross_subsetDoubleMetric_self, Metric.infDist_zero_of_mem hx, mul_zero, zero_add]
    have hrx' : ρ_r.cross x x = 1 := hrx
    have hinv : ρ.inv.cross y x = ρ.cross x y := rfl
    linarith
  have hdist := hbd x x y
  rw [dist_comm (.root : RootedTreeSpace hG o) x] at hdist
  have hle : 2 * dist x (.root : RootedTreeSpace hG o) ≤ φ₀ (2 * ρ.cross x y + 2) :=
    (by linarith : 2 * dist x (.root : RootedTreeSpace hG o) ≤ dist x .root + dist x .root).trans
      (hdist.trans (hφ₀ (by linarith)))
  exact (by linarith : dist x (.root : RootedTreeSpace hG o) ≤ φ₀ (2 * ρ.cross x y + 2) / 2).trans
    (le_max_right _ _)

private lemma exists_ray_cross_bound_hasseInt
    (s₁ s₂ :
      RayDoubleMetricSubsemigroup (RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ)) .root)
    (ρ₁ ρ₂ : CompatibleDoubleMetric (RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ)))
    (hρ₁ : Quotient.mk (doubleCoarseSetoid _) ρ₁ = s₁.1)
    (hρ₂ : Quotient.mk (doubleCoarseSetoid _) ρ₂ = s₂.1)
    (heq : treeRayForwardHom SimpleGraph.isTree_hasse_int (0 : ℤ) s₁ =
      treeRayForwardHom SimpleGraph.isTree_hasse_int (0 : ℤ) s₂)
    (r : TreeBoundary SimpleGraph.isTree_hasse_int (0 : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ (treeRayForwardHom SimpleGraph.isTree_hasse_int (0 : ℤ) s₁).1.toPEquiv r,
      ∀ u : Set.Ici (0 : ℝ),
        ρ₁.cross (r.toGeodesicRay u) (t.toGeodesicRay u) < C ∧
        ρ₂.cross (r.toGeodesicRay u) (t.toGeodesicRay u) < C := by
  by_cases hr : r ∈ (treeRayForwardHom SimpleGraph.isTree_hasse_int (0 : ℤ) s₁).1.dom
  · obtain ⟨t₀, ht₀⟩ := PartialBijection.mem_dom_iff.mp hr
    have ht₀' : t₀ ∈ (treeRayForwardHom SimpleGraph.isTree_hasse_int (0 : ℤ) s₂).1.toPEquiv r := by
      rwa [← heq]
    have h1 := ht₀; have h2 := ht₀'
    rw [coe_treeRayForwardHom, mem_toPEquiv_treeRayToPartialBijection_iff] at h1 h2
    have hne₁ : raySubsetDoubleMetricClass (RootedTreeSpace.root :
        RootedTreeSpace SimpleGraph.isTree_hasse_int 0) r.toGeodesicRay * star s₁.1 * s₁.1 ≠ 0 := by
      rw [h1.1]; exact raySubsetDoubleMetricClass_ne_zero _ _
    have hne₂ : raySubsetDoubleMetricClass (RootedTreeSpace.root :
        RootedTreeSpace SimpleGraph.isTree_hasse_int 0) r.toGeodesicRay * star s₂.1 * s₂.1 ≠ 0 := by
      rw [h2.1]; exact raySubsetDoubleMetricClass_ne_zero _ _
    obtain ⟨C₁, hC₁, hc₁⟩ := exists_cross_ray_lt_of_action SimpleGraph.isTree_hasse_int 0
      s₁ ρ₁ hρ₁ r t₀ hne₁ h1.2.1 h1.2.2
    obtain ⟨C₂, hC₂, hc₂⟩ := exists_cross_ray_lt_of_action SimpleGraph.isTree_hasse_int 0
      s₂ ρ₂ hρ₂ r t₀ hne₂ h2.2.1 h2.2.2
    refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun t ht u ↦ ?_⟩
    have hteq : t = t₀ := Option.some.inj
      ((Option.mem_def.mp ht).symm.trans (Option.mem_def.mp ht₀))
    subst hteq
    exact ⟨(hc₁ u).trans_le (le_max_left _ _), (hc₂ u).trans_le (le_max_right _ _)⟩
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    exact absurd (PartialBijection.mem_dom_iff.mpr ⟨t, ht⟩) hr

private lemma treeRayForwardHom_hasseInt_injective :
    Function.Injective (treeRayForwardHom SimpleGraph.isTree_hasse_int (0 : ℤ)) := by
  intro s₁ s₂ heq
  obtain ⟨ρ₁, hρ₁⟩ := Quotient.exists_rep s₁.1
  obtain ⟨ρ₂, hρ₂⟩ := Quotient.exists_rep s₂.1
  let p := (treeRayForwardHom SimpleGraph.isTree_hasse_int (0 : ℤ) s₁).1
  have hp2 : (treeRayForwardHom SimpleGraph.isTree_hasse_int (0 : ℤ) s₂).1 = p :=
    congrArg Subtype.val heq.symm
  obtain ⟨Cpos, hCpos, hc_pos⟩ := exists_ray_cross_bound_hasseInt s₁ s₂ ρ₁ ρ₂ hρ₁ hρ₂ heq
    posTreeBoundaryHasseInt
  obtain ⟨Cneg, hCneg, hc_neg⟩ := exists_ray_cross_bound_hasseInt s₁ s₂ ρ₁ ρ₂ hρ₁ hρ₂ heq
    negTreeBoundaryHasseInt
  let C : ℝ := max Cpos Cneg
  have hC : 0 < C := lt_of_lt_of_le hCpos (le_max_left _ _)
  have hc_all : ∀ r ∈ ({posTreeBoundaryHasseInt, negTreeBoundaryHasseInt} :
      Set (TreeBoundary SimpleGraph.isTree_hasse_int (0 : ℤ))), ∀ t ∈ p.toPEquiv r,
      ∀ u : Set.Ici (0 : ℝ),
        ρ₁.cross (r.toGeodesicRay u) (t.toGeodesicRay u) < C ∧
        ρ₂.cross (r.toGeodesicRay u) (t.toGeodesicRay u) < C := by
    intro r hr t ht u
    rcases hr with rfl | rfl
    · exact ⟨(hc_pos t ht u).1.trans_le (le_max_left _ _),
        (hc_pos t ht u).2.trans_le (le_max_left _ _)⟩
    · exact ⟨(hc_neg t ht u).1.trans_le (le_max_right _ _),
        (hc_neg t ht u).2.trans_le (le_max_right _ _)⟩
  have hex_dom : ∀ (s : RayDoubleMetricSubsemigroup (RootedTreeSpace SimpleGraph.isTree_hasse_int 0)
      .root) (ρ : CompatibleDoubleMetric (RootedTreeSpace SimpleGraph.isTree_hasse_int 0)),
      Quotient.mk (doubleCoarseSetoid _) ρ = s.1 →
      (treeRayForwardHom SimpleGraph.isTree_hasse_int 0 s).1 = p →
      ∀ r : TreeBoundary SimpleGraph.isTree_hasse_int 0,
      ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ u, 0 ≤ φ u) ∧
        (r ∉ p.dom → ∀ x ∈ rayRange r.toGeodesicRay, ∀ y, dist x .root ≤ φ (ρ.cross x y)) := by
    intro s ρ hρ hs_eq r
    by_cases hr : r ∈ p.dom
    · exact ⟨fun _ ↦ 0, monotone_const, fun _ ↦ le_rfl, fun hnot ↦ absurd hr hnot⟩
    · have hr' : r ∉ (treeRayForwardHom SimpleGraph.isTree_hasse_int 0 s).1.dom := by
        rwa [hs_eq]
      obtain ⟨φ, hφ, hbd⟩ := dist_root_le_of_mul_star_eq_zero SimpleGraph.isTree_hasse_int 0 s ρ hρ
        (not_mem_dom_mul_star_eq_zero SimpleGraph.isTree_hasse_int 0 s hr')
      exact ⟨fun u ↦ max 0 (φ u), fun _ _ hab ↦ max_le_max le_rfl (hφ hab),
        fun _ ↦ le_max_left _ _, fun _ x hx y ↦ (hbd x hx y).trans (le_max_right _ _)⟩
  have hex_ran : ∀ (s : RayDoubleMetricSubsemigroup (RootedTreeSpace SimpleGraph.isTree_hasse_int 0)
      .root) (ρ : CompatibleDoubleMetric (RootedTreeSpace SimpleGraph.isTree_hasse_int 0)),
      Quotient.mk (doubleCoarseSetoid _) ρ = s.1 →
      (treeRayForwardHom SimpleGraph.isTree_hasse_int 0 s).1 = p →
      ∀ t : TreeBoundary SimpleGraph.isTree_hasse_int 0,
      ∃ ψ : ℝ → ℝ, Monotone ψ ∧ (∀ u, 0 ≤ ψ u) ∧
        (t ∉ p.ran → ∀ y ∈ rayRange t.toGeodesicRay, ∀ x, dist .root y ≤ ψ (ρ.cross x y)) := by
    intro s ρ hρ hs_eq t
    by_cases ht : t ∈ p.ran
    · exact ⟨fun _ ↦ 0, monotone_const, fun _ ↦ le_rfl, fun hnot ↦ absurd ht hnot⟩
    · have ht' : t ∉ (treeRayForwardHom SimpleGraph.isTree_hasse_int 0 s).1.ran := by
        rwa [hs_eq]
      have h0 := not_mem_ran_mul_star_eq_zero SimpleGraph.isTree_hasse_int 0 s ht'
      have h0' : raySubsetDoubleMetricClass (RootedTreeSpace.root :
          RootedTreeSpace SimpleGraph.isTree_hasse_int 0) t.toGeodesicRay *
          star (star s.1) * star s.1 = 0 := by simpa only [star_star] using h0
      have hρ_inv : Quotient.mk (doubleCoarseSetoid _) ρ.inv = (star s).1 := by
        change _ = star s.1; rw [← hρ, doubleMetricSemigroup_star_mk]
      obtain ⟨ψ, hψ, hbd⟩ := dist_root_le_of_mul_star_eq_zero SimpleGraph.isTree_hasse_int 0
        (star s) ρ.inv hρ_inv h0'
      refine ⟨fun u ↦ max 0 (ψ u), fun _ _ hab ↦ max_le_max le_rfl (hψ hab),
        fun _ ↦ le_max_left _ _, fun _ y hy x ↦ ?_⟩
      rw [dist_comm (.root : RootedTreeSpace SimpleGraph.isTree_hasse_int 0) y]
      exact (hbd y hy x).trans (le_max_right _ _)
  obtain ⟨φ₁_pos, hφ₁_pos_m, hφ₁_pos_nn, hφ₁_pos⟩ :=
    hex_dom s₁ ρ₁ hρ₁ rfl posTreeBoundaryHasseInt
  obtain ⟨φ₁_neg, hφ₁_neg_m, hφ₁_neg_nn, hφ₁_neg⟩ :=
    hex_dom s₁ ρ₁ hρ₁ rfl negTreeBoundaryHasseInt
  obtain ⟨φ₂_pos, hφ₂_pos_m, hφ₂_pos_nn, hφ₂_pos⟩ :=
    hex_dom s₂ ρ₂ hρ₂ hp2 posTreeBoundaryHasseInt
  obtain ⟨φ₂_neg, hφ₂_neg_m, hφ₂_neg_nn, hφ₂_neg⟩ :=
    hex_dom s₂ ρ₂ hρ₂ hp2 negTreeBoundaryHasseInt
  obtain ⟨ψ₁_pos, hψ₁_pos_m, hψ₁_pos_nn, hψ₁_pos⟩ :=
    hex_ran s₁ ρ₁ hρ₁ rfl posTreeBoundaryHasseInt
  obtain ⟨ψ₁_neg, hψ₁_neg_m, hψ₁_neg_nn, hψ₁_neg⟩ :=
    hex_ran s₁ ρ₁ hρ₁ rfl negTreeBoundaryHasseInt
  obtain ⟨ψ₂_pos, hψ₂_pos_m, hψ₂_pos_nn, hψ₂_pos⟩ :=
    hex_ran s₂ ρ₂ hρ₂ hp2 posTreeBoundaryHasseInt
  obtain ⟨ψ₂_neg, hψ₂_neg_m, hψ₂_neg_nn, hψ₂_neg⟩ :=
    hex_ran s₂ ρ₂ hρ₂ hp2 negTreeBoundaryHasseInt
  let M₁ : ℝ → ℝ := fun u ↦ φ₁_pos u + φ₁_neg u + ψ₁_pos u + ψ₁_neg u
  let M₂ : ℝ → ℝ := fun u ↦ φ₂_pos u + φ₂_neg u + ψ₂_pos u + ψ₂_neg u
  have hM₁_m : Monotone M₁ := fun _ _ hab ↦
    add_le_add (add_le_add (add_le_add (hφ₁_pos_m hab) (hφ₁_neg_m hab)) (hψ₁_pos_m hab))
      (hψ₁_neg_m hab)
  have hM₂_m : Monotone M₂ := fun _ _ hab ↦
    add_le_add (add_le_add (add_le_add (hφ₂_pos_m hab) (hφ₂_neg_m hab)) (hψ₂_pos_m hab))
      (hψ₂_neg_m hab)
  let Φ : ℝ → ℝ := fun u ↦
    max (u + 2 * C) (max (M₁ u + ρ₂.cross .root .root) (M₂ u + ρ₁.cross .root .root))
  have hΦ_m : Monotone Φ := fun _ _ hab ↦
    max_le_max (by linarith) (max_le_max (by linarith [hM₁_m hab]) (by linarith [hM₂_m hab]))
  have hce : DoubleCoarseEquiv ρ₁ ρ₂ := by
    rw [doubleCoarseEquiv_iff_cross]
    refine ⟨Φ, hΦ_m, fun x y ↦ ?_⟩
    let rx := hasseTreeRayChoice x
    let ry := hasseTreeRayChoice y
    have hrx_mem : rx ∈ ({posTreeBoundaryHasseInt, negTreeBoundaryHasseInt} :
        Set (TreeBoundary SimpleGraph.isTree_hasse_int 0)) := hasseTreeRayChoice_eq_pos_or_neg x
    have hry_mem : ry ∈ ({posTreeBoundaryHasseInt, negTreeBoundaryHasseInt} :
        Set (TreeBoundary SimpleGraph.isTree_hasse_int 0)) := hasseTreeRayChoice_eq_pos_or_neg y
    have hx_ray : rx.toGeodesicRay ⟨x.depth, x.depth_nonneg⟩ = x :=
      eq_toGeodesicRay_depth_of_mem_rayRange (mem_rayRange_hasseTreeRayChoice x)
    have hy_ray : ry.toGeodesicRay ⟨y.depth, y.depth_nonneg⟩ = y :=
      eq_toGeodesicRay_depth_of_mem_rayRange (mem_rayRange_hasseTreeRayChoice y)
    by_cases hrx_dom : rx ∈ p.dom
    · obtain ⟨tx, htx⟩ := PartialBijection.mem_dom_iff.mp hrx_dom
      have hcr := hc_all rx hrx_mem tx htx ⟨x.depth, x.depth_nonneg⟩
      rw [hx_ray] at hcr
      let x' := tx.toGeodesicRay ⟨x.depth, x.depth_nonneg⟩
      refine ⟨?_, ?_⟩
      · have h1 := ρ₁.cross_le_cross_add_dist x x' y
        have h2 := ρ₂.dist_le_cross_add_cross_right x x' y
        exact (by linarith [hcr.1, hcr.2] : ρ₁.cross x y ≤ ρ₂.cross x y + 2 * C).trans
          (le_max_left _ _)
      · have h1 := ρ₂.cross_le_cross_add_dist x x' y
        have h2 := ρ₁.dist_le_cross_add_cross_right x x' y
        exact (by linarith [hcr.1, hcr.2] : ρ₂.cross x y ≤ ρ₁.cross x y + 2 * C).trans
          (le_max_left _ _)
    · by_cases hry_ran : ry ∈ p.ran
      · obtain ⟨sy, hsy⟩ := PartialBijection.mem_ran_iff.mp hry_ran
        have hcr := hc_all sy (eq_pos_or_neg_treeBoundaryHasseInt sy) ry hsy
          ⟨y.depth, y.depth_nonneg⟩
        rw [hy_ray] at hcr
        let y' := sy.toGeodesicRay ⟨y.depth, y.depth_nonneg⟩
        refine ⟨?_, ?_⟩
        · have h1 := ρ₁.cross_le_dist_add_cross x y' y
          have h2 := ρ₂.dist_le_cross_add_cross_left x y' y
          exact (by linarith [hcr.1, hcr.2] : ρ₁.cross x y ≤ ρ₂.cross x y + 2 * C).trans
            (le_max_left _ _)
        · have h1 := ρ₂.cross_le_dist_add_cross x y' y
          have h2 := ρ₁.dist_le_cross_add_cross_left x y' y
          exact (by linarith [hcr.1, hcr.2] : ρ₂.cross x y ≤ ρ₁.cross x y + 2 * C).trans
            (le_max_left _ _)
      · have hdx₁ : dist x (.root : RootedTreeSpace SimpleGraph.isTree_hasse_int 0) ≤
            φ₁_pos (ρ₁.cross x y) + φ₁_neg (ρ₁.cross x y) := by
          rcases hrx_mem with hrp | hrn
          · rw [hrp] at hrx_dom
            have := hφ₁_pos hrx_dom x (hrp ▸ mem_rayRange_hasseTreeRayChoice x) y
            linarith [hφ₁_neg_nn (ρ₁.cross x y)]
          · rw [hrn] at hrx_dom
            have := hφ₁_neg hrx_dom x (hrn ▸ mem_rayRange_hasseTreeRayChoice x) y
            linarith [hφ₁_pos_nn (ρ₁.cross x y)]
        have hdy₁ : dist (.root : RootedTreeSpace SimpleGraph.isTree_hasse_int 0) y ≤
            ψ₁_pos (ρ₁.cross x y) + ψ₁_neg (ρ₁.cross x y) := by
          rcases hry_mem with hrp | hrn
          · rw [hrp] at hry_ran
            have := hψ₁_pos hry_ran y (hrp ▸ mem_rayRange_hasseTreeRayChoice y) x
            linarith [hψ₁_neg_nn (ρ₁.cross x y)]
          · rw [hrn] at hry_ran
            have := hψ₁_neg hry_ran y (hrn ▸ mem_rayRange_hasseTreeRayChoice y) x
            linarith [hψ₁_pos_nn (ρ₁.cross x y)]
        have hdx₂ : dist x (.root : RootedTreeSpace SimpleGraph.isTree_hasse_int 0) ≤
            φ₂_pos (ρ₂.cross x y) + φ₂_neg (ρ₂.cross x y) := by
          rcases hrx_mem with hrp | hrn
          · rw [hrp] at hrx_dom
            have := hφ₂_pos hrx_dom x (hrp ▸ mem_rayRange_hasseTreeRayChoice x) y
            linarith [hφ₂_neg_nn (ρ₂.cross x y)]
          · rw [hrn] at hrx_dom
            have := hφ₂_neg hrx_dom x (hrn ▸ mem_rayRange_hasseTreeRayChoice x) y
            linarith [hφ₂_pos_nn (ρ₂.cross x y)]
        have hdy₂ : dist (.root : RootedTreeSpace SimpleGraph.isTree_hasse_int 0) y ≤
            ψ₂_pos (ρ₂.cross x y) + ψ₂_neg (ρ₂.cross x y) := by
          rcases hry_mem with hrp | hrn
          · rw [hrp] at hry_ran
            have := hψ₂_pos hry_ran y (hrp ▸ mem_rayRange_hasseTreeRayChoice y) x
            linarith [hψ₂_neg_nn (ρ₂.cross x y)]
          · rw [hrn] at hry_ran
            have := hψ₂_neg hry_ran y (hrn ▸ mem_rayRange_hasseTreeRayChoice y) x
            linarith [hψ₂_pos_nn (ρ₂.cross x y)]
        refine ⟨?_, ?_⟩
        · have ht1 := ρ₁.cross_le_dist_add_cross x .root y
          have ht2 := ρ₁.cross_le_cross_add_dist .root .root y
          exact (by linarith : ρ₁.cross x y ≤ M₂ (ρ₂.cross x y) + ρ₁.cross .root .root).trans
            ((le_max_right _ _).trans (le_max_right _ _))
        · have ht1 := ρ₂.cross_le_dist_add_cross x .root y
          have ht2 := ρ₂.cross_le_cross_add_dist .root .root y
          exact (by linarith : ρ₂.cross x y ≤ M₁ (ρ₁.cross x y) + ρ₂.cross .root .root).trans
            ((le_max_left _ _).trans (le_max_right _ _))
  exact Subtype.ext (by rw [← hρ₁, ← hρ₂]; exact Quotient.sound hce)

/-- Multiplicative isomorphism $M(\mathbb{R})_r \cong \mathrm{PB}(\mathrm{Bool})$ from
Corollary 6.4. -/
noncomputable def rayDoubleMetricSubsemigroup_real_mulEquiv_partialBijection_bool :
    RayDoubleMetricSubsemigroup ℝ 0 ≃* PartialBijection Bool :=
  let _ : Finite (TreeBoundary SimpleGraph.isTree_hasse_int (0 : ℤ)) :=
    Finite.of_equiv Bool treeBoundaryHasseIntEquivBool.symm
  let e₁ : RayDoubleMetricSubsemigroup ℝ 0 ≃*
      RayDoubleMetricSubsemigroup (RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ)) .root :=
    (isometryDoubleMetricEquiv rootedTreeSpace_hasseInt_isometry_real .root).symm
  let e₂ :
      RayDoubleMetricSubsemigroup (RootedTreeSpace SimpleGraph.isTree_hasse_int (0 : ℤ)) .root ≃*
        PartialLocallyBiLipschitz (TreeBoundary SimpleGraph.isTree_hasse_int (0 : ℤ)) :=
    MulEquiv.ofBijective (treeRayForwardHom SimpleGraph.isTree_hasse_int 0)
      ⟨treeRayForwardHom_hasseInt_injective, treeRayForwardHom_surjective _ 0⟩
  let e₃ : PartialLocallyBiLipschitz (TreeBoundary SimpleGraph.isTree_hasse_int (0 : ℤ)) ≃*
      PartialBijection (TreeBoundary SimpleGraph.isTree_hasse_int (0 : ℤ)) :=
    MulEquiv.ofBijective (PartialLocallyBiLipschitz.subtypeMulHom _)
      ⟨PartialLocallyBiLipschitz.subtypeMulHom_injective _,
        fun p ↦ ⟨⟨p, partialLocallyBiLipschitz_of_finite p⟩, rfl⟩⟩
  e₁.trans (e₂.trans (e₃.trans (PartialBijection.congr treeBoundaryHasseIntEquivBool)))

/-- Multiplicative isomorphism $M(\mathbb{R})_r \cong \mathrm{PB}(\mathrm{Fin}\,2)$ from
Corollary 6.4 ($M(\mathbb{R})_r \cong \mathrm{PB}(\{0, 1\})$). -/
noncomputable def rayDoubleMetricSubsemigroup_real_mulEquiv_partialBijection_fin_two :
    RayDoubleMetricSubsemigroup ℝ 0 ≃* PartialBijection (Fin 2) :=
  rayDoubleMetricSubsemigroup_real_mulEquiv_partialBijection_bool.trans
    (PartialBijection.congr
      { toFun := fun b ↦ if b then 1 else 0
        invFun := fun i ↦ i = 1
        left_inv := fun b ↦ by cases b <;> simp
        right_inv := fun i ↦ by fin_cases i <;> simp })

end RealRaySemigroup

end Papers.arxiv_2212_01863
