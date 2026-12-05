module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2208_14917.GlobalPairing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniformity Criterion and Surjectivity of `∂_X` for Essentially Euclidean Lattices

Formalizes Section 3.2 and Theorem 4.8 (`arXiv:2208.14917v1`):
- `puncturedBlockBall` (`ℬ*(x, R) = ℬ(x, R) \ ℬ(x, 0)`);
- `isUniformFn_of_trunc_blockBall_eq`;
- `trunc_union_sub_of_globalPairing_eq_zero`;
- `isUniformFn_of_globalPairing_eq_zero`;
- `surjective_uniformDiff_of_isEssentiallyEuclidean`.
-/

@[expose] public section
universe u v w uS
namespace Papers.arxiv_2208_14917
open SymMultigraph Multiplicative PointedConfig

section UniformityCriterion
variable {S : Type uS} {I : Interaction S} {base : S}
  {G : Type w} [CommGroup G] [Group.FG G] {L : CrystalLattice.{u, v, w} G}

/-- Punctured block ball `ℬ*(x, R) = ℬ(x, R) \ ℬ(x, 0)`. -/
noncomputable def puncturedBlockBall (C : BlockCoordinate L L.dim)
    (x : L.toSymMultigraph.V) (R : ℕ) : Set L.toSymMultigraph.V :=
  C.blockBall x R \ C.blockBall x 0

@[simp, grind =] theorem mem_puncturedBlockBall (C : BlockCoordinate L L.dim)
    {x y : L.toSymMultigraph.V} {R : ℕ} :
    y ∈ puncturedBlockBall C x R ↔ y ∈ C.blockBall x R ∧ y ∉ C.blockBall x 0 := Iff.rfl

/-- If there exists `R` such that for every finite `Λ` and `x ∈ X`,
`(ι^Λ - ι^{Λ \ ℬ(x, 0)}) f = (ι^{Λ ∩ ℬ(x, R)} - ι^{Λ ∩ ℬ*(x, R)}) f`, then `f` is uniform on
`L.toSymMultigraph`. -/
theorem isUniformFn_of_trunc_blockBall_eq (C : BlockCoordinate L L.dim)
    {f : PointedConfig S base L.toSymMultigraph.V → ℝ} {R : ℕ}
    (hcrit : ∀ (Λ : Finset L.toSymMultigraph.V) (x : L.toSymMultigraph.V),
      trunc base ↑Λ f - trunc base ((↑Λ : Set L.toSymMultigraph.V) \ C.blockBall x 0) f =
        trunc base (↑Λ ∩ C.blockBall x R) f -
          trunc base (↑Λ ∩ puncturedBlockBall C x R) f) :
    IsUniformFn base L.toSymMultigraph f := by
  classical
  have hdiff_trunc : ∀ (Λ : Finset L.toSymMultigraph.V) (x : L.toSymMultigraph.V)
      (η : PointedConfig S base L.toSymMultigraph.V),
      ∑ Δ ∈ η.support.powerset.filter (fun Δ : Finset L.toSymMultigraph.V ↦
        (↑Δ : Set L.toSymMultigraph.V) ⊆ ↑Λ ∧ (↑Δ ∩ C.blockBall x 0).Nonempty),
        clusterCoeff base f Δ (η.projFinset Δ) =
      ∑ Δ ∈ η.support.powerset.filter (fun Δ : Finset L.toSymMultigraph.V ↦
        (↑Δ : Set L.toSymMultigraph.V) ⊆ ↑Λ ∩ C.blockBall x R ∧
          (↑Δ ∩ C.blockBall x 0).Nonempty),
        clusterCoeff base f Δ (η.projFinset Δ) := by
    intro Λ x η
    have hspec := congrFun (hcrit Λ x) η
    change trunc base (↑Λ : Set L.toSymMultigraph.V) f η -
        trunc base ((↑Λ : Set L.toSymMultigraph.V) \ C.blockBall x 0) f η =
      trunc base (↑Λ ∩ C.blockBall x R) f η -
        trunc base (↑Λ ∩ puncturedBlockBall C x R) f η at hspec
    rw [trunc_eq_sum_clusterCoeff base (↑Λ : Set L.toSymMultigraph.V) f η,
      trunc_eq_sum_clusterCoeff base ((↑Λ : Set L.toSymMultigraph.V) \ C.blockBall x 0) f η,
      trunc_eq_sum_clusterCoeff base (↑Λ ∩ C.blockBall x R) f η,
      trunc_eq_sum_clusterCoeff base (↑Λ ∩ puncturedBlockBall C x R) f η] at hspec
    let P₁ := η.support.powerset.filter (fun Δ : Finset L.toSymMultigraph.V ↦
      (↑Δ : Set L.toSymMultigraph.V) ⊆ ↑Λ)
    let Q₁ := η.support.powerset.filter (fun Δ : Finset L.toSymMultigraph.V ↦
      (↑Δ : Set L.toSymMultigraph.V) ⊆ (↑Λ : Set L.toSymMultigraph.V) \ C.blockBall x 0)
    let R₁ := η.support.powerset.filter (fun Δ : Finset L.toSymMultigraph.V ↦
      (↑Δ : Set L.toSymMultigraph.V) ⊆ ↑Λ ∧ (↑Δ ∩ C.blockBall x 0).Nonempty)
    let P₂ := η.support.powerset.filter (fun Δ : Finset L.toSymMultigraph.V ↦
      (↑Δ : Set L.toSymMultigraph.V) ⊆ ↑Λ ∩ C.blockBall x R)
    let Q₂ := η.support.powerset.filter (fun Δ : Finset L.toSymMultigraph.V ↦
      (↑Δ : Set L.toSymMultigraph.V) ⊆ ↑Λ ∩ puncturedBlockBall C x R)
    let R₂ := η.support.powerset.filter (fun Δ : Finset L.toSymMultigraph.V ↦
      (↑Δ : Set L.toSymMultigraph.V) ⊆ ↑Λ ∩ C.blockBall x R ∧
        (↑Δ ∩ C.blockBall x 0).Nonempty)
    have hsplit₁ : ∑ Δ ∈ P₁, clusterCoeff base f Δ (η.projFinset Δ) -
        ∑ Δ ∈ Q₁, clusterCoeff base f Δ (η.projFinset Δ) =
        ∑ Δ ∈ R₁, clusterCoeff base f Δ (η.projFinset Δ) := by
      have hd : Disjoint Q₁ R₁ := Finset.disjoint_left.mpr fun Δ hq hr ↦ by
        rw [Finset.mem_filter] at hq hr
        obtain ⟨z, hzΔ, hz0⟩ := hr.2.2
        exact (hq.2 hzΔ).2 hz0
      have hu : Q₁ ∪ R₁ = P₁ := Finset.ext fun Δ ↦ by
        simp only [Q₁, R₁, P₁, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
          · exact ⟨h1, h2.trans Set.sdiff_subset⟩
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hne : ((↑Δ : Set L.toSymMultigraph.V) ∩ C.blockBall x 0).Nonempty
          · exact Or.inr ⟨h1, h2, hne⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            exact Or.inl ⟨h1, fun z hz ↦ ⟨h2 hz, fun hm ↦ by
              have : z ∈ (↑Δ : Set L.toSymMultigraph.V) ∩ C.blockBall x 0 := ⟨hz, hm⟩
              rw [hne] at this; exact this⟩⟩
      rw [← hu, Finset.sum_union hd]; ring
    have hsplit₂ : ∑ Δ ∈ P₂, clusterCoeff base f Δ (η.projFinset Δ) -
        ∑ Δ ∈ Q₂, clusterCoeff base f Δ (η.projFinset Δ) =
        ∑ Δ ∈ R₂, clusterCoeff base f Δ (η.projFinset Δ) := by
      have hd : Disjoint Q₂ R₂ := Finset.disjoint_left.mpr fun Δ hq hr ↦ by
        rw [Finset.mem_filter] at hq hr
        obtain ⟨z, hzΔ, hz0⟩ := hr.2.2
        exact (hq.2 hzΔ).2.2 hz0
      have hu : Q₂ ∪ R₂ = P₂ := Finset.ext fun Δ ↦ by
        simp only [Q₂, R₂, P₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
          · exact ⟨h1, fun z hz ↦ ⟨(h2 hz).1, (h2 hz).2.1⟩⟩
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hne : ((↑Δ : Set L.toSymMultigraph.V) ∩ C.blockBall x 0).Nonempty
          · exact Or.inr ⟨h1, h2, hne⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            exact Or.inl ⟨h1, fun z hz ↦ ⟨(h2 hz).1, (h2 hz).2, fun hm ↦ by
              have : z ∈ (↑Δ : Set L.toSymMultigraph.V) ∩ C.blockBall x 0 := ⟨hz, hm⟩
              rw [hne] at this; exact this⟩⟩
      rw [← hu, Finset.sum_union hd]; ring
    change ∑ Δ ∈ R₁, clusterCoeff base f Δ (η.projFinset Δ) =
      ∑ Δ ∈ R₂, clusterCoeff base f Δ (η.projFinset Δ)
    rw [← hsplit₁, ← hsplit₂, hspec]
  have hvanish : ∀ (Λ : Finset L.toSymMultigraph.V),
      ¬ C.blockDiam (↑Λ : Set L.toSymMultigraph.V) ≤ R → clusterCoeff base f Λ = 0 := by
    intro Λ hΛ
    suffices hmin : ∀ k : ℕ, ∀ Γ : Finset L.toSymMultigraph.V,
        Γ.card ≤ k → ¬ C.blockDiam (↑Γ : Set L.toSymMultigraph.V) ≤ R →
        clusterCoeff base f Γ = 0 from hmin Λ.card Λ le_rfl hΛ
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro Γ hΓk hΓdiam
      funext σ
      by_cases hbase : ∃ z : ↥Γ, σ z = base
      · exact clusterCoeff_isNormalizedCylinder base f Γ σ hbase
      · push Not at hbase
        let η := extendFinset base Γ σ
        have hsupp : η.support = Γ := by
          ext z; by_cases hz : z ∈ Γ
          · refine ⟨fun _ ↦ hz, fun _ ↦ mem_support.mpr ?_⟩
            change extendFinset base Γ σ z ≠ base
            rw [show extendFinset base Γ σ z = σ ⟨z, hz⟩ from dite_eq_left hz]
            exact hbase ⟨z, hz⟩
          · refine ⟨fun h ↦ ?_, fun h ↦ absurd h hz⟩
            exfalso; apply mem_support.mp h
            change extendFinset base Γ σ z = base
            exact dite_eq_right hz
        have hpair : ∃ x ∈ Γ, ∃ y ∈ Γ, ¬ C.blockDist x y ≤ R := by
          by_contra! hle
          apply hΓdiam; rw [BlockCoordinate.blockDiam_def]
          refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
          rw [← C.coe_blockDist_eq_blockEdist]; exact_mod_cast hle x hx y hy
        obtain ⟨x, hxΓ, y, hyΓ, hxy⟩ := hpair
        have hdiff := hdiff_trunc Γ x η
        have hzero_sub : ∀ Δ : Finset L.toSymMultigraph.V,
            Δ ≠ Γ → (↑Δ : Set L.toSymMultigraph.V) ⊆ ↑Γ →
            (↑Δ ∩ C.blockBall x 0).Nonempty →
            ¬ (↑Δ : Set L.toSymMultigraph.V) ⊆ ↑Γ ∩ C.blockBall x R →
            clusterCoeff base f Δ = 0 := fun Δ hne hΔΓ ⟨w, hwΔ, hw0⟩ hnot ↦ by
          have hlt : Δ.card < k :=
            lt_of_lt_of_le (Finset.card_lt_card
              ((Finset.coe_subset.mp hΔΓ).ssubset_of_ne hne)) hΓk
          refine ih Δ.card hlt Δ le_rfl fun hdiam ↦ hnot fun z hz ↦ ?_
          refine ⟨hΔΓ hz, C.mem_blockBall.mpr ?_⟩
          have hwz : C.blockEdist w z ≤ R := le_trans
            (by rw [BlockCoordinate.blockDiam_def]
                exact le_iSup₂_of_le w hwΔ (le_iSup₂_of_le z hz le_rfl))
            hdiam
          have hxw : C.blockDist x w = 0 := Nat.le_zero.mp (C.mem_blockBall.mp hw0)
          have hwzN : C.blockDist w z ≤ R := by
            rw [← C.coe_blockDist_eq_blockEdist] at hwz; exact_mod_cast hwz
          exact (C.blockDist_triangle x w z).trans (by rw [hxw, zero_add]; exact hwzN)
        let S₁ := η.support.powerset.filter (fun Δ : Finset L.toSymMultigraph.V ↦
          (↑Δ : Set L.toSymMultigraph.V) ⊆ ↑Γ ∧ (↑Δ ∩ C.blockBall x 0).Nonempty)
        let S₂ := η.support.powerset.filter (fun Δ : Finset L.toSymMultigraph.V ↦
          (↑Δ : Set L.toSymMultigraph.V) ⊆ ↑Γ ∩ C.blockBall x R ∧
            (↑Δ ∩ C.blockBall x 0).Nonempty)
        have hS₂_sub : S₂ ⊆ S₁.erase Γ := fun Δ hΔ ↦ by
          rw [Finset.mem_filter] at hΔ
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hΔ.1,
            hΔ.2.1.trans Set.inter_subset_left, hΔ.2.2⟩⟩
          rintro rfl
          exact hxy (C.mem_blockBall.mp (hΔ.2.1 hyΓ).2)
        have hΓmem : Γ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsupp.symm.subset,
          Set.Subset.rfl, ⟨x, hxΓ, C.mem_blockBall.mpr (C.blockDist_self x ▸ Nat.zero_le 0)⟩⟩
        have hΓproj : η.projFinset Γ = σ := funext fun ⟨z, hz⟩ ↦ by
          change extendFinset base Γ σ z = σ ⟨z, hz⟩
          classical exact dite_eq_left hz
        have hS₁_sum : ∑ Δ ∈ S₁, clusterCoeff base f Δ (η.projFinset Δ) =
            clusterCoeff base f Γ σ + ∑ Δ ∈ S₂, clusterCoeff base f Δ (η.projFinset Δ) := by
          rw [← Finset.add_sum_erase S₁ _ hΓmem, hΓproj]
          congr 1
          refine (Finset.sum_subset hS₂_sub fun Δ hΔ hnot ↦ ?_).symm
          rw [Finset.mem_erase, Finset.mem_filter] at hΔ
          have hnot' : ¬ (↑Δ : Set L.toSymMultigraph.V) ⊆ ↑Γ ∩ C.blockBall x R := fun hsub ↦
            hnot (Finset.mem_filter.mpr ⟨hΔ.2.1, hsub, hΔ.2.2.2⟩)
          rw [hzero_sub Δ hΔ.1 hΔ.2.2.1 hΔ.2.2.2 hnot']; rfl
        have hsum_eq : ∑ Δ ∈ S₁, clusterCoeff base f Δ (η.projFinset Δ) =
            ∑ Δ ∈ S₂, clusterCoeff base f Δ (η.projFinset Δ) := hdiff
        change clusterCoeff base f Γ σ = (0 : (↥Γ → S) → ℝ) σ
        change clusterCoeff base f Γ σ = 0
        linarith
  have hdiam_fin : L.toSymMultigraph.diam C.fundDom < ⊤ := C.diam_fundDom_lt_top
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℕ, L.toSymMultigraph.diam C.fundDom ≤ D₀ := by
    cases hd : L.toSymMultigraph.diam C.fundDom with
    | top => rw [hd] at hdiam_fin; simp at hdiam_fin
    | coe n => exact ⟨n, le_rfl⟩
  refine ⟨(D₀ + 1) * R + D₀, fun Λ hΛ ↦ hvanish Λ fun hle ↦ hΛ ?_⟩
  calc L.toSymMultigraph.diam (↑Λ : Set L.toSymMultigraph.V)
      ≤ (L.toSymMultigraph.diam C.fundDom + 1) * C.blockDiam (↑Λ : Set L.toSymMultigraph.V) +
          L.toSymMultigraph.diam C.fundDom := diam_le_of_blockDiam C
    _ ≤ ((D₀ : ℕ∞) + 1) * (R : ℕ∞) + (D₀ : ℕ∞) := by gcongr
    _ = (((D₀ + 1) * R + D₀ : ℕ) : ℕ∞) := by push_cast; rfl

private lemma conservedEvalOn_mem_conservedImageCard_of_finite
    (I : Interaction S) (base : S) {V : Type v} {A : Set V} (hA : A.Finite)
    (η : PointedConfig S base V) :
    conservedEvalOn I A η ∈ conservedImageCard I base A.ncard := by
  rw [Set.ncard_eq_toFinset_card A hA, ← range_conservedEvalFin_finset_eq I base hA.toFinset]
  refine ⟨η.projFinset hA.toFinset, ?_⟩
  rw [← conservedEvalOn_coe_finset I hA.toFinset η, hA.coe_toFinset]

private lemma globalPairing_eq_zero_split_blockBall
    (C : BlockCoordinate L L.dim) (hIQ : I.IsIrreduciblyQuantified base)
    (hEE : C.IsEssentiallyEuclideanCoord)
    {R : ℕ} {f : PointedConfig S base L.toSymMultigraph.V → ℝ}
    (hf : IsRUniformForm R (formDiff I base L.toSymMultigraph f))
    (hzero : ∀ α β : conservedImageMonoid I base, globalPairing C f R α β = 0)
    {z₁ z₂ : L.toSymMultigraph.V} {r₁ r₂ : ℕ}
    (hord : 1 < L.dim ∨
      C.coord z₁ ⟨0, L.rank_pos⟩ + (r₁ : ℤ) + (R : ℤ) <
        C.coord z₂ ⟨0, L.rank_pos⟩ - (r₂ : ℤ))
    (hsep : C.blockBall z₂ r₂ ⊆ Set.univ \ C.blockSetBall (C.blockBall z₁ r₁) R)
    (η : PointedConfig S base L.toSymMultigraph.V) :
    trunc base (C.blockBall z₁ r₁ ∪ C.blockBall z₂ r₂) f η =
      trunc base (C.blockBall z₁ r₁) f η + trunc base (C.blockBall z₂ r₂) f η := by
  let D₁ := C.blockBall z₁ r₁
  let D₂ := C.blockBall z₂ r₂
  have hdist : (R : ℕ∞) < L.toSymMultigraph.setEdist D₁ D₂ :=
    (lt_blockSetEdist_of_subset_compl_blockSetBall C hsep).2
  have hα : conservedEvalOn I D₁ η ∈ conservedImageCard I base D₁.ncard :=
    conservedEvalOn_mem_conservedImageCard_of_finite I base (C.blockBall_finite z₁ r₁) η
  have hβ : conservedEvalOn I D₂ η ∈ conservedImageCard I base D₂.ncard :=
    conservedEvalOn_mem_conservedImageCard_of_finite I base (C.blockBall_finite z₂ r₂) η
  let α : conservedImageMonoid I base :=
    ⟨conservedEvalOn I D₁ η, (mem_conservedImageMonoid (I := I) (base := base)).mpr ⟨D₁.ncard, hα⟩⟩
  let β : conservedImageMonoid I base :=
    ⟨conservedEvalOn I D₂ η, (mem_conservedImageMonoid (I := I) (base := base)).mpr ⟨D₂.ncard, hβ⟩⟩
  have hgp : localPairing I base f D₁ D₂ α.1 β.1 = globalPairing C f R α β := by
    rcases hord with hd | hlr
    · exact globalPairing_eq_localPairing_of_one_lt_dim C hIQ hEE hf hd hsep hα hβ
    · exact globalPairing_eq_localPairing_of_ordered C hIQ hEE hf hlr hα hβ
  have hloc := localPairing_conservedEvalOn L.isLocallyFinite hIQ hf
    (C.blockBall_isConnectedSubset z₁ r₁) (C.blockBall_isConnectedSubset z₂ r₂) hdist η
  change trunc base (D₁ ∪ D₂) f η - trunc base D₁ f η - trunc base D₂ f η =
    localPairing I base f D₁ D₂ α.1 β.1 at hloc
  rw [hgp, hzero α β] at hloc
  linarith

private lemma dim_one_far_blockBall (C : BlockCoordinate L L.dim)
    (hEE : C.IsEssentiallyEuclideanCoord) (right : Bool)
    (R r : ℕ) (Λ : Set L.toSymMultigraph.V) (hΛ : Λ.Finite) :
    ∃ z : L.toSymMultigraph.V,
      (∀ y ∈ C.blockBall z r, ∀ w ∈ Λ,
        if right then C.coord w ⟨0, L.rank_pos⟩ + (R : ℤ) < C.coord y ⟨0, L.rank_pos⟩
        else C.coord y ⟨0, L.rank_pos⟩ + (R : ℤ) < C.coord w ⟨0, L.rank_pos⟩) ∧
      (∀ w ∈ Λ,
        if right then C.coord w ⟨0, L.rank_pos⟩ + (R : ℤ) < C.coord z ⟨0, L.rank_pos⟩ - (r : ℤ)
        else C.coord z ⟨0, L.rank_pos⟩ + (r : ℤ) + (R : ℤ) < C.coord w ⟨0, L.rank_pos⟩) ∧
      C.blockBall z r ⊆ Set.univ \ C.blockSetBall Λ R := by
  classical
  let s := hΛ.toFinset
  let b : ℤ := if hs : s.Nonempty then
      (if right then s.sup' hs (fun w ↦ C.coord w ⟨0, L.rank_pos⟩)
       else s.inf' hs (fun w ↦ C.coord w ⟨0, L.rank_pos⟩))
    else 0
  let c : ℤ := if right then b + (R : ℤ) + (r : ℤ) + 1 else b - (R : ℤ) - (r : ℤ) - 1
  let z := axisShiftVert C c
  have h0 : ∀ w ∈ Λ,
      if right then C.coord w ⟨0, L.rank_pos⟩ + (R : ℤ) < C.coord z ⟨0, L.rank_pos⟩ - (r : ℤ)
      else C.coord z ⟨0, L.rank_pos⟩ + (r : ℤ) + (R : ℤ) < C.coord w ⟨0, L.rank_pos⟩ := by
    intro w hw
    have hcz : C.coord z ⟨0, L.rank_pos⟩ = c := by simp [z]
    have hws : w ∈ s := hΛ.mem_toFinset.mpr hw
    have hs : s.Nonempty := ⟨w, hws⟩
    cases right
    · have hw_ge : b ≤ C.coord w ⟨0, L.rank_pos⟩ := by
        dsimp only [b]; rw [dite_eq_left hs]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Finset.inf'_le (fun u ↦ C.coord u ⟨0, L.rank_pos⟩) hws
      have hc_eq : c = b - (R : ℤ) - (r : ℤ) - 1 := rfl
      rw [hcz, hc_eq]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hw_le : C.coord w ⟨0, L.rank_pos⟩ ≤ b := by
        dsimp only [b]; rw [dite_eq_left hs]; simp only [↓reduceIte]
        exact Finset.le_sup' (fun u ↦ C.coord u ⟨0, L.rank_pos⟩) hws
      have hc_eq : c = b + (R : ℤ) + (r : ℤ) + 1 := rfl
      rw [hcz, hc_eq]; simp only [↓reduceIte]; omega
  have h1 : ∀ y ∈ C.blockBall z r, ∀ w ∈ Λ,
      if right then C.coord w ⟨0, L.rank_pos⟩ + (R : ℤ) < C.coord y ⟨0, L.rank_pos⟩
      else C.coord y ⟨0, L.rank_pos⟩ + (R : ℤ) < C.coord w ⟨0, L.rank_pos⟩ := by
    intro y hy w hw
    have hb := blockDist_coord0_bound C hEE L.rank_pos hy
    have hw0 := h0 w hw
    cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw0 ⊢ <;> omega
  refine ⟨z, h1, h0, fun y hy ↦ ⟨trivial, fun hm ↦ ?_⟩⟩
  obtain ⟨w, hw, hwy⟩ := C.mem_blockSetBall.mp hm
  have hy_ineq := h1 y hy w hw
  have hb := blockDist_coord0_bound C hEE L.rank_pos (C.mem_blockBall.mpr hwy)
  cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy_ineq <;> omega

private lemma peel_step_of_split
    (C : BlockCoordinate L L.dim) (hIQ : I.IsIrreduciblyQuantified base)
    (hEE : C.IsEssentiallyEuclideanCoord)
    {R : ℕ} {f : PointedConfig S base L.toSymMultigraph.V → ℝ}
    (hf : IsRUniformForm R (formDiff I base L.toSymMultigraph f))
    (hzero : ∀ α β : conservedImageMonoid I base, globalPairing C f R α β = 0)
    {x : L.toSymMultigraph.V} {Y A B : Set L.toSymMultigraph.V}
    (hAfin : A.Finite) (hBfin : B.Finite)
    (hAY : A ⊆ Y) (hYconn : L.toSymMultigraph.IsConnectedSubset Y)
    (hY_setBall_disj : Y ⊆ Set.univ \ L.toSymMultigraph.setBall (C.blockBall x 0) R)
    (hYdisj_B : Disjoint Y (C.blockBall x R)) (hBY : Disjoint B Y)
    (hB_disj_BxR : Disjoint B (C.blockBall x R))
    (hD_pair : ∀ (k : ℕ) (S₀ : Set L.toSymMultigraph.V), S₀.Finite →
      ∃ (z₁ : L.toSymMultigraph.V) (r₁ r' : ℕ),
        k ≤ (C.blockBall z₁ r₁).ncard ∧
        C.blockBall z₁ r₁ ⊆ Y ∧
        B ∪ C.blockBall x R ⊆ C.blockBall x r' ∧
        Disjoint (C.blockBall z₁ r₁) (S₀ ∪ C.blockBall x r') ∧
        C.blockBall z₁ r₁ ⊆ Set.univ \ C.blockSetBall (C.blockBall x r') R ∧
        (1 < L.dim ∨
          C.coord x ⟨0, L.rank_pos⟩ + (r' : ℤ) + (R : ℤ) <
            C.coord z₁ ⟨0, L.rank_pos⟩ - (r₁ : ℤ) ∨
          C.coord z₁ ⟨0, L.rank_pos⟩ + (r₁ : ℤ) + (R : ℤ) <
            C.coord x ⟨0, L.rank_pos⟩ - (r' : ℤ)))
    (η : PointedConfig S base L.toSymMultigraph.V)
    (hη_sup : η = η.restrict (A ∪ B ∪ C.blockBall x R)) :
    trunc base (A ∪ B ∪ C.blockBall x R) f η -
      trunc base (A ∪ B ∪ puncturedBlockBall C x R) f η =
    trunc base (B ∪ C.blockBall x R) f η -
      trunc base (B ∪ puncturedBlockBall C x R) f η := by
  classical
  have hlhs1 : trunc base (A ∪ B ∪ C.blockBall x R) f η = f η := by
    rw [trunc_apply, ← hη_sup]
  have hdisj_Ax0 : Disjoint A (C.blockBall x 0) :=
    Set.disjoint_left.mpr fun w hwA hw0 ↦
      (hY_setBall_disj (hAY hwA)).2 (SymMultigraph.mem_setBall.mpr ⟨w, hw0, by simp⟩)
  have hdisj_AB_x0 : A ∪ B ∪ puncturedBlockBall C x R =
      (A ∪ B ∪ C.blockBall x R) ∩ (Set.univ \ C.blockBall x 0) := by
    ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, Set.mem_sdiff, true_and,
      mem_puncturedBlockBall]
    constructor
    · rintro ((hwA | hwB) | ⟨hwR, hw0⟩)
      · exact ⟨Or.inl (Or.inl hwA), fun hm ↦ Set.disjoint_left.mp hdisj_Ax0 hwA hm⟩
      · exact ⟨Or.inl (Or.inr hwB), fun hm ↦ Set.disjoint_left.mp hB_disj_BxR hwB
          (C.mem_blockBall.mpr ((C.mem_blockBall.mp hm).trans (Nat.zero_le R)))⟩
      · exact ⟨Or.inr hwR, hw0⟩
    · rintro ⟨(hwA | hwB) | hwR, hw0⟩
      · exact Or.inl (Or.inl hwA)
      · exact Or.inl (Or.inr hwB)
      · exact Or.inr ⟨hwR, hw0⟩
  have hdisj_B_x0 : B ∪ puncturedBlockBall C x R =
      (B ∪ C.blockBall x R) ∩ (Set.univ \ C.blockBall x 0) := by
    ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, Set.mem_sdiff, true_and,
      mem_puncturedBlockBall]
    constructor
    · rintro (hwB | ⟨hwR, hw0⟩)
      · exact ⟨Or.inl hwB, fun hm ↦ Set.disjoint_left.mp hB_disj_BxR hwB
          (C.mem_blockBall.mpr ((C.mem_blockBall.mp hm).trans (Nat.zero_le R)))⟩
      · exact ⟨Or.inr hwR, hw0⟩
    · rintro ⟨hwB | hwR, hw0⟩
      · exact Or.inl hwB
      · exact Or.inr ⟨hwR, hw0⟩
  have hlhs2 : trunc base (A ∪ B ∪ puncturedBlockBall C x R) f η =
      f (η.restrict (Set.univ \ C.blockBall x 0)) := by
    rw [trunc_apply, hdisj_AB_x0]; nth_rw 2 [hη_sup]; rw [PointedConfig.restrict_restrict]
  have hrhs1 : trunc base (B ∪ C.blockBall x R) f η = f (η.restrict (B ∪ C.blockBall x R)) := rfl
  have hrhs2 : trunc base (B ∪ puncturedBlockBall C x R) f η =
      f ((η.restrict (B ∪ C.blockBall x R)).restrict (Set.univ \ C.blockBall x 0)) := by
    rw [trunc_apply, hdisj_B_x0, PointedConfig.restrict_restrict]
  rw [hlhs1, hlhs2, hrhs1, hrhs2]
  let k := hAfin.toFinset.card
  obtain ⟨z₁, r₁, r', hk₁, hD₁Y, hD₁'_sub, hD₁_disj, hD₁_sep, hord⟩ :=
    hD_pair k (A ∪ B ∪ C.blockBall x R) ((hAfin.union hBfin).union (C.blockBall_finite x R))
  let D₁ := C.blockBall z₁ r₁
  let D₁' := C.blockBall x r'
  have hα_A : conservedEvalOn I A η ∈ conservedImageCard I base k := by
    rw [← hAfin.coe_toFinset, conservedEvalOn_coe_finset I hAfin.toFinset η,
      ← range_conservedEvalFin_finset_eq I base hAfin.toFinset]
    exact ⟨η.projFinset hAfin.toFinset, rfl⟩
  have hα_D₁ : conservedEvalOn I A η ∈ conservedImageCard I base D₁.ncard :=
    conservedImageCard_mono I base hk₁ hα_A
  obtain ⟨η₁, hη₁⟩ := exists_conservedEvalOn_eq_of_mem_conservedImageCard D₁
    (C.blockBall_finite z₁ r₁) hα_D₁
  let η' : PointedConfig S base L.toSymMultigraph.V :=
    (gluePair D₁ η₁ η).restrict (D₁ ∪ (B ∪ C.blockBall x R))
  have hD₁_disj_BC : Disjoint D₁ (B ∪ C.blockBall x R) :=
    Set.disjoint_left.mpr fun w hwD₁ hwBC ↦ (Set.disjoint_left.mp hD₁_disj hwD₁)
      (Or.inr (hD₁'_sub hwBC))
  have hD₁'_disj_D₁ : Disjoint D₁ D₁' :=
    Set.disjoint_left.mpr fun w hwD₁ hwD₁' ↦ (Set.disjoint_left.mp hD₁_disj hwD₁) (Or.inr hwD₁')
  have hη'_sup : η' = η'.restrict (D₁ ∪ D₁') := by
    ext w; by_cases hw : w ∈ D₁ ∪ D₁'
    · simp [hw]
    · have hnot : w ∉ D₁ ∪ (B ∪ C.blockBall x R) := fun hm ↦ hw (hm.elim Or.inl
        (fun hm2 ↦ Or.inr (hD₁'_sub hm2)))
      simp [η', hw, hnot]
  have hη'_res_D₁ : η'.restrict D₁ = η₁.restrict D₁ := by
    ext w; by_cases hw : w ∈ D₁ <;> simp [η', hw]
  have hη'_res_D₁' : η'.restrict D₁' = η.restrict (B ∪ C.blockBall x R) := by
    ext w; by_cases hw : w ∈ B ∪ C.blockBall x R
    · have hwD₁ : w ∉ D₁ := Set.disjoint_right.mp hD₁_disj_BC hw
      rw [PointedConfig.restrict_apply_of_mem _ hw,
        PointedConfig.restrict_apply_of_mem _ (hD₁'_sub hw)]
      simp [η', hw, hwD₁]
    · by_cases hw' : w ∈ D₁'
      · have hwD₁ : w ∉ D₁ := Set.disjoint_right.mp hD₁'_disj_D₁ hw'
        simp [η', hw, hw', hwD₁]
      · simp [η', hw, hw']
  have hstep1 :
      f η - f (η.restrict (Set.univ \ C.blockBall x 0)) =
      f η' - f (η'.restrict (Set.univ \ C.blockBall x 0)) := by
    obtain ⟨K, _, hKconn, hsubK, hKY⟩ := exists_finite_connected_supset_pair hYconn hAfin
      (C.blockBall_finite z₁ r₁) hAY hD₁Y
      (Set.union_nonempty.mpr (Or.inr (C.blockBall_nonempty z₁ r₁)))
    have hout : η.restrict (Set.univ \ K) = η'.restrict (Set.univ \ K) := by
      ext w; by_cases hwK : w ∈ K
      · simp [hwK]
      · have hwD₁ : w ∉ D₁ := fun hm ↦ hwK (hsubK (Or.inr hm))
        by_cases hwBC : w ∈ B ∪ C.blockBall x R
        · simp [η', hwK, hwBC, hwD₁]
        · have hwA : w ∉ A := fun hm ↦ hwK (hsubK (Or.inl hm))
          have hη0 : η w = base := by
            by_contra hne
            have hmem : w ∈ A ∪ B ∪ C.blockBall x R := by
              by_contra hnot
              have h1 := congrArg (fun τ : PointedConfig S base L.toSymMultigraph.V ↦ τ w) hη_sup
              rw [PointedConfig.restrict_apply_of_notMem _ hnot] at h1
              exact hne h1
            rcases hmem with (hwA' | hwB) | hwR
            · exact hwA hwA'
            · exact hwBC (Or.inl hwB)
            · exact hwBC (Or.inr hwR)
          rw [PointedConfig.restrict_apply_of_mem _ (show w ∈ Set.univ \ K from ⟨trivial, hwK⟩),
            PointedConfig.restrict_apply_of_mem _ (show w ∈ Set.univ \ K from ⟨trivial, hwK⟩),
            PointedConfig.restrict_apply_of_notMem _ (show w ∉ D₁ ∪ (B ∪ C.blockBall x R) from
              fun hm ↦ hm.elim hwD₁ hwBC)]
          exact hη0
    have hK_eq_A : ∀ w, w ∈ η.support → w ∈ K → w ∈ A := fun w hws hwK ↦ by
      have hwU : w ∈ A ∪ B ∪ C.blockBall x R := by
        by_contra hno
        have h1 := congrArg (fun τ : PointedConfig S base L.toSymMultigraph.V ↦ τ w) hη_sup
        rw [PointedConfig.restrict_apply_of_notMem _ hno] at h1
        exact mem_support.mp hws h1
      rcases hwU with (hwA | hwB) | hwR
      · exact hwA
      · exact absurd (hKY hwK) (Set.disjoint_left.mp hBY hwB)
      · exact absurd (hKY hwK) (Set.disjoint_left.mp hYdisj_B · hwR)
    have hK_eq_D₁ : ∀ w, w ∈ η'.support → w ∈ K → w ∈ D₁ := fun w hws hwK ↦ by
      have hwU : w ∈ D₁ ∪ (B ∪ C.blockBall x R) := by
        by_contra hno
        have hη'0 : η' w = base := PointedConfig.restrict_apply_of_notMem _ hno
        exact mem_support.mp hws hη'0
      rcases hwU with hwD₁ | hwBC
      · exact hwD₁
      · rcases hwBC with hwB | hwR
        · exact absurd (hKY hwK) (Set.disjoint_left.mp hBY hwB)
        · exact absurd (hKY hwK) (Set.disjoint_left.mp hYdisj_B · hwR)
    have heK : conservedEvalOn I K η = conservedEvalOn I K η' := by
      have he1 : conservedEvalOn I K η = conservedEvalOn I A η := LinearMap.ext fun ξ ↦ by
        rw [conservedEvalOn_apply, conservedEvalOn_apply, conservedSumOn_eq_sum,
          conservedSumOn_eq_sum]
        refine Finset.sum_congr (Finset.ext fun w ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hK_eq_A w h1 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hsubK (Or.inl h2)⟩⟩
      have he2 : conservedEvalOn I K η' = conservedEvalOn I D₁ η' := LinearMap.ext fun ξ ↦ by
        rw [conservedEvalOn_apply, conservedEvalOn_apply, conservedSumOn_eq_sum,
          conservedSumOn_eq_sum]
        refine Finset.sum_congr (Finset.ext fun w ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hK_eq_D₁ w h1 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hsubK (Or.inr h2)⟩⟩
      rw [he1, he2, ← conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η', hη'_res_D₁,
        conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η₁, hη₁]
    have hW_sub : L.toSymMultigraph.setBall K R ⊆ Set.univ \ C.blockBall x 0 := fun w hw ↦
      ⟨trivial, fun hm ↦ by
        obtain ⟨y, hyK, hyw⟩ := SymMultigraph.mem_setBall.mp hw
        exact (hY_setBall_disj (hKY hyK)).2 (SymMultigraph.mem_setBall.mpr ⟨w, hm,
          SymMultigraph.edist_comm y w ▸ hyw⟩)⟩
    have hdep := sub_trunc_eq_of_conservedEvalOn_eq L.isLocallyFinite hIQ hf hKconn hW_sub
      hout heK
    simpa [trunc_apply] using hdep
  have hsplit_fn : ∀ τ : PointedConfig S base L.toSymMultigraph.V,
      trunc base (D₁ ∪ D₁') f τ = trunc base D₁ f τ + trunc base D₁' f τ := fun τ ↦ by
    rcases hord with hd | hlr1 | hlr2
    · have hsep' : D₁ ⊆ Set.univ \ C.blockSetBall D₁' R := hD₁_sep
      have h := globalPairing_eq_zero_split_blockBall C hIQ hEE hf hzero (Or.inl hd) hsep' τ
      rw [Set.union_comm] at h; rw [h]; ring
    · have hsep' : D₁ ⊆ Set.univ \ C.blockSetBall D₁' R := hD₁_sep
      have h := globalPairing_eq_zero_split_blockBall C hIQ hEE hf hzero (Or.inr hlr1) hsep' τ
      rw [Set.union_comm] at h; rw [h]; ring
    · have hsep' : D₁' ⊆ Set.univ \ C.blockSetBall D₁ R := fun w hw ↦ ⟨trivial, fun hm ↦ by
        obtain ⟨u, huD₁, huw⟩ := C.mem_blockSetBall.mp hm
        exact (hD₁_sep huD₁).2 (C.mem_blockSetBall.mpr ⟨w, hw, C.blockDist_comm u w ▸ huw⟩)⟩
      exact globalPairing_eq_zero_split_blockBall C hIQ hEE hf hzero (Or.inr hlr2) hsep' τ
  let η'_x0 := η'.restrict (Set.univ \ C.blockBall x 0)
  have hη'_x0_sup : η'_x0 = η'_x0.restrict (D₁ ∪ D₁') := by
    ext w; by_cases hw : w ∈ D₁ ∪ D₁'
    · rw [PointedConfig.restrict_apply_of_mem _ hw]
    · have hnot : η' w = base := by
        have h1 := congrArg (fun τ : PointedConfig S base L.toSymMultigraph.V ↦ τ w) hη'_sup
        rw [PointedConfig.restrict_apply_of_notMem _ hw] at h1
        exact h1
      rw [PointedConfig.restrict_apply_of_notMem _ hw]
      by_cases hx0 : w ∈ C.blockBall x 0
      · exact PointedConfig.restrict_apply_of_notMem _ (fun hm ↦ hm.2 hx0)
      · rw [PointedConfig.restrict_apply_of_mem _ (show w ∈ Set.univ \ C.blockBall x 0 from
          ⟨trivial, hx0⟩), hnot]
  have hη'_x0_res_D₁ : η'_x0.restrict D₁ = η'.restrict D₁ := by
    ext w; by_cases hwD₁ : w ∈ D₁
    · have hw0 : w ∉ C.blockBall x 0 := fun hm ↦
        (hY_setBall_disj (hD₁Y hwD₁)).2 (SymMultigraph.mem_setBall.mpr ⟨w, hm, by simp⟩)
      rw [PointedConfig.restrict_apply_of_mem _ hwD₁, PointedConfig.restrict_apply_of_mem _ hwD₁,
        PointedConfig.restrict_apply_of_mem _ (show w ∈ Set.univ \ C.blockBall x 0 from
          ⟨trivial, hw0⟩)]
    · rw [PointedConfig.restrict_apply_of_notMem _ hwD₁,
        PointedConfig.restrict_apply_of_notMem _ hwD₁]
  have hη'_x0_res_D₁' :
      η'_x0.restrict D₁' =
        (η.restrict (B ∪ C.blockBall x R)).restrict (Set.univ \ C.blockBall x 0) := by
    ext w; by_cases hwD₁' : w ∈ D₁'
    · have h1 := congrArg (fun τ : PointedConfig S base L.toSymMultigraph.V ↦ τ w) hη'_res_D₁'
      rw [PointedConfig.restrict_apply_of_mem _ hwD₁'] at h1
      by_cases hw0 : w ∈ C.blockBall x 0
      · rw [PointedConfig.restrict_apply_of_mem _ hwD₁',
          PointedConfig.restrict_apply_of_notMem _ (show w ∉ Set.univ \ C.blockBall x 0 from
            fun hm ↦ hm.2 hw0),
          PointedConfig.restrict_apply_of_notMem _ (show w ∉ Set.univ \ C.blockBall x 0 from
            fun hm ↦ hm.2 hw0)]
      · rw [PointedConfig.restrict_apply_of_mem _ hwD₁',
          PointedConfig.restrict_apply_of_mem _ (show w ∈ Set.univ \ C.blockBall x 0 from
            ⟨trivial, hw0⟩),
          PointedConfig.restrict_apply_of_mem _ (show w ∈ Set.univ \ C.blockBall x 0 from
            ⟨trivial, hw0⟩), h1]
    · have hnot : w ∉ B ∪ C.blockBall x R := fun hm ↦ hwD₁' (hD₁'_sub hm)
      rw [PointedConfig.restrict_apply_of_notMem _ hwD₁']
      by_cases hw0 : w ∈ C.blockBall x 0
      · rw [PointedConfig.restrict_apply_of_notMem _ (show w ∉ Set.univ \ C.blockBall x 0 from
          fun hm ↦ hm.2 hw0)]
      · rw [PointedConfig.restrict_apply_of_mem _ (show w ∈ Set.univ \ C.blockBall x 0 from
          ⟨trivial, hw0⟩), PointedConfig.restrict_apply_of_notMem _ hnot]
  have h1 : f η' = trunc base D₁ f η' + trunc base D₁' f η' := by
    have hs := hsplit_fn η'; rwa [trunc_apply, ← hη'_sup] at hs
  have h2 : f η'_x0 = trunc base D₁ f η'_x0 + trunc base D₁' f η'_x0 := by
    have hs := hsplit_fn η'_x0; rwa [trunc_apply, ← hη'_x0_sup] at hs
  have hD₁_eq : trunc base D₁ f η'_x0 = trunc base D₁ f η' := by
    rw [trunc_apply, trunc_apply, hη'_x0_res_D₁]
  have hD₁'_eq1 : trunc base D₁' f η' = f (η.restrict (B ∪ C.blockBall x R)) := by
    rw [trunc_apply, hη'_res_D₁']
  have hD₁'_eq2 : trunc base D₁' f η'_x0 =
      f ((η.restrict (B ∪ C.blockBall x R)).restrict (Set.univ \ C.blockBall x 0)) := by
    rw [trunc_apply, hη'_x0_res_D₁']
  change f η - f (η.restrict (Set.univ \ C.blockBall x 0)) =
    f (η.restrict (B ∪ C.blockBall x R)) -
      f ((η.restrict (B ∪ C.blockBall x R)).restrict (Set.univ \ C.blockBall x 0))
  rw [hstep1]
  change f η' - f η'_x0 = _
  linarith

/-- If `∂_X f ∈ C¹_R(S^X)` and `h_f ≡ 0`, then for any `x ∈ X` and finite `Λ` with `d_S(x, Λ) > R`,
`(ι^{Λ ∪ ℬ(x, R)} - ι^{Λ ∪ ℬ*(x, R)}) f = (ι^{ℬ(x, R)} - ι^{ℬ*(x, R)}) f`. -/
theorem trunc_union_sub_of_globalPairing_eq_zero
    (C : BlockCoordinate L L.dim) (hIQ : I.IsIrreduciblyQuantified base)
    (hEE : C.IsEssentiallyEuclideanCoord)
    {R : ℕ} {f : PointedConfig S base L.toSymMultigraph.V → ℝ}
    (hf : IsRUniformForm R (formDiff I base L.toSymMultigraph f))
    (hzero : ∀ α β : conservedImageMonoid I base, globalPairing C f R α β = 0)
    {x : L.toSymMultigraph.V} {Λ : Finset L.toSymMultigraph.V}
    (hdist : ∀ y ∈ Λ, R < C.blockDist x y) :
    trunc base (↑Λ ∪ C.blockBall x R) f - trunc base (↑Λ ∪ puncturedBlockBall C x R) f =
      trunc base (C.blockBall x R) f - trunc base (puncturedBlockBall C x R) f := by
  classical
  funext η
  change trunc base (↑Λ ∪ C.blockBall x R) f η -
      trunc base (↑Λ ∪ puncturedBlockBall C x R) f η =
    trunc base (C.blockBall x R) f η - trunc base (puncturedBlockBall C x R) f η
  let η₀ := η.restrict (↑Λ ∪ C.blockBall x R)
  have hη₀_sup : η₀ = η₀.restrict (↑Λ ∪ C.blockBall x R) := by
    ext w; by_cases hw : w ∈ (↑Λ : Set L.toSymMultigraph.V) ∪ C.blockBall x R <;> simp [η₀, hw]
  have hsub_star : (↑Λ : Set L.toSymMultigraph.V) ∪ puncturedBlockBall C x R ⊆
      (↑Λ : Set L.toSymMultigraph.V) ∪ C.blockBall x R :=
    Set.union_subset_union_right (↑Λ : Set L.toSymMultigraph.V) Set.sdiff_subset
  have hlhs_eq : trunc base (↑Λ ∪ C.blockBall x R) f η -
      trunc base (↑Λ ∪ puncturedBlockBall C x R) f η =
      trunc base (↑Λ ∪ C.blockBall x R) f η₀ -
        trunc base (↑Λ ∪ puncturedBlockBall C x R) f η₀ := by
    simp only [trunc_apply, η₀, PointedConfig.restrict_restrict, Set.inter_self]
    rw [Set.inter_eq_right.mpr hsub_star]
  have hrhs_eq : trunc base (C.blockBall x R) f η -
      trunc base (puncturedBlockBall C x R) f η =
      trunc base (C.blockBall x R) f η₀ - trunc base (puncturedBlockBall C x R) f η₀ := by
    have hs : puncturedBlockBall C x R ⊆ (↑Λ : Set L.toSymMultigraph.V) ∪ C.blockBall x R :=
      Set.sdiff_subset.trans Set.subset_union_right
    simp only [trunc_apply, η₀, PointedConfig.restrict_restrict]
    rw [Set.inter_eq_right.mpr Set.subset_union_right, Set.inter_eq_right.mpr hs]
  rw [hlhs_eq, hrhs_eq]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt L.rank_pos) with hd | hd1
  · -- Dimension `> 1`: `Y = X \ ℬ(x, R)` is connected; single peel with `A = ↑Λ, B = ∅`.
    have hY := (C.isConnectedSubset_compl_blockBall_of_one_lt hEE hd x R).2
    have hYdisj : Set.univ \ C.blockBall x R ⊆
        Set.univ \ L.toSymMultigraph.setBall (C.blockBall x 0) R := fun w hw ↦
      ⟨trivial, fun hm ↦ hw.2 (by
        have h' := setBall_subset_blockSetBall C (C.blockBall x 0) R hm
        rw [C.blockSetBall_blockBall, zero_add] at h'
        exact h')⟩
    have hΛY : (↑Λ : Set L.toSymMultigraph.V) ⊆ Set.univ \ C.blockBall x R := fun y hy ↦
      ⟨trivial, fun hm ↦ Nat.not_lt_of_le (C.mem_blockBall.mp hm) (hdist y hy)⟩
    have hD_pair : ∀ (k : ℕ) (S₀ : Set L.toSymMultigraph.V), S₀.Finite →
        ∃ (z₁ : L.toSymMultigraph.V) (r₁ r' : ℕ),
          k ≤ (C.blockBall z₁ r₁).ncard ∧
          C.blockBall z₁ r₁ ⊆ Set.univ \ C.blockBall x R ∧
          ∅ ∪ C.blockBall x R ⊆ C.blockBall x r' ∧
          Disjoint (C.blockBall z₁ r₁) (S₀ ∪ C.blockBall x r') ∧
          C.blockBall z₁ r₁ ⊆ Set.univ \ C.blockSetBall (C.blockBall x r') R ∧
          (1 < L.dim ∨
            C.coord x ⟨0, L.rank_pos⟩ + (r' : ℤ) + (R : ℤ) <
              C.coord z₁ ⟨0, L.rank_pos⟩ - (r₁ : ℤ) ∨
            C.coord z₁ ⟨0, L.rank_pos⟩ + (r₁ : ℤ) + (R : ℤ) <
              C.coord x ⟨0, L.rank_pos⟩ - (r' : ℤ)) := by
      intro k S₀ hS₀
      let r' := R
      obtain ⟨z₁, _, hz₁_far⟩ := exists_far_blockBall C hEE R k
        (S₀ ∪ C.blockBall x r') (hS₀.union (C.blockBall_finite x r'))
      refine ⟨z₁, k, r', Nat.le_trans (Nat.le_succ k) (add_one_le_ncard_blockBall C z₁ k),
        fun w hw ↦ ⟨trivial, fun hm ↦ (hz₁_far hw).2 (C.mem_blockSetBall.mpr ⟨w, Or.inr hm,
          C.blockDist_self w ▸ Nat.zero_le R⟩)⟩,
        by simp [r'],
        Set.disjoint_left.mpr fun w hwD₁ hwU ↦ (hz₁_far hwD₁).2 (C.mem_blockSetBall.mpr ⟨w, hwU,
          C.blockDist_self w ▸ Nat.zero_le R⟩),
        fun w hw ↦ ⟨trivial, fun hm ↦ by
          obtain ⟨u, hu, huw⟩ := C.mem_blockSetBall.mp hm
          exact (hz₁_far hw).2 (C.mem_blockSetBall.mpr ⟨u, Or.inr hu, huw⟩)⟩,
        Or.inl hd⟩
    have hdisj_Yb : Disjoint (Set.univ \ C.blockBall x R) (C.blockBall x R) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2
    have hpeel := peel_step_of_split C hIQ hEE hf hzero Λ.finite_toSet Set.finite_empty hΛY hY
      hYdisj hdisj_Yb (Set.empty_disjoint _) (Set.empty_disjoint _)
      hD_pair η₀ (by simpa using hη₀_sup)
    simpa using hpeel
  · -- Dimension `1`: split `Λ = Λ₁ ∪ Λ₂` into left and right rays, then peel `Λ₁` and `Λ₂`.
    have hd1' : L.dim = 1 := hd1.symm
    have hdp := L.rank_pos
    have hrays := C.compl_blockBall_eq_union_rays_of_dim_one hEE hd1' x R
    let Λ₁ : Set L.toSymMultigraph.V := ↑Λ ∩ C.leftRay hdp x R
    let Λ₂ : Set L.toSymMultigraph.V := ↑Λ ∩ C.rightRay hdp x R
    have hΛ_split : (↑Λ : Set L.toSymMultigraph.V) = Λ₁ ∪ Λ₂ := by
      ext y; constructor
      · intro hy
        have hy_compl : y ∈ Set.univ \ C.blockBall x R :=
          ⟨trivial, fun hm ↦ Nat.not_lt_of_le (C.mem_blockBall.mp hm) (hdist y hy)⟩
        rw [hrays.1] at hy_compl
        exact hy_compl.elim (fun hl ↦ Or.inl ⟨hy, hl⟩) (fun hr ↦ Or.inr ⟨hy, hr⟩)
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have hΛ₁_fin : Λ₁.Finite := Λ.finite_toSet.subset Set.inter_subset_left
    have hΛ₂_fin : Λ₂.Finite := Λ.finite_toSet.subset Set.inter_subset_left
    have hdisj_rays : Disjoint (C.leftRay hdp x R) (C.rightRay hdp x R) := hrays.2.1
    have hdisj_L_BxR : Disjoint (C.leftRay hdp x R) (C.blockBall x R) :=
      Set.disjoint_left.mpr fun w hwL hwB ↦ by
        have hmem : w ∈ Set.univ \ C.blockBall x R := by rw [hrays.1]; exact Or.inl hwL
        exact hmem.2 hwB
    have hdisj_R_BxR : Disjoint (C.rightRay hdp x R) (C.blockBall x R) :=
      Set.disjoint_left.mpr fun w hwR hwB ↦ by
        have hmem : w ∈ Set.univ \ C.blockBall x R := by rw [hrays.1]; exact Or.inr hwR
        exact hmem.2 hwB
    have hL_setBall :
        C.leftRay hdp x R ⊆ Set.univ \ L.toSymMultigraph.setBall (C.blockBall x 0) R :=
      fun w hw ↦ ⟨trivial, fun hm ↦ by
        have hm' : w ∈ C.blockBall x R := by
          have h' := setBall_subset_blockSetBall C (C.blockBall x 0) R hm
          rw [C.blockSetBall_blockBall, zero_add] at h'
          exact h'
        exact Set.disjoint_left.mp hdisj_L_BxR hw hm'⟩
    have hR_setBall :
        C.rightRay hdp x R ⊆ Set.univ \ L.toSymMultigraph.setBall (C.blockBall x 0) R :=
      fun w hw ↦ ⟨trivial, fun hm ↦ by
        have hm' : w ∈ C.blockBall x R := by
          have h' := setBall_subset_blockSetBall C (C.blockBall x 0) R hm
          rw [C.blockSetBall_blockBall, zero_add] at h'
          exact h'
        exact Set.disjoint_left.mp hdisj_R_BxR hw hm'⟩
    have hD_pair_L : ∀ (k : ℕ) (S₀ : Set L.toSymMultigraph.V), S₀.Finite →
        ∃ (z₁ : L.toSymMultigraph.V) (r₁ r' : ℕ),
          k ≤ (C.blockBall z₁ r₁).ncard ∧
          C.blockBall z₁ r₁ ⊆ C.leftRay hdp x R ∧
          Λ₂ ∪ C.blockBall x R ⊆ C.blockBall x r' ∧
          Disjoint (C.blockBall z₁ r₁) (S₀ ∪ C.blockBall x r') ∧
          C.blockBall z₁ r₁ ⊆ Set.univ \ C.blockSetBall (C.blockBall x r') R ∧
          (1 < L.dim ∨
            C.coord x ⟨0, L.rank_pos⟩ + (r' : ℤ) + (R : ℤ) <
              C.coord z₁ ⟨0, L.rank_pos⟩ - (r₁ : ℤ) ∨
            C.coord z₁ ⟨0, L.rank_pos⟩ + (r₁ : ℤ) + (R : ℤ) <
              C.coord x ⟨0, L.rank_pos⟩ - (r' : ℤ)) := by
      intro k S₀ hS₀fin
      let r' : ℕ := max R (hΛ₂_fin.toFinset.sup (C.blockDist x))
      obtain ⟨z₁, hz₁_ord, hz₁_ctr, hz₁_disj⟩ := dim_one_far_blockBall C hEE false R k
        (S₀ ∪ C.blockBall x r') (hS₀fin.union (C.blockBall_finite x r'))
      refine ⟨z₁, k, r', Nat.le_trans (Nat.le_succ k) (add_one_le_ncard_blockBall C z₁ k),
        fun w hw ↦ (C.mem_leftRay hdp).mpr (by
          have h1 := hz₁_ord w hw x
            (Or.inr (C.mem_blockBall.mpr (C.blockDist_self x ▸ Nat.zero_le r')))
          simp only [Bool.false_eq_true, ↓reduceIte] at h1; omega),
        Set.union_subset (fun w hw ↦ C.mem_blockBall.mpr ((Finset.le_sup (f := C.blockDist x)
          (hΛ₂_fin.mem_toFinset.mpr hw)).trans (le_max_right _ _)))
          (fun w hw ↦ C.mem_blockBall.mpr ((C.mem_blockBall.mp hw).trans (le_max_left _ _))),
        Set.disjoint_left.mpr fun w hwD₁ hwU ↦ (hz₁_disj hwD₁).2 (C.mem_blockSetBall.mpr ⟨w, hwU,
          C.blockDist_self w ▸ Nat.zero_le R⟩),
        fun w hw ↦ ⟨trivial, fun hm ↦ by
          obtain ⟨u, hu, huw⟩ := C.mem_blockSetBall.mp hm
          exact (hz₁_disj hw).2 (C.mem_blockSetBall.mpr ⟨u, Or.inr hu, huw⟩)⟩,
        Or.inr (Or.inr ?_)⟩
      let w₀ := axisShiftVert C (C.coord x ⟨0, hdp⟩ - (r' : ℤ))
      have hw₀_ball : w₀ ∈ C.blockBall x r' := by
        rw [C.mem_blockBall]
        have hed : (C.blockDist x w₀ : ℕ∞) =
            ∑ i : Fin L.dim, (C.coord x i - C.coord w₀ i).natAbs := by
          rw [C.coe_blockDist_eq_blockEdist, BlockCoordinate.blockEdist_def, hEE,
            edist_euclideanMultigraph]
        have hnat : C.blockDist x w₀ =
            ∑ i : Fin L.dim, (C.coord x i - C.coord w₀ i).natAbs := by exact_mod_cast hed
        have hsum0 : ∑ i : Fin L.dim, (C.coord x i - C.coord w₀ i).natAbs =
            (C.coord x ⟨0, hdp⟩ - C.coord w₀ ⟨0, hdp⟩).natAbs :=
          Finset.sum_eq_single ⟨0, hdp⟩
            (fun i _ hi ↦ absurd (Fin.ext (by omega)) hi)
            (fun hm ↦ absurd (Finset.mem_univ _) hm)
        rw [hnat, hsum0]; simp only [w₀, coord_axisShiftVert, ↓reduceIte]; omega
      have hcw := hz₁_ctr w₀ (Or.inr hw₀_ball)
      simp only [Bool.false_eq_true, ↓reduceIte, w₀, coord_axisShiftVert] at hcw
      exact hcw
    have hD_pair_R : ∀ (k : ℕ) (S₀ : Set L.toSymMultigraph.V), S₀.Finite →
        ∃ (z₁ : L.toSymMultigraph.V) (r₁ r' : ℕ),
          k ≤ (C.blockBall z₁ r₁).ncard ∧
          C.blockBall z₁ r₁ ⊆ C.rightRay hdp x R ∧
          ∅ ∪ C.blockBall x R ⊆ C.blockBall x r' ∧
          Disjoint (C.blockBall z₁ r₁) (S₀ ∪ C.blockBall x r') ∧
          C.blockBall z₁ r₁ ⊆ Set.univ \ C.blockSetBall (C.blockBall x r') R ∧
          (1 < L.dim ∨
            C.coord x ⟨0, L.rank_pos⟩ + (r' : ℤ) + (R : ℤ) <
              C.coord z₁ ⟨0, L.rank_pos⟩ - (r₁ : ℤ) ∨
            C.coord z₁ ⟨0, L.rank_pos⟩ + (r₁ : ℤ) + (R : ℤ) <
              C.coord x ⟨0, L.rank_pos⟩ - (r' : ℤ)) := by
      intro k S₀ hS₀fin
      let r' : ℕ := R
      obtain ⟨z₁, hz₁_ord, hz₁_ctr, hz₁_disj⟩ := dim_one_far_blockBall C hEE true R k
        (S₀ ∪ C.blockBall x r') (hS₀fin.union (C.blockBall_finite x r'))
      refine ⟨z₁, k, r', Nat.le_trans (Nat.le_succ k) (add_one_le_ncard_blockBall C z₁ k),
        fun w hw ↦ (C.mem_rightRay hdp).mpr (by
          have h1 := hz₁_ord w hw x
            (Or.inr (C.mem_blockBall.mpr (C.blockDist_self x ▸ Nat.zero_le r')))
          simp only [↓reduceIte] at h1; omega),
        by simp [r'],
        Set.disjoint_left.mpr fun w hwD₁ hwU ↦ (hz₁_disj hwD₁).2 (C.mem_blockSetBall.mpr ⟨w, hwU,
          C.blockDist_self w ▸ Nat.zero_le R⟩),
        fun w hw ↦ ⟨trivial, fun hm ↦ by
          obtain ⟨u, hu, huw⟩ := C.mem_blockSetBall.mp hm
          exact (hz₁_disj hw).2 (C.mem_blockSetBall.mpr ⟨u, Or.inr hu, huw⟩)⟩,
        Or.inr (Or.inl ?_)⟩
      let w₀ := axisShiftVert C (C.coord x ⟨0, hdp⟩ + (r' : ℤ))
      have hw₀_ball : w₀ ∈ C.blockBall x r' := by
        rw [C.mem_blockBall]
        have hed : (C.blockDist x w₀ : ℕ∞) =
            ∑ i : Fin L.dim, (C.coord x i - C.coord w₀ i).natAbs := by
          rw [C.coe_blockDist_eq_blockEdist, BlockCoordinate.blockEdist_def, hEE,
            edist_euclideanMultigraph]
        have hnat : C.blockDist x w₀ =
            ∑ i : Fin L.dim, (C.coord x i - C.coord w₀ i).natAbs := by exact_mod_cast hed
        have hsum0 : ∑ i : Fin L.dim, (C.coord x i - C.coord w₀ i).natAbs =
            (C.coord x ⟨0, hdp⟩ - C.coord w₀ ⟨0, hdp⟩).natAbs :=
          Finset.sum_eq_single ⟨0, hdp⟩
            (fun i _ hi ↦ absurd (Fin.ext (by omega)) hi)
            (fun hm ↦ absurd (Finset.mem_univ _) hm)
        rw [hnat, hsum0]; simp only [w₀, coord_axisShiftVert, ↓reduceIte]; omega
      have hcw := hz₁_ctr w₀ (Or.inr hw₀_ball)
      simp only [↓reduceIte, w₀, coord_axisShiftVert] at hcw
      exact hcw
    have hpeel1 := peel_step_of_split C hIQ hEE hf hzero hΛ₁_fin hΛ₂_fin Set.inter_subset_right
      hrays.2.2.2.2.1 hL_setBall hdisj_L_BxR
      (hdisj_rays.symm.mono_left Set.inter_subset_right)
      (hdisj_R_BxR.mono_left Set.inter_subset_right)
      hD_pair_L η₀ (by rw [← hΛ_split]; exact hη₀_sup)
    let η₁ := η₀.restrict (Λ₂ ∪ C.blockBall x R)
    have hη₁_sup : η₁ = η₁.restrict (Λ₂ ∪ ∅ ∪ C.blockBall x R) := by
      ext w; simp [η₁]
    have hpeel2 := peel_step_of_split C hIQ hEE hf hzero hΛ₂_fin Set.finite_empty
      Set.inter_subset_right hrays.2.2.2.2.2.1 hR_setBall hdisj_R_BxR (Set.empty_disjoint _)
      (Set.empty_disjoint _) hD_pair_R η₁ hη₁_sup
    have hη₁_lhs1 : trunc base (Λ₂ ∪ ∅ ∪ C.blockBall x R) f η₁ =
        trunc base (Λ₂ ∪ C.blockBall x R) f η₀ := by
      simp [η₁, trunc_apply]
    have hη₁_lhs2 : trunc base (Λ₂ ∪ ∅ ∪ puncturedBlockBall C x R) f η₁ =
        trunc base (Λ₂ ∪ puncturedBlockBall C x R) f η₀ := by
      have hs : Λ₂ ∪ puncturedBlockBall C x R ⊆ Λ₂ ∪ C.blockBall x R :=
        Set.union_subset_union_right Λ₂ Set.sdiff_subset
      simp only [η₁, Set.union_empty, trunc_apply, PointedConfig.restrict_restrict]
      rw [Set.inter_eq_right.mpr hs]
    have hη₁_rhs1 : trunc base (∅ ∪ C.blockBall x R) f η₁ = trunc base (C.blockBall x R) f η₀ := by
      simp only [η₁, Set.empty_union, trunc_apply, PointedConfig.restrict_restrict]
      rw [Set.inter_eq_right.mpr Set.subset_union_right]
    have hη₁_rhs2 : trunc base (∅ ∪ puncturedBlockBall C x R) f η₁ =
        trunc base (puncturedBlockBall C x R) f η₀ := by
      have hs : puncturedBlockBall C x R ⊆ Λ₂ ∪ C.blockBall x R :=
        Set.sdiff_subset.trans Set.subset_union_right
      simp only [η₁, Set.empty_union, trunc_apply, PointedConfig.restrict_restrict]
      rw [Set.inter_eq_right.mpr hs]
    rw [hΛ_split, hpeel1, ← hη₁_lhs1, ← hη₁_lhs2, hpeel2, hη₁_rhs1, hη₁_rhs2]

/-- If `∂_X f ∈ C¹_R(S^X)` and `globalPairing C f R` vanishes identically on
`conservedImageMonoid`, then `f` is uniform on `L.toSymMultigraph`. -/
theorem isUniformFn_of_globalPairing_eq_zero
    (C : BlockCoordinate L L.dim) (hIQ : I.IsIrreduciblyQuantified base)
    (hEE : C.IsEssentiallyEuclideanCoord)
    {R : ℕ} {f : PointedConfig S base L.toSymMultigraph.V → ℝ}
    (hf : IsRUniformForm R (formDiff I base L.toSymMultigraph f))
    (hzero : ∀ α β : conservedImageMonoid I base, globalPairing C f R α β = 0) :
    IsUniformFn base L.toSymMultigraph f := by
  classical
  refine isUniformFn_of_trunc_blockBall_eq C (R := R) fun Λ x ↦ ?_
  let Λ' : Finset L.toSymMultigraph.V :=
    Λ.filter (fun y ↦ ¬ C.blockDist x y ≤ R)
  have hdist : ∀ y ∈ Λ', R < C.blockDist x y := fun y hy ↦ by
    have := (Finset.mem_filter.mp hy).2
    omega
  have hwow := trunc_union_sub_of_globalPairing_eq_zero C hIQ hEE hf hzero hdist
  let W : Set L.toSymMultigraph.V := ↑Λ' ∪ (↑Λ ∩ C.blockBall x R)
  have hΛ'mem : ∀ y, y ∈ Λ' ↔ y ∈ Λ ∧ ¬ C.blockDist x y ≤ R := fun y ↦ Finset.mem_filter
  have hS1 : (↑Λ' ∪ C.blockBall x R) ∩ W = ↑Λ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_union, Finset.mem_coe, C.mem_blockBall, W, hΛ'mem]
    constructor
    · rintro ⟨_, ⟨hy, _⟩ | ⟨hy, _⟩⟩ <;> exact hy
    · intro hy
      by_cases hle : C.blockDist x y ≤ R
      · exact ⟨Or.inr hle, Or.inr ⟨hy, hle⟩⟩
      · exact ⟨Or.inl ⟨hy, hle⟩, Or.inl ⟨hy, hle⟩⟩
  have hS2 : (↑Λ' ∪ puncturedBlockBall C x R) ∩ W =
      (↑Λ : Set L.toSymMultigraph.V) \ C.blockBall x 0 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Finset.mem_coe,
      mem_puncturedBlockBall, C.mem_blockBall, W, hΛ'mem]
    constructor
    · rintro ⟨⟨hy, hgt⟩ | ⟨_, h0⟩, ⟨hy', _⟩ | ⟨hy, _⟩⟩
      · exact ⟨hy, fun h0 ↦ hgt (h0.trans (Nat.zero_le R))⟩
      · exact ⟨hy, fun h0 ↦ hgt (h0.trans (Nat.zero_le R))⟩
      · exact ⟨hy', h0⟩
      · exact ⟨hy, h0⟩
    · rintro ⟨hy, h0⟩
      by_cases hle : C.blockDist x y ≤ R
      · exact ⟨Or.inr ⟨hle, h0⟩, Or.inr ⟨hy, hle⟩⟩
      · exact ⟨Or.inl ⟨hy, hle⟩, Or.inl ⟨hy, hle⟩⟩
  have hS3 : C.blockBall x R ∩ W = ↑Λ ∩ C.blockBall x R := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_union, Finset.mem_coe, C.mem_blockBall, W, hΛ'mem]
    constructor
    · rintro ⟨hle, ⟨hy, hgt⟩ | ⟨hy, _⟩⟩
      · exact absurd hle hgt
      · exact ⟨hy, hle⟩
    · rintro ⟨hy, hle⟩; exact ⟨hle, Or.inr ⟨hy, hle⟩⟩
  have hS4 : puncturedBlockBall C x R ∩ W = ↑Λ ∩ puncturedBlockBall C x R := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_union, Finset.mem_coe, mem_puncturedBlockBall,
      C.mem_blockBall, W, hΛ'mem]
    constructor
    · rintro ⟨⟨hle, h0⟩, ⟨hy, hgt⟩ | ⟨hy, _⟩⟩
      · exact absurd hle hgt
      · exact ⟨hy, hle, h0⟩
    · rintro ⟨hy, hle, h0⟩; exact ⟨⟨hle, h0⟩, Or.inr ⟨hy, hle⟩⟩
  funext η
  have hcomp := congrFun hwow (η.restrict W)
  change (trunc base (↑Λ' ∪ C.blockBall x R) f - trunc base (↑Λ' ∪ puncturedBlockBall C x R) f)
      (η.restrict W) =
    (trunc base (C.blockBall x R) f - trunc base (puncturedBlockBall C x R) f) (η.restrict W)
    at hcomp
  simp only [Pi.sub_apply, trunc_apply, PointedConfig.restrict_restrict] at hcomp
  rw [Set.inter_comm W _, hS1] at hcomp
  rw [Set.inter_comm W _, hS2] at hcomp
  rw [Set.inter_comm W _, hS3] at hcomp
  rw [Set.inter_comm W _, hS4] at hcomp
  change trunc base (↑Λ : Set L.toSymMultigraph.V) f η -
      trunc base ((↑Λ : Set L.toSymMultigraph.V) \ C.blockBall x 0) f η =
    trunc base (↑Λ ∩ C.blockBall x R) f η - trunc base (↑Λ ∩ puncturedBlockBall C x R) f η
  simp only [trunc_apply]
  exact hcomp

/-- If `L` is essentially Euclidean, `(S, φ)` is irreducibly quantified, and `(S, φ)` is simple
whenever `L.dim = 1`, then `uniformDiff I base L.toSymMultigraph` is surjective. -/
theorem surjective_uniformDiff_of_isEssentiallyEuclidean
    (hEE_L : L.IsEssentiallyEuclidean) (hIQ : I.IsIrreduciblyQuantified base)
    (hsimp : L.dim = 1 → I.IsSimple base) :
    Function.Surjective (uniformDiff I base L.toSymMultigraph) := by
  classical
  rintro ⟨ω, ⟨R, hR⟩, hclosed⟩
  obtain ⟨f, hf⟩ := isClosedForm_iff_exact.mp hclosed
  have hf_diff : IsRUniformForm R (formDiff I base L.toSymMultigraph f) := by rwa [hf]
  obtain ⟨C, hEE⟩ := hEE_L
  have hcoc : IsAdditiveTwoCocycle (globalPairing C f R) :=
    isAdditiveTwoCocycle_globalPairing C hIQ hEE hf_diff
  let instCancel : AddCancelCommMonoid (conservedImageMonoid I base) :=
    { add_left_cancel := fun _ _ _ h ↦ Subtype.ext (add_left_cancel (congrArg Subtype.val h)) }
  have hcond : (∀ α β : conservedImageMonoid I base,
      globalPairing C f R α β = globalPairing C f R β α) ∨
      Nonempty (conservedImageMonoid I base ≃+ ℕ) ∨
      Nonempty (conservedImageMonoid I base ≃+ ℤ) := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt L.rank_pos) with hd | hd1
    · exact Or.inl (globalPairing_symm_of_one_lt_dim C hIQ hEE hf_diff hd)
    · exact Or.inr ((hsimp hd1.symm).conservedImageMonoid_addEquiv)
  obtain ⟨h, hh⟩ := @exists_coboundary_of_cocycle (conservedImageMonoid I base) instCancel
    (globalPairing C f R) hcoc hcond
  have _ : Infinite L.toSymMultigraph.V := L.infinite_V
  have hrange : (conservedImageMonoid I base : Set (Module.Dual ℝ (ConservedSubspace I base))) =
      Set.range (conservedEval I : PointedConfig S base L.toSymMultigraph.V → _) :=
    coe_conservedImageMonoid_eq_range_conservedEval I base L.toSymMultigraph.V
  have hmem : ∀ τ : PointedConfig S base L.toSymMultigraph.V,
      conservedEval I τ ∈ conservedImageMonoid I base := fun τ ↦
    SetLike.mem_coe.mp (hrange ▸ Set.mem_range_self τ)
  let g : PointedConfig S base L.toSymMultigraph.V → ℝ :=
    fun η ↦ f η + h ⟨conservedEval I η, hmem η⟩
  have hdiff_h : ∀ (η : PointedConfig S base L.toSymMultigraph.V) (e : L.toSymMultigraph.E),
      g (I.pointedTransition base L.toSymMultigraph η e) - g η =
        f (I.pointedTransition base L.toSymMultigraph η e) - f η := by
    intro η e
    have hev : conservedEval I (I.pointedTransition base L.toSymMultigraph η e) =
        conservedEval I η :=
      conservedEval_eq_of_path (.cons (η, e) rfl rfl .nil) |>.symm
    dsimp only [g]
    have hsub : (⟨conservedEval I (I.pointedTransition base L.toSymMultigraph η e),
        hmem _⟩ : conservedImageMonoid I base) = ⟨conservedEval I η, hmem η⟩ :=
      Subtype.ext hev
    rw [hsub]; ring
  have hg_diff : formDiff I base L.toSymMultigraph g = ω := by
    rw [← hf]; ext ⟨η, e⟩; exact hdiff_h η e
  have hg_unif_diff : IsRUniformForm R (formDiff I base L.toSymMultigraph g) := by
    rwa [hg_diff]
  have hgp_zero : ∀ α β : conservedImageMonoid I base, globalPairing C g R α β = 0 := by
    intro α β
    let k := max
      (Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp α.2))
      (Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp β.2))
    let a₁ := axisShiftVert C (-((R : ℤ) + (k : ℤ) + 1))
    let a₂ := axisShiftVert C ((R : ℤ) + (k : ℤ) + 1)
    let D₁ := C.blockBall a₁ k
    let D₂ := C.blockBall a₂ k
    have hk₁ : Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp α.2) ≤ D₁.ncard :=
      (le_max_left _ _).trans (Nat.le_trans (Nat.le_succ k) (add_one_le_ncard_blockBall C a₁ k))
    have hk₂ : Nat.find ((mem_conservedImageMonoid (I := I) (base := base)).mp β.2) ≤ D₂.ncard :=
      (le_max_right _ _).trans (Nat.le_trans (Nat.le_succ k) (add_one_le_ncard_blockBall C a₂ k))
    have hα_card : α.1 ∈ conservedImageCard I base D₁.ncard :=
      conservedImageCard_mono I base hk₁
        (Nat.find_spec ((mem_conservedImageMonoid (I := I) (base := base)).mp α.2))
    have hβ_card : β.1 ∈ conservedImageCard I base D₂.ncard :=
      conservedImageCard_mono I base hk₂
        (Nat.find_spec ((mem_conservedImageMonoid (I := I) (base := base)).mp β.2))
    obtain ⟨η₁, hη₁⟩ := exists_conservedEvalOn_eq_of_mem_conservedImageCard D₁
      (C.blockBall_finite a₁ k) hα_card
    obtain ⟨η₂, hη₂⟩ := exists_conservedEvalOn_eq_of_mem_conservedImageCard D₂
      (C.blockBall_finite a₂ k) hβ_card
    have hd12 : Disjoint D₁ D₂ := Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      have b1 := blockDist_coord0_bound C hEE L.rank_pos hz₁
      have b2 := blockDist_coord0_bound C hEE L.rank_pos hz₂
      simp only [a₁, a₂, coord_axisShiftVert, ↓reduceIte] at b1 b2; omega
    let η : PointedConfig S base L.toSymMultigraph.V :=
      (gluePair D₁ η₁ η₂).restrict (D₁ ∪ D₂)
    have he1 : conservedEvalOn I D₁ η = α.1 := by
      have hr : η.restrict D₁ = η₁.restrict D₁ := by
        ext z; by_cases hz : z ∈ D₁ <;> simp [η, hz]
      rw [← conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η, hr,
        conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η₁, hη₁]
    have he2 : conservedEvalOn I D₂ η = β.1 := by
      have hr : η.restrict D₂ = η₂.restrict D₂ := by
        ext z; by_cases hz : z ∈ D₂
        · have hz1 : z ∉ D₁ := Set.disjoint_right.mp hd12 hz
          simp [η, hz, hz1]
        · simp [η, hz]
      rw [← conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η, hr,
        conservedEvalOn_restrict_eq_of_subset Set.Subset.rfl η₂, hη₂]
    have hord : C.coord a₁ ⟨0, L.rank_pos⟩ + (k : ℤ) + (R : ℤ) <
        C.coord a₂ ⟨0, L.rank_pos⟩ - (k : ℤ) := by
      simp only [a₁, a₂, coord_axisShiftVert, ↓reduceIte]; omega
    have hsep : D₂ ⊆ Set.univ \ C.blockSetBall D₁ R :=
      blockBall_subset_compl_blockSetBall_of_coord0 hEE <| by
        simp only [a₁, a₂, coord_axisShiftVert, ↓reduceIte]; rw [abs_of_neg (by omega)]; omega
    have hdist : (R : ℕ∞) < L.toSymMultigraph.setEdist D₁ D₂ :=
      (lt_blockSetEdist_of_subset_compl_blockSetBall C hsep).2
    have hgp_f : globalPairing C f R α β =
        trunc base (D₁ ∪ D₂) f η - trunc base D₁ f η - trunc base D₂ f η := by
      rw [← globalPairing_eq_localPairing_of_ordered C hIQ hEE hf_diff hord hα_card hβ_card,
        ← he1, ← he2, ← localPairing_conservedEvalOn L.isLocallyFinite hIQ hf_diff
          (C.blockBall_isConnectedSubset a₁ k) (C.blockBall_isConnectedSubset a₂ k) hdist η]
    have hgp_g : globalPairing C g R α β =
        trunc base (D₁ ∪ D₂) g η - trunc base D₁ g η - trunc base D₂ g η := by
      rw [← globalPairing_eq_localPairing_of_ordered C hIQ hEE hg_unif_diff hord hα_card hβ_card,
        ← he1, ← he2, ← localPairing_conservedEvalOn L.isLocallyFinite hIQ hg_unif_diff
          (C.blockBall_isConnectedSubset a₁ k) (C.blockBall_isConnectedSubset a₂ k) hdist η]
    have heval_res : ∀ (A : Set L.toSymMultigraph.V),
        conservedEval I (η.restrict A) = conservedEvalOn I A η := fun A ↦ LinearMap.ext fun ξ ↦ by
      rw [conservedEval_apply, conservedEvalOn_apply, conservedSum_def, conservedSumOn_eq_sum]
      refine Finset.sum_congr (Finset.ext fun z ↦ ?_) fun z hz ↦ ?_
      · simp only [PointedConfig.support_restrict, Finset.mem_filter]
      · have hzA : z ∈ A := (Finset.mem_filter.mp hz).2
        rw [PointedConfig.restrict_apply_of_mem _ hzA]
    have hevU : conservedEval I (η.restrict (D₁ ∪ D₂)) = (α + β).1 := by
      rw [heval_res]; refine LinearMap.ext fun ξ ↦ ?_
      rw [conservedEvalOn_apply, conservedSumOn_eq_sum,
        show η.support.filter (· ∈ D₁ ∪ D₂) =
            η.support.filter (· ∈ D₁) ∪ η.support.filter (· ∈ D₂) by
          ext z; simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union]; tauto,
        Finset.sum_union (Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
          Set.disjoint_left.mp hd12 (Finset.mem_filter.mp hz₁).2 (Finset.mem_filter.mp hz₂).2)]
      change conservedEvalOn I D₁ η ξ + conservedEvalOn I D₂ η ξ = (α.1 + β.1) ξ
      rw [he1, he2]; rfl
    have hev1 : conservedEval I (η.restrict D₁) = α.1 := by rw [heval_res, he1]
    have hev2 : conservedEval I (η.restrict D₂) = β.1 := by rw [heval_res, he2]
    have htrU : trunc base (D₁ ∪ D₂) g η = trunc base (D₁ ∪ D₂) f η + h (α + β) := by
      simp only [trunc_apply, g]
      congr 1; exact congrArg h (Subtype.ext hevU)
    have htr1 : trunc base D₁ g η = trunc base D₁ f η + h α := by
      simp only [trunc_apply, g]
      congr 1; exact congrArg h (Subtype.ext hev1)
    have htr2 : trunc base D₂ g η = trunc base D₂ f η + h β := by
      simp only [trunc_apply, g]
      congr 1; exact congrArg h (Subtype.ext hev2)
    rw [hgp_g, htrU, htr1, htr2]
    linarith [hh α β, hgp_f]
  have hg_unif : g ∈ UniformFn base L.toSymMultigraph :=
    isUniformFn_of_globalPairing_eq_zero C hIQ hEE hg_unif_diff hgp_zero
  exact ⟨⟨g, hg_unif⟩, Subtype.ext hg_diff⟩

end UniformityCriterion
end Papers.arxiv_2208_14917
