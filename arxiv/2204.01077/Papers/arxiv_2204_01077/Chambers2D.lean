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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2204_01077.ChambersHighDim
public import Papers.arxiv_2204_01077.CircleLatticePoints
public import Papers.arxiv_2204_01077.SphericalVoronoi

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Brillouin Chambers in Two Dimensions (`arXiv:2204.01077`, §5.1)

Formalization of `thm:chambers_for_2D_integer_lattice`: for every `k ≥ 2` and every `ε > 0`, the
number of chambers in the `k`-th Brillouin zone of `0 ∈ ℤ²` satisfies the lower bound
`Ω(k ^ (1 - ε))` and the sharp linear upper bound `≤ 6 * k - 6`.

## Main declarations

- `chamberCloserSet`, `chamberCloserSet_spec`, `chamberCloserSet_injOn`: canonical bijection
  recovering the unique `(k - 1)`-element closer set witnessing a chamber.
- `isPathConnected_brillouinZone`, `isConnected_brillouinZone`: path-connectedness and
  connectedness of `brillouinZone k 0 A` for `d ≥ 2`, `k ≥ 2`.
- `chamberInterGraph`, `chamberInterGraph_connected`: connectedness of the chamber intersection
  graph of `brillouinZone k 0 (intLattice d)` for `d ≥ 2`, `k ≥ 2`.
- `exists_pos_rpow_le_card_brillouinChambers_intLattice_two`,
  `isBigO_rpow_card_brillouinChambers_intLattice_two`: asymptotic `=Ω(k ^ (1 - ε))` lower bound.
- `card_brillouinChambers_intLattice_two_le`: `≤ 6 * k - 6` upper bound.
- `chambers_for_2D_integer_lattice`: combined Theorem.

## Source correspondence

- `Brillouin_20240318.tex`, Section 5.1 (lines 825–869):
  .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_01077

open scoped Asymptotics Finset RealInnerProductSpace

/-! ### Canonical Closer Sets and Chamber Intersection Graph -/

section ChamberGraph

/-- Canonical `(k - 1)`-element closer set witnessing a chamber `C ∈ brillouinChambers k a₀ A`,
defaulting to `∅` when `C` is not a chamber. -/
noncomputable def chamberCloserSet {d : ℕ} (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A C : Set (EuclideanSpace ℝ (Fin d))) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : IsBrillouinChamber k a₀ A C then Classical.choose h else ∅

lemma chamberCloserSet_def {d : ℕ} (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A C : Set (EuclideanSpace ℝ (Fin d))) :
    chamberCloserSet k a₀ A C = by
      classical
      exact if h : IsBrillouinChamber k a₀ A C then Classical.choose h else ∅ := by
  rfl

/-- Witness properties of `chamberCloserSet k a₀ A C` when `C ∈ brillouinChambers k a₀ A`. -/
theorem chamberCloserSet_spec {d k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsBrillouinChamber k a₀ A C) :
    let S := chamberCloserSet k a₀ A C
    (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ A \ {a₀} ∧ S.card = k - 1 ∧
      (openChamberOfCloserSet a₀ A (S : Set (EuclideanSpace ℝ (Fin d)))).Nonempty ∧
      C = closure (openChamberOfCloserSet a₀ A (S : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  dsimp only [chamberCloserSet]
  rw [dite_eq_left hC]
  exact Classical.choose_spec hC

/-- `chamberCloserSet k a₀ A` is injective on `brillouinChambers k a₀ A`. -/
theorem chamberCloserSet_injOn {d k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} :
    Set.InjOn (chamberCloserSet k a₀ A) (brillouinChambers k a₀ A) := by
  intro C₁ hC₁ C₂ hC₂ hS
  obtain ⟨_, _, _, hC₁_eq⟩ := chamberCloserSet_spec hC₁
  obtain ⟨_, _, _, hC₂_eq⟩ := chamberCloserSet_spec hC₂
  rw [hC₁_eq, hC₂_eq, hS]

/-- Distinct chambers determine distinct closer sets: if `C₁, C₂ ∈ brillouinChambers k a₀ A`,
then `chamberCloserSet k a₀ A C₁ = chamberCloserSet k a₀ A C₂ ↔ C₁ = C₂`. -/
theorem chamberCloserSet_eq_iff {d k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))}
    {C₁ C₂ : Set (EuclideanSpace ℝ (Fin d))} (hC₁ : C₁ ∈ brillouinChambers k a₀ A)
    (hC₂ : C₂ ∈ brillouinChambers k a₀ A) :
    chamberCloserSet k a₀ A C₁ = chamberCloserSet k a₀ A C₂ ↔ C₁ = C₂ :=
  chamberCloserSet_injOn.eq_iff hC₁ hC₂

private lemma dist_le_of_mem_closure_openChamber {d : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {y a : EuclideanSpace ℝ (Fin d)} (hy : y ∈ closure (openChamberOfCloserSet a₀ A (S : Set _)))
    (ha : a ∈ S) :
    dist y a ≤ dist y a₀ := by
  have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin d) | dist z a ≤ dist z a₀} :=
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  exact hclosed.closure_subset_iff.mpr (fun _ hz ↦ (hz.1 a ha).le) hy

private lemma dist_ge_of_mem_closure_openChamber {d : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {y b : EuclideanSpace ℝ (Fin d)} (hy : y ∈ closure (openChamberOfCloserSet a₀ A (S : Set _)))
    (hb : b ∈ (A \ {a₀}) \ (S : Set _)) :
    dist y a₀ ≤ dist y b := by
  have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin d) | dist z a₀ ≤ dist z b} :=
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  exact hclosed.closure_subset_iff.mpr (fun _ hz ↦ (hz.2 b hb).le) hy

/-- Any point `y` lying in two chambers `C₁` and `C₂` of `brillouinChambers k 0 A` is equidistant
from `0` and every point in the symmetric difference of their closer sets. -/
theorem symmDiff_chamberCloserSet_subset_sphere {d k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {C₁ C₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hC₁ : C₁ ∈ brillouinChambers k 0 A) (hC₂ : C₂ ∈ brillouinChambers k 0 A)
    {y : EuclideanSpace ℝ (Fin d)} (hy₁ : y ∈ C₁) (hy₂ : y ∈ C₂) :
    ((symmDiff (chamberCloserSet k 0 A C₁) (chamberCloserSet k 0 A C₂) :
        Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Metric.sphere y ‖y‖ ∩ A := by
  obtain ⟨hS₁A, -, -, hC₁_eq⟩ := chamberCloserSet_spec hC₁
  obtain ⟨hS₂A, -, -, hC₂_eq⟩ := chamberCloserSet_spec hC₂
  intro a ha
  rw [Finset.mem_coe, Finset.mem_symmDiff] at ha
  rcases ha with ⟨ha₁, ha₂⟩ | ⟨ha₂, ha₁⟩
  · have haA := hS₁A ha₁
    have hle := dist_le_of_mem_closure_openChamber (hC₁_eq ▸ hy₁) ha₁
    have hge := dist_ge_of_mem_closure_openChamber (hC₂_eq ▸ hy₂) ⟨haA, ha₂⟩
    have heq : dist a y = ‖y‖ := by rw [dist_comm, le_antisymm hle hge, dist_zero_right]
    exact ⟨Metric.mem_sphere.mpr heq, haA.1⟩
  · have haA := hS₂A ha₂
    have hle := dist_le_of_mem_closure_openChamber (hC₂_eq ▸ hy₂) ha₂
    have hge := dist_ge_of_mem_closure_openChamber (hC₁_eq ▸ hy₁) ⟨haA, ha₁⟩
    have heq : dist a y = ‖y‖ := by rw [dist_comm, le_antisymm hle hge, dist_zero_right]
    exact ⟨Metric.mem_sphere.mpr heq, haA.1⟩

/-- For `k ≥ 2`, every point in `brillouinZone k 0 (intLattice d)` has norm at least `1 / 2`. -/
theorem one_half_le_norm_of_mem_brillouinZone {d k : ℕ} (hk : 2 ≤ k)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ brillouinZone k 0 (intLattice d)) :
    1 / 2 ≤ ‖y‖ := by
  obtain ⟨S, hSA, hScard⟩ := hy.2
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hb' := hSA hb
  have hdist1 : 1 ≤ dist b 0 :=
    one_le_dist_of_mem_intLattice_ne hb'.1.1 zero_mem_intLattice hb'.1.2
  have htri : dist b 0 ≤ dist y b + dist y 0 := by
    rw [dist_comm y b]; exact dist_triangle b y 0
  have hby := hb'.2
  simp only [dist_zero_right] at hby htri hdist1
  linarith

private lemma joined_of_homotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : ContinuousMap.Homotopic f g) (x : X) :
    Joined (f x) (g x) := by
  obtain ⟨F⟩ := h
  exact ⟨{
    toFun := fun t ↦ F (t, x)
    continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
    source' := F.map_zero_left x
    target' := F.map_one_left x }⟩

/-- For `d ≥ 2` and `k ≥ 2`, `brillouinZone k 0 A` is path-connected for every locally finite,
coarsely dense set `A ⊆ ℝ^d` containing `0`. -/
theorem isPathConnected_brillouinZone {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hlf : IsLocallyFinitePointSet A)
    (hcd : IsCoarselyDense A) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ A) :
    IsPathConnected (brillouinZone k 0 A) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < d)
  have hS : IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isPathConnected_sphere hrank 0 zero_le_one
  have heq := brillouinZoneHomotopyEquivSphere hlf hcd h0 hk
  rw [isPathConnected_iff_pathConnectedSpace] at hS ⊢
  refine ⟨⟨heq.invFun (Classical.arbitrary _)⟩, fun x₁ x₂ ↦ ?_⟩
  have hj1 : Joined x₁ (heq.invFun (heq.toFun x₁)) :=
    (joined_of_homotopy heq.left_inv x₁).symm
  have hj2 : Joined (heq.invFun (heq.toFun x₂)) x₂ :=
    joined_of_homotopy heq.left_inv x₂
  have hj_mid : Joined (heq.invFun (heq.toFun x₁)) (heq.invFun (heq.toFun x₂)) :=
    (PathConnectedSpace.joined (heq.toFun x₁) (heq.toFun x₂)).map heq.invFun.continuous
  exact (hj1.trans hj_mid).trans hj2

/-- For `d ≥ 2` and `k ≥ 2`, `brillouinZone k 0 A` is connected for every locally finite,
coarsely dense set `A ⊆ ℝ^d` containing `0`. -/
theorem isConnected_brillouinZone {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hlf : IsLocallyFinitePointSet A)
    (hcd : IsCoarselyDense A) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ A) :
    IsConnected (brillouinZone k 0 A) :=
  (isPathConnected_brillouinZone hd hk hlf hcd h0).isConnected

/-- The chamber intersection graph on `brillouinChambers k 0 (intLattice d)`: two distinct chambers
are adjacent iff they share a point. -/
def chamberInterGraph (d k : ℕ) :
    SimpleGraph ↥((finite_brillouinChambers_intLattice d k).toFinset) where
  Adj u v := u ≠ v ∧ (u.1 ∩ v.1).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- For `d ≥ 2` and `k ≥ 2`, the chamber intersection graph `chamberInterGraph d k` is
connected. -/
theorem chamberInterGraph_connected {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    (chamberInterGraph d k).Connected := by
  let V := ↥((finite_brillouinChambers_intLattice d k).toFinset)
  have hV_mem : ∀ v : V, v.1 ∈ brillouinChambers k 0 (intLattice d) := fun v ↦
    (finite_brillouinChambers_intLattice d k).mem_toFinset.mp v.2
  have hV_closed : ∀ v : V, IsClosed v.1 := fun v ↦ by
    obtain ⟨_, _, _, hv⟩ := chamberCloserSet_spec (hV_mem v)
    exact hv ▸ isClosed_closure
  have hV_ne : ∀ v : V, v.1.Nonempty := fun v ↦ by
    obtain ⟨_, _, ⟨x, hx⟩, hv⟩ := chamberCloserSet_spec (hV_mem v)
    exact hv ▸ ⟨x, subset_closure hx⟩
  have hZ_conn := isConnected_brillouinZone hd hk isLocallyFinitePointSet_intLattice
    isCoarselyDense_intLattice zero_mem_intLattice
  have hZ_closed : IsClosed (brillouinZone k 0 (intLattice d)) :=
    isClosed_brillouinZone isLocallyFinitePointSet_intLattice
  obtain ⟨z₀, hz₀⟩ := hZ_conn.nonempty
  rw [brillouinZone_eq_sUnion_brillouinChambers (by omega) isLocallyFinitePointSet_intLattice]
    at hz₀
  obtain ⟨C₀, hC₀, -⟩ := Set.mem_sUnion.mp hz₀
  let u₀ : V := ⟨C₀, (finite_brillouinChambers_intLattice d k).mem_toFinset.mpr hC₀⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable (G := chamberInterGraph d k)).mpr
    ⟨u₀, fun v ↦ ?_⟩
  let U : Set V := {w : V | (chamberInterGraph d k).Reachable u₀ w}
  let Z₁ : Set (EuclideanSpace ℝ (Fin d)) := ⋃ w ∈ U, w.1
  let Z₂ : Set (EuclideanSpace ℝ (Fin d)) := ⋃ w ∈ Uᶜ, w.1
  have hZ₁_closed : IsClosed Z₁ :=
    (Set.toFinite U).isClosed_biUnion fun w _ ↦ hV_closed w
  have hZ₂_closed : IsClosed Z₂ :=
    (Set.toFinite Uᶜ).isClosed_biUnion fun w _ ↦ hV_closed w
  have hcov : brillouinZone k 0 (intLattice d) ⊆ Z₁ ∪ Z₂ := by
    intro x hx
    rw [brillouinZone_eq_sUnion_brillouinChambers (by omega) isLocallyFinitePointSet_intLattice]
      at hx
    obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
    let w : V := ⟨C, (finite_brillouinChambers_intLattice d k).mem_toFinset.mpr hC⟩
    by_cases hw : w ∈ U
    · exact Or.inl (Set.mem_biUnion hw hxC)
    · exact Or.inr (Set.mem_biUnion hw hxC)
  have hdisj : Disjoint Z₁ Z₂ := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [Set.mem_iUnion₂] at hy₁ hy₂
    obtain ⟨w₁, hw₁, hyw₁⟩ := hy₁
    obtain ⟨w₂, hw₂, hyw₂⟩ := hy₂
    have hne : w₁ ≠ w₂ := fun h ↦ hw₂ (h ▸ hw₁)
    have hadj : (chamberInterGraph d k).Adj w₁ w₂ := ⟨hne, ⟨y, hyw₁, hyw₂⟩⟩
    exact hw₂ (hw₁.trans hadj.reachable)
  have hsub := (isPreconnected_iff_subset_of_fully_disjoint_closed hZ_closed).mp
    hZ_conn.isPreconnected Z₁ Z₂ hZ₁_closed hZ₂_closed hcov hdisj
  have hu₀_sub : u₀.1 ⊆ brillouinZone k 0 (intLattice d) :=
    IsBrillouinChamber.subset_brillouinZone isLocallyFinitePointSet_intLattice (hV_mem u₀)
  have hv_sub : v.1 ⊆ brillouinZone k 0 (intLattice d) :=
    IsBrillouinChamber.subset_brillouinZone isLocallyFinitePointSet_intLattice (hV_mem v)
  rcases hsub with hsub₁ | hsub₂
  · by_contra hnot
    obtain ⟨y, hy⟩ := hV_ne v
    have hy₁ : y ∈ Z₁ := hsub₁ (hv_sub hy)
    have hy₂ : y ∈ Z₂ := Set.mem_biUnion hnot hy
    exact Set.disjoint_left.mp hdisj hy₁ hy₂
  · obtain ⟨y, hy⟩ := hV_ne u₀
    have hy₁ : y ∈ Z₁ := Set.mem_biUnion SimpleGraph.Reachable.rfl hy
    have hy₂ : y ∈ Z₂ := hsub₂ (hu₀_sub hy)
    exact (Set.disjoint_left.mp hdisj hy₁ hy₂).elim

end ChamberGraph

/-! ### Lower Bound `Ω(k ^ (1 - ε))` in Two Dimensions -/

section LowerBound2D

private lemma exists_antipodal_brillouinChambers {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    ∃ (C₁ C₂ : Set (EuclideanSpace ℝ (Fin d))),
      C₁ ∈ brillouinChambers k 0 (intLattice d) ∧
      C₂ ∈ brillouinChambers k 0 (intLattice d) ∧
      Disjoint (chamberCloserSet k 0 (intLattice d) C₁)
        (chamberCloserSet k 0 (intLattice d) C₂) := by
  obtain ⟨z, hz⟩ := (isBoundedPerturbation_intVec d).nonempty_brillouinZone hd (by omega : 1 ≤ k)
  rw [range_intVec, brillouinZone_eq_sUnion_brillouinChambers (by omega : 1 ≤ k)
    isLocallyFinitePointSet_intLattice] at hz
  obtain ⟨C₁, hC₁, -⟩ := Set.mem_sUnion.mp hz
  obtain ⟨hS₁A, hS₁c, ⟨x, hx⟩, -⟩ := chamberCloserSet_spec hC₁
  let S₁ := chamberCloserSet k 0 (intLattice d) C₁
  let S₂ := S₁.image (-·)
  let C₂ := closure (openChamberOfCloserSet 0 (intLattice d) (S₂ : Set _))
  have hS₂A : (S₂ : Set (EuclideanSpace ℝ (Fin d))) ⊆ intLattice d \ {0} := by
    intro b hb
    rw [Finset.mem_coe, Finset.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    have ha' := hS₁A ha
    exact ⟨(ZLattice.stdEuclideanLattice d).neg_mem ha'.1, neg_ne_zero.mpr ha'.2⟩
  have hS₂c : S₂.card = k - 1 := by
    rw [Finset.card_image_of_injective _ neg_injective, hS₁c]
  have hx₂ : -x ∈ openChamberOfCloserSet 0 (intLattice d) (S₂ : Set _) := by
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      have heq : dist (-x) (-a) = dist x a := by
        rw [dist_eq_norm, dist_eq_norm, show -x - -a = -(x - a) by abel, norm_neg]
      rw [heq, dist_zero_right, norm_neg, ← dist_zero_right x]
      exact hx.1 a ha
    · have hb_not : -b ∉ (S₁ : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦
        hb.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨-b, h, neg_neg b⟩))
      have hnb : -b ∈ intLattice d \ {0} :=
        ⟨(ZLattice.stdEuclideanLattice d).neg_mem hb.1.1, neg_ne_zero.mpr hb.1.2⟩
      have heq : dist (-x) b = dist x (-b) := by
        rw [dist_eq_norm, dist_eq_norm, ← norm_neg (-x - b)]
        congr 1; abel
      rw [heq, dist_zero_right, norm_neg, ← dist_zero_right x]
      exact hx.2 (-b) ⟨hnb, hb_not⟩
  have hC₂ : C₂ ∈ brillouinChambers k 0 (intLattice d) := ⟨S₂, hS₂A, hS₂c, ⟨-x, hx₂⟩, rfl⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_image] at ha₂
    obtain ⟨b, hb, hba⟩ := ha₂
    have h1 := hx.1 a ha₁
    have hba' : -a = b := by rw [← hba, neg_neg]
    have h2 := hx.1 (-a) (Finset.mem_coe.mpr (hba' ▸ hb))
    rw [dist_zero_right, dist_eq_norm] at h1 h2
    have h1_sq : ‖x - a‖ ^ 2 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg (x - a), norm_nonneg x]
    have h2_sq : ‖x + a‖ ^ 2 < ‖x‖ ^ 2 := by
      rw [← sub_neg_eq_add]; nlinarith [norm_nonneg (x - -a), norm_nonneg x]
    rw [norm_sub_sq_real] at h1_sq
    rw [norm_add_sq_real] at h2_sq
    have ha0 : a ≠ 0 := (hS₁A ha₁).2
    have ha_sq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
    linarith
  have hS₂_eq : chamberCloserSet k 0 (intLattice d) C₂ = S₂ := by
    obtain ⟨hSA', -, hne', hC₂'⟩ := chamberCloserSet_spec hC₂
    have hint := congrArg interior (hC₂'.symm)
    rw [interior_closure_openChamberOfCloserSet isLocallyFinitePointSet_intLattice S₂.finite_toSet
        ⟨-x, hx₂⟩,
      interior_closure_openChamberOfCloserSet isLocallyFinitePointSet_intLattice
        (chamberCloserSet k 0 (intLattice d) C₂).finite_toSet hne'] at hint
    have hx₂' : -x ∈ openChamberOfCloserSet 0 (intLattice d)
        (chamberCloserSet k 0 (intLattice d) C₂ : Set _) := hint ▸ hx₂
    ext a
    constructor
    · intro ha
      by_contra ha_not
      exact (hx₂'.1 a ha).not_gt (hx₂.2 a ⟨hSA' ha, ha_not⟩)
    · intro ha
      by_contra ha_not
      exact (hx₂.1 a ha).not_gt (hx₂'.2 a ⟨hS₂A ha, ha_not⟩)
  exact ⟨C₁, C₂, hC₁, hC₂, hS₂_eq ▸ hdisj⟩

private lemma card_symmDiff_walk_le {V : Type*} {G : SimpleGraph V}
    {f : V → Finset (EuclideanSpace ℝ (Fin 2))} {B : ℝ}
    (hstep : ∀ {u v : V}, G.Adj u v → ((symmDiff (f u) (f v)).card : ℝ) ≤ B)
    {u v : V} (p : G.Walk u v) :
    ((symmDiff (f u) (f v)).card : ℝ) ≤ (p.length : ℝ) * B := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have hsub : symmDiff (f u) (f v) ⊆ symmDiff (f u) (f w) ∪ symmDiff (f w) (f v) := by
      intro x hx
      rw [Finset.mem_union]
      simp only [Finset.mem_symmDiff] at hx ⊢
      tauto
    have hcard : ((symmDiff (f u) (f v)).card : ℝ) ≤
        ((symmDiff (f u) (f w)).card : ℝ) + ((symmDiff (f w) (f v)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 := hstep h
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Lower bound: for every `ε > 0`, there is
`c > 0` such that `c * k ^ (1 - ε) ≤ (brillouinChambers k 0 (intLattice 2)).ncard` for all
`k ≥ 2`. -/
theorem exists_pos_rpow_le_card_brillouinChambers_intLattice_two {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ k : ℕ, 2 ≤ k →
      c * (k : ℝ) ^ (1 - ε) ≤ ((brillouinChambers k 0 (intLattice 2)).ncard : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hcirc⟩ := exists_card_sphere_inter_stdEuclideanLattice_le_rpow hε
  let C₁ : ℝ := C₀ * (2 : ℝ) ^ ε
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨1 / C₁, by positivity, fun k hk ↦ ?_⟩
  let V := ↥((finite_brillouinChambers_intLattice 2 k).toFinset)
  let G := chamberInterGraph 2 k
  have hconn : G.Connected := chamberInterGraph_connected (d := 2) (k := k) le_rfl hk
  obtain ⟨Ch₁, Ch₂, hCh₁, hCh₂, hdisj⟩ :=
    exists_antipodal_brillouinChambers (d := 2) (k := k) (by omega) hk
  let u₁ : V := ⟨Ch₁, (finite_brillouinChambers_intLattice 2 k).mem_toFinset.mpr hCh₁⟩
  let u₂ : V := ⟨Ch₂, (finite_brillouinChambers_intLattice 2 k).mem_toFinset.mpr hCh₂⟩
  obtain ⟨p, hp⟩ := hconn.exists_isPath u₁ u₂
  have hlen : p.length ≤ (finite_brillouinChambers_intLattice 2 k).toFinset.card := by
    have hlt := hp.length_lt
    rw [Fintype.card_coe] at hlt
    exact hlt.le
  have hstep : ∀ {w z : V}, G.Adj w z →
      ((symmDiff (chamberCloserSet k 0 (intLattice 2) w.1)
        (chamberCloserSet k 0 (intLattice 2) z.1)).card : ℝ) ≤
        C₁ * (k : ℝ) ^ (ε / 2) := by
    intro w z hadj
    obtain ⟨y, hyw, hyz⟩ := hadj.2
    have hw_mem : w.1 ∈ brillouinChambers k 0 (intLattice 2) :=
      (finite_brillouinChambers_intLattice 2 k).mem_toFinset.mp w.2
    have hz_mem : z.1 ∈ brillouinChambers k 0 (intLattice 2) :=
      (finite_brillouinChambers_intLattice 2 k).mem_toFinset.mp z.2
    have hy_zone : y ∈ brillouinZone k 0 (intLattice 2) :=
      IsBrillouinChamber.subset_brillouinZone isLocallyFinitePointSet_intLattice hw_mem hyw
    have hy_lo : 1 / 2 ≤ ‖y‖ := one_half_le_norm_of_mem_brillouinZone hk hy_zone
    have hy_dist : ‖y‖ ≤ zoneMaxDist k 0 (intLattice 2) := by
      simpa [dist_zero_right, range_intVec] using
        dist_le_zoneMaxDist (by omega) (by omega : 1 ≤ k) (isBoundedPerturbation_intVec 2)
          (range_intVec.symm ▸ hy_zone)
    have hR_lt := zoneMaxDist_intLattice_lt_ballRadius_add (d := 2) (k := k) (by omega) (by omega)
    rw [unitBallVolume_two] at hR_lt
    norm_num at hR_lt
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsq_k : (1 : ℝ) ≤ Real.sqrt k := Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by linarith)
    have hsqrt2_le : Real.sqrt 2 / 2 ≤ Real.sqrt k := by
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hkpi : Real.sqrt ((k : ℝ) / Real.pi) ≤ Real.sqrt k := by
      refine Real.sqrt_le_sqrt (div_le_self (by positivity) ?_)
      linarith [Real.two_le_pi]
    have hnorm_le : ‖y‖ ≤ 2 * Real.sqrt k := by
      have hrp : ((k : ℝ) / Real.pi) ^ (1 / ((2 : ℕ) : ℝ)) = Real.sqrt ((k : ℝ) / Real.pi) := by
        rw [Real.sqrt_eq_rpow]; norm_num
      linarith
    have hsub := symmDiff_chamberCloserSet_subset_sphere hw_mem hz_mem hyw hyz
    have hnc_le :
        ((symmDiff (chamberCloserSet k 0 (intLattice 2) w.1)
          (chamberCloserSet k 0 (intLattice 2) z.1)).card : ℝ) ≤
        ((Metric.sphere y ‖y‖ ∩
          (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard : ℝ) := by
      have hcard_le :
          ((symmDiff (chamberCloserSet k 0 (intLattice 2) w.1)
            (chamberCloserSet k 0 (intLattice 2) z.1) : Finset _) : Set _).ncard ≤
          (Metric.sphere y ‖y‖ ∩
            (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard :=
        Set.ncard_le_ncard (fun x hx ↦ hsub hx) (finite_sphere_inter_stdEuclideanLattice y ‖y‖)
      rw [Set.ncard_coe_finset] at hcard_le
      exact_mod_cast hcard_le
    have hpow_le : ‖y‖ ^ ε ≤ (2 * Real.sqrt k) ^ ε :=
      Real.rpow_le_rpow (norm_nonneg y) hnorm_le hε.le
    have hpow_eq : (2 * Real.sqrt k) ^ ε = (2 : ℝ) ^ ε * (k : ℝ) ^ (ε / 2) := by
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (Nat.cast_nonneg k)]
      ring_nf
    calc ((symmDiff (chamberCloserSet k 0 (intLattice 2) w.1)
            (chamberCloserSet k 0 (intLattice 2) z.1)).card : ℝ)
        ≤ ((Metric.sphere y ‖y‖ ∩
            (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard : ℝ) :=
          hnc_le
      _ ≤ C₀ * ‖y‖ ^ ε := hcirc ‖y‖ hy_lo y
      _ ≤ C₀ * (2 * Real.sqrt k) ^ ε := by gcongr
      _ = C₁ * (k : ℝ) ^ (ε / 2) := by rw [hpow_eq]; dsimp [C₁]; ring
  have hwalk := card_symmDiff_walk_le
    (f := fun w : V ↦ chamberCloserSet k 0 (intLattice 2) w.1)
    (fun {w z} h ↦ hstep h) p
  have hcard₁ : (chamberCloserSet k 0 (intLattice 2) u₁.1).card = k - 1 :=
    (chamberCloserSet_spec hCh₁).2.1
  have hcard₂ : (chamberCloserSet k 0 (intLattice 2) u₂.1).card = k - 1 :=
    (chamberCloserSet_spec hCh₂).2.1
  have hsymm_eq :
      symmDiff (chamberCloserSet k 0 (intLattice 2) u₁.1)
        (chamberCloserSet k 0 (intLattice 2) u₂.1) =
      chamberCloserSet k 0 (intLattice 2) u₁.1 ∪ chamberCloserSet k 0 (intLattice 2) u₂.1 :=
    hdisj.symmDiff_eq_sup
  have hsymm_card :
      (symmDiff (chamberCloserSet k 0 (intLattice 2) u₁.1)
        (chamberCloserSet k 0 (intLattice 2) u₂.1)).card = 2 * (k - 1) := by
    rw [hsymm_eq, Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂]; ring
  rw [hsymm_card] at hwalk
  have hk_le_two : (k : ℝ) ≤ (2 * (k - 1) : ℕ) := by exact_mod_cast (by omega : k ≤ 2 * (k - 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnc_eq : ((finite_brillouinChambers_intLattice 2 k).toFinset.card : ℝ) =
      ((brillouinChambers k 0 (intLattice 2)).ncard : ℝ) := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_brillouinChambers_intLattice 2 k)]
  have hke_le : (k : ℝ) ^ (ε / 2) ≤ (k : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k)) (by linarith)
  have hlen_r : (p.length : ℝ) ≤ ((brillouinChambers k 0 (intLattice 2)).ncard : ℝ) := by
    rw [← hnc_eq]; exact_mod_cast hlen
  have hprod : (k : ℝ) ≤ ((brillouinChambers k 0 (intLattice 2)).ncard : ℝ) *
      (C₁ * (k : ℝ) ^ ε) := calc
    (k : ℝ) ≤ ((2 * (k - 1) : ℕ) : ℝ) := hk_le_two
    _ ≤ (p.length : ℝ) * (C₁ * (k : ℝ) ^ (ε / 2)) := hwalk
    _ ≤ ((brillouinChambers k 0 (intLattice 2)).ncard : ℝ) * (C₁ * (k : ℝ) ^ (ε / 2)) := by
        gcongr
    _ ≤ ((brillouinChambers k 0 (intLattice 2)).ncard : ℝ) * (C₁ * (k : ℝ) ^ ε) := by
        gcongr
  have hke_pos : 0 < (k : ℝ) ^ ε := Real.rpow_pos_of_pos hk_pos ε
  have hrpow_sub : (k : ℝ) ^ (1 - ε) = (k : ℝ) / (k : ℝ) ^ ε := by
    rw [Real.rpow_sub hk_pos, Real.rpow_one]
  have hmul_eq : (1 / C₁) * (k : ℝ) ^ (1 - ε) = (k : ℝ) / (C₁ * (k : ℝ) ^ ε) := by
    rw [hrpow_sub]; ring
  rw [hmul_eq, div_le_iff₀ (mul_pos hC₁_pos hke_pos)]
  exact hprod

/-- Asymptotic `=Ω` form of the 2D lower bound:
for every `ε > 0`, `(fun k ↦ (k : ℝ) ^ (1 - ε)) =O[Filter.atTop]
(fun k ↦ ((brillouinChambers k 0 (intLattice 2)).ncard : ℝ))`. -/
theorem isBigO_rpow_card_brillouinChambers_intLattice_two {ε : ℝ} (hε : 0 < ε) :
    (fun k : ℕ ↦ (k : ℝ) ^ (1 - ε)) =O[Filter.atTop]
      (fun k : ℕ ↦ ((brillouinChambers k 0 (intLattice 2)).ncard : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_rpow_le_card_brillouinChambers_intLattice_two hε
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / c, (Filter.eventually_ge_atTop 2).mono fun k hk ↦ ?_⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _), one_div, inv_mul_eq_div, le_div_iff₀ hc_pos,
    mul_comm]
  exact hc k hk

end LowerBound2D

/-! ### Upper Bound `≤ 6 * k - 6` and Main 2D Theorem -/

section UpperBound2D

/-- Upper bound: for every `k ≥ 2`, the `k`-th
Brillouin zone of `0 ∈ ℤ²` has at most `6 * k - 6` chambers. -/
theorem card_brillouinChambers_intLattice_two_le {k : ℕ} (hk : 2 ≤ k) :
    (brillouinChambers k 0 (intLattice 2)).ncard ≤ 6 * k - 6 := by
  classical
  let Rk : ℝ := zoneMaxDist k 0 (intLattice 2)
  have hRk_pos : 0 < Rk := by
    have h1 := zoneMinDist_nonneg (d := 2) (k := k) 0 (intLattice 2)
    have h2 := zoneMinDist_lt_zoneMaxDist (d := 2) (k := k) (by omega) (by omega)
      (isBoundedPerturbation_intVec 2)
    rw [range_intVec] at h2
    linarith
  let c : ℝ := Real.sqrt 2 / 2
  have hc_pos : 0 < c := by positivity
  let d₀ : ℝ := 2 * Rk + c
  have hd₀_pos : 0 < d₀ := by positivity
  let K : ℕ := 6 * k - 6
  have hK_ge6 : 6 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let ρ : ℝ := max (4 * (K : ℝ) * (c + 2 * d₀) + 1) (c + (k : ℝ) + 4)
  have hρ1 : 4 * (K : ℝ) * (c + 2 * d₀) + 1 ≤ ρ := le_max_left _ _
  have hρ2 : c + (k : ℝ) + 4 ≤ ρ := le_max_right _ _
  have hρ_nonneg : 0 ≤ ρ := by linarith
  have hK6 : (6 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge6
  have hρ_ball_lo : c < ρ - 2 * Rk := by
    have h1 : 4 * (K : ℝ) * (c + 2 * d₀) ≥ 24 * (c + 2 * d₀) := by nlinarith
    dsimp [d₀] at h1 ⊢; linarith
  have hA_fin : (intLattice 2 ∩ Metric.ball 0 ρ).Finite :=
    (isLocallyFinitePointSet_intLattice 0 ρ).subset
      (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
  have hA₀_fin : (intLattice 2 ∩ Metric.ball 0 (ρ - 2 * Rk)).Finite :=
    (isLocallyFinitePointSet_intLattice 0 (ρ - 2 * Rk)).subset
      (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
  let A : Finset (EuclideanSpace ℝ (Fin 2)) := hA_fin.toFinset
  let A₀ : Finset (EuclideanSpace ℝ (Fin 2)) := hA₀_fin.toFinset
  have hA_nc : (intLattice 2 ∩ Metric.ball 0 ρ).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ hA_fin
  have hA₀_nc : (intLattice 2 ∩ Metric.ball 0 (ρ - 2 * Rk)).ncard = A₀.card :=
    Set.ncard_eq_toFinset_card _ hA₀_fin
  have hA_card_ge : k + 4 ≤ A.card := by
    have hlo := lt_card_intLattice_inter_ball (d := 2) (by omega) 0
      (show c < ρ by linarith)
    rw [unitBallVolume_two, hA_nc] at hlo
    norm_num at hlo
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have h4 : (k : ℝ) + 4 ≤ (ρ - c) ^ 2 := by nlinarith [show (k : ℝ) + 4 ≤ ρ - c by linarith]
    have hlt : (k : ℝ) + 4 < (A.card : ℝ) := by dsimp [c] at h4; nlinarith
    exact_mod_cast hlt.le
  have hA₀_pos : 0 < A₀.card := by
    have hlo := lt_card_intLattice_inter_ball (d := 2) (by omega) 0 hρ_ball_lo
    rw [unitBallVolume_two, hA₀_nc] at hlo
    have hpi := Real.pi_pos
    have hsq : 0 ≤ (ρ - 2 * Rk - c) ^ 2 := sq_nonneg _
    have hpos : (0 : ℝ) < (A₀.card : ℝ) := lt_of_le_of_lt (mul_nonneg hpi.le hsq) hlo
    exact_mod_cast hpos
  have hratio_sq : (K : ℝ) * (ρ + c) ^ 2 < ((K : ℝ) + 1) * (ρ - d₀) ^ 2 := by
    have hd₀_lt_K : d₀ ≤ 4 * (K : ℝ) * d₀ := by nlinarith
    have hmul : (ρ + c) ≤ (1 + 1 / (4 * (K : ℝ))) * (ρ - d₀) := by
      have heq : (1 + 1 / (4 * (K : ℝ))) * (ρ - d₀) - (ρ + c) =
          (ρ - (4 * (K : ℝ) * (c + d₀) + d₀)) / (4 * (K : ℝ)) := by
        field_simp [hK_pos.ne']; ring
      have hnum : 0 ≤ ρ - (4 * (K : ℝ) * (c + d₀) + d₀) := by linarith
      linarith [div_nonneg hnum (by positivity : 0 ≤ 4 * (K : ℝ))]
    have hsq : (ρ + c) ^ 2 ≤ (1 + 1 / (4 * (K : ℝ))) ^ 2 * (ρ - d₀) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hmul 2
      simpa [mul_pow] using this
    have hcoeff : (K : ℝ) * (1 + 1 / (4 * (K : ℝ))) ^ 2 < (K : ℝ) + 1 := by
      have hid : (K : ℝ) * (1 + 1 / (4 * (K : ℝ))) ^ 2 =
          (K : ℝ) + 1 / 2 + 1 / (16 * (K : ℝ)) := by
        field_simp [hK_pos.ne']; ring
      have h16 : 1 / (16 * (K : ℝ)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hsub_pos : 0 < (ρ - d₀) ^ 2 := sq_pos_of_pos (by dsimp [d₀]; linarith)
    calc (K : ℝ) * (ρ + c) ^ 2
        ≤ (K : ℝ) * ((1 + 1 / (4 * (K : ℝ))) ^ 2 * (ρ - d₀) ^ 2) := by gcongr
      _ = ((K : ℝ) * (1 + 1 / (4 * (K : ℝ))) ^ 2) * (ρ - d₀) ^ 2 := by ring
      _ < ((K : ℝ) + 1) * (ρ - d₀) ^ 2 := mul_lt_mul_of_pos_right hcoeff hsub_pos
  have hKA_lt : K * A.card < (K + 1) * A₀.card := by
    have hA_hi := card_intLattice_inter_closedBall_lt (d := 2) (by omega) 0 hρ_nonneg
    have hA_ball_le : ((intLattice 2 ∩ Metric.ball 0 ρ).ncard : ℝ) ≤
        ((intLattice 2 ∩ Metric.closedBall 0 ρ).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard
        (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
        (isLocallyFinitePointSet_intLattice 0 ρ))
    have hA_lt : (A.card : ℝ) < Real.pi * (ρ + c) ^ 2 := by
      rw [← hA_nc]
      rw [unitBallVolume_two] at hA_hi
      exact hA_ball_le.trans_lt hA_hi
    have hA₀_lo := lt_card_intLattice_inter_ball (d := 2) (by omega) 0 hρ_ball_lo
    rw [unitBallVolume_two, hA₀_nc] at hA₀_lo
    have hA₀_gt : Real.pi * (ρ - d₀) ^ 2 < (A₀.card : ℝ) := by
      simpa [d₀, sub_sub] using hA₀_lo
    have hpi := Real.pi_pos
    have hreal : (K : ℝ) * (A.card : ℝ) < ((K : ℝ) + 1) * (A₀.card : ℝ) := calc
      (K : ℝ) * (A.card : ℝ) < (K : ℝ) * (Real.pi * (ρ + c) ^ 2) :=
        mul_lt_mul_of_pos_left hA_lt hK_pos
      _ = Real.pi * ((K : ℝ) * (ρ + c) ^ 2) := by ring
      _ < Real.pi * (((K : ℝ) + 1) * (ρ - d₀) ^ 2) := mul_lt_mul_of_pos_left hratio_sq hpi
      _ = ((K : ℝ) + 1) * (Real.pi * (ρ - d₀) ^ 2) := by ring
      _ < ((K : ℝ) + 1) * (A₀.card : ℝ) := mul_lt_mul_of_pos_left hA₀_gt (by positivity)
    exact_mod_cast hreal
  let chambers := (finite_brillouinChambers_intLattice 2 k).toFinset
  let φ : EuclideanSpace ℝ (Fin 2) × Set (EuclideanSpace ℝ (Fin 2)) →
      EuclideanSpace ℝ (Fin 2) × Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun p ↦ (p.1, (chamberCloserSet k 0 (intLattice 2) p.2).image (p.1 + ·))
  let F := (A₀ ×ˢ chambers).image φ
  have hφ_inj : Set.InjOn φ ((A₀ ×ˢ chambers : Finset _) : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have ha : p₁.1 = p₂.1 := by simpa [φ] using congrArg Prod.fst heq
    have hS_img : (chamberCloserSet k 0 (intLattice 2) p₁.2).image (p₁.1 + ·) =
        (chamberCloserSet k 0 (intLattice 2) p₂.2).image (p₂.1 + ·) := by
      simpa [φ] using congrArg Prod.snd heq
    rw [← ha] at hS_img
    have hS_eq : chamberCloserSet k 0 (intLattice 2) p₁.2 =
        chamberCloserSet k 0 (intLattice 2) p₂.2 :=
      Finset.image_injective (add_right_injective p₁.1) hS_img
    have hC₁ : p₁.2 ∈ brillouinChambers k 0 (intLattice 2) :=
      (finite_brillouinChambers_intLattice 2 k).mem_toFinset.mp hp₁.2
    have hC₂ : p₂.2 ∈ brillouinChambers k 0 (intLattice 2) :=
      (finite_brillouinChambers_intLattice 2 k).mem_toFinset.mp hp₂.2
    have hC_eq := (chamberCloserSet_eq_iff hC₁ hC₂).mp hS_eq
    exact Prod.ext ha hC_eq
  have hF_card : F.card = A₀.card * chambers.card := by
    rw [Finset.card_image_of_injOn hφ_inj, Finset.card_product]
  have hF_spec : ∀ q ∈ F, q.1 ∈ A ∧ q.2 ⊆ A.erase q.1 ∧ q.2.card = k - 1 ∧
      (openChamberOfCloserSet q.1 (A : Set (EuclideanSpace ℝ (Fin 2)))
        (q.2 : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
    intro q hq
    obtain ⟨⟨a, C⟩, hac, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_product] at hac
    have ha₀ := hA₀_fin.mem_toFinset.mp hac.1
    have ha_norm : ‖a‖ < ρ - 2 * Rk := by simpa [dist_zero_right] using Metric.mem_ball.mp ha₀.2
    have haA : a ∈ A := hA_fin.mem_toFinset.mpr
      ⟨ha₀.1, Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)⟩
    have hC_mem : C ∈ brillouinChambers k 0 (intLattice 2) :=
      (finite_brillouinChambers_intLattice 2 k).mem_toFinset.mp hac.2
    obtain ⟨hSA, hSc, ⟨x, hx⟩, -⟩ := chamberCloserSet_spec hC_mem
    let S := chamberCloserSet k 0 (intLattice 2) C
    have hS_er : S.image (a + ·) ⊆ A.erase a := by
      intro p hp
      obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp hp
      have hz_near : z ∈ kNearPoints k 0 (intLattice 2) :=
        subset_kNearPoints_of_mem_openChamberOfCloserSet hSA hSc hx hzS
      have hz_norm : ‖z‖ < 2 * Rk :=
        norm_lt_two_mul_zoneMaxDist_of_mem_kNearPoints (by omega) (by omega) hz_near
      have hz_lat : z ∈ ZLattice.stdEuclideanLattice 2 := (hSA hzS).1
      have hz0 : z ≠ 0 := by simpa using (hSA hzS).2
      have haL : a ∈ ZLattice.stdEuclideanLattice 2 := ha₀.1
      refine Finset.mem_erase.mpr ⟨by simp [hz0], hA_fin.mem_toFinset.mpr ⟨?_, ?_⟩⟩
      · exact (ZLattice.stdEuclideanLattice 2).add_mem haL hz_lat
      · rw [Metric.mem_ball, dist_zero_right]
        exact (norm_add_le a z).trans_lt (by linarith)
    have hS_card : (S.image (a + ·)).card = k - 1 := by
      rw [Finset.card_image_of_injective _ (add_right_injective a), hSc]
    have hne : (openChamberOfCloserSet a (A : Set _)
        ((S.image (a + ·)) : Set _)).Nonempty := by
      refine ⟨a + x, fun p hp ↦ ?_, fun b hb ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_image] at hp
        obtain ⟨z, hzS, rfl⟩ := hp
        simpa [dist_eq_norm, add_sub_add_left_eq_sub, add_sub_cancel_left] using hx.1 z hzS
      · have hbL : b ∈ ZLattice.stdEuclideanLattice 2 := (hA_fin.mem_toFinset.mp hb.1.1).1
        have haL : a ∈ ZLattice.stdEuclideanLattice 2 := ha₀.1
        have hba_lat : b - a ∈ intLattice 2 \ {0} :=
          ⟨(ZLattice.stdEuclideanLattice 2).sub_mem hbL haL, sub_ne_zero.mpr hb.1.2⟩
        have hba_not : b - a ∉ (S : Set (EuclideanSpace ℝ (Fin 2))) := fun hmem ↦
          hb.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b - a, hmem, add_sub_cancel a b⟩))
        have hlt := hx.2 (b - a) ⟨hba_lat, hba_not⟩
        simpa [dist_eq_norm, show a + x - b = x - (b - a) by abel,
          add_sub_cancel_left] using hlt
    exact ⟨haA, hS_er, hS_card, hne⟩
  have hbound := (card_planar_brillouin_chambers_lt (by omega : 4 ≤ A.card) hk
    (by omega : k ≤ A.card - 1) F hF_spec).2
  rw [hF_card] at hbound
  have hmul_lt : A₀.card * chambers.card < A₀.card * (K + 1) := by
    calc A₀.card * chambers.card
        < K * A.card := hbound
      _ < (K + 1) * A₀.card := hKA_lt
      _ = A₀.card * (K + 1) := Nat.mul_comm _ _
  have hlt := Nat.lt_of_mul_lt_mul_left hmul_lt
  have hch_nc : (brillouinChambers k 0 (intLattice 2)).ncard = chambers.card :=
    Set.ncard_eq_toFinset_card _ (finite_brillouinChambers_intLattice 2 k)
  rw [hch_nc]
  omega

/-- **Theorem (#Chambers for 2D Integer Lattice)**:
for every `ε > 0`, the number of chambers in the `k`-th Brillouin zone of `0 ∈ ℤ²` (`k ≥ 2`) is
`Ω(k ^ (1 - ε))` (both with an explicit positive constant and asymptotically) and at most
`6 * k - 6`. -/
theorem chambers_for_2D_integer_lattice {ε : ℝ} (hε : 0 < ε) :
    (∃ c > 0, ∀ k : ℕ, 2 ≤ k →
      c * (k : ℝ) ^ (1 - ε) ≤ ((brillouinChambers k 0 (intLattice 2)).ncard : ℝ)) ∧
    ((fun k : ℕ ↦ (k : ℝ) ^ (1 - ε)) =O[Filter.atTop]
      (fun k : ℕ ↦ ((brillouinChambers k 0 (intLattice 2)).ncard : ℝ))) ∧
    (∀ k : ℕ, 2 ≤ k → (brillouinChambers k 0 (intLattice 2)).ncard ≤ 6 * k - 6) :=
  ⟨exists_pos_rpow_le_card_brillouinChambers_intLattice_two hε,
    isBigO_rpow_card_brillouinChambers_intLattice_two hε,
    fun _ hk ↦ card_brillouinChambers_intLattice_two_le hk⟩

end UpperBound2D

end Papers.arxiv_2204_01077

end
