module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Kh. Galstyan, "About the continuity of
   one operation with convex compacts in finite-dimensional normed spaces", arXiv:2211.03847,
   https://arxiv.org/abs/2211.03847. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2211_03847.MetricProjection
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuity of Thickening Intersection for Convex Compacts

Formalizes Section 3 of A. Kh. Galstyan, "About the continuity of one operation with convex
compacts in finite-dimensional normed spaces" (`arXiv:2211.03847`), proving that for nonempty
convex compact subsets `A` and `B` of a finite-dimensional real normed space `X`, the map
`r ↦ Metric.cthickening r A ∩ B` from `[|A B|, +∞)` into the Hausdorff hyperspace
`TopologicalSpace.NonemptyCompacts X` (and `ConvexBody X`) is continuous.

## Main declarations

* `Papers.arxiv_2211_03847.infDist_eq_of_mem_frontier_cthickening`: for a nonempty set `A` and
  `ε ≥ 0`, every point `p ∈ frontier (Metric.cthickening ε A)` satisfies `Metric.infDist p A = ε`.
* `Papers.arxiv_2211_03847.compactSetDist`: minimal distance `|A B| = min_{a ∈ A} |a B|` between
  two nonempty compact sets `A` and `B`.
* `Papers.arxiv_2211_03847.convex_cthickening`: convexity of `Metric.cthickening r A` for a
  nonempty convex subset `A` of a real normed space.
* `Papers.arxiv_2211_03847.accessibility_thickening`: accessibility lemma showing that the
  half-open segment `(x, p]` between `x ∈ Metric.cthickening r A` and `p ∈ Metric.thickening r A`
  lies inside `Metric.thickening r A` when `A` is convex.
* `Papers.arxiv_2211_03847.thickeningInterCompacts`: the operation
  `r ↦ Metric.cthickening r A ∩ B` valued in `TopologicalSpace.NonemptyCompacts X` for
  `r ≥ compactSetDist A B`.
* `Papers.arxiv_2211_03847.thickeningInterBody`: the same operation valued in `ConvexBody X`.
* `Papers.arxiv_2211_03847.continuousWithinAt_thickeningInterCompacts_Ici`: right-continuity of
  `thickeningInterCompacts A B` at every `r ≥ compactSetDist A B`.
* `Papers.arxiv_2211_03847.continuousWithinAt_thickeningInterCompacts_Iio`: left-continuity of
  `thickeningInterCompacts A B` at every `r > compactSetDist A B`.
* `Papers.arxiv_2211_03847.continuous_thickeningInterCompacts`: continuity of
  `thickeningInterCompacts A B` on `Set.Ici (compactSetDist A B)`.
* `Papers.arxiv_2211_03847.continuous_thickeningInterBody`: continuity of
  `thickeningInterBody A B` on `Set.Ici (compactSetDist A B)`.

## Source correspondence

* Lemma `\ref{bound}` (`____________.tex`, line 197):
  `infDist_eq_of_mem_frontier_cthickening`.
* Minimal set distance `|A B|` (`____________.tex`, line 207): `compactSetDist` and
  `inter_cthickening_nonempty_iff`.
* Accessibility lemma (`____________.tex`, line 233): `accessibility_thickening`.
* Theorem `\ref{cont}` (`____________.tex`, line 209):
  `continuousWithinAt_thickeningInterCompacts_Ici`,
  `continuousWithinAt_thickeningInterCompacts_Iio`, `continuous_thickeningInterCompacts`, and
  `continuous_thickeningInterBody`.
-/

@[expose] public section

namespace Papers.arxiv_2211_03847

open Set Metric TopologicalSpace Filter
open scoped Topology

section FrontierAndCompactDist

variable {X : Type*} [PseudoMetricSpace X]

/-- For a nonempty subset `A` of a pseudo-metric space `X` and `ε ≥ 0`, every point `p` in the
frontier `frontier (Metric.cthickening ε A)` satisfies `Metric.infDist p A = ε`. -/
theorem infDist_eq_of_mem_frontier_cthickening {A : Set X} (hA : A.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    {p : X} (hp : p ∈ frontier (Metric.cthickening ε A)) :
    Metric.infDist p A = ε := by
  have hp_mem : p ∈ Metric.cthickening ε A := by
    have hcl : p ∈ closure (Metric.cthickening ε A) := hp.1
    rwa [Metric.isClosed_cthickening.closure_eq] at hcl
  have hle : Metric.infDist p A ≤ ε :=
    (mem_cthickening_iff_infDist_le hA hε).1 hp_mem
  have hp_cl_compl : p ∈ closure (Metric.cthickening ε A)ᶜ := by
    rw [closure_compl]
    exact hp.2
  have hsub : (Metric.cthickening ε A)ᶜ ⊆ {x : X | ε ≤ Metric.infDist x A} := by
    intro x hx
    rw [mem_compl_iff, mem_cthickening_iff_infDist_le hA hε, not_le] at hx
    exact hx.le
  have hclosed : IsClosed {x : X | ε ≤ Metric.infDist x A} :=
    isClosed_Ici.preimage (Metric.continuous_infDist_pt A)
  have hge : ε ≤ Metric.infDist p A :=
    hclosed.closure_subset_iff.2 hsub hp_cl_compl
  exact le_antisymm hle hge

/-- Minimal distance `|A B| = min_{a ∈ A} |a B|` between two nonempty compact subsets `A` and `B`
of a pseudo-metric space `X`. -/
noncomputable def compactSetDist (A B : NonemptyCompacts X) : ℝ :=
  sInf ((fun a : X ↦ Metric.infDist a (B : Set X)) '' (A : Set X))

/-- Definitional unfolding of `compactSetDist`. -/
theorem compactSetDist_def (A B : NonemptyCompacts X) :
    compactSetDist A B = sInf ((fun a : X ↦ Metric.infDist a (B : Set X)) '' (A : Set X)) :=
  rfl

/-- The minimal distance `compactSetDist A B` between nonempty compact sets is nonnegative. -/
theorem compactSetDist_nonneg (A B : NonemptyCompacts X) :
    0 ≤ compactSetDist A B := by
  rw [compactSetDist_def]
  refine le_csInf (A.nonempty.image _) ?_
  rintro _ ⟨a, -, rfl⟩
  exact Metric.infDist_nonneg

/-- For nonempty compact sets `A` and `B`, `compactSetDist A B` is attained by a pair of points
`a ∈ A` and `b ∈ B`. -/
theorem exists_mem_compactSetDist_eq (A B : NonemptyCompacts X) :
    ∃ a ∈ (A : Set X), ∃ b ∈ (B : Set X), dist a b = compactSetDist A B := by
  obtain ⟨a, haA, ha_min⟩ :=
    A.isCompact.exists_isMinOn A.nonempty (Metric.continuous_infDist_pt (B : Set X)).continuousOn
  have h_eq : compactSetDist A B = Metric.infDist a (B : Set X) := by
    rw [compactSetDist_def]
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨a, haA, rfl⟩) (le_csInf (A.nonempty.image _) ?_)
    · rintro _ ⟨x, -, rfl⟩
      exact Metric.infDist_nonneg
    · rintro _ ⟨x, hxA, rfl⟩
      exact ha_min hxA
  obtain ⟨b, hbB, hb_dist⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a
  exact ⟨a, haA, b, hbB, hb_dist.symm.trans h_eq.symm⟩

/-- For any `a ∈ A` and `b ∈ B`, `compactSetDist A B ≤ dist a b`. -/
theorem compactSetDist_le_dist_of_mem {A B : NonemptyCompacts X} {a b : X}
    (ha : a ∈ (A : Set X)) (hb : b ∈ (B : Set X)) :
    compactSetDist A B ≤ dist a b := by
  rw [compactSetDist_def]
  have hbdd : BddBelow ((fun x : X ↦ Metric.infDist x (B : Set X)) '' (A : Set X)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, rfl⟩
    exact Metric.infDist_nonneg
  exact (csInf_le hbdd ⟨a, ha, rfl⟩).trans (Metric.infDist_le_dist_of_mem hb)

/-- Symmetry of `compactSetDist` for nonempty compact sets. -/
theorem compactSetDist_symm (A B : NonemptyCompacts X) :
    compactSetDist A B = compactSetDist B A := by
  refine le_antisymm ?_ ?_
  · obtain ⟨b, hbB, a, haA, hdist⟩ := exists_mem_compactSetDist_eq B A
    rw [← hdist, dist_comm]
    exact compactSetDist_le_dist_of_mem haA hbB
  · obtain ⟨a, haA, b, hbB, hdist⟩ := exists_mem_compactSetDist_eq A B
    rw [← hdist, dist_comm]
    exact compactSetDist_le_dist_of_mem hbB haA

/-- For nonempty compact sets `A` and `B` and `0 ≤ r`, the intersection
`Metric.cthickening r A ∩ B` is nonempty if and only if `compactSetDist A B ≤ r`. -/
theorem inter_cthickening_nonempty_iff (A B : NonemptyCompacts X) {r : ℝ} (hr : 0 ≤ r) :
    (Metric.cthickening r (A : Set X) ∩ (B : Set X)).Nonempty ↔ compactSetDist A B ≤ r := by
  constructor
  · rintro ⟨b, hbA, hbB⟩
    have hinf : Metric.infDist b (A : Set X) ≤ r :=
      (mem_cthickening_iff_infDist_le A.nonempty hr).1 hbA
    obtain ⟨a, haA, hdist⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty b
    calc
      compactSetDist A B ≤ dist a b := compactSetDist_le_dist_of_mem haA hbB
      _ = dist b a := dist_comm a b
      _ = Metric.infDist b (A : Set X) := hdist.symm
      _ ≤ r := hinf
  · intro hle
    obtain ⟨a, haA, b, hbB, hdist⟩ := exists_mem_compactSetDist_eq A B
    refine ⟨b, (mem_cthickening_iff_infDist_le A.nonempty hr).2 ?_, hbB⟩
    calc
      Metric.infDist b (A : Set X) ≤ dist b a := Metric.infDist_le_dist_of_mem haA
      _ = dist a b := dist_comm b a
      _ = compactSetDist A B := hdist
      _ ≤ r := hle

end FrontierAndCompactDist

section ConvexThickenings

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a real normed space `X`, the closed `r`-thickening `Metric.cthickening r A` of a nonempty
convex set `A` is convex. -/
theorem convex_cthickening {A : Set X} (hA : Convex ℝ A) (hAne : A.Nonempty) (r : ℝ) :
    Convex ℝ (Metric.cthickening r A) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.cthickening_of_nonpos hr.le]
    exact hA.closure
  · intro x hx y hy a b ha hb hab
    rw [mem_cthickening_iff_infDist_le hAne hr] at hx hy ⊢
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨a₁, ha₁, hxa₁⟩ :=
      (Metric.infDist_lt_iff hAne).1 (hx.trans_lt (lt_add_of_pos_right r (half_pos hη)))
    obtain ⟨a₂, ha₂, hya₂⟩ :=
      (Metric.infDist_lt_iff hAne).1 (hy.trans_lt (lt_add_of_pos_right r (half_pos hη)))
    have hmem : a • a₁ + b • a₂ ∈ A := hA ha₁ ha₂ ha hb hab
    have hsub : (a • x + b • y) - (a • a₁ + b • a₂) = a • (x - a₁) + b • (y - a₂) := by
      simp only [smul_sub]
      abel
    calc
      Metric.infDist (a • x + b • y) A
          ≤ dist (a • x + b • y) (a • a₁ + b • a₂) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖a • (x - a₁) + b • (y - a₂)‖ := by rw [dist_eq_norm, hsub]
      _ ≤ ‖a • (x - a₁)‖ + ‖b • (y - a₂)‖ := norm_add_le _ _
      _ = a * dist x a₁ + b * dist y a₂ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          dist_eq_norm, dist_eq_norm]
      _ ≤ a * (r + η / 2) + b * (r + η / 2) := by gcongr
      _ = (a + b) * (r + η / 2) := by ring
      _ = r + η / 2 := by rw [hab, one_mul]
      _ ≤ r + η := by linarith

/-- Accessibility lemma for open thickenings of convex sets: if `A` is nonempty and convex,
`x ∈ Metric.cthickening r A`, `p ∈ Metric.thickening r A`, and `t ∈ Set.Ioc (0 : ℝ) 1`, then
`(1 - t) • x + t • p ∈ Metric.thickening r A`. -/
theorem accessibility_thickening {A : Set X} (hA : Convex ℝ A) (hAne : A.Nonempty)
    {r : ℝ} {x p : X} (hx : x ∈ Metric.cthickening r A) (hp : p ∈ Metric.thickening r A)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (1 - t) • x + t • p ∈ Metric.thickening r A := by
  rw [Metric.mem_thickening_iff_infDist_lt hAne] at hp ⊢
  have hr_pos : 0 < r := Metric.infDist_nonneg.trans_lt hp
  have hx_le : Metric.infDist x A ≤ r := (mem_cthickening_iff_infDist_le hAne hr_pos.le).1 hx
  set η : ℝ := (r - Metric.infDist p A) / 2
  have hη_pos : 0 < η := half_pos (sub_pos.mpr hp)
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ 1 := ht.2
  obtain ⟨a₂, ha₂, hpa₂⟩ :=
    (Metric.infDist_lt_iff hAne).1 (show Metric.infDist p A < r - η by dsimp only [η]; linarith)
  obtain ⟨a₁, ha₁, hxa₁⟩ :=
    (Metric.infDist_lt_iff hAne).1 (hx_le.trans_lt (lt_add_of_pos_right r (mul_pos ht_pos hη_pos)))
  have hmem : (1 - t) • a₁ + t • a₂ ∈ A :=
    hA ha₁ ha₂ (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
  have hsub : ((1 - t) • x + t • p) - ((1 - t) • a₁ + t • a₂) =
      (1 - t) • (x - a₁) + t • (p - a₂) := by
    simp only [smul_sub]
    abel
  calc
    Metric.infDist ((1 - t) • x + t • p) A
        ≤ dist ((1 - t) • x + t • p) ((1 - t) • a₁ + t • a₂) :=
          Metric.infDist_le_dist_of_mem hmem
    _ = ‖(1 - t) • (x - a₁) + t • (p - a₂)‖ := by rw [dist_eq_norm, hsub]
    _ ≤ ‖(1 - t) • (x - a₁)‖ + ‖t • (p - a₂)‖ := norm_add_le _ _
    _ = (1 - t) * dist x a₁ + t * dist p a₂ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_le),
        Real.norm_of_nonneg ht_pos.le, dist_eq_norm, dist_eq_norm]
    _ ≤ (1 - t) * (r + t * η) + t * (r - η) := by gcongr
    _ = r - t ^ 2 * η := by ring
    _ < r := by nlinarith [sq_pos_of_pos ht_pos]

/-- Embeds a `ConvexBody V` into `TopologicalSpace.NonemptyCompacts V`. -/
def convexBodyToNonemptyCompacts {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (K : ConvexBody V) : NonemptyCompacts V :=
  ⟨⟨(K : Set V), K.isCompact⟩, K.nonempty⟩

/-- Coercion of `convexBodyToNonemptyCompacts K` to `Set V`. -/
@[simp]
theorem coe_convexBodyToNonemptyCompacts {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] (K : ConvexBody V) :
    (convexBodyToNonemptyCompacts K : Set V) = K :=
  rfl

/-- Given nonempty convex compact sets `A` and `B` in a real normed space `X` and
`r ≥ compactSetDist A B`, constructs `Metric.cthickening r A ∩ B` as a `ConvexBody X`. -/
noncomputable def thickeningInterBody (A B : ConvexBody X)
    (r : Set.Ici (compactSetDist (convexBodyToNonemptyCompacts A)
      (convexBodyToNonemptyCompacts B))) : ConvexBody X where
  carrier := Metric.cthickening (r : ℝ) (A : Set X) ∩ (B : Set X)
  convex' := (convex_cthickening A.convex A.nonempty r).inter B.convex
  isCompact' := B.isCompact.inter_left Metric.isClosed_cthickening
  nonempty' :=
    (inter_cthickening_nonempty_iff (convexBodyToNonemptyCompacts A)
      (convexBodyToNonemptyCompacts B)
      ((compactSetDist_nonneg (convexBodyToNonemptyCompacts A)
        (convexBodyToNonemptyCompacts B)).trans r.2)).2 r.2

/-- Coercion of `thickeningInterBody A B r` to `Set X`. -/
@[simp]
theorem coe_thickeningInterBody (A B : ConvexBody X)
    (r : Set.Ici (compactSetDist (convexBodyToNonemptyCompacts A)
      (convexBodyToNonemptyCompacts B))) :
    (thickeningInterBody A B r : Set X) = Metric.cthickening (r : ℝ) (A : Set X) ∩ (B : Set X) :=
  rfl

/-- Given nonempty convex compact sets `A` and `B` in a real normed space `X` and
`r ≥ compactSetDist A B`, constructs `Metric.cthickening r A ∩ B` in the Hausdorff hyperspace
`TopologicalSpace.NonemptyCompacts X`. -/
noncomputable def thickeningInterCompacts (A B : ConvexBody X)
    (r : Set.Ici (compactSetDist (convexBodyToNonemptyCompacts A)
      (convexBodyToNonemptyCompacts B))) : NonemptyCompacts X :=
  convexBodyToNonemptyCompacts (thickeningInterBody A B r)

/-- Coercion of `thickeningInterCompacts A B r` to `Set X`. -/
@[simp]
theorem coe_thickeningInterCompacts (A B : ConvexBody X)
    (r : Set.Ici (compactSetDist (convexBodyToNonemptyCompacts A)
      (convexBodyToNonemptyCompacts B))) :
    (thickeningInterCompacts A B r : Set X) =
      Metric.cthickening (r : ℝ) (A : Set X) ∩ (B : Set X) :=
  rfl

end ConvexThickenings

section Continuity

private lemma isPreconnected_inter_frontier_nonempty {Y : Type*} [TopologicalSpace Y]
    {S E : Set Y} (hS : IsPreconnected S) {y x : Y} (hy : y ∈ S ∩ E) (hx : x ∈ S \ E) :
    (S ∩ frontier E).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty] at h_empty
  have hcov : S ⊆ interior E ∪ (closure E)ᶜ := by
    intro z hz
    by_cases hcl : z ∈ closure E
    · left
      by_contra hint
      have hfr : z ∈ S ∩ frontier E := ⟨hz, hcl, hint⟩
      rw [h_empty] at hfr
      exact hfr
    · right
      exact hcl
  have hy_int : y ∈ S ∩ interior E := by
    refine ⟨hy.1, ?_⟩
    rcases hcov hy.1 with hint | hcompl
    · exact hint
    · exact False.elim (hcompl (subset_closure hy.2))
  have hx_compl : x ∈ S ∩ (closure E)ᶜ := by
    refine ⟨hx.1, ?_⟩
    rcases hcov hx.1 with hint | hcompl
    · exact False.elim (hx.2 (interior_subset hint))
    · exact hcompl
  have hdisj : Disjoint (interior E) (closure E)ᶜ :=
    disjoint_compl_right.mono_left interior_subset_closure
  have hinter : (S ∩ (interior E ∩ (closure E)ᶜ)).Nonempty :=
    hS (interior E) (closure E)ᶜ isOpen_interior (isClosed_closure (s := E)).isOpen_compl
      hcov ⟨y, hy_int⟩ ⟨x, hx_compl⟩
  rcases hinter with ⟨z, -, hz1, hz2⟩
  exact hdisj.le_bot ⟨hz1, hz2⟩

private lemma isPreconnected_subset_of_disjoint_frontier {Y : Type*} [TopologicalSpace Y]
    {S E : Set Y} (hS : IsPreconnected S) (hne : (S ∩ E).Nonempty)
    (hdisj : S ∩ frontier E = ∅) :
    S ⊆ E := by
  intro x hx
  by_contra hxE
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hz⟩ := isPreconnected_inter_frontier_nonempty hS hy ⟨hx, hxE⟩
  rw [hdisj] at hz
  exact hz

private lemma ray_exit_frontier_cthickening {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (hA_conv : Convex ℝ A) (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    {r : ℝ} (hr : 0 < r) {w y : X} (hw_thick : w ∈ Metric.thickening r A)
    (hy_proj : y ∈ metricProjection A w) (hw_ne_y : w ≠ y) :
    ∃ z ∈ frontier (Metric.cthickening r A),
      y ∈ metricProjection A z ∧ dist z y = dist z w + dist w y := by
  obtain ⟨hyA, hy_dist⟩ := mem_metricProjection_iff.1 hy_proj
  have hwy_pos : 0 < dist w y := dist_pos.mpr hw_ne_y
  have hw_lt : Metric.infDist w A < r := (Metric.mem_thickening_iff_infDist_lt hA_ne).1 hw_thick
  let γ : ℝ → X := fun s ↦ (1 - s) • y + s • w
  have hγ_cont : Continuous γ := by fun_prop
  have hinf_cont : Continuous fun s : ℝ ↦ Metric.infDist (γ s) A :=
    (Metric.continuous_infDist_pt A).comp hγ_cont
  have hγ1 : γ 1 = w := by simp [γ]
  obtain ⟨C, hC_pos, hC_bdd⟩ := hA_comp.isBounded.exists_pos_norm_le
  set S : ℝ := (r + C + ‖y‖ + 1) / dist w y + 2
  have hS_gt_one : 1 < S := by
    have : 0 < (r + C + ‖y‖ + 1) / dist w y := by positivity
    linarith
  have hγS_sub : γ S - y = S • (w - y) := by
    simp only [γ, sub_smul, one_smul, smul_sub]
    abel
  have hγS_gt : r < Metric.infDist (γ S) A := by
    rw [lt_iff_not_ge]
    intro hle
    obtain ⟨a, haA, hdist_a⟩ := hA_comp.exists_infDist_eq_dist hA_ne (γ S)
    have h1 : dist (γ S) a ≤ r := hdist_a.symm.trans_le hle
    have h2 : dist (γ S) y ≤ dist (γ S) a + dist a y := dist_triangle _ _ _
    have h3 : dist a y ≤ C + ‖y‖ := by
      calc
        dist a y = ‖a - y‖ := dist_eq_norm a y
        _ ≤ ‖a‖ + ‖y‖ := norm_sub_le a y
        _ ≤ C + ‖y‖ := add_le_add_left (hC_bdd a haA) ‖y‖
    have h4 : dist (γ S) y = S * dist w y := by
      rw [dist_eq_norm, hγS_sub, norm_smul, Real.norm_of_nonneg (zero_lt_one.trans hS_gt_one).le,
        dist_eq_norm]
    have h5 : r + C + ‖y‖ + 1 < S * dist w y := by
      have : r + C + ‖y‖ + 1 = ((r + C + ‖y‖ + 1) / dist w y) * dist w y :=
        (div_mul_cancel₀ _ hwy_pos.ne').symm
      nlinarith
    linarith
  have hivt : r ∈ Set.Icc (Metric.infDist (γ 1) A) (Metric.infDist (γ S) A) := by
    rw [hγ1]
    exact ⟨hw_lt.le, hγS_gt.le⟩
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ :=
    intermediate_value_Icc hS_gt_one.le hinf_cont.continuousOn hivt
  have hs₀_gt_one : 1 < s₀ := by
    refine lt_of_le_of_ne hs₀_mem.1 ?_
    intro h1
    dsimp only at hs₀_eq
    rw [← h1, hγ1] at hs₀_eq
    linarith
  set z : X := γ s₀
  have hz_proj : y ∈ metricProjection A z :=
    mem_metricProjection_ray hA_conv hy_proj (zero_lt_one.trans hs₀_gt_one).le
  have hz_mem_cthick : z ∈ Metric.cthickening r A :=
    (mem_cthickening_iff_infDist_le hA_ne hr.le).2 hs₀_eq.le
  have hz_cl_compl : z ∈ closure (Metric.cthickening r A)ᶜ := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ γ (s₀ + 1 / ((n : ℝ) + 1)), ?_, ?_⟩
    · intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hs_gt : s₀ < s₀ + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right s₀ (one_div_pos.mpr hn_pos)
      have hs_nonneg : 0 ≤ s₀ + 1 / ((n : ℝ) + 1) := by linarith
      have hproj_n := mem_metricProjection_ray hA_conv hy_proj hs_nonneg
      obtain ⟨-, hdist_n⟩ := mem_metricProjection_iff.1 hproj_n
      have hsub_n : γ (s₀ + 1 / ((n : ℝ) + 1)) - y = (s₀ + 1 / ((n : ℝ) + 1)) • (w - y) := by
        simp only [γ, sub_smul, one_smul, smul_sub]
        abel
      have hsub_z : z - y = s₀ • (w - y) := by
        simp only [z, γ, sub_smul, one_smul, smul_sub]
        abel
      have hzy_eq : dist z y = r := by
        obtain ⟨-, hz_d⟩ := mem_metricProjection_iff.1 hz_proj
        exact hz_d.trans hs₀_eq
      have hzy_scale : dist z y = s₀ * dist w y := by
        rw [dist_eq_norm, hsub_z, norm_smul, Real.norm_of_nonneg (zero_lt_one.trans hs₀_gt_one).le,
          dist_eq_norm]
      have hn_scale : dist (γ (s₀ + 1 / ((n : ℝ) + 1))) y =
          (s₀ + 1 / ((n : ℝ) + 1)) * dist w y := by
        rw [dist_eq_norm, hsub_n, norm_smul, Real.norm_of_nonneg hs_nonneg, dist_eq_norm]
      rw [mem_compl_iff, mem_cthickening_iff_infDist_le hA_ne hr.le, not_le, ← hdist_n, hn_scale]
      nlinarith
    · have ht : Tendsto (fun n : ℕ ↦ s₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (s₀ + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at ht
      exact hγ_cont.continuousAt.tendsto.comp ht
  have hz_fr : z ∈ frontier (Metric.cthickening r A) := by
    refine ⟨subset_closure hz_mem_cthick, ?_⟩
    rwa [← mem_compl_iff, ← closure_compl]
  have hz_sub_y : z - y = s₀ • (w - y) := by
    simp only [z, γ, sub_smul, one_smul, smul_sub]
    abel
  have hz_sub_w : z - w = (s₀ - 1) • (w - y) := by
    simp only [z, γ, sub_smul, one_smul, smul_sub]
    abel
  have hcol : dist z y = dist z w + dist w y := by
    rw [dist_eq_norm, hz_sub_y, norm_smul, Real.norm_of_nonneg (zero_lt_one.trans hs₀_gt_one).le,
      dist_eq_norm, hz_sub_w, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs₀_gt_one.le),
      dist_eq_norm]
    ring
  exact ⟨z, hz_fr, hz_proj, hcol⟩

private lemma exists_frontier_cthickening_of_nontrivial {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    {A : Set X} (hA_comp : IsCompact A) (hA_ne : A.Nonempty) (r : ℝ) :
    (frontier (Metric.cthickening r A)).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hA_ne
  have ha₀_mem : a₀ ∈ Metric.cthickening r A := Metric.self_subset_cthickening A ha₀
  have h_unbdd : ¬ Bornology.IsBounded ((Metric.cthickening r A)ᶜ) := by
    intro hb
    have huniv : Bornology.IsBounded (univ : Set X) := by
      rw [← union_compl_self (Metric.cthickening r A)]
      exact hA_comp.isBounded.cthickening.union hb
    exact NormedSpace.unbounded_univ ℝ X huniv
  have hcompl_ne : (Metric.cthickening r A)ᶜ.Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty] at h_unbdd
    exact h_unbdd Bornology.isBounded_empty
  obtain ⟨u, hu⟩ := hcompl_ne
  obtain ⟨z, -, hz⟩ :=
    isPreconnected_inter_frontier_nonempty (PreconnectedSpace.isPreconnected_univ (α := X))
      ⟨trivial, ha₀_mem⟩ ⟨trivial, hu⟩
  exact ⟨z, hz⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Right-continuity of `thickeningInterCompacts A B`: at every `r ≥ compactSetDist A B`,
`thickeningInterCompacts A B` is continuous within `Set.Ici r`. -/
theorem continuousWithinAt_thickeningInterCompacts_Ici (A B : ConvexBody X)
    (r : Set.Ici (compactSetDist (convexBodyToNonemptyCompacts A)
      (convexBodyToNonemptyCompacts B))) :
    ContinuousWithinAt (thickeningInterCompacts A B) (Set.Ici r) r := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hr_nonneg : 0 ≤ (r : ℝ) :=
    (compactSetDist_nonneg (convexBodyToNonemptyCompacts A)
      (convexBodyToNonemptyCompacts B)).trans r.2
  have hM_ne : (Metric.cthickening (r : ℝ) (A : Set X) ∩ (B : Set X)).Nonempty :=
    (thickeningInterBody A B r).nonempty
  have hM_comp : IsCompact (Metric.cthickening (r : ℝ) (A : Set X) ∩ (B : Set X)) :=
    (thickeningInterBody A B r).isCompact
  set M : Set X := Metric.cthickening (r : ℝ) (A : Set X) ∩ (B : Set X)
  set η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  set K : Set X := (B : Set X) ∩ frontier (Metric.cthickening η M)
  by_cases hK : K.Nonempty
  · have hK_comp : IsCompact K := B.isCompact.inter_right isClosed_frontier
    have hAr_comp : IsCompact (Metric.cthickening (r : ℝ) (A : Set X)) :=
      A.isCompact.cthickening
    have hAr_ne : (Metric.cthickening (r : ℝ) (A : Set X)).Nonempty :=
      A.nonempty.mono (Metric.self_subset_cthickening (A : Set X))
    let KC : NonemptyCompacts X := ⟨⟨K, hK_comp⟩, hK⟩
    let AC : NonemptyCompacts X := ⟨⟨Metric.cthickening (r : ℝ) (A : Set X), hAr_comp⟩, hAr_ne⟩
    let δ : ℝ := compactSetDist KC AC
    have hδ_pos : 0 < δ := by
      refine lt_of_le_of_ne (compactSetDist_nonneg KC AC) (Ne.symm ?_)
      intro hδ0
      obtain ⟨x, hxK, u, huAr, hxu⟩ := exists_mem_compactSetDist_eq KC AC
      change dist x u = δ at hxu
      rw [hδ0, dist_eq_zero] at hxu
      subst hxu
      have hxM : x ∈ M := ⟨huAr, hxK.1⟩
      have hinf0 : Metric.infDist x M = 0 := Metric.infDist_zero_of_mem_closure (subset_closure hxM)
      have hinfη : Metric.infDist x M = η :=
        infDist_eq_of_mem_frontier_cthickening hM_ne hη.le hxK.2
      linarith
    refine ⟨δ, hδ_pos, ?_⟩
    intro r' hr'_ge hdist_r
    have hr_le_r' : (r : ℝ) ≤ (r' : ℝ) := hr'_ge
    have hr'_sub : (r' : ℝ) - (r : ℝ) < δ := by
      have h1 : dist r' r < δ := hdist_r
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_le_r')] at h1
      exact h1
    set M' : Set X := Metric.cthickening (r' : ℝ) (A : Set X) ∩ (B : Set X)
    have hM_sub_M' : M ⊆ M' :=
      inter_subset_inter_left (B : Set X) (Metric.cthickening_mono hr_le_r' (A : Set X))
    have hM'_conv : Convex ℝ M' := (thickeningInterBody A B r').convex
    have hM'_sub : M' ⊆ Metric.cthickening η M := by
      intro x hxM'
      by_contra hx_not
      obtain ⟨y, hy_proj⟩ := IsCompact.metricProjection_nonempty hM_comp hM_ne x
      obtain ⟨hyM, -⟩ := mem_metricProjection_iff.1 hy_proj
      have hy_mem : y ∈ M' ∩ Metric.cthickening η M :=
        ⟨hM_sub_M' hyM, Metric.self_subset_cthickening M hyM⟩
      obtain ⟨z, hzM', hz_fr⟩ :=
        isPreconnected_inter_frontier_nonempty hM'_conv.isPreconnected hy_mem ⟨hxM', hx_not⟩
      have hzK : z ∈ K := ⟨hzM'.2, hz_fr⟩
      have hz_infA : Metric.infDist z (A : Set X) ≤ (r' : ℝ) :=
        (mem_cthickening_iff_infDist_le A.nonempty (hr_nonneg.trans hr_le_r')).1 hzM'.1
      obtain ⟨a, haA, hza⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty z
      have hza_le : dist z a ≤ (r' : ℝ) := hza.symm.trans_le hz_infA
      rcases eq_or_lt_of_le (hr_nonneg.trans hr_le_r') with hr'_zero | hr'_pos
      · have hr_zero : (r : ℝ) = 0 := le_antisymm (hr_le_r'.trans hr'_zero.symm.le) hr_nonneg
        have haAr : a ∈ Metric.cthickening (r : ℝ) (A : Set X) :=
          Metric.self_subset_cthickening (A : Set X) haA
        have hδ_le : δ ≤ dist z a := compactSetDist_le_dist_of_mem (A := KC) (B := AC) hzK haAr
        linarith
      · set α : ℝ := (r : ℝ) / (r' : ℝ)
        have hα_nonneg : 0 ≤ α := div_nonneg hr_nonneg hr'_pos.le
        have hα_le_one : α ≤ 1 := (div_le_one hr'_pos).2 hr_le_r'
        set u : X := (1 - α) • a + α • z
        have hu_sub_a : u - a = α • (z - a) := by
          simp only [u, sub_smul, one_smul, smul_sub]
          abel
        have hua_le : dist u a ≤ (r : ℝ) := by
          rw [dist_eq_norm, hu_sub_a, norm_smul, Real.norm_of_nonneg hα_nonneg, ← dist_eq_norm]
          calc
            α * dist z a ≤ α * (r' : ℝ) := mul_le_mul_of_nonneg_left hza_le hα_nonneg
            _ = (r : ℝ) := div_mul_cancel₀ _ hr'_pos.ne'
        have huAr : u ∈ Metric.cthickening (r : ℝ) (A : Set X) :=
          (mem_cthickening_iff_infDist_le A.nonempty hr_nonneg).2
            ((Metric.infDist_le_dist_of_mem haA).trans hua_le)
        have hz_sub_u : z - u = (1 - α) • (z - a) := by
          simp only [u, sub_smul, one_smul, smul_sub]
          abel
        have hzu_le : dist z u ≤ (r' : ℝ) - (r : ℝ) := by
          rw [dist_eq_norm, hz_sub_u, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr hα_le_one), ← dist_eq_norm]
          calc
            (1 - α) * dist z a ≤ (1 - α) * (r' : ℝ) :=
              mul_le_mul_of_nonneg_left hza_le (sub_nonneg.mpr hα_le_one)
            _ = (r' : ℝ) - α * (r' : ℝ) := by ring
            _ = (r' : ℝ) - (r : ℝ) := by rw [div_mul_cancel₀ _ hr'_pos.ne']
        have hδ_le : δ ≤ dist z u := compactSetDist_le_dist_of_mem (A := KC) (B := AC) hzK huAr
        linarith
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_thickeningInterCompacts,
      coe_thickeningInterCompacts]
    have hhd : Metric.hausdorffDist M' M ≤ η := by
      refine Metric.hausdorffDist_le_of_infDist hη.le ?_ ?_
      · intro x hx
        exact (mem_cthickening_iff_infDist_le hM_ne hη.le).1 (hM'_sub hx)
      · intro x hx
        exact (mem_cthickening_iff_infDist_le (thickeningInterBody A B r').nonempty hη.le).1
          (Metric.self_subset_cthickening M' (hM_sub_M' hx))
    exact hhd.trans_lt (half_lt_self hε)
  · rw [not_nonempty_iff_eq_empty] at hK
    have hB_sub : (B : Set X) ⊆ Metric.cthickening η M :=
      isPreconnected_subset_of_disjoint_frontier B.convex.isPreconnected
        ⟨hM_ne.some, hM_ne.some_mem.2, Metric.self_subset_cthickening M hM_ne.some_mem⟩ hK
    refine ⟨1, zero_lt_one, ?_⟩
    intro r' hr'_ge _
    have hr_le_r' : (r : ℝ) ≤ (r' : ℝ) := hr'_ge
    set M' : Set X := Metric.cthickening (r' : ℝ) (A : Set X) ∩ (B : Set X)
    have hM_sub_M' : M ⊆ M' :=
      inter_subset_inter_left (B : Set X) (Metric.cthickening_mono hr_le_r' (A : Set X))
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_thickeningInterCompacts,
      coe_thickeningInterCompacts]
    have hhd : Metric.hausdorffDist M' M ≤ η := by
      refine Metric.hausdorffDist_le_of_infDist hη.le ?_ ?_
      · intro x hx
        exact (mem_cthickening_iff_infDist_le hM_ne hη.le).1 (hB_sub hx.2)
      · intro x hx
        exact (mem_cthickening_iff_infDist_le (thickeningInterBody A B r').nonempty hη.le).1
          (Metric.self_subset_cthickening M' (hM_sub_M' hx))
    exact hhd.trans_lt (half_lt_self hε)

/-- Left-continuity of `thickeningInterCompacts A B`: at every `r > compactSetDist A B`,
`thickeningInterCompacts A B` is continuous within `Set.Iio r`. -/
theorem continuousWithinAt_thickeningInterCompacts_Iio (A B : ConvexBody X)
    (r : Set.Ici (compactSetDist (convexBodyToNonemptyCompacts A)
      (convexBodyToNonemptyCompacts B)))
    (hr_gt : compactSetDist (convexBodyToNonemptyCompacts A) (convexBodyToNonemptyCompacts B) < r) :
    ContinuousWithinAt (thickeningInterCompacts A B) (Set.Iio r) r := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hX : Nontrivial X
  · have hr_pos : 0 < (r : ℝ) :=
      (compactSetDist_nonneg (convexBodyToNonemptyCompacts A)
        (convexBodyToNonemptyCompacts B)).trans_lt hr_gt
    obtain ⟨a₀, ha₀A, p, hpB, hp_dist⟩ :=
      exists_mem_compactSetDist_eq (convexBodyToNonemptyCompacts A) (convexBodyToNonemptyCompacts B)
    have ha₀A' : a₀ ∈ (A : Set X) := coe_convexBodyToNonemptyCompacts A ▸ ha₀A
    have hpB' : p ∈ (B : Set X) := coe_convexBodyToNonemptyCompacts B ▸ hpB
    have hp_thick : p ∈ Metric.thickening (r : ℝ) (A : Set X) := by
      rw [Metric.mem_thickening_iff_infDist_lt A.nonempty]
      calc
        Metric.infDist p (A : Set X) ≤ dist p a₀ := Metric.infDist_le_dist_of_mem ha₀A'
        _ = dist a₀ p := dist_comm p a₀
        _ = compactSetDist (convexBodyToNonemptyCompacts A) (convexBodyToNonemptyCompacts B) :=
          hp_dist
        _ < r := hr_gt
    have hM_ne : (Metric.cthickening (r : ℝ) (A : Set X) ∩ (B : Set X)).Nonempty :=
      (thickeningInterBody A B r).nonempty
    have hM_comp : IsCompact (Metric.cthickening (r : ℝ) (A : Set X) ∩ (B : Set X)) :=
      (thickeningInterBody A B r).isCompact
    set M : Set X := Metric.cthickening (r : ℝ) (A : Set X) ∩ (B : Set X)
    obtain ⟨C, hC_pos, hC_bdd⟩ := hM_comp.isBounded.exists_pos_norm_le
    set L : ℝ := C + ‖p‖ + 1
    have hL_pos : 0 < L := by positivity
    set η : ℝ := ε / 2
    have hη : 0 < η := half_pos hε
    set t : ℝ := min (1 / 2) (η / L)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hη hL_pos)
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let g : X → X := fun x ↦ (1 - t) • x + t • p
    have hg_cont : Continuous g := by fun_prop
    have hg_dist : ∀ x ∈ M, dist x (g x) ≤ η := by
      intro x hxM
      have hsub : x - g x = t • (x - p) := by
        simp only [g, sub_smul, one_smul, smul_sub]
        abel
      have hxp : dist x p ≤ L := by
        calc
          dist x p = ‖x - p‖ := dist_eq_norm x p
          _ ≤ ‖x‖ + ‖p‖ := norm_sub_le x p
          _ ≤ C + ‖p‖ := add_le_add_left (hC_bdd x hxM) ‖p‖
          _ ≤ L := by simp [L]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
      calc
        t * dist x p ≤ t * L := mul_le_mul_of_nonneg_left hxp ht_pos.le
        _ ≤ (η / L) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL_pos.le
        _ = η := div_mul_cancel₀ _ hL_pos.ne'
    have hgM_ne : (g '' M).Nonempty := hM_ne.image g
    have hgM_comp : IsCompact (g '' M) := hM_comp.image hg_cont
    have hfr_ne : (frontier (Metric.cthickening (r : ℝ) (A : Set X))).Nonempty :=
      exists_frontier_cthickening_of_nontrivial A.isCompact A.nonempty (r : ℝ)
    have hfr_comp : IsCompact (frontier (Metric.cthickening (r : ℝ) (A : Set X))) :=
      A.isCompact.cthickening.of_isClosed_subset isClosed_frontier
        (frontier_subset_closure.trans Metric.isClosed_cthickening.closure_eq.subset)
    let GM : NonemptyCompacts X := ⟨⟨g '' M, hgM_comp⟩, hgM_ne⟩
    let FR : NonemptyCompacts X := ⟨⟨frontier (Metric.cthickening (r : ℝ) (A : Set X)),
      hfr_comp⟩, hfr_ne⟩
    let δ : ℝ := compactSetDist GM FR
    have hδ_pos : 0 < δ := by
      refine lt_of_le_of_ne (compactSetDist_nonneg GM FR) (Ne.symm ?_)
      intro hδ0
      obtain ⟨w, hwGM, z, hzFR, hwz⟩ := exists_mem_compactSetDist_eq GM FR
      change dist w z = δ at hwz
      rw [hδ0, dist_eq_zero] at hwz
      subst hwz
      obtain ⟨x, hxM, rfl⟩ := hwGM
      have hgx_thick : g x ∈ Metric.thickening (r : ℝ) (A : Set X) :=
        accessibility_thickening A.convex A.nonempty hxM.1 hp_thick ⟨ht_pos, ht_lt_one.le⟩
      have hgx_inf : Metric.infDist (g x) (A : Set X) < (r : ℝ) :=
        (Metric.mem_thickening_iff_infDist_lt A.nonempty).1 hgx_thick
      have hgx_eq : Metric.infDist (g x) (A : Set X) = (r : ℝ) :=
        infDist_eq_of_mem_frontier_cthickening A.nonempty hr_pos.le hzFR
      linarith
    refine ⟨δ, hδ_pos, ?_⟩
    intro r' hr'_lt hdist_r
    have hr'_lt_r : (r' : ℝ) < (r : ℝ) := hr'_lt
    have hr'_nonneg : 0 ≤ (r' : ℝ) :=
      (compactSetDist_nonneg (convexBodyToNonemptyCompacts A)
        (convexBodyToNonemptyCompacts B)).trans r'.2
    have hr_sub : (r : ℝ) - (r' : ℝ) < δ := by
      have h1 : dist r' r < δ := hdist_r
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hr'_lt_r), neg_sub] at h1
      exact h1
    set M' : Set X := Metric.cthickening (r' : ℝ) (A : Set X) ∩ (B : Set X)
    have hM'_sub_M : M' ⊆ M :=
      inter_subset_inter_left (B : Set X) (Metric.cthickening_mono hr'_lt_r.le (A : Set X))
    have hgM_sub_M' : g '' M ⊆ M' := by
      rintro _ ⟨x, hxM, rfl⟩
      refine ⟨?_, B.convex hxM.2 hpB' (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)⟩
      by_contra hgx_not
      have hgx_gt : (r' : ℝ) < Metric.infDist (g x) (A : Set X) := by
        rwa [mem_cthickening_iff_infDist_le A.nonempty hr'_nonneg, not_le] at hgx_not
      obtain ⟨y, hy_proj⟩ := IsCompact.metricProjection_nonempty A.isCompact A.nonempty (g x)
      obtain ⟨hyA, hy_dist⟩ := mem_metricProjection_iff.1 hy_proj
      have hgx_ne_y : g x ≠ y := by
        intro heq
        subst heq
        have hinf0 : Metric.infDist (g x) (A : Set X) = 0 :=
          Metric.infDist_zero_of_mem_closure (subset_closure hyA)
        linarith
      have hgx_thick : g x ∈ Metric.thickening (r : ℝ) (A : Set X) :=
        accessibility_thickening A.convex A.nonempty hxM.1 hp_thick ⟨ht_pos, ht_lt_one.le⟩
      obtain ⟨z, hzFR, hz_proj, hcol⟩ :=
        ray_exit_frontier_cthickening A.convex A.isCompact A.nonempty hr_pos hgx_thick hy_proj
          hgx_ne_y
      obtain ⟨-, hz_dist⟩ := mem_metricProjection_iff.1 hz_proj
      have hzy_eq : dist z y = (r : ℝ) :=
        hz_dist.trans (infDist_eq_of_mem_frontier_cthickening A.nonempty hr_pos.le hzFR)
      have hzgx_ge : δ ≤ dist z (g x) := by
        rw [dist_comm]
        exact compactSetDist_le_dist_of_mem (A := GM) (B := FR) ⟨x, hxM, rfl⟩ hzFR
      linarith
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_thickeningInterCompacts,
      coe_thickeningInterCompacts]
    have hhd : Metric.hausdorffDist M' M ≤ η := by
      refine Metric.hausdorffDist_le_of_infDist hη.le ?_ ?_
      · intro x hx
        exact (mem_cthickening_iff_infDist_le hM_ne hη.le).1
          (Metric.self_subset_cthickening M (hM'_sub_M hx))
      · intro x hx
        exact (Metric.infDist_le_dist_of_mem (hgM_sub_M' ⟨x, hx, rfl⟩)).trans (hg_dist x hx)
    exact hhd.trans_lt (half_lt_self hε)
  · rw [not_nontrivial_iff_subsingleton] at hX
    refine ⟨1, zero_lt_one, ?_⟩
    intro r' _ _
    have heq : thickeningInterCompacts A B r' = thickeningInterCompacts A B r := by
      ext x
      have hx_eq : ∀ u v : X, u = v := Subsingleton.elim
      obtain ⟨y', hy'⟩ := (thickeningInterCompacts A B r').nonempty
      obtain ⟨y, hy⟩ := (thickeningInterCompacts A B r).nonempty
      constructor
      · intro _
        rwa [hx_eq x y]
      · intro _
        rwa [hx_eq x y']
    rw [heq, dist_self]
    exact hε

/-- Main continuity theorem: for nonempty convex compact subsets `A` and `B` of a
finite-dimensional real normed space `X`, the map `r ↦ Metric.cthickening r A ∩ B` from
`Set.Ici (compactSetDist A B)` into `TopologicalSpace.NonemptyCompacts X` is continuous. -/
theorem continuous_thickeningInterCompacts (A B : ConvexBody X) :
    Continuous (thickeningInterCompacts A B) := by
  rw [continuous_iff_continuousAt]
  intro r
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, (continuousWithinAt_thickeningInterCompacts_Ici A B r).mono Ioi_subset_Ici_self⟩
  rcases eq_or_lt_of_le r.2 with hr_eq | hr_gt
  · have h_empty : (Set.Iio r : Set (Set.Ici (compactSetDist
        (convexBodyToNonemptyCompacts A) (convexBodyToNonemptyCompacts B)))) = ∅ := by
      ext s
      simp only [mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      have hs : compactSetDist (convexBodyToNonemptyCompacts A)
          (convexBodyToNonemptyCompacts B) ≤ (s : ℝ) := s.2
      exact Subtype.coe_le_coe.mp (hr_eq ▸ hs)
    rw [ContinuousWithinAt, h_empty, nhdsWithin_empty]
    exact tendsto_bot
  · exact continuousWithinAt_thickeningInterCompacts_Iio A B r hr_gt

/-- Corollary in `ConvexBody X`: for nonempty convex compact subsets `A` and `B` of a
finite-dimensional real normed space `X`, the map `r ↦ Metric.cthickening r A ∩ B` into
`ConvexBody X` is continuous. -/
theorem continuous_thickeningInterBody (A B : ConvexBody X) :
    Continuous (thickeningInterBody A B) := by
  have hiso : Isometry (convexBodyToNonemptyCompacts (V := X)) := fun K L ↦ by
    rw [edist_dist, edist_dist, TopologicalSpace.NonemptyCompacts.dist_eq,
      coe_convexBodyToNonemptyCompacts, coe_convexBodyToNonemptyCompacts,
      ConvexBody.hausdorffDist_coe]
  exact (Isometry.isEmbedding hiso).continuous_iff.2 (continuous_thickeningInterCompacts A B)

end Continuity

end Papers.arxiv_2211_03847
