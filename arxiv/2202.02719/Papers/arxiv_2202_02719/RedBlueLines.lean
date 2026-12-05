module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otfried Cheong, Xavier Goaoc, Andreas F.
   Holmsen, "No weak epsilon nets for lines and convex sets in space", arXiv:2202.02719 (v12),
   https://arxiv.org/abs/2202.02719, DOI: https://doi.org/10.1007/s00454-023-00573-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2202_02719.CubeCenters
public import Papers.arxiv_2202_02719.CubeDiagonals

import Mathlib.Topology.MetricSpace.Basic

/-!
# Stable General-Position Configuration of Nine Blue and Thirteen Red Lines

Formalization of the stable general-position construction of `9` blue lines and `13` red lines in
`ℝ³` admitting no separating convex set from Section 6 of Cheong–Goaoc–Holmsen
(`arXiv:2202.02719v12`, `v12_arxiv.tex`).

Three congruent copies of the inscribed unit-cube configuration are placed at the vertices
`equilateralCenter a` (`a : Fin 3`) of a large equilateral triangle in `{z = 0}`, contributing
`3 × 3 = 9` blue edge lines and `3 × 4 = 12` red main-diagonal lines, together with the vertical
thirteenth red line `barycenterNormalLine` through the barycenter `0` orthogonal to `{z = 0}`.
Metric stability of both the single-cube intersection property and the barycenter-triangle
transversal allows a small perturbation placing all `22` lines in general position while
preserving the property that every convex set intersecting all `9` blue lines intersects at least
one of the `13` red lines (even after further small perturbations).

## Main declarations

- `Papers.arxiv_2202_02719.blueCubeLine`, `Papers.arxiv_2202_02719.redCubeLine`,
  `Papers.arxiv_2202_02719.unperturbedBlueLine`, `Papers.arxiv_2202_02719.unperturbedRedLine`,
  `Papers.arxiv_2202_02719.unperturbedBlueFin`, `Papers.arxiv_2202_02719.unperturbedRedFin`:
  the unperturbed configuration of `9` blue lines and `13` red lines in `ℝ³`.
- `Papers.arxiv_2202_02719.exists_eta_unperturbed_redBlue_stable_indexed`,
  `Papers.arxiv_2202_02719.exists_eta_unperturbed_redBlue_stable`: metric perturbation stability
  around the unperturbed `9`-blue, `13`-red configuration.
- `Papers.arxiv_2202_02719.exists_redBlue_nine_thirteen_stable`,
  `Papers.arxiv_2202_02719.exists_redBlue_nine_thirteen_stable_finset`,
  `Papers.arxiv_2202_02719.exists_redBlue_nine_thirteen_stable_card_disjoint`,
  `Papers.arxiv_2202_02719.exists_redBlue_nine_thirteen_generalPosition`: general-position
  families of `9` blue and `13` red lines in `ℝ³` with no separating convex set and open-ball
  perturbation stability, under standard Lean axioms.

## Source correspondence

- `v12_arxiv.tex` (§6, Proposition 4, ,
  lines 393–399 and 436–452).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_02719

section UnperturbedConfiguration

/-- The `i`-th blue cube-edge line translated to the `a`-th equilateral cube center. -/
noncomputable def blueCubeLine (a i : Fin 3) : AffineLine (EuclideanSpace ℝ (Fin 3)) :=
  (cubeBlueLine i).translate (equilateralCenter a)

/-- Unapplied definitional formula for `blueCubeLine`. -/
theorem blueCubeLine_def :
    blueCubeLine = fun a i ↦ (cubeBlueLine i).translate (equilateralCenter a) := by rfl

/-- Pointwise evaluation of `blueCubeLine`. -/
@[simp, grind =] theorem blueCubeLine_apply (a i : Fin 3) :
    blueCubeLine a i = (cubeBlueLine i).translate (equilateralCenter a) := by rfl

/-- The `j`-th main-diagonal line translated to the `a`-th equilateral cube center. -/
noncomputable def redCubeLine (a : Fin 3) (j : Fin 4) :
    AffineLine (EuclideanSpace ℝ (Fin 3)) :=
  (cubeDiagLine j).translate (equilateralCenter a)

/-- Unapplied definitional formula for `redCubeLine`. -/
theorem redCubeLine_def :
    redCubeLine = fun a j ↦ (cubeDiagLine j).translate (equilateralCenter a) := by rfl

/-- Pointwise evaluation of `redCubeLine`. -/
@[simp, grind =] theorem redCubeLine_apply (a : Fin 3) (j : Fin 4) :
    redCubeLine a j = (cubeDiagLine j).translate (equilateralCenter a) := by rfl

/-- Product-indexed family of the `9` unperturbed blue lines across the three translated cubes. -/
noncomputable def unperturbedBlueLine (p : Fin 3 × Fin 3) :
    AffineLine (EuclideanSpace ℝ (Fin 3)) :=
  blueCubeLine p.1 p.2

/-- Unapplied definitional formula for `unperturbedBlueLine`. -/
theorem unperturbedBlueLine_def :
    unperturbedBlueLine = fun p ↦ blueCubeLine p.1 p.2 := by rfl

/-- Pointwise evaluation of `unperturbedBlueLine`. -/
@[simp, grind =] theorem unperturbedBlueLine_apply (p : Fin 3 × Fin 3) :
    unperturbedBlueLine p = (cubeBlueLine p.2).translate (equilateralCenter p.1) := by rfl

/-- Option-indexed family of the `13` unperturbed red lines: `none` is the vertical barycenter
normal line and `some (a, j)` is the `j`-th main diagonal of the `a`-th translated cube. -/
noncomputable def unperturbedRedLine :
    Option (Fin 3 × Fin 4) → AffineLine (EuclideanSpace ℝ (Fin 3))
  | none => barycenterNormalLine
  | some p => redCubeLine p.1 p.2

/-- Unapplied definitional formula for `unperturbedRedLine`. -/
theorem unperturbedRedLine_def :
    unperturbedRedLine = fun
      | none => barycenterNormalLine
      | some p => redCubeLine p.1 p.2 := by rfl

/-- Evaluation of `unperturbedRedLine` at `none`. -/
@[simp, grind =] theorem unperturbedRedLine_none :
    unperturbedRedLine none = barycenterNormalLine := by rfl

/-- Evaluation of `unperturbedRedLine` at `some p`. -/
@[simp, grind =] theorem unperturbedRedLine_some (p : Fin 3 × Fin 4) :
    unperturbedRedLine (some p) = (cubeDiagLine p.2).translate (equilateralCenter p.1) := by rfl

/-- Canonical equivalence indexing the `3 × 3` blue lines by `Fin 9`. -/
def blueIndexEquiv : Fin 3 × Fin 3 ≃ Fin 9 :=
  finProdFinEquiv

/-- Definitional formula for `blueIndexEquiv`. -/
theorem blueIndexEquiv_def : blueIndexEquiv = finProdFinEquiv := by rfl

/-- Canonical equivalence indexing `Option (Fin 3 × Fin 4)` by `Fin 13`. -/
def redIndexEquiv : Option (Fin 3 × Fin 4) ≃ Fin 13 where
  toFun
    | none => 0
    | some p => (finProdFinEquiv p).succ
  invFun j := Fin.cases none (fun k ↦ some ((finProdFinEquiv (m := 3) (n := 4)).symm k)) j
  left_inv
    | none => rfl
    | some p => by simp
  right_inv j := by cases j using Fin.cases <;> simp

/-- `redIndexEquiv` sends `none` to `0`. -/
@[simp] theorem redIndexEquiv_none : redIndexEquiv none = 0 := by rfl

/-- `redIndexEquiv` sends `some p` to `(finProdFinEquiv p).succ`. -/
@[simp] theorem redIndexEquiv_some (p : Fin 3 × Fin 4) :
    redIndexEquiv (some p) = (finProdFinEquiv p).succ := by rfl

/-- `redIndexEquiv.symm` sends `0` to `none`. -/
@[simp] theorem redIndexEquiv_symm_zero : redIndexEquiv.symm 0 = none := by rfl

/-- `redIndexEquiv.symm` sends `k.succ` to `some (finProdFinEquiv.symm k)`. -/
@[simp] theorem redIndexEquiv_symm_succ (k : Fin 12) :
    redIndexEquiv.symm k.succ = some ((finProdFinEquiv (m := 3) (n := 4)).symm k) := by rfl

/-- The `Fin 9`-indexed family of unperturbed blue lines in `ℝ³`. -/
noncomputable def unperturbedBlueFin (i : Fin 9) : AffineLine (EuclideanSpace ℝ (Fin 3)) :=
  unperturbedBlueLine (blueIndexEquiv.symm i)

/-- Unapplied definitional formula for `unperturbedBlueFin`. -/
theorem unperturbedBlueFin_def :
    unperturbedBlueFin = fun i ↦ unperturbedBlueLine (blueIndexEquiv.symm i) := by rfl

/-- Pointwise evaluation of `unperturbedBlueFin`. -/
@[simp, grind =] theorem unperturbedBlueFin_apply (i : Fin 9) :
    unperturbedBlueFin i =
      (cubeBlueLine (blueIndexEquiv.symm i).2).translate
        (equilateralCenter (blueIndexEquiv.symm i).1) := by rfl

/-- The `Fin 13`-indexed family of unperturbed red lines in `ℝ³`. -/
noncomputable def unperturbedRedFin (j : Fin 13) : AffineLine (EuclideanSpace ℝ (Fin 3)) :=
  unperturbedRedLine (redIndexEquiv.symm j)

/-- Unapplied definitional formula for `unperturbedRedFin`. -/
theorem unperturbedRedFin_def :
    unperturbedRedFin = fun j ↦ unperturbedRedLine (redIndexEquiv.symm j) := by rfl

/-- Pointwise evaluation of `unperturbedRedFin` at `0`. -/
@[simp] theorem unperturbedRedFin_zero :
    unperturbedRedFin 0 = barycenterNormalLine := by rfl

/-- Pointwise evaluation of `unperturbedRedFin` at `k.succ`. -/
@[simp] theorem unperturbedRedFin_succ (k : Fin 12) :
    unperturbedRedFin k.succ =
      (cubeDiagLine ((finProdFinEquiv (m := 3) (n := 4)).symm k).2).translate
        (equilateralCenter ((finProdFinEquiv (m := 3) (n := 4)).symm k).1) := by rfl

end UnperturbedConfiguration

section UnperturbedStability

private lemma dist_translate_neg_equilateralCenter_lt
    {ℓ' ℓ₀ : AffineLine (EuclideanSpace ℝ (Fin 3))} {a : Fin 3} {η η_cube : ℝ}
    (hη_le : η ≤ η_cube / 101) (hdist : dist ℓ' (ℓ₀.translate (equilateralCenter a)) < η) :
    dist (ℓ'.translate (-equilateralCenter a)) ℓ₀ < η_cube := by
  have hcancel :
      (ℓ₀.translate (equilateralCenter a)).translate (-equilateralCenter a) = ℓ₀ := by
    rw [AffineLine.translate_add, add_neg_cancel, AffineLine.translate_zero]
  have hle := AffineLine.dist_translate_le (-equilateralCenter a) ℓ'
    (ℓ₀.translate (equilateralCenter a))
  rw [hcancel, norm_neg, norm_equilateralCenter] at hle
  linarith

private lemma add_mem_convex_of_mem_convexHull_sub
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : Convex ℝ K)
    {p : Fin 3 → EuclideanSpace ℝ (Fin 3)} {c y : EuclideanSpace ℝ (Fin 3)}
    (hpK : ∀ i : Fin 3, p i ∈ K)
    (hy : y ∈ convexHull ℝ (Set.range fun i : Fin 3 ↦ p i - c)) :
    y + c ∈ K := by
  let Ksh : Set (EuclideanSpace ℝ (Fin 3)) := {x | x + c ∈ K}
  have hKsh : Convex ℝ Ksh := by
    intro x₁ hx₁ x₂ hx₂ u v hu hv huv
    change (u • x₁ + v • x₂) + c ∈ K
    have hcomb : (u • x₁ + v • x₂) + c = u • (x₁ + c) + v • (x₂ + c) := by
      calc (u • x₁ + v • x₂) + c
          = (u • x₁ + v • x₂) + (u + v) • c := by rw [huv, one_smul]
        _ = u • (x₁ + c) + v • (x₂ + c) := by rw [add_smul, smul_add, smul_add]; abel
    rw [hcomb]
    exact hK hx₁ hx₂ hu hv huv
  have hsub : (Set.range fun i : Fin 3 ↦ p i - c) ⊆ Ksh := by
    rintro _ ⟨i, rfl⟩
    change (p i - c) + c ∈ K
    rw [sub_add_cancel]
    exact hpK i
  exact convexHull_min hsub hKsh hy

/-- Metric perturbation stability of the product/option-indexed unperturbed `9`-blue, `13`-red
line configuration: within distance `η > 0`, any convex set intersecting all `9` perturbed blue
lines intersects at least one of the `13` perturbed red lines. -/
theorem exists_eta_unperturbed_redBlue_stable_indexed :
    ∃ η > 0,
      ∀ (b' : Fin 3 × Fin 3 → AffineLine (EuclideanSpace ℝ (Fin 3)))
        (r' : Option (Fin 3 × Fin 4) → AffineLine (EuclideanSpace ℝ (Fin 3))),
        (∀ p : Fin 3 × Fin 3, dist (b' p) (unperturbedBlueLine p) < η) →
        (∀ q : Option (Fin 3 × Fin 4), dist (r' q) (unperturbedRedLine q) < η) →
        ∀ K : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ K →
          (∀ p : Fin 3 × Fin 3, (K ∩ (b' p : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) →
          ∃ q : Option (Fin 3 × Fin 4),
            (K ∩ (r' q : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
  obtain ⟨η_cube, hη_cube, hcube⟩ := exists_eta_perturbed_cube_blue_red
  obtain ⟨η_bar, hη_bar, hbar⟩ := exists_eta_barycenterNormalLine_intersects_convexHull_twoCube
  let η : ℝ := min (η_cube / 101) η_bar
  have hη_pos : 0 < η := lt_min (by positivity) hη_bar
  have hη_cube_le : η ≤ η_cube / 101 := min_le_left _ _
  have hη_bar_le : η ≤ η_bar := min_le_right _ _
  refine ⟨η, hη_pos, fun b' r' hb' hr' K hK hinter ↦ ?_⟩
  choose pt hpt_K hpt_b using fun a i ↦ hinter (a, i)
  by_cases hall : ∀ a : Fin 3, ∃ i : Fin 3, pt a i - equilateralCenter a ∈ twoUnitCube
  · choose idx hidx using hall
    let q : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun a ↦ pt a (idx a)
    have hr_none : dist (r' none) barycenterNormalLine < η_bar := by
      have h0 := hr' none
      rw [unperturbedRedLine_none] at h0
      exact h0.trans_le hη_bar_le
    have hq_cube : ∀ (a : Fin 3) (i : Fin 3), |(q a - equilateralCenter a) i| ≤ 2 :=
      fun a i ↦ (mem_twoUnitCube_iff _).mp (hidx a) i
    obtain ⟨y, hy_r, hy_hull⟩ := hbar (r' none) hr_none q hq_cube
    have hq_sub : Set.range q ⊆ K := by
      rintro _ ⟨a, rfl⟩
      exact hpt_K a (idx a)
    exact ⟨none, y, convexHull_min hq_sub hK hy_hull, hy_r⟩
  · push Not at hall
    obtain ⟨a, ha_out⟩ := hall
    let c := equilateralCenter a
    let b'_sh : Fin 3 → AffineLine (EuclideanSpace ℝ (Fin 3)) :=
      fun i ↦ (b' (a, i)).translate (-c)
    let m'_sh : Fin 4 → AffineLine (EuclideanSpace ℝ (Fin 3)) :=
      fun j ↦ (r' (some (a, j))).translate (-c)
    let p_sh : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ pt a i - c
    have hb_sh : ∀ i : Fin 3, dist (b'_sh i) (cubeBlueLine i) < η_cube := fun i ↦ by
      have h0 := hb' (a, i)
      rw [unperturbedBlueLine_apply] at h0
      exact dist_translate_neg_equilateralCenter_lt hη_cube_le h0
    have hm_sh : ∀ j : Fin 4, dist (m'_sh j) (cubeDiagLine j) < η_cube := fun j ↦ by
      have h0 := hr' (some (a, j))
      rw [unperturbedRedLine_some] at h0
      exact dist_translate_neg_equilateralCenter_lt hη_cube_le h0
    have hp_mem : ∀ i : Fin 3, p_sh i ∈ b'_sh i := fun i ↦ by
      rw [AffineLine.mem_translate_iff, sub_neg_eq_add, sub_add_cancel]
      exact hpt_b a i
    obtain ⟨j, y, hy_m, hy_int⟩ := hcube b'_sh m'_sh hb_sh hm_sh p_sh hp_mem ha_out
    have hy_hull : y ∈ convexHull ℝ (Set.range p_sh) := intrinsicInterior_subset hy_int
    have hy_K : y + c ∈ K := add_mem_convex_of_mem_convexHull_sub hK (hpt_K a) hy_hull
    have hy_r : y + c ∈ r' (some (a, j)) := by
      have hm := AffineLine.mem_translate_iff.mp hy_m
      rwa [sub_neg_eq_add] at hm
    exact ⟨some (a, j), y + c, hy_K, hy_r⟩

/-- Metric perturbation stability of the `Fin 9` and `Fin 13` unperturbed line families: there
exists `η > 0` such that for any families `b'` and `r'` within distance `η` of
`unperturbedBlueFin` and `unperturbedRedFin`, every convex set intersecting all `9` lines `b' i`
intersects at least one of the `13` lines `r' j`. -/
theorem exists_eta_unperturbed_redBlue_stable :
    ∃ η > 0,
      ∀ (b' : Fin 9 → AffineLine (EuclideanSpace ℝ (Fin 3)))
        (r' : Fin 13 → AffineLine (EuclideanSpace ℝ (Fin 3))),
        (∀ i : Fin 9, dist (b' i) (unperturbedBlueFin i) < η) →
        (∀ j : Fin 13, dist (r' j) (unperturbedRedFin j) < η) →
        ∀ K : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ K →
          (∀ i : Fin 9, (K ∩ (b' i : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) →
          ∃ j : Fin 13, (K ∩ (r' j : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
  obtain ⟨η, hη, hstab⟩ := exists_eta_unperturbed_redBlue_stable_indexed
  refine ⟨η, hη, fun b' r' hb' hr' K hK hinter ↦ ?_⟩
  have hb_idx : ∀ p : Fin 3 × Fin 3, dist (b' (blueIndexEquiv p)) (unperturbedBlueLine p) < η :=
    fun p ↦ by
      have h := hb' (blueIndexEquiv p)
      rw [unperturbedBlueFin_def] at h
      dsimp only at h
      rwa [Equiv.symm_apply_apply] at h
  have hr_idx : ∀ q : Option (Fin 3 × Fin 4),
      dist (r' (redIndexEquiv q)) (unperturbedRedLine q) < η :=
    fun q ↦ by
      have h := hr' (redIndexEquiv q)
      rw [unperturbedRedFin_def] at h
      dsimp only at h
      rwa [Equiv.symm_apply_apply] at h
  obtain ⟨q, hq⟩ := hstab (fun p ↦ b' (blueIndexEquiv p)) (fun q ↦ r' (redIndexEquiv q))
    hb_idx hr_idx K hK (fun p ↦ hinter (blueIndexEquiv p))
  exact ⟨redIndexEquiv q, hq⟩

end UnperturbedStability

section GeneralPositionRedBlue

/-- Existence of `9` blue lines and `13` red lines in `ℝ³` whose `22`-line union is in general
position and which stably admit no separating convex set under any `< η` metric perturbation of
each individual line. -/
theorem exists_redBlue_nine_thirteen_stable :
    ∃ (b : Fin 9 → AffineLine (EuclideanSpace ℝ (Fin 3)))
      (r : Fin 13 → AffineLine (EuclideanSpace ℝ (Fin 3)))
      (η : ℝ),
      0 < η ∧
      (by classical exact (Finset.univ.image b).card = 9) ∧
      (by classical exact (Finset.univ.image r).card = 13) ∧
      (by classical exact Disjoint (Finset.univ.image b) (Finset.univ.image r)) ∧
      (by classical
        exact LinesInGeneralPosition (d := 3) (Finset.univ.image b ∪ Finset.univ.image r)) ∧
      ∀ (b' : Fin 9 → AffineLine (EuclideanSpace ℝ (Fin 3)))
        (r' : Fin 13 → AffineLine (EuclideanSpace ℝ (Fin 3))),
        (∀ i : Fin 9, dist (b' i) (b i) < η) →
        (∀ j : Fin 13, dist (r' j) (r j) < η) →
        ∀ K : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ K →
          (∀ i : Fin 9, (K ∩ (b' i : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) →
          ∃ j : Fin 13, (K ∩ (r' j : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
  classical
  obtain ⟨η₀, hη₀, hstab₀⟩ := exists_eta_unperturbed_redBlue_stable
  let ℓ₀ : Fin 9 ⊕ Fin 13 → AffineLine (EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim unperturbedBlueFin unperturbedRedFin
  let p₀ : Fin 9 ⊕ Fin 13 → EuclideanSpace ℝ (Fin 3) := fun k ↦ (ℓ₀ k).footpoint
  choose u₀ hu₀_norm hu₀_dir using fun k ↦ (ℓ₀ k).exists_unit_dir
  have hu₀_ne : ∀ k : Fin 9 ⊕ Fin 13, u₀ k ≠ 0 := fun k ↦
    norm_ne_zero_iff.mp (by rw [hu₀_norm k]; exact one_ne_zero)
  have hmk_eq : ∀ k : Fin 9 ⊕ Fin 13, AffineLine.mkLine (p₀ k) (u₀ k) (hu₀_ne k) = ℓ₀ k :=
    fun k ↦ (AffineLine.eq_mkLine_of_mem_of_direction_eq
      (ℓ₀ k).footpoint_mem (hu₀_ne k) (hu₀_dir k)).symm
  have hcont_at : ∀ k : Fin 9 ⊕ Fin 13, ∃ δ > 0,
      ∀ (p' u' : EuclideanSpace ℝ (Fin 3)) (hu' : u' ≠ 0),
        dist p' (p₀ k) < δ ∧ dist u' (u₀ k) < δ →
          dist (AffineLine.mkLine p' u' hu') (ℓ₀ k) < η₀ / 2 := fun k ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp
      (AffineLine.continuous_mkLine (E := EuclideanSpace ℝ (Fin 3)))
      ⟨(p₀ k, u₀ k), hu₀_ne k⟩ (η₀ / 2) (half_pos hη₀)
    refine ⟨δ, hδ, fun p' u' hu' ⟨hp', hu'_d⟩ ↦ ?_⟩
    have hq_dist :
        dist (⟨(p', u'), hu'⟩ :
          { q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) // q.2 ≠ 0 })
          ⟨(p₀ k, u₀ k), hu₀_ne k⟩ < δ := by
      rw [Subtype.dist_eq, Prod.dist_eq]
      exact max_lt hp' hu'_d
    have hb := hball ⟨(p', u'), hu'⟩ hq_dist
    rwa [hmk_eq k] at hb
  choose δf hδf_pos hδf using hcont_at
  have huniv_ne : (Finset.univ : Finset (Fin 9 ⊕ Fin 13)).Nonempty :=
    ⟨Sum.inl 0, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' huniv_ne δf
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff huniv_ne).mpr fun k _ ↦ hδf_pos k
  obtain ⟨p', u', hu', hdist_pu, hinj, hgp⟩ :=
    exists_perturbation_linesInGeneralPosition (le_rfl : 3 ≤ 3) p₀ u₀ hu₀_ne hδ_pos
  let ℓ_gp : Fin 9 ⊕ Fin 13 → AffineLine (EuclideanSpace ℝ (Fin 3)) :=
    fun k ↦ AffineLine.mkLine (p' k) (u' k) (hu' k)
  have hℓ_gp_dist : ∀ k : Fin 9 ⊕ Fin 13, dist (ℓ_gp k) (ℓ₀ k) < η₀ / 2 := fun k ↦ by
    have hle : δ ≤ δf k := Finset.inf'_le δf (Finset.mem_univ k)
    exact hδf k (p' k) (u' k) (hu' k)
      ⟨(hdist_pu k).1.trans_le hle, (hdist_pu k).2.trans_le hle⟩
  let b : Fin 9 → AffineLine (EuclideanSpace ℝ (Fin 3)) := fun i ↦ ℓ_gp (Sum.inl i)
  let r : Fin 13 → AffineLine (EuclideanSpace ℝ (Fin 3)) := fun j ↦ ℓ_gp (Sum.inr j)
  have hb_inj : Function.Injective b := fun i₁ i₂ h ↦ Sum.inl.inj (hinj h)
  have hr_inj : Function.Injective r := fun j₁ j₂ h ↦ Sum.inr.inj (hinj h)
  have hb_card : (Finset.univ.image b).card = 9 := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin]
  have hr_card : (Finset.univ.image r).card = 13 := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
  have hdisj : Disjoint (Finset.univ.image b) (Finset.univ.image r) := by
    rw [Finset.disjoint_left]
    rintro _ hxb hxr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxb
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hxr
    exact Sum.inl_ne_inr (hinj h.symm)
  have hunion : Finset.univ.image b ∪ Finset.univ.image r = Finset.univ.image ℓ_gp := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
  have hgp_union : LinesInGeneralPosition (d := 3) (Finset.univ.image b ∪ Finset.univ.image r) := by
    rwa [hunion]
  refine ⟨b, r, η₀ / 2, half_pos hη₀, hb_card, hr_card, hdisj, hgp_union,
    fun b' r' hb' hr' K hK hinter ↦ hstab₀ b' r' ?_ ?_ K hK hinter⟩
  · intro i
    have hbi : dist (b i) (unperturbedBlueFin i) < η₀ / 2 := hℓ_gp_dist (Sum.inl i)
    calc dist (b' i) (unperturbedBlueFin i)
        ≤ dist (b' i) (b i) + dist (b i) (unperturbedBlueFin i) :=
          dist_triangle (b' i) (b i) (unperturbedBlueFin i)
      _ < η₀ / 2 + η₀ / 2 := add_lt_add (hb' i) hbi
      _ = η₀ := add_halves η₀
  · intro j
    have hrj : dist (r j) (unperturbedRedFin j) < η₀ / 2 := hℓ_gp_dist (Sum.inr j)
    calc dist (r' j) (unperturbedRedFin j)
        ≤ dist (r' j) (r j) + dist (r j) (unperturbedRedFin j) :=
          dist_triangle (r' j) (r j) (unperturbedRedFin j)
      _ < η₀ / 2 + η₀ / 2 := add_lt_add (hr' j) hrj
      _ = η₀ := add_halves η₀

/-- Finset-perturbation form of the `9`-blue, `13`-red construction: there exist disjoint finite
sets `B` and `R` of `9` blue and `13` red lines in `ℝ³` with `B ∪ R` in general position and
`η > 0` such that for any map `f` moving every line of `B ∪ R` by less than `η`, the perturbed
families `B.image f` and `R.image f` admit no separating convex set. -/
theorem exists_redBlue_nine_thirteen_stable_finset :
    ∃ (B R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))),
      B.card = 9 ∧ R.card = 13 ∧ Disjoint B R ∧
      (by classical exact LinesInGeneralPosition (d := 3) (B ∪ R)) ∧
      ∃ η > 0, ∀ f : AffineLine (EuclideanSpace ℝ (Fin 3)) →
          AffineLine (EuclideanSpace ℝ (Fin 3)),
        (∀ ℓ, (ℓ ∈ B ∨ ℓ ∈ R) → dist (f ℓ) ℓ < η) →
        (by classical exact ¬ HasSeparatingConvexSet (B.image f) (R.image f)) := by
  classical
  obtain ⟨b, r, η, hη, hb_card, hr_card, hdisj, hgp, hstab⟩ :=
    exists_redBlue_nine_thirteen_stable
  let B := Finset.univ.image b
  let R := Finset.univ.image r
  refine ⟨B, R, hb_card, hr_card, hdisj, hgp, η, hη, fun f hf hsep ↦ ?_⟩
  obtain ⟨K, hK, hKB, hKR⟩ := hasSeparatingConvexSet_iff.mp hsep
  have hb_mem : ∀ i : Fin 9, b i ∈ B := fun i ↦ Finset.mem_image_of_mem b (Finset.mem_univ i)
  have hr_mem : ∀ j : Fin 13, r j ∈ R := fun j ↦ Finset.mem_image_of_mem r (Finset.mem_univ j)
  obtain ⟨j, hj⟩ := hstab (fun i ↦ f (b i)) (fun j ↦ f (r j))
    (fun i ↦ hf (b i) (Or.inl (hb_mem i)))
    (fun j ↦ hf (r j) (Or.inr (hr_mem j)))
    K hK (fun i ↦ hKB (f (b i)) (Finset.mem_image_of_mem f (hb_mem i)))
  exact Set.not_disjoint_iff_nonempty_inter.mpr hj
    (hKR (f (r j)) (Finset.mem_image_of_mem f (hr_mem j)))

/-- Strengthened Finset-perturbation form: for sufficiently small `η > 0`, any `< η` perturbation
`f` on `B ∪ R` simultaneously preserves `(B.image f).card = 9`, `(R.image f).card = 13`, and
`Disjoint (B.image f) (R.image f)` while still admitting no separating convex set. -/
theorem exists_redBlue_nine_thirteen_stable_card_disjoint :
    ∃ (B R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))),
      B.card = 9 ∧ R.card = 13 ∧ Disjoint B R ∧
      (by classical exact LinesInGeneralPosition (d := 3) (B ∪ R)) ∧
      ∃ η > 0, ∀ f : AffineLine (EuclideanSpace ℝ (Fin 3)) →
          AffineLine (EuclideanSpace ℝ (Fin 3)),
        (∀ ℓ, (ℓ ∈ B ∨ ℓ ∈ R) → dist (f ℓ) ℓ < η) →
        (by classical
          exact (B.image f).card = 9 ∧ (R.image f).card = 13 ∧
            Disjoint (B.image f) (R.image f) ∧
            ¬ HasSeparatingConvexSet (B.image f) (R.image f)) := by
  classical
  obtain ⟨B, R, hB, hR, hdisj, hgp, η₁, hη₁, hstab⟩ :=
    exists_redBlue_nine_thirteen_stable_finset
  let U := B ∪ R
  let pairs := (U ×ˢ U).filter fun pq ↦ pq.1 ≠ pq.2
  have hb₀ : B.Nonempty := Finset.card_pos.mp (by omega)
  have hr₀ : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨ℓ_b, hℓ_b⟩ := hb₀
  obtain ⟨ℓ_r, hℓ_r⟩ := hr₀
  have hpairs_ne : pairs.Nonempty := by
    refine ⟨(ℓ_b, ℓ_r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_union_left R hℓ_b, Finset.mem_union_right B hℓ_r⟩, ?_⟩⟩
    intro h
    dsimp at h
    exact Finset.disjoint_left.mp hdisj hℓ_b (h ▸ hℓ_r)
  let δsep : ℝ := pairs.inf' hpairs_ne (fun pq ↦ dist pq.1 pq.2 / 2)
  have hδsep_pos : 0 < δsep :=
    (Finset.lt_inf'_iff hpairs_ne).mpr fun pq hpq ↦
      half_pos (dist_pos.mpr (Finset.mem_filter.mp hpq).2)
  let η := min η₁ δsep
  have hη_pos : 0 < η := lt_min hη₁ hδsep_pos
  refine ⟨B, R, hB, hR, hdisj, hgp, η, hη_pos, fun f hf ↦ ?_⟩
  have hinj_U : Set.InjOn f U := by
    intro x hx y hy hxy
    by_contra hne
    have hmem : (x, y) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩
    have hsep : η ≤ dist x y / 2 :=
      (min_le_right η₁ δsep).trans (Finset.inf'_le (fun pq ↦ dist pq.1 pq.2 / 2) hmem)
    have hfx : dist (f x) x < η := hf x (Finset.mem_union.mp hx)
    have hfy : dist (f y) y < η := hf y (Finset.mem_union.mp hy)
    have htri : dist x y ≤ dist (f x) x + dist (f y) y :=
      calc dist x y ≤ dist x (f x) + dist (f x) y := dist_triangle x (f x) y
        _ = dist (f x) x + dist (f y) y := by rw [dist_comm x (f x), hxy]
    linarith
  have hB_card : (B.image f).card = 9 := by
    rw [Finset.card_image_of_injOn (hinj_U.mono Finset.subset_union_left), hB]
  have hR_card : (R.image f).card = 13 := by
    rw [Finset.card_image_of_injOn (hinj_U.mono Finset.subset_union_right), hR]
  have hdisj_f : Disjoint (B.image f) (R.image f) := by
    rw [Finset.disjoint_left]
    rintro _ hxB hxR
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hxB
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxR
    have hxy : x = y := hinj_U (Finset.mem_union_left R hx) (Finset.mem_union_right B hy) hyx.symm
    exact Finset.disjoint_left.mp hdisj hx (hxy ▸ hy)
  exact ⟨hB_card, hR_card, hdisj_f,
    hstab f fun ℓ hℓ ↦ (hf ℓ hℓ).trans_le (min_le_left η₁ δsep)⟩

/-- General-position negative answer to the red–blue convex-set separation question: there exist
disjoint families `B` of `9` blue lines and `R` of `13` red lines in `ℝ³` with `B ∪ R` in general
position such that every convex set intersecting every line of `B` intersects at least one line
of `R`. -/
theorem exists_redBlue_nine_thirteen_generalPosition :
    ∃ (B R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))),
      B.card = 9 ∧ R.card = 13 ∧ Disjoint B R ∧
      (by classical exact LinesInGeneralPosition (d := 3) (B ∪ R)) ∧
      ¬ HasSeparatingConvexSet B R := by
  classical
  obtain ⟨B, R, hB, hR, hdisj, hgp, η, hη, hstab⟩ :=
    exists_redBlue_nine_thirteen_stable_finset
  refine ⟨B, R, hB, hR, hdisj, hgp, ?_⟩
  have hid := hstab id (fun ℓ _ ↦ by rw [id_eq, dist_self]; exact hη)
  rwa [Finset.image_id, Finset.image_id] at hid

end GeneralPositionRedBlue

end Papers.arxiv_2202_02719
