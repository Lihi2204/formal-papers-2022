module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryant Rosado Silva, Rodney Josué Biezuner,
   "Path-Connectedness of the Hyperspace of Compact Subsets of $\mathbb{R}^n$",
   arXiv:2201.06369v1, https://arxiv.org/abs/2201.06369v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06369.HausdorffMetric
public import Mathlib.Topology.Connected.PathConnected

/-!
# Path-Connectedness Definition and Planar Path Examples in $\mathcal{H}(\mathbb{R}^2)$

Lean 4 formalization of the Section 2 introduction and Section 2.1 of Bryant Rosado Silva and
Rodney Josué Biezuner, *Path-Connectedness of the Hyperspace of Compact Subsets of $\mathbb{R}^n$*
(`arXiv:2201.06369v1`), covering the definition of pathwise connectedness on
`TopologicalSpace.NonemptyCompacts X`, the Hausdorff-metric continuity characterization of paths,
the affine singleton-to-rectangle path deformation in $\mathcal{H}(\mathbb{R}^2)$, and the three
planar deformation examples from Figure 7.

## Main declarations

- `Papers.arxiv_2201_06369.nonemptyCompacts_pathConnectedSpace_iff`: equivalence between
  `PathConnectedSpace (NonemptyCompacts X)` and nonemptiness of `X` together with existence of a
  `Path A B` for every pair `A, B : NonemptyCompacts X`.
- `Papers.arxiv_2201_06369.path_nonemptyCompacts_iff_hausdorffMetric` and
  `Papers.arxiv_2201_06369.path_pointSetDist_lt`: $\varepsilon$-$\delta$ Hausdorff metric
  continuity characterization of paths in `NonemptyCompacts X` and its point-to-set distance
  consequence.
- `Papers.arxiv_2201_06369.planarRect`,
  `Papers.arxiv_2201_06369.singletonToRectPath`,
  `Papers.arxiv_2201_06369.singletonToRectPath_apply`,
  `Papers.arxiv_2201_06369.fig6SingletonToRectPath`, and
  `Papers.arxiv_2201_06369.fig6SingletonToRectPath_apply`: planar rectangles $[x_1, x_2] \times
  [y_1, y_2]$ in `EuclideanSpace ℝ (Fin 2)`, the continuous deformation from `{a}` to
  `[c₁, c₃] × [c₂, c₄]`, and the Figure 6 concrete instantiation.
- `Papers.arxiv_2201_06369.sphereZeroOne`,
  `Papers.arxiv_2201_06369.circleAndDotPath`,
  `Papers.arxiv_2201_06369.circleAndDotPath_apply`: Figure 7(a) path $f(t) = S(0; 1) \cup
  S(0; t)$ from $\{0\} \cup S(0; 1)$ to $S(0; 1)$.
- `Papers.arxiv_2201_06369.closedUnitDisk`,
  `Papers.arxiv_2201_06369.annulusToCirclePath`,
  `Papers.arxiv_2201_06369.annulusToCirclePath_apply`: Figure 7(b) path $f(t) = \overline{B(0; 1)}
  \setminus B(0; t)$ from the closed unit disk to $S(0; 1)$.
- `Papers.arxiv_2201_06369.squareZeroThree`,
  `Papers.arxiv_2201_06369.nineGridPoints`,
  `Papers.arxiv_2201_06369.squareToNinePointsPath`,
  `Papers.arxiv_2201_06369.squareToNinePointsPath_apply`: Figure 7(c) path from $[0, 3]^2$ to
  the nine-point grid $\{0, 1, 2\}^2$.

## Source correspondence

- `main.tex` Section 2 intro & Section 2.1 (lines 323–505):
  - Definition 2.0.1 (lines 324–332): `nonemptyCompacts_pathConnectedSpace_iff` (matching
    Mathlib's `Path` and `PathConnectedSpace`).
  - Section 2.1 Hausdorff-metric continuity of paths (lines 336–342):
    `path_nonemptyCompacts_iff_hausdorffMetric`, `path_pointSetDist_lt`.
  - Example 2.1.1 and Figure 6 (lines 345–369): `planarRect`, `mem_planarRect_iff`,
    `singletonToRectPath`, `singletonToRectPath_apply`, `fig6SingletonToRectPath`,
    `fig6SingletonToRectPath_apply`.
  - Figure 7(a) (lines 402–428): `sphereZeroOne`, `mem_sphereZeroOne_iff`, `circleAndDotPath`,
    `circleAndDotPath_apply`, `mem_circleAndDotPath_iff`.
  - Figure 7(b) (lines 431–459): `closedUnitDisk`, `mem_closedUnitDisk_iff`,
    `annulusToCirclePath`, `annulusToCirclePath_apply`, `mem_annulusToCirclePath_iff`.
  - Figure 7(c) (lines 464–502): `squareZeroThree`, `nineGridPoints`, `mem_nineGridPoints_iff`,
    `squareToNinePointsPath`, `squareToNinePointsPath_apply`.
-/

@[expose] public section

open Set TopologicalSpace unitInterval

namespace Papers.arxiv_2201_06369

/-! ### Definition of Path-Connectedness and Hausdorff-Metric Continuity -/

section Definition

/-- A hyperspace `NonemptyCompacts X` is path-connected if and only if `X` is nonempty and every
pair of elements `A, B : NonemptyCompacts X` is joined by a continuous `Path A B`. -/
theorem nonemptyCompacts_pathConnectedSpace_iff {X : Type*} [TopologicalSpace X] :
    PathConnectedSpace (NonemptyCompacts X) ↔
      Nonempty X ∧ ∀ A B : NonemptyCompacts X, Nonempty (Path A B) := by
  rw [pathConnectedSpace_iff, NonemptyCompacts.nonempty_iff]
  rfl

/-- Characterization of a `Path A B` in `NonemptyCompacts X` via endpoint conditions and
$\varepsilon$-$\delta$ continuity with respect to `hausdorffMetric`. -/
theorem path_nonemptyCompacts_iff_hausdorffMetric {X : Type*} [MetricSpace X]
    {A B : NonemptyCompacts X} {f : I → NonemptyCompacts X} :
    (∃ γ : Path A B, (γ : I → NonemptyCompacts X) = f) ↔
      f 0 = A ∧ f 1 = B ∧
        ∀ t₀ : I, ∀ ε > 0, ∃ δ > 0, ∀ t : I,
          |((t : ℝ) - t₀)| < δ → hausdorffMetric (f t₀) (f t) < ε := by
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨γ.source, γ.target, fun t₀ ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp γ.continuous t₀ ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [hausdorffMetric_eq_dist, dist_comm]
    exact hcont t (by simpa [Subtype.dist_eq, Real.dist_eq] using ht)
  · rintro ⟨h0, h1, hcont⟩
    have hf : Continuous f := by
      rw [Metric.continuous_iff]
      intro t₀ ε hε
      obtain ⟨δ, hδ, h⟩ := hcont t₀ ε hε
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      rw [dist_comm, ← hausdorffMetric_eq_dist]
      exact h t (by simpa [Subtype.dist_eq, Real.dist_eq] using ht)
    exact ⟨⟨⟨f, hf⟩, h0, h1⟩, rfl⟩

/-- Continuity consequence for a path `γ : Path A B` in `NonemptyCompacts X`: for any `t₀ : I`
and `ε > 0`, for `t` sufficiently close to `t₀`, `hausdorffMetric (γ t₀) (γ t) < ε` and every
`x ∈ γ t` satisfies `pointSetDist x (γ t₀) < ε`. -/
theorem path_pointSetDist_lt {X : Type*} [MetricSpace X]
    {A B : NonemptyCompacts X} (γ : Path A B) (t₀ : I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : I, |((t : ℝ) - t₀)| < δ →
      hausdorffMetric (γ t₀) (γ t) < ε ∧ ∀ x ∈ γ t, pointSetDist x (γ t₀) < ε := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp γ.continuous t₀ ε hε
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hdist : hausdorffMetric (γ t₀) (γ t) < ε := by
    rw [hausdorffMetric_eq_dist, dist_comm]
    exact hcont t (by simpa [Subtype.dist_eq, Real.dist_eq] using ht)
  refine ⟨hdist, fun x hx ↦ ?_⟩
  have hx1 : pointSetDist x (γ t₀) ≤ directedHausdorffDist (γ t) (γ t₀) :=
    pointSetDist_le_directedHausdorffDist hx
  have hx2 : directedHausdorffDist (γ t) (γ t₀) ≤ hausdorffMetric (γ t₀) (γ t) := by
    rw [hausdorffMetric_def]
    exact le_max_right _ _
  exact (hx1.trans hx2).trans_lt hdist

end Definition

/-! ### Planar Helpers -/

section PlanarHelpers

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
private lemma pt2_zero (x y : ℝ) : pt2 x y 0 = x :=
  rfl

@[simp]
private lemma pt2_one (x y : ℝ) : pt2 x y 1 = y :=
  rfl

private lemma pt2_plane (p : EuclideanSpace ℝ (Fin 2)) : pt2 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

private lemma continuous_pt2_pair : Continuous (fun z : ℝ × ℝ ↦ pt2 z.1 z.2) := by
  change Continuous (fun z : ℝ × ℝ ↦ WithLp.toLp 2 ![z.1, z.2])
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]

private lemma dist_plane (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  have hsq : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rw [← hsq, Real.sqrt_sq dist_nonneg]

private lemma dist_plane_le_abs_add_abs (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ≤ |p 0 - q 0| + |p 1 - q 1| := by
  rw [dist_plane]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  rw [← sq_abs (p 0 - q 0), ← sq_abs (p 1 - q 1)]
  nlinarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]

private lemma norm_pt2_pair (r : ℝ) (hr : 0 ≤ r) : ‖pt2 r 0‖ = r := by
  have hsq : ‖pt2 r 0‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, pt2_zero, pt2_one]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (pt2 r 0)), hsq, Real.sqrt_sq hr]

private lemma norm_basis1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
  norm_pt2_pair 1 zero_le_one

private lemma abs_sub_clamp_le {a b a' b' x : ℝ} (hx : x ∈ Icc a b) (ha' : a' ≤ b') :
    |x - min b' (max a' x)| ≤ max |a - a'| |b - b'| := by
  rcases le_total x a' with hxa' | ha'x
  · rw [max_eq_left hxa', min_eq_right ha', abs_of_nonpos (sub_nonpos.mpr hxa')]
    have h1 : -(x - a') ≤ a' - a := by linarith [hx.1]
    have h2 : a' - a ≤ |a - a'| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact le_max_of_le_left (h1.trans h2)
  · rcases le_total x b' with hxb' | hb'x
    · rw [max_eq_right ha'x, min_eq_right hxb', sub_self, abs_zero]
      exact le_max_of_le_left (abs_nonneg _)
    · rw [max_eq_right ha'x, min_eq_left hb'x, abs_of_nonneg (sub_nonneg.mpr hb'x)]
      have hle : x - b' ≤ b - b' := sub_le_sub_right hx.2 b'
      exact le_max_of_le_right (hle.trans (le_abs_self _))

end PlanarHelpers

/-! ### Example 2.1.1: Planar Rectangles and Singleton-to-Rectangle Path -/

section PlanarRectExample

/-- The planar rectangle `[x₁, x₂] × [y₁, y₂]` in `EuclideanSpace ℝ (Fin 2)` as a
`NonemptyCompacts`. -/
noncomputable def planarRect (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) where
  carrier :=
    (fun z : ℝ × ℝ ↦ WithLp.toLp 2 ![z.1, z.2]) '' (Icc x₁ x₂ ×ˢ Icc y₁ y₂)
  isCompact' := by
    have hcont : Continuous (fun z : ℝ × ℝ ↦ (WithLp.toLp 2 ![z.1, z.2] :
        EuclideanSpace ℝ (Fin 2))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
        continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  nonempty' :=
    ⟨WithLp.toLp 2 ![x₁, y₁], ⟨(x₁, y₁), ⟨⟨le_rfl, hx⟩, ⟨le_rfl, hy⟩⟩, rfl⟩⟩

/-- Membership characterization for `planarRect`. -/
@[simp]
theorem mem_planarRect_iff {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarRect x₁ x₂ y₁ y₂ hx hy ↔ p 0 ∈ Icc x₁ x₂ ∧ p 1 ∈ Icc y₁ y₂ := by
  change p ∈ (fun z : ℝ × ℝ ↦ (WithLp.toLp 2 ![z.1, z.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Icc x₁ x₂ ×ˢ Icc y₁ y₂) ↔ _
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx', hy'⟩, rfl⟩
    exact ⟨hx', hy'⟩
  · rintro ⟨hx', hy'⟩
    exact ⟨(p 0, p 1), ⟨hx', hy'⟩, pt2_plane p⟩

/-- A degenerate planar rectangle `[x, x] × [y, y]` equals `{WithLp.toLp 2 ![x, y]}`. -/
@[simp]
theorem planarRect_self (x y : ℝ) :
    planarRect x x y y le_rfl le_rfl = {WithLp.toLp 2 ![x, y]} := by
  ext p
  rw [SetLike.mem_coe, mem_planarRect_iff, Icc_self, Icc_self, mem_singleton_iff,
    mem_singleton_iff, SetLike.mem_coe, NonemptyCompacts.mem_singleton]
  constructor
  · rintro ⟨hx, hy⟩
    ext i
    fin_cases i
    · exact hx
    · exact hy
  · rintro rfl
    exact ⟨rfl, rfl⟩

private lemma hausdorffMetric_planarRect_le {x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂' : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hx' : x₁' ≤ x₂') (hy' : y₁' ≤ y₂') :
    hausdorffMetric (planarRect x₁ x₂ y₁ y₂ hx hy) (planarRect x₁' x₂' y₁' y₂' hx' hy') ≤
      max |x₁ - x₁'| |x₂ - x₂'| + max |y₁ - y₁'| |y₂ - y₂'| := by
  rw [hausdorffMetric_eq_hausdorffDist]
  refine Metric.hausdorffDist_le_of_mem_dist
    (add_nonneg (le_max_of_le_left (abs_nonneg _)) (le_max_of_le_left (abs_nonneg _))) ?_ ?_
  · intro p hp
    rw [SetLike.mem_coe, mem_planarRect_iff] at hp
    refine ⟨pt2 (min x₂' (max x₁' (p 0))) (min y₂' (max y₁' (p 1))), ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_planarRect_iff]
      exact ⟨⟨le_min hx' (le_max_left _ _), min_le_left _ _⟩,
        ⟨le_min hy' (le_max_left _ _), min_le_left _ _⟩⟩
    · refine (dist_plane_le_abs_add_abs _ _).trans ?_
      rw [pt2_zero, pt2_one]
      exact add_le_add (abs_sub_clamp_le hp.1 hx') (abs_sub_clamp_le hp.2 hy')
  · intro q hq
    rw [SetLike.mem_coe, mem_planarRect_iff] at hq
    refine ⟨pt2 (min x₂ (max x₁ (q 0))) (min y₂ (max y₁ (q 1))), ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_planarRect_iff]
      exact ⟨⟨le_min hx (le_max_left _ _), min_le_left _ _⟩,
        ⟨le_min hy (le_max_left _ _), min_le_left _ _⟩⟩
    · refine (dist_plane_le_abs_add_abs _ _).trans ?_
      rw [pt2_zero, pt2_one, abs_sub_comm x₁ x₁', abs_sub_comm x₂ x₂',
        abs_sub_comm y₁ y₁', abs_sub_comm y₂ y₂']
      exact add_le_add (abs_sub_clamp_le hq.1 hx) (abs_sub_clamp_le hq.2 hy)

private lemma continuous_planarRect {X : Type*} [TopologicalSpace X]
    {x₁ x₂ y₁ y₂ : X → ℝ}
    (hx₁ : Continuous x₁) (hx₂ : Continuous x₂) (hy₁ : Continuous y₁) (hy₂ : Continuous y₂)
    (hx : ∀ t, x₁ t ≤ x₂ t) (hy : ∀ t, y₁ t ≤ y₂ t) :
    Continuous fun t ↦ planarRect (x₁ t) (x₂ t) (y₁ t) (y₂ t) (hx t) (hy t) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h1 : ∀ᶠ t in nhds t₀, |x₁ t - x₁ t₀| < ε / 4 := by
    simpa [Real.dist_eq] using Metric.continuousAt_iff'.mp hx₁.continuousAt (ε / 4) (by linarith)
  have h2 : ∀ᶠ t in nhds t₀, |x₂ t - x₂ t₀| < ε / 4 := by
    simpa [Real.dist_eq] using Metric.continuousAt_iff'.mp hx₂.continuousAt (ε / 4) (by linarith)
  have h3 : ∀ᶠ t in nhds t₀, |y₁ t - y₁ t₀| < ε / 4 := by
    simpa [Real.dist_eq] using Metric.continuousAt_iff'.mp hy₁.continuousAt (ε / 4) (by linarith)
  have h4 : ∀ᶠ t in nhds t₀, |y₂ t - y₂ t₀| < ε / 4 := by
    simpa [Real.dist_eq] using Metric.continuousAt_iff'.mp hy₂.continuousAt (ε / 4) (by linarith)
  filter_upwards [h1, h2, h3, h4] with t ht₁ ht₂ ht₃ ht₄
  rw [← hausdorffMetric_eq_dist]
  refine (hausdorffMetric_planarRect_le (hx t) (hy t) (hx t₀) (hy t₀)).trans_lt ?_
  have hmax1 : max |x₁ t - x₁ t₀| |x₂ t - x₂ t₀| < ε / 4 := max_lt ht₁ ht₂
  have hmax2 : max |y₁ t - y₁ t₀| |y₂ t - y₂ t₀| < ε / 4 := max_lt ht₃ ht₄
  linarith

/-- Affine deformation path in $\mathcal{H}(\mathbb{R}^2)$ from a singleton `{a}` to the planar
rectangle `[c₁, c₃] × [c₂, c₄]`:
`f(t) = [a₀ + t(c₁ - a₀), a₀ + t(c₃ - a₀)] × [a₁ + t(c₂ - a₁), a₁ + t(c₄ - a₁)]`. -/
noncomputable def singletonToRectPath (a : EuclideanSpace ℝ (Fin 2))
    {c₁ c₂ c₃ c₄ : ℝ} (h13 : c₁ ≤ c₃) (h24 : c₂ ≤ c₄) :
    Path ({a} : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)))
      (planarRect c₁ c₃ c₂ c₄ h13 h24) where
  toFun t :=
    planarRect (a 0 + (t : ℝ) * (c₁ - a 0)) (a 0 + (t : ℝ) * (c₃ - a 0))
      (a 1 + (t : ℝ) * (c₂ - a 1)) (a 1 + (t : ℝ) * (c₄ - a 1))
      (by nlinarith [t.2.1]) (by nlinarith [t.2.1])
  continuous_toFun := by
    refine continuous_planarRect
      (continuous_const.add (continuous_subtype_val.mul continuous_const))
      (continuous_const.add (continuous_subtype_val.mul continuous_const))
      (continuous_const.add (continuous_subtype_val.mul continuous_const))
      (continuous_const.add (continuous_subtype_val.mul continuous_const))
      (fun t ↦ ?_) (fun t ↦ ?_)
    · change a 0 + (t : ℝ) * (c₁ - a 0) ≤ a 0 + (t : ℝ) * (c₃ - a 0)
      nlinarith [t.2.1]
    · change a 1 + (t : ℝ) * (c₂ - a 1) ≤ a 1 + (t : ℝ) * (c₄ - a 1)
      nlinarith [t.2.1]
  source' := by
    ext p
    rw [SetLike.mem_coe, mem_planarRect_iff, SetLike.mem_coe, NonemptyCompacts.mem_singleton]
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    rw [h0]
    simp only [zero_mul, add_zero, Icc_self, mem_singleton_iff]
    constructor
    · rintro ⟨hx, hy⟩
      ext i
      fin_cases i
      · exact hx
      · exact hy
    · rintro rfl
      exact ⟨rfl, rfl⟩
  target' := by
    ext p
    rw [SetLike.mem_coe, mem_planarRect_iff, SetLike.mem_coe, mem_planarRect_iff]
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    rw [h1]
    simp only [one_mul, add_sub_cancel]

/-- Pointwise evaluation formula for `singletonToRectPath`. -/
@[simp, grind =]
theorem singletonToRectPath_apply (a : EuclideanSpace ℝ (Fin 2)) {c₁ c₂ c₃ c₄ : ℝ}
    (h13 : c₁ ≤ c₃) (h24 : c₂ ≤ c₄) (t : I) :
    singletonToRectPath a h13 h24 t =
      planarRect (a 0 + (t : ℝ) * (c₁ - a 0)) (a 0 + (t : ℝ) * (c₃ - a 0))
        (a 1 + (t : ℝ) * (c₂ - a 1)) (a 1 + (t : ℝ) * (c₄ - a 1))
        (by nlinarith [t.2.1]) (by nlinarith [t.2.1]) :=
  rfl

/-- Concrete Figure 6 instantiation of `singletonToRectPath` from `{(0, 1)}` to
`[-5, 4] × [-2, 3]`. -/
noncomputable def fig6SingletonToRectPath :
    Path ({WithLp.toLp 2 ![0, 1]} : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)))
      (planarRect (-5) 4 (-2) 3 (by norm_num) (by norm_num)) :=
  singletonToRectPath (WithLp.toLp 2 ![0, 1]) (by norm_num) (by norm_num)

/-- Explicit time-$t$ rectangle formula `[-5t, 4t] × [1 - 3t, 1 + 2t]` for Figure 6. -/
theorem fig6SingletonToRectPath_apply (t : I) :
    fig6SingletonToRectPath t =
      planarRect (-5 * (t : ℝ)) (4 * (t : ℝ)) (1 - 3 * (t : ℝ)) (1 + 2 * (t : ℝ))
        (by nlinarith [t.2.1]) (by nlinarith [t.2.1]) := by
  ext p
  simp only [fig6SingletonToRectPath, singletonToRectPath_apply, SetLike.mem_coe,
    mem_planarRect_iff]
  change p 0 ∈ Icc (0 + (t : ℝ) * (-5 - 0)) (0 + (t : ℝ) * (4 - 0)) ∧
      p 1 ∈ Icc (1 + (t : ℝ) * (-2 - 1)) (1 + (t : ℝ) * (3 - 1)) ↔
    p 0 ∈ Icc (-5 * (t : ℝ)) (4 * (t : ℝ)) ∧ p 1 ∈ Icc (1 - 3 * (t : ℝ)) (1 + 2 * (t : ℝ))
  constructor <;> rintro ⟨hx, hy⟩ <;> constructor <;> constructor <;>
    linarith [hx.1, hx.2, hy.1, hy.2]

end PlanarRectExample

/-! ### Figure 7(a): Circle and Concentric Dot -/

section CircleAndDot

/-- The unit circle $S(0; 1) = \{x \in \mathbb{R}^2 : \|x\| = 1\}$ as a `NonemptyCompacts`. -/
noncomputable def sphereZeroOne : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) where
  carrier := Metric.sphere 0 1
  isCompact' := isCompact_sphere 0 1
  nonempty' :=
    ⟨WithLp.toLp 2 ![1, 0], by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_basis1⟩

/-- Membership characterization for `sphereZeroOne`. -/
@[simp]
theorem mem_sphereZeroOne_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ sphereZeroOne ↔ ‖p‖ = 1 := by
  change p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ ‖p‖ = 1
  rw [Metric.mem_sphere, dist_zero_right]

private noncomputable def sphereZero (r : ℝ) (hr : 0 ≤ r) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) where
  carrier := Metric.sphere 0 r
  isCompact' := isCompact_sphere 0 r
  nonempty' := ⟨pt2 r 0, by simp [norm_pt2_pair r hr]⟩

private lemma hausdorffMetric_sphereZero_le {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    hausdorffMetric (sphereZero r₁ hr₁) (sphereZero r₂ hr₂) ≤ |r₁ - r₂| := by
  rw [hausdorffMetric_eq_hausdorffDist]
  refine Metric.hausdorffDist_le_of_mem_dist (abs_nonneg _) ?_ ?_
  · intro x hx
    change x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r₁ at hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    rcases eq_or_lt_of_le hr₁ with rfl | hr₁pos
    · have hx0 : x = 0 := norm_eq_zero.mp hx
      refine ⟨pt2 r₂ 0, ?_, ?_⟩
      · change pt2 r₂ 0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r₂
        rw [Metric.mem_sphere, dist_zero_right, norm_pt2_pair r₂ hr₂]
      · rw [hx0, dist_zero_left, norm_pt2_pair r₂ hr₂, zero_sub, abs_neg, abs_of_nonneg hr₂]
    · refine ⟨(r₂ / r₁) • x, ?_, ?_⟩
      · change (r₂ / r₁) • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r₂
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hr₂ hr₁), hx, div_mul_cancel₀ _ hr₁pos.ne']
      · rw [dist_eq_norm, show x - (r₂ / r₁) • x = (1 - r₂ / r₁) • x by
            rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, hx, ← abs_of_pos hr₁pos, ← abs_mul,
          sub_mul, one_mul, abs_of_pos hr₁pos, div_mul_cancel₀ _ hr₁pos.ne']
  · intro y hy
    change y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r₂ at hy
    rw [Metric.mem_sphere, dist_zero_right] at hy
    rcases eq_or_lt_of_le hr₂ with rfl | hr₂pos
    · have hy0 : y = 0 := norm_eq_zero.mp hy
      refine ⟨pt2 r₁ 0, ?_, ?_⟩
      · change pt2 r₁ 0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r₁
        rw [Metric.mem_sphere, dist_zero_right, norm_pt2_pair r₁ hr₁]
      · rw [hy0, dist_zero_left, norm_pt2_pair r₁ hr₁, sub_zero, abs_of_nonneg hr₁]
    · refine ⟨(r₁ / r₂) • y, ?_, ?_⟩
      · change (r₁ / r₂) • y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r₁
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hr₁ hr₂), hy, div_mul_cancel₀ _ hr₂pos.ne']
      · rw [dist_comm, dist_eq_norm, show (r₁ / r₂) • y - y = (r₁ / r₂ - 1) • y by
            rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, hy, ← abs_of_pos hr₂pos, ← abs_mul,
          sub_mul, one_mul, abs_of_pos hr₂pos, div_mul_cancel₀ _ hr₂pos.ne']

private lemma continuous_sphereZero :
    Continuous fun t : I ↦ sphereZero (t : ℝ) t.2.1 := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_)
  rw [NNReal.coe_one, one_mul, ← hausdorffMetric_eq_dist, Subtype.dist_eq, Real.dist_eq]
  exact hausdorffMetric_sphereZero_le t₁.2.1 t₂.2.1

/-- Figure 7(a): continuous path `f(t) = S(0; 1) ∪ S(0; t)` in `NonemptyCompacts` of
`EuclideanSpace ℝ (Fin 2)` from `{0} ∪ S(0; 1)` to `S(0; 1)`. -/
noncomputable def circleAndDotPath :
    Path ({WithLp.toLp 2 ![0, 0]} ⊔ sphereZeroOne) sphereZeroOne where
  toFun t :=
    ⟨⟨Metric.sphere 0 1 ∪ Metric.sphere 0 (t : ℝ),
      (isCompact_sphere 0 1).union (isCompact_sphere 0 (t : ℝ))⟩,
      ⟨WithLp.toLp 2 ![1, 0], Or.inl (by
        rw [Metric.mem_sphere, dist_zero_right]
        exact norm_basis1)⟩⟩
  continuous_toFun := by
    have hfn :
        (fun t : I ↦
          (⟨⟨Metric.sphere 0 1 ∪ Metric.sphere 0 (t : ℝ),
            (isCompact_sphere 0 1).union (isCompact_sphere 0 (t : ℝ))⟩,
            ⟨WithLp.toLp 2 ![1, 0], Or.inl (by
              rw [Metric.mem_sphere, dist_zero_right]
              exact norm_basis1)⟩⟩ :
            NonemptyCompacts (EuclideanSpace ℝ (Fin 2)))) =
          fun t : I ↦ sphereZeroOne ⊔ sphereZero (t : ℝ) t.2.1 := by
      funext t
      ext1
      rfl
    rw [hfn]
    exact NonemptyCompacts.lipschitz_sup.continuous.comp
      (continuous_const.prodMk continuous_sphereZero)
  source' := by
    ext p
    have h0 : (WithLp.toLp 2 ![(0 : ℝ), 0]) = 0 := by
      ext i
      fin_cases i <;> rfl
    have hcz : ((0 : I) : ℝ) = 0 := rfl
    change p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ((0 : I) : ℝ) ↔
      p ∈ ({WithLp.toLp 2 ![(0 : ℝ), 0]} ⊔ sphereZeroOne :
        NonemptyCompacts (EuclideanSpace ℝ (Fin 2)))
    rw [mem_union, hcz, Metric.sphere_zero, mem_singleton_iff]
    change p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∨ p = 0 ↔
      p = WithLp.toLp 2 ![(0 : ℝ), 0] ∨ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    rw [h0, or_comm]
  target' := by
    ext p
    have hco : ((1 : I) : ℝ) = 1 := rfl
    change p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ((1 : I) : ℝ) ↔
      p ∈ sphereZeroOne
    rw [hco, union_self]
    rfl

/-- Carrier-set formula `f(t) = S(0; 1) ∪ S(0; t)` for `circleAndDotPath`. -/
@[simp, grind =]
theorem circleAndDotPath_apply (t : I) :
    (circleAndDotPath t : Set (EuclideanSpace ℝ (Fin 2))) =
      Metric.sphere 0 1 ∪ Metric.sphere 0 (t : ℝ) :=
  rfl

/-- Membership characterization for `circleAndDotPath`. -/
theorem mem_circleAndDotPath_iff (t : I) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ circleAndDotPath t ↔ ‖p‖ = 1 ∨ ‖p‖ = (t : ℝ) := by
  change p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↔ _
  simp

end CircleAndDot

/-! ### Figure 7(b): Closed Unit Disk Deformed into the Unit Circle -/

section AnnulusToCircle

/-- The closed unit disk $\overline{B(0; 1)} = \{x \in \mathbb{R}^2 : \|x\| \le 1\}$ as a
`NonemptyCompacts`. -/
noncomputable def closedUnitDisk : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) where
  carrier := Metric.closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  nonempty' := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- Membership characterization for `closedUnitDisk`. -/
@[simp]
theorem mem_closedUnitDisk_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closedUnitDisk ↔ ‖p‖ ≤ 1 := by
  change p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ ‖p‖ ≤ 1
  rw [Metric.mem_closedBall, dist_zero_right]

private noncomputable def annulusCompact (t : I) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) where
  carrier := Metric.closedBall 0 1 \ Metric.ball 0 (t : ℝ)
  isCompact' := (isCompact_closedBall 0 1).diff Metric.isOpen_ball
  nonempty' := ⟨pt2 1 0, by
    refine ⟨?_, ?_⟩
    · simp [Metric.mem_closedBall, dist_zero_right, norm_pt2_pair 1 zero_le_one]
    · simp only [Metric.mem_ball, dist_zero_right, norm_pt2_pair 1 zero_le_one, not_lt]
      exact t.2.2⟩

private lemma hausdorffMetric_annulusCompact_le (t₁ t₂ : I) :
    hausdorffMetric (annulusCompact t₁) (annulusCompact t₂) ≤ |((t₁ : ℝ) - t₂)| := by
  rw [hausdorffMetric_eq_hausdorffDist]
  have step : ∀ s₁ s₂ : I, ∀ x ∈ annulusCompact s₁,
      ∃ y ∈ annulusCompact s₂, dist x y ≤ |((s₁ : ℝ) - s₂)| := by
    intro s₁ s₂ x hx
    change x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.ball 0 (s₁ : ℝ) at hx
    rw [mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hx
    rcases le_or_gt (s₂ : ℝ) ‖x‖ with hle | hlt
    · refine ⟨x, ?_, by simp⟩
      change x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.ball 0 (s₂ : ℝ)
      rw [mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt]
      exact ⟨hx.1, hle⟩
    · rcases eq_or_lt_of_le (norm_nonneg x) with hnorm0 | hnormpos
      · have hx0 : x = 0 := norm_eq_zero.mp hnorm0.symm
        have hs1 : (s₁ : ℝ) = 0 := le_antisymm (by linarith [hx.2, hnorm0]) s₁.2.1
        refine ⟨pt2 (s₂ : ℝ) 0, ?_, ?_⟩
        · change pt2 (s₂ : ℝ) 0 ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.ball 0 (s₂ : ℝ)
          rw [mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
            norm_pt2_pair _ s₂.2.1, not_lt]
          exact ⟨s₂.2.2, le_rfl⟩
        · rw [hx0, dist_zero_left, norm_pt2_pair _ s₂.2.1, hs1, zero_sub, abs_neg,
            abs_of_nonneg s₂.2.1]
      · refine ⟨((s₂ : ℝ) / ‖x‖) • x, ?_, ?_⟩
        · change ((s₂ : ℝ) / ‖x‖) • x ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.ball 0 (s₂ : ℝ)
          rw [mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg s₂.2.1 (norm_nonneg x)),
            div_mul_cancel₀ _ hnormpos.ne', not_lt]
          exact ⟨s₂.2.2, le_rfl⟩
        · rw [dist_eq_norm, show x - ((s₂ : ℝ) / ‖x‖) • x = (1 - (s₂ : ℝ) / ‖x‖) • x by
              rw [sub_smul, one_smul],
            norm_smul, Real.norm_eq_abs, ← abs_of_pos hnormpos, ← abs_mul,
            sub_mul, one_mul, abs_of_pos hnormpos, div_mul_cancel₀ _ hnormpos.ne']
          rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hlt)),
            abs_of_nonpos (sub_nonpos.mpr (le_of_lt (hx.2.trans_lt hlt)))]
          linarith [hx.2]
  refine Metric.hausdorffDist_le_of_mem_dist (abs_nonneg _)
    (fun x hx ↦ step t₁ t₂ x hx) (fun y hy ↦ ?_)
  obtain ⟨x, hx, hxy⟩ := step t₂ t₁ y hy
  exact ⟨x, hx, by rwa [abs_sub_comm] at hxy⟩

/-- Figure 7(b): continuous path `f(t) = closedBall 0 1 \ ball 0 t` in `NonemptyCompacts` of
`EuclideanSpace ℝ (Fin 2)` from `closedUnitDisk` to `sphereZeroOne`. -/
noncomputable def annulusToCirclePath : Path closedUnitDisk sphereZeroOne where
  toFun t :=
    ⟨⟨Metric.closedBall 0 1 \ Metric.ball 0 (t : ℝ),
      (isCompact_closedBall 0 1).diff Metric.isOpen_ball⟩,
      ⟨WithLp.toLp 2 ![1, 0], by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right, norm_basis1]
        · rw [Metric.mem_ball, dist_zero_right, norm_basis1, not_lt]
          exact t.2.2⟩⟩
  continuous_toFun := by
    have hfn :
        (fun t : I ↦
          (⟨⟨Metric.closedBall 0 1 \ Metric.ball 0 (t : ℝ),
            (isCompact_closedBall 0 1).diff Metric.isOpen_ball⟩,
            ⟨WithLp.toLp 2 ![1, 0], by
              refine ⟨?_, ?_⟩
              · rw [Metric.mem_closedBall, dist_zero_right, norm_basis1]
              · rw [Metric.mem_ball, dist_zero_right, norm_basis1, not_lt]
                exact t.2.2⟩⟩ :
            NonemptyCompacts (EuclideanSpace ℝ (Fin 2)))) = annulusCompact := by
      funext t
      ext1
      rfl
    rw [hfn]
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_)
    rw [NNReal.coe_one, one_mul, ← hausdorffMetric_eq_dist, Subtype.dist_eq, Real.dist_eq]
    exact hausdorffMetric_annulusCompact_le t₁ t₂
  source' := by
    ext p
    have hcz : ((0 : I) : ℝ) = 0 := rfl
    change p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.ball 0 ((0 : I) : ℝ) ↔
      p ∈ closedUnitDisk
    rw [hcz, Metric.ball_zero, sdiff_empty]
    rfl
  target' := by
    ext p
    have hco : ((1 : I) : ℝ) = 1 := rfl
    change p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.ball 0 ((1 : I) : ℝ) ↔
      p ∈ sphereZeroOne
    rw [mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
      hco, not_lt, mem_sphereZeroOne_iff]
    exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- Carrier-set formula `f(t) = closedBall 0 1 \ ball 0 t` for `annulusToCirclePath`. -/
@[simp, grind =]
theorem annulusToCirclePath_apply (t : I) :
    (annulusToCirclePath t : Set (EuclideanSpace ℝ (Fin 2))) =
      Metric.closedBall 0 1 \ Metric.ball 0 (t : ℝ) :=
  rfl

/-- Membership characterization for `annulusToCirclePath`. -/
theorem mem_annulusToCirclePath_iff (t : I) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ annulusToCirclePath t ↔ (t : ℝ) ≤ ‖p‖ ∧ ‖p‖ ≤ 1 := by
  change p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↔ _
  simp [mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, and_comm]

end AnnulusToCircle

/-! ### Figure 7(c): Square Deformed into a Nine-Point Grid -/

section SquareToNinePoints

/-- The square `[0, 3]^2 = [0, 3] × [0, 3]` in `EuclideanSpace ℝ (Fin 2)` as a
`NonemptyCompacts`. -/
noncomputable def squareZeroThree : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
  planarRect 0 3 0 3 (by norm_num) (by norm_num)

/-- The nine-point grid `{0, 1, 2}^2` in `EuclideanSpace ℝ (Fin 2)` as a `NonemptyCompacts`. -/
noncomputable def nineGridPoints : NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) where
  carrier :=
    ⋃ i ∈ ({0, 1, 2} : Finset ℕ), ⋃ j ∈ ({0, 1, 2} : Finset ℕ),
      ({WithLp.toLp 2 ![(i : ℝ), (j : ℝ)]} : Set (EuclideanSpace ℝ (Fin 2)))
  isCompact' :=
    (Finset.finite_toSet _).isCompact_biUnion fun _ _ ↦
      (Finset.finite_toSet _).isCompact_biUnion fun _ _ ↦ isCompact_singleton
  nonempty' :=
    ⟨WithLp.toLp 2 ![(0 : ℝ), (0 : ℝ)], by
      simp only [mem_iUnion, mem_singleton_iff, exists_prop]
      refine ⟨0, by simp, 0, by simp, ?_⟩
      ext i
      fin_cases i <;> simp⟩

/-- Membership characterization for `nineGridPoints`. -/
@[simp]
theorem mem_nineGridPoints_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ nineGridPoints ↔
      ∃ i ∈ ({0, 1, 2} : Finset ℕ), ∃ j ∈ ({0, 1, 2} : Finset ℕ),
        p = WithLp.toLp 2 ![(i : ℝ), (j : ℝ)] := by
  change p ∈ (⋃ i ∈ ({0, 1, 2} : Finset ℕ), ⋃ j ∈ ({0, 1, 2} : Finset ℕ),
      ({WithLp.toLp 2 ![(i : ℝ), (j : ℝ)]} : Set (EuclideanSpace ℝ (Fin 2)))) ↔ _
  simp only [mem_iUnion, mem_singleton_iff, exists_prop]

private def gridIndexSet : Finset (ℕ × ℕ) :=
  ({0, 1, 2} : Finset ℕ) ×ˢ ({0, 1, 2} : Finset ℕ)

private lemma gridIndexSet_nonempty : gridIndexSet.Nonempty :=
  ⟨(0, 0), by simp [gridIndexSet]⟩

private lemma mem_finset_sup'_iff {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → NonemptyCompacts α) (x : α) :
    x ∈ s.sup' hs f ↔ ∃ i ∈ s, x ∈ f i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp
  | cons a s' ha hs' ih =>
    rw [Finset.sup'_cons hs']
    change x ∈ f a ∨ x ∈ s'.sup' hs' f ↔ _
    rw [ih]
    simp

private lemma continuous_finset_sup' {X α ι : Type*} [TopologicalSpace X] [MetricSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → NonemptyCompacts α)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun t ↦ s.sup' hs (fun i ↦ f i t) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s' ha hs' ih =>
    have hne : (Finset.cons a s' ha).Nonempty := Finset.cons_nonempty _
    have hcons : (fun t ↦ (Finset.cons a s' ha).sup' hne (fun i ↦ f i t)) =
        fun t ↦ f a t ⊔ s'.sup' hs' (fun i ↦ f i t) := by
      funext t
      exact Finset.sup'_cons hs' _
    rw [hcons]
    exact NonemptyCompacts.lipschitz_sup.continuous.comp
      ((hf a (Finset.mem_cons_self a s')).prodMk
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

private lemma interval_zero_three_iff {x : ℝ} :
    x ∈ Icc (0 : ℝ) 3 ↔ ∃ i ∈ ({0, 1, 2} : Finset ℕ), x ∈ Icc (i : ℝ) (i + 1) := by
  constructor
  · rintro ⟨hx0, hx3⟩
    rcases le_or_gt x 1 with hx1 | hx1
    · exact ⟨0, by simp, by norm_num; linarith, by norm_num; linarith⟩
    · rcases le_or_gt x 2 with hx2 | hx2
      · exact ⟨1, by simp, by norm_num; linarith, by norm_num; linarith⟩
      · exact ⟨2, by simp, by norm_num; linarith, by norm_num; linarith⟩
  · rintro ⟨i, hi, hlo, hhi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> constructor <;> norm_num at hlo hhi ⊢ <;> linarith

private noncomputable def gridUnion (t : I) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin 2)) :=
  gridIndexSet.sup' gridIndexSet_nonempty fun ij ↦
    planarRect ij.1 (ij.1 + (1 - (t : ℝ))) ij.2 (ij.2 + (1 - (t : ℝ)))
      (by linarith [t.2.2]) (by linarith [t.2.2])

private lemma mem_gridUnion_iff (t : I) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gridUnion t ↔
      ∃ i ∈ ({0, 1, 2} : Finset ℕ), ∃ j ∈ ({0, 1, 2} : Finset ℕ),
        p 0 ∈ Icc (i : ℝ) (i + (1 - (t : ℝ))) ∧ p 1 ∈ Icc (j : ℝ) (j + (1 - (t : ℝ))) := by
  rw [gridUnion, mem_finset_sup'_iff]
  simp only [gridIndexSet, Finset.mem_product, mem_planarRect_iff, Prod.exists]
  exact ⟨fun ⟨i, j, ⟨hi, hj⟩, hp0, hp1⟩ ↦ ⟨i, hi, j, hj, hp0, hp1⟩,
    fun ⟨i, hi, j, hj, hp0, hp1⟩ ↦ ⟨i, j, ⟨hi, hj⟩, hp0, hp1⟩⟩

/-- Figure 7(c): continuous path from `[0, 3]^2` to `{0, 1, 2}^2` obtained by shrinking the nine
unit subsquares `[i, i + (1 - t)] × [j, j + (1 - t)]` as `t` runs from `0` to `1`. -/
noncomputable def squareToNinePointsPath : Path squareZeroThree nineGridPoints where
  toFun t :=
    (({0, 1, 2} : Finset ℕ) ×ˢ ({0, 1, 2} : Finset ℕ)).sup'
      ⟨(0, 0), by simp⟩ fun ij ↦
        planarRect ij.1 (ij.1 + (1 - (t : ℝ))) ij.2 (ij.2 + (1 - (t : ℝ)))
          (by linarith [t.2.2]) (by linarith [t.2.2])
  continuous_toFun := by
    refine continuous_finset_sup' gridIndexSet gridIndexSet_nonempty
      (fun ij (t : I) ↦
        planarRect (ij.1 : ℝ) ((ij.1 : ℝ) + (1 - (t : ℝ)))
          (ij.2 : ℝ) ((ij.2 : ℝ) + (1 - (t : ℝ)))
          (by linarith [t.2.2]) (by linarith [t.2.2]))
      (fun ij _ ↦ continuous_planarRect
        continuous_const (continuous_const.add (continuous_const.sub continuous_subtype_val))
        continuous_const (continuous_const.add (continuous_const.sub continuous_subtype_val))
        (fun t ↦ by
          change (ij.1 : ℝ) ≤ (ij.1 : ℝ) + (1 - (t : ℝ))
          linarith [t.2.2])
        (fun t ↦ by
          change (ij.2 : ℝ) ≤ (ij.2 : ℝ) + (1 - (t : ℝ))
          linarith [t.2.2]))
  source' := by
    ext p
    change p ∈ gridUnion 0 ↔ p ∈ squareZeroThree
    rw [mem_gridUnion_iff, squareZeroThree, mem_planarRect_iff]
    have hcz : ((0 : I) : ℝ) = 0 := rfl
    simp only [hcz, sub_zero]
    constructor
    · rintro ⟨i, hi, j, hj, hp0, hp1⟩
      exact ⟨interval_zero_three_iff.mpr ⟨i, hi, hp0⟩,
        interval_zero_three_iff.mpr ⟨j, hj, hp1⟩⟩
    · rintro ⟨hp0, hp1⟩
      obtain ⟨i, hi, hpi⟩ := interval_zero_three_iff.mp hp0
      obtain ⟨j, hj, hpj⟩ := interval_zero_three_iff.mp hp1
      exact ⟨i, hi, j, hj, hpi, hpj⟩
  target' := by
    ext p
    change p ∈ gridUnion 1 ↔ p ∈ nineGridPoints
    rw [mem_gridUnion_iff, mem_nineGridPoints_iff]
    have hco : ((1 : I) : ℝ) = 1 := rfl
    simp only [hco, sub_self, add_zero, Icc_self, mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, j, hj, hp0, hp1⟩
      refine ⟨i, hi, j, hj, ?_⟩
      ext k
      fin_cases k
      · exact hp0
      · exact hp1
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact ⟨i, hi, j, hj, rfl, rfl⟩

/-- Union-of-squares formula for `squareToNinePointsPath`. -/
@[simp, grind =]
theorem squareToNinePointsPath_apply (t : I) :
    (squareToNinePointsPath t : Set (EuclideanSpace ℝ (Fin 2))) =
      ⋃ i ∈ ({0, 1, 2} : Finset ℕ), ⋃ j ∈ ({0, 1, 2} : Finset ℕ),
        (planarRect i (i + (1 - (t : ℝ))) j (j + (1 - (t : ℝ)))
          (by linarith [t.2.2]) (by linarith [t.2.2]) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  ext p
  change p ∈ gridUnion t ↔ _
  rw [mem_gridUnion_iff]
  simp only [mem_iUnion, SetLike.mem_coe, mem_planarRect_iff, exists_prop]

end SquareToNinePoints

end Papers.arxiv_2201_06369
