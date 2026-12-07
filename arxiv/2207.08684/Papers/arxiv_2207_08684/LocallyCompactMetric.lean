module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v4, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2207_08684.PreIntegration

/-!
# Pre-Integration Space of a Locally Compact Metric Space

This module formalizes Theorem 8.3 from Section 8 of Petrakis and Zeuner,
*Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng measure theory*:
the canonical metric inequality `(x ≢ y ↔ 0 < dist x y)`, locally compact metric spaces
with a modulus of local compactness, the space `SuppFun` of functions with compact support
uniformly continuous on bounded sets, the construction of the pre-integration space
`lcmsPreIntegrationSpace` from a positive linear functional, and a counterexample showing
that `lcmsPreIntegrationSpace` does not satisfy `PreIntegrationSpace.UnrepairedPIS5`.

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.metricSetoid`,
  `Papers.arxiv_2207_08684.BishopMeasure.metricInequality`,
  `Papers.arxiv_2207_08684.BishopMeasure.metric_equiv_iff`,
  `Papers.arxiv_2207_08684.BishopMeasure.metric_neq_def`,
  `Papers.arxiv_2207_08684.BishopMeasure.metric_neq_iff`,
  `Papers.arxiv_2207_08684.BishopMeasure.metric_isTight`
- `Papers.arxiv_2207_08684.BishopMeasure.LocallyCompactModulusSpace`,
  `Papers.arxiv_2207_08684.BishopMeasure.SuppFun`,
  `Papers.arxiv_2207_08684.BishopMeasure.suppFun_vanish_of_notMem`,
  `Papers.arxiv_2207_08684.BishopMeasure.exists_sep_iff_infDist_pos`,
  `Papers.arxiv_2207_08684.BishopMeasure.SuppFun.uniformContinuousOn_of_isBounded`,
  `Papers.arxiv_2207_08684.BishopMeasure.SuppFun.abs`,
  `Papers.arxiv_2207_08684.BishopMeasure.SuppFun.cutOne`,
  `Papers.arxiv_2207_08684.BishopMeasure.cutoffBall`
- `Papers.arxiv_2207_08684.BishopMeasure.suppPartialFun`,
  `Papers.arxiv_2207_08684.BishopMeasure.suppPartialFunFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.lcmsPreIntegrationSpace`
- `Papers.arxiv_2207_08684.BishopMeasure.realLCMS`,
  `Papers.arxiv_2207_08684.BishopMeasure.realTwoPoint_nonzero`,
  `Papers.arxiv_2207_08684.BishopMeasure.lcms_unrepaired_pis5_false`

## Source correspondence

`PetrakisZeuner.tex` (Section 8, lines 2487–2535):
- Modulus of local compactness and `C^{supp}(X)` (lines 2487–2513):
  `metricSetoid`, `metricInequality`, `LocallyCompactModulusSpace`, `SuppFun`,
  `suppFun_vanish_of_notMem`, `exists_sep_iff_infDist_pos`,
  `SuppFun.uniformContinuousOn_of_isBounded`, `cutoffBall`, `suppPartialFun`,
  `suppPartialFunFamily`.
- Theorem 8.3 (lines 2516–2535): `lcmsPreIntegrationSpace`.

## Formalization Notes

Because Definition 8.2 (`PetrakisZeuner.tex:2449-2456`) omits the non-negativity hypothesis on the
sequence `κ : ℕ+ → I` in `(PIS_5)`, Theorem 8.3 fails `PreIntegrationSpace.UnrepairedPIS5` even for
a two-point Dirac-sum measure `μ f = f 0 + f 1` on `ℝ` (`lcms_unrepaired_pis5_false`).
-/

public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe u

/-! ### 1. Canonical Metric Inequality -/

/-- The equality setoid on a metric space `X`. -/
@[expose, instance_reducible]
def metricSetoid (X : Type u) : Setoid X :=
  eqSetoid X

/-- The canonical metric inequality `0 < dist x y` on `(X, metricSetoid X)`. -/
@[expose, instance_reducible]
def metricInequality (X : Type u) [MetricSpace X] : @Inequality X (metricSetoid X) :=
  @Inequality.mk X (metricSetoid X)
    { p : X × X | 0 < dist p.1 p.2 }
    (fun h ↦ by
      change 0 < dist _ _ at h ⊢
      rwa [dist_comm])
    (fun h hne ↦ by
      have heq : _ = _ := (eqSetoid_r _ _).mp h
      subst heq
      simp at hne)
    (fun hx hy h ↦ by
      have hx' : _ = _ := (eqSetoid_r _ _).mp hx
      have hy' : _ = _ := (eqSetoid_r _ _).mp hy
      rwa [← hx', ← hy'])

/-- Equivalence in `metricSetoid X` coincides with propositional equality. -/
@[grind =] lemma metric_equiv_iff {X : Type u} (x y : X) : (metricSetoid X).r x y ↔ x = y :=
  Iff.rfl

/-- Definitional characterization of the metric inequality `x ≢ y` as `0 < dist x y`. -/
lemma metric_neq_def {X : Type u} [MetricSpace X] (x y : X) :
    (@Neq X (metricSetoid X) (metricInequality X) x y) ↔ 0 < dist x y := by
  rw [@neq_def X (metricSetoid X) (metricInequality X)]
  exact Iff.rfl

/-- The canonical metric inequality coincides with `x ≠ y`. -/
@[simp, grind =] lemma metric_neq_iff {X : Type u} [MetricSpace X] (x y : X) :
    (@Neq X (metricSetoid X) (metricInequality X) x y) ↔ x ≠ y := by
  rw [metric_neq_def]
  exact dist_pos

/-- The canonical metric inequality is tight: `¬ (x ≢ y) → x ≈ y`. -/
lemma metric_isTight (X : Type u) [MetricSpace X] :
    @IsTight X (metricSetoid X) (metricInequality X) :=
  @IsTight.mk X (metricSetoid X) (metricInequality X) fun {x y} h ↦ by
    rw [metric_neq_iff, not_not] at h
    exact (metric_equiv_iff x y).mpr h

/-! ### 2. Locally Compact Metric Spaces with a Modulus and `SuppFun` -/

/-- A locally compact metric space with a modulus of local compactness `(X, d, x₀, (K_n), κ)`:
a metric space `X` equipped with a basepoint `base`, a sequence `cpt` of compact sets, and a
modulus `modulus : ℕ → ℕ` such that every integer-radius closed ball `{x | dist x base ≤ n}`
is contained in `cpt (modulus n)`. -/
structure LocallyCompactModulusSpace (X : Type u) [MetricSpace X] where
  /-- The basepoint `x₀ : X`. -/
  base : X
  /-- Sequence `(K_n)_{n ∈ ℕ}` of compact subsets of `X`. -/
  cpt : ℕ → Set X
  /-- Each `cpt n` is compact. -/
  isCompact_cpt : ∀ n : ℕ, IsCompact (cpt n)
  /-- Modulus of local compactness `κ : ℕ → ℕ`. -/
  modulus : ℕ → ℕ
  /-- Every closed ball `{x | dist x base ≤ n}` lies in `cpt (modulus n)`. -/
  ball_subset : ∀ n : ℕ, { x : X | dist x base ≤ (n : ℝ) } ⊆ cpt (modulus n)

namespace LocallyCompactModulusSpace

/-- Every compact set `L.cpt m` is closed in `X`. -/
lemma isClosed_cpt {X : Type u} [MetricSpace X] (L : LocallyCompactModulusSpace X) (m : ℕ) :
    IsClosed (L.cpt m) :=
  (L.isCompact_cpt m).isClosed

/-- Every `L.cpt m` is contained in `{x | dist x L.base ≤ R}` for some `R : ℕ`. -/
theorem exists_nat_ball_superset {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (m : ℕ) :
    ∃ R : ℕ, L.cpt m ⊆ { x : X | dist x L.base ≤ (R : ℝ) } := by
  obtain ⟨r, hr⟩ := (L.isCompact_cpt m).isBounded.subset_closedBall L.base
  obtain ⟨R, hR⟩ := exists_nat_ge r
  refine ⟨R, fun x hx ↦ ?_⟩
  exact le_trans (Metric.mem_closedBall.mp (hr hx)) hR

end LocallyCompactModulusSpace

/-- If `f : X → ℝ` vanishes whenever `x` is bounded away from `L.cpt m` by some `c > 0`,
then `f` vanishes at every point outside `L.cpt m`. -/
theorem suppFun_vanish_of_notMem {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (m : ℕ) (f : X → ℝ)
    (hsupp : ∀ x : X, (∃ c : ℝ, 0 < c ∧ ∀ y ∈ L.cpt m, c ≤ dist x y) → f x = 0)
    {x : X} (hx : x ∉ L.cpt m) : f x = 0 := by
  have hopen : IsOpen (L.cpt m)ᶜ := (L.isClosed_cpt m).isOpen_compl
  obtain ⟨c, hc, hball⟩ := Metric.isOpen_iff.mp hopen x hx
  refine hsupp x ⟨c, hc, fun y hy ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  rw [dist_comm] at hlt
  exact hball hlt hy

/-- Whenever `L.cpt m` is nonempty, positive separation from `L.cpt m` is equivalent to
strict positivity of `Metric.infDist x (L.cpt m)`. -/
theorem exists_sep_iff_infDist_pos {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (m : ℕ) (hne : (L.cpt m).Nonempty) (x : X) :
    (∃ c : ℝ, 0 < c ∧ ∀ y ∈ L.cpt m, c ≤ dist x y) ↔
      0 < Metric.infDist x (L.cpt m) := by
  constructor
  · rintro ⟨c, hc, hdist⟩
    exact lt_of_lt_of_le hc ((Metric.le_infDist hne).mpr fun _ hy ↦ hdist _ hy)
  · intro hpos
    exact ⟨Metric.infDist x (L.cpt m), hpos,
      fun _ hy ↦ (Metric.le_infDist hne).mp le_rfl hy⟩

/-- A real-valued function on `X` that is uniformly continuous on every closed ball
`{x | dist x L.base ≤ n}` and vanishes at points bounded away from some `L.cpt m`. -/
@[ext]
structure SuppFun {X : Type u} [MetricSpace X] (L : LocallyCompactModulusSpace X) where
  /-- The underlying real-valued function on `X`. -/
  toFun : X → ℝ
  /-- Uniform continuity on every integer-radius closed ball around `L.base`. -/
  uniformContinuousOn_ball :
    ∀ n : ℕ, UniformContinuousOn toFun { x : X | dist x L.base ≤ (n : ℝ) }
  /-- Support condition: `toFun` vanishes away from some compact `L.cpt m`. -/
  exists_support :
    ∃ m : ℕ, ∀ x : X, (∃ c : ℝ, 0 < c ∧ ∀ y ∈ L.cpt m, c ≤ dist x y) → toFun x = 0

namespace SuppFun

section Basic
variable {X : Type u} [MetricSpace X] {L : LocallyCompactModulusSpace X}

/-- Coercion of a `SuppFun` to its underlying real-valued function. -/
instance instFunLike : FunLike (SuppFun L) X ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Coercion of `SuppFun.mk` simplifies to its underlying function. -/
@[simp] lemma coe_mk (f : X → ℝ)
    (huc : ∀ n : ℕ, UniformContinuousOn f { x : X | dist x L.base ≤ (n : ℝ) })
    (hsupp : ∃ m : ℕ, ∀ x : X, (∃ c : ℝ, 0 < c ∧ ∀ y ∈ L.cpt m, c ≤ dist x y) → f x = 0) :
    ((SuppFun.mk f huc hsupp : SuppFun L) : X → ℝ) = f := rfl

/-- `f.toFun` simplifies to the function coercion `⇑f`. -/
@[simp] lemma toFun_eq_coe (f : SuppFun L) : f.toFun = f := rfl

/-- Pointwise extensionality characterization for `SuppFun`. -/
lemma ext_apply {f g : SuppFun L} : f = g ↔ ∀ x : X, f x = g x :=
  DFunLike.ext_iff

/-- Every `f : SuppFun L` vanishes outside some compact set `L.cpt m`. -/
theorem exists_support_notMem (f : SuppFun L) :
    ∃ m : ℕ, ∀ x : X, x ∉ L.cpt m → f x = 0 := by
  obtain ⟨m, hm⟩ := f.exists_support
  exact ⟨m, fun x hx ↦ suppFun_vanish_of_notMem L m f hm hx⟩

/-- Every `f : SuppFun L` is uniformly continuous on every bounded subset `B : Set X`. -/
theorem uniformContinuousOn_of_isBounded (f : SuppFun L) {B : Set X}
    (hB : Bornology.IsBounded B) : UniformContinuousOn f B := by
  obtain ⟨r, hr⟩ := hB.subset_closedBall L.base
  obtain ⟨n, hn⟩ := exists_nat_ge r
  exact (f.uniformContinuousOn_ball n).mono fun x hx ↦
    le_trans (Metric.mem_closedBall.mp (hr hx)) hn

/-- Every `f : SuppFun L` is globally uniformly continuous on `X`. -/
theorem uniformContinuous (f : SuppFun L) : UniformContinuous f := by
  obtain ⟨m, hm⟩ := f.exists_support_notMem
  obtain ⟨R, hR⟩ := L.exists_nat_ball_superset m
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (f.uniformContinuousOn_ball (R + 1)) ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x y hxy ↦ ?_⟩
  have hxyδ : dist x y < δ := lt_of_lt_of_le hxy (min_le_left _ _)
  have hxy1 : dist x y < 1 := lt_of_lt_of_le hxy (min_le_right _ _)
  by_cases hxy_ball : dist x L.base ≤ (R + 1 : ℝ) ∧ dist y L.base ≤ (R + 1 : ℝ)
  · exact huc x (by push_cast; exact hxy_ball.1) y (by push_cast; exact hxy_ball.2) hxyδ
  · have hnotR : (R : ℝ) < dist x L.base ∧ (R : ℝ) < dist y L.base := by
      have h1 := dist_triangle x y L.base
      have h2 := dist_triangle y x L.base
      rw [dist_comm y x] at h2
      rcases not_and_or.mp hxy_ball with hx | hy <;> push Not at * <;>
        constructor <;> linarith
    have hfx : f x = 0 := hm x fun hmem ↦ not_le_of_gt hnotR.1 (hR hmem)
    have hfy : f y = 0 := hm y fun hmem ↦ not_le_of_gt hnotR.2 (hR hmem)
    simpa [hfx, hfy] using hε

/-- Every `f : SuppFun L` is continuous on `X`. -/
@[continuity, fun_prop]
theorem continuous (f : SuppFun L) : Continuous f :=
  f.uniformContinuous.continuous

private lemma abs_max0_sub_le (a b : ℝ) : |max (0 : ℝ) a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
    exact le_trans (by linarith) (le_abs_self (a - b))
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
    exact le_trans (by linarith) (neg_le_abs (a - b))
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_min1_sub_le (a b : ℝ) : |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
  rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
  · rw [min_eq_right ha, min_eq_right hb]
  · rw [min_eq_right ha, min_eq_left hb]
    rw [abs_of_nonpos (sub_nonpos.mpr ha), neg_sub]
    exact le_trans (by linarith) (neg_le_abs (a - b))
  · rw [min_eq_left ha, min_eq_right hb]
    rw [abs_of_nonneg (sub_nonneg.mpr hb)]
    exact le_trans (by linarith) (le_abs_self (a - b))
  · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma uniformContinuousOn_comp_lipschitz1 {g : ℝ → ℝ}
    (hg : ∀ a b : ℝ, |g a - g b| ≤ |a - b|) {f : X → ℝ} {s : Set X}
    (hf : UniformContinuousOn f s) : UniformContinuousOn (fun x ↦ g (f x)) s := by
  rw [Metric.uniformContinuousOn_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := hf ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hg (f x) (f y)) (by simpa only [Real.dist_eq] using huc x hx y hy hxy)

private lemma uniformContinuousOn_add_fun {f g : X → ℝ} {s : Set X}
    (hf : UniformContinuousOn f s) (hg : UniformContinuousOn g s) :
    UniformContinuousOn (fun x ↦ f x + g x) s := by
  rw [Metric.uniformContinuousOn_iff] at hf hg ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, huf⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hug⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy hxy ↦ ?_⟩
  have hfxy := huf x hx y hy (lt_of_lt_of_le hxy (min_le_left _ _))
  have hgxy := hug x hx y hy (lt_of_lt_of_le hxy (min_le_right _ _))
  rw [Real.dist_eq] at hfxy hgxy ⊢
  have htri : |(f x + g x) - (f y + g y)| ≤ |f x - f y| + |g x - g y| := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      abs_add_le (f x - f y) (g x - g y)
  linarith

private lemma uniformContinuousOn_smul_fun (a : ℝ) {f : X → ℝ} {s : Set X}
    (hf : UniformContinuousOn f s) : UniformContinuousOn (fun x ↦ a * f x) s := by
  rw [Metric.uniformContinuousOn_iff] at hf ⊢
  intro ε hε
  by_cases ha : a = 0
  · refine ⟨1, zero_lt_one, fun x _ y _ _ ↦ ?_⟩
    simpa [ha] using hε
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    obtain ⟨δ, hδ, huf⟩ := hf (ε / |a|) (div_pos hε ha_pos)
    refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
    have hfxy := huf x hx y hy hxy
    rw [Real.dist_eq] at hfxy ⊢
    have hmul : |a * f x - a * f y| = |a| * |f x - f y| := by
      rw [← mul_sub, abs_mul]
    rw [hmul]
    exact (lt_div_iff₀' ha_pos).mp hfxy

private lemma exists_support_add (f g : SuppFun L) :
    ∃ m : ℕ, ∀ x : X, (∃ c : ℝ, 0 < c ∧ ∀ y ∈ L.cpt m, c ≤ dist x y) → f x + g x = 0 := by
  obtain ⟨m₁, hm₁⟩ := f.exists_support
  obtain ⟨m₂, hm₂⟩ := g.exists_support
  obtain ⟨R₁, hR₁⟩ := L.exists_nat_ball_superset m₁
  obtain ⟨R₂, hR₂⟩ := L.exists_nat_ball_superset m₂
  refine ⟨L.modulus (max R₁ R₂), fun x ⟨c, hc, hdist⟩ ↦ ?_⟩
  have hf0 : f x = 0 := hm₁ x ⟨c, hc, fun y hy ↦ by
    have hy1 : dist y L.base ≤ ((max R₁ R₂ : ℕ) : ℝ) :=
      le_trans (hR₁ hy) (Nat.cast_le.mpr (le_max_left R₁ R₂))
    exact hdist y (L.ball_subset (max R₁ R₂) hy1)⟩
  have hg0 : g x = 0 := hm₂ x ⟨c, hc, fun y hy ↦ by
    have hy2 : dist y L.base ≤ ((max R₁ R₂ : ℕ) : ℝ) :=
      le_trans (hR₂ hy) (Nat.cast_le.mpr (le_max_right R₁ R₂))
    exact hdist y (L.ball_subset (max R₁ R₂) hy2)⟩
  rw [hf0, hg0, add_zero]

/-- Scalar multiplication `a • f` on `SuppFun L`. -/
instance instSMulReal : SMul ℝ (SuppFun L) where
  smul a f :=
    { toFun := fun x ↦ a * f x
      uniformContinuousOn_ball := fun n ↦ by
        exact uniformContinuousOn_smul_fun a (f.uniformContinuousOn_ball n)
      exists_support := by
        obtain ⟨m, hm⟩ := f.exists_support
        refine ⟨m, fun x hx ↦ ?_⟩
        have hfx : f x = 0 := hm x hx
        rw [hfx, mul_zero] }

/-- Evaluation of scalar multiplication on `SuppFun L`. -/
@[simp, grind =] lemma smul_apply (a : ℝ) (f : SuppFun L) (x : X) : (a • f) x = a * f x := rfl

/-- Coercion of scalar multiplication on `SuppFun L`. -/
@[simp] lemma coe_smul (a : ℝ) (f : SuppFun L) :
    ((a • f : SuppFun L) : X → ℝ) = fun x ↦ a * f x := rfl

/-- Additive commutative monoid structure on `SuppFun L`. -/
instance instAddCommMonoid : AddCommMonoid (SuppFun L) where
  add f g :=
    { toFun := fun x ↦ f x + g x
      uniformContinuousOn_ball := fun n ↦ by
        exact uniformContinuousOn_add_fun (f.uniformContinuousOn_ball n)
          (g.uniformContinuousOn_ball n)
      exists_support := by exact exists_support_add f g }
  zero :=
    { toFun := fun _ ↦ 0
      uniformContinuousOn_ball := fun _ ↦ by
        exact Metric.uniformContinuousOn_iff.mpr fun ε hε ↦
          ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ by simpa⟩
      exists_support := ⟨0, fun _ _ ↦ rfl⟩ }
  add_assoc f g h := by ext x; exact add_assoc (f x) (g x) (h x)
  zero_add f := by ext x; exact zero_add (f x)
  add_zero f := by ext x; exact add_zero (f x)
  nsmul n f := (n : ℝ) • f
  nsmul_zero f := by ext x; change ((0 : ℕ) : ℝ) * f x = 0; simp
  nsmul_succ n f := by
    ext x
    change ((n + 1 : ℕ) : ℝ) * f x = (n : ℝ) * f x + f x
    push_cast
    ring
  add_comm f g := by ext x; exact add_comm (f x) (g x)

/-- Evaluation of `0 : SuppFun L`. -/
@[simp, grind =] lemma zero_apply (x : X) : (0 : SuppFun L) x = 0 := rfl

/-- Coercion of `0 : SuppFun L`. -/
@[simp] lemma coe_zero : ((0 : SuppFun L) : X → ℝ) = 0 := rfl

/-- Evaluation of `f + g` in `SuppFun L`. -/
@[simp, grind =] lemma add_apply (f g : SuppFun L) (x : X) : (f + g) x = f x + g x := rfl

/-- Coercion of `f + g` in `SuppFun L`. -/
@[simp] lemma coe_add (f g : SuppFun L) : ((f + g : SuppFun L) : X → ℝ) = f + g := rfl

/-- Pointwise evaluation of a finite sum in `SuppFun L`. -/
@[simp, grind =] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → SuppFun L) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Pointwise absolute value `|f|` on `SuppFun L`. -/
@[expose] def abs (f : SuppFun L) : SuppFun L where
  toFun x := |f x|
  uniformContinuousOn_ball n := by
    exact uniformContinuousOn_comp_lipschitz1 abs_abs_sub_abs_le_abs_sub
      (f.uniformContinuousOn_ball n)
  exists_support := by
    obtain ⟨m, hm⟩ := f.exists_support
    refine ⟨m, fun x hx ↦ ?_⟩
    have hfx : f x = 0 := hm x hx
    rw [hfx, abs_zero]

/-- Evaluation of `SuppFun.abs`. -/
@[simp, grind =] lemma abs_apply (f : SuppFun L) (x : X) : f.abs x = |f x| := rfl

/-- Coercion of `SuppFun.abs`. -/
@[simp] lemma coe_abs (f : SuppFun L) : (f.abs : X → ℝ) = fun x ↦ |f x| := rfl

/-- Pointwise truncation `min (f x) 1` on `SuppFun L`. -/
@[expose] def cutOne (f : SuppFun L) : SuppFun L where
  toFun x := min (f x) 1
  uniformContinuousOn_ball n := by
    exact uniformContinuousOn_comp_lipschitz1
      (fun a b ↦ by simpa only [min_comm] using abs_min1_sub_le a b)
      (f.uniformContinuousOn_ball n)
  exists_support := by
    obtain ⟨m, hm⟩ := f.exists_support
    refine ⟨m, fun x hx ↦ ?_⟩
    have hfx : f x = 0 := hm x hx
    rw [hfx]
    norm_num

/-- Evaluation of `SuppFun.cutOne`. -/
@[simp, grind =] lemma cutOne_apply (f : SuppFun L) (x : X) : f.cutOne x = min (f x) 1 := rfl

/-- Coercion of `SuppFun.cutOne`. -/
@[simp] lemma coe_cutOne (f : SuppFun L) : (f.cutOne : X → ℝ) = fun x ↦ min (f x) 1 := rfl

end Basic

end SuppFun

/-- Explicit continuous cutoff function on `L`, equal to `1` on `{x | dist x L.base ≤ R}`,
bounded in `[0, 1]`, and supported in `L.cpt (L.modulus (R + 2))`. -/
@[expose] def cutoffBall {X : Type u} [MetricSpace X] (L : LocallyCompactModulusSpace X) (R : ℕ) :
    SuppFun L where
  toFun x := max 0 (min 1 ((R + 1 : ℝ) - dist x L.base))
  uniformContinuousOn_ball _ := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε, hε, fun x _ y _ hxy ↦ ?_⟩
    rw [Real.dist_eq]
    have hlip : ∀ a b : ℝ, |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b ↦
      le_trans (SuppFun.abs_max0_sub_le _ _) (SuppFun.abs_min1_sub_le a b)
    have hdiff : |((R + 1 : ℝ) - dist x L.base) - ((R + 1 : ℝ) - dist y L.base)| ≤ dist x y := by
      have h1 : ((R + 1 : ℝ) - dist x L.base) - ((R + 1 : ℝ) - dist y L.base) =
          dist y L.base - dist x L.base := by ring
      rw [h1, dist_comm x y]
      exact abs_dist_sub_le y x L.base
    exact lt_of_le_of_lt (le_trans (hlip _ _) hdiff) hxy
  exists_support := by
    refine ⟨L.modulus (R + 2), fun x ⟨c, hc, hdist⟩ ↦ ?_⟩
    have hout : (R + 2 : ℝ) < dist x L.base := by
      by_contra hle
      push Not at hle
      have hxmem : x ∈ L.cpt (L.modulus (R + 2)) :=
        L.ball_subset (R + 2) (by simpa using hle)
      have hcc := hdist x hxmem
      rw [dist_self] at hcc
      linarith
    have hmin : min (1 : ℝ) ((R + 1 : ℝ) - dist x L.base) ≤ 0 :=
      le_trans (min_le_right _ _) (by linarith)
    exact max_eq_left hmin

/-- Evaluation of `cutoffBall L R`. -/
@[simp, grind =] lemma cutoffBall_apply {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (R : ℕ) (x : X) :
    cutoffBall L R x = max 0 (min 1 ((R + 1 : ℝ) - dist x L.base)) := rfl

/-- Coercion of `cutoffBall L R`. -/
@[simp] lemma coe_cutoffBall {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (R : ℕ) :
    (cutoffBall L R : X → ℝ) = fun x ↦ max 0 (min 1 ((R + 1 : ℝ) - dist x L.base)) := rfl

/-- `cutoffBall L R` is everywhere non-negative. -/
lemma cutoffBall_nonneg {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (R : ℕ) (x : X) :
    0 ≤ cutoffBall L R x :=
  le_max_left (0 : ℝ) (min 1 ((R + 1 : ℝ) - dist x L.base))

/-- `cutoffBall L R` is everywhere bounded above by `1`. -/
lemma cutoffBall_le_one {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (R : ℕ) (x : X) :
    cutoffBall L R x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 ((R + 1 : ℝ) - dist x L.base))

/-- `cutoffBall L R` equals `1` on `{x | dist x L.base ≤ R}`. -/
lemma cutoffBall_eq_one {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (R : ℕ) {x : X} (hx : dist x L.base ≤ (R : ℝ)) :
    cutoffBall L R x = 1 := by
  rw [cutoffBall_apply]
  have h1 : (1 : ℝ) ≤ (R + 1 : ℝ) - dist x L.base := by linarith
  rw [min_eq_left h1]
  norm_num

/-- `cutoffBall L R` vanishes when `(R + 1 : ℝ) ≤ dist x L.base`. -/
lemma cutoffBall_vanish {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (R : ℕ) {x : X} (hx : (R + 1 : ℝ) ≤ dist x L.base) :
    cutoffBall L R x = 0 := by
  rw [cutoffBall_apply]
  have h1 : min (1 : ℝ) ((R + 1 : ℝ) - dist x L.base) ≤ 0 :=
    le_trans (min_le_right _ _) (by linarith)
  exact max_eq_left h1

/-- `cutoffBall L R` vanishes outside `L.cpt (L.modulus (R + 2))`. -/
lemma cutoffBall_eq_zero_of_notMem {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (R : ℕ) {x : X}
    (hx : x ∉ L.cpt (L.modulus (R + 2))) : cutoffBall L R x = 0 := by
  refine cutoffBall_vanish L R ?_
  by_contra hlt
  push Not at hlt
  exact hx (L.ball_subset (R + 2)
    (show dist x L.base ≤ ((R + 2 : ℕ) : ℝ) by push_cast; linarith))

/-! ### 3. Partial Function Family and Pre-Integration Space (Theorem 8.3) -/

section PreIntegrationConstruction

/-- View `f : SuppFun L` as a total real-valued `PartialFun` over `(X, metricSetoid X)`. -/
@[expose] def suppPartialFun {X : Type u} [MetricSpace X] (L : LocallyCompactModulusSpace X)
    (f : SuppFun L) : @PartialFun.{u, u, 0} X ℝ (metricSetoid X) _ :=
  @PartialFun.mk X ℝ (metricSetoid X) _
    (@BishopSubset.univ X (metricSetoid X))
    (fun x ↦ f x)
    (fun {x y} h ↦ by
      have hxy : x = y := (metric_equiv_iff x y).mp h
      rw [hxy])

/-- Domain of `suppPartialFun L f`. -/
@[simp] lemma suppPartialFun_dom {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (f : SuppFun L) :
    @PartialFun.dom X ℝ (metricSetoid X) _ (suppPartialFun L f) =
      @BishopSubset.univ X (metricSetoid X) := rfl

/-- Evaluation of `suppPartialFun L f`. -/
@[simp, grind =] lemma suppPartialFun_toFun {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (f : SuppFun L)
    (x : @BishopSubset.Carrier X (metricSetoid X) (@BishopSubset.univ X (metricSetoid X))) :
    @PartialFun.toFun X ℝ (metricSetoid X) _ (suppPartialFun L f) x = f x := rfl

/-- Every `suppPartialFun L f` is strongly extensional with respect to `metricInequality X`. -/
theorem suppPartialFun_isSE {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (f : SuppFun L) :
    @PartialFun.IsStronglyExtensional X ℝ (metricSetoid X) _
      (metricInequality X) _ (suppPartialFun L f) := by
  let _ := L.base
  rw [@PartialFun.isStronglyExtensional_iff X ℝ (metricSetoid X) _ (metricInequality X) _]
  intro a b hab
  change f a ≢ f b at hab
  rw [real_neq_iff] at hab
  let xa : X := a
  let xb : X := b
  change @Neq X (metricSetoid X) (metricInequality X) xa xb
  rw [metric_neq_iff]
  exact fun h ↦ hab (congrArg f h)

/-- The `SuppFun L`-indexed family `Supp(X, ℝ)` of total strongly extensional partial functions. -/
@[expose] def suppPartialFunFamily {X : Type u} [MetricSpace X] (L : LocallyCompactModulusSpace X) :
    @PartialFunFamily.{u, u, u, 0} (SuppFun L) X ℝ
      (eqSetoid (SuppFun L)) (metricSetoid X) _ :=
  @PartialFunFamily.mk (SuppFun L) X ℝ (eqSetoid (SuppFun L)) (metricSetoid X) _
    (@SubsetFamily.constFamily (SuppFun L) X
      (eqSetoid (SuppFun L)) (metricSetoid X) (@BishopSubset.univ X (metricSetoid X)))
    (fun f x ↦ f x)
    (fun _ {a b} h ↦ by
      have hab : a = b := (metric_equiv_iff a b).mp h
      rw [hab])
    (fun {f g} h a ↦ by
      have hfg : f = g := (eqSetoid_r f g).mp h
      subst hfg
      exact Setoid.refl (f a))

/-- Domain family of `suppPartialFunFamily L`. -/
@[simp] lemma suppPartialFunFamily_domFamily {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) :
    @PartialFunFamily.domFamily (SuppFun L) X ℝ
      (eqSetoid (SuppFun L)) (metricSetoid X) _ (suppPartialFunFamily L) =
      @SubsetFamily.constFamily (SuppFun L) X
        (eqSetoid (SuppFun L)) (metricSetoid X) (@BishopSubset.univ X (metricSetoid X)) := rfl

/-- Component partial function of `suppPartialFunFamily L`. -/
@[simp] lemma suppPartialFunFamily_partialFun {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (f : SuppFun L) :
    @PartialFunFamily.partialFun (SuppFun L) X ℝ
      (eqSetoid (SuppFun L)) (metricSetoid X) _ (suppPartialFunFamily L) f =
      suppPartialFun L f := rfl

/-- Component application of `suppPartialFunFamily L`. -/
@[simp, grind =] lemma suppPartialFunFamily_apply {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (f : SuppFun L)
    (x : @BishopSubset.Carrier X (metricSetoid X) (@BishopSubset.univ X (metricSetoid X))) :
    @PartialFunFamily.apply (SuppFun L) X ℝ
      (eqSetoid (SuppFun L)) (metricSetoid X) _ (suppPartialFunFamily L) f x = f x := rfl

/-- `suppPartialFunFamily L` is strongly extensional. -/
theorem suppPartialFunFamily_isSE {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) :
    @PartialFunFamily.IsStronglyExtensional (SuppFun L) X ℝ
      (eqSetoid (SuppFun L)) (metricSetoid X) _ (metricInequality X) _
      (suppPartialFunFamily L) :=
  @PartialFunFamily.IsStronglyExtensional.mk (SuppFun L) X ℝ
    (eqSetoid (SuppFun L)) (metricSetoid X) _ (metricInequality X) _ _
    fun f ↦ by
      rw [suppPartialFunFamily_partialFun]
      exact suppPartialFun_isSE L f

/-- `suppPartialFunFamily L` is a set of partial functions over `eqSetoid (SuppFun L)`. -/
theorem suppPartialFunFamily_isSet {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) :
    @PartialFunFamily.IsPartialFunSet (SuppFun L) X ℝ
      (eqSetoid (SuppFun L)) (metricSetoid X) _ (suppPartialFunFamily L) := by
  refine @PartialFunFamily.IsPartialFunSet.mk (SuppFun L) X ℝ
    (eqSetoid (SuppFun L)) (metricSetoid X) _ _ fun {f g} h ↦ ?_
  refine (eqSetoid_r f g).mpr ?_
  ext x
  rw [suppPartialFunFamily_partialFun, suppPartialFunFamily_partialFun] at h
  obtain ⟨b, hb, hval⟩ := (@partialFun_real_le_iff X (metricSetoid X) _ _).mp h.1 x
  let b' : X := b
  have hb' : (metricSetoid X).r b' x := hb
  have hbx : b' = x := (metric_equiv_iff (X := X) b' x).mp hb'
  have hval' : g b' = f x := hval
  rw [hbx] at hval'
  exact hval'.symm

private lemma integral_mono {X : Type u} [MetricSpace X] (L : LocallyCompactModulusSpace X)
    (μ : SuppFun L → ℝ)
    (hlin_add : ∀ f g : SuppFun L, μ (f + g) = μ f + μ g)
    (hlin_smul : ∀ (a : ℝ) (f : SuppFun L), μ (a • f) = a * μ f)
    (hpos : ∀ f : SuppFun L, (∀ x : X, 0 ≤ f x) → 0 ≤ μ f)
    {f g : SuppFun L} (hfg : ∀ x : X, f x ≤ g x) : μ f ≤ μ g := by
  have hdiff : ∀ x : X, 0 ≤ (g + (-1 : ℝ) • f) x := fun x ↦ by
    simp only [SuppFun.add_apply, SuppFun.smul_apply]
    linarith [hfg x]
  have h0 := hpos (g + (-1 : ℝ) • f) hdiff
  rw [hlin_add, hlin_smul] at h0
  linarith

private lemma integral_sum_range {X : Type u} [MetricSpace X] (L : LocallyCompactModulusSpace X)
    (μ : SuppFun L → ℝ)
    (hlin_add : ∀ f g : SuppFun L, μ (f + g) = μ f + μ g)
    (hlin_smul : ∀ (a : ℝ) (f : SuppFun L), μ (a • f) = a * μ f)
    (g : ℕ → SuppFun L) (N : ℕ) :
    μ (∑ k ∈ Finset.range N, g k) = ∑ k ∈ Finset.range N, μ (g k) := by
  have hzero : μ 0 = 0 := by
    have h := hlin_smul 0 0
    have hz : (0 : ℝ) • (0 : SuppFun L) = 0 := by ext x; simp
    rw [hz, zero_mul] at h
    exact h
  induction N with
  | zero => simp [hzero]
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, hlin_add, ih]

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun n := n.natPred
  left_inv n := by simp [PNat.natPred]
  right_inv n := Subtype.ext (Nat.sub_add_cancel n.pos)

/-- Theorem 8.3: a positive, non-zero linear functional `μ` on `SuppFun L` induces a
`PreIntegrationSpace` over `(X, metricSetoid X, metricInequality X)`. -/
@[expose] noncomputable def lcmsPreIntegrationSpace {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (μ : SuppFun L → ℝ)
    (hlin_add : ∀ f g : SuppFun L, μ (f + g) = μ f + μ g)
    (hlin_smul : ∀ (a : ℝ) (f : SuppFun L), μ (a • f) = a * μ f)
    (hpos : ∀ f : SuppFun L, (∀ x : X, 0 ≤ f x) → 0 ≤ μ f)
    (hnonzero : ∃ f : SuppFun L, 0 < μ f) :
    @PreIntegrationSpace.{u, u, u} X (SuppFun L)
      (metricSetoid X) (metricInequality X) (eqSetoid (SuppFun L)) ⟨L.base⟩ :=
  @PreIntegrationSpace.mk X (SuppFun L)
    (metricSetoid X) (metricInequality X) (eqSetoid (SuppFun L)) ⟨L.base⟩
    (suppPartialFunFamily L)
    (suppPartialFunFamily_isSE L)
    (suppPartialFunFamily_isSet L)
    (· • ·)
    (· + ·)
    SuppFun.abs
    SuppFun.cutOne
    μ
    (fun {f g} h ↦ by rw [(eqSetoid_r f g).mp h])
    (fun f a ↦ by
      rw [@partialFun_real_equiv_iff_forall_exists X (metricSetoid X)]
      refine ⟨fun x ↦ ⟨x, @Setoid.refl X (metricSetoid X) _, rfl⟩,
        fun x ↦ ⟨x, @Setoid.refl X (metricSetoid X) _, rfl⟩⟩)
    (fun f a ↦ hlin_smul a f)
    (fun f g ↦ by
      rw [@partialFun_real_equiv_iff_forall_exists X (metricSetoid X)]
      constructor
      · intro p
        rcases p with ⟨⟨a, b⟩, hab⟩
        let a' : X := a
        let b' : X := b
        have hab' : (metricSetoid X).r a' b' := hab
        have hp : a' = b' := (metric_equiv_iff (X := X) a' b').mp hab'
        refine ⟨a, @Setoid.refl X (metricSetoid X) _, ?_⟩
        change (f + g) a' = f a' + g b'
        rw [SuppFun.add_apply, hp]
      · intro x
        exact ⟨⟨(x, x), @Setoid.refl X (metricSetoid X) _⟩, @Setoid.refl X (metricSetoid X) _, rfl⟩)
    (fun f g ↦ hlin_add f g)
    (fun f ↦ by
      rw [@partialFun_real_equiv_iff_forall_exists X (metricSetoid X)]
      refine ⟨fun x ↦ ⟨x, @Setoid.refl X (metricSetoid X) _, rfl⟩,
        fun x ↦ ⟨x, @Setoid.refl X (metricSetoid X) _, rfl⟩⟩)
    (fun f ↦ by
      rw [@partialFun_real_equiv_iff_forall_exists X (metricSetoid X)]
      constructor
      · intro p
        rcases p with ⟨⟨a, b⟩, _⟩
        exact ⟨a, @Setoid.refl X (metricSetoid X) _, rfl⟩
      · intro x
        exact ⟨⟨(x, x), @Setoid.refl X (metricSetoid X) _⟩, @Setoid.refl X (metricSetoid X) _, rfl⟩)
    (fun f κ hnonneg l hl hli ↦ by
      have hκ_nonneg : ∀ (n : ℕ+) (x : X), 0 ≤ κ n x := fun n x ↦
        (@PartialFun.isNonneg_iff X (metricSetoid X)
          (suppPartialFun L (κ n))).mp (hnonneg n) x
      obtain ⟨m, hm⟩ := f.exists_support_notMem
      obtain ⟨R, hR⟩ := L.exists_nat_ball_superset m
      let v : SuppFun L := cutoffBall L R
      have hv_nonneg : 0 ≤ μ v := hpos v (cutoffBall_nonneg L R)
      let ε : ℝ := (μ f - l) / (2 * (μ v + 1))
      have hden : 0 < 2 * (μ v + 1) := by linarith
      have hε : 0 < ε := div_pos (sub_pos.mpr hli) hden
      have hεv : ε * μ v < μ f - l := by
        have hmul : ε * (2 * (μ v + 1)) = μ f - l := div_mul_cancel₀ _ hden.ne'
        nlinarith
      by_contra hcon
      have hno_pt : ∀ x : X, ¬ ∃ s : ℝ, HasSum (fun n : ℕ+ ↦ κ n x) s ∧ s < f x := by
        intro x ⟨s, hs, hsf⟩
        refine hcon ⟨⟨fun _ ↦ x, fun _ _ ↦ @Setoid.refl X (metricSetoid X) _⟩,
          x, @Setoid.refl X (metricSetoid X) _, s, hs, hsf⟩
      have hcov : L.cpt m ⊆ ⋃ N : ℕ,
          { x : X | f x - ε < (∑ k ∈ Finset.range N, κ (natEquivPNat k)) x } := by
        intro x hx
        rw [Set.mem_iUnion]
        let b : ℕ → ℝ := fun k ↦ κ (natEquivPNat k) x
        have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := fun k ↦ hκ_nonneg _ x
        by_cases hsum : Summable b
        · have hsum_pnat : Summable (fun n : ℕ+ ↦ κ n x) :=
            (Equiv.summable_iff natEquivPNat).mp hsum
          have hs_ge : f x ≤ ∑' n : ℕ+, κ n x := by
            by_contra hlt
            push Not at hlt
            exact hno_pt x ⟨∑' n : ℕ+, κ n x, hsum_pnat.hasSum, hlt⟩
          have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, b k)
              Filter.atTop (nhds (∑' n : ℕ+, κ n x)) := by
            have hhas : HasSum b (∑' n : ℕ+, κ n x) :=
              (Equiv.hasSum_iff natEquivPNat).mpr hsum_pnat.hasSum
            exact hhas.tendsto_sum_nat
          have hlt_eps : f x - ε < ∑' n : ℕ+, κ n x := by linarith
          obtain ⟨N, hN⟩ :=
            Filter.eventually_atTop.mp ((tendsto_order.mp htend).1 (f x - ε) hlt_eps)
          exact ⟨N, by simpa [b] using hN N le_rfl⟩
        · by_contra hnot
          push Not at hnot
          exact hsum (summable_of_sum_range_le hb_nonneg fun N ↦ by simpa [b] using hnot N)
      have hopen : ∀ N : ℕ,
          IsOpen { x : X | f x - ε < (∑ k ∈ Finset.range N, κ (natEquivPNat k)) x } := fun N ↦
        isOpen_lt (f.continuous.sub continuous_const)
          (∑ k ∈ Finset.range N, κ (natEquivPNat k)).continuous
      obtain ⟨t, ht⟩ := (L.isCompact_cpt m).elim_finite_subcover _ hopen hcov
      let N₀ : ℕ := t.sup id
      have hU_mono : ∀ {N M : ℕ}, N ≤ M →
          { x : X | f x - ε < (∑ k ∈ Finset.range N, κ (natEquivPNat k)) x } ⊆
          { x : X | f x - ε < (∑ k ∈ Finset.range M, κ (natEquivPNat k)) x } := by
        intro N M hNM x hx
        have hsum_le : (∑ k ∈ Finset.range N, κ (natEquivPNat k)) x ≤
            (∑ k ∈ Finset.range M, κ (natEquivPNat k)) x := by
          simp only [SuppFun.sum_apply]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM)
            fun k _ _ ↦ hκ_nonneg _ x
        exact lt_of_lt_of_le hx hsum_le
      have hpt_cpt : ∀ x ∈ L.cpt m,
          f x - ε < (∑ k ∈ Finset.range N₀, κ (natEquivPNat k)) x := by
        intro x hx
        obtain ⟨N, hNt, hxN⟩ := Set.mem_iUnion₂.mp (ht hx)
        exact hU_mono (Finset.le_sup (f := id) hNt) hxN
      let G : SuppFun L := (∑ k ∈ Finset.range N₀, κ (natEquivPNat k)) + ε • v
      have hle_G : ∀ x : X, f x ≤ G x := by
        intro x
        by_cases hx : x ∈ L.cpt m
        · have hv1 : v x = 1 := cutoffBall_eq_one L R (hR hx)
          have hlt := hpt_cpt x hx
          simp only [G, SuppFun.add_apply, SuppFun.smul_apply, hv1, mul_one]
          linarith
        · have hfx0 : f x = 0 := hm x hx
          have hs0 : 0 ≤ (∑ k ∈ Finset.range N₀, κ (natEquivPNat k)) x := by
            rw [SuppFun.sum_apply]
            exact Finset.sum_nonneg fun k _ ↦ hκ_nonneg _ x
          have hv0 : 0 ≤ ε * v x := mul_nonneg hε.le (cutoffBall_nonneg L R x)
          simp only [G, SuppFun.add_apply, SuppFun.smul_apply, hfx0]
          linarith
      have hμ_le : μ f ≤ μ G := integral_mono L μ hlin_add hlin_smul hpos hle_G
      have hμ_G : μ G = (∑ k ∈ Finset.range N₀, μ (κ (natEquivPNat k))) + ε * μ v := by
        dsimp [G]
        rw [hlin_add, hlin_smul, integral_sum_range L μ hlin_add hlin_smul]
      have hhas_nat : HasSum (fun k : ℕ ↦ μ (κ (natEquivPNat k))) l :=
        (Equiv.hasSum_iff natEquivPNat).mpr hl
      have hsum_le_l : ∑ k ∈ Finset.range N₀, μ (κ (natEquivPNat k)) ≤ l :=
        sum_le_hasSum (Finset.range N₀)
          (fun k _ ↦ hpos (κ (natEquivPNat k)) (hκ_nonneg _)) hhas_nat
      linarith)
    (by
      obtain ⟨f₀, hf₀⟩ := hnonzero
      refine ⟨(μ f₀)⁻¹ • f₀, ?_⟩
      rw [hlin_smul, inv_mul_cancel₀ hf₀.ne'])
    (fun f ↦ by
      obtain ⟨m, hm⟩ := f.exists_support_notMem
      obtain ⟨M, hM⟩ := (L.isCompact_cpt m).bddAbove_image f.continuous.continuousOn
      obtain ⟨N, hN⟩ := exists_nat_ge (max M 1)
      let N' : ℕ+ := ⟨max N 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
      refine tendsto_const_nhds.congr'
        (Filter.eventually_atTop.mpr ⟨N', fun n hn ↦ congrArg μ ?_⟩)
      symm
      have hnN : (N : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_left N 1) hn
      have hle_n : ∀ x : X, f x ≤ (n : ℝ) := fun x ↦ by
        by_cases hx : x ∈ L.cpt m
        · exact le_trans (hM ⟨x, hx, rfl⟩) (le_trans (le_max_left M 1) (le_trans hN hnN))
        · rw [hm x hx]
          exact Nat.cast_nonneg n
      ext x
      change (n : ℝ) * min ((n : ℝ)⁻¹ * f x) 1 = f x
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
      rw [mul_min_of_nonneg _ _ hn_pos.le, mul_inv_cancel_left₀ hn_pos.ne', mul_one,
        min_eq_left (hle_n x)])
    (fun f ↦ by
      obtain ⟨m, hm⟩ := f.exists_support_notMem
      obtain ⟨R, hR⟩ := L.exists_nat_ball_superset m
      let v : SuppFun L := cutoffBall L R
      have hv_nonneg : 0 ≤ μ v := hpos v (cutoffBall_nonneg L R)
      have hle : ∀ n : ℕ+, 0 ≤ μ ((n : ℝ)⁻¹ • ((n : ℝ) • f.abs).cutOne) ∧
          μ ((n : ℝ)⁻¹ • ((n : ℝ) • f.abs).cutOne) ≤ (n : ℝ)⁻¹ * μ v := fun n ↦ by
        have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
        refine ⟨hpos _ fun x ↦ ?_, ?_⟩
        · change 0 ≤ (n : ℝ)⁻¹ * min ((n : ℝ) * |f x|) 1
          exact mul_nonneg hn_nonneg (le_min (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _))
            zero_le_one)
        · rw [← hlin_smul]
          refine integral_mono L μ hlin_add hlin_smul hpos fun x ↦ ?_
          change (n : ℝ)⁻¹ * min ((n : ℝ) * |f x|) 1 ≤ (n : ℝ)⁻¹ * v x
          by_cases hx : x ∈ L.cpt m
          · have hv1 : v x = 1 := cutoffBall_eq_one L R (hR hx)
            rw [hv1]
            exact mul_le_mul_of_nonneg_left (min_le_right _ _) hn_nonneg
          · have hfx0 : f x = 0 := hm x hx
            rw [hfx0, abs_zero, mul_zero, min_eq_left zero_le_one, mul_zero]
            exact mul_nonneg hn_nonneg (cutoffBall_nonneg L R x)
      have hinv : Filter.Tendsto (fun n : ℕ+ ↦ (n : ℝ)⁻¹ * μ v) Filter.atTop (nhds 0) := by
        have h0 : Filter.Tendsto (fun n : ℕ+ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨⟨N + 1, Nat.succ_pos N⟩, fun n hn ↦ ?_⟩
          have hlt : 1 / ε < (n : ℝ) :=
            lt_of_lt_of_le hN (by exact_mod_cast le_trans (Nat.le_succ N) hn)
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
          have hinv_lt : (n : ℝ)⁻¹ < ε := by
            rw [inv_lt_iff_one_lt_mul₀ hn_pos]
            rw [div_lt_iff₀ hε] at hlt
            simpa [mul_comm] using hlt
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          exact hinv_lt
        simpa using h0.mul_const (μ v)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
        (fun n ↦ (hle n).1) (fun n ↦ (hle n).2))

/-- Underlying partial function family of `lcmsPreIntegrationSpace`. -/
@[simp] lemma lcmsPreIntegrationSpace_family {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (μ : SuppFun L → ℝ)
    (hlin_add : ∀ f g : SuppFun L, μ (f + g) = μ f + μ g)
    (hlin_smul : ∀ (a : ℝ) (f : SuppFun L), μ (a • f) = a * μ f)
    (hpos : ∀ f : SuppFun L, (∀ x : X, 0 ≤ f x) → 0 ≤ μ f)
    (hnonzero : ∃ f : SuppFun L, 0 < μ f) :
    @PreIntegrationSpace.family X (SuppFun L)
      (metricSetoid X) (metricInequality X) (eqSetoid (SuppFun L)) ⟨L.base⟩
      (lcmsPreIntegrationSpace L μ hlin_add hlin_smul hpos hnonzero) =
      suppPartialFunFamily L := rfl

/-- Integral functional of `lcmsPreIntegrationSpace`. -/
@[simp] lemma lcmsPreIntegrationSpace_integral {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (μ : SuppFun L → ℝ)
    (hlin_add : ∀ f g : SuppFun L, μ (f + g) = μ f + μ g)
    (hlin_smul : ∀ (a : ℝ) (f : SuppFun L), μ (a • f) = a * μ f)
    (hpos : ∀ f : SuppFun L, (∀ x : X, 0 ≤ f x) → 0 ≤ μ f)
    (hnonzero : ∃ f : SuppFun L, 0 < μ f) :
    @PreIntegrationSpace.integral X (SuppFun L)
      (metricSetoid X) (metricInequality X) (eqSetoid (SuppFun L)) ⟨L.base⟩
      (lcmsPreIntegrationSpace L μ hlin_add hlin_smul hpos hnonzero) = μ := rfl

/-- Scalar multiplication operation of `lcmsPreIntegrationSpace`. -/
@[simp] lemma lcmsPreIntegrationSpace_smulOp {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (μ : SuppFun L → ℝ)
    (hlin_add : ∀ f g : SuppFun L, μ (f + g) = μ f + μ g)
    (hlin_smul : ∀ (a : ℝ) (f : SuppFun L), μ (a • f) = a * μ f)
    (hpos : ∀ f : SuppFun L, (∀ x : X, 0 ≤ f x) → 0 ≤ μ f)
    (hnonzero : ∃ f : SuppFun L, 0 < μ f) :
    @PreIntegrationSpace.smulOp X (SuppFun L)
      (metricSetoid X) (metricInequality X) (eqSetoid (SuppFun L)) ⟨L.base⟩
      (lcmsPreIntegrationSpace L μ hlin_add hlin_smul hpos hnonzero) = (· • ·) := rfl

/-- Addition operation of `lcmsPreIntegrationSpace`. -/
@[simp] lemma lcmsPreIntegrationSpace_addOp {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (μ : SuppFun L → ℝ)
    (hlin_add : ∀ f g : SuppFun L, μ (f + g) = μ f + μ g)
    (hlin_smul : ∀ (a : ℝ) (f : SuppFun L), μ (a • f) = a * μ f)
    (hpos : ∀ f : SuppFun L, (∀ x : X, 0 ≤ f x) → 0 ≤ μ f)
    (hnonzero : ∃ f : SuppFun L, 0 < μ f) :
    @PreIntegrationSpace.addOp X (SuppFun L)
      (metricSetoid X) (metricInequality X) (eqSetoid (SuppFun L)) ⟨L.base⟩
      (lcmsPreIntegrationSpace L μ hlin_add hlin_smul hpos hnonzero) = (· + ·) := rfl

/-- Absolute value operation of `lcmsPreIntegrationSpace`. -/
@[simp] lemma lcmsPreIntegrationSpace_absOp {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (μ : SuppFun L → ℝ)
    (hlin_add : ∀ f g : SuppFun L, μ (f + g) = μ f + μ g)
    (hlin_smul : ∀ (a : ℝ) (f : SuppFun L), μ (a • f) = a * μ f)
    (hpos : ∀ f : SuppFun L, (∀ x : X, 0 ≤ f x) → 0 ≤ μ f)
    (hnonzero : ∃ f : SuppFun L, 0 < μ f) :
    @PreIntegrationSpace.absOp X (SuppFun L)
      (metricSetoid X) (metricInequality X) (eqSetoid (SuppFun L)) ⟨L.base⟩
      (lcmsPreIntegrationSpace L μ hlin_add hlin_smul hpos hnonzero) = SuppFun.abs := rfl

/-- Unit truncation operation of `lcmsPreIntegrationSpace`. -/
@[simp] lemma lcmsPreIntegrationSpace_cutOneOp {X : Type u} [MetricSpace X]
    (L : LocallyCompactModulusSpace X) (μ : SuppFun L → ℝ)
    (hlin_add : ∀ f g : SuppFun L, μ (f + g) = μ f + μ g)
    (hlin_smul : ∀ (a : ℝ) (f : SuppFun L), μ (a • f) = a * μ f)
    (hpos : ∀ f : SuppFun L, (∀ x : X, 0 ≤ f x) → 0 ≤ μ f)
    (hnonzero : ∃ f : SuppFun L, 0 < μ f) :
    @PreIntegrationSpace.cutOneOp X (SuppFun L)
      (metricSetoid X) (metricInequality X) (eqSetoid (SuppFun L)) ⟨L.base⟩
      (lcmsPreIntegrationSpace L μ hlin_add hlin_smul hpos hnonzero) =
      SuppFun.cutOne := rfl

end PreIntegrationConstruction

/-! ### 4. Source Discrepancies: Counterexample to Unrepaired `(PIS_5)` -/

/-- The canonical locally compact metric space with modulus on `ℝ`, using basepoint `0` and
compact intervals `[-n, n]`. -/
@[expose] def realLCMS : LocallyCompactModulusSpace ℝ where
  base := 0
  cpt n := Set.Icc (-(n : ℝ)) (n : ℝ)
  isCompact_cpt _ := isCompact_Icc
  modulus n := n
  ball_subset n x hx := by
    change dist x 0 ≤ (n : ℝ) at hx
    have hax : |x| ≤ (n : ℝ) := by
      simpa only [Real.dist_eq, sub_zero] using hx
    exact Set.mem_Icc.mpr (abs_le.mp hax)

/-- Witness that the two-point functional `f ↦ f 0 + f 1` on `SuppFun realLCMS` is nonzero. -/
lemma realTwoPoint_nonzero : ∃ f : SuppFun realLCMS, 0 < f 0 + f 1 := by
  refine ⟨cutoffBall realLCMS 1, ?_⟩
  have h0 : cutoffBall realLCMS 1 0 = 1 :=
    cutoffBall_eq_one realLCMS 1 (by simp [realLCMS])
  have h1 : cutoffBall realLCMS 1 1 = 1 :=
    cutoffBall_eq_one realLCMS 1 (by simp [realLCMS, Real.dist_eq])
  linarith

private lemma tent_uniformContinuousOn (c : ℝ) (s : Set ℝ) :
    UniformContinuousOn (fun x : ℝ ↦ max (0 : ℝ) (1 - 3 * |x - c|)) s := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨ε / 3, by linarith, fun x _ y _ hxy ↦ ?_⟩
  have h1 : |max (0 : ℝ) (1 - 3 * |x - c|) - max (0 : ℝ) (1 - 3 * |y - c|)| ≤
      |(1 - 3 * |x - c|) - (1 - 3 * |y - c|)| :=
    SuppFun.abs_max0_sub_le _ _
  have h2 : |(1 - 3 * |x - c|) - (1 - 3 * |y - c|)| = 3 * |(|x - c| - |y - c|)| := by
    have heq : (1 - 3 * |x - c|) - (1 - 3 * |y - c|) = -(3 * (|x - c| - |y - c|)) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h3 : |(|x - c| - |y - c|)| ≤ |x - y| := by
    simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - c) (y - c)
  rw [Real.dist_eq] at hxy ⊢
  linarith

private def realTent (c : ℝ) (hc : |c| ≤ 1) : SuppFun realLCMS where
  toFun x := max 0 (1 - 3 * |x - c|)
  uniformContinuousOn_ball _ := tent_uniformContinuousOn c _
  exists_support := by
    refine ⟨2, fun x ⟨_, _, hdist⟩ ↦ ?_⟩
    have hx_gt : 2 < |x| := by
      by_contra hle
      push Not at hle
      have hcc := hdist x (by simpa [realLCMS] using abs_le.mp hle)
      rw [dist_self] at hcc
      linarith
    have hxc : 1 < |x - c| := by
      have htri : |x| ≤ |x - c| + |c| := by simpa using abs_add_le (x - c) c
      linarith
    exact max_eq_left (by linarith)

private lemma realTent_pos_lt {c : ℝ} {hc : |c| ≤ 1} {x : ℝ} (hpos : 0 < realTent c hc x) :
    |x - c| < 1 / 3 := by
  have hlt' : 0 < 1 - 3 * |x - c| := by
    by_contra hle
    push Not at hle
    rw [realTent, SuppFun.coe_mk, max_eq_left hle] at hpos
    exact lt_irrefl 0 hpos
  linarith

private def realPhi : SuppFun realLCMS := realTent 0 (by norm_num)
private def realPsi : SuppFun realLCMS := realTent 1 (by norm_num)

private lemma realPhi_zero : realPhi 0 = 1 := by simp [realPhi, realTent]
private lemma realPhi_one : realPhi 1 = 0 := by norm_num [realPhi, realTent]
private lemma realPsi_zero : realPsi 0 = 0 := by norm_num [realPsi, realTent]
private lemma realPsi_one : realPsi 1 = 1 := by simp [realPsi, realTent]

private def realKappa (n : ℕ+) : SuppFun realLCMS :=
  if n = 1 then (-1 : ℝ) • realPhi else realPhi + (-1 : ℝ) • realPsi

/-- Counterexample showing that `lcmsPreIntegrationSpace` does not satisfy
`PreIntegrationSpace.UnrepairedPIS5`: on `ℝ` with `μ f = f 0 + f 1`, taking `i = 0` and
`κ 1 = -φ`, `κ (n + 2) = φ - ψ` for bump functions `φ, ψ` around `0, 1` gives
`∑ μ (κ n) = -1 < 0 = μ 0`, whereas pointwise series convergence forces `φ x = ψ x = 0` and sum
`0`. -/
theorem lcms_unrepaired_pis5_false :
    ¬ @PreIntegrationSpace.UnrepairedPIS5 ℝ (SuppFun realLCMS)
        (metricSetoid ℝ) (metricInequality ℝ) (eqSetoid (SuppFun realLCMS)) ⟨realLCMS.base⟩
        (lcmsPreIntegrationSpace realLCMS (fun f ↦ f 0 + f 1)
          (fun f g ↦ add_add_add_comm (f 0) (g 0) (f 1) (g 1))
          (fun a f ↦ (mul_add a (f 0) (f 1)).symm)
          (fun _ hf ↦ add_nonneg (hf 0) (hf 1))
          realTwoPoint_nonzero) := by
  intro hunrep
  rw [@PreIntegrationSpace.unrepairedPIS5_iff ℝ (SuppFun realLCMS)
    (metricSetoid ℝ) (metricInequality ℝ) (eqSetoid (SuppFun realLCMS))
    ⟨realLCMS.base⟩] at hunrep
  simp only [lcmsPreIntegrationSpace_integral, lcmsPreIntegrationSpace_family] at hunrep
  have hsum_int : HasSum (fun n : ℕ+ ↦ (realKappa n 0 + realKappa n 1)) (-1) := by
    have hfun : (fun n : ℕ+ ↦ realKappa n 0 + realKappa n 1) =
        fun n : ℕ+ ↦ if n = 1 then (-1 : ℝ) else 0 := by
      ext n
      by_cases hn : n = 1
      · simp [realKappa, hn, realPhi_zero, realPhi_one]
      · simp [realKappa, hn, realPhi_zero, realPhi_one, realPsi_zero, realPsi_one]
    rw [hfun]
    exact hasSum_ite_eq 1 (-1)
  have hlt : (-1 : ℝ) < (0 : SuppFun realLCMS) 0 + (0 : SuppFun realLCMS) 1 := by
    norm_num
  obtain ⟨Φ, u, _, s, hs_sum, hs_lt⟩ :=
    hunrep 0 realKappa (-1) (HasSum.hasSeriesSum hsum_int) hlt
  change HasSeriesSum (fun n : ℕ+ ↦ realKappa n (Φ.1 n)) s at hs_sum
  change s < (0 : SuppFun realLCMS) u at hs_lt
  let x : ℝ := Φ.1 1
  have hΦ_eq : ∀ n : ℕ+, Φ.1 n = x := fun n ↦
    (metric_equiv_iff (X := ℝ) (Φ.1 n) x).mp (Φ.2 n 1)
  have hs_sum_x : HasSeriesSum (fun n : ℕ+ ↦ realKappa n x) s :=
    hs_sum.congr_fun fun n ↦ by rw [hΦ_eq n]
  have htend_const : Filter.Tendsto (fun _ : ℕ ↦ realPhi x + (-1 : ℝ) * realPsi x)
      Filter.atTop (nhds 0) := by
    have hshift : Filter.Tendsto
        (fun k : ℕ ↦ realKappa ⟨k + 1 + 1, Nat.succ_pos (k + 1)⟩
          (Φ.1 ⟨k + 1 + 1, Nat.succ_pos (k + 1)⟩))
        Filter.atTop (nhds 0) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr hs_sum.tendsto_zero
    refine hshift.congr fun k ↦ ?_
    rw [hΦ_eq ⟨k + 1 + 1, Nat.succ_pos (k + 1)⟩]
    dsimp only [realKappa]
    split_ifs with h
    · have hval : k + 1 + 1 = (1 : ℕ+).1 := congrArg Subtype.val h
      change k + 1 + 1 = 1 at hval
      omega
    · simp
  have hphi_eq_psi : realPhi x = realPsi x := by
    have h0 := tendsto_nhds_unique htend_const tendsto_const_nhds
    linarith
  have hphi_zero : realPhi x = 0 := by
    by_contra hne
    have hphi_pos : 0 < realPhi x := lt_of_le_of_ne (le_max_left _ _) (Ne.symm hne)
    have hpsi_pos : 0 < realPsi x := hphi_eq_psi ▸ hphi_pos
    have h1 : |x - 0| < 1 / 3 := realTent_pos_lt hphi_pos
    have h2 : |x - 1| < 1 / 3 := realTent_pos_lt hpsi_pos
    have hxb1 := (abs_lt.mp h1).2
    have hxb2 := (abs_lt.mp h2).1
    linarith
  have hkappa_zero : ∀ n : ℕ+, realKappa n x = 0 := fun n ↦ by
    by_cases hn : n = 1
    · simp [realKappa, hn, hphi_zero]
    · simp [realKappa, hn, hphi_eq_psi.symm, hphi_zero]
  have hzero_sum : HasSeriesSum (fun _ : ℕ+ ↦ (0 : ℝ)) 0 := HasSum.hasSeriesSum hasSum_zero
  have hs_zero : s = 0 := hs_sum_x.unique (hzero_sum.congr_fun fun n ↦ hkappa_zero n)
  have hlt0 : s < 0 := hs_lt
  linarith

end Papers.arxiv_2207_08684.BishopMeasure
