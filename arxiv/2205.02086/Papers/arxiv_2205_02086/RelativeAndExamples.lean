module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, Enrico Le Donne,
   "Intrinsically Lipschitz sections and applications to metric groups", arXiv:2205.02086v2,
   https://arxiv.org/abs/2205.02086v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2205_02086.Defs

/-!
# Relative Intrinsically Lipschitz Sections and Basic Examples

This module formalizes the classical Euclidean graph example, relative intrinsically Lipschitz
sections with respect to reference sections, and the non-open graph counterexample from
Sections 1 and 2.2–2.4 of Daniela Di Donato and Enrico Le Donne, *Intrinsically Lipschitz
sections and applications to metric groups* (`arXiv:2205.02086`, `2023_10_02-DD_LD.tex`).

## Main declarations

- `baby_example`: Euclidean graph characterization on
  `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`.
- `relativeIntrinsicCone`, `IsIntrinsicallyLipschitzWrt`,
  `isIntrinsicallyLipschitzWrt_iff_mem_range`, `isIntrinsicallyLipschitzWrt_self`,
  `IsIntrinsicallyLipschitzWrt.dist_at_point_le`, `isIntrinsicallyLipschitzWrt_of_dist_at_point_le`,
  `isIntrinsicallyLipschitzWrt_iff_dist_at_point`, and
  `isIntrinsicallyLipschitzWrt_iff_isIntrinsicallyLipschitz`: relative intrinsic Lipschitz
  sections with respect to reference sections and global equivalence.
- `realGraph`, `realGraphProj`, `realGraphSection`, `rempiopen_isIntrinsicallyLipschitz`,
  `rempiopen_isOpenMap_iff_continuous`, `rempiopen_isOpenQuotientMap_iff_continuous`,
  `rempiopenWitnessFun`, and `rempiopen_discontinuous_witness`: graph example showing openness of
  `π` cannot be dropped for continuity of `φ`.

## Source correspondence

In `2023_10_02-DD_LD.tex` (`arXiv:2205.02086`):
- `\label{baby_example}`: `baby_example`.
- `\label{defwrtpsinew}`, `\eqref{equation28.0}`: `relativeIntrinsicCone`,
  `IsIntrinsicallyLipschitzWrt`, `isIntrinsicallyLipschitzWrt_iff_mem_range`,
  `isIntrinsicallyLipschitzWrt_self`.
- Proposition `\label{equation3nov2021}` (lines 590–629):
  `isIntrinsicallyLipschitzWrt_iff_dist_at_point` (with explicit constants `L * (L₁ + 1)` and
  `L₂ + 1` in `IsIntrinsicallyLipschitzWrt.dist_at_point_le` and
  `isIntrinsicallyLipschitzWrt_of_dist_at_point_le`).
- `\label{linkintrinsicocneelip}`: `isIntrinsicallyLipschitzWrt_iff_isIntrinsicallyLipschitz`.
- `\label{rempiopen}`: `rempiopen_isIntrinsicallyLipschitz`,
  `rempiopen_isOpenMap_iff_continuous`, `rempiopen_discontinuous_witness`.

## Formalization notes

In the remark immediately following `\label{defwrtpsinew}`, equation `\label{defintrlipnuova}`
writes `d(\hat x, \psi(\pi(\hat x)))` on the right-hand side instead of `d(\hat x, \psi(\pi(x)))`.
The formalization follows `\label{defwrtpsinew}` and `\eqref{equation28.0}`; see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2205_02086

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

/-! ### Euclidean Graph Example -/

section BabyExample

private lemma isLipschitzQuotientWith_withLp_fst (n m : ℕ) :
    IsLipschitzQuotientWith 1
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
        (WithLp.equiv 2 _ p).1) := by
  rw [isLipschitzQuotientWith_iff]
  refine ⟨le_rfl, fun p r hr ↦ ⟨?_, ?_⟩⟩
  · intro y hy
    rw [Metric.mem_ball] at hy
    refine ⟨WithLp.toLp 2 (y, (WithLp.equiv 2 _ p).2), ?_, rfl⟩
    rw [Metric.mem_ball, WithLp.prod_dist_eq_of_L2]
    have hfst : dist (WithLp.toLp 2 (y, (WithLp.equiv 2 _ p).2)).fst p.fst = dist y p.fst := rfl
    have hsnd : dist (WithLp.toLp 2 (y, (WithLp.equiv 2 _ p).2)).snd p.snd = 0 := dist_self _
    rw [hfst, hsnd, zero_pow two_ne_zero, add_zero, Real.sqrt_sq dist_nonneg]
    change dist y p.fst < (↑1 : ℝ)⁻¹ * r at hy
    simpa only [NNReal.coe_one, inv_one, one_mul] using hy
  · rintro _ ⟨q, hq, rfl⟩
    rw [Metric.mem_ball, WithLp.prod_dist_eq_of_L2] at hq
    rw [Metric.mem_ball, NNReal.coe_one, one_mul]
    have hle : dist q.fst p.fst ≤ √(dist q.fst p.fst ^ 2 + dist q.snd p.snd ^ 2) := by
      calc
        dist q.fst p.fst = √(dist q.fst p.fst ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(dist q.fst p.fst ^ 2 + dist q.snd p.snd ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    exact hle.trans_lt hq

/-- Classical graph example on Euclidean spaces: for `n, m : ℕ`, the first-coordinate projection
`π` on `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))` is an open quotient map,
the graphing map `φ x = (x, f x)` is a section of `π`, and `φ` is intrinsically Lipschitz (for
some constant) if and only if `f` is Lipschitz. -/
theorem baby_example (n m : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    let π : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
        EuclideanSpace ℝ (Fin n) := fun p ↦ (WithLp.equiv 2 _ p).1
    let φ : EuclideanSpace ℝ (Fin n) →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
      fun x ↦ WithLp.toLp 2 (x, f x)
    IsOpenQuotientMap π ∧ Function.LeftInverse π φ ∧
      ((∃ L, IsIntrinsicallyLipschitz π φ L) ↔ ∃ C : ℝ≥0, LipschitzWith C f) := by
  intro π φ
  have hπ_lq : IsLipschitzQuotientWith 1 π := isLipschitzQuotientWith_withLp_fst n m
  have hπ_open : IsOpenQuotientMap π :=
    ⟨fun x ↦ ⟨WithLp.toLp 2 (x, 0), rfl⟩, hπ_lq.continuous, hπ_lq.isOpenMap⟩
  have hφ_sec : Function.LeftInverse π φ := fun _ ↦ rfl
  refine ⟨hπ_open, hφ_sec, ?_⟩
  rw [exists_isIntrinsicallyLipschitz_iff_exists_biLipschitzWith hπ_lq hφ_sec]
  constructor
  · rintro ⟨K₁, K₂, hbi⟩
    refine ⟨K₂, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
    have h1 : dist (f x₁) (f x₂) ≤ dist (φ x₁) (φ x₂) := by
      rw [WithLp.prod_dist_eq_of_L2]
      calc
        dist (f x₁) (f x₂) = √(dist (f x₁) (f x₂) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(dist (φ x₁).fst (φ x₂).fst ^ 2 + dist (φ x₁).snd (φ x₂).snd ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    exact h1.trans ((biLipschitzWith_iff_dist.mp hbi x₁ x₂).2)
  · rintro ⟨C, hC⟩
    refine ⟨1, 1 + C, ?_, ?_⟩
    · refine AntilipschitzWith.of_le_mul_dist fun x₁ x₂ ↦ ?_
      rw [NNReal.coe_one, one_mul, WithLp.prod_dist_eq_of_L2]
      calc
        dist x₁ x₂ = √(dist x₁ x₂ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(dist (φ x₁).fst (φ x₂).fst ^ 2 + dist (φ x₁).snd (φ x₂).snd ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
      rw [WithLp.prod_dist_eq_of_L2]
      have hsq :
          dist x₁ x₂ ^ 2 + dist (f x₁) (f x₂) ^ 2 ≤ (dist x₁ x₂ + dist (f x₁) (f x₂)) ^ 2 := by
        nlinarith [dist_nonneg (x := x₁) (y := x₂), dist_nonneg (x := f x₁) (y := f x₂)]
      have hadd : √(dist x₁ x₂ ^ 2 + dist (f x₁) (f x₂) ^ 2) ≤ dist x₁ x₂ + dist (f x₁) (f x₂) :=
        Real.sqrt_le_iff.mpr ⟨add_nonneg dist_nonneg dist_nonneg, hsq⟩
      calc
        √(dist (φ x₁).fst (φ x₂).fst ^ 2 + dist (φ x₁).snd (φ x₂).snd ^ 2)
            = √(dist x₁ x₂ ^ 2 + dist (f x₁) (f x₂) ^ 2) := rfl
        _ ≤ dist x₁ x₂ + dist (f x₁) (f x₂) := hadd
        _ ≤ dist x₁ x₂ + (C : ℝ) * dist x₁ x₂ := by gcongr; exact hC.dist_le_mul x₁ x₂
        _ = ((1 + C : ℝ≥0) : ℝ) * dist x₁ x₂ := by push_cast; ring

end BabyExample

/-! ### Relative Intrinsically Lipschitz Sections -/

section Relative

variable {X Y : Type*} [PseudoMetricSpace X]

/-- The relative intrinsic cone `C_{x₀, L}^ψ` centered at `x₀ : X` with constant `L` relative to
a reference section `ψ : Y → X` of `π : X → Y`:
`{x : X | L * dist x₀ (ψ (π x)) < dist x (ψ (π x))}`. -/
def relativeIntrinsicCone (π : X → Y) (ψ : Y → X) (x₀ : X) (L : ℝ) : Set X :=
  {x : X | L * dist x₀ (ψ (π x)) < dist x (ψ (π x))}

/-- Definitional unfolding of `relativeIntrinsicCone`. -/
theorem relativeIntrinsicCone_def (π : X → Y) (ψ : Y → X) (x₀ : X) (L : ℝ) :
    relativeIntrinsicCone π ψ x₀ L = {x : X | L * dist x₀ (ψ (π x)) < dist x (ψ (π x))} :=
  rfl

/-- Membership characterization for `relativeIntrinsicCone`. -/
@[simp, grind =]
theorem mem_relativeIntrinsicCone_iff {π : X → Y} {ψ : Y → X} {x₀ x : X} {L : ℝ} :
    x ∈ relativeIntrinsicCone π ψ x₀ L ↔ L * dist x₀ (ψ (π x)) < dist x (ψ (π x)) :=
  Iff.rfl

/-- A section `φ : Y → X` of `π : X → Y` is *intrinsically `L`-Lipschitz with respect to a
section `ψ : Y → X` at `x₀ : X`* if `φ` and `ψ` are sections of `π`, `1 ≤ L`, `x₀ ∈ range ψ ∩
range φ`, and `range φ` is disjoint from `relativeIntrinsicCone π ψ x₀ L`. -/
def IsIntrinsicallyLipschitzWrt (π : X → Y) (φ ψ : Y → X) (x₀ : X) (L : ℝ) : Prop :=
  Function.LeftInverse π φ ∧ Function.LeftInverse π ψ ∧ 1 ≤ L ∧
    x₀ ∈ Set.range ψ ∩ Set.range φ ∧ Disjoint (Set.range φ) (relativeIntrinsicCone π ψ x₀ L)

/-- Definitional unfolding of `IsIntrinsicallyLipschitzWrt`. -/
theorem isIntrinsicallyLipschitzWrt_def {π : X → Y} {φ ψ : Y → X} {x₀ : X} {L : ℝ} :
    IsIntrinsicallyLipschitzWrt π φ ψ x₀ L =
      (Function.LeftInverse π φ ∧ Function.LeftInverse π ψ ∧ 1 ≤ L ∧
        x₀ ∈ Set.range ψ ∩ Set.range φ ∧
        Disjoint (Set.range φ) (relativeIntrinsicCone π ψ x₀ L)) :=
  rfl

/-- Characterization of `IsIntrinsicallyLipschitzWrt`. -/
@[simp, grind =]
theorem isIntrinsicallyLipschitzWrt_iff {π : X → Y} {φ ψ : Y → X} {x₀ : X} {L : ℝ} :
    IsIntrinsicallyLipschitzWrt π φ ψ x₀ L ↔
      Function.LeftInverse π φ ∧ Function.LeftInverse π ψ ∧ 1 ≤ L ∧
        x₀ ∈ Set.range ψ ∩ Set.range φ ∧
        Disjoint (Set.range φ) (relativeIntrinsicCone π ψ x₀ L) :=
  Iff.rfl

/-- Pointwise rephrasing of `IsIntrinsicallyLipschitzWrt` over `Y`: `φ` is intrinsically
`L`-Lipschitz with respect to `ψ` at `x₀` iff both are sections, `1 ≤ L`, and there exists
`y₀ : Y` with `x₀ = φ y₀ = ψ y₀` and `dist (φ y) (ψ y) ≤ L * dist (ψ y₀) (ψ y)` for all
`y : Y`. -/
theorem isIntrinsicallyLipschitzWrt_iff_mem_range {π : X → Y} {φ ψ : Y → X} {x₀ : X} {L : ℝ} :
    IsIntrinsicallyLipschitzWrt π φ ψ x₀ L ↔
      Function.LeftInverse π φ ∧ Function.LeftInverse π ψ ∧ 1 ≤ L ∧
        ∃ y₀ : Y, x₀ = φ y₀ ∧ x₀ = ψ y₀ ∧
          ∀ y : Y, dist (φ y) (ψ y) ≤ L * dist (ψ y₀) (ψ y) := by
  rw [isIntrinsicallyLipschitzWrt_iff]
  constructor
  · rintro ⟨hφ, hψ, hL, ⟨⟨y₀, rfl⟩, ⟨y₁, hy₁⟩⟩, hdisj⟩
    have hy_eq : y₁ = y₀ := by
      have h := congrArg π hy₁
      rwa [hφ y₁, hψ y₀] at h
    rw [hy_eq] at hy₁
    refine ⟨hφ, hψ, hL, y₀, hy₁.symm, rfl, fun y ↦ ?_⟩
    by_contra hlt
    have hmem : φ y ∈ relativeIntrinsicCone π ψ (ψ y₀) L := by
      rw [mem_relativeIntrinsicCone_iff, hφ y]
      exact lt_of_not_ge hlt
    exact Set.disjoint_left.mp hdisj ⟨y, rfl⟩ hmem
  · rintro ⟨hφ, hψ, hL, y₀, hy₀_φ, hy₀_ψ, hdist⟩
    refine ⟨hφ, hψ, hL, ⟨⟨y₀, hy₀_ψ.symm⟩, ⟨y₀, hy₀_φ.symm⟩⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ hcone
    rw [mem_relativeIntrinsicCone_iff, hφ y, hy₀_ψ] at hcone
    exact hcone.not_ge (hdist y)

/-- Every section `φ` of `π` is intrinsically `L`-Lipschitz with respect to itself at every point
`x₀ ∈ Set.range φ` whenever `1 ≤ L`. -/
theorem isIntrinsicallyLipschitzWrt_self {π : X → Y} {φ : Y → X} {x₀ : X} {L : ℝ}
    (hφ : Function.LeftInverse π φ) (hx₀ : x₀ ∈ Set.range φ) (hL : 1 ≤ L) :
    IsIntrinsicallyLipschitzWrt π φ φ x₀ L := by
  rw [isIntrinsicallyLipschitzWrt_iff_mem_range]
  obtain ⟨y₀, rfl⟩ := hx₀
  exact ⟨hφ, hφ, hL, y₀, rfl, rfl, fun y ↦ by rw [dist_self]; positivity⟩

/-- Explicit-constant forward bound: if `φ₀` is intrinsically `L`-Lipschitz and `φ` is
intrinsically `L₁`-Lipschitz with respect to `φ₀` at `φ₀ y₀`, then `φ` satisfies the pointwise
fiber bound at `φ₀ y₀` with constant `L * (L₁ + 1)`. -/
theorem IsIntrinsicallyLipschitzWrt.dist_at_point_le {π : X → Y} {φ₀ φ : Y → X} {L L₁ : ℝ}
    {y₀ : Y} (hφ₀ : IsIntrinsicallyLipschitz π φ₀ L)
    (hwrt : IsIntrinsicallyLipschitzWrt π φ φ₀ (φ₀ y₀) L₁) :
    1 ≤ L * (L₁ + 1) ∧
      ∀ y : Y, dist (φ₀ y₀) (φ y) ≤ L * (L₁ + 1) * infDist (φ₀ y₀) (π ⁻¹' {y}) := by
  rw [isIntrinsicallyLipschitzWrt_iff_mem_range] at hwrt
  obtain ⟨hφ, _, hL₁, y₁, _, hy₁_eq, hdist⟩ := hwrt
  have hy_eq : y₀ = y₁ := by
    have h := congrArg π hy₁_eq
    rwa [hφ₀.leftInverse y₀, hφ₀.leftInverse y₁] at h
  subst hy_eq
  refine ⟨?_, fun y ↦ ?_⟩
  · have : 1 ≤ L₁ + 1 := le_add_of_le_of_nonneg hL₁ zero_le_one
    nlinarith [hφ₀.one_le]
  · calc
      dist (φ₀ y₀) (φ y) ≤ dist (φ₀ y₀) (φ₀ y) + dist (φ₀ y) (φ y) := dist_triangle _ _ _
      _ = dist (φ y) (φ₀ y) + dist (φ₀ y₀) (φ₀ y) := by rw [dist_comm (φ₀ y) (φ y), add_comm]
      _ ≤ L₁ * dist (φ₀ y₀) (φ₀ y) + dist (φ₀ y₀) (φ₀ y) := by gcongr; exact hdist y
      _ = (L₁ + 1) * dist (φ₀ y₀) (φ₀ y) := by ring
      _ ≤ (L₁ + 1) * (L * infDist (φ₀ y₀) (π ⁻¹' {y})) :=
        mul_le_mul_of_nonneg_left (hφ₀.dist_le_mul_infDist y₀ y) (by linarith)
      _ = L * (L₁ + 1) * infDist (φ₀ y₀) (π ⁻¹' {y}) := by ring

/-- Explicit-constant converse bound: if `φ₀` and `φ` are sections agreeing at `y₀` and
`dist (φ₀ y₀) (φ y) ≤ L₂ * infDist (φ₀ y₀) (π ⁻¹' {y})` for all `y` with `1 ≤ L₂`, then `φ` is
intrinsically `(L₂ + 1)`-Lipschitz with respect to `φ₀` at `φ₀ y₀`. -/
theorem isIntrinsicallyLipschitzWrt_of_dist_at_point_le {π : X → Y} {φ₀ φ : Y → X} {L₂ : ℝ}
    {y₀ : Y} (hφ₀ : Function.LeftInverse π φ₀) (hφ : Function.LeftInverse π φ)
    (hy₀ : φ y₀ = φ₀ y₀) (hL₂ : 1 ≤ L₂)
    (hdist : ∀ y : Y, dist (φ₀ y₀) (φ y) ≤ L₂ * infDist (φ₀ y₀) (π ⁻¹' {y})) :
    IsIntrinsicallyLipschitzWrt π φ φ₀ (φ₀ y₀) (L₂ + 1) := by
  rw [isIntrinsicallyLipschitzWrt_iff_mem_range]
  refine ⟨hφ, hφ₀, le_add_of_le_of_nonneg hL₂ zero_le_one, y₀, hy₀.symm, rfl, fun y ↦ ?_⟩
  have hinf : infDist (φ₀ y₀) (π ⁻¹' {y}) ≤ dist (φ₀ y₀) (φ₀ y) :=
    infDist_le_dist_of_mem (Set.mem_preimage.mpr (hφ₀ y))
  calc
    dist (φ y) (φ₀ y) ≤ dist (φ y) (φ₀ y₀) + dist (φ₀ y₀) (φ₀ y) := dist_triangle _ _ _
    _ = dist (φ₀ y₀) (φ y) + dist (φ₀ y₀) (φ₀ y) := by rw [dist_comm (φ y) (φ₀ y₀)]
    _ ≤ L₂ * infDist (φ₀ y₀) (π ⁻¹' {y}) + dist (φ₀ y₀) (φ₀ y) := by gcongr; exact hdist y
    _ ≤ L₂ * dist (φ₀ y₀) (φ₀ y) + dist (φ₀ y₀) (φ₀ y) := by gcongr
    _ = (L₂ + 1) * dist (φ₀ y₀) (φ₀ y) := by ring

/-- Pointwise equivalence between being intrinsically Lipschitz with respect to an intrinsically
`L`-Lipschitz section `φ₀` at `φ₀ y₀` and satisfying the intrinsic Lipschitz inequality at `φ₀ y₀`,
with explicit constants `L * (L₁ + 1)` and `L₂ + 1`. -/
theorem isIntrinsicallyLipschitzWrt_iff_dist_at_point {π : X → Y} {φ₀ φ : Y → X} {L : ℝ}
    {y₀ : Y} (hφ₀ : IsIntrinsicallyLipschitz π φ₀ L) (hφ : Function.LeftInverse π φ)
    (hy₀ : φ y₀ = φ₀ y₀) :
    (∃ L₁ : ℝ, IsIntrinsicallyLipschitzWrt π φ φ₀ (φ₀ y₀) L₁) ↔
      ∃ L₂ : ℝ, 1 ≤ L₂ ∧ ∀ y : Y, dist (φ₀ y₀) (φ y) ≤ L₂ * infDist (φ₀ y₀) (π ⁻¹' {y}) := by
  constructor
  · rintro ⟨L₁, hwrt⟩
    exact ⟨L * (L₁ + 1), hwrt.dist_at_point_le hφ₀⟩
  · rintro ⟨L₂, hL₂, hdist⟩
    exact ⟨L₂ + 1, isIntrinsicallyLipschitzWrt_of_dist_at_point_le hφ₀.leftInverse hφ hy₀ hL₂ hdist⟩

/-- Global equivalence between relative and absolute intrinsic Lipschitzness: if every point
`x : X` lies in the image of an intrinsically `L`-Lipschitz section `ψ x` of `π`, then a section
`φ` of `π` is uniformly intrinsically `L₁`-Lipschitz with respect to `ψ x` at all `x ∈ range φ`
if and only if `φ` is intrinsically `L₂`-Lipschitz for some `L₂`. -/
theorem isIntrinsicallyLipschitzWrt_iff_isIntrinsicallyLipschitz {π : X → Y}
    {ψ : X → Y → X} {L : ℝ} (hx : ∀ x : X, x ∈ Set.range (ψ x))
    (hψ : ∀ x : X, IsIntrinsicallyLipschitz π (ψ x) L) {φ : Y → X}
    (hφ : Function.LeftInverse π φ) :
    (∃ L₁ : ℝ, ∀ x ∈ Set.range φ, IsIntrinsicallyLipschitzWrt π φ (ψ x) x L₁) ↔
      ∃ L₂ : ℝ, IsIntrinsicallyLipschitz π φ L₂ := by
  have hψ_at : ∀ x : X, ψ x (π x) = x := fun x ↦
    ((hψ x).mem_range_iff).mp (hx x)
  constructor
  · rintro ⟨L₁, hL₁⟩
    by_cases hY : Nonempty Y
    · obtain ⟨y₀⟩ := hY
      have hwrt₀ := hL₁ (φ y₀) ⟨y₀, rfl⟩
      have hL₁_ge : 1 ≤ L₁ := hwrt₀.2.2.1
      refine ⟨L * (L₁ + 1), isIntrinsicallyLipschitz_iff.mpr ⟨hφ, ?_, fun y₁ y₂ ↦ ?_⟩⟩
      · have : 1 ≤ L₁ + 1 := le_add_of_le_of_nonneg hL₁_ge zero_le_one
        nlinarith [(hψ (φ y₀)).one_le]
      · have hmem : φ y₁ ∈ Set.range φ := ⟨y₁, rfl⟩
        have hx₁ : ψ (φ y₁) y₁ = φ y₁ := by simpa only [hφ y₁] using hψ_at (φ y₁)
        have hwrt : IsIntrinsicallyLipschitzWrt π φ (ψ (φ y₁)) (ψ (φ y₁) y₁) L₁ := by
          simpa only [hx₁] using hL₁ (φ y₁) hmem
        simpa only [hx₁] using (hwrt.dist_at_point_le (hψ (φ y₁))).2 y₂
    · rw [not_nonempty_iff] at hY
      refine ⟨1, isIntrinsicallyLipschitz_iff.mpr ⟨hφ, le_rfl, fun y₁ ↦ False.elim (hY.false y₁)⟩⟩
  · rintro ⟨L₂, hL₂⟩
    refine ⟨L₂ + 1, ?_⟩
    rintro _ ⟨y₀, rfl⟩
    have hx₀ : ψ (φ y₀) y₀ = φ y₀ := by simpa only [hφ y₀] using hψ_at (φ y₀)
    nth_rw 2 [← hx₀]
    refine isIntrinsicallyLipschitzWrt_of_dist_at_point_le (hψ (φ y₀)).leftInverse hφ
      hx₀.symm hL₂.one_le fun y ↦ ?_
    simpa only [hx₀] using hL₂.dist_le_mul_infDist y₀ y

end Relative

/-! ### Graph Example Without Openness -/

section Counterexample

/-- The graph of a function `f : A → ℝ` on a subset `A : Set ℝ`, viewed as a subset of `ℝ × ℝ`. -/
def realGraph {A : Set ℝ} (f : A → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ h : p.1 ∈ A, p.2 = f ⟨p.1, h⟩}

/-- Membership characterization for `realGraph`. -/
@[simp, grind =]
theorem mem_realGraph_iff {A : Set ℝ} {f : A → ℝ} {p : ℝ × ℝ} :
    p ∈ realGraph f ↔ ∃ h : p.1 ∈ A, p.2 = f ⟨p.1, h⟩ :=
  Iff.rfl

/-- First-coordinate projection `realGraph f → A` from the graph of `f : A → ℝ`. -/
def realGraphProj {A : Set ℝ} (f : A → ℝ) (p : realGraph f) : A :=
  ⟨p.1.1, p.2.1⟩

/-- Coordinate evaluation of `realGraphProj`. -/
@[simp, grind =]
theorem realGraphProj_apply {A : Set ℝ} (f : A → ℝ) (p : realGraph f) :
    ((realGraphProj f p : A) : ℝ) = p.1.1 :=
  rfl

/-- Canonical section `A → realGraph f` sending `a ↦ (a, f a)`. -/
def realGraphSection {A : Set ℝ} (f : A → ℝ) (a : A) : realGraph f :=
  ⟨(a.1, f a), a.2, rfl⟩

/-- Coordinate evaluation of `realGraphSection`. -/
@[simp, grind =]
theorem realGraphSection_apply {A : Set ℝ} (f : A → ℝ) (a : A) :
    (realGraphSection f a : ℝ × ℝ) = (a.1, f a) :=
  rfl

/-- `realGraphProj f` is a left inverse to `realGraphSection f`. -/
@[simp, grind =]
theorem realGraphProj_realGraphSection {A : Set ℝ} (f : A → ℝ) (a : A) :
    realGraphProj f (realGraphSection f a) = a :=
  rfl

/-- `realGraphSection f` is a left inverse to `realGraphProj f`. -/
@[simp, grind =]
theorem realGraphSection_realGraphProj {A : Set ℝ} (f : A → ℝ) (p : realGraph f) :
    realGraphSection f (realGraphProj f p) = p :=
  Subtype.ext (Prod.ext rfl p.2.2.symm)

/-- For any function `f : A → ℝ` on `A : Set ℝ`, the graph section `realGraphSection f` is
always an intrinsically `1`-Lipschitz section of `realGraphProj f` (since `realGraphProj f` is
bijective). -/
theorem rempiopen_isIntrinsicallyLipschitz {A : Set ℝ} (f : A → ℝ) :
    IsIntrinsicallyLipschitz (realGraphProj f) (realGraphSection f) 1 := by
  refine isIntrinsicallyLipschitz_iff.mpr ⟨realGraphProj_realGraphSection f, le_rfl, fun y₁ y₂ ↦ ?_⟩
  have hpre : realGraphProj f ⁻¹' {y₂} = {realGraphSection f y₂} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hp
      rw [← hp, realGraphSection_realGraphProj]
    · intro hp
      rw [hp, realGraphProj_realGraphSection]
  rw [hpre, infDist_singleton, one_mul]

/-- The projection `realGraphProj f : realGraph f → A` is an open map if and only if `f` is
continuous. -/
theorem rempiopen_isOpenMap_iff_continuous {A : Set ℝ} (f : A → ℝ) :
    IsOpenMap (realGraphProj f) ↔ Continuous f := by
  have himg : ∀ U : Set (realGraph f), realGraphProj f '' U = realGraphSection f ⁻¹' U := by
    intro U
    ext a
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa only [realGraphSection_realGraphProj] using hp
    · intro ha
      exact ⟨realGraphSection f a, ha, realGraphProj_realGraphSection f a⟩
  have hopen_iff_cont : IsOpenMap (realGraphProj f) ↔ Continuous (realGraphSection f) := by
    rw [continuous_def]
    refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
    · rw [← himg U]
      exact h U hU
    · rw [himg U]
      exact h U hU
  rw [hopen_iff_cont]
  constructor
  · intro hcont
    have h1 : Continuous (fun a : A ↦ ((realGraphSection f a : ℝ × ℝ).2)) :=
      continuous_snd.comp continuous_subtype_val |>.comp hcont
    simpa only [realGraphSection_apply] using h1
  · intro hf
    exact (continuous_subtype_val.prodMk hf).subtype_mk _

/-- The projection `realGraphProj f : realGraph f → A` is an open quotient map if and only if `f`
is continuous. -/
theorem rempiopen_isOpenQuotientMap_iff_continuous {A : Set ℝ} (f : A → ℝ) :
    IsOpenQuotientMap (realGraphProj f) ↔ Continuous f := by
  rw [← rempiopen_isOpenMap_iff_continuous]
  refine ⟨fun h ↦ h.isOpenMap, fun hopen ↦ ⟨?_, ?_, hopen⟩⟩
  · intro a
    exact ⟨realGraphSection f a, realGraphProj_realGraphSection f a⟩
  · exact Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _

/-- Concrete discontinuous step function on `[-1, 1]`. -/
noncomputable def rempiopenWitnessFun (a : Set.Icc (-1 : ℝ) 1) : ℝ :=
  if (a : ℝ) < 0 then 0 else 1

/-- `rempiopenWitnessFun` is discontinuous at `0`. -/
theorem not_continuous_rempiopenWitnessFun : ¬ Continuous rempiopenWitnessFun := by
  intro hcont
  let a₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have ha₀_val : rempiopenWitnessFun a₀ = 1 := by
    simp [rempiopenWitnessFun, a₀]
  have hU_open : IsOpen (rempiopenWitnessFun ⁻¹' Metric.ball 1 (1 / 2)) :=
    Metric.isOpen_ball.preimage hcont
  have ha₀_mem : a₀ ∈ rempiopenWitnessFun ⁻¹' Metric.ball 1 (1 / 2) := by
    simp [ha₀_val]
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open a₀ ha₀_mem
  let t : ℝ := -min (δ / 2) 1
  have ht_neg : t < 0 := by
    dsimp [t]
    have hmin_pos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ_pos) zero_lt_one
    linarith
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ht_neg.le.trans zero_le_one⟩
    dsimp [t]
    linarith [min_le_right (δ / 2) 1]
  have hdist : dist (⟨t, ht_mem⟩ : Set.Icc (-1 : ℝ) 1) a₀ < δ := by
    change |t - 0| < δ
    dsimp [t]
    rw [sub_zero, abs_neg, abs_of_pos (lt_min (half_pos hδ_pos) zero_lt_one)]
    exact (min_le_left (δ / 2) 1).trans_lt (half_lt_self hδ_pos)
  have hball := hδ_sub (Metric.mem_ball.mpr hdist)
  rw [Set.mem_preimage, Metric.mem_ball] at hball
  have hval : rempiopenWitnessFun ⟨t, ht_mem⟩ = 0 := by simp [rempiopenWitnessFun, ht_neg]
  rw [hval, dist_zero_left, norm_one] at hball
  norm_num at hball

/-- Concrete example showing that without openness of `π`, an intrinsically `1`-Lipschitz section
`φ` need not be continuous. -/
theorem rempiopen_discontinuous_witness :
    IsIntrinsicallyLipschitz (realGraphProj rempiopenWitnessFun)
      (realGraphSection rempiopenWitnessFun) 1 ∧
    ¬ Continuous (realGraphSection rempiopenWitnessFun) ∧
    ¬ IsOpenMap (realGraphProj rempiopenWitnessFun) := by
  refine ⟨rempiopen_isIntrinsicallyLipschitz rempiopenWitnessFun, ?_, ?_⟩
  · intro hcont
    apply not_continuous_rempiopenWitnessFun
    have h1 : Continuous (fun a : Set.Icc (-1 : ℝ) 1 ↦
        (realGraphSection rempiopenWitnessFun a : ℝ × ℝ).2) :=
      (continuous_snd.comp continuous_subtype_val).comp hcont
    simpa only [realGraphSection_apply] using h1
  · rw [rempiopen_isOpenMap_iff_continuous]
    exact not_continuous_rempiopenWitnessFun

end Counterexample

end Papers.arxiv_2205_02086
