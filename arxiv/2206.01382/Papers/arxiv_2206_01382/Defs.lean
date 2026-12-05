module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ninh Pham, Tao Liu, "Falconn++: A
   Locality-sensitive Filtering Approach for Approximate Nearest Neighbor Search",
   arXiv:2206.01382, https://arxiv.org/abs/2206.01382. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.NearNeighbor.MeasureLSH
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real

/-!
# Core Definitions for Falconn++ (`arXiv:2206.01382`)

This module formalizes the foundational definitions and elementary properties from Sections 1–3 of
Ninh Pham and Tao Liu, *Falconn++: A Locality-sensitive Filtering Approach for Approximate Nearest
Neighbor Search* (`arXiv:2206.01382`):

* Unit-sphere geometry relating Euclidean distance and inner product (Section 1, including
  `inner_eq_one_sub_half_norm_sub_sq`).
* Definition 1 (`def:LSH`, Section 2.1): `(r, c * r, p₁, p₂)`-sensitive hashing built directly on
  `Cslib.Probability.IsLocalitySensitive`, `Cslib.Probability.measureCollisionProb`, and
  `Cslib.DataStructure.NearNeighbor.rho`.
* Cross-polytope LSH (`eq:FalconnDef`, Section 2.2) on `D` i.i.d. standard Gaussian random vectors
  drawn from `stdGaussian E`, together with its deterministic bucket-maximum identity
  `⟪q, crossPolytopeHash hD r q⟫ = max_i |⟪q, r i⟫|`.
* Definition 2 (`def:LSF`, Section 3.1): conditional locality-sensitive filtering inside LSH
  buckets, joint LSH+LSF sensitivity, and the mediant exponent comparison
  `ρ(q₁ * p₁, q₂ * p₂) ≤ ρ(p₁, p₂)` (including strict degradation under uniform random filtering).
* Parameter definitions for Falconn and Falconn++ (`falconnThreshold`, `falconnGamma`,
  `falconnQ1`, `falconnQ2`, `falconnRho`, `falconnPlusRho`, `ceosMean`, `ceosVar`).
-/

public section

namespace Papers.arxiv_2206_01382

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal RealInnerProductSpace

/-! ### Section 1: Unit-Sphere Geometry -/

section SphereGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the unit sphere `‖x‖ = ‖q‖ = 1`, the squared Euclidean distance equals `2 - 2 * ⟪x, q⟫`. -/
theorem norm_sub_sq_eq_of_norm_eq_one {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1) :
    ‖x - q‖ ^ 2 = 2 - 2 * ⟪x, q⟫ := by
  rw [norm_sub_sq_real, hx, hq]
  ring

/-- On the unit sphere `‖x‖ = ‖q‖ = 1`, the inner product equals `1 - ‖x - q‖ ^ 2 / 2`. -/
theorem inner_eq_one_sub_half_norm_sub_sq {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1) :
    ⟪x, q⟫ = 1 - ‖x - q‖ ^ 2 / 2 := by
  linarith [norm_sub_sq_eq_of_norm_eq_one hx hq]

/-- On the unit sphere, `1 - ⟪x, q⟫ ^ 2 = ‖x - q‖ ^ 2 * (1 - ‖x - q‖ ^ 2 / 4)`. -/
theorem one_sub_inner_sq_eq {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1) :
    1 - ⟪x, q⟫ ^ 2 = ‖x - q‖ ^ 2 * (1 - ‖x - q‖ ^ 2 / 4) := by
  rw [inner_eq_one_sub_half_norm_sub_sq hx hq]
  ring

omit [InnerProductSpace ℝ E] in
/-- On the unit sphere, `‖x - q‖ ≤ 2`. -/
theorem norm_sub_le_two_of_norm_eq_one {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1) :
    ‖x - q‖ ≤ 2 := by
  calc ‖x - q‖ ≤ ‖x‖ + ‖q‖ := norm_sub_le x q
    _ = 2 := by rw [hx, hq]; norm_num

/-- On the unit sphere, `‖x - q‖ ≤ ‖y - q‖ ↔ ⟪y, q⟫ ≤ ⟪x, q⟫`, showing that Euclidean NNS and
maximum inner product search coincide (Section 1). -/
theorem norm_sub_le_iff_inner_ge {x y q : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hq : ‖q‖ = 1) :
    ‖x - q‖ ≤ ‖y - q‖ ↔ ⟪y, q⟫ ≤ ⟪x, q⟫ := by
  have hsq : ‖x - q‖ ≤ ‖y - q‖ ↔ ‖x - q‖ ^ 2 ≤ ‖y - q‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  rw [hsq, norm_sub_sq_eq_of_norm_eq_one hx hq, norm_sub_sq_eq_of_norm_eq_one hy hq]
  constructor <;> intro h <;> linarith

/-- On the unit sphere, for `r ≥ 0`, `‖x - q‖ ≤ r ↔ 1 - r ^ 2 / 2 ≤ ⟪x, q⟫`. -/
theorem norm_sub_le_iff_one_sub_half_sq_le_inner {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖x - q‖ ≤ r ↔ 1 - r ^ 2 / 2 ≤ ⟪x, q⟫ := by
  have hsq : ‖x - q‖ ≤ r ↔ ‖x - q‖ ^ 2 ≤ r ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hr).symm
  rw [hsq, norm_sub_sq_eq_of_norm_eq_one hx hq]
  constructor <;> intro h <;> linarith

/-- On the unit sphere, for `r ≥ 0`, `r ≤ ‖y - q‖ ↔ ⟪y, q⟫ ≤ 1 - r ^ 2 / 2`. -/
theorem le_norm_sub_iff_inner_le_one_sub_half_sq {y q : E} (hy : ‖y‖ = 1) (hq : ‖q‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    r ≤ ‖y - q‖ ↔ ⟪y, q⟫ ≤ 1 - r ^ 2 / 2 := by
  have hsq : r ≤ ‖y - q‖ ↔ r ^ 2 ≤ ‖y - q‖ ^ 2 :=
    (sq_le_sq₀ hr (norm_nonneg _)).symm
  rw [hsq, norm_sub_sq_eq_of_norm_eq_one hy hq]
  constructor <;> intro h <;> linarith

/-- Nearest neighbor search on Euclidean distance on a subset `X` of the unit sphere is identical
to maximum inner product search on `X` (Section 1). -/
theorem isMinOn_norm_sub_iff_isMaxOn_inner {X : Set E} (hX : ∀ x ∈ X, ‖x‖ = 1)
    {p q : E} (hp : p ∈ X) (hq : ‖q‖ = 1) :
    (∀ x ∈ X, ‖p - q‖ ≤ ‖x - q‖) ↔ (∀ x ∈ X, ⟪x, q⟫ ≤ ⟪p, q⟫) := by
  refine ⟨fun h x hx ↦ (norm_sub_le_iff_inner_ge (hX p hp) (hX x hx) hq).1 (h x hx),
    fun h x hx ↦ (norm_sub_le_iff_inner_ge (hX p hp) (hX x hx) hq).2 (h x hx)⟩

end SphereGeometry

/-! ### Section 2.1: Locality-Sensitive Hashing (Definition 1) -/

section LSH

/-- **Definition 1 (`def:LSH`, Section 2.1)**: a hash family `hash : ι → X → Y` under seed measure
`seed : Measure ι` is `(r, c * r, p₁, p₂)`-sensitive on a pseudo-metric space `X` when `0 < r`,
`1 < c`, `0 < p₂ < p₁ ≤ 1`, and `Cslib.Probability.IsLocalitySensitive` holds for
`dist x q ≤ r` (near) and `c * r ≤ dist y q` (far). -/
structure IsLSH {ι X Y : Type*} [MeasurableSpace ι] [PseudoMetricSpace X]
    (seed : Measure ι) (hash : ι → X → Y) (r c p₁ p₂ : ℝ) : Prop where
  /-- The near-neighbor radius `r` is positive. -/
  hr : 0 < r
  /-- The approximation factor `c` exceeds `1`. -/
  hc : 1 < c
  /-- The far-point collision bound `p₂` is positive. -/
  hp₂ : 0 < p₂
  /-- Near points collide with strictly higher probability than far points: `p₂ < p₁`. -/
  hp₂₁ : p₂ < p₁
  /-- The near-point collision bound is at most `1`. -/
  hp₁ : p₁ ≤ 1
  /-- Underlying locality-sensitivity predicate from `CslibFrontier`. -/
  sensitive : Cslib.Probability.IsLocalitySensitive
    (Cslib.Probability.measureCollisionProb seed hash)
    (fun x q ↦ dist x q ≤ r) (fun y q ↦ c * r ≤ dist y q) p₁ p₂

/-- The LSH exponent `ρ = ln(1 / p₁) / ln(1 / p₂)`, re-exporting
`Cslib.DataStructure.NearNeighbor.rho`. -/
noncomputable abbrev lshExponent (p₁ p₂ : ℝ) : ℝ :=
  Cslib.DataStructure.NearNeighbor.rho p₁ p₂

/-- Equivalent negative-logarithm ratio form `(-ln p₁) / (-ln p₂)` of `lshExponent`. -/
theorem lshExponent_eq_neg_log_div (p₁ p₂ : ℝ) :
    lshExponent p₁ p₂ = (-Real.log p₁) / (-Real.log p₂) := by
  simp only [lshExponent, Cslib.DataStructure.NearNeighbor.rho, one_div, Real.log_inv]

/-- Combining `l ≥ 1` independent hashes from an `(r, c * r, p₁, p₂)`-sensitive LSH family via
`Cslib.Probability.andHash` yields an `(r, c * r, p₁ ^ l, p₂ ^ l)`-sensitive LSH family
(Section 2.1). -/
theorem IsLSH.and {ι X Y : Type*} [MeasurableSpace ι] [PseudoMetricSpace X]
    {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → X → Y}
    {r c p₁ p₂ : ℝ} (h : IsLSH seed hash r c p₁ p₂) {l : ℕ} (hl : 0 < l) :
    IsLSH (Measure.pi fun _ : Fin l ↦ seed) (Cslib.Probability.andHash hash l)
      r c (p₁ ^ l) (p₂ ^ l) where
  hr := h.hr
  hc := h.hc
  hp₂ := pow_pos h.hp₂ l
  hp₂₁ := pow_lt_pow_left₀ h.hp₂₁ h.hp₂.le hl.ne'
  hp₁ := pow_le_one₀ (h.hp₂.le.trans h.hp₂₁.le) h.hp₁
  sensitive := h.sensitive.measureAnd (h.hp₂.le.trans h.hp₂₁.le) l

/-- Setting `p₂ ^ l = 1 / n` for `l > 0` and `n > 0` yields `1 / p₁ ^ l = n ^ ρ`, where
`ρ = lshExponent p₁ p₂ = ln(1 / p₁) / ln(1 / p₂)` (Section 2.1). -/
theorem inv_rpow_eq_rpow_lshExponent {p₁ p₂ n l : ℝ} (hp₂ : 0 < p₂) (hp₂₁ : p₂ < p₁)
    (hp₁ : p₁ ≤ 1) (hn : 0 < n) (hpl : p₂ ^ l = 1 / n) :
    1 / p₁ ^ l = n ^ lshExponent p₁ p₂ := by
  have hp₁pos : 0 < p₁ := hp₂.trans hp₂₁
  have hp₂lt1 : p₂ < 1 := hp₂₁.trans_le hp₁
  have hlogp₂ : Real.log (1 / p₂) ≠ 0 :=
    (Real.log_pos (one_lt_one_div hp₂ hp₂lt1)).ne'
  have hl : l * Real.log (1 / p₂) = Real.log n := by
    have h1 : Real.log (p₂ ^ l) = Real.log (1 / n) := congrArg Real.log hpl
    rw [Real.log_rpow hp₂, one_div, Real.log_inv] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog : Real.log (1 / p₁ ^ l) = Real.log (n ^ lshExponent p₁ p₂) := by
    rw [Real.log_rpow hn, one_div, Real.log_inv, Real.log_rpow hp₁pos, lshExponent,
      Cslib.DataStructure.NearNeighbor.rho]
    have hinv : Real.log (1 / p₁) = -Real.log p₁ := by rw [one_div, Real.log_inv]
    rw [hinv, ← hl]
    field_simp [hlogp₂]
  exact Real.log_injOn_pos (one_div_pos.2 (Real.rpow_pos_of_pos hp₁pos l))
    (Real.rpow_pos_of_pos hn _) hlog

/-- An `(r, c * r, p₁, p₂)`-sensitive LSH family with measurable collision events solves
`(c, r)`-approximate near neighbor with failure probability at most `exp (-1) + 1 / 3` using
`numHashes |P| p₂` concatenated hashes and `numTables |P| p₁ p₂` tables, directly invoking
`Cslib.DataStructure.NearNeighbor.measureReal_query_numTables_eq_none_le` (Section 2.1). -/
theorem IsLSH.query_failure_bound {ι X Y : Type*} [MeasurableSpace ι] [PseudoMetricSpace X]
    [DecidableEq Y] {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → X → Y}
    {r c p₁ p₂ : ℝ} (h : IsLSH seed hash r c p₁ p₂)
    [DecidableRel (fun y q : X ↦ c * r ≤ dist y q)]
    {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hmeas : ∀ x ∈ P, MeasurableSet {i | hash i x = hash i q})
    (hnear : dist x₀ q ≤ r) :
    (Measure.pi fun _ : Fin (Cslib.DataStructure.NearNeighbor.numTables P.length p₁ p₂) ↦
        Measure.pi fun _ : Fin (Cslib.DataStructure.NearNeighbor.numHashes P.length p₂) ↦ seed).real
      {s | Cslib.DataStructure.NearNeighbor.query
            (Cslib.Probability.andHash hash
              (Cslib.DataStructure.NearNeighbor.numHashes P.length p₂))
            (fun y z ↦ c * r ≤ dist y z) s
            (3 * Cslib.DataStructure.NearNeighbor.numTables P.length p₁ p₂) P q = none} ≤
      Real.exp (-1) + 1 / 3 :=
  Cslib.DataStructure.NearNeighbor.measureReal_query_numTables_eq_none_le
    h.sensitive h.hp₂ h.hp₂₁ h.hp₁ hx₀ hmeas hnear

end LSH

/-! ### Section 2.2: Cross-Polytope LSH (Falconn, Equation 1) -/

section CrossPolytope

/-- Helper for deterministic smallest-index argmax on `Fin (k + 1) → ℝ`. -/
private noncomputable def argMaxFinAux : (k : ℕ) → (Fin (k + 1) → ℝ) → Fin (k + 1)
  | 0, _ => 0
  | k + 1, f =>
    let i := argMaxFinAux k (fun j ↦ f j.castSucc)
    if f i.castSucc < f (Fin.last (k + 1)) then Fin.last (k + 1) else i.castSucc

private theorem le_argMaxFinAux : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ) (j : Fin (k + 1)),
    f j ≤ f (argMaxFinAux k f)
  | 0, f, j => by
    rw [Fin.eq_zero j]
    exact le_rfl
  | k + 1, f, j => by
    simp only [argMaxFinAux]
    set i := argMaxFinAux k (fun m ↦ f m.castSucc)
    split_ifs with hlt
    · refine Fin.lastCases le_rfl (fun m ↦ ?_) j
      exact (le_argMaxFinAux k (fun m ↦ f m.castSucc) m).trans hlt.le
    · refine Fin.lastCases (le_of_not_gt hlt) (fun m ↦ ?_) j
      exact le_argMaxFinAux k (fun m ↦ f m.castSucc) m

private theorem measurable_argMaxFinAux {Ω : Type*} [MeasurableSpace Ω] :
    ∀ (k : ℕ) (f : Fin (k + 1) → Ω → ℝ),
      (∀ j, Measurable (f j)) → Measurable (fun ω ↦ argMaxFinAux k (fun j ↦ f j ω))
  | 0, _, _ => measurable_const
  | k + 1, f, hf => by
    have hrec : Measurable (fun ω ↦ argMaxFinAux k (fun j ↦ f j.castSucc ω)) :=
      measurable_argMaxFinAux k (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)
    have hval : Measurable (fun ω ↦ f (argMaxFinAux k (fun j ↦ f j.castSucc ω)).castSucc ω) := by
      have h1 : Measurable (fun p : Fin (k + 1) × Ω ↦ f p.1.castSucc p.2) :=
        measurable_from_prod_countable_right fun i ↦ hf i.castSucc
      exact h1.comp (hrec.prodMk measurable_id)
    have hset : MeasurableSet
        {ω | f (argMaxFinAux k (fun j ↦ f j.castSucc ω)).castSucc ω < f (Fin.last (k + 1)) ω} :=
      measurableSet_lt hval (hf (Fin.last (k + 1)))
    have hcast : Measurable (fun ω ↦ (argMaxFinAux k (fun j ↦ f j.castSucc ω)).castSucc) :=
      measurable_from_top.comp hrec
    simpa only [argMaxFinAux] using Measurable.ite hset measurable_const hcast

/-- Deterministic smallest-index maximizer of a real-valued function on `Fin D` for `0 < D`. -/
noncomputable def argMaxFin {D : ℕ} (hD : 0 < D) (f : Fin D → ℝ) : Fin D :=
  match D, hD, f with
  | k + 1, _, f => argMaxFinAux k f

/-- `argMaxFin hD f` attains the maximum value of `f` on `Fin D`. -/
theorem le_apply_argMaxFin {D : ℕ} (hD : 0 < D) (f : Fin D → ℝ) (j : Fin D) :
    f j ≤ f (argMaxFin hD f) := by
  cases D with
  | zero => exact absurd hD (Nat.lt_irrefl 0)
  | succ k => exact le_argMaxFinAux k f j

/-- `f (argMaxFin hD f)` equals `Finset.univ.sup' _ f`. -/
theorem apply_argMaxFin_eq_sup' {D : ℕ} (hD : 0 < D) (f : Fin D → ℝ) :
    f (argMaxFin hD f) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hD⟩⟩) f := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_sup' f (Finset.mem_univ (argMaxFin hD f))
  · exact Finset.sup'_le _ _ fun j _ ↦ le_apply_argMaxFin hD f j

/-- If `i` is the unique strict maximizer of `f` on `Fin D`, then `argMaxFin hD f = i`. -/
theorem argMaxFin_eq_of_strictMax {D : ℕ} (hD : 0 < D) {f : Fin D → ℝ} {i : Fin D}
    (hmax : ∀ j : Fin D, j ≠ i → f j < f i) :
    argMaxFin hD f = i := by
  by_contra hne
  have h1 := hmax (argMaxFin hD f) hne
  have h2 := le_apply_argMaxFin hD f i
  linarith

/-- Measurability of `argMaxFin` for a measurable family of real-valued random variables. -/
@[fun_prop]
theorem measurable_argMaxFin {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} (hD : 0 < D)
    {f : Fin D → Ω → ℝ} (hf : ∀ j, Measurable (f j)) :
    Measurable (fun ω ↦ argMaxFin hD (fun j ↦ f j ω)) := by
  cases D with
  | zero => exact absurd hD (Nat.lt_irrefl 0)
  | succ k => exact measurable_argMaxFinAux k f hf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximum absolute projection `max_{i : Fin D} |⟪q, r i⟫|` of `q` onto `D` vectors `r`. -/
@[expose] noncomputable def maxAbsInner {D : ℕ} (hD : 0 < D) (r : Fin D → E) (q : E) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hD⟩⟩) (fun i ↦ |⟪q, r i⟫|)

/-- `maxAbsInner` is always nonnegative. -/
theorem maxAbsInner_nonneg {D : ℕ} (hD : 0 < D) (r : Fin D → E) (q : E) :
    0 ≤ maxAbsInner hD r q :=
  (abs_nonneg ⟪q, r ⟨0, hD⟩⟫).trans
    (Finset.le_sup' (fun i ↦ |⟪q, r i⟫|) (Finset.mem_univ ⟨0, hD⟩))

/-- Every `|⟪q, r j⟫|` is bounded above by `maxAbsInner hD r q`. -/
theorem abs_inner_le_maxAbsInner {D : ℕ} (hD : 0 < D) (r : Fin D → E) (q : E) (j : Fin D) :
    |⟪q, r j⟫| ≤ maxAbsInner hD r q :=
  Finset.le_sup' (fun i ↦ |⟪q, r i⟫|) (Finset.mem_univ j)

/-- Upper-bound characterization of `maxAbsInner`: `max_i |⟪q, r i⟫| ≤ a ↔ ∀ i, |⟪q, r i⟫| ≤ a`. -/
theorem maxAbsInner_le_iff {D : ℕ} (hD : 0 < D) (r : Fin D → E) (q : E) (a : ℝ) :
    maxAbsInner hD r q ≤ a ↔ ∀ i : Fin D, |⟪q, r i⟫| ≤ a := by
  simp only [maxAbsInner, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- Lower-bound characterization of `maxAbsInner`: `a ≤ max_i |⟪q, r i⟫| ↔ ∃ i, a ≤ |⟪q, r i⟫|`. -/
theorem le_maxAbsInner_iff {D : ℕ} (hD : 0 < D) (r : Fin D → E) (q : E) (a : ℝ) :
    a ≤ maxAbsInner hD r q ↔ ∃ i : Fin D, a ≤ |⟪q, r i⟫| := by
  simp only [maxAbsInner, Finset.le_sup'_iff, Finset.mem_univ, true_and]

/-- Index `i* = argmax_{i : Fin D} |⟪q, r i⟫|` selected by cross-polytope LSH (Section 2.2). -/
@[expose] noncomputable def crossPolytopeArgMax {D : ℕ} (hD : 0 < D) (r : Fin D → E) (q : E) :
    Fin D :=
  argMaxFin hD (fun i ↦ |⟪q, r i⟫|)

/-- Sign bit `decide (0 ≤ ⟪q, r i*⟫)` of the winning random vector in cross-polytope LSH. -/
@[expose] noncomputable def crossPolytopeSign {D : ℕ} (hD : 0 < D) (r : Fin D → E) (q : E) :
    Bool :=
  decide (0 ≤ ⟪q, r (crossPolytopeArgMax hD r q)⟫)

/-- Bucket identifier `(i*, s*) ∈ Fin D × Bool` (`2 * D` buckets) of cross-polytope LSH. -/
@[expose] noncomputable def crossPolytopeBucket {D : ℕ} (hD : 0 < D) (r : Fin D → E) (q : E) :
    Fin D × Bool :=
  (crossPolytopeArgMax hD r q, crossPolytopeSign hD r q)

/-- **Equation (1) (`eq:FalconnDef`, Section 2.2)**: the cross-polytope LSH function returning
`r i*` if `0 ≤ ⟪q, r i*⟫` and `-r i*` otherwise, where `i* = argmax_i |⟪q, r i⟫|`. -/
@[expose] noncomputable def crossPolytopeHash {D : ℕ} (hD : 0 < D) (r : Fin D → E) (q : E) : E :=
  if 0 ≤ ⟪q, r (crossPolytopeArgMax hD r q)⟫ then
    r (crossPolytopeArgMax hD r q)
  else
    -(r (crossPolytopeArgMax hD r q))

/-- The winning vector achieves `|⟪q, r i*⟫| = maxAbsInner hD r q`. -/
theorem abs_inner_crossPolytopeArgMax {D : ℕ} (hD : 0 < D) (r : Fin D → E) (q : E) :
    |⟪q, r (crossPolytopeArgMax hD r q)⟫| = maxAbsInner hD r q :=
  apply_argMaxFin_eq_sup' hD (fun i ↦ |⟪q, r i⟫|)

/-- **Key deterministic identity**: for every point `q` and every family of projection vectors `r`,
`⟪q, crossPolytopeHash hD r q⟫ = max_{i : Fin D} |⟪q, r i⟫|`. -/
theorem inner_self_crossPolytopeHash {D : ℕ} (hD : 0 < D) (r : Fin D → E) (q : E) :
    ⟪q, crossPolytopeHash hD r q⟫ = maxAbsInner hD r q := by
  unfold crossPolytopeHash
  rw [← abs_inner_crossPolytopeArgMax hD r q]
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · rw [inner_neg_right, abs_of_neg (lt_of_not_ge h)]

/-- `⟪q, crossPolytopeHash hD r q⟫` is always nonnegative. -/
theorem inner_self_crossPolytopeHash_nonneg {D : ℕ} (hD : 0 < D) (r : Fin D → E) (q : E) :
    0 ≤ ⟪q, crossPolytopeHash hD r q⟫ := by
  rw [inner_self_crossPolytopeHash]
  exact maxAbsInner_nonneg hD r q

/-- **Key bucket-collision identity**: whenever `y` hashes to the same cross-polytope bucket
vector as `q` (`crossPolytopeHash hD r y = crossPolytopeHash hD r q`), its projection onto the
bucket's vector equals its own maximum absolute projection `max_{i : Fin D} |⟪y, r i⟫|`. -/
theorem inner_eq_maxAbsInner_of_crossPolytopeHash_eq {D : ℕ} (hD : 0 < D) {r : Fin D → E}
    {y q : E} (h : crossPolytopeHash hD r y = crossPolytopeHash hD r q) :
    ⟪y, crossPolytopeHash hD r q⟫ = maxAbsInner hD r y := by
  rw [← h, inner_self_crossPolytopeHash]

/-- Bucket equality implies vector hash equality. -/
theorem crossPolytopeHash_eq_of_bucket_eq {D : ℕ} (hD : 0 < D) {r : Fin D → E} {x q : E}
    (h : crossPolytopeBucket hD r x = crossPolytopeBucket hD r q) :
    crossPolytopeHash hD r x = crossPolytopeHash hD r q := by
  have hi : crossPolytopeArgMax hD r x = crossPolytopeArgMax hD r q := congrArg Prod.fst h
  have hs : crossPolytopeSign hD r x = crossPolytopeSign hD r q := congrArg Prod.snd h
  simp only [crossPolytopeSign, decide_eq_decide] at hs
  rw [hi] at hs
  unfold crossPolytopeHash
  rw [hi]
  by_cases hq : 0 ≤ ⟪q, r (crossPolytopeArgMax hD r q)⟫
  · simp [hq, hs.2 hq]
  · simp [hq, mt hs.1 hq]

/-- If `r` has distinct nonzero signed vectors (or simply for bucket collisions), `⟪y, h(q)⟫`
equals `maxAbsInner hD r y`. -/
theorem inner_eq_maxAbsInner_of_crossPolytopeBucket_eq {D : ℕ} (hD : 0 < D) {r : Fin D → E}
    {y q : E} (h : crossPolytopeBucket hD r y = crossPolytopeBucket hD r q) :
    ⟪y, crossPolytopeHash hD r q⟫ = maxAbsInner hD r y :=
  inner_eq_maxAbsInner_of_crossPolytopeHash_eq hD (crossPolytopeHash_eq_of_bucket_eq hD h)

/-- Two points with the same winning index and nonnegative winning projections lie in the same
cross-polytope bucket. -/
theorem crossPolytopeBucket_eq_of_argMax_of_nonneg {D : ℕ} (hD : 0 < D) {r : Fin D → E}
    {x q : E} {i : Fin D} (hx_i : crossPolytopeArgMax hD r x = i)
    (hq_i : crossPolytopeArgMax hD r q = i) (hx0 : 0 ≤ ⟪x, r i⟫) (hq0 : 0 ≤ ⟪q, r i⟫) :
    crossPolytopeBucket hD r x = crossPolytopeBucket hD r q := by
  simp only [crossPolytopeBucket, crossPolytopeSign, hx_i, hq_i, decide_eq_true hx0,
    decide_eq_true hq0]

/-- Projection of any vector `w` onto `crossPolytopeHash hD r q` in sign-branched form. -/
theorem inner_crossPolytopeHash_eq_ite {D : ℕ} (hD : 0 < D) (r : Fin D → E) (w q : E) :
    ⟪w, crossPolytopeHash hD r q⟫ =
      if 0 ≤ ⟪q, r (crossPolytopeArgMax hD r q)⟫ then
        ⟪w, r (crossPolytopeArgMax hD r q)⟫
      else -⟪w, r (crossPolytopeArgMax hD r q)⟫ := by
  unfold crossPolytopeHash
  split_ifs
  · rfl
  · exact inner_neg_right _ _

/-- Absolute projection of any vector `w` onto `crossPolytopeHash hD r q` equals the absolute
projection onto the winning Gaussian vector `r (crossPolytopeArgMax hD r q)`. -/
theorem abs_inner_crossPolytopeHash {D : ℕ} (hD : 0 < D) (r : Fin D → E) (w q : E) :
    |⟪w, crossPolytopeHash hD r q⟫| = |⟪w, r (crossPolytopeArgMax hD r q)⟫| := by
  rw [inner_crossPolytopeHash_eq_ite]
  split_ifs
  · rfl
  · exact abs_neg _

end CrossPolytope

section CrossPolytopeMeasure

/-- Product of `D` independent standard Gaussian measures on `E` (Section 2.2). -/
@[expose] noncomputable def crossPolytopeMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (D : ℕ) : Measure (Fin D → E) :=
  Measure.pi fun _ : Fin D ↦ stdGaussian E

/-- Product-measure formula for `crossPolytopeMeasure`. -/
theorem crossPolytopeMeasure_eq_pi (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (D : ℕ) :
    crossPolytopeMeasure E D = Measure.pi fun _ : Fin D ↦ stdGaussian E :=
  rfl

instance instIsProbabilityMeasureCrossPolytopeMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (D : ℕ) : IsProbabilityMeasure (crossPolytopeMeasure E D) := by
  unfold crossPolytopeMeasure
  infer_instance

end CrossPolytopeMeasure

section CrossPolytopeMeasurability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `maxAbsInner hD · q` is measurable. -/
@[fun_prop]
theorem measurable_maxAbsInner {D : ℕ} (hD : 0 < D) (q : E) :
    Measurable (fun r : Fin D → E ↦ maxAbsInner hD r q) := by
  unfold maxAbsInner
  have hcoord (i : Fin D) : Measurable (fun r : Fin D → E ↦ |⟪q, r i⟫|) :=
    (continuous_abs.comp (continuous_const.inner continuous_id)).measurable.comp
      (measurable_pi_apply i)
  convert Finset.measurable_sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hD⟩⟩)
    (fun i _ ↦ hcoord i) using 1
  funext r
  exact (Finset.sup'_apply (Finset.univ_nonempty_iff.2 ⟨⟨0, hD⟩⟩)
    (fun i (r : Fin D → E) ↦ |⟪q, r i⟫|) r).symm

/-- `crossPolytopeArgMax hD · q` is measurable. -/
@[fun_prop]
theorem measurable_crossPolytopeArgMax {D : ℕ} (hD : 0 < D) (q : E) :
    Measurable (fun r : Fin D → E ↦ crossPolytopeArgMax hD r q) :=
  measurable_argMaxFin hD fun i ↦
    (continuous_abs.comp (continuous_const.inner continuous_id)).measurable.comp
      (measurable_pi_apply i)

/-- `crossPolytopeSign hD · q` is measurable. -/
@[fun_prop]
theorem measurable_crossPolytopeSign {D : ℕ} (hD : 0 < D) (q : E) :
    Measurable (fun r : Fin D → E ↦ crossPolytopeSign hD r q) := by
  have hval : Measurable (fun r : Fin D → E ↦ ⟪q, r (crossPolytopeArgMax hD r q)⟫) := by
    have hpair : Measurable (fun p : Fin D × (Fin D → E) ↦ ⟪q, p.2 p.1⟫) :=
      measurable_from_prod_countable_right fun i ↦
        (continuous_const.inner continuous_id).measurable.comp (measurable_pi_apply i)
    exact hpair.comp ((measurable_crossPolytopeArgMax hD q).prodMk measurable_id)
  have hset : MeasurableSet {r : Fin D → E | (0 : ℝ) ≤ ⟪q, r (crossPolytopeArgMax hD r q)⟫} :=
    measurableSet_le measurable_const hval
  have hdec : (fun r : Fin D → E ↦ crossPolytopeSign hD r q) =
      fun r ↦ if 0 ≤ ⟪q, r (crossPolytopeArgMax hD r q)⟫ then true else false := by
    funext r
    simp only [crossPolytopeSign]
    split_ifs <;> simp_all
  rw [hdec]
  exact Measurable.ite hset measurable_const measurable_const

/-- `crossPolytopeBucket hD · q` is measurable. -/
@[fun_prop]
theorem measurable_crossPolytopeBucket {D : ℕ} (hD : 0 < D) (q : E) :
    Measurable (fun r : Fin D → E ↦ crossPolytopeBucket hD r q) :=
  (measurable_crossPolytopeArgMax hD q).prodMk (measurable_crossPolytopeSign hD q)

/-- `crossPolytopeHash hD · q` is measurable. -/
@[fun_prop]
theorem measurable_crossPolytopeHash {D : ℕ} (hD : 0 < D) (q : E) :
    Measurable (fun r : Fin D → E ↦ crossPolytopeHash hD r q) := by
  have hvec : Measurable (fun r : Fin D → E ↦ r (crossPolytopeArgMax hD r q)) := by
    have hpair : Measurable (fun p : Fin D × (Fin D → E) ↦ p.2 p.1) :=
      measurable_from_prod_countable_right fun i ↦ measurable_pi_apply i
    exact hpair.comp ((measurable_crossPolytopeArgMax hD q).prodMk measurable_id)
  have hval : Measurable (fun r : Fin D → E ↦ ⟪q, r (crossPolytopeArgMax hD r q)⟫) := by
    have hpair : Measurable (fun p : Fin D × (Fin D → E) ↦ ⟪q, p.2 p.1⟫) :=
      measurable_from_prod_countable_right fun i ↦
        (continuous_const.inner continuous_id).measurable.comp (measurable_pi_apply i)
    exact hpair.comp ((measurable_crossPolytopeArgMax hD q).prodMk measurable_id)
  have hset : MeasurableSet {r : Fin D → E | (0 : ℝ) ≤ ⟪q, r (crossPolytopeArgMax hD r q)⟫} :=
    measurableSet_le measurable_const hval
  exact Measurable.ite hset hvec hvec.neg

/-- The cross-polytope bucket collision event is measurable. -/
@[measurability]
theorem measurableSet_crossPolytopeBucket_eq {D : ℕ} (hD : 0 < D) (x q : E) :
    MeasurableSet {r : Fin D → E | crossPolytopeBucket hD r x = crossPolytopeBucket hD r q} :=
  measurableSet_eq_fun (measurable_crossPolytopeBucket hD x) (measurable_crossPolytopeBucket hD q)

/-- The cross-polytope vector collision event is measurable when `E` is second-countable. -/
@[measurability]
theorem measurableSet_crossPolytopeHash_eq [SecondCountableTopology E] {D : ℕ} (hD : 0 < D)
    (x q : E) :
    MeasurableSet {r : Fin D → E | crossPolytopeHash hD r x = crossPolytopeHash hD r q} :=
  measurableSet_eq_fun (measurable_crossPolytopeHash hD x) (measurable_crossPolytopeHash hD q)

end CrossPolytopeMeasurability

/-! ### Section 3.1: Locality-Sensitive Filtering (Definition 2) and Exponent Reduction -/

section LSF

variable {ι X Y : Type*} [MeasurableSpace ι]

/-- Joint probability that `x` falls in the bucket `hash i q` and survives the filter `keep`. -/
@[expose] noncomputable def filteredCollisionProb (seed : Measure ι) (hash : ι → X → Y)
    (keep : ι → X → Y → Prop) (x q : X) : ℝ :=
  seed.real {i | hash i x = hash i q ∧ keep i x (hash i q)}

/-- Conditional probability that `x` survives filter `keep` given that `x` lies in bucket
`hash i q`. -/
@[expose] noncomputable def condSurvivalProb (seed : Measure ι) (hash : ι → X → Y)
    (keep : ι → X → Y → Prop) (x q : X) : ℝ :=
  filteredCollisionProb seed hash keep x q /
    Cslib.Probability.measureCollisionProb seed hash x q

/-- `filteredCollisionProb` is always nonnegative. -/
theorem filteredCollisionProb_nonneg (seed : Measure ι) (hash : ι → X → Y)
    (keep : ι → X → Y → Prop) (x q : X) :
    0 ≤ filteredCollisionProb seed hash keep x q :=
  measureReal_nonneg

/-- `filteredCollisionProb` is bounded above by `measureCollisionProb`. -/
theorem filteredCollisionProb_le_measureCollisionProb (seed : Measure ι)
    [IsProbabilityMeasure seed] (hash : ι → X → Y) (keep : ι → X → Y → Prop) (x q : X) :
    filteredCollisionProb seed hash keep x q ≤
      Cslib.Probability.measureCollisionProb seed hash x q :=
  measureReal_mono fun _ hi ↦ hi.1

/-- Product rule: when `measureCollisionProb > 0`, the joint hash-and-filter probability equals
`condSurvivalProb * measureCollisionProb`. -/
theorem filteredCollisionProb_eq_cond_mul {seed : Measure ι} {hash : ι → X → Y}
    {keep : ι → X → Y → Prop} {x q : X}
    (hpos : 0 < Cslib.Probability.measureCollisionProb seed hash x q) :
    filteredCollisionProb seed hash keep x q =
      condSurvivalProb seed hash keep x q *
        Cslib.Probability.measureCollisionProb seed hash x q := by
  rw [condSurvivalProb, div_mul_cancel₀ _ hpos.ne']

/-- Quotient characterization of `condSurvivalProb`. -/
theorem condSurvivalProb_eq_div (seed : Measure ι) (hash : ι → X → Y)
    (keep : ι → X → Y → Prop) (x q : X) :
    condSurvivalProb seed hash keep x q =
      filteredCollisionProb seed hash keep x q /
        Cslib.Probability.measureCollisionProb seed hash x q :=
  rfl

/-- Restricting a hash and filter to a subtype leaves `condSurvivalProb` unchanged. -/
theorem condSurvivalProb_subtype_eq {P : X → Prop} (seed : Measure ι) (hash : ι → X → Y)
    (keep : ι → X → Y → Prop) (x q : Subtype P) :
    condSurvivalProb seed (fun r u ↦ hash r u.1) (fun r u v ↦ keep r u.1 v) x q =
      condSurvivalProb seed hash keep x.1 q.1 :=
  rfl

/-- **Definition 2 (`def:LSF`, Section 3.1)**: a bucket filter `keep : ι → X → Y → Prop` is an
`(r, c * r, q₁, q₂)`-LSF mechanism for hash family `(seed, hash)` when `0 < r`, `1 < c`,
`0 < q₂ < q₁ ≤ 1`, and conditionally on `x` lying in bucket `hash i q`:
* close points (`dist x q ≤ r`) survive with probability at least `q₁`;
* far points (`c * r ≤ dist y q`) survive with probability at most `q₂`. -/
structure IsLSF [PseudoMetricSpace X] (seed : Measure ι) (hash : ι → X → Y)
    (keep : ι → X → Y → Prop) (r c q₁ q₂ : ℝ) : Prop where
  /-- Near-neighbor radius `r` is positive. -/
  hr : 0 < r
  /-- Approximation factor `c > 1`. -/
  hc : 1 < c
  /-- Far-point survival bound `q₂` is positive. -/
  hq₂ : 0 < q₂
  /-- Separation `q₂ < q₁`. -/
  hq₂₁ : q₂ < q₁
  /-- Near-point survival bound is at most `1`. -/
  hq₁ : q₁ ≤ 1
  /-- Close points in bucket `hash i q` survive with conditional probability at least `q₁`. -/
  le_of_near : ∀ x q, dist x q ≤ r →
    0 < Cslib.Probability.measureCollisionProb seed hash x q →
    q₁ ≤ condSurvivalProb seed hash keep x q
  /-- Far points in bucket `hash i q` survive with conditional probability at most `q₂`. -/
  le_of_far : ∀ y q, c * r ≤ dist y q →
    0 < Cslib.Probability.measureCollisionProb seed hash y q →
    condSurvivalProb seed hash keep y q ≤ q₂

/-- **Section 3.1 (combining LSH and LSF)**: applying an `(r, c * r, q₁, q₂)`-LSF mechanism to the
buckets of an `(r, c * r, p₁, p₂)`-sensitive LSH family produces a `(q₁ * p₁, q₂ * p₂)`-sensitive
filtered collision law. -/
theorem IsLSF.combined_sensitive [PseudoMetricSpace X] {seed : Measure ι}
    [IsProbabilityMeasure seed] {hash : ι → X → Y} {keep : ι → X → Y → Prop}
    {r c p₁ p₂ q₁ q₂ : ℝ} (hlsh : IsLSH seed hash r c p₁ p₂)
    (hlsf : IsLSF seed hash keep r c q₁ q₂) :
    Cslib.Probability.IsLocalitySensitive (filteredCollisionProb seed hash keep)
      (fun x q ↦ dist x q ≤ r) (fun y q ↦ c * r ≤ dist y q) (q₁ * p₁) (q₂ * p₂) where
  le_of_near x q hx := by
    have hp : p₁ ≤ Cslib.Probability.measureCollisionProb seed hash x q :=
      hlsh.sensitive.le_of_near x q hx
    have hpos : 0 < Cslib.Probability.measureCollisionProb seed hash x q :=
      (hlsh.hp₂.trans hlsh.hp₂₁).trans_le hp
    rw [filteredCollisionProb_eq_cond_mul hpos]
    exact mul_le_mul (hlsf.le_of_near x q hx hpos) hp (hlsh.hp₂.trans hlsh.hp₂₁).le
      ((hlsf.hq₂.trans hlsf.hq₂₁).le.trans (hlsf.le_of_near x q hx hpos))
  le_of_far y q hy := by
    have hp : Cslib.Probability.measureCollisionProb seed hash y q ≤ p₂ :=
      hlsh.sensitive.le_of_far y q hy
    rcases eq_or_lt_of_le (Cslib.Probability.measureCollisionProb_nonneg seed hash y q) with
      hzero | hpos
    · have hf0 : filteredCollisionProb seed hash keep y q = 0 :=
        le_antisymm ((filteredCollisionProb_le_measureCollisionProb seed hash keep y q).trans
          (le_of_eq hzero.symm)) (filteredCollisionProb_nonneg _ _ _ _ _)
      rw [hf0]
      exact mul_nonneg hlsf.hq₂.le hlsh.hp₂.le
    · rw [filteredCollisionProb_eq_cond_mul hpos]
      exact mul_le_mul (hlsf.le_of_far y q hy hpos) hp hpos.le hlsf.hq₂.le

private lemma log_one_div_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (1 / (a * b)) = Real.log (1 / a) + Real.log (1 / b) := by
  rw [one_div, one_div, one_div, mul_inv, Real.log_mul (inv_ne_zero ha.ne') (inv_ne_zero hb.ne')]

/-- **Section 3.1 (LSF exponent reduction)**: if `lshExponent q₁ q₂ ≤ lshExponent p₁ p₂`, then the
combined exponent `lshExponent (q₁ * p₁) (q₂ * p₂)` is at most `lshExponent p₁ p₂`. -/
theorem lshExponent_mul_le {p₁ p₂ q₁ q₂ : ℝ} (hp₂ : 0 < p₂) (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1)
    (hq₂ : 0 < q₂) (hq₂₁ : q₂ < q₁) (hq₁ : q₁ ≤ 1)
    (hρ : lshExponent q₁ q₂ ≤ lshExponent p₁ p₂) :
    lshExponent (q₁ * p₁) (q₂ * p₂) ≤ lshExponent p₁ p₂ := by
  have hp₁0 : 0 < p₁ := hp₂.trans hp₂₁
  have hq₁0 : 0 < q₁ := hq₂.trans hq₂₁
  have hlp₂ : 0 < Real.log (1 / p₂) := Real.log_pos (one_lt_one_div hp₂ (hp₂₁.trans_le hp₁))
  have hlq₂ : 0 < Real.log (1 / q₂) := Real.log_pos (one_lt_one_div hq₂ (hq₂₁.trans_le hq₁))
  simp only [lshExponent, Cslib.DataStructure.NearNeighbor.rho] at hρ ⊢
  rw [log_one_div_mul hq₁0 hp₁0, log_one_div_mul hq₂ hp₂,
    div_le_div_iff₀ (add_pos hlq₂ hlp₂) hlp₂]
  rw [div_le_div_iff₀ hlq₂ hlp₂] at hρ
  nlinarith

/-- Strict version of `lshExponent_mul_le`: if `lshExponent q₁ q₂ < lshExponent p₁ p₂`, then
`lshExponent (q₁ * p₁) (q₂ * p₂) < lshExponent p₁ p₂`. -/
theorem lshExponent_mul_lt {p₁ p₂ q₁ q₂ : ℝ} (hp₂ : 0 < p₂) (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1)
    (hq₂ : 0 < q₂) (hq₂₁ : q₂ < q₁) (hq₁ : q₁ ≤ 1)
    (hρ : lshExponent q₁ q₂ < lshExponent p₁ p₂) :
    lshExponent (q₁ * p₁) (q₂ * p₂) < lshExponent p₁ p₂ := by
  have hp₁0 : 0 < p₁ := hp₂.trans hp₂₁
  have hq₁0 : 0 < q₁ := hq₂.trans hq₂₁
  have hlp₂ : 0 < Real.log (1 / p₂) := Real.log_pos (one_lt_one_div hp₂ (hp₂₁.trans_le hp₁))
  have hlq₂ : 0 < Real.log (1 / q₂) := Real.log_pos (one_lt_one_div hq₂ (hq₂₁.trans_le hq₁))
  simp only [lshExponent, Cslib.DataStructure.NearNeighbor.rho] at hρ ⊢
  rw [log_one_div_mul hq₁0 hp₁0, log_one_div_mul hq₂ hp₂,
    div_lt_div_iff₀ (add_pos hlq₂ hlp₂) hlp₂]
  rw [div_lt_div_iff₀ hlq₂ hlp₂] at hρ
  nlinarith

/-- **Section 3.1 (Challenges)**: uniformly discarding points with survival probability
`q ∈ (0, 1)` strictly increases the LSH exponent `ρ`. -/
theorem lshExponent_uniform_discard_gt {p₁ p₂ q : ℝ} (hp₂ : 0 < p₂) (hp₂₁ : p₂ < p₁)
    (hp₁ : p₁ ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    lshExponent p₁ p₂ < lshExponent (q * p₁) (q * p₂) := by
  have hp₁0 : 0 < p₁ := hp₂.trans hp₂₁
  have hlp₂ : 0 < Real.log (1 / p₂) := Real.log_pos (one_lt_one_div hp₂ (hp₂₁.trans_le hp₁))
  have hlq : 0 < Real.log (1 / q) := Real.log_pos (one_lt_one_div hq0 hq1)
  have hlt : Real.log (1 / p₁) < Real.log (1 / p₂) :=
    Real.log_lt_log (one_div_pos.2 hp₁0) (one_div_lt_one_div_of_lt hp₂ hp₂₁)
  simp only [lshExponent, Cslib.DataStructure.NearNeighbor.rho]
  rw [log_one_div_mul hq0 hp₁0, log_one_div_mul hq0 hp₂,
    div_lt_div_iff₀ hlp₂ (add_pos hlq hlp₂)]
  nlinarith

end LSF

/-! ### Sections 2.2, 2.3, 3.2, 3.3: Falconn and Falconn++ Parameters -/

section Parameters

/-- The Falconn++ filtering threshold `t = (1 - r ^ 2 / 2) * √(2 * ln D)` (Section 3.2). -/
@[expose] noncomputable def falconnThreshold (r : ℝ) (D : ℕ) : ℝ :=
  (1 - r ^ 2 / 2) * Real.sqrt (2 * Real.log (D : ℝ))

/-- Closed-form expression for `falconnThreshold r D`. -/
theorem falconnThreshold_eq_mul_sqrt (r : ℝ) (D : ℕ) :
    falconnThreshold r D = (1 - r ^ 2 / 2) * Real.sqrt (2 * Real.log (D : ℝ)) :=
  rfl

/-- Whenever `√2 ≤ r`, the Falconn++ threshold is nonpositive for every `D`. -/
theorem falconnThreshold_nonpos_of_sqrt_two_le {r : ℝ} (hr : Real.sqrt 2 ≤ r) (D : ℕ) :
    falconnThreshold r D ≤ 0 := by
  unfold falconnThreshold
  have h1 : 1 - r ^ 2 / 2 ≤ 0 := by
    have hsq : 2 ≤ r ^ 2 := by
      have := (sq_le_sq₀ (Real.sqrt_nonneg 2) ((Real.sqrt_nonneg 2).trans hr)).2 hr
      rwa [Real.sq_sqrt zero_le_two] at this
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.sqrt_nonneg _)

/-- The standardized tail parameter `γ = (c * r * (1 - 1 / c ^ 2) / √(4 - c ^ 2 * r ^ 2)) *
√(2 * ln D)` in Theorem 1 (`thm:main`, Section 3.2 and Appendix A). -/
@[expose] noncomputable def falconnGamma (c r : ℝ) (D : ℕ) : ℝ :=
  c * r * (1 - 1 / c ^ 2) / Real.sqrt (4 - c ^ 2 * r ^ 2) * Real.sqrt (2 * Real.log (D : ℝ))

/-- Closed-form expression for `falconnGamma c r D`. -/
theorem falconnGamma_eq_mul_sqrt (c r : ℝ) (D : ℕ) :
    falconnGamma c r D =
      c * r * (1 - 1 / c ^ 2) / Real.sqrt (4 - c ^ 2 * r ^ 2) *
        Real.sqrt (2 * Real.log (D : ℝ)) :=
  rfl

/-- The close-point survival probability bound `q₁ = 1 / 2` in Theorem 1 (`thm:main`). -/
@[expose] noncomputable def falconnQ1 : ℝ := 1 / 2

/-- Value `falconnQ1 = 1 / 2`. -/
theorem falconnQ1_eq_half : falconnQ1 = 1 / 2 := rfl

/-- The far-point survival probability bound `q₂ = (γ * √(2π))⁻¹ * exp (-γ ^ 2 / 2)` in Theorem 1
(`thm:main`). -/
@[expose] noncomputable def falconnQ2 (c r : ℝ) (D : ℕ) : ℝ :=
  (falconnGamma c r D * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(falconnGamma c r D) ^ 2 / 2)

/-- Mills-ratio formula for `falconnQ2 c r D`. -/
theorem falconnQ2_eq_mills (c r : ℝ) (D : ℕ) :
    falconnQ2 c r D =
      (falconnGamma c r D * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(falconnGamma c r D) ^ 2 / 2) :=
  rfl

/-- The asymptotic Falconn cross-polytope LSH exponent `ρ = (4 / (c ^ 2 * r ^ 2) - 1) /
(4 / r ^ 2 - 1)` (Section 2.2). -/
@[expose] noncomputable def falconnRho (c r : ℝ) : ℝ :=
  (4 / (c ^ 2 * r ^ 2) - 1) / (4 / r ^ 2 - 1)

/-- Ratio formula for `falconnRho c r`. -/
theorem falconnRho_eq_ratio (c r : ℝ) :
    falconnRho c r = (4 / (c ^ 2 * r ^ 2) - 1) / (4 / r ^ 2 - 1) :=
  rfl

/-- The claimed Falconn++ exponent formula `ρ' = ρ / (1 + (1 - 1 / c ^ 2) ^ 2)` from Section 3.3
(proved below to match the hypothetical independent product `p₂ * q₂`, while the actual
cross-polytope bucket filter has asymptotic exponent `falconnRho c r`). -/
@[expose] noncomputable def falconnPlusRho (c r : ℝ) : ℝ :=
  falconnRho c r / (1 + (1 - 1 / c ^ 2) ^ 2)

/-- Quotient formula for `falconnPlusRho c r`. -/
theorem falconnPlusRho_eq_div (c r : ℝ) :
    falconnPlusRho c r = falconnRho c r / (1 + (1 - 1 / c ^ 2) ^ 2) :=
  rfl

/-- Asymptotic CEOs mean `⟪x, q⟫ * √(2 * ln D)` for `x, q ∈ E` (Lemma 2, `lm:CEOs`). -/
@[expose] noncomputable def ceosMean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x q : E) (D : ℕ) : ℝ :=
  ⟪x, q⟫ * Real.sqrt (2 * Real.log (D : ℝ))

/-- Closed-form expression for `ceosMean x q D`. -/
theorem ceosMean_eq_inner_mul_sqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x q : E) (D : ℕ) :
    ceosMean x q D = ⟪x, q⟫ * Real.sqrt (2 * Real.log (D : ℝ)) :=
  rfl

/-- Asymptotic CEOs variance `‖x‖ ^ 2 - ⟪x, q⟫ ^ 2` (equals `1 - ⟪x, q⟫ ^ 2` when `‖x‖ = 1`),
as a nonnegative real (Lemma 2, `lm:CEOs`). -/
@[expose] noncomputable def ceosVar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x q : E) : ℝ≥0 :=
  Real.toNNReal (‖x‖ ^ 2 - ⟪x, q⟫ ^ 2)

/-- For unit vector `q`, `‖x‖ ^ 2 - ⟪x, q⟫ ^ 2 ≥ 0` by Cauchy–Schwarz. -/
theorem ceosVar_coe_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x q : E} (hq : ‖q‖ = 1) :
    (ceosVar x q : ℝ) = ‖x‖ ^ 2 - ⟪x, q⟫ ^ 2 := by
  have hcs : |⟪x, q⟫| ≤ ‖x‖ := by
    simpa [hq] using abs_real_inner_le_norm x q
  have hsq : ⟪x, q⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.2 hcs
  exact Real.coe_toNNReal _ (sub_nonneg.2 hsq)

/-- On the unit sphere `‖x‖ = ‖q‖ = 1`, `(ceosVar x q : ℝ) = 1 - ⟪x, q⟫ ^ 2`. -/
theorem ceosVar_coe_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1) :
    (ceosVar x q : ℝ) = 1 - ⟪x, q⟫ ^ 2 := by
  rw [ceosVar_coe_eq hq, hx, one_pow]

/-- `falconnGamma c r D` is strictly positive for `0 < r`, `1 < c`, `c * r < 2`, and `1 < D`. -/
theorem falconnGamma_pos {c r : ℝ} {D : ℕ} (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2)
    (hD : 1 < D) : 0 < falconnGamma c r D := by
  have hc0 : 0 < c := one_pos.trans hc
  have h1 : 0 < 1 - 1 / c ^ 2 := by
    rw [sub_pos, div_lt_one (pow_pos hc0 2)]
    nlinarith
  have h2 : 0 < 4 - c ^ 2 * r ^ 2 := by
    have : (c * r) ^ 2 < 2 ^ 2 := sq_lt_sq₀ (mul_pos hc0 hr).le (by positivity) |>.2 hcr
    nlinarith [mul_pow c r 2]
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD)
  unfold falconnGamma
  positivity

/-- `falconnQ2 c r D` is strictly positive for `0 < r`, `1 < c`, `c * r < 2`, and `1 < D`. -/
theorem falconnQ2_pos {c r : ℝ} {D : ℕ} (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2)
    (hD : 1 < D) : 0 < falconnQ2 c r D := by
  have hγ := falconnGamma_pos hr hc hcr hD
  unfold falconnQ2
  positivity

/-- The Falconn++ joint hash-and-filter survival event `{r | h(x) = h(q) ∧ t ≤ ⟪x, h(q)⟫}`. -/
@[expose] def falconnPlusBucketEvent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : ℕ} (hD : 0 < D) (r_thresh : ℝ) (x q : E) : Set (Fin D → E) :=
  {r | crossPolytopeHash hD r x = crossPolytopeHash hD r q ∧
    falconnThreshold r_thresh D ≤ ⟪x, crossPolytopeHash hD r q⟫}

/-- The Falconn++ joint hash-and-filter survival probability for threshold `t(r_thresh, D)`. -/
@[expose] noncomputable def falconnPlusSurvivalProb (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {D : ℕ} (hD : 0 < D) (r_thresh : ℝ) (x q : E) : ℝ :=
  filteredCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD)
    (fun _ x v ↦ falconnThreshold r_thresh D ≤ ⟪x, v⟫) x q

/-- `falconnPlusSurvivalProb` as a `filteredCollisionProb`. -/
theorem falconnPlusSurvivalProb_eq_filtered (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {D : ℕ} (hD : 0 < D) (r_thresh : ℝ) (x q : E) :
    falconnPlusSurvivalProb E hD r_thresh x q =
      filteredCollisionProb (crossPolytopeMeasure E D) (crossPolytopeHash hD)
        (fun _ u v ↦ falconnThreshold r_thresh D ≤ ⟪u, v⟫) x q :=
  rfl

/-- `falconnPlusSurvivalProb` as the real measure of the joint hash-and-filter event. -/
theorem falconnPlusSurvivalProb_eq_measureReal (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {D : ℕ} (hD : 0 < D) (r_thresh : ℝ) (x q : E) :
    falconnPlusSurvivalProb E hD r_thresh x q =
      (crossPolytopeMeasure E D).real
        {r | crossPolytopeHash hD r x = crossPolytopeHash hD r q ∧
          falconnThreshold r_thresh D ≤ ⟪x, crossPolytopeHash hD r q⟫} :=
  rfl

end Parameters

end Papers.arxiv_2206_01382

end
