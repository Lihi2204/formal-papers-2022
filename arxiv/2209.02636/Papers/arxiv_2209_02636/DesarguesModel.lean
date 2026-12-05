module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Progress in
   Invariant and Preserving Transforms for the Ratio of Co-Linear Points in the Desargues Affine
   Plane Skew Field", arXiv:2209.02636 (v1), https://arxiv.org/abs/2209.02636, DOI:
   https://doi.org/10.5269/bspm.68800. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02636.DesarguesPlane
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Coordinate Desargues Affine Plane over a Skew Field

Model construction of the coordinate affine plane `(K × K, SkewAffineLine K)` over an arbitrary
division ring `K` (including non-commutative skew fields such as the real quaternions `ℍ[ℝ]`),
proving `Configuration.AffinePlane` and `IsDesarguesAffinePlane`, constructing explicit coordinate
translations and left-scaling dilatations, and exhibiting non-commutative witnesses over `ℍ[ℝ]`.

## Main declarations

- `Papers.«arxiv-2209.02636».SkewAffineLine`, `Papers.«arxiv-2209.02636».SkewAffineLine.mk`:
  line carrier of `(K × K)` quotiented by left-proportional direction vectors and affine shifts.
- `Papers.«arxiv-2209.02636».instAffinePlaneSkewCoord`,
  `Papers.«arxiv-2209.02636».instIsDesarguesAffinePlaneSkewCoord`:
  combinatorial affine plane and Desarguesian affine plane instances over any `DivisionRing K`.
- `Papers.«arxiv-2209.02636».coordTranslation`,
  `Papers.«arxiv-2209.02636».isTranslation_coordTranslation`,
  `Papers.«arxiv-2209.02636».coordScale`, `Papers.«arxiv-2209.02636».isDilatation_coordScale`:
  concrete translations `(x, y) ↦ (x + u, y + v)` and left-scaling dilatations
  `(x, y) ↦ (p₀.1 + c * (x - p₀.1), p₀.2 + c * (y - p₀.2))`.
- `Papers.«arxiv-2209.02636».quaternionTranslation`,
  `Papers.«arxiv-2209.02636».quaternionDilatationOffAxis`,
  `Papers.«arxiv-2209.02636».quaternionDilatationOnAxis`,
  `Papers.«arxiv-2209.02636».exists_noncomm_desargues_witnesses`:
  non-commutative joint non-vacuity witnesses over `Quaternion ℝ`.

## Source correspondence

- `ZakaPeters-ratio-transforms-R13-04Sept.2022.tex` (`arXiv:2209.02636v1`), Sections 1 & 3:
  - Coordinate model `(K × K, SkewAffineLine K)` of a Desargues affine plane over a skew field `K`.
  - Concrete coordinate translations and left-scaling dilatations with centers on and off a line.
-/

@[expose] public section

namespace Papers.arxiv_2209_02636

open Configuration

section SkewAffineLines

/-- Parametric line representative `((p, v), hv)` in `K × K` with base point `p` and nonzero
direction vector `v`. -/
abbrev SkewLineRep (K : Type*) [DivisionRing K] : Type _ :=
  { pv : (K × K) × (K × K) // pv.2 ≠ 0 }

/-- Equivalence relation on parametric line representatives over a division ring `K`: two pairs
`(p₁, v₁)` and `(p₂, v₂)` represent the same affine line iff `v₂` is a nonzero left scalar
multiple of `v₁` and `p₂ - p₁` is a left scalar multiple of `v₁`. -/
def skewLineRel {K : Type*} [DivisionRing K] (r₁ r₂ : SkewLineRep K) : Prop :=
  (∃ c : K, c ≠ 0 ∧ r₂.1.2 = (c * r₁.1.2.1, c * r₁.1.2.2)) ∧
    (∃ t : K, r₂.1.1 = (r₁.1.1.1 + t * r₁.1.2.1, r₁.1.1.2 + t * r₁.1.2.2))

/-- Definitional unfolding of `skewLineRel`. -/
lemma skewLineRel_def {K : Type*} [DivisionRing K] (r₁ r₂ : SkewLineRep K) :
    skewLineRel r₁ r₂ =
      ((∃ c : K, c ≠ 0 ∧ r₂.1.2 = (c * r₁.1.2.1, c * r₁.1.2.2)) ∧
        (∃ t : K, r₂.1.1 = (r₁.1.1.1 + t * r₁.1.2.1, r₁.1.1.2 + t * r₁.1.2.2))) := rfl

/-- Explicit characterization of `skewLineRel`. -/
@[simp, grind =] lemma skewLineRel_iff {K : Type*} [DivisionRing K] {r₁ r₂ : SkewLineRep K} :
    skewLineRel r₁ r₂ ↔
      (∃ c : K, c ≠ 0 ∧ r₂.1.2 = (c * r₁.1.2.1, c * r₁.1.2.2)) ∧
        (∃ t : K, r₂.1.1 = (r₁.1.1.1 + t * r₁.1.2.1, r₁.1.1.2 + t * r₁.1.2.2)) := Iff.rfl

/-- `skewLineRel` is an equivalence relation over any division ring `K`. -/
theorem equivalence_skewLineRel (K : Type*) [DivisionRing K] :
    Equivalence (skewLineRel (K := K)) where
  refl r := ⟨⟨1, one_ne_zero, by ext <;> simp⟩, ⟨0, by ext <;> simp⟩⟩
  symm {r₁ r₂} h := by
    rcases h with ⟨⟨c, hc, hv⟩, ⟨t, hp⟩⟩
    have hv1 : r₂.1.2.1 = c * r₁.1.2.1 := congrArg Prod.fst hv
    have hv2 : r₂.1.2.2 = c * r₁.1.2.2 := congrArg Prod.snd hv
    have hp1 : r₂.1.1.1 = r₁.1.1.1 + t * r₁.1.2.1 := congrArg Prod.fst hp
    have hp2 : r₂.1.1.2 = r₁.1.1.2 + t * r₁.1.2.2 := congrArg Prod.snd hp
    refine ⟨⟨c⁻¹, inv_ne_zero hc, ?_⟩, ⟨-t * c⁻¹, ?_⟩⟩
    · ext <;> simp [hv1, hv2, ← mul_assoc, inv_mul_cancel₀ hc]
    · ext
      · dsimp
        rw [hp1, hv1, ← mul_assoc (-t * c⁻¹) c, mul_assoc (-t) c⁻¹ c,
          inv_mul_cancel₀ hc, mul_one, neg_mul]
        abel
      · dsimp
        rw [hp2, hv2, ← mul_assoc (-t * c⁻¹) c, mul_assoc (-t) c⁻¹ c,
          inv_mul_cancel₀ hc, mul_one, neg_mul]
        abel
  trans {r₁ r₂ r₃} h₁₂ h₂₃ := by
    rcases h₁₂ with ⟨⟨c₁, hc₁, hv₁₂⟩, ⟨t₁, hp₁₂⟩⟩
    rcases h₂₃ with ⟨⟨c₂, hc₂, hv₂₃⟩, ⟨t₂, hp₂₃⟩⟩
    have hv1 : r₂.1.2.1 = c₁ * r₁.1.2.1 := congrArg Prod.fst hv₁₂
    have hv2 : r₂.1.2.2 = c₁ * r₁.1.2.2 := congrArg Prod.snd hv₁₂
    have hv1' : r₃.1.2.1 = c₂ * r₂.1.2.1 := congrArg Prod.fst hv₂₃
    have hv2' : r₃.1.2.2 = c₂ * r₂.1.2.2 := congrArg Prod.snd hv₂₃
    have hp1 : r₂.1.1.1 = r₁.1.1.1 + t₁ * r₁.1.2.1 := congrArg Prod.fst hp₁₂
    have hp2 : r₂.1.1.2 = r₁.1.1.2 + t₁ * r₁.1.2.2 := congrArg Prod.snd hp₁₂
    have hp1' : r₃.1.1.1 = r₂.1.1.1 + t₂ * r₂.1.2.1 := congrArg Prod.fst hp₂₃
    have hp2' : r₃.1.1.2 = r₂.1.1.2 + t₂ * r₂.1.2.2 := congrArg Prod.snd hp₂₃
    refine ⟨⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, ?_⟩, ⟨t₁ + t₂ * c₁, ?_⟩⟩
    · ext <;> simp [hv1', hv2', hv1, hv2, mul_assoc]
    · ext <;> simp [hp1', hp2', hp1, hp2, hv1, hv2, add_mul, mul_assoc, add_assoc]

/-- Setoid of parametric affine line representatives over a division ring `K`. -/
@[instance_reducible]
def skewLineSetoid (K : Type*) [DivisionRing K] : Setoid (SkewLineRep K) :=
  ⟨skewLineRel, equivalence_skewLineRel K⟩

/-- Definitional unfolding of `skewLineSetoid`. -/
lemma skewLineSetoid_def (K : Type*) [DivisionRing K] :
    skewLineSetoid K = ⟨skewLineRel, equivalence_skewLineRel K⟩ := rfl

/-- Line carrier of the coordinate affine plane over a division ring `K`. -/
def SkewAffineLine (K : Type*) [DivisionRing K] : Type _ :=
  Quotient (skewLineSetoid K)

/-- Definitional unfolding of `SkewAffineLine`. -/
lemma skewAffineLine_def (K : Type*) [DivisionRing K] :
    SkewAffineLine K = Quotient (skewLineSetoid K) := rfl

/-- Construct the affine line through `p` with nonzero direction vector `v`. -/
def SkewAffineLine.mk {K : Type*} [DivisionRing K] (p v : K × K) (hv : v ≠ 0) :
    SkewAffineLine K :=
  Quotient.mk (skewLineSetoid K) ⟨(p, v), hv⟩

/-- Definitional unfolding of `SkewAffineLine.mk`. -/
lemma SkewAffineLine.mk_def {K : Type*} [DivisionRing K] (p v : K × K) (hv : v ≠ 0) :
    SkewAffineLine.mk p v hv = Quotient.mk (skewLineSetoid K) ⟨(p, v), hv⟩ := rfl

/-- Equality criterion for two constructed `SkewAffineLine.mk` lines. -/
@[simp, grind =] lemma SkewAffineLine.mk_eq_mk_iff {K : Type*} [DivisionRing K]
    {p₁ v₁ p₂ v₂ : K × K} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    SkewAffineLine.mk p₁ v₁ hv₁ = SkewAffineLine.mk p₂ v₂ hv₂ ↔
      (∃ c : K, c ≠ 0 ∧ v₂ = (c * v₁.1, c * v₁.2)) ∧
        (∃ t : K, p₂ = (p₁.1 + t * v₁.1, p₁.2 + t * v₁.2)) :=
  Quotient.eq

/-- Point-representative incidence predicate on `(K × K) × SkewLineRep K`. -/
def skewLineMemRep {K : Type*} [DivisionRing K]
    (q : K × K) (r : SkewLineRep K) : Prop :=
  ∃ t : K, q = (r.1.1.1 + t * r.1.2.1, r.1.1.2 + t * r.1.2.2)

/-- Invariance of `skewLineMemRep` under `skewLineRel`. -/
lemma skewLineMemRep_congr {K : Type*} [DivisionRing K]
    (q : K × K) {r₁ r₂ : SkewLineRep K} (h : skewLineRel r₁ r₂) :
    skewLineMemRep q r₁ = skewLineMemRep q r₂ := by
  rcases h with ⟨⟨c, hc, hv⟩, ⟨t₀, hp⟩⟩
  have hv1 : r₂.1.2.1 = c * r₁.1.2.1 := congrArg Prod.fst hv
  have hv2 : r₂.1.2.2 = c * r₁.1.2.2 := congrArg Prod.snd hv
  have hp1 : r₂.1.1.1 = r₁.1.1.1 + t₀ * r₁.1.2.1 := congrArg Prod.fst hp
  have hp2 : r₂.1.1.2 = r₁.1.1.2 + t₀ * r₁.1.2.2 := congrArg Prod.snd hp
  apply propext
  refine ⟨fun ⟨t, hq⟩ ↦ ⟨(t - t₀) * c⁻¹, ?_⟩, fun ⟨s, hq⟩ ↦ ⟨t₀ + s * c, ?_⟩⟩
  · have hq1 : q.1 = r₁.1.1.1 + t * r₁.1.2.1 := congrArg Prod.fst hq
    have hq2 : q.2 = r₁.1.1.2 + t * r₁.1.2.2 := congrArg Prod.snd hq
    ext
    · dsimp
      rw [hq1, hp1, hv1, sub_mul, sub_mul,
        ← mul_assoc (t * c⁻¹) c, mul_assoc t c⁻¹ c, inv_mul_cancel₀ hc, mul_one,
        ← mul_assoc (t₀ * c⁻¹) c, mul_assoc t₀ c⁻¹ c, inv_mul_cancel₀ hc, mul_one]
      abel
    · dsimp
      rw [hq2, hp2, hv2, sub_mul, sub_mul,
        ← mul_assoc (t * c⁻¹) c, mul_assoc t c⁻¹ c, inv_mul_cancel₀ hc, mul_one,
        ← mul_assoc (t₀ * c⁻¹) c, mul_assoc t₀ c⁻¹ c, inv_mul_cancel₀ hc, mul_one]
      abel
  · have hq1 : q.1 = r₂.1.1.1 + s * r₂.1.2.1 := congrArg Prod.fst hq
    have hq2 : q.2 = r₂.1.1.2 + s * r₂.1.2.2 := congrArg Prod.snd hq
    ext <;> simp [hq1, hq2, hp1, hp2, hv1, hv2, add_mul, mul_assoc, add_assoc]

/-- Point-line incidence on `(K × K, SkewAffineLine K)`. -/
instance instMembershipSkewAffineLine (K : Type*) [DivisionRing K] :
    Membership (K × K) (SkewAffineLine K) where
  mem l q := Quotient.lift (skewLineMemRep q) (fun _ _ h ↦ skewLineMemRep_congr q h) l

/-- A point `q` lies on `SkewAffineLine.mk p v hv` iff `q = (p.1 + t * v.1, p.2 + t * v.2)` for
some `t : K`. -/
@[simp, grind =] lemma mem_skewAffineLine_mk_iff {K : Type*} [DivisionRing K]
    {p v q : K × K} (hv : v ≠ 0) :
    q ∈ SkewAffineLine.mk p v hv ↔ ∃ t : K, q = (p.1 + t * v.1, p.2 + t * v.2) :=
  Iff.rfl

/-- Base point `p` lies on `SkewAffineLine.mk p v hv`. -/
lemma base_mem_skewAffineLine_mk {K : Type*} [DivisionRing K]
    (p v : K × K) (hv : v ≠ 0) :
    p ∈ SkewAffineLine.mk p v hv :=
  ⟨0, by ext <;> simp⟩

/-- Shifting the base point of `SkewAffineLine.mk p v hv` to any point `q` on the line yields the
same line. -/
lemma skewAffineLine_mk_eq_of_mem {K : Type*} [DivisionRing K]
    {p v q : K × K} (hv : v ≠ 0) (hq : q ∈ SkewAffineLine.mk p v hv) :
    SkewAffineLine.mk p v hv = SkewAffineLine.mk q v hv :=
  (SkewAffineLine.mk_eq_mk_iff hv hv).mpr ⟨⟨1, one_ne_zero, by ext <;> simp⟩, hq⟩

/-- Any two distinct points `q₁ ≠ q₂` on `SkewAffineLine.mk p v hv` reparametrize the line with
base point `q₁` and direction `q₂ - q₁`. -/
lemma skewAffineLine_mk_eq_join_of_mem {K : Type*} [DivisionRing K]
    {p v q₁ q₂ : K × K} (hv : v ≠ 0)
    (hq₁ : q₁ ∈ SkewAffineLine.mk p v hv) (hq₂ : q₂ ∈ SkewAffineLine.mk p v hv)
    (hne : q₁ ≠ q₂) :
    SkewAffineLine.mk p v hv =
      SkewAffineLine.mk q₁ (q₂.1 - q₁.1, q₂.2 - q₁.2) (by
        intro h0
        apply hne
        ext
        · exact (sub_eq_zero.mp (congrArg Prod.fst h0)).symm
        · exact (sub_eq_zero.mp (congrArg Prod.snd h0)).symm) := by
  have hne' : (q₂.1 - q₁.1, q₂.2 - q₁.2) ≠ (0 : K × K) := by
    intro h0
    apply hne
    ext
    · exact (sub_eq_zero.mp (congrArg Prod.fst h0)).symm
    · exact (sub_eq_zero.mp (congrArg Prod.snd h0)).symm
  rw [skewAffineLine_mk_eq_of_mem hv hq₁] at hq₂ ⊢
  obtain ⟨t, ht⟩ := hq₂
  have ht1 : q₂.1 - q₁.1 = t * v.1 := by simp [congrArg Prod.fst ht]
  have ht2 : q₂.2 - q₁.2 = t * v.2 := by simp [congrArg Prod.snd ht]
  have ht_ne : t ≠ 0 := by
    rintro rfl
    apply hne'
    ext <;> simp [ht1, ht2]
  exact (SkewAffineLine.mk_eq_mk_iff hv hne').mpr
    ⟨⟨t, ht_ne, by ext <;> simp [ht1, ht2]⟩, ⟨0, by ext <;> simp⟩⟩

end SkewAffineLines

section SkewAffinePlaneInstance

/-- Left scalar multiplication by `c ≠ 0` preserves nonzeroness of vectors in `K × K`. -/
lemma prod_smul_ne_zero {K : Type*} [DivisionRing K]
    {c : K} (hc : c ≠ 0) {v : K × K} (hv : v ≠ 0) :
    (c * v.1, c * v.2) ≠ (0 : K × K) := by
  intro h0
  apply hv
  ext
  · exact (mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left hc
  · exact (mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left hc

/-- The coordinate difference `(q.1 - p.1, q.2 - p.2)` of distinct points `p ≠ q` is nonzero. -/
lemma sub_pair_ne_zero {K : Type*} [DivisionRing K]
    {p q : K × K} (hpq : p ≠ q) :
    (q.1 - p.1, q.2 - p.2) ≠ (0 : K × K) := by
  intro h0
  apply hpq
  ext
  · exact (sub_eq_zero.mp (congrArg Prod.fst h0)).symm
  · exact (sub_eq_zero.mp (congrArg Prod.snd h0)).symm

/-- Two coordinate lines in `(K × K, SkewAffineLine K)` are parallel iff their direction vectors
are nonzero left scalar multiples of each other. -/
theorem parallel_skewAffineLine_mk_iff {K : Type*} [DivisionRing K]
    {p₁ v₁ p₂ v₂ : K × K} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    Parallel (K × K) (SkewAffineLine.mk p₁ v₁ hv₁) (SkewAffineLine.mk p₂ v₂ hv₂) ↔
      ∃ c : K, c ≠ 0 ∧ v₂ = (c * v₁.1, c * v₁.2) := by
  classical
  refine ⟨fun hpar ↦ by_contra fun hnot ↦ ?_, fun ⟨c, hc, hv⟩ ↦ ?_⟩
  · have hdisj : ∀ q : K × K,
        ¬ (q ∈ SkewAffineLine.mk p₁ v₁ hv₁ ∧ q ∈ SkewAffineLine.mk p₂ v₂ hv₂) :=
      hpar.resolve_left fun heq ↦
        hnot ((SkewAffineLine.mk_eq_mk_iff hv₁ hv₂).mp heq).1
    let d₁ := p₂.1 - p₁.1
    let d₂ := p₂.2 - p₁.2
    have hv1_cases : v₁.1 ≠ 0 ∨ v₁.2 ≠ 0 := by
      by_contra h01
      push Not at h01
      exact hv₁ (Prod.ext h01.1 h01.2)
    rcases hv1_cases with hv11 | hv12
    · let Δ := v₂.2 - (v₂.1 * v₁.1⁻¹) * v₁.2
      have hΔ : Δ ≠ 0 := by
        intro hΔ0
        have hv22 : v₂.2 = (v₂.1 * v₁.1⁻¹) * v₁.2 := sub_eq_zero.mp hΔ0
        have hv21 : v₂.1 = (v₂.1 * v₁.1⁻¹) * v₁.1 := by
          rw [mul_assoc, inv_mul_cancel₀ hv11, mul_one]
        have hc0 : v₂.1 * v₁.1⁻¹ ≠ 0 := by
          intro hc0
          apply hv₂
          ext
          · rw [hv21, hc0, zero_mul]; rfl
          · rw [hv22, hc0, zero_mul]; rfl
        exact hnot ⟨v₂.1 * v₁.1⁻¹, hc0, Prod.ext hv21 hv22⟩
      let t₂ := ((d₁ * v₁.1⁻¹) * v₁.2 - d₂) * Δ⁻¹
      let t₁ := (d₁ + t₂ * v₂.1) * v₁.1⁻¹
      refine hdisj (p₁.1 + t₁ * v₁.1, p₁.2 + t₁ * v₁.2) ⟨⟨t₁, rfl⟩, ⟨t₂, ?_⟩⟩
      ext
      · dsimp [t₁, d₁]
        rw [mul_assoc, inv_mul_cancel₀ hv11, mul_one]
        abel
      · dsimp [t₁]
        have hstep1 : ((d₁ + t₂ * v₂.1) * v₁.1⁻¹) * v₁.2 =
            (d₁ * v₁.1⁻¹) * v₁.2 + t₂ * ((v₂.1 * v₁.1⁻¹) * v₁.2) := by
          rw [add_mul, add_mul, mul_assoc t₂ v₂.1 v₁.1⁻¹, mul_assoc, mul_assoc]
        have hstep2 : (v₂.1 * v₁.1⁻¹) * v₁.2 = v₂.2 - Δ := by
          dsimp [Δ]; abel
        have hstep3 : t₂ * Δ = (d₁ * v₁.1⁻¹) * v₁.2 - d₂ := by
          dsimp [t₂]; rw [mul_assoc, inv_mul_cancel₀ hΔ, mul_one]
        rw [hstep1, hstep2, mul_sub, hstep3]
        dsimp [d₂]
        abel
    · let Δ := v₂.1 - (v₂.2 * v₁.2⁻¹) * v₁.1
      have hΔ : Δ ≠ 0 := by
        intro hΔ0
        have hv21 : v₂.1 = (v₂.2 * v₁.2⁻¹) * v₁.1 := sub_eq_zero.mp hΔ0
        have hv22 : v₂.2 = (v₂.2 * v₁.2⁻¹) * v₁.2 := by
          rw [mul_assoc, inv_mul_cancel₀ hv12, mul_one]
        have hc0 : v₂.2 * v₁.2⁻¹ ≠ 0 := by
          intro hc0
          apply hv₂
          ext
          · rw [hv21, hc0, zero_mul]; rfl
          · rw [hv22, hc0, zero_mul]; rfl
        exact hnot ⟨v₂.2 * v₁.2⁻¹, hc0, Prod.ext hv21 hv22⟩
      let t₂ := ((d₂ * v₁.2⁻¹) * v₁.1 - d₁) * Δ⁻¹
      let t₁ := (d₂ + t₂ * v₂.2) * v₁.2⁻¹
      refine hdisj (p₁.1 + t₁ * v₁.1, p₁.2 + t₁ * v₁.2) ⟨⟨t₁, rfl⟩, ⟨t₂, ?_⟩⟩
      ext
      · dsimp [t₁]
        have hstep1 : ((d₂ + t₂ * v₂.2) * v₁.2⁻¹) * v₁.1 =
            (d₂ * v₁.2⁻¹) * v₁.1 + t₂ * ((v₂.2 * v₁.2⁻¹) * v₁.1) := by
          rw [add_mul, add_mul, mul_assoc t₂ v₂.2 v₁.2⁻¹, mul_assoc, mul_assoc]
        have hstep2 : (v₂.2 * v₁.2⁻¹) * v₁.1 = v₂.1 - Δ := by
          dsimp [Δ]; abel
        have hstep3 : t₂ * Δ = (d₂ * v₁.2⁻¹) * v₁.1 - d₁ := by
          dsimp [t₂]; rw [mul_assoc, inv_mul_cancel₀ hΔ, mul_one]
        rw [hstep1, hstep2, mul_sub, hstep3]
        dsimp [d₁]
        abel
      · dsimp [t₁, d₂]
        rw [mul_assoc, inv_mul_cancel₀ hv12, mul_one]
        abel
  · by_cases hex : ∃ q : K × K, q ∈ SkewAffineLine.mk p₁ v₁ hv₁ ∧ q ∈ SkewAffineLine.mk p₂ v₂ hv₂
    · obtain ⟨q, hq₁, hq₂⟩ := hex
      refine Or.inl ?_
      rw [skewAffineLine_mk_eq_of_mem hv₁ hq₁, skewAffineLine_mk_eq_of_mem hv₂ hq₂]
      exact (SkewAffineLine.mk_eq_mk_iff hv₁ hv₂).mpr ⟨⟨c, hc, hv⟩, ⟨0, by ext <;> simp⟩⟩
    · exact Or.inr fun q hq ↦ hex ⟨q, hq⟩

/-- Over every division ring `K`, `(K × K, SkewAffineLine K)` is a combinatorial affine plane. -/
instance instAffinePlaneSkewCoord (K : Type*) [DivisionRing K] :
    Configuration.AffinePlane (K × K) (SkewAffineLine K) := by
  refine Configuration.AffinePlane.of_playfair ?_ ?_ ?_
  · intro p₁ p₂ hne
    have hv : (p₂.1 - p₁.1, p₂.2 - p₁.2) ≠ (0 : K × K) := sub_pair_ne_zero hne
    refine ⟨SkewAffineLine.mk p₁ (p₂.1 - p₁.1, p₂.2 - p₁.2) hv,
      ⟨base_mem_skewAffineLine_mk _ _ hv, ⟨1, by ext <;> simp⟩⟩, ?_⟩
    rintro l ⟨hp₁, hp₂⟩
    induction l using Quotient.ind with
    | _ r =>
      rcases r with ⟨⟨p, v⟩, hw⟩
      change SkewAffineLine.mk p v hw = SkewAffineLine.mk p₁ (p₂.1 - p₁.1, p₂.2 - p₁.2) hv
      exact skewAffineLine_mk_eq_join_of_mem (p := p) (v := v) hw hp₁ hp₂ hne
  · intro l p hp
    induction l using Quotient.ind with
    | _ r =>
      rcases r with ⟨⟨p₀, v₀⟩, hv₀⟩
      change p ∉ SkewAffineLine.mk p₀ v₀ hv₀ at hp
      refine ⟨SkewAffineLine.mk p v₀ hv₀,
        ⟨base_mem_skewAffineLine_mk p v₀ hv₀, fun q ⟨hqm, hql⟩ ↦ ?_⟩, ?_⟩
      · have hpar : Parallel (K × K)
            (SkewAffineLine.mk p₀ v₀ hv₀) (SkewAffineLine.mk p v₀ hv₀) :=
          (parallel_skewAffineLine_mk_iff hv₀ hv₀).mpr ⟨1, one_ne_zero, by ext <;> simp⟩
        have heq := hpar.eq_of_mem hql hqm
        exact hp (heq ▸ base_mem_skewAffineLine_mk p v₀ hv₀)
      · rintro m ⟨hpm, hdisj⟩
        induction m using Quotient.ind with
        | _ r' =>
          rcases r' with ⟨⟨q₀, w⟩, hw⟩
          change p ∈ SkewAffineLine.mk q₀ w hw at hpm
          have hpar : Parallel (K × K)
              (SkewAffineLine.mk p₀ v₀ hv₀) (SkewAffineLine.mk q₀ w hw) :=
            Or.inr fun x ⟨hx₁, hx₂⟩ ↦ hdisj x ⟨hx₂, hx₁⟩
          obtain ⟨c, hc, hvw⟩ := (parallel_skewAffineLine_mk_iff hv₀ hw).mp hpar
          change SkewAffineLine.mk q₀ w hw = SkewAffineLine.mk p v₀ hv₀
          rw [skewAffineLine_mk_eq_of_mem hw hpm]
          exact ((SkewAffineLine.mk_eq_mk_iff hv₀ hw).mpr
            ⟨⟨c, hc, hvw⟩, ⟨0, by ext <;> simp⟩⟩).symm
  · refine ⟨(0, 0), (1, 0), (0, 1),
      fun h ↦ zero_ne_one (congrArg Prod.fst h),
      fun h ↦ zero_ne_one (congrArg Prod.snd h),
      fun h ↦ one_ne_zero (congrArg Prod.fst h), ?_⟩
    rintro ⟨l, h00, h10', h01⟩
    induction l using Quotient.ind with
    | _ r =>
      rcases r with ⟨⟨p, v⟩, hv⟩
      change (0, 0) ∈ SkewAffineLine.mk p v hv at h00
      change (1, 0) ∈ SkewAffineLine.mk p v hv at h10'
      change (0, 1) ∈ SkewAffineLine.mk p v hv at h01
      have hl := skewAffineLine_mk_eq_join_of_mem hv h00 h10'
        (fun h ↦ zero_ne_one (congrArg Prod.fst h))
      rw [hl, mem_skewAffineLine_mk_iff] at h01
      obtain ⟨t, ht⟩ := h01
      have ht2 : (1 : K) = 0 := by simpa using congrArg Prod.snd ht
      exact one_ne_zero ht2

/-- Joining two distinct points `p ≠ q` in `(K × K, SkewAffineLine K)` yields
`SkewAffineLine.mk p (q.1 - p.1, q.2 - p.2) _`. -/
@[simp, grind =] lemma joinLine_skewCoord_eq_mk {K : Type*} [DivisionRing K]
    {p q : K × K} (hpq : p ≠ q) :
    joinLine (SkewAffineLine K) hpq =
      SkewAffineLine.mk p (q.1 - p.1, q.2 - p.2) (sub_pair_ne_zero hpq) := by
  refine (joinLine_unique hpq (base_mem_skewAffineLine_mk _ _ _) ?_).symm
  exact ⟨1, by ext <;> simp⟩

/-- Membership on `joinLine (SkewAffineLine K) hpq` in coordinates. -/
lemma mem_joinLine_skewCoord_iff {K : Type*} [DivisionRing K]
    {p q r : K × K} (hpq : p ≠ q) :
    r ∈ joinLine (SkewAffineLine K) hpq ↔
      ∃ t : K, r = p + t • (q - p) := by
  rw [joinLine_skewCoord_eq_mk hpq, mem_skewAffineLine_mk_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, by ext <;> simp [congrArg Prod.fst ht, congrArg Prod.snd ht]⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, by ext <;> simp [congrArg Prod.fst ht, congrArg Prod.snd ht]⟩⟩

/-- Parallelism of joining lines in `(K × K, SkewAffineLine K)` in terms of left scalar multiples
of difference vectors. -/
theorem parallel_joinLine_skewCoord_iff {K : Type*} [DivisionRing K]
    {p₁ q₁ p₂ q₂ : K × K} (hpq₁ : p₁ ≠ q₁) (hpq₂ : p₂ ≠ q₂) :
    Parallel (K × K) (joinLine (SkewAffineLine K) hpq₁) (joinLine (SkewAffineLine K) hpq₂) ↔
      ∃ c : K, c ≠ 0 ∧ q₂ - p₂ = c • (q₁ - p₁) := by
  rw [joinLine_skewCoord_eq_mk hpq₁, joinLine_skewCoord_eq_mk hpq₂,
    parallel_skewAffineLine_mk_iff]
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, by
      ext
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨c, hc, by
      ext
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h⟩⟩

end SkewAffinePlaneInstance

section SkewDesarguesAxiom

private lemma linear_indep_of_not_left_prop {K : Type*} [DivisionRing K]
    {u v : K × K} (hu : u ≠ 0) (hv : v ≠ 0)
    (hnp : ¬ ∃ c : K, c ≠ 0 ∧ v = c • u) {a b : K}
    (h : a • u + b • v = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb0
    have hbv : b • v = (-a) • u := by
      have h1 : b • v = -(a • u) := eq_neg_of_add_eq_zero_right h
      rwa [← neg_smul] at h1
    have hv_eq : v = (b⁻¹ * (-a)) • u := by
      have h2 := congrArg (b⁻¹ • ·) hbv
      simpa [← mul_smul, inv_mul_cancel₀ hb0] using h2
    have hcoeff : b⁻¹ * (-a) ≠ 0 := by
      intro h0
      apply hv
      rw [hv_eq, h0, zero_smul]
    exact hnp ⟨b⁻¹ * (-a), hcoeff, hv_eq⟩
  refine ⟨?_, hb⟩
  rw [hb, zero_smul, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_right hu

/-- Desargues' theorem holds in `(K × K, SkewAffineLine K)` over every division ring `K`. -/
theorem desargues_skewCoord {K : Type*} [DivisionRing K]
    {A B C A' B' C' : K × K} (h : IsDesarguesian (SkewAffineLine K) A B C A' B' C') :
    Parallel (K × K) (joinLine (SkewAffineLine K) h.ac_ne)
      (joinLine (SkewAffineLine K) h.a'c'_ne) := by
  obtain ⟨α, _, hAB⟩ := (parallel_joinLine_skewCoord_iff h.ab_ne h.a'b'_ne).mp h.parallel_ab
  obtain ⟨β, _, hBC⟩ := (parallel_joinLine_skewCoord_iff h.bc_ne h.b'c'_ne).mp h.parallel_bc
  rw [parallel_joinLine_skewCoord_iff h.ac_ne h.a'c'_ne]
  rcases h.perspective with ⟨hpar_ab, hpar_bc⟩ | ⟨O, hOA, hOB, hOC⟩
  · -- Case 1: parallel perspective axis (`AA' ∥ BB' ∥ CC'`)
    obtain ⟨cB, _, hBB⟩ := (parallel_joinLine_skewCoord_iff h.aa'_ne h.bb'_ne).mp hpar_ab
    obtain ⟨c'C, _, hCC'⟩ := (parallel_joinLine_skewCoord_iff h.bb'_ne h.cc'_ne).mp hpar_bc
    let u := A' - A
    have hu : u ≠ 0 := sub_ne_zero.mpr h.aa'_ne.symm
    have hBA_ne : B - A ≠ 0 := sub_ne_zero.mpr h.ab_ne.symm
    have hCB_ne : C - B ≠ 0 := sub_ne_zero.mpr h.bc_ne.symm
    have hCC : C' - C = (c'C * cB) • u := by
      rw [hCC', hBB, mul_smul]
    have hnp_BA_u : ¬ ∃ c : K, c ≠ 0 ∧ u = c • (B - A) := by
      rintro ⟨c, _, huc⟩
      have hA'_mem : A' ∈ joinLine (SkewAffineLine K) h.ab_ne :=
        (mem_joinLine_skewCoord_iff h.ab_ne).mpr ⟨c, by dsimp [u] at huc; rw [← huc]; abel⟩
      have heq_l : joinLine (SkewAffineLine K) h.aa'_ne = joinLine (SkewAffineLine K) h.ab_ne :=
        (joinLine_unique h.aa'_ne (left_mem_joinLine h.ab_ne) hA'_mem).symm
      have heq_ab : joinLine (SkewAffineLine K) h.aa'_ne = joinLine (SkewAffineLine K) h.bb'_ne :=
        hpar_ab.eq_of_mem (heq_l ▸ right_mem_joinLine h.ab_ne) (left_mem_joinLine h.bb'_ne)
      exact h.lines_distinct_ab heq_ab
    have hlin_AB : (α - 1) • (B - A) + (1 - cB) • u = 0 := by
      have h1 : B' - A' = (B - A) + (cB - 1) • u := by
        have hB' : B' = cB • u + B := sub_eq_iff_eq_add.mp hBB
        have hA' : A' = u + A := by dsimp [u]; abel
        rw [hB', hA', sub_smul, one_smul]
        abel
      rw [hAB] at h1
      calc
        (α - 1) • (B - A) + (1 - cB) • u =
            (α • (B - A) - (B - A)) + (u - cB • u) := by
          rw [sub_smul, sub_smul, one_smul, one_smul]
        _ = ((B - A) + (cB - 1) • u - (B - A)) + (u - cB • u) := by rw [h1]
        _ = 0 := by rw [sub_smul, one_smul]; abel
    obtain ⟨_, hcB1⟩ := linear_indep_of_not_left_prop hBA_ne hu hnp_BA_u hlin_AB
    have hcB_eq : cB = 1 := (sub_eq_zero.mp hcB1).symm
    have hnp_CB_u : ¬ ∃ c : K, c ≠ 0 ∧ u = c • (C - B) := by
      rintro ⟨c, _, huc⟩
      have hB' : B' = c • (C - B) + B := by
        have h1 : B' = cB • u + B := sub_eq_iff_eq_add.mp hBB
        rwa [hcB_eq, one_smul, huc] at h1
      have hB'_mem : B' ∈ joinLine (SkewAffineLine K) h.bc_ne :=
        (mem_joinLine_skewCoord_iff h.bc_ne).mpr ⟨c, by rw [hB']; abel⟩
      have heq_l : joinLine (SkewAffineLine K) h.bb'_ne = joinLine (SkewAffineLine K) h.bc_ne :=
        (joinLine_unique h.bb'_ne (left_mem_joinLine h.bc_ne) hB'_mem).symm
      have heq_bc : joinLine (SkewAffineLine K) h.bb'_ne = joinLine (SkewAffineLine K) h.cc'_ne :=
        hpar_bc.eq_of_mem (heq_l ▸ right_mem_joinLine h.bc_ne) (left_mem_joinLine h.cc'_ne)
      exact h.lines_distinct_bc heq_bc
    let cC := c'C * cB
    have hlin_BC : (β - 1) • (C - B) + (1 - cC) • u = 0 := by
      have h1 : C' - B' = (C - B) + (cC - 1) • u := by
        have hC' : C' = cC • u + C := sub_eq_iff_eq_add.mp hCC
        have hB' : B' = u + B := by
          have h2 : B' = cB • u + B := sub_eq_iff_eq_add.mp hBB
          rwa [hcB_eq, one_smul] at h2
        rw [hC', hB', sub_smul, one_smul]
        abel
      rw [hBC] at h1
      calc
        (β - 1) • (C - B) + (1 - cC) • u =
            (β • (C - B) - (C - B)) + (u - cC • u) := by
          rw [sub_smul, sub_smul, one_smul, one_smul]
        _ = ((C - B) + (cC - 1) • u - (C - B)) + (u - cC • u) := by rw [h1]
        _ = 0 := by rw [sub_smul, one_smul]; abel
    obtain ⟨_, hcC1⟩ := linear_indep_of_not_left_prop hCB_ne hu hnp_CB_u hlin_BC
    have hcC_eq : cC = 1 := (sub_eq_zero.mp hcC1).symm
    refine ⟨1, one_ne_zero, ?_⟩
    have hC' : C' = u + C := by
      have h2 : C' = cC • u + C := sub_eq_iff_eq_add.mp hCC
      rwa [hcC_eq, one_smul] at h2
    have hA' : A' = u + A := by dsimp [u]; abel
    rw [hC', hA', one_smul]
    abel
  · -- Case 2: central perspective from point `O`
    have hOA_ne : O ≠ A := by
      rintro rfl
      have heq_l : joinLine (SkewAffineLine K) h.ab_ne = joinLine (SkewAffineLine K) h.bb'_ne :=
        (joinLine_unique h.ab_ne hOB (left_mem_joinLine h.bb'_ne)).symm
      have hB'_in : B' ∈ joinLine (SkewAffineLine K) h.ab_ne :=
        heq_l ▸ right_mem_joinLine h.bb'_ne
      exact h.distinct_ab (h.parallel_ab.eq_of_mem hB'_in (right_mem_joinLine h.a'b'_ne))
    have hOA'_ne : O ≠ A' := by
      rintro rfl
      have heq_l : joinLine (SkewAffineLine K) h.a'b'_ne = joinLine (SkewAffineLine K) h.bb'_ne :=
        (joinLine_unique h.a'b'_ne hOB (right_mem_joinLine h.bb'_ne)).symm
      have hB_in : B ∈ joinLine (SkewAffineLine K) h.a'b'_ne :=
        heq_l ▸ left_mem_joinLine h.bb'_ne
      exact h.distinct_ab (h.parallel_ab.eq_of_mem (right_mem_joinLine h.ab_ne) hB_in)
    have hOB_ne : O ≠ B := by
      rintro rfl
      have heq_l : joinLine (SkewAffineLine K) h.ab_ne = joinLine (SkewAffineLine K) h.aa'_ne :=
        (joinLine_unique h.ab_ne (left_mem_joinLine h.aa'_ne) hOA).symm
      have hA'_in : A' ∈ joinLine (SkewAffineLine K) h.ab_ne :=
        heq_l ▸ right_mem_joinLine h.aa'_ne
      exact h.distinct_ab (h.parallel_ab.eq_of_mem hA'_in (left_mem_joinLine h.a'b'_ne))
    have hOB'_ne : O ≠ B' := by
      rintro rfl
      have heq_l : joinLine (SkewAffineLine K) h.a'b'_ne = joinLine (SkewAffineLine K) h.aa'_ne :=
        (joinLine_unique h.a'b'_ne (right_mem_joinLine h.aa'_ne) hOA).symm
      have hA_in : A ∈ joinLine (SkewAffineLine K) h.a'b'_ne :=
        heq_l ▸ left_mem_joinLine h.aa'_ne
      exact h.distinct_ab (h.parallel_ab.eq_of_mem (left_mem_joinLine h.ab_ne) hA_in)
    have hOC_ne : O ≠ C := by
      rintro rfl
      have heq_l : joinLine (SkewAffineLine K) h.bc_ne = joinLine (SkewAffineLine K) h.bb'_ne :=
        (joinLine_unique h.bc_ne (left_mem_joinLine h.bb'_ne) hOB).symm
      have hB'_in : B' ∈ joinLine (SkewAffineLine K) h.bc_ne :=
        heq_l ▸ right_mem_joinLine h.bb'_ne
      exact h.distinct_bc (h.parallel_bc.eq_of_mem hB'_in (left_mem_joinLine h.b'c'_ne))
    have hOC'_ne : O ≠ C' := by
      rintro rfl
      have heq_l : joinLine (SkewAffineLine K) h.b'c'_ne = joinLine (SkewAffineLine K) h.bb'_ne :=
        (joinLine_unique h.b'c'_ne (right_mem_joinLine h.bb'_ne) hOB).symm
      have hB_in : B ∈ joinLine (SkewAffineLine K) h.b'c'_ne :=
        heq_l ▸ left_mem_joinLine h.bb'_ne
      exact h.distinct_bc (h.parallel_bc.eq_of_mem (left_mem_joinLine h.bc_ne) hB_in)
    have hA'_on_OA : A' ∈ joinLine (SkewAffineLine K) hOA_ne :=
      (joinLine_unique hOA_ne hOA (left_mem_joinLine h.aa'_ne)) ▸ right_mem_joinLine h.aa'_ne
    have hB'_on_OB : B' ∈ joinLine (SkewAffineLine K) hOB_ne :=
      (joinLine_unique hOB_ne hOB (left_mem_joinLine h.bb'_ne)) ▸ right_mem_joinLine h.bb'_ne
    have hC'_on_OC : C' ∈ joinLine (SkewAffineLine K) hOC_ne :=
      (joinLine_unique hOC_ne hOC (left_mem_joinLine h.cc'_ne)) ▸ right_mem_joinLine h.cc'_ne
    obtain ⟨tA, htA_eq⟩ := (mem_joinLine_skewCoord_iff hOA_ne).mp hA'_on_OA
    obtain ⟨tB, htB_eq⟩ := (mem_joinLine_skewCoord_iff hOB_ne).mp hB'_on_OB
    obtain ⟨tC, htC_eq⟩ := (mem_joinLine_skewCoord_iff hOC_ne).mp hC'_on_OC
    let a := A - O
    let b := B - O
    let c := C - O
    have ha : a ≠ 0 := sub_ne_zero.mpr hOA_ne.symm
    have hb : b ≠ 0 := sub_ne_zero.mpr hOB_ne.symm
    have hc : c ≠ 0 := sub_ne_zero.mpr hOC_ne.symm
    have ha' : A' - O = tA • a := by dsimp [a]; rw [htA_eq]; abel
    have hb' : B' - O = tB • b := by dsimp [b]; rw [htB_eq]; abel
    have hc' : C' - O = tC • c := by dsimp [c]; rw [htC_eq]; abel
    have htA_ne : tA ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha'
      exact hOA'_ne (sub_eq_zero.mp ha').symm
    have hnp_ab : ¬ ∃ k : K, k ≠ 0 ∧ b = k • a := by
      rintro ⟨k, _, hbk⟩
      have hB_on_OA : B ∈ joinLine (SkewAffineLine K) hOA_ne :=
        (mem_joinLine_skewCoord_iff hOA_ne).mpr ⟨k, by dsimp [a, b] at hbk; rw [← hbk]; abel⟩
      have hOA_eq : joinLine (SkewAffineLine K) h.aa'_ne = joinLine (SkewAffineLine K) hOB_ne :=
        (joinLine_unique hOA_ne hOA (left_mem_joinLine h.aa'_ne)).trans
          (joinLine_unique hOB_ne (left_mem_joinLine hOA_ne) hB_on_OA)
      have hOB_eq : joinLine (SkewAffineLine K) h.bb'_ne = joinLine (SkewAffineLine K) hOB_ne :=
        joinLine_unique hOB_ne hOB (left_mem_joinLine h.bb'_ne)
      exact h.lines_distinct_ab (hOA_eq.trans hOB_eq.symm)
    have hlin_ab : (α - tA) • a + (tB - α) • b = 0 := by
      have hdiff1 : B' - A' = tB • b - tA • a := by
        have h1 : B' = tB • b + O := sub_eq_iff_eq_add.mp hb'
        have h2 : A' = tA • a + O := sub_eq_iff_eq_add.mp ha'
        rw [h1, h2]; abel
      have hdiff2 : B - A = b - a := by dsimp [a, b]; abel
      rw [hAB, hdiff2, smul_sub] at hdiff1
      calc
        (α - tA) • a + (tB - α) • b =
            (tB • b - tA • a) - (α • b - α • a) := by
          rw [sub_smul, sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr hdiff1.symm
    obtain ⟨hα_tA, htB_α⟩ := linear_indep_of_not_left_prop ha hb hnp_ab hlin_ab
    have htA_eq_α : tA = α := (sub_eq_zero.mp hα_tA).symm
    have htB_eq_α : tB = α := sub_eq_zero.mp htB_α
    have hnp_bc : ¬ ∃ k : K, k ≠ 0 ∧ c = k • b := by
      rintro ⟨k, _, hck⟩
      have hC_on_OB : C ∈ joinLine (SkewAffineLine K) hOB_ne :=
        (mem_joinLine_skewCoord_iff hOB_ne).mpr ⟨k, by dsimp [b, c] at hck; rw [← hck]; abel⟩
      have hOB_eq : joinLine (SkewAffineLine K) h.bb'_ne = joinLine (SkewAffineLine K) hOC_ne :=
        (joinLine_unique hOB_ne hOB (left_mem_joinLine h.bb'_ne)).trans
          (joinLine_unique hOC_ne (left_mem_joinLine hOB_ne) hC_on_OB)
      have hOC_eq : joinLine (SkewAffineLine K) h.cc'_ne = joinLine (SkewAffineLine K) hOC_ne :=
        joinLine_unique hOC_ne hOC (left_mem_joinLine h.cc'_ne)
      exact h.lines_distinct_bc (hOB_eq.trans hOC_eq.symm)
    have hlin_bc : (β - tB) • b + (tC - β) • c = 0 := by
      have hdiff1 : C' - B' = tC • c - tB • b := by
        have h1 : C' = tC • c + O := sub_eq_iff_eq_add.mp hc'
        have h2 : B' = tB • b + O := sub_eq_iff_eq_add.mp hb'
        rw [h1, h2]; abel
      have hdiff2 : C - B = c - b := by dsimp [b, c]; abel
      rw [hBC, hdiff2, smul_sub] at hdiff1
      calc
        (β - tB) • b + (tC - β) • c =
            (tC • c - tB • b) - (β • c - β • b) := by
          rw [sub_smul, sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr hdiff1.symm
    obtain ⟨hβ_tB, htC_β⟩ := linear_indep_of_not_left_prop hb hc hnp_bc hlin_bc
    have htC_eq_tA : tC = tA := by
      rw [sub_eq_zero.mp htC_β, sub_eq_zero.mp hβ_tB, htB_eq_α, htA_eq_α]
    refine ⟨tA, htA_ne, ?_⟩
    have h3 : C - A = c - a := by dsimp [a, c]; abel
    rw [h3]
    calc
      C' - A' = (C' - O) - (A' - O) := by abel
      _ = tC • c - tA • a := by rw [hc', ha']
      _ = tA • c - tA • a := by rw [htC_eq_tA]
      _ = tA • (c - a) := (smul_sub tA c a).symm

/-- Over every division ring `K`, `(K × K, SkewAffineLine K)` is a Desargues affine plane. -/
instance instIsDesarguesAffinePlaneSkewCoord (K : Type*) [DivisionRing K] :
    IsDesarguesAffinePlane (K × K) (SkewAffineLine K) where
  desargues := desargues_skewCoord

end SkewDesarguesAxiom

section CoordinateTranslationsAndDilatations

variable {K : Type*} [DivisionRing K]

/-- Line action induced by coordinate translation `(x, y) ↦ (x + u, y + v)`. -/
def coordTransLineMap (u v : K) : SkewAffineLine K → SkewAffineLine K :=
  Quotient.lift
    (fun r : SkewLineRep K ↦ SkewAffineLine.mk (r.1.1.1 + u, r.1.1.2 + v) r.1.2 r.2)
    (fun r₁ r₂ h ↦ by
      rcases h with ⟨⟨c, hc, hv⟩, ⟨t, hp⟩⟩
      refine (SkewAffineLine.mk_eq_mk_iff r₁.2 r₂.2).mpr ⟨⟨c, hc, hv⟩, ⟨t, ?_⟩⟩
      ext <;> simp [congrArg Prod.fst hp, congrArg Prod.snd hp, add_right_comm])

/-- Evaluation of `coordTransLineMap u v` on `SkewAffineLine.mk p w hw`. -/
@[simp, grind =] lemma coordTransLineMap_mk (u v : K) (p w : K × K) (hw : w ≠ 0) :
    coordTransLineMap u v (SkewAffineLine.mk p w hw) =
      SkewAffineLine.mk (p.1 + u, p.2 + v) w hw := rfl

/-- Coordinate translation `(x, y) ↦ (x + u, y + v)` as a collineation of
`(K × K, SkewAffineLine K)`. -/
def coordTranslation (u v : K) :
    Configuration.Collineation (K × K) (SkewAffineLine K) where
  pointEquiv :=
    { toFun := fun p ↦ (p.1 + u, p.2 + v)
      invFun := fun p ↦ (p.1 - u, p.2 - v)
      left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp }
  lineEquiv :=
    { toFun := coordTransLineMap u v
      invFun := coordTransLineMap (-u) (-v)
      left_inv := fun l ↦ by
        induction l using Quotient.ind with
        | _ r =>
          rcases r with ⟨⟨p, w⟩, hw⟩
          change coordTransLineMap (-u) (-v)
            (coordTransLineMap u v (SkewAffineLine.mk p w hw)) = SkewAffineLine.mk p w hw
          simp
      right_inv := fun l ↦ by
        induction l using Quotient.ind with
        | _ r =>
          rcases r with ⟨⟨p, w⟩, hw⟩
          change coordTransLineMap u v
            (coordTransLineMap (-u) (-v) (SkewAffineLine.mk p w hw)) = SkewAffineLine.mk p w hw
          simp }
  mem_iff' {p l} := by
    induction l using Quotient.ind with
    | _ r =>
      rcases r with ⟨⟨p₀, w⟩, hw⟩
      change (p.1 + u, p.2 + v) ∈ SkewAffineLine.mk (p₀.1 + u, p₀.2 + v) w hw ↔
        p ∈ SkewAffineLine.mk p₀ w hw
      simp only [mem_skewAffineLine_mk_iff]
      refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
      · ext
        · exact add_right_cancel ((congrArg Prod.fst ht).trans (add_right_comm _ _ _))
        · exact add_right_cancel ((congrArg Prod.snd ht).trans (add_right_comm _ _ _))
      · ext <;> simp [congrArg Prod.fst ht, congrArg Prod.snd ht, add_right_comm]

/-- Action of `coordTranslation u v` on points. -/
@[simp, grind =] lemma coordTranslation_pointEquiv_apply (u v : K) (p : K × K) :
    (coordTranslation u v).pointEquiv p = (p.1 + u, p.2 + v) := rfl

/-- Action of `coordTranslation u v` on `SkewAffineLine.mk p w hw`. -/
@[simp, grind =] lemma coordTranslation_lineEquiv_mk (u v : K) (p w : K × K) (hw : w ≠ 0) :
    (coordTranslation u v).lineEquiv (SkewAffineLine.mk p w hw) =
      SkewAffineLine.mk (p.1 + u, p.2 + v) w hw := rfl

/-- Every coordinate translation `coordTranslation u v` satisfies `IsTranslation`. -/
theorem isTranslation_coordTranslation (u v : K) :
    IsTranslation (coordTranslation u v) := by
  refine ⟨fun l ↦ ?_, ?_⟩
  · induction l using Quotient.ind with
    | _ r =>
      rcases r with ⟨⟨p, w⟩, hw⟩
      change Parallel (K × K)
        ((coordTranslation u v).lineEquiv (SkewAffineLine.mk p w hw))
        (SkewAffineLine.mk p w hw)
      rw [coordTranslation_lineEquiv_mk]
      exact (parallel_skewAffineLine_mk_iff hw hw).mpr ⟨1, one_ne_zero, by ext <;> simp⟩
  · by_cases huv : u = 0 ∧ v = 0
    · refine Or.inl (Collineation.ext (Equiv.ext fun p ↦ ?_) (Equiv.ext fun l ↦ ?_))
      · simp [huv.1, huv.2]
      · induction l using Quotient.ind with
        | _ r =>
          rcases r with ⟨⟨p₀, w⟩, hw⟩
          change (coordTranslation u v).lineEquiv (SkewAffineLine.mk p₀ w hw) =
            SkewAffineLine.mk p₀ w hw
          simp [huv.1, huv.2]
    · refine Or.inr fun p hp ↦ huv ?_
      refine ⟨?_, ?_⟩
      · have h1 : u + p.1 = 0 + p.1 := by
          simpa [add_comm] using congrArg Prod.fst hp
        exact add_right_cancel h1
      · have h2 : v + p.2 = 0 + p.2 := by
          simpa [add_comm] using congrArg Prod.snd hp
        exact add_right_cancel h2

/-- If `u ≠ 0 ∨ v ≠ 0`, then `coordTranslation u v` is not the identity collineation. -/
theorem coordTranslation_ne_one_of_ne_zero {u v : K} (h : u ≠ 0 ∨ v ≠ 0) :
    coordTranslation u v ≠ 1 := by
  intro h1
  have hp := congrArg (fun g : Collineation (K × K) (SkewAffineLine K) ↦ g.pointEquiv (0, 0)) h1
  simp only [coordTranslation_pointEquiv_apply, zero_add, Collineation.one_pointEquiv,
    Equiv.refl_apply] at hp
  rcases h with hu | hv
  · exact hu (congrArg Prod.fst hp)
  · exact hv (congrArg Prod.snd hp)

/-- Point map `(x, y) ↦ (p₀.1 + c * (x - p₀.1), p₀.2 + c * (y - p₀.2))` for left scaling. -/
def coordScalePt (p₀ : K × K) (c : K) (p : K × K) : K × K :=
  (p₀.1 + c * (p.1 - p₀.1), p₀.2 + c * (p.2 - p₀.2))

/-- Inverse identity `coordScalePt p₀ c⁻¹ (coordScalePt p₀ c p) = p`. -/
lemma coordScalePt_invol (p₀ : K × K) {c : K} (hc : c ≠ 0) (p : K × K) :
    coordScalePt p₀ c⁻¹ (coordScalePt p₀ c p) = p := by
  ext <;> simp [coordScalePt, ← mul_assoc, inv_mul_cancel₀ hc]

/-- Line map induced by left scaling `coordScalePt p₀ c` for `c ≠ 0`. -/
def coordScaleLineMap (p₀ : K × K) {c : K} (hc : c ≠ 0) :
    SkewAffineLine K → SkewAffineLine K :=
  Quotient.lift
    (fun r : SkewLineRep K ↦
      SkewAffineLine.mk (coordScalePt p₀ c r.1.1) (c * r.1.2.1, c * r.1.2.2)
        (prod_smul_ne_zero hc r.2))
    (fun r₁ r₂ h ↦ by
      rcases h with ⟨⟨k, hk, hv⟩, ⟨t, hp⟩⟩
      refine (SkewAffineLine.mk_eq_mk_iff _ _).mpr ⟨⟨c * k * c⁻¹, ?_, ?_⟩, ⟨c * t * c⁻¹, ?_⟩⟩
      · exact mul_ne_zero (mul_ne_zero hc hk) (inv_ne_zero hc)
      · ext
        · dsimp
          rw [congrArg Prod.fst hv, ← mul_assoc (c * k * c⁻¹) c, mul_assoc (c * k) c⁻¹ c,
            inv_mul_cancel₀ hc, mul_one, mul_assoc]
        · dsimp
          rw [congrArg Prod.snd hv, ← mul_assoc (c * k * c⁻¹) c, mul_assoc (c * k) c⁻¹ c,
            inv_mul_cancel₀ hc, mul_one, mul_assoc]
      · ext
        · dsimp [coordScalePt]
          rw [congrArg Prod.fst hp]
          have h1 : r₁.1.1.1 + t * r₁.1.2.1 - p₀.1 = (r₁.1.1.1 - p₀.1) + t * r₁.1.2.1 := by abel
          rw [h1, mul_add, ← mul_assoc (c * t * c⁻¹) c, mul_assoc (c * t) c⁻¹ c,
            inv_mul_cancel₀ hc, mul_one, mul_assoc, add_assoc]
        · dsimp [coordScalePt]
          rw [congrArg Prod.snd hp]
          have h2 : r₁.1.1.2 + t * r₁.1.2.2 - p₀.2 = (r₁.1.1.2 - p₀.2) + t * r₁.1.2.2 := by abel
          rw [h2, mul_add, ← mul_assoc (c * t * c⁻¹) c, mul_assoc (c * t) c⁻¹ c,
            inv_mul_cancel₀ hc, mul_one, mul_assoc, add_assoc])

/-- Evaluation of `coordScaleLineMap p₀ hc` on `SkewAffineLine.mk q w hw`. -/
@[simp, grind =] lemma coordScaleLineMap_mk (p₀ : K × K) {c : K} (hc : c ≠ 0)
    (q w : K × K) (hw : w ≠ 0) :
    coordScaleLineMap p₀ hc (SkewAffineLine.mk q w hw) =
      SkewAffineLine.mk (coordScalePt p₀ c q) (c * w.1, c * w.2)
        (prod_smul_ne_zero hc hw) := rfl

/-- Left-scaling dilatation `(x, y) ↦ (p₀.1 + c * (x - p₀.1), p₀.2 + c * (y - p₀.2))` with center
`p₀` and nonzero scalar `c : K` as a collineation of `(K × K, SkewAffineLine K)`. -/
def coordScale (p₀ : K × K) {c : K} (hc : c ≠ 0) :
    Configuration.Collineation (K × K) (SkewAffineLine K) where
  pointEquiv :=
    { toFun := coordScalePt p₀ c
      invFun := coordScalePt p₀ c⁻¹
      left_inv := coordScalePt_invol p₀ hc
      right_inv := fun p ↦ by simpa using coordScalePt_invol p₀ (inv_ne_zero hc) p }
  lineEquiv :=
    { toFun := coordScaleLineMap p₀ hc
      invFun := coordScaleLineMap p₀ (inv_ne_zero hc)
      left_inv := fun l ↦ by
        induction l using Quotient.ind with
        | _ r =>
          rcases r with ⟨⟨q, w⟩, hw⟩
          change coordScaleLineMap p₀ (inv_ne_zero hc)
            (coordScaleLineMap p₀ hc (SkewAffineLine.mk q w hw)) = SkewAffineLine.mk q w hw
          rw [coordScaleLineMap_mk, coordScaleLineMap_mk]
          refine (SkewAffineLine.mk_eq_mk_iff _ _).mpr ⟨⟨1, one_ne_zero, ?_⟩, ⟨0, ?_⟩⟩
          · ext <;> simp [← mul_assoc, inv_mul_cancel₀ hc]
          · ext <;> simp [coordScalePt_invol p₀ hc]
      right_inv := fun l ↦ by
        induction l using Quotient.ind with
        | _ r =>
          rcases r with ⟨⟨q, w⟩, hw⟩
          change coordScaleLineMap p₀ hc
            (coordScaleLineMap p₀ (inv_ne_zero hc) (SkewAffineLine.mk q w hw)) =
            SkewAffineLine.mk q w hw
          rw [coordScaleLineMap_mk, coordScaleLineMap_mk]
          refine (SkewAffineLine.mk_eq_mk_iff _ _).mpr ⟨⟨1, one_ne_zero, ?_⟩, ⟨0, ?_⟩⟩
          · ext <;> simp [← mul_assoc, mul_inv_cancel₀ hc]
          · ext
            · dsimp
              have hinv := congrArg Prod.fst (coordScalePt_invol p₀ (inv_ne_zero hc) q)
              rw [inv_inv] at hinv
              simpa using hinv.symm
            · dsimp
              have hinv := congrArg Prod.snd (coordScalePt_invol p₀ (inv_ne_zero hc) q)
              rw [inv_inv] at hinv
              simpa using hinv.symm }
  mem_iff' {p l} := by
    induction l using Quotient.ind with
    | _ r =>
      rcases r with ⟨⟨q, w⟩, hw⟩
      change coordScalePt p₀ c p ∈ SkewAffineLine.mk (coordScalePt p₀ c q)
          (c * w.1, c * w.2) (prod_smul_ne_zero hc hw) ↔
        p ∈ SkewAffineLine.mk q w hw
      simp only [mem_skewAffineLine_mk_iff]
      refine ⟨fun ⟨s, hs⟩ ↦ ⟨c⁻¹ * s * c, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨c * t * c⁻¹, ?_⟩⟩
      · have hinv := congrArg (coordScalePt p₀ c⁻¹) hs
        rw [coordScalePt_invol p₀ hc] at hinv
        ext
        · have h1 := congrArg Prod.fst hinv
          dsimp [coordScalePt] at h1
          have hsub : p₀.1 + c * (q.1 - p₀.1) + s * (c * w.1) - p₀.1 =
              c * (q.1 - p₀.1) + s * (c * w.1) := by abel
          rw [hsub, mul_add, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc, one_mul,
            ← mul_assoc c⁻¹ s, ← mul_assoc (c⁻¹ * s), ← add_assoc, add_sub_cancel] at h1
          exact h1
        · have h2 := congrArg Prod.snd hinv
          dsimp [coordScalePt] at h2
          have hsub : p₀.2 + c * (q.2 - p₀.2) + s * (c * w.2) - p₀.2 =
              c * (q.2 - p₀.2) + s * (c * w.2) := by abel
          rw [hsub, mul_add, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc, one_mul,
            ← mul_assoc c⁻¹ s, ← mul_assoc (c⁻¹ * s), ← add_assoc, add_sub_cancel] at h2
          exact h2
      · ext
        · dsimp [coordScalePt]
          rw [congrArg Prod.fst ht]
          have hsub : q.1 + t * w.1 - p₀.1 = (q.1 - p₀.1) + t * w.1 := by abel
          rw [hsub, mul_add, ← mul_assoc (c * t * c⁻¹) c, mul_assoc (c * t) c⁻¹ c,
            inv_mul_cancel₀ hc, mul_one, mul_assoc, add_assoc]
        · dsimp [coordScalePt]
          rw [congrArg Prod.snd ht]
          have hsub : q.2 + t * w.2 - p₀.2 = (q.2 - p₀.2) + t * w.2 := by abel
          rw [hsub, mul_add, ← mul_assoc (c * t * c⁻¹) c, mul_assoc (c * t) c⁻¹ c,
            inv_mul_cancel₀ hc, mul_one, mul_assoc, add_assoc]

/-- Action of `coordScale p₀ hc` on points. -/
@[simp, grind =] lemma coordScale_pointEquiv_apply (p₀ : K × K) {c : K} (hc : c ≠ 0) (p : K × K) :
    (coordScale p₀ hc).pointEquiv p = (p₀.1 + c * (p.1 - p₀.1), p₀.2 + c * (p.2 - p₀.2)) := rfl

/-- Action of `coordScale p₀ hc` on `SkewAffineLine.mk q w hw`. -/
@[simp, grind =] lemma coordScale_lineEquiv_mk (p₀ : K × K) {c : K} (hc : c ≠ 0)
    (q w : K × K) (hw : w ≠ 0) :
    (coordScale p₀ hc).lineEquiv (SkewAffineLine.mk q w hw) =
      SkewAffineLine.mk (p₀.1 + c * (q.1 - p₀.1), p₀.2 + c * (q.2 - p₀.2))
        (c * w.1, c * w.2) (prod_smul_ne_zero hc hw) := by
  dsimp [coordScale, coordScaleLineMap, coordScalePt]
  rfl

/-- The center `p₀` is fixed by `coordScale p₀ hc`. -/
lemma coordScale_pointEquiv_center (p₀ : K × K) {c : K} (hc : c ≠ 0) :
    (coordScale p₀ hc).pointEquiv p₀ = p₀ := by
  ext <;> simp

/-- Every left-scaling map `coordScale p₀ hc` is a dilatation (`IsDilatation`). -/
theorem isDilatation_coordScale (p₀ : K × K) {c : K} (hc : c ≠ 0) :
    IsDilatation (coordScale p₀ hc) := by
  intro l
  induction l using Quotient.ind with
  | _ r =>
    rcases r with ⟨⟨q, w⟩, hw⟩
    change Parallel (K × K)
      ((coordScale p₀ hc).lineEquiv (SkewAffineLine.mk q w hw))
      (SkewAffineLine.mk q w hw)
    rw [coordScale_lineEquiv_mk]
    exact (parallel_skewAffineLine_mk_iff (prod_smul_ne_zero hc hw) hw).mpr
      ⟨c⁻¹, inv_ne_zero hc, by ext <;> simp [← mul_assoc, inv_mul_cancel₀ hc]⟩

/-- If `c ≠ 1`, then `coordScale p₀ hc` is not the identity collineation. -/
theorem coordScale_ne_one_of_ne_one (p₀ : K × K) {c : K} (hc : c ≠ 0) (hc1 : c ≠ 1) :
    coordScale p₀ hc ≠ 1 := by
  intro h1
  have hp := congrArg (fun g : Collineation (K × K) (SkewAffineLine K) ↦
    g.pointEquiv (p₀.1 + 1, p₀.2)) h1
  simp only [coordScale_pointEquiv_apply, add_sub_cancel_left, mul_one,
    Collineation.one_pointEquiv, Equiv.refl_apply] at hp
  have hc_eq : c + p₀.1 = 1 + p₀.1 := by
    simpa [add_comm] using congrArg Prod.fst hp
  exact hc1 (add_right_cancel hc_eq)

end CoordinateTranslationsAndDilatations

section QuaternionWitnesses

open scoped Quaternion

/-- Imaginary unit `i` in the real quaternions `ℍ[ℝ]`. -/
def quatI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- Imaginary unit `j` in the real quaternions `ℍ[ℝ]`. -/
def quatJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- Real part of `quatI` is `0`. -/
@[simp] lemma quatI_re : quatI.re = 0 := rfl
/-- First imaginary component of `quatI` is `1`. -/
@[simp] lemma quatI_imI : quatI.imI = 1 := rfl
/-- Second imaginary component of `quatI` is `0`. -/
@[simp] lemma quatI_imJ : quatI.imJ = 0 := rfl
/-- Third imaginary component of `quatI` is `0`. -/
@[simp] lemma quatI_imK : quatI.imK = 0 := rfl

/-- Real part of `quatJ` is `0`. -/
@[simp] lemma quatJ_re : quatJ.re = 0 := rfl
/-- First imaginary component of `quatJ` is `0`. -/
@[simp] lemma quatJ_imI : quatJ.imI = 0 := rfl
/-- Second imaginary component of `quatJ` is `1`. -/
@[simp] lemma quatJ_imJ : quatJ.imJ = 1 := rfl
/-- Third imaginary component of `quatJ` is `0`. -/
@[simp] lemma quatJ_imK : quatJ.imK = 0 := rfl

/-- In `Quaternion ℝ`, `i * j ≠ j * i`, witnessing non-commutativity of the skew field `ℍ[ℝ]`. -/
theorem quaternion_i_mul_j_ne_j_mul_i :
    quatI * quatJ ≠ quatJ * quatI := by
  intro h
  have hk := congrArg QuaternionAlgebra.imK h
  simp at hk
  norm_num at hk

/-- `quatJ` is nonzero in `ℍ[ℝ]`. -/
theorem quaternion_j_ne_zero : quatJ ≠ 0 := by
  intro h
  have hj := congrArg QuaternionAlgebra.imJ h
  simp at hj

/-- `quatI + quatJ` is nonzero in `ℍ[ℝ]`. -/
theorem quaternion_i_add_j_ne_zero : quatI + quatJ ≠ 0 := by
  intro h
  have hi := congrArg QuaternionAlgebra.imI h
  simp at hi

/-- `quatI + quatJ ≠ 1` in `ℍ[ℝ]`. -/
theorem quaternion_i_add_j_ne_one : quatI + quatJ ≠ 1 := by
  intro h
  have hi := congrArg QuaternionAlgebra.imI h
  simp at hi

/-- `quatJ ≠ 1` in `ℍ[ℝ]`. -/
theorem quaternion_j_ne_one : quatJ ≠ 1 := by
  intro h
  have hj := congrArg QuaternionAlgebra.imJ h
  simp at hj

/-- Concrete non-identity translation `(x, y) ↦ (x + i, y + j)` on the quaternionic Desargues
affine plane `(ℍ[ℝ] × ℍ[ℝ], SkewAffineLine ℍ[ℝ])`. -/
noncomputable def quaternionTranslation :
    Configuration.Collineation (ℍ[ℝ] × ℍ[ℝ]) (SkewAffineLine ℍ[ℝ]) :=
  coordTranslation quatI quatJ

/-- `quaternionTranslation` is a translation. -/
theorem isTranslation_quaternionTranslation : IsTranslation quaternionTranslation :=
  isTranslation_coordTranslation quatI quatJ

/-- `quaternionTranslation` is not the identity collineation. -/
theorem quaternionTranslation_ne_one : quaternionTranslation ≠ 1 :=
  coordTranslation_ne_one_of_ne_zero (Or.inr quaternion_j_ne_zero)

/-- The horizontal axis `y = 0` in the quaternionic affine plane `ℍ[ℝ] × ℍ[ℝ]`. -/
noncomputable def quaternionXAxis : SkewAffineLine ℍ[ℝ] :=
  SkewAffineLine.mk (0, 0) (1, 0) (by simp)

/-- Concrete dilatation on `(ℍ[ℝ] × ℍ[ℝ], SkewAffineLine ℍ[ℝ])` with center `(i, j)` off the
x-axis and non-commutative scaling factor `i + j`. -/
noncomputable def quaternionDilatationOffAxis :
    Configuration.Collineation (ℍ[ℝ] × ℍ[ℝ]) (SkewAffineLine ℍ[ℝ]) :=
  coordScale (quatI, quatJ) quaternion_i_add_j_ne_zero

/-- `quaternionDilatationOffAxis` is a dilatation. -/
theorem isDilatation_quaternionDilatationOffAxis :
    IsDilatation quaternionDilatationOffAxis :=
  isDilatation_coordScale (quatI, quatJ) quaternion_i_add_j_ne_zero

/-- The center `(i, j)` of `quaternionDilatationOffAxis` does not lie on `quaternionXAxis`. -/
theorem quaternionDilatationOffAxis_center_not_mem_xAxis :
    (quatI, quatJ) ∉ quaternionXAxis := by
  rw [quaternionXAxis, mem_skewAffineLine_mk_iff]
  rintro ⟨t, ht⟩
  have h2 : quatJ = 0 := by simpa using congrArg Prod.snd ht
  exact quaternion_j_ne_zero h2

/-- `quaternionDilatationOffAxis` fixes its center `(i, j)`. -/
theorem quaternionDilatationOffAxis_fixes_center :
    quaternionDilatationOffAxis.pointEquiv (quatI, quatJ) = (quatI, quatJ) :=
  coordScale_pointEquiv_center (quatI, quatJ) quaternion_i_add_j_ne_zero

/-- `quaternionDilatationOffAxis` is not the identity collineation. -/
theorem quaternionDilatationOffAxis_ne_one : quaternionDilatationOffAxis ≠ 1 :=
  coordScale_ne_one_of_ne_one (quatI, quatJ)
    quaternion_i_add_j_ne_zero quaternion_i_add_j_ne_one

/-- Concrete dilatation on `(ℍ[ℝ] × ℍ[ℝ], SkewAffineLine ℍ[ℝ])` with center `(i, 0)` on the
x-axis and scaling factor `j`. -/
noncomputable def quaternionDilatationOnAxis :
    Configuration.Collineation (ℍ[ℝ] × ℍ[ℝ]) (SkewAffineLine ℍ[ℝ]) :=
  coordScale (quatI, 0) quaternion_j_ne_zero

/-- `quaternionDilatationOnAxis` is a dilatation. -/
theorem isDilatation_quaternionDilatationOnAxis :
    IsDilatation quaternionDilatationOnAxis :=
  isDilatation_coordScale (quatI, 0) quaternion_j_ne_zero

/-- The center `(i, 0)` of `quaternionDilatationOnAxis` lies on `quaternionXAxis`. -/
theorem quaternionDilatationOnAxis_center_mem_xAxis :
    (quatI, (0 : ℍ[ℝ])) ∈ quaternionXAxis := by
  rw [quaternionXAxis, mem_skewAffineLine_mk_iff]
  exact ⟨quatI, by ext <;> simp⟩

/-- `quaternionDilatationOnAxis` fixes its center `(i, 0)`. -/
theorem quaternionDilatationOnAxis_fixes_center :
    quaternionDilatationOnAxis.pointEquiv (quatI, 0) = (quatI, 0) :=
  coordScale_pointEquiv_center (quatI, 0) quaternion_j_ne_zero

/-- `quaternionDilatationOnAxis` is not the identity collineation. -/
theorem quaternionDilatationOnAxis_ne_one : quaternionDilatationOnAxis ≠ 1 :=
  coordScale_ne_one_of_ne_one (quatI, 0) quaternion_j_ne_zero quaternion_j_ne_one

/-- Joint non-vacuity witness: `(ℍ[ℝ] × ℍ[ℝ], SkewAffineLine ℍ[ℝ])` is a Desargues affine plane
over a non-commutative division ring possessing a non-identity translation, a non-identity
dilatation centered off the x-axis, and a non-identity dilatation centered on the x-axis. -/
theorem exists_noncomm_desargues_witnesses :
    IsDesarguesAffinePlane (ℍ[ℝ] × ℍ[ℝ]) (SkewAffineLine ℍ[ℝ]) ∧
      (quatI * quatJ ≠ quatJ * quatI) ∧
      (IsTranslation quaternionTranslation ∧ quaternionTranslation ≠ 1) ∧
      (IsDilatation quaternionDilatationOffAxis ∧
        quaternionDilatationOffAxis ≠ 1 ∧
        (quatI, quatJ) ∉ quaternionXAxis) ∧
      (IsDilatation quaternionDilatationOnAxis ∧
        quaternionDilatationOnAxis ≠ 1 ∧
        (quatI, (0 : ℍ[ℝ])) ∈ quaternionXAxis) :=
  ⟨inferInstance,
   quaternion_i_mul_j_ne_j_mul_i,
   ⟨isTranslation_quaternionTranslation, quaternionTranslation_ne_one⟩,
   ⟨isDilatation_quaternionDilatationOffAxis, quaternionDilatationOffAxis_ne_one,
    quaternionDilatationOffAxis_center_not_mem_xAxis⟩,
   ⟨isDilatation_quaternionDilatationOnAxis, quaternionDilatationOnAxis_ne_one,
    quaternionDilatationOnAxis_center_mem_xAxis⟩⟩

end QuaternionWitnesses

end Papers.arxiv_2209_02636

end
