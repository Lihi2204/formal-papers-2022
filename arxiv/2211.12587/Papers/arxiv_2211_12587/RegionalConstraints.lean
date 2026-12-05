module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kaan Kurbanzade, Julia Gaudio, "Joint
   Facility and Demand Location Problem", arXiv:2211.12587, https://arxiv.org/abs/2211.12587.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.Network.Flow

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Regional Demand Constraints and Network Flow Formulation

Lean 4 formalization of Section 2.1 ("Extension: Regional Constraints", Figure 1) from Ali Kaan
Kurbanzade and Julia Gaudio, *Joint Facility and Demand Location Problem* (`arXiv:2211.12587`,
2022-11-22).

## Main declarations

- `Papers.arxiv_2211_12587.SatisfiesRegionalBounds`,
  `Papers.arxiv_2211_12587.SatisfiesRegionalLowerBounds`,
  `Papers.arxiv_2211_12587.satisfiesRegionalLowerBounds_iff_satisfiesRegionalBounds_card`:
  regional upper/lower demand constraints and reduction of lower bounds to `[μ q, |R q|]` on
  unit-bounded demand vectors.
- `Papers.arxiv_2211_12587.RegionFlowVertex`, `Papers.arxiv_2211_12587.RegionFlowHom`,
  `Papers.arxiv_2211_12587.regionFlowCap`, `Papers.arxiv_2211_12587.regionFlowCap_nonneg`:
  capacitated network flow formulation of regional constraints (`Figure 1`).
- `Papers.arxiv_2211_12587.regionFlow_source_saturated`,
  `Papers.arxiv_2211_12587.regionFlow_to_demand`,
  `Papers.arxiv_2211_12587.mkRegionFlow`,
  `Papers.arxiv_2211_12587.demand_to_regionFlow`,
  `Papers.arxiv_2211_12587.demand_to_regionFlow_of_partition`:
  source-edge saturation and exact equivalence between value-`d` flows and feasible demand vectors
  on disjoint regions.
- `Papers.arxiv_2211_12587.regionFlow_isEmpty_of_lt_sum_lb`,
  `Papers.arxiv_2211_12587.not_exists_regional_demand_of_lt_sum_lb`:
  flow and LP infeasibility criteria when `d < ∑ q, lb q`.

## Source correspondence

- `main.tex`, Section 2.1 ("Extension: Regional Constraints",
  Figure 1 , lines 208–220).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_12587

open Finset

universe u v

/-! ### Section 2.1: Regional demand constraints -/

/-- A demand vector `z : I → ℝ` satisfies the regional demand bounds `(lb, ub)` on a family of
regions `R : Q → Finset I` when `(lb q : ℝ) ≤ ∑ i ∈ R q, z i ≤ (ub q : ℝ)` for every `q : Q`. -/
def SatisfiesRegionalBounds {I Q : Type*} (R : Q → Finset I) (lb ub : Q → ℕ)
    (z : I → ℝ) : Prop :=
  ∀ q : Q, (lb q : ℝ) ≤ ∑ i ∈ R q, z i ∧ ∑ i ∈ R q, z i ≤ (ub q : ℝ)

theorem satisfiesRegionalBounds_def {I Q : Type*} (R : Q → Finset I) (lb ub : Q → ℕ)
    (z : I → ℝ) :
    SatisfiesRegionalBounds R lb ub z ↔
      ∀ q : Q, (lb q : ℝ) ≤ ∑ i ∈ R q, z i ∧ ∑ i ∈ R q, z i ≤ (ub q : ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesRegionalBounds_iff {I Q : Type*} (R : Q → Finset I) (lb ub : Q → ℕ)
    (z : I → ℝ) :
    SatisfiesRegionalBounds R lb ub z ↔
      ∀ q : Q, (lb q : ℝ) ≤ ∑ i ∈ R q, z i ∧ ∑ i ∈ R q, z i ≤ (ub q : ℝ) :=
  Iff.rfl

/-- A demand vector `z : I → ℝ` satisfies the regional lower bounds `μ : Q → ℕ` on a family of
regions `R : Q → Finset I` when `(μ q : ℝ) ≤ ∑ i ∈ R q, z i` for every `q : Q`. -/
def SatisfiesRegionalLowerBounds {I Q : Type*} (R : Q → Finset I) (μ : Q → ℕ)
    (z : I → ℝ) : Prop :=
  ∀ q : Q, (μ q : ℝ) ≤ ∑ i ∈ R q, z i

theorem satisfiesRegionalLowerBounds_def {I Q : Type*} (R : Q → Finset I) (μ : Q → ℕ)
    (z : I → ℝ) :
    SatisfiesRegionalLowerBounds R μ z ↔ ∀ q : Q, (μ q : ℝ) ≤ ∑ i ∈ R q, z i :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesRegionalLowerBounds_iff {I Q : Type*} (R : Q → Finset I) (μ : Q → ℕ)
    (z : I → ℝ) :
    SatisfiesRegionalLowerBounds R μ z ↔ ∀ q : Q, (μ q : ℝ) ≤ ∑ i ∈ R q, z i :=
  Iff.rfl

/-- When each site carries at most one unit of demand (`∀ i, z i ≤ 1`, in particular when
`∀ i, 0 ≤ z i ∧ z i ≤ 1`), regional lower bounds `μ` are equivalent to two-sided regional bounds
with upper bound `(R q).card`. -/
theorem satisfiesRegionalLowerBounds_iff_satisfiesRegionalBounds_card {I Q : Type*}
    (R : Q → Finset I) (μ : Q → ℕ) {z : I → ℝ} (hz : ∀ i, z i ≤ 1) :
    SatisfiesRegionalLowerBounds R μ z ↔
      SatisfiesRegionalBounds R μ (fun q ↦ (R q).card) z := by
  simp only [satisfiesRegionalLowerBounds_iff, satisfiesRegionalBounds_iff]
  refine ⟨fun h q ↦ ⟨h q, ?_⟩, fun h q ↦ (h q).1⟩
  calc ∑ i ∈ R q, z i ≤ ∑ _i ∈ R q, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hz i
    _ = ((R q).card : ℝ) := by simp

/-! ### Section 2.1 / Figure 1: Regional flow network -/

/-- Vertices of the Figure 1 regional constraint network: source `src` (`A`), dummy node `dummy`
(`G`), regional nodes `region q` (`B`–`F`), candidate demand nodes `demand i`, and sink `snk`. -/
inductive RegionFlowVertex (Q : Type u) (I : Type v) where
  | src : RegionFlowVertex Q I
  | dummy : RegionFlowVertex Q I
  | region (q : Q) : RegionFlowVertex Q I
  | demand (i : I) : RegionFlowVertex Q I
  | snk : RegionFlowVertex Q I
  deriving DecidableEq

/-- Equivalence between `RegionFlowVertex Q I` and a standard sum type, used to equip
`RegionFlowVertex Q I` with a canonical `Fintype` instance and decompose vertex sums. -/
def regionFlowVertexEquiv (Q : Type u) (I : Type v) :
    RegionFlowVertex Q I ≃ Unit ⊕ Unit ⊕ Q ⊕ I ⊕ Unit where
  toFun
    | .src => Sum.inl ()
    | .dummy => Sum.inr (Sum.inl ())
    | .region q => Sum.inr (Sum.inr (Sum.inl q))
    | .demand i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .snk => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl _ => .src
    | Sum.inr (Sum.inl _) => .dummy
    | Sum.inr (Sum.inr (Sum.inl q)) => .region q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .demand i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => .snk
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟩ | q | i | ⟨⟩ <;> rfl

instance instFintypeRegionFlowVertex {Q : Type u} {I : Type v} [Fintype Q] [Fintype I] :
    Fintype (RegionFlowVertex Q I) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Q ⊕ I ⊕ Unit) (regionFlowVertexEquiv Q I).symm

/-- Directed arrows of the Figure 1 regional constraint network: from `src` to each region and to
`dummy`, from `dummy` to each region, from each region to each demand node, and from each demand
node to `snk`. -/
inductive RegionFlowHom (Q : Type u) (I : Type v) :
    RegionFlowVertex Q I → RegionFlowVertex Q I → Type (max u v) where
  | srcToReg (q : Q) : RegionFlowHom Q I .src (.region q)
  | srcToDummy : RegionFlowHom Q I .src .dummy
  | dummyToReg (q : Q) : RegionFlowHom Q I .dummy (.region q)
  | regToDem (q : Q) (i : I) : RegionFlowHom Q I (.region q) (.demand i)
  | demToSnk (i : I) : RegionFlowHom Q I (.demand i) .snk

instance instFintypeRegionFlowHom {Q : Type u} {I : Type v} :
    ∀ x y : RegionFlowVertex Q I, Fintype (RegionFlowHom Q I x y)
  | .src, .dummy =>
    Fintype.ofEquiv Unit ⟨fun _ ↦ .srcToDummy, fun _ ↦ (), fun _ ↦ rfl,
      fun e ↦ by cases e; rfl⟩
  | .src, .region q =>
    Fintype.ofEquiv Unit ⟨fun _ ↦ .srcToReg q, fun _ ↦ (), fun _ ↦ rfl,
      fun e ↦ by cases e; rfl⟩
  | .src, .src => ⟨∅, fun e ↦ nomatch e⟩
  | .src, .demand _ => ⟨∅, fun e ↦ nomatch e⟩
  | .src, .snk => ⟨∅, fun e ↦ nomatch e⟩
  | .dummy, .region q =>
    Fintype.ofEquiv Unit ⟨fun _ ↦ .dummyToReg q, fun _ ↦ (), fun _ ↦ rfl,
      fun e ↦ by cases e; rfl⟩
  | .dummy, .src => ⟨∅, fun e ↦ nomatch e⟩
  | .dummy, .dummy => ⟨∅, fun e ↦ nomatch e⟩
  | .dummy, .demand _ => ⟨∅, fun e ↦ nomatch e⟩
  | .dummy, .snk => ⟨∅, fun e ↦ nomatch e⟩
  | .region q, .demand i =>
    Fintype.ofEquiv Unit ⟨fun _ ↦ .regToDem q i, fun _ ↦ (), fun _ ↦ rfl,
      fun e ↦ by cases e; rfl⟩
  | .region _, .src => ⟨∅, fun e ↦ nomatch e⟩
  | .region _, .dummy => ⟨∅, fun e ↦ nomatch e⟩
  | .region _, .region _ => ⟨∅, fun e ↦ nomatch e⟩
  | .region _, .snk => ⟨∅, fun e ↦ nomatch e⟩
  | .demand i, .snk =>
    Fintype.ofEquiv Unit ⟨fun _ ↦ .demToSnk i, fun _ ↦ (), fun _ ↦ rfl,
      fun e ↦ by cases e; rfl⟩
  | .demand _, .src => ⟨∅, fun e ↦ nomatch e⟩
  | .demand _, .dummy => ⟨∅, fun e ↦ nomatch e⟩
  | .demand _, .region _ => ⟨∅, fun e ↦ nomatch e⟩
  | .demand _, .demand _ => ⟨∅, fun e ↦ nomatch e⟩
  | .snk, .src => ⟨∅, fun e ↦ nomatch e⟩
  | .snk, .dummy => ⟨∅, fun e ↦ nomatch e⟩
  | .snk, .region _ => ⟨∅, fun e ↦ nomatch e⟩
  | .snk, .demand _ => ⟨∅, fun e ↦ nomatch e⟩
  | .snk, .snk => ⟨∅, fun e ↦ nomatch e⟩

section HomCalculus

private theorem sum_regionFlowVertex {Q : Type u} {I : Type v} {K : Type*}
    [Fintype Q] [Fintype I] [AddCommMonoid K] (φ : RegionFlowVertex Q I → K) :
    ∑ v : RegionFlowVertex Q I, φ v =
      φ .src + (φ .dummy + (∑ q : Q, φ (.region q) + (∑ i : I, φ (.demand i) + φ .snk))) := by
  rw [Fintype.sum_equiv (regionFlowVertexEquiv Q I) φ
    (fun x ↦ φ ((regionFlowVertexEquiv Q I).symm x)) (fun v ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, regionFlowVertexEquiv, Equiv.coe_fn_symm_mk]

private theorem sum_hom_src_reg {Q : Type u} {I : Type v} {K : Type*} [AddCommMonoid K]
    (f : TauCeti.Assignment (RegionFlowHom Q I) K) (q : Q) :
    ∑ e : RegionFlowHom Q I .src (.region q), f e = f (.srcToReg q) := by
  rw [Fintype.sum_eq_single (.srcToReg q)]
  intro e he
  cases e
  exact absurd rfl he

private theorem sum_hom_src_dummy {Q : Type u} {I : Type v} {K : Type*} [AddCommMonoid K]
    (f : TauCeti.Assignment (RegionFlowHom Q I) K) :
    ∑ e : RegionFlowHom Q I .src .dummy, f e = f .srcToDummy := by
  rw [Fintype.sum_eq_single .srcToDummy]
  intro e he
  cases e
  exact absurd rfl he

private theorem sum_hom_dummy_reg {Q : Type u} {I : Type v} {K : Type*} [AddCommMonoid K]
    (f : TauCeti.Assignment (RegionFlowHom Q I) K) (q : Q) :
    ∑ e : RegionFlowHom Q I .dummy (.region q), f e = f (.dummyToReg q) := by
  rw [Fintype.sum_eq_single (.dummyToReg q)]
  intro e he
  cases e
  exact absurd rfl he

private theorem sum_hom_reg_dem {Q : Type u} {I : Type v} {K : Type*} [AddCommMonoid K]
    (f : TauCeti.Assignment (RegionFlowHom Q I) K) (q : Q) (i : I) :
    ∑ e : RegionFlowHom Q I (.region q) (.demand i), f e = f (.regToDem q i) := by
  rw [Fintype.sum_eq_single (.regToDem q i)]
  intro e he
  cases e
  exact absurd rfl he

private theorem sum_hom_dem_snk {Q : Type u} {I : Type v} {K : Type*} [AddCommMonoid K]
    (f : TauCeti.Assignment (RegionFlowHom Q I) K) (i : I) :
    ∑ e : RegionFlowHom Q I (.demand i) .snk, f e = f (.demToSnk i) := by
  rw [Fintype.sum_eq_single (.demToSnk i)]
  intro e he
  cases e
  exact absurd rfl he

private theorem excessAt_regionFlow_src {Q : Type u} {I : Type v} {K : Type*}
    [Fintype Q] [Fintype I] [AddCommGroup K]
    (f : TauCeti.Assignment (RegionFlowHom Q I) K) :
    TauCeti.excessAt f .src = -(f .srcToDummy + ∑ q : Q, f (.srcToReg q)) := by
  rw [TauCeti.excessAt_def]
  have hin_each : ∀ x : RegionFlowVertex Q I, ∑ e : RegionFlowHom Q I x .src, f e = 0 := by
    intro x
    cases x <;> exact Finset.sum_eq_zero fun e _ ↦ nomatch e
  have hin : ∑ x : RegionFlowVertex Q I, ∑ e : RegionFlowHom Q I x .src, f e = 0 :=
    Finset.sum_eq_zero fun x _ ↦ hin_each x
  have hout : ∑ w : RegionFlowVertex Q I, ∑ e : RegionFlowHom Q I .src w, f e =
      f .srcToDummy + ∑ q : Q, f (.srcToReg q) := by
    rw [sum_regionFlowVertex, sum_hom_src_dummy]
    simp only [sum_hom_src_reg]
    have hss : ∑ e : RegionFlowHom Q I .src .src, f e = 0 := rfl
    have hsn : ∑ e : RegionFlowHom Q I .src .snk, f e = 0 := rfl
    have hsi : ∑ i : I, ∑ e : RegionFlowHom Q I .src (.demand i), f e = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ rfl
    rw [hss, hsi, hsn]
    abel
  rw [hin, hout, zero_sub]

private theorem excessAt_regionFlow_dummy {Q : Type u} {I : Type v} {K : Type*}
    [Fintype Q] [Fintype I] [AddCommGroup K]
    (f : TauCeti.Assignment (RegionFlowHom Q I) K) :
    TauCeti.excessAt f .dummy = f .srcToDummy - ∑ q : Q, f (.dummyToReg q) := by
  rw [TauCeti.excessAt_def]
  have hin : ∑ w : RegionFlowVertex Q I, ∑ e : RegionFlowHom Q I w .dummy, f e = f .srcToDummy := by
    rw [sum_regionFlowVertex, sum_hom_src_dummy]
    have hdd : ∑ e : RegionFlowHom Q I .dummy .dummy, f e = 0 := rfl
    have hq : ∑ q : Q, ∑ e : RegionFlowHom Q I (.region q) .dummy, f e = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ rfl
    have hi : ∑ i : I, ∑ e : RegionFlowHom Q I (.demand i) .dummy, f e = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ rfl
    have hsd : ∑ e : RegionFlowHom Q I .snk .dummy, f e = 0 := rfl
    rw [hdd, hq, hi, hsd]
    abel
  have hout : ∑ w : RegionFlowVertex Q I, ∑ e : RegionFlowHom Q I .dummy w, f e =
      ∑ q : Q, f (.dummyToReg q) := by
    rw [sum_regionFlowVertex]
    have hds : ∑ e : RegionFlowHom Q I .dummy .src, f e = 0 := rfl
    have hdd : ∑ e : RegionFlowHom Q I .dummy .dummy, f e = 0 := rfl
    have hi : ∑ i : I, ∑ e : RegionFlowHom Q I .dummy (.demand i), f e = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ rfl
    have hdn : ∑ e : RegionFlowHom Q I .dummy .snk, f e = 0 := rfl
    simp only [sum_hom_dummy_reg]
    rw [hds, hdd, hi, hdn, zero_add, zero_add, add_zero, add_zero]
  rw [hin, hout]

private theorem excessAt_regionFlow_region {Q : Type u} {I : Type v} {K : Type*}
    [Fintype Q] [Fintype I] [AddCommGroup K]
    (f : TauCeti.Assignment (RegionFlowHom Q I) K) (q : Q) :
    TauCeti.excessAt f (.region q) =
      (f (.srcToReg q) + f (.dummyToReg q)) - ∑ i : I, f (.regToDem q i) := by
  rw [TauCeti.excessAt_def]
  have hin : ∑ w : RegionFlowVertex Q I, ∑ e : RegionFlowHom Q I w (.region q), f e =
      f (.srcToReg q) + f (.dummyToReg q) := by
    rw [sum_regionFlowVertex, sum_hom_src_reg, sum_hom_dummy_reg]
    have hqq : ∑ q' : Q, ∑ e : RegionFlowHom Q I (.region q') (.region q), f e = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ nomatch e
    have hi : ∑ i : I, ∑ e : RegionFlowHom Q I (.demand i) (.region q), f e = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ rfl
    have hsr : ∑ e : RegionFlowHom Q I .snk (.region q), f e = 0 := rfl
    rw [hqq, hi, hsr, add_zero, add_zero, add_zero]
  have hout : ∑ w : RegionFlowVertex Q I, ∑ e : RegionFlowHom Q I (.region q) w, f e =
      ∑ i : I, f (.regToDem q i) := by
    rw [sum_regionFlowVertex]
    have hrs : ∑ e : RegionFlowHom Q I (.region q) .src, f e = 0 := rfl
    have hrd : ∑ e : RegionFlowHom Q I (.region q) .dummy, f e = 0 := rfl
    have hrr : ∑ q' : Q, ∑ e : RegionFlowHom Q I (.region q) (.region q'), f e = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ nomatch e
    have hrn : ∑ e : RegionFlowHom Q I (.region q) .snk, f e = 0 := rfl
    simp only [sum_hom_reg_dem]
    rw [hrs, hrd, hrr, hrn, zero_add, zero_add, zero_add, add_zero]
  rw [hin, hout]

private theorem excessAt_regionFlow_demand {Q : Type u} {I : Type v} {K : Type*}
    [Fintype Q] [Fintype I] [AddCommGroup K]
    (f : TauCeti.Assignment (RegionFlowHom Q I) K) (i : I) :
    TauCeti.excessAt f (.demand i) = (∑ q : Q, f (.regToDem q i)) - f (.demToSnk i) := by
  rw [TauCeti.excessAt_def]
  have hin : ∑ w : RegionFlowVertex Q I, ∑ e : RegionFlowHom Q I w (.demand i), f e =
      ∑ q : Q, f (.regToDem q i) := by
    rw [sum_regionFlowVertex]
    have hsd : ∑ e : RegionFlowHom Q I .src (.demand i), f e = 0 := rfl
    have hdd : ∑ e : RegionFlowHom Q I .dummy (.demand i), f e = 0 := rfl
    have hii : ∑ i' : I, ∑ e : RegionFlowHom Q I (.demand i') (.demand i), f e = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ nomatch e
    have hnd : ∑ e : RegionFlowHom Q I .snk (.demand i), f e = 0 := rfl
    simp only [sum_hom_reg_dem]
    rw [hsd, hdd, hii, hnd, zero_add, zero_add, add_zero, add_zero]
  have hout : ∑ w : RegionFlowVertex Q I, ∑ e : RegionFlowHom Q I (.demand i) w, f e =
      f (.demToSnk i) := by
    rw [sum_regionFlowVertex, sum_hom_dem_snk]
    have hds : ∑ e : RegionFlowHom Q I (.demand i) .src, f e = 0 := rfl
    have hdd : ∑ e : RegionFlowHom Q I (.demand i) .dummy, f e = 0 := rfl
    have hdr : ∑ q : Q, ∑ e : RegionFlowHom Q I (.demand i) (.region q), f e = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ rfl
    have hdi : ∑ i' : I, ∑ e : RegionFlowHom Q I (.demand i) (.demand i'), f e = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ nomatch e
    rw [hds, hdd, hdr, hdi, zero_add, zero_add, zero_add, zero_add]
  rw [hin, hout]

private theorem excessAt_regionFlow_snk {Q : Type u} {I : Type v} {K : Type*}
    [Fintype Q] [Fintype I] [AddCommGroup K]
    (f : TauCeti.Assignment (RegionFlowHom Q I) K) :
    TauCeti.excessAt f .snk = ∑ i : I, f (.demToSnk i) := by
  rw [TauCeti.excessAt_def]
  have hin : ∑ w : RegionFlowVertex Q I, ∑ e : RegionFlowHom Q I w .snk, f e =
      ∑ i : I, f (.demToSnk i) := by
    rw [sum_regionFlowVertex]
    have hsn : ∑ e : RegionFlowHom Q I .src .snk, f e = 0 := rfl
    have hdn : ∑ e : RegionFlowHom Q I .dummy .snk, f e = 0 := rfl
    have hrn : ∑ q : Q, ∑ e : RegionFlowHom Q I (.region q) .snk, f e = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ rfl
    have hnn : ∑ e : RegionFlowHom Q I .snk .snk, f e = 0 := rfl
    simp only [sum_hom_dem_snk]
    rw [hsn, hdn, hrn, hnn, zero_add, zero_add, zero_add, add_zero]
  have hout_each : ∀ w : RegionFlowVertex Q I, ∑ e : RegionFlowHom Q I .snk w, f e = 0 := by
    intro w
    cases w <;> exact Finset.sum_eq_zero fun e _ ↦ nomatch e
  have hout : ∑ w : RegionFlowVertex Q I, ∑ e : RegionFlowHom Q I .snk w, f e = 0 :=
    Finset.sum_eq_zero fun w _ ↦ hout_each w
  rw [hin, hout, sub_zero]

end HomCalculus

/-- Capacity assignment for the Figure 1 regional constraint network:
`srcToReg q ↦ lb q`, `srcToDummy ↦ d - ∑ q, lb q`, `dummyToReg q ↦ ub q - lb q`,
`regToDem q i ↦ if i ∈ R q then 1 else 0`, and `demToSnk i ↦ allowed i`. -/
def regionFlowCap {Q : Type u} {I : Type v} [Fintype Q] [DecidableEq I]
    (d : ℕ) (R : Q → Finset I) (lb ub : Q → ℕ) (allowed : I → ℝ) :
    TauCeti.Assignment (RegionFlowHom Q I) ℝ
  | _, _, .srcToReg q => (lb q : ℝ)
  | _, _, .srcToDummy => (d : ℝ) - ∑ q : Q, (lb q : ℝ)
  | _, _, .dummyToReg q => (ub q : ℝ) - (lb q : ℝ)
  | _, _, .regToDem q i => if i ∈ R q then 1 else 0
  | _, _, .demToSnk i => allowed i

@[simp, grind =]
theorem regionFlowCap_srcToReg {Q : Type u} {I : Type v} [Fintype Q] [DecidableEq I]
    (d : ℕ) (R : Q → Finset I) (lb ub : Q → ℕ) (allowed : I → ℝ) (q : Q) :
    regionFlowCap d R lb ub allowed (.srcToReg q) = (lb q : ℝ) :=
  rfl

@[simp, grind =]
theorem regionFlowCap_srcToDummy {Q : Type u} {I : Type v} [Fintype Q] [DecidableEq I]
    (d : ℕ) (R : Q → Finset I) (lb ub : Q → ℕ) (allowed : I → ℝ) :
    regionFlowCap d R lb ub allowed .srcToDummy = (d : ℝ) - ∑ q : Q, (lb q : ℝ) :=
  rfl

@[simp, grind =]
theorem regionFlowCap_dummyToReg {Q : Type u} {I : Type v} [Fintype Q] [DecidableEq I]
    (d : ℕ) (R : Q → Finset I) (lb ub : Q → ℕ) (allowed : I → ℝ) (q : Q) :
    regionFlowCap d R lb ub allowed (.dummyToReg q) = (ub q : ℝ) - (lb q : ℝ) :=
  rfl

@[simp, grind =]
theorem regionFlowCap_regToDem {Q : Type u} {I : Type v} [Fintype Q] [DecidableEq I]
    (d : ℕ) (R : Q → Finset I) (lb ub : Q → ℕ) (allowed : I → ℝ) (q : Q) (i : I) :
    regionFlowCap d R lb ub allowed (.regToDem q i) = if i ∈ R q then 1 else 0 :=
  rfl

@[simp, grind =]
theorem regionFlowCap_demToSnk {Q : Type u} {I : Type v} [Fintype Q] [DecidableEq I]
    (d : ℕ) (R : Q → Finset I) (lb ub : Q → ℕ) (allowed : I → ℝ) (i : I) :
    regionFlowCap d R lb ub allowed (.demToSnk i) = allowed i :=
  rfl

/-- The Figure 1 capacities are nonnegative whenever `∑ q, lb q ≤ d`, `lb q ≤ ub q` for all `q`,
and `0 ≤ allowed i` for all `i`. -/
theorem regionFlowCap_nonneg {Q : Type u} {I : Type v} [Fintype Q] [DecidableEq I]
    {d : ℕ} {R : Q → Finset I} {lb ub : Q → ℕ} {allowed : I → ℝ}
    (hlb : ∑ q : Q, lb q ≤ d) (hlbub : ∀ q, lb q ≤ ub q) (hallowed : ∀ i, 0 ≤ allowed i) :
    0 ≤ regionFlowCap d R lb ub allowed := by
  intro x y e
  change (0 : ℝ) ≤ regionFlowCap d R lb ub allowed e
  cases e with
  | srcToReg q => exact Nat.cast_nonneg _
  | srcToDummy =>
    rw [regionFlowCap_srcToDummy, sub_nonneg]
    exact_mod_cast hlb
  | dummyToReg q =>
    rw [regionFlowCap_dummyToReg, sub_nonneg]
    exact_mod_cast hlbub q
  | regToDem q i =>
    rw [regionFlowCap_regToDem]
    split_ifs <;> norm_num
  | demToSnk i => exact hallowed i

/-- Any `src`–`snk` flow of value `d` in `regionFlowCap` saturates every edge leaving `src`:
`srcToReg q` carries `lb q` and `srcToDummy` carries `d - ∑ q, lb q`. (Nonnegativity of `srcToDummy`
capacity follows automatically from feasibility of `f`.) -/
theorem regionFlow_source_saturated {Q : Type u} {I : Type v} [Fintype Q] [Fintype I]
    [DecidableEq I] {d : ℕ} {R : Q → Finset I} {lb ub : Q → ℕ} {allowed : I → ℝ}
    (f : TauCeti.Flow (regionFlowCap d R lb ub allowed) .src .snk) (hf : f.val = (d : ℝ)) :
    (∀ q : Q, f.toFun (.srcToReg q) = (lb q : ℝ)) ∧
      f.toFun .srcToDummy = (d : ℝ) - ∑ q : Q, (lb q : ℝ) := by
  have hsrc : TauCeti.excessAt f.toFun .src = -(d : ℝ) := by
    rw [f.excessAt_source, hf]
  rw [excessAt_regionFlow_src] at hsrc
  have hsum : f.toFun .srcToDummy + ∑ q : Q, f.toFun (.srcToReg q) = (d : ℝ) := by
    linarith
  have hslack_dummy : 0 ≤ ((d : ℝ) - ∑ q : Q, (lb q : ℝ)) - f.toFun .srcToDummy :=
    sub_nonneg.mpr (by simpa using f.le_upper .srcToDummy)
  have hslack_reg : ∀ q : Q, 0 ≤ (lb q : ℝ) - f.toFun (.srcToReg q) := fun q ↦
    sub_nonneg.mpr (by simpa using f.le_upper (.srcToReg q))
  have hslack_sum : (((d : ℝ) - ∑ q : Q, (lb q : ℝ)) - f.toFun .srcToDummy) +
      ∑ q : Q, ((lb q : ℝ) - f.toFun (.srcToReg q)) = 0 := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hd_zero : ((d : ℝ) - ∑ q : Q, (lb q : ℝ)) - f.toFun .srcToDummy = 0 := by
    have hreg_nonneg : 0 ≤ ∑ q : Q, ((lb q : ℝ) - f.toFun (.srcToReg q)) :=
      Finset.sum_nonneg fun q _ ↦ hslack_reg q
    linarith
  have hr_zero : ∑ q : Q, ((lb q : ℝ) - f.toFun (.srcToReg q)) = 0 := by linarith
  have hreg_eq : ∀ q : Q, f.toFun (.srcToReg q) = (lb q : ℝ) := by
    intro q
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ hslack_reg r)).mp hr_zero q
      (Finset.mem_univ q)
    linarith
  exact ⟨hreg_eq, by linarith⟩

/-- Any value-`d` flow `f` in `regionFlowCap` with pairwise disjoint regions `R` induces a
demand vector `z i := f.toFun (.demToSnk i)` satisfying `0 ≤ z i ≤ allowed i`, `z i ≤ 1`,
vanishing outside `⋃ q, R q`, summing to `d`, and satisfying `SatisfiesRegionalBounds R lb ub z`. -/
theorem regionFlow_to_demand {Q : Type u} {I : Type v} [Fintype Q] [Fintype I] [DecidableEq I]
    {d : ℕ} {R : Q → Finset I} {lb ub : Q → ℕ} {allowed : I → ℝ}
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R)
    (f : TauCeti.Flow (regionFlowCap d R lb ub allowed) .src .snk) (hf : f.val = (d : ℝ)) :
    let z : I → ℝ := fun i ↦ f.toFun (.demToSnk i)
    (∀ i, 0 ≤ z i ∧ z i ≤ allowed i) ∧ (∀ i, z i ≤ 1) ∧
      (∀ i, (∀ q, i ∉ R q) → z i = 0) ∧
      ∑ i : I, z i = (d : ℝ) ∧ SatisfiesRegionalBounds R lb ub z := by
  intro z
  have hsat := regionFlow_source_saturated f hf
  have hbounds : ∀ i, 0 ≤ z i ∧ z i ≤ allowed i := fun i ↦
    ⟨f.nonneg (.demToSnk i), by simpa using f.le_upper (.demToSnk i)⟩
  have hsum_eq : ∑ i : I, z i = (d : ℝ) := by
    rw [← hf, TauCeti.BoundedFlow.val_def, excessAt_regionFlow_snk]
  have hreg_dem_out : ∀ q i, i ∉ R q → f.toFun (.regToDem q i) = 0 := by
    intro q i hi
    have hle : f.toFun (.regToDem q i) ≤ 0 := by simpa [hi] using f.le_upper (.regToDem q i)
    exact le_antisymm hle (f.nonneg (.regToDem q i))
  have hdem_conserve : ∀ i, ∑ q : Q, f.toFun (.regToDem q i) = z i := by
    intro i
    have hcon := f.conserve (.demand i) (fun h ↦ by cases h) (fun h ↦ by cases h)
    rw [excessAt_regionFlow_demand] at hcon
    exact sub_eq_zero.mp hcon
  have hreg_dem_mem : ∀ q i, i ∈ R q → f.toFun (.regToDem q i) = z i := by
    intro q i hi
    have huniq : ∀ q' : Q, q' ≠ q → f.toFun (.regToDem q' i) = 0 := by
      intro q' hne
      apply hreg_dem_out q' i
      intro hi'
      exact Finset.disjoint_left.mp (hdisj (Set.mem_univ q') (Set.mem_univ q) hne) hi' hi
    rw [← hdem_conserve i, Finset.sum_eq_single q (fun q' _ hne ↦ huniq q' hne)
      (fun h ↦ absurd (Finset.mem_univ q) h)]
  have hle_one : ∀ i, z i ≤ 1 := by
    intro i
    by_cases hex : ∃ q, i ∈ R q
    · obtain ⟨q, hq⟩ := hex
      rw [← hreg_dem_mem q i hq]
      have hle := f.le_upper (.regToDem q i)
      simpa [hq] using hle
    · push Not at hex
      have hzero : z i = 0 := by
        rw [← hdem_conserve i]
        exact Finset.sum_eq_zero fun q _ ↦ hreg_dem_out q i (hex q)
      rw [hzero]
      norm_num
  have hsupp : ∀ i, (∀ q, i ∉ R q) → z i = 0 := by
    intro i hi
    rw [← hdem_conserve i]
    exact Finset.sum_eq_zero fun q _ ↦ hreg_dem_out q i (hi q)
  have hreg_bounds : SatisfiesRegionalBounds R lb ub z := by
    intro q
    have hcon := f.conserve (.region q) (fun h ↦ by cases h) (fun h ↦ by cases h)
    rw [excessAt_regionFlow_region] at hcon
    have hsum_reg : ∑ i : I, f.toFun (.regToDem q i) = ∑ i ∈ R q, z i := by
      rw [← Finset.sum_subset (Finset.subset_univ (R q))
        (fun i _ hi ↦ hreg_dem_out q i hi)]
      exact Finset.sum_congr rfl fun i hi ↦ hreg_dem_mem q i hi
    have hflow_q : (lb q : ℝ) + f.toFun (.dummyToReg q) = ∑ i ∈ R q, z i := by
      rw [← hsat.1 q, ← hsum_reg]
      linarith
    have hdummy_nonneg : 0 ≤ f.toFun (.dummyToReg q) := f.nonneg (.dummyToReg q)
    have hdummy_le : f.toFun (.dummyToReg q) ≤ (ub q : ℝ) - (lb q : ℝ) := by
      simpa using f.le_upper (.dummyToReg q)
    exact ⟨by linarith, by linarith⟩
  exact ⟨hbounds, hle_one, hsupp, hsum_eq, hreg_bounds⟩

/-- Explicit flow construction turning a feasible regional demand vector `z` into a value-`d`
`TauCeti.Flow` in `regionFlowCap`. -/
def mkRegionFlow {Q : Type u} {I : Type v} [Fintype Q] [Fintype I] [DecidableEq I]
    {d : ℕ} {R : Q → Finset I} {lb ub : Q → ℕ} {allowed : I → ℝ} {z : I → ℝ}
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R)
    (hz_bounds : ∀ i, 0 ≤ z i ∧ z i ≤ allowed i)
    (hz_le_one : ∀ i, z i ≤ 1)
    (hz_supp : ∀ i, (∀ q, i ∉ R q) → z i = 0)
    (hz_sum : ∑ i : I, z i = (d : ℝ))
    (hz_reg : SatisfiesRegionalBounds R lb ub z) :
    TauCeti.Flow (regionFlowCap d R lb ub allowed) .src .snk :=
  let fFun : TauCeti.Assignment (RegionFlowHom Q I) ℝ
    | _, _, .srcToReg q => (lb q : ℝ)
    | _, _, .srcToDummy => (d : ℝ) - ∑ q : Q, (lb q : ℝ)
    | _, _, .dummyToReg q => (∑ i ∈ R q, z i) - (lb q : ℝ)
    | _, _, .regToDem q i => if i ∈ R q then z i else 0
    | _, _, .demToSnk i => z i
  have hsum_biUnion : ∑ q : Q, ∑ i ∈ R q, z i = (d : ℝ) := by
    have hdisj' : ((Finset.univ : Finset Q) : Set Q).PairwiseDisjoint R := by simpa using hdisj
    rw [← Finset.sum_biUnion hdisj', ← hz_sum]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      hz_supp i fun q hq ↦ hi (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hq⟩)
  have hlb_sum : ∑ q : Q, (lb q : ℝ) ≤ (d : ℝ) := by
    calc ∑ q : Q, (lb q : ℝ) ≤ ∑ q : Q, ∑ i ∈ R q, z i :=
          Finset.sum_le_sum fun q _ ↦ (hz_reg q).1
      _ = (d : ℝ) := hsum_biUnion
  { toFun := fFun
    mem_Icc := by
      refine ⟨fun x y e ↦ ?_, fun x y e ↦ ?_⟩
      · cases e with
        | srcToReg q => exact Nat.cast_nonneg _
        | srcToDummy => exact sub_nonneg.mpr hlb_sum
        | dummyToReg q => exact sub_nonneg.mpr (hz_reg q).1
        | regToDem q i =>
          dsimp only [fFun]
          split_ifs
          · exact (hz_bounds i).1
          · exact le_rfl
        | demToSnk i => exact (hz_bounds i).1
      · cases e with
        | srcToReg q => exact le_rfl
        | srcToDummy => exact le_rfl
        | dummyToReg q => exact sub_le_sub_right (hz_reg q).2 _
        | regToDem q i =>
          dsimp only [fFun]
          rw [regionFlowCap_regToDem]
          split_ifs
          · exact hz_le_one i
          · exact le_rfl
        | demToSnk i => exact (hz_bounds i).2
    conserve := by
      intro v hv_src hv_snk
      cases v with
      | src => exact absurd rfl hv_src
      | snk => exact absurd rfl hv_snk
      | dummy =>
        rw [excessAt_regionFlow_dummy]
        dsimp only [fFun]
        rw [Finset.sum_sub_distrib, hsum_biUnion]
        ring
      | region q =>
        rw [excessAt_regionFlow_region]
        dsimp only [fFun]
        have hsum_q : ∑ i : I, (if i ∈ R q then z i else 0) = ∑ i ∈ R q, z i := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hsum_q]
        ring
      | demand i =>
        rw [excessAt_regionFlow_demand]
        dsimp only [fFun]
        by_cases hex : ∃ q : Q, i ∈ R q
        · obtain ⟨q, hq⟩ := hex
          have hq_uniq : ∀ q' : Q, q' ≠ q → (if i ∈ R q' then z i else 0) = 0 := by
            intro q' hne
            have hnot : i ∉ R q' := fun hq' ↦
              Finset.disjoint_left.mp (hdisj (Set.mem_univ q') (Set.mem_univ q) hne) hq' hq
            simp [hnot]
          rw [Finset.sum_eq_single q (fun q' _ hne ↦ hq_uniq q' hne)
            (fun h ↦ absurd (Finset.mem_univ q) h)]
          simp [hq]
        · push Not at hex
          have hzero : ∑ q : Q, (if i ∈ R q then z i else 0) = 0 :=
            Finset.sum_eq_zero fun q _ ↦ by simp [hex q]
          rw [hzero, hz_supp i hex, sub_self]
    excessAt_sink_nonneg := by
      rw [excessAt_regionFlow_snk]
      dsimp only [fFun]
      rw [hz_sum]
      exact Nat.cast_nonneg _ }

@[simp, grind =]
theorem mkRegionFlow_val {Q : Type u} {I : Type v} [Fintype Q] [Fintype I] [DecidableEq I]
    {d : ℕ} {R : Q → Finset I} {lb ub : Q → ℕ} {allowed : I → ℝ} {z : I → ℝ}
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R)
    (hz_bounds : ∀ i, 0 ≤ z i ∧ z i ≤ allowed i) (hz_le_one : ∀ i, z i ≤ 1)
    (hz_supp : ∀ i, (∀ q, i ∉ R q) → z i = 0) (hz_sum : ∑ i : I, z i = (d : ℝ))
    (hz_reg : SatisfiesRegionalBounds R lb ub z) :
    (mkRegionFlow hdisj hz_bounds hz_le_one hz_supp hz_sum hz_reg).val = (d : ℝ) := by
  rw [TauCeti.BoundedFlow.val_def, excessAt_regionFlow_snk]
  exact hz_sum

@[simp, grind =]
theorem mkRegionFlow_demToSnk {Q : Type u} {I : Type v} [Fintype Q] [Fintype I] [DecidableEq I]
    {d : ℕ} {R : Q → Finset I} {lb ub : Q → ℕ} {allowed : I → ℝ} {z : I → ℝ}
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R)
    (hz_bounds : ∀ i, 0 ≤ z i ∧ z i ≤ allowed i) (hz_le_one : ∀ i, z i ≤ 1)
    (hz_supp : ∀ i, (∀ q, i ∉ R q) → z i = 0) (hz_sum : ∑ i : I, z i = (d : ℝ))
    (hz_reg : SatisfiesRegionalBounds R lb ub z) (i : I) :
    (mkRegionFlow hdisj hz_bounds hz_le_one hz_supp hz_sum hz_reg).toFun (.demToSnk i) = z i :=
  rfl

/-- Conversely, every feasible regional demand vector `z` bounded above by `1` and supported on
`⋃ q, R q` arises as `f.toFun (.demToSnk ·)` for a value-`d` flow `f` in `regionFlowCap`. -/
theorem demand_to_regionFlow {Q : Type u} {I : Type v} [Fintype Q] [Fintype I] [DecidableEq I]
    {d : ℕ} {R : Q → Finset I} {lb ub : Q → ℕ} {allowed : I → ℝ} {z : I → ℝ}
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R)
    (hz_bounds : ∀ i, 0 ≤ z i ∧ z i ≤ allowed i) (hz_le_one : ∀ i, z i ≤ 1)
    (hz_supp : ∀ i, (∀ q, i ∉ R q) → z i = 0) (hz_sum : ∑ i : I, z i = (d : ℝ))
    (hz_reg : SatisfiesRegionalBounds R lb ub z) :
    ∃ f : TauCeti.Flow (regionFlowCap d R lb ub allowed) .src .snk,
      f.val = (d : ℝ) ∧ ∀ i, f.toFun (.demToSnk i) = z i :=
  ⟨mkRegionFlow hdisj hz_bounds hz_le_one hz_supp hz_sum hz_reg,
    mkRegionFlow_val hdisj hz_bounds hz_le_one hz_supp hz_sum hz_reg,
    fun _ ↦ rfl⟩

/-- Partition specialization of `demand_to_regionFlow` when `{R q}` covers all candidate sites
`I` and `allowed i ≤ 1`. -/
theorem demand_to_regionFlow_of_partition {Q : Type u} {I : Type v}
    [Fintype Q] [Fintype I] [DecidableEq I]
    {d : ℕ} {R : Q → Finset I} {lb ub : Q → ℕ} {allowed : I → ℝ} {z : I → ℝ}
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R) (hcov : ∀ i, ∃ q, i ∈ R q)
    (hallowed : ∀ i, allowed i ≤ 1) (hz_bounds : ∀ i, 0 ≤ z i ∧ z i ≤ allowed i)
    (hz_sum : ∑ i : I, z i = (d : ℝ)) (hz_reg : SatisfiesRegionalBounds R lb ub z) :
    ∃ f : TauCeti.Flow (regionFlowCap d R lb ub allowed) .src .snk,
      f.val = (d : ℝ) ∧ ∀ i, f.toFun (.demToSnk i) = z i :=
  demand_to_regionFlow hdisj hz_bounds (fun i ↦ (hz_bounds i).2.trans (hallowed i))
    (fun i hi ↦ let ⟨q, hq⟩ := hcov i; absurd hq (hi q)) hz_sum hz_reg


/-- General flow infeasibility criterion: when `d < ∑ q, lb q`, no flow of any value exists in
`regionFlowCap`. -/
theorem regionFlow_isEmpty_of_lt_sum_lb {Q : Type u} {I : Type v}
    [Fintype Q] [Fintype I] [DecidableEq I]
    {d : ℕ} (R : Q → Finset I) {lb : Q → ℕ} (ub : Q → ℕ) (allowed : I → ℝ)
    (hlt : d < ∑ q : Q, lb q) :
    IsEmpty (TauCeti.Flow (regionFlowCap d R lb ub allowed) .src .snk) := by
  refine ⟨fun f ↦ ?_⟩
  have h0 : 0 ≤ f.toFun .srcToDummy := f.nonneg .srcToDummy
  have h1 : f.toFun .srcToDummy ≤ (d : ℝ) - ∑ q : Q, (lb q : ℝ) := by
    simpa using f.le_upper .srcToDummy
  have hltR : (d : ℝ) < ∑ q : Q, (lb q : ℝ) := by exact_mod_cast hlt
  linarith

/-- General LP infeasibility criterion: for pairwise disjoint regions `R`, if `d < ∑ q, lb q`,
then no nonnegative demand vector of total `d` satisfies `SatisfiesRegionalBounds R lb ub z`. -/
theorem not_exists_regional_demand_of_lt_sum_lb {Q : Type u} {I : Type v}
    [Fintype Q] [Fintype I]
    {d : ℕ} {R : Q → Finset I} {lb ub : Q → ℕ}
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R) (hlt : d < ∑ q : Q, lb q) :
    ¬ ∃ z : I → ℝ, (∀ i, 0 ≤ z i) ∧ ∑ i : I, z i = (d : ℝ) ∧
      SatisfiesRegionalBounds R lb ub z := by
  classical
  rintro ⟨z, hz_nonneg, hz_sum, hz_reg⟩
  have hdisj' : ((Finset.univ : Finset Q) : Set Q).PairwiseDisjoint R := by simpa using hdisj
  have hle : ∑ q : Q, (lb q : ℝ) ≤ (d : ℝ) := by
    calc ∑ q : Q, (lb q : ℝ) ≤ ∑ q : Q, ∑ i ∈ R q, z i :=
          Finset.sum_le_sum fun q _ ↦ (hz_reg q).1
      _ = ∑ i ∈ Finset.univ.biUnion R, z i := (Finset.sum_biUnion hdisj').symm
      _ ≤ ∑ i : I, z i := Finset.sum_le_univ_sum_of_nonneg hz_nonneg
      _ = (d : ℝ) := hz_sum
  have hltR : (d : ℝ) < ∑ q : Q, (lb q : ℝ) := by exact_mod_cast hlt
  linarith


end Papers.arxiv_2211_12587
