module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucio Guerra, "Note about holomorphic maps
   on a compact Riemann surface", arXiv:2201.09289, https://arxiv.org/abs/2201.09289. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Papers.arxiv_2201_09289.LocalCoord

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Replicate
import Mathlib.GroupTheory.Coset.Card
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The Ratio Invariant of Equivalent Marked Holomorphic Maps

Formalization of Sections 3.2 and 3.3 (global ratio invariant and rigidity) of `arXiv:2201.09289`:

1. **Target quotient group (`diagSubgroup`, `RatioQuotient`, `card_ratioQuotient`)**: the finite
   group `(\mathbb U_{n+1})^d / \mathbb U_{n+1}` of cardinality `(n + 1) ^ (d - 1)` for `0 < d`,
   where `\mathbb U_{n+1} = rootsOfUnity (n + 1) ℂ` has cardinality `n + 1`
   (`card_rootsOfUnity_complex`).
2. **Canonical fibre listing (`effectiveDivisorListing`, `fibreListing`)**: for an effective Weil
   divisor `D ≥ 0` on `X`, a listing `Fin (WeilDivisor.degree D).toNat → X` whose fibre counts
   equal the coefficients of `D`; specialized to `D₀ = divisorPullback m₀.map (ofPoint m₀.point)`,
   this yields a fixed listing `x_1, …, x_d` of the common fibre of all `m` equivalent to `m₀`.
3. **Ratio invariant (`markedRatioAt`, `markedRatio`)**: assembling `localRatio` across
   `fibreListing m₀` defines an invariant in `RatioQuotient m₀.vanishingOrder (degree m₀.map)`,
   independent of the choice of normalized charts (`markedRatioAt_eq_mk`).
4. **Algebraic properties and rigidity (`markedRatioAt_of_iso`, `markedRatioAt_mul`,
   `markedRatioAt_congr_iso`, `markedRatioAt_eq_one_iff`)**: the ratio is trivial on isomorphic
   maps, multiplicative on triples, invariant under isomorphism, and trivial iff `MarkedIso₂ m₁ m₂`.
5. **Descent to isomorphism classes (`classRatio`, `classRatio_refl`, `classRatio_mul`,
   `classRatio_eq_one_iff`)**: well-defined ratio on `EquivFibre₂ m₀` satisfying the cocycle law
   and separation `classRatio m₀ c₁ c₂ = 1 ↔ c₁ = c₂`.

## Main declarations

* `Papers.«arxiv-2201.09289».diagSubgroup`, `RatioQuotient`, `finite_ratioQuotient`,
  `card_rootsOfUnity_complex`, `card_ratioQuotient`.
* `Papers.«arxiv-2201.09289».effectiveDivisorListing`, `effectiveDivisorListing_mem_support`,
  `effectiveDivisorListing_surj_support`, `effectiveDivisorListing_card_eq`.
* `Papers.«arxiv-2201.09289».fibreListing`, `fibreListing_map_eq`, `exists_fibreListing_eq`,
  `fibreListing_count`.
* `Papers.«arxiv-2201.09289».markedRatioAt`, `markedRatioAt_eq_mk`, `markedRatio`,
  `markedRatioAt_of_iso`, `markedRatio_of_iso`, `markedRatioAt_refl`, `markedRatioAt_mul`,
  `markedRatioAt_congr_iso`, `markedRatioAt_eq_one_iff`, `markedRatio_eq_one_iff`.
* `Papers.«arxiv-2201.09289».classRatio`, `classRatio_mk`, `classRatio_refl`, `classRatio_mul`,
  `classRatio_eq_one_iff`.

## Source correspondence

* `main.tex` (`arXiv:2201.09289`), Sections 3.2–3.3.
-/

@[expose] public section

namespace Papers.arxiv_2201_09289

open Filter Function IsManifold Set Topology
open scoped Manifold
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

universe u

/-! ### 1. The Target Quotient Group -/

section TargetQuotient

/-- The diagonal subgroup of constant tuples in `(Fin d → rootsOfUnity (n + 1) ℂ)`. -/
def diagSubgroup (n d : ℕ) : Subgroup (Fin d → rootsOfUnity (n + 1) ℂ) where
  carrier := { v | ∃ c : rootsOfUnity (n + 1) ℂ, ∀ i, v i = c }
  one_mem' := ⟨1, fun _ ↦ rfl⟩
  mul_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ * c₂, fun i ↦ by simp [h₁ i, h₂ i]⟩
  inv_mem' := fun ⟨c, h⟩ ↦ ⟨c⁻¹, fun i ↦ by simp [h i]⟩

/-- Membership characterization for `diagSubgroup`. -/
@[simp]
theorem mem_diagSubgroup {n d : ℕ} (v : Fin d → rootsOfUnity (n + 1) ℂ) :
    v ∈ diagSubgroup n d ↔ ∃ c : rootsOfUnity (n + 1) ℂ, ∀ i, v i = c :=
  Iff.rfl

/-- The quotient group `(\mathbb U_{n+1})^d / \mathbb U_{n+1}` serving as the codomain of the
ratio invariant. -/
abbrev RatioQuotient (n d : ℕ) :=
  (Fin d → rootsOfUnity (n + 1) ℂ) ⧸ diagSubgroup n d

/-- The quotient group `RatioQuotient n d` is finite for all `n` and `d`. -/
theorem finite_ratioQuotient (n d : ℕ) : Finite (RatioQuotient n d) :=
  inferInstance

/-- The group of `k`-th complex roots of unity has cardinality `k` when `k ≠ 0`. -/
theorem card_rootsOfUnity_complex (k : ℕ) [NeZero k] :
    Nat.card (rootsOfUnity k ℂ) = k :=
  (Complex.isPrimitiveRoot_exp k NeZero.out).card_rootsOfUnity

/-- For `0 < d`, the diagonal subgroup `diagSubgroup n d` has cardinality `n + 1`. -/
private theorem card_diagSubgroup (n : ℕ) {d : ℕ} (hd : 0 < d) :
    Nat.card (diagSubgroup n d) = n + 1 := by
  let e : diagSubgroup n d ≃ rootsOfUnity (n + 1) ℂ :=
    { toFun := fun v ↦ v.1 ⟨0, hd⟩
      invFun := fun c ↦ ⟨fun _ ↦ c, ⟨c, fun _ ↦ rfl⟩⟩
      left_inv := fun ⟨v, c, hvc⟩ ↦ Subtype.ext (funext fun i ↦ (hvc ⟨0, hd⟩).trans (hvc i).symm)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, card_rootsOfUnity_complex (n + 1)]

/-- For `0 < d`, `RatioQuotient n d` has cardinality `(n + 1) ^ (d - 1)`. -/
theorem card_ratioQuotient (n : ℕ) {d : ℕ} (hd : 0 < d) :
    Nat.card (RatioQuotient n d) = (n + 1) ^ (d - 1) := by
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (diagSubgroup n d)
  have hdom : Nat.card (Fin d → rootsOfUnity (n + 1) ℂ) = (n + 1) ^ d := by
    rw [Nat.card_fun, Nat.card_fin, card_rootsOfUnity_complex (n + 1)]
  rw [hdom, card_diagSubgroup n hd] at hlag
  have hpow : (n + 1) ^ d = (n + 1) ^ (d - 1) * (n + 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  rw [hpow] at hlag
  exact (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) hlag).symm

end TargetQuotient

/-! ### 2. Canonical Fibre Listings -/

section FibreListing

private theorem card_effectiveDivisorMultiset {X : Type u} (D : WeilDivisor X) (hD : 0 ≤ D) :
    (∑ x ∈ D.support, Multiset.replicate (D x).toNat x).card = (WeilDivisor.degree D).toNat := by
  have hcast : ((∑ x ∈ D.support, Multiset.replicate (D x).toNat x).card : ℤ) =
      WeilDivisor.degree D := by
    simp only [Multiset.card_sum, Multiset.card_replicate, WeilDivisor.degree_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg hD x)
  rw [← hcast, Int.toNat_natCast]

private theorem count_effectiveDivisorMultiset {X : Type u} [DecidableEq X] (D : WeilDivisor X)
    (x : X) : (∑ y ∈ D.support, Multiset.replicate (D y).toNat y).count x = (D x).toNat := by
  simp only [Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq']
  split_ifs with hx
  · rfl
  · simp [Finsupp.notMem_support_iff.mp hx]

private theorem mem_effectiveDivisorMultiset_iff {X : Type u} (D : WeilDivisor X) (hD : 0 ≤ D)
    {x : X} : x ∈ ∑ y ∈ D.support, Multiset.replicate (D y).toNat y ↔ x ∈ D.support := by
  classical
  rw [← Multiset.count_pos, count_effectiveDivisorMultiset D x, WeilDivisor.mem_support_iff]
  have hnn : 0 ≤ WeilDivisor.coeff D x := WeilDivisor.coeff_nonneg hD x
  change 0 < (WeilDivisor.coeff D x).toNat ↔ WeilDivisor.coeff D x ≠ 0
  omega

/-- A canonical listing `Fin (WeilDivisor.degree D).toNat → X` of an effective Weil divisor
`D ≥ 0`, with each point repeated according to its multiplicity. -/
noncomputable def effectiveDivisorListing {X : Type u} (D : WeilDivisor X) (hD : 0 ≤ D) :
    Fin (WeilDivisor.degree D).toNat → X :=
  fun i ↦
    (∑ x ∈ D.support, Multiset.replicate (D x).toNat x).toList.get
      (i.cast (by
        rw [Multiset.length_toList]
        have hcast : ((∑ x ∈ D.support, Multiset.replicate (D x).toNat x).card : ℤ) =
            WeilDivisor.degree D := by
          simp only [Multiset.card_sum, Multiset.card_replicate, WeilDivisor.degree_apply,
            Nat.cast_sum]
          exact Finset.sum_congr rfl fun x _ ↦ Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg hD x)
        rw [← hcast, Int.toNat_natCast]))

private theorem list_ofFn_effectiveDivisorListing {X : Type u} (D : WeilDivisor X) (hD : 0 ≤ D) :
    List.ofFn (effectiveDivisorListing D hD) =
      (∑ x ∈ D.support, Multiset.replicate (D x).toNat x).toList := by
  have hlen : (∑ x ∈ D.support, Multiset.replicate (D x).toNat x).toList.length =
      (WeilDivisor.degree D).toNat := by
    rw [Multiset.length_toList, card_effectiveDivisorMultiset D hD]
  change List.ofFn (fun i : Fin (WeilDivisor.degree D).toNat ↦
    (∑ x ∈ D.support, Multiset.replicate (D x).toNat x).toList.get (i.cast hlen.symm)) = _
  rw [← List.ofFn_congr hlen (∑ x ∈ D.support, Multiset.replicate (D x).toNat x).toList.get]
  exact List.ofFn_get _

/-- Every entry of `effectiveDivisorListing D hD` lies in `D.support`. -/
theorem effectiveDivisorListing_mem_support {X : Type u} (D : WeilDivisor X) (hD : 0 ≤ D)
    (i : Fin (WeilDivisor.degree D).toNat) :
    effectiveDivisorListing D hD i ∈ D.support := by
  rw [← mem_effectiveDivisorMultiset_iff D hD, ← Multiset.mem_toList,
    ← list_ofFn_effectiveDivisorListing D hD]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- Every point in `D.support` appears at least once in `effectiveDivisorListing D hD`. -/
theorem effectiveDivisorListing_surj_support {X : Type u} (D : WeilDivisor X) (hD : 0 ≤ D)
    {x : X} (hx : x ∈ D.support) : ∃ i, effectiveDivisorListing D hD i = x := by
  rw [← mem_effectiveDivisorMultiset_iff D hD, ← Multiset.mem_toList,
    ← list_ofFn_effectiveDivisorListing D hD, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact ⟨i, rfl⟩

private theorem card_filter_eq_count_ofFn {X : Type u} [DecidableEq X] :
    ∀ {k : ℕ} (g : Fin k → X) (x : X),
      (Finset.univ.filter fun i ↦ g i = x).card = (List.ofFn g).count x
  | 0, g, x => by simp
  | k + 1, g, x => by
    rw [Finset.card_filter, Fin.sum_univ_succ, List.ofFn_succ, List.count_cons]
    have ih := card_filter_eq_count_ofFn (fun i : Fin k ↦ g i.succ) x
    rw [Finset.card_filter] at ih
    rw [ih, Nat.add_comm]
    congr 1
    by_cases h : g 0 = x <;> simp [h]

/-- Each point `x : X` occurs in `effectiveDivisorListing D hD` exactly `(D x).toNat` times. -/
theorem effectiveDivisorListing_card_eq {X : Type u} [DecidableEq X] (D : WeilDivisor X)
    (hD : 0 ≤ D) (x : X) :
    (Finset.univ.filter fun i ↦ effectiveDivisorListing D hD i = x).card = (D x).toNat := by
  rw [card_filter_eq_count_ofFn, list_ofFn_effectiveDivisorListing D hD,
    ← Multiset.coe_count, Multiset.coe_toList, count_effectiveDivisorMultiset]

section MarkedFibreListing

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X]

/-- The fixed canonical listing `x_1, …, x_d` of the marked fibre `m₀.map⁻¹(m₀.point)` counted
with local multiplicities. -/
noncomputable def fibreListing (m₀ : MarkedMap₂ X) : Fin (degree m₀.map) → X :=
  let D₀ := divisorPullback m₀.map (WeilDivisor.ofPoint m₀.point)
  have hD₀ : 0 ≤ D₀ := divisorPullback_nonneg (WeilDivisor.ofPoint_nonneg m₀.point) m₀.map
  have hdeg : (WeilDivisor.degree D₀).toNat = degree m₀.map := by
    dsimp [D₀]
    rw [degree_divisorPullback_ofPoint, Int.toNat_natCast]
  fun i ↦ effectiveDivisorListing D₀ hD₀ (i.cast hdeg.symm)

/-- Every entry of `fibreListing m₀` maps to the marked point for any `m` equivalent to `m₀`. -/
theorem fibreListing_map_eq {m₀ m : MarkedMap₂ X} (h : MarkedEquiv₂ m₀ m)
    (i : Fin (degree m₀.map)) : m.map (fibreListing m₀ i) = m.point := by
  let D₀ := divisorPullback m₀.map (WeilDivisor.ofPoint m₀.point)
  have hD₀ : 0 ≤ D₀ := divisorPullback_nonneg (WeilDivisor.ofPoint_nonneg m₀.point) m₀.map
  have hdeg : (WeilDivisor.degree D₀).toNat = degree m₀.map := by
    dsimp [D₀]
    rw [degree_divisorPullback_ofPoint, Int.toNat_natCast]
  have hmem := effectiveDivisorListing_mem_support D₀ hD₀ (i.cast hdeg.symm)
  have hsupp : (fibreListing m₀ i) ∈ (D₀.support : Set X) := hmem
  rw [support_divisorPullback] at hsupp
  simp only [WeilDivisor.support_ofPoint, Finset.coe_singleton, mem_preimage,
    mem_singleton_iff] at hsupp
  exact h.map_eq_point_iff.mp hsupp

/-- Every point in the marked fibre of an equivalent map `m` appears in `fibreListing m₀`. -/
theorem exists_fibreListing_eq {m₀ m : MarkedMap₂ X} (h : MarkedEquiv₂ m₀ m)
    {x : X} (hx : m.map x = m.point) :
    ∃ i : Fin (degree m₀.map), fibreListing m₀ i = x := by
  let D₀ := divisorPullback m₀.map (WeilDivisor.ofPoint m₀.point)
  have hD₀ : 0 ≤ D₀ := divisorPullback_nonneg (WeilDivisor.ofPoint_nonneg m₀.point) m₀.map
  have hdeg : (WeilDivisor.degree D₀).toNat = degree m₀.map := by
    dsimp [D₀]
    rw [degree_divisorPullback_ofPoint, Int.toNat_natCast]
  have hx₀ : m₀.map x = m₀.point := h.map_eq_point_iff.mpr hx
  have hsupp : x ∈ D₀.support := by
    rw [← Finset.mem_coe, support_divisorPullback]
    simp [WeilDivisor.support_ofPoint, hx₀]
  obtain ⟨j, hj⟩ := effectiveDivisorListing_surj_support D₀ hD₀ hsupp
  exact ⟨j.cast hdeg, by simpa [fibreListing] using hj⟩

/-- Each point `x : X` appears in `fibreListing m₀` according to its local multiplicity in the
marked fibre of `m₀`. -/
theorem fibreListing_count [DecidableEq X] (m₀ : MarkedMap₂ X) [DecidableEq m₀.Y] (x : X) :
    (Finset.univ.filter fun i ↦ fibreListing m₀ i = x).card =
      if m₀.map x = m₀.point then localMultiplicity m₀.map x else 0 := by
  let D₀ := divisorPullback m₀.map (WeilDivisor.ofPoint m₀.point)
  have hD₀ : 0 ≤ D₀ := divisorPullback_nonneg (WeilDivisor.ofPoint_nonneg m₀.point) m₀.map
  have hdeg : (WeilDivisor.degree D₀).toNat = degree m₀.map := by
    dsimp [D₀]
    rw [degree_divisorPullback_ofPoint, Int.toNat_natCast]
  have hcard : (Finset.univ.filter fun i ↦ fibreListing m₀ i = x).card =
      (Finset.univ.filter fun j : Fin (WeilDivisor.degree D₀).toNat ↦
        effectiveDivisorListing D₀ hD₀ j = x).card := by
    simp only [Finset.card_filter]
    let e : Fin (degree m₀.map) ≃ Fin (WeilDivisor.degree D₀).toNat :=
      { toFun := fun i ↦ i.cast hdeg.symm
        invFun := fun j ↦ j.cast hdeg
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.sum_equiv e _ _ fun i ↦ by rfl
  rw [hcard, effectiveDivisorListing_card_eq D₀ hD₀ x]
  change (WeilDivisor.coeff D₀ x).toNat = _
  rw [coeff_divisorPullback]
  by_cases hx : m₀.map x = m₀.point <;> simp [hx]

end MarkedFibreListing

end FibreListing

/-! ### 3. The Ratio of Equivalent Marked Maps and Algebraic Properties -/

section MarkedRatio

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X]

omit [T2Space X] in
private theorem exists_normalizedChart_of_markedEquiv₂ {m₀ m : MarkedMap₂ X}
    (h : MarkedEquiv₂ m₀ m) :
    Nonempty (NormalizedChart m.form m.point m₀.vanishingOrder) :=
  exists_normalizedChart (mem_holomorphicOneForms.1 m.holomorphic m.point)
    (m.order_point_eq.trans (by rw [h.vanishingOrder_eq]))

private theorem mk_localRatio_eq_of_charts (m₀ : MarkedMap₂ X) {m₁ m₂ : MarkedMap₂ X}
    (h₁ : MarkedEquiv₂ m₀ m₁) (h₂ : MarkedEquiv₂ m₀ m₂)
    (c₁ c₁' : NormalizedChart m₁.form m₁.point m₀.vanishingOrder)
    (c₂ c₂' : NormalizedChart m₂.form m₂.point m₀.vanishingOrder) :
    (QuotientGroup.mk fun i ↦
        localRatio (h₁.symm.trans h₂) c₁ c₂ (fibreListing m₀ i) (fibreListing_map_eq h₁ i) :
      RatioQuotient m₀.vanishingOrder (degree m₀.map)) =
      QuotientGroup.mk fun i ↦
        localRatio (h₁.symm.trans h₂) c₁' c₂' (fibreListing m₀ i) (fibreListing_map_eq h₁ i) := by
  obtain ⟨μ, hμ⟩ := exists_localRatio_change_charts (h₁.symm.trans h₂) c₁ c₁' c₂ c₂'
  rw [QuotientGroup.eq, mem_diagSubgroup]
  refine ⟨μ, fun i ↦ ?_⟩
  simp only [Pi.mul_apply, Pi.inv_apply,
    hμ (fibreListing m₀ i) (fibreListing_map_eq h₁ i)]
  rw [mul_left_comm, inv_mul_cancel, mul_one]

/-- The ratio `(m₂ / m₁)` relative to the canonical fibre listing of a fixed reference map `m₀`
equivalent to both `m₁` and `m₂`. -/
noncomputable def markedRatioAt (m₀ : MarkedMap₂ X) {m₁ m₂ : MarkedMap₂ X}
    (h₁ : MarkedEquiv₂ m₀ m₁) (h₂ : MarkedEquiv₂ m₀ m₂) :
    RatioQuotient m₀.vanishingOrder (degree m₀.map) :=
  let c₁ :=
    (exists_normalizedChart (mem_holomorphicOneForms.1 m₁.holomorphic m₁.point)
      (m₁.order_point_eq.trans (by rw [h₁.vanishingOrder_eq]))).some
  let c₂ :=
    (exists_normalizedChart (mem_holomorphicOneForms.1 m₂.holomorphic m₂.point)
      (m₂.order_point_eq.trans (by rw [h₂.vanishingOrder_eq]))).some
  QuotientGroup.mk fun i ↦
    localRatio (h₁.symm.trans h₂) c₁ c₂ (fibreListing m₀ i) (fibreListing_map_eq h₁ i)

/-- The ratio `markedRatioAt` is computed by evaluating `localRatio` on the canonical fibre
listing with respect to any choice of normalized charts `c₁` and `c₂`. -/
theorem markedRatioAt_eq_mk (m₀ : MarkedMap₂ X) {m₁ m₂ : MarkedMap₂ X}
    (h₁ : MarkedEquiv₂ m₀ m₁) (h₂ : MarkedEquiv₂ m₀ m₂)
    (c₁ : NormalizedChart m₁.form m₁.point m₀.vanishingOrder)
    (c₂ : NormalizedChart m₂.form m₂.point m₀.vanishingOrder) :
    markedRatioAt m₀ h₁ h₂ =
      QuotientGroup.mk fun i ↦
        localRatio (h₁.symm.trans h₂) c₁ c₂ (fibreListing m₀ i) (fibreListing_map_eq h₁ i) :=
  mk_localRatio_eq_of_charts m₀ h₁ h₂ _ c₁ _ c₂

/-- The ratio `(m' / m)` of two equivalent doubly marked maps `m ≈ m'`, computed relative to the
canonical fibre listing of `m`. -/
noncomputable def markedRatio {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m') :
    RatioQuotient m.vanishingOrder (degree m.map) :=
  markedRatioAt m (MarkedEquiv₂.refl m) h

/-- Evaluation of `markedRatio` via any choice of normalized charts on `m` and `m'`. -/
theorem markedRatio_eq_mk {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m')
    (c : NormalizedChart m.form m.point m.vanishingOrder)
    (c' : NormalizedChart m'.form m'.point m.vanishingOrder) :
    markedRatio h =
      QuotientGroup.mk fun i ↦
        localRatio h c c' (fibreListing m i) (fibreListing_map_eq (MarkedEquiv₂.refl m) i) :=
  markedRatioAt_eq_mk m (MarkedEquiv₂.refl m) h c c'

/-- Isomorphic marked maps have trivial ratio `1`. -/
theorem markedRatioAt_of_iso (m₀ : MarkedMap₂ X) {m₁ m₂ : MarkedMap₂ X}
    (h₁ : MarkedEquiv₂ m₀ m₁) (h₂ : MarkedEquiv₂ m₀ m₂) (hiso : MarkedIso₂ m₁ m₂) :
    markedRatioAt m₀ h₁ h₂ = 1 := by
  let c₁ := (exists_normalizedChart_of_markedEquiv₂ h₁).some
  let c₂ := (exists_normalizedChart_of_markedEquiv₂ h₂).some
  rw [markedRatioAt_eq_mk m₀ h₁ h₂ c₁ c₂, QuotientGroup.eq_one_iff, mem_diagSubgroup]
  obtain ⟨μ, hμ⟩ := exists_localRatio_const_of_iso hiso c₁ c₂
  exact ⟨μ, fun i ↦ hμ (fibreListing m₀ i) (fibreListing_map_eq h₁ i)⟩

/-- Isomorphic marked maps have `markedRatio h = 1`. -/
theorem markedRatio_of_iso {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m')
    (hiso : MarkedIso₂ m m') : markedRatio h = 1 :=
  markedRatioAt_of_iso m (MarkedEquiv₂.refl m) h hiso

/-- The ratio of a marked map with itself is `1`. -/
theorem markedRatioAt_refl (m₀ : MarkedMap₂ X) {m₁ : MarkedMap₂ X}
    (h₁ : MarkedEquiv₂ m₀ m₁) : markedRatioAt m₀ h₁ h₁ = 1 :=
  markedRatioAt_of_iso m₀ h₁ h₁ (MarkedIso₂.refl m₁)

/-- Multiplicativity of the ratio for three maps `m₁, m₂, m₃` equivalent to `m₀`. -/
theorem markedRatioAt_mul (m₀ : MarkedMap₂ X) {m₁ m₂ m₃ : MarkedMap₂ X}
    (h₁ : MarkedEquiv₂ m₀ m₁) (h₂ : MarkedEquiv₂ m₀ m₂) (h₃ : MarkedEquiv₂ m₀ m₃) :
    markedRatioAt m₀ h₁ h₂ * markedRatioAt m₀ h₂ h₃ = markedRatioAt m₀ h₁ h₃ := by
  let c₁ := (exists_normalizedChart_of_markedEquiv₂ h₁).some
  let c₂ := (exists_normalizedChart_of_markedEquiv₂ h₂).some
  let c₃ := (exists_normalizedChart_of_markedEquiv₂ h₃).some
  rw [markedRatioAt_eq_mk m₀ h₁ h₂ c₁ c₂, markedRatioAt_eq_mk m₀ h₂ h₃ c₂ c₃,
    markedRatioAt_eq_mk m₀ h₁ h₃ c₁ c₃, ← QuotientGroup.mk_mul]
  congr 1
  funext i
  exact (localRatio_mul (h₁.symm.trans h₂) (h₂.symm.trans h₃) c₁ c₂ c₃
    (fibreListing m₀ i) (fibreListing_map_eq h₁ i)).symm

/-- Invariance of `markedRatioAt` under isomorphisms of the arguments. -/
theorem markedRatioAt_congr_iso (m₀ : MarkedMap₂ X) {m₁ m₁' m₂ m₂' : MarkedMap₂ X}
    (h₁ : MarkedEquiv₂ m₀ m₁) (h₁' : MarkedEquiv₂ m₀ m₁')
    (h₂ : MarkedEquiv₂ m₀ m₂) (h₂' : MarkedEquiv₂ m₀ m₂')
    (hiso₁ : MarkedIso₂ m₁ m₁') (hiso₂ : MarkedIso₂ m₂ m₂') :
    markedRatioAt m₀ h₁ h₂ = markedRatioAt m₀ h₁' h₂' := by
  have hL : markedRatioAt m₀ h₁' h₁ = 1 := markedRatioAt_of_iso m₀ h₁' h₁ hiso₁.symm
  have hR : markedRatioAt m₀ h₂ h₂' = 1 := markedRatioAt_of_iso m₀ h₂ h₂' hiso₂
  calc
    markedRatioAt m₀ h₁ h₂
      = markedRatioAt m₀ h₁' h₁ * markedRatioAt m₀ h₁ h₂ := by rw [hL, one_mul]
    _ = markedRatioAt m₀ h₁' h₂ := markedRatioAt_mul m₀ h₁' h₁ h₂
    _ = markedRatioAt m₀ h₁' h₂ * markedRatioAt m₀ h₂ h₂' := by rw [hR, mul_one]
    _ = markedRatioAt m₀ h₁' h₂' := markedRatioAt_mul m₀ h₁' h₂ h₂'

/-- Fundamental rigidity property: two marked maps equivalent to `m₀` have ratio `1` if and only
if they are isomorphic. -/
theorem markedRatioAt_eq_one_iff [ConnectedSpace X] (m₀ : MarkedMap₂ X) {m₁ m₂ : MarkedMap₂ X}
    (h₁ : MarkedEquiv₂ m₀ m₁) (h₂ : MarkedEquiv₂ m₀ m₂) :
    markedRatioAt m₀ h₁ h₂ = 1 ↔ MarkedIso₂ m₁ m₂ := by
  refine ⟨fun hone ↦ ?_, markedRatioAt_of_iso m₀ h₁ h₂⟩
  let c₁ := (exists_normalizedChart_of_markedEquiv₂ h₁).some
  let c₂ := (exists_normalizedChart_of_markedEquiv₂ h₂).some
  rw [markedRatioAt_eq_mk m₀ h₁ h₂ c₁ c₂, QuotientGroup.eq_one_iff, mem_diagSubgroup] at hone
  obtain ⟨μ, hμ⟩ := hone
  refine markedIso₂_of_localRatio_const (h₁.symm.trans h₂) c₁ c₂ ⟨μ, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_fibreListing_eq h₁ hx
  have hμi := hμ i
  subst hi
  exact hμi

/-- Fundamental rigidity property for `markedRatio`: `markedRatio h = 1` iff `MarkedIso₂ m m'`. -/
theorem markedRatio_eq_one_iff [ConnectedSpace X] {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m') :
    markedRatio h = 1 ↔ MarkedIso₂ m m' :=
  markedRatioAt_eq_one_iff m (MarkedEquiv₂.refl m) h

end MarkedRatio

/-! ### 4. Descent to Isomorphism Classes -/

section ClassRatio

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X]

/-- The ratio invariant descended to isomorphism classes in `EquivFibre₂ m₀`. -/
noncomputable def classRatio (m₀ : MarkedMap₂ X) (c₁ c₂ : EquivFibre₂ m₀) :
    RatioQuotient m₀.vanishingOrder (degree m₀.map) :=
  markedRatioAt m₀
    ((mk_mem_equivFibre₂_iff m₀ c₁.1.out).1 (by rw [Quotient.out_eq]; exact c₁.2))
    ((mk_mem_equivFibre₂_iff m₀ c₂.1.out).1 (by rw [Quotient.out_eq]; exact c₂.2))

/-- Evaluation of `classRatio` on quotient representatives. -/
@[simp]
theorem classRatio_mk (m₀ : MarkedMap₂ X) {m₁ m₂ : MarkedMap₂ X}
    (hm₁ : classifyingMap₂ ⟦m₁⟧ = classifyingMap₂ ⟦m₀⟧)
    (hm₂ : classifyingMap₂ ⟦m₂⟧ = classifyingMap₂ ⟦m₀⟧) :
    classRatio m₀ ⟨⟦m₁⟧, hm₁⟩ ⟨⟦m₂⟧, hm₂⟩ =
      markedRatioAt m₀ ((mk_mem_equivFibre₂_iff m₀ m₁).1 hm₁)
        ((mk_mem_equivFibre₂_iff m₀ m₂).1 hm₂) := by
  have hiso₁ : MarkedIso₂ (⟦m₁⟧ : MarkedIsoClass₂ X).out m₁ :=
    show (markedSetoid₂ X).r _ _ from Quotient.exact (Quotient.out_eq (⟦m₁⟧ : MarkedIsoClass₂ X))
  have hiso₂ : MarkedIso₂ (⟦m₂⟧ : MarkedIsoClass₂ X).out m₂ :=
    show (markedSetoid₂ X).r _ _ from Quotient.exact (Quotient.out_eq (⟦m₂⟧ : MarkedIsoClass₂ X))
  exact markedRatioAt_congr_iso m₀ _ _ _ _ hiso₁ hiso₂

/-- The descended ratio of an isomorphism class with itself is `1`. -/
theorem classRatio_refl {m₀ : MarkedMap₂ X} (c : EquivFibre₂ m₀) : classRatio m₀ c c = 1 := by
  rw [classRatio]
  exact markedRatioAt_refl m₀ _

/-- Multiplicativity of the descended ratio on `EquivFibre₂ m₀`. -/
theorem classRatio_mul {m₀ : MarkedMap₂ X} (c₁ c₂ c₃ : EquivFibre₂ m₀) :
    classRatio m₀ c₁ c₂ * classRatio m₀ c₂ c₃ = classRatio m₀ c₁ c₃ := by
  rw [classRatio, classRatio, classRatio]
  exact markedRatioAt_mul m₀ _ _ _

/-- Separation / rigidity on `EquivFibre₂ m₀`: `classRatio m₀ c₁ c₂ = 1` if and only if
`c₁ = c₂`. -/
theorem classRatio_eq_one_iff [ConnectedSpace X] {m₀ : MarkedMap₂ X} (c₁ c₂ : EquivFibre₂ m₀) :
    classRatio m₀ c₁ c₂ = 1 ↔ c₁ = c₂ := by
  rw [classRatio, markedRatioAt_eq_one_iff]
  have hq : MarkedIso₂ c₁.1.out c₂.1.out ↔ (⟦c₁.1.out⟧ : MarkedIsoClass₂ X) = ⟦c₂.1.out⟧ :=
    ⟨fun h ↦ Quotient.sound (s := markedSetoid₂ X) h,
      fun h ↦ show (markedSetoid₂ X).r _ _ from Quotient.exact h⟩
  rw [hq, Quotient.out_eq, Quotient.out_eq]
  exact ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩

end ClassRatio

end Papers.arxiv_2201_09289

end
