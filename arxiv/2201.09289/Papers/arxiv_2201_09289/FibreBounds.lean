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

public import Papers.arxiv_2201_09289.Ratio

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Analysis.Complex.RiemannSurface.Differential.IdentityTheorem

/-!
# Fibre Cardinality Bounds for Marked Holomorphic Maps

Formalization of Section 4 (proof of assertion `(ii)` of Theorem 1.1) and the combinatorial
diagram deduction of Section 1.3 (assertion `(i)` in terms of the canonical divisor degree) of
`arXiv:2201.09289`.

1. **Assertion `(ii)` (`equivFibre₂_injective_classRatio`, `finite_equivFibre₂`,
   `theorem_part_ii`)**: fixing `m = (f, ω, y) ∈ \mathcal{F}^{\bullet\bullet}(X)`, the map
   `c' ↦ classRatio m ⟦m⟧ c'` from `EquivFibre₂ m` into `RatioQuotient n d` is injective, giving
   `# EquivFibre₂ m ≤ (ord_y(ω) + 1) ^ (deg(f) - 1)`.
2. **Combinatorial subdivisor bound (`effectiveSubdivisors`, `card_effectiveSubdivisors_le_choose`,
   `card_effectiveSubdivisors_eq_choose_of_reduced`)**: for any effective divisor `E ≥ 0` on `X`,
   the set `{ D | 0 < D ≤ E ∧ deg(D) = d }` has cardinality `≤ (deg E).toNat.choose d`, with
   equality when `E` is reduced and `1 ≤ d` (clarifying the remark in Section 1.3 of the source).
3. **Canonical-degree form of assertion `(i)` (`finite_equivFibre₁`,
   `theorem_part_i_of_canonicalDegree`)**: combining `surjective_forget₂₁`, the classifying
   diagram, `card_effectiveSubdivisors_le_choose`, and `theorem_part_ii` gives
   `# EquivFibre₁ m ≤ N.choose d * (N + 1) ^ (d - 1)` where `N = deg div(f^* ω)`.

## Main declarations

* `Papers.«arxiv-2201.09289».equivFibre₂_injective_classRatio`, `finite_equivFibre₂`,
  `theorem_part_ii`: injectivity of the ratio map and Theorem 1.1 `(ii)`.
* `Papers.«arxiv-2201.09289».effectiveSubdivisors`, `finite_effectiveSubdivisors`,
  `card_effectiveSubdivisors_le_choose`, `card_effectiveSubdivisors_eq_choose_of_reduced`:
  sharp bound on effective subdivisors of a given degree.
* `Papers.«arxiv-2201.09289».finite_equivFibre₁`, `theorem_part_i_of_canonicalDegree`:
  finiteness and canonical-degree upper bound for fibres in `\overline{\mathcal{F}^\bullet(X)}`.

## Source correspondence

* `main.tex` (`arXiv:2201.09289`), Section 4 (Theorem 1.1 `(ii)`)
  and Section 1.3 (reduction of Theorem 1.1 `(i)` to `(ii)`).

## Formalization notes

* Section 1.3 (`main.tex`, line 123) states that the fibre of `(θ, D) ↦ (θ, deg D)` over
  `(θ, d)` has cardinality `= (2g - 2).choose d`. When `div(θ)` has multiple zeros, the fibre
  cardinality can be strictly smaller than `(2g - 2).choose d`; the sharp bound is `≤`, which
  suffices for Theorem 1.1 `(i)`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2201_09289

open Filter Function IsManifold Set Topology
open scoped Manifold
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

universe u

/-! ### 1. Proof of Assertion `(ii)` of Theorem 1.1 (Section 4) -/

section PartII

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]

/-- For a fixed doubly marked map `m = (f, ω, y) ∈ \mathcal{F}^{\bullet\bullet}(X)`, the ratio
correspondence `[(f', ω', y')] ↦ [(f', ω', y')] / [(f, ω, y)]` from `EquivFibre₂ m` into
`RatioQuotient m.vanishingOrder (degree m.map)` is injective. -/
theorem equivFibre₂_injective_classRatio (m : MarkedMap₂ X) :
    Injective (fun c' : EquivFibre₂ m ↦ classRatio m ⟨⟦m⟧, rfl⟩ c') := by
  intro c₁ c₂ h
  dsimp only at h
  have hmul := classRatio_mul (m₀ := m) ⟨⟦m⟧, rfl⟩ c₁ c₂
  rw [h] at hmul
  have hone : classRatio m c₁ c₂ = 1 := mul_left_cancel (hmul.trans (mul_one _).symm)
  exact (classRatio_eq_one_iff c₁ c₂).1 hone

/-- The fibre `EquivFibre₂ m` in `\overline{\mathcal{F}^{\bullet\bullet}(X)}` is finite. -/
theorem finite_equivFibre₂ (m : MarkedMap₂ X) : Finite (EquivFibre₂ m) :=
  have : Finite (RatioQuotient m.vanishingOrder (degree m.map)) :=
    finite_ratioQuotient m.vanishingOrder (degree m.map)
  Finite.of_injective _ (equivFibre₂_injective_classRatio m)

/-- For any doubly marked map `(f, ω, y) ∈ \mathcal{F}^{\bullet\bullet}(X)` with `d = deg(f)` and
`n = ord_y(ω)`, the fibre in `\overline{\mathcal{F}^{\bullet\bullet}(X)}` containing
`[(f, ω, y)]` is finite and has cardinality at most `(n + 1) ^ (d - 1)`. -/
theorem theorem_part_ii (m : MarkedMap₂ X) :
    Finite (EquivFibre₂ m) ∧
      Nat.card (EquivFibre₂ m) ≤ (m.vanishingOrder + 1) ^ (degree m.map - 1) := by
  have : Finite (RatioQuotient m.vanishingOrder (degree m.map)) :=
    finite_ratioQuotient m.vanishingOrder (degree m.map)
  refine ⟨finite_equivFibre₂ m, ?_⟩
  calc
    Nat.card (EquivFibre₂ m)
      ≤ Nat.card (RatioQuotient m.vanishingOrder (degree m.map)) :=
        Nat.card_le_card_of_injective _ (equivFibre₂_injective_classRatio m)
    _ = (m.vanishingOrder + 1) ^ (degree m.map - 1) :=
        card_ratioQuotient m.vanishingOrder m.toSurjectiveRiemannMap.degree_pos

end PartII

/-! ### 2. Combinatorial Subdivisor Bound (Section 1.3) -/

section SubdivisorBound

/-- The set of positive Weil divisors `0 < D ≤ E` of degree `d`. -/
def effectiveSubdivisors {X : Type u} (E : WeilDivisor X) (d : ℕ) : Set (WeilDivisor X) :=
  { D : WeilDivisor X | 0 < D ∧ D ≤ E ∧ WeilDivisor.degree D = (d : ℤ) }

/-- Map sending a finite subset of indices of `effectiveDivisorListing E hE` to the corresponding
sum of point divisors. -/
private noncomputable def subdivisorOfSubset {X : Type u} (E : WeilDivisor X) (hE : 0 ≤ E)
    (s : Finset (Fin (WeilDivisor.degree E).toNat)) : WeilDivisor X :=
  ∑ i ∈ s, WeilDivisor.ofPoint (effectiveDivisorListing E hE i)

private theorem coeff_subdivisorOfSubset {X : Type u} [DecidableEq X] (E : WeilDivisor X)
    (hE : 0 ≤ E) (s : Finset (Fin (WeilDivisor.degree E).toNat)) (x : X) :
    (subdivisorOfSubset E hE s) x =
      ((s.filter fun i ↦ effectiveDivisorListing E hE i = x).card : ℤ) := by
  let evalHom : WeilDivisor X →+ ℤ :=
    { toFun := fun D ↦ WeilDivisor.coeff D x
      map_zero' := WeilDivisor.coeff_zero x
      map_add' := fun D₁ D₂ ↦ WeilDivisor.coeff_add D₁ D₂ x }
  change evalHom (∑ i ∈ s, WeilDivisor.ofPoint (effectiveDivisorListing E hE i)) = _
  rw [map_sum]
  have hterm : ∀ i ∈ s, evalHom (WeilDivisor.ofPoint (effectiveDivisorListing E hE i)) =
      if effectiveDivisorListing E hE i = x then (1 : ℤ) else 0 := by
    intro i _
    dsimp [evalHom]
    split_ifs with hix
    · rw [hix]
      exact WeilDivisor.coeff_ofPoint_self x
    · exact WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hix)
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]

private theorem degree_subdivisorOfSubset {X : Type u} (E : WeilDivisor X) (hE : 0 ≤ E)
    (s : Finset (Fin (WeilDivisor.degree E).toNat)) :
    WeilDivisor.degree (subdivisorOfSubset E hE s) = (s.card : ℤ) := by
  simp only [subdivisorOfSubset, map_sum, WeilDivisor.degree_ofPoint, Finset.sum_const,
    nsmul_eq_mul, mul_one]

private theorem effectiveSubdivisors_subset_image_powersetCard {X : Type u} (E : WeilDivisor X)
    (hE : 0 ≤ E) (d : ℕ) :
    effectiveSubdivisors E d ⊆
      subdivisorOfSubset E hE ''
        (Finset.powersetCard d (Finset.univ : Finset (Fin (WeilDivisor.degree E).toNat)) :
          Set (Finset (Fin (WeilDivisor.degree E).toNat))) := by
  classical
  intro D hD
  obtain ⟨hDpos, hDle, hDdeg⟩ := hD
  have hDnn : 0 ≤ D := le_of_lt hDpos
  have hchoose : ∀ x ∈ D.support, ∃ s : Finset (Fin (WeilDivisor.degree E).toNat),
      s ⊆ Finset.univ.filter (fun i ↦ effectiveDivisorListing E hE i = x) ∧
        s.card = (D x).toNat := by
    intro x _
    refine Finset.exists_subset_card_eq ?_
    rw [effectiveDivisorListing_card_eq E hE x]
    exact Int.toNat_le_toNat (hDle x)
  choose sx hsx_sub hsx_card using hchoose
  let S : Finset (Fin (WeilDivisor.degree E).toNat) :=
    D.support.attach.biUnion fun p ↦ sx p.1 p.2
  have hdisj : Set.PairwiseDisjoint (D.support.attach : Set { x // x ∈ D.support })
      (fun p ↦ sx p.1 p.2) := by
    intro p _ q _ hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hip hiq
    have h1 : effectiveDivisorListing E hE i = p.1 := (Finset.mem_filter.1 (hsx_sub p.1 p.2 hip)).2
    have h2 : effectiveDivisorListing E hE i = q.1 := (Finset.mem_filter.1 (hsx_sub q.1 q.2 hiq)).2
    exact hpq (Subtype.ext (h1.symm.trans h2))
  have hScard : S.card = d := by
    have hcard_eq : S.card = ∑ p ∈ D.support.attach, (D p.1).toNat := by
      rw [Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun p _ ↦ hsx_card p.1 p.2
    rw [hcard_eq, Finset.sum_attach D.support (fun x ↦ (D x).toNat)]
    have hcast : ((∑ x ∈ D.support, (D x).toNat : ℕ) : ℤ) = (d : ℤ) := by
      rw [Nat.cast_sum, ← hDdeg, WeilDivisor.degree_apply]
      exact Finset.sum_congr rfl fun x _ ↦ Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg hDnn x)
    exact Int.ofNat.inj hcast
  refine ⟨S, Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hScard⟩), ?_⟩
  apply WeilDivisor.ext
  intro x
  change (subdivisorOfSubset E hE S) x = D x
  rw [coeff_subdivisorOfSubset E hE S x]
  by_cases hx : x ∈ D.support
  · have hfilt : S.filter (fun i ↦ effectiveDivisorListing E hE i = x) = sx x hx := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨⟨⟨y, hy⟩, hiy⟩, hix⟩
        have hxy : y = x := (Finset.mem_filter.1 (hsx_sub y hy hiy)).2.symm.trans hix
        subst hxy
        exact hiy
      · intro hix
        exact ⟨⟨⟨x, hx⟩, hix⟩, (Finset.mem_filter.1 (hsx_sub x hx hix)).2⟩
    rw [hfilt, hsx_card x hx]
    exact Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg hDnn x)
  · have hfilt : S.filter (fun i ↦ effectiveDivisorListing E hE i = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hiS hix
      simp only [S, Finset.mem_biUnion, Finset.mem_attach, true_and] at hiS
      obtain ⟨⟨y, hy⟩, hiy⟩ := hiS
      have hxy : y = x := (Finset.mem_filter.1 (hsx_sub y hy hiy)).2.symm.trans hix
      exact hx (hxy ▸ hy)
    rw [hfilt, Finset.card_empty, Nat.cast_zero]
    exact (Finsupp.notMem_support_iff.1 hx).symm

/-- For every effective divisor `E ≥ 0` and degree `d`, the set `effectiveSubdivisors E d`
is finite. -/
theorem finite_effectiveSubdivisors {X : Type u} (E : WeilDivisor X) (hE : 0 ≤ E) (d : ℕ) :
    (effectiveSubdivisors E d).Finite :=
  ((Finset.finite_toSet _).image (subdivisorOfSubset E hE)).subset
    (effectiveSubdivisors_subset_image_powersetCard E hE d)

/-- For any effective Weil divisor `E ≥ 0` on `X`, the set `{ D | 0 < D ≤ E ∧ deg(D) = d }` is
finite and has cardinality at most `(deg E).toNat.choose d`. -/
theorem card_effectiveSubdivisors_le_choose {X : Type u} (E : WeilDivisor X) (hE : 0 ≤ E)
    (d : ℕ) :
    (effectiveSubdivisors E d).Finite ∧
      Nat.card (effectiveSubdivisors E d) ≤ (WeilDivisor.degree E).toNat.choose d := by
  classical
  refine ⟨finite_effectiveSubdivisors E hE d, ?_⟩
  let P : Finset (Finset (Fin (WeilDivisor.degree E).toNat)) := Finset.powersetCard d Finset.univ
  let img : Finset (WeilDivisor X) := P.image (subdivisorOfSubset E hE)
  have hsub : effectiveSubdivisors E d ⊆ (img : Set (WeilDivisor X)) := by
    rw [Finset.coe_image]
    exact effectiveSubdivisors_subset_image_powersetCard E hE d
  calc
    Nat.card (effectiveSubdivisors E d)
      ≤ Nat.card (img : Set (WeilDivisor X)) :=
        Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    _ = img.card := by
        simp only [Finset.coe_sort_coe, Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ P.card := Finset.card_image_le
    _ = (WeilDivisor.degree E).toNat.choose d := by
        simp [P, Finset.card_powersetCard, Fintype.card_fin]

/-- When `E ≥ 0` is reduced (`∀ x, E x ≤ 1`) and `1 ≤ d`, `effectiveSubdivisors E d` is finite
and has cardinality strictly equal to `(deg E).toNat.choose d`. -/
theorem card_effectiveSubdivisors_eq_choose_of_reduced {X : Type u} (E : WeilDivisor X) (hE : 0 ≤ E)
    (hred : ∀ x : X, E x ≤ 1) {d : ℕ} (hd : 1 ≤ d) :
    (effectiveSubdivisors E d).Finite ∧
      Nat.card (effectiveSubdivisors E d) = (WeilDivisor.degree E).toNat.choose d := by
  classical
  refine ⟨finite_effectiveSubdivisors E hE d, ?_⟩
  let N := (WeilDivisor.degree E).toNat
  let P : Finset (Finset (Fin N)) := Finset.powersetCard d Finset.univ
  let img : Finset (WeilDivisor X) := P.image (subdivisorOfSubset E hE)
  have hinj_list : Injective (effectiveDivisorListing E hE) := by
    intro i j hij
    have hcard : (Finset.univ.filter fun k : Fin N ↦
        effectiveDivisorListing E hE k = effectiveDivisorListing E hE i).card ≤ 1 := by
      rw [effectiveDivisorListing_card_eq E hE]
      have := hred (effectiveDivisorListing E hE i)
      omega
    have hi : i ∈ Finset.univ.filter fun k : Fin N ↦
        effectiveDivisorListing E hE k = effectiveDivisorListing E hE i := by simp
    have hj : j ∈ Finset.univ.filter fun k : Fin N ↦
        effectiveDivisorListing E hE k = effectiveDivisorListing E hE i := by
      simp [hij.symm]
    exact Finset.card_le_one.1 hcard i hi j hj
  have hmaps : MapsTo (subdivisorOfSubset E hE) (P : Set (Finset (Fin N)))
      (effectiveSubdivisors E d) := by
    intro s hs
    have hscard : s.card = d := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hs)).2
    have hdeg : WeilDivisor.degree (subdivisorOfSubset E hE s) = (d : ℤ) := by
      rw [degree_subdivisorOfSubset E hE s, hscard]
    have hnn : 0 ≤ subdivisorOfSubset E hE s := by
      intro x
      change (0 : ℤ) ≤ (subdivisorOfSubset E hE s) x
      rw [coeff_subdivisorOfSubset E hE s x]
      exact Int.natCast_nonneg _
    have hne : subdivisorOfSubset E hE s ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hdeg
      omega
    refine ⟨lt_of_le_of_ne hnn hne.symm, fun x ↦ ?_, hdeg⟩
    change (subdivisorOfSubset E hE s) x ≤ E x
    rw [coeff_subdivisorOfSubset E hE s x]
    have hle_filt : (s.filter fun i ↦ effectiveDivisorListing E hE i = x).card ≤
        (Finset.univ.filter fun i ↦ effectiveDivisorListing E hE i = x).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
    rw [effectiveDivisorListing_card_eq E hE x] at hle_filt
    have hnnE : 0 ≤ E x := WeilDivisor.coeff_nonneg hE x
    omega
  have hinj_sub : Set.InjOn (subdivisorOfSubset E hE) (P : Set (Finset (Fin N))) := by
    intro s₁ _ s₂ _ h12
    ext i
    have hcoeff := congrArg (fun D : WeilDivisor X ↦ D (effectiveDivisorListing E hE i)) h12
    rw [coeff_subdivisorOfSubset E hE s₁, coeff_subdivisorOfSubset E hE s₂] at hcoeff
    have hcard_eq : (s₁.filter fun k ↦ effectiveDivisorListing E hE k =
        effectiveDivisorListing E hE i).card =
      (s₂.filter fun k ↦ effectiveDivisorListing E hE k =
        effectiveDivisorListing E hE i).card := Int.ofNat.inj hcoeff
    have hf : ∀ s : Finset (Fin N),
        (s.filter fun k ↦ effectiveDivisorListing E hE k = effectiveDivisorListing E hE i) =
          if i ∈ s then {i} else ∅ := by
      intro s
      split_ifs with his
      · ext k
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, hk⟩ ↦ hinj_list hk, fun hk ↦ ⟨hk ▸ his, hk ▸ rfl⟩⟩
      · rw [Finset.filter_eq_empty_iff]
        intro k hks hk
        exact his (hinj_list hk ▸ hks)
    rw [hf s₁, hf s₂] at hcard_eq
    by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp [h1, h2] at hcard_eq ⊢
  have himg_eq : (img : Set (WeilDivisor X)) = effectiveSubdivisors E d := by
    rw [Finset.coe_image]
    exact Set.Subset.antisymm hmaps.image_subset
      (effectiveSubdivisors_subset_image_powersetCard E hE d)
  rw [← himg_eq]
  simp only [Finset.coe_sort_coe, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Finset.card_image_of_injOn hinj_sub]
  simp [P, N, Finset.card_powersetCard, Fintype.card_fin]

end SubdivisorBound

/-! ### 3. Canonical-Degree Form of Assertion `(i)` (Section 1.3) -/

section PartICanonical

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [ConnectedSpace X]

/-- For any `m' ∈ \mathcal{F}^{\bullet\bullet}(X)`, its vanishing order `ord_{y'}(ω')` is bounded
above by the degree of the pullback divisor `div(f'^*(ω'))`. -/
theorem MarkedMap₂.vanishingOrder_le_degree_pullback (m' : MarkedMap₂ X) :
    m'.vanishingOrder ≤ (WeilDivisor.degree (m'.form.pullback m'.map).divisor).toNat := by
  classical
  let θ := m'.form.pullback m'.map
  have hθ_hol : θ ∈ holomorphicOneForms X := pullback_mem_holomorphicOneForms m'.toMarkedMap₁
  have hθ_nn : 0 ≤ θ.divisor := OneForm.divisor_nonneg (mem_holomorphicOneForms.1 hθ_hol)
  obtain ⟨x, hx⟩ := m'.toSurjectiveRiemannMap.surjective m'.point
  have hθ_mer : ∀ z, θ.MeromorphicAt z := fun z ↦
    (mem_holomorphicOneForms.1 hθ_hol z).meromorphicAt
  have hθ_ne : ∀ z, θ.order z ≠ ⊤ := fun z htop ↦
    pullback_ne_zero m'.toMarkedMap₁
      ((OneForm.order_eq_top_iff_eq_zero (mem_holomorphicOneForms.1 hθ_hol) z).1 htop)
  have hcoe := OneForm.coe_coeff_divisor hθ_mer (hθ_ne x)
  have hord := OneForm.order_pullback
    ((mem_holomorphicOneForms.1 m'.holomorphic (m'.map x)).meromorphicAt)
    (Eventually.of_forall m'.map.holomorphic) (m'.map.not_eventuallyConst x)
  rw [hx, m'.order_point_eq, ← hcoe] at hord
  have hcoeff_eq : θ.divisor x =
      (m'.vanishingOrder : ℤ) * (localMultiplicity m'.map x : ℤ) +
        ((localMultiplicity m'.map x : ℤ) - 1) := by
    exact_mod_cast WithTop.coe_eq_coe.1 hord
  have hloc_ge : (1 : ℤ) ≤ localMultiplicity m'.map x :=
    Nat.cast_le.2 (localMultiplicity_pos m'.map x)
  have hord_pos : 1 ≤ m'.vanishingOrder := m'.one_le_vanishingOrder
  have hle_coeff : (m'.vanishingOrder : ℤ) ≤ θ.divisor x := by
    have hmul : (m'.vanishingOrder : ℤ) * 1 ≤
        (m'.vanishingOrder : ℤ) * (localMultiplicity m'.map x : ℤ) :=
      mul_le_mul_of_nonneg_left hloc_ge (Int.natCast_nonneg _)
    linarith
  have hx_supp : x ∈ θ.divisor.support := by
    rw [WeilDivisor.mem_support_iff]
    exact ne_of_gt (lt_of_lt_of_le (Int.natCast_pos.2 hord_pos) hle_coeff)
  have hle_deg : θ.divisor x ≤ WeilDivisor.degree θ.divisor := by
    rw [WeilDivisor.degree_apply]
    exact Finset.single_le_sum (fun z _ ↦ WeilDivisor.coeff_nonneg hθ_nn z) hx_supp
  dsimp only [θ] at hle_coeff hle_deg
  omega

variable [T2Space X]

/-- The fibre of `classifyingMap₁ ∘ forget₂₁` over `(f^*(ω), deg(f))` in
`\overline{\mathcal{F}^{\bullet\bullet}(X)}`. -/
private def liftedFibre₁ (m : MarkedMap₁ X) : Type (u + 1) :=
  { c : MarkedIsoClass₂ X // classifyingMap₁ (forget₂₁ c) = classifyingMap₁ ⟦m⟧ }

/-- Projection sending a lifted class in `liftedFibre₁ m` to its pullback point divisor in
`effectiveSubdivisors (m.form.pullback m.map).divisor (degree m.map)`. -/
private noncomputable def liftedFibre₁Proj (m : MarkedMap₁ X) (c : liftedFibre₁ m) :
    effectiveSubdivisors (m.form.pullback m.map).divisor (degree m.map) := by
  refine ⟨(classifyingMap₂ c.1).2, ?_⟩
  have hdiag : ((classifyingMap₂ c.1).1, (WeilDivisor.degree (classifyingMap₂ c.1).2).toNat) =
      (⟨m.form.pullback m.map, pullback_mem_holomorphicOneForms m⟩, degree m.map) :=
    (classifyingDiagram_comm c.1).symm.trans (c.2.trans (classifyingMap₁_mk m))
  have h1 : (classifyingMap₂ c.1).1 =
      ⟨m.form.pullback m.map, pullback_mem_holomorphicOneForms m⟩ :=
    (Prod.mk.inj hdiag).1
  have h2 : (WeilDivisor.degree (classifyingMap₂ c.1).2).toNat = degree m.map :=
    (Prod.mk.inj hdiag).2
  have hspec : 0 < (classifyingMap₂ c.1).2 ∧
      (classifyingMap₂ c.1).2 ≤ (classifyingMap₂ c.1).1.1.divisor := by
    have hq := Quotient.out_eq c.1
    rw [← hq]
    exact ⟨(classifyingMap₂_spec c.1.out).2.1, (classifyingMap₂_spec c.1.out).2.2⟩
  refine ⟨hspec.1, by rw [h1] at hspec; exact hspec.2, ?_⟩
  have hnn : 0 ≤ WeilDivisor.degree (classifyingMap₂ c.1).2 :=
    WeilDivisor.degree_nonneg (le_of_lt hspec.1)
  omega

private theorem liftedFibre₁Proj_fiber_finite_and_card_le (m : MarkedMap₁ X)
    (D : effectiveSubdivisors (m.form.pullback m.map).divisor (degree m.map)) :
    Finite { c : liftedFibre₁ m // liftedFibre₁Proj m c = D } ∧
      Nat.card { c : liftedFibre₁ m // liftedFibre₁Proj m c = D } ≤
        ((WeilDivisor.degree (m.form.pullback m.map).divisor).toNat + 1) ^ (degree m.map - 1) := by
  by_cases hne : Nonempty { c : liftedFibre₁ m // liftedFibre₁Proj m c = D }
  · obtain ⟨⟨c₀, hc₀⟩⟩ := hne
    let m₀ : MarkedMap₂ X := c₀.1.out
    have hm₀_eq : (⟦m₀⟧ : MarkedIsoClass₂ X) = c₀.1 := Quotient.out_eq c₀.1
    have hclass_m₀ : classifyingMap₂ ⟦m₀⟧ =
        (⟨m.form.pullback m.map, pullback_mem_holomorphicOneForms m⟩, D.1) := by
      have hdiag := (classifyingDiagram_comm c₀.1).symm.trans (c₀.2.trans (classifyingMap₁_mk m))
      have h1 : (classifyingMap₂ c₀.1).1 =
          ⟨m.form.pullback m.map, pullback_mem_holomorphicOneForms m⟩ :=
        (Prod.mk.inj hdiag).1
      have h2 : (classifyingMap₂ c₀.1).2 = D.1 := congrArg Subtype.val hc₀
      rw [hm₀_eq]
      exact Prod.ext h1 h2
    have hpb_m₀ : m₀.form.pullback m₀.map = m.form.pullback m.map := by
      have h1 := congrArg (fun p ↦ p.1.1) hclass_m₀
      simpa [classifyingMap₂_mk] using h1
    have hdeg_m₀ : degree m₀.map = degree m.map := by
      have h1 : classifyingMap₁ (forget₂₁ ⟦m₀⟧) = classifyingMap₁ ⟦m⟧ := by
        rw [hm₀_eq]
        exact c₀.2
      change classifyingMap₁ ⟦m₀.toMarkedMap₁⟧ = classifyingMap₁ ⟦m⟧ at h1
      rw [classifyingMap₁_mk, classifyingMap₁_mk] at h1
      exact (Prod.mk.inj h1).2
    let emb : { c : liftedFibre₁ m // liftedFibre₁Proj m c = D } → EquivFibre₂ m₀ :=
      fun ⟨c, hc⟩ ↦ ⟨c.1, by
        have hdiag := (classifyingDiagram_comm c.1).symm.trans (c.2.trans (classifyingMap₁_mk m))
        rw [hclass_m₀]
        exact Prod.ext (Prod.mk.inj hdiag).1 (congrArg Subtype.val hc)⟩
    have hemb_inj : Injective emb := by
      intro ⟨c₁, _⟩ ⟨c₂, _⟩ h
      have hval : c₁.1 = c₂.1 := congrArg (fun x : EquivFibre₂ m₀ ↦ x.1) h
      exact Subtype.ext (Subtype.ext hval)
    have : Finite (EquivFibre₂ m₀) := finite_equivFibre₂ m₀
    refine ⟨Finite.of_injective emb hemb_inj, ?_⟩
    have hord_le : m₀.vanishingOrder ≤
        (WeilDivisor.degree (m.form.pullback m.map).divisor).toNat := by
      rw [← hpb_m₀]
      exact m₀.vanishingOrder_le_degree_pullback
    calc
      Nat.card { c : liftedFibre₁ m // liftedFibre₁Proj m c = D }
        ≤ Nat.card (EquivFibre₂ m₀) := Nat.card_le_card_of_injective emb hemb_inj
      _ ≤ (m₀.vanishingOrder + 1) ^ (degree m₀.map - 1) := (theorem_part_ii m₀).2
      _ ≤ ((WeilDivisor.degree (m.form.pullback m.map).divisor).toNat + 1) ^
            (degree m.map - 1) := by
          rw [hdeg_m₀]
          exact Nat.pow_le_pow_left (Nat.add_le_add_right hord_le 1) _
  · have : IsEmpty { c : liftedFibre₁ m // liftedFibre₁Proj m c = D } := not_nonempty_iff.1 hne
    exact ⟨inferInstance, by simp⟩

/-- The fibre `EquivFibre₁ m` in `\overline{\mathcal{F}^\bullet(X)}` is finite. -/
theorem finite_equivFibre₁ (m : MarkedMap₁ X) : Finite (EquivFibre₁ m) := by
  have hθ_nn : 0 ≤ (m.form.pullback m.map).divisor :=
    OneForm.divisor_nonneg (mem_holomorphicOneForms.1 (pullback_mem_holomorphicOneForms m))
  have : Finite (effectiveSubdivisors (m.form.pullback m.map).divisor (degree m.map)) :=
    (finite_effectiveSubdivisors _ hθ_nn (degree m.map)).to_subtype
  have : ∀ D, Finite { c : liftedFibre₁ m // liftedFibre₁Proj m c = D } :=
    fun D ↦ (liftedFibre₁Proj_fiber_finite_and_card_le m D).1
  have : Finite (liftedFibre₁ m) :=
    Finite.of_equiv _ (Equiv.sigmaFiberEquiv (liftedFibre₁Proj m))
  let proj : liftedFibre₁ m → EquivFibre₁ m := fun c ↦ ⟨forget₂₁ c.1, c.2⟩
  have hproj_surj : Surjective proj := by
    intro ⟨c₁, hc₁⟩
    obtain ⟨c₂, rfl⟩ := surjective_forget₂₁ c₁
    exact ⟨⟨c₂, hc₁⟩, rfl⟩
  exact Finite.of_surjective proj hproj_surj

/-- For any singly marked map `(f, ω) ∈ \mathcal{F}^\bullet(X)` with `d = deg(f)` and
`N = deg(div(f^*(ω)))`, the fibre in `\overline{\mathcal{F}^\bullet(X)}` containing `[(f, ω)]`
is finite and has cardinality at most `N.choose d * (N + 1) ^ (d - 1)`. -/
theorem theorem_part_i_of_canonicalDegree (m : MarkedMap₁ X) :
    Finite (EquivFibre₁ m) ∧
      Nat.card (EquivFibre₁ m) ≤
        (WeilDivisor.degree (m.form.pullback m.map).divisor).toNat.choose (degree m.map) *
          ((WeilDivisor.degree (m.form.pullback m.map).divisor).toNat + 1) ^
            (degree m.map - 1) := by
  classical
  refine ⟨finite_equivFibre₁ m, ?_⟩
  let θ := m.form.pullback m.map
  let N := (WeilDivisor.degree θ.divisor).toNat
  let d := degree m.map
  have hθ_nn : 0 ≤ θ.divisor :=
    OneForm.divisor_nonneg (mem_holomorphicOneForms.1 (pullback_mem_holomorphicOneForms m))
  have : Finite (effectiveSubdivisors θ.divisor d) :=
    (finite_effectiveSubdivisors θ.divisor hθ_nn d).to_subtype
  have hfib_fin : ∀ D : effectiveSubdivisors θ.divisor d,
      Finite { c : liftedFibre₁ m // liftedFibre₁Proj m c = D } :=
    fun D ↦ (liftedFibre₁Proj_fiber_finite_and_card_le m D).1
  have hlift_fin : Finite (liftedFibre₁ m) :=
    Finite.of_equiv _ (Equiv.sigmaFiberEquiv (liftedFibre₁Proj m))
  let proj : liftedFibre₁ m → EquivFibre₁ m := fun c ↦ ⟨forget₂₁ c.1, c.2⟩
  have hproj_surj : Surjective proj := by
    intro ⟨c₁, hc₁⟩
    obtain ⟨c₂, rfl⟩ := surjective_forget₂₁ c₁
    exact ⟨⟨c₂, hc₁⟩, rfl⟩
  let _ : Fintype (effectiveSubdivisors θ.divisor d) := Fintype.ofFinite _
  have hcard_lift : Nat.card (liftedFibre₁ m) ≤
      Nat.card (effectiveSubdivisors θ.divisor d) * (N + 1) ^ (d - 1) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (liftedFibre₁Proj m)), Nat.card_sigma]
    calc
      ∑ D : effectiveSubdivisors θ.divisor d,
          Nat.card { c : liftedFibre₁ m // liftedFibre₁Proj m c = D }
        ≤ ∑ _D : effectiveSubdivisors θ.divisor d, (N + 1) ^ (d - 1) :=
          Finset.sum_le_sum fun D _ ↦ (liftedFibre₁Proj_fiber_finite_and_card_le m D).2
      _ = Fintype.card (effectiveSubdivisors θ.divisor d) * (N + 1) ^ (d - 1) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ = Nat.card (effectiveSubdivisors θ.divisor d) * (N + 1) ^ (d - 1) := by
          rw [Nat.card_eq_fintype_card]
  calc
    Nat.card (EquivFibre₁ m)
      ≤ Nat.card (liftedFibre₁ m) := Nat.card_le_card_of_surjective proj hproj_surj
    _ ≤ Nat.card (effectiveSubdivisors θ.divisor d) * (N + 1) ^ (d - 1) := hcard_lift
    _ ≤ N.choose d * (N + 1) ^ (d - 1) :=
        Nat.mul_le_mul_right _ (card_effectiveSubdivisors_le_choose θ.divisor hθ_nn d).2

end PartICanonical

end Papers.arxiv_2201_09289

end
