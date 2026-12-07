module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pachl, "An embedding theorem for
   uniform measures on topological groups", arXiv:2207.01956 (v4),
   https://arxiv.org/abs/2207.01956. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01956.FreeUniformMeasures
public import Papers.arxiv_2207_01956.Pseudometrics
public import Papers.arxiv_2207_01956.UniformMeasures
public import Papers.arxiv_2207_01956.UniformCompletion

import Mathlib.Topology.Metrizable.Uniformity
import Papers.arxiv_2207_01956.GeneralEmbedding

/-!
# Embedding Theorem for Uniform Measures on Quotient Spaces

Formalization of the quotient-space embedding theorem, neutral subgroup characterizations,
quotient preuniformity topology and Hausdorffness identities, induced completion embeddings,
necessity of neutrality, and concrete `Equiv.Perm ℕ` subgroup witnesses from Jan Pachl, *"An
embedding theorem for uniform measures on topological groups"* (`arXiv:2207.01956v4`).

## Main declarations
- `lemma_spikefleft`: uniform continuity of spike functions of left-invariant continuous
  pseudometrics on `G ⧸ H` with respect to `quotientRightUniformity G H`.
- `cosetSet_mk_eq`, `cosetSet_one_eq`, `lemma_estima`, `lemma_estima_mul`: left-coset set
  identities and the modified Hausdorff triangle inequality on `G ⧸ H`.
- `proposition_neutralequiv`, `isNeutralSubgroup_iff_quotientLeftUniformity_topology`,
  `isNeutralSubgroup_iff_continuous_hausdorff_mul_inv`,
  `isNeutralSubgroup_iff_continuous_hausdorff_subgroup_mul_inv`,
  `isNeutralSubgroup_iff_uniformContinuous_spikeFun_hausdorff`,
  `isNeutralSubgroup_iff_uniformContinuous_spikeFun_hausdorff_one`: six-way equivalence
  characterizing neutral subgroups via quotient topologies and Hausdorff pseudometrics.
- `quotientUpperUniformity`, `quotientLowerUniformity`,
  `quotientUpperUniformity_le_quotientSupUniformity`,
  `quotientInfUniformity_eq_quotientLowerUniformity`,
  `quotientRightUniformity_toTopologicalSpace_eq`, `quotientSupUniformity_toTopologicalSpace_eq`,
  `quotientUpperUniformity_toTopologicalSpace_eq`, `quotientLowerUniformity_toTopologicalSpace_eq`,
  `t2Space_quotientRightUniformity`, `t2Space_quotientUpperUniformity`,
  `t2Space_quotientLeftUniformity`, `t2Space_quotientLowerUniformity`: quotient preuniformity
  order, topology, and Hausdorffness identities (Roelcke–Dierolf [5.21, 5.28, 5.31(c)]).
- `theorem_embedquot_injective`, `theorem_embedquot_isEmbedding_positive`,
  `theorem_embedquot_range_inter`, `theorem_embedquot`, `theorem_embedquot_completion`:
  injectivity, positive-cone and completion $\mathsf{UEB}$-embeddings, and range-intersection
  identities for uniform measures and completions on $G / H$.
- `pointMass_mem_uniformMeasureSet`, `positivePointMass`, `isInducing_positivePointMass_ueb`,
  `isNeutralSubgroup_of_isEmbedding_positive_sup_to_left`,
  `isNeutralSubgroup_of_isEmbedding_uniformMeasure_sup_to_left`,
  `isNeutralSubgroup_iff_isEmbedding_positive_sup_to_left`: necessity of neutrality.
- `permStabilizerZero`, `permFixOddSubgroup`: closed neutral non-normal and closed non-neutral
  subgroups of `Equiv.Perm ℕ`.

## Source correspondence
- `main.tex` Section 1 (lines 183–232) and Section 2.2
  (lines 400–410): Diagram (3) completion strengthening (Roelcke–Dierolf [10.9]) and
  Roelcke–Dierolf [5.21, 5.28] topology and Hausdorffness identities on $G / H$.
- `main.tex` Section 5 (`\ref{sec:embquot}`, lines 949–1233):
  Lemma 5.1 (, lines 964–988), Lemma 5.2 (,
  lines 993–1023), Proposition 5.3 (, lines 1028–1117), quotient
  preuniformity comparisons (lines 1129–1133; Roelcke–Dierolf [5.31(c)]), Theorem 5.4
  (, equation , lines 1176–1222), and necessity of
  neutrality (lines 1224–1233).

## Formalization Notes
None.
-/

public section
noncomputable section
open Bornology Filter Function Set Topology
open scoped BoundedContinuousFunction NNReal Pointwise SetRel UniformConvergence Uniformity
namespace Papers.arxiv_2207_01956

private abbrev UmSpaceQ (S : Type*) (u : UniformSpace S) := @UniformMeasure S u
private abbrev PosUmSpaceQ (S : Type*) (u : UniformSpace S) := @PositiveUniformMeasure S u
private abbrev uebPosTopQ (S : Type*) (u : UniformSpace S) : TopologicalSpace (PosUmSpaceQ S u) :=
  @instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S u))
private abbrev umMapIdQ {S : Type*} {uX uY : UniformSpace S} (hle : uX ≤ uY) :=
  @UniformMeasure.map S S uX uY id (Filter.tendsto_id'.2 hle)
private abbrev posUmMapIdQ {S : Type*} {uX uY : UniformSpace S} (hle : uX ≤ uY) :=
  @positiveUniformMeasureMap S S uX uY id (Filter.tendsto_id'.2 hle)

private lemma uniformContinuous_real_iff_lt {X : Type*} {u : UniformSpace X} {f : X → ℝ} :
    @UniformContinuous X ℝ u inferInstance f ↔
      ∀ ε > 0, {p : X × X | |f p.1 - f p.2| < ε} ∈ 𝓤[u] := by
  have hbas : 𝓤[(inferInstance : UniformSpace ℝ)].HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {p : ℝ × ℝ | |p.1 - p.2| < ε}) := by
    simpa only [Real.dist_eq] using (Metric.uniformity_basis_dist (α := ℝ))
  rw [UniformContinuous, hbas.tendsto_right_iff]; rfl

/-! ### Spike functions on quotient spaces -/
section SpikeLeft

/-- For any topological group `G`, subgroup `H`, left-invariant continuous pseudometric `Δ` on
`G ⧸ H`, and `A : G ⧸ H`, `spikeFun Δ A` is uniformly continuous with respect to
`quotientRightUniformity G H`. -/
theorem lemma_spikefleft {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) {Δ : (G ⧸ H) → (G ⧸ H) → ℝ} (hΔ : IsPseudometric Δ)
    (hlinv : ∀ (g : G) (X Y : G ⧸ H), Δ (g • X) (g • Y) = Δ X Y)
    (hcont : Continuous (Function.uncurry Δ)) (A : G ⧸ H) :
    @UniformContinuous (G ⧸ H) ℝ (quotientRightUniformity G H) inferInstance (spikeFun Δ A) := by
  rcases QuotientGroup.mk_surjective A with ⟨z, rfl⟩
  let q : G → G ⧸ H := QuotientGroup.mk; let φ : G → G ⧸ H := fun x ↦ q (x⁻¹ * z)
  let Δ' : G → G → ℝ := fun x y ↦ Δ (φ x) (φ y)
  have hφ_cont : Continuous φ :=
    QuotientGroup.continuous_mk.comp (continuous_inv.mul continuous_const)
  have hΔ'_rinv : IsRightInvariantPseudometric Δ' := ⟨⟨fun x ↦ hΔ.self (φ x),
    fun x y ↦ hΔ.comm (φ x) (φ y), fun x y w ↦ hΔ.triangle (φ x) (φ y) (φ w)⟩, fun x y g ↦ by
      have hmul : ∀ u : G, φ (u * g) = g⁻¹ • φ u := fun u ↦ by
        change q ((u * g)⁻¹ * z) = q (g⁻¹ * (u⁻¹ * z)); rw [mul_inv_rev, mul_assoc]
      change Δ (φ (x * g)) (φ (y * g)) = Δ (φ x) (φ y); rw [hmul x, hmul y, hlinv]⟩
  have hΔ'_unif := hΔ'_rinv.mem_uniformPseudometrics_right (hcont.comp (hφ_cont.prodMap hφ_cont))
  have hcomp_uc : @UniformContinuous G ℝ (rightUniformity G) inferInstance
      (spikeFun Δ (q z) ∘ q) := by
    rw [uniformContinuous_real_iff_lt]; intro ε hε
    refine Filter.mem_of_superset (hΔ'_unif.2 ε hε) fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, Function.comp_apply, spikeFun_apply] at hp ⊢
    have hshift : ∀ u : G, Δ (q u) (q z) = Δ (q 1) (φ u) := fun u ↦ by
      rw [← hlinv u⁻¹ (q u) (q z), show u⁻¹ • q u = q 1 by change q (u⁻¹ * u) = q 1; simp]; rfl
    rw [hshift p.1, hshift p.2]
    exact lt_of_le_of_lt (hΔ.abs_sub_le_right (φ p.1) (φ p.2) (q 1)) hp
  exact @uniformContinuous_map' G ℝ (G ⧸ H) q (spikeFun Δ (q z)) (rightUniformity G)
    inferInstance hcomp_uc

end SpikeLeft

/-! ### Modified Hausdorff triangle inequality on cosets -/
section Estima

/-- Pointwise set description of the left coset fiber `cosetSet (z : G ⧸ H) = {z} * H`. -/
theorem cosetSet_mk_eq {G : Type*} [Group G] (H : Subgroup G) (z : G) :
    cosetSet (z : G ⧸ H) = ({z} : Set G) * (H : Set G) := by
  ext w; change (w : G ⧸ H) = (z : G ⧸ H) ↔ w ∈ ({z} : Set G) * (H : Set G)
  refine ⟨fun hw ↦ ⟨z, Set.mem_singleton z, z⁻¹ * w, QuotientGroup.eq.mp hw.symm,
    mul_inv_cancel_left z w⟩, ?_⟩
  rintro ⟨u, hu, h, hh, rfl⟩; rw [Set.mem_singleton_iff] at hu; subst u
  exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hh)

/-- The identity coset fiber `cosetSet ((1 : G) : G ⧸ H)` is `(H : Set G)`. -/
@[simp]
theorem cosetSet_one_eq {G : Type*} [Group G] (H : Subgroup G) :
    cosetSet ((1 : G) : G ⧸ H) = (H : Set G) := by rw [cosetSet_mk_eq, singleton_one, one_mul]

private lemma mem_singleton_mul_subgroup_mul_singleton_iff {G : Type*} [Group G]
    (H : Subgroup G) (z w g : G) :
    g ∈ ({z} : Set G) * (H : Set G) * {w} ↔ ∃ s ∈ H, z * s * w = g := by
  refine ⟨?_, (by
    rintro ⟨s, hs, rfl⟩
    exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_singleton z) hs) (Set.mem_singleton w))⟩
  rintro ⟨_, ⟨z', hz', s, hs, rfl⟩, w', hw', rfl⟩
  rw [Set.mem_singleton_iff] at hz' hw'; subst z' w'; exact ⟨s, hs, rfl⟩

private lemma singleton_mul_subgroup_mul_singleton_nonempty {G : Type*} [Group G]
    (H : Subgroup G) (z w : G) : (({z} : Set G) * (H : Set G) * {w}).Nonempty :=
  ⟨z * 1 * w, (mem_singleton_mul_subgroup_mul_singleton_iff H z w _).mpr ⟨1, H.one_mem, rfl⟩⟩

private lemma setDist_singleton_right_le_hausdorff {S : Type*} {Δ : S → S → ℝ}
    (hbd : IsBoundedPseudometric Δ) {A B : Set S} (hA : A.Nonempty) {b : S} (hb : b ∈ B) :
    setPseudometricDist Δ A {b} ≤ hausdorffPseudometric Δ A B := by
  rcases hbd.exists_nonneg_bound with ⟨M, _, hM⟩
  refine le_max_of_le_right (le_csSup ⟨M, ?_⟩ ⟨b, hb, rfl⟩)
  rintro r ⟨b', _, rfl⟩; rw [setPseudometricDist_comm hbd.1 A {b'}]
  exact pointSetPseudometricDist_le_of_bdd hbd.1 hM b' hA

private lemma estima_sub_le {G : Type*} [Group G] (H : Subgroup G) {Δ : G → G → ℝ}
    (hbd : IsBoundedPseudometric Δ) (hrinv : IsRightInvariantPseudometric Δ) (x y z : G) :
    setPseudometricDist Δ (cosetSet (z : G ⧸ H)) (cosetSet (x : G ⧸ H)) -
        setPseudometricDist Δ (cosetSet (z : G ⧸ H)) (cosetSet (y : G ⧸ H)) ≤
      hausdorffPseudometric Δ
        (({z} : Set G) * (H : Set G) * {x⁻¹}) (({z} : Set G) * (H : Set G) * {y⁻¹}) := by
  let Ax : Set G := ({z} : Set G) * (H : Set G) * {x⁻¹}
  let Ay : Set G := ({z} : Set G) * (H : Set G) * {y⁻¹}
  let dx : ℝ := setPseudometricDist Δ (cosetSet (z : G ⧸ H)) (cosetSet (x : G ⧸ H))
  suffices h : dx - hausdorffPseudometric Δ Ax Ay ≤
      setPseudometricDist Δ (cosetSet (z : G ⧸ H)) (cosetSet (y : G ⧸ H)) by linarith
  refine le_csInf ⟨Δ z y, z, (rfl : z ∈ cosetSet (z : G ⧸ H)),
    y, (rfl : y ∈ cosetSet (y : G ⧸ H)), rfl⟩ ?_
  rintro r ⟨a, ha, b, hb, rfl⟩; let t : G := (z⁻¹ * a) * (y⁻¹ * b)⁻¹
  have htH : t ∈ H := H.mul_mem (QuotientGroup.eq.mp (show (z : G ⧸ H) = a from ha.symm))
    (H.inv_mem (QuotientGroup.eq.mp (show (y : G ⧸ H) = b from hb.symm)))
  have hΔab : Δ (z * t * y⁻¹) 1 = Δ a b := by
    rw [show z * t * y⁻¹ = a * b⁻¹ by simp [t, mul_assoc]]; simpa using hrinv.2 a b b⁻¹
  have hle_haus := setDist_singleton_right_le_hausdorff hbd
    (singleton_mul_subgroup_mul_singleton_nonempty H z x⁻¹)
    ((mem_singleton_mul_subgroup_mul_singleton_iff H z y⁻¹ _).mpr ⟨t, htH, rfl⟩)
  rcases singleton_mul_subgroup_mul_singleton_nonempty H z x⁻¹ with ⟨w₀, hw₀⟩
  have hdx_sub : dx - Δ a b ≤ setPseudometricDist Δ Ax {z * t * y⁻¹} := by
    refine le_csInf ⟨Δ w₀ (z * t * y⁻¹), w₀, hw₀, z * t * y⁻¹, Set.mem_singleton _, rfl⟩ ?_
    rintro r' ⟨w, hw, v, hv, rfl⟩; rw [Set.mem_singleton_iff] at hv; subst v
    rcases (mem_singleton_mul_subgroup_mul_singleton_iff H z x⁻¹ w).mp hw with ⟨s, hs, rfl⟩
    have hdx_le : dx ≤ Δ (z * s) x := setPseudometricDist_le hbd.1
      (QuotientGroup.eq.mpr (by simpa using H.inv_mem hs)) (rfl : x ∈ cosetSet (x : G ⧸ H))
    have hrinv_x : Δ (z * s * x⁻¹) 1 = Δ (z * s) x := by simpa using hrinv.2 (z * s) x x⁻¹
    linarith [hbd.1.triangle (z * s * x⁻¹) (z * t * y⁻¹) 1]
  linarith

/-- For a bounded right-invariant pseudometric `Δ` on a group `G`, subgroup `H : Subgroup G`,
and `x y z : G`, the Hausdorff distances between left cosets satisfy
`|\widetilde{\Delta}(zH, xH) - \widetilde{\Delta}(zH, yH)| \le
 \widetilde{\Delta}(zHx^{-1}, zHy^{-1})`. -/
theorem lemma_estima {G : Type*} [Group G] (H : Subgroup G) {Δ : G → G → ℝ}
    (hbd : IsBoundedPseudometric Δ) (hrinv : IsRightInvariantPseudometric Δ) (x y z : G) :
    |hausdorffPseudometric Δ (cosetSet (z : G ⧸ H)) (cosetSet (x : G ⧸ H)) -
        hausdorffPseudometric Δ (cosetSet (z : G ⧸ H)) (cosetSet (y : G ⧸ H))| ≤
      hausdorffPseudometric Δ
        (({z} : Set G) * (H : Set G) * {x⁻¹}) (({z} : Set G) * (H : Set G) * {y⁻¹}) := by
  rw [hausdorffPseudometric_coset_eq_setDist hrinv, hausdorffPseudometric_coset_eq_setDist hrinv]
  refine abs_sub_le_iff.mpr ⟨estima_sub_le H hbd hrinv x y z, ?_⟩
  rw [hausdorffPseudometric_comm hbd.1]; exact estima_sub_le H hbd hrinv y x z

/-- Pointwise set-product formulation of `lemma_estima` for a bounded right-invariant
pseudometric `Δ` on a group `G` and subgroup `H : Subgroup G`. -/
theorem lemma_estima_mul {G : Type*} [Group G] (H : Subgroup G) {Δ : G → G → ℝ}
    (hbd : IsBoundedPseudometric Δ) (hrinv : IsRightInvariantPseudometric Δ) (x y z : G) :
    |hausdorffPseudometric Δ (({z} : Set G) * (H : Set G)) (({x} : Set G) * (H : Set G)) -
        hausdorffPseudometric Δ (({z} : Set G) * (H : Set G)) (({y} : Set G) * (H : Set G))| ≤
      hausdorffPseudometric Δ
        (({z} : Set G) * (H : Set G) * {x⁻¹}) (({z} : Set G) * (H : Set G) * {y⁻¹}) := by
  have h := lemma_estima H hbd hrinv x y z
  rwa [cosetSet_mk_eq, cosetSet_mk_eq, cosetSet_mk_eq] at h

end Estima

/-! ### Pseudometric characterizations of neutral subgroups -/
section NeutralEquiv

private lemma setPseudometricDist_mul_singleton_right {G : Type*} [Group G] {Δ : G → G → ℝ}
    (hrinv : IsRightInvariantPseudometric Δ) (A B : Set G) (c : G) :
    setPseudometricDist Δ (A * {c}) (B * {c}) = setPseudometricDist Δ A B := by
  refine congr_arg sInf (Set.ext fun r ↦ ⟨?_, fun ⟨a, ha, b, hb, hr⟩ ↦
    ⟨a * c, Set.mul_mem_mul ha (Set.mem_singleton c),
      b * c, Set.mul_mem_mul hb (Set.mem_singleton c), (hrinv.2 a b c).trans hr⟩⟩)
  rintro ⟨_, ⟨a, ha, c₁, hc₁, rfl⟩, _, ⟨b, hb, c₂, hc₂, rfl⟩, hr⟩
  rw [Set.mem_singleton_iff] at hc₁ hc₂; subst c₁ c₂
  exact ⟨a, ha, b, hb, (hrinv.2 a b c).symm.trans hr⟩

private lemma hausdorffPseudometric_mul_singleton_right {G : Type*} [Group G] {Δ : G → G → ℝ}
    (hrinv : IsRightInvariantPseudometric Δ) (A B : Set G) (c : G) :
    hausdorffPseudometric Δ (A * {c}) (B * {c}) = hausdorffPseudometric Δ A B := by
  have h1 : {r : ℝ | ∃ u ∈ A * {c}, pointSetPseudometricDist Δ u (B * {c}) = r} =
      {r : ℝ | ∃ a ∈ A, pointSetPseudometricDist Δ a B = r} := by
    ext r; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, c', hc, rfl⟩, rfl⟩; rw [Set.mem_singleton_iff] at hc; subst c'
      refine ⟨a, ha, ?_⟩; change setPseudometricDist Δ {a} B = setPseudometricDist Δ {a * c} _
      rw [show ({a * c} : Set G) = {a} * {c} by ext; simp]
      exact (setPseudometricDist_mul_singleton_right hrinv {a} B c).symm
    · rintro ⟨a, ha, rfl⟩; refine ⟨a * c, Set.mul_mem_mul ha (Set.mem_singleton c), ?_⟩
      change setPseudometricDist Δ {a * c} (B * {c}) = setPseudometricDist Δ {a} B
      rw [show ({a * c} : Set G) = {a} * {c} by ext; simp]
      exact setPseudometricDist_mul_singleton_right hrinv {a} B c
  have h2 : {r : ℝ | ∃ v ∈ B * {c}, setPseudometricDist Δ (A * {c}) {v} = r} =
      {r : ℝ | ∃ b ∈ B, setPseudometricDist Δ A {b} = r} := by
    ext r; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨b, hb, c', hc, rfl⟩, rfl⟩; rw [Set.mem_singleton_iff] at hc; subst c'
      refine ⟨b, hb, ?_⟩; rw [show ({b * c} : Set G) = {b} * {c} by ext; simp]
      exact (setPseudometricDist_mul_singleton_right hrinv A {b} c).symm
    · rintro ⟨b, hb, rfl⟩; refine ⟨b * c, Set.mul_mem_mul hb (Set.mem_singleton c), ?_⟩
      rw [show ({b * c} : Set G) = {b} * {c} by ext; simp]
      exact setPseudometricDist_mul_singleton_right hrinv A {b} c
  change max (sSup {r : ℝ | ∃ u ∈ A * {c}, pointSetPseudometricDist Δ u (B * {c}) = r})
      (sSup {r : ℝ | ∃ v ∈ B * {c}, setPseudometricDist Δ (A * {c}) {v} = r}) =
    max (sSup {r : ℝ | ∃ a ∈ A, pointSetPseudometricDist Δ a B = r})
      (sSup {r : ℝ | ∃ b ∈ B, setPseudometricDist Δ A {b} = r})
  rw [h1, h2]

private lemma isLeftInvariantPseudometric_hausdorff_mul_inv {G : Type*} [Group G]
    (H : Subgroup G) {Δ : G → G → ℝ} (hbd : IsBoundedPseudometric Δ)
    (hrinv : IsRightInvariantPseudometric Δ) (z : G) :
    IsLeftInvariantPseudometric (fun x y : G ↦ hausdorffPseudometric Δ
      (({z} : Set G) * (H : Set G) * {x⁻¹}) (({z} : Set G) * (H : Set G) * {y⁻¹})) := by
  let S : G → Set G := fun x ↦ ({z} : Set G) * (H : Set G) * {x⁻¹}
  have hSne : ∀ x, (S x).Nonempty := fun x ↦
    singleton_mul_subgroup_mul_singleton_nonempty H z x⁻¹
  refine ⟨⟨fun x ↦ hausdorffPseudometric_self hbd.1 (hSne x),
    fun x y ↦ hausdorffPseudometric_comm hbd.1 (S x) (S y),
    fun x y w ↦ hausdorffPseudometric_triangle hbd (hSne x) (hSne y) (hSne w)⟩, fun x y g ↦ ?_⟩
  have hmul : ∀ u : G, S (g * u) = S u * {g⁻¹} := fun u ↦ by
    dsimp only [S]; rw [mul_inv_rev, mul_assoc (({z} : Set G) * (H : Set G)) {u⁻¹} {g⁻¹}]
    congr 1; ext t; simp
  change hausdorffPseudometric Δ (S (g * x)) (S (g * y)) = hausdorffPseudometric Δ (S x) (S y)
  rw [hmul x, hmul y]; exact hausdorffPseudometric_mul_singleton_right hrinv (S x) (S y) g⁻¹

private lemma exists_leftInvariant_nhds_one_of_mem_uniformity_quotientLeft {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    {E : Set ((G ⧸ H) × (G ⧸ H))} (hE : E ∈ 𝓤[quotientLeftUniformity G H]) :
    ∃ V ∈ 𝓝 (1 : G), ∀ h ∈ H, ∀ v ∈ V, (((1 : G) : G ⧸ H), ((h * v : G) : G ⧸ H)) ∈ E := by
  let P₀ : Set ((G ⧸ H) → (G ⧸ H) → ℝ) := {Δ | IsPseudometric Δ ∧
    (∀ (g : G) (A B : G ⧸ H), Δ (g • A) (g • B) = Δ A B) ∧ Continuous (Function.uncurry Δ)}
  have hP₀_ne : P₀.Nonempty := ⟨fun _ _ ↦ 0, ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num⟩,
    fun _ _ _ ↦ rfl, continuous_const⟩
  have hE' : E ∈ 𝓤[inducedUniformSpace P₀ (fun _ h ↦ h.1)] := by
    rwa [← quotientLeftUniformity_eq_induced G H]
  rcases mem_uniformity_inducedUniformSpace hP₀_ne hE' with ⟨F, hFP, _, δ, hδ, hsub⟩
  let E₁ : Set ((G ⧸ H) × (G ⧸ H)) := ⋂ d ∈ F, {p | d p.1 p.2 < δ}
  have hE₁_mem : E₁ ∈ 𝓤[quotientLeftUniformity G H] := by
    rw [quotientLeftUniformity_eq_induced G H]
    exact (Filter.biInter_finset_mem F).mpr fun d hd ↦
      (subset_uniformPseudometrics_inducedUniformSpace (hFP hd)).2 δ hδ
  have hE₁_sub : E₁ ⊆ E := fun p hp ↦ hsub <| by
    simp only [Set.mem_ofPred_eq, finsetSupPseudometric_def]
    exact Real.lt_toNNReal_iff_coe_lt.mp ((Finset.sup_lt_iff (Real.toNNReal_pos.mpr hδ)).mpr
      fun d hd ↦ (Real.toNNReal_lt_toNNReal_iff hδ).mpr (Set.mem_iInter₂.mp hp d hd))
  let _ : UniformSpace G := leftUniformity G; let q : G → G ⧸ H := QuotientGroup.mk
  have hpre : Prod.map q q ⁻¹' E₁ ∈ 𝓤[leftUniformity G] := uniformContinuous_map hE₁_mem
  rw [uniformity_eq_comap_nhds_one_left, Filter.mem_comap] at hpre
  rcases hpre with ⟨W, hW, hWsub⟩
  refine ⟨W, hW, fun h hh v hv ↦ hE₁_sub (Set.mem_iInter₂.mpr fun d hd ↦ ?_)⟩
  have hvE₁ : (q 1, q v) ∈ E₁ :=
    hWsub (show ((1 : G), v) ∈ (fun r : G × G ↦ r.1⁻¹ * r.2) ⁻¹' W by simpa using hv)
  have hsmul1 : h • q 1 = q 1 := by
    change q (h * 1) = q 1; rw [mul_one]; exact QuotientGroup.eq.mpr (by simpa using hh)
  have hlinv := (hFP hd).2.1 h (q 1) (q v)
  rw [hsmul1] at hlinv; change d (q 1) (h • q v) < δ; rw [hlinv]
  exact Set.mem_iInter₂.mp hvE₁ d hd

private lemma neutral_of_quotientLeftUniformity_topology {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    (htop : (quotientLeftUniformity G H).toTopologicalSpace = instTopologicalSpaceQuotient) :
    IsNeutralSubgroup G H := by
  intro U hU; rcases mem_nhds_iff.mp hU with ⟨U₀, hU₀_sub, hU₀_open, h1U₀⟩
  let q : G → G ⧸ H := QuotientGroup.mk
  have hO_open : @IsOpen (G ⧸ H) (quotientLeftUniformity G H).toTopologicalSpace (q '' U₀) := by
    rw [htop]; exact QuotientGroup.isOpenMap_coe U₀ hU₀_open
  have hO_nhds := @IsOpen.mem_nhds (G ⧸ H) (quotientLeftUniformity G H).toTopologicalSpace (q 1)
    (q '' U₀) hO_open ⟨1, h1U₀, rfl⟩
  rw [@nhds_eq_comap_uniformity (G ⧸ H) (quotientLeftUniformity G H), Filter.mem_comap] at hO_nhds
  rcases hO_nhds with ⟨E, hE, hEO⟩
  rcases exists_leftInvariant_nhds_one_of_mem_uniformity_quotientLeft H hE with ⟨V, hV, hHV⟩
  refine ⟨V, hV, ?_⟩; rintro _ ⟨h, hh, v, hv, rfl⟩
  rcases hEO (hHV h hh v hv) with ⟨u, hu, hu_eq⟩
  exact ⟨u, hU₀_sub hu, u⁻¹ * (h * v), QuotientGroup.eq.mp hu_eq, mul_inv_cancel_left u (h * v)⟩

private lemma continuous_hausdorff_mul_inv_of_neutral {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    (hneut : IsNeutralSubgroup G H) {Δ : G → G → ℝ} (hbd : IsBoundedPseudometric Δ)
    (hrinv : IsRightInvariantPseudometric Δ) (hcont : Continuous (Function.uncurry Δ)) (z : G) :
    Continuous (Function.uncurry fun x y : G ↦ hausdorffPseudometric Δ
      (({z} : Set G) * (H : Set G) * {x⁻¹}) (({z} : Set G) * (H : Set G) * {y⁻¹})) := by
  let Cz : Set G := ({z} : Set G) * (H : Set G)
  have hCz_mul_H : ∀ h ∈ H, Cz * {h} = Cz := fun h hh ↦ by
    ext w; refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨_, ⟨z', hz', s, hs, rfl⟩, h', hh', rfl⟩
      rw [Set.mem_singleton_iff] at hz' hh'; subst z' h'
      dsimp only; rw [mul_assoc]; exact Set.mul_mem_mul (Set.mem_singleton z) (H.mul_mem hs hh)
    · rcases hw with ⟨z', hz', s, hs, rfl⟩; rw [Set.mem_singleton_iff] at hz'; subst z'
      refine ⟨z * (s * h⁻¹), Set.mul_mem_mul (Set.mem_singleton z) (H.mul_mem hs (H.inv_mem hh)),
        h, Set.mem_singleton h, by dsimp only; simp [mul_assoc]⟩
  let Δ' : G → G → ℝ := fun x y ↦ hausdorffPseudometric Δ (Cz * {x⁻¹}) (Cz * {y⁻¹})
  have hlinv : IsLeftInvariantPseudometric Δ' :=
    isLeftInvariantPseudometric_hausdorff_mul_inv H hbd hrinv z
  have hΔ'_unif : Δ' ∈ uniformPseudometrics (leftUniformity G) := by
    refine ⟨hlinv.1, fun ε hε ↦ ?_⟩
    let U : Set G := {y : G | setPseudometricDist Δ Cz {z * y} < ε / 2}
    have hU_nhds : U ∈ 𝓝 (1 : G) := by
      have hopen : IsOpen {y : G | Δ z (z * y) < ε / 2} :=
        isOpen_lt (hcont.comp (continuous_const.prodMk (continuous_const.mul continuous_id)))
          continuous_const
      have hzCz : z ∈ Cz := ⟨z, Set.mem_singleton z, 1, H.one_mem, mul_one z⟩
      refine Filter.mem_of_superset (hopen.mem_nhds (by simp [hbd.1.self z, half_pos hε]))
        fun y hy ↦ lt_of_le_of_lt (setPseudometricDist_le hbd.1 hzCz (Set.mem_singleton _)) hy
    have hUH_sub : U * (H : Set G) ⊆ U := by
      rintro _ ⟨u, hu, h, hh, rfl⟩; simp only [U, Set.mem_ofPred_eq] at hu ⊢
      have heq : setPseudometricDist Δ Cz {z * (u * h)} = setPseudometricDist Δ Cz {z * u} := by
        rw [← setPseudometricDist_mul_singleton_right hrinv Cz {z * u} h, hCz_mul_H h hh]
        congr 1; ext w; simp [mul_assoc]
      rwa [heq]
    rcases hneut U hU_nhds with ⟨V, hV_nhds, hHV⟩
    have hHV' : (H : Set G) * V ⊆ U := hHV.trans hUH_sub
    rw [uniformity_eq_comap_nhds_one_left, Filter.mem_comap]
    refine ⟨V ∩ V⁻¹, Filter.inter_mem hV_nhds (inv_mem_nhds_one G hV_nhds), fun p hp ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp ⊢
    let x : G := p.1⁻¹ * p.2
    have hΔ'_eq : Δ' p.1 p.2 = Δ' x 1 := by
      rw [show Δ' p.1 p.2 = Δ' 1 x by simpa [x] using (hlinv.2 p.1 p.2 p.1⁻¹).symm,
        hlinv.1.comm 1 x]
    rw [hΔ'_eq]; change hausdorffPseudometric Δ (Cz * {x⁻¹}) (Cz * {(1 : G)⁻¹}) < ε
    rw [show Cz * {(1 : G)⁻¹} = Cz by simp]
    refine lt_of_le_of_lt (max_le (csSup_le ⟨_, z * 1 * x⁻¹,
        (mem_singleton_mul_subgroup_mul_singleton_iff H z x⁻¹ _).mpr ⟨1, H.one_mem, rfl⟩, rfl⟩ ?_)
      (csSup_le ⟨_, z * 1, Set.mul_mem_mul (Set.mem_singleton z) H.one_mem, rfl⟩ ?_))
      (half_lt_self hε)
    · rintro r ⟨a, ha, rfl⟩
      rcases (mem_singleton_mul_subgroup_mul_singleton_iff H z x⁻¹ a).mp ha with ⟨t, ht, rfl⟩
      change setPseudometricDist Δ {z * t * x⁻¹} Cz ≤ ε / 2
      rw [setPseudometricDist_comm hbd.1 {z * t * x⁻¹} Cz, mul_assoc z t x⁻¹]
      exact le_of_lt (hHV' (Set.mul_mem_mul ht (Set.mem_inv.mp hp.2)))
    · rintro r ⟨_, ⟨z', hz', t, ht, rfl⟩, rfl⟩; rw [Set.mem_singleton_iff] at hz'; subst z'
      have hmul_x : setPseudometricDist Δ (Cz * {x⁻¹}) {z * t} =
          setPseudometricDist Δ Cz {z * (t * x)} := by
        rw [← setPseudometricDist_mul_singleton_right hrinv (Cz * {x⁻¹}) {z * t} x,
          mul_assoc Cz {x⁻¹} {x}, show ({x⁻¹} : Set G) * {x} = {(1 : G)} by ext; simp,
          singleton_one, mul_one,
          show ({z * t} : Set G) * {x} = {z * (t * x)} by ext; simp [mul_assoc]]
      dsimp only; rw [hmul_x]; exact le_of_lt (hHV' (Set.mul_mem_mul ht hp.1))
  exact @UniformContinuous.continuous (G × G) ℝ
    (@instUniformSpaceProd G G (leftUniformity G) (leftUniformity G)) inferInstance _
    (mem_uniformPseudometrics_iff.mp hΔ'_unif).2

private lemma uniformContinuous_spikeFun_hausdorff_of_continuous {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) {Δ : G → G → ℝ}
    (hbd : IsBoundedPseudometric Δ) (hrinv : IsRightInvariantPseudometric Δ) (z : G)
    (hcont' : Continuous (Function.uncurry fun x y : G ↦ hausdorffPseudometric Δ
      (({z} : Set G) * (H : Set G) * {x⁻¹}) (({z} : Set G) * (H : Set G) * {y⁻¹}))) :
    @UniformContinuous (G ⧸ H) ℝ (quotientLeftUniformity G H) inferInstance
      (spikeFun (fun X Y : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet X) (cosetSet Y))
        (z : G ⧸ H)) := by
  have hΔ'_unif := (isLeftInvariantPseudometric_hausdorff_mul_inv H hbd hrinv z)
    |>.mem_uniformPseudometrics_left hcont'
  let q : G → G ⧸ H := QuotientGroup.mk
  let f := spikeFun (fun X Y : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet X) (cosetSet Y)) (q z)
  have hcomp_uc : @UniformContinuous G ℝ (leftUniformity G) inferInstance (f ∘ q) := by
    rw [uniformContinuous_real_iff_lt]; intro ε hε
    refine Filter.mem_of_superset (hΔ'_unif.2 ε hε) fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, Function.comp_apply, f, spikeFun_apply] at hp ⊢
    rw [hausdorffPseudometric_comm hbd.1 (cosetSet (q p.1)) (cosetSet (q z)),
      hausdorffPseudometric_comm hbd.1 (cosetSet (q p.2)) (cosetSet (q z))]
    exact lt_of_le_of_lt (lemma_estima H hbd hrinv p.1 p.2 z) hp
  exact @uniformContinuous_map' G ℝ (G ⧸ H) q f (leftUniformity G) inferInstance hcomp_uc

private lemma neutral_of_uniformContinuous_spikeFun_hausdorff_one {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    (hvi : ∀ (Δ : G → G → ℝ),
      IsBoundedPseudometric Δ → IsRightInvariantPseudometric Δ → Continuous (Function.uncurry Δ) →
        @UniformContinuous (G ⧸ H) ℝ (quotientLeftUniformity G H) inferInstance
          (spikeFun (fun X Y : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet X) (cosetSet Y))
            ((1 : G) : G ⧸ H))) :
    IsNeutralSubgroup G H := by
  intro U hU
  rcases exists_bounded_rightInvariant_continuous_pseudometric_of_nhds_one hU with
    ⟨Δ, hbd, hrinv, hcont, _, hsub⟩
  let eH : G ⧸ H := ((1 : G) : G ⧸ H)
  let φ := spikeFun (fun X Y : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet X) (cosetSet Y)) eH
  have hE : {p : (G ⧸ H) × (G ⧸ H) | |φ p.1 - φ p.2| < 1 / 2} ∈ 𝓤[quotientLeftUniformity G H] :=
    uniformContinuous_real_iff_lt.mp (hvi Δ hbd hrinv hcont) (1 / 2) (by norm_num)
  rcases exists_leftInvariant_nhds_one_of_mem_uniformity_quotientLeft H hE with ⟨V, hV, hHV⟩
  refine ⟨V, hV, ?_⟩; rintro _ ⟨h, hh, v, hv, rfl⟩
  have hφ_lt : |φ eH - φ ((h * v : G) : G ⧸ H)| < 1 / 2 := hHV h hh v hv
  have hφ1 : φ eH = 0 := by
    simp only [φ, spikeFun_apply]; exact hausdorffPseudometric_self hbd.1 (cosetSet_nonempty _)
  have hφx : φ ((h * v : G) : G ⧸ H) =
      setPseudometricDist Δ (cosetSet eH) (cosetSet ((h * v : G) : G ⧸ H)) := by
    simp only [φ, spikeFun_apply]
    rw [hausdorffPseudometric_comm hbd.1, hausdorffPseudometric_coset_eq_setDist hrinv]
  rw [hφ1, hφx, zero_sub, abs_neg, abs_of_nonneg (setPseudometricDist_nonneg hbd.1 _ _)] at hφ_lt
  have hbdd : BddBelow
      {r : ℝ | ∃ a ∈ cosetSet eH, ∃ b ∈ cosetSet ((h * v : G) : G ⧸ H), Δ a b = r} :=
    ⟨0, by rintro r ⟨a, _, b, _, rfl⟩; exact hbd.1.nonneg a b⟩
  rcases (csInf_lt_iff hbdd ⟨Δ 1 (h * v), 1, (rfl : (1 : G) ∈ cosetSet eH),
      h * v, (rfl : h * v ∈ cosetSet ((h * v : G) : G ⧸ H)), rfl⟩).mp hφ_lt with
    ⟨_, ⟨a, ha, b, hb, rfl⟩, hab_lt⟩
  have haH : a ∈ H := (show a ∈ (H : Set G) by rwa [← cosetSet_one_eq H])
  refine ⟨b * a⁻¹, hsub (show (a, b) ∈ {p : G × G | Δ p.1 p.2 < 1 / 2} from hab_lt),
    a * (b⁻¹ * (h * v)), H.mul_mem haH (QuotientGroup.eq.mp hb), by dsimp only; group⟩

/-- Six-way equivalence characterizing neutral subgroups `H` of a topological group `G` via
the topology of `quotientLeftUniformity G H`, continuity of right-coset Hausdorff pseudometrics
on `G`, and left-uniform continuity of coset Hausdorff spike functions on `G ⧸ H`. -/
theorem proposition_neutralequiv (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) :
    List.TFAE
      [IsNeutralSubgroup G H,
        (quotientLeftUniformity G H).toTopologicalSpace =
          (inferInstance : TopologicalSpace (G ⧸ H)),
        ∀ (Δ : G → G → ℝ), IsBoundedPseudometric Δ → IsRightInvariantPseudometric Δ →
          Continuous (Function.uncurry Δ) → ∀ z : G, Continuous (Function.uncurry fun x y : G ↦
            hausdorffPseudometric Δ
              (({z} : Set G) * (H : Set G) * {x⁻¹}) (({z} : Set G) * (H : Set G) * {y⁻¹})),
        ∀ (Δ : G → G → ℝ), IsBoundedPseudometric Δ → IsRightInvariantPseudometric Δ →
          Continuous (Function.uncurry Δ) → Continuous (Function.uncurry fun x y : G ↦
            hausdorffPseudometric Δ ((H : Set G) * {x⁻¹}) ((H : Set G) * {y⁻¹})),
        ∀ (Δ : G → G → ℝ), IsBoundedPseudometric Δ → IsRightInvariantPseudometric Δ →
          Continuous (Function.uncurry Δ) → ∀ A : G ⧸ H,
            @UniformContinuous (G ⧸ H) ℝ (quotientLeftUniformity G H) inferInstance
              (spikeFun (fun X Y : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet X) (cosetSet Y)) A),
        ∀ (Δ : G → G → ℝ), IsBoundedPseudometric Δ → IsRightInvariantPseudometric Δ →
          Continuous (Function.uncurry Δ) →
            @UniformContinuous (G ⧸ H) ℝ (quotientLeftUniformity G H) inferInstance
              (spikeFun (fun X Y : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet X) (cosetSet Y))
                ((1 : G) : G ⧸ H))] := by
  tfae_have 1 → 2 := fun h ↦ quotientLeftUniformity_toTopologicalSpace_eq G H h
  tfae_have 2 → 1 := fun h ↦ neutral_of_quotientLeftUniformity_topology H h
  tfae_have 1 → 3 := fun h Δ hbd hrinv hcont z ↦
    continuous_hausdorff_mul_inv_of_neutral H h hbd hrinv hcont z
  tfae_have 3 → 4 := fun h Δ hbd hrinv hcont ↦ by
    simpa only [singleton_one, one_mul] using h Δ hbd hrinv hcont 1
  tfae_have 3 → 5 := fun h Δ hbd hrinv hcont A ↦ by
    rcases QuotientGroup.mk_surjective A with ⟨z, rfl⟩
    exact uniformContinuous_spikeFun_hausdorff_of_continuous H hbd hrinv z (h Δ hbd hrinv hcont z)
  tfae_have 5 → 6 := fun h Δ hbd hrinv hcont ↦ h Δ hbd hrinv hcont ((1 : G) : G ⧸ H)
  tfae_have 4 → 6 := fun h Δ hbd hrinv hcont ↦
    uniformContinuous_spikeFun_hausdorff_of_continuous H hbd hrinv 1
      (by simpa only [singleton_one, one_mul] using h Δ hbd hrinv hcont)
  tfae_have 6 → 1 := fun h ↦ neutral_of_uniformContinuous_spikeFun_hausdorff_one H h
  tfae_finish

/-- A subgroup `H` of a topological group `G` is neutral if and only if the topology of
`quotientLeftUniformity G H` coincides with the quotient topology on `G ⧸ H`. -/
theorem isNeutralSubgroup_iff_quotientLeftUniformity_topology (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    IsNeutralSubgroup G H ↔ (quotientLeftUniformity G H).toTopologicalSpace =
      (inferInstance : TopologicalSpace (G ⧸ H)) := (proposition_neutralequiv G H).out 1 2

/-- `H` is neutral iff for every bounded right-invariant continuous pseudometric `Δ` on `G` and
`z : G`, `(x, y) ↦ \widetilde{\Delta}(zHx^{-1}, zHy^{-1})` is continuous on `G × G`. -/
theorem isNeutralSubgroup_iff_continuous_hausdorff_mul_inv (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    IsNeutralSubgroup G H ↔
      ∀ (Δ : G → G → ℝ), IsBoundedPseudometric Δ → IsRightInvariantPseudometric Δ →
        Continuous (Function.uncurry Δ) → ∀ z : G, Continuous (Function.uncurry fun x y : G ↦
          hausdorffPseudometric Δ
            (({z} : Set G) * (H : Set G) * {x⁻¹}) (({z} : Set G) * (H : Set G) * {y⁻¹})) :=
  (proposition_neutralequiv G H).out 1 3

/-- `H` is neutral iff for every bounded right-invariant continuous pseudometric `Δ` on `G`,
`(x, y) ↦ \widetilde{\Delta}(Hx^{-1}, Hy^{-1})` is continuous on `G × G`. -/
theorem isNeutralSubgroup_iff_continuous_hausdorff_subgroup_mul_inv (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    IsNeutralSubgroup G H ↔
      ∀ (Δ : G → G → ℝ), IsBoundedPseudometric Δ → IsRightInvariantPseudometric Δ →
        Continuous (Function.uncurry Δ) → Continuous (Function.uncurry fun x y : G ↦
          hausdorffPseudometric Δ ((H : Set G) * {x⁻¹}) ((H : Set G) * {y⁻¹})) :=
  (proposition_neutralequiv G H).out 1 4

/-- `H` is neutral iff for every bounded right-invariant continuous pseudometric `Δ` on `G` and
`A : G ⧸ H`, the coset Hausdorff spike function at `A` is uniformly continuous on `Q_L`. -/
theorem isNeutralSubgroup_iff_uniformContinuous_spikeFun_hausdorff (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    IsNeutralSubgroup G H ↔
      ∀ (Δ : G → G → ℝ), IsBoundedPseudometric Δ → IsRightInvariantPseudometric Δ →
        Continuous (Function.uncurry Δ) → ∀ A : G ⧸ H,
          @UniformContinuous (G ⧸ H) ℝ (quotientLeftUniformity G H) inferInstance
            (spikeFun (fun X Y : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet X) (cosetSet Y)) A) :=
  (proposition_neutralequiv G H).out 1 5

/-- `H` is neutral iff for every bounded right-invariant continuous pseudometric `Δ` on `G`,
the coset Hausdorff spike function at `((1 : G) : G ⧸ H)` is uniformly continuous on `Q_L`. -/
theorem isNeutralSubgroup_iff_uniformContinuous_spikeFun_hausdorff_one (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    IsNeutralSubgroup G H ↔
      ∀ (Δ : G → G → ℝ), IsBoundedPseudometric Δ → IsRightInvariantPseudometric Δ →
        Continuous (Function.uncurry Δ) →
          @UniformContinuous (G ⧸ H) ℝ (quotientLeftUniformity G H) inferInstance
            (spikeFun (fun X Y : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet X) (cosetSet Y))
              ((1 : G) : G ⧸ H)) :=
  (proposition_neutralequiv G H).out 1 6

end NeutralEquiv

/-! ### Quotient preuniformity order and topology identities -/
section QuotientPreuniformityRemarks

/-- Quotient upper preuniformity $\mathsf{u_\vee} G / H$ on `G ⧸ H`. -/
@[instance_reducible]
def quotientUpperUniformity (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : UniformSpace (G ⧸ H) :=
  UniformSpace.map (QuotientGroup.mk : G → G ⧸ H) (upperUniformity G)

/-- Definitional characterization of `quotientUpperUniformity`. -/
theorem quotientUpperUniformity_def (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) :
    quotientUpperUniformity G H =
      UniformSpace.map (QuotientGroup.mk : G → G ⧸ H) (upperUniformity G) := by rfl

/-- Quotient lower preuniformity $\mathsf{u_\wedge} G / H$ on `G ⧸ H`. -/
@[instance_reducible]
def quotientLowerUniformity (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : UniformSpace (G ⧸ H) :=
  UniformSpace.map (QuotientGroup.mk : G → G ⧸ H) (lowerUniformity G)

/-- Definitional characterization of `quotientLowerUniformity`. -/
theorem quotientLowerUniformity_def (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) :
    quotientLowerUniformity G H =
      UniformSpace.map (QuotientGroup.mk : G → G ⧸ H) (lowerUniformity G) := by rfl

/-- The quotient upper preuniformity $\mathsf{u_\vee} G / H$ is finer than
$Q_\vee = (\mathsf{u_L} G / H) \vee (\mathsf{u_R} G / H)$. -/
theorem quotientUpperUniformity_le_quotientSupUniformity (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    quotientUpperUniformity G H ≤ quotientSupUniformity G H :=
  le_inf (UniformSpace.map_monotone (inf_le_left : upperUniformity G ≤ leftUniformity G))
    (UniformSpace.map_monotone (inf_le_right : upperUniformity G ≤ rightUniformity G))

/-- The infimum $Q_\wedge = (\mathsf{u_L} G / H) \wedge (\mathsf{u_R} G / H)$ coincides with the
quotient lower preuniformity $\mathsf{u_\wedge} G / H$. -/
theorem quotientInfUniformity_eq_quotientLowerUniformity (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    quotientInfUniformity G H = quotientLowerUniformity G H := by
  rw [quotientLowerUniformity_def, show lowerUniformity G = leftUniformity G ⊔ rightUniformity G
    from rfl, UniformSpace.map_sup]; rfl

/-- The topology of `quotientRightUniformity G H` coincides with the quotient topology on
`G ⧸ H`. -/
theorem quotientRightUniformity_toTopologicalSpace_eq (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    (quotientRightUniformity G H).toTopologicalSpace = instTopologicalSpaceQuotient := by
  let _ : UniformSpace G := rightUniformity G; let q : G → G ⧸ H := QuotientGroup.mk
  refine le_antisymm ?_ (continuous_iff_coinduced_le.mp
    (@UniformContinuous.continuous G (G ⧸ H) (rightUniformity G) (quotientRightUniformity G H) q
      uniformContinuous_map))
  rw [TopologicalSpace.le_def]; intro O hO; rw [isOpen_coinduced] at hO
  rw [@isOpen_iff_mem_nhds (G ⧸ H) (quotientRightUniformity G H).toTopologicalSpace]
  intro A hAO; rcases QuotientGroup.mk_surjective A with ⟨x, rfl⟩
  let U : Set G := {z : G | z * x ∈ q ⁻¹' O}
  have hU_nhds : U ∈ 𝓝 (1 : G) := ((continuous_id.mul continuous_const).isOpen_preimage _ hO)
    |>.mem_nhds (by change q (1 * x) ∈ O; simpa [q] using hAO)
  rcases exists_bounded_rightInvariant_continuous_pseudometric_of_nhds_one hU_nhds with
    ⟨Δ, hbd, hrinv, hcont, _, hsub⟩
  let ΔH : (G ⧸ H) → (G ⧸ H) → ℝ := fun X Y ↦ hausdorffPseudometric Δ (cosetSet X) (cosetSet Y)
  have hP₁ : ΔH ∈ {d : (G ⧸ H) → (G ⧸ H) → ℝ | ∃ Δ₀ : G → G → ℝ,
      IsBoundedPseudometric Δ₀ ∧ IsRightInvariantPseudometric Δ₀ ∧
        Continuous (Function.uncurry Δ₀) ∧
        d = fun A B : G ⧸ H ↦ hausdorffPseudometric Δ₀ (cosetSet A) (cosetSet B)} :=
    ⟨Δ, hbd, hrinv, hcont, rfl⟩
  have hΔH_mem : {p : (G ⧸ H) × (G ⧸ H) | ΔH p.1 p.2 < 1 / 2} ∈ 𝓤[quotientRightUniformity G H] := by
    rw [quotientRightUniformity_eq_induced G H]
    exact (subset_uniformPseudometrics_inducedUniformSpace hP₁).2 (1 / 2) (by norm_num)
  rw [@nhds_eq_comap_uniformity (G ⧸ H) (quotientRightUniformity G H), Filter.mem_comap]
  refine ⟨{p | ΔH p.1 p.2 < 1 / 2}, hΔH_mem, fun B hB ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ΔH,
    hausdorffPseudometric_coset_eq_setDist hrinv] at hB
  rcases cosetSet_nonempty B with ⟨b₀, hb₀⟩
  have hbdd : BddBelow {r : ℝ | ∃ a ∈ cosetSet (q x), ∃ b ∈ cosetSet B, Δ a b = r} :=
    ⟨0, by rintro r ⟨a, _, b, _, rfl⟩; exact hbd.1.nonneg a b⟩
  rcases (csInf_lt_iff hbdd ⟨Δ x b₀, x, (rfl : x ∈ cosetSet (q x)), b₀, hb₀, rfl⟩).mp hB with
    ⟨_, ⟨a, ha, b, hb, rfl⟩, hab_lt⟩
  have hqb_eq : q (b * a⁻¹ * x) = B :=
    (QuotientGroup.eq.mpr (by simpa [mul_assoc] using H.inv_mem (QuotientGroup.eq.mp ha))).trans hb
  rw [← hqb_eq]; exact hsub (show (a, b) ∈ {p : G × G | Δ p.1 p.2 < 1 / 2} from hab_lt)

/-- The topology of `quotientSupUniformity G H` coincides with the quotient topology on `G ⧸ H`. -/
theorem quotientSupUniformity_toTopologicalSpace_eq (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    (quotientSupUniformity G H).toTopologicalSpace = instTopologicalSpaceQuotient := by
  let _ : UniformSpace G := leftUniformity G
  have hq_left : instTopologicalSpaceQuotient ≤ (quotientLeftUniformity G H).toTopologicalSpace :=
    continuous_iff_coinduced_le.mp
      (@UniformContinuous.continuous G (G ⧸ H) (leftUniformity G) (quotientLeftUniformity G H)
        QuotientGroup.mk uniformContinuous_map)
  rw [show quotientSupUniformity G H = quotientLeftUniformity G H ⊓ quotientRightUniformity G H
    from rfl, UniformSpace.toTopologicalSpace_inf, quotientRightUniformity_toTopologicalSpace_eq]
  exact inf_eq_right.mpr hq_left

/-- The topology of `quotientUpperUniformity G H` coincides with the quotient topology on
`G ⧸ H`. -/
theorem quotientUpperUniformity_toTopologicalSpace_eq (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    (quotientUpperUniformity G H).toTopologicalSpace = instTopologicalSpaceQuotient := by
  refine le_antisymm ?_ ?_
  · rw [← quotientSupUniformity_toTopologicalSpace_eq G H]
    exact UniformSpace.toTopologicalSpace_mono
      (quotientUpperUniformity_le_quotientSupUniformity G H)
  · have hup_top : (upperUniformity G).toTopologicalSpace = ‹TopologicalSpace G› := by
      rw [show upperUniformity G = leftUniformity G ⊓ rightUniformity G from rfl,
        UniformSpace.toTopologicalSpace_inf]
      exact inf_idem _
    have hq_up := continuous_iff_coinduced_le.mp
      (@UniformContinuous.continuous G (G ⧸ H) (upperUniformity G) (quotientUpperUniformity G H)
        QuotientGroup.mk (@uniformContinuous_map G (G ⧸ H) QuotientGroup.mk (upperUniformity G)))
    rwa [hup_top] at hq_up

/-- Roelcke–Dierolf [5.28]: when `H` is a neutral subgroup of `G`, the topology of
`quotientLowerUniformity G H` ($\mathsf{u_\wedge} G / H$) coincides with the quotient topology on
`G ⧸ H`. -/
theorem quotientLowerUniformity_toTopologicalSpace_eq (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    (hneut : IsNeutralSubgroup G H) :
    (quotientLowerUniformity G H).toTopologicalSpace = instTopologicalSpaceQuotient := by
  refine le_antisymm ?_ ?_
  · let q : G → G ⧸ H := QuotientGroup.mk
    rw [TopologicalSpace.le_def]; intro O hO; rw [isOpen_coinduced] at hO
    rw [@isOpen_iff_mem_nhds (G ⧸ H) (quotientLowerUniformity G H).toTopologicalSpace]
    intro A hAO; rcases QuotientGroup.mk_surjective A with ⟨x, rfl⟩
    let U : Set G := {z : G | z * x ∈ q ⁻¹' O}
    have hU_nhds : U ∈ 𝓝 (1 : G) :=
      ((continuous_id.mul continuous_const).isOpen_preimage _ hO).mem_nhds
        (by change q (1 * x) ∈ O; simpa [q] using hAO)
    rcases exists_bounded_rightInvariant_continuous_pseudometric_of_nhds_one hU_nhds with
      ⟨Δ, hbd, hrinv, hcont, _, hsub⟩
    let ΔH : (G ⧸ H) → (G ⧸ H) → ℝ := fun X Y ↦ hausdorffPseudometric Δ (cosetSet X) (cosetSet Y)
    have hP₁ : ΔH ∈ {d : (G ⧸ H) → (G ⧸ H) → ℝ | ∃ Δ₀ : G → G → ℝ,
        IsBoundedPseudometric Δ₀ ∧ IsRightInvariantPseudometric Δ₀ ∧
          Continuous (Function.uncurry Δ₀) ∧
          d = fun A B : G ⧸ H ↦ hausdorffPseudometric Δ₀ (cosetSet A) (cosetSet B)} :=
      ⟨Δ, hbd, hrinv, hcont, rfl⟩
    have hucR : @UniformContinuous (G ⧸ H) ℝ (quotientRightUniformity G H) inferInstance
        (spikeFun ΔH (q x)) :=
      uniformContinuous_spikeFun (by
        rw [quotientRightUniformity_eq_induced G H]
        exact subset_uniformPseudometrics_inducedUniformSpace hP₁) (q x)
    have hucL : @UniformContinuous (G ⧸ H) ℝ (quotientLeftUniformity G H) inferInstance
        (spikeFun ΔH (q x)) :=
      (isNeutralSubgroup_iff_uniformContinuous_spikeFun_hausdorff G H).mp hneut
        Δ hbd hrinv hcont (q x)
    have hucW : @UniformContinuous (G ⧸ H) ℝ (quotientLowerUniformity G H) inferInstance
        (spikeFun ΔH (q x)) := by
      rw [← quotientInfUniformity_eq_quotientLowerUniformity G H]
      exact uniformContinuous_sup_dom.mpr ⟨hucL, hucR⟩
    have hcontW : @Continuous (G ⧸ H) ℝ (quotientLowerUniformity G H).toTopologicalSpace
        inferInstance (spikeFun ΔH (q x)) :=
      @UniformContinuous.continuous _ _ (quotientLowerUniformity G H) inferInstance _ hucW
    let _ : TopologicalSpace (G ⧸ H) := (quotientLowerUniformity G H).toTopologicalSpace
    have hopen : IsOpen {B : G ⧸ H | spikeFun ΔH (q x) B < 1 / 2} :=
      isOpen_lt hcontW continuous_const
    have hqx : q x ∈ {B : G ⧸ H | spikeFun ΔH (q x) B < 1 / 2} := by
      change hausdorffPseudometric Δ (cosetSet (q x)) (cosetSet (q x)) < 1 / 2
      rw [(isPseudometric_hausdorffPseudometric_coset H hbd).self (q x)]; norm_num
    refine Filter.mem_of_superset (hopen.mem_nhds hqx) fun B hB ↦ ?_
    change hausdorffPseudometric Δ (cosetSet B) (cosetSet (q x)) < 1 / 2 at hB
    rw [(isPseudometric_hausdorffPseudometric_coset H hbd).comm B (q x),
      hausdorffPseudometric_coset_eq_setDist hrinv] at hB
    change sInf {r : ℝ | ∃ a ∈ cosetSet (q x), ∃ b ∈ cosetSet B, Δ a b = r} < 1 / 2 at hB
    rcases cosetSet_nonempty B with ⟨b₀, hb₀⟩
    have hbdd : BddBelow {r : ℝ | ∃ a ∈ cosetSet (q x), ∃ b ∈ cosetSet B, Δ a b = r} :=
      ⟨0, by rintro r ⟨a, _, b, _, rfl⟩; exact hbd.1.nonneg a b⟩
    rcases (csInf_lt_iff hbdd ⟨Δ x b₀, x, (rfl : x ∈ cosetSet (q x)), b₀, hb₀, rfl⟩).mp hB with
      ⟨_, ⟨a, ha, b, hb, rfl⟩, hab_lt⟩
    have hqb_eq : q (b * a⁻¹ * x) = B :=
      (QuotientGroup.eq.mpr (by simpa [mul_assoc] using H.inv_mem (QuotientGroup.eq.mp ha))).trans
        hb
    rw [← hqb_eq]; exact hsub (show (a, b) ∈ {p : G × G | Δ p.1 p.2 < 1 / 2} from hab_lt)
  · rw [← quotientRightUniformity_toTopologicalSpace_eq G H,
      ← quotientInfUniformity_eq_quotientLowerUniformity G H]
    exact UniformSpace.toTopologicalSpace_mono
      (le_sup_right : quotientRightUniformity G H ≤ quotientInfUniformity G H)

/-- Roelcke–Dierolf [5.21]: when `H` is closed in `G`, `quotientRightUniformity G H` is
Hausdorff. -/
theorem t2Space_quotientRightUniformity (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [IsClosed (H : Set G)] :
    @T2Space (G ⧸ H) (quotientRightUniformity G H).toTopologicalSpace := by
  have hT0 : @T0Space (G ⧸ H) (quotientRightUniformity G H).toTopologicalSpace := by
    rw [quotientRightUniformity_eq_induced G H, t0Space_inducedUniformSpace_iff]
    intro A B hAB
    rcases pointSeparating_quotientRightHausdorff_pseudometrics G H hAB with
      ⟨Δ, hbd, hrinv, hcont, hne⟩
    exact ⟨_, ⟨Δ, hbd, hrinv, hcont, rfl⟩, hne⟩
  have hReg : @RegularSpace (G ⧸ H) (quotientRightUniformity G H).toTopologicalSpace :=
    @UniformSpace.to_regularSpace (G ⧸ H) (quotientRightUniformity G H)
  rw [quotientRightUniformity_toTopologicalSpace_eq G H] at hT0 hReg ⊢
  have : T0Space (G ⧸ H) := hT0
  have : RegularSpace (G ⧸ H) := hReg
  infer_instance

/-- Roelcke–Dierolf [5.21]: when `H` is closed in `G`, `quotientUpperUniformity G H` is
Hausdorff. -/
theorem t2Space_quotientUpperUniformity (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [IsClosed (H : Set G)] :
    @T2Space (G ⧸ H) (quotientUpperUniformity G H).toTopologicalSpace := by
  rw [quotientUpperUniformity_toTopologicalSpace_eq G H,
    ← quotientRightUniformity_toTopologicalSpace_eq G H]
  exact t2Space_quotientRightUniformity G H

/-- Roelcke–Dierolf [5.28]: when `H` is a closed neutral subgroup of `G`,
`quotientLeftUniformity G H` is Hausdorff. -/
theorem t2Space_quotientLeftUniformity (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [IsClosed (H : Set G)]
    (hneut : IsNeutralSubgroup G H) :
    @T2Space (G ⧸ H) (quotientLeftUniformity G H).toTopologicalSpace := by
  rw [quotientLeftUniformity_toTopologicalSpace_eq G H hneut,
    ← quotientRightUniformity_toTopologicalSpace_eq G H]
  exact t2Space_quotientRightUniformity G H

/-- Roelcke–Dierolf [5.28]: when `H` is a closed neutral subgroup of `G`,
`quotientLowerUniformity G H` ($\mathsf{u_\wedge} G / H$) is Hausdorff. -/
theorem t2Space_quotientLowerUniformity (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [IsClosed (H : Set G)]
    (hneut : IsNeutralSubgroup G H) :
    @T2Space (G ⧸ H) (quotientLowerUniformity G H).toTopologicalSpace := by
  rw [quotientLowerUniformity_toTopologicalSpace_eq G H hneut,
    ← quotientRightUniformity_toTopologicalSpace_eq G H]
  exact t2Space_quotientRightUniformity G H

end QuotientPreuniformityRemarks

/-! ### Embedding theorem for quotient spaces -/
section QuotientEmbeddingTheorem

private def quotientEmbedInj {S : Type*} (uV uL uR uW : UniformSpace S)
    (hVL : uV ≤ uL) (hVR : uV ≤ uR) (hLW : uL ≤ uW) (hRW : uR ≤ uW) (hVW : uV ≤ uW) : Prop :=
  Function.Injective (umMapIdQ hVL) ∧ Function.Injective (umMapIdQ hVR) ∧
    Function.Injective (umMapIdQ hLW) ∧ Function.Injective (umMapIdQ hRW) ∧
    Function.Injective (umMapIdQ hVW)

private def quotientEmbedPos {S : Type*} (uV uL uR uW : UniformSpace S)
    (hVL : uV ≤ uL) (hVR : uV ≤ uR) (hLW : uL ≤ uW) (hRW : uR ≤ uW) (hVW : uV ≤ uW) : Prop :=
  @IsEmbedding _ _ (uebPosTopQ S uV) (uebPosTopQ S uL) (posUmMapIdQ hVL) ∧
    @IsEmbedding _ _ (uebPosTopQ S uV) (uebPosTopQ S uR) (posUmMapIdQ hVR) ∧
    @IsEmbedding _ _ (uebPosTopQ S uL) (uebPosTopQ S uW) (posUmMapIdQ hLW) ∧
    @IsEmbedding _ _ (uebPosTopQ S uR) (uebPosTopQ S uW) (posUmMapIdQ hRW) ∧
    @IsEmbedding _ _ (uebPosTopQ S uV) (uebPosTopQ S uW) (posUmMapIdQ hVW)

private def quotientEmbedRange {S : Type*} (uV uL uR uW : UniformSpace S)
    (hLW : uL ≤ uW) (hRW : uR ≤ uW) (hVW : uV ≤ uW) : Prop :=
  Set.range (umMapIdQ hVW) = Set.range (umMapIdQ hLW) ∩ Set.range (umMapIdQ hRW)

private lemma embedgen_transport {S : Type*} {P₀ P₁ : Set (S → S → ℝ)}
    (hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ) (hP₁ : ∀ Δ ∈ P₁, IsPseudometric Δ)
    (hP₀_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₀, Δ x y ≠ 0) (hP₁_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₁, Δ x y ≠ 0)
    (hspike₀ : ∀ Δ ∈ P₀, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ z))
    (hspike₁ : ∀ Δ ∈ P₁, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₀ hP₀) inferInstance (spikeFun Δ z))
    (uL uR uV uW : UniformSpace S) (huL : uL = inducedUniformSpace P₀ hP₀)
    (huR : uR = inducedUniformSpace P₁ hP₁) (huV : uV = uL ⊓ uR) (huW : uW = uL ⊔ uR)
    (hVL : uV ≤ uL) (hVR : uV ≤ uR) (hLW : uL ≤ uW) (hRW : uR ≤ uW) (hVW : uV ≤ uW) :
    quotientEmbedInj uV uL uR uW hVL hVR hLW hRW hVW ∧
      quotientEmbedPos uV uL uR uW hVL hVR hLW hRW hVW ∧
      quotientEmbedRange uV uL uR uW hLW hRW hVW := by
  subst huL; subst huR; subst huV; subst huW
  exact theorem_embedgen hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁

private lemma theorem_embedquot_core {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [IsClosed (H : Set G)]
    (hneut : IsNeutralSubgroup G H) :
    quotientEmbedInj (quotientSupUniformity G H) (quotientLeftUniformity G H)
        (quotientRightUniformity G H) (quotientInfUniformity G H)
        inf_le_left inf_le_right le_sup_left le_sup_right inf_le_sup ∧
      quotientEmbedPos (quotientSupUniformity G H) (quotientLeftUniformity G H)
        (quotientRightUniformity G H) (quotientInfUniformity G H)
        inf_le_left inf_le_right le_sup_left le_sup_right inf_le_sup ∧
      quotientEmbedRange (quotientSupUniformity G H) (quotientLeftUniformity G H)
        (quotientRightUniformity G H) (quotientInfUniformity G H)
        le_sup_left le_sup_right inf_le_sup := by
  let P₀ : Set ((G ⧸ H) → (G ⧸ H) → ℝ) := {Δ | IsPseudometric Δ ∧
    (∀ (g : G) (A B : G ⧸ H), Δ (g • A) (g • B) = Δ A B) ∧ Continuous (Function.uncurry Δ)}
  let P₁ : Set ((G ⧸ H) → (G ⧸ H) → ℝ) := {ΔH | ∃ Δ : G → G → ℝ, IsBoundedPseudometric Δ ∧
    IsRightInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ) ∧
    ΔH = fun A B : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet A) (cosetSet B)}
  have hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ := fun _ h ↦ h.1
  have hP₁ : ∀ ΔH ∈ P₁, IsPseudometric ΔH :=
    fun _ ⟨_, hbd, _, _, hEq⟩ ↦ hEq ▸ isPseudometric_hausdorffPseudometric_coset H hbd
  have hP₀_sep : ∀ A B : G ⧸ H, A ≠ B → ∃ Δ ∈ P₀, Δ A B ≠ 0 := fun A B hAB ↦ by
    rcases pointSeparating_quotientLeftInvariant_continuous_pseudometrics G H hneut hAB with
      ⟨Δ, hΔ, hlinv, hcont, hne⟩; exact ⟨Δ, ⟨hΔ, hlinv, hcont⟩, hne⟩
  have hP₁_sep : ∀ A B : G ⧸ H, A ≠ B → ∃ ΔH ∈ P₁, ΔH A B ≠ 0 := fun A B hAB ↦ by
    rcases pointSeparating_quotientRightHausdorff_pseudometrics G H hAB with
      ⟨Δ, hbd, hrinv, hcont, hne⟩; exact ⟨_, ⟨Δ, hbd, hrinv, hcont, rfl⟩, hne⟩
  have hspike₀ : ∀ Δ ∈ P₀, ∀ A : G ⧸ H,
      @UniformContinuous (G ⧸ H) ℝ (inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ A) := by
    intro Δ hΔ A; rw [← quotientRightUniformity_eq_induced G H]
    exact lemma_spikefleft H hΔ.1 hΔ.2.1 hΔ.2.2 A
  have hspike₁ : ∀ ΔH ∈ P₁, ∀ A : G ⧸ H,
      @UniformContinuous (G ⧸ H) ℝ (inducedUniformSpace P₀ hP₀) inferInstance (spikeFun ΔH A) := by
    rintro _ ⟨Δ, hbd, hrinv, hcont, rfl⟩ A; rw [← quotientLeftUniformity_eq_induced G H]
    exact (isNeutralSubgroup_iff_uniformContinuous_spikeFun_hausdorff G H).mp hneut
      Δ hbd hrinv hcont A
  exact embedgen_transport hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁
    (quotientLeftUniformity G H) (quotientRightUniformity G H)
    (quotientSupUniformity G H) (quotientInfUniformity G H)
    (quotientLeftUniformity_eq_induced G H) (quotientRightUniformity_eq_induced G H)
    rfl rfl inf_le_left inf_le_right le_sup_left le_sup_right inf_le_sup

/-- For a closed neutral subgroup `H` of a topological group `G`, all five canonical pushforward
mappings between uniform measures on $Q_\vee$, $Q_L$, $Q_R$, and $Q_\wedge$ are injective. -/
theorem theorem_embedquot_injective {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [IsClosed (H : Set G)]
    (hneut : IsNeutralSubgroup G H) :
    Function.Injective (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
        (quotientLeftUniformity G H) id (Filter.tendsto_id'.2 inf_le_left)) ∧
      Function.Injective (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
        (quotientRightUniformity G H) id (Filter.tendsto_id'.2 inf_le_right)) ∧
      Function.Injective (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientLeftUniformity G H)
        (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_left :
          quotientLeftUniformity G H ≤ quotientInfUniformity G H))) ∧
      Function.Injective (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientRightUniformity G H)
        (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_right :
          quotientRightUniformity G H ≤ quotientInfUniformity G H))) ∧
      Function.Injective (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
        (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (inf_le_sup :
          quotientSupUniformity G H ≤ quotientInfUniformity G H))) :=
  (theorem_embedquot_core H hneut).1

/-- For a closed neutral subgroup `H` of a topological group `G`, all five canonical restrictions
to positive uniform-measure cones $\mathfrak{M}_u(Q_\alpha)^+$ are $\mathsf{UEB}$-embeddings. -/
theorem theorem_embedquot_isEmbedding_positive {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [IsClosed (H : Set G)]
    (hneut : IsNeutralSubgroup G H) :
    @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientSupUniformity G H))))
        (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientLeftUniformity G H))))
        (@positiveUniformMeasureMap (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
          (quotientLeftUniformity G H) id (Filter.tendsto_id'.2 inf_le_left)) ∧
      @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientSupUniformity G H))))
        (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientRightUniformity G H))))
        (@positiveUniformMeasureMap (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
          (quotientRightUniformity G H) id (Filter.tendsto_id'.2 inf_le_right)) ∧
      @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientLeftUniformity G H))))
        (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientInfUniformity G H))))
        (@positiveUniformMeasureMap (G ⧸ H) (G ⧸ H) (quotientLeftUniformity G H)
          (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_left :
            quotientLeftUniformity G H ≤ quotientInfUniformity G H))) ∧
      @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientRightUniformity G H))))
        (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientInfUniformity G H))))
        (@positiveUniformMeasureMap (G ⧸ H) (G ⧸ H) (quotientRightUniformity G H)
          (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_right :
            quotientRightUniformity G H ≤ quotientInfUniformity G H))) ∧
      @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientSupUniformity G H))))
        (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientInfUniformity G H))))
        (@positiveUniformMeasureMap (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
          (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (inf_le_sup :
            quotientSupUniformity G H ≤ quotientInfUniformity G H))) :=
  (theorem_embedquot_core H hneut).2.1

/-- For a closed neutral subgroup `H` of a topological group `G`, the image of
$\mathfrak{M}_u(Q_\vee)$ in $\mathfrak{M}_u(Q_\wedge)$ equals the intersection of the images of
$\mathfrak{M}_u(Q_L)$ and $\mathfrak{M}_u(Q_R)$. -/
theorem theorem_embedquot_range_inter {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [IsClosed (H : Set G)]
    (hneut : IsNeutralSubgroup G H) :
    Set.range (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
        (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (inf_le_sup :
          quotientSupUniformity G H ≤ quotientInfUniformity G H))) =
      Set.range (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientLeftUniformity G H)
          (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_left :
            quotientLeftUniformity G H ≤ quotientInfUniformity G H))) ∩
        Set.range (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientRightUniformity G H)
          (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_right :
            quotientRightUniformity G H ≤ quotientInfUniformity G H))) :=
  (theorem_embedquot_core H hneut).2.2

/-- Embedding theorem for uniform measures on the quotient space $G / H$ of a topological group
`G` by a closed neutral subgroup `H`: injectivity of all five canonical pushforwards,
$\mathsf{UEB}$-embeddings on positive cones, and the range-intersection identity in
$\mathfrak{M}_u(Q_\wedge)$. -/
theorem theorem_embedquot {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [IsClosed (H : Set G)]
    (hneut : IsNeutralSubgroup G H) :
    (Function.Injective (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
          (quotientLeftUniformity G H) id (Filter.tendsto_id'.2 inf_le_left)) ∧
        Function.Injective (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
          (quotientRightUniformity G H) id (Filter.tendsto_id'.2 inf_le_right)) ∧
        Function.Injective (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientLeftUniformity G H)
          (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_left :
            quotientLeftUniformity G H ≤ quotientInfUniformity G H))) ∧
        Function.Injective (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientRightUniformity G H)
          (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_right :
            quotientRightUniformity G H ≤ quotientInfUniformity G H))) ∧
        Function.Injective (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
          (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (inf_le_sup :
            quotientSupUniformity G H ≤ quotientInfUniformity G H)))) ∧
      (@IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace (G ⧸ H) (quotientSupUniformity G H))))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace (G ⧸ H) (quotientLeftUniformity G H))))
          (@positiveUniformMeasureMap (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
            (quotientLeftUniformity G H) id (Filter.tendsto_id'.2 inf_le_left)) ∧
        @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace (G ⧸ H) (quotientSupUniformity G H))))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace (G ⧸ H) (quotientRightUniformity G H))))
          (@positiveUniformMeasureMap (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
            (quotientRightUniformity G H) id (Filter.tendsto_id'.2 inf_le_right)) ∧
        @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace (G ⧸ H) (quotientLeftUniformity G H))))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace (G ⧸ H) (quotientInfUniformity G H))))
          (@positiveUniformMeasureMap (G ⧸ H) (G ⧸ H) (quotientLeftUniformity G H)
            (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_left :
              quotientLeftUniformity G H ≤ quotientInfUniformity G H))) ∧
        @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace (G ⧸ H) (quotientRightUniformity G H))))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace (G ⧸ H) (quotientInfUniformity G H))))
          (@positiveUniformMeasureMap (G ⧸ H) (G ⧸ H) (quotientRightUniformity G H)
            (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_right :
              quotientRightUniformity G H ≤ quotientInfUniformity G H))) ∧
        @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace (G ⧸ H) (quotientSupUniformity G H))))
          (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
            (@uebTopologicalSpace (G ⧸ H) (quotientInfUniformity G H))))
          (@positiveUniformMeasureMap (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
            (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (inf_le_sup :
              quotientSupUniformity G H ≤ quotientInfUniformity G H)))) ∧
      Set.range (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
          (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (inf_le_sup :
            quotientSupUniformity G H ≤ quotientInfUniformity G H))) =
        Set.range (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientLeftUniformity G H)
            (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_left :
              quotientLeftUniformity G H ≤ quotientInfUniformity G H))) ∩
          Set.range (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientRightUniformity G H)
            (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_right :
              quotientRightUniformity G H ≤ quotientInfUniformity G H))) :=
  theorem_embedquot_core H hneut

private abbrev compEmbIdQ {S : Type*} {u₁ u₂ : UniformSpace S} (h : u₁ ≤ u₂) : Prop :=
  @IsEmbedding (@UniformCompletion S u₁) (@UniformCompletion S u₂)
    (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S u₁))
    (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S u₂))
    (@uniformCompletionMap S S u₁ u₂ id (Filter.tendsto_id'.2 h))

private lemma embedgen_completion_transport {S : Type*} {P₀ P₁ : Set (S → S → ℝ)}
    (hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ) (hP₁ : ∀ Δ ∈ P₁, IsPseudometric Δ)
    (hP₀_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₀, Δ x y ≠ 0) (hP₁_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₁, Δ x y ≠ 0)
    (hspike₀ : ∀ Δ ∈ P₀, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ z))
    (hspike₁ : ∀ Δ ∈ P₁, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₀ hP₀) inferInstance (spikeFun Δ z))
    (uL uR uV uW : UniformSpace S) (huL : uL = inducedUniformSpace P₀ hP₀)
    (huR : uR = inducedUniformSpace P₁ hP₁) (huV : uV = uL ⊓ uR) (huW : uW = uL ⊔ uR)
    (hVL : uV ≤ uL) (hVR : uV ≤ uR) (hLW : uL ≤ uW) (hRW : uR ≤ uW) (hVW : uV ≤ uW) :
    (compEmbIdQ hVL ∧ compEmbIdQ hVR ∧ compEmbIdQ hLW ∧ compEmbIdQ hRW ∧ compEmbIdQ hVW) ∧
      Set.range (@uniformCompletionMap S S uV uW id (Filter.tendsto_id'.2 hVW)) =
        Set.range (@uniformCompletionMap S S uL uW id (Filter.tendsto_id'.2 hLW)) ∩
          Set.range (@uniformCompletionMap S S uR uW id (Filter.tendsto_id'.2 hRW)) := by
  subst huL; subst huR; subst huV; subst huW
  exact theorem_embedgen_completion hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁

/-- Diagram (3) completion embedding theorem (`main.tex:203–209, 231–232`, Roelcke–Dierolf [10.9]):
for any closed neutral subgroup `H` of a topological group `G`, all five canonical maps between
the uniform completions of $Q_\vee$, $\mathsf{u_L} G / H$, $\mathsf{u_R} G / H$, and $Q_\wedge$
are topological embeddings, and the image of $\widehat{Q_\vee}$ in $\widehat{Q_\wedge}$ equals
the intersection of the images of $\widehat{\mathsf{u_L} G / H}$ and
$\widehat{\mathsf{u_R} G / H}$. -/
theorem theorem_embedquot_completion {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [IsClosed (H : Set G)]
    (hneut : IsNeutralSubgroup G H) :
    (@IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientSupUniformity G H)))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientLeftUniformity G H)))
        (@uniformCompletionMap (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
          (quotientLeftUniformity G H) id (Filter.tendsto_id'.2 inf_le_left)) ∧
      @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientSupUniformity G H)))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientRightUniformity G H)))
        (@uniformCompletionMap (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
          (quotientRightUniformity G H) id (Filter.tendsto_id'.2 inf_le_right)) ∧
      @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientLeftUniformity G H)))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientInfUniformity G H)))
        (@uniformCompletionMap (G ⧸ H) (G ⧸ H) (quotientLeftUniformity G H)
          (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_left :
            quotientLeftUniformity G H ≤ quotientInfUniformity G H))) ∧
      @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientRightUniformity G H)))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientInfUniformity G H)))
        (@uniformCompletionMap (G ⧸ H) (G ⧸ H) (quotientRightUniformity G H)
          (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_right :
            quotientRightUniformity G H ≤ quotientInfUniformity G H))) ∧
      @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientSupUniformity G H)))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientInfUniformity G H)))
        (@uniformCompletionMap (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
          (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (inf_le_sup :
            quotientSupUniformity G H ≤ quotientInfUniformity G H)))) ∧
      Set.range (@uniformCompletionMap (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
          (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (inf_le_sup :
            quotientSupUniformity G H ≤ quotientInfUniformity G H))) =
        Set.range (@uniformCompletionMap (G ⧸ H) (G ⧸ H) (quotientLeftUniformity G H)
            (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_left :
              quotientLeftUniformity G H ≤ quotientInfUniformity G H))) ∩
          Set.range (@uniformCompletionMap (G ⧸ H) (G ⧸ H) (quotientRightUniformity G H)
            (quotientInfUniformity G H) id (Filter.tendsto_id'.2 (le_sup_right :
              quotientRightUniformity G H ≤ quotientInfUniformity G H))) := by
  let P₀ : Set ((G ⧸ H) → (G ⧸ H) → ℝ) := {Δ | IsPseudometric Δ ∧
    (∀ (g : G) (A B : G ⧸ H), Δ (g • A) (g • B) = Δ A B) ∧ Continuous (Function.uncurry Δ)}
  let P₁ : Set ((G ⧸ H) → (G ⧸ H) → ℝ) := {ΔH | ∃ Δ : G → G → ℝ, IsBoundedPseudometric Δ ∧
    IsRightInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ) ∧
    ΔH = fun A B : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet A) (cosetSet B)}
  have hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ := fun _ h ↦ h.1
  have hP₁ : ∀ ΔH ∈ P₁, IsPseudometric ΔH :=
    fun _ ⟨_, hbd, _, _, hEq⟩ ↦ hEq ▸ isPseudometric_hausdorffPseudometric_coset H hbd
  have hP₀_sep : ∀ A B : G ⧸ H, A ≠ B → ∃ Δ ∈ P₀, Δ A B ≠ 0 := fun A B hAB ↦ by
    rcases pointSeparating_quotientLeftInvariant_continuous_pseudometrics G H hneut hAB with
      ⟨Δ, hΔ, hlinv, hcont, hne⟩; exact ⟨Δ, ⟨hΔ, hlinv, hcont⟩, hne⟩
  have hP₁_sep : ∀ A B : G ⧸ H, A ≠ B → ∃ ΔH ∈ P₁, ΔH A B ≠ 0 := fun A B hAB ↦ by
    rcases pointSeparating_quotientRightHausdorff_pseudometrics G H hAB with
      ⟨Δ, hbd, hrinv, hcont, hne⟩; exact ⟨_, ⟨Δ, hbd, hrinv, hcont, rfl⟩, hne⟩
  have hspike₀ : ∀ Δ ∈ P₀, ∀ A : G ⧸ H,
      @UniformContinuous (G ⧸ H) ℝ (inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ A) := by
    intro Δ hΔ A; rw [← quotientRightUniformity_eq_induced G H]
    exact lemma_spikefleft H hΔ.1 hΔ.2.1 hΔ.2.2 A
  have hspike₁ : ∀ ΔH ∈ P₁, ∀ A : G ⧸ H,
      @UniformContinuous (G ⧸ H) ℝ (inducedUniformSpace P₀ hP₀) inferInstance (spikeFun ΔH A) := by
    rintro _ ⟨Δ, hbd, hrinv, hcont, rfl⟩ A; rw [← quotientLeftUniformity_eq_induced G H]
    exact (isNeutralSubgroup_iff_uniformContinuous_spikeFun_hausdorff G H).mp hneut
      Δ hbd hrinv hcont A
  exact embedgen_completion_transport hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁
    (quotientLeftUniformity G H) (quotientRightUniformity G H)
    (quotientSupUniformity G H) (quotientInfUniformity G H)
    (quotientLeftUniformity_eq_induced G H) (quotientRightUniformity_eq_induced G H)
    rfl rfl inf_le_left inf_le_right le_sup_left le_sup_right inf_le_sup

end QuotientEmbeddingTheorem

/-! ### Necessity of neutrality -/
section NecessityOfNeutrality

/-- Every point mass $\partial(x)$ belongs to `uniformMeasureSet S`. -/
theorem pointMass_mem_uniformMeasureSet (S : Type*) [UniformSpace S] (x : S) :
    pointMass S x ∈ uniformMeasureSet S := by
  let _ : TopologicalSpace (UbDual S) := uebTopologicalSpace S
  have _ := continuousAdd_ueb S
  have _ : ContinuousConstSMul ℝ (UbDual S) :=
    ⟨fun c ↦ (continuousSMul_ueb S).continuous_smul.comp (continuous_const.prodMk continuous_id)⟩
  exact Submodule.le_topologicalClosure (molecularSubmodule S) (Submodule.subset_span ⟨x, rfl⟩)

/-- The point mass $\partial(x) \in \mathfrak{M}_u(S)^+$ as a positive uniform measure. -/
def positivePointMass (S : Type*) [UniformSpace S] (x : S) : PositiveUniformMeasure S :=
  ⟨⟨pointMass S x, pointMass_mem_uniformMeasureSet S x⟩, pointMass_nonneg S x⟩

/-- Definitional characterization of `positivePointMass`. -/
theorem positivePointMass_def (S : Type*) [UniformSpace S] (x : S) :
    positivePointMass S x =
      ⟨⟨pointMass S x, pointMass_mem_uniformMeasureSet S x⟩, pointMass_nonneg S x⟩ := by rfl

@[simp]
theorem positivePointMass_apply (S : Type*) [UniformSpace S] (x : S)
    (f : BoundedUniformContinuousFunction S) :
    (positivePointMass S x).1.1 f = f x := by exact pointMass_apply S x f

/-- For any preuniform space `(S, u)`, the point-mass map `positivePointMass S` is topologically
inducing from `u.toTopologicalSpace` into `PositiveUniformMeasure S` equipped with the
$\mathsf{UEB}$ topology. -/
theorem isInducing_positivePointMass_ueb (S : Type*) [u : UniformSpace S] :
    @IsInducing S (PositiveUniformMeasure S) u.toTopologicalSpace
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace S)))
      (positivePointMass S) := by
  let tPos : TopologicalSpace (PositiveUniformMeasure S) :=
    @instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace S))
  let _ : TopologicalSpace (PositiveUniformMeasure S) := tPos
  have hcont_dual : @Continuous S (UbDual S) u.toTopologicalSpace (uebTopologicalSpace S)
      (pointMass S) := by
    have huc : @UniformContinuous S (UbDual S) u (uebUniformSpace S) (pointMass S) := by
      refine uniformContinuous_comap' ?_
      have h_coe := UniformConvergenceCLM.isUniformInducing_coeFn (RingHom.id ℝ) ℝ {H | IsUEB S H}
      refine h_coe.uniformContinuous_iff.mpr ?_
      rw [UniformContinuous, UniformOnFun.uniformity_eq ℝ {H | IsUEB S H}]
      simp only [tendsto_iInf, tendsto_principal]; intro H hH V hV
      filter_upwards [hH.1 V hV] with p hp f hf; exact hp ⟨f, hf⟩
    exact @UniformContinuous.continuous S (UbDual S) u (uebUniformSpace S) (pointMass S) huc
  have hcont : @Continuous S (PositiveUniformMeasure S) u.toTopologicalSpace tPos
      (positivePointMass S) := by
    let _ : TopologicalSpace (UbDual S) := uebTopologicalSpace S
    exact (hcont_dual.subtype_mk _).subtype_mk _
  refine ⟨@TopologicalSpace.ext_nhds S u.toTopologicalSpace
    (TopologicalSpace.induced (positivePointMass S) tPos) fun x ↦ ?_⟩
  rw [nhds_induced]; refine le_antisymm (hcont.tendsto x).le_comap fun W hW ↦ ?_
  rw [@nhds_eq_comap_uniformity S u, Filter.mem_comap] at hW; rcases hW with ⟨E₀, hE₀, hE₀W⟩
  rcases exists_bounded_uniformPseudometric_of_mem_uniformity u hE₀ with ⟨Δ, hΔ, hΔ_le1, hΔ_sub⟩
  let f : BoundedUniformContinuousFunction S :=
    { toFun := spikeFun Δ x
      uniformContinuous_toFun := uniformContinuous_spikeFun hΔ x
      map_bounded' := ⟨1, fun y₁ y₂ ↦ by
        rw [Real.dist_eq, spikeFun_apply, spikeFun_apply, abs_sub_le_iff]
        constructor <;> linarith [hΔ.1.nonneg y₁ x, hΔ_le1 y₁ x, hΔ.1.nonneg y₂ x, hΔ_le1 y₂ x]⟩ }
  have heval_cont : Continuous (fun m : PositiveUniformMeasure S ↦ m.1.1 f) := by
    let _ : TopologicalSpace (UbDual S) := uebTopologicalSpace S
    have hev := (UniformOnFun.uniformContinuous_eval_of_mem (β := ℝ) {H | IsUEB S H}
      (Set.mem_singleton f) (IsUEB.singleton f)).continuous
    exact (hev.comp ((UniformConvergenceCLM.isEmbedding_coeFn (RingHom.id ℝ) ℝ
      {H | IsUEB S H}).continuous.comp (isEmbedding_ofFun_ueb S).continuous)).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  let N : Set (PositiveUniformMeasure S) := {m | |m.1.1 f| < 1 / 2}
  have hN_nhds : N ∈ 𝓝 (positivePointMass S x) := by
    refine (isOpen_lt (continuous_abs.comp heval_cont) continuous_const).mem_nhds ?_
    change |(positivePointMass S x).1.1 f| < 1 / 2
    rw [positivePointMass_apply]; change |Δ x x| < 1 / 2; rw [hΔ.1.self x, abs_zero]; norm_num
  rw [Filter.mem_comap]; refine ⟨N, hN_nhds, fun y hy ↦ hE₀W (hΔ_sub ?_)⟩
  simp only [N, Set.mem_preimage, Set.mem_ofPred_eq, positivePointMass_apply] at hy
  change |Δ y x| < 1 / 2 at hy; rwa [abs_of_nonneg (hΔ.1.nonneg y x), hΔ.1.comm y x] at hy

/-- If the canonical map $\mathfrak{M}_u(Q_\vee)^+ \to \mathfrak{M}_u(Q_L)^+$ is a
$\mathsf{UEB}$-topological embedding, then `H` is a neutral subgroup of `G`. -/
theorem isNeutralSubgroup_of_isEmbedding_positive_sup_to_left {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    (hemb : @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace (G ⧸ H) (quotientSupUniformity G H))))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace (G ⧸ H) (quotientLeftUniformity G H))))
      (@positiveUniformMeasureMap (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
        (quotientLeftUniformity G H) id (Filter.tendsto_id'.2 inf_le_left))) :
    IsNeutralSubgroup G H := by
  let uV := quotientSupUniformity G H; let uL := quotientLeftUniformity G H
  let _ : TopologicalSpace (PosUmSpaceQ (G ⧸ H) uL) := uebPosTopQ (G ⧸ H) uL
  let δV := @positivePointMass (G ⧸ H) uV; let δL := @positivePointMass (G ⧸ H) uL
  have hcomp : posUmMapIdQ (inf_le_left : uV ≤ uL) ∘ δV = δL := funext fun A ↦ Subtype.ext
    (Subtype.ext (@ubDualMap_pointMass (G ⧸ H) (G ⧸ H) uV uL id (Filter.tendsto_id'.2 inf_le_left)
      A))
  obtain ⟨hV⟩ := @isInducing_positivePointMass_ueb (G ⧸ H) uV
  obtain ⟨hL⟩ := @isInducing_positivePointMass_ueb (G ⧸ H) uL
  obtain ⟨⟨hemb_ind⟩, -⟩ := hemb
  have hcomp_ind : TopologicalSpace.induced δV
      (TopologicalSpace.induced (posUmMapIdQ (inf_le_left : uV ≤ uL)) (uebPosTopQ (G ⧸ H) uL)) =
      TopologicalSpace.induced (posUmMapIdQ (inf_le_left : uV ≤ uL) ∘ δV)
        (uebPosTopQ (G ⧸ H) uL) := induced_compose
  have htop_eq : uL.toTopologicalSpace = uV.toTopologicalSpace :=
    hL.trans <| (congr_arg (TopologicalSpace.induced · (uebPosTopQ (G ⧸ H) uL)) hcomp.symm).trans <|
      hcomp_ind.symm.trans <| (congr_arg (TopologicalSpace.induced δV) hemb_ind.symm).trans hV.symm
  rw [quotientSupUniformity_toTopologicalSpace_eq G H] at htop_eq
  exact (isNeutralSubgroup_iff_quotientLeftUniformity_topology G H).mpr htop_eq

/-- If the canonical map $\mathfrak{M}_u(Q_\vee) \to \mathfrak{M}_u(Q_L)$ on full uniform-measure
spaces is a $\mathsf{UEB}$-topological embedding, then `H` is a neutral subgroup of `G`. -/
theorem isNeutralSubgroup_of_isEmbedding_uniformMeasure_sup_to_left {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    (hemb : @IsEmbedding _ _
      (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace (G ⧸ H) (quotientSupUniformity G H)))
      (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace (G ⧸ H) (quotientLeftUniformity G H)))
      (@UniformMeasure.map (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
        (quotientLeftUniformity G H) id (Filter.tendsto_id'.2 inf_le_left))) :
    IsNeutralSubgroup G H := by
  let uV := quotientSupUniformity G H; let uL := quotientLeftUniformity G H
  let _ : TopologicalSpace (PosUmSpaceQ (G ⧸ H) uV) := uebPosTopQ (G ⧸ H) uV
  let _ : TopologicalSpace (PosUmSpaceQ (G ⧸ H) uL) := uebPosTopQ (G ⧸ H) uL
  let tUmL : TopologicalSpace (UmSpaceQ (G ⧸ H) uL) :=
    @instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace (G ⧸ H) uL)
  let _ : TopologicalSpace (UmSpaceQ (G ⧸ H) uL) := tUmL
  obtain ⟨⟨hemb_ind⟩, hemb_inj⟩ := hemb
  refine isNeutralSubgroup_of_isEmbedding_positive_sup_to_left H
    (@IsEmbedding.mk _ _ (uebPosTopQ (G ⧸ H) uV) (uebPosTopQ (G ⧸ H) uL) _ ⟨?_⟩
      (fun m₁ m₂ hm ↦ Subtype.ext (hemb_inj (congr_arg Subtype.val hm))))
  have hc1 : TopologicalSpace.induced (Subtype.val : PosUmSpaceQ (G ⧸ H) uV → UmSpaceQ (G ⧸ H) uV)
      (TopologicalSpace.induced (umMapIdQ (inf_le_left : uV ≤ uL)) tUmL) =
      TopologicalSpace.induced (umMapIdQ (inf_le_left : uV ≤ uL) ∘ Subtype.val) tUmL :=
    induced_compose
  have hc2 : TopologicalSpace.induced (posUmMapIdQ (inf_le_left : uV ≤ uL))
      (TopologicalSpace.induced Subtype.val tUmL) =
      TopologicalSpace.induced (Subtype.val ∘ posUmMapIdQ (inf_le_left : uV ≤ uL)) tUmL :=
    induced_compose
  exact (congr_arg (TopologicalSpace.induced Subtype.val) hemb_ind).trans (hc1.trans hc2.symm)

/-- For a closed subgroup `H` of `G`, `H` is neutral if and only if
$\mathfrak{M}_u(Q_\vee)^+ \to \mathfrak{M}_u(Q_L)^+$ is a $\mathsf{UEB}$-topological embedding. -/
theorem isNeutralSubgroup_iff_isEmbedding_positive_sup_to_left {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [IsClosed (H : Set G)] :
    IsNeutralSubgroup G H ↔
      @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientSupUniformity G H))))
        (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (G ⧸ H) (quotientLeftUniformity G H))))
        (@positiveUniformMeasureMap (G ⧸ H) (G ⧸ H) (quotientSupUniformity G H)
          (quotientLeftUniformity G H) id (Filter.tendsto_id'.2 inf_le_left)) :=
  ⟨fun hneut ↦ (theorem_embedquot_isEmbedding_positive H hneut).1,
    isNeutralSubgroup_of_isEmbedding_positive_sup_to_left H⟩

end NecessityOfNeutrality

/-! ### Concrete neutral and non-neutral subgroups of `Equiv.Perm ℕ` -/
section PermNatWitnesses

/-- Pointwise-convergence topology instance on `Equiv.Perm ℕ` for quotient subgroup witnesses. -/
local instance instTopPermNatQuot : TopologicalSpace (Equiv.Perm ℕ) := instTopologicalSpacePermNat

/-- Topological-group instance on `Equiv.Perm ℕ` for quotient subgroup witnesses. -/
local instance instTopGroupPermNatQuot : IsTopologicalGroup (Equiv.Perm ℕ) :=
  instIsTopologicalGroupPermNat

/-- The point-stabilizer subgroup $\{\sigma \in \mathrm{Perm}(\mathbb{N}) \mid \sigma(0) = 0\}$. -/
def permStabilizerZero : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ : Equiv.Perm ℕ | σ 0 = 0}
  mul_mem' {σ τ} hσ hτ := by change σ (τ 0) = 0; rw [hτ, hσ]
  one_mem' := rfl
  inv_mem' {σ} hσ := by change σ⁻¹ 0 = 0; conv_lhs => rw [← hσ]; exact Equiv.symm_apply_apply σ 0

@[simp]
theorem mem_permStabilizerZero_iff {σ : Equiv.Perm ℕ} : σ ∈ permStabilizerZero ↔ σ 0 = 0 := Iff.rfl

/-- `permStabilizerZero` is closed in `Equiv.Perm ℕ` under pointwise convergence. -/
theorem isClosed_permStabilizerZero : IsClosed (permStabilizerZero : Set (Equiv.Perm ℕ)) :=
  isClosed_eq ((continuous_apply 0).comp continuous_induced_dom) continuous_const

/-- `permStabilizerZero` is a neutral subgroup of `Equiv.Perm ℕ`. -/
theorem isNeutralSubgroup_permStabilizerZero :
    IsNeutralSubgroup (Equiv.Perm ℕ) permStabilizerZero := by
  intro U hU
  have hopen : IsOpen (permStabilizerZero : Set (Equiv.Perm ℕ)) :=
    ((continuous_apply 0).comp continuous_induced_dom).isOpen_preimage {0} (isOpen_discrete {0})
  refine ⟨(permStabilizerZero : Set (Equiv.Perm ℕ)), hopen.mem_nhds rfl, ?_⟩
  rintro _ ⟨h, hh, v, hv, rfl⟩
  exact ⟨1, mem_of_mem_nhds hU, h * v, permStabilizerZero.mul_mem hh hv, one_mul (h * v)⟩

/-- `permStabilizerZero` is non-trivial (`permStabilizerZero ≠ ⊥`). -/
theorem permStabilizerZero_ne_bot : permStabilizerZero ≠ ⊥ := by
  intro hbot
  have hmem : Equiv.swap 1 2 ∈ permStabilizerZero := by
    rw [mem_permStabilizerZero_iff]; exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [hbot, Subgroup.mem_bot] at hmem
  have h1 : (Equiv.swap 1 2 : Equiv.Perm ℕ) 1 = (1 : Equiv.Perm ℕ) 1 := congr_arg (· 1) hmem
  rw [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h1; omega

/-- `permStabilizerZero` is proper (`permStabilizerZero ≠ ⊤`). -/
theorem permStabilizerZero_ne_top : permStabilizerZero ≠ ⊤ := by
  intro htop
  have hmem : Equiv.swap 0 1 ∈ permStabilizerZero := by rw [htop]; trivial
  rw [mem_permStabilizerZero_iff, Equiv.swap_apply_left] at hmem; omega

/-- `permStabilizerZero` is not a normal subgroup of `Equiv.Perm ℕ`. -/
theorem not_normal_permStabilizerZero : ¬ permStabilizerZero.Normal := by
  intro hnorm
  have hσ : Equiv.swap 1 2 ∈ permStabilizerZero := by
    rw [mem_permStabilizerZero_iff]; exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hconj := (mem_permStabilizerZero_iff).mp (hnorm.conj_mem _ hσ (Equiv.swap 0 1))
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_inv] at hconj
  rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at hconj
  omega

/-- Instantiation of `theorem_embedquot` on `Equiv.Perm ℕ` and its closed, non-normal,
non-trivial, proper neutral subgroup `permStabilizerZero`. -/
theorem theorem_embedquot_permStabilizerZero :
    Function.Injective (@UniformMeasure.map (Equiv.Perm ℕ ⧸ permStabilizerZero)
        (Equiv.Perm ℕ ⧸ permStabilizerZero)
        (quotientSupUniformity (Equiv.Perm ℕ) permStabilizerZero)
        (quotientInfUniformity (Equiv.Perm ℕ) permStabilizerZero) id
        (Filter.tendsto_id'.2 (inf_le_sup :
          quotientSupUniformity (Equiv.Perm ℕ) permStabilizerZero ≤
            quotientInfUniformity (Equiv.Perm ℕ) permStabilizerZero))) ∧
      @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (Equiv.Perm ℕ ⧸ permStabilizerZero)
            (quotientSupUniformity (Equiv.Perm ℕ) permStabilizerZero))))
        (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace (Equiv.Perm ℕ ⧸ permStabilizerZero)
            (quotientLeftUniformity (Equiv.Perm ℕ) permStabilizerZero))))
        (@positiveUniformMeasureMap (Equiv.Perm ℕ ⧸ permStabilizerZero)
          (Equiv.Perm ℕ ⧸ permStabilizerZero)
          (quotientSupUniformity (Equiv.Perm ℕ) permStabilizerZero)
          (quotientLeftUniformity (Equiv.Perm ℕ) permStabilizerZero) id
          (Filter.tendsto_id'.2 inf_le_left)) := by
  have _ : IsClosed (permStabilizerZero : Set (Equiv.Perm ℕ)) := isClosed_permStabilizerZero
  have hmain := theorem_embedquot permStabilizerZero isNeutralSubgroup_permStabilizerZero
  exact ⟨hmain.1.2.2.2.2, hmain.2.1.1⟩

/-- The subgroup of `Equiv.Perm ℕ` fixing every odd natural number `2 * k + 1`. -/
def permFixOddSubgroup : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ : Equiv.Perm ℕ | ∀ k : ℕ, σ (2 * k + 1) = 2 * k + 1}
  mul_mem' {σ τ} hσ hτ k := by change σ (τ (2 * k + 1)) = 2 * k + 1; rw [hτ k, hσ k]
  one_mem' _ := rfl
  inv_mem' {σ} hσ k := by
    change σ⁻¹ (2 * k + 1) = 2 * k + 1; conv_lhs => rw [← hσ k]
    exact Equiv.symm_apply_apply σ (2 * k + 1)

@[simp]
theorem mem_permFixOddSubgroup_iff {σ : Equiv.Perm ℕ} :
    σ ∈ permFixOddSubgroup ↔ ∀ k : ℕ, σ (2 * k + 1) = 2 * k + 1 := Iff.rfl

/-- `permFixOddSubgroup` is closed in `Equiv.Perm ℕ` under pointwise convergence. -/
theorem isClosed_permFixOddSubgroup : IsClosed (permFixOddSubgroup : Set (Equiv.Perm ℕ)) := by
  rw [show (permFixOddSubgroup : Set (Equiv.Perm ℕ)) =
    ⋂ k : ℕ, {σ : Equiv.Perm ℕ | σ (2 * k + 1) = 2 * k + 1} by ext σ; simp [Set.mem_iInter]]
  exact isClosed_iInter fun k ↦
    isClosed_eq ((continuous_apply (2 * k + 1)).comp continuous_induced_dom) continuous_const

/-- `permFixOddSubgroup` is not a neutral subgroup of `Equiv.Perm ℕ`. -/
theorem not_isNeutralSubgroup_permFixOddSubgroup :
    ¬ IsNeutralSubgroup (Equiv.Perm ℕ) permFixOddSubgroup := by
  intro hneut
  let U : Set (Equiv.Perm ℕ) := {τ | τ 0 = 0}
  have hU : U ∈ 𝓝 (1 : Equiv.Perm ℕ) := (((continuous_apply 0).comp continuous_induced_dom)
    |>.isOpen_preimage {0} (isOpen_discrete {0})).mem_nhds rfl
  rcases hneut U hU with ⟨V, hV, hHV⟩
  rw [nhds_induced, Filter.mem_comap] at hV; rcases hV with ⟨W, hW, hWV⟩
  rw [nhds_pi, Filter.mem_pi] at hW; rcases hW with ⟨I, hIfin, t, ht, htW⟩
  let N : ℕ := hIfin.toFinset.sup id + 1
  let h : Equiv.Perm ℕ := Equiv.swap 0 (2 * N)
  let v : Equiv.Perm ℕ := Equiv.swap (2 * N) (2 * N + 1)
  have hh : h ∈ permFixOddSubgroup :=
    mem_permFixOddSubgroup_iff.mpr fun _ ↦ Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hv : v ∈ V := hWV (htW fun i hi ↦ by
    have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) (hIfin.mem_toFinset.mpr hi))
    change v i ∈ t i; rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    exact mem_of_mem_nhds (ht i))
  rcases hHV (Set.mul_mem_mul hh hv) with ⟨u, huU, h', hh', huh_eq⟩
  dsimp only at huh_eq
  have h_lhs : (h * v) (2 * N + 1) = 0 := by
    simp only [h, v, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  have h_rhs : (u * h') (2 * N + 1) = u (2 * N + 1) := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, mem_permFixOddSubgroup_iff.mp hh' N]
  have hu_odd : u (2 * N + 1) = 0 := by rw [← h_rhs, huh_eq, h_lhs]
  have heq : 2 * N + 1 = 0 := u.injective (hu_odd.trans (show u 0 = 0 from huU).symm)
  omega

/-- Although `permFixOddSubgroup` is closed in `Equiv.Perm ℕ`, the canonical map
$\mathfrak{M}_u(Q_\vee)^+ \to \mathfrak{M}_u(Q_L)^+$ is not a $\mathsf{UEB}$-topological
embedding. -/
theorem not_isEmbedding_positive_sup_to_left_permFixOddSubgroup :
    ¬ @IsEmbedding _ _ (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace (Equiv.Perm ℕ ⧸ permFixOddSubgroup)
          (quotientSupUniformity (Equiv.Perm ℕ) permFixOddSubgroup))))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _
        (@uebTopologicalSpace (Equiv.Perm ℕ ⧸ permFixOddSubgroup)
          (quotientLeftUniformity (Equiv.Perm ℕ) permFixOddSubgroup))))
      (@positiveUniformMeasureMap (Equiv.Perm ℕ ⧸ permFixOddSubgroup)
        (Equiv.Perm ℕ ⧸ permFixOddSubgroup)
        (quotientSupUniformity (Equiv.Perm ℕ) permFixOddSubgroup)
        (quotientLeftUniformity (Equiv.Perm ℕ) permFixOddSubgroup) id
        (Filter.tendsto_id'.2 inf_le_left)) :=
  fun hemb ↦ not_isNeutralSubgroup_permFixOddSubgroup
    (isNeutralSubgroup_of_isEmbedding_positive_sup_to_left permFixOddSubgroup hemb)

end PermNatWitnesses

end Papers.arxiv_2207_01956
