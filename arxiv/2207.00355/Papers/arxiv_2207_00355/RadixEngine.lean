module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayed Kossentini,
   "Radix form in Hyperbolic and Dual numbers", arXiv:2207.00355 (v1),
   https://arxiv.org/abs/2207.00355. Original paper copyright (c) 2022
   Sayed Kossentini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2207_00355.NumberSystem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Fundamental Domains and Normed-Ring Radix Representation Engine

This module formalizes the general commutative-ring and complete normed-ring machinery underlying
Section 5 (*Radix representations*, eq. (5.1) and the compactness and radix-expansion arguments)
of Sayed Kossentini, *Radix form in Hyperbolic and Dual numbers* (`arXiv:2207.00355v1`), using
standard Lean axioms.

Given a topological commutative ring `H`, a base `q : H`, and a digit set `𝔑 : Set H`, we define
the guarded fractional fundamental domain `Papers.arxiv_2207_00355.fundamentalDomain q 𝔑` as
the set of all limits `∑_{i=0}^∞ μ_i q^{-(i+1)}` for unit bases `q` and digit sequences
`μ : ℕ → H` in `𝔑`. We establish:

1. **Basic API and topological ring-isomorphism invariance**: definitional unfolding, membership
   characterization, empty-digit-set degeneration, power compatibility of `Ring.inverse` on units,
   covariant transport under topological ring equivalences, and finiteness of any complete residue
   system modulo `q` whenever the quotient `R ⧸ Ideal.span {q}` is finite.
2. **Compactness in complete normed commutative rings**: summability of fractional radix series
   when `IsUnit q`, `‖Ring.inverse q‖ < 1`, and `𝔑.Finite`, the `tsum` characterization of
   `fundamentalDomain q 𝔑`, and compactness of `fundamentalDomain q 𝔑` via continuous image of the
   product Cantor space `ℕ → ↥𝔑`.
3. **General radix-representation engine**: requiring no assumption `0 ∈ 𝔑`, over any complete
   normed commutative ring `H` with a closed subring `Z` admitting bounded-norm approximation and
   any finite-digit number system `(q, 𝔑)` in `Z` with `IsUnit (q : H)` and
   `‖Ring.inverse (q : H)‖ < 1`, every `z : H` decomposes as `z = ϑ + ς` with `ϑ ∈ Z` and
   `ς ∈ fundamentalDomain (q : H) (Subtype.val '' 𝔑)`, yielding full integer-plus-fractional radix
   expansions in both `HasSum` and `tsum` form.

## Main declarations

All declarations live in `namespace Papers.arxiv_2207_00355`:

- **Fundamental domain and basic API**:
  `Papers.arxiv_2207_00355.fundamentalDomain`,
  `Papers.arxiv_2207_00355.fundamentalDomain_def`,
  `Papers.arxiv_2207_00355.mem_fundamentalDomain_iff`,
  `Papers.arxiv_2207_00355.fundamentalDomain_empty`,
  `Papers.arxiv_2207_00355.ringInverse_pow_of_isUnit`,
  `Papers.arxiv_2207_00355.image_fundamentalDomain_ringEquiv`,
  `Papers.arxiv_2207_00355.mem_fundamentalDomain_map_ringEquiv`,
  `Papers.arxiv_2207_00355.finite_of_isCompleteResidueSystem_of_finite_quotient`.
- **Complete normed-ring compactness and radix engine**:
  `Papers.arxiv_2207_00355.summable_mul_ringInverse_pow`,
  `Papers.arxiv_2207_00355.mem_fundamentalDomain_iff_tsum`,
  `Papers.arxiv_2207_00355.isCompact_fundamentalDomain`,
  `Papers.arxiv_2207_00355.exists_add_mem_fundamentalDomain`,
  `Papers.arxiv_2207_00355.exists_hasSum_radix`,
  `Papers.arxiv_2207_00355.exists_tsum_radix`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.00355v1`), Section 5
(lines 370–429):
-  (eq. 5.1, lines 372–374): `Papers.arxiv_2207_00355.fundamentalDomain`,
  `Papers.arxiv_2207_00355.mem_fundamentalDomain_iff`,
  `Papers.arxiv_2207_00355.mem_fundamentalDomain_iff_tsum`,
  `Papers.arxiv_2207_00355.image_fundamentalDomain_ringEquiv`.
-  (lines 376–399): `Papers.arxiv_2207_00355.isCompact_fundamentalDomain`.
-  (eq. 5.2, lines 400–429):
  `Papers.arxiv_2207_00355.exists_add_mem_fundamentalDomain`,
  `Papers.arxiv_2207_00355.exists_hasSum_radix`,
  `Papers.arxiv_2207_00355.exists_tsum_radix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00355

/-! ### 1. Guarded Fundamental Domain in Topological Commutative Rings -/

section TopologicalCommRing

variable {H : Type*} [CommRing H] [TopologicalSpace H]

/-- The fundamental domain of fractional radix expansions in base `q` with digits in `𝔑`,
consisting of all limits `∑_{i=0}^∞ μ_i q^{-(i+1)}` for unit bases `q` and digit sequences
`μ : ℕ → H` taking values in `𝔑`. -/
def fundamentalDomain (q : H) (𝔑 : Set H) : Set H :=
  {z : H | IsUnit q ∧ ∃ μ : ℕ → H, (∀ i, μ i ∈ 𝔑) ∧
    HasSum (fun i : ℕ ↦ μ i * Ring.inverse (q ^ (i + 1))) z}

/-- Explicit set-builder formula for `fundamentalDomain`. -/
theorem fundamentalDomain_def (q : H) (𝔑 : Set H) :
    fundamentalDomain q 𝔑 =
      {z : H | IsUnit q ∧ ∃ μ : ℕ → H, (∀ i, μ i ∈ 𝔑) ∧
        HasSum (fun i : ℕ ↦ μ i * Ring.inverse (q ^ (i + 1))) z} := by
  rfl

/-- Membership characterization for `fundamentalDomain`. -/
@[simp, grind =]
theorem mem_fundamentalDomain_iff {q : H} {𝔑 : Set H} {z : H} :
    z ∈ fundamentalDomain q 𝔑 ↔
      IsUnit q ∧ ∃ μ : ℕ → H, (∀ i, μ i ∈ 𝔑) ∧
        HasSum (fun i : ℕ ↦ μ i * Ring.inverse (q ^ (i + 1))) z := Iff.rfl

/-- With an empty digit set, `fundamentalDomain q ∅` is empty because `ℕ` is nonempty. -/
@[simp]
theorem fundamentalDomain_empty (q : H) : fundamentalDomain q (∅ : Set H) = ∅ := by
  ext z
  simp

end TopologicalCommRing

/-! ### 2. Unit Inverses, Topological Ring Isomorphisms, and Finite Quotients -/

section RingInverseHelpers

/-- For any unit `q` in a commutative ring and any `n : ℕ`, `Ring.inverse (q ^ n)` equals
`(Ring.inverse q) ^ n`. -/
theorem ringInverse_pow_of_isUnit {H : Type*} [CommRing H] {q : H} (hq : IsUnit q) (n : ℕ) :
    Ring.inverse (q ^ n) = (Ring.inverse q) ^ n := by
  obtain ⟨u, rfl⟩ := hq
  rw [← Units.val_pow_eq_pow_val, Ring.inverse_unit, Ring.inverse_unit,
    ← Units.val_pow_eq_pow_val, inv_pow]

private lemma map_ringInverse_of_isUnit {H₁ H₂ F : Type*} [CommRing H₁] [CommRing H₂]
    [FunLike F H₁ H₂] [RingHomClass F H₁ H₂] (f : F) {u : H₁} (hu : IsUnit u) :
    f (Ring.inverse u) = Ring.inverse (f u) := by
  obtain ⟨v, rfl⟩ := hu
  let w : H₂ˣ := Units.map (RingHomClass.toRingHom f).toMonoidHom v
  have hw : (w : H₂) = f v := rfl
  have hwi : (↑w⁻¹ : H₂) = f (↑v⁻¹) := rfl
  rw [Ring.inverse_unit, ← hwi, ← hw, Ring.inverse_unit]

private lemma image_fundamentalDomain_subset_ringEquiv {H₁ H₂ : Type*}
    [CommRing H₁] [TopologicalSpace H₁] [CommRing H₂] [TopologicalSpace H₂]
    (e : H₁ ≃+* H₂) (he : Continuous e) (q : H₁) (𝔑 : Set H₁) :
    e '' fundamentalDomain q 𝔑 ⊆ fundamentalDomain (e q) (e '' 𝔑) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hq, μ, hμ, hsum⟩ := mem_fundamentalDomain_iff.mp hz
  refine mem_fundamentalDomain_iff.mpr ⟨hq.map e, fun i ↦ e (μ i), fun i ↦ ⟨μ i, hμ i, rfl⟩, ?_⟩
  have hmap := hsum.map e he
  refine hmap.congr_fun fun i ↦ ?_
  simp only [Function.comp_apply, map_mul]
  rw [map_ringInverse_of_isUnit e (hq.pow (i + 1)), map_pow]

/-- Topological ring isomorphisms transport `fundamentalDomain` covariantly. -/
theorem image_fundamentalDomain_ringEquiv {H₁ H₂ : Type*}
    [CommRing H₁] [TopologicalSpace H₁] [CommRing H₂] [TopologicalSpace H₂]
    (e : H₁ ≃+* H₂) (he : Continuous e) (hesymm : Continuous e.symm)
    (q : H₁) (𝔑 : Set H₁) :
    e '' fundamentalDomain q 𝔑 = fundamentalDomain (e q) (e '' 𝔑) := by
  refine Set.Subset.antisymm (image_fundamentalDomain_subset_ringEquiv e he q 𝔑) ?_
  intro w hw
  have hback := image_fundamentalDomain_subset_ringEquiv e.symm hesymm (e q) (e '' 𝔑)
    ⟨w, hw, rfl⟩
  have hset : e.symm '' (e '' 𝔑) = 𝔑 := by
    rw [Set.image_image, show (fun x ↦ e.symm (e x)) = id from funext e.symm_apply_apply,
      Set.image_id]
  rw [e.symm_apply_apply, hset] at hback
  exact ⟨e.symm w, hback, e.apply_symm_apply w⟩

/-- Membership in `fundamentalDomain` is preserved and reflected along a topological ring
isomorphism. -/
theorem mem_fundamentalDomain_map_ringEquiv {H₁ H₂ : Type*}
    [CommRing H₁] [TopologicalSpace H₁] [CommRing H₂] [TopologicalSpace H₂]
    (e : H₁ ≃+* H₂) (he : Continuous e) (hesymm : Continuous e.symm)
    {q : H₁} {𝔑 : Set H₁} {z : H₁} :
    e z ∈ fundamentalDomain (e q) (e '' 𝔑) ↔ z ∈ fundamentalDomain q 𝔑 := by
  rw [← image_fundamentalDomain_ringEquiv e he hesymm q 𝔑]
  exact ⟨fun ⟨z', hz', heq⟩ ↦ e.injective heq ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩

/-- If `R ⧸ Ideal.span {q}` is finite, every complete residue system modulo `q` in `R` is
finite. -/
theorem finite_of_isCompleteResidueSystem_of_finite_quotient {R : Type*} [CommRing R]
    {q : R} {𝔑 : Set R} (hCRS : IsCompleteResidueSystem q 𝔑)
    (hquot : Finite (R ⧸ Ideal.span {q})) :
    𝔑.Finite := by
  let f : ↥𝔑 → R ⧸ Ideal.span {q} := fun x ↦ Ideal.Quotient.mk (Ideal.span {q}) x.1
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    refine hCRS.eq_of_dvd_sub x.2 y.2 ?_
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hxy)
  let _ : Finite ↥𝔑 := Finite.of_injective f hinj
  exact Set.toFinite 𝔑

end RingInverseHelpers

/-! ### 3. Normed-Ring Convergence Estimates -/

section NormedHelpers

variable {H : Type*} [NormedCommRing H]

private lemma exists_nonneg_norm_bound_of_finite {E : Type*} [SeminormedAddCommGroup E]
    {𝔑 : Set E} (hfin : 𝔑.Finite) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ 𝔑, ‖x‖ ≤ M := by
  obtain ⟨B, hB⟩ := (hfin.image fun x : E ↦ ‖x‖).bddAbove
  exact ⟨max B 0, le_max_right B 0, fun x hx ↦ (hB ⟨x, hx, rfl⟩).trans (le_max_left B 0)⟩

private lemma norm_mul_ringInverse_pow_succ_le {q x : H} {M : ℝ} (hq : IsUnit q)
    (hx : ‖x‖ ≤ M) (i : ℕ) :
    ‖x * Ring.inverse (q ^ (i + 1))‖ ≤ M * ‖Ring.inverse q‖ ^ (i + 1) := by
  rw [ringInverse_pow_of_isUnit hq (i + 1)]
  calc
    ‖x * (Ring.inverse q) ^ (i + 1)‖ ≤ ‖x‖ * ‖(Ring.inverse q) ^ (i + 1)‖ := norm_mul_le _ _
    _ ≤ M * ‖Ring.inverse q‖ ^ (i + 1) :=
        mul_le_mul hx (norm_pow_le' (Ring.inverse q) (Nat.succ_pos i)) (norm_nonneg _)
          ((norm_nonneg x).trans hx)

private lemma summable_const_mul_pow_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℝ) :
    Summable (fun i : ℕ ↦ M * r ^ (i + 1)) := by
  refine ((summable_geometric_of_lt_one hr0 hr1).mul_left (M * r)).congr fun i ↦ ?_
  ring

private lemma tendsto_pow_zero_of_norm_lt_one {u : H} (hu : ‖u‖ < 1) :
    Filter.Tendsto (fun n : ℕ ↦ u ^ n) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg u) hu)
    (Filter.Eventually.of_forall fun n ↦ norm_nonneg (u ^ n))
    (eventually_norm_pow_le u)

private lemma tendsto_mul_zero_of_norm_le {u : H} (hu : ‖u‖ < 1) {e : ℕ → H} {B : ℝ}
    (he : ∀ n, ‖e n‖ ≤ B) :
    Filter.Tendsto (fun n : ℕ ↦ u ^ n * e n) Filter.atTop (nhds 0) := by
  let B' : ℝ := max B 0
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Filter.Tendsto (fun n : ℕ ↦ ‖u ^ n‖ * B') Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      ((tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_pow_zero_of_norm_lt_one hu)).mul_const B')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun n ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  exact (norm_mul_le (u ^ n) (e n)).trans
    (mul_le_mul_of_nonneg_left ((he n).trans (le_max_left B 0)) (norm_nonneg _))

end NormedHelpers

/-! ### 4. Complete Normed-Ring Compactness and Radix Engine -/

section NormedEngine

variable {H : Type*} [NormedCommRing H] [CompleteSpace H]

/-- Over a complete normed commutative ring, if `q` is a unit with `‖Ring.inverse q‖ < 1` and
`𝔑` is finite, every sequence `μ : ℕ → H` in `𝔑` defines a summable radix series
`∑ i, μ i * Ring.inverse (q ^ (i + 1))`. -/
theorem summable_mul_ringInverse_pow {q : H} {𝔑 : Set H} (hq : IsUnit q)
    (hr : ‖Ring.inverse q‖ < 1) (hfin : 𝔑.Finite) {μ : ℕ → H} (hμ : ∀ i, μ i ∈ 𝔑) :
    Summable (fun i : ℕ ↦ μ i * Ring.inverse (q ^ (i + 1))) := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_norm_bound_of_finite hfin
  refine Summable.of_norm_bounded
    (summable_const_mul_pow_succ (norm_nonneg (Ring.inverse q)) hr M) fun i ↦ ?_
  exact norm_mul_ringInverse_pow_succ_le hq (hM (μ i) (hμ i)) i

/-- Over a complete normed commutative ring with unit base `q` satisfying `‖Ring.inverse q‖ < 1`
and finite digit set `𝔑`, membership in `fundamentalDomain q 𝔑` is characterized by `tsum`. -/
theorem mem_fundamentalDomain_iff_tsum {q : H} {𝔑 : Set H} (hq : IsUnit q)
    (hr : ‖Ring.inverse q‖ < 1) (hfin : 𝔑.Finite) {z : H} :
    z ∈ fundamentalDomain q 𝔑 ↔
      ∃ μ : ℕ → H, (∀ i, μ i ∈ 𝔑) ∧ z = ∑' i : ℕ, μ i * Ring.inverse (q ^ (i + 1)) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨_, μ, hμ, hsum⟩ := mem_fundamentalDomain_iff.mp hz
    exact ⟨μ, hμ, hsum.tsum_eq.symm⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact mem_fundamentalDomain_iff.mpr
      ⟨hq, μ, hμ, (summable_mul_ringInverse_pow hq hr hfin hμ).hasSum⟩

/-- Over a complete normed commutative ring, `fundamentalDomain q 𝔑` is compact whenever `q`
is a unit with `‖Ring.inverse q‖ < 1` and `𝔑` is finite. -/
theorem isCompact_fundamentalDomain {q : H} {𝔑 : Set H} (hq : IsUnit q)
    (hr : ‖Ring.inverse q‖ < 1) (hfin : 𝔑.Finite) :
    IsCompact (fundamentalDomain q 𝔑) := by
  rcases 𝔑.eq_empty_or_nonempty with rfl | _
  · rw [fundamentalDomain_empty]
    exact isCompact_empty
  · let _ : Finite ↥𝔑 := hfin.to_subtype
    obtain ⟨M, _, hM⟩ := exists_nonneg_norm_bound_of_finite hfin
    let Φ : (ℕ → ↥𝔑) → H := fun μ ↦ ∑' i : ℕ, (μ i : H) * Ring.inverse (q ^ (i + 1))
    have hcont : Continuous Φ := by
      refine continuous_tsum
        (fun i ↦ (continuous_subtype_val.comp (continuous_apply i)).mul continuous_const)
        (summable_const_mul_pow_succ (norm_nonneg (Ring.inverse q)) hr M) fun i μ ↦ ?_
      exact norm_mul_ringInverse_pow_succ_le hq (hM (μ i).1 (μ i).2) i
    have hrange : Set.range Φ = fundamentalDomain q 𝔑 := by
      ext z
      rw [mem_fundamentalDomain_iff_tsum hq hr hfin, Set.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨μ, rfl⟩
        exact ⟨fun i ↦ (μ i : H), fun i ↦ (μ i).2, rfl⟩
      · rintro ⟨μ, hμ, rfl⟩
        exact ⟨fun i ↦ ⟨μ i, hμ i⟩, rfl⟩
    rw [← hrange]
    exact isCompact_range hcont

private lemma exists_fin_digits_and_quotient {R : Type*} [CommRing R] {q : R} {D : Set R}
    (hD : IsCompleteResidueSystem q D) :
    ∀ (n : ℕ) (α : R), ∃ (ν : Fin n → R) (ϑ : R),
      (∀ j : Fin n, ν j ∈ D) ∧ α = (∑ j : Fin n, ν j * q ^ (j : ℕ)) + q ^ n * ϑ
  | 0, α => ⟨Fin.elim0, α, fun j ↦ j.elim0, by simp⟩
  | n + 1, α => by
    obtain ⟨r₀, hr₀, β, hβ⟩ := hD.exists_mem_and_dvd_sub α
    obtain ⟨ν', ϑ, hν', hβ_eq⟩ := exists_fin_digits_and_quotient hD n β
    refine ⟨Fin.cons r₀ ν', ϑ, Fin.cases hr₀ hν', ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ]
    calc
      α = r₀ + q * β := by linear_combination hβ
      _ = r₀ + q * ((∑ j : Fin n, ν' j * q ^ (j : ℕ)) + q ^ n * ϑ) := by rw [hβ_eq]
      _ = r₀ + (∑ j : Fin n, ν' j * q ^ ((j : ℕ) + 1)) + q ^ (n + 1) * ϑ := by
          rw [mul_add, Finset.mul_sum]
          have hsum_eq :
              (∑ x : Fin n, q * (ν' x * q ^ (x : ℕ))) =
                ∑ x : Fin n, ν' x * q ^ ((x : ℕ) + 1) :=
            Finset.sum_congr rfl fun x _ ↦ by ring
          rw [hsum_eq]
          ring

/-- Over a complete normed commutative ring `H` with a closed subring `Z` admitting bounded-norm
approximation, if `(q, 𝔑)` is a number system in `Z` with `𝔑` finite, `q` a unit in `H`, and
`‖Ring.inverse (q : H)‖ < 1`, then every `z : H` decomposes as `z = ϑ + ς` with `ϑ ∈ Z` and
`ς ∈ fundamentalDomain (q : H) (Subtype.val '' 𝔑)`. -/
theorem exists_add_mem_fundamentalDomain
    {Z : Subring H} (hclosed : IsClosed (Z : Set H))
    (happrox : ∃ B : ℝ, ∀ w : H, ∃ υ ∈ Z, ‖w - υ‖ ≤ B)
    {q : Z} {𝔑 : Set Z} (hns : IsNumberSystem q 𝔑) (hfin : 𝔑.Finite)
    (hq : IsUnit (q : H)) (hr : ‖Ring.inverse (q : H)‖ < 1) (z : H) :
    ∃ ϑ ∈ Z, ∃ ς ∈ fundamentalDomain (q : H) (Subtype.val '' 𝔑), z = ϑ + ς := by
  classical
  set qH : H := (q : H)
  set qInv : H := Ring.inverse qH
  set 𝔑H : Set H := Subtype.val '' 𝔑
  have hfinH : 𝔑H.Finite := hfin.image Subtype.val
  have hqInv_mul : qInv * qH = 1 := Ring.inverse_mul_cancel qH hq
  have hpow_mul : ∀ m : ℕ, qInv ^ m * qH ^ m = 1 := fun m ↦ by
    rw [← mul_pow, hqInv_mul, one_pow]
  obtain ⟨B, hB⟩ := happrox
  obtain ⟨rStar, hrStar⟩ := hns.isCompleteResidueSystem.nonempty
  have hrStarH : (rStar : H) ∈ 𝔑H := ⟨rStar, hrStar, rfl⟩
  have hsum_star : Summable (fun j : ℕ ↦ (rStar : H) * Ring.inverse (qH ^ (j + 1))) :=
    summable_mul_ringInverse_pow hq hr hfinH fun _ ↦ hrStarH
  set cStar : H := ∑' j : ℕ, (rStar : H) * Ring.inverse (qH ^ (j + 1))
  have hstep : ∀ n : ℕ, ∃ (ϑ : Z) (ς : H) (δ : H),
      ς ∈ fundamentalDomain qH 𝔑H ∧ ‖δ‖ ≤ B ∧
      (ϑ : H) = z - ς + qInv ^ n * cStar - qInv ^ n * δ := by
    intro n
    obtain ⟨υH, hυZ, hδ_norm⟩ := hB (qH ^ n * z)
    let υ : Z := ⟨υH, hυZ⟩
    obtain ⟨ν, ϑ, hν, hυ_eq⟩ := exists_fin_digits_and_quotient hns.isCompleteResidueSystem n υ
    let μ : ℕ → H := fun i ↦
      if hi : i < n then (ν ⟨n - 1 - i, by omega⟩ : H) else (rStar : H)
    have hμ : ∀ i, μ i ∈ 𝔑H := by
      intro i
      dsimp only [μ]
      split_ifs with hi
      · exact ⟨ν ⟨n - 1 - i, by omega⟩, hν _, rfl⟩
      · exact hrStarH
    let f : ℕ → H := fun i ↦ μ i * Ring.inverse (qH ^ (i + 1))
    have hf : Summable f := summable_mul_ringInverse_pow hq hr hfinH hμ
    let ς : H := ∑' i : ℕ, f i
    have hς_mem : ς ∈ fundamentalDomain qH 𝔑H :=
      (mem_fundamentalDomain_iff_tsum hq hr hfinH).mpr ⟨μ, hμ, rfl⟩
    have htail : (∑' i : ℕ, f (i + n)) = qInv ^ n * cStar := by
      have hcongr : ∀ i : ℕ,
          f (i + n) = qInv ^ n * ((rStar : H) * Ring.inverse (qH ^ (i + 1))) := by
        intro i
        have hnotlt : ¬ (i + n < n) := by omega
        simp only [f, μ, hnotlt, ↓reduceDIte]
        rw [ringInverse_pow_of_isUnit hq (i + n + 1), ringInverse_pow_of_isUnit hq (i + 1)]
        have hexp : i + n + 1 = n + (i + 1) := by omega
        rw [hexp, pow_add]
        ring
      rw [tsum_congr hcongr, hsum_star.tsum_mul_left]
    have hhead : (∑ i ∈ Finset.range n, f i) =
        qInv ^ n * ∑ j : Fin n, (ν j : H) * qH ^ (j : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_bij (fun (i : Fin n) _ ↦ (⟨n - 1 - (i : ℕ), by omega⟩ : Fin n))
        (fun _ _ ↦ Finset.mem_univ _) (fun i₁ _ i₂ _ h ↦ ?_) (fun j _ ↦ ?_) (fun i _ ↦ ?_)
      · apply Fin.ext
        have hval := congrArg Fin.val h
        dsimp only at hval
        omega
      · refine ⟨⟨n - 1 - (j : ℕ), by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        dsimp only
        omega
      · let m : ℕ := (i : ℕ)
        have hi_lt : m < n := i.isLt
        simp only [f, μ, m, hi_lt, ↓reduceDIte]
        rw [ringInverse_pow_of_isUnit hq (m + 1)]
        have hexp : m + 1 + (n - 1 - m) = n := by omega
        have hqInv_n : qInv ^ n * qH ^ (n - 1 - m) = qInv ^ (m + 1) := by
          calc
            qInv ^ n * qH ^ (n - 1 - m)
              = qInv ^ (m + 1 + (n - 1 - m)) * qH ^ (n - 1 - m) := by rw [hexp]
            _ = qInv ^ (m + 1) * (qInv ^ (n - 1 - m) * qH ^ (n - 1 - m)) := by
                  rw [pow_add, mul_assoc]
            _ = qInv ^ (m + 1) := by rw [hpow_mul (n - 1 - m), mul_one]
        rw [← hqInv_n]
        ring
    have hς_split :
        ς = qInv ^ n * (∑ j : Fin n, (ν j : H) * qH ^ (j : ℕ)) + qInv ^ n * cStar := by
      change (∑' i : ℕ, f i) = _
      rw [← hf.sum_add_tsum_nat_add n, hhead, htail]
    have hυH_eq :
        (υ : H) = (∑ j : Fin n, (ν j : H) * qH ^ (j : ℕ)) + qH ^ n * (ϑ : H) := by
      have hmap := congrArg (Z.subtype : Z →+* H) hυ_eq
      simpa only [map_add, map_sum, map_mul, map_pow, Subring.subtype_apply] using hmap
    have hmul_υ :
        qInv ^ n * (υ : H) =
          qInv ^ n * (∑ j : Fin n, (ν j : H) * qH ^ (j : ℕ)) + (ϑ : H) := by
      rw [hυH_eq, mul_add, ← mul_assoc, hpow_mul n, one_mul]
    have hz_id : z = qInv ^ n * (υ : H) + qInv ^ n * (qH ^ n * z - (υ : H)) := by
      calc
        z = 1 * z := (one_mul z).symm
        _ = (qInv ^ n * qH ^ n) * z := by rw [hpow_mul n]
        _ = qInv ^ n * (qH ^ n * z) := by rw [mul_assoc]
        _ = qInv ^ n * ((υ : H) + (qH ^ n * z - (υ : H))) := by simp
        _ = qInv ^ n * (υ : H) + qInv ^ n * (qH ^ n * z - (υ : H)) := mul_add _ _ _
    refine ⟨ϑ, ς, qH ^ n * z - (υ : H), hς_mem, hδ_norm, ?_⟩
    linear_combination -hz_id - hmul_υ + hς_split
  choose ϑSeq ςSeq δSeq hς_mem hδ_norm hϑ_eq using hstep
  have hcomp : IsCompact (fundamentalDomain qH 𝔑H) :=
    isCompact_fundamentalDomain hq hr hfinH
  obtain ⟨ς, hς_in, φ, hφ_mono, hφ_tendsto⟩ := hcomp.tendsto_subseq hς_mem
  have hterm1 : Filter.Tendsto (fun k : ℕ ↦ qInv ^ (φ k) * cStar) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      ((tendsto_pow_zero_of_norm_lt_one hr).comp hφ_mono.tendsto_atTop).mul_const cStar
  have hterm2 :
      Filter.Tendsto (fun k : ℕ ↦ qInv ^ (φ k) * δSeq (φ k)) Filter.atTop (nhds 0) :=
    (tendsto_mul_zero_of_norm_le hr hδ_norm).comp hφ_mono.tendsto_atTop
  have hϑ_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ (ϑSeq (φ k) : H)) Filter.atTop (nhds (z - ς)) := by
    have heq : (fun k : ℕ ↦ (ϑSeq (φ k) : H)) =
        fun k ↦ (z - ςSeq (φ k)) + qInv ^ (φ k) * cStar - qInv ^ (φ k) * δSeq (φ k) :=
      funext fun k ↦ hϑ_eq (φ k)
    rw [heq]
    simpa using ((tendsto_const_nhds.sub hφ_tendsto).add hterm1).sub hterm2
  have hz_sub_mem : z - ς ∈ Z :=
    hclosed.mem_of_tendsto hϑ_tendsto (Filter.Eventually.of_forall fun k ↦ (ϑSeq (φ k)).2)
  exact ⟨z - ς, hz_sub_mem, ς, hς_in, by ring⟩

/-- Radix representation in `HasSum` form over a complete normed commutative ring `H` with a closed
bounded-approximation subring `Z` and number system `(q, 𝔑)` satisfying `𝔑.Finite`,
`IsUnit (q : H)`, and `‖Ring.inverse (q : H)‖ < 1`. -/
theorem exists_hasSum_radix
    {Z : Subring H} (hclosed : IsClosed (Z : Set H))
    (happrox : ∃ B : ℝ, ∀ w : H, ∃ υ ∈ Z, ‖w - υ‖ ≤ B)
    {q : Z} {𝔑 : Set Z} (hns : IsNumberSystem q 𝔑) (hfin : 𝔑.Finite)
    (hq : IsUnit (q : H)) (hr : ‖Ring.inverse (q : H)‖ < 1) (z : H) :
    ∃ (k : ℕ) (η : Fin (k + 1) → Z) (μ : ℕ → Z),
      (∀ j, η j ∈ 𝔑) ∧ (∀ i, μ i ∈ 𝔑) ∧
      HasSum (fun i : ℕ ↦ (μ i : H) * Ring.inverse ((q : H) ^ (i + 1)))
        (z - ∑ j : Fin (k + 1), (η j : H) * (q : H) ^ (j : ℕ)) := by
  obtain ⟨ϑH, hϑZ, ς, hς, rfl⟩ :=
    exists_add_mem_fundamentalDomain hclosed happrox hns hfin hq hr z
  let ϑ : Z := ⟨ϑH, hϑZ⟩
  obtain ⟨k, η, hη, hϑ_sum⟩ := hns.exists_sum_fin ϑ
  obtain ⟨_, μH, hμH, hsum⟩ := mem_fundamentalDomain_iff.mp hς
  have hμZ_mem : ∀ i, μH i ∈ Z := fun i ↦ by
    obtain ⟨m, _, hm⟩ := hμH i
    exact hm ▸ m.2
  let μ : ℕ → Z := fun i ↦ ⟨μH i, hμZ_mem i⟩
  have hμ_in : ∀ i, μ i ∈ 𝔑 := fun i ↦ by
    obtain ⟨m, hm, heq⟩ := hμH i
    have hsub : μ i = m := Subtype.ext heq.symm
    exact hsub ▸ hm
  have hϑH_sum : ϑH = ∑ j : Fin (k + 1), (η j : H) * (q : H) ^ (j : ℕ) := by
    have hmap := congrArg (Z.subtype : Z →+* H) hϑ_sum
    simpa only [map_sum, map_mul, map_pow, Subring.subtype_apply] using hmap
  refine ⟨k, η, μ, hη, hμ_in, ?_⟩
  rw [← hϑH_sum, add_sub_cancel_left]
  exact hsum

/-- Radix representation in `tsum` form over a complete normed commutative ring `H` with a closed
bounded-approximation subring `Z` and number system `(q, 𝔑)` satisfying `𝔑.Finite`,
`IsUnit (q : H)`, and `‖Ring.inverse (q : H)‖ < 1`. -/
theorem exists_tsum_radix
    {Z : Subring H} (hclosed : IsClosed (Z : Set H))
    (happrox : ∃ B : ℝ, ∀ w : H, ∃ υ ∈ Z, ‖w - υ‖ ≤ B)
    {q : Z} {𝔑 : Set Z} (hns : IsNumberSystem q 𝔑) (hfin : 𝔑.Finite)
    (hq : IsUnit (q : H)) (hr : ‖Ring.inverse (q : H)‖ < 1) (z : H) :
    ∃ (k : ℕ) (η : Fin (k + 1) → Z) (μ : ℕ → Z),
      (∀ j, η j ∈ 𝔑) ∧ (∀ i, μ i ∈ 𝔑) ∧
      Summable (fun i : ℕ ↦ (μ i : H) * Ring.inverse ((q : H) ^ (i + 1))) ∧
      z = (∑ j : Fin (k + 1), (η j : H) * (q : H) ^ (j : ℕ)) +
        ∑' i : ℕ, (μ i : H) * Ring.inverse ((q : H) ^ (i + 1)) := by
  obtain ⟨k, η, μ, hη, hμ, hsum⟩ :=
    exists_hasSum_radix hclosed happrox hns hfin hq hr z
  refine ⟨k, η, μ, hη, hμ, hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  ring

end NormedEngine

end Papers.arxiv_2207_00355
