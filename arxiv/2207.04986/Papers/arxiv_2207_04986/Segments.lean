module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, "Order-Invariance in the
   Two-Variable Fragment of First-Order Logic", arXiv:2207.04986,
   https://arxiv.org/abs/2207.04986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04986.Frequency
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card

/-!
# Segment Partition Interface, Recursive Segments, and `δ = 4k` Counterexample (`arXiv:2207.04986`)

This module defines the construction parameters, the symmetric `OrderedPairConstruction` interface
for Section 3.3 (`sec:orders`) of Julien Grange, *"Order-Invariance in the Two-Variable Fragment
of First-Order Logic"* (`arXiv:2207.04986`), Lemma `lem:envpres`, Lemma `lem:tppres`, the
recursive segment builders `leftSegData`/`rightSegData`, and the counterexample
`delta_four_k_overlap_counterexample` to the prose separation `δ = 4k`.
-/

public section

namespace Papers.arxiv_2207_04986

open FirstOrder Language Structure
open Cslib.Logic.FO Cslib.Logic.FO.Locality

universe u v w w'

/-! ### Construction parameters -/

/-- Number of scattered occurrences requested per frequent `k`-neighborhood type:
`2 * μ * (k + 1) * ((d + 1) ^ k)!` (`μ = 1` for `FO²`, `μ = max 1 m` for `C²`). -/
def pinCount (d k μ : ℕ) : ℕ :=
  2 * μ * (k + 1) * ((d + 1) ^ k).factorial

theorem pinCount_eq (d k μ : ℕ) :
    pinCount d k μ = 2 * μ * (k + 1) * ((d + 1) ^ k).factorial := by rfl

/-- Separation distance `δ = 6 * k + 1` guaranteeing strict disjointness of all left and right
segments `X₀, L₀^0, …, L₀^{2k}, R₀^{2k}, …, R₀^0` (strengthening the prose value `4 * k` in
eq. (2) of `arXiv:2207.04986`; see `delta_four_k_overlap_counterexample`). -/
def scatterDist (k : ℕ) : ℕ :=
  6 * k + 1

theorem scatterDist_eq (k : ℕ) : scatterDist k = 6 * k + 1 := by rfl

/-- Uniform upper bound on the cardinality of `S₀^{2k} ∪ N(S₀^{2k})`. -/
noncomputable def segmentClosureBound (L : Language.{u, v}) (d k μ : ℕ) : ℕ :=
  Nat.card (NeighType L d k) *
    (freqThresholdBound L d k (pinCount d k μ) (scatterDist k) + pinCount d k μ) *
    (d + 1) ^ (3 * k + 2)

theorem segmentClosureBound_eq (L : Language.{u, v}) (d k μ : ℕ) :
    segmentClosureBound L d k μ =
      Nat.card (NeighType L d k) *
        (freqThresholdBound L d k (pinCount d k μ) (scatterDist k) + pinCount d k μ) *
        (d + 1) ^ (3 * k + 2) := by rfl

/-- Uniform FO depth sufficient for neighborhood-count agreement up to `T`, small-model
isomorphism when `Freq = ∅`, and segment-closure transfer from `A₀` to `A₁`. -/
noncomputable def orderConstructionDepth (L : Language.{u, v})
    [Finite (Σ l, L.Relations l)] (d k μ : ℕ) : ℕ :=
  max (fHat L d k (freqThresholdBound L d k (pinCount d k μ) (scatterDist k)))
    (max (freqThresholdBound L d k (pinCount d k μ) (scatterDist k) *
          Nat.card (NeighType L d k) + 1)
      (segmentClosureBound L d k μ + maxRelArity L))

theorem orderConstructionDepth_eq (L : Language.{u, v})
    [Finite (Σ l, L.Relations l)] (d k μ : ℕ) :
    orderConstructionDepth L d k μ =
      max (fHat L d k (freqThresholdBound L d k (pinCount d k μ) (scatterDist k)))
        (max (freqThresholdBound L d k (pinCount d k μ) (scatterDist k) *
              Nat.card (NeighType L d k) + 1)
          (segmentClosureBound L d k μ + maxRelArity L)) := by rfl

theorem pow_le_pinCount {d k μ : ℕ} (hμ : 1 ≤ μ) :
    (d + 1) ^ k ≤ pinCount d k μ := by
  simp only [pinCount]
  have h1 : (d + 1) ^ k ≤ ((d + 1) ^ k).factorial := Nat.self_le_factorial _
  have h2 : 1 ≤ 2 * μ * (k + 1) := by
    have : 1 ≤ 2 * μ := by omega
    exact Nat.mul_pos this (Nat.succ_pos k)
  calc (d + 1) ^ k ≤ ((d + 1) ^ k).factorial := h1
    _ = 1 * ((d + 1) ^ k).factorial := (Nat.one_mul _).symm
    _ ≤ 2 * μ * (k + 1) * ((d + 1) ^ k).factorial := Nat.mul_le_mul_right _ h2

/-! ### Symmetric ordered-pair construction interface -/

/-- Symmetric segment partition, linear orders `<_0, <_1`, transfer isomorphisms `phi₀, phi₁`,
and universal pins on a pair `(A₀, A₁)` of degree-`≤ d` finite `L`-structures.

Segments are indexed left-to-right by `segIdx ∈ {0, …, 4k + 3}`:
* `0` denotes the rare segment `X`,
* `1 + j` (`0 ≤ j ≤ 2k`) denotes `L^j`,
* `2k + 2` denotes the middle segment `M`,
* `4k + 3 - j` (`0 ≤ j ≤ 2k`) denotes `R^j`. -/
structure OrderedPairConstruction {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] (d k μ : ℕ)
    (A₀ : FinStruct.{u, v, w} L) (hA₀ : HasDegreeLe d A₀)
    (A₁ : FinStruct.{u, v, w'} L) (hA₁ : HasDegreeLe d A₁) where
  /-- Constructed linear order `<_0` on `A₀`. -/
  lo₀ : LinearOrder A₀.carrier
  /-- Constructed linear order `<_1` on `A₁`. -/
  lo₁ : LinearOrder A₁.carrier
  /-- Common set `Freq` of frequent `k`-neighborhood types. -/
  freq : Set (NeighType L d k)
  freq_nonempty : freq.Nonempty
  /-- Segment index (`0` = `X₀`, `1 + j` = `L₀^j`, `2k + 2` = `M₀`, `4k + 3 - j` = `R₀^j`). -/
  segIdx₀ : A₀.carrier → ℕ
  /-- Segment index (`0` = `X₁`, `1 + j` = `L₁^j`, `2k + 2` = `M₁`, `4k + 3 - j` = `R₁^j`). -/
  segIdx₁ : A₁.carrier → ℕ
  segIdx₀_le : ∀ a, segIdx₀ a ≤ 4 * k + 3
  segIdx₁_le : ∀ b, segIdx₁ b ≤ 4 * k + 3
  segIdx₀_lt_imp_lt : ∀ a b, segIdx₀ a < segIdx₀ b → lo₀.lt a b
  segIdx₁_lt_imp_lt : ∀ a b, segIdx₁ a < segIdx₁ b → lo₁.lt a b
  /-- Border isomorphism `φ₀ : S₀^{2k} → S₁^{2k}` extended to `A₀ → A₁`. -/
  phi₀ : A₀.carrier → A₁.carrier
  /-- Inverse border isomorphism `φ₁ : S₁^{2k} → S₀^{2k}` extended to `A₁ → A₀`. -/
  phi₁ : A₁.carrier → A₀.carrier
  phi₀_segIdx : ∀ a, segIdx₀ a ≠ 2 * k + 2 → segIdx₁ (phi₀ a) = segIdx₀ a
  phi₁_segIdx : ∀ b, segIdx₁ b ≠ 2 * k + 2 → segIdx₀ (phi₁ b) = segIdx₁ b
  phi₁_phi₀ : ∀ a, segIdx₀ a ≠ 2 * k + 2 → phi₁ (phi₀ a) = a
  phi₀_phi₁ : ∀ b, segIdx₁ b ≠ 2 * k + 2 → phi₀ (phi₁ b) = b
  phi₀_relMap : ∀ {l : ℕ} (R : (relLang L).Relations l) (t : Fin l → A₀.carrier),
    (∀ i, segIdx₀ (t i) ≠ 2 * k + 2) →
    (@Structure.RelMap (relLang L) A₁.carrier (relStruct L A₁.carrier) l R (phi₀ ∘ t) ↔
      @Structure.RelMap (relLang L) A₀.carrier (relStruct L A₀.carrier) l R t)
  phi₀_lt_iff : ∀ a b, segIdx₀ a ≠ 2 * k + 2 → segIdx₀ b ≠ 2 * k + 2 →
    (lo₁.lt (phi₀ a) (phi₀ b) ↔ lo₀.lt a b)
  const_segIdx₀ : ∀ c : L.Constants, segIdx₀ (Structure.funMap c Fin.elim0) = 0
  const_segIdx₁ : ∀ c : L.Constants, segIdx₁ (Structure.funMap c Fin.elim0) = 0
  adj_seg₀ : ∀ {r : ℕ}, r < 2 * k → ∀ {a x : A₀.carrier},
    (segIdx₀ a ≤ 1 + r ∨ 4 * k + 3 - r ≤ segIdx₀ a) →
    (gaifmanGraph L A₀.carrier).Adj a x →
    (segIdx₀ x ≤ 1 + (r + 1) ∨ 4 * k + 3 - (r + 1) ≤ segIdx₀ x)
  adj_seg₁ : ∀ {r : ℕ}, r < 2 * k → ∀ {b y : A₁.carrier},
    (segIdx₁ b ≤ 1 + r ∨ 4 * k + 3 - r ≤ segIdx₁ b) →
    (gaifmanGraph L A₁.carrier).Adj b y →
    (segIdx₁ y ≤ 1 + (r + 1) ∨ 4 * k + 3 - (r + 1) ≤ segIdx₁ y)
  adj_rare₀ : ∀ {a x : A₀.carrier}, segIdx₀ a = 0 → (gaifmanGraph L A₀.carrier).Adj a x →
    segIdx₀ x ≤ 1
  adj_rare₁ : ∀ {b y : A₁.carrier}, segIdx₁ b = 0 → (gaifmanGraph L A₁.carrier).Adj b y →
    segIdx₁ y ≤ 1
  envIso_phi₀ : ∀ a : A₀.carrier,
    (segIdx₀ a ≤ 1 + k ∨ 4 * k + 3 - k ≤ segIdx₀ a) →
    IsOrderedEnvIso L k lo₀ lo₁ a (phi₀ a) phi₀
  envIso_phi₁ : ∀ b : A₁.carrier,
    (segIdx₁ b ≤ 1 + k ∨ 4 * k + 3 - k ≤ segIdx₁ b) →
    IsOrderedEnvIso L k lo₁ lo₀ b (phi₁ b) phi₁
  not_rare_mem_freq₀ : ∀ a : A₀.carrier, segIdx₀ a ≠ 0 → neighTypeOf k A₀ hA₀ a ∈ freq
  not_rare_mem_freq₁ : ∀ b : A₁.carrier, segIdx₁ b ≠ 0 → neighTypeOf k A₁ hA₁ b ∈ freq
  /-- Left universal pins in `L₀^j` (`0 ≤ j ≤ k`) realizing each frequent `k`-environment type. -/
  pinL₀ : Fin (k + 1) → (σ : EnvType L d k) → σ.toNeighType ∈ freq → Fin μ → A₀.carrier
  /-- Left universal pins in `L₁^j` (`0 ≤ j ≤ k`) realizing each frequent `k`-environment type. -/
  pinL₁ : Fin (k + 1) → (σ : EnvType L d k) → σ.toNeighType ∈ freq → Fin μ → A₁.carrier
  /-- Right universal pins in `R₀^j` (`0 ≤ j ≤ k`) realizing each frequent `k`-environment type. -/
  pinR₀ : Fin (k + 1) → (σ : EnvType L d k) → σ.toNeighType ∈ freq → Fin μ → A₀.carrier
  /-- Right universal pins in `R₁^j` (`0 ≤ j ≤ k`) realizing each frequent `k`-environment type. -/
  pinR₁ : Fin (k + 1) → (σ : EnvType L d k) → σ.toNeighType ∈ freq → Fin μ → A₁.carrier
  pinL₀_segIdx : ∀ j σ hσ t, segIdx₀ (pinL₀ j σ hσ t) = 1 + j.val
  pinL₁_segIdx : ∀ j σ hσ t, segIdx₁ (pinL₁ j σ hσ t) = 1 + j.val
  pinR₀_segIdx : ∀ j σ hσ t, segIdx₀ (pinR₀ j σ hσ t) = 4 * k + 3 - j.val
  pinR₁_segIdx : ∀ j σ hσ t, segIdx₁ (pinR₁ j σ hσ t) = 4 * k + 3 - j.val
  pinL₀_envType : ∀ j σ hσ t, envTypeOf k A₀ hA₀ lo₀ (pinL₀ j σ hσ t) = σ
  pinL₁_envType : ∀ j σ hσ t, envTypeOf k A₁ hA₁ lo₁ (pinL₁ j σ hσ t) = σ
  pinR₀_envType : ∀ j σ hσ t, envTypeOf k A₀ hA₀ lo₀ (pinR₀ j σ hσ t) = σ
  pinR₁_envType : ∀ j σ hσ t, envTypeOf k A₁ hA₁ lo₁ (pinR₁ j σ hσ t) = σ
  pinL₀_ball_one : 1 ≤ k → ∀ j σ hσ t x,
    x ∈ ball L (fun _ : Fin 1 => pinL₀ j σ hσ t) 1 → segIdx₀ x = 1 + j.val
  pinL₁_ball_one : 1 ≤ k → ∀ j σ hσ t x,
    x ∈ ball L (fun _ : Fin 1 => pinL₁ j σ hσ t) 1 → segIdx₁ x = 1 + j.val
  pinR₀_ball_one : 1 ≤ k → ∀ j σ hσ t x,
    x ∈ ball L (fun _ : Fin 1 => pinR₀ j σ hσ t) 1 → segIdx₀ x = 4 * k + 3 - j.val
  pinR₁_ball_one : 1 ≤ k → ∀ j σ hσ t x,
    x ∈ ball L (fun _ : Fin 1 => pinR₁ j σ hσ t) 1 → segIdx₁ x = 4 * k + 3 - j.val
  pinL₀_inj : ∀ j σ hσ, Function.Injective (pinL₀ j σ hσ)
  pinL₁_inj : ∀ j σ hσ, Function.Injective (pinL₁ j σ hσ)
  pinR₀_inj : ∀ j σ hσ, Function.Injective (pinR₀ j σ hσ)
  pinR₁_inj : ∀ j σ hσ, Function.Injective (pinR₁ j σ hσ)

namespace OrderedPairConstruction

variable {L : Language.{u, v}} [Finite L.Constants] [Finite (Σ l, L.Relations l)]
  {d k μ : ℕ} {A₀ : FinStruct.{u, v, w} L} {hA₀ : HasDegreeLe d A₀}
  {A₁ : FinStruct.{u, v, w'} L} {hA₁ : HasDegreeLe d A₁}

/-- The border segment `S₀^r = X₀ ∪ ⋃_{j ≤ r} (L₀^j ∪ R₀^j)` (`0 ≤ r ≤ 2k`). -/
@[expose] def seg₀ (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) (r : ℕ) : Set A₀.carrier :=
  {a | C.segIdx₀ a ≤ 1 + r ∨ 4 * k + 3 - r ≤ C.segIdx₀ a}

/-- The border segment `S₁^r = X₁ ∪ ⋃_{j ≤ r} (L₁^j ∪ R₁^j)` (`0 ≤ r ≤ 2k`). -/
@[expose] def seg₁ (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) (r : ℕ) : Set A₁.carrier :=
  {b | C.segIdx₁ b ≤ 1 + r ∨ 4 * k + 3 - r ≤ C.segIdx₁ b}

theorem mem_seg₀_iff (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) {r : ℕ} {a : A₀.carrier} :
    a ∈ C.seg₀ r ↔ C.segIdx₀ a ≤ 1 + r ∨ 4 * k + 3 - r ≤ C.segIdx₀ a := by rfl

theorem mem_seg₁_iff (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) {r : ℕ} {b : A₁.carrier} :
    b ∈ C.seg₁ r ↔ C.segIdx₁ b ≤ 1 + r ∨ 4 * k + 3 - r ≤ C.segIdx₁ b := by rfl

theorem seg₀_mono (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    {a : A₀.carrier} (ha : a ∈ C.seg₀ r₁) : a ∈ C.seg₀ r₂ := by
  rcases ha with h1 | h2
  · exact .inl (by omega)
  · exact .inr (by omega)

theorem seg₁_mono (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    {b : A₁.carrier} (hb : b ∈ C.seg₁ r₁) : b ∈ C.seg₁ r₂ := by
  rcases hb with h1 | h2
  · exact .inl (by omega)
  · exact .inr (by omega)

theorem segIdx₀_ne_middle_of_mem_seg₀ (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) {r : ℕ}
    (hr : r ≤ 2 * k) {a : A₀.carrier} (ha : a ∈ C.seg₀ r) : C.segIdx₀ a ≠ 2 * k + 2 := by
  rcases ha with h1 | h2 <;> omega

theorem segIdx₁_ne_middle_of_mem_seg₁ (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) {r : ℕ}
    (hr : r ≤ 2 * k) {b : A₁.carrier} (hb : b ∈ C.seg₁ r) : C.segIdx₁ b ≠ 2 * k + 2 := by
  rcases hb with h1 | h2 <;> omega

theorem phi₀_mem_seg₁ (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) {r : ℕ} (hr : r ≤ 2 * k)
    {a : A₀.carrier} (ha : a ∈ C.seg₀ r) : C.phi₀ a ∈ C.seg₁ r := by
  have hne := C.segIdx₀_ne_middle_of_mem_seg₀ hr ha
  rw [mem_seg₁_iff, C.phi₀_segIdx a hne]
  exact ha

theorem phi₁_mem_seg₀ (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) {r : ℕ} (hr : r ≤ 2 * k)
    {b : A₁.carrier} (hb : b ∈ C.seg₁ r) : C.phi₁ b ∈ C.seg₀ r := by
  have hne := C.segIdx₁_ne_middle_of_mem_seg₁ hr hb
  rw [mem_seg₀_iff, C.phi₁_segIdx b hne]
  exact hb

theorem phi₀_const (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) (c : L.Constants) :
    C.phi₀ (Structure.funMap c Fin.elim0) = Structure.funMap c Fin.elim0 := by
  have h0 : C.segIdx₀ (Structure.funMap c Fin.elim0) ≠ 2 * k + 2 := by
    rw [C.const_segIdx₀]; omega
  have hrel := C.phi₀_relMap (RelLangRel.const c) (fun _ : Fin 1 => Structure.funMap c Fin.elim0)
    (fun _ => h0)
  have hA : @Structure.RelMap (relLang L) A₀.carrier (relStruct L A₀.carrier) 1
      (RelLangRel.const c) (fun _ => Structure.funMap c Fin.elim0) :=
    (relStruct_relMap_const c _).2 rfl
  exact (relStruct_relMap_const c _).1 (hrel.2 hA)

theorem phi₁_const (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) (c : L.Constants) :
    C.phi₁ (Structure.funMap c Fin.elim0) = Structure.funMap c Fin.elim0 := by
  have h0 : C.segIdx₀ (Structure.funMap c Fin.elim0) ≠ 2 * k + 2 := by
    rw [C.const_segIdx₀]; omega
  rw [← C.phi₀_const c, C.phi₁_phi₀ _ h0]

theorem phi₁_relMap (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) {l : ℕ}
    (R : (relLang L).Relations l) (t : Fin l → A₁.carrier)
    (ht : ∀ i, C.segIdx₁ (t i) ≠ 2 * k + 2) :
    @Structure.RelMap (relLang L) A₀.carrier (relStruct L A₀.carrier) l R (C.phi₁ ∘ t) ↔
      @Structure.RelMap (relLang L) A₁.carrier (relStruct L A₁.carrier) l R t := by
  have h0 : ∀ i, C.segIdx₀ ((C.phi₁ ∘ t) i) ≠ 2 * k + 2 := fun i => by
    simp only [Function.comp_apply, C.phi₁_segIdx (t i) (ht i)]
    exact ht i
  have hcomp : C.phi₀ ∘ (C.phi₁ ∘ t) = t := funext fun i => C.phi₀_phi₁ (t i) (ht i)
  have h := C.phi₀_relMap R (C.phi₁ ∘ t) h0
  rw [hcomp] at h
  exact h.symm

theorem phi₁_lt_iff (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) {a b : A₁.carrier}
    (ha : C.segIdx₁ a ≠ 2 * k + 2) (hb : C.segIdx₁ b ≠ 2 * k + 2) :
    C.lo₀.lt (C.phi₁ a) (C.phi₁ b) ↔ C.lo₁.lt a b := by
  have ha' : C.segIdx₀ (C.phi₁ a) ≠ 2 * k + 2 := by rw [C.phi₁_segIdx a ha]; exact ha
  have hb' : C.segIdx₀ (C.phi₁ b) ≠ 2 * k + 2 := by rw [C.phi₁_segIdx b hb]; exact hb
  have h := C.phi₀_lt_iff (C.phi₁ a) (C.phi₁ b) ha' hb'
  rw [C.phi₀_phi₁ a ha, C.phi₀_phi₁ b hb] at h
  exact h.symm

/-- Swap `A₀` and `A₁` symmetrically in `OrderedPairConstruction`. -/
@[expose] def symm (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) :
    OrderedPairConstruction d k μ A₁ hA₁ A₀ hA₀ where
  lo₀ := C.lo₁
  lo₁ := C.lo₀
  freq := C.freq
  freq_nonempty := C.freq_nonempty
  segIdx₀ := C.segIdx₁
  segIdx₁ := C.segIdx₀
  segIdx₀_le := C.segIdx₁_le
  segIdx₁_le := C.segIdx₀_le
  segIdx₀_lt_imp_lt := C.segIdx₁_lt_imp_lt
  segIdx₁_lt_imp_lt := C.segIdx₀_lt_imp_lt
  phi₀ := C.phi₁
  phi₁ := C.phi₀
  phi₀_segIdx := C.phi₁_segIdx
  phi₁_segIdx := C.phi₀_segIdx
  phi₁_phi₀ := C.phi₀_phi₁
  phi₀_phi₁ := C.phi₁_phi₀
  phi₀_relMap := fun R t ht => C.phi₁_relMap R t ht
  phi₀_lt_iff := fun _ _ ha hb => C.phi₁_lt_iff ha hb
  const_segIdx₀ := C.const_segIdx₁
  const_segIdx₁ := C.const_segIdx₀
  adj_seg₀ := C.adj_seg₁
  adj_seg₁ := C.adj_seg₀
  adj_rare₀ := C.adj_rare₁
  adj_rare₁ := C.adj_rare₀
  envIso_phi₀ := C.envIso_phi₁
  envIso_phi₁ := C.envIso_phi₀
  not_rare_mem_freq₀ := C.not_rare_mem_freq₁
  not_rare_mem_freq₁ := C.not_rare_mem_freq₀
  pinL₀ := C.pinL₁
  pinL₁ := C.pinL₀
  pinR₀ := C.pinR₁
  pinR₁ := C.pinR₀
  pinL₀_segIdx := C.pinL₁_segIdx
  pinL₁_segIdx := C.pinL₀_segIdx
  pinR₀_segIdx := C.pinR₁_segIdx
  pinR₁_segIdx := C.pinR₀_segIdx
  pinL₀_envType := C.pinL₁_envType
  pinL₁_envType := C.pinL₀_envType
  pinR₀_envType := C.pinR₁_envType
  pinR₁_envType := C.pinR₀_envType
  pinL₀_ball_one := C.pinL₁_ball_one
  pinL₁_ball_one := C.pinL₀_ball_one
  pinR₀_ball_one := C.pinR₁_ball_one
  pinR₁_ball_one := C.pinR₀_ball_one
  pinL₀_inj := C.pinL₁_inj
  pinL₁_inj := C.pinL₀_inj
  pinR₀_inj := C.pinR₁_inj
  pinR₁_inj := C.pinR₀_inj

/-- **Lemma `lem:envpres` (`main.tex:839-842`)**: For every `a ∈ S₀^k`,
`envTypeOf k A₀ hA₀ lo₀ a = envTypeOf k A₁ hA₁ lo₁ (phi₀ a)`. -/
theorem envType_phi₀ (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) {a : A₀.carrier}
    (ha : a ∈ C.seg₀ k) :
    envTypeOf k A₀ hA₀ C.lo₀ a = envTypeOf k A₁ hA₁ C.lo₁ (C.phi₀ a) :=
  (envTypeOf_eq_iff k hA₀ C.lo₀ hA₁ C.lo₁ a (C.phi₀ a)).2
    (orderedEnvEquiv_iff.2 ⟨C.phi₀, C.envIso_phi₀ a ha⟩)

/-- **Lemma `lem:tppres` (`main.tex:851-854`)**: For all `a, b ∈ S₀^{2k}` (and in particular for
all `a, b ∈ S₀^k`), the pairs `(a, b)` in `(A₀, <_0)` and `(φ₀(a), φ₀(b))` in `(A₁, <_1)` satisfy
the exact same atomic formulas (including constants and `<`). -/
theorem constPartialIso_phi₀ (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁)
    {a b : A₀.carrier} (ha : C.segIdx₀ a ≠ 2 * k + 2) (hb : C.segIdx₀ b ≠ 2 * k + 2) :
    @ConstPartialIso (withOrder L) A₀.carrier A₁.carrier
      (orderedStructure C.lo₀) (orderedStructure C.lo₁) 2 ![a, b] ![C.phi₀ a, C.phi₀ b] := by
  let _ := orderedStructure (L := L) C.lo₀
  let _ := orderedStructure (L := L) C.lo₁
  have hval : ∀ u : VarOrConst (withOrder L) 2,
      C.segIdx₀ (evalVarOrConst (L := withOrder L) ![a, b] u) ≠ 2 * k + 2 ∧
      evalVarOrConst (L := withOrder L) ![C.phi₀ a, C.phi₀ b] u =
        C.phi₀ (evalVarOrConst (L := withOrder L) ![a, b] u) := by
    intro u
    cases u with
    | inl i =>
      simp only [evalVarOrConst_inl]
      match i with
      | ⟨0, _⟩ => exact ⟨ha, rfl⟩
      | ⟨1, _⟩ => exact ⟨hb, rfl⟩
    | inr c =>
      let c' : L.Constants := c
      rw [evalVarOrConst_inr, evalVarOrConst_inr]
      have h0 : @Structure.funMap (withOrder L) A₀.carrier (orderedStructure C.lo₀) 0 c Fin.elim0 =
          Structure.funMap (L := L) c' Fin.elim0 :=
        orderedStructure_funMap (L := L) C.lo₀ (n := 0) c' Fin.elim0
      have h1 : @Structure.funMap (withOrder L) A₁.carrier (orderedStructure C.lo₁) 0 c Fin.elim0 =
          Structure.funMap (L := L) c' Fin.elim0 :=
        orderedStructure_funMap (L := L) C.lo₁ (n := 0) c' Fin.elim0
      rw [h0, h1]
      exact ⟨by rw [C.const_segIdx₀ c']; omega, (C.phi₀_const c').symm⟩
  refine ⟨fun u₁ u₂ => ?_, fun R t => ?_⟩
  · have h1 := hval u₁
    have h2 := hval u₂
    rw [h1.2, h2.2]
    constructor
    · intro h; exact congrArg C.phi₀ h
    · intro h
      have h' := congrArg C.phi₁ h
      rwa [C.phi₁_phi₀ _ h1.1, C.phi₁_phi₀ _ h2.1] at h'
  · cases R with
    | base R' =>
      rw [orderedStructure_relMap_base C.lo₀, orderedStructure_relMap_base C.lo₁]
      have hcomp :
          (fun i => evalVarOrConst (L := withOrder L) ![C.phi₀ a, C.phi₀ b] (t i)) =
            C.phi₀ ∘ (fun i => evalVarOrConst (L := withOrder L) ![a, b] (t i)) :=
        funext fun i => (hval (t i)).2
      change @Structure.RelMap L A₀.carrier _ _ R'
          (fun i => evalVarOrConst (L := withOrder L) ![a, b] (t i)) ↔
        @Structure.RelMap L A₁.carrier _ _ R'
          (fun i => evalVarOrConst (L := withOrder L) ![C.phi₀ a, C.phi₀ b] (t i))
      rw [hcomp]
      have hrel := C.phi₀_relMap (RelLangRel.orig R')
        (fun i => evalVarOrConst (L := withOrder L) ![a, b] (t i)) (fun i => (hval (t i)).1)
      exact (relStruct_relMap_orig R' _).symm.trans (hrel.symm.trans
        (relStruct_relMap_orig R' _))
    | lt =>
      rw [orderedStructure_relMap_lt C.lo₀, orderedStructure_relMap_lt C.lo₁]
      simp only [Function.comp_apply]
      rw [(hval (t 0)).2, (hval (t 1)).2]
      exact (C.phi₀_lt_iff _ _ (hval (t 0)).1 (hval (t 1)).1).symm

/-- The `<_0`-minimal element of `A₀` lies in `S₀^0`, and `φ₀` maps it to the `<_1`-minimal
element of `A₁`. -/
theorem exists_min_in_seg₀_zero (C : OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) (hμ : 1 ≤ μ) :
    ∃ a₀ : A₀.carrier, a₀ ∈ C.seg₀ 0 ∧ (∀ x : A₀.carrier, C.lo₀.le a₀ x) ∧
      (∀ y : A₁.carrier, C.lo₁.le (C.phi₀ a₀) y) := by
  classical
  let _ := C.lo₀
  let _ := C.lo₁
  obtain ⟨τ, hτ⟩ := C.freq_nonempty
  obtain ⟨σ, hσ⟩ := exists_envType_toNeighType τ
  have hσ' : σ.toNeighType ∈ C.freq := hσ.symm ▸ hτ
  let u : A₀.carrier := C.pinL₀ 0 σ hσ' ⟨0, hμ⟩
  have hu_idx : C.segIdx₀ u = 1 := C.pinL₀_segIdx 0 σ hσ' ⟨0, hμ⟩
  let _ : Fintype A₀.carrier := Fintype.ofFinite _
  have huniv : (Finset.univ : Finset A₀.carrier).Nonempty := ⟨u, Finset.mem_univ u⟩
  let a₀ : A₀.carrier := Finset.min' Finset.univ huniv
  have ha₀_min : ∀ x : A₀.carrier, C.lo₀.le a₀ x := fun x =>
    Finset.min'_le Finset.univ x (Finset.mem_univ x)
  have ha₀_idx : C.segIdx₀ a₀ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hlt : C.lo₀.lt u a₀ := C.segIdx₀_lt_imp_lt u a₀ (by omega)
    exact not_lt_of_ge (ha₀_min u) hlt
  have ha₀_seg : a₀ ∈ C.seg₀ 0 := .inl ha₀_idx
  have ha₀_ne : C.segIdx₀ a₀ ≠ 2 * k + 2 := by omega
  refine ⟨a₀, ha₀_seg, ha₀_min, fun y => ?_⟩
  by_cases hy : C.segIdx₁ y = 2 * k + 2
  · have hlt_idx : C.segIdx₁ (C.phi₀ a₀) < C.segIdx₁ y := by
      rw [C.phi₀_segIdx a₀ ha₀_ne]; omega
    exact le_of_lt (C.segIdx₁_lt_imp_lt _ _ hlt_idx)
  · have hle := ha₀_min (C.phi₁ y)
    have h1 := C.phi₀_lt_iff (C.phi₁ y) a₀ (by rw [C.phi₁_segIdx y hy]; exact hy) ha₀_ne
    rw [C.phi₀_phi₁ y hy] at h1
    rw [← not_lt]
    intro hlt
    exact not_lt_of_ge hle (h1.1 hlt)

end OrderedPairConstruction

/-! ### Graph helpers and recursive segment builders -/

/-- If `edist a x ≤ s + 1`, then either `a = x` or there is a neighbor `z` of `a` with
`edist z x ≤ s`. -/
theorem exists_adj_of_edist_le_succ {V : Type w} {G : SimpleGraph V} {s : ℕ} {a x : V}
    (h : G.edist a x ≤ ((s + 1 : ℕ) : ℕ∞)) :
    a = x ∨ ∃ z : V, G.Adj a z ∧ G.edist z x ≤ s := by
  have hne : G.edist a x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have hlen : p.length ≤ s + 1 := by rw [← hp, Nat.cast_le] at h; exact h
  cases p with
  | nil => exact .inl rfl
  | @cons _ z _ haz rest =>
    rw [SimpleGraph.Walk.length_cons] at hlen
    exact .inr ⟨z, haz, (SimpleGraph.edist_le rest).trans
      (by exact_mod_cast (by omega : rest.length ≤ s))⟩

/-- Set-union cardinality bound for a union of radius-`r` balls around a subset `U`. -/
theorem biUnion_ball_ncard_le {L : Language.{u, v}} {d : ℕ} {A : FinStruct.{u, v, w} L}
    (hA : HasDegreeLe d A) (U : Set A.carrier) (r : ℕ) :
    (⋃ u ∈ U, ball L (fun _ : Fin 1 => u) r).ncard ≤ U.ncard * (d + 1) ^ r := by
  classical
  have hfinU : U.Finite := Set.toFinite U
  let Uf : Finset A.carrier := hfinU.toFinset
  have hmemUf : ∀ x, x ∈ Uf ↔ x ∈ U := fun x => hfinU.mem_toFinset
  have hU_eq : (⋃ u ∈ U, ball L (fun _ : Fin 1 => u) r) =
      ⋃ u ∈ Uf, ball L (fun _ : Fin 1 => u) r := by
    ext x; simp [hmemUf]
  have hcard : Uf.card = U.ncard := by
    rw [← Set.ncard_coe_finset Uf]; congr 1; ext x; exact hmemUf x
  rw [hU_eq, ← hcard]
  induction Uf using Finset.induction_on with
  | empty => simp
  | @insert u s hus ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hus, Nat.add_mul, Nat.one_mul]
    have h1 := Set.ncard_union_le (ball L (fun _ : Fin 1 => u) r)
      (⋃ v ∈ s, ball L (fun _ : Fin 1 => v) r)
    have h2 := ball_ncard_le hA u r
    omega

/-- Recursive construction of left segment prefixes `(NL^j, L^j, X ∪ ⋃_{m ≤ j} L^m)`. -/
def leftSegData {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (X : Set A.carrier) (UL : ℕ → Set A.carrier) :
    ℕ → Set A.carrier × Set A.carrier × Set A.carrier
  | 0 =>
    let NL0 : Set A.carrier := {x | x ∉ X ∧ ∃ u ∈ X, (gaifmanGraph L A.carrier).Adj u x}
    let L0 : Set A.carrier := NL0 ∪ UL 0
    (NL0, L0, X ∪ L0)
  | j + 1 =>
    let prev := leftSegData X UL j
    let prevL := prev.2.1
    let prevP := prev.2.2
    let NLj : Set A.carrier := {x | x ∉ prevP ∧ ∃ u ∈ prevL, (gaifmanGraph L A.carrier).Adj u x}
    let Lj : Set A.carrier := NLj ∪ UL (j + 1)
    (NLj, Lj, prevP ∪ Lj)

/-- Recursive construction of right segment prefixes `(NR^j, R^j, ⋃_{m ≤ j} R^m)`. -/
def rightSegData {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (UR : ℕ → Set A.carrier) :
    ℕ → Set A.carrier × Set A.carrier × Set A.carrier
  | 0 =>
    let R0 : Set A.carrier := UR 0
    (∅, R0, R0)
  | j + 1 =>
    let prev := rightSegData UR j
    let prevR := prev.2.1
    let prevP := prev.2.2
    let NRj : Set A.carrier := {x | x ∉ prevP ∧ ∃ u ∈ prevR, (gaifmanGraph L A.carrier).Adj u x}
    let Rj : Set A.carrier := NRj ∪ UR (j + 1)
    (NRj, Rj, prevP ∪ Rj)

theorem leftSeg_prefix_mono {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (X : Set A.carrier) (UL : ℕ → Set A.carrier) :
    ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → (leftSegData X UL j₁).2.2 ⊆ (leftSegData X UL j₂).2.2 := by
  intro j₁ j₂ h
  induction h with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => exact ih.trans Set.subset_union_left

theorem rightSeg_prefix_mono {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (UR : ℕ → Set A.carrier) :
    ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → (rightSegData UR j₁).2.2 ⊆ (rightSegData UR j₂).2.2 := by
  intro j₁ j₂ h
  induction h with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => exact ih.trans Set.subset_union_left

theorem leftSeg_X_subset {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (X : Set A.carrier) (UL : ℕ → Set A.carrier) (j : ℕ) :
    X ⊆ (leftSegData X UL j).2.2 :=
  Set.subset_union_left.trans (leftSeg_prefix_mono X UL (Nat.zero_le j))

theorem leftSeg_UL_subset {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (X : Set A.carrier) (UL : ℕ → Set A.carrier) (j : ℕ) :
    UL j ⊆ (leftSegData X UL j).2.2 := by
  cases j with
  | zero => exact Set.subset_union_right.trans Set.subset_union_right
  | succ j => exact Set.subset_union_right.trans Set.subset_union_right

theorem rightSeg_UR_subset {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (UR : ℕ → Set A.carrier) (j : ℕ) :
    UR j ⊆ (rightSegData UR j).2.2 := by
  cases j with
  | zero => exact Set.Subset.rfl
  | succ j => exact Set.subset_union_right.trans Set.subset_union_right

theorem leftSeg_L_subset_prefix {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (X : Set A.carrier) (UL : ℕ → Set A.carrier) (j : ℕ) :
    (leftSegData X UL j).2.1 ⊆ (leftSegData X UL j).2.2 := by
  cases j <;> exact Set.subset_union_right

theorem rightSeg_R_subset_prefix {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (UR : ℕ → Set A.carrier) (j : ℕ) :
    (rightSegData UR j).2.1 ⊆ (rightSegData UR j).2.2 := by
  cases j
  · exact Set.Subset.rfl
  · exact Set.subset_union_right

theorem leftSeg_adj_mem_zero {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (X : Set A.carrier) (UL : ℕ → Set A.carrier) {a x : A.carrier}
    (ha : a ∈ X) (hadj : (gaifmanGraph L A.carrier).Adj a x) :
    x ∈ (leftSegData X UL 0).2.2 := by
  by_cases hxX : x ∈ X
  · exact leftSeg_X_subset X UL 0 hxX
  · exact Set.subset_union_right (.inl ⟨hxX, a, ha, hadj⟩)

theorem leftSeg_adj_mem_succ {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (X : Set A.carrier) (UL : ℕ → Set A.carrier) :
    ∀ (j : ℕ) {a x : A.carrier},
      a ∈ (leftSegData X UL j).2.2 → (gaifmanGraph L A.carrier).Adj a x →
      x ∈ (leftSegData X UL (j + 1)).2.2
  | 0, a, x, ha, hadj => by
    rcases ha with haX | haL0
    · exact Set.subset_union_left (leftSeg_adj_mem_zero X UL haX hadj)
    · by_cases hxP0 : x ∈ (leftSegData X UL 0).2.2
      · exact Set.subset_union_left hxP0
      · exact Set.subset_union_right (.inl ⟨hxP0, a, haL0, hadj⟩)
  | j + 1, a, x, ha, hadj => by
    rcases ha with haP | haL
    · exact Set.subset_union_left (leftSeg_adj_mem_succ X UL j haP hadj)
    · by_cases hxP : x ∈ (leftSegData X UL (j + 1)).2.2
      · exact Set.subset_union_left hxP
      · exact Set.subset_union_right (.inl ⟨hxP, a, haL, hadj⟩)

theorem rightSeg_adj_mem_succ {L : Language.{u, v}} {A : FinStruct.{u, v, w} L}
    (UR : ℕ → Set A.carrier) :
    ∀ (j : ℕ) {a x : A.carrier},
      a ∈ (rightSegData UR j).2.2 → (gaifmanGraph L A.carrier).Adj a x →
      x ∈ (rightSegData UR (j + 1)).2.2
  | 0, a, x, ha, hadj => by
    by_cases hxP0 : x ∈ (rightSegData UR 0).2.2
    · exact Set.subset_union_left hxP0
    · exact Set.subset_union_right (.inl ⟨hxP0, a, ha, hadj⟩)
  | j + 1, a, x, ha, hadj => by
    rcases ha with haP | haR
    · exact Set.subset_union_left (rightSeg_adj_mem_succ UR j haP hadj)
    · by_cases hxP : x ∈ (rightSegData UR (j + 1)).2.2
      · exact Set.subset_union_left hxP
      · exact Set.subset_union_right (.inl ⟨hxP, a, haR, hadj⟩)

theorem leftSeg_dist_bound {L : Language.{u, v}} {A : FinStruct.{u, v, w} L} {k : ℕ}
    (B_rare : Set A.carrier) (PL : ℕ → Set A.carrier)
    (X : Set A.carrier) (hX : ∀ x ∈ X, ∃ b ∈ B_rare, (gaifmanGraph L A.carrier).edist b x ≤ k)
    (UL : ℕ → Set A.carrier)
    (hUL : ∀ j x, x ∈ UL j → ∃ p ∈ PL j, (gaifmanGraph L A.carrier).edist p x ≤ k) :
    ∀ j x, x ∈ (leftSegData X UL j).2.2 →
      (∃ b ∈ B_rare, (gaifmanGraph L A.carrier).edist b x ≤ ((k + 1 + j : ℕ) : ℕ∞)) ∨
      (∃ j₀ ≤ j, ∃ p ∈ PL j₀, (gaifmanGraph L A.carrier).edist p x ≤ ((k + (j - j₀) : ℕ) : ℕ∞))
  | 0, x, hx => by
    rcases hx with hxX | (⟨_, u, huX, hadj⟩ | hxU0)
    · left
      obtain ⟨b, hb, hdb⟩ := hX x hxX
      exact ⟨b, hb, hdb.trans (by exact_mod_cast (by omega : k ≤ k + 1 + 0))⟩
    · left
      obtain ⟨b, hb, hdb⟩ := hX u huX
      have h1 : (gaifmanGraph L A.carrier).edist u x ≤ 1 :=
        SimpleGraph.edist_le_one_iff_adj_or_eq.2 (.inl hadj)
      refine ⟨b, hb, ?_⟩
      calc (gaifmanGraph L A.carrier).edist b x
          ≤ (gaifmanGraph L A.carrier).edist b u + (gaifmanGraph L A.carrier).edist u x :=
            SimpleGraph.edist_triangle
        _ ≤ (k : ℕ∞) + 1 := add_le_add hdb h1
        _ = ((k + 1 + 0 : ℕ) : ℕ∞) := by push_cast; rfl
    · right
      obtain ⟨p, hp, hdp⟩ := hUL 0 x hxU0
      exact ⟨0, le_rfl, p, hp, by simpa using hdp⟩
  | j + 1, x, hx => by
    rcases hx with hxP | (⟨_, u, huL, hadj⟩ | hxU)
    · rcases leftSeg_dist_bound B_rare PL X hX UL hUL j x hxP with
          ⟨b, hb, hdb⟩ | ⟨j₀, hj₀, p, hp, hdp⟩
      · exact .inl ⟨b, hb, hdb.trans (by exact_mod_cast (by omega : k + 1 + j ≤ k + 1 + (j + 1)))⟩
      · exact .inr ⟨j₀, by omega, p, hp, hdp.trans
          (by exact_mod_cast (by omega : k + (j - j₀) ≤ k + (j + 1 - j₀)))⟩
    · have h1 : (gaifmanGraph L A.carrier).edist u x ≤ 1 :=
        SimpleGraph.edist_le_one_iff_adj_or_eq.2 (.inl hadj)
      rcases leftSeg_dist_bound B_rare PL X hX UL hUL j u (leftSeg_L_subset_prefix X UL j huL) with
          ⟨b, hb, hdb⟩ | ⟨j₀, hj₀, p, hp, hdp⟩
      · refine .inl ⟨b, hb, ?_⟩
        calc (gaifmanGraph L A.carrier).edist b x
            ≤ (gaifmanGraph L A.carrier).edist b u + (gaifmanGraph L A.carrier).edist u x :=
              SimpleGraph.edist_triangle
          _ ≤ ((k + 1 + j : ℕ) : ℕ∞) + 1 := add_le_add hdb h1
          _ = ((k + 1 + (j + 1) : ℕ) : ℕ∞) := by push_cast; rfl
      · refine .inr ⟨j₀, by omega, p, hp, ?_⟩
        calc (gaifmanGraph L A.carrier).edist p x
            ≤ (gaifmanGraph L A.carrier).edist p u + (gaifmanGraph L A.carrier).edist u x :=
              SimpleGraph.edist_triangle
          _ ≤ ((k + (j - j₀) : ℕ) : ℕ∞) + 1 := add_le_add hdp h1
          _ = ((k + (j + 1 - j₀) : ℕ) : ℕ∞) := by norm_cast; omega
    · right
      obtain ⟨p, hp, hdp⟩ := hUL (j + 1) x hxU
      exact ⟨j + 1, le_rfl, p, hp, by simpa using hdp⟩

theorem rightSeg_dist_bound {L : Language.{u, v}} {A : FinStruct.{u, v, w} L} {k : ℕ}
    (PR : ℕ → Set A.carrier) (UR : ℕ → Set A.carrier)
    (hUR : ∀ j x, x ∈ UR j → ∃ p ∈ PR j, (gaifmanGraph L A.carrier).edist p x ≤ k) :
    ∀ j x, x ∈ (rightSegData UR j).2.2 →
      ∃ j₀ ≤ j, ∃ p ∈ PR j₀, (gaifmanGraph L A.carrier).edist p x ≤ ((k + (j - j₀) : ℕ) : ℕ∞)
  | 0, x, hx => by
    obtain ⟨p, hp, hdp⟩ := hUR 0 x hx
    exact ⟨0, le_rfl, p, hp, by simpa using hdp⟩
  | j + 1, x, hx => by
    rcases hx with hxP | (⟨_, u, huR, hadj⟩ | hxU)
    · obtain ⟨j₀, hj₀, p, hp, hdp⟩ := rightSeg_dist_bound PR UR hUR j x hxP
      exact ⟨j₀, by omega, p, hp, hdp.trans
        (by exact_mod_cast (by omega : k + (j - j₀) ≤ k + (j + 1 - j₀)))⟩
    · have h1 : (gaifmanGraph L A.carrier).edist u x ≤ 1 :=
        SimpleGraph.edist_le_one_iff_adj_or_eq.2 (.inl hadj)
      obtain ⟨j₀, hj₀, p, hp, hdp⟩ :=
        rightSeg_dist_bound PR UR hUR j u (rightSeg_R_subset_prefix UR j huR)
      refine ⟨j₀, by omega, p, hp, ?_⟩
      calc (gaifmanGraph L A.carrier).edist p x
          ≤ (gaifmanGraph L A.carrier).edist p u + (gaifmanGraph L A.carrier).edist u x :=
            SimpleGraph.edist_triangle
        _ ≤ ((k + (j - j₀) : ℕ) : ℕ∞) + 1 := add_le_add hdp h1
        _ = ((k + (j + 1 - j₀) : ℕ) : ℕ∞) := by norm_cast; omega
    · obtain ⟨p, hp, hdp⟩ := hUR (j + 1) x hxU
      exact ⟨j + 1, le_rfl, p, hp, by simpa using hdp⟩

/-! ### Counterexample to the prose separation `δ = 4 * k` (`## Formalization Notes`) -/

/-- The 6-vertex path graph `P₆` used in `delta_four_k_overlap_counterexample`. -/
def pathSixGraph : SimpleGraph (Fin 6) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Concrete counterexample showing that the prose distance `δ = 4 * k` in eq. (2) of
`arXiv:2207.04986` (`main.tex:646,799,820`) does not force `NL₀^{2k}` and `UR₀^0` to be disjoint:
on the 6-vertex path graph `P₆` (`pathSixGraph`, degree `≤ 2`, `k = 1`, `δ = 4 * 1 = 4`), with
rare vertex `0` and right pin `5` at distance `5 > 4 = 4 * 1`, vertex `4` belongs both to `NL₀^2`
(distance `3 * k + 1 = 4` from `0`) and to `UR₀^0 = ball 1 5` (distance `k = 1` from `5`). -/
theorem delta_four_k_overlap_counterexample :
    (∀ v : Fin 6, (pathSixGraph.neighborSet v).ncard ≤ 2) ∧
    ((4 * 1 : ℕ) : ℕ∞) < pathSixGraph.edist 0 5 ∧
    ∃ v : Fin 6,
      pathSixGraph.edist 0 v ≤ ((3 * 1 + 1 : ℕ) : ℕ∞) ∧
      pathSixGraph.edist 5 v ≤ ((1 : ℕ) : ℕ∞) := by
  classical
  have hAdj : ∀ (a b : Fin 6), pathSixGraph.Adj a b ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val := fun _ _ => Iff.rfl
  refine ⟨?_, ?_, ⟨4, ?_, ?_⟩⟩
  · intro v
    have hsub : pathSixGraph.neighborSet v ⊆
        ({⟨v.val - 1, by omega⟩, ⟨min 5 (v.val + 1), by omega⟩} : Set (Fin 6)) := by
      intro w hw
      rw [SimpleGraph.mem_neighborSet, hAdj] at hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hw with h | h
      · right; apply Fin.ext; dsimp only; omega
      · left; apply Fin.ext; dsimp only; omega
    have hpair :
        ({⟨v.val - 1, by omega⟩, ⟨min 5 (v.val + 1), by omega⟩} : Set (Fin 6)).ncard ≤ 2 := by
      calc ({⟨v.val - 1, by omega⟩, ⟨min 5 (v.val + 1), by omega⟩} : Set (Fin 6)).ncard
          ≤ ({⟨min 5 (v.val + 1), by omega⟩} : Set (Fin 6)).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by rw [Set.ncard_singleton]
    exact (Set.ncard_le_ncard hsub).trans hpair
  · have hlower : ∀ {u v : Fin 6} (p : pathSixGraph.Walk u v), v.val - u.val ≤ p.length := by
      intro u v p
      induction p with
      | nil => simp
      | @cons x y z hxy rest ih =>
        rw [SimpleGraph.Walk.length_cons]
        have hstep := (hAdj x y).1 hxy
        omega
    rw [lt_iff_not_ge]
    intro hle
    have hne : pathSixGraph.edist 0 5 ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have hlen : p.length ≤ 4 := by rw [← hp, Nat.cast_le] at hle; exact hle
    have h5 := hlower p
    change 5 - 0 ≤ p.length at h5
    omega
  · have h01 : pathSixGraph.Adj 0 1 := .inl rfl
    have h12 : pathSixGraph.Adj 1 2 := .inl rfl
    have h23 : pathSixGraph.Adj 2 3 := .inl rfl
    have h34 : pathSixGraph.Adj 3 4 := .inl rfl
    let w : pathSixGraph.Walk 0 4 := .cons h01 (.cons h12 (.cons h23 (.cons h34 .nil)))
    exact (SimpleGraph.edist_le w).trans (by simp [w])
  · have h54 : pathSixGraph.Adj 5 4 := .inr rfl
    exact SimpleGraph.edist_le_one_iff_adj_or_eq.2 (.inl h54)

end Papers.arxiv_2207_04986
