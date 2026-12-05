module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Classical gases with singular densities", arXiv:2212.11902 (v1),
   https://arxiv.org/abs/2212.11902. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11902.PhaseSpace

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Polish

/-!
# Finite Plato Space `Π_0(ℝ^d_0 × ℝ^d)`, Subspaces, and Function/Measure Spaces

This module formalizes Definitions 3.1–3.3 of *Classical gases with singular densities*
(`arXiv:2212.11902v1`):

- `FinitePlatoSpace d` (`Π_0(ℝ^d_0 × ℝ^d)`): finite pinpointed configurations with the
  disjoint-union quotient topology from `Σ n, PinpointedTuple d n`, continuity of `toPlato`,
  equality of the disjoint-union Borel σ-algebra with the vague subspace σ-algebra pulled back
  from `PlatoSpace d`, and `StandardBorelSpace` structure (Definition 3.1).
- Subspaces and decompositions (Definition 3.2): `platoNPoint`, `platoSupportedIn`,
  `IsBoundedFinitePlatoSet`, and partition identities.
- Function and measure spaces (Definition 3.3): `IsBoundedLocalSupportPi` (`B_ls(Π_0)`),
  `IsLocallySupportedPi` (`B^0_ls(Π_0)`), `IsBoundedBoundedSupportPi` (`B_bs(Π_0)`), and
  `IsLocallyFiniteMeasurePi0` (`ℳ_lf(Π_0)`).

## Source correspondence

- `main.tex` (`arXiv:2212.11902v1`, Section 3.1, lines 458–510).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped CompactlySupported ENNReal NNReal

namespace Papers.arxiv_2212_11902

private lemma plato_finite_inter {d : ℕ} (γ : PlatoSpace d) {Λ : Set (PhaseSpace d)}
    (hΛ : IsBounded Λ) : (γ.pts ∩ Λ).Finite :=
  PlatoSpace.pts_def γ ▸ γ.toConfig.finite_inter hΛ

private lemma plato_isPinpointed {d : ℕ} (γ : PlatoSpace d) ⦃p₁⦄ (h₁ : p₁ ∈ γ.pts) ⦃p₂⦄
    (h₂ : p₂ ∈ γ.pts) (hx : p₁.2 = p₂.2) : p₁.1 = p₂.1 :=
  isPinpointed_iff.mp γ.isPinpointed (PlatoSpace.pts_def γ ▸ h₁) (PlatoSpace.pts_def γ ▸ h₂) hx

private lemma coe_configToLocallyFiniteMeasure {d : ℕ} (γ : ConfigSpace d) :
    ((configToLocallyFiniteMeasure γ : LocallyFiniteMeasure (PhaseSpace d)) :
      Measure (PhaseSpace d)) = γ.toMeasure := by
  rw [configToLocallyFiniteMeasure_def]; rfl

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Finite Plato space `Π_0(ℝ^d_0 × ℝ^d)` and its disjoint-union topology -/

section FinitePlatoSpace

/-- The **finite Plato space** `Π_0(ℝ^d_0 × ℝ^d)` of finite pinpointed configurations in
`ℝ^d_0 × ℝ^d` (Definition 3.1). -/
@[ext]
structure FinitePlatoSpace (d : ℕ) where
  /-- Underlying Plato configuration in `Π(ℝ^d_0 × ℝ^d)`. -/
  toPlato : PlatoSpace d
  /-- Proof that the configuration has finitely many points. -/
  finite_pts : toPlato.pts.Finite

/-- Ordered `n`-tuples in `ℝ^d_0 × ℝ^d` with pairwise distinct spatial positions. -/
abbrev PinpointedTuple (d n : ℕ) :=
  {u : Fin n → PhaseSpace d // Function.Injective (fun i ↦ (u i).2)}

namespace FinitePlatoSpace

variable {d : ℕ}

/-- Coercion from `FinitePlatoSpace d` to `PlatoSpace d` is injective. -/
theorem toPlato_injective : Injective (FinitePlatoSpace.toPlato (d := d)) := fun _ _ h ↦
  FinitePlatoSpace.ext h

/-- Underlying finite point set `γ.pts ⊆ ℝ^d_0 × ℝ^d`. -/
def pts (γ : FinitePlatoSpace d) : Set (PhaseSpace d) := γ.toPlato.pts

theorem pts_def (γ : FinitePlatoSpace d) : γ.pts = γ.toPlato.pts := (rfl)

/-- Extensionality for `FinitePlatoSpace d` via underlying point sets. -/
theorem ext_pts {γ₁ γ₂ : FinitePlatoSpace d} (h : γ₁.pts = γ₂.pts) : γ₁ = γ₂ :=
  FinitePlatoSpace.ext (PlatoSpace.ext_pts h)

/-- Every finite Plato configuration is pinpointed. -/
theorem isPinpointed (γ : FinitePlatoSpace d) : IsPinpointed γ.toPlato.toConfig :=
  γ.toPlato.isPinpointed

/-- Underlying `Finset (PhaseSpace d)` of a finite Plato configuration. -/
def toFinset (γ : FinitePlatoSpace d) : Finset (PhaseSpace d) := γ.finite_pts.toFinset

theorem toFinset_def (γ : FinitePlatoSpace d) : γ.toFinset = γ.finite_pts.toFinset := (rfl)
@[simp, grind =] theorem coe_toFinset (γ : FinitePlatoSpace d) :
    (γ.toFinset : Set (PhaseSpace d)) = γ.pts := γ.finite_pts.coe_toFinset
@[simp, grind =] theorem mem_toFinset {γ : FinitePlatoSpace d} {p : PhaseSpace d} :
    p ∈ γ.toFinset ↔ p ∈ γ.pts := γ.finite_pts.mem_toFinset

/-- `FinitePlatoSpace.toFinset` is injective. -/
theorem toFinset_injective : Injective (FinitePlatoSpace.toFinset (d := d)) := fun _ _ h ↦
  ext_pts (by rw [← coe_toFinset, ← coe_toFinset, h])

/-- Extensionality for `FinitePlatoSpace d` via `toFinset`. -/
theorem ext_toFinset {γ₁ γ₂ : FinitePlatoSpace d} (h : γ₁.toFinset = γ₂.toFinset) : γ₁ = γ₂ :=
  toFinset_injective h

/-- Number of particles `|γ|` in a finite Plato configuration. -/
def card (γ : FinitePlatoSpace d) : ℕ := γ.toFinset.card

theorem card_def (γ : FinitePlatoSpace d) : γ.card = γ.toFinset.card := (rfl)

/-- `γ.card` agrees with `γ.pts.ncard`. -/
theorem card_eq_ncard (γ : FinitePlatoSpace d) : γ.card = γ.pts.ncard := by
  rw [card_def, ← Set.ncard_coe_finset, coe_toFinset]

/-- Construct a finite Plato configuration from a pinpointed `Finset (PhaseSpace d)`. -/
def ofFinset (s : Finset (PhaseSpace d))
    (hs : ∀ ⦃p₁⦄, p₁ ∈ s → ∀ ⦃p₂⦄, p₂ ∈ s → p₁.2 = p₂.2 → p₁.1 = p₂.1) : FinitePlatoSpace d :=
  ⟨⟨⟨(s : Set _), IsLocallyFiniteSet.of_finite s.finite_toSet⟩,
    isPlatoConfig_of_finite (isPinpointed_iff.mpr fun _ h₁ _ h₂ hx ↦ hs h₁ h₂ hx) s.finite_toSet⟩,
    by rw [PlatoSpace.pts_def]; exact s.finite_toSet⟩

@[simp, grind =] theorem pts_ofFinset (s : Finset (PhaseSpace d))
    (hs : ∀ ⦃p₁⦄, p₁ ∈ s → ∀ ⦃p₂⦄, p₂ ∈ s → p₁.2 = p₂.2 → p₁.1 = p₂.1) :
    (ofFinset s hs).pts = (s : Set (PhaseSpace d)) := by rw [pts_def, PlatoSpace.pts_def]; rfl
@[simp, grind =] theorem toFinset_ofFinset (s : Finset (PhaseSpace d))
    (hs : ∀ ⦃p₁⦄, p₁ ∈ s → ∀ ⦃p₂⦄, p₂ ∈ s → p₁.2 = p₂.2 → p₁.1 = p₂.1) :
    (ofFinset s hs).toFinset = s := by ext p; simp
@[simp, grind =] theorem card_ofFinset (s : Finset (PhaseSpace d))
    (hs : ∀ ⦃p₁⦄, p₁ ∈ s → ∀ ⦃p₂⦄, p₂ ∈ s → p₁.2 = p₂.2 → p₁.1 = p₂.1) :
    (ofFinset s hs).card = s.card := by rw [card_def, toFinset_ofFinset]

/-- The empty finite Plato configuration. -/
def empty : FinitePlatoSpace d := ⟨PlatoSpace.empty, by simp⟩

instance instInhabited : Inhabited (FinitePlatoSpace d) := ⟨empty⟩

@[simp, grind =] theorem toPlato_empty :
    (empty : FinitePlatoSpace d).toPlato = PlatoSpace.empty := (rfl)
@[simp, grind =] theorem pts_empty : (empty : FinitePlatoSpace d).pts = ∅ := by
  rw [pts_def, toPlato_empty, PlatoSpace.pts_empty]
@[simp, grind =] theorem toFinset_empty : (empty : FinitePlatoSpace d).toFinset = ∅ := by
  ext p; simp
@[simp, grind =] theorem card_empty : (empty : FinitePlatoSpace d).card = 0 := by
  rw [card_def, toFinset_empty, Finset.card_empty]

/-- A finite Plato configuration has cardinality `0` iff it is empty. -/
theorem card_eq_zero_iff {γ : FinitePlatoSpace d} : γ.card = 0 ↔ γ = empty := by
  rw [card_def, Finset.card_eq_zero]
  exact ⟨fun h ↦ ext_toFinset (h.trans toFinset_empty.symm), fun h ↦ h ▸ toFinset_empty⟩

/-- Singleton finite Plato configuration `{(v, x)}`. -/
def singleton (p : PhaseSpace d) : FinitePlatoSpace d := ⟨PlatoSpace.singleton p, by simp⟩

@[simp, grind =] theorem toPlato_singleton (p : PhaseSpace d) :
    (singleton p).toPlato = PlatoSpace.singleton p := (rfl)
@[simp, grind =] theorem pts_singleton (p : PhaseSpace d) : (singleton p).pts = {p} := by
  rw [pts_def, toPlato_singleton, PlatoSpace.pts_singleton]
@[simp, grind =] theorem toFinset_singleton (p : PhaseSpace d) : (singleton p).toFinset = {p} := by
  ext q; simp
@[simp, grind =] theorem card_singleton (p : PhaseSpace d) : (singleton p).card = 1 := by
  rw [card_def, toFinset_singleton, Finset.card_singleton]

/-- Window restriction `γ ∩ Λ` on `FinitePlatoSpace d`. -/
def window (Λ : Set (PhaseSpace d)) (γ : FinitePlatoSpace d) : FinitePlatoSpace d :=
  ⟨γ.toPlato.window Λ, by simpa using γ.finite_pts.inter_of_left Λ⟩

@[simp, grind =] theorem toPlato_window (Λ : Set (PhaseSpace d)) (γ : FinitePlatoSpace d) :
    (γ.window Λ).toPlato = γ.toPlato.window Λ := (rfl)
@[simp, grind =] theorem pts_window (Λ : Set (PhaseSpace d)) (γ : FinitePlatoSpace d) :
    (γ.window Λ).pts = γ.pts ∩ Λ := by
  rw [pts_def, toPlato_window, PlatoSpace.pts_window, pts_def]

/-- Window restriction to a subset `s ⊆ γ.toFinset` recovers `s`. -/
theorem toFinset_window_of_subset {γ : FinitePlatoSpace d} {s : Finset (PhaseSpace d)}
    (hs : s ⊆ γ.toFinset) : (γ.window (s : Set (PhaseSpace d))).toFinset = s := by
  ext p; simp only [mem_toFinset, pts_window, mem_inter_iff, Finset.mem_coe,
    and_iff_right_iff_imp]; exact fun hp ↦ mem_toFinset.mp (hs hp)

/-- Window restriction to `γ.pts` is the identity. -/
theorem window_self (γ : FinitePlatoSpace d) : γ.window γ.pts = γ := ext_pts (by simp)

/-- Pinpointed union of two finite Plato configurations with compatible velocities on shared
spatial positions. -/
def union (γ₁ γ₂ : FinitePlatoSpace d)
    (h : ∀ ⦃p₁⦄, p₁ ∈ γ₁.pts → ∀ ⦃p₂⦄, p₂ ∈ γ₂.pts → p₁.2 = p₂.2 → p₁.1 = p₂.1) :
    FinitePlatoSpace d := by
  classical
  exact ofFinset (γ₁.toFinset ∪ γ₂.toFinset) fun p₁ hp₁ p₂ hp₂ hx ↦ by
    simp only [Finset.mem_union, mem_toFinset] at hp₁ hp₂
    rcases hp₁ with hp₁ | hp₁ <;> rcases hp₂ with hp₂ | hp₂
    · exact plato_isPinpointed γ₁.toPlato hp₁ hp₂ hx
    · exact h hp₁ hp₂ hx
    · exact (h hp₂ hp₁ hx.symm).symm
    · exact plato_isPinpointed γ₂.toPlato hp₁ hp₂ hx

@[simp, grind =] theorem pts_union (γ₁ γ₂ : FinitePlatoSpace d)
    (h : ∀ ⦃p₁⦄, p₁ ∈ γ₁.pts → ∀ ⦃p₂⦄, p₂ ∈ γ₂.pts → p₁.2 = p₂.2 → p₁.1 = p₂.1) :
    (union γ₁ γ₂ h).pts = γ₁.pts ∪ γ₂.pts := by classical ext p; simp [union]

end FinitePlatoSpace

/-- Map an ordered pinpointed `n`-tuple to its `n`-point configuration in `Π_0(ℝ^d_0 × ℝ^d)`. -/
def tupleToFinitePlato {d : ℕ} (n : ℕ) (u : PinpointedTuple d n) : FinitePlatoSpace d := by
  classical
  exact FinitePlatoSpace.ofFinset (Finset.univ.image u.1) fun p₁ hp₁ p₂ hp₂ hx ↦ by
    rcases Finset.mem_image.mp hp₁ with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨j, -, rfl⟩
    rw [u.2 hx]

/-- Every `PinpointedTuple d n` is injective as a function `Fin n → PhaseSpace d`. -/
theorem PinpointedTuple.injective {d n : ℕ} (u : PinpointedTuple d n) : Injective u.1 :=
  fun _ _ h ↦ u.2 (congrArg Prod.snd h)

@[simp, grind =] theorem pts_tupleToFinitePlato {d n : ℕ} (u : PinpointedTuple d n) :
    (tupleToFinitePlato n u).pts = range u.1 := by classical ext p; simp [tupleToFinitePlato]

@[simp, grind =] theorem toFinset_tupleToFinitePlato {d n : ℕ} (u : PinpointedTuple d n) :
    (tupleToFinitePlato n u).toFinset = by classical exact Finset.univ.image u.1 := by
  classical
  ext p
  simp only [FinitePlatoSpace.mem_toFinset, pts_tupleToFinitePlato, mem_range,
    Finset.mem_image, Finset.mem_univ, true_and]

@[simp, grind =] theorem card_tupleToFinitePlato {d n : ℕ} (u : PinpointedTuple d n) :
    (tupleToFinitePlato n u).card = n := by
  classical
  change (FinitePlatoSpace.ofFinset (Finset.univ.image u.1) _).card = n
  rw [FinitePlatoSpace.card_ofFinset, Finset.card_image_of_injective _ u.injective,
    Finset.card_univ, Fintype.card_fin]

private def permAct {d n : ℕ} (σ : Equiv.Perm (Fin n)) (u : PinpointedTuple d n) :
    PinpointedTuple d n :=
  ⟨u.1 ∘ σ, fun _ _ h ↦ σ.injective (u.2 h)⟩

private lemma continuous_permAct {d n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Continuous (permAct (d := d) (n := n) σ) :=
  (continuous_pi fun i ↦ (continuous_apply (σ i)).comp
    (continuous_subtype_val : Continuous (Subtype.val : PinpointedTuple d n → _))).subtype_mk _

private lemma tupleToFinitePlato_eq_iff {d n : ℕ} {u v : PinpointedTuple d n} :
    tupleToFinitePlato n u = tupleToFinitePlato n v ↔
      ∃ σ : Equiv.Perm (Fin n), permAct σ u = v := by
  refine ⟨fun heq ↦ ?_, fun ⟨σ, h⟩ ↦ h ▸ FinitePlatoSpace.ext_pts
    (by simp only [pts_tupleToFinitePlato, permAct, σ.surjective.range_comp])⟩
  have hrange : range u.1 = range v.1 := by
    simpa only [pts_tupleToFinitePlato] using congrArg FinitePlatoSpace.pts heq
  let eu := Equiv.ofInjective u.1 u.injective
  let ev := Equiv.ofInjective v.1 v.injective
  let eeq : range v.1 ≃ range u.1 :=
    { toFun := fun x ↦ ⟨x.1, hrange.symm ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hrange ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨(ev.trans eeq).trans eu.symm, Subtype.ext (funext fun i ↦ ?_)⟩
  exact congrArg Subtype.val (eu.apply_symm_apply ⟨v.1 i, hrange.symm ▸ mem_range_self i⟩)

/-- Every `n`-point finite Plato configuration is represented by a `PinpointedTuple d n`. -/
theorem exists_tupleToFinitePlato {d : ℕ} (γ : FinitePlatoSpace d) :
    ∃ u : PinpointedTuple d γ.card, tupleToFinitePlato γ.card u = γ := by
  let e : Fin γ.card ≃ γ.toFinset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, FinitePlatoSpace.card_def])).symm
  refine ⟨⟨fun i ↦ (e i).1, fun i j hx ↦ e.injective (Subtype.ext (Prod.ext
    (plato_isPinpointed γ.toPlato (FinitePlatoSpace.mem_toFinset.mp (e i).2)
      (FinitePlatoSpace.mem_toFinset.mp (e j).2) hx) hx))⟩, FinitePlatoSpace.ext_pts ?_⟩
  rw [pts_tupleToFinitePlato]; ext p; simp only [mem_range, ← FinitePlatoSpace.mem_toFinset]
  exact ⟨by rintro ⟨i, rfl⟩; exact (e i).2,
    fun hp ↦ ⟨e.symm ⟨p, hp⟩, congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)⟩⟩

/-- Total surjection `Σ n, PinpointedTuple d n → FinitePlatoSpace d`. -/
def sigmaToFinitePlato {d : ℕ} (x : Σ n : ℕ, PinpointedTuple d n) : FinitePlatoSpace d :=
  tupleToFinitePlato x.1 x.2

/-- `sigmaToFinitePlato` is surjective. -/
theorem sigmaToFinitePlato_surjective {d : ℕ} : Surjective (sigmaToFinitePlato (d := d)) :=
  fun γ ↦ let ⟨u, hu⟩ := exists_tupleToFinitePlato γ; ⟨⟨γ.card, u⟩, hu⟩

namespace FinitePlatoSpace

variable {d : ℕ}

/-- Disjoint-union quotient topology on `FinitePlatoSpace d` (Definition 3.1). -/
instance instTopologicalSpace : TopologicalSpace (FinitePlatoSpace d) :=
  TopologicalSpace.coinduced (sigmaToFinitePlato (d := d)) inferInstance

/-- Openness in `FinitePlatoSpace d` is checked slice-by-slice on `PinpointedTuple d n`. -/
theorem isOpen_iff {U : Set (FinitePlatoSpace d)} :
    IsOpen U ↔ ∀ n : ℕ, IsOpen (tupleToFinitePlato n ⁻¹' U) := by
  change IsOpen (sigmaToFinitePlato ⁻¹' U) ↔ _; rw [isOpen_sigma_iff]; rfl

@[fun_prop] theorem continuous_tupleToFinitePlato (n : ℕ) :
    Continuous (tupleToFinitePlato (d := d) n) :=
  continuous_def.mpr fun _ hU ↦ isOpen_iff.mp hU n

@[fun_prop] theorem continuous_sigmaToFinitePlato : Continuous (sigmaToFinitePlato (d := d)) :=
  continuous_coinduced_rng

/-- Continuity out of `FinitePlatoSpace d` is equivalent to continuity on each slice. -/
theorem continuous_iff_comp_tuple {α : Type*} [TopologicalSpace α] {f : FinitePlatoSpace d → α} :
    Continuous f ↔ ∀ n : ℕ, Continuous (f ∘ tupleToFinitePlato n) := by
  simp only [continuous_def, isOpen_iff, preimage_comp]
  exact ⟨fun h n U hU ↦ h U hU n, fun h U hU n ↦ h n U hU⟩

/-- Each `tupleToFinitePlato n` is an open map onto `FinitePlatoSpace d`. -/
theorem isOpenMap_tupleToFinitePlato (n : ℕ) : IsOpenMap (tupleToFinitePlato (d := d) n) := by
  intro V hV; rw [isOpen_iff]; intro m
  by_cases hmn : m = n
  · subst hmn
    have hpre : tupleToFinitePlato m ⁻¹' (tupleToFinitePlato m '' V) =
        ⋃ σ : Equiv.Perm (Fin m), permAct σ ⁻¹' V := by
      ext u; simp only [mem_preimage, mem_image, mem_iUnion]
      refine ⟨fun ⟨v, hv, hvu⟩ ↦ let ⟨σ, hσ⟩ := tupleToFinitePlato_eq_iff.mp hvu.symm
          ⟨σ, hσ.symm ▸ hv⟩,
        fun ⟨σ, hσ⟩ ↦ ⟨permAct σ u, hσ, tupleToFinitePlato_eq_iff.mpr
          ⟨σ⁻¹, Subtype.ext (funext fun i ↦ by simp [permAct])⟩⟩⟩
    rw [hpre]; exact isOpen_iUnion fun σ ↦ hV.preimage (continuous_permAct σ)
  · rw [show tupleToFinitePlato m ⁻¹' (tupleToFinitePlato n '' V) = ∅ by
      ext u; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro v _ hvu; have hc := congrArg FinitePlatoSpace.card hvu
      simp only [card_tupleToFinitePlato] at hc; exact hmn hc.symm]
    exact isOpen_empty

/-- `sigmaToFinitePlato` is an open map. -/
theorem isOpenMap_sigmaToFinitePlato : IsOpenMap (sigmaToFinitePlato (d := d)) := fun W hW ↦ by
  rw [show sigmaToFinitePlato '' W = ⋃ n : ℕ, tupleToFinitePlato n '' (Sigma.mk n ⁻¹' W) by
    ext γ; simp only [mem_image, mem_iUnion, mem_preimage, Sigma.exists]; rfl]
  exact isOpen_iUnion fun n ↦ isOpenMap_tupleToFinitePlato n _ (isOpen_sigma_iff.mp hW n)

/-- `FinitePlatoSpace d` is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology (FinitePlatoSpace d) := by
  obtain ⟨B, hBc, -, hBb⟩ := TopologicalSpace.exists_countable_basis (Σ n : ℕ, PinpointedTuple d n)
  let B' : Set (Set (FinitePlatoSpace d)) := (fun U ↦ sigmaToFinitePlato '' U) '' B
  have hbasis : IsTopologicalBasis B' := isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨U, hUB, rfl⟩; exact isOpenMap_sigmaToFinitePlato U (hBb.isOpen hUB))
    (fun γ V hγV hVo ↦ by
      obtain ⟨x, rfl⟩ := sigmaToFinitePlato_surjective γ
      obtain ⟨U, hUB, hxU, hUV⟩ :=
        hBb.mem_nhds_iff.mp ((hVo.preimage continuous_sigmaToFinitePlato).mem_nhds hγV)
      exact ⟨_, ⟨U, hUB, rfl⟩, mem_image_of_mem _ hxU, image_subset_iff.mpr hUV⟩)
  exact ⟨⟨B', hBc.image _, hbasis.eq_generateFrom⟩⟩

/-- Continuous inclusion `toPlato : Π_0(ℝ^d_0 × ℝ^d) → Π(ℝ^d_0 × ℝ^d)` into the vague topology. -/
@[fun_prop]
theorem continuous_toPlato : Continuous (FinitePlatoSpace.toPlato (d := d)) := by
  rw [continuous_iff_comp_tuple]; intro n
  rw [PlatoSpace.isEmbedding_toLocallyFiniteMeasure.continuous_iff]
  have hind : IsInducing
      (fun (ν : LocallyFiniteMeasure (PhaseSpace d)) (f : C_c(PhaseSpace d, ℝ)) ↦
        ∫ x, f x ∂(ν : Measure (PhaseSpace d))) := ⟨rfl⟩
  rw [hind.continuous_iff, continuous_pi_iff]; intro f
  have heq : (fun u : PinpointedTuple d n ↦
      ∫ x, f x ∂(configToLocallyFiniteMeasure (tupleToFinitePlato n u).toPlato.toConfig :
        Measure (PhaseSpace d))) = fun u ↦ ∑ i : Fin n, f (u.1 i) := funext fun u ↦ by
    rw [coe_configToLocallyFiniteMeasure,
      PointConfig.integral_toMeasure (f := f) _ f.continuous.measurable f.integrable]
    have hpts : (tupleToFinitePlato n u).toPlato.toConfig.pts = range u.1 := by
      rw [← PlatoSpace.pts_def, ← pts_def, pts_tupleToFinitePlato]
    let e : Fin n ≃ (tupleToFinitePlato n u).toPlato.toConfig.pts :=
      (Equiv.ofInjective u.1 u.injective).trans
        { toFun := fun x ↦ ⟨x.1, hpts.symm ▸ x.2⟩
          invFun := fun x ↦ ⟨x.1, hpts ▸ x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [← Equiv.tsum_eq e, tsum_fintype]; rfl
  change Continuous fun u : PinpointedTuple d n ↦
    ∫ x, f x ∂(configToLocallyFiniteMeasure (tupleToFinitePlato n u).toPlato.toConfig :
      Measure (PhaseSpace d))
  rw [heq]
  exact continuous_sum_finset _ fun i _ ↦ f.continuous.comp ((continuous_apply i).comp
    (continuous_subtype_val : Continuous (Subtype.val : PinpointedTuple d n → _)))

/-- `FinitePlatoSpace d` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (FinitePlatoSpace d) :=
  T2Space.of_injective_continuous toPlato_injective continuous_toPlato

/-- Borel measurable space structure on `FinitePlatoSpace d`. -/
instance instMeasurableSpace : MeasurableSpace (FinitePlatoSpace d) := borel (FinitePlatoSpace d)

/-- `FinitePlatoSpace d` is a `BorelSpace`. -/
instance instBorelSpace : BorelSpace (FinitePlatoSpace d) := ⟨rfl⟩

@[fun_prop] theorem measurable_toPlato : Measurable (FinitePlatoSpace.toPlato (d := d)) :=
  continuous_toPlato.measurable

private lemma isOpen_pinpointedTuple (d n : ℕ) :
    IsOpen {u : Fin n → PhaseSpace d | Function.Injective (fun i ↦ (u i).2)} := by
  rw [show {u : Fin n → PhaseSpace d | Function.Injective (fun i ↦ (u i).2)} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {u : Fin n → PhaseSpace d | (u i).2 ≠ (u j).2} by
    ext u; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun hinj i j hij h ↦ hij (hinj h), fun h i j h' ↦ by_contra fun hij ↦ h i j hij h'⟩]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_ne_fun (continuous_snd.comp (continuous_apply i))
      (continuous_snd.comp (continuous_apply j))

private lemma polishSpace_sigmaPinpointedTuple (d : ℕ) :
    PolishSpace (Σ n : ℕ, PinpointedTuple d n) := by
  have : CompleteSpace (PuncturedEuclidean d) := inferInstance
  have : PolishSpace (PuncturedEuclidean d) := inferInstance
  have : PolishSpace (PhaseSpace d) := inferInstance
  have (n : ℕ) : PolishSpace (PinpointedTuple d n) := (isOpen_pinpointedTuple d n).polishSpace
  infer_instance

private lemma borelSpace_sigmaPinpointedTuple (d : ℕ) :
    BorelSpace (Σ n : ℕ, PinpointedTuple d n) := by
  refine ⟨le_antisymm (fun s hs ↦ ?_) (MeasurableSpace.generateFrom_le fun U hU ↦ ?_)⟩
  · change MeasurableSet[⨅ n : ℕ, MeasurableSpace.map (Sigma.mk n) inferInstance] s at hs
    rw [MeasurableSpace.measurableSet_iInf] at hs
    rw [show s = ⋃ n : ℕ, Sigma.mk n '' (Sigma.mk n ⁻¹' s) by
      ext ⟨n, u⟩; simp only [mem_iUnion, mem_image, mem_preimage]
      exact ⟨fun h ↦ ⟨n, u, h, rfl⟩, by rintro ⟨m, v, hv, hmv⟩; rwa [← hmv]⟩]
    refine (borel _).measurableSet_iUnion _ fun n ↦ ?_
    have hpre : MeasurableSet[MeasurableSpace.comap (Sigma.mk n) (borel _)] (Sigma.mk n ⁻¹' s) := by
      rw [← borel_comap, Topology.IsOpenEmbedding.sigmaMk.isInducing.eq_induced.symm,
        ← BorelSpace.measurable_eq]; exact MeasurableSpace.map_def.mp (hs n)
    rcases hpre with ⟨t, ht, hts⟩
    rw [← hts, image_preimage_eq_inter_range]
    exact @MeasurableSet.inter _ (borel _) _ _ ht
      (MeasurableSpace.measurableSet_generateFrom isOpen_range_sigmaMk)
  · change MeasurableSet[⨅ n : ℕ, MeasurableSpace.map (Sigma.mk n) inferInstance] U
    rw [MeasurableSpace.measurableSet_iInf]
    intro n
    exact MeasurableSpace.map_def.mpr (isOpen_sigma_iff.mp hU n).measurableSet

/-- The Borel σ-algebra on `FinitePlatoSpace d` is the pushforward along `sigmaToFinitePlato`. -/
theorem map_sigmaToFinitePlato_borel :
    MeasurableSpace.map (sigmaToFinitePlato (d := d))
      (inferInstance : MeasurableSpace (Σ n : ℕ, PinpointedTuple d n)) =
      (instMeasurableSpace (d := d)) := by
  have := polishSpace_sigmaPinpointedTuple d
  have := borelSpace_sigmaPinpointedTuple d
  simpa only [instMeasurableSpace] using
    continuous_sigmaToFinitePlato.map_eq_borel sigmaToFinitePlato_surjective

/-- Borel measurability in `FinitePlatoSpace d` is checked slice-by-slice. -/
theorem measurableSet_iff_preimage_tuple {s : Set (FinitePlatoSpace d)} :
    MeasurableSet s ↔ ∀ n : ℕ, MeasurableSet (tupleToFinitePlato n ⁻¹' s) := by
  have h1 : MeasurableSet s ↔ MeasurableSet (sigmaToFinitePlato ⁻¹' s) := by
    rw [← map_sigmaToFinitePlato_borel]; rfl
  rw [h1, MeasurableSpace.measurableSet_iInf]; rfl

/-- Measurability out of `FinitePlatoSpace d` is checked slice-by-slice. -/
theorem measurable_iff_comp_tuple {α : Type*} [MeasurableSpace α] {f : FinitePlatoSpace d → α} :
    Measurable f ↔ ∀ n : ℕ, Measurable (f ∘ tupleToFinitePlato n) := by
  simp only [Measurable, measurableSet_iff_preimage_tuple, preimage_comp]
  exact ⟨fun h n U hU ↦ h hU n, fun h U hU n ↦ h n hU⟩

/-- The set `{γ : PlatoSpace d | γ.pts.Finite}` is Borel measurable in `PlatoSpace d`. -/
theorem measurableSet_finite_pts_plato (d : ℕ) :
    MeasurableSet {γ : PlatoSpace d | γ.pts.Finite} := by
  rw [show {γ : PlatoSpace d | γ.pts.Finite} = {γ : PlatoSpace d | γ.toConfig.toMeasure univ < ⊤}
    by ext γ; simp only [mem_ofPred_eq, PointConfig.toMeasure_apply _ MeasurableSet.univ,
      inter_univ, PlatoSpace.pts_def, ENat.toENNReal_lt_top, Set.encard_lt_top_iff]]
  exact measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp
    (PointConfig.measurable_toMeasure.comp PlatoSpace.measurable_toConfig)) measurable_const

/-- `FinitePlatoSpace.toPlato` is a measurable embedding into `PlatoSpace d`. -/
theorem measurableEmbedding_toPlato : MeasurableEmbedding (FinitePlatoSpace.toPlato (d := d)) := by
  have := polishSpace_sigmaPinpointedTuple d; have := borelSpace_sigmaPinpointedTuple d
  have hrange : range (FinitePlatoSpace.toPlato (d := d)) = {γ : PlatoSpace d | γ.pts.Finite} :=
    Set.ext fun γ ↦ ⟨by rintro ⟨ξ, rfl⟩; exact ξ.finite_pts, fun h ↦ ⟨⟨γ, h⟩, rfl⟩⟩
  have hf_meas : Measurable (FinitePlatoSpace.toPlato ∘ sigmaToFinitePlato (d := d)) :=
    measurable_toPlato.comp continuous_sigmaToFinitePlato.measurable
  have hf_range : range (FinitePlatoSpace.toPlato ∘ sigmaToFinitePlato (d := d)) =
      {γ : PlatoSpace d | γ.pts.Finite} := by
    rw [range_comp, sigmaToFinitePlato_surjective.range_eq, image_univ, hrange]
  refine ⟨toPlato_injective, measurable_toPlato, fun s hs ↦ ?_⟩
  have hmem : MeasurableSet ((toPlato '' s) ∩ range (toPlato ∘ sigmaToFinitePlato (d := d))) := by
    rw [← hf_meas.measurableSet_preimage_iff_inter_range
      (hf_range.symm ▸ measurableSet_finite_pts_plato d), preimage_comp,
      toPlato_injective.preimage_image]
    exact continuous_sigmaToFinitePlato.measurable hs
  rwa [inter_eq_left.mpr (by rw [hf_range, ← hrange]; exact image_subset_range _ _)] at hmem

/-- The Borel σ-algebra of the disjoint-union topology on `FinitePlatoSpace d` coincides with the
vague subspace σ-algebra pulled back along `toPlato : Π_0 → Π`. -/
theorem borel_finitePlatoSpace_eq_comap_toPlato :
    (instMeasurableSpace (d := d)) = MeasurableSpace.comap (toPlato (d := d)) inferInstance :=
  measurableEmbedding_toPlato.comap_eq.symm

/-- Measurable equivalence `FinitePlatoSpace d ≃ᵐ {γ : PlatoSpace d // γ.pts.Finite}`. -/
def measurableEquivSubtype : FinitePlatoSpace d ≃ᵐ {γ : PlatoSpace d // γ.pts.Finite} where
  toFun γ := ⟨γ.toPlato, γ.finite_pts⟩
  invFun γ := ⟨γ.1, γ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_toPlato.subtype_mk
  measurable_invFun := by
    rw [measurable_iff_comap_le, borel_finitePlatoSpace_eq_comap_toPlato,
      MeasurableSpace.comap_comp]
    exact measurable_subtype_coe.comap_le

/-- `FinitePlatoSpace d` is a `StandardBorelSpace`. -/
instance instStandardBorelSpace : StandardBorelSpace (FinitePlatoSpace d) := by
  obtain ⟨τ, hB, hP⟩ := ((measurableSet_finite_pts_plato d).standardBorel).polish
  let e := measurableEquivSubtype (d := d)
  let τp : TopologicalSpace (FinitePlatoSpace d) := TopologicalSpace.induced e τ
  exact ⟨⟨τp, @MeasurableEmbedding.borelSpace _ _ _ τp _ τ hB e e.measurableEmbedding ⟨rfl⟩,
    @Equiv.polishSpace_induced _ _ τ hP e.toEquiv⟩⟩

/-- Subconfiguration of an ordered pinpointed `n`-tuple indexed by a subset `s ⊆ Fin n`. -/
def tupleSub {n : ℕ} (s : Finset (Fin n)) (u : PinpointedTuple d n) : FinitePlatoSpace d :=
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  tupleToFinitePlato s.card
    ⟨fun j ↦ u.1 (e j).1, fun _ _ hx ↦ e.injective (Subtype.ext (u.2 hx))⟩

/-- Continuity of `tupleSub s` on `PinpointedTuple d n`. -/
@[fun_prop] theorem continuous_tupleSub {n : ℕ} (s : Finset (Fin n)) :
    Continuous (tupleSub (d := d) (n := n) s) := by
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  exact (continuous_tupleToFinitePlato s.card).comp ((continuous_pi fun j ↦
    (continuous_apply (e j).1).comp
      (continuous_subtype_val : Continuous (Subtype.val : PinpointedTuple d n → _))).subtype_mk _)

/-- Windowing `tupleToFinitePlato n u` by `s.image u.1` equals `tupleSub s u`. -/
theorem window_image_tupleToFinitePlato {n : ℕ} (s : Finset (Fin n))
    (u : PinpointedTuple d n) : by
      classical
      exact (tupleToFinitePlato n u).window (s.image u.1 : Set (PhaseSpace d)) = tupleSub s u := by
  classical
  apply ext_pts
  rw [pts_window, pts_tupleToFinitePlato, Finset.coe_image,
    inter_eq_right.mpr (image_subset_range _ _), tupleSub, pts_tupleToFinitePlato]
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  ext p; simp only [mem_image, Finset.mem_coe, mem_range]
  exact ⟨by rintro ⟨i, hi, rfl⟩; exact ⟨e.symm ⟨i, hi⟩, congrArg (fun x : s ↦ u.1 x.1)
      (e.apply_symm_apply ⟨i, hi⟩)⟩, by rintro ⟨j, rfl⟩; exact ⟨(e j).1, (e j).2, rfl⟩⟩

/-- Windowing a Plato configuration to a bounded set `Λ` produces a finite Plato configuration. -/
def windowToFinite (Λ : Set (PhaseSpace d)) (hΛb : IsBounded Λ) (γ : PlatoSpace d) :
    FinitePlatoSpace d :=
  ⟨γ.window Λ, by rw [PlatoSpace.pts_window]; exact plato_finite_inter γ hΛb⟩

@[simp, grind =] theorem toPlato_windowToFinite (Λ : Set (PhaseSpace d)) (hΛb : IsBounded Λ)
    (γ : PlatoSpace d) : (windowToFinite Λ hΛb γ).toPlato = γ.window Λ := (rfl)
@[simp, grind =] theorem pts_windowToFinite (Λ : Set (PhaseSpace d)) (hΛb : IsBounded Λ)
    (γ : PlatoSpace d) : (windowToFinite Λ hΛb γ).pts = γ.pts ∩ Λ := by
  rw [pts_def, toPlato_windowToFinite, PlatoSpace.pts_window]

@[fun_prop] theorem measurable_windowToFinite {Λ : Set (PhaseSpace d)} (hΛb : IsBounded Λ)
    (hΛm : MeasurableSet Λ) : Measurable (windowToFinite Λ hΛb) := by
  rw [measurable_iff_comap_le, borel_finitePlatoSpace_eq_comap_toPlato, MeasurableSpace.comap_comp]
  exact (PlatoSpace.measurable_window hΛm).comap_le

end FinitePlatoSpace

end FinitePlatoSpace

/-! ### 2. Subspaces and decompositions of `Π_0(ℝ^d_0 × ℝ^d)` (Definition 3.2) -/

section Subspaces

/-- The `n`-point configuration slice `Π_0^{(n)}(ℝ^d_0 × ℝ^d) = {γ ∈ Π_0 | |γ| = n}`. -/
def platoNPoint (d n : ℕ) : Set (FinitePlatoSpace d) := {γ | γ.card = n}

/-- The set `Π_0(Λ) = {γ ∈ Π_0 | γ ⊆ Λ}` of finite configurations supported in `Λ`. -/
def platoSupportedIn (d : ℕ) (Λ : Set (PhaseSpace d)) : Set (FinitePlatoSpace d) :=
  {γ | γ.pts ⊆ Λ}

@[simp, grind =] theorem mem_platoNPoint {d n : ℕ} {γ : FinitePlatoSpace d} :
    γ ∈ platoNPoint d n ↔ γ.card = n := Iff.rfl
@[simp, grind =] theorem mem_platoSupportedIn {d : ℕ} {Λ : Set (PhaseSpace d)}
    {γ : FinitePlatoSpace d} : γ ∈ platoSupportedIn d Λ ↔ γ.pts ⊆ Λ := Iff.rfl

/-- Each slice `Π_0^{(n)}` is open in `FinitePlatoSpace d`. -/
theorem isOpen_platoNPoint (d n : ℕ) : IsOpen (platoNPoint d n) := by
  rw [FinitePlatoSpace.isOpen_iff]; intro m
  by_cases hmn : m = n
  · subst hmn; simp [show tupleToFinitePlato m ⁻¹' platoNPoint d m = univ by ext; simp]
  · simp [show tupleToFinitePlato m ⁻¹' platoNPoint d n = ∅ by ext; simp [hmn]]

/-- Each slice `Π_0^{(n)}` is Borel measurable in `FinitePlatoSpace d`. -/
theorem measurableSet_platoNPoint (d n : ℕ) : MeasurableSet (platoNPoint d n) :=
  (isOpen_platoNPoint d n).measurableSet

/-- For every Borel set `Λ ⊆ ℝ^d_0 × ℝ^d`, `Π_0(Λ)` is Borel measurable in `Π_0`. -/
theorem measurableSet_platoSupportedIn {d : ℕ} {Λ : Set (PhaseSpace d)} (hΛ : MeasurableSet Λ) :
    MeasurableSet (platoSupportedIn d Λ) := by
  rw [FinitePlatoSpace.measurableSet_iff_preimage_tuple]; intro n
  rw [show tupleToFinitePlato n ⁻¹' platoSupportedIn d Λ =
      ⋂ i : Fin n, {u : PinpointedTuple d n | u.1 i ∈ Λ} by
    ext u; simp only [mem_preimage, mem_platoSupportedIn, pts_tupleToFinitePlato, range_subset_iff,
      mem_iInter, mem_ofPred_eq]]
  exact MeasurableSet.iInter fun i ↦ hΛ.preimage ((continuous_apply i).comp
    (continuous_subtype_val : Continuous (Subtype.val : PinpointedTuple d n → _))).measurable

/-- Bounded Borel sets `ℬ_b(Π_0(ℝ^d_0 × ℝ^d))` (Definition 3.2(3)). -/
def IsBoundedFinitePlatoSet {d : ℕ} (A : Set (FinitePlatoSpace d)) : Prop :=
  MeasurableSet A ∧ ∃ Λ : Set (PhaseSpace d), IsCompact Λ ∧
    ∃ N : ℕ, A ⊆ ⋃ n ≤ N, platoNPoint d n ∩ platoSupportedIn d Λ

@[simp, grind =]
theorem isBoundedFinitePlatoSet_iff {d : ℕ} {A : Set (FinitePlatoSpace d)} :
    IsBoundedFinitePlatoSet A ↔
      MeasurableSet A ∧ ∃ Λ : Set (PhaseSpace d), IsCompact Λ ∧
        ∃ N : ℕ, A ⊆ ⋃ n ≤ N, platoNPoint d n ∩ platoSupportedIn d Λ := Iff.rfl

/-- Decomposition `Π_0 = ⋃_n Π_0^{(n)}` (Definition 3.2). -/
theorem iUnion_platoNPoint (d : ℕ) : (⋃ n : ℕ, platoNPoint d n) = univ := by ext γ; simp

/-- Pairwise disjointness of the slices `Π_0^{(n)}` (Definition 3.2). -/
theorem pairwise_disjoint_platoNPoint (d : ℕ) : Pairwise (Disjoint on platoNPoint d) :=
  fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦ hmn (hm.symm.trans hn)

/-- Covering `Π_0 = ⋃_{Λ compact} Π_0(Λ)` (Definition 3.2). -/
theorem iUnion_platoSupportedIn_compact (d : ℕ) :
    (⋃ (Λ : Set (PhaseSpace d)) (_ : IsCompact Λ), platoSupportedIn d Λ) = univ :=
  Set.ext fun γ ↦ by
    simp only [mem_iUnion, mem_univ, iff_true, mem_platoSupportedIn]
    exact ⟨γ.pts, γ.finite_pts.isCompact, Subset.rfl⟩

/-- Covering `Π_0 = ⋃_{Λ ∈ ℬ_c} Π_0(Λ)` over relatively compact Borel sets (Definition 3.2). -/
theorem iUnion_platoSupportedIn_relCompact (d : ℕ) :
    (⋃ (Λ : Set (PhaseSpace d)) (_ : MeasurableSet Λ ∧ IsCompact (closure Λ)),
      platoSupportedIn d Λ) = univ :=
  Set.ext fun γ ↦ by
    have h := γ.finite_pts
    simp only [mem_iUnion, mem_univ, iff_true, mem_platoSupportedIn]
    exact ⟨γ.pts, ⟨h.isClosed.measurableSet, h.isClosed.closure_eq.symm ▸ h.isCompact⟩,
      Subset.rfl⟩

end Subspaces

/-! ### 3. Function and measure spaces on `Π_0(ℝ^d_0 × ℝ^d)` (Definition 3.3) -/

section FunctionAndMeasureSpaces

/-- Space `B_ls(Π_0)` of measurable bounded functions with local support (Definition 3.3(1)). -/
def IsBoundedLocalSupportPi {d : ℕ} (G : FinitePlatoSpace d → ℝ) : Prop :=
  Measurable G ∧ ∃ C > 0, ∃ Λ : Set (PhaseSpace d),
    MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
    ∀ γ, |G γ| ≤ C * (platoSupportedIn d Λ).indicator (1 : FinitePlatoSpace d → ℝ) γ

@[simp, grind =]
theorem isBoundedLocalSupportPi_iff {d : ℕ} {G : FinitePlatoSpace d → ℝ} :
    IsBoundedLocalSupportPi G ↔
      Measurable G ∧ ∃ C > 0, ∃ Λ : Set (PhaseSpace d),
        MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
        ∀ γ, |G γ| ≤ C * (platoSupportedIn d Λ).indicator (1 : FinitePlatoSpace d → ℝ) γ := Iff.rfl

/-- Space `B^0_ls(Π_0)` of measurable locally supported functions (without uniform bound). -/
def IsLocallySupportedPi {d : ℕ} (G : FinitePlatoSpace d → ℝ) : Prop :=
  Measurable G ∧ ∃ Λ : Set (PhaseSpace d),
    MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
    ∀ γ, γ ∉ platoSupportedIn d Λ → G γ = 0

@[simp, grind =]
theorem isLocallySupportedPi_iff {d : ℕ} {G : FinitePlatoSpace d → ℝ} :
    IsLocallySupportedPi G ↔
      Measurable G ∧ ∃ Λ : Set (PhaseSpace d),
        MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
        ∀ γ, γ ∉ platoSupportedIn d Λ → G γ = 0 := Iff.rfl

/-- Every function in `B_ls(Π_0)` belongs to `B^0_ls(Π_0)`. -/
theorem IsBoundedLocalSupportPi.isLocallySupportedPi {d : ℕ} {G : FinitePlatoSpace d → ℝ}
    (hG : IsBoundedLocalSupportPi G) : IsLocallySupportedPi G := by
  rcases hG with ⟨hm, _, _, Λ, hΛm, hΛc, hbd⟩
  exact ⟨hm, Λ, hΛm, hΛc, fun γ hγ ↦ abs_nonpos_iff.mp (by simpa [hγ] using hbd γ)⟩

/-- Space `B_bs(Π_0)` of measurable bounded functions with bounded support (Definition 3.3(2)). -/
def IsBoundedBoundedSupportPi {d : ℕ} (G : FinitePlatoSpace d → ℝ) : Prop :=
  Measurable G ∧ ∃ Λ : Set (PhaseSpace d),
    MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ γ, |G γ| ≤ C * (platoSupportedIn d Λ).indicator (1 : FinitePlatoSpace d → ℝ) γ *
        {ξ : FinitePlatoSpace d | ξ.card ≤ N}.indicator (1 : FinitePlatoSpace d → ℝ) γ

@[simp, grind =]
theorem isBoundedBoundedSupportPi_iff {d : ℕ} {G : FinitePlatoSpace d → ℝ} :
    IsBoundedBoundedSupportPi G ↔
      Measurable G ∧ ∃ Λ : Set (PhaseSpace d),
        MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
        ∃ (N : ℕ) (C : ℝ), 0 < C ∧
          ∀ γ, |G γ| ≤ C * (platoSupportedIn d Λ).indicator (1 : FinitePlatoSpace d → ℝ) γ *
            {ξ : FinitePlatoSpace d | ξ.card ≤ N}.indicator (1 : FinitePlatoSpace d → ℝ) γ :=
  Iff.rfl

/-- Inclusion `B_bs(Π_0) ⊂ B_ls(Π_0)` (Definition 3.3(2)). -/
theorem IsBoundedBoundedSupportPi.isBoundedLocalSupportPi {d : ℕ} {G : FinitePlatoSpace d → ℝ}
    (hG : IsBoundedBoundedSupportPi G) : IsBoundedLocalSupportPi G := by
  rcases hG with ⟨hm, Λ, hΛm, hΛc, N, C, hC, hbd⟩
  refine ⟨hm, C, hC, Λ, hΛm, hΛc, fun γ ↦ (hbd γ).trans ?_⟩
  have hnn : 0 ≤ C * (platoSupportedIn d Λ).indicator (1 : FinitePlatoSpace d → ℝ) γ := by
    by_cases h : γ ∈ platoSupportedIn d Λ <;> simp [h, hC.le]
  by_cases hcard : γ.card ≤ N <;> simp [hcard, hnn]

/-- Locally finite measures `ℳ_lf(Π_0)` on `FinitePlatoSpace d` (Definition 3.3(3)). -/
def IsLocallyFiniteMeasurePi0 {d : ℕ} (ρ : Measure (FinitePlatoSpace d)) : Prop :=
  ∀ Λ : Set (PhaseSpace d), MeasurableSet Λ → IsCompact (closure Λ) →
    ∀ m : ℕ, ρ (platoNPoint d m ∩ platoSupportedIn d Λ) < ⊤

theorem isLocallyFiniteMeasurePi0_def {d : ℕ} {ρ : Measure (FinitePlatoSpace d)} :
    IsLocallyFiniteMeasurePi0 ρ ↔
      ∀ Λ : Set (PhaseSpace d), MeasurableSet Λ → IsCompact (closure Λ) →
        ∀ m : ℕ, ρ (platoNPoint d m ∩ platoSupportedIn d Λ) < ⊤ := Iff.rfl

/-- Equivalence of `IsLocallyFiniteMeasurePi0` with finiteness on `ℬ_b(Π_0)` (Definition 3.3(3)). -/
theorem isLocallyFiniteMeasurePi0_iff_forall_isBoundedFinitePlatoSet {d : ℕ}
    {ρ : Measure (FinitePlatoSpace d)} :
    IsLocallyFiniteMeasurePi0 ρ ↔
      ∀ A : Set (FinitePlatoSpace d), IsBoundedFinitePlatoSet A → ρ A < ⊤ := by
  refine ⟨fun hρ A ⟨_, Λ, hΛc, N, hAsub⟩ ↦ ?_, fun hρ Λ hΛm hΛc m ↦ hρ _
    ⟨(measurableSet_platoNPoint d m).inter (measurableSet_platoSupportedIn hΛm), closure Λ, hΛc, m,
      fun γ ⟨hc, hs⟩ ↦ mem_iUnion₂.mpr ⟨m, le_rfl, hc, hs.trans subset_closure⟩⟩⟩
  have hcov : (⋃ n ≤ N, platoNPoint d n ∩ platoSupportedIn d Λ) =
      ⋃ n ∈ Finset.range (N + 1), platoNPoint d n ∩ platoSupportedIn d Λ := by ext γ; simp
  exact ((measure_mono (hcov ▸ hAsub)).trans (measure_biUnion_finset_le _ _)).trans_lt
    (ENNReal.sum_lt_top.mpr fun n _ ↦ hρ Λ hΛc.isClosed.measurableSet
      (hΛc.isClosed.closure_eq.symm ▸ hΛc) n)

end FunctionAndMeasureSpaces

end Papers.arxiv_2212_11902
