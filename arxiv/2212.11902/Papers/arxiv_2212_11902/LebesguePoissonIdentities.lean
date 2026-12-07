module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Classical gases with singular densities", arXiv:2212.11902 (v3),
   https://arxiv.org/abs/2212.11902. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11902.PoissonMeasures

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.PiLex
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Left-Biased Union and Window Poisson Law on the Plato Space

Structural identities linking `π_σ` on `Π(ℝ^d_0 × ℝ^d)` and `ℒ_σ` on `Π_0(ℝ^d_0 × ℝ^d)` for
*Classical gases with singular densities* (`arXiv:2212.11902v3`), proved under standard Lean axioms.

## Main declarations

- `FinitePlatoSpace.unionLeft`, `FinitePlatoSpace.toFinset_unionLeft`,
  `FinitePlatoSpace.pts_unionLeft`, `FinitePlatoSpace.unionLeft_eq_union`,
  `FinitePlatoSpace.pts_unionLeft_of_disjoint`, `FinitePlatoSpace.card_unionLeft_of_disjoint`,
  `FinitePlatoSpace.unionLeft_empty_left`, `FinitePlatoSpace.unionLeft_empty_right`,
  `FinitePlatoSpace.measurable_card`, `FinitePlatoSpace.measurable_window`: left-biased pinpointed
  union and basic Borel measurability on `Π_0`.
- `sortedTupleSection`, `tupleToFinitePlato_sortedTupleSection`, `measurable_sortedTupleSection`,
  `measurable_finitePlato_prod_iff`, `FinitePlatoSpace.measurable_unionLeft`: Borel section
  `Π_0 → Σ n, PinpointedTuple d n` and joint measurability on `Π_0 × Π_0`.
- `PlatoSpace.unionLeft`, `PlatoSpace.pts_unionLeft`, `PlatoSpace.toPlato_unionLeft`,
  `PlatoSpace.unionLeft_empty_left`, `PlatoSpace.unionLeft_empty_right`,
  `PlatoSpace.pts_unionLeft_of_disjoint`, `measurable_unionLeft_plato`: left-biased union on
  `Π_0 × Π` and its joint Borel measurability.
- `ae_disjoint_spatialSupport_platoPoissonMeasure`,
  `ae_disjoint_spatialSupport_platoWindowPoissonMeasure`,
  `ae_disjoint_spatialSupport_lebesguePoissonMeasurePi0`: a.s. spatial disjointness from any
  fixed finite configuration under `π_σ`, `(π_σ)^Λ`, and `ℒ_σ`.
- `lebesguePoissonMeasurePi0_platoSupportedIn`,
  `configWindowPoissonMeasure_eq_map_lebesguePoisson`,
  `platoWindowPoissonMeasure_eq_map_lebesguePoisson`, `platoPoissonMeasure_map_windowToFinite`:
  volume `ℒ_σ(Π_0(Λ)) = exp(σ(Λ))` and equivalence between `(π_σ)^Λ` and
  `e^{-σ(Λ)} ℒ_σ|_{Π_0(Λ)}`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v3`, Section 2.3, lines 364–369).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_11902

private lemma plato_isPinpointed {d : ℕ} (γ : PlatoSpace d) ⦃p₁⦄ (h₁ : p₁ ∈ γ.pts) ⦃p₂⦄
    (h₂ : p₂ ∈ γ.pts) (hx : p₁.2 = p₂.2) : p₁.1 = p₂.1 :=
  isPinpointed_iff.mp γ.isPinpointed (PlatoSpace.pts_def γ ▸ h₁) (PlatoSpace.pts_def γ ▸ h₂) hx

private lemma finitePlato_isPinpointed {d : ℕ} (γ : FinitePlatoSpace d) ⦃p₁⦄ (h₁ : p₁ ∈ γ.pts)
    ⦃p₂⦄ (h₂ : p₂ ∈ γ.pts) (hx : p₁.2 = p₂.2) : p₁.1 = p₂.1 :=
  plato_isPinpointed γ.toPlato (FinitePlatoSpace.pts_def γ ▸ h₁)
    (FinitePlatoSpace.pts_def γ ▸ h₂) hx

private lemma map_injective_of_measurableEmbedding {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} (hf : MeasurableEmbedding f) {μ ν : Measure α}
    (h : μ.map f = ν.map f) : μ = ν := by
  ext s hs; have h1 := congrArg (fun ρ : Measure β ↦ ρ (f '' s)) h
  rwa [Measure.map_apply hf.measurable (hf.measurableSet_image.mpr hs),
    Measure.map_apply hf.measurable (hf.measurableSet_image.mpr hs),
    hf.injective.preimage_image] at h1

/-! ### 1. Left-biased pinpointed union and product measurability -/

section UnionLeftAndMeasurability

namespace FinitePlatoSpace

variable {d : ℕ}

/-- Left-biased pinpointed union of two finite Plato configurations: takes all particles of `γ₁`
together with particles of `γ₂` whose spatial positions do not already appear in `γ₁`. -/
def unionLeft (γ₁ γ₂ : FinitePlatoSpace d) : FinitePlatoSpace d := by
  classical
  exact ofFinset (γ₁.toFinset ∪ γ₂.toFinset.filter fun p ↦ p.2 ∉ γ₁.toPlato.spatialSupport)
    fun p₁ hp₁ p₂ hp₂ hx ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, mem_toFinset] at hp₁ hp₂
      rcases hp₁ with hp₁ | ⟨hp₁, h₁⟩ <;> rcases hp₂ with hp₂ | ⟨hp₂, h₂⟩
      · exact finitePlato_isPinpointed γ₁ hp₁ hp₂ hx
      · exact absurd (PlatoSpace.mem_spatialSupport.mpr
          ⟨p₁.1, FinitePlatoSpace.pts_def γ₁ ▸ (hx ▸ hp₁ : (p₁.1, p₂.2) ∈ γ₁.pts)⟩) h₂
      · exact absurd (PlatoSpace.mem_spatialSupport.mpr
          ⟨p₂.1, FinitePlatoSpace.pts_def γ₁ ▸ (hx.symm ▸ hp₂ : (p₂.1, p₁.2) ∈ γ₁.pts)⟩) h₁
      · exact finitePlato_isPinpointed γ₂ hp₁ hp₂ hx

@[simp, grind =]
theorem toFinset_unionLeft (γ₁ γ₂ : FinitePlatoSpace d) :
    (γ₁.unionLeft γ₂).toFinset = by
      classical
      exact γ₁.toFinset ∪ γ₂.toFinset.filter fun p ↦ p.2 ∉ γ₁.toPlato.spatialSupport := by
  classical exact toFinset_ofFinset _ _

@[simp, grind =]
theorem pts_unionLeft (γ₁ γ₂ : FinitePlatoSpace d) :
    (γ₁.unionLeft γ₂).pts = γ₁.pts ∪ {p ∈ γ₂.pts | p.2 ∉ γ₁.toPlato.spatialSupport} := by
  classical ext p; simp [← mem_toFinset, toFinset_unionLeft]

/-- When `γ₁` and `γ₂` have disjoint spatial supports, `γ₁.unionLeft γ₂` agrees with `union`. -/
theorem unionLeft_eq_union {γ₁ γ₂ : FinitePlatoSpace d}
    (hdisj : Disjoint γ₁.toPlato.spatialSupport γ₂.toPlato.spatialSupport) :
    γ₁.unionLeft γ₂ = γ₁.union γ₂ fun p₁ hp₁ p₂ hp₂ hx ↦
      False.elim (disjoint_left.mp hdisj
        (PlatoSpace.mem_spatialSupport.mpr ⟨p₁.1, FinitePlatoSpace.pts_def γ₁ ▸ hp₁⟩)
        (PlatoSpace.mem_spatialSupport.mpr
          ⟨p₂.1, FinitePlatoSpace.pts_def γ₂ ▸ (hx ▸ hp₂ : (p₂.1, p₁.2) ∈ γ₂.pts)⟩)) := by
  apply ext_pts; rw [pts_unionLeft, pts_union]; ext p; simp only [mem_union, mem_sep_iff]
  refine ⟨by rintro (h | ⟨h, _⟩); exacts [Or.inl h, Or.inr h],
    by rintro (h | h); exacts [Or.inl h, Or.inr ⟨h, fun hm ↦ disjoint_left.mp hdisj hm
      (PlatoSpace.mem_spatialSupport.mpr ⟨p.1, FinitePlatoSpace.pts_def γ₂ ▸ h⟩)⟩]⟩

/-- Point-set formula for `unionLeft` when the spatial supports are disjoint. -/
theorem pts_unionLeft_of_disjoint {γ₁ γ₂ : FinitePlatoSpace d}
    (hdisj : Disjoint γ₁.toPlato.spatialSupport γ₂.toPlato.spatialSupport) :
    (γ₁.unionLeft γ₂).pts = γ₁.pts ∪ γ₂.pts := by rw [unionLeft_eq_union hdisj, pts_union]

/-- Cardinality of `unionLeft` when the spatial supports are disjoint. -/
theorem card_unionLeft_of_disjoint {γ₁ γ₂ : FinitePlatoSpace d}
    (hdisj : Disjoint γ₁.toPlato.spatialSupport γ₂.toPlato.spatialSupport) :
    (γ₁.unionLeft γ₂).card = γ₁.card + γ₂.card := by
  have hd : Disjoint γ₁.pts γ₂.pts := disjoint_left.mpr fun p h₁ h₂ ↦ disjoint_left.mp hdisj
    (PlatoSpace.mem_spatialSupport.mpr ⟨p.1, FinitePlatoSpace.pts_def γ₁ ▸ h₁⟩)
    (PlatoSpace.mem_spatialSupport.mpr ⟨p.1, FinitePlatoSpace.pts_def γ₂ ▸ h₂⟩)
  rw [card_eq_ncard, card_eq_ncard, card_eq_ncard, pts_unionLeft_of_disjoint hdisj,
    Set.ncard_union_eq hd (FinitePlatoSpace.pts_def γ₁ ▸ γ₁.finite_pts)
      (FinitePlatoSpace.pts_def γ₂ ▸ γ₂.finite_pts)]

@[simp, grind =]
theorem unionLeft_empty_left (γ : FinitePlatoSpace d) : empty.unionLeft γ = γ :=
  ext_pts (by simp)

@[simp, grind =]
theorem unionLeft_empty_right (γ : FinitePlatoSpace d) : γ.unionLeft empty = γ :=
  ext_pts (by simp)

@[fun_prop]
theorem measurable_card : Measurable (FinitePlatoSpace.card (d := d)) := by
  rw [measurable_iff_comp_tuple]; intro n; simp [Function.comp_def]

@[fun_prop]
theorem measurable_window {Λ : Set (PhaseSpace d)} (hΛ : MeasurableSet Λ) :
    Measurable (FinitePlatoSpace.window Λ : FinitePlatoSpace d → FinitePlatoSpace d) := by
  rw [measurable_iff_comap_le, borel_finitePlatoSpace_eq_comap_toPlato,
    MeasurableSpace.comap_comp, show toPlato ∘ window Λ = PlatoSpace.window Λ ∘ toPlato from
      funext fun γ ↦ toPlato_window Λ γ, ← borel_finitePlatoSpace_eq_comap_toPlato]
  exact ((PlatoSpace.measurable_window hΛ).comp measurable_toPlato).comap_le

end FinitePlatoSpace

private def euclToLex {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Lex (Fin d → ℝ) :=
  toLex (fun i ↦ x i)
private def lexToEucl {d : ℕ} (l : Lex (Fin d → ℝ)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (ofLex l)
private lemma euclToLex_injective {d : ℕ} : Injective (euclToLex (d := d)) :=
  fun _ _ h ↦ by ext i; exact congrFun (congrArg ofLex h) i
private lemma lexToEucl_euclToLex {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lexToEucl (euclToLex x) = x := by ext i; rfl
private lemma euclToLex_lexToEucl {d : ℕ} (l : Lex (Fin d → ℝ)) :
    euclToLex (lexToEucl l) = l := by apply ofLex.injective; ext i; rfl

private def sortedSpatialFinset {d : ℕ} (γ : FinitePlatoSpace d) : Finset (Lex (Fin d → ℝ)) := by
  classical exact γ.toFinset.image fun p ↦ euclToLex p.2

private lemma mem_sortedSpatialFinset {d : ℕ} {γ : FinitePlatoSpace d} {l : Lex (Fin d → ℝ)} :
    l ∈ sortedSpatialFinset γ ↔ ∃ p ∈ γ.toFinset, euclToLex p.2 = l := by
  classical exact Finset.mem_image

private lemma card_sortedSpatialFinset {d : ℕ} (γ : FinitePlatoSpace d) :
    (sortedSpatialFinset γ).card = γ.card := by
  classical rw [sortedSpatialFinset, FinitePlatoSpace.card_def]
  exact Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext
    (finitePlato_isPinpointed γ (FinitePlatoSpace.mem_toFinset.mp hp₁)
      (FinitePlatoSpace.mem_toFinset.mp hp₂) (euclToLex_injective heq)) (euclToLex_injective heq)

/-- Constructive Borel-measurable section `Π_0 → Σ n, PinpointedTuple d n` sorting each finite
configuration lexicographically by spatial coordinate. -/
def sortedTupleSection {d : ℕ} (γ : FinitePlatoSpace d) : Σ n : ℕ, PinpointedTuple d n :=
  let S := sortedSpatialFinset γ
  let emb := S.orderEmbOfFin (card_sortedSpatialFinset γ)
  have hx_mem : ∀ i : Fin γ.card, lexToEucl (emb i) ∈ γ.toPlato.spatialSupport := fun i ↦ by
    obtain ⟨p, hp, hpe⟩ := mem_sortedSpatialFinset.mp (S.orderEmbOfFin_mem _ i)
    exact PlatoSpace.mem_spatialSupport.mpr ⟨p.1, by
      rw [show lexToEucl (emb i) = p.2 by rw [← hpe, lexToEucl_euclToLex],
        ← FinitePlatoSpace.pts_def, ← FinitePlatoSpace.mem_toFinset]; exact hp⟩
  ⟨γ.card, ⟨fun i ↦ (γ.toPlato.velAtPunctured (hx_mem i), lexToEucl (emb i)), fun _ _ h ↦
    emb.injective (by simpa only [euclToLex_lexToEucl] using congrArg euclToLex h)⟩⟩

/-- `tupleToFinitePlato` is a left inverse of `sortedTupleSection`. -/
theorem tupleToFinitePlato_sortedTupleSection {d : ℕ} (γ : FinitePlatoSpace d) :
    tupleToFinitePlato (sortedTupleSection γ).1 (sortedTupleSection γ).2 = γ := by
  apply FinitePlatoSpace.ext_pts; rw [pts_tupleToFinitePlato]
  let S := sortedSpatialFinset γ
  ext p; simp only [sortedTupleSection, mem_range]; refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨i, rfl⟩; rw [FinitePlatoSpace.pts_def]; exact γ.toPlato.velAtPunctured_mem _
  · have hm : euclToLex p.2 ∈ (S : Set _) :=
      mem_sortedSpatialFinset.mpr ⟨p, FinitePlatoSpace.mem_toFinset.mpr hp, rfl⟩
    rw [← S.range_orderEmbOfFin (card_sortedSpatialFinset γ)] at hm; obtain ⟨i, hi⟩ := hm
    have hpx : lexToEucl (S.orderEmbOfFin (card_sortedSpatialFinset γ) i) = p.2 :=
      by rw [hi, lexToEucl_euclToLex]
    exact ⟨i, Prod.ext (plato_isPinpointed γ.toPlato (γ.toPlato.velAtPunctured_mem _)
      (FinitePlatoSpace.pts_def γ ▸ hp) hpx) hpx⟩

private lemma sigma_pinpointed_eq {d m n : ℕ} {v : PinpointedTuple d m}
    {w : PinpointedTuple d n} (hmn : m = n)
    (hpt : ∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → v.1 i = w.1 j) :
    (⟨m, v⟩ : Σ k, PinpointedTuple d k) = ⟨n, w⟩ := by
  subst hmn; congr 1; exact Subtype.ext (funext fun i ↦ hpt i i rfl)

private def permAct {d n : ℕ} (σ : Equiv.Perm (Fin n)) (u : PinpointedTuple d n) :
    PinpointedTuple d n := ⟨u.1 ∘ σ, fun _ _ h ↦ σ.injective (u.2 h)⟩

private lemma continuous_pinpointedVal {d n : ℕ} :
    Continuous (Subtype.val : PinpointedTuple d n → Fin n → PhaseSpace d) :=
  continuous_subtype_val

private lemma continuous_permAct {d n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Continuous (permAct (d := d) (n := n) σ) :=
  Continuous.subtype_mk
    (continuous_pi fun i ↦ (continuous_apply (σ i)).comp continuous_pinpointedVal) _

private lemma measurableSet_lex_lt {d n : ℕ} (a b : Fin n) :
    MeasurableSet {u : PinpointedTuple d n | euclToLex (u.1 a).2 < euclToLex (u.1 b).2} := by
  have hc (c : Fin n) (i : Fin d) : Measurable fun u : PinpointedTuple d n ↦ (u.1 c).2 i :=
    ((PiLp.continuous_apply 2 _ i).comp
      (continuous_snd.comp ((continuous_apply c).comp continuous_pinpointedVal))).measurable
  rw [show {u : PinpointedTuple d n | euclToLex (u.1 a).2 < euclToLex (u.1 b).2} =
      ⋃ k : Fin d, (⋂ r : Fin d, ⋂ _ : r < k, {u | (u.1 a).2 r = (u.1 b).2 r}) ∩
        {u | (u.1 a).2 k < (u.1 b).2 k} by
    ext u; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
    change Pi.Lex (· < ·) (· < ·) (fun i ↦ (u.1 a).2 i) (fun i ↦ (u.1 b).2 i) ↔ _; rfl]
  exact MeasurableSet.iUnion fun k ↦ (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_eq_fun (hc a r) (hc b r)).inter (measurableSet_lt (hc a k) (hc b k))

private lemma measurableEmbedding_sigmaMk {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (i : ι) : MeasurableEmbedding (Sigma.mk i : α i → Sigma α) := by
  classical
  refine ⟨sigma_mk_injective, Measurable.of_le_map (iInf_le _ i), fun s hs ↦ ?_⟩
  rw [MeasurableSpace.measurableSet_iInf]; intro j; rw [MeasurableSpace.map_def]
  by_cases hj : j = i
  · subst hj; rwa [sigma_mk_injective.preimage_image]
  · convert MeasurableSet.empty; ext x; simp only [mem_preimage, mem_image, mem_empty_iff_false,
      iff_false, not_exists, not_and]; exact fun _ _ h ↦ hj (congrArg Sigma.fst h).symm

private lemma measurable_sortedTupleSection_comp_tuple {d n : ℕ} :
    Measurable (sortedTupleSection ∘ tupleToFinitePlato (d := d) n) := by
  classical
  let chamber (σ : Equiv.Perm (Fin n)) : Set (PinpointedTuple d n) :=
    ⋂ (i : Fin n) (j : Fin n) (_ : i < j),
      {u : PinpointedTuple d n | euclToLex (u.1 (σ i)).2 < euclToLex (u.1 (σ j)).2}
  have hcov (u : PinpointedTuple d n) : ∃ σ : Equiv.Perm (Fin n), u ∈ chamber σ := by
    let f : Fin n → Lex (Fin d → ℝ) := fun i ↦ euclToLex (u.1 i).2
    have hsm : StrictMono (f ∘ Tuple.sort f) := (Tuple.monotone_sort f).strictMono_of_injective
      (Injective.comp (fun _ _ h ↦ u.2 (euclToLex_injective h)) (Tuple.sort f).injective)
    exact ⟨Tuple.sort f,
      mem_iInter.mpr fun i ↦ mem_iInter.mpr fun j ↦ mem_iInter.mpr fun h ↦ hsm h⟩
  have heq_on (σ : Equiv.Perm (Fin n)) (u : PinpointedTuple d n) (hu : u ∈ chamber σ) :
      sortedTupleSection (tupleToFinitePlato n u) = ⟨n, permAct σ u⟩ := by
    let γ := tupleToFinitePlato n u; let S := sortedSpatialFinset γ
    refine sigma_pinpointed_eq (card_tupleToFinitePlato u) fun i j hij ↦ ?_
    have hcard : S.card = n := (card_sortedSpatialFinset γ).trans (card_tupleToFinitePlato u)
    have huniq := Finset.orderEmbOfFin_unique (f := fun k ↦ euclToLex (u.1 (σ k)).2) hcard
      (fun k ↦ mem_sortedSpatialFinset.mpr ⟨u.1 (σ k), by
        rw [toFinset_tupleToFinitePlato]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩)
      (fun a b hab ↦ by simp only [chamber, mem_iInter, mem_ofPred_eq] at hu; exact hu a b hab)
    have hxi : ((sortedTupleSection γ).2.1 i).2 = (u.1 (σ j)).2 := by
      change lexToEucl (S.orderEmbOfFin (card_sortedSpatialFinset γ) i) = (u.1 (σ j)).2
      rw [(Finset.orderEmbOfFin_eq_orderEmbOfFin_iff
          (h := card_sortedSpatialFinset γ) (h' := hcard)).mpr hij, ← huniq, lexToEucl_euclToLex]
    exact Prod.ext (finitePlato_isPinpointed γ
      (FinitePlatoSpace.pts_def γ ▸ γ.toPlato.velAtPunctured_mem _)
      (pts_tupleToFinitePlato u ▸ mem_range_self (σ j)) hxi) hxi
  intro A hA
  rw [show (sortedTupleSection ∘ tupleToFinitePlato (d := d) n) ⁻¹' A =
      ⋃ σ : Equiv.Perm (Fin n), chamber σ ∩ (Sigma.mk n ∘ permAct σ) ⁻¹' A by
    ext u; simp only [mem_preimage, Function.comp_apply, mem_iUnion, mem_inter_iff]
    exact ⟨fun h ↦ let ⟨σ, hσ⟩ := hcov u; ⟨σ, hσ, by rwa [← heq_on σ u hσ]⟩,
      fun ⟨σ, hσ, h⟩ ↦ by rwa [heq_on σ u hσ]⟩]
  exact MeasurableSet.iUnion fun σ ↦ (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lex_lt (σ i) (σ j)).inter
    (((measurableEmbedding_sigmaMk n).measurable.comp (continuous_permAct σ).measurable) hA)

/-- `sortedTupleSection` is Borel measurable on `FinitePlatoSpace d`. -/
@[fun_prop]
theorem measurable_sortedTupleSection {d : ℕ} : Measurable (sortedTupleSection (d := d)) :=
  FinitePlatoSpace.measurable_iff_comp_tuple.mpr fun _ ↦ measurable_sortedTupleSection_comp_tuple

/-- Measurability out of `FinitePlatoSpace d × FinitePlatoSpace d` is equivalent to measurability
on each product slice `PinpointedTuple d n × PinpointedTuple d k`. -/
theorem measurable_finitePlato_prod_iff {d : ℕ} {α : Type*} [MeasurableSpace α]
    {f : FinitePlatoSpace d × FinitePlatoSpace d → α} :
    Measurable f ↔ ∀ n k : ℕ, Measurable (fun p : PinpointedTuple d n × PinpointedTuple d k ↦
      f (tupleToFinitePlato n p.1, tupleToFinitePlato k p.2)) := by
  refine ⟨fun hf n k ↦ hf.comp
    ((FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable.prodMap
      (FinitePlatoSpace.continuous_tupleToFinitePlato k).measurable), fun h ↦ ?_⟩
  let g : (Σ n : ℕ, PinpointedTuple d n) × (Σ k : ℕ, PinpointedTuple d k) → α :=
    fun q ↦ f (tupleToFinitePlato q.1.1 q.1.2, tupleToFinitePlato q.2.1 q.2.2)
  have hg : Measurable g := fun U hU ↦ by
    rw [show g ⁻¹' U = ⋃ n : ℕ, ⋃ k : ℕ, (Prod.map (Sigma.mk n) (Sigma.mk k)) ''
        ((fun p : PinpointedTuple d n × PinpointedTuple d k ↦
          f (tupleToFinitePlato n p.1, tupleToFinitePlato k p.2)) ⁻¹' U) by
      ext ⟨⟨n, u⟩, ⟨k, v⟩⟩; simp only [mem_preimage, mem_iUnion, mem_image, Prod.exists,
        Prod.map_apply, Sigma.mk.inj_iff, Prod.mk.injEq, g]
      exact ⟨fun hm ↦ ⟨n, k, u, v, hm, ⟨rfl, HEq.rfl⟩, ⟨rfl, HEq.rfl⟩⟩,
        by rintro ⟨_, _, _, _, hm, ⟨rfl, hu⟩, ⟨rfl, hv⟩⟩
           cases eq_of_heq hu; cases eq_of_heq hv; exact hm⟩]
    exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun k ↦
      ((measurableEmbedding_sigmaMk n).prodMap
        (measurableEmbedding_sigmaMk k)).measurableSet_image.mpr (h n k hU)
  rw [show f = g ∘ Prod.map sortedTupleSection sortedTupleSection from
    funext fun ⟨γ₁, γ₂⟩ ↦ by
      dsimp only [Function.comp_apply, Prod.map, g]
      rw [tupleToFinitePlato_sortedTupleSection, tupleToFinitePlato_sortedTupleSection]]
  exact hg.comp (measurable_sortedTupleSection.prodMap measurable_sortedTupleSection)

/-- `FinitePlatoSpace.unionLeft` is jointly Borel measurable on `Π_0 × Π_0`. -/
@[fun_prop]
theorem FinitePlatoSpace.measurable_unionLeft {d : ℕ} :
    Measurable (fun p : FinitePlatoSpace d × FinitePlatoSpace d ↦ p.1.unionLeft p.2) := by
  classical
  rw [measurable_iff_comap_le]
  conv_lhs => rw [borel_finitePlatoSpace_eq_comap_toPlato, PlatoSpace.borel_eq_comap_toConfig,
    MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  refine Measurable.comap_le (measurable_pointConfig_iff.mpr fun Λ _ hΛm ↦ ?_)
  change Measurable fun p : FinitePlatoSpace d × FinitePlatoSpace d ↦
    ((p.1.unionLeft p.2).toPlato.toConfig.pts ∩ Λ).ncard
  rw [measurable_finitePlato_prod_iff]; intro n k
  have hncard : (fun p : PinpointedTuple d n × PinpointedTuple d k ↦
        (((tupleToFinitePlato n p.1).unionLeft
          (tupleToFinitePlato k p.2)).toPlato.toConfig.pts ∩ Λ).ncard) =
      fun p ↦ (∑ i : Fin n, if p.1.1 i ∈ Λ then 1 else 0) +
        ∑ j : Fin k, if p.2.1 j ∈ Λ ∧ ∀ i : Fin n, (p.2.1 j).2 ≠ (p.1.1 i).2 then 1 else 0 := by
    funext ⟨u, v⟩
    let S₁ := Finset.univ.filter fun i : Fin n ↦ u.1 i ∈ Λ
    let S₂ :=
      Finset.univ.filter fun j : Fin k ↦ v.1 j ∈ Λ ∧ ∀ i : Fin n, (v.1 j).2 ≠ (u.1 i).2
    have hpts : ((tupleToFinitePlato n u).unionLeft
          (tupleToFinitePlato k v)).toPlato.toConfig.pts ∩ Λ =
        (u.1 '' (S₁ : Set (Fin n))) ∪ (v.1 '' (S₂ : Set (Fin k))) := by
      rw [← PlatoSpace.pts_def, ← FinitePlatoSpace.pts_def, FinitePlatoSpace.pts_unionLeft,
        pts_tupleToFinitePlato, pts_tupleToFinitePlato]
      ext q; simp only [mem_inter_iff, mem_union, mem_range, mem_image, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂, PlatoSpace.mem_spatialSupport,
        ← FinitePlatoSpace.pts_def, pts_tupleToFinitePlato, not_exists]
      exact ⟨by rintro ⟨⟨i, rfl⟩ | ⟨⟨j, rfl⟩, hn⟩, hq⟩
                exacts [Or.inl ⟨i, hq, rfl⟩,
                  Or.inr ⟨j, ⟨hq, fun i hi ↦ hn _ i (Prod.ext rfl hi.symm)⟩, rfl⟩],
        by rintro (⟨i, hi, rfl⟩ | ⟨j, ⟨hj, hn⟩, rfl⟩)
           exacts [⟨Or.inl ⟨i, rfl⟩, hi⟩,
             ⟨Or.inr ⟨⟨j, rfl⟩, fun w i hi ↦ hn i (congrArg Prod.snd hi).symm⟩, hj⟩]⟩
    have hdisj : Disjoint (u.1 '' (S₁ : Set (Fin n))) (v.1 '' (S₂ : Set (Fin k))) :=
      disjoint_left.mpr fun _ ⟨i, _, hi⟩ ⟨_, hj, hjeq⟩ ↦
        (Finset.mem_filter.mp hj).2.2 i (congrArg Prod.snd (hjeq.trans hi.symm))
    rw [hpts, Set.ncard_union_eq hdisj ((Finset.finite_toSet S₁).image _)
        ((Finset.finite_toSet S₂).image _), Set.ncard_image_of_injective _ u.injective,
      Set.ncard_image_of_injective _ v.injective, Set.ncard_coe_finset, Set.ncard_coe_finset,
      Finset.sum_boole, Finset.sum_boole]; simp [S₁, S₂]
  rw [hncard]
  have hc1 (i) : Continuous fun p : PinpointedTuple d n × PinpointedTuple d k ↦ p.1.1 i :=
    (continuous_apply i).comp (continuous_pinpointedVal.comp continuous_fst)
  have hc2 (j) : Continuous fun p : PinpointedTuple d n × PinpointedTuple d k ↦ p.2.1 j :=
    (continuous_apply j).comp (continuous_pinpointedVal.comp continuous_snd)
  refine (Finset.measurable_sum _ fun i _ ↦
      Measurable.ite ((hc1 i).measurable hΛm) measurable_const measurable_const).add
    (Finset.measurable_sum _ fun j _ ↦ Measurable.ite ?_ measurable_const measurable_const)
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact ((hc2 j).measurable hΛm).inter (MeasurableSet.iInter fun i ↦
    (isOpen_ne_fun (continuous_snd.comp (hc2 j)) (continuous_snd.comp (hc1 i))).measurableSet)

namespace PlatoSpace

variable {d : ℕ}

/-- Left-biased pinpointed union of a finite Plato configuration `γ₁ : FinitePlatoSpace d` and
a general Plato configuration `γ₂ : PlatoSpace d`. -/
def unionLeft (γ₁ : FinitePlatoSpace d) (γ₂ : PlatoSpace d) : PlatoSpace d :=
  ⟨γ₁.toPlato.toConfig.union (γ₂.toConfig.window (Prod.snd ⁻¹' γ₁.toPlato.spatialSupportᶜ)),
    isPlatoConfig_iff.mpr ⟨isPinpointed_iff.mpr fun p₁ hp₁ p₂ hp₂ hx ↦ by
      simp only [PointConfig.pts_union, PointConfig.pts_window, mem_union, mem_inter_iff,
        mem_preimage, mem_compl_iff] at hp₁ hp₂
      rcases hp₁ with hp₁ | ⟨hp₁, h₁⟩ <;> rcases hp₂ with hp₂ | ⟨hp₂, h₂⟩
      · exact isPinpointed_iff.mp γ₁.toPlato.isPinpointed hp₁ hp₂ hx
      · exact absurd (mem_spatialSupport.mpr ⟨p₁.1, by
          simpa only [pts_def] using (hx ▸ hp₁ : (p₁.1, p₂.2) ∈ γ₁.toPlato.toConfig.pts)⟩) h₂
      · exact absurd (mem_spatialSupport.mpr ⟨p₂.1, by
          simpa only [pts_def] using (hx.symm ▸ hp₂ : (p₂.1, p₁.2) ∈ γ₁.toPlato.toConfig.pts)⟩) h₁
      · exact isPinpointed_iff.mp γ₂.isPinpointed hp₁ hp₂ hx, fun Λ hΛ ↦ by
      let C₁ := γ₁.toPlato.toConfig
      let C₂ := γ₂.toConfig.window (Prod.snd ⁻¹' γ₁.toPlato.spatialSupportᶜ)
      let g : PhaseSpace d → ℝ≥0∞ := fun p ↦ Λ.indicator (fun _ ↦ (‖p.1.val‖₊ : ℝ≥0∞)) p.2
      have hle : localVelFunctional Λ (C₁.union C₂) ≤
          localVelFunctional Λ C₁ + localVelFunctional Λ C₂ := by
        rw [localVelFunctional_def, localVelFunctional_def, localVelFunctional_def,
          tsum_subtype (C₁.union C₂).pts g, tsum_subtype C₁.pts g, tsum_subtype C₂.pts g,
          PointConfig.pts_union, ← tsum_add]
        exact tsum_le_tsum fun p ↦ by
          by_cases h1 : p ∈ C₁.pts <;> by_cases h2 : p ∈ C₂.pts <;> simp [h1, h2]
      exact hle.trans_lt (ENNReal.add_lt_top.mpr
        ⟨(isPlatoConfig_iff.mp γ₁.toPlato.isPlato).2 Λ hΛ,
          (isPlatoConfig_iff.mp (IsPlatoConfig.subset γ₂.isPlato (by simp [C₂]))).2 Λ hΛ⟩)⟩⟩

@[simp, grind =]
theorem pts_unionLeft (γ₁ : FinitePlatoSpace d) (γ₂ : PlatoSpace d) :
    (unionLeft γ₁ γ₂).pts = γ₁.pts ∪ {p ∈ γ₂.pts | p.2 ∉ γ₁.toPlato.spatialSupport} := by
  ext p; simp only [unionLeft, PlatoSpace.pts_def, FinitePlatoSpace.pts_def,
    PointConfig.pts_union, PointConfig.pts_window, mem_union, mem_inter_iff, mem_preimage,
    mem_compl_iff, mem_sep_iff]

@[simp, grind =]
theorem toPlato_unionLeft (γ₁ γ₂ : FinitePlatoSpace d) :
    (γ₁.unionLeft γ₂).toPlato = unionLeft γ₁ γ₂.toPlato := by
  apply PlatoSpace.ext_pts
  rw [← FinitePlatoSpace.pts_def, FinitePlatoSpace.pts_unionLeft, pts_unionLeft,
    ← FinitePlatoSpace.pts_def]

@[simp, grind =]
theorem unionLeft_empty_left (γ : PlatoSpace d) :
    unionLeft FinitePlatoSpace.empty γ = γ := PlatoSpace.ext_pts (by simp)

@[simp, grind =]
theorem unionLeft_empty_right (γ : FinitePlatoSpace d) :
    unionLeft γ PlatoSpace.empty = γ.toPlato :=
  PlatoSpace.ext_pts (by simp [FinitePlatoSpace.pts_def])

theorem pts_unionLeft_of_disjoint {γ₁ : FinitePlatoSpace d} {γ₂ : PlatoSpace d}
    (hdisj : Disjoint γ₁.toPlato.spatialSupport γ₂.spatialSupport) :
    (unionLeft γ₁ γ₂).pts = γ₁.pts ∪ γ₂.pts := by
  rw [pts_unionLeft]; ext p; simp only [mem_union, mem_sep_iff]
  exact ⟨by rintro (h | ⟨h, _⟩); exacts [Or.inl h, Or.inr h],
    by rintro (h | h); exacts [Or.inl h, Or.inr ⟨h, fun hm ↦ disjoint_left.mp hdisj hm
      (mem_spatialSupport.mpr ⟨p.1, h⟩)⟩]⟩

end PlatoSpace

/-- `PlatoSpace.unionLeft` is jointly Borel measurable on `Π_0 × Π`. -/
@[fun_prop]
theorem measurable_unionLeft_plato {d : ℕ} :
    Measurable (fun p : FinitePlatoSpace d × PlatoSpace d ↦ PlatoSpace.unionLeft p.1 p.2) := by
  rw [measurable_iff_comap_le]
  conv_lhs => rw [PlatoSpace.borel_eq_comap_toConfig, MeasurableSpace.comap_comp]
  refine Measurable.comap_le (measurable_pointConfig_iff.mpr fun Λ hΛb hΛm ↦ ?_)
  change Measurable fun p : FinitePlatoSpace d × PlatoSpace d ↦
    ((PlatoSpace.unionLeft p.1 p.2).toConfig.pts ∩ Λ).ncard
  rw [show (fun p : FinitePlatoSpace d × PlatoSpace d ↦
        ((PlatoSpace.unionLeft p.1 p.2).toConfig.pts ∩ Λ).ncard) =
      fun p ↦ (p.1.window Λ).card +
        ((p.1.unionLeft (FinitePlatoSpace.windowToFinite Λ hΛb p.2)).card - p.1.card) from
    funext fun ⟨γ₁, γ₂⟩ ↦ by
      let ξ₂ := FinitePlatoSpace.windowToFinite Λ hΛb γ₂
      let tail : Set (PhaseSpace d) := {q ∈ ξ₂.pts | q.2 ∉ γ₁.toPlato.spatialSupport}
      have htf : tail.Finite := (FinitePlatoSpace.pts_def _ ▸ ξ₂.finite_pts).subset fun _ h ↦ h.1
      have hdw : Disjoint (γ₁.window Λ).pts tail := disjoint_left.mpr fun q h1 h2 ↦
        h2.2 (PlatoSpace.mem_spatialSupport.mpr
          ⟨q.1, FinitePlatoSpace.pts_def γ₁ ▸ (FinitePlatoSpace.pts_window Λ γ₁ ▸ h1).1⟩)
      have hdf : Disjoint γ₁.pts tail := disjoint_left.mpr fun q h1 h2 ↦
        h2.2 (PlatoSpace.mem_spatialSupport.mpr ⟨q.1, FinitePlatoSpace.pts_def γ₁ ▸ h1⟩)
      have heq : (PlatoSpace.unionLeft γ₁ γ₂).toConfig.pts ∩ Λ = (γ₁.window Λ).pts ∪ tail := by
        rw [← PlatoSpace.pts_def, PlatoSpace.pts_unionLeft, FinitePlatoSpace.pts_window]
        ext q; simp only [tail, ξ₂, FinitePlatoSpace.pts_windowToFinite, mem_inter_iff,
          mem_union, mem_ofPred_eq]; tauto
      rw [heq, Set.ncard_union_eq hdw (FinitePlatoSpace.pts_def _ ▸ (γ₁.window Λ).finite_pts) htf,
        FinitePlatoSpace.card_eq_ncard, FinitePlatoSpace.card_eq_ncard,
        FinitePlatoSpace.card_eq_ncard, FinitePlatoSpace.pts_unionLeft,
        Set.ncard_union_eq hdf (FinitePlatoSpace.pts_def γ₁ ▸ γ₁.finite_pts) htf,
        Nat.add_sub_cancel_left]]
  exact (FinitePlatoSpace.measurable_card.comp
      ((FinitePlatoSpace.measurable_window hΛm).comp measurable_fst)).add
    ((FinitePlatoSpace.measurable_card.comp (FinitePlatoSpace.measurable_unionLeft.comp
      (measurable_fst.prodMk
        ((FinitePlatoSpace.measurable_windowToFinite hΛb hΛm).comp measurable_snd)))).sub
      (FinitePlatoSpace.measurable_card.comp measurable_fst))

private lemma intensityMeasure_univ_prod_singleton {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite m] [NullSingletonClass m] (x : EuclideanSpace ℝ (Fin d)) :
    intensityMeasure lam m (univ ×ˢ {x}) = 0 := by
  rw [intensityMeasure_def, Measure.prod_prod, measure_singleton, mul_zero]

private lemma measurableSet_not_disjoint_spatialSupport {d : ℕ} (γ : FinitePlatoSpace d) :
    MeasurableSet {ξ : PlatoSpace d | ¬ Disjoint γ.toPlato.spatialSupport ξ.spatialSupport} := by
  have hm (x : EuclideanSpace ℝ (Fin d)) :
      MeasurableSet {ξ : PlatoSpace d | x ∈ ξ.spatialSupport} := by
    rw [show {ξ : PlatoSpace d | x ∈ ξ.spatialSupport} =
        PlatoSpace.toConfig ⁻¹' ({ω : ConfigSpace d | ω.pts ∩ (univ ×ˢ {x}) = ∅}ᶜ) by
      ext ξ; simp [PlatoSpace.mem_spatialSupport, PlatoSpace.pts_def, Set.ext_iff]]
    exact PlatoSpace.measurable_toConfig
      (measurableSet_pts_inter_eq_empty
        (MeasurableSet.univ.prod (measurableSet_singleton x))).compl
  rw [show {ξ : PlatoSpace d | ¬ Disjoint γ.toPlato.spatialSupport ξ.spatialSupport} =
      ⋃ p ∈ γ.toFinset, {ξ : PlatoSpace d | p.2 ∈ ξ.spatialSupport} by
    ext ξ; simp only [mem_ofPred_eq, not_disjoint_iff, mem_iUnion, exists_prop,
      FinitePlatoSpace.mem_toFinset, PlatoSpace.mem_spatialSupport, FinitePlatoSpace.pts_def]
    exact ⟨fun ⟨x, ⟨v, hv⟩, hx⟩ ↦ ⟨(v, x), hv, hx⟩, fun ⟨p, hp, hv⟩ ↦ ⟨p.2, ⟨p.1, hp⟩, hv⟩⟩]
  exact Finset.measurableSet_biUnion _ fun p _ ↦ hm p.2

/-- For any fixed `γ : FinitePlatoSpace d`, `platoPoissonMeasure lam m`-almost every `ξ` has
spatial support disjoint from `γ`. -/
theorem ae_disjoint_spatialSupport_platoPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (γ : FinitePlatoSpace d) :
    ∀ᵐ ξ ∂platoPoissonMeasure lam m, Disjoint γ.toPlato.spatialSupport ξ.spatialSupport := by
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ∀ᵐ ξ ∂platoPoissonMeasure lam m, x ∉ ξ.spatialSupport := by
    have hWm : MeasurableSet (univ ×ˢ {x} : Set (PhaseSpace d)) :=
      MeasurableSet.univ.prod (measurableSet_singleton x)
    have hv := poissonConfigMeasure_inter_eq_empty 1 (intensityMeasure lam m) hWm
    rw [← configPoissonMeasure_def, intensityMeasure_univ_prod_singleton, mul_zero,
      ENNReal.expNeg_zero, ENNReal.coe_one] at hv
    have hcfg0 := (prob_compl_eq_zero_iff (measurableSet_pts_inter_eq_empty hWm)).mpr hv
    rw [show ({ω : ConfigSpace d | ω.pts ∩ (univ ×ˢ {x}) = ∅})ᶜ =
        {ω : ConfigSpace d | x ∈ spatialSupport ω} by
      ext ω; simp [mem_spatialSupport, Set.ext_iff]] at hcfg0
    rw [ae_iff, show {ξ : PlatoSpace d | ¬ x ∉ ξ.spatialSupport} =
      {ξ : PlatoSpace d | x ∈ ξ.spatialSupport} by ext; simp, platoPoissonMeasure_def,
      (PlatoSpace.measurableEmbedding_toConfig d).comap_apply (configPoissonMeasure lam m) _]
    refine measure_mono_null (fun _ ⟨ξ, hξ, hEq⟩ ↦ ?_) hcfg0
    obtain ⟨v, hv'⟩ := PlatoSpace.mem_spatialSupport.mp hξ
    exact mem_spatialSupport.mpr ⟨v, hEq ▸ PlatoSpace.pts_def ξ ▸ hv'⟩
  refine ((ae_ball_iff γ.toFinset.countable_toSet).mpr fun p _ ↦ hpt p.2).mono fun ξ hξ ↦
    disjoint_left.mpr fun x hxγ hxξ ↦ ?_
  obtain ⟨v, hv⟩ := PlatoSpace.mem_spatialSupport.mp hxγ
  exact hξ (v, x) (FinitePlatoSpace.mem_toFinset.mpr (FinitePlatoSpace.pts_def γ ▸ hv)) hxξ

/-- For any fixed `γ : FinitePlatoSpace d` and Borel window `Λ`,
`platoWindowPoissonMeasure lam m Λ`-a.e. `ξ` has spatial support disjoint from `γ`. -/
theorem ae_disjoint_spatialSupport_platoWindowPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (γ : FinitePlatoSpace d) (Λ : Set (PhaseSpace d)) (hΛ : MeasurableSet Λ) :
    ∀ᵐ ξ ∂platoWindowPoissonMeasure lam m Λ,
      Disjoint γ.toPlato.spatialSupport ξ.spatialSupport := by
  rw [platoWindowPoissonMeasure_def, ae_iff, Measure.map_apply (PlatoSpace.measurable_window hΛ)
    (measurableSet_not_disjoint_spatialSupport γ)]
  simpa [ae_iff] using (ae_disjoint_spatialSupport_platoPoissonMeasure lam m γ).mono fun ξ hdisj ↦
    hdisj.mono_right fun x hx ↦ by
      obtain ⟨v, hv⟩ := PlatoSpace.mem_spatialSupport.mp hx
      rw [PlatoSpace.pts_window] at hv; exact PlatoSpace.mem_spatialSupport.mpr ⟨v, hv.1⟩

/-- For any fixed `γ : FinitePlatoSpace d`,
`lebesguePoissonMeasurePi0 (intensityMeasure lam m)`-a.e. `ξ` has spatial support disjoint
from `γ`. -/
theorem ae_disjoint_spatialSupport_lebesguePoissonMeasurePi0 {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m] (γ : FinitePlatoSpace d) :
    ∀ᵐ ξ ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m),
      Disjoint γ.toPlato.spatialSupport ξ.toPlato.spatialSupport := by
  let σ := intensityMeasure lam m
  let bad : Set (FinitePlatoSpace d) :=
    {ξ | ¬ Disjoint γ.toPlato.spatialSupport ξ.toPlato.spatialSupport}
  have hm_set : MeasurableSet bad :=
    FinitePlatoSpace.measurable_toPlato (measurableSet_not_disjoint_spatialSupport γ)
  rw [ae_iff, ← lintegral_indicator_one hm_set,
    lintegral_lebesguePoissonMeasurePi0 σ (measurable_one.indicator hm_set), tsum_eq_zero_iff]
  intro n
  let badPi : Set (Fin n → PhaseSpace d) :=
    ⋃ i : Fin n, ⋃ p ∈ γ.toFinset, {u : Fin n → PhaseSpace d | (u i).2 = p.2}
  have hm_badPi : MeasurableSet badPi := MeasurableSet.iUnion fun i ↦
    Finset.measurableSet_biUnion _ fun p _ ↦
      (isClosed_eq (continuous_snd.comp (continuous_apply i)) continuous_const).measurableSet
  have hnull_pi : (Measure.pi fun _ : Fin n ↦ σ) badPi = 0 := by
    refine measure_iUnion_null fun i ↦ (measure_biUnion_null_iff γ.toFinset.countable_toSet).mpr
      fun p _ ↦ ?_
    rcases n with _ | k
    · exact Fin.elim0 i
    have hqm : MeasurableSet (univ ×ˢ {p.2} : Set (PhaseSpace d)) :=
      MeasurableSet.univ.prod (measurableSet_singleton p.2)
    rw [show {u : Fin (k + 1) → PhaseSpace d | (u i).2 = p.2} =
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ PhaseSpace d) i ⁻¹'
          ((univ ×ˢ {p.2}) ×ˢ univ) by
        ext u; simp [MeasurableEquiv.piFinSuccAbove_apply],
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ σ) i).measure_preimage
        (hqm.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod,
      intensityMeasure_univ_prod_singleton lam m p.2, zero_mul]
  have hle : (∫⁻ u : PinpointedTuple d n,
        bad.indicator (1 : FinitePlatoSpace d → ℝ≥0∞) (tupleToFinitePlato n u)
        ∂((Measure.pi fun _ : Fin n ↦ σ).comap Subtype.val)) ≤
      (Measure.pi fun _ : Fin n ↦ σ) badPi := by
    rw [← lintegral_indicator_one hm_badPi,
      ← lintegral_comap_pinpointedTuple_eq_pi lam m n (measurable_one.indicator hm_badPi)]
    refine lintegral_mono fun u ↦ ?_
    by_cases hdisj :
        Disjoint γ.toPlato.spatialSupport (tupleToFinitePlato n u).toPlato.spatialSupport
    · simp [bad, hdisj]
    · obtain ⟨x, hxγ, hxξ⟩ := not_disjoint_iff.mp hdisj
      obtain ⟨v, hv⟩ := PlatoSpace.mem_spatialSupport.mp hxξ
      rw [← FinitePlatoSpace.pts_def, pts_tupleToFinitePlato, mem_range] at hv
      obtain ⟨i, hi⟩ := hv; obtain ⟨w, hw⟩ := PlatoSpace.mem_spatialSupport.mp hxγ
      rw [indicator_of_mem (show tupleToFinitePlato n u ∈ bad from hdisj),
        indicator_of_mem (mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr
          ⟨(w, x), FinitePlatoSpace.mem_toFinset.mpr (FinitePlatoSpace.pts_def γ ▸ hw),
            congrArg Prod.snd hi⟩⟩)]
      exact le_rfl
  rw [nonpos_iff_eq_zero.mp (hle.trans_eq hnull_pi), mul_zero]

end UnionLeftAndMeasurability

/-! ### 2. Window Poisson law = normalized restricted Lebesgue–Poisson measure (Section 2.3) -/

section WindowPoissonLaw

private lemma lintegral_pi_prod_fn {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (n : ℕ) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u : Fin n → X, (∏ i : Fin n, g (u i)) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      (∫⁻ x, g x ∂μ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : Measurable (fun p : X × (Fin n → X) ↦ g p.1 * ∏ i : Fin n, g (p.2 i)) :=
      (hg.comp measurable_fst).mul
        ((Finset.measurable_prod _ fun i _ ↦ hg.comp (measurable_pi_apply i)).comp measurable_snd)
    simp_rw [fun u : Fin (n + 1) → X ↦ show (∏ i : Fin (n + 1), g (u i)) =
      (fun p : X × (Fin n → X) ↦ g p.1 * ∏ i : Fin n, g (p.2 i))
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0 u) by
      simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ, Fin.tail]]
    rw [(measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).lintegral_comp hm,
      lintegral_prod_mul (f := g) (g := fun v : Fin n → X ↦ ∏ i : Fin n, g (v i)) hg.aemeasurable
        (Finset.measurable_prod _ fun i _ ↦ hg.comp (measurable_pi_apply i)).aemeasurable,
      ih, pow_succ']

private lemma tsum_inv_factorial_mul_pow {I : ℝ≥0∞} (hI : I < ⊤) :
    ∑' n : ℕ, ((n.factorial : ℝ≥0∞)⁻¹) * I ^ n = ENNReal.ofReal (Real.exp I.toReal) := by
  have hterm (n : ℕ) : ((n.factorial : ℝ≥0∞)⁻¹) * I ^ n =
      ENNReal.ofReal (I.toReal ^ n / (n.factorial : ℝ)) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hI.ne]
    rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg, div_eq_mul_inv, mul_comm (I.toReal ^ n),
      ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)), ENNReal.ofReal_natCast]
  simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ div_nonneg
    (pow_nonneg ENNReal.toReal_nonneg n) (Nat.cast_nonneg _))
    (Real.summable_pow_div_factorial I.toReal), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma laplaceFunctional_lebesguePoisson_restrict {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {Λ : Set (PhaseSpace d)} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ)
    {f : PhaseSpace d → ℝ≥0∞} (hf : Measurable f) :
    ((ENNReal.ofReal (Real.exp (-(intensityMeasure lam m Λ).toReal))) •
        ((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).restrict
          (platoSupportedIn d Λ))).laplaceFunctional
        (fun ξ : FinitePlatoSpace d ↦ ξ.toPlato.toConfig.toMeasure) f =
      (ENNReal.expNeg (∫⁻ x in Λ, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
        ∂intensityMeasure lam m) : ℝ≥0∞) := by
  let σ := intensityMeasure lam m
  have hσ_lt : σ Λ < ⊤ :=
    (measure_mono subset_closure).trans_lt hΛb.isCompact_closure.measure_lt_top
  have hm_supp := measurableSet_platoSupportedIn hΛm
  let G : FinitePlatoSpace d → ℝ≥0∞ := (platoSupportedIn d Λ).indicator
    fun ξ ↦ (ENNReal.expNeg (∫⁻ x, f x ∂ξ.toPlato.toConfig.toMeasure) : ℝ≥0∞)
  have hG_meas : Measurable G := (Measure.measurable_expNeg_lintegral
    (PointConfig.measurable_toMeasure.comp
      (PlatoSpace.measurable_toConfig.comp FinitePlatoSpace.measurable_toPlato)) hf).indicator
    hm_supp
  rw [Measure.laplaceFunctional_def, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_indicator hm_supp]
  change ENNReal.ofReal (Real.exp (-(σ Λ).toReal)) * ∫⁻ ξ, G ξ ∂lebesguePoissonMeasurePi0 σ = _
  rw [lintegral_lebesguePoissonMeasurePi0 σ hG_meas]
  let g : PhaseSpace d → ℝ≥0∞ := Λ.indicator fun x ↦ (ENNReal.expNeg (f x) : ℝ≥0∞)
  have hg_meas : Measurable g :=
    (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf)).indicator hΛm
  have hn_eq (n : ℕ) : ∫⁻ u : PinpointedTuple d n, G (tupleToFinitePlato n u)
        ∂((Measure.pi fun _ : Fin n ↦ σ).comap Subtype.val) =
      (∫⁻ x in Λ, (ENNReal.expNeg (f x) : ℝ≥0∞) ∂σ) ^ n := by
    have hpt (u : PinpointedTuple d n) : G (tupleToFinitePlato n u) = ∏ i : Fin n, g (u.1 i) := by
      by_cases hu : ∀ i : Fin n, u.1 i ∈ Λ
      · have hmem : tupleToFinitePlato n u ∈ platoSupportedIn d Λ := by
          rw [mem_platoSupportedIn, pts_tupleToFinitePlato, range_subset_iff]; exact hu
        have hpts : (tupleToFinitePlato n u).toPlato.toConfig.pts = range u.1 := by
          rw [← PlatoSpace.pts_def, ← FinitePlatoSpace.pts_def, pts_tupleToFinitePlato]
        have hlint : ∫⁻ x, f x ∂(tupleToFinitePlato n u).toPlato.toConfig.toMeasure =
            ∑ i : Fin n, f (u.1 i) := by
          rw [PointConfig.lintegral_toMeasure _ hf, ← Equiv.tsum_eq ((Equiv.ofInjective u.1
              u.injective).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hpts])), tsum_fintype]
          rfl
        simp only [G, indicator_of_mem hmem, hlint, ENNReal.expNeg_sum,
          ENNReal.ofNNReal_finsetProd]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [g, hu i]
      · push Not at hu; obtain ⟨i₀, hi₀⟩ := hu
        have hnot : tupleToFinitePlato n u ∉ platoSupportedIn d Λ := by
          rw [mem_platoSupportedIn, pts_tupleToFinitePlato, range_subset_iff]
          exact fun h ↦ hi₀ (h i₀)
        simp only [G, indicator_of_notMem hnot]
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀])).symm
    simp_rw [hpt]
    rw [lintegral_comap_pinpointedTuple_eq_pi lam m n
        (F := fun u : Fin n → PhaseSpace d ↦ ∏ i : Fin n, g (u i))
        (Finset.measurable_prod _ fun i _ ↦ hg_meas.comp (measurable_pi_apply i)),
      lintegral_pi_prod_fn σ n hg_meas, lintegral_indicator hΛm]
  simp_rw [hn_eq]
  let I : ℝ≥0∞ := ∫⁻ x in Λ, (ENNReal.expNeg (f x) : ℝ≥0∞) ∂σ
  have hI_le : I ≤ σ Λ := (setLIntegral_mono_ae measurable_const.aemeasurable
    (Filter.Eventually.of_forall fun x _ ↦
      ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one (f x)))).trans_eq (setLIntegral_one Λ)
  have hI_lt : I < ⊤ := hI_le.trans_lt hσ_lt
  have hsub : ∫⁻ x in Λ, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂σ = σ Λ - I := by
    simpa [I, setLIntegral_one Λ] using MeasureTheory.lintegral_sub (μ := σ.restrict Λ)
      (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf)) hI_lt.ne
      (Filter.Eventually.of_forall fun x ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
  have hsub_ne : σ Λ - I ≠ ⊤ := (tsub_le_self.trans_lt hσ_lt).ne
  rw [tsum_inv_factorial_mul_pow hI_lt, hsub, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, show -(σ Λ).toReal + I.toReal = -((σ Λ).toReal - I.toReal) by ring,
    ← ENNReal.toReal_sub_of_le hI_le hσ_lt.ne]
  conv_lhs => rw [← ENNReal.coe_toNNReal hsub_ne, ENNReal.coe_toReal]
  conv_rhs => rw [← ENNReal.coe_toNNReal hsub_ne, ENNReal.expNeg_coe]
  rfl

/-- Volume identity `ℒ_σ(Π_0(Λ)) = exp(σ(Λ))` for bounded Borel `Λ ⊆ ℝ^d_0 × ℝ^d`. -/
theorem lebesguePoissonMeasurePi0_platoSupportedIn {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {Λ : Set (PhaseSpace d)} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) :
    lebesguePoissonMeasurePi0 (intensityMeasure lam m) (platoSupportedIn d Λ) =
      ENNReal.ofReal (Real.exp (intensityMeasure lam m Λ).toReal) := by
  have hlap := laplaceFunctional_lebesguePoisson_restrict lam m hΛb hΛm
    (f := (0 : PhaseSpace d → ℝ≥0∞)) measurable_zero
  simp only [Measure.laplaceFunctional_zero_test, smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Pi.zero_apply, ENNReal.expNeg_zero, ENNReal.coe_one, tsub_self,
    lintegral_zero] at hlap
  refine (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top).mp (hlap.trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

/-- On `ConfigSpace d`, `configWindowPoissonMeasure lam m Λ` equals the pushforward of the
normalized restricted Lebesgue–Poisson measure `e^{-σ(Λ)} ℒ_σ|_{Π_0(Λ)}`. -/
theorem configWindowPoissonMeasure_eq_map_lebesguePoisson {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {Λ : Set (PhaseSpace d)} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) :
    configWindowPoissonMeasure lam m Λ =
      (ENNReal.ofReal (Real.exp (-(intensityMeasure lam m Λ).toReal))) •
        ((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).restrict
          (platoSupportedIn d Λ)).map (PlatoSpace.toConfig ∘ FinitePlatoSpace.toPlato) := by
  let σ := intensityMeasure lam m
  let Q : Measure (FinitePlatoSpace d) := (ENNReal.ofReal (Real.exp (-(σ Λ).toReal))) •
    ((lebesguePoissonMeasurePi0 σ).restrict (platoSupportedIn d Λ))
  let toMeas (ξ : FinitePlatoSpace d) : Measure (PhaseSpace d) := ξ.toPlato.toConfig.toMeasure
  have hm_inc : Measurable (PlatoSpace.toConfig ∘ FinitePlatoSpace.toPlato :
      FinitePlatoSpace d → ConfigSpace d) :=
    PlatoSpace.measurable_toConfig.comp FinitePlatoSpace.measurable_toPlato
  have hm_toMeas : Measurable toMeas := PointConfig.measurable_toMeasure.comp hm_inc
  have hP_prm := isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure 1 σ hΛm
  rw [one_smul, ← configWindowPoissonMeasure_def] at hP_prm
  have hmap_of :=
    congrArg (fun ρ : Measure (Measure (PhaseSpace d)) ↦ ρ.map PointConfig.ofMeasure)
      (Measure.map_eq_of_laplaceFunctional_eq PointConfig.measurable_toMeasure.aemeasurable
        hm_toMeas.aemeasurable fun f hf ↦ by
          rw [hP_prm.laplaceFunctional_eq_expNeg hf,
            laplaceFunctional_lebesguePoisson_restrict lam m hΛb hΛm hf])
  rw [Measure.map_map PointConfig.measurable_ofMeasure PointConfig.measurable_toMeasure,
    Measure.map_map PointConfig.measurable_ofMeasure hm_toMeas,
    show PointConfig.ofMeasure ∘ PointConfig.toMeasure = (id : ConfigSpace d → ConfigSpace d) from
      funext PointConfig.ofMeasure_toMeasure,
    show PointConfig.ofMeasure ∘ toMeas = PlatoSpace.toConfig ∘ FinitePlatoSpace.toPlato from
      funext fun ξ ↦ PointConfig.ofMeasure_toMeasure ξ.toPlato.toConfig,
    Measure.map_id] at hmap_of
  rw [hmap_of]; exact Measure.map_smul _ hm_inc.aemeasurable

/-- On `PlatoSpace d`, `platoWindowPoissonMeasure lam m Λ` equals the normalized restricted
Lebesgue–Poisson measure pushed forward along `FinitePlatoSpace.toPlato` (Section 2.3). -/
theorem platoWindowPoissonMeasure_eq_map_lebesguePoisson {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    {Λ : Set (PhaseSpace d)} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) :
    platoWindowPoissonMeasure lam m Λ =
      (ENNReal.ofReal (Real.exp (-(intensityMeasure lam m Λ).toReal))) •
        ((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).restrict
          (platoSupportedIn d Λ)).map FinitePlatoSpace.toPlato := by
  have hm_inc : Measurable (PlatoSpace.toConfig ∘ FinitePlatoSpace.toPlato :
      FinitePlatoSpace d → ConfigSpace d) :=
    PlatoSpace.measurable_toConfig.comp FinitePlatoSpace.measurable_toPlato
  have hcfg := configWindowPoissonMeasure_eq_map_lebesguePoisson lam m hΛb hΛm
  rw [← map_toConfig_platoWindowPoissonMeasure lam m hvel hΛm,
    ← Measure.map_smul _ hm_inc.aemeasurable,
    ← Measure.map_map PlatoSpace.measurable_toConfig FinitePlatoSpace.measurable_toPlato,
    Measure.map_smul _ FinitePlatoSpace.measurable_toPlato.aemeasurable] at hcfg
  exact map_injective_of_measurableEmbedding (PlatoSpace.measurableEmbedding_toConfig d) hcfg

/-- On `FinitePlatoSpace d`, pushing `platoPoissonMeasure lam m` forward along `windowToFinite Λ`
gives the normalized restricted Lebesgue–Poisson measure `e^{-σ(Λ)} ℒ_σ|_{Π_0(Λ)}`. -/
theorem platoPoissonMeasure_map_windowToFinite {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    {Λ : Set (PhaseSpace d)} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ) :
    (platoPoissonMeasure lam m).map (FinitePlatoSpace.windowToFinite Λ hΛb) =
      (ENNReal.ofReal (Real.exp (-(intensityMeasure lam m Λ).toReal))) •
        ((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).restrict
          (platoSupportedIn d Λ)) := by
  have hwin : ((platoPoissonMeasure lam m).map (FinitePlatoSpace.windowToFinite Λ hΛb)).map
      FinitePlatoSpace.toPlato = platoWindowPoissonMeasure lam m Λ := by
    rw [Measure.map_map FinitePlatoSpace.measurable_toPlato
        (FinitePlatoSpace.measurable_windowToFinite hΛb hΛm),
      show FinitePlatoSpace.toPlato ∘ FinitePlatoSpace.windowToFinite Λ hΛb =
        PlatoSpace.window Λ from funext fun γ ↦ FinitePlatoSpace.toPlato_windowToFinite Λ hΛb γ,
      ← platoWindowPoissonMeasure_def]
  rw [platoWindowPoissonMeasure_eq_map_lebesguePoisson lam m hvel hΛb hΛm,
    ← Measure.map_smul _ FinitePlatoSpace.measurable_toPlato.aemeasurable] at hwin
  exact map_injective_of_measurableEmbedding FinitePlatoSpace.measurableEmbedding_toPlato hwin

end WindowPoissonLaw

end Papers.arxiv_2212_11902
