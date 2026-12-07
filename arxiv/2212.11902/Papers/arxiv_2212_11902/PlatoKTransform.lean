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


public import Papers.arxiv_2212_11902.FinitePlato

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The `K`-Transform, Coherent States, and `⋆`-Convolution on Plato Space

This module formalizes Definitions 3.4, 3.7, Propositions 3.5 and 3.8, and Example 3.6 of
*Classical gases with singular densities* (`arXiv:2212.11902v3`):

- Finite subconfigurations `FinSub`, `K`-transform `kTransformPi` / `kTransformPiENN`, Möbius
  inverse `kTransformInvPi`, Proposition 3.5 (1)–(5), and counterexample
  `errata_prop3_5_kTransformInvPi_not_bdd`.
- Example 3.6: coherent states `lebesguePoissonExp`, `K`-transform on `ℝ` and `ℝ≥0∞`, boundedness
  when `|f| ≤ 1`, and counterexample `errata_example3_6_lebesguePoissonExp_not_bdd`.
- Definition 3.7 and Proposition 3.8: `starConvPi` / `starConvPiENN`, 3-partition equivalence,
  measurability, and `K(G₁ ⋆ G₂) = K G₁ · K G₂`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v3`, Section 3.1, lines 513–568).

## Formalization Notes

- Proposition 3.5(3) (`arXiv:2212.11902v3`, lines 534–537): `K⁻¹` on bounded measurable cylinder
  functions need not be uniformly bounded; see `errata_prop3_5_kTransformInvPi_not_bdd`.
- Example 3.6 (`arXiv:2212.11902v3`, lines 544–553): `e_ℒ(f)` need not be uniformly bounded when
  `‖f‖_∞ > 1`; see `errata_example3_6_lebesguePoissonExp_not_bdd`.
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


/-! ### 4. Finite subconfigurations, `K`-transform, and Proposition 3.5 (1)–(5) -/

section KTransform

/-- Finite subconfigurations `ξ ⋐ γ` of a Plato configuration `γ ∈ Π(ℝ^d_0 × ℝ^d)`. -/
abbrev FinSub {d : ℕ} (γ : PlatoSpace d) := {ξ : FinitePlatoSpace d // ξ.pts ⊆ γ.pts}

private lemma finSub_toFinset_preimage_injective {d : ℕ} (γ : PlatoSpace d) :
    Injective fun ξ : FinSub γ ↦
      ξ.1.toFinset.preimage (Subtype.val : γ.pts → PhaseSpace d)
        Subtype.val_injective.injOn := fun ξ₁ ξ₂ heq ↦ by
  dsimp only at heq
  exact Subtype.ext (FinitePlatoSpace.ext_pts (Set.ext fun p ↦ ⟨fun hp ↦ by
    have h1 : (⟨p, ξ₁.2 hp⟩ : γ.pts) ∈ ξ₂.1.toFinset.preimage
        (Subtype.val : γ.pts → PhaseSpace d) Subtype.val_injective.injOn := by
      rw [← heq]; exact Finset.mem_preimage.mpr (FinitePlatoSpace.mem_toFinset.mpr hp)
    exact FinitePlatoSpace.mem_toFinset.mp (Finset.mem_preimage.mp h1), fun hp ↦ by
    have h2 : (⟨p, ξ₂.2 hp⟩ : γ.pts) ∈ ξ₁.1.toFinset.preimage
        (Subtype.val : γ.pts → PhaseSpace d) Subtype.val_injective.injOn := by
      rw [heq]; exact Finset.mem_preimage.mpr (FinitePlatoSpace.mem_toFinset.mpr hp)
    exact FinitePlatoSpace.mem_toFinset.mp (Finset.mem_preimage.mp h2)⟩))

/-- Every Plato configuration has at most countably many finite subconfigurations. -/
theorem countable_finSub {d : ℕ} (γ : PlatoSpace d) : Countable (FinSub γ) :=
  have : Countable γ.pts := γ.countable_pts.to_subtype
  (finSub_toFinset_preimage_injective γ).countable

/-- For every bounded set `Λ`, `γ` has only finitely many finite subconfigurations in `Λ`. -/
theorem finite_finSub_inter_of_isBounded {d : ℕ} (γ : PlatoSpace d) {Λ : Set (PhaseSpace d)}
    (hΛ : IsBounded Λ) : {ξ : FinSub γ | ξ.1.pts ⊆ Λ}.Finite := by
  let f : {ξ : FinSub γ // ξ.1.pts ⊆ Λ} → (plato_finite_inter γ hΛ).toFinset.powerset := fun ξ ↦
    ⟨ξ.1.1.toFinset, Finset.mem_powerset.mpr fun p hp ↦ (plato_finite_inter γ hΛ).mem_toFinset.mpr
      ⟨ξ.1.2 (FinitePlatoSpace.mem_toFinset.mp hp), ξ.2 (FinitePlatoSpace.mem_toFinset.mp hp)⟩⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective f fun _ _ h ↦
    Subtype.ext (Subtype.ext (FinitePlatoSpace.toFinset_injective (congrArg Subtype.val h))))

/-- Real-valued `K`-transform `(K G)(γ) = ∑_{ξ ⋐ γ} G(ξ)` (Definition 3.4). -/
def kTransformPi {d : ℕ} (G : FinitePlatoSpace d → ℝ) (γ : PlatoSpace d) : ℝ :=
  ∑' ξ : FinSub γ, G ξ.1

theorem kTransformPi_def {d : ℕ} (G : FinitePlatoSpace d → ℝ) (γ : PlatoSpace d) :
    kTransformPi G γ = ∑' ξ : FinSub γ, G ξ.1 := (rfl)

/-- Extended nonnegative `K`-transform on `ℝ≥0∞`. -/
def kTransformPiENN {d : ℕ} (G : FinitePlatoSpace d → ℝ≥0∞) (γ : PlatoSpace d) : ℝ≥0∞ :=
  ∑' ξ : FinSub γ, G ξ.1

theorem kTransformPiENN_def {d : ℕ} (G : FinitePlatoSpace d → ℝ≥0∞) (γ : PlatoSpace d) :
    kTransformPiENN G γ = ∑' ξ : FinSub γ, G ξ.1 := (rfl)

/-- Inverse `K`-transform `(K⁻¹ F)(γ) = ∑_{ξ ⊆ γ} (-1)^{|γ \ ξ|} F(ξ)` (Proposition 3.5(3)). -/
def kTransformInvPi {d : ℕ} (F : PlatoSpace d → ℝ) (γ : FinitePlatoSpace d) : ℝ :=
  ∑ ξ ∈ γ.toFinset.powerset,
    (-1 : ℝ) ^ (γ.card - ξ.card) * F (γ.toPlato.window (ξ : Set (PhaseSpace d)))

theorem kTransformInvPi_def {d : ℕ} (F : PlatoSpace d → ℝ) (γ : FinitePlatoSpace d) :
    kTransformInvPi F γ = ∑ ξ ∈ γ.toFinset.powerset,
      (-1 : ℝ) ^ (γ.card - ξ.card) * F (γ.toPlato.window (ξ : Set (PhaseSpace d))) := (rfl)

/-- Measurable cylinder functions `ℱB⁰(Π)` depending only on a relatively compact Borel window. -/
def IsCylinderFunPi {d : ℕ} (F : PlatoSpace d → ℝ) : Prop :=
  Measurable F ∧ ∃ Λ : Set (PhaseSpace d),
    MeasurableSet Λ ∧ IsCompact (closure Λ) ∧ ∀ γ : PlatoSpace d, F γ = F (γ.window Λ)

private lemma kTransformPi_eq_sum_powerset {d : ℕ} {G : FinitePlatoSpace d → ℝ}
    {Λ : Set (PhaseSpace d)} (hΛb : IsBounded Λ) (γ : PlatoSpace d)
    (hG : ∀ ξ : FinSub γ, ¬ ξ.1.pts ⊆ Λ → G ξ.1 = 0) :
    kTransformPi G γ =
      ∑ s ∈ (FinitePlatoSpace.windowToFinite Λ hΛb γ).toFinset.powerset,
        G ((FinitePlatoSpace.windowToFinite Λ hΛb γ).window (s : Set (PhaseSpace d))) := by
  rw [kTransformPi_def]
  have hfin := finite_finSub_inter_of_isBounded γ hΛb
  let η := FinitePlatoSpace.windowToFinite Λ hΛb γ
  rw [tsum_eq_sum (s := hfin.toFinset) fun ξ hξ ↦ hG ξ (by simpa using hξ)]
  refine Finset.sum_bij (fun ξ _ ↦ ξ.1.toFinset)
    (fun ξ hξ ↦ Finset.mem_powerset.mpr fun p hp ↦ by
      rw [FinitePlatoSpace.mem_toFinset, FinitePlatoSpace.pts_windowToFinite]
      exact ⟨ξ.2 (FinitePlatoSpace.mem_toFinset.mp hp),
        (hfin.mem_toFinset.mp hξ) (FinitePlatoSpace.mem_toFinset.mp hp)⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (FinitePlatoSpace.toFinset_injective heq))
    (fun s hs ↦ ⟨⟨η.window (s : Set _), by
        rw [FinitePlatoSpace.pts_window, FinitePlatoSpace.pts_windowToFinite]
        exact inter_subset_left.trans inter_subset_left⟩,
      hfin.mem_toFinset.mpr (show (η.window (s : Set _)).pts ⊆ Λ by
        rw [FinitePlatoSpace.pts_window, FinitePlatoSpace.pts_windowToFinite]
        exact inter_subset_left.trans inter_subset_right),
      FinitePlatoSpace.toFinset_window_of_subset (Finset.mem_powerset.mp hs)⟩)
    (fun ξ hξ ↦ congrArg G (FinitePlatoSpace.ext_pts (by
      rw [FinitePlatoSpace.pts_window, FinitePlatoSpace.pts_windowToFinite,
        FinitePlatoSpace.coe_toFinset]
      ext p; exact ⟨fun hp ↦ ⟨⟨ξ.2 hp, (hfin.mem_toFinset.mp hξ) hp⟩, hp⟩, fun ⟨_, hp⟩ ↦ hp⟩)))

/-- On a finite Plato configuration `η`, `kTransformPi G η.toPlato` equals the finite sum over
`η.toFinset.powerset`. -/
theorem kTransformPi_toPlato_eq_sum_powerset {d : ℕ} (G : FinitePlatoSpace d → ℝ)
    (η : FinitePlatoSpace d) :
    kTransformPi G η.toPlato =
      ∑ s ∈ η.toFinset.powerset, G (η.window (s : Set (PhaseSpace d))) := by
  have hbdd : IsBounded η.pts := (η.pts_def ▸ η.finite_pts).isBounded
  have hwin : FinitePlatoSpace.windowToFinite η.pts hbdd η.toPlato = η :=
    FinitePlatoSpace.ext_pts
      (by rw [FinitePlatoSpace.pts_windowToFinite, ← FinitePlatoSpace.pts_def, inter_self])
  simpa only [hwin] using kTransformPi_eq_sum_powerset (G := G) hbdd η.toPlato
    fun ξ h ↦ False.elim (h (by rw [η.pts_def]; exact ξ.2))

private lemma powerset_tupleToFinitePlato_bij {d n : ℕ} (u : PinpointedTuple d n)
    {β : Type*} [AddCommMonoid β] (f : Finset (PhaseSpace d) → β) :
    ∑ s ∈ (tupleToFinitePlato n u).toFinset.powerset, f s =
      ∑ t : Finset (Fin n), by classical exact f (t.image u.1) := by
  classical
  rw [toFinset_tupleToFinitePlato]
  refine (Finset.sum_bij (fun t _ ↦ t.image u.1)
    (fun t _ ↦ Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ t)))
    (fun _ _ _ _ h ↦ Finset.image_injective u.injective h) (fun s hs ↦ ?_)
    (fun _ _ ↦ rfl)).symm
  refine ⟨Finset.univ.filter fun i ↦ u.1 i ∈ s, Finset.mem_univ _, ?_⟩
  ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hp ↦ ?_⟩
  rcases Finset.mem_image.mp (Finset.mem_powerset.mp hs hp) with ⟨i, -, rfl⟩
  exact ⟨i, hp, rfl⟩

private lemma kTransformPi_tupleToFinitePlato {d n : ℕ} (G : FinitePlatoSpace d → ℝ)
    (u : PinpointedTuple d n) :
    kTransformPi G (tupleToFinitePlato n u).toPlato =
      ∑ s : Finset (Fin n), G (FinitePlatoSpace.tupleSub s u) := by
  classical
  rw [kTransformPi_toPlato_eq_sum_powerset, powerset_tupleToFinitePlato_bij u]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [FinitePlatoSpace.window_image_tupleToFinitePlato]

/-- Proposition 3.5(1), window locality: `(K G)(γ) = (K G)(γ ∩ Λ)`. -/
theorem kTransformPi_eq_window {d : ℕ} {G : FinitePlatoSpace d → ℝ} {Λ : Set (PhaseSpace d)}
    (hΛb : IsBounded Λ)
    (hG : ∀ ξ : FinitePlatoSpace d, ξ ∉ platoSupportedIn d Λ → G ξ = 0) (γ : PlatoSpace d) :
    kTransformPi G γ = kTransformPi G (γ.window Λ) := by
  rw [kTransformPi_eq_sum_powerset hΛb γ fun ξ h ↦ hG ξ.1 (mt mem_platoSupportedIn.mp h),
    show γ.window Λ = (FinitePlatoSpace.windowToFinite Λ hΛb γ).toPlato from
      (FinitePlatoSpace.toPlato_windowToFinite Λ hΛb γ).symm,
    kTransformPi_toPlato_eq_sum_powerset]

/-- Proposition 3.5(1), measurability: `K G` is Borel measurable on `Π` for `G ∈ B^0_ls(Π_0)`. -/
@[fun_prop]
theorem measurable_kTransformPi {d : ℕ} {G : FinitePlatoSpace d → ℝ}
    (hG : IsLocallySupportedPi G) : Measurable (kTransformPi G) := by
  rcases isLocallySupportedPi_iff.mp hG with ⟨hmG, Λ, hΛm, hΛc, hsupp⟩
  have hΛb : IsBounded Λ := hΛc.isBounded.subset subset_closure
  rw [show kTransformPi G = (fun η : FinitePlatoSpace d ↦ kTransformPi G η.toPlato) ∘
      FinitePlatoSpace.windowToFinite Λ hΛb from funext fun γ ↦ by
        simp only [Function.comp_apply, FinitePlatoSpace.toPlato_windowToFinite]
        exact kTransformPi_eq_window hΛb hsupp γ]
  refine Measurable.comp ?_ (FinitePlatoSpace.measurable_windowToFinite hΛb hΛm)
  rw [FinitePlatoSpace.measurable_iff_comp_tuple]; intro n
  rw [show (fun η : FinitePlatoSpace d ↦ kTransformPi G η.toPlato) ∘ tupleToFinitePlato n =
      fun u ↦ ∑ s : Finset (Fin n), G (FinitePlatoSpace.tupleSub s u) from
    funext fun u ↦ kTransformPi_tupleToFinitePlato G u]
  exact Finset.measurable_sum _ fun s _ ↦
    hmG.comp (FinitePlatoSpace.continuous_tupleSub s).measurable

/-- Proposition 3.5(1): `K` maps `B^0_ls(Π_0)` (hence `B_ls(Π_0)`) into `ℱB⁰(Π)`. -/
theorem isCylinderFunPi_kTransformPi {d : ℕ} {G : FinitePlatoSpace d → ℝ}
    (hG : IsLocallySupportedPi G) : IsCylinderFunPi (kTransformPi G) := by
  rcases isLocallySupportedPi_iff.mp hG with ⟨hmG, Λ, hΛm, hΛc, hsupp⟩
  exact ⟨measurable_kTransformPi (isLocallySupportedPi_iff.mpr ⟨hmG, Λ, hΛm, hΛc, hsupp⟩),
    Λ, hΛm, hΛc, fun γ ↦ kTransformPi_eq_window (hΛc.isBounded.subset subset_closure) hsupp γ⟩

/-- Proposition 3.5(2): `K` maps `B_bs(Π_0)` into polynomially bounded functions on `Π`. -/
theorem abs_kTransformPi_le_poly {d : ℕ} {G : FinitePlatoSpace d → ℝ}
    (hG : IsBoundedBoundedSupportPi G) :
    ∃ Λ : Set (PhaseSpace d), MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
      ∃ (N : ℕ) (C : ℝ), 0 < C ∧
        ∀ γ : PlatoSpace d, |kTransformPi G γ| ≤ C * (1 + ((γ.pts ∩ Λ).ncard : ℝ)) ^ N := by
  classical
  rcases isBoundedBoundedSupportPi_iff.mp hG with ⟨_, Λ, hΛm, hΛc, N, C, hC, hbd⟩
  have hΛb : IsBounded Λ := hΛc.isBounded.subset subset_closure
  have hsupp : ∀ ξ, ξ ∉ platoSupportedIn d Λ → G ξ = 0 :=
    fun ξ hξ ↦ abs_nonpos_iff.mp (by simpa [hξ] using hbd ξ)
  refine ⟨Λ, hΛm, hΛc, N, C, hC, fun γ ↦ ?_⟩
  rw [kTransformPi_eq_sum_powerset hΛb γ fun ξ h ↦ hsupp ξ.1 (mt mem_platoSupportedIn.mp h)]
  let η := FinitePlatoSpace.windowToFinite Λ hΛb γ
  have hScard : η.toFinset.card = (γ.pts ∩ Λ).ncard := by
    rw [← FinitePlatoSpace.card_def, FinitePlatoSpace.card_eq_ncard,
      FinitePlatoSpace.pts_windowToFinite]
  have hbound : ∀ s ∈ η.toFinset.powerset,
      |G (η.window (s : Set _))| ≤ if s.card ≤ N then C else 0 := fun s hs ↦ by
    have hcard : (η.window (s : Set _)).card = s.card := by
      rw [FinitePlatoSpace.card_def,
        FinitePlatoSpace.toFinset_window_of_subset (Finset.mem_powerset.mp hs)]
    have hsup : η.window (s : Set _) ∈ platoSupportedIn d Λ := by
      rw [mem_platoSupportedIn, FinitePlatoSpace.pts_window, FinitePlatoSpace.pts_windowToFinite]
      exact inter_subset_left.trans inter_subset_right
    by_cases hc : s.card ≤ N <;> simpa [hsup, hcard, hc] using hbd (η.window (s : Set _))
  have hcomb : (η.toFinset.powerset.filter fun s ↦ s.card ≤ N).card ≤
      (1 + η.toFinset.card) ^ N := by
    have hdisj : η.toFinset.powerset.filter (fun s ↦ s.card ≤ N) =
        (Finset.range (N + 1)).biUnion (fun k ↦ η.toFinset.powersetCard k) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
      exact ⟨fun ⟨hs, hc⟩ ↦ ⟨s.card, hc, hs, rfl⟩, fun ⟨_, hk, hs, hcard⟩ ↦ ⟨hs, hcard ▸ hk⟩⟩
    rw [hdisj, Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)),
      add_comm 1, add_pow]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.card_powersetCard, one_pow, mul_one]
    have hch : η.toFinset.card.choose k ≤ η.toFinset.card ^ k := calc
      η.toFinset.card.choose k ≤ k.factorial * η.toFinset.card.choose k :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
      _ = η.toFinset.card.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
      _ ≤ η.toFinset.card ^ k := Nat.descFactorial_le_pow _ _
    exact hch.trans (Nat.le_mul_of_pos_right _
      (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
  calc |∑ s ∈ η.toFinset.powerset, G (η.window (s : Set _))|
      ≤ ∑ s ∈ η.toFinset.powerset, |G (η.window (s : Set _))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ η.toFinset.powerset, (if s.card ≤ N then C else 0) := Finset.sum_le_sum hbound
    _ = C * ((η.toFinset.powerset.filter fun s ↦ s.card ≤ N).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
    _ ≤ C * (1 + ((γ.pts ∩ Λ).ncard : ℝ)) ^ N := by rw [← hScard]; gcongr; exact_mod_cast hcomb

private lemma mobius_sum_powerset {α : Type*} (S : Finset α) (f : Finset α → ℝ) :
    (∑ s ∈ S.powerset, (-1 : ℝ) ^ (S.card - s.card) * ∑ t ∈ s.powerset, f t) = f S ∧
    (∑ s ∈ S.powerset, ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * f t) = f S := by
  classical
  have hneg (R : Finset α) : ∑ r ∈ R.powerset, (-1 : ℝ) ^ r.card = if R = ∅ then 1 else 0 := by
    have h1 : ∑ r ∈ R.powerset, (-1 : ℝ) ^ r.card = ∏ _ ∈ R, ((-1 : ℝ) + 1) := by
      rw [Finset.prod_add]; simp [Finset.prod_const]
    rw [h1, neg_add_cancel, Finset.prod_const]
    by_cases hR : R = ∅
    · subst hR; simp
    · simp [hR, zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hR))]
  have hswap (w : Finset α → Finset α → ℝ) :
      ∑ s ∈ S.powerset, ∑ t ∈ s.powerset, w s t * f t =
        ∑ t ∈ S.powerset, f t * ∑ s ∈ S.powerset.filter (fun s ↦ t ⊆ s), w s t := by
    have h1 : ∀ s ∈ S.powerset, ∑ t ∈ s.powerset, w s t * f t =
        ∑ t ∈ S.powerset, if t ⊆ s then w s t * f t else 0 := fun s hs ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext t; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hts ↦ ⟨hts.trans (Finset.mem_powerset.mp hs), hts⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcoeff (t : Finset α) (ht : t ∈ S.powerset) :
      ∑ s ∈ S.powerset.filter (fun s ↦ t ⊆ s), (-1 : ℝ) ^ (s.card - t.card) =
        if t = S then 1 else 0 := by
    have ht_sub := Finset.mem_powerset.mp ht
    have hbij : ∑ s ∈ S.powerset.filter (fun s ↦ t ⊆ s), (-1 : ℝ) ^ (s.card - t.card) =
        ∑ r ∈ (S \ t).powerset, (-1 : ℝ) ^ r.card :=
      Finset.sum_bij (fun s _ ↦ s \ t)
        (fun s hs ↦ Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
            Subset.rfl))
        (fun s₁ hs₁ s₂ hs₂ heq ↦ by
          rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hs₁).2,
            ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hs₂).2, heq])
        (fun r hr ↦ let hr_sub := Finset.mem_powerset.mp hr
          ⟨r ∪ t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset (hr_sub.trans Finset.sdiff_subset) ht_sub),
            Finset.subset_union_right⟩,
            Finset.union_sdiff_cancel_right (disjoint_sdiff_self_left.mono_left hr_sub)⟩)
        (fun s hs ↦ by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hs).2])
    rw [hbij, hneg]; simp only [Finset.sdiff_eq_empty_iff_subset]
    by_cases h : t = S
    · subst h; simp
    · have hnot : ¬ S ⊆ t := fun hsub ↦ h (Finset.Subset.antisymm ht_sub hsub)
      simp [h, hnot]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _,
      hswap (fun s _ ↦ (-1 : ℝ) ^ (S.card - s.card))]
    have hcoeff1 (t : Finset α) (ht : t ∈ S.powerset) :
        ∑ s ∈ S.powerset.filter (fun s ↦ t ⊆ s), (-1 : ℝ) ^ (S.card - s.card) =
          if t = S then 1 else 0 := by
      have hfac : ∀ s ∈ S.powerset.filter (fun s ↦ t ⊆ s),
          (-1 : ℝ) ^ (S.card - s.card) =
            (-1 : ℝ) ^ (S.card - t.card) * (-1 : ℝ) ^ (s.card - t.card) := fun s hs ↦ by
        have hts : t.card ≤ s.card := Finset.card_le_card (Finset.mem_filter.mp hs).2
        have hsS : s.card ≤ S.card :=
          Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
        rw [← pow_add, show S.card - t.card + (s.card - t.card) =
            S.card - s.card + 2 * (s.card - t.card) by omega, pow_add, pow_mul]; norm_num
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, hcoeff t ht]
      by_cases h : t = S <;> simp [h]
    rw [Finset.sum_congr rfl fun t ht ↦ by rw [hcoeff1 t ht]]; simp
  · rw [hswap (fun s t ↦ (-1 : ℝ) ^ (s.card - t.card)),
      Finset.sum_congr rfl fun t ht ↦ by rw [hcoeff t ht]]; simp

/-- Proposition 3.5(3), left inverse: `K⁻¹ (K G) = G` for every `G : FinitePlatoSpace d → ℝ`. -/
theorem kTransformInvPi_kTransformPi {d : ℕ} (G : FinitePlatoSpace d → ℝ) :
    kTransformInvPi (kTransformPi G) = G := by
  classical
  ext γ; rw [kTransformInvPi_def, FinitePlatoSpace.card_def]
  have hinner (s : Finset (PhaseSpace d)) (hs : s ∈ γ.toFinset.powerset) :
      kTransformPi G (γ.toPlato.window (s : Set _)) =
        ∑ t ∈ s.powerset, G (γ.window (t : Set _)) := by
    rw [← FinitePlatoSpace.toPlato_window, kTransformPi_toPlato_eq_sum_powerset,
      FinitePlatoSpace.toFinset_window_of_subset (Finset.mem_powerset.mp hs)]
    exact Finset.sum_congr rfl fun t ht ↦ congrArg G (FinitePlatoSpace.ext_pts (by
      simp only [FinitePlatoSpace.pts_window, inter_assoc,
        inter_eq_right.mpr (Finset.coe_subset.mpr (Finset.mem_powerset.mp ht))]))
  rw [Finset.sum_congr rfl fun s hs ↦ by rw [hinner s hs],
    (mobius_sum_powerset γ.toFinset fun t ↦ G (γ.window (t : Set _))).1,
    FinitePlatoSpace.coe_toFinset, FinitePlatoSpace.window_self]

/-- Measurability of `kTransformInvPi F` for any Borel measurable `F : PlatoSpace d → ℝ`. -/
@[fun_prop]
theorem measurable_kTransformInvPi {d : ℕ} {F : PlatoSpace d → ℝ} (hF : Measurable F) :
    Measurable (kTransformInvPi F) := by
  classical
  rw [FinitePlatoSpace.measurable_iff_comp_tuple]; intro n
  rw [show kTransformInvPi F ∘ tupleToFinitePlato n = fun u ↦ ∑ s : Finset (Fin n),
      (-1 : ℝ) ^ (n - s.card) * F (FinitePlatoSpace.tupleSub s u).toPlato from funext fun u ↦ by
    simp only [Function.comp_apply, kTransformInvPi_def, card_tupleToFinitePlato]
    rw [powerset_tupleToFinitePlato_bij u]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.card_image_of_injective _ u.injective, ← FinitePlatoSpace.toPlato_window,
      FinitePlatoSpace.window_image_tupleToFinitePlato]]
  exact Finset.measurable_sum _ fun s _ ↦ measurable_const.mul
    (hF.comp (FinitePlatoSpace.measurable_toPlato.comp
      (FinitePlatoSpace.continuous_tupleSub s).measurable))

private lemma kTransformInvPi_eq_zero_of_not_subset {d : ℕ} {F : PlatoSpace d → ℝ}
    {Λ : Set (PhaseSpace d)} (hcyl : ∀ γ : PlatoSpace d, F γ = F (γ.window Λ))
    {γ : FinitePlatoSpace d} (hγ : γ ∉ platoSupportedIn d Λ) : kTransformInvPi F γ = 0 := by
  classical
  obtain ⟨p, hpγ, hpΛ⟩ := not_subset.mp (mt mem_platoSupportedIn.mpr hγ)
  have hp_fin : p ∈ γ.toFinset := FinitePlatoSpace.mem_toFinset.mpr hpγ
  let R := γ.toFinset.erase p
  have hpR : p ∉ R := Finset.notMem_erase p _
  have hpart : γ.toFinset.powerset = R.powerset ∪ R.powerset.image (insert p) := by
    rw [← Finset.insert_erase hp_fin, Finset.powerset_insert]
  have hdisj : Disjoint R.powerset (R.powerset.image (insert p)) :=
    Finset.disjoint_left.mpr fun _ hs1 hs2 ↦ by
      rcases Finset.mem_image.mp hs2 with ⟨t, _, rfl⟩
      exact hpR (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self p t))
  have hinj : Set.InjOn (insert p) (R.powerset : Set (Finset (PhaseSpace d))) :=
    fun t₁ ht₁ t₂ ht₂ heq ↦ by
      have hp₁ : p ∉ t₁ := fun hp ↦ hpR (Finset.mem_powerset.mp ht₁ hp)
      have hp₂ : p ∉ t₂ := fun hp ↦ hpR (Finset.mem_powerset.mp ht₂ hp)
      simpa [Finset.erase_insert hp₁, Finset.erase_insert hp₂] using congrArg (Finset.erase · p) heq
  rw [kTransformInvPi_def, hpart, Finset.sum_union hdisj, Finset.sum_image hinj,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have ht_sub := Finset.mem_powerset.mp ht
  have hpt : p ∉ t := fun hp ↦ hpR (ht_sub hp)
  have hcard_lt : t.card < γ.card := by
    rw [FinitePlatoSpace.card_def]
    exact (Finset.card_le_card ht_sub).trans_lt (Finset.card_erase_lt_of_mem hp_fin)
  have hFeq : F (γ.toPlato.window ((insert p t : Finset _) : Set _)) =
      F (γ.toPlato.window (t : Set _)) := by
    rw [hcyl (γ.toPlato.window _), hcyl (γ.toPlato.window _)]
    exact congrArg F (PlatoSpace.ext_pts (by
      ext q; simp only [PlatoSpace.pts_window, Finset.coe_insert, mem_inter_iff, mem_insert_iff,
        Finset.mem_coe]
      exact ⟨fun ⟨⟨hqγ, hq⟩, hqΛ⟩ ↦ ⟨⟨hqγ, hq.resolve_left fun hqp ↦ hpΛ (hqp ▸ hqΛ)⟩, hqΛ⟩,
        fun ⟨⟨hqγ, hqt⟩, hqΛ⟩ ↦ ⟨⟨hqγ, Or.inr hqt⟩, hqΛ⟩⟩))
  rw [hFeq, Finset.card_insert_of_notMem hpt,
    show γ.card - t.card = (γ.card - (t.card + 1)) + 1 by omega, pow_succ]; ring

/-- Proposition 3.5(3): `K⁻¹` maps measurable cylinder functions into `B^0_ls(Π_0)`. -/
theorem isLocallySupportedPi_kTransformInvPi {d : ℕ} {F : PlatoSpace d → ℝ}
    (hF : IsCylinderFunPi F) : IsLocallySupportedPi (kTransformInvPi F) := by
  rcases hF with ⟨hmF, Λ, hΛm, hΛc, hcyl⟩
  exact isLocallySupportedPi_iff.mpr ⟨measurable_kTransformInvPi hmF, Λ, hΛm, hΛc,
    fun _ hγ ↦ kTransformInvPi_eq_zero_of_not_subset hcyl hγ⟩

/-- Proposition 3.5(3), right inverse: `K (K⁻¹ F) = F` for every `F ∈ ℱB⁰(Π)`. -/
theorem kTransformPi_kTransformInvPi {d : ℕ} {F : PlatoSpace d → ℝ}
    (hF : IsCylinderFunPi F) : kTransformPi (kTransformInvPi F) = F := by
  classical
  rcases hF with ⟨_, Λ, _, hΛc, hcyl⟩
  have hΛb : IsBounded Λ := hΛc.isBounded.subset subset_closure
  ext γ
  rw [kTransformPi_eq_sum_powerset hΛb γ fun ξ h ↦
    kTransformInvPi_eq_zero_of_not_subset hcyl (mt mem_platoSupportedIn.mp h)]
  let η := FinitePlatoSpace.windowToFinite Λ hΛb γ
  have hinner (s : Finset (PhaseSpace d)) (hs : s ∈ η.toFinset.powerset) :
      kTransformInvPi F (η.window (s : Set _)) =
        ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * F (η.toPlato.window (t : Set _)) := by
    rw [kTransformInvPi_def, FinitePlatoSpace.card_def,
      FinitePlatoSpace.toFinset_window_of_subset (Finset.mem_powerset.mp hs)]
    exact Finset.sum_congr rfl fun t ht ↦ congrArg (_ * F ·) (PlatoSpace.ext_pts (by
      simp only [FinitePlatoSpace.toPlato_window, PlatoSpace.pts_window, inter_assoc,
        inter_eq_right.mpr (Finset.coe_subset.mpr (Finset.mem_powerset.mp ht))]))
  rw [Finset.sum_congr rfl hinner,
    (mobius_sum_powerset η.toFinset fun t ↦ F (η.toPlato.window (t : Set _))).2,
    show η.toPlato.window (η.toFinset : Set _) = γ.window Λ from PlatoSpace.ext_pts (by
      rw [PlatoSpace.pts_window, FinitePlatoSpace.coe_toFinset,
        FinitePlatoSpace.toPlato_windowToFinite, PlatoSpace.pts_window,
        FinitePlatoSpace.pts_windowToFinite, inter_self]), ← hcyl γ]

/-- Proposition 3.5(4), additivity of `K` on `B^0_ls(Π_0)`. -/
theorem kTransformPi_add {d : ℕ} {G₁ G₂ : FinitePlatoSpace d → ℝ}
    (h₁ : IsLocallySupportedPi G₁) (h₂ : IsLocallySupportedPi G₂) (γ : PlatoSpace d) :
    kTransformPi (fun ξ ↦ G₁ ξ + G₂ ξ) γ = kTransformPi G₁ γ + kTransformPi G₂ γ := by
  rcases isLocallySupportedPi_iff.mp h₁ with ⟨_, Λ₁, _, hΛ₁c, hsupp₁⟩
  rcases isLocallySupportedPi_iff.mp h₂ with ⟨_, Λ₂, _, hΛ₂c, hsupp₂⟩
  have hΛb : IsBounded (Λ₁ ∪ Λ₂) :=
    (hΛ₁c.isBounded.subset subset_closure).union (hΛ₂c.isBounded.subset subset_closure)
  have h₁' : ∀ ξ : FinSub γ, ¬ ξ.1.pts ⊆ Λ₁ ∪ Λ₂ → G₁ ξ.1 = 0 :=
    fun ξ hξ ↦ hsupp₁ ξ.1 (mt mem_platoSupportedIn.mp fun hsub ↦ hξ (hsub.trans subset_union_left))
  have h₂' : ∀ ξ : FinSub γ, ¬ ξ.1.pts ⊆ Λ₁ ∪ Λ₂ → G₂ ξ.1 = 0 :=
    fun ξ hξ ↦ hsupp₂ ξ.1 (mt mem_platoSupportedIn.mp fun hsub ↦ hξ (hsub.trans subset_union_right))
  rw [kTransformPi_eq_sum_powerset hΛb γ (fun ξ hξ ↦ by rw [h₁' ξ hξ, h₂' ξ hξ, add_zero]),
    kTransformPi_eq_sum_powerset hΛb γ h₁', kTransformPi_eq_sum_powerset hΛb γ h₂',
    Finset.sum_add_distrib]

/-- Proposition 3.5(4), homogeneity of `K`. -/
theorem kTransformPi_smul {d : ℕ} (G : FinitePlatoSpace d → ℝ) (c : ℝ) (γ : PlatoSpace d) :
    kTransformPi (fun ξ ↦ c * G ξ) γ = c * kTransformPi G γ := by
  rw [kTransformPi_def, kTransformPi_def, tsum_mul_left]

/-- Proposition 3.5(4), positivity preservation of `K`. -/
theorem kTransformPi_nonneg {d : ℕ} {G : FinitePlatoSpace d → ℝ} (hG : ∀ ξ, 0 ≤ G ξ)
    (γ : PlatoSpace d) : 0 ≤ kTransformPi G γ :=
  tsum_nonneg fun ξ ↦ hG ξ.1

/-- Proposition 3.5(5): if `G ∈ B^0_ls(Π_0)` (in particular `B_ls(Π_0)`) is continuous on `Π_0`,
then `K G` is continuous on `Π` for the vague topology. -/
theorem continuous_kTransformPi {d : ℕ} {G : FinitePlatoSpace d → ℝ}
    (hG : IsLocallySupportedPi G) (hcont : Continuous G) : Continuous (kTransformPi G) := by
  classical
  rcases isLocallySupportedPi_iff.mp hG with ⟨_, Λ, _, hΛc, hsupp⟩
  rw [continuous_iff_continuousAt]; intro γ
  let K := closure Λ
  obtain ⟨r, hr, hfrontU⟩ := Measure.exists_forall_null_frontier_thickening
    γ.toConfig.toMeasure (fun (_ : Unit) ↦ K) zero_lt_one
  let U := Metric.thickening r K
  have hΛU : Λ ⊆ U := subset_closure.trans (Metric.self_subset_thickening hr.1 K)
  have hUb : IsBounded U := by
    rcases K.eq_empty_or_nonempty with hKe | ⟨x₀, _⟩
    · simp [U, hKe]
    · obtain ⟨R, hR⟩ := hΛc.isBounded.subset_closedBall x₀
      refine (Metric.isBounded_closedBall (x := x₀) (r := R + r)).subset fun p hp ↦ ?_
      obtain ⟨y, hyK, hpy⟩ := Metric.mem_thickening_iff.mp hp
      exact Metric.mem_closedBall.mpr
        ((dist_triangle p y x₀).trans (by linarith [Metric.mem_closedBall.mp (hR hyK)]))
  have hsuppU : ∀ ξ : FinitePlatoSpace d, ξ ∉ platoSupportedIn d U → G ξ = 0 :=
    fun ξ hξ ↦ hsupp ξ (mt mem_platoSupportedIn.mp fun hsub ↦
      (mt mem_platoSupportedIn.mpr hξ) (hsub.trans hΛU))
  let η₀ := FinitePlatoSpace.windowToFinite U hUb γ
  obtain ⟨p, hp_eq⟩ := exists_tupleToFinitePlato η₀
  have hp_range : range p.1 = γ.pts ∩ U := by
    rw [← pts_tupleToFinitePlato p, hp_eq, FinitePlatoSpace.pts_windowToFinite]
  have hγU_card : (γ.pts ∩ U).ncard = η₀.card := by
    rw [← FinitePlatoSpace.pts_windowToFinite U hUb γ, ← FinitePlatoSpace.card_eq_ncard]
  have hrad : ∀ i : Fin η₀.card, ∃ r₁ > 0, Metric.closedBall (p.1 i) r₁ ⊆ U := fun i ↦ by
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp Metric.isOpen_thickening (p.1 i)
      (hp_range ▸ mem_range_self i).2
    exact ⟨r₁ / 2, half_pos hr₁, (Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hball⟩
  choose rU hrU_pos hrU_sub using hrad
  let S : Finset ℝ := insert 1 ((Finset.univ.image rU) ∪
    (((Finset.univ ×ˢ Finset.univ).filter fun q : Fin η₀.card × Fin η₀.card ↦ q.1 ≠ q.2).image
      fun q ↦ dist (p.1 q.1) (p.1 q.2) / 3))
  let ε := S.min' (Finset.insert_nonempty _ _)
  have hε_pos : 0 < ε := (Finset.lt_min'_iff S _).mpr fun x hx ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · exact zero_lt_one
    · exact hrU_pos i
    · exact div_pos (dist_pos.mpr fun h ↦ hij (p.injective h)) three_pos
  have hε_sub (i : Fin η₀.card) : Metric.closedBall (p.1 i) ε ⊆ U :=
    (Metric.closedBall_subset_closedBall (Finset.min'_le S (rU i) (by simp [S]))).trans (hrU_sub i)
  have hε_sep (i j : Fin η₀.card) (hij : i ≠ j) : 2 * ε < dist (p.1 i) (p.1 j) := by
    have hle : ε ≤ dist (p.1 i) (p.1 j) / 3 := Finset.min'_le S _
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩, hij⟩, rfl⟩)))
    have hd : 0 < dist (p.1 i) (p.1 j) := dist_pos.mpr fun h ↦ hij (p.injective h)
    linarith
  have hcount_ev : ∀ {W : Set (PhaseSpace d)}, IsOpen W → IsCompact (closure W) →
      γ.toConfig.toMeasure (frontier W) = 0 →
      ∀ᶠ η in 𝓝 γ, (η.pts ∩ W).ncard = (γ.pts ∩ W).ncard := fun {W} hWo hWcl hWfr ↦ by
    have hreal := LocallyFiniteMeasure.tendsto_measureReal_of_null_frontier
      PlatoSpace.isEmbedding_toLocallyFiniteMeasure.continuous.continuousAt
      hWo.measurableSet hWcl (by rwa [coe_configToLocallyFiniteMeasure])
    filter_upwards [hreal (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))] with η hη
    simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, coe_configToLocallyFiniteMeasure,
      PointConfig.toMeasure_real_apply _ hWo.measurableSet, ← PlatoSpace.pts_def] at hη
    by_contra hne
    have hge : (1 : ℝ) ≤ |((η.pts ∩ W).ncard : ℝ) - ((γ.pts ∩ W).ncard : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |((η.pts ∩ W).ncard : ℤ) - ((γ.pts ∩ W).ncard : ℤ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      exact_mod_cast h1
    linarith
  have hEvU : ∀ᶠ η in 𝓝 γ, (η.pts ∩ U).ncard = η₀.card := by
    simpa only [hγU_card] using
      hcount_ev (W := U) Metric.isOpen_thickening hUb.isCompact_closure (hfrontU ())
  have hEvBall : ∀ (i : Fin η₀.card) {δ : ℝ}, 0 < δ → δ ≤ ε →
      ∀ᶠ η in 𝓝 γ, (η.pts ∩ Metric.ball (p.1 i) δ).ncard = 1 := fun i {δ} hδ0 hδε ↦ by
    have hB_fr_empty : γ.pts ∩ frontier (Metric.ball (p.1 i) δ) = ∅ := by
      ext q; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hqγ hqfr
      have hqcl : q ∈ Metric.closedBall (p.1 i) δ :=
        closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hqfr.1
      obtain ⟨j, rfl⟩ : q ∈ range p.1 :=
        hp_range.symm ▸ ⟨hqγ, hε_sub i (Metric.closedBall_subset_closedBall hδε hqcl)⟩
      by_cases hji : j = i
      · subst hji
        exact hqfr.2 ((Metric.isOpen_ball (x := p.1 j) (ε := δ)).interior_eq.symm ▸
          Metric.mem_ball_self hδ0)
      · linarith [hε_sep j i hji, Metric.mem_closedBall.mp hqcl]
    have hB_fr : γ.toConfig.toMeasure (frontier (Metric.ball (p.1 i) δ)) = 0 := by
      rw [PointConfig.toMeasure_apply _ isClosed_frontier.measurableSet, ← PlatoSpace.pts_def,
        hB_fr_empty, Set.encard_empty, ENat.toENNReal_zero]
    have hB_pts : γ.pts ∩ Metric.ball (p.1 i) δ = {p.1 i} := by
      ext q; simp only [mem_inter_iff, mem_singleton_iff]
      refine ⟨fun ⟨hqγ, hqB⟩ ↦ ?_, by
        rintro rfl; exact ⟨(hp_range ▸ mem_range_self i).1, Metric.mem_ball_self hδ0⟩⟩
      obtain ⟨j, rfl⟩ : q ∈ range p.1 := hp_range.symm ▸
        ⟨hqγ, hε_sub i (Metric.closedBall_subset_closedBall hδε
          (Metric.ball_subset_closedBall hqB))⟩
      by_contra hne
      linarith [hε_sep j i (fun h ↦ hne (congrArg p.1 h)), Metric.mem_ball.mp hqB]
    have hcard1 : (γ.pts ∩ Metric.ball (p.1 i) δ).ncard = 1 := by rw [hB_pts, Set.ncard_singleton]
    simpa only [hcard1] using hcount_ev Metric.isOpen_ball Metric.isBounded_ball.isCompact_closure
      hB_fr
  let Sgood : Set (PlatoSpace d) := {η | (η.pts ∩ U).ncard = η₀.card ∧
    ∀ i : Fin η₀.card, (η.pts ∩ Metric.ball (p.1 i) ε).ncard = 1}
  have hSgood : ∀ᶠ η in 𝓝 γ, η ∈ Sgood := by
    filter_upwards [hEvU, eventually_all.mpr fun i ↦ hEvBall i hε_pos le_rfl] with η h1 h2
    exact ⟨h1, h2⟩
  let pickPt (η : PlatoSpace d) (h : η ∈ Sgood) (i : Fin η₀.card) : PhaseSpace d :=
    (Set.ncard_eq_one.mp (h.2 i)).choose
  have hpick_mem (η : PlatoSpace d) (h : η ∈ Sgood) (i : Fin η₀.card) :
      pickPt η h i ∈ η.pts ∩ Metric.ball (p.1 i) ε :=
    (Set.ncard_eq_one.mp (h.2 i)).choose_spec.symm ▸ mem_singleton _
  let q : PlatoSpace d → PinpointedTuple d η₀.card := fun η ↦
    if h : η ∈ Sgood then
      ⟨pickPt η h, fun i j hx ↦ by
        have hi := hpick_mem η h i; have hj := hpick_mem η h j
        have heq : pickPt η h i = pickPt η h j := Prod.ext (plato_isPinpointed η hi.1 hj.1 hx) hx
        by_contra hij
        have htri : dist (p.1 i) (p.1 j) ≤
            dist (p.1 i) (pickPt η h i) + dist (pickPt η h j) (p.1 j) := by
          rw [← heq]; exact dist_triangle _ _ _
        have hdi : dist (p.1 i) (pickPt η h i) < ε := by
          rw [dist_comm]; exact Metric.mem_ball.mp hi.2
        linarith [hε_sep i j hij, Metric.mem_ball.mp hj.2]⟩
    else p
  have hq_tendsto : Tendsto q (𝓝 γ) (𝓝 p) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro i; rw [Metric.tendsto_nhds]; intro δ hδ
    filter_upwards [hSgood, hEvBall i (lt_min hδ hε_pos) (min_le_right _ _)] with η hη hball
    obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hball
    have hy_mem : y ∈ η.pts ∩ Metric.ball (p.1 i) (min δ ε) := hy.symm ▸ mem_singleton y
    have hqi : (q η).1 i = y := by
      simp only [q, hη, ↓reduceDIte]
      exact (mem_singleton_iff.mp ((Set.ncard_eq_one.mp (hη.2 i)).choose_spec ▸
        ⟨hy_mem.1, Metric.ball_subset_ball (min_le_right _ _) hy_mem.2⟩)).symm
    rw [hqi]; exact (Metric.mem_ball.mp hy_mem.2).trans_le (min_le_left _ _)
  let f : PinpointedTuple d η₀.card → ℝ :=
    fun u ↦ kTransformPi G (tupleToFinitePlato η₀.card u).toPlato
  have hf_cont : Continuous f := by
    rw [show f = fun u ↦ ∑ s : Finset (Fin η₀.card), G (FinitePlatoSpace.tupleSub s u) from
      funext fun u ↦ kTransformPi_tupleToFinitePlato G u]
    exact continuous_sum_finset _ fun s _ ↦ hcont.comp (FinitePlatoSpace.continuous_tupleSub s)
  have hfq : Tendsto (f ∘ q) (𝓝 γ) (𝓝 (kTransformPi G γ)) := by
    have hfp : f p = kTransformPi G γ := by
      dsimp only [f]; rw [hp_eq, FinitePlatoSpace.toPlato_windowToFinite,
        ← kTransformPi_eq_window hUb hsuppU γ]
    exact hfp ▸ hf_cont.continuousAt.tendsto.comp hq_tendsto
  refine hfq.congr' ?_
  filter_upwards [hSgood] with η hη
  have hq_pts : (tupleToFinitePlato η₀.card (q η)).pts = η.pts ∩ U := by
    rw [pts_tupleToFinitePlato]
    have hsub : range (q η).1 ⊆ η.pts ∩ U := by
      rintro _ ⟨i, rfl⟩; simp only [q, hη, ↓reduceDIte]
      have hi := hpick_mem η hη i; exact ⟨hi.1, hε_sub i (Metric.ball_subset_closedBall hi.2)⟩
    have hcard_eq : (range (q η).1).ncard = (η.pts ∩ U).ncard := by
      rw [← pts_tupleToFinitePlato (q η), ← FinitePlatoSpace.card_eq_ncard,
        card_tupleToFinitePlato, hη.1]
    exact Set.eq_of_subset_of_ncard_le hsub hcard_eq.ge (plato_finite_inter η hUb)
  change kTransformPi G (tupleToFinitePlato η₀.card (q η)).toPlato = kTransformPi G η
  rw [PlatoSpace.ext_pts (by rw [← FinitePlatoSpace.pts_def, hq_pts, PlatoSpace.pts_window] :
    (tupleToFinitePlato η₀.card (q η)).toPlato.pts = (η.window U).pts),
    ← kTransformPi_eq_window hUb hsuppU η]

private def unitVel {d : ℕ} (hd : 0 < d) : PuncturedEuclidean d :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h; simp at h0⟩

private def unitBox {d : ℕ} (hd : 0 < d) : Set (PhaseSpace d) :=
  {unitVel hd} ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1

private lemma isCompact_unitBox {d : ℕ} (hd : 0 < d) : IsCompact (unitBox hd) :=
  isCompact_singleton.prod (isCompact_closedBall _ _)

private def nPointInUnitBox {d : ℕ} (hd : 0 < d) (n : ℕ) : FinitePlatoSpace d :=
  tupleToFinitePlato n
    ⟨fun i : Fin n ↦
        (unitVel hd, (((i : ℝ) / (n + 1 : ℝ)) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))),
      fun i j h ↦ by
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h
        simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one] at h0
        have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
        have hi : (i : ℝ) = (j : ℝ) := by
          have := congrArg (· * (n + 1 : ℝ)) h0
          rwa [div_mul_cancel₀ _ hpos, div_mul_cancel₀ _ hpos] at this
        exact Fin.ext (by exact_mod_cast hi)⟩

private lemma pts_nPointInUnitBox_subset {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (nPointInUnitBox hd n).pts ⊆ unitBox hd := by
  rw [nPointInUnitBox, pts_tupleToFinitePlato, range_subset_iff]; intro i
  refine ⟨mem_singleton _, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hi : (i : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast le_trans i.isLt.le (Nat.le_succ n)
  exact (div_le_one (by positivity)).mpr hi

private lemma not_isBoundedLocalSupportPi_of_unbounded {d : ℕ} {G : FinitePlatoSpace d → ℝ}
    (h : ∀ C : ℝ, ∃ γ : FinitePlatoSpace d, C < |G γ|) : ¬ IsBoundedLocalSupportPi G := by
  intro hG
  rcases isBoundedLocalSupportPi_iff.mp hG with ⟨_, C, hC, Λ, _, _, hbd⟩
  obtain ⟨γ, hγ⟩ := h C
  have hle : |G γ| ≤ C := by
    have h1 := hbd γ
    by_cases hmem : γ ∈ platoSupportedIn d Λ
    · simpa [hmem] using h1
    · simp only [indicator_of_notMem hmem, mul_zero] at h1; exact h1.trans hC.le
  linarith

/-- Source erratum witness for Proposition 3.5(3) (`arXiv:2212.11902v3`, lines 534–537): for every
`d > 0`, the bounded measurable cylinder function `F(γ) = (-1)^{|γ ∩ Λ|}` satisfies `|F(γ)| ≤ 1`,
yet `(K⁻¹ F)(γ_n) = (-2)^n` on `n`-point configurations in `Λ`, so `K⁻¹ F ∉ B_ls(Π_0)`. -/
theorem errata_prop3_5_kTransformInvPi_not_bdd {d : ℕ} (hd : 0 < d) :
    ∃ F : PlatoSpace d → ℝ,
      IsCylinderFunPi F ∧ (∀ γ : PlatoSpace d, |F γ| ≤ 1) ∧
        ¬ IsBoundedLocalSupportPi (kTransformInvPi F) := by
  let Λ := unitBox hd
  have hΛc : IsCompact Λ := isCompact_unitBox hd
  have hΛm : MeasurableSet Λ := hΛc.isClosed.measurableSet
  let F : PlatoSpace d → ℝ := fun γ ↦ (-1 : ℝ) ^ (γ.pts ∩ Λ).ncard
  refine ⟨F, ⟨?_, Λ, hΛm, hΛc.isClosed.closure_eq.symm ▸ hΛc,
    fun γ ↦ by simp only [F, PlatoSpace.pts_window, inter_assoc, inter_self]⟩,
    fun γ ↦ by simp [F], not_isBoundedLocalSupportPi_of_unbounded fun C ↦ ?_⟩
  · have hcnt : (fun γ : PlatoSpace d ↦ (γ.pts ∩ Λ).ncard) =
        (fun ω : ConfigSpace d ↦ (ω.pts ∩ Λ).ncard) ∘ PlatoSpace.toConfig :=
      funext fun γ ↦ by rw [Function.comp_apply, PlatoSpace.pts_def]
    exact (Measurable.of_discrete (f := fun n : ℕ ↦ (-1 : ℝ) ^ n)).comp
      (hcnt ▸ (measurable_ncard_inter_of_isBounded hΛc.isBounded hΛm).comp
        PlatoSpace.measurable_toConfig)
  · obtain ⟨n, hn⟩ := exists_nat_gt C
    let γ := nPointInUnitBox hd n
    have hcard : γ.card = n := card_tupleToFinitePlato _
    refine ⟨γ, ?_⟩
    have hval : kTransformInvPi F γ = (-2 : ℝ) ^ n := by
      rw [kTransformInvPi_def]
      have hterm : ∀ s ∈ γ.toFinset.powerset,
          (-1 : ℝ) ^ (γ.card - s.card) * F (γ.toPlato.window (s : Set _)) = (-1 : ℝ) ^ n := by
        intro s hs
        have hs_sub := Finset.mem_powerset.mp hs
        have hs_pts : (s : Set _) ⊆ γ.pts :=
          (Finset.coe_subset.mpr hs_sub).trans (FinitePlatoSpace.coe_toFinset γ).le
        have hncard : ((γ.toPlato.window (s : Set _)).pts ∩ Λ).ncard = s.card := by
          rw [PlatoSpace.pts_window, ← FinitePlatoSpace.pts_def, inter_eq_right.mpr hs_pts,
            inter_eq_left.mpr (hs_pts.trans (pts_nPointInUnitBox_subset hd n)),
            Set.ncard_coe_finset]
        have hle : s.card ≤ n := hcard ▸ (FinitePlatoSpace.card_def γ ▸ Finset.card_le_card hs_sub)
        rw [show F (γ.toPlato.window (s : Set _)) = (-1 : ℝ) ^ s.card from
          by dsimp only [F]; rw [hncard], ← pow_add, hcard, Nat.sub_add_cancel hle]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powerset,
        ← FinitePlatoSpace.card_def, hcard, nsmul_eq_mul,
        show (2 ^ n : ℕ) = (2 : ℝ) ^ n by norm_cast, ← mul_pow]; norm_num
    rw [hval, abs_pow, abs_neg, abs_of_pos two_pos]
    exact hn.trans (by exact_mod_cast Nat.lt_two_pow_self)

end KTransform

/-! ### 5. Lebesgue–Poisson coherent states (Example 3.6) -/

section CoherentStates

/-- Lebesgue–Poisson coherent state `e_ℒ(f, γ) = ∏_{p ∈ γ} f(p)` (Example 3.6). -/
def lebesguePoissonExp {d : ℕ} (f : PhaseSpace d → ℝ) (γ : FinitePlatoSpace d) : ℝ :=
  ∏ p ∈ γ.toFinset, f p

theorem lebesguePoissonExp_def {d : ℕ} (f : PhaseSpace d → ℝ) (γ : FinitePlatoSpace d) :
    lebesguePoissonExp f γ = ∏ p ∈ γ.toFinset, f p := (rfl)
@[simp, grind =] theorem lebesguePoissonExp_empty {d : ℕ} (f : PhaseSpace d → ℝ) :
    lebesguePoissonExp f FinitePlatoSpace.empty = 1 := by simp [lebesguePoissonExp_def]
@[simp, grind =] theorem lebesguePoissonExp_singleton {d : ℕ} (f : PhaseSpace d → ℝ)
    (p : PhaseSpace d) : lebesguePoissonExp f (FinitePlatoSpace.singleton p) = f p := by
  simp [lebesguePoissonExp_def]

private lemma lebesguePoissonExp_tuple {d n : ℕ} (f : PhaseSpace d → ℝ) (u : PinpointedTuple d n) :
    lebesguePoissonExp f (tupleToFinitePlato n u) = ∏ i : Fin n, f (u.1 i) := by
  classical
  rw [lebesguePoissonExp_def, toFinset_tupleToFinitePlato,
    Finset.prod_image fun _ _ _ _ h ↦ u.injective h]

@[fun_prop] theorem measurable_lebesguePoissonExp {d : ℕ} {f : PhaseSpace d → ℝ}
    (hf : Measurable f) : Measurable (lebesguePoissonExp f) := by
  rw [FinitePlatoSpace.measurable_iff_comp_tuple]; intro n
  rw [show lebesguePoissonExp f ∘ tupleToFinitePlato n = fun u ↦ ∏ i : Fin n, f (u.1 i) from
    funext fun u ↦ lebesguePoissonExp_tuple f u]
  exact Finset.measurable_prod _ fun i _ ↦ hf.comp ((continuous_apply i).comp
    (continuous_subtype_val : Continuous (Subtype.val : PinpointedTuple d n → _))).measurable

@[fun_prop] theorem continuous_lebesguePoissonExp {d : ℕ} {f : PhaseSpace d → ℝ}
    (hf : Continuous f) : Continuous (lebesguePoissonExp f) := by
  rw [FinitePlatoSpace.continuous_iff_comp_tuple]; intro n
  rw [show lebesguePoissonExp f ∘ tupleToFinitePlato n = fun u ↦ ∏ i : Fin n, f (u.1 i) from
    funext fun u ↦ lebesguePoissonExp_tuple f u]
  exact continuous_prod_finset _ fun i _ ↦ hf.comp ((continuous_apply i).comp
    (continuous_subtype_val : Continuous (Subtype.val : PinpointedTuple d n → _)))

/-- Every `f : C_c(PhaseSpace d, ℝ)` gives `e_ℒ(f) ∈ B^0_ls(Π_0)`. -/
theorem isLocallySupportedPi_lebesguePoissonExp {d : ℕ} (f : C_c(PhaseSpace d, ℝ)) :
    IsLocallySupportedPi (lebesguePoissonExp f) := by
  refine isLocallySupportedPi_iff.mpr ⟨measurable_lebesguePoissonExp f.continuous.measurable,
    tsupport f, (isClosed_tsupport f).measurableSet,
    (isClosed_tsupport f).closure_eq.symm ▸ f.hasCompactSupport, fun γ hγ ↦ ?_⟩
  obtain ⟨p, hpγ, hpf⟩ := not_subset.mp (mt mem_platoSupportedIn.mpr hγ)
  exact Finset.prod_eq_zero (FinitePlatoSpace.mem_toFinset.mpr hpγ)
    (image_eq_zero_of_notMem_tsupport hpf)

/-- Example 3.6 (finite product form): `(K e_ℒ(f))(γ) = ∏_{p ∈ γ ∩ tsupport f} (1 + f(p))`. -/
theorem kTransformPi_lebesguePoissonExp_eq_finprod {d : ℕ} (f : C_c(PhaseSpace d, ℝ))
    (γ : PlatoSpace d) :
    kTransformPi (lebesguePoissonExp f) γ =
      ∏ p ∈ (FinitePlatoSpace.windowToFinite (tsupport f) f.hasCompactSupport.isBounded γ).toFinset,
        (1 + f p) := by
  classical
  have hsupp : ∀ ξ : FinSub γ, ¬ ξ.1.pts ⊆ tsupport f → lebesguePoissonExp f ξ.1 = 0 :=
    fun ξ hξ ↦ let ⟨p, hpξ, hpf⟩ := not_subset.mp hξ
      Finset.prod_eq_zero (FinitePlatoSpace.mem_toFinset.mpr hpξ)
        (image_eq_zero_of_notMem_tsupport hpf)
  rw [kTransformPi_eq_sum_powerset f.hasCompactSupport.isBounded γ hsupp]
  let η := FinitePlatoSpace.windowToFinite (tsupport f) f.hasCompactSupport.isBounded γ
  rw [Finset.sum_congr rfl fun s hs ↦ by
    rw [lebesguePoissonExp_def,
      FinitePlatoSpace.toFinset_window_of_subset (Finset.mem_powerset.mp hs)]]
  simpa only [Finset.prod_const_one, mul_one, add_comm] using
    (Finset.prod_add (f : PhaseSpace d → ℝ) (fun _ ↦ (1 : ℝ)) η.toFinset).symm

/-- Example 3.6: `(K e_ℒ(f))(γ) = ∏' p : γ.pts, (1 + f p)`. -/
theorem kTransformPi_lebesguePoissonExp {d : ℕ} (f : C_c(PhaseSpace d, ℝ)) (γ : PlatoSpace d) :
    kTransformPi (lebesguePoissonExp f) γ = ∏' p : γ.pts, (1 + f p.1) := by
  classical
  rw [kTransformPi_lebesguePoissonExp_eq_finprod]
  let η := FinitePlatoSpace.windowToFinite (tsupport f) f.hasCompactSupport.isBounded γ
  let T : Finset γ.pts := η.toFinset.preimage Subtype.val Subtype.val_injective.injOn
  have hmul : ∀ p : γ.pts, p ∉ T → 1 + f p.1 = 1 := fun p hp ↦ by
    have hnot : p.1 ∉ tsupport f := fun hmem ↦ hp (Finset.mem_preimage.mpr
      (FinitePlatoSpace.mem_toFinset.mpr (by
        rw [FinitePlatoSpace.pts_windowToFinite]; exact ⟨p.2, hmem⟩)))
    simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [tprod_eq_prod hmul]
  refine (Finset.prod_bij (fun p _ ↦ p.1) (fun _ hp ↦ Finset.mem_preimage.mp hp)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)).symm
  have hqm : q ∈ γ.pts ∩ tsupport f := by
    rw [← FinitePlatoSpace.pts_windowToFinite (tsupport f) f.hasCompactSupport.isBounded γ]
    exact FinitePlatoSpace.mem_toFinset.mp hq
  exact ⟨⟨q, hqm.1⟩, Finset.mem_preimage.mpr hq, rfl⟩

/-- Extended nonnegative Example 3.6: for any `f : PhaseSpace d → ℝ≥0∞` and `γ : PlatoSpace d`,
`kTransformPiENN (fun ξ ↦ ∏ p ∈ ξ.toFinset, f p) γ = ∏' p : γ.pts, (1 + f p.1)`. -/
theorem kTransformPiENN_lebesguePoissonExp {d : ℕ} (f : PhaseSpace d → ℝ≥0∞) (γ : PlatoSpace d) :
    kTransformPiENN (fun ξ ↦ ∏ p ∈ ξ.toFinset, f p) γ = ∏' p : γ.pts, (1 + f p.1) := by
  classical
  have hhasProd : HasProd (fun p : γ.pts ↦ 1 + f p.1) (⨆ S : Finset γ.pts, ∏ p ∈ S, (1 + f p.1)) :=
    tendsto_atTop_iSup fun _ _ hsub ↦ Finset.prod_le_prod_of_subset_of_one_le hsub fun _ _ _ ↦
      le_self_add
  rw [hhasProd.tprod_eq, kTransformPiENN_def, tsum_eq_iSup_sum]
  refine le_antisymm (iSup_le fun F ↦ ?_) (iSup_le fun S ↦ ?_)
  · let toSubFin : FinSub γ → Finset γ.pts :=
      fun ξ ↦ ξ.1.toFinset.preimage Subtype.val Subtype.val_injective.injOn
    let S : Finset γ.pts := F.biUnion toSubFin
    calc ∑ ξ ∈ F, ∏ p ∈ ξ.1.toFinset, f p
        = ∑ ξ ∈ F, ∏ p ∈ toSubFin ξ, f p.1 := Finset.sum_congr rfl fun ξ _ ↦
            (Finset.prod_bij (fun p _ ↦ p.1) (fun _ hp ↦ Finset.mem_preimage.mp hp)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun q hq ↦ ⟨⟨q, ξ.2 (FinitePlatoSpace.mem_toFinset.mp hq)⟩,
                Finset.mem_preimage.mpr hq, rfl⟩) (fun _ _ ↦ rfl)).symm
      _ = ∑ s ∈ F.image toSubFin, ∏ p ∈ s, f p.1 :=
          (Finset.sum_image (f := fun s : Finset γ.pts ↦ ∏ p ∈ s, f p.1)
            (finSub_toFinset_preimage_injective γ).injOn).symm
      _ ≤ ∑ s ∈ S.powerset, ∏ p ∈ s, f p.1 := Finset.sum_le_sum_of_subset fun s hs ↦ by
          rcases Finset.mem_image.mp hs with ⟨ξ, hξ, rfl⟩
          exact Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem toSubFin hξ)
      _ = ∏ p ∈ S, (1 + f p.1) := by
          simpa only [Finset.prod_const_one, mul_one, add_comm] using
            (Finset.prod_add (fun p : γ.pts ↦ f p.1) (fun _ ↦ (1 : ℝ≥0∞)) S).symm
      _ ≤ ⨆ T : Finset γ.pts, ∏ p ∈ T, (1 + f p.1) :=
          le_iSup (fun T : Finset γ.pts ↦ ∏ p ∈ T, (1 + f p.1)) S
  · let toSub : Finset γ.pts → FinSub γ := fun s ↦
      ⟨FinitePlatoSpace.ofFinset (s.image Subtype.val) fun p₁ hp₁ p₂ hp₂ hx ↦ by
          rcases Finset.mem_image.mp hp₁ with ⟨q₁, -, rfl⟩
          rcases Finset.mem_image.mp hp₂ with ⟨q₂, -, rfl⟩
          exact plato_isPinpointed γ q₁.2 q₂.2 hx,
        by rw [FinitePlatoSpace.pts_ofFinset, Finset.coe_image]; rintro _ ⟨q, -, rfl⟩; exact q.2⟩
    have hinj : Set.InjOn toSub (S.powerset : Set (Finset γ.pts)) := fun s₁ _ s₂ _ heq ↦ by
      have hpts := congrArg (fun ξ : FinSub γ ↦ ξ.1.pts) heq
      simp only [toSub, FinitePlatoSpace.pts_ofFinset, Finset.coe_image] at hpts
      ext p; simpa [Subtype.val_injective.mem_set_image] using
        show p.1 ∈ Subtype.val '' (s₁ : Set γ.pts) ↔ p.1 ∈ Subtype.val '' (s₂ : Set γ.pts) by
          rw [hpts]
    calc ∏ p ∈ S, (1 + f p.1)
        = ∑ s ∈ S.powerset, ∏ p ∈ s, f p.1 := by
          simpa only [Finset.prod_const_one, mul_one, add_comm] using
            Finset.prod_add (fun p : γ.pts ↦ f p.1) (fun _ ↦ (1 : ℝ≥0∞)) S
      _ = ∑ ξ ∈ S.powerset.image toSub, ∏ p ∈ ξ.1.toFinset, f p := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_congr rfl fun s _ ↦ by
            simp only [toSub, FinitePlatoSpace.toFinset_ofFinset]
            exact (Finset.prod_image fun _ _ _ _ h ↦ Subtype.ext h).symm
      _ ≤ ⨆ F : Finset (FinSub γ), ∑ ξ ∈ F, ∏ p ∈ ξ.1.toFinset, f p :=
          le_iSup (fun F : Finset (FinSub γ) ↦ ∑ ξ ∈ F, ∏ p ∈ ξ.1.toFinset, f p) _

/-- Example 3.6 (sharp boundedness): if `f : C_c(PhaseSpace d, ℝ)` satisfies `∀ p, |f p| ≤ 1`,
then `e_ℒ(f) ∈ B_ls(Π_0)`. -/
theorem isBoundedLocalSupportPi_lebesguePoissonExp_of_abs_le_one {d : ℕ}
    (f : C_c(PhaseSpace d, ℝ)) (hf : ∀ p : PhaseSpace d, |f p| ≤ 1) :
    IsBoundedLocalSupportPi (lebesguePoissonExp f) := by
  refine isBoundedLocalSupportPi_iff.mpr ⟨measurable_lebesguePoissonExp f.continuous.measurable,
    1, zero_lt_one, tsupport f, (isClosed_tsupport f).measurableSet,
    (isClosed_tsupport f).closure_eq.symm ▸ f.hasCompactSupport, fun γ ↦ ?_⟩
  by_cases hγ : γ ∈ platoSupportedIn d (tsupport f)
  · simp only [indicator_of_mem hγ, Pi.one_apply, mul_one, lebesguePoissonExp_def, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun p _ ↦ hf p
  · obtain ⟨p, hpγ, hpf⟩ := not_subset.mp (mt mem_platoSupportedIn.mpr hγ)
    have h0 : lebesguePoissonExp f γ = 0 := Finset.prod_eq_zero
      (FinitePlatoSpace.mem_toFinset.mpr hpγ) (image_eq_zero_of_notMem_tsupport hpf)
    simp [h0, indicator_of_notMem hγ]

/-- Source erratum witness for Example 3.6 (`arXiv:2212.11902v3`, lines 544–553): for every
`d > 0`, there exists `f : C_c(PhaseSpace d, ℝ)` with `e_ℒ(f) ∉ B_ls(Π_0)`. -/
theorem errata_example3_6_lebesguePoissonExp_not_bdd {d : ℕ} (hd : 0 < d) :
    ∃ f : C_c(PhaseSpace d, ℝ), ¬ IsBoundedLocalSupportPi (lebesguePoissonExp f) := by
  obtain ⟨g, hg1, hgcomp, -, -⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_unitBox hd) isOpen_univ
      (subset_univ _)
  let f : C_c(PhaseSpace d, ℝ) := ⟨(2 : ℝ) • g, HasCompactSupport.smul_left hgcomp⟩
  refine ⟨f, not_isBoundedLocalSupportPi_of_unbounded fun C ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let γ := nPointInUnitBox hd n
  refine ⟨γ, ?_⟩
  have hval : lebesguePoissonExp f γ = (2 : ℝ) ^ n := by
    rw [lebesguePoissonExp_def, Finset.prod_congr rfl fun p hp ↦ by
      have hpbox := pts_nPointInUnitBox_subset hd n (FinitePlatoSpace.mem_toFinset.mp hp)
      change (2 : ℝ) * g p = 2; rw [hg1 hpbox, Pi.one_apply, mul_one],
      Finset.prod_const, ← FinitePlatoSpace.card_def,
      show γ.card = n from card_tupleToFinitePlato _]
  rw [hval, abs_of_pos (by positivity)]
  exact hn.trans (by exact_mod_cast Nat.lt_two_pow_self)

end CoherentStates

/-! ### 6. The `⋆`-convolution (Definition 3.7 and Proposition 3.8) -/

section StarConvolution

/-- Real-valued `⋆`-convolution `(G₁ ⋆ G₂)(γ)` on `Π_0(ℝ^d_0 × ℝ^d)` (Definition 3.7). -/
def starConvPi {d : ℕ} (G₁ G₂ : FinitePlatoSpace d → ℝ) (γ : FinitePlatoSpace d) : ℝ := by
  classical
  exact ∑ p ∈ (γ.toFinset.powerset ×ˢ γ.toFinset.powerset).filter
      (fun p ↦ p.1 ∪ p.2 = γ.toFinset),
    G₁ (γ.window (p.1 : Set (PhaseSpace d))) * G₂ (γ.window (p.2 : Set (PhaseSpace d)))

/-- Extended nonnegative `⋆`-convolution on `ℝ≥0∞`. -/
def starConvPiENN {d : ℕ} (G₁ G₂ : FinitePlatoSpace d → ℝ≥0∞) (γ : FinitePlatoSpace d) : ℝ≥0∞ := by
  classical
  exact ∑ p ∈ (γ.toFinset.powerset ×ˢ γ.toFinset.powerset).filter
      (fun p ↦ p.1 ∪ p.2 = γ.toFinset),
    G₁ (γ.window (p.1 : Set (PhaseSpace d))) * G₂ (γ.window (p.2 : Set (PhaseSpace d)))

/-- Ordered 3-partitions `𝒫^3_∅(γ)` of `γ.toFinset` into possibly empty pairwise disjoint parts. -/
def threePartitions {d : ℕ} (γ : FinitePlatoSpace d) :
    Finset (Finset (PhaseSpace d) × Finset (PhaseSpace d) × Finset (PhaseSpace d)) := by
  classical
  exact (γ.toFinset.powerset ×ˢ γ.toFinset.powerset ×ˢ γ.toFinset.powerset).filter
    fun p ↦ Disjoint p.1 p.2.1 ∧ Disjoint p.1 p.2.2 ∧ Disjoint p.2.1 p.2.2 ∧
      p.1 ∪ p.2.1 ∪ p.2.2 = γ.toFinset

/-- Exact equivalence of `starConvPi` with summing over ordered 3-partitions `(ξ₁, ξ₂, ξ₃)`
(Definition 3.7). -/
theorem starConvPi_eq_three_partitions {d : ℕ} (G₁ G₂ : FinitePlatoSpace d → ℝ)
    (γ : FinitePlatoSpace d) :
    starConvPi G₁ G₂ γ =
      ∑ p ∈ threePartitions γ,
        G₁ (γ.window ((p.1 : Set (PhaseSpace d)) ∪ p.2.1)) *
          G₂ (γ.window ((p.2.1 : Set (PhaseSpace d)) ∪ p.2.2)) := by
  classical
  unfold starConvPi threePartitions
  refine Finset.sum_bij (fun x _ ↦ (x.1 \ x.2, x.1 ∩ x.2, x.2 \ x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hx ⊢
    refine ⟨⟨Finset.sdiff_subset.trans hx.1.1, Finset.inter_subset_left.trans hx.1.1,
      Finset.sdiff_subset.trans hx.1.2⟩,
      disjoint_sdiff_self_left.mono_right Finset.inter_subset_right,
      Finset.disjoint_left.mpr fun p h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1,
      disjoint_sdiff_self_right.mono_left Finset.inter_subset_left, ?_⟩
    rw [Finset.sdiff_union_inter, Finset.union_sdiff_self_eq_union, hx.2]
  · rintro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ heq
    have h1 : A₁ \ B₁ = A₂ \ B₂ := congrArg Prod.fst heq
    have h2 : A₁ ∩ B₁ = A₂ ∩ B₂ := congrArg (fun p ↦ p.2.1) heq
    have h3 : B₁ \ A₁ = B₂ \ A₂ := congrArg (fun p ↦ p.2.2) heq
    exact Prod.ext (by rw [← Finset.sdiff_union_inter A₁ B₁, ← Finset.sdiff_union_inter A₂ B₂, h1,
      h2]) (by rw [← Finset.sdiff_union_inter B₁ A₁, ← Finset.sdiff_union_inter B₂ A₂, h3,
      Finset.inter_comm B₁ A₁, Finset.inter_comm B₂ A₂, h2])
  · rintro ⟨ξ₁, ξ₂, ξ₃⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp ⊢
    rcases hp with ⟨⟨h1, h2, h3⟩, hd12, hd13, hd23, hun⟩
    refine ⟨(ξ₁ ∪ ξ₂, ξ₂ ∪ ξ₃), ⟨⟨Finset.union_subset h1 h2, Finset.union_subset h2 h3⟩,
      by ext p; simp only [← hun, Finset.mem_union]; tauto⟩, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · ext p; simp only [Finset.mem_sdiff, Finset.mem_union]
      have h12 : p ∈ ξ₁ → p ∉ ξ₂ := fun hp ↦ Finset.disjoint_left.mp hd12 hp
      have h13 : p ∈ ξ₁ → p ∉ ξ₃ := fun hp ↦ Finset.disjoint_left.mp hd13 hp
      tauto
    · ext p; simp only [Finset.mem_inter, Finset.mem_union]
      have h13 : p ∈ ξ₁ → p ∉ ξ₃ := fun hp ↦ Finset.disjoint_left.mp hd13 hp
      tauto
    · ext p; simp only [Finset.mem_sdiff, Finset.mem_union]
      have h13 : p ∈ ξ₃ → p ∉ ξ₁ := fun hp ↦ Finset.disjoint_right.mp hd13 hp
      have h23 : p ∈ ξ₃ → p ∉ ξ₂ := fun hp ↦ Finset.disjoint_right.mp hd23 hp
      tauto
  · rintro ⟨A, B⟩ _
    dsimp only
    rw [show ((A \ B : Finset (PhaseSpace d)) : Set (PhaseSpace d)) ∪ (A ∩ B : Finset _) = A by
        rw [← Finset.coe_union, Finset.sdiff_union_inter],
      show ((A ∩ B : Finset (PhaseSpace d)) : Set (PhaseSpace d)) ∪ (B \ A : Finset _) = B by
        rw [← Finset.coe_union, Finset.union_comm, Finset.inter_comm, Finset.sdiff_union_inter]]

private lemma starConv_tuple_eq {d n : ℕ} {β : Type*} [CommSemiring β]
    (G₁ G₂ : FinitePlatoSpace d → β) (u : PinpointedTuple d n) : by
      classical
      exact (∑ p ∈ ((tupleToFinitePlato n u).toFinset.powerset ×ˢ
            (tupleToFinitePlato n u).toFinset.powerset).filter
          (fun p ↦ p.1 ∪ p.2 = (tupleToFinitePlato n u).toFinset),
          G₁ ((tupleToFinitePlato n u).window (p.1 : Set _)) *
            G₂ ((tupleToFinitePlato n u).window (p.2 : Set _))) =
        ∑ p ∈ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
            (fun p ↦ p.1 ∪ p.2 = Finset.univ),
          G₁ (FinitePlatoSpace.tupleSub p.1 u) * G₂ (FinitePlatoSpace.tupleSub p.2 u) := by
  classical
  have htoFin : (tupleToFinitePlato n u).toFinset = Finset.univ.image u.1 :=
    toFinset_tupleToFinitePlato u
  rw [Finset.sum_filter, Finset.sum_product, powerset_tupleToFinitePlato_bij u]
  simp_rw [powerset_tupleToFinitePlato_bij u]
  rw [← Finset.sum_product', Finset.sum_filter]
  refine Finset.sum_congr rfl fun ⟨A, B⟩ _ ↦ ?_
  have heq : A.image u.1 ∪ B.image u.1 = (tupleToFinitePlato n u).toFinset ↔
      A ∪ B = Finset.univ := by
    rw [htoFin, ← Finset.image_union]
    exact ⟨fun h ↦ Finset.image_injective u.injective h, fun h ↦ h ▸ rfl⟩
  by_cases h : A ∪ B = Finset.univ
  · simp only [h, heq.mpr h, ↓reduceIte, FinitePlatoSpace.window_image_tupleToFinitePlato]
  · simp only [h, mt heq.mp h, ↓reduceIte]

private lemma measurable_starConv_aux {d : ℕ} {β : Type*} [CommSemiring β] [MeasurableSpace β]
    [MeasurableAdd₂ β] [MeasurableMul₂ β] {G₁ G₂ : FinitePlatoSpace d → β}
    (h₁ : Measurable G₁) (h₂ : Measurable G₂) :
    Measurable fun γ : FinitePlatoSpace d ↦ by
      classical
      exact ∑ p ∈ (γ.toFinset.powerset ×ˢ γ.toFinset.powerset).filter
          (fun p ↦ p.1 ∪ p.2 = γ.toFinset),
        G₁ (γ.window (p.1 : Set _)) * G₂ (γ.window (p.2 : Set _)) := by
  classical
  rw [FinitePlatoSpace.measurable_iff_comp_tuple]; intro n
  rw [show (fun γ : FinitePlatoSpace d ↦ ∑ p ∈ (γ.toFinset.powerset ×ˢ γ.toFinset.powerset).filter
        (fun p ↦ p.1 ∪ p.2 = γ.toFinset),
        G₁ (γ.window (p.1 : Set _)) * G₂ (γ.window (p.2 : Set _))) ∘ tupleToFinitePlato n =
      fun u ↦ ∑ p ∈ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
          (fun p ↦ p.1 ∪ p.2 = Finset.univ),
        G₁ (FinitePlatoSpace.tupleSub p.1 u) * G₂ (FinitePlatoSpace.tupleSub p.2 u) from
    funext fun u ↦ starConv_tuple_eq G₁ G₂ u]
  exact Finset.measurable_sum _ fun p _ ↦
    (h₁.comp (FinitePlatoSpace.continuous_tupleSub p.1).measurable).mul
      (h₂.comp (FinitePlatoSpace.continuous_tupleSub p.2).measurable)

@[fun_prop] theorem measurable_starConvPi {d : ℕ} {G₁ G₂ : FinitePlatoSpace d → ℝ}
    (h₁ : Measurable G₁) (h₂ : Measurable G₂) : Measurable (starConvPi G₁ G₂) :=
  measurable_starConv_aux h₁ h₂

@[fun_prop] theorem measurable_starConvPiENN {d : ℕ} {G₁ G₂ : FinitePlatoSpace d → ℝ≥0∞}
    (h₁ : Measurable G₁) (h₂ : Measurable G₂) : Measurable (starConvPiENN G₁ G₂) :=
  measurable_starConv_aux h₁ h₂

/-- Proposition 3.8: for `G₁, G₂ ∈ B^0_ls(Π_0)` (in particular `B_ls(Π_0)`),
`K(G₁ ⋆ G₂) = K G₁ · K G₂`. -/
theorem kTransformPi_starConvPi {d : ℕ} {G₁ G₂ : FinitePlatoSpace d → ℝ}
    (h₁ : IsLocallySupportedPi G₁) (h₂ : IsLocallySupportedPi G₂) (γ : PlatoSpace d) :
    kTransformPi (starConvPi G₁ G₂) γ = kTransformPi G₁ γ * kTransformPi G₂ γ := by
  classical
  rcases isLocallySupportedPi_iff.mp h₁ with ⟨_, Λ₁, _, hΛ₁c, hsupp₁⟩
  rcases isLocallySupportedPi_iff.mp h₂ with ⟨_, Λ₂, _, hΛ₂c, hsupp₂⟩
  let Λ := Λ₁ ∪ Λ₂
  have hΛb : IsBounded Λ :=
    (hΛ₁c.isBounded.subset subset_closure).union (hΛ₂c.isBounded.subset subset_closure)
  have h₁' : ∀ ξ : FinSub γ, ¬ ξ.1.pts ⊆ Λ → G₁ ξ.1 = 0 :=
    fun ξ hξ ↦ hsupp₁ ξ.1 (mt mem_platoSupportedIn.mp fun hsub ↦ hξ (hsub.trans subset_union_left))
  have h₂' : ∀ ξ : FinSub γ, ¬ ξ.1.pts ⊆ Λ → G₂ ξ.1 = 0 :=
    fun ξ hξ ↦ hsupp₂ ξ.1 (mt mem_platoSupportedIn.mp fun hsub ↦ hξ (hsub.trans subset_union_right))
  have hconv_supp : ∀ ξ : FinSub γ, ¬ ξ.1.pts ⊆ Λ → starConvPi G₁ G₂ ξ.1 = 0 := fun ξ hξ ↦ by
    unfold starConvPi
    refine Finset.sum_eq_zero fun ⟨A, B⟩ hp ↦ ?_
    have hAB : A ∪ B = ξ.1.toFinset := (Finset.mem_filter.mp hp).2
    by_cases hA : ξ.1.window (A : Set _) ∈ platoSupportedIn d Λ₁
    · have hBnot : ξ.1.window (B : Set _) ∉ platoSupportedIn d Λ₂ := fun hB' ↦ hξ <| by
        rw [← FinitePlatoSpace.coe_toFinset, ← hAB, Finset.coe_union]
        have h1 := mem_platoSupportedIn.mp hA; have h2 := mem_platoSupportedIn.mp hB'
        rw [FinitePlatoSpace.pts_window, inter_eq_right.mpr (by
          rw [← FinitePlatoSpace.coe_toFinset, ← hAB, Finset.coe_union]; exact subset_union_left)]
          at h1
        rw [FinitePlatoSpace.pts_window, inter_eq_right.mpr (by
          rw [← FinitePlatoSpace.coe_toFinset, ← hAB, Finset.coe_union]; exact subset_union_right)]
          at h2
        exact union_subset (h1.trans subset_union_left) (h2.trans subset_union_right)
      rw [hsupp₂ _ hBnot, mul_zero]
    · rw [hsupp₁ _ hA, zero_mul]
  rw [kTransformPi_eq_sum_powerset hΛb γ hconv_supp, kTransformPi_eq_sum_powerset hΛb γ h₁',
    kTransformPi_eq_sum_powerset hΛb γ h₂', Finset.sum_mul_sum, ← Finset.sum_product']
  let η := FinitePlatoSpace.windowToFinite Λ hΛb γ
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : Finset (PhaseSpace d) × Finset (PhaseSpace d) ↦ p.1 ∪ p.2)
    (t := η.toFinset.powerset) fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      exact Finset.mem_powerset.mpr (Finset.union_subset hp.1 hp.2)]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  unfold starConvPi
  rw [FinitePlatoSpace.toFinset_window_of_subset (Finset.mem_powerset.mp hC)]
  refine Finset.sum_congr ?_ fun ⟨A, B⟩ hp ↦ ?_
  · ext ⟨A, B⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨fun ⟨⟨hA, hB⟩, hAB⟩ ↦ ⟨⟨hA.trans (Finset.mem_powerset.mp hC),
        hB.trans (Finset.mem_powerset.mp hC)⟩, hAB⟩,
      fun ⟨_, hAB⟩ ↦ ⟨⟨hAB ▸ Finset.subset_union_left, hAB ▸ Finset.subset_union_right⟩, hAB⟩⟩
  · have hAB : A ∪ B = C := (Finset.mem_filter.mp hp).2
    have hAC : (A : Set (PhaseSpace d)) ⊆ (C : Set (PhaseSpace d)) :=
      Finset.coe_subset.mpr (hAB ▸ Finset.subset_union_left)
    have hBC : (B : Set (PhaseSpace d)) ⊆ (C : Set (PhaseSpace d)) :=
      Finset.coe_subset.mpr (hAB ▸ Finset.subset_union_right)
    rw [show (η.window (C : Set _)).window (A : Set _) = η.window (A : Set _) from
        FinitePlatoSpace.ext_pts (by
          simp only [FinitePlatoSpace.pts_window, inter_assoc, inter_eq_right.mpr hAC]),
      show (η.window (C : Set _)).window (B : Set _) = η.window (B : Set _) from
        FinitePlatoSpace.ext_pts (by
          simp only [FinitePlatoSpace.pts_window, inter_assoc, inter_eq_right.mpr hBC])]

/-- Extended nonnegative Proposition 3.8: `K(G₁ ⋆ G₂) = K G₁ · K G₂` on `ℝ≥0∞`. -/
theorem kTransformPiENN_starConvPiENN {d : ℕ} (G₁ G₂ : FinitePlatoSpace d → ℝ≥0∞)
    (γ : PlatoSpace d) :
    kTransformPiENN (starConvPiENN G₁ G₂) γ = kTransformPiENN G₁ γ * kTransformPiENN G₂ γ := by
  classical
  rw [kTransformPiENN_def, kTransformPiENN_def, kTransformPiENN_def, ← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← tsum_prod' (f := fun p : FinSub γ × FinSub γ ↦ G₁ p.1.1 * G₂ p.2.1)]
  let Fset (η : FinSub γ) :=
    (η.1.toFinset.powerset ×ˢ η.1.toFinset.powerset).filter fun p ↦ p.1 ∪ p.2 = η.1.toFinset
  let mkEta (ξ₁ ξ₂ : FinSub γ) : FinSub γ :=
    ⟨FinitePlatoSpace.union ξ₁.1 ξ₂.1 fun _ h₁ _ h₂ hx ↦
        plato_isPinpointed γ (ξ₁.2 h₁) (ξ₂.2 h₂) hx,
      by rw [FinitePlatoSpace.pts_union]; exact union_subset ξ₁.2 ξ₂.2⟩
  have hmk_mem (ξ₁ ξ₂ : FinSub γ) :
      (ξ₁.1.toFinset, ξ₂.1.toFinset) ∈ Fset (mkEta ξ₁ ξ₂) := by
    have hη_toFin : (mkEta ξ₁ ξ₂).1.toFinset = ξ₁.1.toFinset ∪ ξ₂.1.toFinset := by
      ext p; simp only [mkEta, FinitePlatoSpace.mem_toFinset, FinitePlatoSpace.pts_union,
        mem_union, Finset.mem_union]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (hη_toFin.symm ▸ Finset.subset_union_left),
       Finset.mem_powerset.mpr (hη_toFin.symm ▸ Finset.subset_union_right)⟩, hη_toFin.symm⟩
  let e : (Σ η : FinSub γ, Fset η) ≃ FinSub γ × FinSub γ :=
    { toFun := fun ⟨η, ⟨⟨A, B⟩, _⟩⟩ ↦
        (⟨η.1.window (A : Set _), by
            rw [FinitePlatoSpace.pts_window]; exact inter_subset_left.trans η.2⟩,
         ⟨η.1.window (B : Set _), by
            rw [FinitePlatoSpace.pts_window]; exact inter_subset_left.trans η.2⟩)
      invFun := fun ⟨ξ₁, ξ₂⟩ ↦
        ⟨mkEta ξ₁ ξ₂, ⟨(ξ₁.1.toFinset, ξ₂.1.toFinset), hmk_mem ξ₁ ξ₂⟩⟩
      left_inv := fun ⟨η, ⟨⟨A, B⟩, hp⟩⟩ ↦ by
        have hp' := hp
        simp only [Fset, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp'
        let ξ₁ : FinSub γ := ⟨η.1.window (A : Set _), by
          rw [FinitePlatoSpace.pts_window]; exact inter_subset_left.trans η.2⟩
        let ξ₂ : FinSub γ := ⟨η.1.window (B : Set _), by
          rw [FinitePlatoSpace.pts_window]; exact inter_subset_left.trans η.2⟩
        have hηsub : mkEta ξ₁ ξ₂ = η := Subtype.ext (FinitePlatoSpace.ext_pts (by
          simp only [mkEta, ξ₁, ξ₂, FinitePlatoSpace.pts_union, FinitePlatoSpace.pts_window]
          rw [← inter_union_distrib_left, ← Finset.coe_union, hp'.2,
            FinitePlatoSpace.coe_toFinset, inter_self]))
        have hsigma : ∀ (η' : FinSub γ) (_ : η' = η)
            (hm' : (ξ₁.1.toFinset, ξ₂.1.toFinset) ∈ Fset η'),
            (⟨η', ⟨(ξ₁.1.toFinset, ξ₂.1.toFinset), hm'⟩⟩ : Σ x : FinSub γ, Fset x) =
              ⟨η, ⟨(A, B), hp⟩⟩ := by
          rintro η' rfl hm'
          exact congrArg (Sigma.mk η') (Subtype.ext (Prod.ext
            (FinitePlatoSpace.toFinset_window_of_subset hp'.1.1)
            (FinitePlatoSpace.toFinset_window_of_subset hp'.1.2)))
        exact hsigma (mkEta ξ₁ ξ₂) hηsub (hmk_mem ξ₁ ξ₂)
      right_inv := fun ⟨ξ₁, ξ₂⟩ ↦
        Prod.ext (Subtype.ext (FinitePlatoSpace.ext_pts (by
          simp only [mkEta, FinitePlatoSpace.pts_window, FinitePlatoSpace.pts_union,
            FinitePlatoSpace.coe_toFinset]; exact inter_eq_right.mpr subset_union_left)))
        (Subtype.ext (FinitePlatoSpace.ext_pts (by
          simp only [mkEta, FinitePlatoSpace.pts_window, FinitePlatoSpace.pts_union,
            FinitePlatoSpace.coe_toFinset]; exact inter_eq_right.mpr subset_union_right))) }
  rw [← Equiv.tsum_eq e, tsum_sigma']
  refine tsum_congr fun η ↦ ?_
  rw [tsum_fintype]
  exact (Finset.sum_coe_sort (Fset η) fun p ↦
    G₁ (η.1.window (p.1 : Set _)) * G₂ (η.1.window (p.2 : Set _))).symm

end StarConvolution

end Papers.arxiv_2212_11902
