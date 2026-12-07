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

public import Papers.arxiv_2212_11902.LebesguePoissonIdentities

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Lebesgue–Poisson Minlos / Campbell–Mecke Identities on Finite Plato Space

Formalization of the Minlos (Campbell–Mecke) identities for the Lebesgue–Poisson measure `ℒ_σ`
on `Π_0(ℝ^d_0 × ℝ^d)` in *Classical gases with singular densities* (`arXiv:2212.11902v3`), proved
under standard Lean axioms.

## Main declarations

- `measurable_sum_powerset_window`, `measurable_sum_pts_finitePlato`: measurability of
  subset-partition and point-sum functionals on `Π_0`.
- `lintegral_lebesguePoissonMeasurePi0_mul_union`,
  `integrable_lebesguePoissonMeasurePi0_prod_mul_union_iff`,
  `integral_lebesguePoissonMeasurePi0_mul_union`,
  `integral_lebesguePoissonMeasurePi0_mul_union_of_integrable_sum`: Minlos lemma part 1
  (`ℝ≥0∞` and Bochner `ℝ`) for binary partitions `ξ₁ ∪ ξ₂`.
- `lintegral_lebesguePoissonMeasurePi0_sum_pts`,
  `integrable_lebesguePoissonMeasurePi0_sum_pts_iff`,
  `integral_lebesguePoissonMeasurePi0_sum_pts`,
  `integral_lebesguePoissonMeasurePi0_sum_pts_of_integrable_sum`: Minlos lemma part 2
  (`ℝ≥0∞` and Bochner `ℝ`) for single-point sums `∑_{p ∈ γ} H(γ, p)`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v3`, Section 4.1, Lemma 4.11
  `\label{Minlos}`, lines 999–1018).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_11902

/-! ### Lebesgue–Poisson Minlos / Campbell–Mecke identities on `Π_0` (Lemma `\ref{Minlos}`) -/

section MinlosIdentities

private lemma continuous_pinpointedVal {d n : ℕ} :
    Continuous (Subtype.val : PinpointedTuple d n → Fin n → PhaseSpace d) :=
  continuous_subtype_val

private lemma pts_tupleSub {d n : ℕ} (s : Finset (Fin n)) (u : PinpointedTuple d n) :
    (FinitePlatoSpace.tupleSub s u).pts = u.1 '' (s : Set (Fin n)) := by
  classical
  rw [← FinitePlatoSpace.window_image_tupleToFinitePlato s u, FinitePlatoSpace.pts_window,
    pts_tupleToFinitePlato, Finset.coe_image, inter_eq_right.mpr (image_subset_range _ _)]

private lemma powerset_tupleToFinitePlato_bij {d n : ℕ} [DecidableEq (PhaseSpace d)]
    (u : PinpointedTuple d n) {β : Type*} [AddCommMonoid β] (f : Finset (PhaseSpace d) → β) :
    ∑ s ∈ (tupleToFinitePlato n u).toFinset.powerset, f s =
      ∑ t : Finset (Fin n), f (t.image u.1) := by
  have htf : (tupleToFinitePlato n u).toFinset = Finset.univ.image u.1 := by
    ext p; simp
  rw [htf]
  refine (Finset.sum_bij (fun t _ ↦ t.image u.1)
    (fun t _ ↦ Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ t)))
    (fun _ _ _ _ h ↦ Finset.image_injective u.injective h) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)).symm
  refine ⟨Finset.univ.filter fun i ↦ u.1 i ∈ s, Finset.mem_univ _, Finset.ext fun p ↦ ?_⟩
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hp ↦
    let ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hs hp); ⟨i, hi ▸ hp, hi⟩⟩

private lemma window_compl_image_tupleToFinitePlato {d n : ℕ} [DecidableEq (PhaseSpace d)]
    (t : Finset (Fin n)) (u : PinpointedTuple d n) :
    (tupleToFinitePlato n u).window ((t.image u.1 : Finset (PhaseSpace d)) : Set _)ᶜ =
      FinitePlatoSpace.tupleSub tᶜ u := by
  apply FinitePlatoSpace.ext_pts
  rw [FinitePlatoSpace.pts_window, pts_tupleToFinitePlato, pts_tupleSub]; ext p
  simp only [mem_inter_iff, mem_range, mem_compl_iff, Finset.mem_coe, Finset.mem_image,
    mem_image, Finset.mem_compl, not_exists, not_and]
  exact ⟨by rintro ⟨⟨i, rfl⟩, hn⟩; exact ⟨i, fun hi ↦ hn i hi rfl, rfl⟩,
    by rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, fun j hj heq ↦ hi ((u.injective heq) ▸ hj)⟩⟩

/-- Measurability of the partition sum `γ ↦ ∑_{ξ ⊆ γ} H(ξ, γ \ ξ)` on `FinitePlatoSpace d`. -/
@[fun_prop]
theorem measurable_sum_powerset_window {d : ℕ} {α : Type*} [AddCommMonoid α]
    [MeasurableSpace α] [MeasurableAdd₂ α]
    {H : FinitePlatoSpace d × FinitePlatoSpace d → α} (hH : Measurable H) :
    Measurable fun γ : FinitePlatoSpace d ↦
      ∑ s ∈ γ.toFinset.powerset,
        H (γ.window (s : Set (PhaseSpace d)), γ.window ((s : Set (PhaseSpace d))ᶜ)) := by
  classical
  rw [FinitePlatoSpace.measurable_iff_comp_tuple]; intro n
  rw [show (fun γ : FinitePlatoSpace d ↦ ∑ s ∈ γ.toFinset.powerset,
        H (γ.window (s : Set (PhaseSpace d)), γ.window ((s : Set (PhaseSpace d))ᶜ))) ∘
        tupleToFinitePlato n =
      fun u : PinpointedTuple d n ↦ ∑ t : Finset (Fin n),
        H (FinitePlatoSpace.tupleSub t u, FinitePlatoSpace.tupleSub tᶜ u) from
    funext fun u ↦ by
      dsimp only [Function.comp_apply]; rw [powerset_tupleToFinitePlato_bij u]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [FinitePlatoSpace.window_image_tupleToFinitePlato,
          window_compl_image_tupleToFinitePlato]]
  exact Finset.measurable_sum _ fun t _ ↦ hH.comp
    ((FinitePlatoSpace.continuous_tupleSub t).measurable.prodMk
      (FinitePlatoSpace.continuous_tupleSub tᶜ).measurable)

/-- Measurability of the point sum `γ ↦ ∑_{p ∈ γ} H(γ, p)` on `FinitePlatoSpace d`. -/
@[fun_prop]
theorem measurable_sum_pts_finitePlato {d : ℕ} {α : Type*} [AddCommMonoid α]
    [MeasurableSpace α] [MeasurableAdd₂ α]
    {H : FinitePlatoSpace d → PhaseSpace d → α}
    (hH : Measurable fun q : FinitePlatoSpace d × PhaseSpace d ↦ H q.1 q.2) :
    Measurable fun γ : FinitePlatoSpace d ↦ ∑ p ∈ γ.toFinset, H γ p := by
  classical
  rw [FinitePlatoSpace.measurable_iff_comp_tuple]; intro n
  rw [show (fun γ : FinitePlatoSpace d ↦ ∑ p ∈ γ.toFinset, H γ p) ∘ tupleToFinitePlato n =
      fun u : PinpointedTuple d n ↦ ∑ i : Fin n, H (tupleToFinitePlato n u) (u.1 i) from
    funext fun u ↦ by
      simp only [Function.comp_apply, toFinset_tupleToFinitePlato]
      exact Finset.sum_image fun _ _ _ _ h ↦ u.injective h]
  exact Finset.measurable_sum _ fun i _ ↦ hH.comp
    ((FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable.prodMk
      ((continuous_apply i).comp continuous_pinpointedVal).measurable)

private lemma measurableSet_injective_snd (d n : ℕ) :
    MeasurableSet {u : Fin n → PhaseSpace d | Injective (fun i ↦ (u i).2)} := by
  rw [show {u : Fin n → PhaseSpace d | Injective (fun i ↦ (u i).2)} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {u : Fin n → PhaseSpace d | (u i).2 ≠ (u j).2} by
    ext u; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i j hij e ↦ hij (h e), fun h i j e ↦ by_contra fun hij ↦ h i j hij e⟩]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ (isOpen_ne_fun (continuous_snd.comp (continuous_apply i))
      (continuous_snd.comp (continuous_apply j))).measurableSet

private def pinpointedLift {d n : ℕ} (f : PinpointedTuple d n → FinitePlatoSpace d)
    (u : Fin n → PhaseSpace d) : FinitePlatoSpace d := by
  classical exact if h : Injective (fun i ↦ (u i).2) then f ⟨u, h⟩ else FinitePlatoSpace.empty

private lemma pinpointedLift_eq_of_inj {d n : ℕ} {f : PinpointedTuple d n → FinitePlatoSpace d}
    {u : Fin n → PhaseSpace d} (hu : Injective (fun i ↦ (u i).2)) :
    pinpointedLift f u = f ⟨u, hu⟩ := by classical simp [pinpointedLift, hu]

private lemma measurable_pinpointedLift {d n : ℕ} {f : PinpointedTuple d n → FinitePlatoSpace d}
    (hf : Measurable f) : Measurable (pinpointedLift f) := by
  classical
  have hmU := measurableSet_injective_snd d n; intro A hA
  rw [show pinpointedLift f ⁻¹' A = (Subtype.val '' (f ⁻¹' A)) ∪
      (if FinitePlatoSpace.empty ∈ A then
        {u : Fin n → PhaseSpace d | Injective (fun i ↦ (u i).2)}ᶜ else ∅) by
    ext u; by_cases hu : Injective (fun i ↦ (u i).2) <;>
      by_cases h0 : (FinitePlatoSpace.empty : FinitePlatoSpace d) ∈ A <;>
        simp [pinpointedLift, hu, h0]]
  refine ((MeasurableEmbedding.subtype_coe hmU).measurableSet_image.mpr (hf hA)).union ?_
  split_ifs; exacts [hmU.compl, MeasurableSet.empty]

private lemma lintegral_lebesguePoissonMeasurePi0_eq_tsum_pi {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m]
    {F : FinitePlatoSpace d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ γ, F γ ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) =
      ∑' n : ℕ, ((n.factorial : ℝ≥0∞)⁻¹) *
        ∫⁻ u : Fin n → PhaseSpace d, F (pinpointedLift (tupleToFinitePlato n) u)
          ∂(Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) := by
  rw [lintegral_lebesguePoissonMeasurePi0 (intensityMeasure lam m) hF]
  refine tsum_congr fun n ↦ congrArg _ ?_
  simp_rw [fun u : PinpointedTuple d n ↦ show F (tupleToFinitePlato n u) =
    F (pinpointedLift (tupleToFinitePlato n) u.1) by simp [pinpointedLift, u.2]]
  exact lintegral_comap_pinpointedTuple_eq_pi lam m n (hF.comp (measurable_pinpointedLift
    (FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable))

private lemma measurePreserving_finSplit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (n k : ℕ) :
    MeasurePreserving
      (fun w : Fin (n + k) → X ↦ (fun i ↦ w (Fin.castAdd k i), fun j ↦ w (Fin.natAdd n j)))
      (Measure.pi fun _ : Fin (n + k) ↦ μ)
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin k ↦ μ)) := by
  let e : (Fin (n + k) → X) ≃ᵐ (Fin n → X) × (Fin k → X) :=
    { toFun := fun w ↦ (fun i ↦ w (Fin.castAdd k i), fun j ↦ w (Fin.natAdd n j))
      invFun := fun p ↦ Fin.append p.1 p.2
      left_inv := fun w ↦ funext fun a ↦ by induction a using Fin.addCases <;> simp
      right_inv := fun _ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
      measurable_toFun := (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
      measurable_invFun := measurable_pi_iff.mpr fun a ↦ by
        induction a using Fin.addCases with
        | left i =>
            simp only [Equiv.symm_mk, Equiv.coe_fn_mk, Fin.append_left]
            exact (measurable_pi_apply i).comp measurable_fst
        | right j =>
            simp only [Equiv.symm_mk, Equiv.coe_fn_mk, Fin.append_right]
            exact (measurable_pi_apply j).comp measurable_snd }
  have hpi : (Measure.pi fun _ : Fin (n + k) ↦ μ) =
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin k ↦ μ)).map e.symm :=
    Measure.pi_eq fun s hs ↦ by
      rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs),
        show e.symm ⁻¹' (univ.pi s) =
            (univ.pi fun i ↦ s (Fin.castAdd k i)) ×ˢ (univ.pi fun j ↦ s (Fin.natAdd n j)) by
          ext ⟨u, v⟩; simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod]
          exact ⟨fun h ↦ ⟨fun i ↦ by simpa [e] using h (Fin.castAdd k i),
            fun j ↦ by simpa [e] using h (Fin.natAdd n j)⟩,
            fun ⟨hu, hv⟩ a ↦ by induction a using Fin.addCases <;> simp_all [e]⟩,
        Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]
  refine ⟨e.measurable, ?_⟩
  change Measure.map (⇑e) (Measure.pi fun _ : Fin (n + k) ↦ μ) = _
  rw [hpi, Measure.map_map e.measurable e.symm.measurable]; simp

private lemma perm_split_exists {n k : ℕ} (s : Finset (Fin (n + k))) (hs : s.card = n) :
    ∃ π : Equiv.Perm (Fin (n + k)),
      Finset.univ.image (fun i ↦ π (Fin.castAdd k i)) = s ∧
        Finset.univ.image (fun j ↦ π (Fin.natAdd n j)) = sᶜ := by
  classical
  have hsc : (sᶜ : Finset (Fin (n + k))).card = k := by
    rw [Finset.card_compl, Fintype.card_fin, hs]; omega
  let e₁ : Fin n ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs])).symm
  let e₂ : Fin k ≃ (sᶜ : Finset (Fin (n + k))) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsc])).symm
  let eSplit : s ⊕ ↥(sᶜ : Finset (Fin (n + k))) ≃ Fin (n + k) :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i ↦ if hi : i ∈ s then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := by rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> simp [hi, Finset.mem_compl.mp]
      right_inv := fun i ↦ by by_cases hi : i ∈ s <;> simp [hi] }
  refine ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans eSplit), ?_, ?_⟩ <;> ext a <;>
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.trans_apply,
      ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, eSplit, Equiv.coe_fn_mk, Sum.elim_inl,
      Sum.elim_inr]
  · exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e₁ i).2, fun ha ↦ ⟨e₁.symm ⟨a, ha⟩, by simp⟩⟩
  · exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e₂ j).2, fun ha ↦ ⟨e₂.symm ⟨a, ha⟩, by simp⟩⟩

private lemma pinpointedLift_split_eq {d n k : ℕ} (s : Finset (Fin (n + k)))
    (π : Equiv.Perm (Fin (n + k)))
    (hπ₁ : Finset.univ.image (fun i ↦ π (Fin.castAdd k i)) = s)
    (hπ₂ : Finset.univ.image (fun j ↦ π (Fin.natAdd n j)) = sᶜ)
    (w : Fin (n + k) → PhaseSpace d) (hw : Injective (fun a ↦ (w a).2)) :
    pinpointedLift (tupleToFinitePlato n) (fun i ↦ w (π (Fin.castAdd k i))) =
        pinpointedLift (FinitePlatoSpace.tupleSub s) w ∧
      pinpointedLift (tupleToFinitePlato k) (fun j ↦ w (π (Fin.natAdd n j))) =
        pinpointedLift (FinitePlatoSpace.tupleSub sᶜ) w ∧
      (pinpointedLift (FinitePlatoSpace.tupleSub s) w).unionLeft
          (pinpointedLift (FinitePlatoSpace.tupleSub sᶜ) w) =
        pinpointedLift (tupleToFinitePlato (n + k)) w := by
  classical
  have perm_eq {r} (f : Fin r → Fin (n + k)) (hf : Injective f) (t : Finset (Fin (n + k)))
      (ht : Finset.univ.image f = t) :
      pinpointedLift (tupleToFinitePlato r) (fun i ↦ w (f i)) =
        pinpointedLift (FinitePlatoSpace.tupleSub t) w := by
    rw [pinpointedLift_eq_of_inj (hw.comp hf), pinpointedLift_eq_of_inj hw]
    apply FinitePlatoSpace.ext_pts
    rw [pts_tupleToFinitePlato, pts_tupleSub]; ext p; simp [← ht]
  have hdisj : Disjoint (pinpointedLift (FinitePlatoSpace.tupleSub s) w).toPlato.spatialSupport
      (pinpointedLift (FinitePlatoSpace.tupleSub sᶜ) w).toPlato.spatialSupport := by
    rw [disjoint_left]; intro x hx1 hx2
    obtain ⟨_, hv₁⟩ := PlatoSpace.mem_spatialSupport.mp hx1
    obtain ⟨_, hv₂⟩ := PlatoSpace.mem_spatialSupport.mp hx2
    rw [← FinitePlatoSpace.pts_def, pinpointedLift_eq_of_inj hw, pts_tupleSub] at hv₁ hv₂
    obtain ⟨a, ha, ha_eq⟩ := hv₁; obtain ⟨b, hb, hb_eq⟩ := hv₂
    exact (Finset.mem_compl.mp hb)
      ((hw ((congrArg Prod.snd ha_eq).trans (congrArg Prod.snd hb_eq).symm)) ▸ ha)
  refine ⟨perm_eq _ (π.injective.comp (Fin.castAdd_injective n k)) s hπ₁,
    perm_eq _ (π.injective.comp (Fin.natAdd_injective k n)) sᶜ hπ₂, ?_⟩
  apply FinitePlatoSpace.ext_pts
  rw [FinitePlatoSpace.pts_unionLeft_of_disjoint hdisj, pinpointedLift_eq_of_inj hw,
    pinpointedLift_eq_of_inj hw, pinpointedLift_eq_of_inj hw, pts_tupleSub, pts_tupleSub,
    pts_tupleToFinitePlato]
  ext p; simp only [mem_union, mem_image, Finset.mem_coe, Finset.mem_compl, mem_range]
  exact ⟨by rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact ⟨a, rfl⟩,
    by rintro ⟨a, rfl⟩; by_cases ha : a ∈ s <;>
      [exact Or.inl ⟨a, ha, rfl⟩; exact Or.inr ⟨a, ha, rfl⟩]⟩

private lemma lintegral_pi_prod_eq_split {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m] (n k : ℕ)
    {G : FinitePlatoSpace d → ℝ≥0∞} (hG : Measurable G)
    {H : FinitePlatoSpace d × FinitePlatoSpace d → ℝ≥0∞} (hH : Measurable H)
    (s : Finset (Fin (n + k))) (hs : s.card = n) :
    ∫⁻ u : Fin n → PhaseSpace d, ∫⁻ v : Fin k → PhaseSpace d,
        G ((pinpointedLift (tupleToFinitePlato n) u).unionLeft
          (pinpointedLift (tupleToFinitePlato k) v)) *
          H (pinpointedLift (tupleToFinitePlato n) u, pinpointedLift (tupleToFinitePlato k) v)
        ∂(Measure.pi fun _ : Fin k ↦ intensityMeasure lam m)
        ∂(Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) =
      ∫⁻ w : Fin (n + k) → PhaseSpace d,
        G (pinpointedLift (tupleToFinitePlato (n + k)) w) *
          H (pinpointedLift (FinitePlatoSpace.tupleSub s) w,
            pinpointedLift (FinitePlatoSpace.tupleSub sᶜ) w)
        ∂(Measure.pi fun _ : Fin (n + k) ↦ intensityMeasure lam m) := by
  classical
  let σ := intensityMeasure lam m
  have hmN := measurable_pinpointedLift
    (FinitePlatoSpace.continuous_tupleToFinitePlato (d := d) n).measurable
  have hmK := measurable_pinpointedLift
    (FinitePlatoSpace.continuous_tupleToFinitePlato (d := d) k).measurable
  have hmψ : Measurable fun p : (Fin n → PhaseSpace d) × (Fin k → PhaseSpace d) ↦
      G ((pinpointedLift (tupleToFinitePlato n) p.1).unionLeft
        (pinpointedLift (tupleToFinitePlato k) p.2)) *
        H (pinpointedLift (tupleToFinitePlato n) p.1,
          pinpointedLift (tupleToFinitePlato k) p.2) :=
    (hG.comp (FinitePlatoSpace.measurable_unionLeft.comp (hmN.prodMap hmK))).mul
      (hH.comp (hmN.prodMap hmK))
  obtain ⟨π, hπ₁, hπ₂⟩ := perm_split_exists s hs
  have hmp := (measurePreserving_finSplit σ n k).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (n + k) ↦ σ) π).symm
  rw [← lintegral_prod _ hmψ.aemeasurable, ← hmp.lintegral_comp hmψ]
  refine lintegral_congr_ae
    ((ae_iff.mpr (measure_pi_not_injective_snd_eq_zero lam m (n + k))).mono fun w hw ↦ ?_)
  obtain ⟨hL, hR, hU⟩ := pinpointedLift_split_eq s π hπ₁ hπ₂ w hw
  have hw_perm (a) : (MeasurableEquiv.piCongrLeft (fun _ ↦ PhaseSpace d) π).symm w a = w (π a) :=
    rfl
  simp_rw [Function.comp_apply, hw_perm]; rw [hL, hR, hU]

private lemma factorial_inv_mul_choose {m n : ℕ} (hn : n ≤ m) :
    ((m.factorial : ℝ≥0∞)⁻¹) * (m.choose n : ℝ≥0∞) =
      ((n.factorial : ℝ≥0∞)⁻¹) * (((m - n).factorial : ℝ≥0∞)⁻¹) := by
  have hne (k : ℕ) : (k.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : (m.choose n * n.factorial * (m - n).factorial : ℝ≥0∞) = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
  refine (ENNReal.mul_right_inj (hne m) (ENNReal.natCast_ne_top _)).mp ?_
  rw [← mul_assoc, ENNReal.mul_inv_cancel (hne m) (ENNReal.natCast_ne_top _), one_mul]
  calc (m.choose n : ℝ≥0∞)
      = (m.choose n : ℝ≥0∞) * (n.factorial * (n.factorial : ℝ≥0∞)⁻¹) *
          ((m - n).factorial * ((m - n).factorial : ℝ≥0∞)⁻¹) := by
        simp [ENNReal.mul_inv_cancel (hne _) (ENNReal.natCast_ne_top _)]
    _ = m.factorial * (((n.factorial : ℝ≥0∞)⁻¹) * (((m - n).factorial : ℝ≥0∞)⁻¹)) := by
        rw [← hfac]; ring

private lemma lintegral_pi_prod_eq_split_le {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m] {r m₀ : ℕ} (hle : r ≤ m₀)
    {G : FinitePlatoSpace d → ℝ≥0∞} (hG : Measurable G)
    {H : FinitePlatoSpace d × FinitePlatoSpace d → ℝ≥0∞} (hH : Measurable H)
    (t : Finset (Fin m₀)) (ht : t.card = r) :
    (∫⁻ w : Fin m₀ → PhaseSpace d,
        G (pinpointedLift (tupleToFinitePlato m₀) w) *
          H (pinpointedLift (FinitePlatoSpace.tupleSub t) w,
            pinpointedLift (FinitePlatoSpace.tupleSub tᶜ) w)
        ∂(Measure.pi fun _ : Fin m₀ ↦ intensityMeasure lam m)) =
      ∫⁻ u : Fin r → PhaseSpace d, ∫⁻ v : Fin (m₀ - r) → PhaseSpace d,
        G ((pinpointedLift (tupleToFinitePlato r) u).unionLeft
          (pinpointedLift (tupleToFinitePlato (m₀ - r)) v)) *
          H (pinpointedLift (tupleToFinitePlato r) u,
            pinpointedLift (tupleToFinitePlato (m₀ - r)) v)
        ∂(Measure.pi fun _ : Fin (m₀ - r) ↦ intensityMeasure lam m)
        ∂(Measure.pi fun _ : Fin r ↦ intensityMeasure lam m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have aux : ∀ k' (_ : k' = k),
      (∫⁻ w : Fin (r + k) → PhaseSpace d,
          G (pinpointedLift (tupleToFinitePlato (r + k)) w) *
            H (pinpointedLift (FinitePlatoSpace.tupleSub t) w,
              pinpointedLift (FinitePlatoSpace.tupleSub tᶜ) w)
          ∂(Measure.pi fun _ : Fin (r + k) ↦ intensityMeasure lam m)) =
        ∫⁻ u : Fin r → PhaseSpace d, ∫⁻ v : Fin k' → PhaseSpace d,
          G ((pinpointedLift (tupleToFinitePlato r) u).unionLeft
            (pinpointedLift (tupleToFinitePlato k') v)) *
            H (pinpointedLift (tupleToFinitePlato r) u,
              pinpointedLift (tupleToFinitePlato k') v)
          ∂(Measure.pi fun _ : Fin k' ↦ intensityMeasure lam m)
          ∂(Measure.pi fun _ : Fin r ↦ intensityMeasure lam m) := by
    rintro k' rfl
    exact (lintegral_pi_prod_eq_split lam m r k' hG hH t ht).symm
  exact aux (r + k - r) (Nat.add_sub_cancel_left r k)

private lemma lintegral_mul_union_rhs_slice {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m]
    {G : FinitePlatoSpace d → ℝ≥0∞} (hG : Measurable G)
    {H : FinitePlatoSpace d × FinitePlatoSpace d → ℝ≥0∞} (hH : Measurable H) (m₀ : ℕ) :
    ((m₀.factorial : ℝ≥0∞)⁻¹) * ∫⁻ w : Fin m₀ → PhaseSpace d,
        G (pinpointedLift (tupleToFinitePlato m₀) w) *
          ∑ s ∈ (pinpointedLift (tupleToFinitePlato m₀) w).toFinset.powerset,
            H ((pinpointedLift (tupleToFinitePlato m₀) w).window (s : Set (PhaseSpace d)),
              (pinpointedLift (tupleToFinitePlato m₀) w).window ((s : Set (PhaseSpace d))ᶜ))
        ∂(Measure.pi fun _ : Fin m₀ ↦ intensityMeasure lam m) =
      ∑' n : Fin (m₀ + 1), ((n.1.factorial : ℝ≥0∞)⁻¹) * (((m₀ - n.1).factorial : ℝ≥0∞)⁻¹) *
        ∫⁻ u : Fin n.1 → PhaseSpace d, ∫⁻ v : Fin (m₀ - n.1) → PhaseSpace d,
          G ((pinpointedLift (tupleToFinitePlato n.1) u).unionLeft
            (pinpointedLift (tupleToFinitePlato (m₀ - n.1)) v)) *
            H (pinpointedLift (tupleToFinitePlato n.1) u,
              pinpointedLift (tupleToFinitePlato (m₀ - n.1)) v)
          ∂(Measure.pi fun _ : Fin (m₀ - n.1) ↦ intensityMeasure lam m)
          ∂(Measure.pi fun _ : Fin n.1 ↦ intensityMeasure lam m) := by
  classical
  let σ := intensityMeasure lam m
  let μ (n : ℕ) : Measure (Fin n → PhaseSpace d) := Measure.pi fun _ ↦ σ
  let L (n : ℕ) := pinpointedLift (tupleToFinitePlato (d := d) n)
  let F (w : Fin m₀ → PhaseSpace d) (t : Finset (Fin m₀)) : ℝ≥0∞ :=
    G (L m₀ w) * H (pinpointedLift (FinitePlatoSpace.tupleSub t) w,
      pinpointedLift (FinitePlatoSpace.tupleSub tᶜ) w)
  have hlift_m0 : Measurable (L m₀) :=
    measurable_pinpointedLift (FinitePlatoSpace.continuous_tupleToFinitePlato m₀).measurable
  have hsplit_ae :
      (fun w : Fin m₀ → PhaseSpace d ↦ G (L m₀ w) * ∑ s ∈ (L m₀ w).toFinset.powerset,
          H ((L m₀ w).window (s : Set (PhaseSpace d)),
            (L m₀ w).window ((s : Set (PhaseSpace d))ᶜ))) =ᵐ[μ m₀]
        fun w ↦ ∑ n : Fin (m₀ + 1),
          ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin m₀) ↦ t.card = n.1), F w t :=
    (ae_iff.mpr (measure_pi_not_injective_snd_eq_zero lam m m₀)).mono fun w hw ↦ by
      dsimp only [L]
      rw [pinpointedLift_eq_of_inj hw, powerset_tupleToFinitePlato_bij ⟨w, hw⟩, Finset.mul_sum]
      have hcongr : (∑ t : Finset (Fin m₀),
          G (tupleToFinitePlato m₀ ⟨w, hw⟩) *
            H ((tupleToFinitePlato m₀ ⟨w, hw⟩).window (t.image w : Set (PhaseSpace d)),
              (tupleToFinitePlato m₀ ⟨w, hw⟩).window ((t.image w : Set (PhaseSpace d))ᶜ))) =
          ∑ t : Finset (Fin m₀), F w t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have h1 : (tupleToFinitePlato m₀ ⟨w, hw⟩).window (t.image w : Set (PhaseSpace d)) =
            FinitePlatoSpace.tupleSub t ⟨w, hw⟩ :=
          FinitePlatoSpace.window_image_tupleToFinitePlato t ⟨w, hw⟩
        have h2 : (tupleToFinitePlato m₀ ⟨w, hw⟩).window ((t.image w : Set (PhaseSpace d))ᶜ) =
            FinitePlatoSpace.tupleSub tᶜ ⟨w, hw⟩ :=
          window_compl_image_tupleToFinitePlato t ⟨w, hw⟩
        simp only [F, L, pinpointedLift_eq_of_inj hw, h1, h2]
      rw [hcongr]
      have hfib := Finset.sum_fiberwise Finset.univ (fun t : Finset (Fin m₀) ↦
        (⟨t.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ t)⟩ :
          Fin (m₀ + 1))) (F w)
      rw [hfib.symm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr (Finset.ext fun t ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  have hterm_t (t : Finset (Fin m₀)) : Measurable fun w ↦ F w t :=
    (hG.comp hlift_m0).mul (hH.comp ((measurable_pinpointedLift
      (FinitePlatoSpace.continuous_tupleSub t).measurable).prodMk
      (measurable_pinpointedLift (FinitePlatoSpace.continuous_tupleSub tᶜ).measurable)))
  change ((m₀.factorial : ℝ≥0∞)⁻¹) * ∫⁻ w, G (L m₀ w) * ∑ s ∈ (L m₀ w).toFinset.powerset,
      H ((L m₀ w).window (s : Set (PhaseSpace d)),
        (L m₀ w).window ((s : Set (PhaseSpace d))ᶜ)) ∂μ m₀ = _
  rw [lintegral_congr_ae hsplit_ae,
    lintegral_finsetSum _ fun n _ ↦ Finset.measurable_sum _ fun t _ ↦ hterm_t t,
    Finset.mul_sum, tsum_fintype]
  refine Finset.sum_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
  have hle : r ≤ m₀ := Nat.lt_succ_iff.mp hr
  rw [lintegral_finsetSum _ fun t _ ↦ hterm_t t, Finset.sum_congr rfl fun t ht ↦
      lintegral_pi_prod_eq_split_le lam m hle hG hH t (Finset.mem_filter.mp ht).2,
    Finset.sum_const, nsmul_eq_mul,
    show (Finset.univ : Finset (Finset (Fin m₀))).filter (fun t ↦ t.card = r) =
      (Finset.univ : Finset (Fin m₀)).powersetCard r by ext t; simp [Finset.mem_powersetCard],
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
    factorial_inv_mul_choose hle]

/-- **Minlos lemma on `Π_0(ℝ^d_0 × ℝ^d)` (part 1, `ℝ≥0∞`)**: for `σ = λ ⊗ m` and measurable
`G : Π_0 → ℝ≥0∞`, `H : Π_0 × Π_0 → ℝ≥0∞`,
`∫⁻ ξ₁, ∫⁻ ξ₂, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂) ∂ℒ_σ ∂ℒ_σ =
  ∫⁻ γ, G γ * ∑ ξ ⊆ γ, H (ξ, γ \ ξ) ∂ℒ_σ`. -/
theorem lintegral_lebesguePoissonMeasurePi0_mul_union {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m]
    {G : FinitePlatoSpace d → ℝ≥0∞} (hG : Measurable G)
    {H : FinitePlatoSpace d × FinitePlatoSpace d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ξ₁, ∫⁻ ξ₂, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂)
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m)
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) =
      ∫⁻ γ, G γ * ∑ s ∈ γ.toFinset.powerset,
          H (γ.window (s : Set (PhaseSpace d)), γ.window ((s : Set (PhaseSpace d))ᶜ))
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) := by
  classical
  let σ := intensityMeasure lam m; let ℒ := lebesguePoissonMeasurePi0 σ
  let μ (n : ℕ) : Measure (Fin n → PhaseSpace d) := Measure.pi fun _ ↦ σ
  let L (n : ℕ) := pinpointedLift (tupleToFinitePlato (d := d) n)
  let φ (ξ₁ ξ₂ : FinitePlatoSpace d) : ℝ≥0∞ := G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂)
  have hφ_meas : Measurable (fun p : FinitePlatoSpace d × FinitePlatoSpace d ↦ φ p.1 p.2) :=
    (hG.comp FinitePlatoSpace.measurable_unionLeft).mul hH
  have hlift (n : ℕ) : Measurable (L n) :=
    measurable_pinpointedLift (FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable
  have hinner (ξ₁ : FinitePlatoSpace d) :
      ∫⁻ ξ₂, φ ξ₁ ξ₂ ∂ℒ = ∑' k : ℕ, ((k.factorial : ℝ≥0∞)⁻¹) * ∫⁻ v, φ ξ₁ (L k v) ∂μ k :=
    lintegral_lebesguePoissonMeasurePi0_eq_tsum_pi lam m
      (hφ_meas.comp (measurable_const.prodMk measurable_id))
  have hinner_meas : Measurable fun ξ₁ : FinitePlatoSpace d ↦ ∫⁻ ξ₂, φ ξ₁ ξ₂ ∂ℒ := by
    simp_rw [hinner]
    exact Measurable.tsum fun k ↦ (hφ_meas.comp (measurable_fst.prodMk
      ((hlift k).comp measurable_snd))).lintegral_prod_right'.const_mul _
  let I (n k : ℕ) : ℝ≥0∞ := ∫⁻ u, ∫⁻ v, φ (L n u) (L k v) ∂μ k ∂μ n
  let term (n k : ℕ) : ℝ≥0∞ := ((n.factorial : ℝ≥0∞)⁻¹) * ((k.factorial : ℝ≥0∞)⁻¹) * I n k
  have hm_inner (n k : ℕ) : Measurable fun u : Fin n → PhaseSpace d ↦
      ∫⁻ v, φ (L n u) (L k v) ∂μ k :=
    (hφ_meas.comp (((hlift n).comp measurable_fst).prodMk
      ((hlift k).comp measurable_snd))).lintegral_prod_right'
  have hlhs : (∫⁻ ξ₁, ∫⁻ ξ₂, φ ξ₁ ξ₂ ∂ℒ ∂ℒ) = ∑' p : ℕ × ℕ, term p.1 p.2 := by
    rw [lintegral_lebesguePoissonMeasurePi0_eq_tsum_pi lam m hinner_meas]; simp_rw [hinner]
    refine (tsum_congr fun n ↦ ?_).trans (tsum_prod' (f := fun p : ℕ × ℕ ↦ term p.1 p.2)).symm
    rw [lintegral_tsum fun k ↦ ((hm_inner n k).const_mul _).aemeasurable, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [lintegral_const_mul _ (hm_inner n k), ← mul_assoc]
  let R (γ : FinitePlatoSpace d) : ℝ≥0∞ := G γ * ∑ s ∈ γ.toFinset.powerset,
    H (γ.window (s : Set (PhaseSpace d)), γ.window ((s : Set (PhaseSpace d))ᶜ))
  let e : ℕ × ℕ ≃ Σ m₀ : ℕ, Fin (m₀ + 1) :=
    { toFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
      invFun := fun q ↦ (q.2.1, q.1 - q.2.1)
      left_inv := fun p ↦ Prod.ext rfl (Nat.add_sub_cancel_left p.1 p.2)
      right_inv := fun ⟨m₀, n⟩ ↦ by
        have h1 : n.1 + (m₀ - n.1) = m₀ := Nat.add_sub_of_le (Nat.lt_succ_iff.mp n.isLt)
        exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl) }
  change (∫⁻ ξ₁, ∫⁻ ξ₂, φ ξ₁ ξ₂ ∂ℒ ∂ℒ) = ∫⁻ γ, R γ ∂ℒ
  rw [hlhs, lintegral_lebesguePoissonMeasurePi0_eq_tsum_pi lam m (F := R)
    (hG.mul (measurable_sum_powerset_window hH)),
    tsum_congr (lintegral_mul_union_rhs_slice lam m hG hH),
    ← tsum_sigma' (fun q : Σ m₀ : ℕ, Fin (m₀ + 1) ↦ term q.2.1 (q.1 - q.2.1))]
  simpa only [e, Equiv.coe_fn_mk, Nat.add_sub_cancel_left] using
    Equiv.tsum_eq e (f := fun q : Σ m₀ : ℕ, Fin (m₀ + 1) ↦ term q.2.1 (q.1 - q.2.1))

private theorem measurable_singleton {d : ℕ} :
    Measurable (FinitePlatoSpace.singleton (d := d)) := by
  rw [show (FinitePlatoSpace.singleton : PhaseSpace d → FinitePlatoSpace d) =
      tupleToFinitePlato 1 ∘ fun p ↦ ⟨fun _ ↦ p, fun i j _ ↦ Subsingleton.elim i j⟩ from
    funext fun p ↦ FinitePlatoSpace.ext_pts (by simp)]
  exact (FinitePlatoSpace.continuous_tupleToFinitePlato 1).measurable.comp
    ((continuous_pi fun _ ↦ continuous_id).subtype_mk _).measurable

/-- **Minlos lemma on `Π_0(ℝ^d_0 × ℝ^d)` (part 2, `ℝ≥0∞`)**: for `σ = λ ⊗ m` and measurable
`H : Π_0 × (ℝ^d_0 × ℝ^d) → ℝ≥0∞`,
`∫⁻ γ, ∑ p ∈ γ.toFinset, H γ p ∂ℒ_σ =
  ∫⁻ γ, ∫⁻ p, H (γ.unionLeft (FinitePlatoSpace.singleton p)) p ∂σ ∂ℒ_σ`. -/
theorem lintegral_lebesguePoissonMeasurePi0_sum_pts {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m]
    {H : FinitePlatoSpace d → PhaseSpace d → ℝ≥0∞}
    (hH : Measurable fun q : FinitePlatoSpace d × PhaseSpace d ↦ H q.1 q.2) :
    ∫⁻ γ, ∑ p ∈ γ.toFinset, H γ p ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) =
      ∫⁻ γ, ∫⁻ p, H (γ.unionLeft (FinitePlatoSpace.singleton p)) p ∂intensityMeasure lam m
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) := by
  classical
  let σ := intensityMeasure lam m
  let μ (n : ℕ) : Measure (Fin n → PhaseSpace d) := Measure.pi fun _ ↦ σ
  let L (n : ℕ) := pinpointedLift (tupleToFinitePlato (d := d) n)
  have hlift (n : ℕ) : Measurable (L n) :=
    measurable_pinpointedLift (FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable
  have hm_rhs : Measurable fun γ : FinitePlatoSpace d ↦
      ∫⁻ p, H (γ.unionLeft (FinitePlatoSpace.singleton p)) p ∂σ :=
    (hH.comp ((FinitePlatoSpace.measurable_unionLeft.comp
      (measurable_fst.prodMk (measurable_singleton.comp measurable_snd))).prodMk
      measurable_snd)).lintegral_prod_right'
  rw [lintegral_lebesguePoissonMeasurePi0_eq_tsum_pi lam m (measurable_sum_pts_finitePlato hH),
    lintegral_lebesguePoissonMeasurePi0_eq_tsum_pi lam m hm_rhs,
    tsum_eq_zero_add' CompleteLattice.summable]
  have h0 : ((Nat.factorial 0 : ℝ≥0∞)⁻¹) *
      ∫⁻ w : Fin 0 → PhaseSpace d, ∑ p ∈ (L 0 w).toFinset, H (L 0 w) p ∂μ 0 = 0 := by
    have hempty (w : Fin 0 → PhaseSpace d) : (L 0 w).toFinset = ∅ := by
      have hw : Injective (fun i : Fin 0 ↦ (w i).2) := fun i ↦ Fin.elim0 i
      ext p; simp [L, pinpointedLift_eq_of_inj hw]
    simp [hempty]
  rw [h0, zero_add]
  refine tsum_congr fun n ↦ ?_
  have hae_sum : (fun w : Fin (n + 1) → PhaseSpace d ↦ ∑ p ∈ (L (n + 1) w).toFinset,
        H (L (n + 1) w) p) =ᵐ[μ (n + 1)]
      fun w ↦ ∑ i : Fin (n + 1), H (L (n + 1) w) (w i) :=
    (ae_iff.mpr (measure_pi_not_injective_snd_eq_zero lam m (n + 1))).mono fun w hw ↦ by
      have htf : (L (n + 1) w).toFinset = Finset.univ.image w := by
        ext p; simp [L, pinpointedLift_eq_of_inj hw]
      dsimp only
      rw [htf, Finset.sum_image fun _ _ _ _ h ↦ hw (congrArg Prod.snd h)]
  have hi_eq (i : Fin (n + 1)) : (∫⁻ w, H (L (n + 1) w) (w i) ∂μ (n + 1)) =
      ∫⁻ v, ∫⁻ p, H ((L n v).unionLeft (FinitePlatoSpace.singleton p)) p ∂σ ∂μ n := by
    let φ (q : PhaseSpace d × (Fin n → PhaseSpace d)) : ℝ≥0∞ :=
      H ((L n q.2).unionLeft (FinitePlatoSpace.singleton q.1)) q.1
    have hmφ : Measurable φ := hH.comp ((FinitePlatoSpace.measurable_unionLeft.comp
      (((hlift n).comp measurable_snd).prodMk (measurable_singleton.comp measurable_fst))).prodMk
      measurable_fst)
    have hae_i : (fun w : Fin (n + 1) → PhaseSpace d ↦ H (L (n + 1) w) (w i)) =ᵐ[μ (n + 1)]
        fun w ↦ φ (MeasurableEquiv.piFinSuccAbove (fun _ ↦ PhaseSpace d) i w) :=
      (ae_iff.mpr (measure_pi_not_injective_snd_eq_zero lam m (n + 1))).mono fun w hw ↦ by
        have hw' : Injective (fun j : Fin n ↦ (i.removeNth w j).2) :=
          hw.comp (Fin.succAbove_right_injective (p := i))
        have hu : (L n (i.removeNth w)).unionLeft (FinitePlatoSpace.singleton (w i)) =
            L (n + 1) w := by
          apply FinitePlatoSpace.ext_pts
          dsimp only [L]
          rw [FinitePlatoSpace.pts_unionLeft, FinitePlatoSpace.pts_singleton,
            pinpointedLift_eq_of_inj hw', pinpointedLift_eq_of_inj hw, pts_tupleToFinitePlato,
            pts_tupleToFinitePlato]
          ext p; simp only [mem_union, mem_range, mem_singleton_iff,
            PlatoSpace.mem_spatialSupport, ← FinitePlatoSpace.pts_def, pts_tupleToFinitePlato,
            not_exists]
          refine ⟨by rintro (⟨j, rfl⟩ | ⟨rfl, _⟩); exacts [⟨i.succAbove j, rfl⟩, ⟨i, rfl⟩], ?_⟩
          rintro ⟨a, rfl⟩
          rcases eq_or_ne a i with rfl | hne
          · refine Or.inr ⟨rfl, fun _ j hj ↦ Fin.succAbove_ne a j (hw ?_)⟩
            simpa [Fin.removeNth] using congrArg Prod.snd hj
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; exact Or.inl ⟨j, rfl⟩
        simp only [φ, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, hu]
    rw [lintegral_congr_ae hae_i,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ σ) i).lintegral_comp hmφ,
      lintegral_prod_symm _ hmφ.aemeasurable]
  have hfac : (((n + 1).factorial : ℝ≥0∞)⁻¹) * ↑(n + 1) = ((n.factorial : ℝ≥0∞)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
        (Or.inl (ENNReal.natCast_ne_top _)),
      mul_right_comm, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        (ENNReal.natCast_ne_top _), one_mul]
  rw [lintegral_congr_ae hae_sum,
    lintegral_finsetSum (f := fun i w ↦ H (L (n + 1) w) (w i)) _ fun i _ ↦
      hH.comp ((hlift (n + 1)).prodMk (measurable_pi_apply i)),
    Finset.sum_congr rfl fun i _ ↦ hi_eq i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, hfac]

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) {f₀ : α → ℝ} (hf : Measurable f) (hle : ∀ a, |f a| ≤ |f₀ a|)
    (hint : Integrable f₀ μ) : Integrable f μ :=
  hint.norm.mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a ↦ by simpa only [Real.norm_eq_abs] using hle a)

private lemma lintegral_ofReal_mul_union_nonneg {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {g : FinitePlatoSpace d → ℝ} (hg : Measurable g) (hg0 : ∀ γ, 0 ≤ g γ)
    {h : FinitePlatoSpace d × FinitePlatoSpace d → ℝ} (hh : Measurable h) (hh0 : ∀ p, 0 ≤ h p) :
    ∫⁻ p : FinitePlatoSpace d × FinitePlatoSpace d, ENNReal.ofReal (g (p.1.unionLeft p.2) * h p)
        ∂((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).prod
          (lebesguePoissonMeasurePi0 (intensityMeasure lam m))) =
      ∫⁻ γ, ENNReal.ofReal (g γ * ∑ s ∈ γ.toFinset.powerset,
          h (γ.window (s : Set (PhaseSpace d)), γ.window ((s : Set (PhaseSpace d))ᶜ)))
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) := by
  have hm : Measurable fun p : FinitePlatoSpace d × FinitePlatoSpace d ↦
      ENNReal.ofReal (g (p.1.unionLeft p.2) * h p) :=
    ((hg.comp FinitePlatoSpace.measurable_unionLeft).mul hh).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [ENNReal.ofReal_mul (hg0 _), ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hh0 _]
  exact lintegral_lebesguePoissonMeasurePi0_mul_union lam m hg.ennreal_ofReal hh.ennreal_ofReal

private lemma integrable_and_integral_eq_of_lintegral_nonneg {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → ℝ} {g : β → ℝ} (hg : Measurable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b)
    (hlint : ∫⁻ a, ENNReal.ofReal (f a) ∂μ = ∫⁻ b, ENNReal.ofReal (g b) ∂ν)
    (hint : Integrable f μ) : Integrable g ν ∧ ∫ a, f a ∂μ = ∫ b, g b ∂ν := by
  have hint_g : Integrable g ν := ⟨hg.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm]; simp_rw [fun b ↦ Real.eNorm_eq_ofReal (hg0 b), ← hlint]
    have hf := hint.hasFiniteIntegral; rw [hasFiniteIntegral_iff_eNorm] at hf
    simpa only [fun a ↦ Real.eNorm_eq_ofReal (hf0 a)] using hf⟩
  refine ⟨hint_g, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hint.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0)
      hint_g.aestronglyMeasurable, hlint]

private lemma integrable_iff_of_lintegral_abs {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → ℝ} {g : β → ℝ} (hf : Measurable f) (hg : Measurable g) (hg0 : ∀ b, 0 ≤ g b)
    (hlint : ∫⁻ a, ENNReal.ofReal |f a| ∂μ = ∫⁻ b, ENNReal.ofReal (g b) ∂ν) :
    Integrable f μ ↔ Integrable g ν := by
  simp only [Integrable, hf.aestronglyMeasurable, hg.aestronglyMeasurable, true_and,
    hasFiniteIntegral_iff_eNorm, fun a ↦ Real.eNorm_eq_ofReal_abs (f a),
    fun b ↦ Real.eNorm_eq_ofReal (hg0 b), hlint]

/-- Bochner integrability equivalence for the Lebesgue–Poisson Minlos identity (part 1). -/
theorem integrable_lebesguePoissonMeasurePi0_prod_mul_union_iff {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {G : FinitePlatoSpace d → ℝ} (hG : Measurable G)
    {H : FinitePlatoSpace d × FinitePlatoSpace d → ℝ} (hH : Measurable H) :
    Integrable (fun p : FinitePlatoSpace d × FinitePlatoSpace d ↦ G (p.1.unionLeft p.2) * H p)
        ((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).prod
          (lebesguePoissonMeasurePi0 (intensityMeasure lam m))) ↔
      Integrable (fun γ : FinitePlatoSpace d ↦ |G γ| * ∑ s ∈ γ.toFinset.powerset,
          |H (γ.window (s : Set (PhaseSpace d)), γ.window ((s : Set (PhaseSpace d))ᶜ))|)
        (lebesguePoissonMeasurePi0 (intensityMeasure lam m)) := by
  have hGabs : Measurable fun γ ↦ |G γ| := continuous_abs.measurable.comp hG
  have hHabs : Measurable fun p ↦ |H p| := continuous_abs.measurable.comp hH
  refine integrable_iff_of_lintegral_abs ((hG.comp FinitePlatoSpace.measurable_unionLeft).mul hH)
    (hGabs.mul (measurable_sum_powerset_window hHabs))
    (fun _ ↦ mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) ?_
  simpa only [abs_mul] using lintegral_ofReal_mul_union_nonneg lam m hGabs
    (fun _ ↦ abs_nonneg _) hHabs (fun _ ↦ abs_nonneg _)

/-- **Minlos lemma on `Π_0(ℝ^d_0 × ℝ^d)` (part 1, Bochner `ℝ`)**: under integrability of
`(ξ₁, ξ₂) ↦ G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂)` with respect to `ℒ_σ ⊗ ℒ_σ`,
`∫ ξ₁, ∫ ξ₂, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂) ∂ℒ_σ ∂ℒ_σ =
  ∫ γ, G γ * ∑ ξ ⊆ γ, H (ξ, γ \ ξ) ∂ℒ_σ`. -/
theorem integral_lebesguePoissonMeasurePi0_mul_union {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {G : FinitePlatoSpace d → ℝ} (hG : Measurable G)
    {H : FinitePlatoSpace d × FinitePlatoSpace d → ℝ} (hH : Measurable H)
    (hint : Integrable (fun p : FinitePlatoSpace d × FinitePlatoSpace d ↦
        G (p.1.unionLeft p.2) * H p)
      ((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).prod
        (lebesguePoissonMeasurePi0 (intensityMeasure lam m)))) :
    ∫ ξ₁, ∫ ξ₂, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂)
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m)
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) =
      ∫ γ, G γ * ∑ s ∈ γ.toFinset.powerset,
          H (γ.window (s : Set (PhaseSpace d)), γ.window ((s : Set (PhaseSpace d))ᶜ))
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) := by
  let ℒ := lebesguePoissonMeasurePi0 (intensityMeasure lam m)
  let W (γ : FinitePlatoSpace d) (s : Finset (PhaseSpace d)) :=
    (γ.window (s : Set (PhaseSpace d)), γ.window ((s : Set (PhaseSpace d))ᶜ))
  have step (g : FinitePlatoSpace d → ℝ) (h : FinitePlatoSpace d × FinitePlatoSpace d → ℝ)
      (hg : Measurable g) (hh : Measurable h) (hg_le : ∀ γ, 0 ≤ g γ ∧ g γ ≤ |G γ|)
      (hh_le : ∀ p, 0 ≤ h p ∧ h p ≤ |H p|) :
      Integrable (fun p ↦ g (p.1.unionLeft p.2) * h p) (ℒ.prod ℒ) ∧
        Integrable (fun γ ↦ g γ * ∑ s ∈ γ.toFinset.powerset, h (W γ s)) ℒ ∧
        ∫ p, g (p.1.unionLeft p.2) * h p ∂(ℒ.prod ℒ) =
          ∫ γ, g γ * ∑ s ∈ γ.toFinset.powerset, h (W γ s) ∂ℒ := by
    have hint_gh := integrable_of_abs_le (fun p ↦ g (p.1.unionLeft p.2) * h p)
      ((hg.comp FinitePlatoSpace.measurable_unionLeft).mul hh)
      (fun p ↦ by rw [abs_mul, abs_mul, abs_of_nonneg (hg_le _).1, abs_of_nonneg (hh_le _).1]
                  exact mul_le_mul (hg_le _).2 (hh_le _).2 (hh_le _).1 (abs_nonneg _)) hint
    obtain ⟨hR, heq⟩ := integrable_and_integral_eq_of_lintegral_nonneg
      (hg.mul (measurable_sum_powerset_window hh)) (fun p ↦ mul_nonneg (hg_le _).1 (hh_le _).1)
      (fun _ ↦ mul_nonneg (hg_le _).1 (Finset.sum_nonneg fun _ _ ↦ (hh_le _).1))
      (lintegral_ofReal_mul_union_nonneg lam m hg (fun γ ↦ (hg_le γ).1) hh fun p ↦ (hh_le p).1)
      hint_gh
    exact ⟨hint_gh, hR, heq⟩
  let Gp γ := max (G γ) 0; let Gm γ := max (-G γ) 0
  let Hp p := max (H p) 0; let Hm p := max (-H p) 0
  have hGp : ∀ γ, 0 ≤ Gp γ ∧ Gp γ ≤ |G γ| := fun _ ↦
    ⟨le_max_right _ _, max_le (le_abs_self _) (abs_nonneg _)⟩
  have hGm : ∀ γ, 0 ≤ Gm γ ∧ Gm γ ≤ |G γ| := fun _ ↦
    ⟨le_max_right _ _, max_le (neg_le_abs _) (abs_nonneg _)⟩
  have hHp : ∀ p, 0 ≤ Hp p ∧ Hp p ≤ |H p| := fun _ ↦
    ⟨le_max_right _ _, max_le (le_abs_self _) (abs_nonneg _)⟩
  have hHm : ∀ p, 0 ≤ Hm p ∧ Hm p ≤ |H p| := fun _ ↦
    ⟨le_max_right _ _, max_le (neg_le_abs _) (abs_nonneg _)⟩
  obtain ⟨hLpp, hRpp, epp⟩ :=
    step Gp Hp (hG.max measurable_const) (hH.max measurable_const) hGp hHp
  obtain ⟨hLpm, hRpm, epm⟩ :=
    step Gp Hm (hG.max measurable_const) (hH.neg.max measurable_const) hGp hHm
  obtain ⟨hLmp, hRmp, emp⟩ :=
    step Gm Hp (hG.neg.max measurable_const) (hH.max measurable_const) hGm hHp
  obtain ⟨hLmm, hRmm, emm⟩ :=
    step Gm Hm (hG.neg.max measurable_const) (hH.neg.max measurable_const) hGm hHm
  have hL12 : Integrable (fun p ↦ Gp (p.1.unionLeft p.2) * Hp p -
      Gp (p.1.unionLeft p.2) * Hm p) (ℒ.prod ℒ) := hLpp.sub hLpm
  have hL34 : Integrable (fun p ↦ Gm (p.1.unionLeft p.2) * Hp p -
      Gm (p.1.unionLeft p.2) * Hm p) (ℒ.prod ℒ) := hLmp.sub hLmm
  have hR12 : Integrable (fun γ ↦ Gp γ * ∑ s ∈ γ.toFinset.powerset, Hp (W γ s) -
      Gp γ * ∑ s ∈ γ.toFinset.powerset, Hm (W γ s)) ℒ := hRpp.sub hRpm
  have hR34 : Integrable (fun γ ↦ Gm γ * ∑ s ∈ γ.toFinset.powerset, Hp (W γ s) -
      Gm γ * ∑ s ∈ γ.toFinset.powerset, Hm (W γ s)) ℒ := hRmp.sub hRmm
  rw [← integral_prod _ hint,
    show lebesguePoissonMeasurePi0 (intensityMeasure lam m) = ℒ from rfl]
  calc ∫ p, G (p.1.unionLeft p.2) * H p ∂(ℒ.prod ℒ)
      = ∫ p, ((Gp (p.1.unionLeft p.2) * Hp p - Gp (p.1.unionLeft p.2) * Hm p) -
          (Gm (p.1.unionLeft p.2) * Hp p - Gm (p.1.unionLeft p.2) * Hm p)) ∂(ℒ.prod ℒ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
          dsimp only [Gp, Gm, Hp, Hm]
          rw [← mul_sub, ← mul_sub, ← sub_mul, max_zero_sub_max_neg_zero_eq_self,
            max_zero_sub_max_neg_zero_eq_self])
    _ = (∫ p, Gp (p.1.unionLeft p.2) * Hp p ∂(ℒ.prod ℒ) -
          ∫ p, Gp (p.1.unionLeft p.2) * Hm p ∂(ℒ.prod ℒ)) -
        (∫ p, Gm (p.1.unionLeft p.2) * Hp p ∂(ℒ.prod ℒ) -
          ∫ p, Gm (p.1.unionLeft p.2) * Hm p ∂(ℒ.prod ℒ)) := by
        rw [integral_sub hL12 hL34, integral_sub hLpp hLpm, integral_sub hLmp hLmm]
    _ = (∫ γ, Gp γ * ∑ s ∈ γ.toFinset.powerset, Hp (W γ s) ∂ℒ -
          ∫ γ, Gp γ * ∑ s ∈ γ.toFinset.powerset, Hm (W γ s) ∂ℒ) -
        (∫ γ, Gm γ * ∑ s ∈ γ.toFinset.powerset, Hp (W γ s) ∂ℒ -
          ∫ γ, Gm γ * ∑ s ∈ γ.toFinset.powerset, Hm (W γ s) ∂ℒ) := by
        rw [epp, epm, emp, emm]
    _ = ∫ γ, ((Gp γ * ∑ s ∈ γ.toFinset.powerset, Hp (W γ s) -
          Gp γ * ∑ s ∈ γ.toFinset.powerset, Hm (W γ s)) -
          (Gm γ * ∑ s ∈ γ.toFinset.powerset, Hp (W γ s) -
          Gm γ * ∑ s ∈ γ.toFinset.powerset, Hm (W γ s))) ∂ℒ := by
        rw [← integral_sub hRpp hRpm, ← integral_sub hRmp hRmm, ← integral_sub hR12 hR34]
    _ = ∫ γ, G γ * ∑ s ∈ γ.toFinset.powerset, H (W γ s) ∂ℒ :=
        integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ by
          dsimp only [Gp, Gm, Hp, Hm]
          rw [← mul_sub, ← mul_sub, ← sub_mul, max_zero_sub_max_neg_zero_eq_self,
            ← Finset.sum_sub_distrib]
          exact congrArg (G γ * ·) (Finset.sum_congr rfl fun _ _ ↦
            max_zero_sub_max_neg_zero_eq_self _))

/-- **Minlos lemma on `Π_0(ℝ^d_0 × ℝ^d)` (part 1, Bochner `ℝ`)** assuming integrability of the
majorant `γ ↦ |G γ| * ∑_{ξ ⊆ γ} |H (ξ, γ \ ξ)|`. -/
theorem integral_lebesguePoissonMeasurePi0_mul_union_of_integrable_sum {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {G : FinitePlatoSpace d → ℝ} (hG : Measurable G)
    {H : FinitePlatoSpace d × FinitePlatoSpace d → ℝ} (hH : Measurable H)
    (hint : Integrable (fun γ : FinitePlatoSpace d ↦ |G γ| * ∑ s ∈ γ.toFinset.powerset,
        |H (γ.window (s : Set (PhaseSpace d)), γ.window ((s : Set (PhaseSpace d))ᶜ))|)
      (lebesguePoissonMeasurePi0 (intensityMeasure lam m))) :
    ∫ ξ₁, ∫ ξ₂, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂)
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m)
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) =
      ∫ γ, G γ * ∑ s ∈ γ.toFinset.powerset,
          H (γ.window (s : Set (PhaseSpace d)), γ.window ((s : Set (PhaseSpace d))ᶜ))
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) :=
  integral_lebesguePoissonMeasurePi0_mul_union lam m hG hH
    ((integrable_lebesguePoissonMeasurePi0_prod_mul_union_iff lam m hG hH).mpr hint)

private lemma lintegral_ofReal_sum_pts_nonneg {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {H : FinitePlatoSpace d → PhaseSpace d → ℝ}
    (hH : Measurable fun q : FinitePlatoSpace d × PhaseSpace d ↦ H q.1 q.2)
    (hH0 : ∀ γ p, 0 ≤ H γ p) :
    ∫⁻ γ : FinitePlatoSpace d, ENNReal.ofReal (∑ p ∈ γ.toFinset, H γ p)
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) =
      ∫⁻ q : FinitePlatoSpace d × PhaseSpace d,
          ENNReal.ofReal (H (q.1.unionLeft (FinitePlatoSpace.singleton q.2)) q.2)
        ∂((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).prod
          (intensityMeasure lam m)) := by
  have hm : Measurable fun q : FinitePlatoSpace d × PhaseSpace d ↦
      ENNReal.ofReal (H (q.1.unionLeft (FinitePlatoSpace.singleton q.2)) q.2) :=
    (hH.comp ((FinitePlatoSpace.measurable_unionLeft.comp
      (measurable_fst.prodMk (measurable_singleton.comp measurable_snd))).prodMk
      measurable_snd)).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hH0 _ _]
  exact lintegral_lebesguePoissonMeasurePi0_sum_pts lam m hH.ennreal_ofReal

/-- Bochner integrability equivalence for the Lebesgue–Poisson Minlos identity (part 2). -/
theorem integrable_lebesguePoissonMeasurePi0_sum_pts_iff {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {H : FinitePlatoSpace d → PhaseSpace d → ℝ}
    (hH : Measurable fun q : FinitePlatoSpace d × PhaseSpace d ↦ H q.1 q.2) :
    Integrable (fun γ : FinitePlatoSpace d ↦ ∑ p ∈ γ.toFinset, |H γ p|)
        (lebesguePoissonMeasurePi0 (intensityMeasure lam m)) ↔
      Integrable (fun q : FinitePlatoSpace d × PhaseSpace d ↦
          H (q.1.unionLeft (FinitePlatoSpace.singleton q.2)) q.2)
        ((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).prod (intensityMeasure lam m)) := by
  have hHabs : Measurable fun q : FinitePlatoSpace d × PhaseSpace d ↦ |H q.1 q.2| :=
    continuous_abs.measurable.comp hH
  refine (integrable_iff_of_lintegral_abs
    (hH.comp ((FinitePlatoSpace.measurable_unionLeft.comp
      (measurable_fst.prodMk (measurable_singleton.comp measurable_snd))).prodMk measurable_snd))
    (measurable_sum_pts_finitePlato hHabs) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (lintegral_ofReal_sum_pts_nonneg lam m hHabs fun _ _ ↦ abs_nonneg _).symm).symm

/-- **Minlos lemma on `Π_0(ℝ^d_0 × ℝ^d)` (part 2, Bochner `ℝ`)**: under integrability of
`(γ, p) ↦ H (γ.unionLeft (singleton p)) p` with respect to `ℒ_σ ⊗ σ`,
`∫ γ, ∑ p ∈ γ.toFinset, H γ p ∂ℒ_σ =
  ∫ γ, ∫ p, H (γ.unionLeft (FinitePlatoSpace.singleton p)) p ∂σ ∂ℒ_σ`. -/
theorem integral_lebesguePoissonMeasurePi0_sum_pts {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {H : FinitePlatoSpace d → PhaseSpace d → ℝ}
    (hH : Measurable fun q : FinitePlatoSpace d × PhaseSpace d ↦ H q.1 q.2)
    (hint : Integrable (fun q : FinitePlatoSpace d × PhaseSpace d ↦
        H (q.1.unionLeft (FinitePlatoSpace.singleton q.2)) q.2)
      ((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).prod (intensityMeasure lam m))) :
    ∫ γ, ∑ p ∈ γ.toFinset, H γ p ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) =
      ∫ γ, ∫ p, H (γ.unionLeft (FinitePlatoSpace.singleton p)) p ∂intensityMeasure lam m
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) := by
  let σ := intensityMeasure lam m; let ℒ := lebesguePoissonMeasurePi0 σ
  have step (F : FinitePlatoSpace d → PhaseSpace d → ℝ)
      (hF : Measurable fun q : FinitePlatoSpace d × PhaseSpace d ↦ F q.1 q.2)
      (hF_le : ∀ γ p, 0 ≤ F γ p ∧ F γ p ≤ |H γ p|) :
      Integrable (fun q ↦ F (q.1.unionLeft (FinitePlatoSpace.singleton q.2)) q.2) (ℒ.prod σ) ∧
        Integrable (fun γ ↦ ∑ p ∈ γ.toFinset, F γ p) ℒ ∧
        ∫ q, F (q.1.unionLeft (FinitePlatoSpace.singleton q.2)) q.2 ∂(ℒ.prod σ) =
          ∫ γ, ∑ p ∈ γ.toFinset, F γ p ∂ℒ := by
    have hint_F := integrable_of_abs_le
      (fun q ↦ F (q.1.unionLeft (FinitePlatoSpace.singleton q.2)) q.2)
      (hF.comp ((FinitePlatoSpace.measurable_unionLeft.comp
        (measurable_fst.prodMk (measurable_singleton.comp measurable_snd))).prodMk
        measurable_snd))
      (fun q ↦ by rw [abs_of_nonneg (hF_le _ _).1]; exact (hF_le _ _).2) hint
    obtain ⟨hL, heq⟩ := integrable_and_integral_eq_of_lintegral_nonneg
      (measurable_sum_pts_finitePlato hF) (fun q ↦ (hF_le _ _).1)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF_le _ _).1)
      (lintegral_ofReal_sum_pts_nonneg lam m hF fun γ p ↦ (hF_le γ p).1).symm hint_F
    exact ⟨hint_F, hL, heq⟩
  obtain ⟨hRp, hLp, hp_eq⟩ := step (fun γ p ↦ max (H γ p) 0) (hH.max measurable_const)
    fun γ p ↦ ⟨le_max_right _ _, max_le (le_abs_self _) (abs_nonneg _)⟩
  obtain ⟨hRm, hLm, hm_eq⟩ := step (fun γ p ↦ max (-H γ p) 0) (hH.neg.max measurable_const)
    fun γ p ↦ ⟨le_max_right _ _, max_le (neg_le_abs _) (abs_nonneg _)⟩
  rw [← integral_prod _ hint,
    show intensityMeasure lam m = σ from rfl, show lebesguePoissonMeasurePi0 σ = ℒ from rfl]
  calc ∫ γ, ∑ p ∈ γ.toFinset, H γ p ∂ℒ
      = ∫ γ, (∑ p ∈ γ.toFinset, max (H γ p) 0 - ∑ p ∈ γ.toFinset, max (-H γ p) 0) ∂ℒ :=
        integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ by
          dsimp only; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ (max_zero_sub_max_neg_zero_eq_self _).symm)
    _ = ∫ γ, ∑ p ∈ γ.toFinset, max (H γ p) 0 ∂ℒ -
          ∫ γ, ∑ p ∈ γ.toFinset, max (-H γ p) 0 ∂ℒ := integral_sub hLp hLm
    _ = ∫ q, max (H (q.1.unionLeft (FinitePlatoSpace.singleton q.2)) q.2) 0 ∂(ℒ.prod σ) -
          ∫ q, max (-H (q.1.unionLeft (FinitePlatoSpace.singleton q.2)) q.2) 0 ∂(ℒ.prod σ) := by
        rw [hp_eq, hm_eq]
    _ = ∫ q, (max (H (q.1.unionLeft (FinitePlatoSpace.singleton q.2)) q.2) 0 -
          max (-H (q.1.unionLeft (FinitePlatoSpace.singleton q.2)) q.2) 0) ∂(ℒ.prod σ) :=
        (integral_sub hRp hRm).symm
    _ = ∫ q, H (q.1.unionLeft (FinitePlatoSpace.singleton q.2)) q.2 ∂(ℒ.prod σ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ max_zero_sub_max_neg_zero_eq_self _)

/-- **Minlos lemma on `Π_0(ℝ^d_0 × ℝ^d)` (part 2, Bochner `ℝ`)** assuming integrability of the
majorant `γ ↦ ∑_{p ∈ γ} |H γ p|`. -/
theorem integral_lebesguePoissonMeasurePi0_sum_pts_of_integrable_sum {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    {H : FinitePlatoSpace d → PhaseSpace d → ℝ}
    (hH : Measurable fun q : FinitePlatoSpace d × PhaseSpace d ↦ H q.1 q.2)
    (hint : Integrable (fun γ : FinitePlatoSpace d ↦ ∑ p ∈ γ.toFinset, |H γ p|)
      (lebesguePoissonMeasurePi0 (intensityMeasure lam m))) :
    ∫ γ, ∑ p ∈ γ.toFinset, H γ p ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) =
      ∫ γ, ∫ p, H (γ.unionLeft (FinitePlatoSpace.singleton p)) p ∂intensityMeasure lam m
        ∂lebesguePoissonMeasurePi0 (intensityMeasure lam m) :=
  integral_lebesguePoissonMeasurePi0_sum_pts lam m hH
    ((integrable_lebesguePoissonMeasurePi0_sum_pts_iff lam m hH).mp hint)

end MinlosIdentities

end Papers.arxiv_2212_11902
