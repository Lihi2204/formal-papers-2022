module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2211_04406.RadiiAndReduction

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Random Coding with Expurgation

This module formalizes the random-coding-with-expurgation framework of Section 10
(`\label{sec:rand-cod-exp}`) of `arXiv:2211.04406` under standard Lean axioms, proving:
- continuity and Borel measurability of `avgRadSq` and `chebRadSq`,
- a finite-dimension probabilistic expurgation lemma (`exists_expurgated_code`) valid for any
  probability measure `μ` on `EuclideanSpace ℝ (Fin n)` (including distributions with atoms or
  non-zero tail outside `closedBall 0 √(n * P)`),
- the repaired asymptotic random-coding-with-expurgation lower bounds
  (`\label{thm:rand-cod-expurg}`) for both `boundedCapacity` and `boundedAvgRadCapacity`, as well
  as their power-violation expurgation variants used for Gaussian codes.

## Main declarations

- `Papers.«arxiv-2211.04406».continuous_avgRadSq`, `measurable_avgRadSq`,
  `continuous_chebRadSq`, `measurable_chebRadSq`: regularity of radius functionals.
- `Papers.«arxiv-2211.04406».exists_expurgated_code`: finite-`n` probabilistic expurgation
  extracting a deterministic code `C ⊆ closedBall 0 √(n * P)` with explicit size lower bound.
- `Papers.«arxiv-2211.04406».rand_cod_expurg_boundedAvgRadCapacity_of_tail`,
  `rand_cod_expurg_boundedCapacity_of_tail`: asymptotic capacity lower bounds allowing vanishing
  or bounded power-violation probability.
- `Papers.«arxiv-2211.04406».rand_cod_expurg_boundedAvgRadCapacity`,
  `rand_cod_expurg_boundedCapacity`: repaired `\label{thm:rand-cod-expurg}` for distributions
  supported on `closedBall 0 √(n * P)`.

## Source correspondence

Corresponds to Section 10 (`\label{sec:rand-cod-exp}`, `\label{thm:rand-cod-expurg}` and the
power-violation expurgation discussion) of `arXiv:2211.04406`.

## Formalization notes

In `\label{thm:rand-cod-expurg}` (compiled lines 1194–1195), the defining inequalities for `E` and
`\ol E` are printed with `≥` instead of `≤`, which makes the stated theorem false (taking
`E` arbitrarily large for any distribution, e.g. Dirac at `0`). This module formalizes the
repaired theorem with `E` (resp. `\ol E`) as a lower bound on the probability exponent; a
counterexample to the literal inequality is in `ErrataCounterexamples.lean` and documented in
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2211_04406

open MeasureTheory Metric Set Filter
open scoped ENNReal

private lemma measurePreserving_comp_orderEmbOfFin {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {M L : ℕ}
    (s : Finset (Fin M)) (hs : s.card = L) :
    MeasurePreserving (fun (X : Fin M → α) ↦ X ∘ (s.orderEmbOfFin hs))
      (Measure.pi fun _ : Fin M ↦ μ) (Measure.pi fun _ : Fin L ↦ μ) := by
  let e : {i : Fin M // i ∈ s} ≃ Fin L := (s.orderIsoOfFin hs).toEquiv.symm
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin M ↦ μ) (fun i ↦ i ∈ s)
  have h2 := @measurePreserving_fst
    ({i : Fin M // i ∈ s} → α) ({i : Fin M // i ∉ s} → α) _ _
    (@Measure.pi {i : Fin M // i ∈ s} (fun _ ↦ α) (Subtype.fintype fun i ↦ i ∈ s) _ fun _ ↦ μ)
    (@Measure.pi {i : Fin M // i ∉ s} (fun _ ↦ α) (Subtype.fintype fun i ↦ i ∉ s) _ fun _ ↦ μ) _
  have h3 := @measurePreserving_piCongrLeft (Fin L) {i : Fin M // i ∈ s} (fun _ ↦ α)
    _ _ (fun _ ↦ μ) _ (Subtype.fintype fun i ↦ i ∈ s) e
  have hcomp := h3.comp (h2.comp h1)
  have hfn : (fun X : Fin M → α ↦
      (MeasurableEquiv.piCongrLeft (fun _ : Fin L ↦ α) e)
        (Prod.fst ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M ↦ α)
          (fun i ↦ i ∈ s)) X))) =
      fun X : Fin M → α ↦ X ∘ (s.orderEmbOfFin hs) := by
    funext X j
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq,
      MeasurableEquiv.piEquivPiSubtypeProd_apply, Function.comp_apply, Equiv.symm_symm, e]
    rfl
  simpa only [Function.comp_def, hfn] using hcomp

private lemma exists_le_integral {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf : Integrable f ν) :
    ∃ ω : Ω, f ω ≤ ∫ x, f x ∂ν := by
  by_contra hall
  push Not at hall
  set c : ℝ := ∫ x, f x ∂ν
  let g : Ω → ℝ := fun ω ↦ f ω - c
  have hg_int : Integrable g ν := hf.sub (integrable_const c)
  have hg_nonneg : 0 ≤ g := fun ω ↦ sub_nonneg.2 (hall ω).le
  have hg_pos : 0 < ∫ ω, g ω ∂ν := by
    rw [integral_pos_iff_support_of_nonneg hg_nonneg hg_int]
    have hsupp : Function.support g = Set.univ := by
      ext ω
      simp only [Function.mem_support, Set.mem_univ, iff_true, g]
      exact (sub_pos.2 (hall ω)).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hg_zero : ∫ ω, g ω ∂ν = 0 := by
    dsimp only [g]
    rw [integral_sub hf (integrable_const c), integral_const, probReal_univ, one_smul, sub_self]
  linarith

private lemma card_le_mul_card_image_of_fiber_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (k : ℕ)
    (hfiber : ∀ y ∈ s.image f, (s.filter fun a ↦ f a = y).card ≤ k) :
    s.card ≤ k * (s.image f).card := by
  have hpart : s.card = ∑ y ∈ s.image f, (s.filter fun a ↦ f a = y).card :=
    Finset.card_eq_sum_card_image f s
  rw [hpart]
  calc ∑ y ∈ s.image f, (s.filter fun a ↦ f a = y).card
      ≤ ∑ _y ∈ s.image f, k := Finset.sum_le_sum hfiber
    _ = (s.image f).card * k := by rw [Finset.sum_const, smul_eq_mul]
    _ = k * (s.image f).card := mul_comm _ _

public section

/-! ### Continuity and Measurability of `avgRadSq` and `chebRadSq` -/

/-- The centroid map `(Fin L → ℝⁿ) → ℝⁿ` is continuous. -/
theorem continuous_centroid (n L : ℕ) :
    Continuous (centroid (n := n) (L := L)) := by
  have hEq : centroid (n := n) (L := L) = fun x ↦ ((L : ℝ)⁻¹) • ∑ i : Fin L, x i := by
    funext x
    exact centroid_def x
  rw [hEq]
  fun_prop

/-- The average squared radius `avgRadSq` is continuous on `Fin L → EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_avgRadSq (n L : ℕ) :
    Continuous (avgRadSq (n := n) (L := L)) := by
  have hEq : avgRadSq (n := n) (L := L) =
      fun x ↦ ((L : ℝ)⁻¹) * ∑ i : Fin L, ‖x i - centroid x‖ ^ 2 := by
    funext x
    exact avgRadSq_def x
  rw [hEq]
  have hcent : Continuous (centroid (n := n) (L := L)) := continuous_centroid n L
  fun_prop

/-- The average squared radius `avgRadSq` is Borel measurable. -/
theorem measurable_avgRadSq (n L : ℕ) :
    Measurable (avgRadSq (n := n) (L := L)) :=
  (continuous_avgRadSq n L).measurable

/-- The Chebyshev radius `x ↦ √(chebRadSq x)` is `1`-Lipschitz on `Fin L → ℝⁿ` (`1 ≤ L`). -/
theorem lipschitzWith_sqrt_chebRadSq {n L : ℕ} (hL : 1 ≤ L) :
    LipschitzWith 1 (fun x : Fin L → EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (chebRadSq x)) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have hstep : ∀ a b : Fin L → EuclideanSpace ℝ (Fin n),
      Real.sqrt (chebRadSq a) - Real.sqrt (chebRadSq b) ≤ dist a b := by
    intro a b
    obtain ⟨y, hy⟩ := exists_center_chebRadSq hL b
    have hle : chebRadSq a ≤ (dist a b + Real.sqrt (chebRadSq b)) ^ 2 := by
      refine chebRadSq_le_of_forall_norm_sub_sq_le hL (y := y) fun i ↦ ?_
      have h1 : ‖a i - b i‖ ≤ dist a b := by
        simpa [dist_eq_norm] using dist_le_pi_dist a b i
      have h2 : ‖b i - y‖ ≤ Real.sqrt (chebRadSq b) := Real.le_sqrt_of_sq_le (hy i)
      have htri : ‖a i - y‖ ≤ dist a b + Real.sqrt (chebRadSq b) := by
        calc ‖a i - y‖ = ‖(a i - b i) + (b i - y)‖ := by congr 1; abel
          _ ≤ ‖a i - b i‖ + ‖b i - y‖ := norm_add_le _ _
          _ ≤ dist a b + Real.sqrt (chebRadSq b) := add_le_add h1 h2
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsqrt := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq (add_nonneg dist_nonneg (Real.sqrt_nonneg _))] at hsqrt
    linarith
  exact ⟨hstep x x', by rw [dist_comm]; exact hstep x' x⟩

/-- The squared Chebyshev radius `chebRadSq` is continuous on `Fin L → ℝⁿ` (`1 ≤ L`). -/
theorem continuous_chebRadSq {n L : ℕ} (hL : 1 ≤ L) :
    Continuous (chebRadSq (n := n) (L := L)) := by
  have hEq : chebRadSq (n := n) (L := L) = fun x ↦ (Real.sqrt (chebRadSq x)) ^ 2 := by
    funext x
    exact (Real.sq_sqrt (chebRadSq_nonneg hL x)).symm
  rw [hEq]
  exact ((lipschitzWith_sqrt_chebRadSq (n := n) hL).continuous).pow 2

/-- The squared Chebyshev radius `chebRadSq` is Borel measurable (`1 ≤ L`). -/
theorem measurable_chebRadSq {n L : ℕ} (hL : 1 ≤ L) :
    Measurable (chebRadSq (n := n) (L := L)) :=
  (continuous_chebRadSq hL).measurable

/-! ### Finite-Dimension Probabilistic Expurgation -/

/-- Finite-dimension random coding with expurgation: given any probability measure `μ` on
`EuclideanSpace ℝ (Fin n)`, any measurable permutation-invariant functional `φ` vanishing on
constant tuples (such as `chebRadSq` or `avgRadSq`), and sample size `M`, there exists a finite
code `C ⊆ closedBall 0 √(n * P)` with `n * N < φ x` on every injective `L`-tuple `x` from `C`
and cardinality satisfying
`M - (M * p_out + (M choose L) * q) ≤ (L - 1) * |C|`. -/
theorem exists_expurgated_code {n L M : ℕ} (hL : 2 ≤ L) {P N : ℝ} (hN : 0 ≤ N)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (φ : (Fin L → EuclideanSpace ℝ (Fin n)) → ℝ)
    (hφ_meas : Measurable φ)
    (hφ_perm : ∀ x (e : Fin L ≃ Fin L), φ (x ∘ e) = φ x)
    (hφ_const : ∀ v, φ (fun _ ↦ v) = 0) :
    ∃ C : Set (EuclideanSpace ℝ (Fin n)),
      C.Finite ∧
      C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) ∧
      (∀ x : Fin L → EuclideanSpace ℝ (Fin n),
        Function.Injective x → (∀ i, x i ∈ C) → (n : ℝ) * N < φ x) ∧
      (M : ℝ) - ((M : ℝ) * μ.real (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ +
        (Nat.choose M L : ℝ) *
          (Measure.pi (fun _ : Fin L ↦ μ)).real {x | φ x ≤ (n : ℝ) * N}) ≤
        ((L - 1 : ℕ) : ℝ) * (C.ncard : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · refine ⟨∅, Set.finite_empty, Set.empty_subset _, ?_, ?_⟩
    · intro x _ hx
      exact absurd (hx ⟨0, by omega⟩) (Set.notMem_empty _)
    · have hchoose : Nat.choose 0 L = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hchoose]
  let ν : Measure (Fin M → EuclideanSpace ℝ (Fin n)) := Measure.pi (fun _ : Fin M ↦ μ)
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (Real.sqrt ((n : ℝ) * P))
  let badPtSet (i : Fin M) : Set (Fin M → EuclideanSpace ℝ (Fin n)) := {X | X i ∈ Bᶜ}
  have hB_meas : MeasurableSet Bᶜ := isClosed_closedBall.measurableSet.compl
  have hbadPt_meas : ∀ i : Fin M, MeasurableSet (badPtSet i) := fun i ↦
    hB_meas.preimage (measurable_pi_apply i)
  have hbadPt_prob : ∀ i : Fin M, ν.real (badPtSet i) = μ.real Bᶜ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin M ↦ μ) i
    have hpre : badPtSet i = Function.eval i ⁻¹' Bᶜ := rfl
    rw [hpre, Measure.real, Measure.real, hmp.measure_preimage hB_meas.nullMeasurableSet]
  let E_L : Set (Fin L → EuclideanSpace ℝ (Fin n)) := {x | φ x ≤ (n : ℝ) * N}
  have hEL_meas : MeasurableSet E_L := measurableSet_le hφ_meas measurable_const
  let P_L : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard L
  let badTupSet (s : Finset (Fin M)) : Set (Fin M → EuclideanSpace ℝ (Fin n)) :=
    if hs : s.card = L then {X | φ (X ∘ (s.orderEmbOfFin hs)) ≤ (n : ℝ) * N} else ∅
  have hbadTup_meas : ∀ s ∈ P_L, MeasurableSet (badTupSet s) := by
    intro s hs
    have hcard : s.card = L := (Finset.mem_powersetCard.1 hs).2
    simp only [badTupSet, hcard, ↓reduceDIte]
    have hmp := measurePreserving_comp_orderEmbOfFin μ s hcard
    exact hEL_meas.preimage hmp.measurable
  have hbadTup_prob : ∀ s ∈ P_L,
      ν.real (badTupSet s) = (Measure.pi (fun _ : Fin L ↦ μ)).real E_L := by
    intro s hs
    have hcard : s.card = L := (Finset.mem_powersetCard.1 hs).2
    simp only [badTupSet, hcard, ↓reduceDIte]
    have hmp := measurePreserving_comp_orderEmbOfFin μ s hcard
    have hpre : {X : Fin M → EuclideanSpace ℝ (Fin n) |
        φ (X ∘ (s.orderEmbOfFin hcard)) ≤ (n : ℝ) * N} =
        (fun X ↦ X ∘ (s.orderEmbOfFin hcard)) ⁻¹' E_L := rfl
    rw [hpre, Measure.real, Measure.real, hmp.measure_preimage hEL_meas.nullMeasurableSet]
  let f : (Fin M → EuclideanSpace ℝ (Fin n)) → ℝ := fun X ↦
    (∑ i : Fin M, (badPtSet i).indicator (fun _ ↦ (1 : ℝ)) X) +
    (∑ s ∈ P_L, (badTupSet s).indicator (fun _ ↦ (1 : ℝ)) X)
  have hint1 : Integrable (fun X ↦ ∑ i : Fin M, (badPtSet i).indicator (fun _ ↦ (1 : ℝ)) X) ν :=
    integrable_finsetSum Finset.univ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hbadPt_meas i)
  have hint2 : Integrable (fun X ↦ ∑ s ∈ P_L, (badTupSet s).indicator (fun _ ↦ (1 : ℝ)) X) ν :=
    integrable_finsetSum P_L fun s hs ↦ (integrable_const (1 : ℝ)).indicator (hbadTup_meas s hs)
  have hf_int : Integrable f ν := hint1.add hint2
  have hint_f : ∫ X, f X ∂ν =
      (M : ℝ) * μ.real Bᶜ + (Nat.choose M L : ℝ) * (Measure.pi (fun _ : Fin L ↦ μ)).real E_L := by
    have h1 : ∫ X, (∑ i : Fin M, (badPtSet i).indicator (fun _ ↦ (1 : ℝ)) X) ∂ν =
        (M : ℝ) * μ.real Bᶜ := by
      rw [integral_finsetSum Finset.univ fun i _ ↦
        (integrable_const (1 : ℝ)).indicator (hbadPt_meas i)]
      have hterm : ∀ i : Fin M,
          ∫ X, (badPtSet i).indicator (fun _ ↦ (1 : ℝ)) X ∂ν = μ.real Bᶜ := fun i ↦ by
        rw [integral_indicator_const (1 : ℝ) (hbadPt_meas i), smul_eq_mul, mul_one, hbadPt_prob i]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ∫ X, (∑ s ∈ P_L, (badTupSet s).indicator (fun _ ↦ (1 : ℝ)) X) ∂ν =
        (Nat.choose M L : ℝ) * (Measure.pi (fun _ : Fin L ↦ μ)).real E_L := by
      rw [integral_finsetSum P_L fun s hs ↦
        (integrable_const (1 : ℝ)).indicator (hbadTup_meas s hs)]
      have hterm : ∀ s ∈ P_L,
          ∫ X, (badTupSet s).indicator (fun _ ↦ (1 : ℝ)) X ∂ν =
            (Measure.pi (fun _ : Fin L ↦ μ)).real E_L := fun s hs ↦ by
        rw [integral_indicator_const (1 : ℝ) (hbadTup_meas s hs), smul_eq_mul, mul_one,
          hbadTup_prob s hs]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : P_L.card = Nat.choose M L := by
        simp [P_L, Finset.card_powersetCard]
      rw [hcard]
    rw [show ∫ X, f X ∂ν =
      (∫ X, ∑ i : Fin M, (badPtSet i).indicator (fun _ ↦ (1 : ℝ)) X ∂ν) +
      (∫ X, ∑ s ∈ P_L, (badTupSet s).indicator (fun _ ↦ (1 : ℝ)) X ∂ν) from
        integral_add hint1 hint2, h1, h2]
  obtain ⟨X₀, hX₀⟩ := exists_le_integral ν hf_int
  rw [hint_f] at hX₀
  let badPts : Finset (Fin M) := Finset.univ.filter (fun i ↦ X₀ ∈ badPtSet i)
  let badTups : Finset (Finset (Fin M)) := P_L.filter (fun s ↦ X₀ ∈ badTupSet s)
  have hfX₀ : f X₀ = (badPts.card : ℝ) + (badTups.card : ℝ) := by
    have h1 : (∑ i : Fin M, (badPtSet i).indicator (fun _ ↦ (1 : ℝ)) X₀) = (badPts.card : ℝ) := by
      simp [badPts, Set.indicator_apply, Finset.sum_boole]
    have h2 : (∑ s ∈ P_L, (badTupSet s).indicator (fun _ ↦ (1 : ℝ)) X₀) = (badTups.card : ℝ) := by
      simp [badTups, Set.indicator_apply, Finset.sum_boole]
    exact congrArg₂ (· + ·) h1 h2
  let rep : Finset (Fin M) → Fin M := fun s ↦
    if hs : s.Nonempty then hs.choose else ⟨0, hM_pos⟩
  have hrep_mem : ∀ s ∈ badTups, rep s ∈ s := by
    intro s hs
    have hcard : s.card = L := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hs).1).2
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    simp only [rep, hne, ↓reduceDIte]
    exact hne.choose_spec
  let deleted : Finset (Fin M) := badPts ∪ badTups.image rep
  have hdel_card : (deleted.card : ℝ) ≤ (badPts.card : ℝ) + (badTups.card : ℝ) := by
    have hnat : deleted.card ≤ badPts.card + badTups.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    exact_mod_cast hnat
  let S : Finset (Fin M) := Finset.univ \ deleted
  let C_fin : Finset (EuclideanSpace ℝ (Fin n)) := S.image X₀
  let C : Set (EuclideanSpace ℝ (Fin n)) := (C_fin : Set (EuclideanSpace ℝ (Fin n)))
  have hC_sub : C ⊆ B := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, hiS, rfl⟩
    have hi_not_bad : i ∉ badPts := fun h ↦
      (Finset.mem_sdiff.1 hiS).2 (Finset.mem_union_left _ h)
    have hnot : ¬ (X₀ i ∈ Bᶜ) := by
      simpa [badPts, badPtSet] using hi_not_bad
    simpa [Set.mem_compl_iff] using hnot
  have hno_bad_S : ∀ s : Finset (Fin M), s ⊆ S → (hs : s.card = L) →
      (n : ℝ) * N < φ (X₀ ∘ (s.orderEmbOfFin hs)) := by
    intro s hsS hscard
    by_contra hle
    push Not at hle
    have hs_mem_PL : s ∈ P_L := Finset.mem_powersetCard.2 ⟨Finset.subset_univ s, hscard⟩
    have hs_bad : s ∈ badTups := by
      refine Finset.mem_filter.2 ⟨hs_mem_PL, ?_⟩
      simp only [badTupSet, hscard, ↓reduceDIte, Set.mem_ofPred_eq]
      exact hle
    have hrmem : rep s ∈ s := hrep_mem s hs_bad
    have hrdel : rep s ∈ deleted :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem rep hs_bad)
    exact (Finset.mem_sdiff.1 (hsS hrmem)).2 hrdel
  have hC_good : ∀ x : Fin L → EuclideanSpace ℝ (Fin n),
      Function.Injective x → (∀ i, x i ∈ C) → (n : ℝ) * N < φ x := by
    intro x hinj hx
    have hpre : ∀ i : Fin L, ∃ j ∈ S, X₀ j = x i := fun i ↦ Finset.mem_image.1 (hx i)
    choose g hgS hgx using hpre
    have hginj : Function.Injective g := fun i j hij ↦
      hinj (by rw [← hgx i, ← hgx j, hij])
    let s : Finset (Fin M) := Finset.univ.image g
    have hsS : s ⊆ S := by
      intro j hj
      rcases Finset.mem_image.1 hj with ⟨i, _, rfl⟩
      exact hgS i
    have hscard : s.card = L := by
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
    have hgt := hno_bad_S s hsS hscard
    let e_to : Fin L → s := fun i ↦ ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩
    have he_inj : Function.Injective e_to := fun i j hij ↦ hginj (congrArg Subtype.val hij)
    have he_bij : Function.Bijective e_to :=
      (Fintype.bijective_iff_injective_and_card e_to).2 ⟨he_inj, by simp [hscard]⟩
    let e_equiv : Fin L ≃ s := Equiv.ofBijective e_to he_bij
    let e : Fin L ≃ Fin L := (s.orderIsoOfFin hscard).toEquiv.trans e_equiv.symm
    have hcomp : x ∘ e = X₀ ∘ (s.orderEmbOfFin hscard) := by
      funext k
      have h1 : e_to (e k) = (s.orderIsoOfFin hscard) k := by
        change e_equiv (e_equiv.symm ((s.orderIsoOfFin hscard) k)) = _
        exact e_equiv.apply_symm_apply _
      have h2 : g (e k) = s.orderEmbOfFin hscard k := congrArg Subtype.val h1
      simp only [Function.comp_apply, ← hgx (e k), h2]
    rwa [← hφ_perm x e, hcomp]
  have hfiber : ∀ v ∈ S.image X₀, (S.filter fun i ↦ X₀ i = v).card ≤ L - 1 := by
    intro v _
    by_contra hgt
    push Not at hgt
    have hge : L ≤ (S.filter fun i ↦ X₀ i = v).card := by omega
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hge
    have hsS : s ⊆ S := hs_sub.trans (Finset.filter_subset _ _)
    have hconst : X₀ ∘ (s.orderEmbOfFin hs_card) = fun _ ↦ v := by
      funext k
      have hk : s.orderEmbOfFin hs_card k ∈ S.filter fun i ↦ X₀ i = v :=
        hs_sub (Finset.orderEmbOfFin_mem s hs_card k)
      exact (Finset.mem_filter.1 hk).2
    have hpos := hno_bad_S s hsS hs_card
    rw [hconst, hφ_const v] at hpos
    have hnn : 0 ≤ (n : ℝ) * N := mul_nonneg (Nat.cast_nonneg n) hN
    linarith
  have hS_le : S.card ≤ (L - 1) * C_fin.card :=
    card_le_mul_card_image_of_fiber_le S X₀ (L - 1) hfiber
  have hM_sub : (M : ℝ) - (deleted.card : ℝ) ≤ (S.card : ℝ) := by
    have h1 : M ≤ S.card + deleted.card := by
      calc M = (Finset.univ : Finset (Fin M)).card := by simp
        _ = (Finset.univ \ deleted ∪ Finset.univ ∩ deleted).card := by
            rw [Finset.sdiff_union_inter]
        _ ≤ (Finset.univ \ deleted).card + (Finset.univ ∩ deleted).card :=
            Finset.card_union_le _ _
        _ ≤ S.card + deleted.card :=
            Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
    have h1r : (M : ℝ) ≤ (S.card : ℝ) + (deleted.card : ℝ) := by exact_mod_cast h1
    linarith
  have hncard : C.ncard = C_fin.card := Set.ncard_coe_finset C_fin
  refine ⟨C, C_fin.finite_toSet, hC_sub, hC_good, ?_⟩
  rw [hncard]
  have hS_ler : (S.card : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * (C_fin.card : ℝ) := by exact_mod_cast hS_le
  rw [hfX₀] at hX₀
  linarith

end

private lemma exists_rate_code_of_tail {P N E : ℝ} (hN : 0 ≤ N) {L : ℕ} (hL : 2 ≤ L)
    (hE_pos : 0 < E) (μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)))
    [∀ n, IsProbabilityMeasure (μ n)]
    (φ : ∀ n : ℕ, (Fin L → EuclideanSpace ℝ (Fin n)) → ℝ)
    (hφ_meas : ∀ n, Measurable (φ n))
    (hφ_perm : ∀ n x (e : Fin L ≃ Fin L), φ n (x ∘ e) = φ n x)
    (hφ_const : ∀ n v, φ n (fun _ ↦ v) = 0)
    (htail_out : ∀ᶠ n : ℕ in Filter.atTop,
      (μ n).real (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ ≤ 1 / 4)
    (htail_rad : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (Measure.pi (fun _ : Fin L ↦ μ n)).real {x | φ n x ≤ (n : ℝ) * N} ≤
        Real.exp (-(n : ℝ) * (E - ε)))
    {ε : ℝ} (hε : 0 < ε) (hR : 0 < E / ((L : ℝ) - 1) - ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ C : Set (EuclideanSpace ℝ (Fin n)),
        C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)) ∧
        (∀ x : Fin L → EuclideanSpace ℝ (Fin n),
          Function.Injective x → (∀ i, x i ∈ C) → (n : ℝ) * N < φ n x) ∧
        ((E / ((L : ℝ) - 1) - ε : ℝ) : EReal) ≤ boundedRate n C := by
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  set R₀ : ℝ := E / ((L : ℝ) - 1)
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  set R : ℝ := R₀ - δ
  have hR_pos : 0 < R := by dsimp [R, R₀, δ]; linarith
  set η : ℝ := ((L : ℝ) - 1) * (δ / 2)
  have hη_pos : 0 < η := mul_pos hLm1_pos (half_pos hδ)
  have hgap : 0 < (E - η) - ((L : ℝ) - 1) * R := by
    have hE_eq : E = ((L : ℝ) - 1) * R₀ := by
      dsimp [R₀]
      field_simp [hLm1_pos.ne']
    dsimp [R, η]
    nlinarith
  have h_exp_small : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-(n : ℝ) * ((E - η) - ((L : ℝ) - 1) * R)) ≤ 1 / 4 := by
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (-(n : ℝ) * ((E - η) - ((L : ℝ) - 1) * R)))
        Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun n : ℕ ↦ -((n : ℝ) * ((E - η) - ((L : ℝ) - 1) * R)))
          Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.atTop_mul_const hgap tendsto_natCast_atTop_atTop)
      convert Real.tendsto_exp_atBot.comp hlin using 1
      funext n
      simp [neg_mul]
    exact (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono
      fun _ h ↦ le_of_lt h
  have h_rate_slack : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (4 * ((L - 1 : ℕ) : ℝ)) ≤ (n : ℝ) * δ ∧
      (4 : ℝ) ≤ Real.exp ((n : ℝ) * R) ∧ 1 ≤ n := by
    have h1 : ∀ᶠ n : ℕ in Filter.atTop, Real.log (4 * ((L - 1 : ℕ) : ℝ)) ≤ (n : ℝ) * δ :=
      (Filter.Tendsto.atTop_mul_const hδ tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop _)
    have h2 : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) ≤ Real.exp ((n : ℝ) * R) :=
      (Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.atTop_mul_const hR_pos tendsto_natCast_atTop_atTop)).eventually
        (Filter.eventually_ge_atTop 4)
    exact (h1.and (h2.and (Filter.eventually_ge_atTop 1)))
  filter_upwards [htail_out, htail_rad η hη_pos, h_exp_small, h_rate_slack] with
    n hnout hnrad hnsmall ⟨hlog_slack, hexp4, hn1⟩
  let M : ℕ := Nat.floor (Real.exp ((n : ℝ) * R))
  have hM_le : (M : ℝ) ≤ Real.exp ((n : ℝ) * R) := Nat.floor_le (Real.exp_nonneg _)
  have hM_ge_half : Real.exp ((n : ℝ) * R) / 2 ≤ (M : ℝ) := by
    have hlt : Real.exp ((n : ℝ) * R) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  obtain ⟨C, hCfin, hCsub, hCgood, hCsize⟩ :=
    exists_expurgated_code hL hN (μ n) (φ n) (hφ_meas n) (hφ_perm n) (hφ_const n)
      (M := M) (P := P)
  have hchoose_le : (Nat.choose M L : ℝ) ≤ (M : ℝ) ^ L := by
    have hnat : Nat.choose M L ≤ M ^ L :=
      (Nat.choose_le_descFactorial M L).trans (Nat.descFactorial_le_pow M L)
    exact_mod_cast hnat
  have hMpow : (M : ℝ) ^ L = (M : ℝ) * (M : ℝ) ^ (L - 1) := by
    conv_lhs => rw [show L = 1 + (L - 1) by omega, pow_add, pow_one]
  have hML_bound : (M : ℝ) ^ (L - 1) ≤ Real.exp ((n : ℝ) * (((L : ℝ) - 1) * R)) := by
    calc (M : ℝ) ^ (L - 1) ≤ (Real.exp ((n : ℝ) * R)) ^ (L - 1) :=
          pow_le_pow_left₀ hM_pos.le hM_le _
      _ = Real.exp (((L - 1 : ℕ) : ℝ) * ((n : ℝ) * R)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((n : ℝ) * (((L : ℝ) - 1) * R)) := by
          congr 1
          rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
          ring
  have hbad_rad :
      (Nat.choose M L : ℝ) *
        (Measure.pi (fun _ : Fin L ↦ μ n)).real {x | φ n x ≤ (n : ℝ) * N} ≤ (M : ℝ) / 4 := by
    calc (Nat.choose M L : ℝ) *
          (Measure.pi (fun _ : Fin L ↦ μ n)).real {x | φ n x ≤ (n : ℝ) * N}
        ≤ (M : ℝ) ^ L * Real.exp (-(n : ℝ) * (E - η)) :=
          mul_le_mul hchoose_le hnrad measureReal_nonneg (pow_nonneg hM_pos.le L)
      _ = (M : ℝ) * ((M : ℝ) ^ (L - 1) * Real.exp (-(n : ℝ) * (E - η))) := by rw [hMpow]; ring
      _ ≤ (M : ℝ) * (Real.exp ((n : ℝ) * (((L : ℝ) - 1) * R)) *
            Real.exp (-(n : ℝ) * (E - η))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hML_bound (Real.exp_nonneg _)) hM_pos.le
      _ = (M : ℝ) * Real.exp (-(n : ℝ) * ((E - η) - ((L : ℝ) - 1) * R)) := by
          rw [← Real.exp_add]
          congr 2
          ring
      _ ≤ (M : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left hnsmall hM_pos.le
      _ = (M : ℝ) / 4 := by ring
  have hbad_out :
      (M : ℝ) * (μ n).real (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ ≤ (M : ℝ) / 4 := by
    calc (M : ℝ) * (μ n).real (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ
        ≤ (M : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left hnout hM_pos.le
      _ = (M : ℝ) / 4 := by ring
  have hLm1_nat_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < L - 1)
  have hCcard_ge : Real.exp ((n : ℝ) * R) / (4 * ((L - 1 : ℕ) : ℝ)) ≤ (C.ncard : ℝ) := by
    have h1 : (M : ℝ) / 2 ≤ ((L - 1 : ℕ) : ℝ) * (C.ncard : ℝ) := by linarith
    have h2 : Real.exp ((n : ℝ) * R) / 4 ≤ ((L - 1 : ℕ) : ℝ) * (C.ncard : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hCne : C.Nonempty := by
    have hpos : (0 : ℝ) < (C.ncard : ℝ) := lt_of_lt_of_le (by positivity) hCcard_ge
    have hnat_pos : 0 < C.ncard := by exact_mod_cast hpos
    exact (Set.ncard_pos hCfin).1 hnat_pos
  refine ⟨C, hCsub, hCgood, ?_⟩
  rw [boundedRate_eq_of_finite_nonempty hCfin hCne, EReal.coe_le_coe_iff]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hlog : (n : ℝ) * R - Real.log (4 * ((L - 1 : ℕ) : ℝ)) ≤ Real.log (C.ncard : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hCcard_ge
    rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h1
  have hdiv : R - δ ≤ (n : ℝ)⁻¹ * Real.log (C.ncard : ℝ) := by
    rw [inv_mul_eq_div, le_div_iff₀ hn_pos]
    nlinarith
  have hEqR : R₀ - ε = R - δ := by dsimp [R, δ]; ring
  linarith

public section

/-! ### Asymptotic Random Coding with Expurgation (`\label{thm:rand-cod-expurg}`) -/

/-- General asymptotic random-coding-with-expurgation lower bound for average-radius capacity,
allowing distributions whose power-violation probability is eventually at most `1 / 4` (as used
in Section 11 for Gaussian codes). -/
theorem rand_cod_expurg_boundedAvgRadCapacity_of_tail {P N E : ℝ} (hN : 0 ≤ N) {L : ℕ} (hL : 2 ≤ L)
    (μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))) [∀ n, IsProbabilityMeasure (μ n)]
    (htail_out : ∀ᶠ n : ℕ in Filter.atTop,
      (μ n).real (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ ≤ 1 / 4)
    (htail_rad : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (Measure.pi (fun _ : Fin L ↦ μ n)).real {x | avgRadSq x ≤ (n : ℝ) * N} ≤
        Real.exp (-(n : ℝ) * (E - ε))) :
    ((E / ((L : ℝ) - 1) : ℝ) : EReal) ≤ boundedAvgRadCapacity P N L := by
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  by_cases hE_nonpos : E ≤ 0
  · exact (EReal.coe_le_coe_iff.2 (div_nonpos_of_nonpos_of_nonneg hE_nonpos hLm1_pos.le)).trans
      (zero_le_boundedAvgRadCapacity hL)
  push Not at hE_nonpos
  refine le_boundedAvgRadCapacity_of_eventually fun ε hε ↦ ?_
  by_cases hR : E / ((L : ℝ) - 1) - ε ≤ 0
  · refine Filter.Eventually.of_forall fun n ↦
      ⟨{0}, isBoundedAvgRadPacking_singleton_zero hL, ?_⟩
    rw [boundedRate_singleton]
    exact EReal.coe_le_coe_iff.2 hR
  push Not at hR
  exact (exists_rate_code_of_tail hN hL hE_nonpos μ (fun _ ↦ avgRadSq)
    (fun n ↦ measurable_avgRadSq n L) (fun _ x e ↦ avgRadSq_comp_equiv x e)
    (fun _ v ↦ avgRadSq_const (by omega) v) htail_out htail_rad hε hR).mono
    fun n ⟨C, hsub, hgood, hrate⟩ ↦
      ⟨C, isBoundedAvgRadPacking_iff.2 ⟨hsub, isUnboundedAvgRadPacking_iff.2 hgood⟩, hrate⟩

/-- General asymptotic random-coding-with-expurgation lower bound for regular list-decoding
capacity (`boundedCapacity`), allowing distributions whose power-violation probability is
eventually at most `1 / 4`. -/
theorem rand_cod_expurg_boundedCapacity_of_tail {P N E : ℝ} (hN : 0 ≤ N) {L : ℕ} (hL : 2 ≤ L)
    (μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))) [∀ n, IsProbabilityMeasure (μ n)]
    (htail_out : ∀ᶠ n : ℕ in Filter.atTop,
      (μ n).real (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ ≤ 1 / 4)
    (htail_rad : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (Measure.pi (fun _ : Fin L ↦ μ n)).real {x | chebRadSq x ≤ (n : ℝ) * N} ≤
        Real.exp (-(n : ℝ) * (E - ε))) :
    ((E / ((L : ℝ) - 1) : ℝ) : EReal) ≤ boundedCapacity P N L := by
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  by_cases hE_nonpos : E ≤ 0
  · exact (EReal.coe_le_coe_iff.2 (div_nonpos_of_nonpos_of_nonneg hE_nonpos hLm1_pos.le)).trans
      (zero_le_boundedCapacity hL)
  push Not at hE_nonpos
  refine le_boundedCapacity_of_eventually fun ε hε ↦ ?_
  by_cases hR : E / ((L : ℝ) - 1) - ε ≤ 0
  · refine Filter.Eventually.of_forall fun n ↦
      ⟨{0}, isBoundedMultiplePacking_singleton_zero hL, ?_⟩
    rw [boundedRate_singleton]
    exact EReal.coe_le_coe_iff.2 hR
  push Not at hR
  exact (exists_rate_code_of_tail hN hL hE_nonpos μ (fun _ ↦ chebRadSq)
    (fun n ↦ measurable_chebRadSq (by omega)) (fun _ x e ↦ chebRadSq_comp_equiv x e)
    (fun _ v ↦ chebRadSq_const (by omega) v) htail_out htail_rad hε hR).mono
    fun n ⟨C, hsub, hgood, hrate⟩ ↦
      ⟨C, isBoundedMultiplePacking_iff.2
        ⟨hsub, (isUnboundedMultiplePacking_iff_forall_chebRadSq_gt (by omega) hN).2 hgood⟩, hrate⟩

/-- Repaired `\label{thm:rand-cod-expurg}` (average-radius case): if `μ n` is supported on
`closedBall 0 √(n * P)` and `E` is a lower bound on the probability exponent of
`avgRadSq(X_1, ..., X_L) ≤ n * N`, then `ol C_{L-1}(P, N) ≥ E / (L - 1)`. -/
theorem rand_cod_expurg_boundedAvgRadCapacity {P N E : ℝ} (hN : 0 ≤ N) {L : ℕ} (hL : 2 ≤ L)
    (μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))) [∀ n, IsProbabilityMeasure (μ n)]
    (hsupp : ∀ᶠ n : ℕ in Filter.atTop, (μ n) (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ = 0)
    (htail_rad : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (Measure.pi (fun _ : Fin L ↦ μ n)).real {x | avgRadSq x ≤ (n : ℝ) * N} ≤
        Real.exp (-(n : ℝ) * (E - ε))) :
    ((E / ((L : ℝ) - 1) : ℝ) : EReal) ≤ boundedAvgRadCapacity P N L :=
  rand_cod_expurg_boundedAvgRadCapacity_of_tail hN hL μ
    (hsupp.mono fun _ h ↦ by rw [Measure.real, h, ENNReal.toReal_zero]; norm_num) htail_rad

/-- Repaired `\label{thm:rand-cod-expurg}` (Chebyshev-radius case): if `μ n` is supported on
`closedBall 0 √(n * P)` and `E` is a lower bound on the probability exponent of
`chebRadSq(X_1, ..., X_L) ≤ n * N`, then `C_{L-1}(P, N) ≥ E / (L - 1)`. -/
theorem rand_cod_expurg_boundedCapacity {P N E : ℝ} (hN : 0 ≤ N) {L : ℕ} (hL : 2 ≤ L)
    (μ : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))) [∀ n, IsProbabilityMeasure (μ n)]
    (hsupp : ∀ᶠ n : ℕ in Filter.atTop, (μ n) (closedBall 0 (Real.sqrt ((n : ℝ) * P)))ᶜ = 0)
    (htail_rad : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (Measure.pi (fun _ : Fin L ↦ μ n)).real {x | chebRadSq x ≤ (n : ℝ) * N} ≤
        Real.exp (-(n : ℝ) * (E - ε))) :
    ((E / ((L : ℝ) - 1) : ℝ) : EReal) ≤ boundedCapacity P N L :=
  rand_cod_expurg_boundedCapacity_of_tail hN hL μ
    (hsupp.mono fun _ h ↦ by rw [Measure.real, h, ENNReal.toReal_zero]; norm_num) htail_rad

end

end Papers.arxiv_2211_04406
