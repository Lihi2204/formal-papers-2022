module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram Surat Chauhan, Debdas Ghosh, Qamrul
   Hasan Ansari, "Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its
   Applications to Interval Optimization", arXiv:2210.02852, https://arxiv.org/abs/2210.02852.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/


public import Papers.arxiv_2210_02852.DescentCones

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fritz John and Karush-Kuhn-Tucker Optimality Conditions (`arXiv:2210.02852`)

This module formalizes the Convex Gordan alternative and the Extended Fritz John and Karush-Kuhn-
Tucker necessary and sufficient optimality conditions in Section 5 (`\label{section5d}`, lines
1025–1185) of Ram Surat Chauhan, Debdas Ghosh, and Qamrul Hasan Ansari, *Generalized Hukuhara
Hadamard Derivative of Interval-valued Functions and Its Applications to Interval Optimization*
(`arXiv:2210.02852v1`), under standard Lean axioms.

## Main declarations

* Convex Gordan alternative and Extended Fritz John necessary conditions:
  `convex_gordan_alternative`, `convexOn_snd_sum_linearMap_smul`,
  `erratum_thm_theorem16`, `erratum_thm_theorem16_nonconvex_deriv`,
  `extended_fritz_john_active`, `extended_fritz_john_full`,
  `extended_fritz_john_full_activeSetEq`.
* Extended Karush-Kuhn-Tucker necessary conditions and non-vacuous benchmark witness:
  `erratum_thm_theorem17_u0_typo`, `extended_kkt_necessary_active_of_linearIndependent`,
  `extended_kkt_necessary_of_linearIndependent`, `extended_kkt_necessary_of_slater`,
  `exists_constrained_iop_kkt_witness`.
* Convex subgradient inequality and Extended Karush-Kuhn-Tucker sufficient conditions:
  `compLe_markovSub_of_isConvexIVFOn`, `erratum_thm_kkts_direction_domain`,
  `extended_kkt_sufficient`, `extended_kkt_sufficient_univ_dir`.

## Source correspondence

* `main.tex` (`arXiv:2210.02852v1`), Section 5:
  * `\label{theorem16}`, `\label{CIOP_DG}` (lines 1025–1091) -> `convex_gordan_alternative`,
    `erratum_thm_theorem16`, `erratum_thm_theorem16_nonconvex_deriv`,
    `extended_fritz_john_active`, `extended_fritz_john_full`,
    `extended_fritz_john_full_activeSetEq`
  * `\label{linearindep}` (lines 1093–1094) -> `IntervalsLinearIndependent` (defined in
    `Defs.lean`)
  * `\label{theorem17}` (lines 1097–1148) -> `erratum_thm_theorem17_u0_typo`,
    `extended_kkt_necessary_active_of_linearIndependent`,
    `extended_kkt_necessary_of_linearIndependent`, `extended_kkt_necessary_of_slater`
  * `\label{kkts}` (lines 1152–1184) -> `compLe_markovSub_of_isConvexIVFOn`,
    `erratum_thm_kkts_direction_domain`, `extended_kkt_sufficient`,
    `extended_kkt_sufficient_univ_dir`

## Formalization Notes

* Theorem 12 (`\label{theorem16}`, lines 1025–1091): defining the active set via `G i x₀ = 0`
  (`activeSetEq`) misses upper-active constraints such as `G i x₀ = [-1, 0]`
  (`erratum_thm_theorem16`), and rewriting `¬ ∃ d, A(d) ∧ B(d)` as `(∀ d, ¬ A(d)) ∧ (∀ d, ¬ B(d))`
  overlooks non-convex `IsLinearIVF` upper endpoints (`erratum_thm_theorem16_nonconvex_deriv`).
  Convexity of the upper-endpoint sublinear functionals yields Fritz John multipliers via
  `convex_gordan_alternative`.
* Theorem 13 (`\label{theorem17}`, lines 1097–1148): dividing the Fritz John multipliers by
  `u₀ > 0` leaves a spurious factor `u₀` in front of `DF d` in lines 1117, 1123, and 1144
  (`erratum_thm_theorem17_u0_typo`), and the free direction `d` in hypothesis (iii) must be
  existentially bound (`∃ d₀`).
* Theorem 14 (`\label{kkts}`, lines 1152–1184): line 1157 writes `G_i(x̄) ⪯ 0` for `G_i(x) ⪯ 0`,
  and line 1164 evaluates derivatives at `v ∈ S` rather than `v - x̄` as used in line 1176
  (`erratum_thm_kkts_direction_domain`). Evaluating at `v - x₀` yields global efficiency.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2210_02852

open NonemptyInterval
open scoped IntervalCalculus

private lemma isLinearIVF_pure_linearMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : E →ₗ[ℝ] ℝ) : IsLinearIVF (fun v : E ↦ NonemptyInterval.pure (φ v)) := by
  have heq : (fun v : E ↦ NonemptyInterval.pure (φ v)) =
      (fun v : E ↦ φ v • NonemptyInterval.pure 1) :=
    funext fun v ↦ by rw [NonemptyInterval.smul_pure, mul_one]
  rw [heq]
  exact isLinearIVF_linearMap_smul φ (NonemptyInterval.pure 1)

private lemma hasGHHadamardDerivAt_zero_of_isLinearIVF
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → NonemptyInterval ℝ} (hL : IsLinearIVF L) (hC : Continuous L) :
    HasGHHadamardDerivAt L L 0 := by
  rw [hasGHHadamardDerivAt_def]
  refine ⟨hL, fun v ↦ ?_⟩
  rw [hasGHHadamardLimAt_def]
  have ht : Tendsto (fun p : ℝ × E ↦ L p.2) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 (L v)) :=
    ((hC.comp _root_.continuous_snd).tendsto (0, v)).mono_left
      (by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl)
  refine ht.congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
  rw [zero_add, hL.map_zero, markovSub_zero, hL.map_smul p.2 p.1, ← mul_smul_real,
    inv_mul_cancel₀ hp.1.ne', one_smul]

private lemma snd_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a : NonemptyInterval ℝ) :
    (c • a).snd = c * a.snd := by
  rw [smul_of_nonneg hc]


private lemma shiftedConstraintIVF_hasGHHadamardDerivAt (x₀ : EuclideanSpace ℝ (Fin 1)) :
    HasGHHadamardDerivAt
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟨(x 0 - 1, x 0), by linarith⟩)
      (fun d : EuclideanSpace ℝ (Fin 1) ↦ NonemptyInterval.pure (d 0)) x₀ := by
  rw [hasGHHadamardDerivAt_def]
  refine ⟨isLinearIVF_pure_linearMap (EuclideanSpace.proj (0 : Fin 1)).toLinearMap, fun v ↦ ?_⟩
  rw [hasGHHadamardLimAt_def]
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ NonemptyInterval.pure (p.2 0)) :=
    NonemptyInterval.continuous_pure.comp
      ((EuclideanSpace.proj 0).continuous.comp _root_.continuous_snd)
  refine ((hcont.tendsto (0, v)).mono_left
    (by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl)).congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, markovSub_def]
  have h1 : x₀ 0 + p.1 * p.2 0 - 1 - (x₀ 0 - 1) = p.1 * p.2 0 := by ring
  have h2 : x₀ 0 + p.1 * p.2 0 - x₀ 0 = p.1 * p.2 0 := by ring
  rw [h1, h2, unordered_self, NonemptyInterval.smul_pure, inv_mul_cancel_left₀ hp.1.ne']


private lemma negCoordObjective_hasGHHadamardDerivAt (x₀ : EuclideanSpace ℝ (Fin 1)) :
    HasGHHadamardDerivAt
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ NonemptyInterval.pure (-(x 0)))
      (fun d : EuclideanSpace ℝ (Fin 1) ↦ NonemptyInterval.pure (-(d 0))) x₀ := by
  rw [hasGHHadamardDerivAt_def]
  refine ⟨isLinearIVF_pure_linearMap (-(EuclideanSpace.proj (0 : Fin 1)).toLinearMap), fun v ↦ ?_⟩
  rw [hasGHHadamardLimAt_def]
  have hcont : Continuous
      (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ NonemptyInterval.pure (-(p.2 0))) :=
    NonemptyInterval.continuous_pure.comp
      (((EuclideanSpace.proj 0).continuous.comp _root_.continuous_snd).neg)
  refine ((hcont.tendsto (0, v)).mono_left
    (by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl)).congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, markovSub_pure,
    NonemptyInterval.smul_pure]
  congr 1; field_simp [hp.1.ne']; ring


/-! ### Convex Gordan alternative and Extended Fritz John conditions -/

/-- Convex Gordan theorem of the alternative: if `φ₀` and a finite family `φ i` are convex on a
real vector space `E` and the strict inequality system `φ₀ d < 0 ∧ ∀ i, φ i d < 0` has no solution,
then there exist nonnegative multipliers `(u₀, u) ≠ 0` such that
`0 ≤ u₀ * φ₀ d + ∑ i, u i * φ i d` for all `d : E`. -/
theorem convex_gordan_alternative {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {φ₀ : E → ℝ} {φ : ι → E → ℝ}
    (hφ₀ : ConvexOn ℝ univ φ₀) (hφ : ∀ i, ConvexOn ℝ univ (φ i))
    (hNo : ¬ ∃ d : E, φ₀ d < 0 ∧ ∀ i : ι, φ i d < 0) :
    ∃ (u₀ : ℝ) (u : ι → ℝ),
      0 ≤ u₀ ∧ (∀ i, 0 ≤ u i) ∧ (u₀ ≠ 0 ∨ ∃ i, u i ≠ 0) ∧
        ∀ d : E, 0 ≤ u₀ * φ₀ d + ∑ i, u i * φ i d := by
  classical
  let K : Set (Option ι → ℝ) :=
    {y : Option ι → ℝ | ∃ d : E, φ₀ d < y none ∧ ∀ i : ι, φ i d < y (some i)}
  have hK_open : IsOpen K := by
    have hK_eq : K = ⋃ d : E,
        {y : Option ι → ℝ | φ₀ d < y none} ∩ ⋂ i : ι, {y | φ i d < y (some i)} := by
      ext y; simp [K]
    rw [hK_eq]
    exact isOpen_iUnion fun d ↦ (isOpen_lt continuous_const (continuous_apply none)).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply (some i)))
  have hK_conv : Convex ℝ K := by
    rintro y₁ ⟨d₁, hd₁0, hd₁⟩ y₂ ⟨d₂, hd₂0, hd₂⟩ a b ha hb hab
    refine ⟨a • d₁ + b • d₂, ?_, fun i ↦ ?_⟩
    · have hc := hφ₀.2 (mem_univ d₁) (mem_univ d₂) ha hb hab
      rw [smul_eq_mul, smul_eq_mul] at hc
      change φ₀ (a • d₁ + b • d₂) < a * y₁ none + b * y₂ none
      rcases ha.eq_or_lt with rfl | hapos
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · linarith [mul_lt_mul_of_pos_left hd₁0 hapos, mul_le_mul_of_nonneg_left hd₂0.le hb]
    · have hc := (hφ i).2 (mem_univ d₁) (mem_univ d₂) ha hb hab
      rw [smul_eq_mul, smul_eq_mul] at hc
      change φ i (a • d₁ + b • d₂) < a * y₁ (some i) + b * y₂ (some i)
      rcases ha.eq_or_lt with rfl | hapos
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith [hd₂ i]
      · linarith [mul_lt_mul_of_pos_left (hd₁ i) hapos, mul_le_mul_of_nonneg_left (hd₂ i).le hb]
  have h0_notMem : (0 : Option ι → ℝ) ∉ K := fun ⟨d, hd0, hd⟩ ↦ hNo ⟨d, hd0, hd⟩
  have hLC : LocallyConvexSpace ℝ (Option ι → ℝ) := NormedSpace.toLocallyConvexSpace' (𝕜 := ℝ)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK_conv hK_open h0_notMem
  have hf_pos : ∀ y ∈ K, 0 < f y := fun y hy ↦ by simpa [map_zero] using hf y hy
  let u₀ : ℝ := f (Pi.single none 1)
  let u : ι → ℝ := fun i ↦ f (Pi.single (some i) 1)
  have hf_decomp : ∀ y : Option ι → ℝ, f y = u₀ * y none + ∑ i : ι, u i * y (some i) := by
    intro y
    have hy_eq : y = ∑ o : Option ι, y o • Pi.single o (1 : ℝ) := by
      ext o
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single o]
      · rw [Pi.single_eq_same, mul_one]
      · intro b _ hbo; rw [Pi.single_eq_of_ne (Ne.symm hbo), mul_zero]
      · intro ho; exact absurd (Finset.mem_univ o) ho
    conv_lhs => rw [hy_eq]
    rw [map_sum, Fintype.sum_option]
    simp only [map_smul, smul_eq_mul, u₀, u]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  let y₀ : Option ι → ℝ := fun o ↦ match o with
    | none => φ₀ 0 + 1
    | some i => φ i 0 + 1
  have hy₀ : y₀ ∈ K := ⟨0, by simp [y₀], fun i ↦ by simp [y₀]⟩
  have hcoord_nonneg : ∀ o : Option ι, 0 ≤ f (Pi.single o 1) := by
    intro o
    by_contra hneg
    push Not at hneg
    let e : Option ι → ℝ := Pi.single o 1
    let R : ℝ := (|f y₀| + 1) / (-f e)
    have hRpos : 0 < R := div_pos (by positivity) (by linarith)
    have hyR : y₀ + R • e ∈ K := by
      refine ⟨0, ?_, fun i ↦ ?_⟩
      · have hge : 0 ≤ R * e none := by
          dsimp [e]
          by_cases ho : none = o
          · subst ho; rw [Pi.single_eq_same]; linarith
          · rw [Pi.single_eq_of_ne ho, mul_zero]
        change φ₀ 0 < y₀ none + R * e none
        dsimp [y₀]; linarith
      · have hge : 0 ≤ R * e (some i) := by
          dsimp [e]
          by_cases ho : some i = o
          · subst ho; rw [Pi.single_eq_same]; linarith
          · rw [Pi.single_eq_of_ne ho, mul_zero]
        change φ i 0 < y₀ (some i) + R * e (some i)
        dsimp [y₀]; linarith
    have hpos := hf_pos _ hyR
    rw [map_add, map_smul, smul_eq_mul] at hpos
    have hcalc : R * f e = -(|f y₀| + 1) := by
      have hne : f e ≠ 0 := hneg.ne
      dsimp [R]; field_simp [hne]
    linarith [le_abs_self (f y₀)]
  have hu₀_nonneg : 0 ≤ u₀ := hcoord_nonneg none
  have hu_nonneg : ∀ i, 0 ≤ u i := fun i ↦ hcoord_nonneg (some i)
  have h_notAllZero : u₀ ≠ 0 ∨ ∃ i, u i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hpos := hf_pos y₀ hy₀
    rw [hf_decomp y₀, hall.1, zero_mul, zero_add,
      Finset.sum_eq_zero fun i _ ↦ by rw [hall.2 i, zero_mul]] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨u₀, u, hu₀_nonneg, hu_nonneg, h_notAllZero, fun d ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  set A : ℝ := u₀ * φ₀ d + ∑ i, u i * φ i d
  set S : ℝ := u₀ + ∑ i, u i
  have hS_nonneg : 0 ≤ S := add_nonneg hu₀_nonneg (Finset.sum_nonneg fun i _ ↦ hu_nonneg i)
  let ε : ℝ := (-A) / (2 * (S + 1))
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  let yε : Option ι → ℝ := fun o ↦ match o with
    | none => φ₀ d + ε
    | some i => φ i d + ε
  have hyε : yε ∈ K := ⟨d, by simp [yε, hε], fun i ↦ by simp [yε, hε]⟩
  have hpos := hf_pos yε hyε
  have hfyε : f yε = A + ε * S := by
    rw [hf_decomp yε]
    simp only [yε, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    dsimp [A, S]; ring
  have hεS : ε * S ≤ -A / 2 := by
    have hle : ε * S ≤ ε * (S + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    have heq : ε * (S + 1) = -A / 2 := by
      dsimp [ε]
      have hne : S + 1 ≠ 0 := by linarith
      field_simp [hne]
    linarith
  linarith

private lemma snd_sum_nonemptyInterval {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

private lemma neg_sum_nonemptyInterval {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    -(∑ i ∈ s, f i) = ∑ i ∈ s, -f i := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]
    ext <;> simp [add_comm]

private lemma zero_mem_forall_iff_snd_nonneg {E : Type*} [AddCommGroup E]
    {M : E → NonemptyInterval ℝ} (hodd : ∀ d : E, M (-d) = -M d) :
    (∀ d : E, (0 : ℝ) ∈ M d) ↔ ∀ d : E, 0 ≤ (M d).snd := by
  constructor
  · exact fun h d ↦ (h d).2
  · intro h d
    have hneg : 0 ≤ (M (-d)).snd := h (-d)
    rw [hodd d, snd_neg] at hneg
    exact ⟨by linarith, h d⟩

private lemma complementarity_of_zero_outside {E ι : Type*}
    {G : ι → E → NonemptyInterval ℝ} {x₀ : E} {u : ι → ℝ}
    (hFeas : ∀ i, compLe (G i x₀) 0)
    (hu_zero : ∀ i ∉ activeSetZeroMem G x₀, u i = 0) :
    (∀ i, (0 : ℝ) ∈ u i • G i x₀) ∧
    (∀ i, u i * (G i x₀).snd = 0) ∧
    ((∀ i ∉ activeSetEq G x₀, compLt (G i x₀) 0) → ∀ i, u i • G i x₀ = 0) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun hStrict i ↦ ?_⟩
  · by_cases hi : i ∈ activeSetZeroMem G x₀
    · simpa using smul_mem_smul (c := u i) ((mem_activeSetZeroMem_iff _ _ _).mp hi)
    · rw [hu_zero i hi, NonemptyInterval.zero_smul]; exact ⟨le_rfl, le_rfl⟩
  · by_cases hi : i ∈ activeSetZeroMem G x₀
    · have h0 : (0 : ℝ) ∈ G i x₀ := (mem_activeSetZeroMem_iff _ _ _).mp hi
      have hs0 : (G i x₀).snd = 0 := le_antisymm (hFeas i).2 h0.2
      rw [hs0, mul_zero]
    · rw [hu_zero i hi, zero_mul]
  · have hEq := activeSetZeroMem_eq_activeSetEq_of_compLt hStrict
    by_cases hi : i ∈ activeSetEq G x₀
    · rw [(mem_activeSetEq_iff _ _ _).mp hi, NonemptyInterval.smul_zero]
    · rw [hu_zero i (hEq ▸ hi), NonemptyInterval.zero_smul]

/-- The upper-endpoint function `d ↦ (∑ j ∈ s, φ j d • C j).snd` of any finite sum of linear
functionals scaling compact intervals is convex on `univ`. -/
theorem convexOn_snd_sum_linearMap_smul {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (φ : ι → E →ₗ[ℝ] ℝ) (C : ι → NonemptyInterval ℝ) :
    ConvexOn ℝ univ (fun d : E ↦ (∑ j ∈ s, φ j d • C j).snd) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [snd_sum_nonemptyInterval, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hmid : ∀ r : ℝ, (r • C j).snd =
      r * (((C j).fst + (C j).snd) / 2) + |r| * (((C j).snd - (C j).fst) / 2) := by
    intro r
    rcases le_total 0 r with hr | hr
    · rw [smul_of_nonneg hr, abs_of_nonneg hr]; ring
    · rw [smul_of_nonpos hr, abs_of_nonpos hr]; ring
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hmid, hmid, hmid]
  have hw : 0 ≤ ((C j).snd - (C j).fst) / 2 := by linarith [(C j).fst_le_snd]
  have habs : |a * φ j x + b * φ j y| ≤ a * |φ j x| + b * |φ j y| := by
    calc |a * φ j x + b * φ j y|
        ≤ |a * φ j x| + |b * φ j y| := abs_add_le _ _
      _ = a * |φ j x| + b * |φ j y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_right habs hw]

/-- Counterexample to both parts of the literal Extended Fritz John statement using `activeSetEq`
and `u i • G i x₀ = 0`: for `F(x) = pure (-x₀)` and `G₀(x) = [x₀ - 1, x₀]` at `x₀ = 0`, `0` is
efficient with `activeSetEq G 0 = ∅`, so neither Part 1 nor Part 2 admits a nonzero nonnegative
multiplier tuple. -/
theorem erratum_thm_theorem16 :
    ∃ (F DF : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ)
      (G DG : Fin 1 → EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ),
      IsOpen (univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsEfficientOn F (iopFeasibleSet univ G) 0 ∧
      HasGHHadamardDerivAt F DF 0 ∧
      (∀ i, HasGHHadamardDerivAt (G i) (DG i) 0) ∧
      (¬ ∃ (u₀ : ℝ) (u : Fin 1 → ℝ),
        0 ≤ u₀ ∧ (∀ i, 0 ≤ u i) ∧ (∀ i ∉ activeSetEq G 0, u i = 0) ∧
        (u₀ ≠ 0 ∨ ∃ i ∈ activeSetEq G 0, u i ≠ 0) ∧
        ∀ d, (0 : ℝ) ∈ u₀ • DF d + ∑ i, u i • DG i d) ∧
      (¬ ∃ (u₀ : ℝ) (u : Fin 1 → ℝ),
        0 ≤ u₀ ∧ (∀ i, 0 ≤ u i) ∧ (u₀ ≠ 0 ∨ ∃ i, u i ≠ 0) ∧
        (∀ i, u i • G i 0 = 0) ∧
        ∀ d, (0 : ℝ) ∈ u₀ • DF d + ∑ i, u i • DG i d) := by
  refine ⟨fun x ↦ NonemptyInterval.pure (-(x 0)), fun d ↦ NonemptyInterval.pure (-(d 0)),
    fun _ x ↦ ⟨(x 0 - 1, x 0), by linarith⟩, fun _ d ↦ NonemptyInterval.pure (d 0),
    isOpen_univ, ?_, negCoordObjective_hasGHHadamardDerivAt 0,
    fun _ ↦ shiftedConstraintIVF_hasGHHadamardDerivAt 0, ?_, ?_⟩
  · rw [isEfficientOn_def]
    refine ⟨(mem_iopFeasibleSet_iff _ _ _).mpr ⟨trivial, fun _ ↦ ⟨by simp, by simp⟩⟩,
      fun x hx ↦ ?_⟩
    have hx0 : x 0 ≤ 0 := (((mem_iopFeasibleSet_iff _ _ _).mp hx).2 0).2
    rw [compStrictLe_pure_iff]; simp only [PiLp.zero_apply, neg_zero]; linarith
  · have hNotAct : (0 : Fin 1) ∉ activeSetEq
        (fun (_ : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) ↦
          (⟨(x 0 - 1, x 0), by linarith⟩ : NonemptyInterval ℝ)) 0 := by
      rw [mem_activeSetEq_iff]; intro h
      have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) h; simp at hfst
    rintro ⟨u₀, u, hu₀, _, hu_zero, hne, hd⟩
    have hu0 : u 0 = 0 := hu_zero 0 hNotAct
    have hu₀_ne : u₀ ≠ 0 := by
      rcases hne with h | ⟨i, hi, _⟩
      · exact h
      · fin_cases i; exact absurd hi hNotAct
    have h1 := hd (EuclideanSpace.single 0 1)
    rw [Fin.sum_univ_one, hu0, NonemptyInterval.zero_smul, add_zero] at h1
    have hle : 0 ≤ -(u₀ : ℝ) := by
      simpa [EuclideanSpace.single, NonemptyInterval.smul_pure] using h1.2
    linarith [lt_of_le_of_ne hu₀ (Ne.symm hu₀_ne)]
  · rintro ⟨u₀, u, hu₀, hu, hne, hcomp, hd⟩
    have hu0 : u 0 = 0 := by
      have hc := hcomp 0
      rw [smul_of_nonneg (hu 0)] at hc
      have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) hc
      simp at hfst; linarith
    have hu₀_ne : u₀ ≠ 0 := by
      rcases hne with h | ⟨i, hi⟩
      · exact h
      · fin_cases i; exact absurd hu0 hi
    have h1 := hd (EuclideanSpace.single 0 1)
    rw [Fin.sum_univ_one, hu0, NonemptyInterval.zero_smul, add_zero] at h1
    have hle : 0 ≤ -(u₀ : ℝ) := by
      simpa [EuclideanSpace.single, NonemptyInterval.smul_pure] using h1.2
    linarith [lt_of_le_of_ne hu₀ (Ne.symm hu₀_ne)]

/-- Counterexample showing that even when `activeSetEq G 0 = activeSetZeroMem G 0 = univ`,
`IsLinearIVF` alone without convexity of `d ↦ (DF d).snd` does not suffice for Fritz John
multipliers: on `EuclideanSpace ℝ (Fin 2)` with `F(x) = pure (-(x₀ + x₁)) + min |x₀| |x₁| •
[-4, 4]`, `G₀(x) = pure (x₀ - 2x₁)`, and `G₁(x) = pure (x₁ - 2x₀)`, `0` is globally efficient and
`F, G₀, G₁` are `gH`-Hadamard differentiable at `0`, yet no nonzero nonnegative `(u₀, u)` satisfies
`∀ d, 0 ∈ u₀ • DF d + ∑ i, u i • DG i d`. -/
theorem erratum_thm_theorem16_nonconvex_deriv :
    ∃ (F DF : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (G DG : Fin 2 → EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ),
      IsOpen (univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsEfficientOn F (iopFeasibleSet univ G) 0 ∧
      activeSetEq G 0 = univ ∧
      HasGHHadamardDerivAt F DF 0 ∧
      (∀ i, HasGHHadamardDerivAt (G i) (DG i) 0) ∧
      ¬ ∃ (u₀ : ℝ) (u : Fin 2 → ℝ),
        0 ≤ u₀ ∧ (∀ i, 0 ≤ u i) ∧ (u₀ ≠ 0 ∨ ∃ i, u i ≠ 0) ∧
        ∀ d, (0 : ℝ) ∈ u₀ • DF d + ∑ i, u i • DG i d := by
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ min |x 0| |x 1|
  let I4 : NonemptyInterval ℝ := ⟨(-4, 4), by norm_num⟩
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
    fun x ↦ NonemptyInterval.pure (-(x 0 + x 1)) + w x • I4
  let G : Fin 2 → EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
    ![fun x ↦ NonemptyInterval.pure (x 0 - 2 * x 1),
      fun x ↦ NonemptyInterval.pure (x 1 - 2 * x 0)]
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ le_min (abs_nonneg _) (abs_nonneg _)
  have hw_smul : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)), w (c • x) = |c| * w x := by
    intro c x
    simp only [w, PiLp.smul_apply, smul_eq_mul, abs_mul, mul_min_of_nonneg _ _ (abs_nonneg c)]
  have hI4_smul : ∀ c : ℝ, c • I4 = |c| • I4 := by
    intro c
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc]
    · rw [smul_of_nonpos hc, abs_of_nonpos hc, smul_of_nonneg (neg_nonneg.mpr hc)]
      ext <;> simp [I4]
  have hF_lin : IsLinearIVF F := by
    rw [isLinearIVF_def]
    refine ⟨fun x c ↦ ?_, fun x y ↦ ?_⟩
    · have h1 : NonemptyInterval.pure (-((c • x) 0 + (c • x) 1)) =
          c • NonemptyInterval.pure (-(x 0 + x 1)) := by
        rw [NonemptyInterval.smul_pure]; congr 1
        simp only [PiLp.smul_apply, smul_eq_mul]; ring
      have h2 : w (c • x) • I4 = c • (w x • I4) := by
        rw [hw_smul, mul_comm |c| (w x), mul_smul_real, ← hI4_smul, ← mul_smul_real,
          mul_comm (w x) c, mul_smul_real]
      dsimp only [F]
      rw [h1, h2, ← smul_add_real]
    · set m := -((x 0 + y 0) + (x 1 + y 1))
      have hfst_add : (F x + F y).fst = m - 4 * (w x + w y) := by
        change (-(x 0 + x 1) + (w x • I4).fst) + (-(y 0 + y 1) + (w y • I4).fst) = _
        rw [smul_of_nonneg (hw_nonneg x), smul_of_nonneg (hw_nonneg y)]
        dsimp [I4, m]; ring
      have hsnd_add : (F x + F y).snd = m + 4 * (w x + w y) := by
        change (-(x 0 + x 1) + (w x • I4).snd) + (-(y 0 + y 1) + (w y • I4).snd) = _
        rw [smul_of_nonneg (hw_nonneg x), smul_of_nonneg (hw_nonneg y)]
        dsimp [I4, m]; ring
      have hfst_xy : (F (x + y)).fst = m - 4 * w (x + y) := by
        change -((x + y) 0 + (x + y) 1) + (w (x + y) • I4).fst = _
        rw [smul_of_nonneg (hw_nonneg (x + y)), PiLp.add_apply, PiLp.add_apply]
        dsimp [I4, m]; ring
      have hsnd_xy : (F (x + y)).snd = m + 4 * w (x + y) := by
        change -((x + y) 0 + (x + y) 1) + (w (x + y) • I4).snd = _
        rw [smul_of_nonneg (hw_nonneg (x + y)), PiLp.add_apply, PiLp.add_apply]
        dsimp [I4, m]; ring
      rcases lt_trichotomy (w x + w y) (w (x + y)) with hlt | heq | hgt
      · right; rw [intervalsIncomparable_iff_endpoints]; exact .inr ⟨by linarith, by linarith⟩
      · left; ext <;> linarith
      · right; rw [intervalsIncomparable_iff_endpoints]; exact .inl ⟨by linarith, by linarith⟩
  have hF_cont : Continuous F := by
    have hcw : Continuous w :=
      ((EuclideanSpace.proj 0).continuous.abs).min ((EuclideanSpace.proj 1).continuous.abs)
    have hcp : Continuous
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ NonemptyInterval.pure (-(x 0 + x 1))) :=
      NonemptyInterval.continuous_pure.comp
        (((EuclideanSpace.proj 0).continuous.add (EuclideanSpace.proj 1).continuous).neg)
    exact NonemptyInterval.continuous_add.comp
      (hcp.prodMk (NonemptyInterval.continuous_smul.comp (hcw.prodMk continuous_const)))
  have hG_deriv : ∀ i : Fin 2, HasGHHadamardDerivAt (G i) (G i) 0 := by
    intro i; fin_cases i
    · exact hasGHHadamardDerivAt_zero_of_isLinearIVF
        (isLinearIVF_pure_linearMap
          ((EuclideanSpace.proj 0).toLinearMap - (2 : ℝ) • (EuclideanSpace.proj 1).toLinearMap))
        (NonemptyInterval.continuous_pure.comp
          ((EuclideanSpace.proj 0).continuous.sub
            (continuous_const.mul (EuclideanSpace.proj 1).continuous)))
    · exact hasGHHadamardDerivAt_zero_of_isLinearIVF
        (isLinearIVF_pure_linearMap
          ((EuclideanSpace.proj 1).toLinearMap - (2 : ℝ) • (EuclideanSpace.proj 0).toLinearMap))
        (NonemptyInterval.continuous_pure.comp
          ((EuclideanSpace.proj 1).continuous.sub
            (continuous_const.mul (EuclideanSpace.proj 0).continuous)))
  refine ⟨F, F, G, G, isOpen_univ, ?_, ?_,
    hasGHHadamardDerivAt_zero_of_isLinearIVF hF_lin hF_cont, hG_deriv, ?_⟩
  · rw [isEfficientOn_def]
    refine ⟨(mem_iopFeasibleSet_iff _ _ _).mpr ⟨trivial, fun i ↦ by fin_cases i <;> simp [G]⟩,
      fun x hx hlt ↦ ?_⟩
    rw [mem_iopFeasibleSet_iff] at hx
    have hx0 : x 0 - 2 * x 1 ≤ 0 := (hx.2 0).2
    have hx1 : x 1 - 2 * x 0 ≤ 0 := (hx.2 1).2
    rcases eq_or_ne x 0 with rfl | hne
    · exact compStrictLe_irrefl _ hlt
    · have hsnd : (F x).snd ≤ 0 := by
        have hs := hlt.2.1; rwa [hF_lin.map_zero] at hs
      have hsnd_eq : (F x).snd = -(x 0 + x 1) + 4 * min |x 0| |x 1| := by
        change -(x 0 + x 1) + (w x • I4).snd = _
        rw [smul_of_nonneg (hw_nonneg x)]; dsimp [w, I4]; ring
      rw [hsnd_eq] at hsnd
      by_cases hnonpos : x 0 ≤ 0 ∧ x 1 ≤ 0
      · have hne_coord : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
          by_contra hall; push Not at hall; apply hne
          ext j; fin_cases j <;> simp [hall.1, hall.2]
        have hsum_neg : x 0 + x 1 < 0 := by
          rcases hne_coord with h0 | h1
          · linarith [lt_of_le_of_ne hnonpos.1 h0, hnonpos.2]
          · linarith [hnonpos.1, lt_of_le_of_ne hnonpos.2 h1]
        linarith [le_min (abs_nonneg (x 0)) (abs_nonneg (x 1))]
      · have hpos : 0 < x 0 ∧ 0 < x 1 := by
          push Not at hnonpos
          by_cases h0 : x 0 ≤ 0
          · have h1 := hnonpos h0; exact ⟨by linarith, h1⟩
          · push Not at h0; exact ⟨h0, by linarith⟩
        rw [abs_of_pos hpos.1, abs_of_pos hpos.2] at hsnd
        rcases le_total (x 0) (x 1) with hle | hle
        · rw [min_eq_left hle] at hsnd; linarith
        · rw [min_eq_right hle] at hsnd; linarith
  · ext i; fin_cases i <;> simp [G]
  · rintro ⟨u₀, u, hu₀, hu, hne, hd⟩
    have hu0 : 0 ≤ u 0 := hu 0
    have hu1 : 0 ≤ u 1 := hu 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hd0 := (hd e₀).2
    have hd1 := (hd e₁).2
    rw [Fin.sum_univ_two] at hd0 hd1
    have hFe0 : F e₀ = NonemptyInterval.pure (-1) := by
      have hw0 : w e₀ = 0 := by simp [w, e₀, EuclideanSpace.single]
      ext <;> simp [F, hw0, e₀, EuclideanSpace.single]
    have hFe1 : F e₁ = NonemptyInterval.pure (-1) := by
      have hw1 : w e₁ = 0 := by simp [w, e₁, EuclideanSpace.single]
      ext <;> simp [F, hw1, e₁, EuclideanSpace.single]
    have hG00 : G 0 e₀ = NonemptyInterval.pure 1 := by simp [G, e₀, EuclideanSpace.single]
    have hG10 : G 1 e₀ = NonemptyInterval.pure (-2) := by simp [G, e₀, EuclideanSpace.single]
    have hG01 : G 0 e₁ = NonemptyInterval.pure (-2) := by simp [G, e₁, EuclideanSpace.single]
    have hG11 : G 1 e₁ = NonemptyInterval.pure 1 := by simp [G, e₁, EuclideanSpace.single]
    rw [hFe0, hG00, hG10, NonemptyInterval.smul_pure, NonemptyInterval.smul_pure,
      NonemptyInterval.smul_pure] at hd0
    rw [hFe1, hG01, hG11, NonemptyInterval.smul_pure, NonemptyInterval.smul_pure,
      NonemptyInterval.smul_pure] at hd1
    have ineq0 : 0 ≤ u₀ * (-1) + (u 0 * 1 + u 1 * (-2)) := hd0
    have ineq1 : 0 ≤ u₀ * (-1) + (u 0 * (-2) + u 1 * 1) := hd1
    have h0_eq : u₀ = 0 ∧ u 0 = 0 ∧ u 1 = 0 := ⟨by linarith, by linarith, by linarith⟩
    rcases hne with h | ⟨i, hi⟩
    · exact h h0_eq.1
    · fin_cases i
      · exact hi h0_eq.2.1
      · exact hi h0_eq.2.2

/-- Repaired Extended Fritz John necessary condition (active-set form): if `x₀` is a local
efficient point of a constrained IOP on an open set `X`, `DF` and active `DG i` (`i ∈
activeSetZeroMem G x₀`) have convex upper endpoints, and inactive `G i` are `gH`-continuous at
`x₀`, then there exist nonnegative multipliers `(u₀, u)` supported on `activeSetZeroMem G x₀` and
not all zero such that `0 ∈ u₀ • DF d + ∑ i, u i • DG i d` for all `d`. -/
theorem extended_fritz_john_active
    {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {X : Set E} {F DF : E → NonemptyInterval ℝ} {G DG : ι → E → NonemptyInterval ℝ} {x₀ : E}
    (hX : IsOpen X) (hEff : IsLocalEfficientOn F (iopFeasibleSet X G) x₀)
    (hDF : HasGHHadamardDerivAt F DF x₀)
    (hDiff : ∀ i ∈ activeSetZeroMem G x₀, HasGHHadamardDerivAt (G i) (DG i) x₀)
    (hCont : ∀ i ∉ activeSetZeroMem G x₀, IsGHContinuousAt (G i) x₀)
    (hConvF : ConvexOn ℝ univ (fun d ↦ (DF d).snd))
    (hConvG : ∀ i ∈ activeSetZeroMem G x₀, ConvexOn ℝ univ (fun d ↦ (DG i d).snd)) :
    ∃ (u₀ : ℝ) (u : ι → ℝ),
      0 ≤ u₀ ∧ (∀ i, 0 ≤ u i) ∧ (∀ i ∉ activeSetZeroMem G x₀, u i = 0) ∧
      (u₀ ≠ 0 ∨ ∃ i ∈ activeSetZeroMem G x₀, u i ≠ 0) ∧
      ∀ d : E, (0 : ℝ) ∈ u₀ • DF d + ∑ i, u i • DG i d := by
  classical
  let Act := activeSetZeroMem G x₀
  have hEmpty := strictDescentCone_inter_activeConstraintCone_eq_empty hX hEff hDF hDiff hCont
  have hNo : ¬ ∃ d : E, (DF d).snd < 0 ∧ ∀ j : Act, (DG j.1 d).snd < 0 := by
    rintro ⟨d, hdF, hdG⟩
    refine eq_empty_iff_forall_notMem.mp hEmpty d ⟨?_, fun i hi ↦ ?_⟩
    · rw [mem_strictDescentCone_iff]; exact compLt_zero_iff.mpr hdF
    · exact compLt_zero_iff.mpr (hdG ⟨i, hi⟩)
  obtain ⟨u₀, uSub, hu₀, huSub, hneSub, hGordan⟩ :=
    convex_gordan_alternative hConvF (fun j : Act ↦ hConvG j.1 j.2) hNo
  let u : ι → ℝ := fun i ↦ if hi : i ∈ Act then uSub ⟨i, hi⟩ else 0
  have hu_nonneg : ∀ i, 0 ≤ u i := fun i ↦ by
    dsimp [u]; split_ifs with hi
    · exact huSub ⟨i, hi⟩
    · exact le_rfl
  have hu_zero : ∀ i ∉ Act, u i = 0 := fun i hi ↦ by
    dsimp [u]; rw [dite_eq_right_iff]; exact fun h ↦ absurd h hi
  have hne : u₀ ≠ 0 ∨ ∃ i ∈ Act, u i ≠ 0 := by
    rcases hneSub with h | ⟨⟨i, hi⟩, hiu⟩
    · exact .inl h
    · exact .inr ⟨i, hi, by simpa [u, hi] using hiu⟩
  refine ⟨u₀, u, hu₀, hu_nonneg, hu_zero, hne, ?_⟩
  let M : E → NonemptyInterval ℝ := fun d ↦ u₀ • DF d + ∑ i : ι, u i • DG i d
  have hM_odd : ∀ d : E, M (-d) = -M d := by
    intro d
    dsimp [M]
    rw [((hasGHHadamardDerivAt_def _ _ _).mp hDF).1.map_neg d, NonemptyInterval.smul_neg]
    have hsum : (∑ i : ι, u i • DG i (-d)) = -(∑ i : ι, u i • DG i d) := by
      rw [neg_sum_nonemptyInterval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ Act
      · rw [((hasGHHadamardDerivAt_def _ _ _).mp (hDiff i hi)).1.map_neg d,
          NonemptyInterval.smul_neg]
      · rw [hu_zero i hi, NonemptyInterval.zero_smul, NonemptyInterval.zero_smul, neg_zero]
    rw [hsum]; ext <;> simp [add_comm]
  refine (zero_mem_forall_iff_snd_nonneg hM_odd).mpr fun d ↦ ?_
  have hM_snd : (M d).snd = u₀ * (DF d).snd + ∑ j : Act, uSub j * (DG j.1 d).snd := by
    change (u₀ • DF d).snd + (∑ i : ι, u i • DG i d).snd = _
    rw [snd_smul_of_nonneg hu₀, snd_sum_nonemptyInterval]
    congr 1
    calc ∑ i : ι, (u i • DG i d).snd
        = ∑ i : ι, u i * (DG i d).snd :=
          Finset.sum_congr rfl fun i _ ↦ snd_smul_of_nonneg (hu_nonneg i) (DG i d)
      _ = ∑ i ∈ Act.toFinset, u i * (DG i d).snd := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          rw [hu_zero i (by simpa [Act] using hi), zero_mul]
      _ = ∑ j : Act, uSub j * (DG j.1 d).snd := by
          symm
          exact Finset.sum_bij (fun (j : Act) _ ↦ j.1)
            (fun j _ ↦ mem_toFinset.mpr j.2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun i hi ↦ ⟨⟨i, mem_toFinset.mp hi⟩, Finset.mem_univ _, rfl⟩)
            (fun j _ ↦ by simp [u, j.2])
  rw [hM_snd]
  exact hGordan d

/-- Repaired Extended Fritz John necessary condition (full constraint sum): yields nonnegative
multipliers `(u₀, u) ≠ 0` satisfying `0 ∈ u₀ • DF d + ∑ i, u i • DG i d`, `0 ∈ u i • G i x₀`, and
`u i * (G i x₀).snd = 0` for all `i`. -/
theorem extended_fritz_john_full
    {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {X : Set E} {F DF : E → NonemptyInterval ℝ} {G DG : ι → E → NonemptyInterval ℝ} {x₀ : E}
    (hX : IsOpen X) (hEff : IsLocalEfficientOn F (iopFeasibleSet X G) x₀)
    (hDF : HasGHHadamardDerivAt F DF x₀)
    (hDG : ∀ i, HasGHHadamardDerivAt (G i) (DG i) x₀)
    (hCont : ∀ i ∉ activeSetZeroMem G x₀, IsGHContinuousAt (G i) x₀)
    (hConvF : ConvexOn ℝ univ (fun d ↦ (DF d).snd))
    (hConvG : ∀ i ∈ activeSetZeroMem G x₀, ConvexOn ℝ univ (fun d ↦ (DG i d).snd)) :
    ∃ (u₀ : ℝ) (u : ι → ℝ),
      0 ≤ u₀ ∧ (∀ i, 0 ≤ u i) ∧ (u₀ ≠ 0 ∨ ∃ i, u i ≠ 0) ∧
      (∀ i, (0 : ℝ) ∈ u i • G i x₀) ∧ (∀ i, u i * (G i x₀).snd = 0) ∧
      ∀ d : E, (0 : ℝ) ∈ u₀ • DF d + ∑ i, u i • DG i d := by
  have hx₀ := (mem_iopFeasibleSet_iff _ _ _).mp ((isLocalEfficientOn_def _ _ _).mp hEff).1
  obtain ⟨u₀, u, hu₀, hu, hu_zero, hne, hStat⟩ :=
    extended_fritz_john_active hX hEff hDF (fun i _ ↦ hDG i) hCont hConvF hConvG
  have hcomp := complementarity_of_zero_outside hx₀.2 hu_zero
  refine ⟨u₀, u, hu₀, hu, ?_, hcomp.1, hcomp.2.1, hStat⟩
  rcases hne with h | ⟨i, _, hi⟩
  · exact .inl h
  · exact .inr ⟨i, hi⟩

/-- When every constraint outside `activeSetEq G x₀` satisfies `compLt (G i x₀) 0`, Extended Fritz
John yields exact interval complementarity `u i • G i x₀ = 0` for all `i`. -/
theorem extended_fritz_john_full_activeSetEq
    {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {X : Set E} {F DF : E → NonemptyInterval ℝ} {G DG : ι → E → NonemptyInterval ℝ} {x₀ : E}
    (hX : IsOpen X) (hEff : IsLocalEfficientOn F (iopFeasibleSet X G) x₀)
    (hStrict : ∀ i ∉ activeSetEq G x₀, compLt (G i x₀) 0)
    (hDF : HasGHHadamardDerivAt F DF x₀)
    (hDG : ∀ i, HasGHHadamardDerivAt (G i) (DG i) x₀)
    (hCont : ∀ i ∉ activeSetEq G x₀, IsGHContinuousAt (G i) x₀)
    (hConvF : ConvexOn ℝ univ (fun d ↦ (DF d).snd))
    (hConvG : ∀ i ∈ activeSetEq G x₀, ConvexOn ℝ univ (fun d ↦ (DG i d).snd)) :
    ∃ (u₀ : ℝ) (u : ι → ℝ),
      0 ≤ u₀ ∧ (∀ i, 0 ≤ u i) ∧ (u₀ ≠ 0 ∨ ∃ i, u i ≠ 0) ∧
      (∀ i, u i • G i x₀ = 0) ∧
      ∀ d : E, (0 : ℝ) ∈ u₀ • DF d + ∑ i, u i • DG i d := by
  have hx₀ := (mem_iopFeasibleSet_iff _ _ _).mp ((isLocalEfficientOn_def _ _ _).mp hEff).1
  have hEq := activeSetZeroMem_eq_activeSetEq_of_compLt hStrict
  obtain ⟨u₀, u, hu₀, hu, hu_zero, hne, hStat⟩ :=
    extended_fritz_john_active hX hEff hDF (fun i _ ↦ hDG i) (hEq.symm ▸ hCont)
      hConvF (hEq.symm ▸ hConvG)
  have hcomp := complementarity_of_zero_outside hx₀.2 hu_zero
  refine ⟨u₀, u, hu₀, hu, ?_, hcomp.2.2 hStrict, hStat⟩
  rcases hne with h | ⟨i, _, hi⟩
  · exact .inl h
  · exact .inr ⟨i, hi⟩

/-! ### Extended Karush-Kuhn-Tucker necessary optimality conditions -/

/-- Counterexample to keeping `u₀` in front of `DF d` after dividing Fritz John constraint
multipliers by `u₀`: for `DF d = pure (2 * d)`, `DG₀ d = pure (-d)`, `u₀ = 2`, and `u'₀ = 4`,
`0 ∈ u₀ • DF 1 + u'₀ • DG₀ 1` and `0 ∈ DF 1 + (u'₀ / u₀) • DG₀ 1`, whereas
`0 ∉ u₀ • DF 1 + (u'₀ / u₀) • DG₀ 1`. -/
theorem erratum_thm_theorem17_u0_typo :
    ∃ (DF DG₀ : ℝ → NonemptyInterval ℝ) (u₀ u'₀ : ℝ),
      0 < u₀ ∧ 0 ≤ u'₀ ∧
      (∀ d : ℝ, (0 : ℝ) ∈ u₀ • DF d + u'₀ • DG₀ d) ∧
      (∀ d : ℝ, (0 : ℝ) ∈ DF d + (u'₀ / u₀) • DG₀ d) ∧
      ¬ ∀ d : ℝ, (0 : ℝ) ∈ u₀ • DF d + (u'₀ / u₀) • DG₀ d := by
  refine ⟨fun d ↦ NonemptyInterval.pure (2 * d), fun d ↦ NonemptyInterval.pure (-d),
    2, 4, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro d
    have h : (2 : ℝ) • NonemptyInterval.pure (2 * d) +
        (4 : ℝ) • NonemptyInterval.pure (-d) = 0 := by ext <;> simp <;> ring
    rw [h]; exact ⟨le_rfl, le_rfl⟩
  · intro d
    have h : NonemptyInterval.pure (2 * d) + ((4 : ℝ) / 2) • NonemptyInterval.pure (-d) = 0 := by
      ext <;> simp <;> ring
    rw [h]; exact ⟨le_rfl, le_rfl⟩
  · intro h
    have h1 := (h 1).1
    simp only [mul_one, NonemptyInterval.smul_pure, fst_add] at h1
    norm_num at h1

/-- Extended Karush-Kuhn-Tucker necessary condition (active-set form) under linear independence of
`{DG i d₀ : i ∈ activeSetZeroMem G x₀}` at some direction `d₀ : E`. -/
theorem extended_kkt_necessary_active_of_linearIndependent
    {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {X : Set E} {F DF : E → NonemptyInterval ℝ} {G DG : ι → E → NonemptyInterval ℝ} {x₀ : E}
    (hX : IsOpen X) (hEff : IsLocalEfficientOn F (iopFeasibleSet X G) x₀)
    (hDF : HasGHHadamardDerivAt F DF x₀)
    (hDiff : ∀ i ∈ activeSetZeroMem G x₀, HasGHHadamardDerivAt (G i) (DG i) x₀)
    (hCont : ∀ i ∉ activeSetZeroMem G x₀, IsGHContinuousAt (G i) x₀)
    (hConvF : ConvexOn ℝ univ (fun d ↦ (DF d).snd))
    (hConvG : ∀ i ∈ activeSetZeroMem G x₀, ConvexOn ℝ univ (fun d ↦ (DG i d).snd))
    (hLI : ∃ d₀ : E, IntervalsLinearIndependent
      (fun j : activeSetZeroMem G x₀ ↦ DG j.1 d₀)) :
    ∃ u : ι → ℝ,
      (∀ i, 0 ≤ u i) ∧ (∀ i ∉ activeSetZeroMem G x₀, u i = 0) ∧
      ∀ d : E, (0 : ℝ) ∈ DF d + ∑ i, u i • DG i d := by
  classical
  obtain ⟨u₀, u', hu₀, hu', hu'_zero, hne, hFJ⟩ :=
    extended_fritz_john_active hX hEff hDF hDiff hCont hConvF hConvG
  obtain ⟨d₀, hd₀⟩ := hLI
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rcases hne with h | ⟨i, hi, hiu⟩
    · exact h h0
    · have hmem := hFJ d₀
      rw [h0, NonemptyInterval.zero_smul, zero_add] at hmem
      let s : Finset ι := Finset.univ.filter (· ∈ activeSetZeroMem G x₀)
      have hsub1 : (∑ j : activeSetZeroMem G x₀, u' j.1 • DG j.1 d₀) =
          ∑ k ∈ s, u' k • DG k d₀ :=
        Finset.sum_bij (fun (j : activeSetZeroMem G x₀) _ ↦ j.1)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have hsub2 : ∑ k ∈ s, u' k • DG k d₀ = ∑ k : ι, u' k • DG k d₀ :=
        Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
          rw [hu'_zero k (fun hkA ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkA⟩)),
            NonemptyInterval.zero_smul]
      rw [← hsub2, ← hsub1] at hmem
      have hall := ((intervalsLinearIndependent_fintype_iff _).mp hd₀ (fun j ↦ u' j.1)).mp hmem
      exact hiu (hall ⟨i, hi⟩)
  have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀ hu₀_ne.symm
  refine ⟨fun i ↦ u' i / u₀, fun i ↦ div_nonneg (hu' i) hu₀_pos.le,
    fun i hi ↦ by dsimp; rw [hu'_zero i hi, zero_div], fun d ↦ ?_⟩
  have hscaled := smul_mem_smul (c := u₀⁻¹) (hFJ d)
  rw [mul_zero, smul_add_real, ← mul_smul_real, inv_mul_cancel₀ hu₀_ne, one_smul, smul_sum]
    at hscaled
  convert hscaled using 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_smul_real, inv_mul_eq_div]

/-- Extended Karush-Kuhn-Tucker necessary condition (full constraint sum) under linear independence
of the active constraint derivatives at some direction `d₀`. -/
theorem extended_kkt_necessary_of_linearIndependent
    {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {X : Set E} {F DF : E → NonemptyInterval ℝ} {G DG : ι → E → NonemptyInterval ℝ} {x₀ : E}
    (hX : IsOpen X) (hEff : IsLocalEfficientOn F (iopFeasibleSet X G) x₀)
    (hDF : HasGHHadamardDerivAt F DF x₀)
    (hDG : ∀ i, HasGHHadamardDerivAt (G i) (DG i) x₀)
    (hCont : ∀ i ∉ activeSetZeroMem G x₀, IsGHContinuousAt (G i) x₀)
    (hConvF : ConvexOn ℝ univ (fun d ↦ (DF d).snd))
    (hConvG : ∀ i ∈ activeSetZeroMem G x₀, ConvexOn ℝ univ (fun d ↦ (DG i d).snd))
    (hLI : ∃ d₀ : E, IntervalsLinearIndependent
      (fun j : activeSetZeroMem G x₀ ↦ DG j.1 d₀)) :
    ∃ u : ι → ℝ,
      (∀ i, 0 ≤ u i) ∧ (∀ i, (0 : ℝ) ∈ u i • G i x₀) ∧ (∀ i, u i * (G i x₀).snd = 0) ∧
      ((∀ i ∉ activeSetEq G x₀, compLt (G i x₀) 0) → ∀ i, u i • G i x₀ = 0) ∧
      ∀ d : E, (0 : ℝ) ∈ DF d + ∑ i, u i • DG i d := by
  have hx₀ := (mem_iopFeasibleSet_iff _ _ _).mp ((isLocalEfficientOn_def _ _ _).mp hEff).1
  obtain ⟨u, hu, hu_zero, hStat⟩ :=
    extended_kkt_necessary_active_of_linearIndependent hX hEff hDF (fun i _ ↦ hDG i) hCont
      hConvF hConvG hLI
  have hcomp := complementarity_of_zero_outside hx₀.2 hu_zero
  exact ⟨u, hu, hcomp.1, hcomp.2.1, hcomp.2.2, hStat⟩

/-- Extended Karush-Kuhn-Tucker necessary condition under the directional Slater constraint
qualification `∃ d₀, ∀ i ∈ activeSetZeroMem G x₀, compLt (DG i d₀) 0`. -/
theorem extended_kkt_necessary_of_slater
    {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {X : Set E} {F DF : E → NonemptyInterval ℝ} {G DG : ι → E → NonemptyInterval ℝ} {x₀ : E}
    (hX : IsOpen X) (hEff : IsLocalEfficientOn F (iopFeasibleSet X G) x₀)
    (hDF : HasGHHadamardDerivAt F DF x₀)
    (hDG : ∀ i, HasGHHadamardDerivAt (G i) (DG i) x₀)
    (hCont : ∀ i ∉ activeSetZeroMem G x₀, IsGHContinuousAt (G i) x₀)
    (hConvF : ConvexOn ℝ univ (fun d ↦ (DF d).snd))
    (hConvG : ∀ i ∈ activeSetZeroMem G x₀, ConvexOn ℝ univ (fun d ↦ (DG i d).snd))
    (hSlater : ∃ d₀ : E, ∀ i ∈ activeSetZeroMem G x₀, compLt (DG i d₀) 0) :
    ∃ u : ι → ℝ,
      (∀ i, 0 ≤ u i) ∧ (∀ i, (0 : ℝ) ∈ u i • G i x₀) ∧ (∀ i, u i * (G i x₀).snd = 0) ∧
      ((∀ i ∉ activeSetEq G x₀, compLt (G i x₀) 0) → ∀ i, u i • G i x₀ = 0) ∧
      ∀ d : E, (0 : ℝ) ∈ DF d + ∑ i, u i • DG i d := by
  have hx₀ := (mem_iopFeasibleSet_iff _ _ _).mp ((isLocalEfficientOn_def _ _ _).mp hEff).1
  obtain ⟨u₀, u', hu₀, hu', hu'_zero, hne, hFJ⟩ :=
    extended_fritz_john_active hX hEff hDF (fun i _ ↦ hDG i) hCont hConvF hConvG
  obtain ⟨d₀, hd₀⟩ := hSlater
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rcases hne with h | ⟨i, hi, hiu⟩
    · exact h h0
    · have hmem := (hFJ d₀).2
      rw [h0, NonemptyInterval.zero_smul, zero_add, snd_sum_nonemptyInterval] at hmem
      have hterm_nonpos : ∀ j : ι, (u' j • DG j d₀).snd ≤ 0 := by
        intro j
        by_cases hj : j ∈ activeSetZeroMem G x₀
        · rw [snd_smul_of_nonneg (hu' j)]
          exact mul_nonpos_of_nonneg_of_nonpos (hu' j) (compLt_zero_iff.mp (hd₀ j hj)).le
        · rw [hu'_zero j hj, NonemptyInterval.zero_smul]; exact le_rfl
      have hi_neg : (u' i • DG i d₀).snd < 0 := by
        rw [snd_smul_of_nonneg (hu' i)]
        exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (hu' i) (Ne.symm hiu))
          (compLt_zero_iff.mp (hd₀ i hi))
      have hsum_le : ∑ j : ι, (u' j • DG j d₀).snd ≤ (u' i • DG i d₀).snd := by
        classical
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ.erase i) ↦ hterm_nonpos j]
      linarith
  have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀ hu₀_ne.symm
  let u : ι → ℝ := fun i ↦ u' i / u₀
  have hu_nonneg : ∀ i, 0 ≤ u i := fun i ↦ div_nonneg (hu' i) hu₀_pos.le
  have hu_zero : ∀ i ∉ activeSetZeroMem G x₀, u i = 0 :=
    fun i hi ↦ by dsimp [u]; rw [hu'_zero i hi, zero_div]
  have hcomp := complementarity_of_zero_outside hx₀.2 hu_zero
  refine ⟨u, hu_nonneg, hcomp.1, hcomp.2.1, hcomp.2.2, fun d ↦ ?_⟩
  have hscaled := smul_mem_smul (c := u₀⁻¹) (hFJ d)
  rw [mul_zero, smul_add_real, ← mul_smul_real, inv_mul_cancel₀ hu₀_ne, one_smul, smul_sum]
    at hscaled
  convert hscaled using 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [u]; rw [← mul_smul_real, inv_mul_eq_div]

/-- Non-vacuous constrained interval optimization witness simultaneously satisfying all hypotheses
of both `extended_kkt_necessary_of_linearIndependent` and `extended_kkt_necessary_of_slater` with
non-degenerate interval objective `F(x) = x₀ • [1, 2]` and active constraint `G₀(x) = (-x₀) •
[1, 2]`. -/
theorem exists_constrained_iop_kkt_witness :
    ∃ (F DF : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ)
      (G DG : Fin 1 → EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ)
      (d₀ : EuclideanSpace ℝ (Fin 1)),
      ¬ IsDegenerateIVFOn F univ ∧
      IsEfficientOn F (iopFeasibleSet univ G) 0 ∧
      (activeSetZeroMem G 0).Nonempty ∧
      HasGHHadamardDerivAt F DF 0 ∧
      (∀ i, HasGHHadamardDerivAt (G i) (DG i) 0) ∧
      IntervalsLinearIndependent (fun j : activeSetZeroMem G 0 ↦ DG j.1 d₀) ∧
      (∀ i ∈ activeSetZeroMem G 0, compLt (DG i d₀) 0) ∧
      ∃ u : Fin 1 → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, u i • G i 0 = 0) ∧
        ∀ d, (0 : ℝ) ∈ DF d + ∑ i, u i • DG i d := by
  classical
  let C : NonemptyInterval ℝ := ⟨(1, 2), by norm_num⟩
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ (x 0) • C
  let G : Fin 1 → EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun _ x ↦ (-(x 0)) • C
  let d₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hF_deriv : HasGHHadamardDerivAt F F 0 :=
    hasGHHadamardDerivAt_zero_of_isLinearIVF
      (isLinearIVF_linearMap_smul (EuclideanSpace.proj (0 : Fin 1)).toLinearMap C)
      (NonemptyInterval.continuous_smul.comp
        ((EuclideanSpace.proj 0).continuous.prodMk continuous_const))
  have hG_deriv : ∀ i : Fin 1, HasGHHadamardDerivAt (G i) (G i) 0 := fun _ ↦
    hasGHHadamardDerivAt_zero_of_isLinearIVF
      (isLinearIVF_linearMap_smul (-(EuclideanSpace.proj (0 : Fin 1)).toLinearMap) C)
      (NonemptyInterval.continuous_smul.comp
        ((EuclideanSpace.proj 0).continuous.neg.prodMk continuous_const))
  have hEff : IsEfficientOn F (iopFeasibleSet univ G) 0 := by
    rw [isEfficientOn_def]
    refine ⟨(mem_iopFeasibleSet_iff _ _ _).mpr ⟨trivial, fun _ ↦ by simp [G]⟩, fun x hx hlt ↦ ?_⟩
    rw [mem_iopFeasibleSet_iff] at hx
    have hx_nonneg : 0 ≤ x 0 := by
      by_contra hneg; push Not at hneg
      have hpos : 0 < -(x 0) := by linarith
      have hs := (hx.2 0).2
      simp only [G, smul_of_nonneg hpos.le, C, toProd_zero, Prod.snd_zero] at hs
      linarith
    have hsnd := hlt.2.1
    simp only [F, PiLp.zero_apply, NonemptyInterval.zero_smul, smul_of_nonneg hx_nonneg, C,
      toProd_zero, Prod.snd_zero] at hsnd
    have hx0 : x 0 = 0 := by linarith
    exact hlt.2.2 (by simp [F, hx0])
  have hAct0 : (0 : Fin 1) ∈ activeSetZeroMem G 0 := by
    rw [mem_activeSetZeroMem_iff]
    change (0 : ℝ) ∈ (-(0 : ℝ)) • C
    rw [neg_zero, NonemptyInterval.zero_smul]; exact ⟨le_rfl, le_rfl⟩
  have hGd0 : G 0 d₀ = ⟨(-2, -1), by norm_num⟩ := by
    have hd0_val : -(d₀ 0) = -1 := by simp [d₀, EuclideanSpace.single]
    change (-(d₀ 0)) • C = _
    rw [hd0_val, smul_of_nonpos (by norm_num)]; ext <;> simp [C]
  have hLI : IntervalsLinearIndependent (fun j : activeSetZeroMem G 0 ↦ G j.1 d₀) := by
    rw [intervalsLinearIndependent_fintype_iff]
    intro c
    constructor
    · intro hmem j
      have hj : j = ⟨0, hAct0⟩ := Subtype.ext (Subsingleton.elim j.1 0)
      subst hj
      have hsum : (∑ k : activeSetZeroMem G 0, c k • G k.1 d₀) =
          c ⟨0, hAct0⟩ • ⟨(-2, -1), by norm_num⟩ := by
        rw [Finset.sum_eq_single ⟨0, hAct0⟩]
        · rw [hGd0]
        · intro b _ hb; exact absurd (Subtype.ext (Subsingleton.elim b.1 0)) hb
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at hmem
      rcases lt_trichotomy (c ⟨0, hAct0⟩) 0 with hneg | heq | hpos
      · rw [smul_of_nonpos hneg.le] at hmem; linarith [hmem.1]
      · exact heq
      · rw [smul_of_nonneg hpos.le] at hmem; linarith [hmem.2]
    · intro hc
      have hsum0 : (∑ k : activeSetZeroMem G 0, c k • G k.1 d₀) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hc k, NonemptyInterval.zero_smul]
      rw [hsum0]; exact ⟨le_rfl, le_rfl⟩
  have hSlater : ∀ i ∈ activeSetZeroMem G 0, compLt (G i d₀) 0 := by
    intro i _; fin_cases i; rw [hGd0, compLt_zero_iff]; norm_num
  have hConvF : ConvexOn ℝ univ (fun d ↦ (F d).snd) := by
    simpa [F] using convexOn_snd_sum_linearMap_smul ({()} : Finset Unit)
      (fun _ ↦ (EuclideanSpace.proj (0 : Fin 1)).toLinearMap) (fun _ ↦ C)
  have hConvG : ∀ i ∈ activeSetZeroMem G 0, ConvexOn ℝ univ (fun d ↦ (G i d).snd) := by
    intro _ _
    simpa [G] using convexOn_snd_sum_linearMap_smul ({()} : Finset Unit)
      (fun _ ↦ -(EuclideanSpace.proj (0 : Fin 1)).toLinearMap) (fun _ ↦ C)
  have hCont : ∀ i ∉ activeSetZeroMem G 0, IsGHContinuousAt (G i) 0 := by
    intro i hi; fin_cases i; exact absurd hAct0 hi
  obtain ⟨u, hu, _, _, hu_eq, hKKT⟩ :=
    extended_kkt_necessary_of_linearIndependent isOpen_univ hEff.isLocalEfficientOn hF_deriv
      hG_deriv hCont hConvF hConvG ⟨d₀, hLI⟩
  refine ⟨F, F, G, G, d₀, ?_, hEff, ⟨0, hAct0⟩, hF_deriv, hG_deriv, hLI, hSlater,
    u, hu, hu_eq fun i hi ↦ ?_, hKKT⟩
  · rw [isDegenerateIVFOn_iff]; intro hdeg
    have h1 := hdeg d₀ trivial
    have hFd0 : F d₀ = C := by
      have hd0_val : d₀ 0 = 1 := by simp [d₀, EuclideanSpace.single]
      change (d₀ 0) • C = C; rw [hd0_val, one_smul]
    rw [hFd0] at h1; simp [C] at h1
  · fin_cases i; rw [mem_activeSetEq_iff] at hi; exact absurd (by simp [G]) hi

/-! ### Convex subgradient inequality and Extended KKT sufficient condition -/

/-- Subgradient inequality for convex interval-valued functions: if `F` is convex on `S`,
`x₀, v ∈ S`, and `F` has `gH`-directional derivative `L` at `x₀` in direction `v - x₀`, then
`compLe L (markovSub (F v) (F x₀))`. -/
theorem compLe_markovSub_of_isConvexIVFOn
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → NonemptyInterval ℝ} {S : Set E} {L : NonemptyInterval ℝ} {x₀ v : E}
    (hConv : IsConvexIVFOn F S) (hx₀ : x₀ ∈ S) (hv : v ∈ S)
    (hDeriv : HasGHDirDerivAt F L x₀ (v - x₀)) :
    compLe L (markovSub (F v) (F x₀)) := by
  rw [isConvexIVFOn_def] at hConv
  rw [hasGHDirDerivAt_def] at hDeriv
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine compLe_of_tendsto hDeriv tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have ht0 : 0 ≤ t := ht.1.le
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hcomb : x₀ + t • (v - x₀) = t • v + (1 - t) • x₀ := by
    rw [smul_sub, sub_smul, one_smul]; abel
  have hc : compLe (F (x₀ + t • (v - x₀))) (t • F v + (1 - t) • F x₀) := by
    rw [hcomb]; exact hConv.2 hv hx₀ ht0 h1t0 (add_sub_cancel t 1)
  have hsub := markovSub_compLe_markovSub_right (F x₀) hc
  have hsplit : F x₀ = t • F x₀ + (1 - t) • F x₀ := by
    have h1 := add_smul_of_mul_nonneg (mul_nonneg ht0 h1t0) (F x₀)
    rwa [add_sub_cancel, one_smul] at h1
  have hrhs : markovSub (t • F v + (1 - t) • F x₀) (F x₀) = t • markovSub (F v) (F x₀) := by
    calc markovSub (t • F v + (1 - t) • F x₀) (F x₀)
        = markovSub (t • F v + (1 - t) • F x₀) (t • F x₀ + (1 - t) • F x₀) := by
            conv_lhs => arg 2; rw [hsplit]
      _ = markovSub (t • F v) (t • F x₀) := add_markovSub_add _ _ _
      _ = t • markovSub (F v) (F x₀) := (smul_markovSub t (F v) (F x₀)).symm
  rw [hrhs] at hsub
  have hinv := compLe_smul_of_nonneg (inv_nonneg.mpr ht0) hsub
  have hcancel : t⁻¹ • (t • markovSub (F v) (F x₀)) = markovSub (F v) (F x₀) := by
    rw [← mul_smul_real, inv_mul_cancel₀ ht.1.ne', one_smul]
  rwa [hcancel] at hinv

/-- Counterexample showing that in the Extended KKT sufficient condition, testing
`¬ compStrictLe (DF v + ∑ i, u i • DG i v) 0` for `v ∈ S` (instead of `v - x₀`) fails to ensure
efficiency: on `S = [1, 2] ⊆ ℝ` with `F(x) = pure x`, `G = 0`, `x₀ = 2`, and `u = 0`, `DF v =
pure v` is strictly positive for all `v ∈ [1, 2]`, yet `x₀ = 2` is dominated by `1 ∈ [1, 2]`. -/
theorem erratum_thm_kkts_direction_domain :
    ∃ (S : Set ℝ) (F DF : ℝ → NonemptyInterval ℝ) (G DG : Fin 1 → ℝ → NonemptyInterval ℝ)
      (x₀ : ℝ) (u : Fin 1 → ℝ),
      S.Nonempty ∧ IsConvexIVFOn F S ∧ (∀ i, IsConvexIVFOn (G i) S) ∧
      x₀ ∈ iopFeasibleSet S G ∧ HasGHHadamardDerivAt F DF x₀ ∧
      (∀ i, HasGHHadamardDerivAt (G i) (DG i) x₀) ∧
      (∀ i, 0 ≤ u i) ∧ (∀ i, u i • G i x₀ = 0) ∧
      (∀ v ∈ S, ¬ compStrictLe (DF v + ∑ i, u i • DG i v) 0) ∧
      ¬ IsEfficientOn F (iopFeasibleSet S G) x₀ := by
  refine ⟨Icc 1 2, NonemptyInterval.pure, NonemptyInterval.pure, fun _ _ ↦ 0, fun _ _ ↦ 0,
    2, 0, ⟨1, by norm_num⟩, ?_, fun _ ↦ ?_,
    (mem_iopFeasibleSet_iff _ _ _).mpr ⟨by norm_num, fun _ ↦ compLe_refl 0⟩, ?_, fun _ ↦ ?_,
    fun _ ↦ le_rfl, fun _ ↦ by simp, ?_, ?_⟩
  · rw [isConvexIVFOn_iff_endpoints]
    exact ⟨convexOn_id (convex_Icc 1 2), convexOn_id (convex_Icc 1 2)⟩
  · rw [isConvexIVFOn_iff_endpoints]
    exact ⟨convexOn_const 0 (convex_Icc 1 2), convexOn_const 0 (convex_Icc 1 2)⟩
  · rw [hasGHHadamardDerivAt_def]
    refine ⟨isLinearIVF_pure_linearMap LinearMap.id, fun v ↦ ?_⟩
    rw [hasGHHadamardLimAt_def]
    have ht : Tendsto (fun p : ℝ × ℝ ↦ NonemptyInterval.pure p.2)
        (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 (NonemptyInterval.pure v)) :=
      ((NonemptyInterval.continuous_pure.comp _root_.continuous_snd).tendsto (0, v)).mono_left
        (by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl)
    refine ht.congr' ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
    simp only [smul_eq_mul, markovSub_pure, NonemptyInterval.smul_pure]
    congr 1; field_simp [hp.1.ne']; ring
  · rw [hasGHHadamardDerivAt_def]
    refine ⟨(isLinearIVF_def _).mpr
      ⟨fun _ _ ↦ (NonemptyInterval.smul_zero _).symm, fun _ _ ↦ .inl (add_zero 0)⟩, fun v ↦ ?_⟩
    rw [hasGHHadamardLimAt_def]
    have hc : Tendsto (fun _ : ℝ × ℝ ↦ (0 : NonemptyInterval ℝ)) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 0) :=
      tendsto_const_nhds
    exact hc.congr fun _ ↦ by simp
  · intro v hv
    simp only [Pi.zero_apply, NonemptyInterval.zero_smul, Finset.sum_const_zero, add_zero]
    have h0 : (0 : NonemptyInterval ℝ) = NonemptyInterval.pure 0 := rfl
    rw [h0, compStrictLe_pure_iff]; linarith [hv.1]
  · rw [isEfficientOn_def]
    rintro ⟨_, heff⟩
    exact heff 1 ((mem_iopFeasibleSet_iff _ _ _).mpr ⟨by norm_num, fun _ ↦ compLe_refl 0⟩)
      (compStrictLe_pure_iff.mpr (by norm_num))

/-- Repaired Extended Karush-Kuhn-Tucker sufficient optimality condition: if `F` and all `G i` are
convex on `S`, `x₀ ∈ iopFeasibleSet S G`, `u ≥ 0` satisfies `u i • G i x₀ = 0`, and
`¬ compStrictLe (DF (v - x₀) + ∑ i, u i • DG i (v - x₀)) 0` for all `v ∈ S`, then `x₀` is a global
efficient solution of `min_{x ∈ iopFeasibleSet S G} F(x)`. -/
theorem extended_kkt_sufficient
    {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {S : Set E} {F DF : E → NonemptyInterval ℝ} {G DG : ι → E → NonemptyInterval ℝ}
    {x₀ : E} {u : ι → ℝ}
    (hF_conv : IsConvexIVFOn F S) (hG_conv : ∀ i, IsConvexIVFOn (G i) S)
    (hx₀ : x₀ ∈ iopFeasibleSet S G)
    (hDF : HasGHHadamardDerivAt F DF x₀)
    (hDG : ∀ i, HasGHHadamardDerivAt (G i) (DG i) x₀)
    (hu_nonneg : ∀ i, 0 ≤ u i) (hu_comp : ∀ i, u i • G i x₀ = 0)
    (hStat : ∀ v ∈ S, ¬ compStrictLe (DF (v - x₀) + ∑ i, u i • DG i (v - x₀)) 0) :
    IsEfficientOn F (iopFeasibleSet S G) x₀ := by
  rw [isEfficientOn_def]
  refine ⟨hx₀, fun v hv ↦ ?_⟩
  have hx₀' := (mem_iopFeasibleSet_iff _ _ _).mp hx₀
  have hv' := (mem_iopFeasibleSet_iff _ _ _).mp hv
  have hF_sub : compLe (DF (v - x₀)) (markovSub (F v) (F x₀)) :=
    compLe_markovSub_of_isConvexIVFOn hF_conv hx₀'.1 hv'.1
      (((hasGHHadamardDerivAt_def _ _ _).mp hDF).2 (v - x₀)).hasGHDirDerivAt
  have hG_sub : ∀ i : ι, compLe (u i • DG i (v - x₀)) (u i • G i v) := by
    intro i
    have hi := compLe_markovSub_of_isConvexIVFOn (hG_conv i) hx₀'.1 hv'.1
      (((hasGHHadamardDerivAt_def _ _ _).mp (hDG i)).2 (v - x₀)).hasGHDirDerivAt
    have hsm := compLe_smul_of_nonneg (hu_nonneg i) hi
    rwa [smul_markovSub, hu_comp i, markovSub_zero] at hsm
  have hSum_sub : compLe (DF (v - x₀) + ∑ i, u i • DG i (v - x₀))
      (markovSub (F v) (F x₀) + ∑ i, u i • G i v) :=
    compLe_add hF_sub (compLe_sum fun i _ ↦ hG_sub i)
  have hNotDom1 : ¬ compStrictLe (markovSub (F v) (F x₀) + ∑ i, u i • G i v) 0 :=
    not_compStrictLe_zero_of_compLe (hStat v hv'.1) hSum_sub
  have hG_nonpos : compLe (∑ i, u i • G i v) 0 := by
    have h0 : (0 : NonemptyInterval ℝ) = ∑ _ : ι, (0 : NonemptyInterval ℝ) := by simp
    rw [h0]
    refine compLe_sum fun i _ ↦ ?_
    have hc := compLe_smul_of_nonneg (hu_nonneg i) (hv'.2 i)
    rwa [NonemptyInterval.smul_zero] at hc
  have hNotDom2 : ¬ compStrictLe (markovSub (F v) (F x₀)) 0 :=
    not_compStrictLe_zero_of_add_of_compLe_zero hNotDom1 hG_nonpos
  rwa [← compStrictLe_iff_markovSub_compStrictLe_zero] at hNotDom2

/-- Corollary of `extended_kkt_sufficient` when non-strict-dominance of zero holds for all ambient
directions `d : E`. -/
theorem extended_kkt_sufficient_univ_dir
    {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {S : Set E} {F DF : E → NonemptyInterval ℝ} {G DG : ι → E → NonemptyInterval ℝ}
    {x₀ : E} {u : ι → ℝ}
    (hF_conv : IsConvexIVFOn F S) (hG_conv : ∀ i, IsConvexIVFOn (G i) S)
    (hx₀ : x₀ ∈ iopFeasibleSet S G)
    (hDF : HasGHHadamardDerivAt F DF x₀)
    (hDG : ∀ i, HasGHHadamardDerivAt (G i) (DG i) x₀)
    (hu_nonneg : ∀ i, 0 ≤ u i) (hu_comp : ∀ i, u i • G i x₀ = 0)
    (hStat : ∀ d : E, ¬ compStrictLe (DF d + ∑ i, u i • DG i d) 0) :
    IsEfficientOn F (iopFeasibleSet S G) x₀ :=
  extended_kkt_sufficient hF_conv hG_conv hx₀ hDF hDG hu_nonneg hu_comp fun v _ ↦ hStat (v - x₀)

end Papers.arxiv_2210_02852
