module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oriane Blondel, "A note on the antisymmetry
   in the speed of a random walk in reversible dynamic random environment", arXiv:2210.10427,
   https://arxiv.org/abs/2210.10427, DOI: https://doi.org/10.1214/23-ecp514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2210_10427.DiscreteWalk

import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi

/-!
# Discrete-Time Speed Antisymmetry and Lemma 1 Reversal Coupling

This module proves the discrete-time results of `arxiv-2210.10427` (Section 3, Lemma 1, Lemma 2,
Theorem 1 in discrete time, and the non-vanishing speed equivalence at L102), including the
compiling counterexample to the unreversed statement of Lemma 1 together with its time-reversed
repair.

## Main declarations

- `Papers.«arxiv-2210.10427».identDistrib_rev_backwardWalk_discreteWalk`: repaired Lemma 1
  showing `(\widehat{X}_{N - n})_{n ≤ N} =^{(d)} (X^{x,-ε}_n)_{n ≤ N}`.
- `Papers.«arxiv-2210.10427».erratum_backwardWalk_unreversed_ne`: counterexample to the
  unreversed equality `(\widehat{X}_n)_{n ≤ N} =^{(d)} (X^{x,-ε}_n)_{n ≤ N}` on the constant
  all-occupied environment at `ε = 0`, `x = 0`.
- `Papers.«arxiv-2210.10427».noncrossing_discreteWalk`: non-crossing inequality
  `(\widehat{X}_0 - X_0)(\widehat{X}_N - X_N) ≥ 0` for the discrete `ε`-walk.
- `Papers.«arxiv-2210.10427».discrete_antisymmetry`,
  `Papers.«arxiv-2210.10427».discrete_speed_ne_zero_iff`: discrete-time speed antisymmetry
  `v(-ε) = -v(ε)` and equivalence `v(ε) ≠ 0 ↔ v(-ε) ≠ 0`.

## Source correspondence

- `antisymmetry.tex`:
  - Lemma 1 (L196–L198): `erratum_backwardWalk_unreversed_ne`,
    `identDistrib_rev_backwardWalk_discreteWalk`.
  - Lemma 2 (L205–L214): `noncrossing_discreteWalk`.
  - Theorem 1 discrete setting (L90–L102, L219–L234): `discrete_antisymmetry`,
    `discrete_speed_ne_zero_iff`.

## Formalization notes

- **Note 1** (`antisymmetry.tex`, L196–L198, Lemma 1): `\widehat{X}` satisfies
  `\widehat{X}_N = x` and walks backward from `N` to `0`, whereas `X^{x,-ε}` starts at
  `X^{x,-ε}_0 = x` and walks forward from `0` to `N`. For every `N ≥ 1`,
  `erratum_backwardWalk_unreversed_ne` disproves
  `(\widehat{X}_n)_{n ≤ N} =^{(d)} (X^{x,-ε}_n)_{n ≤ N}` on the stationary, reversible constant
  all-occupied environment at `ε = 0`, `x = 0`; the repaired equality is
  `(\widehat{X}_{N-n})_{n ≤ N} =^{(d)} (X^{x,-ε}_n)_{n ≤ N}`
  (`identDistrib_rev_backwardWalk_discreteWalk`).
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-! ### Backward walk reversal identity and Note 1 counterexample -/

section ReversalAndErratum1

private lemma uniform_unitInterval_map_eq' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P) :
    P.map X = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [hX.map_eq, ProbabilityTheory.cond]
  simp [Real.volume_Icc]

private lemma identDistrib_one_sub_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P) :
    IdentDistrib (fun ω ↦ 1 - X ω) X P P := by
  let f : ℝ → ℝ := fun u ↦ 1 - u
  have hf : Measurable f := measurable_const.sub measurable_id
  have hmp : MeasurePreserving f (volume : Measure ℝ) (volume : Measure ℝ) :=
    Measure.measurePreserving_sub_left volume 1
  have hmap : (volume.restrict (Set.Icc (0 : ℝ) 1)).map f =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
    ext s hs
    rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs), Measure.restrict_apply hs]
    have hpre : f ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 = f ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1) := by
      ext u
      simp only [f, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
      constructor
      · rintro ⟨hu1, hu0, hu2⟩
        exact ⟨hu1, by linarith, by linarith⟩
      · rintro ⟨hu1, hu0, hu2⟩
        exact ⟨hu1, by linarith, by linarith⟩
    rw [hpre]
    exact hmp.measure_preimage (hs.inter measurableSet_Icc).nullMeasurableSet
  refine ⟨(measurable_const.sub hX_meas).aemeasurable, hX_meas.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ 1 - X ω) = f ∘ X := rfl
  rw [hcomp, ← Measure.map_map hf hX_meas, uniform_unitInterval_map_eq' hX, hmap]

private lemma identDistrib_reindex_uniform' {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Countable β] {U : α → Ω → ℝ} (hU_meas : ∀ a, Measurable (U a))
    (hU_unif : ∀ a, pdf.IsUniform (U a) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P) {e₁ e₂ : β → α}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    {g₁ : ℝ → ℝ} (hg₁ : Measurable g₁)
    (hid₁ : ∀ a, IdentDistrib (fun ω ↦ g₁ (U a ω)) (U a) P P) :
    IdentDistrib (fun ω (b : β) ↦ g₁ (U (e₁ b) ω)) (fun ω (b : β) ↦ U (e₂ b) ω) P P := by
  have hind₁ : iIndepFun (fun (b : β) ω ↦ g₁ (U (e₁ b) ω)) P :=
    (hU_indep.precomp he₁).comp (fun _ ↦ g₁) (fun _ ↦ hg₁)
  have hind₂ : iIndepFun (fun (b : β) ω ↦ U (e₂ b) ω) P := hU_indep.precomp he₂
  refine IdentDistrib.pi (fun b ↦ ?_) hind₁ hind₂
  refine (hid₁ (e₁ b)).trans ?_
  exact ⟨(hU_meas (e₁ b)).aemeasurable, (hU_meas (e₂ b)).aemeasurable,
    (uniform_unitInterval_map_eq' (hU_unif (e₁ b))).trans
      (uniform_unitInterval_map_eq' (hU_unif (e₂ b))).symm⟩

private lemma measurable_eval_int' {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {w : Ω → ℤ} {g : ℤ → Ω → α} (hw : Measurable w) (hg : ∀ y, Measurable (g y)) :
    Measurable fun ω ↦ g (w ω) ω := by
  intro s hs
  have hpre : (fun ω ↦ g (w ω) ω) ⁻¹' s = ⋃ y : ℤ, w ⁻¹' {y} ∩ g y ⁻¹' s := by
    ext ω
    simp [Set.mem_iUnion]
  rw [hpre]
  exact MeasurableSet.iUnion fun y ↦ (hw (measurableSet_singleton y)).inter (hg y hs)

private noncomputable def prefixWalkAux (ε : ℝ) (x : ℤ) (N : ℕ)
    (b : Fin N → ℤ → Bool) (u : Fin N → ℤ → ℝ) : ℕ → ℤ
  | 0 => x
  | m + 1 =>
    let y := prefixWalkAux ε x N b u m
    if hm : m < N then y + discreteDir ε (b ⟨m, hm⟩ y) (u ⟨m, hm⟩ y) else y

private lemma measurable_prefixWalkAux (ε : ℝ) (x : ℤ) (N : ℕ) (m : ℕ) :
    Measurable fun p : (Fin N → ℤ → Bool) × (Fin N → ℤ → ℝ) ↦ prefixWalkAux ε x N p.1 p.2 m := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    by_cases hm : m < N
    · have heq : (fun p : (Fin N → ℤ → Bool) × (Fin N → ℤ → ℝ) ↦
            prefixWalkAux ε x N p.1 p.2 (m + 1)) =
          fun p ↦ prefixWalkAux ε x N p.1 p.2 m +
            discreteDir ε (p.1 ⟨m, hm⟩ (prefixWalkAux ε x N p.1 p.2 m))
              (p.2 ⟨m, hm⟩ (prefixWalkAux ε x N p.1 p.2 m)) := by
        ext p; simp [prefixWalkAux, hm]
      rw [heq]
      refine ih.add (measurable_eval_int' ih
        (g := fun y p ↦ discreteDir ε (p.1 ⟨m, hm⟩ y) (p.2 ⟨m, hm⟩ y)) fun y ↦ ?_)
      have hb : Measurable fun p : (Fin N → ℤ → Bool) × (Fin N → ℤ → ℝ) ↦ p.1 ⟨m, hm⟩ y :=
        (measurable_pi_apply y).comp
          ((measurable_pi_apply (⟨m, hm⟩ : Fin N)).comp measurable_fst)
      have hu : Measurable fun p : (Fin N → ℤ → Bool) × (Fin N → ℤ → ℝ) ↦ p.2 ⟨m, hm⟩ y :=
        (measurable_pi_apply y).comp
          ((measurable_pi_apply (⟨m, hm⟩ : Fin N)).comp measurable_snd)
      exact (measurable_discreteDir_uncurry ε).comp (hb.prodMk hu)
    · have heq : (fun p : (Fin N → ℤ → Bool) × (Fin N → ℤ → ℝ) ↦
            prefixWalkAux ε x N p.1 p.2 (m + 1)) =
          fun p ↦ prefixWalkAux ε x N p.1 p.2 m := by
        ext p; simp [prefixWalkAux, hm]
      rw [heq]
      exact ih

private lemma prefixWalkAux_eq_discreteWalk (ε : ℝ) (η : ℕ → ℤ → Bool) (U : ℤ × ℕ → ℝ)
    (N : ℕ) (x : ℤ) {m : ℕ} (hm : m ≤ N) :
    prefixWalkAux ε x N (fun j ↦ η j.1) (fun j y ↦ U (y, j.1)) m =
      walkOfArrows (fun y k ↦ discreteDir ε (η k y) (U (y, k))) x m := by
  induction m with
  | zero => simp [prefixWalkAux]
  | succ m ih =>
    have hmN : m < N := hm
    simp only [prefixWalkAux, hmN, ↓reduceDIte, walkOfArrows_succ, ih hmN.le]

private lemma prefixWalkAux_eq_backwardWalkFromEnd (ε : ℝ) (η : ℕ → ℤ → Bool) (U : ℤ × ℕ → ℝ)
    (hno : ∀ y k, U (y, k) ≠ 1 / 2 + ε ∧ U (y, k) ≠ 1 / 2 - ε)
    (N : ℕ) (x : ℤ) {m : ℕ} (hm : m ≤ N) :
    prefixWalkAux (-ε) x N (fun j ↦ η (N - j.1)) (fun j y ↦ 1 - U (y, N - j.1)) m =
      backwardWalkFromEnd (fun y k ↦ discreteDir ε (η k y) (U (y, k))) N x m := by
  induction m with
  | zero => simp [prefixWalkAux]
  | succ m ih =>
    have hmN : m < N := hm
    simp only [prefixWalkAux, hmN, ↓reduceDIte, backwardWalkFromEnd_succ, ih hmN.le]
    let y := backwardWalkFromEnd (fun y k ↦ discreteDir ε (η k y) (U (y, k))) N x m
    have hneg := neg_discreteDir_eq ε (η (N - m) y) (hno y (N - m)).1 (hno y (N - m)).2
    rw [← hneg]
    ring

private lemma ae_ne_of_isUniform_unitInterval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : pdf.IsUniform X (Set.Icc (0 : ℝ) 1) P) (c : ℝ) :
    ∀ᵐ ω ∂P, X ω ≠ c := by
  rw [ae_iff, show {ω | ¬ X ω ≠ c} = X ⁻¹' {c} by ext ω; simp]
  rw [hX.measure_preimage (measurableSet_singleton c), Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, div_one]
  exact measure_mono_null Set.inter_subset_right Real.volume_singleton

/-- **Time-reversed law of the backward walk**: by time reversibility of `η` and reflection of
the uniform draws `U ↦ 1 - U`, the time-reversed backward walk `(\widehat{X}_{N - n})_{n ≤ N}`
has the distribution of `(X^{x,-ε}_n)_{n ≤ N}`. -/
theorem identDistrib_rev_backwardWalk_discreteWalk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ}
    (hη_meas : ∀ n, Measurable (η n)) (hU_meas : ∀ p, Measurable (U p))
    (hη_rev : IsReversibleDiscreteEnv P η)
    (hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P)
    (N : ℕ) (x : ℤ) :
    IdentDistrib (fun ω (n : Fin (N + 1)) ↦ backwardWalk ε η U N x (N - n.1) ω)
      (fun ω (n : Fin (N + 1)) ↦ discreteWalk (-ε) η U x n.1 ω) P P := by
  have := hU_indep.isProbabilityMeasure
  let η_rev : Ω → Fin N → ℤ → Bool := fun ω j ↦ η (N - j.1) ω
  let η_fwd : Ω → Fin N → ℤ → Bool := fun ω j ↦ η j.1 ω
  have hη_rev_id : IdentDistrib η_rev η_fwd P P := by
    let proj : (Fin (N + 1) → ℤ → Bool) → (Fin N → ℤ → Bool) := fun ζ j ↦ ζ j.castSucc
    have hproj : Measurable proj := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
    simpa only [proj, Function.comp_def, Fin.val_castSucc] using
      (hη_rev.identDistrib_fin hη_meas N).comp hproj
  let κ₁ : Fin N × ℤ → ℤ × ℕ := fun p ↦ (p.2, N - p.1.1)
  let κ₂ : Fin N × ℤ → ℤ × ℕ := fun p ↦ (p.2, p.1.1)
  have hκ₁ : Function.Injective κ₁ := by
    rintro ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ h
    simp only [κ₁, Prod.mk.injEq] at h
    have hj : j₁ = j₂ := Fin.ext (by omega)
    exact Prod.ext hj h.1
  have hκ₂ : Function.Injective κ₂ := by
    rintro ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ h
    simp only [κ₂, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.2) h.1
  have hU_flat : IdentDistrib (fun ω (p : Fin N × ℤ) ↦ 1 - U (κ₁ p) ω)
      (fun ω (p : Fin N × ℤ) ↦ U (κ₂ p) ω) P P :=
    identDistrib_reindex_uniform' hU_meas hU_unif hU_indep hκ₁ hκ₂
      (measurable_const.sub measurable_id)
      (fun a ↦ identDistrib_one_sub_of_isUniform (hU_meas a) (hU_unif a))
  let curryU : (Fin N × ℤ → ℝ) → (Fin N → ℤ → ℝ) := fun f j y ↦ f (j, y)
  have hcurryU : Measurable curryU :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun y ↦ measurable_pi_apply (j, y)
  have hU_id : IdentDistrib (fun ω (j : Fin N) y ↦ 1 - U (y, N - j.1) ω)
      (fun ω (j : Fin N) y ↦ U (y, j.1) ω) P P :=
    hU_flat.comp hcurryU
  have hpair_ind₁ : IndepFun η_rev (fun ω (j : Fin N) y ↦ 1 - U (y, N - j.1) ω) P := by
    let fη : (ℕ → ℤ → Bool) → (Fin N → ℤ → Bool) := fun ζ j ↦ ζ (N - j.1)
    let fU : (ℤ × ℕ → ℝ) → (Fin N → ℤ → ℝ) := fun u j y ↦ 1 - u (y, N - j.1)
    have hfη : Measurable fη := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (N - j.1)
    have hfU : Measurable fU :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun y ↦
        measurable_const.sub (measurable_pi_apply (y, N - j.1))
    exact hUη_indep.symm.comp hfη hfU
  have hpair_ind₂ : IndepFun η_fwd (fun ω (j : Fin N) y ↦ U (y, j.1) ω) P := by
    let fη : (ℕ → ℤ → Bool) → (Fin N → ℤ → Bool) := fun ζ j ↦ ζ j.1
    let fU : (ℤ × ℕ → ℝ) → (Fin N → ℤ → ℝ) := fun u j y ↦ u (y, j.1)
    have hfη : Measurable fη := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
    have hfU : Measurable fU :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun y ↦ measurable_pi_apply (y, j.1)
    exact hUη_indep.symm.comp hfη hfU
  have hpair := hη_rev_id.prodMk hU_id hpair_ind₁ hpair_ind₂
  let evalPrefix : (Fin N → ℤ → Bool) × (Fin N → ℤ → ℝ) → Fin (N + 1) → ℤ :=
    fun p n ↦ prefixWalkAux (-ε) x N p.1 p.2 n.1
  have hevalPrefix : Measurable evalPrefix :=
    measurable_pi_iff.mpr fun n ↦ measurable_prefixWalkAux (-ε) x N n.1
  have hpref := hpair.comp hevalPrefix
  have hae_no : ∀ᵐ ω ∂P, ∀ p : ℤ × ℕ, U p ω ≠ 1 / 2 + ε ∧ U p ω ≠ 1 / 2 - ε := by
    rw [ae_all_iff]
    intro p
    exact (ae_ne_of_isUniform_unitInterval (hU_unif p) (1 / 2 + ε)).and
      (ae_ne_of_isUniform_unitInterval (hU_unif p) (1 / 2 - ε))
  have hae_lhs :
      (evalPrefix ∘ fun ω ↦ (η_rev ω, fun j y ↦ 1 - U (y, N - j.1) ω)) =ᵐ[P]
        fun ω (n : Fin (N + 1)) ↦ backwardWalk ε η U N x (N - n.1) ω := by
    filter_upwards [hae_no] with ω hno
    ext n
    have hno' : ∀ y k, U (y, k) ω ≠ 1 / 2 + ε ∧ U (y, k) ω ≠ 1 / 2 - ε :=
      fun y k ↦ hno (y, k)
    have hn : n.1 ≤ N := Nat.lt_succ_iff.mp n.isLt
    have hsub : N - (N - n.1) = n.1 := Nat.sub_sub_self hn
    simpa only [evalPrefix, Function.comp_apply, backwardWalk_def, discreteArrow_def, hsub,
      η_rev] using
      prefixWalkAux_eq_backwardWalkFromEnd ε (fun k ↦ η k ω) (fun p ↦ U p ω) hno' N x hn
  have hrhs_eq :
      (evalPrefix ∘ fun ω ↦ (η_fwd ω, fun j y ↦ U (y, j.1) ω)) =
        fun ω (n : Fin (N + 1)) ↦ discreteWalk (-ε) η U x n.1 ω := by
    ext ω n
    rw [discreteWalk_def]
    simp only [Function.comp_apply, evalPrefix, discreteArrow_def, η_fwd]
    exact prefixWalkAux_eq_discreteWalk (-ε) (fun k ↦ η k ω) (fun p ↦ U p ω) N x
      (Nat.lt_succ_iff.mp n.isLt)
  rw [hrhs_eq] at hpref
  exact (IdentDistrib.of_ae_eq hpref.aemeasurable_fst hae_lhs).symm.trans hpref

/-- **Counterexample to the unreversed backward-walk identity**: for every horizon `N ≥ 1`,
`(\widehat{X}_n)_{n ≤ N}` and `(X^{0,0}_n)_{n ≤ N}` fail to have the same distribution on
the stationary, reversible constant all-occupied environment at `ε = 0`, `x = 0`, since
`\widehat{X}_N = 0` almost surely while `X^{0,0}_N = 0` with probability strictly less than `1`. -/
theorem erratum_backwardWalk_unreversed_ne {N : ℕ} (hN : 0 < N) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (η : ℕ → Ω → ℤ → Bool) (U : ℤ × ℕ → Ω → ℝ),
      (∀ n, Measurable (η n)) ∧ (∀ p, Measurable (U p)) ∧
      IsStationaryDiscreteEnv P η ∧ IsReversibleDiscreteEnv P η ∧
      (∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P) ∧ iIndepFun U P ∧
      IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P ∧
      ¬ IdentDistrib (fun ω (n : Fin (N + 1)) ↦ backwardWalk 0 η U N 0 n.1 ω)
          (fun ω (n : Fin (N + 1)) ↦ discreteWalk 0 η U 0 n.1 ω) P P := by
  let Ω := ℤ × ℕ → unitInterval
  let P : Measure Ω := Measure.infinitePi fun _ : ℤ × ℕ ↦ (volume : Measure unitInterval)
  let η : ℕ → Ω → ℤ → Bool := fun _ _ _ ↦ true
  let U : ℤ × ℕ → Ω → ℝ := fun p ω ↦ (ω p : ℝ)
  have hη_meas : ∀ n, Measurable (η n) := fun _ ↦ measurable_const
  have hU_meas : ∀ p, Measurable (U p) := fun p ↦
    measurable_subtype_coe.comp (measurable_pi_apply p)
  have hη_stat : IsStationaryDiscreteEnv P η := by
    intro t x
    have hc : (fun ω ↦ discreteEnvShift t x (fun s ↦ η s ω)) =
        fun _ s ↦ shiftConfig x (fun _ ↦ true) := rfl
    have hm : Measurable (fun ω ↦ discreteEnvShift t x (fun s ↦ η s ω)) := by
      rw [hc]
      exact measurable_const
    exact IdentDistrib.refl hm.aemeasurable
  have hη_rev : IsReversibleDiscreteEnv P η := by
    intro M _
    have hc : (fun ω ↦ discreteEnvRev M (fun s ↦ η s ω)) = fun _ _ _ ↦ true := rfl
    have hm : Measurable (fun ω ↦ discreteEnvRev M (fun s ↦ η s ω)) := by
      rw [hc]
      exact measurable_const
    exact IdentDistrib.refl hm.aemeasurable
  have hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P := by
    intro p
    refine ⟨(hU_meas p).aemeasurable, ?_⟩
    have hcomp : U p = ((↑) : unitInterval → ℝ) ∘ fun ω : Ω ↦ ω p := rfl
    rw [hcomp, ← Measure.map_map measurable_subtype_coe (measurable_pi_apply p),
      Measure.infinitePi_map_eval, unitInterval.measurePreserving_coe.map_eq,
      ProbabilityTheory.cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  have hU_indep : iIndepFun U P :=
    iIndepFun_infinitePi (X := fun (_ : ℤ × ℕ) (x : unitInterval) ↦ (x : ℝ))
      (fun _ ↦ measurable_subtype_coe)
  have hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P :=
    indepFun_const_right (fun ω p ↦ U p ω) (fun (_ : ℕ) (_ : ℤ) ↦ true)
  refine ⟨Ω, inferInstance, P, η, U, hη_meas, hU_meas, hη_stat, hη_rev, hU_unif,
    hU_indep, hUη_indep, fun hid ↦ ?_⟩
  have hidN : IdentDistrib (fun ω ↦ backwardWalk 0 η U N 0 N ω)
      (fun ω ↦ discreteWalk 0 η U 0 N ω) P P := by
    let n₀ : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    exact hid.comp (measurable_pi_apply n₀)
  have hmeas_bwd : P {ω | backwardWalk 0 η U N 0 N ω = 0} = 1 := by
    simp [backwardWalk_self, measure_univ]
  have hmeas_fwd : P {ω | discreteWalk 0 η U 0 N ω = 0} = 1 := by
    change P ((fun ω ↦ discreteWalk 0 η U 0 N ω) ⁻¹' {0}) = 1
    rw [← hidN.measure_mem_eq (measurableSet_singleton (0 : ℤ))]
    exact hmeas_bwd
  let E : Set Ω := ⋂ i ∈ Finset.range N, U ((i : ℤ), i) ⁻¹' Set.Iic (1 / 2 : ℝ)
  have hdisj : Disjoint E {ω | discreteWalk 0 η U 0 N ω = 0} := by
    rw [Set.disjoint_left]
    intro ω hωE hω0
    have hwalk : ∀ k ≤ N, discreteWalk 0 η U 0 k ω = (k : ℤ) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < N := hk
        have hmem : U ((k : ℤ), k) ω ≤ 1 / 2 :=
          Set.mem_iInter₂.mp hωE k (Finset.mem_range.mpr hk')
        rw [discreteWalk_succ, ih hk'.le, discreteArrow_def]
        have hdir : discreteDir 0 (η k ω (k : ℤ)) (U ((k : ℤ), k) ω) = 1 := by
          change discreteDir 0 true (U ((k : ℤ), k) ω) = 1
          rw [discreteDir_true, add_zero, ite_eq_left_of_eq_true _ _ (eq_true hmem)]
        rw [hdir]
        omega
    have hN0 := hwalk N le_rfl
    rw [Set.mem_ofPred_eq] at hω0
    exact hN.ne' (by omega)
  have hwalk_meas : MeasurableSet {ω | discreteWalk 0 η U 0 N ω = 0} :=
    (measurable_discreteWalk 0 hη_meas hU_meas 0 N) (measurableSet_singleton 0)
  have hsum_le : P E + P {ω | discreteWalk 0 η U 0 N ω = 0} ≤ 1 := by
    rw [← measure_union hdisj hwalk_meas]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hE_val : P E = (1 / 2 : ℝ≥0∞) ^ N := by
    let eIdx : ℕ → ℤ × ℕ := fun i ↦ ((i : ℤ), i)
    have heIdx : Function.Injective eIdx := fun i j h ↦ by
      simp only [eIdx, Prod.mk.injEq] at h
      exact h.2
    have hind : iIndepFun (fun i ω ↦ U (eIdx i) ω) P := hU_indep.precomp heIdx
    have hprod := hind.measure_inter_preimage_eq_mul (Finset.range N)
      (sets := fun _ ↦ Set.Iic (1 / 2 : ℝ)) (fun _ _ ↦ measurableSet_Iic)
    dsimp only [eIdx] at hprod
    rw [show E = ⋂ i ∈ Finset.range N, U ((i : ℤ), i) ⁻¹' Set.Iic (1 / 2 : ℝ) from rfl, hprod]
    have hterm : ∀ i : ℕ, P (U ((i : ℤ), i) ⁻¹' Set.Iic (1 / 2 : ℝ)) = 1 / 2 := by
      intro i
      have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic (1 / 2 : ℝ) = Set.Icc (0 : ℝ) (1 / 2) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, by linarith⟩, h3⟩⟩
      rw [(hU_unif ((i : ℤ), i)).measure_preimage measurableSet_Iic, hinter, Real.volume_Icc,
        Real.volume_Icc, sub_zero, sub_zero, ENNReal.ofReal_one, div_one,
        show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
      norm_num
    simp only [hterm, Finset.prod_const, Finset.card_range]
  rw [hE_val, hmeas_fwd] at hsum_le
  have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ N :=
    pos_iff_ne_zero.mpr (pow_ne_zero N (by norm_num))
  have hlt1 : (1 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ N + 1 := by
    nth_rw 1 [← zero_add (1 : ℝ≥0∞)]
    exact ENNReal.add_lt_add_right ENNReal.one_ne_top hpos
  exact hlt1.not_ge hsum_le

end ReversalAndErratum1

/-! ### Non-crossing lemma and discrete-time speed antisymmetry -/

section DiscreteMainTheorem

/-- **Non-crossing property for the discrete `ε`-random walk**: if `X^{x₀,ε}_0` and `\widehat{X}_0`
have the same parity, then
`(\widehat{X}_0 - X^{x₀,ε}_0)(\widehat{X}_N - X^{x₀,ε}_N) ≥ 0`. -/
theorem noncrossing_discreteWalk {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) (N : ℕ) (x₀ x₁ : ℤ) (ω : Ω)
    (hparity : Even (backwardWalk ε η U N x₁ 0 ω - discreteWalk ε η U x₀ 0 ω)) :
    0 ≤ (backwardWalk ε η U N x₁ 0 ω - discreteWalk ε η U x₀ 0 ω) *
      (backwardWalk ε η U N x₁ N ω - discreteWalk ε η U x₀ N ω) := by
  simpa only [backwardWalk_def, Nat.sub_zero, discreteWalk_def, Nat.sub_self,
    backwardWalkFromEnd_zero] using
    noncrossing_walkOfArrows (fun y k ↦ discreteArrow_mem_pair ε η U y k ω) N hparity

private lemma parity_choice_exists (N : ℕ) (t : ℝ) :
    ∃ x : ℤ, Even (x - (N : ℤ)) ∧ t - 1 < (x : ℝ) ∧ (x : ℝ) ≤ t + 1 := by
  let x₀ : ℤ := ⌊t⌋
  by_cases h : Even (x₀ - (N : ℤ))
  · refine ⟨x₀, h, Int.sub_one_lt_floor t, (Int.floor_le t).trans (by linarith)⟩
  · refine ⟨x₀ + 1, ?_, ?_, ?_⟩
    · rcases Int.not_even_iff_odd.mp h with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    · have := Int.floor_le t
      have := Int.lt_floor_add_one t
      push_cast
      linarith
    · have := Int.floor_le t
      push_cast
      linarith

private lemma even_backwardWalk_zero_of_parity {Ω : Type*} (ε : ℝ) (η : ℕ → Ω → ℤ → Bool)
    (U : ℤ × ℕ → Ω → ℝ) {N : ℕ} {x : ℤ} (hx : Even (x - (N : ℤ))) (ω : Ω) :
    Even (backwardWalk ε η U N x 0 ω - discreteWalk ε η U 0 0 ω) := by
  rw [discreteWalk_zero, sub_zero]
  have h1 := even_backwardWalk_sub ε η U (Nat.zero_le N) x ω
  rw [Int.ofNat_zero, sub_zero] at h1
  have h2 : Even ((N : ℤ) + x) := by
    rcases hx with ⟨k, hk⟩
    exact ⟨N + k, by omega⟩
  have heq : backwardWalk ε η U N x 0 ω =
      (backwardWalk ε η U N x 0 ω - (x + (N : ℤ))) + ((N : ℤ) + x) := by ring
  rw [heq]
  exact h1.add h2

private lemma exists_good_discrete_sample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ}
    (hη_meas : ∀ n, Measurable (η n)) (hU_meas : ∀ p, Measurable (U p))
    (hη_stat : IsStationaryDiscreteEnv P η) (hη_rev : IsReversibleDiscreteEnv P η)
    (hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P)
    {v₁ v₂ : ℝ}
    (hv₁ : TendstoInMeasure P (fun n ω ↦ (discreteWalk ε η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₁))
    (hv₂ : TendstoInMeasure P
      (fun n ω ↦ (discreteWalk (-ε) η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₂))
    {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    ∃ (N : ℕ) (x : ℤ) (ω : Ω),
      0 < N ∧ 2 < (δ / 4) * (N : ℝ) ∧ Even (x - (N : ℤ)) ∧
        s * (N : ℝ) - 1 < (x : ℝ) ∧ (x : ℝ) ≤ s * (N : ℝ) + 1 ∧
        dist ((discreteWalk ε η U 0 N ω : ℝ) / N) v₁ < δ / 4 ∧
        dist (((backwardWalk ε η U N x 0 ω - x : ℤ) : ℝ) / N) v₂ < δ / 4 := by
  have := hU_indep.isProbabilityMeasure
  have hδ4 : 0 < δ / 4 := by linarith
  have ht1 := tendstoInMeasure_iff_dist.mp hv₁ (δ / 4) hδ4
  have ht2 := tendstoInMeasure_iff_dist.mp hv₂ (δ / 4) hδ4
  rw [ENNReal.tendsto_atTop_zero] at ht1 ht2
  obtain ⟨N₁, hN₁⟩ := ht1 (1 / 3 : ℝ≥0∞) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := ht2 (1 / 3 : ℝ≥0∞) (by norm_num)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (8 / δ)
  let N := max (max N₁ N₂) (max N₃ 1)
  have hN_pos : 0 < N :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  have hN_gt : 2 < (δ / 4) * (N : ℝ) := by
    have h1 : 8 / δ < (N : ℝ) :=
      lt_of_lt_of_le hN₃ (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
    have h2 : 8 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp h1
    linarith
  obtain ⟨x, hx_par, hx_low, hx_high⟩ := parity_choice_exists N (s * (N : ℝ))
  let A₁ : Set Ω := {ω | dist ((discreteWalk ε η U 0 N ω : ℝ) / N) v₁ < δ / 4}
  let A₂ : Set Ω := {ω | dist (((backwardWalk ε η U N x 0 ω - x : ℤ) : ℝ) / N) v₂ < δ / 4}
  have hA₁c : P A₁ᶜ ≤ 1 / 3 := by
    have hsub : A₁ᶜ ⊆ {ω | δ / 4 ≤ dist ((discreteWalk ε η U 0 N ω : ℝ) / N) v₁} := fun ω hω ↦
      not_lt.mp (show ¬ (dist ((discreteWalk ε η U 0 N ω : ℝ) / N) v₁ < δ / 4) from hω)
    exact (measure_mono hsub).trans (hN₁ N (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hA₂c : P A₂ᶜ ≤ 1 / 3 := by
    have hid_rev := identDistrib_rev_backwardWalk_discreteWalk ε hη_meas hU_meas hη_rev hU_unif
      hU_indep hUη_indep N x
    have hid_bwdN : IdentDistrib (fun ω ↦ backwardWalk ε η U N x 0 ω)
        (fun ω ↦ discreteWalk (-ε) η U x N ω) P P := by
      have hcomp := hid_rev.comp (measurable_pi_apply ⟨N, Nat.lt_succ_self N⟩)
      simpa only [Function.comp_def, Nat.sub_self] using hcomp
    have hid_shift := identDistrib_discreteWalk_sub (-ε) hU_meas hη_stat hU_unif
      hU_indep hUη_indep x
    have hid_shiftN : IdentDistrib (fun ω ↦ discreteWalk (-ε) η U x N ω - x)
        (fun ω ↦ discreteWalk (-ε) η U 0 N ω) P P :=
      hid_shift.comp (measurable_pi_apply N)
    have hid_sub : IdentDistrib (fun ω ↦ backwardWalk ε η U N x 0 ω - x)
        (fun ω ↦ discreteWalk (-ε) η U 0 N ω) P P :=
      (hid_bwdN.sub_const x).trans hid_shiftN
    have hid_div : IdentDistrib (fun ω ↦ ((backwardWalk ε η U N x 0 ω - x : ℤ) : ℝ) / N)
        (fun ω ↦ (discreteWalk (-ε) η U 0 N ω : ℝ) / N) P P :=
      (hid_sub.comp (measurable_of_countable (Int.cast : ℤ → ℝ))).div_const (N : ℝ)
    let S : Set ℝ := {y | δ / 4 ≤ dist y v₂}
    have hS : MeasurableSet S :=
      measurableSet_le measurable_const (measurable_id.dist measurable_const)
    have hset : A₂ᶜ = (fun ω ↦ ((backwardWalk ε η U N x 0 ω - x : ℤ) : ℝ) / N) ⁻¹' S := by
      ext ω
      simp [A₂, S, not_lt]
    rw [hset, hid_div.measure_mem_eq hS]
    exact hN₂ N (le_trans (le_max_right _ _) (le_max_left _ _))
  have hnonempty : (A₁ ∩ A₂).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcompl : (A₁ ∩ A₂)ᶜ = Set.univ := by rw [hemp, Set.compl_empty]
    have hle1 : (1 : ℝ≥0∞) ≤ P A₁ᶜ + P A₂ᶜ := by
      calc
        (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
        _ = P (A₁ᶜ ∪ A₂ᶜ) := by rw [← Set.compl_inter, hcompl]
        _ ≤ P A₁ᶜ + P A₂ᶜ := measure_union_le _ _
    have hle2 : P A₁ᶜ + P A₂ᶜ ≤ 1 / 3 + 1 / 3 := add_le_add hA₁c hA₂c
    have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
      rw [one_div (3 : ℝ≥0∞), one_div (3 : ℝ), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    have hlt : (1 / 3 : ℝ≥0∞) + 1 / 3 < 1 := by
      rw [h13, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact hlt.not_ge (hle1.trans hle2)
  obtain ⟨ω, hω₁, hω₂⟩ := hnonempty
  exact ⟨N, x, ω, hN_pos, hN_gt, hx_par, hx_low, hx_high, hω₁, hω₂⟩

private lemma discrete_antisymmetry_pos_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ}
    (hη_meas : ∀ n, Measurable (η n)) (hU_meas : ∀ p, Measurable (U p))
    (hη_stat : IsStationaryDiscreteEnv P η) (hη_rev : IsReversibleDiscreteEnv P η)
    (hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P)
    {v₁ v₂ : ℝ}
    (hv₁ : TendstoInMeasure P (fun n ω ↦ (discreteWalk ε η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₁))
    (hv₂ : TendstoInMeasure P
      (fun n ω ↦ (discreteWalk (-ε) η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₂))
    (hpos : 0 < v₁ + v₂) : False := by
  let δ := v₁ + v₂
  obtain ⟨N, x, ω, hN_pos, hN_gt, hx_par, hx_low, hx_high, hω₁, hω₂⟩ :=
    exists_good_discrete_sample ε hη_meas hU_meas hη_stat hη_rev hU_unif hU_indep hUη_indep
      hv₁ hv₂ hpos (v₁ - δ / 2)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hX_gt : x < discreteWalk ε η U 0 N ω := by
    rw [Real.dist_eq] at hω₁
    have h1 : v₁ - δ / 4 < (discreteWalk ε η U 0 N ω : ℝ) / N := by linarith [(abs_lt.mp hω₁).1]
    have h2 : (v₁ - δ / 4) * N < (discreteWalk ε η U 0 N ω : ℝ) := (lt_div_iff₀ hN_real_pos).mp h1
    exact_mod_cast (by linarith : (x : ℝ) < (discreteWalk ε η U 0 N ω : ℝ))
  have hbwd_gt : 0 < backwardWalk ε η U N x 0 ω := by
    rw [Real.dist_eq] at hω₂
    have h1 : v₂ - δ / 4 < ((backwardWalk ε η U N x 0 ω - x : ℤ) : ℝ) / N := by
      linarith [(abs_lt.mp hω₂).1]
    have h2 : (v₂ - δ / 4) * N < ((backwardWalk ε η U N x 0 ω - x : ℤ) : ℝ) :=
      (lt_div_iff₀ hN_real_pos).mp h1
    push_cast at h2
    have hδeq : δ * (N : ℝ) = (v₁ + v₂) * (N : ℝ) := rfl
    exact_mod_cast (by linarith : (0 : ℝ) < (backwardWalk ε η U N x 0 ω : ℝ))
  have hnc := noncrossing_discreteWalk ε η U N 0 x ω
    (even_backwardWalk_zero_of_parity ε η U hx_par ω)
  rw [discreteWalk_zero, backwardWalk_self] at hnc
  exact (mul_neg_of_pos_of_neg (by omega) (by omega)).not_ge hnc

private lemma discrete_antisymmetry_neg_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ}
    (hη_meas : ∀ n, Measurable (η n)) (hU_meas : ∀ p, Measurable (U p))
    (hη_stat : IsStationaryDiscreteEnv P η) (hη_rev : IsReversibleDiscreteEnv P η)
    (hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P)
    {v₁ v₂ : ℝ}
    (hv₁ : TendstoInMeasure P (fun n ω ↦ (discreteWalk ε η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₁))
    (hv₂ : TendstoInMeasure P
      (fun n ω ↦ (discreteWalk (-ε) η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₂))
    (hneg : v₁ + v₂ < 0) : False := by
  let δ := -(v₁ + v₂)
  have hδ : 0 < δ := by linarith
  obtain ⟨N, x, ω, hN_pos, hN_gt, hx_par, hx_low, hx_high, hω₁, hω₂⟩ :=
    exists_good_discrete_sample ε hη_meas hU_meas hη_stat hη_rev hU_unif hU_indep hUη_indep
      hv₁ hv₂ hδ (v₁ + δ / 2)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hX_lt : discreteWalk ε η U 0 N ω < x := by
    rw [Real.dist_eq] at hω₁
    have h1 : (discreteWalk ε η U 0 N ω : ℝ) / N < v₁ + δ / 4 := by linarith [(abs_lt.mp hω₁).2]
    have h2 : (discreteWalk ε η U 0 N ω : ℝ) < (v₁ + δ / 4) * N := (div_lt_iff₀ hN_real_pos).mp h1
    exact_mod_cast (by linarith : (discreteWalk ε η U 0 N ω : ℝ) < (x : ℝ))
  have hbwd_lt : backwardWalk ε η U N x 0 ω < 0 := by
    rw [Real.dist_eq] at hω₂
    have h1 : ((backwardWalk ε η U N x 0 ω - x : ℤ) : ℝ) / N < v₂ + δ / 4 := by
      linarith [(abs_lt.mp hω₂).2]
    have h2 : ((backwardWalk ε η U N x 0 ω - x : ℤ) : ℝ) < (v₂ + δ / 4) * N :=
      (div_lt_iff₀ hN_real_pos).mp h1
    push_cast at h2
    have hδeq : δ * (N : ℝ) = -(v₁ + v₂) * (N : ℝ) := rfl
    exact_mod_cast (by linarith : (backwardWalk ε η U N x 0 ω : ℝ) < 0)
  have hnc := noncrossing_discreteWalk ε η U N 0 x ω
    (even_backwardWalk_zero_of_parity ε η U hx_par ω)
  rw [discreteWalk_zero, backwardWalk_self] at hnc
  exact (mul_neg_of_neg_of_pos (by omega) (by omega)).not_ge hnc

/-- **Discrete-time antisymmetry of the speed**: if `η` is a space-time stationary and
time-reversible discrete-time Boolean environment, `U` is i.i.d. uniform on `[0, 1]` independent
of `η`, and `X^{±ε}_n / n` converge in probability to `v₁` and `v₂`, then `v₂ = -v₁`. -/
theorem discrete_antisymmetry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ}
    (hη_meas : ∀ n, Measurable (η n)) (hU_meas : ∀ p, Measurable (U p))
    (hη_stat : IsStationaryDiscreteEnv P η) (hη_rev : IsReversibleDiscreteEnv P η)
    (hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P)
    {v₁ v₂ : ℝ}
    (hv₁ : TendstoInMeasure P (fun n ω ↦ (discreteWalk ε η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₁))
    (hv₂ : TendstoInMeasure P
      (fun n ω ↦ (discreteWalk (-ε) η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₂)) :
    v₂ = -v₁ := by
  rcases lt_trichotomy (v₁ + v₂) 0 with hneg | hzero | hpos
  · exact False.elim (discrete_antisymmetry_neg_sum ε hη_meas hU_meas hη_stat hη_rev hU_unif
      hU_indep hUη_indep hv₁ hv₂ hneg)
  · linarith
  · exact False.elim (discrete_antisymmetry_pos_sum ε hη_meas hU_meas hη_stat hη_rev hU_unif
      hU_indep hUη_indep hv₁ hv₂ hpos)

/-- **Discrete-time non-vanishing speed equivalence**: under the hypotheses of
`discrete_antisymmetry`, `v₁ ≠ 0 ↔ v₂ ≠ 0`. -/
theorem discrete_speed_ne_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ε : ℝ) {η : ℕ → Ω → ℤ → Bool} {U : ℤ × ℕ → Ω → ℝ}
    (hη_meas : ∀ n, Measurable (η n)) (hU_meas : ∀ p, Measurable (U p))
    (hη_stat : IsStationaryDiscreteEnv P η) (hη_rev : IsReversibleDiscreteEnv P η)
    (hU_unif : ∀ p, pdf.IsUniform (U p) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hUη_indep : IndepFun (fun ω p ↦ U p ω) (fun ω n ↦ η n ω) P)
    {v₁ v₂ : ℝ}
    (hv₁ : TendstoInMeasure P (fun n ω ↦ (discreteWalk ε η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₁))
    (hv₂ : TendstoInMeasure P
      (fun n ω ↦ (discreteWalk (-ε) η U 0 n ω : ℝ) / n) atTop (fun _ ↦ v₂)) :
    v₁ ≠ 0 ↔ v₂ ≠ 0 := by
  have heq : v₂ = -v₁ :=
    discrete_antisymmetry ε hη_meas hU_meas hη_stat hη_rev hU_unif hU_indep hUη_indep hv₁ hv₂
  rw [heq, neg_ne_zero]

end DiscreteMainTheorem

end Papers.arxiv_2210_10427
