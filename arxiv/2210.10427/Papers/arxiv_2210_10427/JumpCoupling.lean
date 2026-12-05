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

public import Papers.arxiv_2210_10427.ContinuousWalkDefs

import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Continuous-Time ε-Random Walk: Jump-Embedded Coupling and Unshifted Index Counterexample

This module proves part (2) of Lemma 3 of `arxiv-2210.10427` (L248, L258): the
distributional equivalence between the single-clock discrete `ε`-walk and the site-indexed
discrete `ε`-walk, the repaired jump-embedded coupling
`(0 ↦ x, n + 1 ↦ X^{x,ε}_{T_n}) =^{(d)} (\widetilde{X}^{x,ε}_n)_{n ∈ ℕ}` (and shifted
occurrence-time form `(X^{x,ε}_{T_n})_{n ∈ ℕ} =^{(d)} (\widetilde{X}^{x,ε}_{n+1})_{n ∈ ℕ}`),
and the compiling disproof of the literal unshifted equality
`(X^ε_{T_n}) =^{(d)} (\widetilde{X}^ε_n)`.

## Main declarations

- `Papers.«arxiv-2210.10427».identDistrib_discreteWalkSingle_discreteWalk`: equivalence in
  distribution between the single-clock discrete `ε`-walk and the site-indexed discrete `ε`-walk.
- `Papers.«arxiv-2210.10427».identDistrib_contJumpWalk_eq_discreteWalk`,
  `Papers.«arxiv-2210.10427».identDistrib_contWalk_occurrenceTime_eq_succ`: repaired
  Lemma 3(2) in jump-embedded and shifted occurrence-time forms.
- `Papers.«arxiv-2210.10427».erratum_contWalk_sampled_unshifted_ne`: disproof of the literal
  unshifted equality `(X^0_{T_n})_{n ∈ ℕ} =^{(d)} (\widetilde{X}^0_n)_{n ∈ ℕ}`.

## Source correspondence

- `antisymmetry.tex`:
  - Section 4, Lemma 3(2) (L248, L258):
    `identDistrib_discreteWalkSingle_discreteWalk`, `identDistrib_contJumpWalk_eq_discreteWalk`,
    `identDistrib_contWalk_occurrenceTime_eq_succ`, `erratum_contWalk_sampled_unshifted_ne`.

## Formalization notes

- **Note 2** (`antisymmetry.tex`, L248, Lemma 3(2)): the sampled sequence
  `(X^ε_{T_n})_{n ∈ ℕ}` starts after the first jump (`X^0_{T_0} ∈ {-1, 1}` almost surely),
  whereas `\widetilde{X}^ε_0 = 0`. `erratum_contWalk_sampled_unshifted_ne` refutes the literal
  unshifted equality on the stationary, reversible, right-continuous all-occupied environment at
  `ε = 0`, `x = 0`; the repaired equality shifts by one index:
  `(0 ↦ x, n + 1 ↦ X^{x,ε}_{T_n}) =^{(d)} (\widetilde{X}^{x,ε}_n)_{n ∈ ℕ}`
  (`identDistrib_contJumpWalk_eq_discreteWalk`) and
  `(X^{x,ε}_{T_n})_{n ∈ ℕ} =^{(d)} (\widetilde{X}^{x,ε}_{n+1})_{n ∈ ℕ}`
  (`identDistrib_contWalk_occurrenceTime_eq_succ`).
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal

/-! ### Repaired Lemma 3(2) distributional coupling and Note 2 counterexample -/

section CouplingAndErratum2

private lemma discreteWalkSingle_congr_lt {ε : ℝ} {x : ℤ} {N : ℕ}
    {ζ : ℕ → ℤ → Bool} {u₁ u₂ : ℕ → ℝ} (h : ∀ k < N, u₁ k = u₂ k) {n : ℕ} (hn : n ≤ N) :
    walkOfArrows (fun y k ↦ discreteDir ε (ζ k y) (u₁ k)) x n =
      walkOfArrows (fun y k ↦ discreteDir ε (ζ k y) (u₂ k)) x n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : k < N := hn
    simp only [walkOfArrows_succ, ih hk.le, h k hk]

private lemma discreteWalkDet_congr_lt {ε : ℝ} {x : ℤ} {N : ℕ}
    {ζ : ℕ → ℤ → Bool} {u₁ u₂ : ℤ × ℕ → ℝ} (h : ∀ y (k : ℕ), k < N → u₁ (y, k) = u₂ (y, k))
    {n : ℕ} (hn : n ≤ N) :
    discreteWalkDet ε x (ζ, u₁) n = discreteWalkDet ε x (ζ, u₂) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : k < N := hn
    have hprev := ih hk.le
    simp only [discreteWalkDet_def] at hprev ⊢
    rw [walkOfArrows_succ, hprev]
    congr 1
    rw [h _ k hk]

private lemma measurable_eval_int''' {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {w : Ω → ℤ} {g : ℤ → Ω → α} (hw : Measurable w) (hg : ∀ y, Measurable (g y)) :
    Measurable fun ω ↦ g (w ω) ω := by
  intro s hs
  have hpre : (fun ω ↦ g (w ω) ω) ⁻¹' s = ⋃ y : ℤ, w ⁻¹' {y} ∩ g y ⁻¹' s := by
    ext ω
    simp [Set.mem_iUnion]
  rw [hpre]
  exact MeasurableSet.iUnion fun y ↦ (hw (measurableSet_singleton y)).inter (hg y hs)

private lemma measurable_walkOfArrows_single (ε : ℝ) (x : ℤ) (k : ℕ) :
    Measurable fun p : (ℕ → ℤ → Bool) × (ℕ → ℝ) ↦
      walkOfArrows (fun y j ↦ discreteDir ε (p.1 j y) (p.2 j)) x k := by
  let σ : ℕ → ((ℕ → ℤ → Bool) × (ℕ → ℝ)) → ℤ → Bool := fun j p ↦ p.1 j
  let U : ℕ → ((ℕ → ℤ → Bool) × (ℕ → ℝ)) → ℝ := fun j p ↦ p.2 j
  have hσ : ∀ j, Measurable (σ j) := fun j ↦ (measurable_pi_apply j).comp measurable_fst
  have hU : ∀ j, Measurable (U j) := fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have heq : (fun p : (ℕ → ℤ → Bool) × (ℕ → ℝ) ↦
      walkOfArrows (fun y j ↦ discreteDir ε (p.1 j y) (p.2 j)) x k) =
      discreteWalkSingle ε σ U x k := by
    ext p
    induction k with
    | zero => rfl
    | succ m ih => simp [walkOfArrows_succ, discreteWalkSingle_succ, σ, U, ih]
  rw [heq]
  exact measurable_discreteWalkSingle ε hσ hU x k

private lemma identDistrib_prefix_single_vs_grid {μ : Measure (ℕ → ℤ → Bool)}
    [IsProbabilityMeasure μ] (ε : ℝ) (x : ℤ) (N : ℕ) :
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    (μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map
        (fun p : (ℕ → ℤ → Bool) × (ℕ → ℝ) ↦
          (p.1, fun k : Fin (N + 1) ↦
            walkOfArrows (fun y j ↦ discreteDir ε (p.1 j y) (p.2 j)) x k.1)) =
      (μ.prod (Measure.infinitePi fun _ : ℤ × ℕ ↦ ν)).map
        (fun p : (ℕ → ℤ → Bool) × (ℤ × ℕ → ℝ) ↦
          (p.1, fun k : Fin (N + 1) ↦ discreteWalkDet ε x p k.1)) := by
  intro ν
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  induction N with
  | zero =>
    let liftConst : (ℕ → ℤ → Bool) → (ℕ → ℤ → Bool) × (Fin 1 → ℤ) := fun ζ ↦ (ζ, fun _ ↦ x)
    have hlift : Measurable liftConst := measurable_id.prodMk measurable_const
    have h1 : (fun p : (ℕ → ℤ → Bool) × (ℕ → ℝ) ↦
        (p.1, fun k : Fin 1 ↦ walkOfArrows (fun y j ↦ discreteDir ε (p.1 j y) (p.2 j)) x k.1)) =
        liftConst ∘ Prod.fst := by
      funext p
      ext1
      · rfl
      · funext k
        simp [liftConst, Fin.eq_zero k]
    have h2 : (fun p : (ℕ → ℤ → Bool) × (ℤ × ℕ → ℝ) ↦
        (p.1, fun k : Fin 1 ↦ discreteWalkDet ε x p k.1)) =
        liftConst ∘ Prod.fst := by
      funext p
      ext1
      · rfl
      · funext k
        simp [liftConst, Fin.eq_zero k, discreteWalkDet_def]
    rw [h1, h2, ← Measure.map_map hlift measurable_fst, ← Measure.map_map hlift measurable_fst,
      Measure.map_fst_prod, Measure.map_fst_prod]
    simp [measure_univ]
  | succ N ih =>
    let Φ₁ : (ℕ → ℤ → Bool) × (ℕ → ℝ) → (ℕ → ℤ → Bool) × (Fin (N + 1) → ℤ) :=
      fun p ↦ (p.1, fun k ↦ walkOfArrows (fun y j ↦ discreteDir ε (p.1 j y) (p.2 j)) x k.1)
    let Φ₂ : (ℕ → ℤ → Bool) × (ℤ × ℕ → ℝ) → (ℕ → ℤ → Bool) × (Fin (N + 1) → ℤ) :=
      fun p ↦ (p.1, fun k ↦ discreteWalkDet ε x p k.1)
    have hΦ₁ : Measurable Φ₁ := measurable_fst.prodMk
      (measurable_pi_iff.mpr fun k ↦ measurable_walkOfArrows_single ε x k.1)
    have hΦ₂ : Measurable Φ₂ := measurable_fst.prodMk (measurable_pi_iff.mpr fun k ↦
      (measurable_pi_apply k.1).comp (measurable_discreteWalkDet ε x))
    let π₁ : (ℕ → ℤ → Bool) × (ℕ → ℝ) → ((ℕ → ℤ → Bool) × (Fin (N + 1) → ℤ)) × ℝ :=
      fun p ↦ (Φ₁ p, p.2 N)
    let π₂ : (ℕ → ℤ → Bool) × (ℤ × ℕ → ℝ) → ((ℕ → ℤ → Bool) × (Fin (N + 1) → ℤ)) × (ℤ → ℝ) :=
      fun p ↦ (Φ₂ p, fun y ↦ p.2 (y, N))
    have hπ₁ : Measurable π₁ := hΦ₁.prodMk ((measurable_pi_apply N).comp measurable_snd)
    have hπ₂ : Measurable π₂ := hΦ₂.prodMk
      (measurable_pi_iff.mpr fun y ↦ (measurable_pi_apply (y, N)).comp measurable_snd)
    have hmapπ₁ : (μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map π₁ =
        ((μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map Φ₁).prod ν := by
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      rw [Measure.map_apply hπ₁ (hA.prod hB), Measure.prod_prod, Measure.map_apply hΦ₁ hA]
      have hpre1 : π₁ ⁻¹' (A ×ˢ B) = {p | Φ₁ p ∈ A ∧ p.2 N ∈ B} := rfl
      have hpre1m : MeasurableSet {p | Φ₁ p ∈ A ∧ p.2 N ∈ B} := hpre1 ▸ hπ₁ (hA.prod hB)
      rw [hpre1, Measure.prod_apply hpre1m, Measure.prod_apply (hΦ₁ hA),
        ← lintegral_mul_const _ (measurable_measure_prodMk_left (hΦ₁ hA))]
      refine lintegral_congr fun ζ ↦ ?_
      let extU : (Fin N → ℝ) → ℕ → ℝ := fun v j ↦ if hj : j < N then v ⟨j, hj⟩ else 0
      have hdisj : Disjoint (Set.range (Fin.val : Fin N → ℕ)) (Set.range fun _ : Unit ↦ N) := by
        rw [Set.disjoint_left]
        rintro _ ⟨i, rfl⟩ ⟨_, hi⟩
        exact i.isLt.ne hi.symm
      have hsplit := infinitePi_map_pair_comp (fun _ : ℕ ↦ ν)
        (g := fun _ : Unit ↦ N) (fun a b _ ↦ Subsingleton.elim a b) hdisj
      let pickPair : (ℕ → ℝ) → (Fin N → ℝ) × ℝ := fun u ↦ (fun i ↦ u i.1, u N)
      have hpickPair : Measurable pickPair :=
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply N)
      have hpair_law : (Measure.infinitePi fun _ : ℕ ↦ ν).map pickPair =
          (Measure.infinitePi fun _ : Fin N ↦ ν).prod ν := by
        let fromUnit : (Fin N → ℝ) × (Unit → ℝ) → (Fin N → ℝ) × ℝ := fun q ↦ (q.1, q.2 ())
        have hfromUnit : Measurable fromUnit := measurable_fst.prodMk
          ((measurable_pi_apply ()).comp measurable_snd)
        let pairFun : (ℕ → ℝ) → (Fin N → ℝ) × (Unit → ℝ) :=
          fun u ↦ (fun i : Fin N ↦ u i.1, fun _ : Unit ↦ u N)
        have hpairFun : Measurable pairFun :=
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
            (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply N)
        have hcomp : pickPair = fromUnit ∘ pairFun := rfl
        rw [hcomp, ← Measure.map_map hfromUnit hpairFun, hsplit,
          show fromUnit = Prod.map id (fun q : Unit → ℝ ↦ q ()) from rfl,
          ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply ()), Measure.map_id,
          Measure.infinitePi_map_eval]
        congr 1
        exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
      let Sζ : Set (Fin N → ℝ) := {v | (ζ, fun k : Fin (N + 1) ↦
          walkOfArrows (fun y j ↦ discreteDir ε (ζ j y) (extU v j)) x k.1) ∈ A}
      have hextU : Measurable extU := measurable_pi_iff.mpr fun j ↦ by
        by_cases hj : j < N
        · simp only [extU, hj, ↓reduceDIte]
          exact measurable_pi_apply (⟨j, hj⟩ : Fin N)
        · simp only [extU, hj, ↓reduceDIte]; exact measurable_const
      have hSζ : MeasurableSet Sζ := by
        have hm : Measurable fun v : Fin N → ℝ ↦ (ζ, fun k : Fin (N + 1) ↦
            walkOfArrows (fun y j ↦ discreteDir ε (ζ j y) (extU v j)) x k.1) :=
          measurable_const.prodMk (measurable_pi_iff.mpr fun k ↦
            (measurable_walkOfArrows_single ε x k.1).comp (measurable_const.prodMk hextU))
        exact hm hA
      have hagree (u : ℕ → ℝ) : Φ₁ (ζ, u) = (ζ, fun k : Fin (N + 1) ↦
          walkOfArrows (fun y j ↦ discreteDir ε (ζ j y) (extU (fun i ↦ u i.1) j)) x k.1) := by
        ext1
        · rfl
        · funext k
          exact discreteWalkSingle_congr_lt
            (fun j hj ↦ by simp [extU, hj]) (Nat.lt_succ_iff.mp k.isLt)
      have hset1 : Prod.mk ζ ⁻¹' {p | Φ₁ p ∈ A ∧ p.2 N ∈ B} = pickPair ⁻¹' (Sζ ×ˢ B) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Sζ, pickPair, hagree u]
      have hset2 : Prod.mk ζ ⁻¹' (Φ₁ ⁻¹' A) = (fun u ↦ fun i : Fin N ↦ u i.1) ⁻¹' Sζ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Sζ, hagree u]
      rw [hset1, hset2, ← Measure.map_apply hpickPair (hSζ.prod hB), hpair_law, Measure.prod_prod,
        ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) hSζ,
        Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]
    have hmapπ₂ : (μ.prod (Measure.infinitePi fun _ : ℤ × ℕ ↦ ν)).map π₂ =
        ((μ.prod (Measure.infinitePi fun _ : ℤ × ℕ ↦ ν)).map Φ₂).prod
          (Measure.infinitePi fun _ : ℤ ↦ ν) := by
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      rw [Measure.map_apply hπ₂ (hA.prod hB), Measure.prod_prod, Measure.map_apply hΦ₂ hA]
      have hpre2 : π₂ ⁻¹' (A ×ˢ B) = {p | Φ₂ p ∈ A ∧ (fun y ↦ p.2 (y, N)) ∈ B} := rfl
      have hpre2m : MeasurableSet {p | Φ₂ p ∈ A ∧ (fun y ↦ p.2 (y, N)) ∈ B} :=
        hpre2 ▸ hπ₂ (hA.prod hB)
      rw [hpre2, Measure.prod_apply hpre2m, Measure.prod_apply (hΦ₂ hA),
        ← lintegral_mul_const _ (measurable_measure_prodMk_left (hΦ₂ hA))]
      refine lintegral_congr fun ζ ↦ ?_
      let extG : (ℤ × Fin N → ℝ) → ℤ × ℕ → ℝ :=
        fun v q ↦ if hq : q.2 < N then v (q.1, ⟨q.2, hq⟩) else 0
      let ePre : ℤ × Fin N → ℤ × ℕ := fun q ↦ (q.1, q.2.1)
      let gCol : ℤ → ℤ × ℕ := fun y ↦ (y, N)
      have hePre : Function.Injective ePre := fun a b h ↦ by
        simp only [ePre, Prod.mk.injEq] at h
        exact Prod.ext h.1 (Fin.ext h.2)
      have hgCol : Function.Injective gCol := fun a b h ↦ by
        simp only [gCol, Prod.mk.injEq] at h
        exact h.1
      have hdisj : Disjoint (Set.range ePre) (Set.range gCol) := by
        rw [Set.disjoint_left]
        rintro _ ⟨⟨y₁, i₁⟩, rfl⟩ ⟨y₂, hy⟩
        simp only [ePre, gCol, Prod.mk.injEq] at hy
        exact i₁.isLt.ne hy.2.symm
      have hsplit := infinitePi_map_pair_comp (fun _ : ℤ × ℕ ↦ ν) hgCol hdisj
      let pickPair : (ℤ × ℕ → ℝ) → (ℤ × Fin N → ℝ) × (ℤ → ℝ) :=
        fun u ↦ (fun q ↦ u (ePre q), fun y ↦ u (gCol y))
      have hpickPair : Measurable pickPair :=
        (measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (ePre q)).prodMk
          (measurable_pi_iff.mpr fun y ↦ measurable_pi_apply (gCol y))
      have hpair_law : (Measure.infinitePi fun _ : ℤ × ℕ ↦ ν).map pickPair =
          (Measure.infinitePi fun _ : ℤ × Fin N ↦ ν).prod (Measure.infinitePi fun _ : ℤ ↦ ν) := by
        rw [show pickPair = fun u ↦ (fun q ↦ u (ePre q), fun y ↦ u (gCol y)) from rfl, hsplit,
          Measure.map_infinitePi_infinitePi_of_inj hePre]
      let Sζ : Set (ℤ × Fin N → ℝ) := {v | (ζ, fun k : Fin (N + 1) ↦
          discreteWalkDet ε x (ζ, extG v) k.1) ∈ A}
      have hextG : Measurable extG := measurable_pi_iff.mpr fun q ↦ by
        by_cases hq : q.2 < N
        · simp only [extG, hq, ↓reduceDIte]
          exact measurable_pi_apply ((q.1, (⟨q.2, hq⟩ : Fin N)) : ℤ × Fin N)
        · simp only [extG, hq, ↓reduceDIte]; exact measurable_const
      have hSζ : MeasurableSet Sζ := by
        have hm : Measurable fun v : ℤ × Fin N → ℝ ↦ (ζ, fun k : Fin (N + 1) ↦
            discreteWalkDet ε x (ζ, extG v) k.1) :=
          measurable_const.prodMk (measurable_pi_iff.mpr fun k ↦
            (measurable_pi_apply k.1).comp ((measurable_discreteWalkDet ε x).comp
              (measurable_const.prodMk hextG)))
        exact hm hA
      have hagree (u : ℤ × ℕ → ℝ) : Φ₂ (ζ, u) = (ζ, fun k : Fin (N + 1) ↦
          discreteWalkDet ε x (ζ, extG (fun q ↦ u (ePre q))) k.1) := by
        ext1
        · rfl
        · funext k
          exact discreteWalkDet_congr_lt
            (fun y j hj ↦ by simp [extG, ePre, hj]) (Nat.lt_succ_iff.mp k.isLt)
      have hset1 : Prod.mk ζ ⁻¹' {p | Φ₂ p ∈ A ∧ (fun y ↦ p.2 (y, N)) ∈ B} =
          pickPair ⁻¹' (Sζ ×ˢ B) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Sζ, pickPair, gCol, hagree u]
      have hset2 : Prod.mk ζ ⁻¹' (Φ₂ ⁻¹' A) = (fun u ↦ fun q ↦ u (ePre q)) ⁻¹' Sζ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Sζ, hagree u]
      rw [hset1, hset2, ← Measure.map_apply hpickPair (hSζ.prod hB), hpair_law, Measure.prod_prod,
        ← Measure.map_apply (measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (ePre q)) hSζ,
        Measure.map_infinitePi_infinitePi_of_inj hePre]
    let step₁ : ((ℕ → ℤ → Bool) × (Fin (N + 1) → ℤ)) × ℝ →
        (ℕ → ℤ → Bool) × (Fin (N + 2) → ℤ) :=
      fun p ↦
        let y := p.1.2 ⟨N, Nat.lt_succ_self N⟩
        (p.1.1, Fin.snoc p.1.2 (y + discreteDir ε (p.1.1 N y) p.2))
    let step₂ : ((ℕ → ℤ → Bool) × (Fin (N + 1) → ℤ)) × (ℤ → ℝ) →
        (ℕ → ℤ → Bool) × (Fin (N + 2) → ℤ) :=
      fun p ↦ step₁ (p.1, p.2 (p.1.2 ⟨N, Nat.lt_succ_self N⟩))
    have hstep₁ : Measurable step₁ := by
      refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun k ↦ ?_)
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [Fin.snoc_last]
        have hy : Measurable fun p : ((ℕ → ℤ → Bool) × (Fin (N + 1) → ℤ)) × ℝ ↦
            p.1.2 ⟨N, Nat.lt_succ_self N⟩ :=
          (measurable_pi_apply (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))).comp
            (measurable_snd.comp measurable_fst)
        refine hy.add (measurable_eval_int''' hy (g := fun y p ↦
          discreteDir ε (p.1.1 N y) p.2) fun y ↦ ?_)
        have hb : Measurable fun p : ((ℕ → ℤ → Bool) × (Fin (N + 1) → ℤ)) × ℝ ↦ p.1.1 N y :=
          (measurable_pi_apply y).comp ((measurable_pi_apply N).comp
            (measurable_fst.comp measurable_fst))
        exact (measurable_discreteDir_uncurry ε).comp (hb.prodMk measurable_snd)
      · simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    have hstep₂ : Measurable step₂ := by
      refine hstep₁.comp (measurable_fst.prodMk (measurable_eval_int'''
        ((measurable_pi_apply (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))).comp
          (measurable_snd.comp measurable_fst))
        fun y ↦ (measurable_pi_apply y).comp measurable_snd))
    have hcomp₁ : (fun p : (ℕ → ℤ → Bool) × (ℕ → ℝ) ↦
        (p.1, fun k : Fin (N + 2) ↦
          walkOfArrows (fun y j ↦ discreteDir ε (p.1 j y) (p.2 j)) x k.1)) = step₁ ∘ π₁ := by
      ext p k
      · rfl
      · simp only [Function.comp_apply, step₁, π₁, Φ₁]
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp [walkOfArrows_succ]
        · simp
    have hcomp₂ : (fun p : (ℕ → ℤ → Bool) × (ℤ × ℕ → ℝ) ↦
        (p.1, fun k : Fin (N + 2) ↦ discreteWalkDet ε x p k.1)) = step₂ ∘ π₂ := by
      ext p k
      · rfl
      · simp only [Function.comp_apply, step₂, step₁, π₂, Φ₂]
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp [discreteWalkDet_def, walkOfArrows_succ]
        · simp
    rw [hcomp₁, hcomp₂, ← Measure.map_map hstep₁ hπ₁, ← Measure.map_map hstep₂ hπ₂,
      hmapπ₁, hmapπ₂, ← ih]
    ext S hS
    rw [Measure.map_apply hstep₁ hS, Measure.map_apply hstep₂ hS,
      Measure.prod_apply (hstep₁ hS), Measure.prod_apply (hstep₂ hS)]
    refine lintegral_congr fun q ↦ ?_
    let idx : ℤ := q.2 ⟨N, Nat.lt_succ_self N⟩
    have hslice : Prod.mk q ⁻¹' (step₂ ⁻¹' S) =
        (fun f : ℤ → ℝ ↦ f idx) ⁻¹' (Prod.mk q ⁻¹' (step₁ ⁻¹' S)) := rfl
    rw [hslice, ← Measure.map_apply (measurable_pi_apply idx) (measurable_prodMk_left (hstep₁ hS)),
      Measure.infinitePi_map_eval (fun _ : ℤ ↦ ν) idx]

private lemma prod_map_sigma_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℕ → Ω → ℤ → Bool} (hσ : ∀ n, Measurable (σ n))
    {ι : Type*} {U : ι → Ω → ℝ} (hU : ∀ i, Measurable (U i))
    (hU_unif : ∀ i, pdf.IsUniform (U i) (Set.Icc (0 : ℝ) 1) P)
    (hU_indep : iIndepFun U P)
    (hUσ_indep : IndepFun (fun ω i ↦ U i ω) (fun ω n ↦ σ n ω) P) :
    P.map (fun ω ↦ ((fun n ↦ σ n ω), (fun i ↦ U i ω))) =
      (P.map (fun ω n ↦ σ n ω)).prod
        (Measure.infinitePi fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  have := hU_indep.isProbabilityMeasure
  have hU_law : P.map (fun ω i ↦ U i ω) =
      Measure.infinitePi fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
    rw [hU_indep.map_fun_eq_infinitePi_map hU]
    congr 1
    funext i
    rw [(hU_unif i).map_eq, ProbabilityTheory.cond]
    simp [Real.volume_Icc]
  rw [hUσ_indep.symm.map_prod_eq_prod_map_map
    (measurable_pi_iff.mpr hσ).aemeasurable (measurable_pi_iff.mpr hU).aemeasurable, hU_law]

/-- **Single-clock vs site-indexed discrete walk equivalence**: if a single-clock discrete `ε`-walk
and a site-indexed discrete `ε`-walk share the same environment law and are each driven by i.i.d.
uniform variables independent of their environments, then their full trajectories in `ℕ → ℤ` are
identically distributed. -/
theorem identDistrib_discreteWalkSingle_discreteWalk
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (ε : ℝ)
    {σ₁ : ℕ → Ω₁ → ℤ → Bool} {σ₂ : ℕ → Ω₂ → ℤ → Bool}
    {U₁ : ℕ → Ω₁ → ℝ} {U₂ : ℤ × ℕ → Ω₂ → ℝ}
    (hσ₁ : ∀ n, Measurable (σ₁ n)) (hσ₂ : ∀ n, Measurable (σ₂ n))
    (hU₁ : ∀ n, Measurable (U₁ n)) (hU₂ : ∀ p, Measurable (U₂ p))
    (hσ_id : IdentDistrib (fun ω n ↦ σ₁ n ω) (fun ω n ↦ σ₂ n ω) P₁ P₂)
    (hU₁_unif : ∀ n, pdf.IsUniform (U₁ n) (Set.Icc (0 : ℝ) 1) P₁)
    (hU₂_unif : ∀ p, pdf.IsUniform (U₂ p) (Set.Icc (0 : ℝ) 1) P₂)
    (hU₁_indep : iIndepFun U₁ P₁) (hU₂_indep : iIndepFun U₂ P₂)
    (hU₁σ_indep : IndepFun (fun ω n ↦ U₁ n ω) (fun ω n ↦ σ₁ n ω) P₁)
    (hU₂σ_indep : IndepFun (fun ω p ↦ U₂ p ω) (fun ω n ↦ σ₂ n ω) P₂) (x : ℤ) :
    IdentDistrib (fun ω n ↦ discreteWalkSingle ε σ₁ U₁ x n ω)
      (fun ω n ↦ discreteWalk ε σ₂ U₂ x n ω) P₁ P₂ := by
  have := hU₁_indep.isProbabilityMeasure
  have := hU₂_indep.isProbabilityMeasure
  have hm₁ : Measurable fun ω n ↦ discreteWalkSingle ε σ₁ U₁ x n ω :=
    measurable_pi_iff.mpr fun n ↦ measurable_discreteWalkSingle ε hσ₁ hU₁ x n
  have hm₂ : Measurable fun ω n ↦ discreteWalk ε σ₂ U₂ x n ω :=
    measurable_pi_iff.mpr fun n ↦ measurable_discreteWalk ε hσ₂ hU₂ x n
  refine ⟨hm₁.aemeasurable, hm₂.aemeasurable, ?_⟩
  let det₁ : (ℕ → ℤ → Bool) × (ℕ → ℝ) → ℕ → ℤ :=
    fun p n ↦ walkOfArrows (fun y k ↦ discreteDir ε (p.1 k y) (p.2 k)) x n
  have hdet₁ : Measurable det₁ :=
    measurable_pi_iff.mpr fun n ↦ measurable_walkOfArrows_single ε x n
  have hcomp₁ : (fun ω n ↦ discreteWalkSingle ε σ₁ U₁ x n ω) =
      det₁ ∘ fun ω ↦ ((fun n ↦ σ₁ n ω), (fun n ↦ U₁ n ω)) := by
    ext ω n
    induction n with
    | zero => rfl
    | succ k ih => simp [det₁, discreteWalkSingle_succ, walkOfArrows_succ, ih]
  have hcomp₂ : (fun ω n ↦ discreteWalk ε σ₂ U₂ x n ω) =
      discreteWalkDet ε x ∘ fun ω ↦ ((fun n ↦ σ₂ n ω), (fun p ↦ U₂ p ω)) := by
    ext ω n
    rfl
  rw [hcomp₁, hcomp₂, ← Measure.map_map hdet₁
      ((measurable_pi_iff.mpr hσ₁).prodMk (measurable_pi_iff.mpr hU₁)),
    ← Measure.map_map (measurable_discreteWalkDet ε x)
      ((measurable_pi_iff.mpr hσ₂).prodMk (measurable_pi_iff.mpr hU₂)),
    prod_map_sigma_uniform hσ₁ hU₁ hU₁_unif hU₁_indep hU₁σ_indep,
    prod_map_sigma_uniform hσ₂ hU₂ hU₂_unif hU₂_indep hU₂σ_indep, hσ_id.map_eq]
  set μ := P₂.map fun ω n ↦ σ₂ n ω
  set ν := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let μ₁ := (μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map det₁
  let μ₂ := (μ.prod (Measure.infinitePi fun _ : ℤ × ℕ ↦ ν)).map (discreteWalkDet ε x)
  ext s hs
  refine MeasurableSpace.induction_on_inter generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) (fun t ht ↦ ?_) (fun t ht h ↦ ?_)
    (fun f hdf hfm h ↦ ?_) s hs
  · rw [measurableCylinders_nat] at ht
    simp only [Set.mem_iUnion, exists_prop, Set.mem_singleton_iff] at ht
    obtain ⟨N, S, hS, rfl⟩ := ht
    let projN : ((ℕ → ℤ → Bool) × (Fin (N + 1) → ℤ)) → (∀ i : Finset.Iic N, ℤ) :=
      fun q i ↦ q.2 ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩
    have hprojN : Measurable projN :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp measurable_snd
    have hpre₁ : (fun p : (ℕ → ℤ → Bool) × (ℕ → ℝ) ↦
          (p.1, fun k : Fin (N + 1) ↦ det₁ p k.1)) ⁻¹' (projN ⁻¹' S) =
        det₁ ⁻¹' cylinder (Finset.Iic N) S := rfl
    have hpre₂ : (fun p : (ℕ → ℤ → Bool) × (ℤ × ℕ → ℝ) ↦
          (p.1, fun k : Fin (N + 1) ↦ discreteWalkDet ε x p k.1)) ⁻¹' (projN ⁻¹' S) =
        discreteWalkDet ε x ⁻¹' cylinder (Finset.Iic N) S := rfl
    rw [show μ₁ (cylinder (Finset.Iic N) S) = (μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν))
        (det₁ ⁻¹' cylinder (Finset.Iic N) S) from Measure.map_apply hdet₁ hS.cylinder,
      show μ₂ (cylinder (Finset.Iic N) S) = (μ.prod (Measure.infinitePi fun _ : ℤ × ℕ ↦ ν))
        (discreteWalkDet ε x ⁻¹' cylinder (Finset.Iic N) S) from
        Measure.map_apply (measurable_discreteWalkDet ε x) hS.cylinder,
      ← hpre₁, ← hpre₂]
    have hmΦ₁ : Measurable fun p : (ℕ → ℤ → Bool) × (ℕ → ℝ) ↦
        (p.1, fun k : Fin (N + 1) ↦ det₁ p k.1) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k.1).comp hdet₁)
    have hmΦ₂ : Measurable fun p : (ℕ → ℤ → Bool) × (ℤ × ℕ → ℝ) ↦
        (p.1, fun k : Fin (N + 1) ↦ discreteWalkDet ε x p k.1) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun k ↦
        (measurable_pi_apply k.1).comp (measurable_discreteWalkDet ε x))
    rw [← Measure.map_apply hmΦ₁ (hprojN hS), ← Measure.map_apply hmΦ₂ (hprojN hS),
      identDistrib_prefix_single_vs_grid ε x N]
  · rw [measure_compl ht (measure_ne_top _ _), measure_compl ht (measure_ne_top _ _),
      measure_univ, measure_univ, h]
  · simp_rw [measure_iUnion hdf hfm, h]

private lemma indepFun_uniform_sigmaEnv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℝ≥0 → Ω → ℤ → Bool} {U : ℕ → Ω → ℝ} {M : Ω → Measure ℝ≥0}
    (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω))
    (hUMη_indep : IndepFun (fun ω n ↦ U n ω) (fun ω ↦ (M ω, fun t ↦ η t ω)) P) :
    IndepFun (fun ω n ↦ U n ω) (fun ω n ↦ sigmaEnv η M n ω) P := by
  let extract : (Measure ℝ≥0 × (ℝ≥0 → ℤ → Bool)) → (ℕ → ℤ → Bool) :=
    fun p n ↦ evalDyadicLim (fun q ↦ p.2 (dyadicGrid q)) ((p.1.occurrenceTime n).toNNReal)
  have hextract : Measurable extract := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    have hg : Measurable fun p : Measure ℝ≥0 × (ℝ≥0 → ℤ → Bool) ↦ fun q ↦ p.2 (dyadicGrid q) :=
      measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply (dyadicGrid q)).comp measurable_snd
    exact measurable_evalDyadicLim.comp
      (hg.prodMk ((Measure.measurable_occurrenceTime n).comp measurable_fst).ennreal_toNNReal)
  have heq : (fun ω n ↦ sigmaEnv η M n ω) = extract ∘ fun ω ↦ (M ω, fun t ↦ η t ω) := by
    ext ω n z
    simp only [extract, Function.comp_apply, sigmaEnv_def, poissonOccTime_def]
    rw [evalDyadicLim_dyadicGrid_of_isRightContinuous (hη_rc ω)]
  rw [heq]
  exact hUMη_indep.comp measurable_id hextract

/-- **Distributional equality of the jump-embedded continuous walk**: for a unit-rate Poisson
process `M` independent of `U` and a right-continuous environment `η`, `contJumpWalk` started at
`x` has the same distribution in `ℕ → ℤ` as the discrete-time `ε`-walk started at `x` on
`\sigma_n = \eta_{T_n}` (against any independent grid of uniforms `U_grid`). -/
theorem identDistrib_contJumpWalk_eq_discreteWalk
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (ε : ℝ)
    {η : ℝ≥0 → Ω₁ → ℤ → Bool} {U : ℕ → Ω₁ → ℝ} {M : Ω₁ → Measure ℝ≥0}
    {σ : ℕ → Ω₂ → ℤ → Bool} {U_grid : ℤ × ℕ → Ω₂ → ℝ}
    (hη_meas : ∀ t, Measurable (η t)) (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω))
    (hU_meas : ∀ n, Measurable (U n)) (hU_unif : ∀ n, pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P₁)
    (hU_indep : iIndepFun U P₁) (hM : IsPoissonRandomMeasure P₁ M nnvolume)
    (hUMη_indep : IndepFun (fun ω n ↦ U n ω) (fun ω ↦ (M ω, fun t ↦ η t ω)) P₁)
    (hσ_meas : ∀ n, Measurable (σ n)) (hU_grid_meas : ∀ p, Measurable (U_grid p))
    (hσ_id : IdentDistrib (fun ω n ↦ sigmaEnv η M n ω) (fun ω n ↦ σ n ω) P₁ P₂)
    (hU_grid_unif : ∀ p, pdf.IsUniform (U_grid p) (Set.Icc (0 : ℝ) 1) P₂)
    (hU_grid_indep : iIndepFun U_grid P₂)
    (hU_grid_σ_indep : IndepFun (fun ω p ↦ U_grid p ω) (fun ω n ↦ σ n ω) P₂) (x : ℤ) :
    IdentDistrib (fun ω n ↦ contJumpWalk ε η U M x n ω)
      (fun ω n ↦ discreteWalk ε σ U_grid x n ω) P₁ P₂ := by
  have hid := identDistrib_discreteWalkSingle_discreteWalk ε
    (measurable_sigmaEnv hη_meas hη_rc hM.measurable) hσ_meas hU_meas hU_grid_meas
    hσ_id hU_unif hU_grid_unif hU_indep hU_grid_indep
    (indepFun_uniform_sigmaEnv hη_rc hUMη_indep) hU_grid_σ_indep x
  have hae : (fun ω n ↦ contJumpWalk ε η U M x n ω) =ᵐ[P₁]
      fun ω n ↦ discreteWalkSingle ε (sigmaEnv η M) U x n ω := by
    filter_upwards [ae_contWalk_path_properties ε η U hM x] with ω ⟨_, _, _, _, _, hjump, _, _, _⟩
    ext n
    rw [hjump n, contWalkAtJump_eq_discreteWalkSingle]
  exact (IdentDistrib.of_ae_eq hid.aemeasurable_fst hae.symm).symm.trans hid

/-- **Shifted occurrence-time distributional identity**:
`(X^{x,ε}_{T_n})_{n ∈ ℕ} =^{(d)} (\widetilde{X}^{x,ε}_{n + 1})_{n ∈ ℕ}`. -/
theorem identDistrib_contWalk_occurrenceTime_eq_succ
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} (ε : ℝ)
    {η : ℝ≥0 → Ω₁ → ℤ → Bool} {U : ℕ → Ω₁ → ℝ} {M : Ω₁ → Measure ℝ≥0}
    {σ : ℕ → Ω₂ → ℤ → Bool} {U_grid : ℤ × ℕ → Ω₂ → ℝ}
    (hη_meas : ∀ t, Measurable (η t)) (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω))
    (hU_meas : ∀ n, Measurable (U n)) (hU_unif : ∀ n, pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P₁)
    (hU_indep : iIndepFun U P₁) (hM : IsPoissonRandomMeasure P₁ M nnvolume)
    (hUMη_indep : IndepFun (fun ω n ↦ U n ω) (fun ω ↦ (M ω, fun t ↦ η t ω)) P₁)
    (hσ_meas : ∀ n, Measurable (σ n)) (hU_grid_meas : ∀ p, Measurable (U_grid p))
    (hσ_id : IdentDistrib (fun ω n ↦ sigmaEnv η M n ω) (fun ω n ↦ σ n ω) P₁ P₂)
    (hU_grid_unif : ∀ p, pdf.IsUniform (U_grid p) (Set.Icc (0 : ℝ) 1) P₂)
    (hU_grid_indep : iIndepFun U_grid P₂)
    (hU_grid_σ_indep : IndepFun (fun ω p ↦ U_grid p ω) (fun ω n ↦ σ n ω) P₂) (x : ℤ) :
    IdentDistrib (fun ω n ↦ contWalk ε η U M x (poissonOccTime M n ω) ω)
      (fun ω n ↦ discreteWalk ε σ U_grid x (n + 1) ω) P₁ P₂ := by
  let shiftIdx : (ℕ → ℤ) → (ℕ → ℤ) := fun w n ↦ w (n + 1)
  have hshiftIdx : Measurable shiftIdx := measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)
  exact (identDistrib_contJumpWalk_eq_discreteWalk ε hη_meas hη_rc hU_meas hU_unif hU_indep hM
    hUMη_indep hσ_meas hU_grid_meas hσ_id hU_grid_unif hU_grid_indep hU_grid_σ_indep x).comp
    hshiftIdx

private lemma isUniform_comp_infinitePi {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {π : Ω → ι → unitInterval}
    (hmp : MeasurePreserving π P (Measure.infinitePi fun _ : ι ↦ (volume : Measure unitInterval)))
    (p : ι) :
    pdf.IsUniform (fun ω ↦ (π ω p : ℝ)) (Set.Icc (0 : ℝ) 1) P := by
  have hm : Measurable fun ω ↦ (π ω p : ℝ) :=
    measurable_subtype_coe.comp ((measurable_pi_apply p).comp hmp.measurable)
  refine ⟨hm.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ (π ω p : ℝ)) =
      ((↑) : unitInterval → ℝ) ∘ (fun w : ι → unitInterval ↦ w p) ∘ π := rfl
  rw [hcomp, ← Measure.map_map measurable_subtype_coe ((measurable_pi_apply p).comp hmp.measurable),
    ← Measure.map_map (measurable_pi_apply p) hmp.measurable, hmp.map_eq,
    Measure.infinitePi_map_eval, unitInterval.measurePreserving_coe.map_eq,
    ProbabilityTheory.cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]

private lemma iIndepFun_comp_infinitePi {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {π : Ω → ι → unitInterval}
    (hmp : MeasurePreserving π P (Measure.infinitePi fun _ : ι ↦ (volume : Measure unitInterval))) :
    iIndepFun (fun p ω ↦ (π ω p : ℝ)) P := by
  have : IsProbabilityMeasure P := ⟨by
    have hpre := hmp.measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    simpa using hpre⟩
  have hm : ∀ p, Measurable fun ω ↦ (π ω p : ℝ) := fun p ↦
    measurable_subtype_coe.comp ((measurable_pi_apply p).comp hmp.measurable)
  have hi : iIndepFun (fun p (w : ι → unitInterval) ↦ (w p : ℝ))
      (Measure.infinitePi fun _ : ι ↦ (volume : Measure unitInterval)) :=
    iIndepFun_infinitePi fun _ ↦ measurable_subtype_coe
  have hin : ∀ p, Measurable fun w : ι → unitInterval ↦ (w p : ℝ) := fun p ↦
    measurable_subtype_coe.comp (measurable_pi_apply p)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  have hcomp : (fun ω p ↦ (π ω p : ℝ)) = (fun (w : ι → unitInterval) p ↦ (w p : ℝ)) ∘ π := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_iff.mpr hin) hmp.measurable, hmp.map_eq,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hin).mp hi]
  congr 1
  funext p
  have hp_eq : (fun ω ↦ (π ω p : ℝ)) = (fun w : ι → unitInterval ↦ (w p : ℝ)) ∘ π := rfl
  rw [hp_eq, ← Measure.map_map (hin p) hmp.measurable, hmp.map_eq]

/-- **Counterexample to the unshifted occurrence-time identity**:
`(X^0_{T_n})_{n ∈ ℕ} =^{(d)} (\widetilde{X}^0_n)_{n ∈ ℕ}` fails on the stationary, reversible,
right-continuous constant all-occupied environment at `ε = 0`, `x = 0`, because
`\widetilde{X}^0_0 = 0` deterministically whereas `X^0_{T_0} ∈ {-1, 1}` almost surely. -/
theorem erratum_contWalk_sampled_unshifted_ne :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (η : ℝ≥0 → Ω → ℤ → Bool) (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0)
      (U_grid : ℤ × ℕ → Ω → ℝ),
      (∀ t, Measurable (η t)) ∧ (∀ ω, IsRightContinuous (fun t ↦ η t ω)) ∧
      IsStationaryContEnv P η ∧ IsReversibleContEnv P η ∧
      (∀ n, Measurable (U n)) ∧ (∀ n, pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P) ∧
      iIndepFun U P ∧ IsPoissonRandomMeasure P M nnvolume ∧
      IndepFun (fun ω n ↦ U n ω) (fun ω ↦ (M ω, fun t ↦ η t ω)) P ∧
      IndepFun M (fun ω t ↦ η t ω) P ∧
      (∀ p, Measurable (U_grid p)) ∧
      (∀ p, pdf.IsUniform (U_grid p) (Set.Icc (0 : ℝ) 1) P) ∧
      iIndepFun U_grid P ∧
      IndepFun (fun ω p ↦ U_grid p ω) (fun ω n ↦ sigmaEnv η M n ω) P ∧
      ¬ IdentDistrib (fun ω n ↦ contWalk 0 η U M 0 (poissonOccTime M n ω) ω)
          (fun ω n ↦ discreteWalk 0 (sigmaEnv η M) U_grid 0 n ω) P P := by
  let Ω₁ := (ℕ → unitInterval) × (ℤ × ℕ → unitInterval)
  let Ω₂ := ℕ → ℝ≥0
  let Ω := Ω₁ × Ω₂
  let Q₁ : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ ↦ (volume : Measure unitInterval)
  let Q₂ : Measure (ℤ × ℕ → unitInterval) :=
    Measure.infinitePi fun _ ↦ (volume : Measure unitInterval)
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let Q_exp : Measure Ω₂ := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  have : IsProbabilityMeasure Q_exp := inferInstance
  let P₁ : Measure Ω₁ := Q₁.prod Q₂
  let P : Measure Ω := P₁.prod Q_exp
  let η : ℝ≥0 → Ω → ℤ → Bool := fun _ _ _ ↦ true
  let U : ℕ → Ω → ℝ := fun n ω ↦ (ω.1.1 n : ℝ)
  let U_grid : ℤ × ℕ → Ω → ℝ := fun p ω ↦ (ω.1.2 p : ℝ)
  let M : Ω → Measure ℝ≥0 := fun ω ↦ renewalArrivalMeasure (fun n (w : Ω₂) ↦ w n) ω.2
  have hη_meas : ∀ t, Measurable (η t) := fun _ ↦ measurable_const
  have hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω) := fun _ ↦ IsRightContinuous.const
  have hη_stat : IsStationaryContEnv P η := fun t x ↦
    IdentDistrib.refl
      (measurable_const : Measurable fun _ : Ω ↦ contEnvShift t x (fun _ _ ↦ true)).aemeasurable
  have hη_rev : IsReversibleContEnv P η := fun T _ ↦
    IdentDistrib.refl
      (measurable_const : Measurable fun _ : Ω ↦ contEnvRev T (fun _ _ ↦ true)).aemeasurable
  have hU_meas : ∀ n, Measurable (U n) := fun n ↦
    measurable_subtype_coe.comp ((measurable_pi_apply n).comp (measurable_fst.comp measurable_fst))
  have hU_grid_meas : ∀ p, Measurable (U_grid p) := fun p ↦
    measurable_subtype_coe.comp ((measurable_pi_apply p).comp (measurable_snd.comp measurable_fst))
  have hM_meas : Measurable M :=
    (measurable_renewalArrivalMeasure fun n ↦ measurable_pi_apply n).comp measurable_snd
  have mp_u1 : MeasurePreserving (fun ω : Ω ↦ ω.1.1) P Q₁ :=
    measurePreserving_fst.comp measurePreserving_fst
  have mp_u2 : MeasurePreserving (fun ω : Ω ↦ ω.1.2) P Q₂ :=
    measurePreserving_snd.comp measurePreserving_fst
  have hU_unif : ∀ n, pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P :=
    isUniform_comp_infinitePi mp_u1
  have hU_grid_unif : ∀ p, pdf.IsUniform (U_grid p) (Set.Icc (0 : ℝ) 1) P :=
    isUniform_comp_infinitePi mp_u2
  have hU_indep : iIndepFun U P := iIndepFun_comp_infinitePi mp_u1
  have hU_grid_indep : iIndepFun U_grid P := iIndepFun_comp_infinitePi mp_u2
  have hM : IsPoissonRandomMeasure P M nnvolume := by
    have hP2 : IsPoissonRandomMeasure Q_exp (renewalArrivalMeasure fun n (w : Ω₂) ↦ w n)
        (ENNReal.ofReal 1 • nnvolume) := by
      refine isPoissonRandomMeasure_renewalArrivalMeasure zero_lt_one
        (fun n ↦ measurable_pi_apply n) (iIndepFun_eval_infinitePi _) fun n ↦ ?_
      refine ⟨measurable_coe_nnreal_real.comp_aemeasurable (measurable_pi_apply n).aemeasurable, ?_⟩
      have hcomp_exp : (fun ω : Ω₂ ↦ (ω n : ℝ)) = NNReal.toReal ∘ (fun ω : Ω₂ ↦ ω n) := rfl
      rw [hcomp_exp, ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply n),
        Measure.infinitePi_map_eval, nnrealExpMeasure_def,
        Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
      refine (Measure.map_congr ?_).trans Measure.map_id
      filter_upwards [ae_pos_expMeasure (1 : ℝ)] with x hx
      exact Real.coe_toNNReal x hx.le
    have hP2' :
        IsPoissonRandomMeasure Q_exp (renewalArrivalMeasure fun n (w : Ω₂) ↦ w n) nnvolume := by
      simpa using hP2
    have hm_ren : Measurable fun w : Ω₂ ↦ renewalArrivalMeasure (fun n (w' : Ω₂) ↦ w' n) w :=
      measurable_renewalArrivalMeasure fun n ↦ measurable_pi_apply n
    have hid_M : IdentDistrib (fun w : Ω₂ ↦ renewalArrivalMeasure (fun n (w' : Ω₂) ↦ w' n) w)
        M Q_exp P := by
      refine ⟨hm_ren.aemeasurable, hM_meas.aemeasurable, ?_⟩
      change Q_exp.map _ = P.map (_ ∘ Prod.snd)
      rw [← Measure.map_map hm_ren measurable_snd, measurePreserving_snd.map_eq]
    exact hP2'.of_identDistrib hM_meas hid_M
  have hUMη_indep : IndepFun (fun ω n ↦ U n ω) (fun ω ↦ (M ω, fun t ↦ η t ω)) P := by
    have hfst : IndepFun (fun ω : Ω ↦ ω.1) (fun ω : Ω ↦ ω.2) P :=
      indepFun_prod measurable_id measurable_id
    have hind_fst_snd : IndepFun (fun ω : Ω ↦ ω.1.1) (fun ω : Ω ↦ ω.2) P :=
      hfst.comp measurable_fst measurable_id
    let f₁ : (ℕ → unitInterval) → (ℕ → ℝ) := fun w n ↦ (w n : ℝ)
    let f₂ : Ω₂ → (Measure ℝ≥0 × (ℝ≥0 → ℤ → Bool)) :=
      fun w ↦ (renewalArrivalMeasure (fun n w' ↦ w' n) w, fun _ _ ↦ true)
    have hf₁ : Measurable f₁ := measurable_pi_iff.mpr fun _ ↦ measurable_subtype_coe.comp
      (measurable_pi_apply _)
    have hf₂ : Measurable f₂ :=
      (measurable_renewalArrivalMeasure fun n ↦ measurable_pi_apply n).prodMk measurable_const
    exact hind_fst_snd.comp hf₁ hf₂
  have hMη_indep : IndepFun M (fun ω t ↦ η t ω) P :=
    indepFun_const_right M (fun (_ : ℝ≥0) (_ : ℤ) ↦ true)
  have hU_grid_σ_indep : IndepFun (fun ω p ↦ U_grid p ω) (fun ω n ↦ sigmaEnv η M n ω) P :=
    indepFun_const_right (fun ω p ↦ U_grid p ω) (fun (_ : ℕ) (_ : ℤ) ↦ true)
  refine ⟨Ω, inferInstance, P, η, U, M, U_grid, hη_meas, hη_rc, hη_stat, hη_rev,
    hU_meas, hU_unif, hU_indep, hM, hUMη_indep, hMη_indep, hU_grid_meas, hU_grid_unif,
    hU_grid_indep, hU_grid_σ_indep, fun hid ↦ ?_⟩
  have hid0 : IdentDistrib (fun ω ↦ contWalk 0 η U M 0 (poissonOccTime M 0 ω) ω)
      (fun ω ↦ discreteWalk 0 (sigmaEnv η M) U_grid 0 0 ω) P P :=
    hid.comp (measurable_pi_apply 0)
  have hrhs : P {ω | discreteWalk 0 (sigmaEnv η M) U_grid 0 0 ω = 0} = 1 := by
    simp [measure_univ]
  have hlhs_1 : P {ω | contWalk 0 η U M 0 (poissonOccTime M 0 ω) ω = 0} = 1 := by
    change P ((fun ω ↦ contWalk 0 η U M 0 (poissonOccTime M 0 ω) ω) ⁻¹' {0}) = 1
    rw [hid0.measure_mem_eq (measurableSet_singleton (0 : ℤ))]
    exact hrhs
  have hlhs_0 : P {ω | contWalk 0 η U M 0 (poissonOccTime M 0 ω) ω = 0} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_contWalk_path_properties 0 η U hM 0] with ω ⟨_, _, _, _, _, _, _, hat, _⟩
    change contWalk 0 η U M 0 (poissonOccTime M 0 ω) ω ≠ 0
    rw [(hat 0).2, contWalkAtJump_zero, zero_add]
    rcases discreteDir_mem_pair 0 (η (poissonOccTime M 0 ω) ω 0) (U 0 ω) with h1 | h1 <;> omega
  rw [hlhs_0] at hlhs_1
  exact zero_ne_one hlhs_1

end CouplingAndErratum2

end Papers.arxiv_2210_10427
