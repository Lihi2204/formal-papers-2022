/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2209_02240.Prelims
public import Papers.arxiv_2209_02240.SchattenLp

import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MutualInformation
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Sample Complexity Lower Bounds for Quantum State Tomography (Lemma 2.2)

This module proves the lower-bound half of Lemma 2.2 (`HHJ`, Haah–Harrow–Ji–Wu–Yu 2016)
unconditionally under standard Lean axioms, using `CslibFrontier`'s Holevo bound
(`Cslib.Quantum.mutualInfo_measureDensity_le_holevoInformation`), Fano's inequality
(`Cslib.Probability.PMF.conditionalEntropy_le_one_add_mul_logb`), and elementary finite-set
Rademacher/Gilbert–Varshamov packings:

* **Full-rank trace-distance lower bound**: any `n`-copy tomography protocol on `Fin d` (`d ≥ 2`)
  achieving trace-norm error `≤ ε` with probability `≥ 2/3` requires `n ≥ Ω(d² / ε²)`.
* **Rank-`≤ r` infidelity lower bound**: any `n`-copy tomography protocol on `Fin d` (`d ≥ 2`,
  `1 ≤ r ≤ d`) achieving fidelity `≥ 1 - δ` on all rank-`≤ r` states with probability `≥ 2/3`
  requires `n ≥ Ω(d r / δ)`.

## Main results

* `Papers.arxiv_2209_02240.lemma_2_2_hhj_lower_trace`: `Ω(d² / ε²)` trace-distance lower bound.
* `Papers.arxiv_2209_02240.lemma_2_2_hhj_lower_infidelity`: `Ω(d r / δ)` rank-`≤ r` infidelity
  lower bound.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum Cslib.Probability.PMF MeasureTheory Metric
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

/-! ### Holevo–Fano packing master lemma and two-state Helstrom bound -/

section HolevoFano

/-- **Holevo–Fano packing lower bound**: if an `n`-copy tomography protocol `P` distinguishes a
finite family of `M ≥ 2` density matrices `ρ : Fin M → Matrix ι ι ℂ` via pairwise-disjoint
predicates `Q k` with success probability `≥ 2/3` on every `ρ k`, then
`(2/3) * log₂ M - 1 ≤ holevoInformation (uniform (Fin M)) (fun k => ρ k^{⊗ n})`. -/
theorem fano_holevo_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {M n : ℕ} (hM : 2 ≤ M)
    (ρ : Fin M → Matrix ι ι ℂ) (hρ : ∀ k, IsDensityMatrix (ρ k))
    (P : TomographyProtocol ι n) (Q : Fin M → Matrix ι ι ℂ → Prop)
    (hdisj : ∀ k₁ k₂ σ, Q k₁ σ → Q k₂ σ → k₁ = k₂)
    (hsucc : ∀ k, (2 : ℝ) / 3 ≤ P.successProb (ρ k) (Q k)) :
    (2 : ℝ) / 3 * Real.logb 2 (M : ℝ) - 1 ≤
      holevoInformation (@uniformOfFintype (Fin M) _ ⟨⟨0, by omega⟩⟩)
        (fun k => tensorPowerState n (ρ k)) := by
  classical
  let _ : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  let _ := P.fintypeOutcome
  let p : PMF (Fin M) := uniformOfFintype (Fin M)
  let ρn : Fin M → Matrix (Fin n → ι) (Fin n → ι) ℂ := fun k => tensorPowerState n (ρ k)
  have hρn : ∀ k, IsDensityMatrix (ρn k) := fun k => isDensityMatrix_tensorPowerState n (hρ k)
  let joint : PMF (Fin M × P.Outcome) :=
    p.bind fun k => (P.povm.measureDensity (ρn k) (hρn k)).map (k, ·)
  have hholevo : mutualInfo joint ≤ holevoInformation p ρn :=
    mutualInfo_measureDensity_le_holevoInformation p hρn P.povm
  -- Swap coordinates so jointSwap : PMF (P.Outcome × Fin M) has snd = Fin M
  let jointSwap : PMF (P.Outcome × Fin M) := joint.map Prod.swap
  have hmi_eq : mutualInfo jointSwap = mutualInfo joint := by
    have h1 := mutualInfo_map joint Prod.snd Prod.fst
    have h2 := mutualInfo_map joint Prod.fst Prod.snd
    have hjs : joint.map (fun z => (z.2, z.1)) = jointSwap := rfl
    have hj : joint.map (fun z => (z.1, z.2)) = joint := by
      have hid : (fun z : Fin M × P.Outcome => (z.1, z.2)) = id := funext fun ⟨_, _⟩ => rfl
      rw [hid, PMF.map_id]
    have hent_swap : entropy jointSwap = entropy joint :=
      entropy_map_of_injective joint Prod.swap_injective
    rw [← hjs, h1, hjs, hent_swap]
    rw [← hj, h2, hj]
    ring
  have hsnd_eq : jointSwap.map Prod.snd = p := by
    calc jointSwap.map Prod.snd
        = joint.map (Prod.snd ∘ Prod.swap) := PMF.map_comp Prod.swap joint Prod.snd
      _ = joint.map Prod.fst := rfl
      _ = p.bind (fun k => ((P.povm.measureDensity (ρn k) (hρn k)).map (k, ·)).map Prod.fst) :=
          PMF.map_bind p _ Prod.fst
      _ = p.bind PMF.pure := by
          congr 1; funext k
          rw [PMF.map_comp]
          exact PMF.map_const _ k
      _ = p := PMF.bind_pure p
  -- Define decoder g : P.Outcome → Fin M picking the unique k with Q k (P.estimate a)
  let g : P.Outcome → Fin M := fun a =>
    if h : ∃ k : Fin M, Q k (P.estimate a) then Classical.choose h else ⟨0, by omega⟩
  have hg_ok : ∀ (k : Fin M) (a : P.Outcome), Q k (P.estimate a) → g a = k := by
    intro k a hq
    have hex : ∃ k', Q k' (P.estimate a) := ⟨k, hq⟩
    simp only [g, hex, ↓reduceDIte]
    exact hdisj _ k (P.estimate a) (Classical.choose_spec hex) hq
  -- Apply Fano's inequality from CslibFrontier
  have hfano := conditionalEntropy_le_one_add_mul_logb jointSwap g
  have herr_le : (jointSwap.toOuterMeasure {z | g z.1 ≠ z.2}).toReal ≤ 1 / 3 := by
    -- Compute probability of error = 1 - ∑_k p(k) * Pr[g(a) = k | k]
    have hprob_sum : (jointSwap.toOuterMeasure {z | g z.1 ≠ z.2}).toReal =
        ∑ z : P.Outcome × Fin M, if g z.1 ≠ z.2 then (jointSwap z).toReal else 0 := by
      rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
      · intro z _
        simp only [Set.indicator_apply]
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top
    have htotal : ∑ z : P.Outcome × Fin M, (jointSwap z).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top _ _)]
      have hts := jointSwap.tsum_coe
      rw [tsum_fintype] at hts
      rw [hts, ENNReal.toReal_one]
    have hcompl : (∑ z : P.Outcome × Fin M, if g z.1 ≠ z.2 then (jointSwap z).toReal else 0) +
        (∑ z : P.Outcome × Fin M, if g z.1 = z.2 then (jointSwap z).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      convert htotal using 1
      refine Finset.sum_congr rfl fun z _ => by by_cases h : g z.1 = z.2 <;> simp [h]
    have hcorr_ge : (2 : ℝ) / 3 ≤
        ∑ z : P.Outcome × Fin M, if g z.1 = z.2 then (jointSwap z).toReal else 0 := by
      rw [Fintype.sum_prod_type_right]
      have hterm : ∀ k : Fin M,
          ((1 : ℝ) / (M : ℝ)) * ((2 : ℝ) / 3) ≤
            ∑ a : P.Outcome, if g a = k then (jointSwap (a, k)).toReal else 0 := by
        intro k
        have hj_apply : ∀ a : P.Outcome,
            (jointSwap (a, k)).toReal =
              ((1 : ℝ) / (M : ℝ)) * P.povm.densityProb (ρn k) a := by
          intro a
          have h1 : jointSwap (a, k) = joint (k, a) := by
            simp only [jointSwap, PMF.map_apply]
            rw [tsum_eq_single (k, a)]
            · simp
            · rintro ⟨k', a'⟩ hne
              have hne' : (a, k) ≠ (a', k') := fun h =>
                hne (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)
              simp [hne']
          have h2 : joint (k, a) =
              p k * (P.povm.measureDensity (ρn k) (hρn k) a) := by
            simp only [joint, PMF.bind_apply, PMF.map_apply]
            rw [tsum_eq_single k]
            · congr 1
              rw [tsum_eq_single a]
              · simp
              · intro a' ha'; simp [Ne.symm ha']
            · intro k' hk'
              simp [Ne.symm hk']
          rw [h1, h2, ENNReal.toReal_mul]
          have hp_val : (p k).toReal = (1 : ℝ) / (M : ℝ) := by
            simp [p, uniformOfFintype_apply, one_div]
          have hm_val : ((P.povm.measureDensity (ρn k) (hρn k)) a).toReal =
              P.povm.densityProb (ρn k) a := by
            rw [POVM.measureDensity_apply, ENNReal.toReal_ofReal
              (POVM.densityProb_nonneg P.povm (hρn k).posSemidef a)]
          rw [hp_val, hm_val]
        calc ((1 : ℝ) / (M : ℝ)) * ((2 : ℝ) / 3)
            ≤ ((1 : ℝ) / (M : ℝ)) * P.successProb (ρ k) (Q k) :=
              mul_le_mul_of_nonneg_left (hsucc k) (by positivity)
          _ = ∑ a : P.Outcome,
                if Q k (P.estimate a) then ((1 : ℝ) / (M : ℝ)) * P.povm.densityProb (ρn k) a
                else 0 := by
              classical
              simp only [TomographyProtocol.successProb_eq, Finset.mul_sum, ρn]
              refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
          _ ≤ ∑ a : P.Outcome, if g a = k then (jointSwap (a, k)).toReal else 0 := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [hj_apply a]
              by_cases hq : Q k (P.estimate a)
              · simp [hq, hg_ok k a hq]
              · simp only [hq, ↓reduceIte]
                split_ifs
                · exact mul_nonneg (by positivity)
                    (POVM.densityProb_nonneg P.povm (hρn k).posSemidef a)
                · exact le_rfl
      calc (2 : ℝ) / 3
          = ∑ _k : Fin M, ((1 : ℝ) / (M : ℝ)) * ((2 : ℝ) / 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hMne : (M : ℝ) ≠ 0 := by positivity
            field_simp [hMne]
        _ ≤ ∑ k : Fin M, ∑ a : P.Outcome, if g a = k then (jointSwap (a, k)).toReal else 0 :=
            Finset.sum_le_sum fun k _ => hterm k
    rw [hprob_sum]; linarith
  have hlog_nn : 0 ≤ Real.logb 2 (M : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ M))
  have hcond_le : conditionalEntropy jointSwap ≤ 1 + (1 / 3) * Real.logb 2 (M : ℝ) := by
    have h1 : (jointSwap.toOuterMeasure {z | g z.1 ≠ z.2}).toReal *
        Real.logb 2 (Fintype.card (Fin M) : ℝ) ≤ (1 / 3) * Real.logb 2 (M : ℝ) := by
      rw [Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right herr_le hlog_nn
    linarith [hfano, h1]
  have hent_p : entropy (jointSwap.map Prod.snd) = Real.logb 2 (M : ℝ) := by
    rw [hsnd_eq, show p = uniformOfFintype (Fin M) from rfl, entropy_uniform, Fintype.card_fin]
  have hmi_swap := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy jointSwap
  rw [hmi_eq, hent_p] at hmi_swap
  linarith

/-- Reindexing both rows and columns by a bijection preserves `rootFidelity` on PSD matrices. -/
private theorem rootFidelity_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity (Matrix.reindex e e ρ) (Matrix.reindex e e σ) = rootFidelity ρ σ := by
  let V : Matrix κ ι ℂ := Matrix.of fun i j => if e.symm i = j then 1 else 0
  have hVhV : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · simp [V, eq_comm]
    · intro k _ hk
      simp [V, show e.symm k ≠ i from fun h => hk (by rw [← h, Equiv.apply_symm_apply])]
    · simp
  have hVVh : V * Vᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp [V, eq_comm]
    · intro k _ hk; simp [V, Ne.symm hk]
    · simp
  have hconj : ∀ A : Matrix ι ι ℂ, V * A * Vᴴ = Matrix.reindex e e A := by
    intro A
    ext i j
    rw [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)]
      · simp [V]
      · intro k _ hk; simp [V, Ne.symm hk]
      · simp
    · intro k _ hk; simp [V, Ne.symm hk]
    · simp
  have hle1 : rootFidelity ρ σ ≤ rootFidelity (Matrix.reindex e e ρ) (Matrix.reindex e e σ) := by
    have h := rootFidelity_le_of_kraus (s := ({()} : Finset Unit)) (K := fun _ => V)
      (by simpa using hVhV) hρ hσ
    simpa [hconj] using h
  have hle2 : rootFidelity (Matrix.reindex e e ρ) (Matrix.reindex e e σ) ≤ rootFidelity ρ σ := by
    have hρ' : (V * ρ * Vᴴ).PosSemidef := by
      have h := hρ.mul_mul_conjTranspose_same V
      simpa [Matrix.mul_assoc] using h
    have hσ' : (V * σ * Vᴴ).PosSemidef := by
      have h := hσ.mul_mul_conjTranspose_same V
      simpa [Matrix.mul_assoc] using h
    have h := rootFidelity_le_of_kraus (s := ({()} : Finset Unit)) (K := fun _ => Vᴴ)
      (by simpa [conjTranspose_conjTranspose] using hVVh) hρ' hσ'
    have hback : ∀ A : Matrix ι ι ℂ, Vᴴ * (V * A * Vᴴ) * Vᴴᴴ = A := fun A => by
      rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ, hVhV,
        Matrix.one_mul, Matrix.mul_assoc, hVhV, Matrix.mul_one]
    rw [Finset.sum_singleton, Finset.sum_singleton, hback, hback, hconj, hconj] at h
    exact h
  exact le_antisymm hle2 hle1

/-- Fidelity of `n`-fold tensor powers equals the `n`-th power of single-copy fidelity. -/
theorem rootFidelity_tensorPowerState {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    rootFidelity (tensorPowerState n ρ) (tensorPowerState n σ) =
      rootFidelity ρ σ ^ n := by
  induction n with
  | zero =>
    have h1 : tensorPowerState 0 ρ = 1 := by
      ext x y; simp [tensorPowerState_apply, Matrix.one_apply,
      Subsingleton.elim x y]
    have h2 : tensorPowerState 0 σ = 1 := by
      ext x y; simp [tensorPowerState_apply, Matrix.one_apply,
      Subsingleton.elim x y]
    rw [h1, h2, pow_zero]
    have h1d : IsDensityMatrix (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) := by
      refine ⟨Matrix.PosSemidef.one, ?_⟩
      simp [Matrix.trace_one]
    rw [rootFidelity_self h1d]
  | succ k ih =>
    let e : (Fin (k + 1) → ι) ≃ (Fin k → ι) × ι :=
      { toFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun f => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp [Fin.snoc_castSucc]
        right_inv := fun ⟨g, x⟩ => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp }
    have hre : ∀ A : Matrix ι ι ℂ,
        Matrix.reindex e e (tensorPowerState (k + 1) A) =
          tensorPowerState k A ⊗ₖ A := by
      intro A
      ext ⟨g₁, x₁⟩ ⟨g₂, x₂⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tensorPowerState_apply,
        kroneckerMap_apply, e, Equiv.coe_fn_symm_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]
    have hfid_re := rootFidelity_reindex e
      (isDensityMatrix_tensorPowerState (k + 1) hρ).posSemidef
      (isDensityMatrix_tensorPowerState (k + 1) hσ).posSemidef
    rw [← hfid_re, hre ρ, hre σ,
      rootFidelity_kronecker (isDensityMatrix_tensorPowerState k hρ).posSemidef
        (isDensityMatrix_tensorPowerState k hσ).posSemidef hρ.posSemidef hσ.posSemidef, ih,
      pow_succ]

/-- **Two-state fidelity lower bound**: any `n`-copy tomography protocol distinguishing two density
matrices `ρ₀, ρ₁` with probability `≥ 2/3` each satisfies `rootFidelity ρ₀ ρ₁ ^ (2 * n) ≤ 8 / 9`. -/
theorem two_state_fidelity_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {ρ₀ ρ₁ : Matrix ι ι ℂ} (hρ₀ : IsDensityMatrix ρ₀) (hρ₁ : IsDensityMatrix ρ₁)
    (P : TomographyProtocol ι n) (Q₀ Q₁ : Matrix ι ι ℂ → Prop)
    (hdisj : ∀ σ, ¬ (Q₀ σ ∧ Q₁ σ))
    (h0 : (2 : ℝ) / 3 ≤ P.successProb ρ₀ Q₀)
    (h1 : (2 : ℝ) / 3 ≤ P.successProb ρ₁ Q₁) :
    rootFidelity ρ₀ ρ₁ ^ (2 * n) ≤ 8 / 9 := by
  classical
  let _ := P.fintypeOutcome
  have hρ₀n := isDensityMatrix_tensorPowerState n hρ₀
  have hρ₁n := isDensityMatrix_tensorPowerState n hρ₁
  have hQ0_on_ρ1 : P.successProb ρ₁ Q₀ ≤ 1 / 3 := by
    have hsum_le : P.successProb ρ₁ Q₀ + P.successProb ρ₁ Q₁ ≤ 1 := by
      classical
      simp only [TomographyProtocol.successProb_eq, ← Finset.sum_add_distrib]
      have hle : ∑ a : P.Outcome,
          ((if Q₀ (P.estimate a) then P.povm.densityProb (tensorPowerState n ρ₁) a else 0) +
           (if Q₁ (P.estimate a) then P.povm.densityProb (tensorPowerState n ρ₁) a else 0)) ≤
          ∑ a : P.Outcome, P.povm.densityProb (tensorPowerState n ρ₁) a := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases hq0 : Q₀ (P.estimate a)
        · have hq1 : ¬ Q₁ (P.estimate a) := fun hq => hdisj _ ⟨hq0, hq⟩
          simp [hq0, hq1]
        · by_cases hq1 : Q₁ (P.estimate a)
          · simp [hq0, hq1]
          · simp [hq0, hq1, POVM.densityProb_nonneg P.povm hρ₁n.posSemidef a]
      have hone : ∑ a : P.Outcome, P.povm.densityProb (tensorPowerState n ρ₁) a = 1 := by
        rw [POVM.sum_densityProb, hρ₁n.trace_eq_one, Complex.one_re]
      linarith
    linarith
  let S : Finset P.Outcome := Finset.univ.filter fun a => Q₀ (P.estimate a)
  have hS_eq : ∀ τ : Matrix ι ι ℂ,
      P.successProb τ Q₀ = ∑ a ∈ S, P.povm.densityProb (tensorPowerState n τ) a := fun τ => by
    classical
    simp [TomographyProtocol.successProb_eq, S, Finset.sum_filter]
  have hhelstrom : P.successProb ρ₀ Q₀ - P.successProb ρ₁ Q₀ ≤
      traceDistance (tensorPowerState n ρ₀) (tensorPowerState n ρ₁) := by
    rw [hS_eq ρ₀, hS_eq ρ₁]
    exact (le_abs_self _).trans
      (POVM.abs_sum_densityProb_sub_le_traceDistance P.povm S hρ₀n hρ₁n)
  have hfg := lemma_2_1_b_repaired hρ₀n hρ₁n
  rw [rootFidelity_tensorPowerState n hρ₀ hρ₁] at hfg
  have htd_ge : (1 : ℝ) / 3 ≤ traceNorm (tensorPowerState n ρ₀ - tensorPowerState n ρ₁) / 2 := by
    have htd : traceDistance (tensorPowerState n ρ₀) (tensorPowerState n ρ₁) =
        traceNorm (tensorPowerState n ρ₀ - tensorPowerState n ρ₁) / 2 := by
      simp [traceDistance, div_eq_inv_mul]
    linarith
  have htr_sq : (1 : ℝ) / 9 ≤
      (traceNorm (tensorPowerState n ρ₀ - tensorPowerState n ρ₁) / 2) ^ 2 := by nlinarith
  have hpow : rootFidelity ρ₀ ρ₁ ^ (2 * n) = (rootFidelity ρ₀ ρ₁ ^ n) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [hpow]
  linarith


/-- Two pure states `|0⟩` and `√(1 - 9 δ)|0⟩ + 3√δ|1⟩` on `Fin d` (`d ≥ 2`, `0 < δ ≤ 1/16`)
yield an unconditional `n ≥ 1 / (81 δ)` lower bound for any `n`-copy infidelity-`δ` tomography
protocol working on rank-`≤ 1` states. -/
theorem two_pure_state_infidelity_lower {d n : ℕ} (hd : 2 ≤ d) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 16)
    (P : TomographyProtocol (Fin d) n)
    (hsucc : ∀ ρ, IsDensityMatrix ρ → Matrix.rank ρ ≤ 1 →
      (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ)) :
    1 / (81 * δ) ≤ (n : ℝ) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h1m : 0 ≤ 1 - 9 * δ := by linarith
  have h9d : 0 ≤ 9 * δ := by positivity
  let ψ0 : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 (fun i => if i = i0 then (1 : ℂ) else 0)
  let ψ1 : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 (fun i => if i = i0 then (Real.sqrt (1 - 9 * δ) : ℂ)
      else if i = i1 then (Real.sqrt (9 * δ) : ℂ) else 0)
  have hψ0_norm : ‖ψ0‖ = 1 := by
    have hsq : ‖ψ0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single i0]
      · simp [ψ0]
      · intro i _ hi; simp [ψ0, hi]
      · simp
    nlinarith [norm_nonneg ψ0]
  have hψ1_norm : ‖ψ1‖ = 1 := by
    have hsq : ‖ψ1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin d, ‖ψ1 i‖ ^ 2 = ‖ψ1 i0‖ ^ 2 + ‖ψ1 i1‖ ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d)))]
        · rw [Finset.sum_pair hne]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [ψ1, hi.1, hi.2]
      rw [hsum]
      simp only [ψ1, ↓reduceIte, Ne.symm hne, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1m, Real.sq_sqrt h9d]
      ring
    nlinarith [norm_nonneg ψ1]
  let ρ0 := pureState ψ0
  let ρ1 := pureState ψ1
  have hρ0 : IsDensityMatrix ρ0 := isDensityMatrix_pureState hψ0_norm
  have hρ1 : IsDensityMatrix ρ1 := isDensityMatrix_pureState hψ1_norm
  have hrank : ∀ ψ : EuclideanSpace ℂ (Fin d), Matrix.rank (pureState ψ) ≤ 1 := by
    intro ψ
    have hrange : LinearMap.range (pureState ψ).mulVecLin ≤ Submodule.span ℂ {(ψ : Fin d → ℂ)} := by
      rintro _ ⟨v, rfl⟩
      have heq : (pureState ψ).mulVecLin v = (∑ j, star (ψ j) * v j) • (ψ : Fin d → ℂ) := by
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, pureState_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    calc Matrix.rank (pureState ψ)
        = Module.finrank ℂ (LinearMap.range (pureState ψ).mulVecLin) := rfl
      _ ≤ Module.finrank ℂ (Submodule.span ℂ {(ψ : Fin d → ℂ)}) :=
          Submodule.finrank_mono hrange
      _ ≤ 1 := by
          by_cases hψ : (ψ : Fin d → ℂ) = 0
          · rw [hψ, Submodule.span_singleton_eq_bot.mpr rfl]; simp
          · rw [finrank_span_singleton hψ]
  have hid0 : ρ0 * ρ0 = ρ0 := by
    ext i j; simp only [Matrix.mul_apply, ρ0, pureState_apply]
    rw [Finset.sum_eq_single i0]
    · simp [ψ0]
    · intro x _ hx; simp [ψ0, hx]
    · simp
  have hid1 : ρ1 * ρ1 = ρ1 := by
    ext i j; simp only [Matrix.mul_apply, ρ1, pureState_apply]
    have hsum : ∑ x : Fin d, star (ψ1 x) * ψ1 x = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq ψ1
      rw [hψ1_norm, one_pow] at h1
      have h2 : ∑ x : Fin d, star (ψ1 x) * ψ1 x = ((∑ x : Fin d, ‖ψ1 x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      rw [h2, ← h1, Complex.ofReal_one]
    calc ∑ x : Fin d, ψ1 i * star (ψ1 x) * (ψ1 x * star (ψ1 j))
        = ψ1 i * star (ψ1 j) * ∑ x : Fin d, star (ψ1 x) * ψ1 x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ψ1 i * star (ψ1 j) := by rw [hsum, mul_one]
  have hfid_eq : rootFidelity ρ0 ρ1 = Real.sqrt (1 - 9 * δ) := by
    -- F(|ψ0⟩⟨ψ0|, |ψ1⟩⟨ψ1|) = |⟨ψ0 | ψ1⟩| = √(1 - 9 δ)
    have hmul : ρ0 * ρ1 * ρ0 = (((1 - 9 * δ : ℝ) : ℂ)) • ρ0 := by
      ext i j
      simp only [Matrix.mul_apply, ρ0, ρ1, pureState_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : ∀ y : Fin d, ∑ x : Fin d, ψ0 i * star (ψ0 x) * (ψ1 x * star (ψ1 y)) =
          ψ0 i * star (ψ1 y) * (Real.sqrt (1 - 9 * δ) : ℂ) := by
        intro y
        rw [Finset.sum_eq_single i0]
        · simp [ψ0, ψ1]; split_ifs <;> ring
        · intro x _ hx; simp [ψ0, hx]
        · simp
      have h2 : ∑ y : Fin d, (∑ x : Fin d, ψ0 i * star (ψ0 x) * (ψ1 x * star (ψ1 y))) *
            (ψ0 y * star (ψ0 j)) =
          (Real.sqrt (1 - 9 * δ) : ℂ) * (Real.sqrt (1 - 9 * δ) : ℂ) * (ψ0 i * star (ψ0 j)) := by
        simp_rw [h1]
        rw [Finset.sum_eq_single i0]
        · simp [ψ0, ψ1]
        · intro y _ hy; simp [ψ0, hy]
        · simp
      rw [h2]
      have hsq : (Real.sqrt (1 - 9 * δ) : ℂ) * (Real.sqrt (1 - 9 * δ) : ℂ) =
          ((1 - 9 * δ : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt h1m
      rw [hsq]
    have hsqrt_ρ0 : CFC.sqrt ρ0 = ρ0 :=
      (CFC.sqrt_eq_iff ρ0 ρ0 hρ0.posSemidef.nonneg hρ0.posSemidef.nonneg).mpr hid0
    have hsqrt_ρ1 : CFC.sqrt ρ1 = ρ1 :=
      (CFC.sqrt_eq_iff ρ1 ρ1 hρ1.posSemidef.nonneg hρ1.posSemidef.nonneg).mpr hid1
    have hsqrt_in : CFC.sqrt (ρ0 * ρ1 * ρ0) =
        ((Real.sqrt (1 - 9 * δ) : ℝ) : ℂ) • ρ0 := by
      rw [hmul]
      have hpsd_r : (((Real.sqrt (1 - 9 * δ) : ℝ) : ℂ) • ρ0).PosSemidef := by
        have : (((Real.sqrt (1 - 9 * δ) : ℝ) : ℂ) • ρ0) = Real.sqrt (1 - 9 * δ) • ρ0 := by
          ext i j; simp [Complex.real_smul]
        rw [this]
        exact hρ0.posSemidef.smul (Real.sqrt_nonneg _)
      have hpsd_in : ((((1 - 9 * δ : ℝ) : ℂ)) • ρ0).PosSemidef := by
        have : ((((1 - 9 * δ : ℝ) : ℂ)) • ρ0) = (1 - 9 * δ) • ρ0 := by
          ext i j; simp [Complex.real_smul]
        rw [this]
        exact hρ0.posSemidef.smul h1m
      refine (CFC.sqrt_eq_iff _ _ hpsd_in.nonneg hpsd_r.nonneg).mpr ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hid0]
      congr 1
      exact_mod_cast Real.mul_self_sqrt h1m
    have hprod_eq : (ρ1 * ρ0)ᴴ * (ρ1 * ρ0) = ρ0 * ρ1 * ρ0 := by
      rw [conjTranspose_mul, hρ0.posSemidef.isHermitian.eq, hρ1.posSemidef.isHermitian.eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc ρ1 ρ1, hid1, Matrix.mul_assoc]
    rw [rootFidelity, hsqrt_ρ0, hsqrt_ρ1, ← Matrix.traceNorm_conjTranspose, conjTranspose_mul,
      hρ0.posSemidef.isHermitian.eq, hρ1.posSemidef.isHermitian.eq, Matrix.traceNorm, hprod_eq,
      hsqrt_in, trace_smul, smul_eq_mul, hρ0.trace_eq_one, mul_one, Complex.ofReal_re]
  -- Pairwise disjointness of fidelity balls of radius δ around ρ0 and ρ1 on density matrices
  let Q0 : Matrix (Fin d) (Fin d) ℂ → Prop := fun σ => IsDensityMatrix σ ∧ 1 - δ ≤ rootFidelity σ ρ0
  let Q1 : Matrix (Fin d) (Fin d) ℂ → Prop := fun σ => IsDensityMatrix σ ∧ 1 - δ ≤ rootFidelity σ ρ1
  have htr_01 : 6 * Real.sqrt δ ≤ traceNorm (ρ0 - ρ1) := by
    have h1 : traceNorm (ρ0 - ρ1) ≥ 2 * Real.sqrt (1 - rootFidelity ρ0 ρ1 ^ 2) := by
      have hHdiff : (ρ0 - ρ1).IsHermitian :=
        hρ0.posSemidef.isHermitian.sub hρ1.posSemidef.isHermitian
      have hsq_proj : (ρ0 - ρ1) * (ρ0 - ρ1) =
          (((9 * δ : ℝ) : ℂ)) • Matrix.diagonal (fun i : Fin d => if i = i0 ∨
            i = i1 then (1 : ℂ) else 0) := by
        ext a b
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        have hval : ∀ x y : Fin d,
            (ρ0 - ρ1) x y =
              if x = i0 ∧ y = i0 then ((9 * δ : ℝ) : ℂ)
              else if x = i0 ∧ y = i1 then -(((Real.sqrt (1 - 9 * δ) * Real.sqrt (9 * δ) : ℝ) : ℂ))
              else if x = i1 ∧ y = i0 then -(((Real.sqrt (1 - 9 * δ) * Real.sqrt (9 * δ) : ℝ) : ℂ))
              else if x = i1 ∧ y = i1 then -((9 * δ : ℝ) : ℂ)
              else 0 := by
          intro x y
          simp only [Matrix.sub_apply, ρ0, ρ1, pureState_apply, ψ0, ψ1]
          by_cases hx0 : x = i0 <;> by_cases hy0 : y = i0 <;>
            by_cases hx1 : x = i1 <;> by_cases hy1 : y = i1
          · exact absurd (hx0.symm.trans hx1) hne
          · exact absurd (hx0.symm.trans hx1) hne
          · exact absurd (hy0.symm.trans hy1) hne
          · subst hx0; subst hy0
            simp only [↓reduceIte, true_and, star_one, one_mul, Complex.star_def,
              Complex.conj_ofReal]
            have hsq : (Real.sqrt (1 - 9 * δ) : ℂ) * (Real.sqrt (1 - 9 * δ) : ℂ) =
                ((1 - 9 * δ : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt h1m
            rw [hsq]; push_cast; ring
          · exact absurd (hx0.symm.trans hx1) hne
          · exact absurd (hx0.symm.trans hx1) hne
          · subst hx0; subst hy1
            simp [Ne.symm hne]
          · simp [hx0, hy0, hy1]
          · exact absurd (hy0.symm.trans hy1) hne
          · subst hx1; subst hy0
            simp [hne, Ne.symm hne, mul_comm]
          · exact absurd (hy0.symm.trans hy1) hne
          · simp [hx0, hy0, hx1]
          · subst hx1; subst hy1
            simp only [↓reduceIte, Ne.symm hne, false_and, true_and, zero_mul, zero_sub,
              Complex.star_def, Complex.conj_ofReal]
            have hsq : (Real.sqrt (9 * δ) : ℂ) * (Real.sqrt (9 * δ) : ℂ) =
                ((9 * δ : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt h9d
            rw [hsq]
          · simp [hy0, hx1, hy1]
          · simp [hx0, hx1, hy1]
          · simp [hx0, hy0, hx1, hy1]
        have hsum2 : ∑ x : Fin d, (ρ0 - ρ1) a x * (ρ0 - ρ1) x b =
            (ρ0 - ρ1) a i0 * (ρ0 - ρ1) i0 b + (ρ0 - ρ1) a i1 * (ρ0 - ρ1) i1 b := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d)))]
          · rw [Finset.sum_pair hne]
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            rw [hval a x]; simp [hx.1, hx.2]
        rw [hsum2, hval a i0, hval i0 b, hval a i1, hval i1 b]
        have hsq_prod : ((Real.sqrt (1 - 9 * δ) * Real.sqrt (9 * δ) : ℝ) : ℂ) *
            ((Real.sqrt (1 - 9 * δ) * Real.sqrt (9 * δ) : ℝ) : ℂ) =
            ((9 * δ * (1 - 9 * δ) : ℝ) : ℂ) := by
          have h1 : (Real.sqrt (1 - 9 * δ) * Real.sqrt (9 * δ)) *
              (Real.sqrt (1 - 9 * δ) * Real.sqrt (9 * δ)) = 9 * δ * (1 - 9 * δ) := by
            calc (Real.sqrt (1 - 9 * δ) * Real.sqrt (9 * δ)) *
                  (Real.sqrt (1 - 9 * δ) * Real.sqrt (9 * δ))
                = (Real.sqrt (1 - 9 * δ) * Real.sqrt (1 - 9 * δ)) *
                  (Real.sqrt (9 * δ) * Real.sqrt (9 * δ)) := by ring
              _ = (1 - 9 * δ) * (9 * δ) := by
                  rw [Real.mul_self_sqrt h1m, Real.mul_self_sqrt h9d]
              _ = 9 * δ * (1 - 9 * δ) := by ring
          exact_mod_cast h1
        by_cases ha0 : a = i0 <;> by_cases hb0 : b = i0 <;>
          by_cases ha1 : a = i1 <;> by_cases hb1 : b = i1
        · exact absurd (ha0.symm.trans ha1) hne
        · exact absurd (ha0.symm.trans ha1) hne
        · exact absurd (hb0.symm.trans hb1) hne
        · subst ha0; subst hb0
          simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false, false_and, neg_mul,
            mul_neg, neg_neg, hsq_prod, mul_one, true_or]
          push_cast; ring
        · exact absurd (ha0.symm.trans ha1) hne
        · exact absurd (ha0.symm.trans ha1) hne
        · subst ha0; subst hb1
          simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false, false_and, mul_neg,
            neg_mul, mul_zero]
          push_cast; ring
        · simp [ha0, hb0, Ne.symm hb0, hb1, hne, Ne.symm hne]
        · exact absurd (hb0.symm.trans hb1) hne
        · subst ha1; subst hb0
          simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false, false_and, mul_neg,
            neg_mul, mul_zero]
          push_cast; ring
        · exact absurd (hb0.symm.trans hb1) hne
        · simp [ha0, hb0, ha1, hne, Ne.symm hne]
        · subst ha1; subst hb1
          simp only [↓reduceIte, hne, Ne.symm hne, and_self, and_false, false_and, neg_mul,
            mul_neg, neg_neg, hsq_prod, mul_one, or_true]
          push_cast; ring
        · simp [hb0, ha1, hb1, Ne.symm hb1, hne, Ne.symm hne]
        · simp [ha0, ha1, hb1, hne, Ne.symm hne]
        · simp [ha0, hb0, ha1, hb1, hne, Ne.symm hne]
      -- Now CFC.sqrt ((ρ0 - ρ1)ᴴ * (ρ0 - ρ1)) = (3 √δ) • P_{i0, i1}, whose trace is 6 √δ!
      have hsqrt_abs : CFC.sqrt ((ρ0 - ρ1)ᴴ * (ρ0 - ρ1)) =
          ((3 * Real.sqrt δ : ℝ) : ℂ) •
            Matrix.diagonal (fun i : Fin d => if i = i0 ∨ i = i1 then (1 : ℂ) else 0) := by
        rw [hHdiff.eq, hsq_proj]
        set D0 := Matrix.diagonal (fun i : Fin d => if i = i0 ∨ i = i1 then (1 : ℂ) else 0)
        have hD0_psd : D0.PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]; intro i; split_ifs <;> simp
        have hD0_sq : D0 * D0 = D0 := by
          rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
        have hL_psd : ((((9 * δ : ℝ) : ℂ)) • D0).PosSemidef := by
          have : (((9 * δ : ℝ) : ℂ)) • D0 = (9 * δ) • D0 := by ext i j; simp [Complex.real_smul]
          rw [this]; exact hD0_psd.smul h9d
        have hR_psd : (((3 * Real.sqrt δ : ℝ) : ℂ) • D0).PosSemidef := by
          have : ((3 * Real.sqrt δ : ℝ) : ℂ) • D0 = (3 * Real.sqrt δ) • D0 := by
            ext i j; simp [Complex.real_smul]
          rw [this]; exact hD0_psd.smul (by positivity)
        refine (CFC.sqrt_eq_iff _ _ hL_psd.nonneg hR_psd.nonneg).mpr ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hD0_sq]
        congr 1
        have h3 : (3 * Real.sqrt δ) * (3 * Real.sqrt δ) = 9 * δ := by
          calc (3 * Real.sqrt δ) * (3 * Real.sqrt δ)
              = 9 * (Real.sqrt δ * Real.sqrt δ) := by ring
            _ = 9 * δ := by rw [Real.mul_self_sqrt hδ_pos.le]
        exact_mod_cast h3
      rw [Matrix.traceNorm, hsqrt_abs, trace_smul, smul_eq_mul]
      have htr_D : (Matrix.diagonal (fun i : Fin d => if i = i0 ∨
        i = i1 then (1 : ℂ) else 0)).trace =
          2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d)))]
        · rw [Finset.sum_pair hne]; simp; norm_num
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hi.1, hi.2]
      rw [htr_D]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
        Complex.im_ofNat, mul_zero, sub_zero]
      have hsq : 1 - rootFidelity ρ0 ρ1 ^ 2 = 9 * δ := by
        rw [hfid_eq, Real.sq_sqrt h1m]; ring
      rw [hsq]
      have h6 : 2 * Real.sqrt (9 * δ) = 6 * Real.sqrt δ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
          show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
      linarith
    have hsq : 1 - rootFidelity ρ0 ρ1 ^ 2 = 9 * δ := by
      rw [hfid_eq, Real.sq_sqrt h1m]; ring
    rw [hsq] at h1
    have h6 : 2 * Real.sqrt (9 * δ) = 6 * Real.sqrt δ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
        show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    linarith
  have hdisj : ∀ σ, ¬ (Q0 σ ∧ Q1 σ) := by
    intro σ ⟨⟨hσ, hf0⟩, ⟨_, hf1⟩⟩
    have hb0 := lemma_2_1_b_repaired hσ hρ0
    have hb1 := lemma_2_1_b_repaired hσ hρ1
    have htr0 : traceNorm (σ - ρ0) ≤ 2 * Real.sqrt (2 * δ) := by
      have hsq0 : (traceNorm (σ - ρ0) / 2) ^ 2 ≤ 2 * δ := by
        have h1 : (1 - δ) ^ 2 ≤ rootFidelity σ ρ0 ^ 2 :=
          pow_le_pow_left₀ (by linarith) hf0 2
        nlinarith [sq_nonneg δ]
      have hle := Real.le_sqrt_of_sq_le hsq0
      linarith
    have htr1 : traceNorm (σ - ρ1) ≤ 2 * Real.sqrt (2 * δ) := by
      have hsq1 : (traceNorm (σ - ρ1) / 2) ^ 2 ≤ 2 * δ := by
        have h1 : (1 - δ) ^ 2 ≤ rootFidelity σ ρ1 ^ 2 :=
          pow_le_pow_left₀ (by linarith) hf1 2
        nlinarith [sq_nonneg δ]
      have hle := Real.le_sqrt_of_sq_le hsq1
      linarith
    have htri : traceNorm (ρ0 - ρ1) ≤ traceNorm (σ - ρ0) + traceNorm (σ - ρ1) := by
      have hsplit : ρ0 - ρ1 = -(σ - ρ0) + (σ - ρ1) := by abel
      rw [hsplit]
      have h1 := Matrix.traceNorm_add_le (-(σ - ρ0)) (σ - ρ1)
      have hneg : ∀ A : Matrix (Fin d) (Fin d) ℂ, (-A).traceNorm = A.traceNorm := fun A => by
        simp [Matrix.traceNorm]
      rwa [hneg (σ - ρ0)] at h1
    have h42 : 4 * Real.sqrt (2 * δ) < 6 * Real.sqrt δ := by
      have hsq : (4 * Real.sqrt (2 * δ)) ^ 2 < (6 * Real.sqrt δ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * δ),
          Real.sq_sqrt hδ_pos.le]
        linarith
      nlinarith [Real.sqrt_nonneg (2 * δ), Real.sqrt_nonneg δ]
    linarith
  have hQ0 : (2 : ℝ) / 3 ≤ P.successProb ρ0 Q0 := by
    have heq : P.successProb ρ0 Q0 = P.successProb ρ0 (fun σ => 1 - δ ≤ rootFidelity σ ρ0) := by
      classical
      classical
      let _ := P.fintypeOutcome
      simp only [TomographyProtocol.successProb_eq, Q0]
      refine Finset.sum_congr rfl fun a _ => by simp [P.estimate_isDensity a]
    rw [heq]; exact hsucc ρ0 hρ0 (hrank ψ0)
  have hQ1 : (2 : ℝ) / 3 ≤ P.successProb ρ1 Q1 := by
    have heq : P.successProb ρ1 Q1 = P.successProb ρ1 (fun σ => 1 - δ ≤ rootFidelity σ ρ1) := by
      classical
      classical
      let _ := P.fintypeOutcome
      simp only [TomographyProtocol.successProb_eq, Q1]
      refine Finset.sum_congr rfl fun a _ => by simp [P.estimate_isDensity a]
    rw [heq]; exact hsucc ρ1 hρ1 (hrank ψ1)
  have h2st := two_state_fidelity_lower_bound hρ0 hρ1 P Q0 Q1 hdisj hQ0 hQ1
  rw [hfid_eq, pow_mul, Real.sq_sqrt h1m] at h2st
  have hbern : 1 - (n : ℝ) * (9 * δ) ≤ (1 - 9 * δ) ^ n := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(9 * δ) by linarith) n
    simpa [sub_eq_add_neg, mul_neg] using h1
  have h9n : 1 / 9 ≤ (n : ℝ) * (9 * δ) := by linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

end HolevoFano

/-! ### Sphere `1/4`-net, Rademacher Hoeffding, and Gilbert–Varshamov packing -/

section CombinatorialPacking

/-- **Finite `1/4`-net of the unit ball in `ℂ^d`**: there is a finite subset `𝒩` of the closed
unit ball of `EuclideanSpace ℂ (Fin d)` of size `≤ 9^(2 d)` covering the closed unit ball within
distance `1/4`. -/
theorem exists_unitBall_quarter_net (d : ℕ) (hd : 1 ≤ d) :
    ∃ 𝒩 : Finset (EuclideanSpace ℂ (Fin d)),
      (∀ u ∈ 𝒩, ‖u‖ ≤ 1) ∧
      (∀ v : EuclideanSpace ℂ (Fin d), ‖v‖ ≤ 1 → ∃ u ∈ 𝒩, ‖v - u‖ ≤ 1 / 4) ∧
      𝒩.card ≤ 9 ^ (2 * d) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℂ (Fin d)) := inferInstance
  let _ : MeasurableSpace (EuclideanSpace ℂ (Fin d)) := borel _
  have : BorelSpace (EuclideanSpace ℂ (Fin d)) := ⟨rfl⟩
  let μ : Measure (EuclideanSpace ℂ (Fin d)) := Measure.addHaar
  -- Any 1/4-separated finite subset of closedBall 0 1 has cardinality ≤ 9^(2d)
  have hcard_le : ∀ S : Finset (EuclideanSpace ℂ (Fin d)),
      (∀ u ∈ S, ‖u‖ ≤ 1) →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (1 : ℝ) / 4 < ‖u - v‖) →
      S.card ≤ 9 ^ (2 * d) := by
    intro S hS_ball hS_sep
    have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℂ (Fin d)))
        (fun u => Metric.ball u (1 / 8)) := by
      intro u hu v hv hne
      rw [Function.onFun, Set.disjoint_left]
      intro w hwu hwv
      rw [Metric.mem_ball, dist_eq_norm] at hwu hwv
      have htri : ‖u - v‖ ≤ ‖w - u‖ + ‖w - v‖ := by
        calc ‖u - v‖ = ‖-(w - u) + (w - v)‖ := by congr 1; abel
          _ ≤ ‖-(w - u)‖ + ‖w - v‖ := norm_add_le _ _
          _ = ‖w - u‖ + ‖w - v‖ := by rw [norm_neg]
      have hlt := hS_sep u hu v hv hne
      linarith
    have hsub : (⋃ u ∈ S,
      Metric.ball u ((1 : ℝ) / 8)) ⊆ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (9 / 8) := by
      intro w hw
      simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, sub_zero] at hw ⊢
      rcases hw with ⟨u, hu, hwu⟩
      calc ‖w‖ = ‖(w - u) + u‖ := by congr 1; abel
        _ ≤ ‖w - u‖ + ‖u‖ := norm_add_le _ _
        _ < 1 / 8 + 1 := add_lt_add_of_lt_of_le hwu (hS_ball u hu)
        _ = 9 / 8 := by norm_num
    have hvol_le : μ (⋃ u ∈ S, Metric.ball u ((1 : ℝ) / 8)) ≤
        μ (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (9 / 8)) :=
      measure_mono hsub
    rw [MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hvol_le
    have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
      have hrc : Module.finrank ℝ ℂ = 2 := by
        rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
      rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d)), hrc,
        finrank_euclideanSpace_fin]
    have hball_eq : ∀ u : EuclideanSpace ℂ (Fin d),
        μ (Metric.ball u ((1 : ℝ) / 8)) =
          ENNReal.ofReal (((1 : ℝ) / 8) ^ (2 * d)) *
            μ (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) := by
      intro u
      rw [Measure.addHaar_ball μ u (by norm_num : (0 : ℝ) ≤ 1 / 8), hfin]
    have hbig : μ (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) (9 / 8)) =
        ENNReal.ofReal (((9 : ℝ) / 8) ^ (2 * d)) *
          μ (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) := by
      rw [Measure.addHaar_ball μ 0 (by norm_num : (0 : ℝ) ≤ 9 / 8), hfin]
    simp_rw [hball_eq] at hvol_le
    rw [Finset.sum_const, nsmul_eq_mul, hbig] at hvol_le
    have hpos_v : 0 < μ (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) :=
      Metric.measure_ball_pos μ 0 one_pos
    have hfin_v : μ (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) ≠ ⊤ :=
      measure_ball_lt_top.ne
    have hle1 : (S.card : ENNReal) * ENNReal.ofReal (((1 : ℝ) / 8) ^ (2 * d)) ≤
        ENNReal.ofReal (((9 : ℝ) / 8) ^ (2 * d)) := by
      rw [← mul_assoc] at hvol_le
      exact (ENNReal.mul_le_mul_iff_left hpos_v.ne' hfin_v).mp hvol_le
    have hle_real : (S.card : ℝ) * ((1 : ℝ) / 8) ^ (2 * d) ≤ ((9 : ℝ) / 8) ^ (2 * d) := by
      have h1 : (S.card : ENNReal) * ENNReal.ofReal (((1 : ℝ) / 8) ^ (2 * d)) =
          ENNReal.ofReal ((S.card : ℝ) * ((1 : ℝ) / 8) ^ (2 * d)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [h1] at hle1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle1
    have hdiv : ((9 : ℝ) / 8) ^ (2 * d) = (9 : ℝ) ^ (2 * d) * ((1 : ℝ) / 8) ^ (2 * d) := by
      rw [← mul_pow]; norm_num
    rw [hdiv] at hle_real
    have hsc : (S.card : ℝ) ≤ (9 : ℝ) ^ (2 * d) :=
      le_of_mul_le_mul_right hle_real (by positivity)
    exact_mod_cast hsc
  -- Maximize cardinality of a 1/4-separated finite subset of closedBall 0 1
  let valid : Set ℕ := {k | ∃ S : Finset (EuclideanSpace ℂ (Fin d)),
    S.card = k ∧ (∀ u ∈ S, ‖u‖ ≤ 1) ∧ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (1 : ℝ) / 4 < ‖u - v‖)}
  have hne : valid.Nonempty := ⟨0, ∅, rfl, by simp, by simp⟩
  have hbdd : BddAbove valid := ⟨9 ^ (2 * d), fun k ⟨S, hcard, hb, hs⟩ =>
    hcard ▸ hcard_le S hb hs⟩
  let kMax := sSup valid
  have hkMax : kMax ∈ valid := Nat.sSup_mem hne hbdd
  rcases hkMax with ⟨𝒩, hcard, hball, hsep⟩
  refine ⟨𝒩, hball, ?_, hcard ▸ hcard_le 𝒩 hball hsep⟩
  intro v hv
  by_contra hfar
  push Not at hfar
  have hv_not : v ∉ 𝒩 := fun hv_in => by
    have := hfar v hv_in; simp at this; norm_num at this
  let 𝒩' := insert v 𝒩
  have hmem' : 𝒩'.card ∈ valid := by
    refine ⟨𝒩', rfl, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hv
      · exact hball u hu'
    · intro u hu w hw hne'
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact absurd rfl hne'
      · exact hfar w hw'
      · rw [norm_sub_rev]; exact hfar u hu'
      · exact hsep u hu' w hw' hne'
  have hle_max : 𝒩'.card ≤ kMax := le_csSup hbdd hmem'
  rw [Finset.card_insert_of_notMem hv_not, hcard] at hle_max
  omega

/-- Elementary Rademacher MGF bound: `((exp t + exp (-t)) / 2) ≤ exp (t² / 2)`. -/
theorem cosh_le_exp_sq_div_two (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  have h := Real.cosh_le_exp_half_sq t
  rw [Real.cosh_eq] at h
  linarith

/-- Finite Rademacher Hoeffding tail bound: for any `a : Fin m → ℝ` and `s > 0`,
the fraction of `ε : Fin m → Bool` with `|∑ i, (if ε i then 1 else -1) * a i| ≥ s` is at most
`2 * exp (-s² / (2 * ∑ i, (a i)²))`. -/
theorem rademacher_hoeffding_card {m : ℕ} (a : Fin m → ℝ) {V : ℝ}
    (hV : ∑ i : Fin m, (a i) ^ 2 ≤ V) (hVpos : 0 < V) {s : ℝ} (hs : 0 ≤ s) :
    ((Finset.univ.filter fun ε : Fin m → Bool =>
        s ≤ |∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * a i|).card : ℝ) ≤
      2 * (2 : ℝ) ^ m * Real.exp (- s ^ 2 / (2 * V)) := by
  -- Prove one-sided exponential Markov bound for arbitrary a
  have hone : ∀ (b : Fin m → ℝ), ∑ i : Fin m, (b i) ^ 2 ≤ V →
      ((Finset.univ.filter fun ε : Fin m → Bool =>
        s ≤ ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * b i).card : ℝ) ≤
      (2 : ℝ) ^ m * Real.exp (- s ^ 2 / (2 * V)) := by
    intro b hb
    set t := s / V
    have ht : 0 ≤ t := div_nonneg hs hVpos.le
    have hmgf : ∑ ε : Fin m → Bool,
        Real.exp (t * ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * b i) =
        ∏ i : Fin m, (Real.exp (t * b i) + Real.exp (- (t * b i))) := by
      have h1 : ∀ ε : Fin m → Bool,
          Real.exp (t * ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * b i) =
          ∏ i : Fin m, Real.exp (t * ((if ε i then (1 : ℝ) else -1) * b i)) := fun ε => by
        rw [Finset.mul_sum, Real.exp_sum]
      simp_rw [h1]
      rw [← Fintype.prod_sum
        (fun (i : Fin m) (s : Bool) => Real.exp (t * ((if s then (1 : ℝ) else -1) * b i)))]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    have hmgf_le : ∑ ε : Fin m → Bool,
        Real.exp (t * ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * b i) ≤
        (2 : ℝ) ^ m * Real.exp (t ^ 2 * V / 2) := by
      rw [hmgf]
      have hprod : ∏ i : Fin m, (Real.exp (t * b i) + Real.exp (-(t * b i))) ≤
          ∏ i : Fin m, (2 * Real.exp ((t * b i) ^ 2 / 2)) := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        have hc := cosh_le_exp_sq_div_two (t * b i)
        linarith
      calc ∏ i : Fin m, (Real.exp (t * b i) + Real.exp (-(t * b i)))
          ≤ ∏ i : Fin m, (2 * Real.exp ((t * b i) ^ 2 / 2)) := hprod
        _ = (2 : ℝ) ^ m * Real.exp (∑ i : Fin m, (t * b i) ^ 2 / 2) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.exp_sum]
        _ ≤ (2 : ℝ) ^ m * Real.exp (t ^ 2 * V / 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hsum : ∑ i : Fin m, (t * b i) ^ 2 / 2 = (t ^ 2 / 2) * ∑ i : Fin m, (b i) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [hsum]
            nlinarith [sq_nonneg t]
    have hmarkov : ((Finset.univ.filter fun ε : Fin m → Bool =>
          s ≤ ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * b i).card : ℝ) *
        Real.exp (t * s) ≤
        ∑ ε : Fin m → Bool,
          Real.exp (t * ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * b i) := by
      calc ((Finset.univ.filter fun ε : Fin m → Bool =>
              s ≤ ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * b i).card : ℝ) *
            Real.exp (t * s)
          = ∑ _ε ∈ Finset.univ.filter (fun ε : Fin m → Bool =>
              s ≤ ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * b i), Real.exp (t * s) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ε ∈ Finset.univ.filter (fun ε : Fin m → Bool =>
              s ≤ ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * b i),
              Real.exp (t * ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * b i) := by
            refine Finset.sum_le_sum fun ε hε => Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hε).2 ht
        _ ≤ ∑ ε : Fin m → Bool,
              Real.exp (t * ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * b i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
    have hcomb := hmarkov.trans hmgf_le
    have hexp_eq : Real.exp (t ^ 2 * V / 2) * Real.exp (-(t * s)) =
        Real.exp (- s ^ 2 / (2 * V)) := by
      rw [← Real.exp_add]
      congr 1
      simp only [t]
      field_simp [hVpos.ne']
      ring
    calc ((Finset.univ.filter fun ε : Fin m → Bool =>
            s ≤ ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * b i).card : ℝ)
        = (((Finset.univ.filter fun ε : Fin m → Bool =>
            s ≤ ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * b i).card : ℝ) *
            Real.exp (t * s)) * Real.exp (-(t * s)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ ((2 : ℝ) ^ m * Real.exp (t ^ 2 * V / 2)) * Real.exp (-(t * s)) :=
          mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
      _ = (2 : ℝ) ^ m * Real.exp (- s ^ 2 / (2 * V)) := by rw [mul_assoc, hexp_eq]
  have hsub : (Finset.univ.filter fun ε : Fin m → Bool =>
        s ≤ |∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * a i|) ⊆
      (Finset.univ.filter fun ε : Fin m → Bool =>
        s ≤ ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * a i) ∪
      (Finset.univ.filter fun ε : Fin m → Bool =>
        s ≤ ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * (- a i)) := by
    intro ε hε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hε ⊢
    rcases le_or_gt 0 (∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * a i) with h | h
    · left; rwa [abs_of_nonneg h] at hε
    · right
      rw [abs_of_neg h] at hε
      have heq : ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * (-a i) =
          -(∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * a i) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      rwa [heq]
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hneg_sq : ∑ i : Fin m, (-a i) ^ 2 ≤ V := by simpa using hV
  have h1 := hone a hV
  have h2 := hone (fun i => -a i) hneg_sq
  have hcast : ((Finset.univ.filter fun ε : Fin m → Bool =>
      s ≤ |∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * a i|).card : ℝ) ≤
      ((Finset.univ.filter fun ε : Fin m → Bool =>
        s ≤ ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * a i).card : ℝ) +
      ((Finset.univ.filter fun ε : Fin m → Bool =>
        s ≤ ∑ i : Fin m, (if ε i then (1 : ℝ) else -1) * (-a i)).card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- **Gilbert–Varshamov packing inside a dense subset of `{0, 1}^m`**: if `𝒢 ⊆ Fin m → Bool` has
`4 * 𝒢.card ≥ 3 * 2^m`, then there exists `𝒞 ⊆ 𝒢` with pairwise Hamming distance `≥ m / 8` and
`4 * (𝒞.card : ℝ) ≥ 3 * (2 : ℝ)^((3 * m : ℝ) / 8)`. -/
theorem exists_hamming_packing {m : ℕ} (𝒢 : Finset (Fin m → Bool))
    (h𝒢 : 3 * 2 ^ m ≤ 4 * 𝒢.card) :
    ∃ 𝒞 : Finset (Fin m → Bool),
      𝒞 ⊆ 𝒢 ∧
      (∀ x ∈ 𝒞, ∀ y ∈ 𝒞, x ≠ y → m ≤ 8 * (Finset.univ.filter fun i : Fin m => x i ≠ y i).card) ∧
      3 * (2 : ℝ) ^ ((3 * (m : ℝ)) / 8) ≤ 4 * (𝒞.card : ℝ) := by
  classical
  -- Step 1: bound the Hamming ball of radius < m/8: |B(x)|^8 ≤ 32^m
  let ballOf : (Fin m → Bool) → Finset (Fin m → Bool) := fun x =>
    Finset.univ.filter fun y => 8 * (Finset.univ.filter fun i => x i ≠ y i).card < m
  have hball_bound : ∀ x : Fin m → Bool, ((ballOf x).card : ℝ) ≤ (2 : ℝ) ^ ((5 * (m : ℝ)) / 8) := by
    intro x
    have hsum_t : ((ballOf x).card : ℝ) * ((1 : ℝ) / 3) ^ ((m : ℝ) / 8) ≤
        ((4 : ℝ) / 3) ^ m := by
      have hterm : ∀ y ∈ ballOf x,
          ((1 : ℝ) / 3) ^ ((m : ℝ) / 8) ≤
            ((1 : ℝ) / 3) ^ ((Finset.univ.filter fun i => x i ≠ y i).card : ℕ) := by
        intro y hy
        have hlt : 8 * (Finset.univ.filter fun i => x i ≠ y i).card < m :=
          (Finset.mem_filter.mp hy).2
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by
          have : (8 : ℝ) * ((Finset.univ.filter fun i => x i ≠ y i).card : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast hlt.le
          linarith)
      calc ((ballOf x).card : ℝ) * ((1 : ℝ) / 3) ^ ((m : ℝ) / 8)
          = ∑ _y ∈ ballOf x, ((1 : ℝ) / 3) ^ ((m : ℝ) / 8) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ ballOf x, ((1 : ℝ) / 3) ^ ((Finset.univ.filter fun i => x i ≠ y i).card : ℕ) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ y : Fin m → Bool,
              ((1 : ℝ) / 3) ^ ((Finset.univ.filter fun i => x i ≠ y i).card : ℕ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ = ∑ y : Fin m → Bool, ∏ i : Fin m, (if x i ≠ y i then (1 : ℝ) / 3 else 1) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        _ = ∏ i : Fin m, ∑ b : Bool, (if x i ≠ b then (1 : ℝ) / 3 else 1) :=
            (Fintype.prod_sum
              (fun (i : Fin m) (b : Bool) => if x i ≠ b then (1 : ℝ) / 3 else 1)).symm
        _ = ((4 : ℝ) / 3) ^ m := by
            have h1 : ∀ i : Fin m, ∑ b : Bool, (if x i ≠ b then (1 : ℝ) / 3 else 1) = 4 / 3 := by
              intro i; cases x i <;> simp <;> norm_num
            simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow8 : (((ballOf x).card : ℝ) * ((1 : ℝ) / 3) ^ ((m : ℝ) / 8)) ^ 8 ≤
        (((4 : ℝ) / 3) ^ m) ^ 8 :=
      pow_le_pow_left₀ (by positivity) hsum_t 8
    have hlhs : (((ballOf x).card : ℝ) * ((1 : ℝ) / 3) ^ ((m : ℝ) / 8)) ^ 8 =
        ((ballOf x).card : ℝ) ^ 8 * ((1 : ℝ) / 3) ^ m := by
      rw [mul_pow, ← Real.rpow_natCast (((1 : ℝ) / 3) ^ ((m : ℝ) / 8)),
        ← Real.rpow_mul (by norm_num)]
      have hexp : ((m : ℝ) / 8) * (8 : ℕ) = (m : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hrhs : (((4 : ℝ) / 3) ^ m) ^ 8 * (3 : ℝ) ^ m ≤ (32 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm m 8, pow_mul, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      norm_num
    have hcard8 : ((ballOf x).card : ℝ) ^ 8 ≤ (32 : ℝ) ^ m := by
      have h1 : ((ballOf x).card : ℝ) ^ 8 =
          (((ballOf x).card : ℝ) ^ 8 * ((1 : ℝ) / 3) ^ m) * (3 : ℝ) ^ m := by
        rw [mul_assoc, ← mul_pow]; norm_num
      rw [h1, ← hlhs]
      exact (mul_le_mul_of_nonneg_right hpow8 (by positivity)).trans hrhs
    have h32 : (32 : ℝ) ^ m = ((2 : ℝ) ^ ((5 * (m : ℝ)) / 8)) ^ 8 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      have hexp : 5 * (m : ℝ) / 8 * (8 : ℕ) = (5 * m : ℕ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_mul]
      norm_num
    rw [h32] at hcard8
    exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) hcard8
  -- Step 2: take a maximal packing 𝒞 ⊆ 𝒢
  let valid : Set ℕ := {k | ∃ 𝒞 : Finset (Fin m → Bool), 𝒞.card = k ∧ 𝒞 ⊆ 𝒢 ∧
    ∀ x ∈ 𝒞, ∀ y ∈ 𝒞, x ≠ y → m ≤ 8 * (Finset.univ.filter fun i => x i ≠ y i).card}
  have hne : valid.Nonempty := ⟨0, ∅, rfl, Finset.empty_subset _, by simp⟩
  have hbdd : BddAbove valid := ⟨𝒢.card, fun k ⟨𝒞, hc, hsub, _⟩ => hc ▸ Finset.card_le_card hsub⟩
  rcases Nat.sSup_mem hne hbdd with ⟨𝒞, hcard, hsub, hsep⟩
  refine ⟨𝒞, hsub, hsep, ?_⟩
  -- Every z ∈ 𝒢 lies in ballOf x for some x ∈ 𝒞 (by maximality) when m > 0
  have h𝒢_le : (𝒢.card : ℝ) ≤ (𝒞.card : ℝ) * (2 : ℝ) ^ ((5 * (m : ℝ)) / 8) := by
    by_cases hm0 : m = 0
    · subst hm0
      have h𝒢_le1 : 𝒢.card ≤ 1 := by
        have := Finset.card_le_univ 𝒢; simpa using this
      have h𝒢_ge1 : 1 ≤ 𝒢.card := by omega
      have h𝒞_ge1 : 1 ≤ 𝒞.card := by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < 𝒢.card)
        have hmem1 : 1 ∈ valid :=
          ⟨{z}, Finset.card_singleton z, Finset.singleton_subset_iff.mpr hz, by
            intro x hx y hy hxy
            simp only [Finset.mem_singleton] at hx hy
            exact absurd (hx.trans hy.symm) hxy⟩
        rw [hcard]; exact le_csSup hbdd hmem1
      have h1 : (𝒢.card : ℝ) = 1 := by exact_mod_cast le_antisymm h𝒢_le1 h𝒢_ge1
      have h2 : (1 : ℝ) ≤ (𝒞.card : ℝ) := by exact_mod_cast h𝒞_ge1
      simpa [h1] using h2
    · have hcover : 𝒢 ⊆ 𝒞.biUnion ballOf := by
        intro z hz
        by_contra hnot
        simp only [Finset.mem_biUnion, ballOf, Finset.mem_filter, Finset.mem_univ, true_and,
          not_exists, not_and, not_lt] at hnot
        have hz_not : z ∉ 𝒞 := fun hzin => by
          have := hnot z hzin
          have h0 : (Finset.univ.filter fun i : Fin m => z i ≠ z i).card = 0 := by simp
          rw [h0, mul_zero] at this
          omega
        let 𝒞' := insert z 𝒞
        have hmem' : 𝒞'.card ∈ valid := by
          refine ⟨𝒞', rfl, Finset.insert_subset hz hsub, ?_⟩
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · have h := hnot y hy'
            have hsym : (Finset.univ.filter fun i : Fin m => x i ≠ y i).card =
                (Finset.univ.filter fun i : Fin m => y i ≠ x i).card := by
              congr 1; ext i; simp [ne_comm]
            rwa [hsym]
          · exact hnot x hx'
          · exact hsep x hx' y hy' hxy
        have hle := le_csSup hbdd hmem'
        rw [Finset.card_insert_of_notMem hz_not, hcard] at hle
        omega
      have hcard_u : (𝒢.card : ℝ) ≤ ∑ x ∈ 𝒞, ((ballOf x).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      calc (𝒢.card : ℝ)
          ≤ ∑ x ∈ 𝒞, ((ballOf x).card : ℝ) := hcard_u
        _ ≤ ∑ _x ∈ 𝒞, (2 : ℝ) ^ ((5 * (m : ℝ)) / 8) := Finset.sum_le_sum fun x _ => hball_bound x
        _ = (𝒞.card : ℝ) * (2 : ℝ) ^ ((5 * (m : ℝ)) / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h𝒢_real : 3 * (2 : ℝ) ^ (m : ℝ) ≤ 4 * (𝒢.card : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast h𝒢
  have hsplit : (2 : ℝ) ^ (m : ℝ) =
      (2 : ℝ) ^ ((3 * (m : ℝ)) / 8) * (2 : ℝ) ^ ((5 * (m : ℝ)) / 8) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; ring
  have hcomb : 3 * (2 : ℝ) ^ ((3 * (m : ℝ)) / 8) * (2 : ℝ) ^ ((5 * (m : ℝ)) / 8) ≤
      4 * (𝒞.card : ℝ) * (2 : ℝ) ^ ((5 * (m : ℝ)) / 8) := by
    rw [mul_assoc, ← hsplit]
    linarith [h𝒢_real, h𝒢_le]
  exact le_of_mul_le_mul_right hcomb (by positivity)

end CombinatorialPacking


end

end Papers.arxiv_2209_02240
