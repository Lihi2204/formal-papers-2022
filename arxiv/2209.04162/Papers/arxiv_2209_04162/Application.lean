module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Li, Yun Shang, "Improvement of
   quantum walk-based search algorithms in single marked vertex graphs", arXiv:2209.04162v1,
   https://arxiv.org/abs/2209.04162. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04162.Algorithm2

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3 (Slowly Evolving Markov Chains) and Joint Non-Vacuity Witnesses

This module formalizes the adiabatic state-preparation application in Section 3.3
(`main.tex:580–635`) of Li & Shang (`arXiv:2209.04162v1`), together with concrete
non-degenerate Markov chains jointly witnessing all hypotheses of Theorems 1, 2, 3, and Section 3.3.

## Main definitions

- `slowlyEvolvingSchedule`: interpolation schedule `0 = s_0 < s_1 < ⋯ < s_r < 1` connecting the
  target chain `P = P(s_0)` (with stationary state `|π⟩`) to the easy-to-prepare computational
  basis state `|g⟩`.
- `k3UniformChain`, `k3UniformStationary`: 3-state uniform reversible PSD Markov chain on `Fin 3`
  jointly witnessing the repaired-schedule Theorems 1, 2, 3, and Section 3.3.
- `asymTwoStateChain`, `asymTwoStateStationary`: 2-state lazy reversible PSD Markov chain with
  `π(1) = 1 / 1000 ≤ sin²(π / 24)` jointly witnessing the small-`π_g` companion theorems from
  `|π̄⟩`.

## Main results

- `slowly_evolving_markov_chain_sequence`: Section 3.3 (`main.tex:589–635`) for arbitrary
  `π_g ∈ (0, 1)` under the repaired schedule (`s_0 = 0 < s_1 < ⋯ < s_r < 1`): every `P(s_i)` is
  irreducible and reversible with unique stationary distribution `π(s_i)`, `|π(s_i)⟩|v₀⟩` is a
  `1`-eigenvector of `W(P(s_i))`, and every adjacent overlap (including `⟨π(s_r) | g⟩`) is at least
  `q` whenever `r ≥ π / (2 arccos q) - 1`.
- `slowly_evolving_markov_chain_sequence_small_weight`,
  `slowly_evolving_markov_chain_sequence_small_weight_last`: companion exact-`cos(π / (2(r+1)))`
  sequence under the paper's schedule `unmarkedParam` when `π_g ≤ sin²(π / (2(r+1)))`
  (`main.tex:619–634`).
- `witness_theorems_1_2_3_and_application`, `witness_small_weight_theorems`: joint non-vacuity
  theorems instantiating all main results on concrete non-degenerate chains.
-/

namespace Papers.arxiv_2209_04162

open Cslib.Probability Cslib.Quantum Matrix

public section

/-! ## Section 3.3: Slowly Evolving Markov Chain Sequence -/

section SlowlyEvolving

variable {V : Type*}

/-- Slowly evolving interpolation schedule `s_0, s_1, ..., s_r ∈ [0, 1)` (`main.tex:594, 619`),
repaired via `repairedParam` so that `s_0 = 0 < s_1 < ⋯ < s_r < 1` for EVERY `π_g ∈ (0, 1)`. -/
noncomputable def slowlyEvolvingSchedule (π : PMF V) (g : V)
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) (r : ℕ) :
    Fin (r + 1) → Set.Icc (0 : ℝ) 1 :=
  Fin.cases ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (repairedParam π g hgpos hglt r)

/-- `slowlyEvolvingSchedule ... 0 = 0`. -/
@[simp]
theorem slowlyEvolvingSchedule_zero (π : PMF V) (g : V)
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) (r : ℕ) :
    (slowlyEvolvingSchedule π g hgpos hglt r 0).1 = 0 := by
  simp [slowlyEvolvingSchedule]

/-- `slowlyEvolvingSchedule ... i.succ = repairedParam ... i`. -/
@[simp]
theorem slowlyEvolvingSchedule_succ (π : PMF V) (g : V)
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) (r : ℕ) (i : Fin r) :
    slowlyEvolvingSchedule π g hgpos hglt r i.succ = repairedParam π g hgpos hglt r i := by
  simp [slowlyEvolvingSchedule]

/-- Every parameter in `slowlyEvolvingSchedule` satisfies `s_i < 1`. -/
theorem slowlyEvolvingSchedule_lt_one (π : PMF V) (g : V)
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) (r : ℕ) (i : Fin (r + 1)) :
    (slowlyEvolvingSchedule π g hgpos hglt r i).1 < 1 := by
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    rw [slowlyEvolvingSchedule_succ]
    exact repairedParam_lt_one hgpos hglt r j

/-- Helper: strict monotonicity of `s ↦ interpAngle π g s` implies `s₁ < s₂` whenever
`interpAngle π g s₁ < interpAngle π g s₂`. -/
private theorem lt_of_interpAngle_lt {π : PMF V} {g : V}
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1)
    {s₁ s₂ : Set.Icc (0 : ℝ) 1} (hlt : interpAngle π g s₁ < interpAngle π g s₂) :
    s₁.1 < s₂.1 := by
  have hm1 := interpAngle_mem_Icc hgpos s₁
  have hm2 := interpAngle_mem_Icc hgpos s₂
  have hθ0_pos : 0 < Real.arcsin (Real.sqrt (π g).toReal) := arcsin_sqrt_pos hgpos
  have hsin1_pos : 0 < Real.sin (interpAngle π g s₁) :=
    Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hθ0_pos hm1.1) (by linarith [Real.pi_pos, hm1.2])
  have hsin_lt : Real.sin (interpAngle π g s₁) < Real.sin (interpAngle π g s₂) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos, hθ0_pos, hm1.1]) hm2.2 hlt
  have hsq_lt : Real.sin (interpAngle π g s₁) ^ 2 < Real.sin (interpAngle π g s₂) ^ 2 := by
    nlinarith
  rw [sin_interpAngle hgpos s₁, sin_interpAngle hgpos s₂] at hsq_lt
  have h1g : 0 < 1 - (π g).toReal := sub_pos.mpr hglt
  have hden1 : 0 < 1 - s₁.1 * (1 - (π g).toReal) := by nlinarith [s₁.2.2]
  have hden2 : 0 < 1 - s₂.1 * (1 - (π g).toReal) := by nlinarith [s₂.2.2]
  rw [Real.sq_sqrt (div_nonneg hgpos.le hden1.le),
    Real.sq_sqrt (div_nonneg hgpos.le hden2.le)] at hsq_lt
  have hden_lt : 1 - s₂.1 * (1 - (π g).toReal) < 1 - s₁.1 * (1 - (π g).toReal) := by
    by_contra hge
    push Not at hge
    have hdiv_ge := div_le_div_of_nonneg_left hgpos.le hden1 hge
    linarith
  nlinarith

/-- The angle of `slowlyEvolvingSchedule ... i` equals `repairedAngle π g r i.1`. -/
theorem interpAngle_slowlyEvolvingSchedule (π : PMF V) (g : V)
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) (r : ℕ) (i : Fin (r + 1)) :
    interpAngle π g (slowlyEvolvingSchedule π g hgpos hglt r i) = repairedAngle π g r i.1 := by
  refine Fin.cases ?_ ?_ i
  · rw [Fin.val_zero, repairedAngle_zero]
    have hs0 : slowlyEvolvingSchedule π g hgpos hglt r 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
      simp [slowlyEvolvingSchedule]
    rw [hs0]
    have hsin0 : Real.sin (interpAngle π g ⟨0, ⟨le_rfl, zero_le_one⟩⟩) =
        Real.sqrt (π g).toReal := by
      rw [sin_interpAngle hgpos ⟨0, ⟨le_rfl, zero_le_one⟩⟩]
      simp
    have hmem := interpAngle_mem_Icc hgpos ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hθ0_pos : 0 < Real.arcsin (Real.sqrt (π g).toReal) := arcsin_sqrt_pos hgpos
    rw [← Real.arcsin_sin (by linarith [Real.pi_pos, hmem.1]) hmem.2, hsin0]
  · intro j
    rw [slowlyEvolvingSchedule_succ, Fin.val_succ]
    exact interpAngle_repairedParam hgpos hglt r j

private lemma pi_div_le_arccos {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {r : ℕ}
    (hr : Real.pi / (2 * Real.arccos q) - 1 ≤ (r : ℝ)) :
    Real.pi / (2 * (r + 1 : ℕ)) ≤ Real.arccos q := by
  have harc_pos : 0 < Real.arccos q := Real.arccos_pos.mpr hq.2
  have h1 : Real.pi / (2 * Real.arccos q) ≤ (r + 1 : ℕ) := by push_cast; linarith
  have h2 : Real.pi ≤ ((r + 1 : ℕ) : ℝ) * (2 * Real.arccos q) :=
    (div_le_iff₀ (by positivity)).mp h1
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma q_le_cos_pi_div {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {r : ℕ}
    (hr : Real.pi / (2 * Real.arccos q) - 1 ≤ (r : ℝ)) :
    q ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) := by
  calc q = Real.cos (Real.arccos q) := (Real.cos_arccos (by linarith [hq.1]) hq.2.le).symm
    _ ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Real.arccos_le_pi q)
          (pi_div_le_arccos hq hr)

/-- **Section 3.3 (`main.tex:589–635`) — Slowly Evolving Markov Chain Sequence**:
For any irreducible reversible Markov chain `P` with stationary distribution `π`, any starting
vertex `g ∈ V`, reference vertex `v₀`, overlap threshold `q ∈ (0, 1)`, and step count `r : ℕ`
satisfying `π / (2 arccos q) - 1 ≤ r`, the schedule `s = slowlyEvolvingSchedule π g ... r`
constructs a sequence `P(s_0), P(s_1), ..., P(s_r)` (`s_0 = 0 < s_1 < ⋯ < s_r < 1`) with:
1. Every `P(s_i)` is irreducible and reversible with unique stationary distribution `π(s_i)`,
   and `π(s_0) = π` (`main.tex:599`, Krovi Prop. 11);
2. Every `|π(s_i)⟩ ⊗ |v₀⟩` is a `1`-eigenvector of `W(P(s_i))` (`main.tex:602–612`);
3. Every adjacent quantum stationary state pair has real overlap
   `⟨π(s_i) | π(s_{i+1})⟩ = cos((π/2 - arcsin √π_g) / (r + 1)) ≥ q`, and the endpoint overlaps the
   easy-to-prepare computational basis state `|g⟩` by the same value `≥ q` (`main.tex:625–634`). -/
theorem slowly_evolving_markov_chain_sequence [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π)
    (g v₀ : V) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℕ} (hr : Real.pi / (2 * Real.arccos q) - 1 ≤ (r : ℝ)) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := slowlyEvolvingSchedule π g hgpos hglt r
    let hnorm : ∀ i : Fin (r + 1), 0 < interpNorm π {g} (s i) :=
      fun i ↦ interpNorm_pos (Or.inl (slowlyEvolvingSchedule_lt_one π g hgpos hglt r i))
    let Ps : Fin (r + 1) → MarkovChain V := fun i ↦ interpolatedChain P {g} (s i)
    let πs : Fin (r + 1) → PMF V := fun i ↦ interpolatedStationary π {g} (s i) (hnorm i)
    (s 0).1 = 0 ∧
      StrictMono (fun i : Fin (r + 1) ↦ (s i).1) ∧
      πs 0 = π ∧
      (∀ i : Fin (r + 1),
        IsIrreducible (Ps i) ∧
        (Ps i).IsReversible (πs i) ∧
        (∀ μ : PMF V, (Ps i).IsStationary μ → μ = πs i) ∧
        applyMatrix (walkOperator (Ps i) v₀ : Matrix (V × V) (V × V) ℂ)
          (prodState (quantumStationary (πs i)) (ket v₀)) =
          prodState (quantumStationary (πs i)) (ket v₀)) ∧
      (∀ i : Fin r,
        inner ℂ (quantumStationary (πs i.castSucc)) (quantumStationary (πs i.succ)) =
          (Real.cos ((Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ)) : ℂ) ∧
        q ≤ (inner ℂ (quantumStationary (πs i.castSucc)) (quantumStationary (πs i.succ))).re) ∧
      (inner ℂ (quantumStationary (πs (Fin.last r))) (ket g) =
          (Real.cos ((Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ)) : ℂ) ∧
        q ≤ (inner ℂ (quantumStationary (πs (Fin.last r))) (ket g)).re) := by
  intro hgpos hglt s hnorm Ps πs
  have hθ0_pos : 0 < Real.arcsin (Real.sqrt (π g).toReal) := arcsin_sqrt_pos hgpos
  have hθ0_lt : Real.arcsin (Real.sqrt (π g).toReal) < Real.pi / 2 :=
    arcsin_sqrt_lt_pi_div_two hglt
  have hq_le_cos :
      q ≤ Real.cos ((Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ)) := by
    have hr1_pos : (0 : ℝ) < (r + 1 : ℕ) := by positivity
    have hstep_le :
        (Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ) ≤
          Real.pi / (2 * (r + 1 : ℕ)) := by
      have hnum : Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal) ≤ Real.pi / 2 := by linarith
      calc (Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ)
          ≤ (Real.pi / 2) / (r + 1 : ℕ) := div_le_div_of_nonneg_right hnum hr1_pos.le
        _ = Real.pi / (2 * (r + 1 : ℕ)) := by ring
    have hstep_nn : 0 ≤ (Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ) :=
      div_nonneg (sub_pos.mpr hθ0_lt).le hr1_pos.le
    calc q = Real.cos (Real.arccos q) := (Real.cos_arccos (by linarith [hq.1]) hq.2.le).symm
      _ ≤ Real.cos ((Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ)) :=
          Real.cos_le_cos_of_nonneg_of_le_pi hstep_nn (Real.arccos_le_pi q)
            (hstep_le.trans (pi_div_le_arccos hq hr))
  have hstrict : StrictMono (fun i : Fin (r + 1) ↦ (s i).1) := by
    intro i j hij
    refine lt_of_interpAngle_lt hgpos hglt ?_
    dsimp only [s]
    rw [interpAngle_slowlyEvolvingSchedule, interpAngle_slowlyEvolvingSchedule]
    exact repairedAngle_strictMono hglt r hij
  have hπ0 : πs 0 = π := by
    ext x
    have hs0 : (s 0).1 = 0 := slowlyEvolvingSchedule_zero π g hgpos hglt r
    have hnorm0 : interpNorm π {g} (s 0) = 1 := by
      rw [interpNorm_singleton, hs0]; ring
    have hval : (πs 0 x).toReal = (π x).toReal := by
      by_cases hxg : x = g
      · subst hxg
        rw [interpolatedStationary_apply_of_mem π (s 0) (hnorm 0) (Finset.mem_singleton_self x),
          hnorm0, div_one]
      · rw [interpolatedStationary_apply_of_not_mem π (s 0) (hnorm 0) (by simp [hxg]),
          hs0, hnorm0]
        ring
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hval
  have hstate : ∀ i : Fin (r + 1),
      quantumStationary (πs i) =
        (Real.cos (repairedAngle π g r i.1) : ℂ) • unmarkedStationary π g +
          (Real.sin (repairedAngle π g r i.1) : ℂ) • ket g := by
    intro i
    rw [quantumStationary_interpolated_eq_cos_sin hgpos hglt (s i) (hnorm i),
      interpAngle_slowlyEvolvingSchedule]
  refine ⟨slowlyEvolvingSchedule_zero π g hgpos hglt r, hstrict, hπ0, ?_, ?_, ?_⟩
  · intro i
    have hs_lt := slowlyEvolvingSchedule_lt_one π g hgpos hglt r i
    have hirrs : IsIrreducible (Ps i) := hirr.interpolatedChain {g} hs_lt
    have hrevs : (Ps i).IsReversible (πs i) :=
      isReversible_interpolatedChain hrev {g} (s i) (hnorm i)
    refine ⟨hirrs, hrevs, ?_, walkOperator_quantumStationary hrevs v₀⟩
    intro μ hμ
    exact hirrs.stationary_unique hrevs.isStationary hμ
  · intro i
    have hinner :
        inner ℂ (quantumStationary (πs i.castSucc)) (quantumStationary (πs i.succ)) =
          (Real.cos ((Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ)) : ℂ) := by
      rw [hstate i.castSucc, hstate i.succ, inner_angleState hglt, Fin.val_castSucc, Fin.val_succ,
        repairedAngle_succ_sub]
    refine ⟨hinner, ?_⟩
    rw [hinner, Complex.ofReal_re]
    exact hq_le_cos
  · have hinner_last :
        inner ℂ (quantumStationary (πs (Fin.last r))) (ket g) =
          (Real.cos ((Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ)) : ℂ) := by
      have hket : ket g = (Real.cos (repairedAngle π g r (r + 1)) : ℂ) • unmarkedStationary π g +
          (Real.sin (repairedAngle π g r (r + 1)) : ℂ) • ket g := by
        rw [repairedAngle_last, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      rw [hket]
      rw [hstate (Fin.last r), inner_angleState hglt, Fin.val_last, repairedAngle_succ_sub]
    refine ⟨hinner_last, ?_⟩
    rw [hinner_last, Complex.ofReal_re]
    exact hq_le_cos

/-- **Section 3.3 Companion (`main.tex:619–634`) — Exact `cos(π / (2(r+1)))` Schedule**:
When `(π g).toReal ≤ sin²(π / (2(r+1)))`, the paper's schedule `unmarkedParam` yields `r`
reversible interpolated chains `P(s_1), ..., P(s_r)` (`s_i ∈ [0, 1)`) whose adjacent quantum
stationary states have EXACT inner product `cos(π / (2(r+1))) ≥ q`. -/
theorem slowly_evolving_markov_chain_sequence_small_weight
    [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π)
    (g v₀ : V) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℕ} (hr : Real.pi / (2 * Real.arccos q) - 1 ≤ (r : ℝ))
    (hsmall : (π g).toReal ≤ Real.sin (Real.pi / (2 * (r + 1 : ℕ))) ^ 2) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := unmarkedParam π g hgpos hglt hsmall
    let hnorm : ∀ i : Fin r, 0 < interpNorm π {g} (s i) :=
      fun i ↦ interpNorm_pos (Or.inl (unmarkedParam_lt_one hgpos hglt hsmall i))
    let Ps : Fin r → MarkovChain V := fun i ↦ interpolatedChain P {g} (s i)
    let πs : Fin r → PMF V := fun i ↦ interpolatedStationary π {g} (s i) (hnorm i)
    (∀ i : Fin r,
        IsIrreducible (Ps i) ∧
        (Ps i).IsReversible (πs i) ∧
        applyMatrix (walkOperator (Ps i) v₀ : Matrix (V × V) (V × V) ℂ)
          (prodState (quantumStationary (πs i)) (ket v₀)) =
          prodState (quantumStationary (πs i)) (ket v₀)) ∧
      (∀ (i : Fin r) (hi : i.1 + 1 < r),
        inner ℂ (quantumStationary (πs i)) (quantumStationary (πs ⟨i.1 + 1, hi⟩)) =
          (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) : ℂ) ∧
        q ≤ (inner ℂ (quantumStationary (πs i)) (quantumStationary (πs ⟨i.1 + 1, hi⟩))).re) := by
  intro hgpos hglt s hnorm Ps πs
  have hq_le_cos : q ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) := q_le_cos_pi_div hq hr
  have hstate : ∀ i : Fin r,
      quantumStationary (πs i) =
        (Real.cos (unmarkedAngle r (i.1 + 1)) : ℂ) • unmarkedStationary π g +
          (Real.sin (unmarkedAngle r (i.1 + 1)) : ℂ) • ket g := by
    intro i
    rw [quantumStationary_interpolated_eq_cos_sin hgpos hglt (s i) (hnorm i),
      interpAngle_unmarkedParam]
  refine ⟨?_, ?_⟩
  · intro i
    have hs_lt := unmarkedParam_lt_one hgpos hglt hsmall i
    have hirrs : IsIrreducible (Ps i) := hirr.interpolatedChain {g} hs_lt
    have hrevs : (Ps i).IsReversible (πs i) :=
      isReversible_interpolatedChain hrev {g} (s i) (hnorm i)
    exact ⟨hirrs, hrevs, walkOperator_quantumStationary hrevs v₀⟩
  · intro i hi
    have hinner :
        inner ℂ (quantumStationary (πs i)) (quantumStationary (πs ⟨i.1 + 1, hi⟩)) =
          (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) : ℂ) := by
      rw [hstate i, hstate ⟨i.1 + 1, hi⟩, inner_angleState hglt, unmarkedAngle_succ_sub]
    refine ⟨hinner, ?_⟩
    rw [hinner, Complex.ofReal_re]
    exact hq_le_cos

/-- **Section 3.3 Small-Weight Endpoint Overlap (`main.tex:627–634`)**:
For `0 < r` and `(π g).toReal ≤ sin²(π / (2(r+1)))`, the final chain in
`slowly_evolving_markov_chain_sequence_small_weight` (`s_{r-1}`, corresponding to `s_r` in
1-based indexing) also has exact overlap `cos(π / (2(r+1))) ≥ q` with the target state `|g⟩`. -/
theorem slowly_evolving_markov_chain_sequence_small_weight_last
    [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : MarkovChain V} {π : PMF V}
    (hirr : IsIrreducible P) (hrev : P.IsReversible π)
    (g : V) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {r : ℕ} (hr_pos : 0 < r) (hr : Real.pi / (2 * Real.arccos q) - 1 ≤ (r : ℝ))
    (hsmall : (π g).toReal ≤ Real.sin (Real.pi / (2 * (r + 1 : ℕ))) ^ 2) :
    let hgpos : 0 < (π g).toReal := hirr.stationary_pos hrev.isStationary g
    let hglt : (π g).toReal < 1 := hirr.stationary_lt_one hrev.isStationary g
    let s := unmarkedParam π g hgpos hglt hsmall
    let hnorm : 0 < interpNorm π {g} (s ⟨r - 1, Nat.sub_lt hr_pos zero_lt_one⟩) :=
      interpNorm_pos (Or.inl
        (unmarkedParam_lt_one hgpos hglt hsmall ⟨r - 1, Nat.sub_lt hr_pos zero_lt_one⟩))
    let πlast : PMF V :=
      interpolatedStationary π {g} (s ⟨r - 1, Nat.sub_lt hr_pos zero_lt_one⟩) hnorm
    inner ℂ (quantumStationary πlast) (ket g) =
        (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) : ℂ) ∧
      q ≤ (inner ℂ (quantumStationary πlast) (ket g)).re := by
  intro hgpos hglt s hnorm πlast
  have hq_le_cos : q ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) := q_le_cos_pi_div hq hr
  have hlast_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hr_pos
  have hket : ket g = (Real.cos (unmarkedAngle r (r + 1)) : ℂ) • unmarkedStationary π g +
      (Real.sin (unmarkedAngle r (r + 1)) : ℂ) • ket g := by
    rw [unmarkedAngle_last, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hstate_last : quantumStationary πlast =
      (Real.cos (unmarkedAngle r r) : ℂ) • unmarkedStationary π g +
        (Real.sin (unmarkedAngle r r) : ℂ) • ket g := by
    rw [quantumStationary_interpolated_eq_cos_sin hgpos hglt
      (s ⟨r - 1, Nat.sub_lt hr_pos zero_lt_one⟩) hnorm, interpAngle_unmarkedParam, hlast_eq]
  have hinner : inner ℂ (quantumStationary πlast) (ket g) =
      (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) : ℂ) := by
    rw [hstate_last]
    nth_rw 2 [hket]
    rw [inner_angleState hglt, unmarkedAngle_succ_sub]
  refine ⟨hinner, ?_⟩
  rw [hinner, Complex.ofReal_re]
  exact hq_le_cos

end SlowlyEvolving

/-! ## Concrete Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Uniform stationary distribution `π(x) = 1/3` on `Fin 3`. -/
noncomputable def k3UniformStationary : PMF (Fin 3) :=
  PMF.ofFintype (fun _ : Fin 3 ↦ (1 / 3 : ENNReal)) (by
    rw [Fin.sum_univ_three]
    have h1 : (1 / 3 : ENNReal) + 1 / 3 + 1 / 3 = (3 : ENNReal) / 3 := by
      rw [← ENNReal.add_div, ← ENNReal.add_div]; norm_num
    rw [h1, ENNReal.div_self (by norm_num) (by simp)])

/-- Uniform 3-state Markov chain `P(x, y) = 1/3` on `Fin 3` (`K₃` with self-loops). -/
noncomputable def k3UniformChain : MarkovChain (Fin 3) :=
  ⟨fun _ ↦ k3UniformStationary⟩

/-- `k3UniformChain` is irreducible, reversible w.r.t. `k3UniformStationary`, and positive
semidefinite. -/
theorem k3UniformChain_props :
    IsIrreducible k3UniformChain ∧
      k3UniformChain.IsReversible k3UniformStationary ∧
      IsPositiveSemidefinite k3UniformChain k3UniformStationary := by
  have h13_ne : (1 / 3 : ENNReal) ≠ 0 := by norm_num
  have h13_toReal : ((1 / 3 : ENNReal)).toReal = (1 / 3 : ℝ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one]; norm_num
  have hval : ∀ x y : Fin 3, k3UniformChain x y = (1 / 3 : ENNReal) := fun _ _ ↦ by
    simp [k3UniformChain, k3UniformStationary]
  have hπ : ∀ x : Fin 3, k3UniformStationary x = (1 / 3 : ENNReal) := fun _ ↦ by
    simp [k3UniformStationary]
  refine ⟨?_, ?_, ?_⟩
  · refine isIrreducible_of_reachable fun x y ↦ Relation.ReflTransGen.single ?_
    rw [hval x y]
    exact h13_ne
  · intro x y
    rw [hπ x, hπ y, hval x y, hval y x]
  · refine isPositiveSemidefinite_of_nonneg fun f ↦ ?_
    have hstep : ∀ x : Fin 3, k3UniformChain.stepOp f x = (1 / 3 : ℝ) * ∑ y : Fin 3, f y := by
      intro x
      rw [MarkovChain.stepOp_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hval x y, h13_toReal]
    simp_rw [hstep]
    have hsum : ∑ x : Fin 3, (k3UniformStationary x).toReal * f x *
        ((1 / 3 : ℝ) * ∑ y : Fin 3, f y) =
        (1 / 9 : ℝ) * (∑ x : Fin 3, f x) ^ 2 := by
      simp only [Fin.sum_univ_three, hπ, h13_toReal]
      ring
    rw [hsum]
    positivity

/-- **Joint non-vacuity witness for Theorems 1, 2, 3, and Section 3.3**:
Instantiates `theorem_1_qpe_search_of_ge_eleven`, `theorem_2_qff_search`, `theorem_3_qsampling`,
and `slowly_evolving_markov_chain_sequence` simultaneously on the non-degenerate 3-state chain
`k3UniformChain` (`r = 11`, `g = 2`, `v₀ = 0`, `q = 1 / 2`). -/
theorem witness_theorems_1_2_3_and_application :
    (∃ ε : ℝ, 0 < ε ∧ ∃ τ : ℕ,
      let hgpos := k3UniformChain_props.1.stationary_pos k3UniformChain_props.2.1.isStationary 2
      let hglt := k3UniformChain_props.1.stationary_lt_one k3UniformChain_props.2.1.isStationary 2
      let s := repairedParam k3UniformStationary 2 hgpos hglt 11
      let Ψ_out := applyMatrix (alg1MultiRegUnitary k3UniformChain 2 0 s τ : Matrix _ _ ℂ)
        (prodState (prodState (quantumStationary k3UniformStationary) (ket (0 : Fin 3)))
          (ket (0 : Fin 11 → ZMod (2 ^ τ))))
      (4 : ℝ) / 5 < measureProb Ψ_out (Finset.univ.filter fun p ↦ p.1.1 = 2)) ∧
    (∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      let hgpos := k3UniformChain_props.1.stationary_pos k3UniformChain_props.2.1.isStationary 2
      let hglt := k3UniformChain_props.1.stationary_lt_one k3UniformChain_props.2.1.isStationary 2
      let s := repairedParam k3UniformStationary 2 hgpos hglt 11
      let t := ⌈2 * maxHittingTime k3UniformChain k3UniformStationary *
        Real.log (2 * (11 : ℝ) / ε)⌉₊
      let Γ₂ := ⌈Real.sqrt (2 * (t : ℝ) * Real.log (8 * (11 : ℝ) / ε))⌉₊
      let τ := Nat.clog 2 Γ₂
      let Ψ_search := applyMatrix (alg2Unitary k3UniformChain 2 0 s t τ :
        Matrix (QFSReg (Fin 3) τ 11) (QFSReg (Fin 3) τ 11) ℂ)
        (qfsState (0 : Fin 3) τ 11 0 (quantumStationary k3UniformStationary))
      let Ψ_qsamp := applyMatrix (((alg2Unitary k3UniformChain 2 0 s t τ)⁻¹ :
        Matrix.unitaryGroup (QFSReg (Fin 3) τ 11) ℂ) :
        Matrix (QFSReg (Fin 3) τ 11) (QFSReg (Fin 3) τ 11) ℂ)
        (qfsState (0 : Fin 3) τ 11 11 (ket (2 : Fin 3)))
      (4 : ℝ) / 5 < measureProb Ψ_search (Finset.univ.filter fun p ↦ p.1.1.1 = 2) ∧
      (4 : ℝ) / 5 < ‖inner ℂ (qfsState (0 : Fin 3) τ 11 0
        (quantumStationary k3UniformStationary)) Ψ_qsamp‖ ^ 2) ∧
    (∀ i : Fin 11,
      let hgpos := k3UniformChain_props.1.stationary_pos k3UniformChain_props.2.1.isStationary 2
      let hglt := k3UniformChain_props.1.stationary_lt_one k3UniformChain_props.2.1.isStationary 2
      let s := slowlyEvolvingSchedule k3UniformStationary 2 hgpos hglt 11
      let hnorm : ∀ j : Fin 12, 0 < interpNorm k3UniformStationary {2} (s j) :=
        fun j ↦ interpNorm_pos (Or.inl
          (slowlyEvolvingSchedule_lt_one k3UniformStationary 2 hgpos hglt 11 j))
      let πs : Fin 12 → PMF (Fin 3) := fun j ↦
        interpolatedStationary k3UniformStationary {2} (s j) (hnorm j)
      (1 / 2 : ℝ) ≤ (inner ℂ (quantumStationary (πs i.castSucc))
        (quantumStationary (πs i.succ))).re) := by
  obtain ⟨hirr, hrev, hpsd⟩ := k3UniformChain_props
  obtain ⟨ε₁, hε₁, τ₁, h1, _, _⟩ :=
    theorem_1_qpe_search_of_ge_eleven hirr hrev hpsd (2 : Fin 3) (0 : Fin 3) (le_rfl : 11 ≤ 11)
  have hgap : 0 < Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) ^ (11 + 1) - Real.sqrt ((4 : ℝ) / 5) :=
    sub_pos.mpr (sqrt_four_fifths_lt_cos_pow (le_rfl : 11 ≤ 11))
  let ε : ℝ := (Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) ^ (11 + 1) - Real.sqrt ((4 : ℝ) / 5)) / 2
  have hε_pos : 0 < ε := half_pos hgap
  have hε_le : ε ≤ 1 := by
    have hcos_le : Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) ^ (11 + 1) ≤ 1 := by
      have hnn : 0 ≤ Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,
          show (0 : ℝ) ≤ Real.pi / (2 * (11 + 1 : ℕ)) by positivity], by
          push_cast; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith [Real.pi_pos]⟩
      calc Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) ^ (11 + 1)
          ≤ 1 ^ (11 + 1) := pow_le_pow_left₀ hnn (Real.cos_le_one _) 12
        _ = 1 := one_pow _
    dsimp [ε]; linarith [Real.sqrt_nonneg ((4 : ℝ) / 5)]
  have hε_lt :
      ε < Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) ^ (11 + 1) - Real.sqrt ((4 : ℝ) / 5) := by
    dsimp [ε]; linarith
  have hcomp := theorem_2_complexity_bounds (by norm_num : 0 < 11)
    (one_le_maxHittingTime hirr hrev) hε_pos hε_le
  rcases hcomp with ⟨ht_pos, ht_ge, _, hτ_ge, _, _⟩
  have hthm2 := theorem_2_qff_search hirr hrev hpsd (2 : Fin 3) (0 : Fin 3) (by norm_num : 0 < 11)
    hε_pos hε_le hε_lt ht_pos ht_ge hτ_ge
  have hthm3 := theorem_3_qsampling hirr hrev hpsd (2 : Fin 3) (0 : Fin 3) (by norm_num : 0 < 11)
    hε_pos hε_le hε_lt ht_pos ht_ge hτ_ge
  have harc_half : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hr_app : Real.pi / (2 * Real.arccos (1 / 2 : ℝ)) - 1 ≤ (11 : ℝ) := by
    rw [harc_half]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have heq : Real.pi / (2 * (Real.pi / 3)) - 1 = 1 / 2 := by field_simp [hpi_ne]; ring
    linarith
  have happ := slowly_evolving_markov_chain_sequence hirr hrev (2 : Fin 3) (0 : Fin 3)
    (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num) hr_app
  refine ⟨⟨ε₁, hε₁, τ₁, h1⟩, ⟨ε, hε_pos, hε_le, hthm2.1.trans_le hthm2.2,
    hthm3.1.trans_le hthm3.2.1⟩, fun i ↦ (happ.2.2.2.2.1 i).2⟩

/-- Asymmetric stationary distribution `π(0) = 999/1000, π(1) = 1/1000` on `Fin 2`. -/
noncomputable def asymTwoStateStationary : PMF (Fin 2) :=
  PMF.ofFintype (fun x : Fin 2 ↦ if x = 0 then (999 / 1000 : ENNReal) else (1 / 1000 : ENNReal))
    (by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      rw [← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self (by norm_num) (by simp))

/-- Lazy reversible 2-state Markov chain with stationary weight `π(1) = 1/1000`:
`P(0, 0) = 1997/1998`, `P(0, 1) = 1/1998`, `P(1, 0) = 1/2`, `P(1, 1) = 1/2`. -/
noncomputable def asymTwoStateChain : MarkovChain (Fin 2) :=
  ⟨fun x ↦
    if x = 0 then
      PMF.ofFintype (fun y : Fin 2 ↦
          if y = 0 then (1997 / 1998 : ENNReal) else (1 / 1998 : ENNReal))
        (by
          rw [Fin.sum_univ_two]
          simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
          rw [← ENNReal.add_div]
          norm_num
          exact ENNReal.div_self (by norm_num) (by simp))
    else
      PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ENNReal))
        (by
          rw [Fin.sum_univ_two, ← ENNReal.add_div]
          norm_num
          exact ENNReal.div_self (by norm_num) (by simp))⟩

/-- `asymTwoStateChain` is irreducible, reversible w.r.t. `asymTwoStateStationary`, positive
semidefinite, and satisfies the small-weight condition `π(1) = 1/1000 ≤ sin²(π / 24)`. -/
theorem asymTwoStateChain_props :
    IsIrreducible asymTwoStateChain ∧
      asymTwoStateChain.IsReversible asymTwoStateStationary ∧
      IsPositiveSemidefinite asymTwoStateChain asymTwoStateStationary ∧
      (asymTwoStateStationary 1).toReal ≤ Real.sin (Real.pi / (2 * (11 + 1 : ℕ))) ^ 2 := by
  have h999 : ((999 / 1000 : ENNReal)).toReal = (999 / 1000 : ℝ) := by
    rw [ENNReal.toReal_div]; norm_num
  have h1 : ((1 / 1000 : ENNReal)).toReal = (1 / 1000 : ℝ) := by
    rw [ENNReal.toReal_div]; norm_num
  have h1997 : ((1997 / 1998 : ENNReal)).toReal = (1997 / 1998 : ℝ) := by
    rw [ENNReal.toReal_div]; norm_num
  have h1998 : ((1 / 1998 : ENNReal)).toReal = (1 / 1998 : ℝ) := by
    rw [ENNReal.toReal_div]; norm_num
  have h2 : ((1 / 2 : ENNReal)).toReal = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_div]; norm_num
  have hval00 : asymTwoStateChain 0 0 = (1997 / 1998 : ENNReal) := by
    simp [asymTwoStateChain]
  have hval01 : asymTwoStateChain 0 1 = (1 / 1998 : ENNReal) := by
    simp [asymTwoStateChain]
  have hval10 : asymTwoStateChain 1 0 = (1 / 2 : ENNReal) := by
    simp [asymTwoStateChain]
  have hval11 : asymTwoStateChain 1 1 = (1 / 2 : ENNReal) := by
    simp [asymTwoStateChain]
  have hπ0 : asymTwoStateStationary 0 = (999 / 1000 : ENNReal) := by
    simp [asymTwoStateStationary]
  have hπ1 : asymTwoStateStationary 1 = (1 / 1000 : ENNReal) := by
    simp [asymTwoStateStationary]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isIrreducible_of_reachable fun x y ↦ Relation.ReflTransGen.single ?_
    fin_cases x <;> fin_cases y
    · rw [Fin.zero_eta, hval00]; norm_num
    · rw [Fin.zero_eta, Fin.mk_one, hval01]; norm_num
    · rw [Fin.mk_one, Fin.zero_eta, hval10]; norm_num
    · rw [Fin.mk_one, hval11]; norm_num
  · intro x y
    fin_cases x <;> fin_cases y
    · rfl
    · rw [Fin.zero_eta, Fin.mk_one, hπ0, hπ1, hval01, hval10]
      refine (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.div_ne_top (by norm_num) (by norm_num)))
        (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.div_ne_top (by norm_num) (by norm_num)))).mp ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, h999, h1998, h1, h2]
      norm_num
    · rw [Fin.mk_one, Fin.zero_eta, hπ0, hπ1, hval01, hval10]
      refine (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.div_ne_top (by norm_num) (by norm_num)))
        (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.div_ne_top (by norm_num) (by norm_num)))).mp ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, h999, h1998, h1, h2]
      norm_num
    · rfl
  · refine isPositiveSemidefinite_of_nonneg fun f ↦ ?_
    simp only [Fin.sum_univ_two, MarkovChain.stepOp_apply, Fin.isValue,
      hπ0, hπ1, hval00, hval01, hval10, hval11, h999, h1, h1997, h1998, h2]
    have hsq :
        999 / 1000 * f 0 * (1997 / 1998 * f 0 + 1 / 1998 * f 1) +
          1 / 1000 * f 1 * (1 / 2 * f 0 + 1 / 2 * f 1) =
        1 / 2000 * (f 0 + f 1) ^ 2 + 1996 / 2000 * f 0 ^ 2 := by ring
    rw [hsq]
    positivity
  · rw [hπ1, h1]
    have hsin_ge : (1 / 12 : ℝ) ≤ Real.sin (Real.pi / (2 * (11 + 1 : ℕ))) := by
      have hle_pi2 : Real.pi / (2 * (11 + 1 : ℕ)) ≤ Real.pi / 2 := by
        push_cast
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        linarith [Real.pi_pos]
      have hmul := Real.mul_le_sin (x := Real.pi / (2 * (11 + 1 : ℕ))) (by positivity) hle_pi2
      have hsimp : 2 / Real.pi * (Real.pi / (2 * (11 + 1 : ℕ))) = 1 / 12 := by
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        push_cast; field_simp [hpi_ne]
      linarith
    have hsq : (1 / 12 : ℝ) ^ 2 ≤ Real.sin (Real.pi / (2 * (11 + 1 : ℕ))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hsin_ge 2
    linarith

/-- **Joint non-vacuity witness for the small-`π_g` companion theorems (`|π̄⟩` initialization)**:
Instantiates `theorem_1_qpe_search_from_unmarked`, `theorem_2_qff_search_from_unmarked`, and
`slowly_evolving_markov_chain_sequence_small_weight` on `asymTwoStateChain` (`r = 11`, `g = 1`,
`v₀ = 0`, `q = 1 / 2`). -/
theorem witness_small_weight_theorems :
    let hirr := asymTwoStateChain_props.1
    let hrev := asymTwoStateChain_props.2.1
    let hsmall := asymTwoStateChain_props.2.2.2
    let hgpos := hirr.stationary_pos hrev.isStationary 1
    let hglt := hirr.stationary_lt_one hrev.isStationary 1
    let s := unmarkedParam asymTwoStateStationary 1 hgpos hglt hsmall
    (∃ τ : ℕ,
      let Ψ_out := applyMatrix (alg1MultiRegUnitary asymTwoStateChain 1 0 s τ : Matrix _ _ ℂ)
        (prodState (prodState (unmarkedStationary asymTwoStateStationary 1) (ket (0 : Fin 2)))
          (ket (0 : Fin 11 → ZMod (2 ^ τ))))
      (4 : ℝ) / 5 < measureProb Ψ_out (Finset.univ.filter fun p ↦ p.1.1 = 1)) ∧
    (∃ t τ : ℕ,
      let Ψ_out := applyMatrix (alg2Unitary asymTwoStateChain 1 0 s t τ :
        Matrix (QFSReg (Fin 2) τ 11) (QFSReg (Fin 2) τ 11) ℂ)
        (qfsState (0 : Fin 2) τ 11 0 (unmarkedStationary asymTwoStateStationary 1))
      (4 : ℝ) / 5 < measureProb Ψ_out (Finset.univ.filter fun p ↦ p.1.1.1 = 1)) ∧
    (∀ (i : Fin 11) (hi : i.1 + 1 < 11),
      let hnorm : ∀ j : Fin 11, 0 < interpNorm asymTwoStateStationary {1} (s j) :=
        fun j ↦ interpNorm_pos (Or.inl (unmarkedParam_lt_one hgpos hglt hsmall j))
      let πs : Fin 11 → PMF (Fin 2) := fun j ↦
        interpolatedStationary asymTwoStateStationary {1} (s j) (hnorm j)
      (1 / 2 : ℝ) ≤ (inner ℂ (quantumStationary (πs i))
        (quantumStationary (πs ⟨i.1 + 1, hi⟩))).re) := by
  obtain ⟨hirr, hrev, hpsd, hsmall⟩ := asymTwoStateChain_props
  have hgap : 0 < Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) ^ (11 + 1) - Real.sqrt ((4 : ℝ) / 5) :=
    sub_pos.mpr (sqrt_four_fifths_lt_cos_pow (le_rfl : 11 ≤ 11))
  let ε : ℝ := (Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) ^ (11 + 1) - Real.sqrt ((4 : ℝ) / 5)) / 2
  have hε_pos : 0 < ε := half_pos hgap
  have hε_le : ε ≤ 1 := by
    have hcos_le : Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) ^ (11 + 1) ≤ 1 := by
      have hnn : 0 ≤ Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,
          show (0 : ℝ) ≤ Real.pi / (2 * (11 + 1 : ℕ)) by positivity], by
          push_cast; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith [Real.pi_pos]⟩
      calc Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) ^ (11 + 1)
          ≤ 1 ^ (11 + 1) := pow_le_pow_left₀ hnn (Real.cos_le_one _) 12
        _ = 1 := one_pow _
    dsimp [ε]; linarith [Real.sqrt_nonneg ((4 : ℝ) / 5)]
  have hε_lt :
      ε < Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) ^ (11 + 1) - Real.sqrt ((4 : ℝ) / 5) := by
    dsimp [ε]; linarith
  let Γ₁ : ℝ := (11 : ℝ) * Real.pi *
    Real.sqrt (maxHittingTime asymTwoStateChain asymTwoStateStationary) / (Real.sqrt 2 * ε)
  have hΓ₁_ge : 1 ≤ Γ₁ := by
    dsimp [Γ₁]
    have hHT1 : 1 ≤ Real.sqrt (maxHittingTime asymTwoStateChain asymTwoStateStationary) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (one_le_maxHittingTime hirr hrev)
    have hpi : 3 < Real.pi := by linarith [Real.pi_gt_d4]
    have hrt2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [one_le_div (by positivity)]
    nlinarith
  obtain ⟨hτ₁, _, _⟩ := theorem_1_complexity_bounds 11 hΓ₁_ge
  have hthm1 := theorem_1_qpe_search_from_unmarked hirr hrev hpsd (1 : Fin 2) (0 : Fin 2) 11
    hsmall hε_pos hε_lt hτ₁
  have hcomp2 := theorem_2_complexity_bounds (by norm_num : 0 < 11)
    (one_le_maxHittingTime hirr hrev) hε_pos hε_le
  rcases hcomp2 with ⟨ht_pos, ht_ge, _, hτ₂_ge, _, _⟩
  have hthm2 := theorem_2_qff_search_from_unmarked hirr hrev hpsd (1 : Fin 2) (0 : Fin 2)
    (by norm_num : 0 < 11) hsmall hε_pos hε_le hε_lt ht_pos ht_ge hτ₂_ge
  have harc_half : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hr_app : Real.pi / (2 * Real.arccos (1 / 2 : ℝ)) - 1 ≤ (11 : ℝ) := by
    rw [harc_half]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have heq : Real.pi / (2 * (Real.pi / 3)) - 1 = 1 / 2 := by field_simp [hpi_ne]; ring
    linarith
  have happ := slowly_evolving_markov_chain_sequence_small_weight hirr hrev (1 : Fin 2) (0 : Fin 2)
    (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num) hr_app hsmall
  refine ⟨⟨Nat.clog 2 ⌈Γ₁⌉₊, hthm1.1.trans_le hthm1.2⟩,
    ⟨⌈2 * maxHittingTime asymTwoStateChain asymTwoStateStationary * Real.log (2 * (11 : ℝ) / ε)⌉₊,
      Nat.clog 2 ⌈Real.sqrt (2 * (⌈2 * maxHittingTime asymTwoStateChain asymTwoStateStationary *
        Real.log (2 * (11 : ℝ) / ε)⌉₊ : ℝ) * Real.log (8 * (11 : ℝ) / ε))⌉₊,
      hthm2.1.trans_le hthm2.2⟩,
    fun i hi ↦ (happ.2 i hi).2⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2209_04162
