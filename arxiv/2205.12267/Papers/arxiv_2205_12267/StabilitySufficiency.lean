module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Yonghui Li,
   Branka Vucetic, "DRL-based Resource Allocation in Remote State Estimation", arXiv:2205.12267
   (v1), https://arxiv.org/abs/2205.12267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12267.MdpModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Sufficient Stability Condition (Proposition 1(a))

Formalizes Proposition 1(a) (`eq:suf` and Appendix (a)) of *DRL-based Resource Allocation in
Remote State Estimation* (`arXiv:2205.12267v1`) under standard Lean axioms across all three
multiple-access schemes (`AccessScheme`: `.oma`, `.noma2`, `.noma3`):

* **Max-AoI persistent policy**: `maxAoiSensor`, `persistentAction`, `persistentPolicy`, and
  `schemeFailProb_persistentPolicy` (plus `noma2FailProbRepaired_persistentAction`).
* **Combinatorial block decomposition & uniform MSE bound**:
  `exists_bound_expectedTotalCost_persistentPolicy`.
* **Mean-square stability & discounted cost finiteness**: `proposition_1a_sufficiency` and
  `proposition_1a_sufficiency_dirac`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12267

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

/-! ### 1. Max-AoI persistent scheduling policy -/

section PersistentPolicy

/-- Smallest sensor index `n : Fin N` achieving the maximum AoI in `τ`. -/
def maxAoiSensor {N : ℕ} [NeZero N] (τ : AoIVec N) : Fin N :=
  (Finset.univ.filter fun n : Fin N ↦ τ n = Finset.univ.sup' Finset.univ_nonempty τ).min'
    (by obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty τ
        exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn.symm⟩⟩)

/-- Definitional unfolding of `maxAoiSensor`. -/
theorem maxAoiSensor_def {N : ℕ} [NeZero N] (τ : AoIVec N) :
    maxAoiSensor τ = (Finset.univ.filter fun n : Fin N ↦
      τ n = Finset.univ.sup' Finset.univ_nonempty τ).min'
      (by obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty τ
          exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn.symm⟩⟩) := by rfl

/-- The sensor `maxAoiSensor τ` achieves the maximum AoI across all sensors. -/
theorem aoi_maxAoiSensor_eq_sup {N : ℕ} [NeZero N] (τ : AoIVec N) :
    τ (maxAoiSensor τ) = Finset.univ.sup' Finset.univ_nonempty τ := by
  rw [maxAoiSensor_def]
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun n : Fin N ↦
    τ n = Finset.univ.sup' Finset.univ_nonempty τ) _)).2

/-- Every sensor's AoI is bounded above by the AoI of `maxAoiSensor τ`. -/
theorem le_maxAoiSensor {N : ℕ} [NeZero N] (τ : AoIVec N) (n : Fin N) :
    τ n ≤ τ (maxAoiSensor τ) := by
  rw [aoi_maxAoiSensor_eq_sup τ]; exact Finset.le_sup' τ (Finset.mem_univ n)

/-- Every sensor strictly preceding `maxAoiSensor τ` has strictly smaller AoI. -/
theorem lt_maxAoiSensor_of_lt {N : ℕ} [NeZero N] {τ : AoIVec N} {n : Fin N}
    (hn : n < maxAoiSensor τ) : τ n < τ (maxAoiSensor τ) := by
  by_contra hle
  have heq : τ n = Finset.univ.sup' Finset.univ_nonempty τ :=
    le_antisymm (Finset.le_sup' τ (Finset.mem_univ n))
      ((aoi_maxAoiSensor_eq_sup τ).symm ▸ not_lt.mp hle)
  exact hn.not_ge (Finset.min'_le _ n (Finset.mem_filter.mpr ⟨Finset.mem_univ n, heq⟩))

/-- Persistence property of `maxAoiSensor`: if every sensor either resets to `1` or increments by
`1`, and `maxAoiSensor τ` increments by `1`, then `maxAoiSensor τ' = maxAoiSensor τ`. -/
theorem maxAoiSensor_step_eq_of_fail {N : ℕ} [NeZero N] {τ τ' : AoIVec N}
    (hstep : ∀ n : Fin N, τ' n = 1 ∨ τ' n = τ n + 1)
    (hfail : τ' (maxAoiSensor τ) = τ (maxAoiSensor τ) + 1) :
    maxAoiSensor τ' = maxAoiSensor τ := by
  let j := maxAoiSensor τ
  have h1lt : (1 : ℕ+) < τ' j := by
    change 1 < (τ' j).val; rw [hfail]; change 1 < (τ j).val + 1; have := (τ j).pos; omega
  have hle : ∀ k : Fin N, τ' k ≤ τ' j := fun k ↦ (hstep k).elim (· ▸ h1lt.le) fun hk ↦ by
    rw [hk, hfail]; exact add_le_add (le_maxAoiSensor τ k) le_rfl
  have hsup : Finset.univ.sup' Finset.univ_nonempty τ' = τ' j :=
    le_antisymm (Finset.sup'_le _ _ fun k _ ↦ hle k) (Finset.le_sup' τ' (Finset.mem_univ j))
  refine le_antisymm
    (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsup.symm⟩)) ?_
  by_contra hlt
  have hstrict : τ' (maxAoiSensor τ') < τ' j := by
    rcases hstep (maxAoiSensor τ') with h1 | hinc
    · exact h1 ▸ h1lt
    · rw [hinc, hfail]
      exact add_lt_add_of_lt_of_le (lt_maxAoiSensor_of_lt (not_le.mp hlt)) le_rfl
  exact hstrict.not_ge (le_maxAoiSensor τ' j)

/-- Persistent single-sensor full-power best-channel action targeting `nStar` under `sc`. -/
def persistentAction {N M : ℕ} {Pmax : ℝ} {G : Type*} (sc : AccessScheme) (hMN : M ≤ N)
    [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ) (g : Fin N → Fin M → G) (nStar : Fin N) :
    SchemeAction N M Pmax sc :=
  match sc with
  | .oma => omaPersistentAction hMN gain g nStar
  | .noma2 => noma2SingleAction hP gain g nStar
  | .noma3 => noma3SingleAction gain hP nStar g

/-- Definitional unfolding of `persistentAction`. -/
theorem persistentAction_def {N M : ℕ} {Pmax : ℝ} {G : Type*} (sc : AccessScheme) (hMN : M ≤ N)
    [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ) (g : Fin N → Fin M → G) (nStar : Fin N) :
    persistentAction sc hMN hP gain g nStar = match sc with
      | .oma => omaPersistentAction hMN gain g nStar
      | .noma2 => noma2SingleAction hP gain g nStar
      | .noma3 => noma3SingleAction gain hP nStar g := by cases sc <;> rfl

/-- Evaluation of `persistentAction` for Scenario 1 (OMA). -/
@[simp] theorem persistentAction_oma {N M : ℕ} {Pmax : ℝ} {G : Type*} (hMN : M ≤ N) [NeZero M]
    (hP : 0 ≤ Pmax) (gain : G → ℝ) (g : Fin N → Fin M → G) (nStar : Fin N) :
    persistentAction (Pmax := Pmax) .oma hMN hP gain g nStar =
      omaPersistentAction hMN gain g nStar := by rfl

/-- Evaluation of `persistentAction` for Scenario 2 (single-channel NOMA). -/
@[simp] theorem persistentAction_noma2 {N M : ℕ} {Pmax : ℝ} {G : Type*} (hMN : M ≤ N)
    [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ) (g : Fin N → Fin M → G) (nStar : Fin N) :
    persistentAction (Pmax := Pmax) .noma2 hMN hP gain g nStar =
      noma2SingleAction hP gain g nStar := by rfl

/-- Evaluation of `persistentAction` for Scenario 3 (IRC-SIC NOMA). -/
@[simp] theorem persistentAction_noma3 {N M : ℕ} {Pmax : ℝ} {G : Type*} (hMN : M ≤ N)
    [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ) (g : Fin N → Fin M → G) (nStar : Fin N) :
    persistentAction (Pmax := Pmax) .noma3 hMN hP gain g nStar =
      noma3SingleAction gain hP nStar g := by rfl

/-- Stationary deterministic persistent max-AoI scheduling policy under scheme `sc`. -/
def persistentPolicy {N M : ℕ} {Pmax : ℝ} {G : Type*} [NeZero N] (sc : AccessScheme)
    (hMN : M ≤ N) [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ) : StationaryPolicy N M G Pmax sc :=
  fun st ↦ persistentAction sc hMN hP gain st.channel (maxAoiSensor st.aoi)

/-- Definitional unfolding of `persistentPolicy`. -/
theorem persistentPolicy_def {N M : ℕ} {Pmax : ℝ} {G : Type*} [NeZero N] (sc : AccessScheme)
    (hMN : M ≤ N) [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ) :
    persistentPolicy sc hMN hP gain =
      fun st ↦ persistentAction sc hMN hP gain st.channel (maxAoiSensor st.aoi) := by rfl

/-- Evaluation of `persistentPolicy` at state `st`. -/
@[simp] theorem persistentPolicy_apply {N M : ℕ} {Pmax : ℝ} {G : Type*} [NeZero N]
    (sc : AccessScheme) (hMN : M ≤ N) [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ)
    (st : MdpState N M G) :
    persistentPolicy sc hMN hP gain st =
      persistentAction sc hMN hP gain st.channel (maxAoiSensor st.aoi) := by rfl

/-- Under `persistentAction`, the targeted sensor `nStar` achieves best-channel failure
probability `psiEntry` across all three multiple-access schemes. -/
theorem schemeFailProb_persistentAction {N M : ℕ} {Pmax σSq b l : ℝ} {G : Type*}
    (sc : AccessScheme) (hMN : M ≤ N) [NeZero M] (hP : 0 < Pmax) (hσ : 0 < σSq)
    {gain : G → ℝ} (hgain : ∀ u, 0 < gain u) {coeff : G → ℂ}
    (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u) (g : Fin N → Fin M → G) (nStar : Fin N) :
    schemeFailProb gain coeff σSq b l g sc (persistentAction sc hMN hP.le gain g nStar) nStar =
      psiEntry gain Pmax σSq b l (g nStar) := by
  cases sc
  · rw [persistentAction_oma, schemeFailProb_oma]
    exact omaPersistentAction_failProb_eq hMN gain Pmax σSq b l g nStar
  · rw [persistentAction_noma2, schemeFailProb_noma2]
    exact noma2FailProb_noma2SingleAction_self hP.le gain σSq b l g nStar
  · rw [persistentAction_noma3, schemeFailProb_noma3]
    exact noma3FailProb_noma3SingleAction hgain hP hσ b l hcoeff nStar g

/-- Under `persistentPolicy`, the max-AoI sensor achieves `psiEntry` at every MDP state. -/
theorem schemeFailProb_persistentPolicy {N M : ℕ} [NeZero N] [NeZero M] {Pmax σSq b l : ℝ}
    {G : Type*} (sc : AccessScheme) (hMN : M ≤ N) (hP : 0 < Pmax) (hσ : 0 < σSq)
    {gain : G → ℝ} (hgain : ∀ u, 0 < gain u) {coeff : G → ℂ}
    (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u) (st : MdpState N M G) :
    schemeFailProb gain coeff σSq b l st.channel sc
        (persistentPolicy sc hMN hP.le gain st) (maxAoiSensor st.aoi) =
      psiEntry gain Pmax σSq b l (st.channel (maxAoiSensor st.aoi)) :=
  schemeFailProb_persistentAction sc hMN hP hσ hgain hcoeff st.channel (maxAoiSensor st.aoi)

/-- Under `persistentAction .noma2`, the repaired Scenario 2 failure formula yields `psiEntry`
for the targeted sensor `nStar`. -/
theorem noma2FailProbRepaired_persistentAction {N M : ℕ} {Pmax : ℝ} {G : Type*} (hMN : M ≤ N)
    [NeZero M] (hP : 0 ≤ Pmax) (gain : G → ℝ) (σSq b l : ℝ) (g : Fin N → Fin M → G)
    (nStar : Fin N) :
    noma2FailProbRepaired gain σSq b l g (persistentAction .noma2 hMN hP gain g nStar) nStar =
      psiEntry gain Pmax σSq b l (g nStar) := by
  rw [persistentAction_noma2]
  exact noma2FailProbRepaired_noma2SingleAction_self hP gain σSq b l g nStar

end PersistentPolicy

/-! ### 2. Combinatorial trajectory decomposition and multi-block Markov bounds -/

section BlockDecomposition

private def validSteps {N M : ℕ} {G : Type*} (t : ℕ) (ω : ℕ → MdpState N M G) : Prop :=
  ∀ r < t, ∀ n : Fin N, (ω (r + 1)).aoi n = 1 ∨ (ω (r + 1)).aoi n = (ω r).aoi n + 1
private def failSince {N M : ℕ} {G : Type*} (s t : ℕ) (n₀ : Fin N)
    (ω : ℕ → MdpState N M G) : Prop :=
  (s = 0 ∨ (ω s).aoi n₀ = 1) ∧ ∀ r ∈ Finset.Ico s t, (ω (r + 1)).aoi n₀ = (ω r).aoi n₀ + 1
private lemma ae_validSteps {N M : ℕ} {Pmax : ℝ} {G : Type*} [Fintype G] (gain : G → ℝ)
    (coeff : G → ℂ) (σSq b l : ℝ) (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ)
    (hM_nn : ∀ n i j, 0 ≤ Mmat n i j) (hM_row : ∀ n i, ∑ j, Mmat n i j = 1)
    (ν₀ : Measure (MdpState N M G)) [SFinite ν₀] (sc : AccessScheme)
    (π : StationaryPolicy N M G Pmax sc) (t : ℕ) :
    ∀ᵐ ω ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π), validSteps t ω := by
  filter_upwards [Filter.eventually_all.mpr fun r : Fin t ↦
    ae_aoi_step_or gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π r.1] with ω hω r hr n
  exact hω ⟨r, hr⟩ n
private lemma failSince_aoi_val {N M : ℕ} {G : Type*} {s t : ℕ} {n₀ : Fin N}
    {ω : ℕ → MdpState N M G} (hfail : failSince s t n₀ ω) :
    ∀ d ≤ t - s, ((ω (s + d)).aoi n₀).val = ((ω s).aoi n₀).val + d := by
  intro d hd; induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, hfail.2 _ (Finset.mem_Ico.mpr ⟨Nat.le_add_right s d, by omega⟩)]
    change ((ω (s + d)).aoi n₀).val + 1 = ((ω s).aoi n₀).val + (d + 1)
    rw [ih (Nat.le_of_succ_le hd), Nat.add_assoc]
private lemma exists_failSince_of_validSteps {N M : ℕ} {G : Type*} {t : ℕ} {n₀ : Fin N} {K₀ : ℕ+}
    {ω : ℕ → MdpState N M G} (hvalid : validSteps t ω) (h0 : (ω 0).aoi n₀ ≤ K₀) :
    ∃ s ∈ Finset.range (t + 1),
      failSince s t n₀ ω ∧ ((ω t).aoi n₀).val ≤ K₀.val + (t - s) := by
  let S₀ := (Finset.range (t + 1)).filter fun s ↦ s = 0 ∨ (ω s).aoi n₀ = 1
  have h0_mem : 0 ∈ S₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), Or.inl rfl⟩
  let s := S₀.max' ⟨0, h0_mem⟩
  have hs_mem := Finset.mem_filter.mp (Finset.max'_mem S₀ ⟨0, h0_mem⟩)
  have hs_le : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem.1)
  have hfail : failSince s t n₀ ω := ⟨hs_mem.2, fun r hr ↦ (hvalid r (Finset.mem_Ico.mp hr).2
    n₀).resolve_left fun h1 ↦ (Finset.le_max' S₀ (r + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hr).2; omega), Or.inr h1⟩)).not_gt
      (Nat.lt_succ_of_le (Finset.mem_Ico.mp hr).1)⟩
  refine ⟨s, hs_mem.1, hfail, ?_⟩
  have hval := failSince_aoi_val hfail (t - s) le_rfl
  rw [Nat.add_sub_of_le hs_le] at hval; rw [hval]
  rcases hs_mem.2 with hs0 | hs1
  · dsimp only [s]; rw [hs0]; exact Nat.add_le_add_right h0 (t - 0)
  · have hk := K₀.pos; rw [hs1, PNat.val_ofNat]; omega
private def resetTimes {N M : ℕ} [NeZero N] {G : Type*} (s t : ℕ)
    (ω : ℕ → MdpState N M G) : Finset ℕ :=
  (Finset.Ico s t).filter fun u ↦ (ω (u + 1)).aoi (maxAoiSensor (ω u).aoi) = 1
private lemma resetTimes_card_lt {N M : ℕ} [NeZero N] {G : Type*} {s t : ℕ} {n₀ : Fin N}
    {ω : ℕ → MdpState N M G} (hvalid : validSteps t ω) (hfail : failSince s t n₀ ω) :
    (resetTimes s t ω).card < N := by
  let S := resetTimes s t ω; let f (u : ℕ) := maxAoiSensor (ω u).aoi
  have himg : ∀ u ∈ S, f u ∈ Finset.univ.erase n₀ := fun u hu ↦ Finset.mem_erase.mpr ⟨fun heq ↦ by
    have hu' := Finset.mem_filter.mp hu; have := ((ω u).aoi n₀).pos
    have h1 : (ω (u + 1)).aoi n₀ = 1 := by simpa [f, heq] using hu'.2
    have hval : ((ω (u + 1)).aoi n₀).val = ((ω u).aoi n₀).val + 1 :=
      congrArg PNat.val (hfail.2 u hu'.1)
    rw [h1, PNat.val_ofNat] at hval; omega, Finset.mem_univ _⟩
  have hinj : Set.InjOn f S := by
    intro u₁ hu₁ u₂ hu₂ hfeq; by_contra hne
    wlog hlt : u₁ < u₂ generalizing u₁ u₂
    · exact this hu₂ hu₁ hfeq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hu₁' := Finset.mem_filter.mp hu₁; have hu₂' := Finset.mem_filter.mp hu₂
    have hs_u₁ := (Finset.mem_Ico.mp hu₁'.1).1; have hu₂_t := (Finset.mem_Ico.mp hu₂'.1).2
    let j := f u₁
    have hlt_step : ∀ d, u₁ + 1 + d ≤ t → (ω (u₁ + 1 + d)).aoi j < (ω (u₁ + 1 + d)).aoi n₀ :=
      fun d hd ↦ by
      induction d with
      | zero =>
        change ((ω (u₁ + 1)).aoi j).val < ((ω (u₁ + 1)).aoi n₀).val
        rw [show (ω (u₁ + 1)).aoi j = 1 from hu₁'.2, PNat.val_ofNat, hfail.2 u₁ hu₁'.1]
        change 1 < ((ω u₁).aoi n₀).val + 1; have := ((ω u₁).aoi n₀).pos; omega
      | succ d ih =>
        let v := u₁ + 1 + d
        have hv : v ∈ Finset.Ico s t := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have ih' : ((ω v).aoi j).val < ((ω v).aoi n₀).val := ih (by omega)
        change ((ω (v + 1)).aoi j).val < ((ω (v + 1)).aoi n₀).val; rw [hfail.2 v hv]
        rcases hvalid v (Finset.mem_Ico.mp hv).2 j with hj1 | hjinc
        · rw [hj1, PNat.val_ofNat]; change 1 < ((ω v).aoi n₀).val + 1
          have := ((ω v).aoi n₀).pos; omega
        · rw [hjinc]; change ((ω v).aoi j).val + 1 < ((ω v).aoi n₀).val + 1; omega
    have hlt_u2 := hlt_step (u₂ - (u₁ + 1)) (by omega)
    rw [show u₁ + 1 + (u₂ - (u₁ + 1)) = u₂ by omega] at hlt_u2
    have hle_u2 := le_maxAoiSensor (ω u₂).aoi n₀
    rw [show maxAoiSensor (ω u₂).aoi = j from hfeq.symm] at hle_u2
    exact hlt_u2.not_ge hle_u2
  have hle := Finset.card_le_card_of_injOn f himg hinj
  rw [Finset.card_erase_of_mem (Finset.mem_univ n₀), Finset.card_univ, Fintype.card_fin] at hle
  have := NeZero.pos N; dsimp only [S] at hle; omega
private def blockStart (s : ℕ) (S : Finset ℕ) (i : Fin (S.card + 1)) : ℕ :=
  if h : i.1 = 0 then s else S.orderEmbOfFin rfl ⟨i.1 - 1, by omega⟩ + 1
private def blockEnd (t : ℕ) (S : Finset ℕ) (i : Fin (S.card + 1)) : ℕ :=
  if h : i.1 < S.card then S.orderEmbOfFin rfl ⟨i.1, h⟩ else t
private lemma blockStart_le_blockEnd {s t : ℕ} {S : Finset ℕ} (hs : s ≤ t)
    (hS : S ⊆ Finset.Ico s t) (i : Fin (S.card + 1)) : blockStart s S i ≤ blockEnd t S i := by
  dsimp only [blockStart, blockEnd]
  have he : ∀ k : Fin S.card, s ≤ S.orderEmbOfFin rfl k ∧ S.orderEmbOfFin rfl k < t := fun k ↦
    Finset.mem_Ico.mp (hS (Finset.orderEmbOfFin_mem S rfl k))
  by_cases h0 : i.1 = 0
  · simp only [h0, ↓reduceDIte]; split_ifs with hlt; exacts [(he ⟨0, hlt⟩).1, hs]
  · simp only [h0, ↓reduceDIte]; split_ifs with hlt
    · exact Nat.succ_le_of_lt ((S.orderEmbOfFin rfl).strictMono
        (show (⟨i.1 - 1, by omega⟩ : Fin S.card) < ⟨i.1, hlt⟩ by change i.1 - 1 < i.1; omega))
    · exact Nat.succ_le_of_lt (he ⟨i.1 - 1, by omega⟩).2
private lemma s_le_blockStart {s t : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Ico s t)
    (i : Fin (S.card + 1)) : s ≤ blockStart s S i := by
  dsimp only [blockStart]; split_ifs with h0
  · exact le_rfl
  · exact (Finset.mem_Ico.mp (hS (Finset.orderEmbOfFin_mem S rfl ⟨i.1 - 1, by omega⟩))).1.trans
      (Nat.le_succ _)
private lemma blockEnd_le_blockStart_succ {s t : ℕ} (S : Finset ℕ) (i : Fin (S.card + 1))
    (hi : i.1 + 1 < S.card + 1) : blockEnd t S i ≤ blockStart s S ⟨i.1 + 1, hi⟩ := by
  dsimp only [blockEnd, blockStart]; have hlt : i.1 < S.card := by omega
  simp only [hlt, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  exact Nat.le_succ _
private lemma blockEnd_le {s t : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Ico s t)
    (i : Fin (S.card + 1)) : blockEnd t S i ≤ t := by
  dsimp only [blockEnd]; split_ifs with hlt
  · exact (Finset.mem_Ico.mp (hS (Finset.orderEmbOfFin_mem S rfl ⟨i.1, hlt⟩))).2.le
  · exact le_rfl
private lemma sum_block_len {s t : ℕ} {S : Finset ℕ} (hs : s ≤ t) (hS : S ⊆ Finset.Ico s t) :
    ∑ i : Fin (S.card + 1), (blockEnd t S i - blockStart s S i) = (t - s) - S.card := by
  have hcard : S.card ≤ t - s := by simpa [Nat.card_Ico] using Finset.card_le_card hS
  let e := S.orderEmbOfFin (rfl : S.card = S.card)
  have hEnd : ∑ i : Fin (S.card + 1), (blockEnd t S i : ℤ) =
      (∑ j : Fin S.card, (e j : ℤ)) + (t : ℤ) := by
    rw [Fin.sum_univ_castSucc]; congr 1
    exacts [Finset.sum_congr rfl fun j _ ↦ by simp [blockEnd, j.isLt, e], by simp [blockEnd]]
  have hStart : ∑ i : Fin (S.card + 1), (blockStart s S i : ℤ) =
      (s : ℤ) + (∑ j : Fin S.card, (e j : ℤ)) + (S.card : ℤ) := by
    rw [Fin.sum_univ_succ, show blockStart s S 0 = s by simp [blockStart],
      Finset.sum_congr rfl (fun j _ ↦ show (blockStart s S j.succ : ℤ) = (e j : ℤ) + 1 by
        simp [blockStart, e]), Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one]; ring
  have hsumZ : ((∑ i : Fin (S.card + 1), (blockEnd t S i - blockStart s S i) : ℕ) : ℤ) =
      (∑ i : Fin (S.card + 1), (blockEnd t S i : ℤ)) -
        ∑ i : Fin (S.card + 1), (blockStart s S i : ℤ) := by
    rw [Nat.cast_sum,
      Finset.sum_congr rfl fun i _ ↦ Nat.cast_sub (blockStart_le_blockEnd hs hS i),
      Finset.sum_sub_distrib]
  rw [hEnd, hStart] at hsumZ
  exact Nat.cast_injective (R := ℤ) (by rw [hsumZ, Nat.cast_sub hcard, Nat.cast_sub hs]; ring)
private abbrev isTargetedBlock {N M : ℕ} [NeZero N] {G : Type*} (a b : ℕ) (n : Fin N)
    (ω : ℕ → MdpState N M G) : Prop :=
  ∀ r < b - a, maxAoiSensor (ω (a + r)).aoi = n ∧
    (ω (a + r + 1)).aoi n = (ω (a + r)).aoi n + 1
private lemma block_targeted_fail_of_validSteps {N M : ℕ} [NeZero N] {G : Type*} {s t : ℕ}
    {ω : ℕ → MdpState N M G} (hvalid : validSteps t ω) (i : Fin ((resetTimes s t ω).card + 1)) :
    let S := resetTimes s t ω
    isTargetedBlock (blockStart s S i) (blockEnd t S i)
      (maxAoiSensor (ω (blockStart s S i)).aoi) ω := by
  intro S r hr
  have hS : S ⊆ Finset.Ico s t := Finset.filter_subset _ _
  have hstep_not_mem : ∀ u ∈ Finset.Ico (blockStart s S i) (blockEnd t S i), u ∉ S := by
    intro u hu huS; obtain ⟨k, hk⟩ : u ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact huS
    have hu_ico := hk ▸ Finset.mem_Ico.mp hu; dsimp only [blockStart, blockEnd] at hu_ico
    have hup : i.1 < S.card → k.1 < i.1 := fun hlt ↦
      (S.orderEmbOfFin rfl).strictMono.lt_iff_lt.mp (by simpa [hlt] using hu_ico.2)
    have hlo : i.1 ≠ 0 → i.1 - 1 < k.1 := fun h0 ↦ (S.orderEmbOfFin rfl).strictMono.lt_iff_lt.mp
      (Nat.lt_of_succ_le (by simpa [h0] using hu_ico.1))
    have := i.isLt; have := k.isLt; dsimp only [S] at *
    by_cases h0 : i.1 = 0 <;> by_cases hlt : i.1 < S.card <;> omega
  have hstep_u : ∀ u ∈ Finset.Ico (blockStart s S i) (blockEnd t S i),
      (ω (u + 1)).aoi (maxAoiSensor (ω u).aoi) = (ω u).aoi (maxAoiSensor (ω u).aoi) + 1 ∧
      maxAoiSensor (ω (u + 1)).aoi = maxAoiSensor (ω u).aoi := fun u hu ↦
    have hu_st : u ∈ Finset.Ico s t := Finset.mem_Ico.mpr
      ⟨(s_le_blockStart hS i).trans (Finset.mem_Ico.mp hu).1,
        lt_of_lt_of_le (Finset.mem_Ico.mp hu).2 (blockEnd_le hS i)⟩
    have hinc := (hvalid u (Finset.mem_Ico.mp hu_st).2 _).resolve_left fun h1 ↦
      hstep_not_mem u hu (Finset.mem_filter.mpr ⟨hu_st, h1⟩)
    ⟨hinc, maxAoiSensor_step_eq_of_fail (hvalid u (Finset.mem_Ico.mp hu_st).2) hinc⟩
  have hconst : ∀ r' ≤ blockEnd t S i - blockStart s S i,
      maxAoiSensor (ω (blockStart s S i + r')).aoi =
        maxAoiSensor (ω (blockStart s S i)).aoi := fun r' hr' ↦ by
    induction r' with
    | zero => simp
    | succ r' ih =>
      rw [← Nat.add_assoc, (hstep_u _ (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)).2,
        ih (Nat.le_of_succ_le hr')]
  have hmax := hconst r hr.le
  exact ⟨hmax, hmax ▸ (hstep_u (blockStart s S i + r)
    (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)).1⟩
private lemma blockEnd_le_blockStart_of_lt {m : ℕ} {a b : Fin m → ℕ} (hab : ∀ i, a i ≤ b i)
    (hstep : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, b i ≤ a ⟨i.1 + 1, hi⟩) :
    ∀ {i j : Fin m}, i < j → b i ≤ a j := fun {i} ⟨j, hj⟩ hij ↦ by
  have hrec : ∀ k (hk : k < m), i.1 + 1 ≤ k → b i ≤ a ⟨k, hk⟩ := fun k hk hle ↦ by
    induction k, hle using Nat.le_induction with
    | base => exact hstep i hk
    | succ k _ ih =>
      exact ((ih (by omega)).trans (hab ⟨k, by omega⟩)).trans (hstep ⟨k, by omega⟩ hk)
  exact hrec j hj hij

private lemma integral_prod_block_le {N M : ℕ} [NeZero N] [NeZero M] {Pmax σSq b' l' : ℝ}
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G] (gain : G → ℝ) (coeff : G → ℂ)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ) (hM_nn : ∀ n i j, 0 ≤ Mmat n i j)
    (hM_row : ∀ n i, ∑ j, Mmat n i j = 1) (ν₀ : Measure (MdpState N M G))
    [IsProbabilityMeasure ν₀] {K₀ : ℕ+} (hinit : ∀ᵐ st ∂ν₀, ∀ n : Fin N, st.aoi n ≤ K₀)
    (sc : AccessScheme) (hMN : M ≤ N) (hP : 0 < Pmax) (hσ : 0 < σSq)
    (hgain : ∀ u, 0 < gain u) (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u)
    (m : ℕ) (a b : Fin m → ℕ) (sensors : Fin m → Fin N) (hab : ∀ i, a i ≤ b i)
    (hstep : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, b i ≤ a ⟨i.1 + 1, hi⟩) :
    ∫ ω, (∏ i : Fin m, if isTargetedBlock (a i) (b i) (sensors i) ω then (1 : ℝ) else 0)
        ∂(mdpPathLaw gain coeff σSq b' l' Mmat hM_nn hM_row ν₀ sc
          (persistentPolicy sc hMN hP.le gain)) ≤
      ∏ i : Fin m, (Finset.univ.sup' Finset.univ_nonempty fun g₀ ↦ ∑ g₁,
        (weightedChannelMatrix gain Pmax σSq b' l' (Mmat (sensors i)) ^ (b i - a i)) g₀ g₁) := by
  let π := persistentPolicy sc hMN hP.le gain
  let P := mdpPathLaw gain coeff σSq b' l' Mmat hM_nn hM_row ν₀ sc π
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Fin.prod_univ_castSucc]
    let sLast := a (Fin.last m); let lenLast := b (Fin.last m) - sLast
    let nLast := sensors (Fin.last m)
    let rowSup (n : Fin N) (k : ℕ) := Finset.univ.sup' Finset.univ_nonempty fun g₀ ↦
      ∑ g₁, (weightedChannelMatrix gain Pmax σSq b' l' (Mmat n) ^ k) g₀ g₁
    let blk (i : Fin m) (ω : ℕ → MdpState N M G) : ℝ :=
      if isTargetedBlock (a i.castSucc) (b i.castSucc) (sensors i.castSucc) ω then 1 else 0
    let tail (ω : ℕ → MdpState N M G) : ℝ :=
      if isTargetedBlock sLast (b (Fin.last m)) nLast ω then (1 : ℝ) else 0
    let H_pre : (Fin (sLast + 1) → MdpState N M G) → ℝ := fun w ↦
      ∏ i : Fin m, if ∀ r < b i.castSucc - a i.castSucc,
          ∃ h1 : a i.castSucc + r < sLast + 1, ∃ h2 : a i.castSucc + r + 1 < sLast + 1,
            maxAoiSensor (w ⟨a i.castSucc + r, h1⟩).aoi = sensors i.castSucc ∧
            (w ⟨a i.castSucc + r + 1, h2⟩).aoi (sensors i.castSucc) =
              (w ⟨a i.castSucc + r, h1⟩).aoi (sensors i.castSucc) + 1
        then (1 : ℝ) else 0
    have hH_eq : ∀ ω : ℕ → MdpState N M G,
        H_pre (fun k ↦ ω k.1) = ∏ i : Fin m, blk i ω := fun ω ↦
      Finset.prod_congr rfl fun i _ ↦ by
        have hbi := blockEnd_le_blockStart_of_lt hab hstep i.castSucc_lt_last
        exact ite_congr (propext ⟨fun h r hr ↦ let ⟨_, _, h1, h2⟩ := h r hr; ⟨h1, h2⟩,
          fun h r hr ↦ have := hab i.castSucc; ⟨by omega, by omega, h r hr⟩⟩)
          (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hstep_int := integral_prefix_targeted_fail_le gain coeff σSq b' l' Mmat hM_nn hM_row ν₀
      sc π sLast lenLast nLast H_pre
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      (integrable_prefix_of_ae_aoi_le gain coeff σSq b' l' Mmat hM_nn hM_row ν₀ sc π hinit
        sLast H_pre)
      (fun st ↦ maxAoiSensor st.aoi = nLast)
      fun st hst ↦ by
        rw [← hst]; exact (schemeFailProb_persistentPolicy sc hMN hP hσ hgain hcoeff st).le
    have hsup_nn : 0 ≤ rowSup nLast lenLast := le_trans (Finset.sum_nonneg fun g₁ _ ↦
      pow_weightedChannelMatrix_nonneg gain Pmax σSq b' l' (hM_nn nLast) lenLast _ g₁)
      (Finset.le_sup' (fun g₀ ↦ ∑ g₁, (weightedChannelMatrix gain Pmax σSq b' l'
        (Mmat nLast) ^ lenLast) g₀ g₁) (Finset.mem_univ (Classical.arbitrary _)))
    calc ∫ ω, (∏ i : Fin m, blk i ω) * tail ω ∂P
        = ∫ ω, H_pre (fun k ↦ ω k.1) * tail ω ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [hH_eq ω])
      _ ≤ rowSup nLast lenLast * ∫ ω, H_pre (fun k ↦ ω k.1) ∂P := hstep_int
      _ ≤ (∏ i : Fin m, rowSup (sensors i.castSucc) (b i.castSucc - a i.castSucc)) *
            rowSup nLast lenLast := by
          rw [mul_comm _ (rowSup nLast lenLast),
            integral_congr_ae (Filter.Eventually.of_forall hH_eq)]
          exact mul_le_mul_of_nonneg_left (ih (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
            (fun i ↦ sensors i.castSucc) (fun i ↦ hab i.castSucc)
            (fun i hi ↦ hstep i.castSucc (Nat.lt_succ_of_lt hi))) hsup_nn

end BlockDecomposition

/-! ### 3. Main stability sufficiency theorem (Proposition 1(a)) -/

section MainTheorem

private lemma exists_poly_mul_geom_sum_bound (N : ℕ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ t : ℕ, ∑ m ∈ Finset.range (t + 1), ((m : ℝ) + 1) ^ N * α ^ m ≤ C := by
  let q := (α + 1) / 2
  have hq : α < q ∧ q < 1 ∧ 0 < q := by dsimp [q]; exact ⟨by linarith, by linarith, by linarith⟩
  let δ := α / q; have hδ₀ : 0 ≤ δ := div_nonneg hα₀ hq.2.2.le
  have hδ₁ : δ < 1 := (div_lt_one hq.2.2).mpr hq.1
  obtain ⟨M₀', hM₀'⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_mul_const_pow_of_lt_one N hδ₀ hδ₁).eventually_le_const one_pos)
  let M₀ := max M₀' 1; let C₁ : ℝ := max ((2 : ℝ) ^ N) (((M₀ : ℝ) + 1) ^ N)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hpoly (m : ℕ) : ((m : ℝ) + 1) ^ N * δ ^ m ≤ C₁ := by
    by_cases hm : m < M₀
    · have h1 : ((m : ℝ) + 1) ^ N ≤ ((M₀ : ℝ) + 1) ^ N :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hm.le) N
      exact (mul_le_mul h1 (pow_le_one₀ hδ₀ hδ₁.le) (pow_nonneg hδ₀ m) (by positivity)).trans
        (by simpa only [mul_one] using le_max_right ((2 : ℝ) ^ N) (((M₀ : ℝ) + 1) ^ N))
    · have hm_ge : M₀ ≤ m := not_lt.mp hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right M₀' 1).trans hm_ge
      calc ((m : ℝ) + 1) ^ N * δ ^ m
          ≤ (2 : ℝ) ^ N * ((m : ℝ) ^ N * δ ^ m) := by
            rw [← mul_assoc, ← mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) N)
              (pow_nonneg hδ₀ m)
        _ ≤ (2 : ℝ) ^ N * 1 := mul_le_mul_of_nonneg_left
            (hM₀' m ((le_max_left _ _).trans hm_ge)) (by positivity)
        _ ≤ C₁ := by simpa only [mul_one] using le_max_left ((2 : ℝ) ^ N) (((M₀ : ℝ) + 1) ^ N)
  refine ⟨C₁ / (1 - q), div_pos hC₁_pos (sub_pos.mpr hq.2.1), fun t ↦ ?_⟩
  calc ∑ m ∈ Finset.range (t + 1), ((m : ℝ) + 1) ^ N * α ^ m
      = ∑ m ∈ Finset.range (t + 1), (((m : ℝ) + 1) ^ N * δ ^ m) * q ^ m :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [show α = δ * q from (div_mul_cancel₀ α hq.2.2.ne').symm, mul_pow]; ring
    _ ≤ ∑ m ∈ Finset.range (t + 1), C₁ * q ^ m := Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_right (hpoly m) (pow_nonneg hq.2.2.le m)
    _ ≤ C₁ / (1 - q) := by
        rw [← Finset.mul_sum, ← mul_one_div]; refine mul_le_mul_of_nonneg_left ?_ hC₁_pos.le
        rw [le_div_iff₀ (sub_pos.mpr hq.2.1), geom_sum_mul_neg]
        linarith [pow_nonneg hq.2.2.le (t + 1)]
private lemma sup_pow_weightedChannelMatrix_sum_le {N M : ℕ} [NeZero N] [NeZero M]
    {Pmax σSq b l : ℝ} {G : Type*} [Fintype G] [DecidableEq G] (gain : G → ℝ)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ) {θ : ℝ}
    (hθ : ∀ n : Fin N, channelStabilityRadius gain Pmax σSq b l (Mmat n) < θ) :
    ∃ C_lam ≥ (1 : ℝ), ∃ ρ_lam ∈ Set.Ioo (0 : ℝ) θ, ∀ (n : Fin N) (k : ℕ) (i : Fin M → G),
      ∑ j, ((weightedChannelMatrix gain Pmax σSq b l (Mmat n) ^ k) i j) ≤ C_lam * ρ_lam ^ k := by
  let hex (n : Fin N) := exists_pow_weightedChannelMatrix_sum_le gain Pmax σSq b l (Mmat n) (hθ n)
  let Cfn (n : Fin N) := Classical.choose (hex n)
  let ρfn (n : Fin N) := Classical.choose (Classical.choose_spec (hex n)).2
  let C_lam := Finset.univ.sup' Finset.univ_nonempty fun n ↦ max (Cfn n) 1
  let ρ_lam := Finset.univ.sup' Finset.univ_nonempty ρfn
  have hC_ge1 : 1 ≤ C_lam :=
    le_trans (le_max_right _ _) (Finset.le_sup' (fun n ↦ max (Cfn n) 1) (Finset.mem_univ 0))
  refine ⟨C_lam, hC_ge1, ρ_lam,
    ⟨lt_of_lt_of_le (Classical.choose_spec (Classical.choose_spec (hex 0)).2).1.1
        (Finset.le_sup' ρfn (Finset.mem_univ 0)), (Finset.sup'_lt_iff Finset.univ_nonempty).mpr
        fun n _ ↦ (Classical.choose_spec (Classical.choose_spec (hex n)).2).1.2⟩, fun n k i ↦ ?_⟩
  have hspec := Classical.choose_spec (Classical.choose_spec (hex n)).2
  exact (hspec.2 k i).trans (mul_le_mul (le_trans (le_max_left _ _)
    (Finset.le_sup' (fun m ↦ max (Cfn m) 1) (Finset.mem_univ n)))
    (pow_le_pow_left₀ hspec.1.1.le (Finset.le_sup' ρfn (Finset.mem_univ n)) k)
    (pow_nonneg hspec.1.1.le k) (zero_le_one.trans hC_ge1))
private lemma card_filter_powerset_lt_le (s t N : ℕ) :
    (((Finset.Ico s t).powerset.filter (fun S ↦ S.card < N)).card : ℝ) ≤
      (N : ℝ) * (((t - s : ℕ) : ℝ) + 1) ^ N := by
  have hsub : (Finset.Ico s t).powerset.filter (fun S ↦ S.card < N) ⊆
      (Finset.range N).biUnion (fun q ↦ (Finset.Ico s t).powersetCard q) := fun S hS ↦
    Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (Finset.mem_filter.mp hS).2,
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1, rfl⟩⟩
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (by
    calc ∑ q ∈ Finset.range N, ((Finset.Ico s t).powersetCard q).card
        = ∑ q ∈ Finset.range N, (t - s).choose q :=
          Finset.sum_congr rfl fun q _ ↦ by rw [Finset.card_powersetCard, Nat.card_Ico]
      _ ≤ ∑ _q ∈ Finset.range N, (t - s + 1) ^ N := Finset.sum_le_sum fun q hq ↦
          (Nat.choose_le_pow (t - s) q).trans ((Nat.pow_le_pow_left (Nat.le_succ _) q).trans
            (Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.mem_range.mp hq).le))
      _ = N * (t - s + 1) ^ N := by simp [Finset.sum_const]))
private def blockInd {N M : ℕ} [NeZero N] {G : Type*} (s t : ℕ) (S : Finset ℕ)
    (sensors : Fin (S.card + 1) → Fin N) (ω : ℕ → MdpState N M G) : ℝ :=
  ∏ i : Fin (S.card + 1),
    if isTargetedBlock (blockStart s S i) (blockEnd t S i) (sensors i) ω then (1 : ℝ) else 0
private lemma blockInd_nonneg {N M : ℕ} [NeZero N] {G : Type*} (s t : ℕ) (S : Finset ℕ)
    (sensors : Fin (S.card + 1) → Fin N) (ω : ℕ → MdpState N M G) :
    0 ≤ blockInd s t S sensors ω :=
  Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num
private lemma integrable_blockInd {N M : ℕ} [NeZero N] {Pmax σSq b l : ℝ} {G : Type*} [Fintype G]
    (gain : G → ℝ) (coeff : G → ℂ) (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ)
    (hM_nn : ∀ n i j, 0 ≤ Mmat n i j) (hM_row : ∀ n i, ∑ j, Mmat n i j = 1)
    (ν₀ : Measure (MdpState N M G)) [IsProbabilityMeasure ν₀] {K₀ : ℕ+}
    (hinit : ∀ᵐ st ∂ν₀, ∀ n : Fin N, st.aoi n ≤ K₀) (sc : AccessScheme)
    (π : StationaryPolicy N M G Pmax sc) {s t : ℕ} (hs_le : s ≤ t) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.Ico s t) (sensors : Fin (S.card + 1) → Fin N) :
    Integrable (blockInd s t S sensors)
      (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  let F : (Fin (t + 1) → MdpState N M G) → ℝ := fun w ↦
    ∏ i : Fin (S.card + 1), if ∀ r < blockEnd t S i - blockStart s S i,
        ∃ h1 : blockStart s S i + r < t + 1, ∃ h2 : blockStart s S i + r + 1 < t + 1,
          maxAoiSensor (w ⟨blockStart s S i + r, h1⟩).aoi = sensors i ∧
          (w ⟨blockStart s S i + r + 1, h2⟩).aoi (sensors i) =
            (w ⟨blockStart s S i + r, h1⟩).aoi (sensors i) + 1
      then (1 : ℝ) else 0
  refine (integrable_prefix_of_ae_aoi_le gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π hinit t
    F).congr (Filter.Eventually.of_forall fun ω ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
  have hbi := blockEnd_le hS_sub i; have hai := blockStart_le_blockEnd hs_le hS_sub i
  dsimp only [blockInd, isTargetedBlock]
  exact ite_congr (propext ⟨fun h r hr ↦ let ⟨_, _, h1, h2⟩ := h r hr; ⟨h1, h2⟩,
    fun h r hr ↦ ⟨by omega, by omega, h r hr⟩⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
private lemma integral_blockInd_le {N M : ℕ} [NeZero N] [NeZero M] {Pmax σSq b l : ℝ}
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G] (gain : G → ℝ) (coeff : G → ℂ)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ) (hM_nn : ∀ n i j, 0 ≤ Mmat n i j)
    (hM_row : ∀ n i, ∑ j, Mmat n i j = 1) (ν₀ : Measure (MdpState N M G))
    [IsProbabilityMeasure ν₀] {K₀ : ℕ+} (hinit : ∀ᵐ st ∂ν₀, ∀ n : Fin N, st.aoi n ≤ K₀)
    (sc : AccessScheme) (hMN : M ≤ N) (hP : 0 < Pmax) (hσ : 0 < σSq)
    (hgain : ∀ u, 0 < gain u) (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u)
    {C_lam ρ_lam : ℝ} (hC_ge1 : 1 ≤ C_lam) (hρ_pos : 0 < ρ_lam) (hρ_lt1 : ρ_lam < 1)
    (hM_bd : ∀ (n : Fin N) (k : ℕ) (i : Fin M → G),
      ∑ j, ((weightedChannelMatrix gain Pmax σSq b l (Mmat n) ^ k) i j) ≤ C_lam * ρ_lam ^ k)
    {s t : ℕ} (hs_le : s ≤ t) {S : Finset ℕ} (hS_sub : S ⊆ Finset.Ico s t) (hS_lt : S.card < N)
    (sensors : Fin (S.card + 1) → Fin N) :
    ∫ ω, blockInd s t S sensors ω
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc
          (persistentPolicy sc hMN hP.le gain)) ≤
      C_lam ^ N * (ρ_lam ^ N)⁻¹ * ρ_lam ^ (t - s) := by
  have hS_le_m : S.card ≤ t - s := by simpa [Nat.card_Ico] using Finset.card_le_card hS_sub
  let rowSup (n : Fin N) (k : ℕ) := Finset.univ.sup' Finset.univ_nonempty fun g₀ ↦
    ∑ g₁, (weightedChannelMatrix gain Pmax σSq b l (Mmat n) ^ k) g₀ g₁
  have hblk := integral_prod_block_le (b' := b) (l' := l) gain coeff Mmat hM_nn hM_row ν₀ hinit
    sc hMN hP hσ hgain hcoeff (S.card + 1) (blockStart s S) (blockEnd t S) sensors
    (blockStart_le_blockEnd hs_le hS_sub) (fun i hi ↦ blockEnd_le_blockStart_succ S i hi)
  have hprod_le : ∏ i : Fin (S.card + 1), rowSup (sensors i) (blockEnd t S i - blockStart s S i) ≤
      ∏ i : Fin (S.card + 1), (C_lam * ρ_lam ^ (blockEnd t S i - blockStart s S i)) :=
    Finset.prod_le_prod₀ (fun i _ ↦ le_trans (Finset.sum_nonneg fun g₁ _ ↦
      pow_weightedChannelMatrix_nonneg gain Pmax σSq b l (hM_nn (sensors i)) _ _ g₁)
      (Finset.le_sup' (fun g₀ ↦ ∑ g₁, (weightedChannelMatrix gain Pmax σSq b l
        (Mmat (sensors i)) ^ (blockEnd t S i - blockStart s S i)) g₀ g₁)
        (Finset.mem_univ (Classical.arbitrary _))))
      fun i _ ↦ Finset.sup'_le _ _ fun g₀ _ ↦ hM_bd (sensors i) _ g₀
  have hρ_sub : ρ_lam ^ ((t - s) - S.card) ≤ (ρ_lam ^ N)⁻¹ * ρ_lam ^ (t - s) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hρ_pos _), mul_comm]
    calc ρ_lam ^ N * ρ_lam ^ ((t - s) - S.card)
        ≤ ρ_lam ^ S.card * ρ_lam ^ ((t - s) - S.card) := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le hS_lt.le) (pow_nonneg hρ_pos.le _)
      _ = ρ_lam ^ (t - s) := by rw [← pow_add, Nat.add_sub_cancel' hS_le_m]
  refine hblk.trans (hprod_le.trans ?_)
  calc ∏ i : Fin (S.card + 1), (C_lam * ρ_lam ^ (blockEnd t S i - blockStart s S i))
      = C_lam ^ (S.card + 1) * ρ_lam ^ ((t - s) - S.card) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
          Finset.prod_pow_eq_pow_sum, sum_block_len hs_le hS_sub]
    _ ≤ C_lam ^ N * (ρ_lam ^ N)⁻¹ * ρ_lam ^ (t - s) := by
        rw [mul_assoc]; exact mul_le_mul (pow_le_pow_right₀ hC_ge1 hS_lt) hρ_sub
          (pow_nonneg hρ_pos.le _) (by positivity)
private lemma exists_bound_single_sensor_caseB {N M : ℕ} [NeZero N] [NeZero M] {Pmax σSq b l : ℝ}
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G] {gain : G → ℝ} {coeff : G → ℂ}
    (hMN : M ≤ N) (hP : 0 < Pmax) (hσ : 0 < σSq) (hgain : ∀ u, 0 < gain u)
    (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ)
    (hM_nn : ∀ n i j, 0 ≤ Mmat n i j) (hM_row : ∀ n i, ∑ j, Mmat n i j = 1)
    {lx : Fin N → Type*} [∀ n, Fintype (lx n)] [∀ n, DecidableEq (lx n)]
    (A W Pbar : ∀ n : Fin N, Matrix (lx n) (lx n) ℝ)
    (ν₀ : Measure (MdpState N M G)) [IsProbabilityMeasure ν₀] {K₀ : ℕ+}
    (hinit : ∀ᵐ st ∂ν₀, ∀ n : Fin N, st.aoi n ≤ K₀) (sc : AccessScheme)
    (hsuf : Finset.univ.sup' Finset.univ_nonempty (fun n ↦ plantSpectralRadius (A n) ^ 2) *
      Finset.univ.sup' Finset.univ_nonempty
        (fun n ↦ channelStabilityRadius gain Pmax σSq b l (Mmat n)) < 1)
    (hcase : ∃ n : Fin N, 1 ≤ plantSpectralRadius (A n)) :
    ∃ B ≥ (0 : ℝ), ∀ (n₀ : Fin N) (t : ℕ),
      ∫ ω, plantCost (A n₀) (W n₀) (Pbar n₀) ((ω t).aoi n₀)
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc
          (persistentPolicy sc hMN hP.le gain)) ≤ B := by
  let ρmax := Finset.univ.sup' Finset.univ_nonempty fun n ↦ plantSpectralRadius (A n)
  let lamMax := Finset.univ.sup' Finset.univ_nonempty fun n ↦
    channelStabilityRadius gain Pmax σSq b l (Mmat n)
  have hρmax_ge1 : 1 ≤ ρmax := let ⟨n, hn⟩ := hcase
    hn.trans (Finset.le_sup' (fun n ↦ plantSpectralRadius (A n)) (Finset.mem_univ n))
  have hρmax_sq : ρmax ^ 2 =
      Finset.univ.sup' Finset.univ_nonempty fun n ↦ plantSpectralRadius (A n) ^ 2 := by
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun n _ ↦ pow_le_pow_left₀
      (plantSpectralRadius_nonneg (A n))
      (Finset.le_sup' (fun k ↦ plantSpectralRadius (A k)) (Finset.mem_univ n)) 2)
    obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun n ↦ plantSpectralRadius (A n))
    exact (congrArg (· ^ 2) hn).trans_le
      (Finset.le_sup' (fun k ↦ plantSpectralRadius (A k) ^ 2) (Finset.mem_univ n))
  have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le
    (channelStabilityRadius_pos_of_stochastic gain Pmax σSq b l (hM_nn 0) (hM_row 0))
    (Finset.le_sup' (fun n ↦ channelStabilityRadius gain Pmax σSq b l (Mmat n))
      (Finset.mem_univ 0))
  have hρmax_lt_sqrt : ρmax < Real.sqrt (1 / lamMax) :=
    Real.lt_sqrt_of_sq_lt ((lt_div_iff₀ hlamMax_pos).mpr (hρmax_sq ▸ hsuf))
  let r := (ρmax + Real.sqrt (1 / lamMax)) / 2
  have hρmax_lt_r : ρmax < r := by dsimp [r]; linarith
  have hr_gt1 : 1 < r := hρmax_ge1.trans_lt hρmax_lt_r
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hlamMax_lt_inv : lamMax < 1 / r ^ 2 := by
    have hsq := mul_self_lt_mul_self hr_pos.le (show r < Real.sqrt (1 / lamMax) by
      dsimp [r]; linarith)
    rw [← sq, ← sq, Real.sq_sqrt (div_nonneg zero_le_one hlamMax_pos.le)] at hsq
    exact (lt_div_iff₀ (sq_pos_of_pos hr_pos)).mpr
      (by linarith [mul_comm (r ^ 2) lamMax, (lt_div_iff₀ hlamMax_pos).mp hsq])
  let θ := (lamMax + 1 / r ^ 2) / 2
  have hθ : lamMax < θ ∧ θ < 1 / r ^ 2 := by dsimp [θ]; exact ⟨by linarith, by linarith⟩
  obtain ⟨C_lam, hC_lam_ge1, ρ_lam, ⟨hρ_lam_pos, hρ_lam_lt⟩, hM_bd⟩ :=
    sup_pow_weightedChannelMatrix_sum_le gain Mmat fun n ↦ lt_of_le_of_lt (Finset.le_sup'
      (fun k ↦ channelStabilityRadius gain Pmax σSq b l (Mmat k)) (Finset.mem_univ n)) hθ.1
  have hρ_lam_lt1 : ρ_lam < 1 :=
    hρ_lam_lt.trans (hθ.2.trans ((div_lt_one (sq_pos_of_pos hr_pos)).mpr (by nlinarith)))
  have hr2ρ_lt1 : r ^ 2 * ρ_lam < 1 := by
    have hθr2 : θ * r ^ 2 < 1 := (lt_div_iff₀ (sq_pos_of_pos hr_pos)).mp hθ.2
    exact (mul_lt_mul_of_pos_left hρ_lam_lt (sq_pos_of_pos hr_pos)).trans
      (by linarith [mul_comm (r ^ 2) θ])
  have hex_P (n : Fin N) : ∃ C > 0, ∀ τ : ℕ+, plantCost (A n) (W n) (Pbar n) τ ≤
      C * r ^ (2 * τ.val) := exists_plantCost_le_mul_pow (A n) (W n) (Pbar n) (max_lt
    (lt_of_le_of_lt ((plantSpectralRadius_def (A n)).symm ▸ Finset.le_sup'
      (fun k ↦ plantSpectralRadius (A k)) (Finset.mem_univ n)) hρmax_lt_r) hr_gt1)
  let C_P := Finset.univ.sup' Finset.univ_nonempty fun n ↦ Classical.choose (hex_P n)
  have hC_P_pos : 0 < C_P := lt_of_lt_of_le (Classical.choose_spec (hex_P 0)).1
    (Finset.le_sup' (fun n ↦ Classical.choose (hex_P n)) (Finset.mem_univ 0))
  have hP_bd (n : Fin N) (τ : ℕ+) : plantCost (A n) (W n) (Pbar n) τ ≤ C_P * r ^ (2 * τ.val) :=
    (Classical.choose_spec (hex_P n)).2 τ |>.trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun k ↦ Classical.choose (hex_P k)) (Finset.mem_univ n))
      (pow_nonneg hr_pos.le _))
  obtain ⟨S_poly, hS_poly_pos, hS_poly_bd⟩ :=
    exists_poly_mul_geom_sum_bound N (mul_nonneg (sq_nonneg r) hρ_lam_pos.le) hr2ρ_lt1
  let K_const := C_P * r ^ (2 * K₀.val) * (N : ℝ) ^ (N + 1) * C_lam ^ N * (ρ_lam ^ N)⁻¹
  have hK_const_nn : 0 ≤ K_const := by positivity
  refine ⟨K_const * S_poly, mul_nonneg hK_const_nn hS_poly_pos.le, fun n₀ t ↦ ?_⟩
  let π := persistentPolicy sc hMN hP.le gain
  let P := mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π
  let Pset (s : ℕ) := (Finset.Ico s t).powerset.filter (fun S ↦ S.card < N)
  let c (s : ℕ) := C_P * r ^ (2 * (K₀.val + (t - s)))
  let sumSens (s : ℕ) (S : Finset ℕ) (ω : ℕ → MdpState N M G) : ℝ :=
    ∑ sensors : Fin (S.card + 1) → Fin N, blockInd s t S sensors ω
  let sumS (s : ℕ) (ω : ℕ → MdpState N M G) : ℝ := ∑ S ∈ Pset s, sumSens s S ω
  let upper (ω : ℕ → MdpState N M G) : ℝ := ∑ s ∈ Finset.range (t + 1), c s * sumS s ω
  have hint_S (s : ℕ) (hs : s ∈ Finset.range (t + 1)) (S : Finset ℕ) (hS : S ∈ Pset s) :
      Integrable (sumSens s S) P := integrable_finsetSum _ fun sensors _ ↦ integrable_blockInd
    gain coeff Mmat hM_nn hM_row ν₀ hinit sc π (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) sensors
  have hint_sumS (s : ℕ) (hs : s ∈ Finset.range (t + 1)) : Integrable (sumS s) P :=
    integrable_finsetSum _ (hint_S s hs)
  have hae_le : ∀ᵐ ω ∂P, plantCost (A n₀) (W n₀) (Pbar n₀) ((ω t).aoi n₀) ≤ upper ω := by
    filter_upwards [ae_validSteps gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π t,
      (ae_aoi_le_add_of_ae_le gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π hinit 0).mono
        fun ω hω ↦ show (ω 0).aoi n₀ ≤ K₀ from by simpa using hω n₀] with ω hvalid h0ω
    obtain ⟨s, hs_mem, hfail, htau_le⟩ := exists_failSince_of_validSteps hvalid h0ω
    let S := resetTimes s t ω
    have hS_mem : S ∈ Pset s := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), resetTimes_card_lt hvalid hfail⟩
    let sensors : Fin (S.card + 1) → Fin N := fun i ↦ maxAoiSensor (ω (blockStart s S i)).aoi
    have hprod1 : blockInd s t S sensors ω = 1 := Finset.prod_eq_one fun i _ ↦
      ite_eq_left_iff.mpr fun hn ↦ (hn (block_targeted_fail_of_validSteps hvalid i)).elim
    have hle_sum : blockInd s t S sensors ω ≤ sumS s ω :=
      (Finset.single_le_sum (f := fun f ↦ blockInd s t S f ω) (fun f _ ↦
        blockInd_nonneg s t S f ω) (Finset.mem_univ sensors)).trans (Finset.single_le_sum
        (f := fun S' ↦ sumSens s S' ω) (fun S' _ ↦ Finset.sum_nonneg fun _ _ ↦
          blockInd_nonneg s t S' _ ω) hS_mem)
    calc plantCost (A n₀) (W n₀) (Pbar n₀) ((ω t).aoi n₀)
        ≤ c s * blockInd s t S sensors ω := by
          rw [hprod1, mul_one]; exact (hP_bd n₀ ((ω t).aoi n₀)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr_gt1.le
              (Nat.mul_le_mul_left 2 htau_le)) hC_P_pos.le)
      _ ≤ c s * sumS s ω := mul_le_mul_of_nonneg_left hle_sum (by positivity)
      _ ≤ upper ω := Finset.single_le_sum (f := fun s' ↦ c s' * sumS s' ω) (fun s' _ ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            blockInd_nonneg s' t _ _ ω)) hs_mem
  have hterm_bd (s : ℕ) (hs : s ∈ Finset.range (t + 1)) : c s * (∑ S ∈ Pset s,
        ∑ sensors : Fin (S.card + 1) → Fin N, ∫ ω, blockInd s t S sensors ω ∂P) ≤
      K_const * (((t - s : ℕ) : ℝ) + 1) ^ N * (r ^ 2 * ρ_lam) ^ (t - s) := by
    have hs_le : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    let rbd := C_lam ^ N * (ρ_lam ^ N)⁻¹ * ρ_lam ^ (t - s)
    have hS_bd (S : Finset ℕ) (hS : S ∈ Pset s) : ∑ sensors : Fin (S.card + 1) → Fin N,
        ∫ ω, blockInd s t S sensors ω ∂P ≤ (N : ℝ) ^ N * rbd := by
      have hS_sub : S ⊆ Finset.Ico s t := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hS_lt : S.card < N := (Finset.mem_filter.mp hS).2
      refine (Finset.sum_le_sum fun sensors _ ↦ integral_blockInd_le gain coeff Mmat hM_nn
        hM_row ν₀ hinit sc hMN hP hσ hgain hcoeff hC_lam_ge1 hρ_lam_pos hρ_lam_lt1 hM_bd hs_le
        hS_sub hS_lt sensors).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.pow_le_pow_right (NeZero.pos N) hS_lt) (by positivity)
    calc c s * ∑ S ∈ Pset s,
          ∑ sensors : Fin (S.card + 1) → Fin N, ∫ ω, blockInd s t S sensors ω ∂P
        ≤ c s * (((Pset s).card : ℝ) * ((N : ℝ) ^ N * rbd)) := mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum hS_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
          (by positivity)
      _ ≤ K_const * (((t - s : ℕ) : ℝ) + 1) ^ N * (r ^ 2 * ρ_lam) ^ (t - s) := by
          refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (card_filter_powerset_lt_le s t N) (by positivity)) (by positivity)).trans_eq ?_
          dsimp only [c, rbd, K_const]
          rw [mul_add, pow_add, pow_mul r 2 (t - s), pow_succ (N : ℝ) N, mul_pow]; ring
  refine (integral_mono_ae (integrable_prefix_of_ae_aoi_le gain coeff σSq b l Mmat hM_nn hM_row
    ν₀ sc π hinit t fun w ↦ plantCost (A n₀) (W n₀) (Pbar n₀) ((w (Fin.last t)).aoi n₀))
    (integrable_finsetSum _ fun s hs ↦ (hint_sumS s hs).const_mul (c s)) hae_le).trans ?_
  calc ∫ ω, upper ω ∂P
      = ∑ s ∈ Finset.range (t + 1), c s * ∑ S ∈ Pset s,
          ∑ sensors : Fin (S.card + 1) → Fin N, ∫ ω, blockInd s t S sensors ω ∂P := by
        dsimp only [upper]; rw [integral_finsetSum _ fun s hs ↦ (hint_sumS s hs).const_mul (c s)]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [integral_const_mul]; dsimp only [sumS]; rw [integral_finsetSum _ (hint_S s hs)]
        exact congrArg (c s * ·) (Finset.sum_congr rfl fun S hS ↦ integral_finsetSum _ fun _ _ ↦
          integrable_blockInd gain coeff Mmat hM_nn hM_row ν₀ hinit sc π
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) _)
    _ ≤ K_const * ∑ m ∈ Finset.range (t + 1), ((m : ℝ) + 1) ^ N * (r ^ 2 * ρ_lam) ^ m := by
        refine (Finset.sum_le_sum hterm_bd).trans_eq ?_
        have hr := Finset.sum_range_reflect
          (fun m ↦ ((m : ℝ) + 1) ^ N * (r ^ 2 * ρ_lam) ^ m) (t + 1)
        simp only [Nat.add_sub_cancel] at hr; simp_rw [mul_assoc]; rw [← Finset.mul_sum, hr]
    _ ≤ K_const * S_poly := mul_le_mul_of_nonneg_left (hS_poly_bd t) hK_const_nn

/-- Under the sufficient spectral stability condition, the expected total estimation MSE cost
under `persistentPolicy` is uniformly bounded over all time steps `t : ℕ`. -/
theorem exists_bound_expectedTotalCost_persistentPolicy {N M : ℕ} [NeZero N] [NeZero M]
    {Pmax σSq b l : ℝ} {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G] {gain : G → ℝ}
    {coeff : G → ℂ} (hMN : M ≤ N) (hP : 0 < Pmax) (hσ : 0 < σSq)
    (hgain : ∀ u, 0 < gain u) (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ)
    (hM_nn : ∀ n i j, 0 ≤ Mmat n i j) (hM_row : ∀ n i, ∑ j, Mmat n i j = 1)
    {lx : Fin N → Type*} [∀ n, Fintype (lx n)] [∀ n, DecidableEq (lx n)]
    (A W Pbar : ∀ n : Fin N, Matrix (lx n) (lx n) ℝ)
    (ν₀ : Measure (MdpState N M G)) [IsProbabilityMeasure ν₀] {K₀ : ℕ+}
    (hinit : ∀ᵐ st ∂ν₀, ∀ n : Fin N, st.aoi n ≤ K₀) (sc : AccessScheme)
    (hsuf : Finset.univ.sup' Finset.univ_nonempty (fun n ↦ plantSpectralRadius (A n) ^ 2) *
      Finset.univ.sup' Finset.univ_nonempty
        (fun n ↦ channelStabilityRadius gain Pmax σSq b l (Mmat n)) < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℕ, expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar
      ν₀ sc (persistentPolicy sc hMN hP.le gain) t ≤ B := by
  let π := persistentPolicy sc hMN hP.le gain
  let P := mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π
  have hsingle : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ (n₀ : Fin N) (t : ℕ),
      ∫ ω, plantCost (A n₀) (W n₀) (Pbar n₀) ((ω t).aoi n₀) ∂P ≤ B₀ := by
    by_cases hschur : ∀ n : Fin N, plantSpectralRadius (A n) < 1
    · have hex : ∀ n : Fin N, ∃ C > 0, ∀ τ : ℕ+, plantCost (A n) (W n) (Pbar n) τ ≤ C :=
        fun n ↦ exists_plantCost_le_const_of_perronRoot_lt_one (A n) (W n) (Pbar n)
          ((plantSpectralRadius_def (A n)).symm ▸ hschur n)
      let B₀ := Finset.univ.sup' Finset.univ_nonempty fun n ↦ Classical.choose (hex n)
      refine ⟨B₀, le_trans (Classical.choose_spec (hex 0)).1.le
          (Finset.le_sup' (fun n ↦ Classical.choose (hex n)) (Finset.mem_univ 0)), fun n₀ t ↦ ?_⟩
      exact (integral_mono (integrable_prefix_of_ae_aoi_le gain coeff σSq b l Mmat hM_nn hM_row ν₀
        sc π hinit t fun w ↦ plantCost (A n₀) (W n₀) (Pbar n₀) ((w (Fin.last t)).aoi n₀))
        (integrable_const B₀) fun ω ↦ (Classical.choose_spec (hex n₀)).2 ((ω t).aoi n₀) |>.trans
          (Finset.le_sup' (fun n ↦ Classical.choose (hex n)) (Finset.mem_univ n₀))).trans_eq
        (by simp)
    · push Not at hschur
      exact exists_bound_single_sensor_caseB hMN hP hσ hgain hcoeff Mmat hM_nn hM_row A W Pbar
        ν₀ hinit sc hsuf hschur
  obtain ⟨B₀, hB₀, hbd⟩ := hsingle
  refine ⟨(N : ℝ) * B₀, mul_nonneg (Nat.cast_nonneg N) hB₀, fun t ↦ ?_⟩
  rw [expectedTotalCost_apply, show ∫ ω, totalPlantCost A W Pbar (ω t) ∂P =
      ∑ n₀ : Fin N, ∫ ω, plantCost (A n₀) (W n₀) (Pbar n₀) ((ω t).aoi n₀) ∂P by
    simp only [totalPlantCost_apply]
    exact integral_finsetSum Finset.univ fun n₀ _ ↦ integrable_prefix_of_ae_aoi_le gain coeff σSq
      b l Mmat hM_nn hM_row ν₀ sc π hinit t
      (fun w ↦ plantCost (A n₀) (W n₀) (Pbar n₀) ((w (Fin.last t)).aoi n₀))]
  exact (Finset.sum_le_sum fun n₀ _ ↦ hbd n₀ t).trans_eq (by simp [nsmul_eq_mul])

private lemma isMeanSquareStable_of_bound {N M : ℕ} {Pmax : ℝ} {G : Type*} [Fintype G]
    (gain : G → ℝ) (coeff : G → ℂ) (σSq b l : ℝ)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ) (hM_nn : ∀ n i j, 0 ≤ Mmat n i j)
    (hM_row : ∀ n i, ∑ j, Mmat n i j = 1) {lx : Fin N → Type*} [∀ n, Fintype (lx n)]
    [∀ n, DecidableEq (lx n)] (A W Pbar : ∀ n : Fin N, Matrix (lx n) (lx n) ℝ)
    (ν₀ : Measure (MdpState N M G)) (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc)
    {B : ℝ} (hle : ∀ t : ℕ, expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar
      ν₀ sc π t ≤ B) :
    IsMeanSquareStable gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π := by
  rw [isMeanSquareStable_def]
  refine (Filter.limsup_le_of_le (by isBoundedDefault) (Filter.eventually_atTop.mpr
    ⟨1, fun T hT ↦ ENNReal.ofReal_le_ofReal (q := B) ?_⟩)).trans_lt ENNReal.ofReal_lt_top
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun t _ ↦ hle t).trans_eq
    (by simp [nsmul_eq_mul])) (inv_nonneg.mpr hT_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hT_pos.ne' B)

/-- **Sufficient Stability Condition**: across all three multiple-access schemes (`AccessScheme`:
`.oma`, `.noma2`, `.noma3`), if `max_n ρ(A_n)^2 * max_n λ_n < 1`, then there exists a stationary
deterministic policy `π` (`persistentPolicy`) under which the remote estimation system is average
mean-square stable and has finite infinite-horizon `β`-discounted expected MSE cost for every
`β ∈ [0, 1)`. -/
theorem proposition_1a_sufficiency {N M : ℕ} [NeZero N] [NeZero M] {Pmax σSq b l : ℝ}
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G] {gain : G → ℝ} {coeff : G → ℂ}
    (hMN : M ≤ N) (hP : 0 < Pmax) (hσ : 0 < σSq)
    (hgain : ∀ u, 0 < gain u) (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ)
    (hM_nn : ∀ n i j, 0 ≤ Mmat n i j) (hM_row : ∀ n i, ∑ j, Mmat n i j = 1)
    {lx : Fin N → Type*} [∀ n, Fintype (lx n)] [∀ n, DecidableEq (lx n)]
    (A W Pbar : ∀ n : Fin N, Matrix (lx n) (lx n) ℝ)
    (ν₀ : Measure (MdpState N M G)) [IsProbabilityMeasure ν₀] {K₀ : ℕ+}
    (hinit : ∀ᵐ st ∂ν₀, ∀ n : Fin N, st.aoi n ≤ K₀) (sc : AccessScheme)
    (hsuf : Finset.univ.sup' Finset.univ_nonempty (fun n ↦ plantSpectralRadius (A n) ^ 2) *
      Finset.univ.sup' Finset.univ_nonempty
        (fun n ↦ channelStabilityRadius gain Pmax σSq b l (Mmat n)) < 1) :
    ∃ π : StationaryPolicy N M G Pmax sc,
      IsMeanSquareStable gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π ∧
      ∀ β : ℝ, 0 ≤ β → β < 1 →
        discountedExpectedCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π β < ⊤ := by
  obtain ⟨B, hB, hle⟩ := exists_bound_expectedTotalCost_persistentPolicy hMN hP hσ hgain hcoeff
    Mmat hM_nn hM_row A W Pbar ν₀ hinit sc hsuf
  exact ⟨persistentPolicy sc hMN hP.le gain,
    isMeanSquareStable_of_bound gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc _ hle,
    fun β hβ₀ hβ₁ ↦ (discountedExpectedCost_le_of_bound gain coeff σSq b l Mmat hM_nn hM_row
      A W Pbar ν₀ sc _ hβ₀ hβ₁ hB hle).trans_lt ENNReal.ofReal_lt_top⟩

/-- Specialization of `proposition_1a_sufficiency` to a deterministic initial MDP state `st₀`
(`ν₀ = Measure.dirac st₀`). -/
theorem proposition_1a_sufficiency_dirac {N M : ℕ} [NeZero N] [NeZero M] {Pmax σSq b l : ℝ}
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G] {gain : G → ℝ} {coeff : G → ℂ}
    (hMN : M ≤ N) (hP : 0 < Pmax) (hσ : 0 < σSq)
    (hgain : ∀ u, 0 < gain u) (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ)
    (hM_nn : ∀ n i j, 0 ≤ Mmat n i j) (hM_row : ∀ n i, ∑ j, Mmat n i j = 1)
    {lx : Fin N → Type*} [∀ n, Fintype (lx n)] [∀ n, DecidableEq (lx n)]
    (A W Pbar : ∀ n : Fin N, Matrix (lx n) (lx n) ℝ) (st₀ : MdpState N M G) (sc : AccessScheme)
    (hsuf : Finset.univ.sup' Finset.univ_nonempty (fun n ↦ plantSpectralRadius (A n) ^ 2) *
      Finset.univ.sup' Finset.univ_nonempty
        (fun n ↦ channelStabilityRadius gain Pmax σSq b l (Mmat n)) < 1) :
    ∃ π : StationaryPolicy N M G Pmax sc,
      IsMeanSquareStable gain coeff σSq b l Mmat hM_nn hM_row A W Pbar
        (Measure.dirac st₀) sc π ∧
      ∀ β : ℝ, 0 ≤ β → β < 1 →
        discountedExpectedCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar
          (Measure.dirac st₀) sc π β < ⊤ :=
  proposition_1a_sufficiency hMN hP hσ hgain hcoeff Mmat hM_nn hM_row A W Pbar
    (Measure.dirac st₀) (K₀ := Finset.univ.sup' Finset.univ_nonempty st₀.aoi) (by
      rw [ae_dirac_eq, Filter.eventually_pure]
      exact fun n ↦ Finset.le_sup' st₀.aoi (Finset.mem_univ n)) sc hsuf
end MainTheorem
end Papers.arxiv_2205_12267
end
end
