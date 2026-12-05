module

/- Source paper attribution (adapted work):
   Title: The Kind of Silence: Managing a Reputation for Voluntary Disclosure in Financial Markets
   Creators: Miles B. Gietzmann, Adam J. Ostaszewski
   Source: arXiv:2210.11315 (v2, 2023-02-23), https://arxiv.org/abs/2210.11315
   Copyright: Copyright © 2022–2023 Miles B. Gietzmann, Adam J. Ostaszewski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2210_11315.AlternatingPolicies

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Switching Variational Analysis, Theorem 3a/3b, Corollary 5, and Proposition B

This module formalizes the exact switching-time variational derivative of `(obj-2)` (including both
constant and piecewise-constant $\kappa_t$ regimes and the full downstream state variation), the
exact final-switch Theorem 3a/3b characterization, the truncated local-pair Theorem 3a/3b and
Corollary 5 collapse, and Proposition B (`equil`) from Sections 2, 6, and Appendix B of the paper
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_11315.piecewiseKappa`,
  `Papers.arxiv_2210_11315.downstreamCandidWeight`,
  `Papers.arxiv_2210_11315.downstreamCandidWeightPW`.
- `Papers.arxiv_2210_11315.hasDerivAt_objective2_alternatingPolicy_piecewiseKappa`,
  `Papers.arxiv_2210_11315.hasDerivAt_objective2_alternatingPolicy_update`,
  `Papers.arxiv_2210_11315.theorem3_piecewiseKappa_final_switch_iff`,
  `Papers.arxiv_2210_11315.theorem3_final_switch_iff`.
- `Papers.arxiv_2210_11315.localPairObjective`,
  `Papers.arxiv_2210_11315.theorem3_local_stationarity`,
  `Papers.arxiv_2210_11315.corollary5_local_collapse`.
- `Papers.arxiv_2210_11315.propositionB_equil`.

## Source correspondence

`Kind_of_Silencev-v2-arXiv.tex` (`arXiv:2210.11315v2`):
- Section 2 Theorems 3a/3b & Corollary (`lines 484–550`) and Appendix B
  (`lines 2175–2355, 2366–2422`): `piecewiseKappa`, `downstreamCandidWeight`,
  `hasDerivAt_objective2_alternatingPolicy_piecewiseKappa`,
  `hasDerivAt_objective2_alternatingPolicy_update`, `theorem3_piecewiseKappa_final_switch_iff`,
  `theorem3_final_switch_iff`, `theorem3_local_stationarity`, `corollary5_local_collapse`.
- Section 6 Proposition B (`lines 1621–1629`) and Appendix B (`lines 2676–2763`):
  `propositionB_equil`.

## Formalization Notes

In `arXiv:2210.11315v2` Theorem 3a / Theorem 3b / Corollary 5 (`lines 484–550, 2175–2355`),
Appendix B differentiates only the two adjacent intervals $[\theta_{i-1}, \theta_{i+1}]$, omitting
downstream state variations $\partial \gamma_t / \partial \theta_i$ for $i < n$. We formalize the
exact full variational derivative of `objective2`, the exact final-switch ($i = n$) equivalence
with Theorem 3a/3b, and the truncated local-pair stationarity / Corollary 5 collapse separately.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2210_11315

/-! ### Piecewise-constant $\kappa$ and downstream candid weights -/

/-- Piecewise-constant $\kappa$-profile taking value `κVal j` on each subinterval
$[\theta_j, \theta_{j+1})$ (`lines 568–572, 2366–2422`). -/
def piecewiseKappa (n : ℕ) (θ : Fin (n + 2) → ℝ) (κVal : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin (n + 1), if t ∈ Ico (θ j.castSucc) (θ j.succ) then κVal j else 0

/-- Definitional unfolding of `piecewiseKappa`. -/
theorem piecewiseKappa_def (n : ℕ) (θ : Fin (n + 2) → ℝ) (κVal : Fin (n + 1) → ℝ) (t : ℝ) :
    piecewiseKappa n θ κVal t =
      ∑ j : Fin (n + 1), if t ∈ Ico (θ j.castSucc) (θ j.succ) then κVal j else 0 := by rfl

private lemma piecewiseKappa_disjoint {n : ℕ} {θ : Fin (n + 2) → ℝ} (hθ : StrictMono θ)
    {i j : Fin (n + 1)} {t : ℝ} (hi : t ∈ Ico (θ i.castSucc) (θ i.succ))
    (hj : t ∈ Ico (θ j.castSucc) (θ j.succ)) : i = j := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hi.2, hj.1, hθ.monotone (Fin.succ_le_castSucc_iff.2 hlt)]
  · linarith [hj.2, hi.1, hθ.monotone (Fin.succ_le_castSucc_iff.2 hgt)]

/-- Value of `piecewiseKappa` on $[\theta_j, \theta_{j+1})$. -/
theorem piecewiseKappa_apply_of_mem_Ico {n : ℕ} {θ : Fin (n + 2) → ℝ} (hθ : StrictMono θ)
    (κVal : Fin (n + 1) → ℝ) {j : Fin (n + 1)} {t : ℝ}
    (ht : t ∈ Ico (θ j.castSucc) (θ j.succ)) :
    piecewiseKappa n θ κVal t = κVal j := by
  rw [piecewiseKappa_def, Finset.sum_eq_single j]
  · exact ite_eq_left_iff.2 fun h ↦ absurd ht h
  · exact fun k _ hkj ↦ ite_eq_right_iff.2 fun hk ↦ absurd (piecewiseKappa_disjoint hθ hk ht) hkj
  · exact fun h ↦ absurd (Finset.mem_univ j) h

/-- Value of `piecewiseKappa` on $(\theta_j, \theta_{j+1})$. -/
theorem piecewiseKappa_apply_of_mem_Ioo {n : ℕ} {θ : Fin (n + 2) → ℝ} (hθ : StrictMono θ)
    (κVal : Fin (n + 1) → ℝ) {j : Fin (n + 1)} {t : ℝ}
    (ht : t ∈ Ioo (θ j.castSucc) (θ j.succ)) :
    piecewiseKappa n θ κVal t = κVal j :=
  piecewiseKappa_apply_of_mem_Ico hθ κVal ⟨ht.1.le, ht.2⟩

/-- Constant $\kappa$ specialization: for $0 = \theta_0 < \dots < \theta_{n+1} = 1$,
`piecewiseKappa n θ (fun _ ↦ κ)` equals `κ` on $[0, 1)$. -/
theorem piecewiseKappa_const_of_mem_Ico {n : ℕ} {θ : Fin (n + 2) → ℝ} (hθ : StrictMono θ)
    (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1) (κ : ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    piecewiseKappa n θ (fun _ ↦ κ) t = κ := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < n + 2, t < θ ⟨m, hm⟩ := ⟨n + 1, by omega, h1 ▸ ht.2⟩
  let k : ℕ := Nat.find hex
  obtain ⟨hk_lt, ht_lt⟩ := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    rw [show (⟨k, hk_lt⟩ : Fin (n + 2)) = 0 from Fin.ext (by dsimp; omega), h0] at ht_lt
    linarith [ht.1]
  let j : Fin (n + 1) := ⟨k - 1, by omega⟩
  have hj_mem : t ∈ Ico (θ j.castSucc) (θ j.succ) := by
    refine ⟨not_lt.1 fun hlt ↦ Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, hlt⟩, ?_⟩
    convert ht_lt using 2; ext; simp only [j, Fin.val_succ]; omega
  exact piecewiseKappa_apply_of_mem_Ico hθ (fun _ ↦ κ) hj_mem

/-- Downstream $\kappa$-weighted candid state-length sum after the $i$-th switch:
$D_i^{\mathrm{pw}} := \sum_{j > i} (1 - c_j)\, \kappa_j\, \gamma_{\theta_j}\,
(\theta_{j+1} - \theta_j)$. -/
def downstreamCandidWeightPW (σ lam : ℝ) (n : ℕ) (θ : Fin (n + 2) → ℝ)
    (κVal : Fin (n + 1) → ℝ) (initVal : ℝ) (i : Fin (n + 2)) : ℝ :=
  ∑ j : Fin (n + 1), if i.val < j.val then
    (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) * κVal j *
      controlState σ lam (alternatingPolicy n θ initVal) (θ j.castSucc) * (θ j.succ - θ j.castSucc)
  else 0

/-- Definitional unfolding of `downstreamCandidWeightPW`. -/
theorem downstreamCandidWeightPW_def (σ lam : ℝ) (n : ℕ) (θ : Fin (n + 2) → ℝ)
    (κVal : Fin (n + 1) → ℝ) (initVal : ℝ) (i : Fin (n + 2)) :
    downstreamCandidWeightPW σ lam n θ κVal initVal i =
      ∑ j : Fin (n + 1), if i.val < j.val then
        (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) * κVal j *
          controlState σ lam (alternatingPolicy n θ initVal) (θ j.castSucc) *
          (θ j.succ - θ j.castSucc) else 0 := by rfl

/-- At the final switch $i = n$, `downstreamCandidWeightPW` vanishes identically. -/
@[simp]
theorem downstreamCandidWeightPW_last_switch (σ lam : ℝ) (n : ℕ) (θ : Fin (n + 2) → ℝ)
    (κVal : Fin (n + 1) → ℝ) (initVal : ℝ) :
    downstreamCandidWeightPW σ lam n θ κVal initVal ⟨n, by omega⟩ = 0 :=
  (downstreamCandidWeightPW_def σ lam n θ κVal initVal _).trans <| Finset.sum_eq_zero fun j _ ↦
    ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 (Nat.le_of_lt_succ j.isLt))

/-- Downstream candid-weighted state-length sum after the $i$-th switch for constant $\kappa$:
$D_i := \sum_{j > i} (1 - c_j)\, \gamma_{\theta_j}\, (\theta_{j+1} - \theta_j)$. -/
def downstreamCandidWeight (σ lam : ℝ) (n : ℕ) (θ : Fin (n + 2) → ℝ) (initVal : ℝ)
    (i : Fin (n + 2)) : ℝ :=
  ∑ j : Fin (n + 1), if i.val < j.val then
    (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) *
      controlState σ lam (alternatingPolicy n θ initVal) (θ j.castSucc) * (θ j.succ - θ j.castSucc)
  else 0

/-- Definitional unfolding of `downstreamCandidWeight`. -/
theorem downstreamCandidWeight_def (σ lam : ℝ) (n : ℕ) (θ : Fin (n + 2) → ℝ) (initVal : ℝ)
    (i : Fin (n + 2)) :
    downstreamCandidWeight σ lam n θ initVal i = ∑ j : Fin (n + 1), if i.val < j.val then
      (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) *
        controlState σ lam (alternatingPolicy n θ initVal) (θ j.castSucc) *
        (θ j.succ - θ j.castSucc) else 0 := by rfl

/-- Relation between `downstreamCandidWeightPW` for constant $\kappa$ and
`downstreamCandidWeight`. -/
theorem downstreamCandidWeightPW_const (κ σ lam : ℝ) (n : ℕ) (θ : Fin (n + 2) → ℝ)
    (initVal : ℝ) (i : Fin (n + 2)) :
    downstreamCandidWeightPW σ lam n θ (fun _ ↦ κ) initVal i =
      κ * downstreamCandidWeight σ lam n θ initVal i := by
  rw [downstreamCandidWeightPW_def, downstreamCandidWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- At the final switch $i = n$, there are no downstream intervals ($j > n$), so
`downstreamCandidWeight` vanishes identically. -/
@[simp]
theorem downstreamCandidWeight_last_switch (σ lam : ℝ) (n : ℕ) (θ : Fin (n + 2) → ℝ)
    (initVal : ℝ) : downstreamCandidWeight σ lam n θ initVal ⟨n, by omega⟩ = 0 :=
  (downstreamCandidWeight_def σ lam n θ initVal _).trans <| Finset.sum_eq_zero fun j _ ↦
    ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 (Nat.le_of_lt_succ j.isLt))

/-! ### Exact $n$-switch variational derivative (piecewise-constant and constant $\kappa$) -/

private lemma strictMono_update_interior {n : ℕ} {θ : Fin (n + 2) → ℝ} (hθ : StrictMono θ)
    {i : Fin (n + 2)} (hi0 : 0 < i.val) (hin : i.val < n + 1)
    {s : ℝ} (hs : s ∈ Ioo (θ ⟨i.val - 1, by omega⟩) (θ ⟨i.val + 1, by omega⟩)) :
    StrictMono (Function.update θ i s) := fun a b hab ↦ by
  by_cases ha : a = i
  · subst ha; rw [Function.update_self, Function.update_of_ne hab.ne']
    exact hs.2.trans_le (hθ.monotone (show (⟨a.val + 1, by omega⟩ : Fin (n + 2)) ≤ b from hab))
  · by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_of_ne ha]
      exact (hθ.monotone (show a ≤ ⟨b.val - 1, by omega⟩ from
        by change a.val ≤ b.val - 1; have : a.val < b.val := hab; omega)).trans_lt hs.1
    · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hθ hab

private lemma controlState_update_eq {σ lam : ℝ} {n : ℕ} {θ : Fin (n + 2) → ℝ}
    (hθ : StrictMono θ) (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1)
    {initVal : ℝ} (hinit : initVal ∈ Icc (0 : ℝ) 1)
    {i : Fin (n + 2)} (hi0 : 0 < i.val) (hin : i.val < n + 1)
    {s : ℝ} (hs : s ∈ Ioo (θ ⟨i.val - 1, by omega⟩) (θ ⟨i.val + 1, by omega⟩))
    (k : ℕ) (hk : k < n + 2) :
    let θs := Function.update θ i s
    let cLeft : ℝ := if (i.val - 1) % 2 = 0 then initVal else 1 - initVal
    let cRight : ℝ := if i.val % 2 = 0 then initVal else 1 - initVal
    controlState σ lam (alternatingPolicy n θs initVal) (θs ⟨k, hk⟩) =
      controlState σ lam (alternatingPolicy n θ initVal) (θ ⟨k, hk⟩) *
        if k < i.val then 1
        else if k = i.val then Real.exp (-lam * cLeft * (discountG σ s - discountG σ (θ i)))
        else Real.exp (-lam * (cLeft - cRight) * (discountG σ s - discountG σ (θ i))) := by
  intro θs cLeft cRight
  have hθs := strictMono_update_interior hθ hi0 hin hs
  have hu : ∀ r (hr : r < n + 2), r ≠ i.val → Function.update θ i s ⟨r, hr⟩ = θ ⟨r, hr⟩ :=
    fun r hr hne ↦ Function.update_of_ne (Fin.ne_of_val_ne hne) s θ
  have h0s : θs 0 = 0 := (hu 0 (by omega) (by omega)).trans h0
  have h1s : θs (Fin.last (n + 1)) = 1 := (hu (n + 1) (by omega) (by omega)).trans h1
  induction k with
  | zero =>
    rw [show (⟨0, hk⟩ : Fin (n + 2)) = 0 from Fin.ext rfl, h0s, h0, controlState_zero,
      controlState_zero, ite_eq_left_iff.2 fun h ↦ absurd hi0 h, mul_one]
  | succ m ih =>
    have hm : m < n + 2 := by omega
    let jm : Fin (n + 1) := ⟨m, by omega⟩
    have hstep_s := controlState_alternatingPolicy_step (σ := σ) (lam := lam) hθs h0s h1s hinit jm
    have hstep := controlState_alternatingPolicy_step (σ := σ) (lam := lam) hθ h0 h1 hinit jm
    have hcs : jm.castSucc = ⟨m, hm⟩ := rfl
    have hsc : jm.succ = ⟨m + 1, hk⟩ := rfl
    rw [hcs, hsc] at hstep_s hstep
    dsimp only [θs] at hstep_s ⊢
    have ih' := ih hm; dsimp only [θs] at ih'
    rw [hstep_s, ih', hstep]
    by_cases hm_lt : m + 1 < i.val
    · rw [hu m hm (by omega), hu (m + 1) hk (by omega), ite_eq_left_iff.2 fun h ↦ absurd hm_lt h,
        ite_eq_left_iff.2 fun h ↦ absurd (show m < i.val by omega) h, mul_one, mul_one]
    · by_cases hm_eq : m + 1 = i.val
      · have heq2 : (⟨m + 1, hk⟩ : Fin (n + 2)) = i := Fin.ext hm_eq
        have hu2 : Function.update θ i s ⟨m + 1, hk⟩ = s := by rw [heq2, Function.update_self]
        rw [hu m hm (by omega), hu2, heq2, show (if jm.val % 2 = 0 then initVal else 1 - initVal) =
            cLeft by dsimp [jm, cLeft]; congr 2; omega,
          ite_eq_right_iff.2 fun h ↦ absurd h hm_lt, ite_eq_left_iff.2 fun h ↦ absurd hm_eq h,
          ite_eq_left_iff.2 fun h ↦ absurd (show m < i.val by omega) h, mul_one,
          mul_assoc (controlState σ lam (alternatingPolicy n θ initVal) (θ ⟨m, hm⟩)),
          ← Real.exp_add]; congr 2; ring
      · by_cases hm_prev : m = i.val
        · have heq1 : (⟨m, hm⟩ : Fin (n + 2)) = i := Fin.ext hm_prev
          have hu1 : Function.update θ i s ⟨m, hm⟩ = s := by rw [heq1, Function.update_self]
          rw [hu1, hu (m + 1) hk (by omega), heq1,
            show (if jm.val % 2 = 0 then initVal else 1 - initVal) = cRight by
              dsimp [jm, cRight]; congr 2; omega,
            ite_eq_right_iff.2 fun h ↦ absurd h hm_lt, ite_eq_right_iff.2 fun h ↦ absurd h hm_eq,
            ite_eq_right_iff.2 fun h ↦ absurd h (show ¬ m < i.val by omega),
            ite_eq_left_iff.2 fun h ↦ absurd hm_prev h,
            mul_assoc (controlState σ lam (alternatingPolicy n θ initVal) (θ i)),
            mul_assoc (controlState σ lam (alternatingPolicy n θ initVal) (θ i)),
            ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        · rw [hu m hm (by omega), hu (m + 1) hk (by omega),
            ite_eq_right_iff.2 fun h ↦ absurd h hm_lt, ite_eq_right_iff.2 fun h ↦ absurd h hm_eq,
            ite_eq_right_iff.2 fun h ↦ absurd h (show ¬ m < i.val by omega),
            ite_eq_right_iff.2 fun h ↦ absurd h hm_prev]; ring

/-- **Exact variational derivative of `objective2` with piecewise-constant $\kappa$**
(`lines 2366–2422`): differentiating w.r.t. an interior switching time $\theta_i$ ($1 \le i \le n$)
of `alternatingPolicy n θ initVal` with regime values `κVal j` on $[\theta_j, \theta_{j+1})$
retains both the adjacent regime parameter ($\kappa_-$ on `cLeft = 0`, $\kappa_+$ on `cLeft = 1`)
and the exact downstream sensitivity `downstreamCandidWeightPW`. -/
theorem hasDerivAt_objective2_alternatingPolicy_piecewiseKappa {β σ lam : ℝ} {n : ℕ}
    {θ : Fin (n + 2) → ℝ} (κVal : Fin (n + 1) → ℝ)
    (hθ : StrictMono θ) (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1)
    {initVal : ℝ} (hinit : initVal = 0 ∨ initVal = 1)
    {i : Fin (n + 2)} (hi0 : 0 < i.val) (hin : i.val < n + 1) :
    let cLeft : ℝ := if (i.val - 1) % 2 = 0 then initVal else 1 - initVal
    let κMinus : ℝ := κVal ⟨i.val - 1, by omega⟩
    let κPlus : ℝ := κVal ⟨i.val, by omega⟩
    let γi : ℝ := controlState σ lam (alternatingPolicy n θ initVal) (θ i)
    let D := downstreamCandidWeightPW σ lam n θ κVal initVal i
    HasDerivAt
      (fun s ↦ objective2 (fun _ ↦ β)
        (piecewiseKappa n (Function.update θ i s) κVal) σ lam
        (alternatingPolicy n (Function.update θ i s) initVal))
      (if cLeft = 0 then
        β * (sparingState σ lam (θ i) - κMinus * γi - lam * discountH σ (θ i) * D)
      else
        β * (-sparingState σ lam (θ i) + κPlus * γi +
          κPlus * γi * lam * discountH σ (θ i) * (θ ⟨i.val + 1, by omega⟩ - θ i) +
          lam * discountH σ (θ i) * D))
      (θ i) := by
  intro cLeft κMinus κPlus γi D
  have hinit_mem : initVal ∈ Icc (0 : ℝ) 1 := by rcases hinit with rfl | rfl <;> norm_num
  let cRight : ℝ := if i.val % 2 = 0 then initVal else 1 - initVal
  have hc_opp : cLeft + cRight = 1 := by
    dsimp [cLeft, cRight]; by_cases h : i.val % 2 = 0
    · rw [ite_eq_left_iff.2 fun h' ↦ absurd h h', ite_eq_right_iff.2 fun h' ↦ by omega]; ring
    · rw [ite_eq_right_iff.2 fun h' ↦ absurd h' h, ite_eq_left_iff.2 fun h' ↦ by omega]; ring
  have hcLeft_bin : cLeft = 0 ∨ cLeft = 1 := by
    dsimp [cLeft]; split_ifs <;> rcases hinit with rfl | rfl <;> norm_num
  have hcont_sp : Continuous (sparingState σ lam) := by
    rw [show sparingState σ lam = fun t ↦ Real.exp (-lam * discountG σ t) from
      funext (sparingState_def σ lam)]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_discountG σ))
  let jLeft : Fin (n + 1) := ⟨i.val - 1, by omega⟩
  let jRight : Fin (n + 1) := ⟨i.val, by omega⟩
  let term0 (j : Fin (n + 1)) : ℝ :=
    (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) * β *
      ((∫ t in θ j.castSucc..θ j.succ, sparingState σ lam t) -
        κVal j * controlState σ lam (alternatingPolicy n θ initVal) (θ j.castSucc) *
          (θ j.succ - θ j.castSucc))
  let Cpre : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val + 1 < i.val), term0 j
  let Cpost : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ i.val < j.val),
    (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) * β *
      (∫ t in θ j.castSucc..θ j.succ, sparingState σ lam t)
  let γL := controlState σ lam (alternatingPolicy n θ initVal) (θ jLeft.castSucc)
  let F : ℝ → ℝ := fun s ↦ Cpre +
    (1 - cLeft) * β * ((∫ t in θ jLeft.castSucc..s, sparingState σ lam t) -
      κMinus * γL * (s - θ jLeft.castSucc)) +
    ((1 - cRight) * β * ((∫ t in s..θ jRight.succ, sparingState σ lam t) -
      κPlus * (γi * Real.exp (-lam * cLeft * (discountG σ s - discountG σ (θ i)))) *
        (θ jRight.succ - s)) +
      (Cpost - β * D *
        Real.exp (-lam * (cLeft - cRight) * (discountG σ s - discountG σ (θ i)))))
  have hev : (fun s ↦ objective2 (fun _ ↦ β)
      (piecewiseKappa n (Function.update θ i s) κVal) σ lam
      (alternatingPolicy n (Function.update θ i s) initVal)) =ᶠ[𝓝 (θ i)] F := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨show θ ⟨i.val - 1, by omega⟩ < θ i from
        hθ (Fin.mk_lt_mk.2 (by omega)),
      show θ i < θ ⟨i.val + 1, by omega⟩ from hθ (Fin.mk_lt_mk.2 (by omega))⟩] with s hs
    have hθs := strictMono_update_interior hθ hi0 hin hs
    have h0s : Function.update θ i s 0 = 0 :=
      (Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)) s θ).trans h0
    have h1s : Function.update θ i s (Fin.last (n + 1)) = 1 :=
      (Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)) s θ).trans h1
    rw [objective2_alternatingPolicy_piecewiseKappa_eq_sum hθs h0s h1s
      (fun j t ht ↦ piecewiseKappa_apply_of_mem_Ioo hθs κVal ht) hinit]
    have hpart : ∀ g : Fin (n + 1) → ℝ, ∑ j : Fin (n + 1), g j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val + 1 < i.val), g j) +
        g jLeft + g jRight +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ i.val < j.val), g j := fun g ↦ by
      have h0' : ∑ j : Fin (n + 1), g j = ∑ j : Fin (n + 1),
          ((if j.val + 1 < i.val then g j else 0) + (if j = jLeft then g j else 0) +
            (if j = jRight then g j else 0) + (if i.val < j.val then g j else 0)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hjL_iff : j = jLeft ↔ j.val = i.val - 1 := Fin.ext_iff
          have hjR_iff : j = jRight ↔ j.val = i.val := Fin.ext_iff
          split_ifs <;> (simp only [hjL_iff, hjR_iff] at *; first | omega | ring)
      rw [h0', Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_filter, Finset.sum_filter, Finset.sum_ite_eq' Finset.univ jLeft,
        Finset.sum_ite_eq' Finset.univ jRight]; simp
    rw [hpart]
    have hpre : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val + 1 < i.val),
        (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) * β *
          ((∫ t in Function.update θ i s j.castSucc..Function.update θ i s j.succ,
            sparingState σ lam t) -
            κVal j * controlState σ lam (alternatingPolicy n (Function.update θ i s) initVal)
              (Function.update θ i s j.castSucc) *
              (Function.update θ i s j.succ - Function.update θ i s j.castSucc)) = Cpre :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjv := (Finset.mem_filter.1 hj).2
        have hne1 : j.castSucc ≠ i := Fin.ne_of_val_ne (by simp; omega)
        have hne2 : j.succ ≠ i := Fin.ne_of_val_ne (by simp; omega)
        have hst := controlState_update_eq (σ := σ) (lam := lam) hθ h0 h1 hinit_mem hi0 hin hs
          j.val (by omega)
        dsimp only at hst
        rw [show (⟨j.val, by omega⟩ : Fin (n + 2)) = j.castSucc from rfl,
          Function.update_of_ne hne1, ite_eq_left_iff.2 fun h ↦ absurd (by omega) h, mul_one] at hst
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2, hst]
    have hL : (1 - (if jLeft.val % 2 = 0 then initVal else 1 - initVal)) * β *
        ((∫ t in Function.update θ i s jLeft.castSucc..Function.update θ i s jLeft.succ,
          sparingState σ lam t) -
          κVal jLeft * controlState σ lam (alternatingPolicy n (Function.update θ i s) initVal)
            (Function.update θ i s jLeft.castSucc) *
            (Function.update θ i s jLeft.succ - Function.update θ i s jLeft.castSucc)) =
        (1 - cLeft) * β * ((∫ t in θ jLeft.castSucc..s, sparingState σ lam t) -
          κMinus * γL * (s - θ jLeft.castSucc)) := by
      have hne1 : jLeft.castSucc ≠ i := Fin.ne_of_val_ne (by simp [jLeft]; omega)
      have hst := controlState_update_eq (σ := σ) (lam := lam) hθ h0 h1 hinit_mem hi0 hin hs
        jLeft.val (by omega)
      dsimp only at hst
      rw [show (⟨jLeft.val, by omega⟩ : Fin (n + 2)) = jLeft.castSucc from rfl,
        Function.update_of_ne hne1, ite_eq_left_iff.2 fun h ↦ absurd (by dsimp [jLeft]; omega) h,
        mul_one] at hst
      rw [Function.update_of_ne hne1, show jLeft.succ = i from Fin.ext (by simp [jLeft]; omega),
        Function.update_self, hst]
    have hR : (1 - (if jRight.val % 2 = 0 then initVal else 1 - initVal)) * β *
        ((∫ t in Function.update θ i s jRight.castSucc..Function.update θ i s jRight.succ,
          sparingState σ lam t) -
          κVal jRight * controlState σ lam (alternatingPolicy n (Function.update θ i s) initVal)
            (Function.update θ i s jRight.castSucc) *
            (Function.update θ i s jRight.succ - Function.update θ i s jRight.castSucc)) =
        (1 - cRight) * β * ((∫ t in s..θ jRight.succ, sparingState σ lam t) -
          κPlus * (γi * Real.exp (-lam * cLeft * (discountG σ s - discountG σ (θ i)))) *
            (θ jRight.succ - s)) := by
      have hne2 : jRight.succ ≠ i := Fin.ne_of_val_ne (by dsimp [jRight]; omega)
      have hst := controlState_update_eq (σ := σ) (lam := lam) hθ h0 h1 hinit_mem hi0 hin hs
        jRight.val (by omega)
      dsimp only at hst
      rw [show (⟨jRight.val, by omega⟩ : Fin (n + 2)) = i from Fin.ext rfl, Function.update_self,
        ite_eq_right_iff.2 fun h ↦ absurd h (by dsimp [jRight]; omega),
        ite_eq_left_iff.2 fun h ↦ absurd rfl h] at hst
      rw [show jRight.castSucc = i from Fin.ext rfl, Function.update_self,
        Function.update_of_ne hne2, hst]
    have hpost : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ i.val < j.val),
        (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) * β *
          ((∫ t in Function.update θ i s j.castSucc..Function.update θ i s j.succ,
            sparingState σ lam t) -
            κVal j * controlState σ lam (alternatingPolicy n (Function.update θ i s) initVal)
              (Function.update θ i s j.castSucc) *
              (Function.update θ i s j.succ - Function.update θ i s j.castSucc)) =
        Cpost - β * D *
          Real.exp (-lam * (cLeft - cRight) * (discountG σ s - discountG σ (θ i))) := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ i.val < j.val),
          (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) * β *
            ((∫ t in Function.update θ i s j.castSucc..Function.update θ i s j.succ,
              sparingState σ lam t) -
              κVal j * controlState σ lam (alternatingPolicy n (Function.update θ i s) initVal)
                (Function.update θ i s j.castSucc) *
                (Function.update θ i s j.succ - Function.update θ i s j.castSucc)) =
            (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) * β *
              (∫ t in θ j.castSucc..θ j.succ, sparingState σ lam t) -
            β * Real.exp (-lam * (cLeft - cRight) * (discountG σ s - discountG σ (θ i))) *
              ((1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) * κVal j *
                controlState σ lam (alternatingPolicy n θ initVal) (θ j.castSucc) *
                (θ j.succ - θ j.castSucc)) := fun j hj ↦ by
        have hjv := (Finset.mem_filter.1 hj).2
        have hne1 : j.castSucc ≠ i := Fin.ne_of_val_ne (by simp; omega)
        have hne2 : j.succ ≠ i := Fin.ne_of_val_ne (by simp; omega)
        have hst := controlState_update_eq (σ := σ) (lam := lam) hθ h0 h1 hinit_mem hi0 hin hs
          j.val (by omega)
        dsimp only at hst
        rw [show (⟨j.val, by omega⟩ : Fin (n + 2)) = j.castSucc from rfl,
          Function.update_of_ne hne1, ite_eq_right_iff.2 fun h ↦ absurd h (by omega),
          ite_eq_right_iff.2 fun h ↦ absurd h (by omega)] at hst
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2, hst]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        show ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ i.val < j.val),
          (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) * κVal j *
            controlState σ lam (alternatingPolicy n θ initVal) (θ j.castSucc) *
            (θ j.succ - θ j.castSucc) = D by
          dsimp only [D]; rw [downstreamCandidWeightPW_def, ← Finset.sum_filter]]; ring
    rw [hpre, hL, hR, hpost]; dsimp [F]; ring
  have hdg : HasDerivAt (fun s ↦ discountG σ s - discountG σ (θ i)) (discountH σ (θ i)) (θ i) := by
    simpa using (hasDerivAt_discountG σ (θ i)).sub_const (discountG σ (θ i))
  have hdL : HasDerivAt (fun s ↦ Cpre + (1 - cLeft) * β *
      ((∫ t in θ jLeft.castSucc..s, sparingState σ lam t) - κMinus * γL * (s - θ jLeft.castSucc)))
      ((1 - cLeft) * β * (sparingState σ lam (θ i) - κMinus * γL)) (θ i) := by
    have hint_d := intervalIntegral.integral_hasDerivAt_right
      (hcont_sp.intervalIntegrable (θ jLeft.castSucc) (θ i))
      (hcont_sp.stronglyMeasurableAtFilter _ _) hcont_sp.continuousAt
    have hlin : HasDerivAt (fun s ↦ κMinus * γL * (s - θ jLeft.castSucc)) (κMinus * γL) (θ i) := by
      simpa using ((hasDerivAt_id (θ i)).sub_const (θ jLeft.castSucc)).const_mul (κMinus * γL)
    exact (hasDerivAt_const (θ i) Cpre).fun_add
      ((hint_d.fun_sub hlin).const_mul ((1 - cLeft) * β)) |>.congr_deriv (by ring)
  have hdR : HasDerivAt (fun s ↦ (1 - cRight) * β * ((∫ t in s..θ jRight.succ,
      sparingState σ lam t) - κPlus * (γi * Real.exp (-lam * cLeft *
        (discountG σ s - discountG σ (θ i)))) * (θ jRight.succ - s)))
      ((1 - cRight) * β * (-sparingState σ lam (θ i) + κPlus * γi +
        κPlus * γi * lam * cLeft * discountH σ (θ i) * (θ jRight.succ - θ i))) (θ i) := by
    have hint_d : HasDerivAt (fun s ↦ ∫ t in s..θ jRight.succ, sparingState σ lam t)
        (-sparingState σ lam (θ i)) (θ i) := by
      rw [show (fun s ↦ ∫ t in s..θ jRight.succ, sparingState σ lam t) =
          fun s ↦ -(∫ t in θ jRight.succ..s, sparingState σ lam t) from
        funext fun _ ↦ intervalIntegral.integral_symm _ _]
      exact (intervalIntegral.integral_hasDerivAt_right
        (hcont_sp.intervalIntegrable (θ jRight.succ) (θ i))
        (hcont_sp.stronglyMeasurableAtFilter _ _) hcont_sp.continuousAt).neg
    have hexp_d : HasDerivAt
        (fun s ↦ Real.exp (-lam * cLeft * (discountG σ s - discountG σ (θ i))))
        (-lam * cLeft * discountH σ (θ i)) (θ i) := by
      simpa using (hdg.const_mul (-lam * cLeft)).exp
    have hlin_d : HasDerivAt (fun s ↦ θ jRight.succ - s) (-1) (θ i) := by
      simpa using (hasDerivAt_const (θ i) (θ jRight.succ)).fun_sub (hasDerivAt_id (θ i))
    have hprod := (((hexp_d.const_mul γi).const_mul κPlus).fun_mul hlin_d).congr_deriv
      (g' := -κPlus * γi - κPlus * γi * lam * cLeft * discountH σ (θ i) * (θ jRight.succ - θ i))
      (by simp only [sub_self, mul_zero, Real.exp_zero]; ring)
    exact ((hint_d.fun_sub hprod).const_mul ((1 - cRight) * β)).congr_deriv (by ring)
  have hdPost : HasDerivAt (fun s ↦ Cpost - β * D *
      Real.exp (-lam * (cLeft - cRight) * (discountG σ s - discountG σ (θ i))))
      (β * lam * (cLeft - cRight) * discountH σ (θ i) * D) (θ i) := by
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (-lam * (cLeft - cRight) *
        (discountG σ s - discountG σ (θ i)))) (-lam * (cLeft - cRight) * discountH σ (θ i))
        (θ i) := by simpa using (hdg.const_mul (-lam * (cLeft - cRight))).exp
    exact ((hasDerivAt_const (θ i) Cpost).fun_sub (hexp_d.const_mul (β * D))).congr_deriv
      (by ring)
  refine ((hdL.fun_add (hdR.fun_add hdPost)).congr_of_eventuallyEq hev).congr_deriv ?_
  rcases hcLeft_bin with hc0 | hc1
  · have hγL : γL = γi := by
      have hs := controlState_alternatingPolicy_step (σ := σ) (lam := lam) hθ h0 h1 hinit_mem jLeft
      rw [show jLeft.succ = i from Fin.ext (by dsimp [jLeft]; omega),
        show (if jLeft.val % 2 = 0 then initVal else 1 - initVal) = 0 from hc0] at hs
      simpa [γL, γi] using hs.symm
    rw [ite_eq_left_iff.2 fun h ↦ absurd hc0 h, hc0, show cRight = 1 by linarith, hγL]; ring
  · rw [ite_eq_right_iff.2 fun h ↦ by linarith, hc1, show cRight = 0 by linarith,
      show jRight.succ = ⟨i.val + 1, by omega⟩ from Fin.ext rfl]; ring

/-- **Exact variational derivative of `objective2`** with respect to an interior switching time
$\theta_i$ ($1 \le i \le n$) for any binary alternating policy (`initVal = 0` or `initVal = 1`),
retaining both the local switching variation and the exact downstream state sensitivity
`downstreamCandidWeight`. -/
theorem hasDerivAt_objective2_alternatingPolicy_update {β κ σ lam : ℝ} {n : ℕ}
    {θ : Fin (n + 2) → ℝ} (hθ : StrictMono θ) (h0 : θ 0 = 0)
    (h1 : θ (Fin.last (n + 1)) = 1) {initVal : ℝ} (hinit : initVal = 0 ∨ initVal = 1)
    {i : Fin (n + 2)} (hi0 : 0 < i.val) (hin : i.val < n + 1) :
    let cLeft : ℝ := if (i.val - 1) % 2 = 0 then initVal else 1 - initVal
    let D := downstreamCandidWeight σ lam n θ initVal i
    HasDerivAt
      (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam
        (alternatingPolicy n (Function.update θ i s) initVal))
      (if cLeft = 0 then
        β * (sparingState σ lam (θ i) - kappaSeq σ lam κ n θ initVal i -
          κ * lam * discountH σ (θ i) * D)
      else
        β * (-sparingState σ lam (θ i) + kappaSeq σ lam κ n θ initVal i +
          kappaSeq σ lam κ n θ initVal i * lam * discountH σ (θ i) *
            (θ ⟨i.val + 1, by omega⟩ - θ i) +
          κ * lam * discountH σ (θ i) * D))
      (θ i) := by
  intro cLeft D
  have hpw := hasDerivAt_objective2_alternatingPolicy_piecewiseKappa (β := β) (σ := σ) (lam := lam)
    (fun _ : Fin (n + 1) ↦ κ) hθ h0 h1 hinit hi0 hin
  have hev : (fun s ↦ objective2 (fun _ ↦ β)
      (piecewiseKappa n (Function.update θ i s) (fun _ ↦ κ)) σ lam
      (alternatingPolicy n (Function.update θ i s) initVal)) =ᶠ[𝓝 (θ i)]
      (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam
        (alternatingPolicy n (Function.update θ i s) initVal)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨show θ ⟨i.val - 1, by omega⟩ < θ i from
        hθ (Fin.mk_lt_mk.2 (by omega)),
      show θ i < θ ⟨i.val + 1, by omega⟩ from hθ (Fin.mk_lt_mk.2 (by omega))⟩] with s hs
    have hθs := strictMono_update_interior hθ hi0 hin hs
    have h0s : Function.update θ i s 0 = 0 :=
      (Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)) s θ).trans h0
    have h1s : Function.update θ i s (Fin.last (n + 1)) = 1 :=
      (Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)) s θ).trans h1
    rw [objective2_def, objective2_def, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [objIntegrand2_def, objIntegrand2_def,
      piecewiseKappa_const_of_mem_Ico hθs h0s h1s κ ⟨ht.1.le, ht.2⟩]
  refine (hpw.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [downstreamCandidWeightPW_const, kappaSeq_def]
  dsimp only [cLeft]
  by_cases hc : (if (i.val - 1) % 2 = 0 then initVal else 1 - initVal) = 0 <;>
    simp only [hc, ↓reduceIte] <;> ring

/-! ### Scoped Theorem 3a / 3b at the final switch, piecewise-constant $\kappa$, and Corollary 5 -/

private lemma stationarity_sparing_iff {k eprev ecur d θcur θnext : ℝ}
    (hk : 0 < k) (heprev : eprev ≠ 0) (hecur : ecur ≠ 0) (hd : d ≠ 0) :
    (-ecur + k * (ecur * eprev⁻¹) * (1 + d * (θnext - θcur)) = 0) ↔
      θnext = θcur + (k⁻¹ * eprev - 1) / d := by
  rw [show -ecur + k * (ecur * eprev⁻¹) * (1 + d * (θnext - θcur)) =
      ecur * (k * eprev⁻¹ * (1 + d * (θnext - θcur)) - 1) by ring,
    mul_eq_zero, or_iff_right hecur, sub_eq_zero]
  constructor
  · intro h1
    have hm := congrArg (k⁻¹ * eprev * ·) h1
    have hc : k⁻¹ * eprev * (k * eprev⁻¹ * (1 + d * (θnext - θcur))) =
        1 + d * (θnext - θcur) := by field_simp [hk.ne', heprev]
    rw [hc, mul_one] at hm
    linarith [(eq_div_iff hd).2 (by linarith : (θnext - θcur) * d = k⁻¹ * eprev - 1)]
  · intro hnext
    have h2 : 1 + d * (θnext - θcur) = k⁻¹ * eprev := by
      rw [show θnext - θcur = (k⁻¹ * eprev - 1) / d by linarith, mul_div_cancel₀ _ hd]; ring
    rw [h2]; field_simp [hk.ne', heprev]

/-- **Piecewise-constant $\kappa$ final-switch Theorem 3a / 3b** (`lines 2366–2422`):
for a piecewise-constant $\kappa$-profile `κVal` at the final switch $i = n$ (no downstream
candid intervals), stationarity w.r.t. $\theta_n$ uses $\kappa_- = \kappa_{n-1}$ when $\pi = 0$
on $[\theta_{n-1}, \theta_n)$ and $\kappa_+ = \kappa_n$ when $\pi = 1$ on
$[\theta_{n-1}, \theta_n)$. -/
theorem theorem3_piecewiseKappa_final_switch_iff {β σ lam : ℝ} (hβ : 0 < β) (hσ : 0 < σ)
    (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) {θ : Fin (n + 2) → ℝ} (κVal : Fin (n + 1) → ℝ)
    (hκ_pos : ∀ j : Fin (n + 1), 0 < κVal j)
    (hθ : StrictMono θ) (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1) {initVal : ℝ}
    (hinit : initVal = 0 ∨ initVal = 1) :
    let iN : Fin (n + 2) := ⟨n, by omega⟩
    let cLeft : ℝ := if (n - 1) % 2 = 0 then initVal else 1 - initVal
    let κMinus : ℝ := κVal ⟨n - 1, by omega⟩
    let κPlus : ℝ := κVal ⟨n, by omega⟩
    (deriv (fun s ↦ objective2 (fun _ ↦ β)
      (piecewiseKappa n (Function.update θ iN s) κVal) σ lam
      (alternatingPolicy n (Function.update θ iN s) initVal)) (θ iN) = 0) ↔
      (if cLeft = 0 then
        Real.exp (-lam * discountG σ (θ iN)) =
          κMinus * controlState σ lam (alternatingPolicy n θ initVal) (θ iN)
      else
        1 = θ iN + ((κPlus * controlState σ lam (alternatingPolicy n θ initVal)
          (θ ⟨n - 1, by omega⟩))⁻¹ *
          Real.exp (-lam * discountG σ (θ ⟨n - 1, by omega⟩)) - 1) /
          (lam * discountH σ (θ iN))) := by
  intro iN cLeft κMinus κPlus
  have hinit_mem : initVal ∈ Icc (0 : ℝ) 1 := by rcases hinit with rfl | rfl <;> norm_num
  have hd := hasDerivAt_objective2_alternatingPolicy_piecewiseKappa (β := β) (σ := σ) (lam := lam)
    κVal hθ h0 h1 hinit (i := iN) (by dsimp [iN]; omega) (by dsimp [iN]; omega)
  rw [hd.deriv, downstreamCandidWeightPW_last_switch σ lam n θ κVal initVal, mul_zero,
    sub_zero, add_zero]
  have hh_pos : 0 < discountH σ (θ iN) :=
    discountH_pos hσ (h1 ▸ hθ (show iN < Fin.last (n + 1) by change n < n + 1; omega))
  by_cases hc : cLeft = 0
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hc h, ite_eq_left_iff.2 fun h ↦ absurd hc h,
      mul_eq_zero, or_iff_right hβ.ne', sub_eq_zero, sparingState_def]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hc, ite_eq_right_iff.2 fun h ↦ absurd h hc,
      mul_eq_zero, or_iff_right hβ.ne', show θ ⟨n + 1, by omega⟩ = 1 from h1, sparingState_def]
    have hc1 : cLeft = 1 := (by dsimp [cLeft]; split_ifs <;> rcases hinit with rfl | rfl <;>
      norm_num : cLeft = 0 ∨ cLeft = 1).resolve_left hc
    have hstep := controlState_alternatingPolicy_step (σ := σ) (lam := lam) hθ h0 h1 hinit_mem
      ⟨n - 1, by omega⟩
    rw [show (⟨n - 1, by omega⟩ : Fin (n + 1)).castSucc = ⟨n - 1, by omega⟩ from rfl,
      show (⟨n - 1, by omega⟩ : Fin (n + 1)).succ = iN from Fin.ext (by dsimp [iN]; omega),
      show (if (n - 1) % 2 = 0 then initVal else 1 - initVal) = 1 from hc1, mul_one] at hstep
    have hk_rel : κPlus * controlState σ lam (alternatingPolicy n θ initVal) (θ iN) =
        κPlus * controlState σ lam (alternatingPolicy n θ initVal) (θ ⟨n - 1, by omega⟩) *
          (Real.exp (-lam * discountG σ (θ iN)) *
            (Real.exp (-lam * discountG σ (θ ⟨n - 1, by omega⟩)))⁻¹) := by
      rw [hstep, ← Real.exp_neg, ← Real.exp_add]; ring_nf
    rw [hk_rel, show -Real.exp (-lam * discountG σ (θ iN)) +
        κPlus * controlState σ lam (alternatingPolicy n θ initVal) (θ ⟨n - 1, by omega⟩) *
          (Real.exp (-lam * discountG σ (θ iN)) *
            (Real.exp (-lam * discountG σ (θ ⟨n - 1, by omega⟩)))⁻¹) +
        κPlus * controlState σ lam (alternatingPolicy n θ initVal) (θ ⟨n - 1, by omega⟩) *
          (Real.exp (-lam * discountG σ (θ iN)) *
            (Real.exp (-lam * discountG σ (θ ⟨n - 1, by omega⟩)))⁻¹) *
          lam * discountH σ (θ iN) * (1 - θ iN) =
        -Real.exp (-lam * discountG σ (θ iN)) +
        κPlus * controlState σ lam (alternatingPolicy n θ initVal) (θ ⟨n - 1, by omega⟩) *
          (Real.exp (-lam * discountG σ (θ iN)) *
            (Real.exp (-lam * discountG σ (θ ⟨n - 1, by omega⟩)))⁻¹) *
          (1 + (lam * discountH σ (θ iN)) * (1 - θ iN)) by ring]
    exact stationarity_sparing_iff
      (mul_pos (hκ_pos ⟨n, by omega⟩) (controlState_pos σ lam _ _))
      (Real.exp_pos _).ne' (Real.exp_pos _).ne' (mul_pos hlam hh_pos).ne'

/-- **Scoped Theorem 3a / 3b at the final switch $i = n$** (`lines 484–531, 2175–2259`):
at the last switch $\theta_n$ (where $\theta_{n+1} = 1$ has no downstream candid intervals),
stationarity of `objective2` w.r.t. $\theta_n$ is equivalent to the exact Theorem 3a/3b
switching equation. -/
theorem theorem3_final_switch_iff {β κ σ lam : ℝ} (hβ : 0 < β) (hκ : 0 < κ) (hσ : 0 < σ)
    (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) {θ : Fin (n + 2) → ℝ} (hθ : StrictMono θ)
    (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1) {initVal : ℝ}
    (hinit : initVal = 0 ∨ initVal = 1) :
    let iN : Fin (n + 2) := ⟨n, by omega⟩
    let cLeft : ℝ := if (n - 1) % 2 = 0 then initVal else 1 - initVal
    (deriv (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam
      (alternatingPolicy n (Function.update θ iN s) initVal)) (θ iN) = 0) ↔
      (if cLeft = 0 then
        Real.exp (-lam * discountG σ (θ iN)) = kappaSeq σ lam κ n θ initVal iN
      else
        1 = θ iN + ((kappaSeq σ lam κ n θ initVal ⟨n - 1, by omega⟩)⁻¹ *
          Real.exp (-lam * discountG σ (θ ⟨n - 1, by omega⟩)) - 1) /
          (lam * discountH σ (θ iN))) := by
  intro iN cLeft
  have hpw := theorem3_piecewiseKappa_final_switch_iff hβ hσ hlam hn (fun _ : Fin (n + 1) ↦ κ)
    (fun _ ↦ hκ) hθ h0 h1 hinit
  have hd_eq : deriv (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam
      (alternatingPolicy n (Function.update θ iN s) initVal)) (θ iN) =
      deriv (fun s ↦ objective2 (fun _ ↦ β)
        (piecewiseKappa n (Function.update θ iN s) (fun _ ↦ κ)) σ lam
        (alternatingPolicy n (Function.update θ iN s) initVal)) (θ iN) := by
    have hhd1 := (hasDerivAt_objective2_alternatingPolicy_update (β := β) (κ := κ) (σ := σ)
      (lam := lam) hθ h0 h1 hinit (i := iN) (by dsimp [iN]; omega)
      (by dsimp [iN]; omega)).deriv
    have hhd2 := (hasDerivAt_objective2_alternatingPolicy_piecewiseKappa (β := β) (σ := σ)
      (lam := lam) (fun _ : Fin (n + 1) ↦ κ) hθ h0 h1 hinit (i := iN) (by dsimp [iN]; omega)
      (by dsimp [iN]; omega)).deriv
    rw [hhd1, hhd2, downstreamCandidWeight_last_switch, downstreamCandidWeightPW_last_switch,
      kappaSeq_def]
    split_ifs <;> ring
  rw [hd_eq]
  simpa only [kappaSeq_def] using hpw

/-- Truncated two-interval objective $I_i(\theta)$ from Appendix B (`lines 2178–2180`). -/
def localPairObjective (β κ σ lam θprev θnext γprev : ℝ) (leftCandid : Bool) (s : ℝ) : ℝ :=
  if leftCandid then β * ((∫ t in θprev..s, sparingState σ lam t) - κ * γprev * (s - θprev))
  else β * ((∫ t in s..θnext, sparingState σ lam t) -
    κ * (γprev * Real.exp (lam * (discountG σ θprev - discountG σ s))) * (θnext - s))

/-- Definitional unfolding of `localPairObjective`. -/
theorem localPairObjective_def (β κ σ lam θprev θnext γprev : ℝ) (leftCandid : Bool) (s : ℝ) :
    localPairObjective β κ σ lam θprev θnext γprev leftCandid s =
      if leftCandid then β * ((∫ t in θprev..s, sparingState σ lam t) - κ * γprev * (s - θprev))
      else β * ((∫ t in s..θnext, sparingState σ lam t) -
        κ * (γprev * Real.exp (lam * (discountG σ θprev - discountG σ s))) * (θnext - s)) := by
  rfl

/-- **Theorem 3a / 3b local-pair stationarity** (`lines 2175–2259`): stationarity
$\partial I_i / \partial s = 0$ of the truncated local two-interval objective reproduces the
paper's exact Theorem 3a/3b switching recurrences for both $\pi = 0 \to 1$ (`leftCandid = true`)
and $\pi = 1 \to 0$ (`leftCandid = false`). -/
theorem theorem3_local_stationarity {β κ σ lam θprev θcur θnext γprev : ℝ}
    (hβ : 0 < β) (hκ : 0 < κ) (hσ : 0 < σ) (hlam : 0 < lam) (hγ : 0 < γprev) (hcur1 : θcur < 1) :
    (deriv (localPairObjective β κ σ lam θprev θnext γprev true) θcur = 0 ↔
      Real.exp (-lam * discountG σ θcur) = κ * γprev) ∧
    (deriv (localPairObjective β κ σ lam θprev θnext γprev false) θcur = 0 ↔
      θnext = θcur + ((κ * γprev)⁻¹ * Real.exp (-lam * discountG σ θprev) - 1) /
        (lam * discountH σ θcur)) := by
  have hcont_sp : Continuous (sparingState σ lam) := by
    rw [show sparingState σ lam = fun t ↦ Real.exp (-lam * discountG σ t) from
      funext (sparingState_def σ lam)]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_discountG σ))
  have hd_true : HasDerivAt (localPairObjective β κ σ lam θprev θnext γprev true)
      (β * (sparingState σ lam θcur - κ * γprev)) θcur := by
    rw [show localPairObjective β κ σ lam θprev θnext γprev true =
        fun s ↦ β * ((∫ t in θprev..s, sparingState σ lam t) - κ * γprev * (s - θprev)) from
      funext fun s ↦ by rw [localPairObjective_def]; simp]
    have hint_d := intervalIntegral.integral_hasDerivAt_right
      (hcont_sp.intervalIntegrable θprev θcur)
      (hcont_sp.stronglyMeasurableAtFilter volume (𝓝 θcur)) hcont_sp.continuousAt
    have hlin : HasDerivAt (fun s ↦ κ * γprev * (s - θprev)) (κ * γprev) θcur := by
      simpa using ((hasDerivAt_id θcur).sub_const θprev).const_mul (κ * γprev)
    exact (hint_d.fun_sub hlin).const_mul β
  have hd_false : HasDerivAt (localPairObjective β κ σ lam θprev θnext γprev false)
      (β * (-sparingState σ lam θcur +
        κ * γprev * Real.exp (lam * (discountG σ θprev - discountG σ θcur)) *
          (1 + lam * discountH σ θcur * (θnext - θcur)))) θcur := by
    rw [show localPairObjective β κ σ lam θprev θnext γprev false =
        fun s ↦ β * ((∫ t in s..θnext, sparingState σ lam t) -
          κ * (γprev * Real.exp (lam * (discountG σ θprev - discountG σ s))) * (θnext - s)) from
      funext fun s ↦ by rw [localPairObjective_def]; simp]
    have hint_d : HasDerivAt (fun s ↦ ∫ t in s..θnext, sparingState σ lam t)
        (-sparingState σ lam θcur) θcur := by
      rw [show (fun s ↦ ∫ t in s..θnext, sparingState σ lam t) =
          fun s ↦ -(∫ t in θnext..s, sparingState σ lam t) from
        funext fun s ↦ intervalIntegral.integral_symm _ _]
      exact (intervalIntegral.integral_hasDerivAt_right (hcont_sp.intervalIntegrable θnext θcur)
        (hcont_sp.stronglyMeasurableAtFilter volume (𝓝 θcur)) hcont_sp.continuousAt).neg
    have hdg : HasDerivAt (fun s ↦ lam * (discountG σ θprev - discountG σ s))
        (-lam * discountH σ θcur) θcur := by
      simpa using ((hasDerivAt_discountG σ θcur).const_sub (discountG σ θprev)).const_mul lam
    have hlin : HasDerivAt (fun s ↦ θnext - s) (-1) θcur := by
      simpa using (hasDerivAt_const θcur θnext).fun_sub (hasDerivAt_id θcur)
    have hprod := (((hdg.exp.const_mul γprev).const_mul κ).fun_mul hlin).congr_deriv
      (g' := -(κ * γprev * Real.exp (lam * (discountG σ θprev - discountG σ θcur)) *
        (1 + lam * discountH σ θcur * (θnext - θcur)))) (by ring)
    exact ((hint_d.fun_sub hprod).const_mul β).congr_deriv (by ring)
  rw [hd_true.deriv, hd_false.deriv]
  refine ⟨by rw [mul_eq_zero, or_iff_right hβ.ne', sub_eq_zero, sparingState_def], ?_⟩
  rw [mul_eq_zero, or_iff_right hβ.ne', sparingState_def,
    show Real.exp (lam * (discountG σ θprev - discountG σ θcur)) =
      Real.exp (-lam * discountG σ θcur) * (Real.exp (-lam * discountG σ θprev))⁻¹ by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring,
    show (1 + lam * discountH σ θcur * (θnext - θcur)) =
      (1 + (lam * discountH σ θcur) * (θnext - θcur)) by ring]
  exact stationarity_sparing_iff (mul_pos hκ hγ) (Real.exp_pos _).ne' (Real.exp_pos _).ne'
    (mul_pos hlam (discountH_pos hσ hcur1)).ne'

/-- **Corollary 5 (local-pair collapse)** (`lines 535–550, 2283–2355`):
if the Theorem 3a/3b local-pair stationarity conditions hold at two consecutive switches
$(\theta_{i-1}, \theta_i)$ with $\pi = 0 \to 1 \to 0$, then $\theta_{i+1} = \theta_i$ and
$g(\theta_{i+1}) = g(\theta_i)$. -/
theorem corollary5_local_collapse {κ σ lam θprev θcur θnext γprev : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γprev)
    (hprev_stat : Real.exp (-lam * discountG σ θprev) = κ * γprev)
    (hcur_stat : θnext = θcur + ((κ * γprev)⁻¹ * Real.exp (-lam * discountG σ θprev) - 1) /
      (lam * discountH σ θcur)) :
    θnext = θcur ∧ discountG σ θnext = discountG σ θcur := by
  have hθ : θnext = θcur := by
    rw [hcur_stat, hprev_stat, inv_mul_cancel₀ (mul_pos hκ hγ).ne', sub_self, zero_div, add_zero]
  exact ⟨hθ, congrArg (discountG σ) hθ⟩

/-! ### Proposition B (`equil`) -/

/-- **Proposition B (`equil`)** (`lines 1621–1629, 2676–2763`):
for constant parameters $\alpha < \beta$, $0 < \beta$, $\sigma > 0$, $\lambda > 0$ and any
admissible control $\pi$ with $\pi = 1$ on $(\theta_{\text{prev}}, \theta_{\text{cur}})$ and
$\pi = 0$ on $(\theta_{\text{cur}}, \theta_{\text{next}})$, if $\gamma = \gamma^*$ at both
$\theta_{\text{prev}}$ and $\theta_{\text{cur}}$, then
$h(\theta_{\text{prev}}) e^{\lambda g(\theta_{\text{prev}})} =
h(\theta_{\text{cur}}) e^{\lambda g(\theta_{\text{cur}})}$. -/
theorem propositionB_equil {α β σ lam θ_prev θ_cur θ_next : ℝ} {pi : ℝ → ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hαβ : α < β) (hβ : 0 < β)
    (hpi : IsAdmissibleControl pi)
    (h0 : 0 ≤ θ_prev) (h1 : θ_prev < θ_cur) (h2 : θ_cur < θ_next) (h3 : θ_next ≤ 1)
    (hpi_sp : ∀ t ∈ Ioo θ_prev θ_cur, pi t = 1)
    (hpi_ca : ∀ t ∈ Ioo θ_cur θ_next, pi t = 0)
    (hcross_prev : controlState σ lam pi θ_prev =
      switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ_prev)
    (hcross_cur : controlState σ lam pi θ_cur =
      switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ_cur) :
    discountH σ θ_prev * Real.exp (lam * discountG σ θ_prev) =
      discountH σ θ_cur * Real.exp (lam * discountG σ θ_cur) := by
  obtain ⟨hpi_rng, hpi_int, -⟩ := (isAdmissibleControl_iff).1 hpi
  have hp01 : θ_prev ∈ Icc (0 : ℝ) 1 := ⟨h0, (h1.trans h2).le.trans h3⟩
  have hc01 : θ_cur ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h1.le, h2.le.trans h3⟩
  have hden_p := (switchingCurve_pos hσ.le hlam.le (fun s hs ↦ (hpi_rng s hs).2)
    (fun _ _ ↦ hαβ) (fun _ _ ↦ hβ) hp01).1
  have hden_c := (switchingCurve_pos hσ.le hlam.le (fun s hs ↦ (hpi_rng s hs).2)
    (fun _ _ ↦ hαβ) (fun _ _ ↦ hβ) hc01).1
  have hdiv : controlState σ lam pi θ_cur / controlState σ lam pi θ_prev =
      Real.exp (-lam * (discountG σ θ_cur - discountG σ θ_prev)) := by
    rw [controlState_div_controlState σ lam hpi_int hp01 hc01]; congr 2
    have hcongr : ∫ u in θ_prev..θ_cur, pi u * discountH σ u =
        ∫ u in θ_prev..θ_cur, discountH σ u := by
      rw [intervalIntegral.integral_of_le h1.le, intervalIntegral.integral_of_le h1.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [hpi_sp u hu, one_mul]
    rw [hcongr, discountG_def, discountG_def,
      intervalIntegral.integral_interval_sub_left
        ((continuous_discountH σ).intervalIntegrable 0 θ_cur)
        ((continuous_discountH σ).intervalIntegrable 0 θ_prev)]
  have hγ_eq : controlState σ lam pi θ_cur * Real.exp (lam * discountG σ θ_cur) =
      controlState σ lam pi θ_prev * Real.exp (lam * discountG σ θ_prev) := by
    rw [(div_eq_iff (controlState_pos σ lam pi θ_prev).ne').1 hdiv,
      mul_comm _ (controlState σ lam pi θ_prev), mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsc : ∀ {t : ℝ} (hd : 0 < (1 - α / β) - lam * discountH σ t *
      costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t / β),
      controlState σ lam pi t = switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t →
      controlState σ lam pi t * Real.exp (lam * discountG σ t) *
        ((1 - α / β) - lam * discountH σ t * costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t / β) =
        1 := fun {t} hd hcr ↦ by
    rw [switchingCurve_def, sparingState_def] at hcr
    calc controlState σ lam pi t * Real.exp (lam * discountG σ t) *
            ((1 - α / β) - lam * discountH σ t * costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t / β)
        = (controlState σ lam pi t *
            ((1 - α / β) - lam * discountH σ t * costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t / β)) *
            Real.exp (lam * discountG σ t) := by ring
      _ = Real.exp (-lam * discountG σ t) * Real.exp (lam * discountG σ t) := by
            rw [(eq_div_iff hd.ne').1 hcr]
      _ = 1 := by rw [← Real.exp_add]; simp
  have hden_eq : (1 - α / β) - lam * discountH σ θ_prev *
        costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ_prev / β =
      (1 - α / β) - lam * discountH σ θ_cur *
        costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ_cur / β := by
    have hsc_c := hsc hden_c hcross_cur; rw [hγ_eq] at hsc_c
    exact mul_left_cancel₀ (mul_pos (controlState_pos σ lam pi θ_prev) (Real.exp_pos _)).ne'
      ((hsc hden_p hcross_prev).trans hsc_c.symm)
  have hμ_prod : discountH σ θ_prev * costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ_prev =
      discountH σ θ_cur * costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ_cur := by
    have h2' := (div_left_inj₀ hβ.ne').1 (by linarith : lam * discountH σ θ_prev *
      costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ_prev / β =
      lam * discountH σ θ_cur * costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ_cur / β)
    exact mul_left_cancel₀ hlam.ne' (by linarith)
  have hμ_sp := proposition2_sparing_eq (α := fun _ ↦ α) (β := fun _ ↦ β) (σ := σ) (lam := lam)
    continuousOn_const continuousOn_const hpi_int h0 (h2.le.trans h3) hpi_sp (left_mem_Icc.2 h1.le)
  have hμ_cur_neg : costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ_cur < 0 := by
    have hca := proposition2_candid_const_eq (α := α) (β := β) (σ := σ) (lam := lam)
      hpi_int (h0.trans h1.le) h3 hpi_ca (left_mem_Icc.2 h2.le)
    have hμn := proposition3_costate_nonpos (α := fun _ ↦ α) (β := fun _ ↦ β) (σ := σ) (lam := lam)
      (fun _ _ ↦ hαβ.le) (fun s hs ↦ (hpi_rng s hs).2) ⟨h0.trans (h1.trans h2).le, h3⟩
    nlinarith [sub_pos.2 hαβ, sub_pos.2 h2]
  rw [hμ_sp] at hμ_prod
  have hcancel : discountH σ θ_prev * Real.exp (-lam * (discountG σ θ_cur - discountG σ θ_prev)) =
      discountH σ θ_cur := mul_left_cancel₀ hμ_cur_neg.ne (by linarith)
  calc discountH σ θ_prev * Real.exp (lam * discountG σ θ_prev)
      = (discountH σ θ_prev * Real.exp (-lam * (discountG σ θ_cur - discountG σ θ_prev))) *
          Real.exp (lam * discountG σ θ_cur) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = discountH σ θ_cur * Real.exp (lam * discountG σ θ_cur) := by rw [hcancel]

end Papers.arxiv_2210_11315
