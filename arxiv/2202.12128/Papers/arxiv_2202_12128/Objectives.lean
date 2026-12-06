module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiona Sloothaak, Alp Akçay, Matthieu van
   der Heijden, Geert-Jan van Houtum, "After-sales services during an asset's lifetime:
   collaborative planning of system upgrades", arXiv:2202.12128 (v2),
   https://arxiv.org/abs/2202.12128. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12128.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Collaborative Planning of System Upgrades: Cost Objectives and Existence

This module defines the off-overhaul counter, base-case and general total cost objectives, closed-
form structured cost functionals, optimality predicates, the finite upper bound on optimal upgrade
counts, global existence of optimal policies, strict positivity of optimal cycles, and the high-
upgrade-cost optimality regime under standard Lean axioms.

## Main declarations

* `offOverhaulCount`, `baseCost`, `totalCost`, `equidistantBaseCost`, `sShapedTailCost`,
  `penalizedBaseCost`, `minBaseCost`, `minTotalCost`, `IsOptimalBase`, `IsOptimalTotal`: cost
  functionals and optimality predicates.
* `upperBoundUpgrades`, `minTotalCost_lt_totalCost_of_gt_upperBound`,
  `minBaseCost_lt_baseCost_of_gt_upperBound`: upper bound `N̄ = (C(H) + v(0)) / (c₀ - v(0))` on the
  number of upgrades in any optimal policy.
* `exists_isOptimalBase`, `exists_isOptimalTotal`, `cycle_pos_of_isOptimalBase`,
  `cycle_pos_of_isOptimalTotal`: global existence of optimal policies and strict positivity of
  optimal cycle lengths.
* `isOptimalTotal_noUpgrade_of_ge`, `minTotalCost_lt_of_pos_upgrades_of_gt`,
  `cor36Counterexample_isOptimalTotal_equidistant_one`: optimality of never upgrading under high
  upgrade costs, strict suboptimality of positive upgrade counts under strict inequality, and a
  smooth boundary example at equality where upgrading once is simultaneously optimal.

## Source correspondence

* Section 3, eqs. 3.3–3.5, Section 4.1 eq. 4.5, Section 5.1 eq. 5.1, Section 5.3 eq. 5.2, and
  Appendix A (`arXiv:2202.12128v2`): `offOverhaulCount`, `baseCost`, `totalCost`,
  `equidistantBaseCost`, `sShapedTailCost`, `penalizedBaseCost`, `minBaseCost`, `minTotalCost`,
  `IsOptimalBase`, `IsOptimalTotal`.
* Section 3, Lemma 3.5 and Appendix C proof: `upperBoundUpgrades`,
  `minTotalCost_lt_totalCost_of_gt_upperBound`, `minBaseCost_lt_baseCost_of_gt_upperBound`,
  `exists_isOptimalBase`, `exists_isOptimalTotal`, `cycle_pos_of_isOptimalBase`,
  `cycle_pos_of_isOptimalTotal`.
* Section 3, Corollary 3.6 (`arXiv:2202.12128v2`, `UpgradePolicy.tex:319–321`):
  `isOptimalTotal_noUpgrade_of_ge`, `minTotalCost_lt_of_pos_upgrades_of_gt`,
  `cor36Counterexample_isOptimalTotal_equidistant_one`, and `cor36Counterexample_not_neverUpgrade`
  (see `README.md` for formalization notes).
-/

public section

namespace Papers.arxiv_2202_12128

/-! ### Cost Objectives, Optimality Predicates, and Evaluation API -/

/-- Number `S^Π` of upgrades under `pi` not coinciding with any overhaul moment of `sched`. -/
noncomputable def offOverhaulCount {H : ℝ} (sched : OverhaulSchedule H) (pi : UpgradePolicy H) :
    ℕ := by
  classical
  exact (Finset.univ.filter fun n : Fin pi.N ↦
    ∀ j : Fin sched.m, pi.upgradeTime n ≠ sched.overhaulMoment j).card

theorem offOverhaulCount_def [DecidableEq ℝ] {H : ℝ} (sched : OverhaulSchedule H)
    (pi : UpgradePolicy H) :
    offOverhaulCount sched pi =
      (Finset.univ.filter fun n : Fin pi.N ↦
        ∀ j : Fin sched.m, pi.upgradeTime n ≠ sched.overhaulMoment j).card := by
  unfold offOverhaulCount
  show _ = (Finset.univ.filter fun n : Fin pi.N ↦
    ∀ j : Fin sched.m, pi.upgradeTime n ≠ sched.overhaulMoment j).card
  convert rfl

@[simp]
theorem offOverhaulCount_noUpgrade {H : ℝ} (sched : OverhaulSchedule H) (hH : 0 ≤ H) :
    offOverhaulCount sched (UpgradePolicy.noUpgrade hH) = 0 := by
  classical
  rw [offOverhaulCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n; exact Fin.elim0 n

/-- The number of off-overhaul upgrades never exceeds the total number of upgrades `pi.N`. -/
theorem offOverhaulCount_le_N {H : ℝ} (sched : OverhaulSchedule H) (pi : UpgradePolicy H) :
    offOverhaulCount sched pi ≤ pi.N := by
  classical
  rw [offOverhaulCount_def sched pi]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- `offOverhaulCount sched pi = pi.N` iff no upgrade moment equals an overhaul moment. -/
theorem offOverhaulCount_eq_N_iff {H : ℝ} (sched : OverhaulSchedule H) (pi : UpgradePolicy H) :
    offOverhaulCount sched pi = pi.N ↔
      ∀ (n : Fin pi.N) (j : Fin sched.m), pi.upgradeTime n ≠ sched.overhaulMoment j := by
  classical
  rw [offOverhaulCount_def]
  constructor
  · intro h n j
    have hfull : Finset.univ.filter
        (fun m : Fin pi.N ↦ ∀ k : Fin sched.m, pi.upgradeTime m ≠ sched.overhaulMoment k) =
        Finset.univ := Finset.eq_univ_of_card _ (by simpa using h)
    have hmem : n ∈ Finset.univ.filter
        (fun m : Fin pi.N ↦ ∀ k : Fin sched.m, pi.upgradeTime m ≠ sched.overhaulMoment k) := by
      rw [hfull]; exact Finset.mem_univ n
    exact (Finset.mem_filter.mp hmem).2 j
  · intro h
    have hfull : Finset.univ.filter
        (fun m : Fin pi.N ↦ ∀ k : Fin sched.m, pi.upgradeTime m ≠ sched.overhaulMoment k) =
        Finset.univ := by ext n; simp [h n]
    rw [hfull, Finset.card_univ, Fintype.card_fin]

/-- `offOverhaulCount sched pi = 0` iff every upgrade moment coincides with an overhaul moment. -/
theorem offOverhaulCount_eq_zero_iff {H : ℝ} (sched : OverhaulSchedule H) (pi : UpgradePolicy H) :
    offOverhaulCount sched pi = 0 ↔
      ∀ n : Fin pi.N, ∃ j : Fin sched.m, pi.upgradeTime n = sched.overhaulMoment j := by
  classical
  rw [offOverhaulCount_def sched pi, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Deleting a zero-length cycle never increases `offOverhaulCount`. -/
theorem offOverhaulCount_eraseCycle_le {H : ℝ} (sched : OverhaulSchedule H) (pi : UpgradePolicy H)
    {N' : ℕ} (hN : pi.N = N' + 1) (i₀ : Fin (N' + 2))
    (hi₀ : pi.T (Fin.cast (by omega) i₀) = 0) :
    offOverhaulCount sched (pi.eraseCycle hN i₀ hi₀) ≤ offOverhaulCount sched pi := by
  classical
  rw [offOverhaulCount_def, offOverhaulCount_def]
  let emb : Fin (pi.eraseCycle hN i₀ hi₀).N → Fin pi.N :=
    fun m ↦ ⟨if m.1 < i₀.1 then m.1 else m.1 + 1, by
      have hm : m.1 < N' := m.2
      rw [hN]; split_ifs <;> omega⟩
  have hemb_inj : Function.Injective emb := by
    intro m₁ m₂ h; rw [Fin.ext_iff] at h ⊢; dsimp [emb] at h; split_ifs at h <;> omega
  refine Finset.card_le_card_of_injOn emb (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ hemb_inj h)
  rw [Finset.mem_coe, Finset.mem_filter] at hm ⊢
  refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
  have heq := UpgradePolicy.eraseCycle_upgradeTime_eq pi hN i₀ hi₀ m
  change pi.upgradeTime (emb m) ≠ sched.overhaulMoment j
  have hemb_eq : emb m = ⟨if m.1 < i₀.1 then m.1 else m.1 + 1, by
      have hm' : m.1 < N' := m.2
      rw [hN]; split_ifs <;> omega⟩ := rfl
  rw [hemb_eq, ← heq]
  exact hm.2 j

/-- Base-case total cost `𝒞^Π(H) = N c₀ + ∑ᵢ C(Tᵢ)` (when `c_d = 0`). -/
@[expose] noncomputable def baseCost {H : ℝ} (C : ℝ → ℝ) (c₀ : ℝ) (pi : UpgradePolicy H) : ℝ :=
  (pi.N : ℝ) * c₀ + ∑ i : Fin (pi.N + 1), C (pi.T i)

theorem baseCost_def {H : ℝ} (C : ℝ → ℝ) (c₀ : ℝ) (pi : UpgradePolicy H) :
    baseCost C c₀ pi = (pi.N : ℝ) * c₀ + ∑ i : Fin (pi.N + 1), C (pi.T i) := rfl

/-- General total cost `𝒦^Π(H) = S^Π c_d + N c₀ + ∑ᵢ C(Tᵢ)` over lifetime `H`. -/
@[expose] noncomputable def totalCost {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ c_d : ℝ)
    (pi : UpgradePolicy H) : ℝ :=
  (offOverhaulCount sched pi : ℝ) * c_d + baseCost C c₀ pi

theorem totalCost_def {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ c_d : ℝ)
    (pi : UpgradePolicy H) :
    totalCost C sched c₀ c_d pi = (offOverhaulCount sched pi : ℝ) * c_d + baseCost C c₀ pi := rfl

/-- Closed-form base cost `𝒞^N(H) = N c₀ + (N + 1) C(H / (N + 1))` of `N` equidistant upgrades. -/
@[expose] noncomputable def equidistantBaseCost (C : ℝ → ℝ) (c₀ H : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * c₀ + ((N : ℝ) + 1) * C (H / ((N : ℝ) + 1))

theorem equidistantBaseCost_def (C : ℝ → ℝ) (c₀ H : ℝ) (N : ℕ) :
    equidistantBaseCost C c₀ H N = (N : ℝ) * c₀ + ((N : ℝ) + 1) * C (H / ((N : ℝ) + 1)) := rfl

/-- Closed-form base cost `𝒞̃^N(H, t) = N c₀ + N C((H - t) / N) + C(t)`. -/
@[expose] noncomputable def sShapedTailCost (C : ℝ → ℝ) (c₀ H : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (N : ℝ) * c₀ + (N : ℝ) * C ((H - t) / (N : ℝ)) + C t

theorem sShapedTailCost_def (C : ℝ → ℝ) (c₀ H : ℝ) (N : ℕ) (t : ℝ) :
    sShapedTailCost C c₀ H N t = (N : ℝ) * c₀ + (N : ℝ) * C ((H - t) / (N : ℝ)) + C t := rfl

/-- Penalized base cost `Ĉ^Π(T) = N (c₀ + c_d) + ∑ᵢ C(Tᵢ)`. -/
@[expose] noncomputable def penalizedBaseCost {T : ℝ} (C : ℝ → ℝ) (c₀ c_d : ℝ)
    (pi : UpgradePolicy T) : ℝ :=
  baseCost C (c₀ + c_d) pi

theorem penalizedBaseCost_def {T : ℝ} (C : ℝ → ℝ) (c₀ c_d : ℝ) (pi : UpgradePolicy T) :
    penalizedBaseCost C c₀ c_d pi = baseCost C (c₀ + c_d) pi := rfl

@[simp]
theorem baseCost_noUpgrade {H : ℝ} (C : ℝ → ℝ) (c₀ : ℝ) (hH : 0 ≤ H) :
    baseCost C c₀ (UpgradePolicy.noUpgrade hH) = C H := by
  rw [baseCost_def]
  have hN0 : (UpgradePolicy.noUpgrade hH).N = 0 := UpgradePolicy.noUpgrade_N hH
  have hsum : ∑ i : Fin ((UpgradePolicy.noUpgrade hH).N + 1),
      C ((UpgradePolicy.noUpgrade hH).T i) = C H := by
    rw [Finset.sum_eq_single ⟨0, by simp⟩]
    · exact congrArg C (UpgradePolicy.noUpgrade_T hH ⟨0, by simp⟩)
    · intro b _ hb
      exfalso; apply hb; ext; have := b.2; simp at this; omega
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsum, hN0, Nat.cast_zero, zero_mul, zero_add]

@[simp]
theorem totalCost_noUpgrade {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ c_d : ℝ)
    (hH : 0 ≤ H) :
    totalCost C sched c₀ c_d (UpgradePolicy.noUpgrade hH) = C H := by
  simp [totalCost]

@[simp]
theorem totalCost_zero_penalty {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ : ℝ)
    (pi : UpgradePolicy H) :
    totalCost C sched c₀ 0 pi = baseCost C c₀ pi := by
  rw [totalCost_def C sched c₀ 0 pi, mul_zero, zero_add]

@[simp]
theorem equidistantBaseCost_zero (C : ℝ → ℝ) (c₀ H : ℝ) :
    equidistantBaseCost C c₀ H 0 = C H := by simp [equidistantBaseCost]

@[simp]
theorem baseCost_equidistant {H : ℝ} (C : ℝ → ℝ) (c₀ : ℝ) (hH : 0 ≤ H) (N : ℕ) :
    baseCost C c₀ (UpgradePolicy.equidistant hH N) = equidistantBaseCost C c₀ H N := by
  rw [baseCost_def, equidistantBaseCost_def]
  have hsum : ∑ i : Fin ((UpgradePolicy.equidistant hH N).N + 1),
      C ((UpgradePolicy.equidistant hH N).T i) = ((N : ℝ) + 1) * C (H / ((N : ℝ) + 1)) := by
    have hconst : ∀ i : Fin ((UpgradePolicy.equidistant hH N).N + 1),
        C ((UpgradePolicy.equidistant hH N).T i) = C (H / ((N : ℝ) + 1)) := fun i ↦ by
      rw [UpgradePolicy.equidistant_T]
    rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, UpgradePolicy.equidistant_N, Nat.cast_add, Nat.cast_one]
  rw [hsum, UpgradePolicy.equidistant_N]

@[simp]
theorem baseCost_sShapedTail {H : ℝ} (C : ℝ → ℝ) (c₀ : ℝ) (N : ℕ) (hN : 1 ≤ N) (t : ℝ)
    (ht0 : 0 ≤ t) (htH : t ≤ H) :
    baseCost C c₀ (UpgradePolicy.sShapedTail N hN t ht0 htH) = sShapedTailCost C c₀ H N t := by
  rw [baseCost_def, sShapedTailCost_def]
  have hbij : ∑ i : Fin ((UpgradePolicy.sShapedTail N hN t ht0 htH).N + 1),
      C ((UpgradePolicy.sShapedTail N hN t ht0 htH).T i) =
      ∑ i : Fin (N + 1), C (if i.1 < N then (H - t) / (N : ℝ) else t) := by
    refine Finset.sum_bij (fun i _ ↦ (⟨i.1, by simp at i ⊢; omega⟩ : Fin (N + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ by rw [Fin.ext_iff] at h ⊢; exact h)
      (fun b _ ↦ ⟨⟨b.1, by simp; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ congrArg C (UpgradePolicy.sShapedTail_T N hN t ht0 htH i))
  rw [hbij, Fin.sum_univ_castSucc]
  have hinit : ∀ j : Fin N,
      C (if (j.castSucc).1 < N then (H - t) / (N : ℝ) else t) = C ((H - t) / (N : ℝ)) :=
    fun j ↦ by simp [j.2]
  have hsum_init : ∑ j : Fin N, C (if (j.castSucc).1 < N then (H - t) / (N : ℝ) else t) =
      (N : ℝ) * C ((H - t) / (N : ℝ)) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hinit j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hlast : C (if (Fin.last N).1 < N then (H - t) / (N : ℝ) else t) = C t := by simp
  rw [hsum_init, hlast, UpgradePolicy.sShapedTail_N, add_assoc]

@[simp]
theorem baseCost_castHorizon {H₁ H₂ : ℝ} (C : ℝ → ℝ) (c₀ : ℝ) (h : H₁ = H₂)
    (pi : UpgradePolicy H₁) :
    baseCost C c₀ (pi.castHorizon h) = baseCost C c₀ pi := rfl

@[simp]
theorem baseCost_permute {H : ℝ} (C : ℝ → ℝ) (c₀ : ℝ) (pi : UpgradePolicy H)
    (σ : Equiv.Perm (Fin (pi.N + 1))) :
    baseCost C c₀ (pi.permute σ) = baseCost C c₀ pi := by
  rw [baseCost_def, baseCost_def]
  have hsum : ∑ i : Fin ((pi.permute σ).N + 1), C ((pi.permute σ).T i) =
      ∑ i : Fin (pi.N + 1), C (pi.T i) := by
    change ∑ i : Fin (pi.N + 1), C ((pi.permute σ).T i) = _
    have h1 : ∑ i : Fin (pi.N + 1), C ((pi.permute σ).T i) =
        ∑ i : Fin (pi.N + 1), C (pi.T (σ i)) :=
      Finset.sum_congr rfl fun i _ ↦ congrArg C (UpgradePolicy.permute_T pi σ i)
    rw [h1]
    exact Equiv.sum_comp σ (fun i ↦ C (pi.T i))
  rw [hsum, UpgradePolicy.permute_N]

@[simp]
theorem baseCost_concat {H₁ H₂ : ℝ} (C : ℝ → ℝ) (c₀ : ℝ) (pi₁ : UpgradePolicy H₁)
    (pi₂ : UpgradePolicy H₂) :
    baseCost C c₀ (pi₁.concat pi₂) = baseCost C c₀ pi₁ + c₀ + baseCost C c₀ pi₂ := by
  rw [baseCost_def, baseCost_def, baseCost_def]
  have hbij : ∑ i : Fin ((pi₁.concat pi₂).N + 1), C ((pi₁.concat pi₂).T i) =
      ∑ k : Fin ((pi₁.N + 1) + (pi₂.N + 1)), C (Fin.append pi₁.T pi₂.T k) :=
    Fintype.sum_equiv (Fin.castOrderIso (Nat.add_assoc (pi₁.N + 1) pi₂.N 1)).toEquiv _ _
      fun _ ↦ rfl
  rw [hbij, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, UpgradePolicy.concat_N, Nat.cast_add, Nat.cast_one]
  ring

/-- When every upgrade of `pi` is off-overhaul, `totalCost` equals `penalizedBaseCost`. -/
theorem totalCost_eq_penalizedBaseCost_of_eq_N {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ c_d : ℝ) {pi : UpgradePolicy H} (h : offOverhaulCount sched pi = pi.N) :
    totalCost C sched c₀ c_d pi = penalizedBaseCost C c₀ c_d pi := by
  rw [totalCost_def C sched c₀ c_d pi, penalizedBaseCost_def, baseCost_def, baseCost_def, h]; ring

/-- Deleting a zero-length cycle reduces `baseCost` by `c₀ + C(0)`. -/
theorem baseCost_eraseCycle {H : ℝ} (C : ℝ → ℝ) (c₀ : ℝ) (pi : UpgradePolicy H) {N' : ℕ}
    (hN : pi.N = N' + 1) (i₀ : Fin (N' + 2)) (hi₀ : pi.T (Fin.cast (by omega) i₀) = 0) :
    baseCost C c₀ (pi.eraseCycle hN i₀ hi₀) = baseCost C c₀ pi - (c₀ + C 0) := by
  rw [baseCost_def, baseCost_def]
  have hsum1 : ∑ i : Fin ((pi.eraseCycle hN i₀ hi₀).N + 1),
      C ((pi.eraseCycle hN i₀ hi₀).T i) =
      ∑ j : Fin (N' + 1), C (pi.T (Fin.cast (by omega) (i₀.succAbove j))) := by
    change ∑ i : Fin (N' + 1), C ((pi.eraseCycle hN i₀ hi₀).T i) = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg C (UpgradePolicy.eraseCycle_T pi hN i₀ hi₀ j)
  have hsum2 : ∑ k : Fin (pi.N + 1), C (pi.T k) =
      C 0 + ∑ j : Fin (N' + 1), C (pi.T (Fin.cast (by omega) (i₀.succAbove j))) := by
    have hbij : ∑ k : Fin (pi.N + 1), C (pi.T k) =
        ∑ k : Fin (N' + 2), C (pi.T (Fin.cast (by omega) k)) :=
      (Fintype.sum_equiv (Fin.castOrderIso (by omega : N' + 2 = pi.N + 1)).toEquiv _ _
        fun _ ↦ rfl).symm
    rw [hbij, Fin.sum_univ_succAbove _ i₀, hi₀]
  have hN1 : ((pi.eraseCycle hN i₀ hi₀).N : ℝ) = (N' : ℝ) := by
    rw [UpgradePolicy.eraseCycle_N]
  have hN2 : (pi.N : ℝ) = (N' : ℝ) + 1 := by exact_mod_cast hN
  rw [hsum1, hsum2, hN1, hN2]
  ring

/-- Minimal base-case total cost `𝒞*(H) = inf_Π 𝒞^Π(H)`. -/
@[expose] noncomputable def minBaseCost (H : ℝ) (C : ℝ → ℝ) (c₀ : ℝ) : ℝ :=
  sInf (Set.range (baseCost (H := H) C c₀))

theorem minBaseCost_def (H : ℝ) (C : ℝ → ℝ) (c₀ : ℝ) :
    minBaseCost H C c₀ = sInf (Set.range (baseCost (H := H) C c₀)) := rfl

/-- Minimal general total cost `𝒦*(H) = inf_Π 𝒦^Π(H)`. -/
@[expose] noncomputable def minTotalCost {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ c_d : ℝ) : ℝ := sInf (Set.range (totalCost C sched c₀ c_d))

theorem minTotalCost_def {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ c_d : ℝ) :
    minTotalCost C sched c₀ c_d = sInf (Set.range (totalCost C sched c₀ c_d)) := rfl

/-- Policy `pi` is optimal in the base case (`c_d = 0`). -/
@[expose] def IsOptimalBase {H : ℝ} (C : ℝ → ℝ) (c₀ : ℝ) (pi : UpgradePolicy H) : Prop :=
  ∀ pi' : UpgradePolicy H, baseCost C c₀ pi ≤ baseCost C c₀ pi'

@[simp]
theorem isOptimalBase_iff {H : ℝ} {C : ℝ → ℝ} {c₀ : ℝ} {pi : UpgradePolicy H} :
    IsOptimalBase C c₀ pi ↔ ∀ pi' : UpgradePolicy H, baseCost C c₀ pi ≤ baseCost C c₀ pi' :=
  Iff.rfl

/-- Policy `pi` is optimal for the general total cost objective over `sched`. -/
@[expose] def IsOptimalTotal {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ c_d : ℝ)
    (pi : UpgradePolicy H) : Prop :=
  ∀ pi' : UpgradePolicy H, totalCost C sched c₀ c_d pi ≤ totalCost C sched c₀ c_d pi'

@[simp]
theorem isOptimalTotal_iff {H : ℝ} {C : ℝ → ℝ} {sched : OverhaulSchedule H} {c₀ c_d : ℝ}
    {pi : UpgradePolicy H} :
    IsOptimalTotal C sched c₀ c_d pi ↔
      ∀ pi' : UpgradePolicy H, totalCost C sched c₀ c_d pi ≤ totalCost C sched c₀ c_d pi' :=
  Iff.rfl

/-- With zero off-overhaul penalty `c_d = 0`, `IsOptimalTotal` reduces to `IsOptimalBase`. -/
theorem isOptimalTotal_zero_penalty_iff {H : ℝ} {C : ℝ → ℝ} {sched : OverhaulSchedule H} {c₀ : ℝ}
    {pi : UpgradePolicy H} :
    IsOptimalTotal C sched c₀ 0 pi ↔ IsOptimalBase C c₀ pi := by
  simp [IsOptimalTotal, IsOptimalBase]

/-! ### Finite Upper Bound on Optimal Upgrades and Boundedness Below -/

/-- Upper bound `N̄ = (C(H) + v(0)) / (c₀ - v(0))` on the number of optimal upgrades. -/
@[expose] noncomputable def upperBoundUpgrades (c₀ : ℝ) (v : ℝ → ℝ) (C : ℝ → ℝ) (H : ℝ) : ℝ :=
  (C H + v 0) / (c₀ - v 0)

theorem upperBoundUpgrades_def (c₀ : ℝ) (v : ℝ → ℝ) (C : ℝ → ℝ) (H : ℝ) :
    upperBoundUpgrades c₀ v C H = (C H + v 0) / (c₀ - v 0) := rfl

/-- Under `CostAssumptions` and `0 ≤ H`, `upperBoundUpgrades` belongs to `[0, ∞)`. -/
theorem upperBoundUpgrades_nonneg {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 ≤ H) :
    0 ≤ upperBoundUpgrades c₀ v (cycleCost v c_f h k) H :=
  div_nonneg (salvage_zero_add_cycleCost_nonneg hc hH) hc.c₀_sub_salvage_zero_pos.le

/-- Lower bound `N (c₀ - v(0)) - v(0) ≤ 𝒞^Π(H)` on the base cost of any policy `pi`. -/
theorem net_upgrade_mul_le_baseCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (pi : UpgradePolicy H) :
    (pi.N : ℝ) * (c₀ - v 0) - v 0 ≤ baseCost (cycleCost v c_f h k) c₀ pi := by
  rw [baseCost_def]
  have hsum : ((pi.N : ℝ) + 1) * (-v 0) ≤
      ∑ i : Fin (pi.N + 1), cycleCost v c_f h k (pi.T i) := by
    calc ((pi.N : ℝ) + 1) * (-v 0)
        = ∑ _ : Fin (pi.N + 1), (-v 0) := by simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin (pi.N + 1), cycleCost v c_f h k (pi.T i) :=
          Finset.sum_le_sum fun i _ ↦ neg_salvage_zero_le_cycleCost hc (pi.nonneg i)
  linarith

/-- Lower bound `N (c₀ - v(0)) - v(0) ≤ 𝒦^Π(H)` for `c_d ≥ 0`. -/
theorem net_upgrade_mul_le_totalCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) {c_d : ℝ}
    (hcd : 0 ≤ c_d) (pi : UpgradePolicy H) :
    (pi.N : ℝ) * (c₀ - v 0) - v 0 ≤ totalCost (cycleCost v c_f h k) sched c₀ c_d pi := by
  rw [totalCost_def]
  have h1 : 0 ≤ (offOverhaulCount sched pi : ℝ) * c_d := by positivity
  linarith [net_upgrade_mul_le_baseCost hc pi]

/-- The range of `baseCost` is bounded below by `-v(0)`. -/
theorem bddBelow_range_baseCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) (H : ℝ) :
    BddBelow (Set.range (baseCost (H := H) (cycleCost v c_f h k) c₀)) := by
  refine ⟨-v 0, ?_⟩; rintro _ ⟨pi, rfl⟩
  have h1 : 0 ≤ (pi.N : ℝ) * (c₀ - v 0) :=
    mul_nonneg (Nat.cast_nonneg _) hc.c₀_sub_salvage_zero_pos.le
  linarith [net_upgrade_mul_le_baseCost hc pi]

/-- The range of `totalCost` is bounded below by `-v(0)` when `c_d ≥ 0`. -/
theorem bddBelow_range_totalCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) {c_d : ℝ}
    (hcd : 0 ≤ c_d) :
    BddBelow (Set.range (totalCost (cycleCost v c_f h k) sched c₀ c_d)) := by
  refine ⟨-v 0, ?_⟩; rintro _ ⟨pi, rfl⟩
  have h1 : 0 ≤ (pi.N : ℝ) * (c₀ - v 0) :=
    mul_nonneg (Nat.cast_nonneg _) hc.c₀_sub_salvage_zero_pos.le
  linarith [net_upgrade_mul_le_totalCost hc sched hcd pi]

theorem minBaseCost_le_baseCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (pi : UpgradePolicy H) :
    minBaseCost H (cycleCost v c_f h k) c₀ ≤ baseCost (cycleCost v c_f h k) c₀ pi :=
  csInf_le (bddBelow_range_baseCost hc H) ⟨pi, rfl⟩

theorem minTotalCost_le_totalCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) {c_d : ℝ}
    (hcd : 0 ≤ c_d) (pi : UpgradePolicy H) :
    minTotalCost (cycleCost v c_f h k) sched c₀ c_d ≤
      totalCost (cycleCost v c_f h k) sched c₀ c_d pi :=
  csInf_le (bddBelow_range_totalCost hc sched hcd) ⟨pi, rfl⟩

/-- Any policy with strictly more than `N̄` upgrades has base cost strictly above `minBaseCost`. -/
theorem minBaseCost_lt_baseCost_of_gt_upperBound {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} {pi : UpgradePolicy H}
    (hN : upperBoundUpgrades c₀ v (cycleCost v c_f h k) H < (pi.N : ℝ)) :
    minBaseCost H (cycleCost v c_f h k) c₀ < baseCost (cycleCost v c_f h k) c₀ pi := by
  rw [upperBoundUpgrades_def, div_lt_iff₀ hc.c₀_sub_salvage_zero_pos] at hN
  have hmin : minBaseCost H (cycleCost v c_f h k) c₀ ≤ cycleCost v c_f h k H := by
    simpa using minBaseCost_le_baseCost hc (UpgradePolicy.noUpgrade pi.horizon_nonneg)
  linarith [net_upgrade_mul_le_baseCost hc pi]

/-- Any policy with strictly more than `N̄` upgrades has total cost strictly above
`minTotalCost`. -/
theorem minTotalCost_lt_totalCost_of_gt_upperBound {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) {c_d : ℝ}
    (hcd : 0 ≤ c_d) {pi : UpgradePolicy H}
    (hN : upperBoundUpgrades c₀ v (cycleCost v c_f h k) H < (pi.N : ℝ)) :
    minTotalCost (cycleCost v c_f h k) sched c₀ c_d <
      totalCost (cycleCost v c_f h k) sched c₀ c_d pi := by
  rw [upperBoundUpgrades_def, div_lt_iff₀ hc.c₀_sub_salvage_zero_pos] at hN
  have hmin : minTotalCost (cycleCost v c_f h k) sched c₀ c_d ≤ cycleCost v c_f h k H := by
    simpa using minTotalCost_le_totalCost hc sched hcd
      (UpgradePolicy.noUpgrade sched.horizon_pos.le)
  linarith [net_upgrade_mul_le_totalCost hc sched hcd pi]

/-- Any base-case optimal policy has at most `N̄` upgrades. -/
theorem le_upperBound_of_isOptimalBase {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} {pi : UpgradePolicy H}
    (hopt : IsOptimalBase (cycleCost v c_f h k) c₀ pi) :
    (pi.N : ℝ) ≤ upperBoundUpgrades c₀ v (cycleCost v c_f h k) H := by
  by_contra hlt; push Not at hlt
  rw [upperBoundUpgrades_def, div_lt_iff₀ hc.c₀_sub_salvage_zero_pos] at hlt
  have hle := hopt (UpgradePolicy.noUpgrade pi.horizon_nonneg)
  simp only [baseCost_noUpgrade] at hle
  linarith [net_upgrade_mul_le_baseCost hc pi]

/-- Any general-case optimal policy has at most `N̄` upgrades. -/
theorem le_upperBound_of_isOptimalTotal {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} {sched : OverhaulSchedule H} {c_d : ℝ}
    (hcd : 0 ≤ c_d) {pi : UpgradePolicy H}
    (hopt : IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d pi) :
    (pi.N : ℝ) ≤ upperBoundUpgrades c₀ v (cycleCost v c_f h k) H := by
  by_contra hlt; push Not at hlt
  rw [upperBoundUpgrades_def, div_lt_iff₀ hc.c₀_sub_salvage_zero_pos] at hlt
  have hle := hopt (UpgradePolicy.noUpgrade sched.horizon_pos.le)
  simp only [totalCost_noUpgrade] at hle
  linarith [net_upgrade_mul_le_totalCost hc sched hcd pi]

/-! ### Global Existence of Optimal Policies and Strict Positivity of Optimal Cycles -/

private def cycleSimplex (H : ℝ) (N : ℕ) : Set (Fin (N + 1) → ℝ) :=
  {T | (∀ i, 0 ≤ T i) ∧ ∑ i, T i = H}

private lemma cycleSimplex_nonempty {H : ℝ} (hH : 0 ≤ H) (N : ℕ) :
    (cycleSimplex H N).Nonempty :=
  ⟨(UpgradePolicy.equidistant hH N).T, (UpgradePolicy.equidistant hH N).nonneg,
    (UpgradePolicy.equidistant hH N).sum_eq⟩

private lemma isCompact_cycleSimplex {H : ℝ} (N : ℕ) : IsCompact (cycleSimplex H N) := by
  have hsub : cycleSimplex H N ⊆ Set.pi Set.univ (fun _ : Fin (N + 1) ↦ Set.Icc 0 H) := by
    intro T ⟨h0, hsum⟩ i _
    exact ⟨h0 i, by rw [← hsum]; exact Finset.single_le_sum (fun k _ ↦ h0 k) (Finset.mem_univ i)⟩
  have hclosed1 : IsClosed {T : Fin (N + 1) → ℝ | ∀ i, 0 ≤ T i} := by
    have hset : {T : Fin (N + 1) → ℝ | ∀ i, 0 ≤ T i} =
        ⋂ i : Fin (N + 1), {T : Fin (N + 1) → ℝ | 0 ≤ T i} := by ext T; simp
    rw [hset]
    exact isClosed_iInter fun i ↦
      isClosed_le (continuous_const : Continuous fun _ : Fin (N + 1) → ℝ ↦ (0 : ℝ))
        (continuous_apply i : Continuous fun T : Fin (N + 1) → ℝ ↦ T i)
  have hclosed2 : IsClosed {T : Fin (N + 1) → ℝ | ∑ i, T i = H} :=
    isClosed_eq
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i : Continuous fun T : Fin (N + 1) → ℝ ↦ T i))
      (continuous_const : Continuous fun _ : Fin (N + 1) → ℝ ↦ H)
  have hclosed : IsClosed (cycleSimplex H N) := hclosed1.inter hclosed2
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- For any `H ≥ 0` and standing cost assumptions, an optimal base-case policy exists. -/
theorem exists_isOptimalBase {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 ≤ H) :
    ∃ pi : UpgradePolicy H, IsOptimalBase (cycleCost v c_f h k) c₀ pi := by
  set C := cycleCost v c_f h k
  let B : ℕ := ⌊upperBoundUpgrades c₀ v C H⌋₊
  have hminN : ∀ N : ℕ, ∃ pi : UpgradePolicy H, pi.N = N ∧
      ∀ pi' : UpgradePolicy H, pi'.N = N → baseCost C c₀ pi ≤ baseCost C c₀ pi' := by
    intro N
    have hcont : ContinuousOn (fun T : Fin (N + 1) → ℝ ↦ (N : ℝ) * c₀ + ∑ i, C (T i))
        (cycleSimplex H N) :=
      continuousOn_const.add <| continuousOn_finsetSum Finset.univ fun i _ ↦
        (cycleCost_continuousOn hc).comp (continuous_apply i).continuousOn fun T hT ↦ hT.1 i
    obtain ⟨T₀, hT₀, hmin⟩ := (isCompact_cycleSimplex N).exists_isMinOn
      (cycleSimplex_nonempty hH N) hcont
    refine ⟨⟨N, T₀, hT₀.1, hT₀.2⟩, rfl, fun pi' hpi' ↦ ?_⟩
    cases pi' with
    | mk N' T' h0' hsum' => dsimp at hpi'; subst hpi'; exact hmin ⟨h0', hsum'⟩
  choose cand _ hcand_min using hminN
  obtain ⟨N₀, _, hN₀⟩ := Finset.exists_min_image (Finset.range (B + 1))
    (fun N ↦ baseCost C c₀ (cand N)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ B)⟩
  refine ⟨cand N₀, fun pi' ↦ ?_⟩
  by_cases hle : pi'.N ≤ B
  · exact le_trans (hN₀ pi'.N (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
      (hcand_min pi'.N pi' rfl)
  · push Not at hle
    have hgt : upperBoundUpgrades c₀ v C H < (pi'.N : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hle)
    rw [upperBoundUpgrades_def, div_lt_iff₀ hc.c₀_sub_salvage_zero_pos] at hgt
    have h0 : baseCost C c₀ (cand N₀) ≤ C H := by
      calc baseCost C c₀ (cand N₀)
          ≤ baseCost C c₀ (cand 0) := hN₀ 0 (Finset.mem_range.mpr (Nat.zero_lt_succ B))
        _ ≤ baseCost C c₀ (UpgradePolicy.noUpgrade hH) := hcand_min 0 _ rfl
        _ = C H := baseCost_noUpgrade C c₀ hH
    linarith [net_upgrade_mul_le_baseCost hc pi']

/-- For any `sched`, `c_d ≥ 0`, and standing cost assumptions, an optimal general policy
exists. -/
theorem exists_isOptimalTotal {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) {c_d : ℝ}
    (hcd : 0 ≤ c_d) :
    ∃ pi : UpgradePolicy H, IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d pi := by
  classical
  have hH : 0 ≤ H := sched.horizon_pos.le
  set C := cycleCost v c_f h k
  let B : ℕ := ⌊upperBoundUpgrades c₀ v C H⌋₊
  have hminN : ∀ N : ℕ, ∃ pi : UpgradePolicy H, pi.N = N ∧
      ∀ pi' : UpgradePolicy H, pi'.N = N →
        totalCost C sched c₀ c_d pi ≤ totalCost C sched c₀ c_d pi' := by
    intro N
    let U : Fin N → Set (Fin (N + 1) → ℝ) := fun n ↦
      ⋂ j : Fin sched.m,
        {T : Fin (N + 1) → ℝ |
          (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 ≤ n.1), T i) ≠
            sched.overhaulMoment j}
    have hU_open : ∀ n : Fin N, IsOpen (U n) := fun n ↦
      isOpen_iInter_of_finite fun j ↦
        isOpen_ne_fun (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const
    let obj : (Fin (N + 1) → ℝ) → ℝ := fun T ↦
      (∑ n : Fin N, (U n).indicator (fun _ ↦ c_d) T) + ((N : ℝ) * c₀ + ∑ i, C (T i))
    have hlsc1 : LowerSemicontinuousOn
        (fun T : Fin (N + 1) → ℝ ↦ ∑ n : Fin N, (U n).indicator (fun _ ↦ c_d) T)
        (cycleSimplex H N) :=
      lowerSemicontinuousOn_sum fun n _ ↦ (hU_open n).lowerSemicontinuousOn_indicator hcd
    have hcont2 : ContinuousOn (fun T : Fin (N + 1) → ℝ ↦ (N : ℝ) * c₀ + ∑ i, C (T i))
        (cycleSimplex H N) :=
      continuousOn_const.add <| continuousOn_finsetSum Finset.univ fun i _ ↦
        (cycleCost_continuousOn hc).comp (continuous_apply i).continuousOn fun T hT ↦ hT.1 i
    have hlsc : LowerSemicontinuousOn obj (cycleSimplex H N) :=
      hlsc1.add hcont2.lowerSemicontinuousOn
    have heval : ∀ (T : Fin (N + 1) → ℝ) (h0 : ∀ i, 0 ≤ T i) (hs : ∑ i, T i = H),
        obj T = totalCost C sched c₀ c_d ⟨N, T, h0, hs⟩ := by
      intro T h0 hs
      dsimp only [obj]
      rw [totalCost_def, offOverhaulCount_def, baseCost_def]
      congr 1
      rw [Finset.sum_indicator_eq_sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun n : Fin N ↦ T ∈ U n).card =
          (Finset.univ.filter fun n : Fin (UpgradePolicy.mk N T h0 hs).N ↦
            ∀ j : Fin sched.m,
              (UpgradePolicy.mk N T h0 hs).upgradeTime n ≠ sched.overhaulMoment j).card := by
        congr 1; ext n; simp [U, UpgradePolicy.upgradeTime_def]
      rw [hcard]
    obtain ⟨T₀, hT₀, hmin⟩ := hlsc.exists_isMinOn (cycleSimplex_nonempty hH N)
      (isCompact_cycleSimplex N)
    refine ⟨⟨N, T₀, hT₀.1, hT₀.2⟩, rfl, fun pi' hpi' ↦ ?_⟩
    cases pi' with
    | mk N' T' h0' hsum' =>
      dsimp at hpi'; subst hpi'
      rw [← heval T₀ hT₀.1 hT₀.2, ← heval T' h0' hsum']
      exact hmin ⟨h0', hsum'⟩
  choose cand _ hcand_min using hminN
  obtain ⟨N₀, _, hN₀⟩ := Finset.exists_min_image (Finset.range (B + 1))
    (fun N ↦ totalCost C sched c₀ c_d (cand N)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ B)⟩
  refine ⟨cand N₀, fun pi' ↦ ?_⟩
  by_cases hle : pi'.N ≤ B
  · exact le_trans (hN₀ pi'.N (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
      (hcand_min pi'.N pi' rfl)
  · push Not at hle
    have hgt : upperBoundUpgrades c₀ v C H < (pi'.N : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hle)
    rw [upperBoundUpgrades_def, div_lt_iff₀ hc.c₀_sub_salvage_zero_pos] at hgt
    have h0 : totalCost C sched c₀ c_d (cand N₀) ≤ C H := by
      calc totalCost C sched c₀ c_d (cand N₀)
          ≤ totalCost C sched c₀ c_d (cand 0) :=
            hN₀ 0 (Finset.mem_range.mpr (Nat.zero_lt_succ B))
        _ ≤ totalCost C sched c₀ c_d (UpgradePolicy.noUpgrade hH) := hcand_min 0 _ rfl
        _ = C H := totalCost_noUpgrade C sched c₀ c_d hH
    linarith [net_upgrade_mul_le_totalCost hc sched hcd pi']

/-- Any optimal base-case policy attains `minBaseCost`. -/
theorem IsOptimalBase.baseCost_eq_minBaseCost {H : ℝ} {C : ℝ → ℝ} {c₀ : ℝ}
    {pi : UpgradePolicy H} (hopt : IsOptimalBase C c₀ pi) :
    baseCost C c₀ pi = minBaseCost H C c₀ := by
  have hleast : IsLeast (Set.range (baseCost (H := H) C c₀)) (baseCost C c₀ pi) :=
    ⟨⟨pi, rfl⟩, fun _ ⟨pi', hpi'⟩ ↦ hpi' ▸ hopt pi'⟩
  exact hleast.csInf_eq.symm

/-- Any optimal general policy attains `minTotalCost`. -/
theorem IsOptimalTotal.totalCost_eq_minTotalCost {H : ℝ} {C : ℝ → ℝ} {sched : OverhaulSchedule H}
    {c₀ c_d : ℝ} {pi : UpgradePolicy H} (hopt : IsOptimalTotal C sched c₀ c_d pi) :
    totalCost C sched c₀ c_d pi = minTotalCost C sched c₀ c_d := by
  have hleast : IsLeast (Set.range (totalCost C sched c₀ c_d)) (totalCost C sched c₀ c_d pi) :=
    ⟨⟨pi, rfl⟩, fun _ ⟨pi', hpi'⟩ ↦ hpi' ▸ hopt pi'⟩
  exact hleast.csInf_eq.symm

/-- Characterization of `IsOptimalBase` via `minBaseCost` under `CostAssumptions`. -/
theorem isOptimalBase_iff_baseCost_eq_minBaseCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (pi : UpgradePolicy H) :
    IsOptimalBase (cycleCost v c_f h k) c₀ pi ↔
      baseCost (cycleCost v c_f h k) c₀ pi = minBaseCost H (cycleCost v c_f h k) c₀ := by
  refine ⟨IsOptimalBase.baseCost_eq_minBaseCost, fun heq pi' ↦ ?_⟩
  rw [heq]; exact minBaseCost_le_baseCost hc pi'

/-- Characterization of `IsOptimalTotal` via `minTotalCost` under `CostAssumptions` and
`c_d ≥ 0`. -/
theorem isOptimalTotal_iff_totalCost_eq_minTotalCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) {c_d : ℝ}
    (hcd : 0 ≤ c_d) (pi : UpgradePolicy H) :
    IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d pi ↔
      totalCost (cycleCost v c_f h k) sched c₀ c_d pi =
        minTotalCost (cycleCost v c_f h k) sched c₀ c_d := by
  refine ⟨IsOptimalTotal.totalCost_eq_minTotalCost, fun heq pi' ↦ ?_⟩
  rw [heq]; exact minTotalCost_le_totalCost hc sched hcd pi'

/-- When `H > 0` and `0 < c₀ + C(0)`, every cycle of a base-case optimal policy is positive. -/
theorem cycle_pos_of_isOptimalBase_of_pos_net {H : ℝ} {C : ℝ → ℝ} {c₀ : ℝ} (hH : 0 < H)
    (hc0 : 0 < c₀ + C 0) {pi : UpgradePolicy H} (hopt : IsOptimalBase C c₀ pi)
    (i : Fin (pi.N + 1)) : 0 < pi.T i := by
  by_contra hle; push Not at hle
  have hzero : pi.T i = 0 := le_antisymm hle (pi.nonneg i)
  rcases Nat.eq_zero_or_pos pi.N with hN0 | hNpos
  · have hsum := pi.sum_eq
    have hi : ∀ k : Fin (pi.N + 1), k = i := fun k ↦ by ext; omega
    have h0 : ∑ k : Fin (pi.N + 1), pi.T k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hi k, hzero]
    linarith
  · obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hNpos)
    let i₀ : Fin (N' + 2) := ⟨i.1, by omega⟩
    have hi₀ : pi.T (Fin.cast (by omega) i₀) = 0 := by
      have heq : Fin.cast (by omega : N' + 2 = pi.N + 1) i₀ = i := by ext; rfl
      rw [heq]; exact hzero
    have hle_opt := hopt (pi.eraseCycle hN' i₀ hi₀)
    rw [baseCost_eraseCycle C c₀ pi hN' i₀ hi₀] at hle_opt
    linarith

/-- Under `CostAssumptions` and `H > 0`, every cycle of a base-case optimal policy is positive. -/
theorem cycle_pos_of_isOptimalBase {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 < H) {pi : UpgradePolicy H}
    (hopt : IsOptimalBase (cycleCost v c_f h k) c₀ pi) (i : Fin (pi.N + 1)) :
    0 < pi.T i := by
  refine cycle_pos_of_isOptimalBase_of_pos_net hH ?_ hopt i
  rw [cycleCost_zero]; exact hc.c₀_sub_salvage_zero_pos

/-- Under `CostAssumptions` and `c_d ≥ 0`, every cycle of an optimal general policy is
positive. -/
theorem cycle_pos_of_isOptimalTotal {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} {sched : OverhaulSchedule H} {c_d : ℝ}
    (hcd : 0 ≤ c_d) {pi : UpgradePolicy H}
    (hopt : IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d pi) (i : Fin (pi.N + 1)) :
    0 < pi.T i := by
  by_contra hle; push Not at hle
  have hzero : pi.T i = 0 := le_antisymm hle (pi.nonneg i)
  rcases Nat.eq_zero_or_pos pi.N with hN0 | hNpos
  · have hsum := pi.sum_eq
    have hi : ∀ k : Fin (pi.N + 1), k = i := fun k ↦ by ext; omega
    have h0 : ∑ k : Fin (pi.N + 1), pi.T k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hi k, hzero]
    linarith [sched.horizon_pos]
  · obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hNpos)
    let i₀ : Fin (N' + 2) := ⟨i.1, by omega⟩
    have hi₀ : pi.T (Fin.cast (by omega) i₀) = 0 := by
      have heq : Fin.cast (by omega : N' + 2 = pi.N + 1) i₀ = i := by ext; rfl
      rw [heq]; exact hzero
    let pi' := pi.eraseCycle hN' i₀ hi₀
    have hle_opt := hopt pi'
    have hoff : (offOverhaulCount sched pi' : ℝ) * c_d ≤ (offOverhaulCount sched pi : ℝ) * c_d :=
      mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (offOverhaulCount_eraseCycle_le sched pi hN' i₀ hi₀)) hcd
    have hbase := baseCost_eraseCycle (cycleCost v c_f h k) c₀ pi hN' i₀ hi₀
    rw [cycleCost_zero] at hbase
    have hpos := hc.c₀_sub_salvage_zero_pos
    rw [totalCost_def, totalCost_def] at hle_opt
    linarith

/-! ### High-Upgrade-Cost Regime and Boundary Tie Counterexample -/

/-- When `C(H) ≤ c₀ - 2 v(0)`, the no-upgrade policy is globally optimal for any `c_d ≥ 0`. -/
theorem isOptimalTotal_noUpgrade_of_ge {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) {c_d : ℝ}
    (hcd : 0 ≤ c_d) (hhigh : cycleCost v c_f h k H ≤ c₀ - 2 * v 0) :
    IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d
      (UpgradePolicy.noUpgrade sched.horizon_pos.le) := by
  intro pi
  rw [totalCost_noUpgrade]
  rcases Nat.eq_zero_or_pos pi.N with hN0 | hNpos
  · have hT0 : ∀ i : Fin (pi.N + 1), i = ⟨0, Nat.zero_lt_succ _⟩ := fun i ↦ by ext; omega
    have hsum := pi.sum_eq
    have hsingle : ∑ i : Fin (pi.N + 1), pi.T i = pi.T ⟨0, Nat.zero_lt_succ _⟩ := by
      rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
      · intro b _ hb; exact False.elim (hb (hT0 b))
      · simp
    have hval : pi.T ⟨0, Nat.zero_lt_succ _⟩ = H := by linarith
    have hsumC : ∑ i : Fin (pi.N + 1), cycleCost v c_f h k (pi.T i) = cycleCost v c_f h k H := by
      rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
      · rw [hval]
      · intro b _ hb; exact False.elim (hb (hT0 b))
      · simp
    have hbase : baseCost (cycleCost v c_f h k) c₀ pi = cycleCost v c_f h k H := by
      rw [baseCost_def, hsumC, hN0, Nat.cast_zero, zero_mul, zero_add]
    rw [totalCost_def, hbase]
    have hoff : 0 ≤ (offOverhaulCount sched pi : ℝ) * c_d := by positivity
    linarith
  · have hN1 : (1 : ℝ) ≤ (pi.N : ℝ) := by exact_mod_cast hNpos
    have hpos := hc.c₀_sub_salvage_zero_pos
    have h1 : c₀ - v 0 ≤ (pi.N : ℝ) * (c₀ - v 0) := by nlinarith
    linarith [net_upgrade_mul_le_totalCost hc sched hcd pi]

/-- Under `C(H) < c₀ - 2 v(0)`, every policy with `N ≥ 1` upgrades is strictly suboptimal. -/
theorem minTotalCost_lt_of_pos_upgrades_of_gt {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) {c_d : ℝ}
    (hcd : 0 ≤ c_d) (hhigh : cycleCost v c_f h k H < c₀ - 2 * v 0) {pi : UpgradePolicy H}
    (hN : 1 ≤ pi.N) :
    minTotalCost (cycleCost v c_f h k) sched c₀ c_d <
      totalCost (cycleCost v c_f h k) sched c₀ c_d pi := by
  refine minTotalCost_lt_totalCost_of_gt_upperBound hc sched hcd ?_
  rw [upperBoundUpgrades_def, div_lt_iff₀ hc.c₀_sub_salvage_zero_pos]
  have hN1 : (1 : ℝ) ≤ (pi.N : ℝ) := by exact_mod_cast hN
  have hpos := hc.c₀_sub_salvage_zero_pos
  nlinarith

/-- Under `C(H) < c₀ - 2 v(0)`, no policy with `N ≥ 1` upgrades can be optimal. -/
theorem not_isOptimalTotal_of_pos_upgrades_of_gt {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) {c_d : ℝ}
    (hcd : 0 ≤ c_d) (hhigh : cycleCost v c_f h k H < c₀ - 2 * v 0) {pi : UpgradePolicy H}
    (hN : 1 ≤ pi.N) :
    ¬ IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d pi := by
  intro hopt
  have hlt := minTotalCost_lt_of_pos_upgrades_of_gt hc sched hcd hhigh hN
  rw [← hopt.totalCost_eq_minTotalCost] at hlt
  exact lt_irrefl _ hlt

/-- Smooth functionality gap function for the boundary example at `c₀ - 2 v(0) = C(H)`. -/
noncomputable def cor36CounterexampleGap (t : ℝ) : ℝ := by
  classical
  exact if t ≤ 1 then 0 else 6 * (t - 1) ^ 2

/-- All standing cost assumptions hold for `c₀ = 2`, `v = 0`, `c_f = cor36CounterexampleGap`,
`h = 0`, `k = 0`. -/
theorem cor36Counterexample_costAssumptions :
    CostAssumptions 2 (fun _ ↦ 0) cor36CounterexampleGap (fun _ ↦ 0) (fun _ ↦ 0) where
  c₀_pos := by norm_num
  salvage_zero_lt := by norm_num
  salvage_antitone _ _ _ _ _ := le_rfl
  salvage_differentiable := differentiableOn_const 0
  gap_zero := by simp [cor36CounterexampleGap]
  gap_monotone a _ b _ hab := by
    dsimp only [cor36CounterexampleGap]
    split_ifs with ha hb hb
    · exact le_rfl
    · positivity
    · linarith
    · push Not at ha hb; nlinarith
  rate_nonneg _ _ := le_rfl
  repair_nonneg _ _ := le_rfl
  rate_monotone _ _ _ _ _ := le_rfl
  repair_monotone _ _ _ _ _ := le_rfl

/-- Cycle cost at `T = 1` in the boundary example equals `0`. -/
theorem cor36Counterexample_cycleCost_one :
    cycleCost (fun _ ↦ 0) cor36CounterexampleGap (fun _ ↦ 0) (fun _ ↦ 0) 1 = 0 := by
  rw [cycleCost_def]
  have hint1 : ∫ t in (0 : ℝ)..1, cor36CounterexampleGap t = 0 := by
    have heq : Set.EqOn cor36CounterexampleGap (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 1) := by
      intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      simp [cor36CounterexampleGap, ht.2]
    rw [intervalIntegral.integral_congr heq]; simp
  simp [hint1]

/-- Cycle cost at `T = 2` in the boundary example equals `2`. -/
theorem cor36Counterexample_cycleCost_two :
    cycleCost (fun _ ↦ 0) cor36CounterexampleGap (fun _ ↦ 0) (fun _ ↦ 0) 2 = 2 := by
  rw [cycleCost_def]
  have h01 := cor36Counterexample_costAssumptions.toFunctionalityGapAssumptions.intervalIntegrable
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
  have h12 := cor36Counterexample_costAssumptions.toFunctionalityGapAssumptions.intervalIntegrable
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
  have hint01 : ∫ t in (0 : ℝ)..1, cor36CounterexampleGap t = 0 := by
    have heq : Set.EqOn cor36CounterexampleGap (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 1) := by
      intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      simp [cor36CounterexampleGap, ht.2]
    rw [intervalIntegral.integral_congr heq]; simp
  have hint12 : ∫ t in (1 : ℝ)..2, cor36CounterexampleGap t = 2 := by
    have heq : Set.EqOn cor36CounterexampleGap (fun t ↦ 6 * (t - 1) ^ 2) (Set.uIoo 1 2) := by
      intro t ht; rw [Set.uIoo_of_lt (by norm_num : (1 : ℝ) < 2)] at ht
      simp [cor36CounterexampleGap, not_le.mpr ht.1]
    rw [intervalIntegral.integral_congr_uIoo heq]
    have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt (fun t : ℝ ↦ 2 * (t - 1) ^ 3) (6 * (x - 1) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have h2 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 3) (3 * (x - 1) ^ 2 * 1) x := h1.pow 3
      have h3 : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1) ^ 3) (2 * (3 * (x - 1) ^ 2 * 1)) x :=
        h2.const_mul 2
      convert h3 using 1; ring
    have hcont : Continuous (fun t : ℝ ↦ 6 * (t - 1) ^ 2) := by continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 1 2)]
    norm_num
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h01 h12
  simp only [neg_zero, mul_zero, intervalIntegral.integral_zero, add_zero, zero_add]
  linarith

/-- Boundary equality `c₀ - 2 v(0) = C(2)` holds for the smooth counterexample. -/
theorem cor36Counterexample_boundary_eq :
    (2 : ℝ) - 2 * (0 : ℝ) =
      cycleCost (fun _ ↦ 0) cor36CounterexampleGap (fun _ ↦ 0) (fun _ ↦ 0) 2 := by
  rw [cor36Counterexample_cycleCost_two]; norm_num

/-- At the boundary equality `c₀ - 2 v(0) = C(H)`, executing `N = 1` upgrade at `t = 1` is
globally optimal. -/
theorem cor36Counterexample_isOptimalTotal_equidistant_one :
    let sched := OverhaulSchedule.equidistant (by norm_num : (0 : ℝ) < 2) 1
    let pi₁ := UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 2) 1
    pi₁.N = 1 ∧
      IsOptimalTotal (cycleCost (fun _ ↦ 0) cor36CounterexampleGap (fun _ ↦ 0) (fun _ ↦ 0))
        sched 2 1 pi₁ := by
  dsimp only
  refine ⟨rfl, ?_⟩
  let C := cycleCost (fun _ ↦ 0) cor36CounterexampleGap (fun _ ↦ 0) (fun _ ↦ 0)
  let sched := OverhaulSchedule.equidistant (by norm_num : (0 : ℝ) < 2) 1
  let pi₁ := UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 2) 1
  have hoff0 : offOverhaulCount sched pi₁ = 0 := by
    rw [offOverhaulCount_eq_zero_iff]
    intro n
    refine ⟨⟨0, by simp [sched]⟩, ?_⟩
    have hn : n.1 = 0 := by have := n.2; simp [pi₁] at this; omega
    have hflt1 : Finset.univ.filter (fun i : Fin (pi₁.N + 1) ↦ i.1 ≤ n.1) =
        {⟨0, Nat.zero_lt_succ _⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hflt2 : Finset.univ.filter (fun i : Fin (sched.m + 1) ↦ i.1 ≤ 0) =
        {⟨0, Nat.zero_lt_succ _⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [UpgradePolicy.upgradeTime_def, OverhaulSchedule.overhaulMoment_def, hflt1, hflt2]
    rw [Finset.sum_singleton, Finset.sum_singleton, UpgradePolicy.equidistant_T,
      OverhaulSchedule.equidistant_M]
  have hcost1 : totalCost C sched 2 1 pi₁ = 2 := by
    rw [totalCost_def, hoff0, Nat.cast_zero, zero_mul, zero_add]
    change baseCost C 2 (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 2) 1) = 2
    rw [baseCost_equidistant, equidistantBaseCost_def]
    have hdiv : (2 : ℝ) / ((1 : ℝ) + 1) = 1 := by norm_num
    rw [Nat.cast_one, hdiv]
    have hC1 : C 1 = 0 := cor36Counterexample_cycleCost_one
    linarith
  have hopt0 : IsOptimalTotal C sched 2 1 (UpgradePolicy.noUpgrade sched.horizon_pos.le) := by
    refine isOptimalTotal_noUpgrade_of_ge cor36Counterexample_costAssumptions sched
      (by norm_num) ?_
    rw [cor36Counterexample_cycleCost_two]; norm_num
  intro pi'
  have hle := hopt0 pi'
  rw [totalCost_noUpgrade] at hle
  have hC2 : C 2 = 2 := cor36Counterexample_cycleCost_two
  change C 2 ≤ totalCost C sched 2 1 pi' at hle
  rw [hC2] at hle
  change 2 ≤ totalCost C sched 2 1 pi' at hle
  change totalCost C sched 2 1 pi₁ ≤ totalCost C sched 2 1 pi'
  linarith [hcost1]

/-- The literal weak-inequality claim of Section 3 Corollary 3.6 (`UpgradePolicy.tex:319–321`)
that `c₀ - 2 v(0) ≥ C(H)` guarantees it is never optimal to upgrade is false at exact equality. -/
theorem cor36Counterexample_not_neverUpgrade :
    ¬ (∀ (H : ℝ) (sched : OverhaulSchedule H) (c₀ c_d : ℝ) (v c_f h k : ℝ → ℝ),
      CostAssumptions c₀ v c_f h k → 0 ≤ c_d → cycleCost v c_f h k H ≤ c₀ - 2 * v 0 →
      ∀ pi : UpgradePolicy H, IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d pi → pi.N = 0) := by
  intro hclaim
  have hle : cycleCost (fun _ ↦ 0) cor36CounterexampleGap (fun _ ↦ 0) (fun _ ↦ 0) 2 ≤
      (2 : ℝ) - 2 * (0 : ℝ) := cor36Counterexample_boundary_eq.symm.le
  obtain ⟨hN1, hopt⟩ := cor36Counterexample_isOptimalTotal_equidistant_one
  have h0 := hclaim 2 (OverhaulSchedule.equidistant (by norm_num : (0 : ℝ) < 2) 1) 2 1
    (fun _ ↦ 0) cor36CounterexampleGap (fun _ ↦ 0) (fun _ ↦ 0)
    cor36Counterexample_costAssumptions (by norm_num) hle _ hopt
  omega

end Papers.arxiv_2202_12128
