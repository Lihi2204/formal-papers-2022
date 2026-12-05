module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linde Frölke, Eléa Prat, Pierre Pinson,
   Richard M. Lusby, Jalal Kazempour, "On the Efficiency of Energy Markets with Non-Merchant
   Storage", arXiv:2210.05305, https://arxiv.org/abs/2210.05305, DOI:
   https://doi.org/10.1007/s12667-024-00660-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05305.DualKKT

import PaperLib.Optimization.LinearProgramming.StandardForm
import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.Linarith

/-!
# Duality and KKT Optimality for Storage Profit Maximization

Weak duality, exact duality-gap / complementary-slackness characterizations, KKT sufficiency, and
unconditional LP strong duality (via `LinearProgramming.StrongDuality`) for both the free-endpoint
and constrained-endpoint storage profit-maximization problems from `arXiv:2210.05305`, verified in
Lean with standard axioms.

## Main declarations

- **Weak duality & exact duality gap**: `freeStorage_weak_duality`,
  `constrainedStorage_weak_duality`, `isFreeStorageCompSlack_iff_profit_eq`,
  `isConstrainedStorageCompSlack_iff_profit_eq`.
- **KKT sufficiency**: `IsFreeStorageKKT.storageProfit_eq_freeStorageDualObj`,
  `IsFreeStorageKKT.to_isFreeStorageOptimal`, `IsFreeStorageKKT.to_isFreeStorageDualOptimal`,
  `IsConstrainedStorageKKT.storageProfit_eq_constrainedStorageDualObj`,
  `IsConstrainedStorageKKT.to_isConstrainedStorageOptimal`,
  `IsConstrainedStorageKKT.to_isConstrainedStorageDualOptimal`.
- **LP strong duality**: `exists_isFreeStorageKKT_of_isFreeStorageOptimal`,
  `exists_isFreeStorageDualOptimal_of_isFreeStorageOptimal`,
  `exists_isFreeStorageKKT_of_isFreeStorageDualOptimal`, `isFreeStorageKKT_iff_optimal`,
  `exists_isConstrainedStorageKKT_of_isConstrainedStorageOptimal`,
  `exists_isConstrainedStorageDualOptimal_of_isConstrainedStorageOptimal`,
  `exists_isConstrainedStorageKKT_of_isConstrainedStorageDualOptimal`,
  `isConstrainedStorageKKT_iff_optimal`.

## Source correspondence

Corresponds to `sections/03_special_case.tex`:
- `\label{prob:prof}`: free- and constrained-endpoint storage profit-maximization primal and dual
  problems.
- `\label{eq:profit}`: `IsConstrainedStorageKKT.storageProfit_eq_constrainedStorageDualObj` and
  `exists_isConstrainedStorageDualOptimal_of_isConstrainedStorageOptimal`.
- `\label{eq:profit_short}`: `IsFreeStorageKKT.storageProfit_eq_freeStorageDualObj` and
  `exists_isFreeStorageDualOptimal_of_isFreeStorageOptimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05305

open scoped Matrix

/-! ### Telescoping storage identity and next-period multiplier helper -/

private def nextRho {H : ℕ} (rho : Fin H → ℝ) (xiOpt : ℝ) (t : Fin H) : ℝ :=
  if h : (t : ℕ) + 1 < H then rho ⟨t.1 + 1, h⟩ else xiOpt

private lemma nextRho_of_lt {H : ℕ} (rho : Fin H → ℝ) (xiOpt : ℝ) {t : Fin H}
    (ht : (t : ℕ) + 1 < H) : nextRho rho xiOpt t = rho ⟨t.1 + 1, ht⟩ := by
  simp [nextRho, ht]

private lemma nextRho_of_not_lt {H : ℕ} (rho : Fin H → ℝ) (xiOpt : ℝ) {t : Fin H}
    (ht : ¬ ((t : ℕ) + 1 < H)) : nextRho rho xiOpt t = xiOpt := by
  simp [nextRho, ht]

private lemma nextRho_castSucc {n : ℕ} (rho : Fin (n + 1) → ℝ) (xiOpt : ℝ) (i : Fin n) :
    nextRho rho xiOpt i.castSucc = rho i.succ := by
  have h : (i.castSucc : ℕ) + 1 < n + 1 := Nat.succ_lt_succ i.isLt
  rw [nextRho_of_lt _ _ h]
  rfl

private lemma nextRho_last {n : ℕ} (rho : Fin (n + 1) → ℝ) (xiOpt : ℝ) :
    nextRho rho xiOpt (Fin.last n) = xiOpt :=
  nextRho_of_not_lt rho xiOpt (by simp)

private lemma nextRho_eq_succ {H : ℕ} (rho : Fin H → ℝ) (xiOpt : ℝ) {t t' : Fin H}
    (htt' : (t' : ℕ) = (t : ℕ) + 1) : nextRho rho xiOpt t = rho t' := by
  have h : (t : ℕ) + 1 < H := htt' ▸ t'.isLt
  rw [nextRho_of_lt _ _ h]
  exact congrArg rho (Fin.ext htt'.symm)

private lemma nextRho_of_last_eq {H : ℕ} (rho : Fin H → ℝ) (xiOpt : ℝ) {t : Fin H}
    (ht : (t : ℕ) + 1 = H) : nextRho rho xiOpt t = xiOpt :=
  nextRho_of_not_lt rho xiOpt (by omega)

private lemma isFreeStorageDualFeasible_iff_nextRho {H : ℕ} {price : Fin H → ℝ}
    {ψ : StorageDual H} :
    IsFreeStorageDualFeasible price ψ ↔
      (∀ t, price t - ψ.rho t = 0) ∧
        (∀ t, -ψ.nuLo t + ψ.nuHi t + ψ.rho t - nextRho ψ.rho 0 t = 0) ∧
        (∀ t, 0 ≤ ψ.nuLo t ∧ 0 ≤ ψ.nuHi t) := by
  rw [isFreeStorageDualFeasible_iff]
  refine ⟨fun ⟨hp, htl, hlast, hnn⟩ ↦ ⟨hp, fun t ↦ ?_, hnn⟩,
      fun ⟨hp, htl, hnn⟩ ↦ ⟨hp, fun t t' htt' ↦ ?_, fun t ht ↦ ?_, hnn⟩⟩
  · by_cases h : (t : ℕ) + 1 < H
    · rw [nextRho_of_lt _ _ h]
      exact htl t ⟨t.1 + 1, h⟩ rfl
    · have ht : (t : ℕ) + 1 = H := by omega
      rw [nextRho_of_not_lt _ _ h, sub_zero]
      exact hlast t ht
  · simpa [nextRho_eq_succ ψ.rho 0 htt'] using htl t
  · simpa [nextRho_of_last_eq ψ.rho 0 ht] using htl t

private lemma isConstrainedStorageDualFeasible_iff_nextRho {H : ℕ} {price : Fin H → ℝ}
    {ψc : ConstrainedStorageDual H} :
    IsConstrainedStorageDualFeasible price ψc ↔
      (∀ t, price t - ψc.rho t = 0) ∧
        (∀ t, -ψc.nuLo t + ψc.nuHi t + ψc.rho t - nextRho ψc.rho ψc.xi t = 0) ∧
        (∀ t, 0 ≤ ψc.nuLo t ∧ 0 ≤ ψc.nuHi t) := by
  rw [isConstrainedStorageDualFeasible_iff]
  refine ⟨fun ⟨hp, htl, hlast, hnn⟩ ↦ ⟨hp, fun t ↦ ?_, hnn⟩,
      fun ⟨hp, htl, hnn⟩ ↦ ⟨hp, fun t t' htt' ↦ ?_, fun t ht ↦ ?_, hnn⟩⟩
  · by_cases h : (t : ℕ) + 1 < H
    · rw [nextRho_of_lt _ _ h]
      exact htl t ⟨t.1 + 1, h⟩ rfl
    · have ht : (t : ℕ) + 1 = H := by omega
      rw [nextRho_of_not_lt _ _ h]
      exact hlast t ht
  · simpa [nextRho_eq_succ ψc.rho ψc.xi htt'] using htl t
  · simpa [nextRho_of_last_eq ψc.rho ψc.xi ht] using htl t

private lemma sum_rho_mul_charge_eq {n : ℕ} {S E₀ : ℝ} {s : StorageDispatch (n + 1)}
    (hs : IsFreeStorageFeasible S E₀ s) (rho : Fin (n + 1) → ℝ) (xiOpt : ℝ) :
    ∑ t : Fin (n + 1), rho t * s.charge t =
      (∑ t : Fin (n + 1), (rho t - nextRho rho xiOpt t) * s.energy t) -
        initTerm E₀ rho + xiOpt * s.energy (Fin.last n) := by
  have h0 : s.charge 0 = s.energy 0 - E₀ := by
    linarith [hs.energy_zero (t := 0) rfl]
  have hsucc : ∀ i : Fin n, s.charge i.succ = s.energy i.succ - s.energy i.castSucc :=
    fun i ↦ by linarith [hs.energy_succ (t := i.castSucc) (t' := i.succ) rfl]
  have hL : ∑ t : Fin (n + 1), rho t * s.charge t =
      rho 0 * s.energy 0 - rho 0 * E₀ +
        ((∑ i : Fin n, rho i.succ * s.energy i.succ) -
          ∑ i : Fin n, rho i.succ * s.energy i.castSucc) := by
    rw [Fin.sum_univ_succ (f := fun t ↦ rho t * s.charge t), h0, mul_sub]
    simp_rw [hsucc, mul_sub, Finset.sum_sub_distrib]
  have hE : ∑ t : Fin (n + 1), rho t * s.energy t =
      rho 0 * s.energy 0 + ∑ i : Fin n, rho i.succ * s.energy i.succ :=
    Fin.sum_univ_succ (f := fun t ↦ rho t * s.energy t)
  have hN : ∑ t : Fin (n + 1), nextRho rho xiOpt t * s.energy t =
      (∑ i : Fin n, rho i.succ * s.energy i.castSucc) + xiOpt * s.energy (Fin.last n) := by
    rw [Fin.sum_univ_castSucc (f := fun t ↦ nextRho rho xiOpt t * s.energy t), nextRho_last]
    simp_rw [nextRho_castSucc]
  have hR : ∑ t : Fin (n + 1), (rho t - nextRho rho xiOpt t) * s.energy t =
      (∑ t : Fin (n + 1), rho t * s.energy t) -
        ∑ t : Fin (n + 1), nextRho rho xiOpt t * s.energy t := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hL, hR, hE, hN, initTerm_of_pos E₀ rho (Nat.succ_pos n)]
  change _ = _ - E₀ * rho 0 + _
  linarith

private lemma freeStorage_duality_gap {H : ℕ} {S E₀ : ℝ} {price : Fin H → ℝ}
    {s : StorageDispatch H} {ψ : StorageDual H}
    (hs : IsFreeStorageFeasible S E₀ s) (hψ : IsFreeStorageDualFeasible price ψ) :
    freeStorageDualObj S E₀ ψ - storageProfit price s =
      ∑ t : Fin H, (s.energy t * ψ.nuLo t + (S - s.energy t) * ψ.nuHi t) := by
  cases H with
  | zero => simp
  | succ n =>
    have htl : ∀ t, ψ.rho t - nextRho ψ.rho 0 t = ψ.nuLo t - ψ.nuHi t := fun t ↦ by
      linarith [(isFreeStorageDualFeasible_iff_nextRho.mp hψ).2.1 t]
    have hprof : storageProfit price s = -(∑ t : Fin (n + 1), ψ.rho t * s.charge t) := by
      rw [storageProfit_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hψ.rho_eq t, neg_mul]
    rw [hprof, sub_neg_eq_add, sum_rho_mul_charge_eq hs ψ.rho 0, freeStorageDualObj_def]
    simp_rw [htl]
    have hzero : (0 : ℝ) * s.energy (Fin.last n) = 0 := zero_mul _
    rw [hzero, add_zero]
    have hcomb : (∑ t : Fin (n + 1), S * ψ.nuHi t) + initTerm E₀ ψ.rho +
        ((∑ t : Fin (n + 1), (ψ.nuLo t - ψ.nuHi t) * s.energy t) - initTerm E₀ ψ.rho) =
        ∑ t : Fin (n + 1), (S * ψ.nuHi t + (ψ.nuLo t - ψ.nuHi t) * s.energy t) := by
      rw [Finset.sum_add_distrib]
      linarith
    rw [hcomb]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    linarith [mul_comm (s.energy t) (ψ.nuLo t), sub_mul S (s.energy t) (ψ.nuHi t),
      sub_mul (ψ.nuLo t) (ψ.nuHi t) (s.energy t)]

private lemma constrainedStorage_duality_gap {H : ℕ} {S E₀ E₁ : ℝ} {price : Fin H → ℝ}
    {s : StorageDispatch H} {ψc : ConstrainedStorageDual H} (hH : 0 < H)
    (hs : IsConstrainedStorageFeasible S E₀ E₁ s)
    (hψ : IsConstrainedStorageDualFeasible price ψc) :
    constrainedStorageDualObj S E₀ E₁ ψc - storageProfit price s =
      ∑ t : Fin H, (s.energy t * ψc.nuLo t + (S - s.energy t) * ψc.nuHi t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
  have htl : ∀ t, ψc.rho t - nextRho ψc.rho ψc.xi t = ψc.nuLo t - ψc.nuHi t := fun t ↦ by
    linarith [(isConstrainedStorageDualFeasible_iff_nextRho.mp hψ).2.1 t]
  have hprof : storageProfit price s = -(∑ t : Fin (n + 1), ψc.rho t * s.charge t) := by
    rw [storageProfit_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hψ.rho_eq t, neg_mul]
  have hend : s.energy (Fin.last n) = E₁ := hs.energy_last (t := Fin.last n) (by simp)
  rw [hprof, sub_neg_eq_add, sum_rho_mul_charge_eq hs.to_isFreeStorageFeasible ψc.rho ψc.xi,
    hend, constrainedStorageDualObj_eq_sum]
  simp_rw [htl]
  have hcomb : (∑ t : Fin (n + 1), S * ψc.nuHi t) + initTerm E₀ ψc.rho - E₁ * ψc.xi +
      ((∑ t : Fin (n + 1), (ψc.nuLo t - ψc.nuHi t) * s.energy t) -
        initTerm E₀ ψc.rho + ψc.xi * E₁) =
      ∑ t : Fin (n + 1), (S * ψc.nuHi t + (ψc.nuLo t - ψc.nuHi t) * s.energy t) := by
    rw [Finset.sum_add_distrib]
    linarith [mul_comm E₁ ψc.xi]
  rw [hcomb]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  linarith [mul_comm (s.energy t) (ψc.nuLo t), sub_mul S (s.energy t) (ψc.nuHi t),
    sub_mul (ψc.nuLo t) (ψc.nuHi t) (s.energy t)]

/-! ### Weak duality, exact complementary slackness, and KKT sufficiency -/

section WeakDualityAndKKT
variable {H : ℕ} {S E₀ E₁ : ℝ} {price : Fin H → ℝ} {s : StorageDispatch H}
  {ψ : StorageDual H} {ψc : ConstrainedStorageDual H}

/-- Weak duality for the free-endpoint storage profit-maximization problem (`\label{prob:prof}`
without terminal constraint). -/
theorem freeStorage_weak_duality (hs : IsFreeStorageFeasible S E₀ s)
    (hψ : IsFreeStorageDualFeasible price ψ) :
    storageProfit price s ≤ freeStorageDualObj S E₀ ψ := by
  have hnonneg :
      0 ≤ ∑ t : Fin H, (s.energy t * ψ.nuLo t + (S - s.energy t) * ψ.nuHi t) :=
    Finset.sum_nonneg fun t _ ↦ add_nonneg
      (mul_nonneg (hs.energy_nonneg t) (hψ.nuLo_nonneg t))
      (mul_nonneg (sub_nonneg.mpr (hs.energy_le t)) (hψ.nuHi_nonneg t))
  linarith [freeStorage_duality_gap hs hψ]

/-- Weak duality for the constrained-endpoint storage profit-maximization problem. -/
theorem constrainedStorage_weak_duality (hH : 0 < H)
    (hs : IsConstrainedStorageFeasible S E₀ E₁ s)
    (hψ : IsConstrainedStorageDualFeasible price ψc) :
    storageProfit price s ≤ constrainedStorageDualObj S E₀ E₁ ψc := by
  have hnonneg :
      0 ≤ ∑ t : Fin H, (s.energy t * ψc.nuLo t + (S - s.energy t) * ψc.nuHi t) :=
    Finset.sum_nonneg fun t _ ↦ add_nonneg
      (mul_nonneg (hs.to_isFreeStorageFeasible.energy_nonneg t) (hψ.nuLo_nonneg t))
      (mul_nonneg (sub_nonneg.mpr (hs.to_isFreeStorageFeasible.energy_le t)) (hψ.nuHi_nonneg t))
  linarith [constrainedStorage_duality_gap hH hs hψ]

/-- Exact zero-gap characterization via complementary slackness for the free-endpoint storage
problem. -/
theorem isFreeStorageCompSlack_iff_profit_eq (hs : IsFreeStorageFeasible S E₀ s)
    (hψ : IsFreeStorageDualFeasible price ψ) :
    IsFreeStorageCompSlack S s ψ ↔ storageProfit price s = freeStorageDualObj S E₀ ψ := by
  have hterm : ∀ t : Fin H,
      0 ≤ s.energy t * ψ.nuLo t + (S - s.energy t) * ψ.nuHi t := fun t ↦
    add_nonneg (mul_nonneg (hs.energy_nonneg t) (hψ.nuLo_nonneg t))
      (mul_nonneg (sub_nonneg.mpr (hs.energy_le t)) (hψ.nuHi_nonneg t))
  rw [isFreeStorageCompSlack_iff, eq_comm, ← sub_eq_zero, freeStorage_duality_gap hs hψ,
    Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ hterm t]
  have heq : (∀ t ∈ Finset.univ, s.energy t * ψ.nuLo t + (S - s.energy t) * ψ.nuHi t = 0) ↔
      (∀ t : Fin H, s.energy t * ψ.nuLo t = 0 ∧ (S - s.energy t) * ψ.nuHi t = 0) := by
    refine ⟨fun h t ↦ ?_, fun h t _ ↦ by rw [(h t).1, (h t).2, add_zero]⟩
    exact (add_eq_zero_iff_of_nonneg (mul_nonneg (hs.energy_nonneg t) (hψ.nuLo_nonneg t))
      (mul_nonneg (sub_nonneg.mpr (hs.energy_le t)) (hψ.nuHi_nonneg t))).mp
      (h t (Finset.mem_univ t))
  rw [heq, forall_and]

/-- Exact zero-gap characterization via complementary slackness for the constrained-endpoint
storage problem. -/
theorem isConstrainedStorageCompSlack_iff_profit_eq (hH : 0 < H)
    (hs : IsConstrainedStorageFeasible S E₀ E₁ s)
    (hψ : IsConstrainedStorageDualFeasible price ψc) :
    IsConstrainedStorageCompSlack S s ψc ↔
      storageProfit price s = constrainedStorageDualObj S E₀ E₁ ψc := by
  have hterm : ∀ t : Fin H,
      0 ≤ s.energy t * ψc.nuLo t + (S - s.energy t) * ψc.nuHi t := fun t ↦
    add_nonneg (mul_nonneg (hs.to_isFreeStorageFeasible.energy_nonneg t) (hψ.nuLo_nonneg t))
      (mul_nonneg (sub_nonneg.mpr (hs.to_isFreeStorageFeasible.energy_le t)) (hψ.nuHi_nonneg t))
  rw [isConstrainedStorageCompSlack_iff, isFreeStorageCompSlack_iff, eq_comm, ← sub_eq_zero,
    constrainedStorage_duality_gap hH hs hψ, Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ hterm t]
  have heq : (∀ t ∈ Finset.univ, s.energy t * ψc.nuLo t + (S - s.energy t) * ψc.nuHi t = 0) ↔
      (∀ t : Fin H, s.energy t * ψc.nuLo t = 0 ∧ (S - s.energy t) * ψc.nuHi t = 0) := by
    refine ⟨fun h t ↦ ?_, fun h t _ ↦ by rw [(h t).1, (h t).2, add_zero]⟩
    exact (add_eq_zero_iff_of_nonneg
      (mul_nonneg (hs.to_isFreeStorageFeasible.energy_nonneg t) (hψ.nuLo_nonneg t))
      (mul_nonneg (sub_nonneg.mpr (hs.to_isFreeStorageFeasible.energy_le t))
        (hψ.nuHi_nonneg t))).mp (h t (Finset.mem_univ t))
  simp only [ConstrainedStorageDual.toStorageDual_nuLo,
    ConstrainedStorageDual.toStorageDual_nuHi, heq, forall_and]

/-- Equality between primal profit and dual objective at a free-endpoint KKT pair. -/
theorem IsFreeStorageKKT.storageProfit_eq_freeStorageDualObj
    (hkkt : IsFreeStorageKKT S E₀ price s ψ) :
    storageProfit price s = freeStorageDualObj S E₀ ψ :=
  (isFreeStorageCompSlack_iff_profit_eq hkkt.to_isFreeStorageFeasible
    hkkt.to_isFreeStorageDualFeasible).mp hkkt.to_isFreeStorageCompSlack

/-- KKT sufficiency (primal optimality) for the free-endpoint storage problem. -/
theorem IsFreeStorageKKT.to_isFreeStorageOptimal (hkkt : IsFreeStorageKKT S E₀ price s ψ) :
    IsFreeStorageOptimal S E₀ price s := by
  rw [isFreeStorageOptimal_iff]
  exact ⟨hkkt.to_isFreeStorageFeasible, fun _ hs' ↦
    (freeStorage_weak_duality hs' hkkt.to_isFreeStorageDualFeasible).trans_eq
      hkkt.storageProfit_eq_freeStorageDualObj.symm⟩

/-- KKT sufficiency (dual optimality) for the free-endpoint storage problem. -/
theorem IsFreeStorageKKT.to_isFreeStorageDualOptimal (hkkt : IsFreeStorageKKT S E₀ price s ψ) :
    IsFreeStorageDualOptimal S E₀ price ψ := by
  rw [isFreeStorageDualOptimal_iff]
  exact ⟨hkkt.to_isFreeStorageDualFeasible, fun _ hψ' ↦
    hkkt.storageProfit_eq_freeStorageDualObj.symm.trans_le
      (freeStorage_weak_duality hkkt.to_isFreeStorageFeasible hψ')⟩

/-- Equality between primal profit and dual objective at a constrained-endpoint KKT pair. -/
theorem IsConstrainedStorageKKT.storageProfit_eq_constrainedStorageDualObj (hH : 0 < H)
    (hkkt : IsConstrainedStorageKKT S E₀ E₁ price s ψc) :
    storageProfit price s = constrainedStorageDualObj S E₀ E₁ ψc :=
  (isConstrainedStorageCompSlack_iff_profit_eq hH hkkt.to_isConstrainedStorageFeasible
    hkkt.to_isConstrainedStorageDualFeasible).mp hkkt.to_isConstrainedStorageCompSlack

/-- KKT sufficiency (primal optimality) for the constrained-endpoint storage problem. -/
theorem IsConstrainedStorageKKT.to_isConstrainedStorageOptimal (hH : 0 < H)
    (hkkt : IsConstrainedStorageKKT S E₀ E₁ price s ψc) :
    IsConstrainedStorageOptimal S E₀ E₁ price s := by
  rw [isConstrainedStorageOptimal_iff]
  exact ⟨hkkt.to_isConstrainedStorageFeasible, fun _ hs' ↦
    (constrainedStorage_weak_duality hH hs' hkkt.to_isConstrainedStorageDualFeasible).trans_eq
      (hkkt.storageProfit_eq_constrainedStorageDualObj hH).symm⟩

/-- KKT sufficiency (dual optimality) for the constrained-endpoint storage problem. -/
theorem IsConstrainedStorageKKT.to_isConstrainedStorageDualOptimal (hH : 0 < H)
    (hkkt : IsConstrainedStorageKKT S E₀ E₁ price s ψc) :
    IsConstrainedStorageDualOptimal S E₀ E₁ price ψc := by
  rw [isConstrainedStorageDualOptimal_iff]
  exact ⟨hkkt.to_isConstrainedStorageDualFeasible, fun _ hψ' ↦
    (hkkt.storageProfit_eq_constrainedStorageDualObj hH).symm.trans_le
      (constrainedStorage_weak_duality hH hkkt.to_isConstrainedStorageFeasible hψ')⟩

end WeakDualityAndKKT

/-! ### Standard-form LP encoding for strong duality -/

private abbrev LPCol (H : ℕ) : Type := Fin H ⊕ Fin H ⊕ Fin H ⊕ Fin H

private abbrev LPRow (H : ℕ) (endIdx : Type) : Type := Fin H ⊕ Fin H ⊕ endIdx

private def lpA (H : ℕ) {endIdx : Type} (endCoeff : endIdx → Fin H → ℝ) :
    Matrix (LPRow H endIdx) (LPCol H) ℝ := Matrix.of fun r j ↦
  match r, j with
  | .inl i, .inl t => if i = t then 1 else 0
  | .inl i, .inr (.inl t) => if i = t then 1 else 0
  | .inl _, .inr (.inr _) => 0
  | .inr (.inl i), .inl t =>
      (if i = t then (1 : ℝ) else 0) - (if (i : ℕ) = (t : ℕ) + 1 then 1 else 0)
  | .inr (.inl _), .inr (.inl _) => 0
  | .inr (.inl i), .inr (.inr (.inl t)) => if i = t then -1 else 0
  | .inr (.inl i), .inr (.inr (.inr t)) => if i = t then 1 else 0
  | .inr (.inr u), .inl t => endCoeff u t
  | .inr (.inr _), .inr _ => 0

private def lpB (H : ℕ) {endIdx : Type} (S E₀ : ℝ) (endRhs : endIdx → ℝ) :
    LPRow H endIdx → ℝ
  | .inl _ => S
  | .inr (.inl i) => if (i : ℕ) = 0 then E₀ else 0
  | .inr (.inr u) => endRhs u

private def lpC (H : ℕ) (price : Fin H → ℝ) : LPCol H → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl t)) => price t
  | .inr (.inr (.inr t)) => -price t

private lemma sum_eq_ite_mul {H : ℕ} (a : Fin H) (f : Fin H → ℝ) :
    ∑ b : Fin H, (if a = b then (1 : ℝ) else 0) * f b = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Ne.symm hba]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma sum_eq_ite_symm_mul {H : ℕ} (b : Fin H) (f : Fin H → ℝ) :
    ∑ a : Fin H, (if a = b then (1 : ℝ) else 0) * f a = f b := by
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab; simp [hab]
  · intro hb; exact False.elim (hb (Finset.mem_univ b))

private lemma sum_succ_eq_zero_of_eq_zero {H : ℕ} {i : Fin H} (hi : (i : ℕ) = 0)
    (f : Fin H → ℝ) : ∑ t : Fin H, (if (i : ℕ) = (t : ℕ) + 1 then (1 : ℝ) else 0) * f t = 0 := by
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hne : (i : ℕ) ≠ (t : ℕ) + 1 := by omega
  simp [hne]

private lemma sum_succ_eq_of_eq {H : ℕ} {i t₀ : Fin H} (h : (i : ℕ) = (t₀ : ℕ) + 1)
    (f : Fin H → ℝ) :
    ∑ t : Fin H, (if (i : ℕ) = (t : ℕ) + 1 then (1 : ℝ) else 0) * f t = f t₀ := by
  rw [Finset.sum_eq_single t₀]
  · simp [h]
  · intro t _ htt₀
    have hne : (i : ℕ) ≠ (t : ℕ) + 1 := fun heq ↦ htt₀ (Fin.ext (by omega))
    simp [hne]
  · intro ht₀; exact False.elim (ht₀ (Finset.mem_univ t₀))

private lemma sum_succ_eq_nextRho {H : ℕ} (t : Fin H) (f : Fin H → ℝ) :
    ∑ i : Fin H, (if (i : ℕ) = (t : ℕ) + 1 then (1 : ℝ) else 0) * f i = nextRho f 0 t := by
  by_cases h : (t : ℕ) + 1 < H
  · rw [nextRho_of_lt _ _ h, Finset.sum_eq_single ⟨t.1 + 1, h⟩]
    · simp
    · intro i _ hi
      have hne : (i : ℕ) ≠ (t : ℕ) + 1 := fun heq ↦ hi (Fin.ext heq)
      simp [hne]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  · rw [nextRho_of_not_lt _ _ h]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : (i : ℕ) ≠ (t : ℕ) + 1 := by omega
    simp [hne]

private lemma lpA_transpose_mulVec {H : ℕ} {endIdx : Type} [Fintype endIdx]
    (endCoeff : endIdx → Fin H → ℝ) (y : LPRow H endIdx → ℝ) :
    (∀ t, ((lpA H endCoeff)ᵀ *ᵥ y) (.inl t) =
      y (.inl t) + y (.inr (.inl t)) - nextRho (fun i ↦ y (.inr (.inl i))) 0 t +
        ∑ u : endIdx, endCoeff u t * y (.inr (.inr u))) ∧
      (∀ t, ((lpA H endCoeff)ᵀ *ᵥ y) (.inr (.inl t)) = y (.inl t)) ∧
      (∀ t, ((lpA H endCoeff)ᵀ *ᵥ y) (.inr (.inr (.inl t))) = -y (.inr (.inl t))) ∧
      (∀ t, ((lpA H endCoeff)ᵀ *ᵥ y) (.inr (.inr (.inr t))) = y (.inr (.inl t))) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩ <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, lpA, Matrix.of_apply,
      Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  · simp_rw [sub_mul, Finset.sum_sub_distrib, sum_eq_ite_symm_mul, sum_succ_eq_nextRho]
    linarith
  · exact sum_eq_ite_symm_mul t (fun i ↦ y (.inl i))
  · simp_rw [ite_mul, neg_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single t]
    · simp
    · intro i _ hit; simp [hit]
    · intro ht; exact False.elim (ht (Finset.mem_univ t))
  · exact sum_eq_ite_symm_mul t (fun i ↦ y (.inr (.inl i)))

private lemma lpB_dotProduct {H : ℕ} {endIdx : Type} [Fintype endIdx]
    (S E₀ : ℝ) (endRhs : endIdx → ℝ) (y : LPRow H endIdx → ℝ) :
    lpB H S E₀ endRhs ⬝ᵥ y =
      (∑ i : Fin H, S * y (.inl i)) + initTerm E₀ (fun i ↦ y (.inr (.inl i))) +
        ∑ u : endIdx, endRhs u * y (.inr (.inr u)) := by
  simp only [dotProduct, lpB, Fintype.sum_sum_type, initTerm_def]
  rw [← add_assoc]
  refine congrArg (· + ∑ u : endIdx, endRhs u * y (.inr (.inr u))) ?_
  refine congrArg ((∑ i : Fin H, S * y (.inl i)) + ·) ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

private lemma lpC_dotProduct {H : ℕ} (price : Fin H → ℝ) (x : LPCol H → ℝ) :
    lpC H price ⬝ᵥ x =
      ∑ t : Fin H, price t * (x (.inr (.inr (.inl t))) - x (.inr (.inr (.inr t)))) := by
  simp only [dotProduct, lpC, Fintype.sum_sum_type, zero_mul]
  rw [Finset.sum_const_zero, zero_add, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  linarith [mul_sub (price t) (x (.inr (.inr (.inl t)))) (x (.inr (.inr (.inr t))))]

private noncomputable def primalEncode {H : ℕ} (S : ℝ) (s : StorageDispatch H) : LPCol H → ℝ
  | .inl t => s.energy t
  | .inr (.inl t) => S - s.energy t
  | .inr (.inr (.inl t)) => if 0 ≤ s.charge t then s.charge t else 0
  | .inr (.inr (.inr t)) => if 0 ≤ s.charge t then 0 else -s.charge t

private def primalDecode {H : ℕ} (x : LPCol H → ℝ) : StorageDispatch H where
  charge t := x (.inr (.inr (.inl t))) - x (.inr (.inr (.inr t)))
  energy t := x (.inl t)

private lemma lpC_dotProduct_primalEncode {H : ℕ} (S : ℝ) (price : Fin H → ℝ)
    (s : StorageDispatch H) :
    lpC H price ⬝ᵥ primalEncode S s = -storageProfit price s := by
  rw [lpC_dotProduct, storageProfit_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp [primalEncode]
  split_ifs <;> linarith

private lemma lpC_dotProduct_primalDecode {H : ℕ} (price : Fin H → ℝ) (x : LPCol H → ℝ) :
    lpC H price ⬝ᵥ x = -storageProfit price (primalDecode x) := by
  rw [lpC_dotProduct, storageProfit_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp [primalDecode]
  linarith

private lemma isFreeStorageFeasible_of_lpPrimalFeasible {H : ℕ} {S E₀ : ℝ}
    {endIdx : Type} {endCoeff : endIdx → Fin H → ℝ} {endRhs : endIdx → ℝ}
    {x : LPCol H → ℝ} (hx : LinearProgramming.IsPrimalFeasible (lpA H endCoeff)
      (lpB H S E₀ endRhs) x) :
    IsFreeStorageFeasible S E₀ (primalDecode x) := by
  rw [isFreeStorageFeasible_iff]
  have hAx := hx.mulVec_eq
  have hneg (a : Fin H) :
      ∑ i : Fin H, (if a = i then (-1 : ℝ) else 0) * x (.inr (.inr (.inl i))) =
        -x (.inr (.inr (.inl a))) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia; simp [Ne.symm hia]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  refine ⟨fun t ↦ ⟨hx.nonneg (.inl t), ?_⟩, fun t ht ↦ ?_, fun t t' htt' ↦ ?_⟩
  · have hrow := congrFun hAx (.inl t)
    simp only [Matrix.mulVec, dotProduct, lpA, lpB, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, add_zero, sum_eq_ite_mul] at hrow
    dsimp [primalDecode]
    linarith [hx.nonneg (.inr (.inl t))]
  · have hrow := congrFun hAx (.inr (.inl t))
    simp only [Matrix.mulVec, dotProduct, lpA, lpB, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, zero_add, sub_mul, Finset.sum_sub_distrib,
      sum_eq_ite_mul, ht, ↓reduceIte] at hrow
    have h0 : ∑ i : Fin H, (if 0 = (i : ℕ) + 1 then (1 : ℝ) else 0) * x (.inl i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [h0, hneg t] at hrow
    dsimp [primalDecode]
    linarith
  · have hrow := congrFun hAx (.inr (.inl t'))
    have hne : (t' : ℕ) ≠ 0 := by omega
    simp only [Matrix.mulVec, dotProduct, lpA, lpB, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, zero_add, sub_mul, Finset.sum_sub_distrib,
      sum_eq_ite_mul, sum_succ_eq_of_eq htt', hne, ↓reduceIte] at hrow
    rw [hneg t'] at hrow
    dsimp [primalDecode]
    linarith

private lemma lpPrimalFeasible_of_free {H : ℕ} {S E₀ : ℝ}
    {endIdx : Type} {endCoeff : endIdx → Fin H → ℝ} {endRhs : endIdx → ℝ}
    {s : StorageDispatch H} (hs : IsFreeStorageFeasible S E₀ s)
    (hend : ∀ u : endIdx, ∑ t : Fin H, endCoeff u t * s.energy t = endRhs u) :
    LinearProgramming.IsPrimalFeasible (lpA H endCoeff) (lpB H S E₀ endRhs)
      (primalEncode S s) := by
  refine ⟨funext fun r ↦ ?_, fun j ↦ ?_⟩
  · rcases r with i | i | u
    · simp only [Matrix.mulVec, dotProduct, lpA, lpB, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, add_zero, sum_eq_ite_mul]
      dsimp [primalEncode]
      linarith
    · simp only [Matrix.mulVec, dotProduct, lpA, lpB, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add, sub_mul, Finset.sum_sub_distrib,
        sum_eq_ite_mul]
      have hneg : ∑ t : Fin H, (if i = t then (-1 : ℝ) else 0) *
          primalEncode S s (.inr (.inr (.inl t))) =
          -primalEncode S s (.inr (.inr (.inl i))) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro t _ hit; simp [Ne.symm hit]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hneg]
      have hch : primalEncode S s (.inr (.inr (.inl i))) -
          primalEncode S s (.inr (.inr (.inr i))) = s.charge i := by
        dsimp [primalEncode]; split_ifs <;> linarith
      by_cases hi : (i : ℕ) = 0
      · rw [sum_succ_eq_zero_of_eq_zero hi]
        simp only [hi, ↓reduceIte]
        dsimp [primalEncode] at hch ⊢
        linarith [hs.energy_zero hi, hch]
      · have hiPos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi
        let iPrev : Fin H := ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        have hii : (i : ℕ) = (iPrev : ℕ) + 1 := (Nat.succ_pred_eq_of_pos hiPos).symm
        rw [sum_succ_eq_of_eq hii]
        simp only [hi, ↓reduceIte]
        dsimp [primalEncode] at hch ⊢
        linarith [hs.energy_succ hii, hch]
    · simp only [Matrix.mulVec, dotProduct, lpA, lpB, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, add_zero]
      exact hend u
  · rcases j with t | t | t | t <;> dsimp [primalEncode]
    · exact hs.energy_nonneg t
    · exact sub_nonneg.mpr (hs.energy_le t)
    · split_ifs with h <;> linarith
    · split_ifs with h <;> linarith

private def freeDualDecode {H : ℕ} (y : LPRow H Empty → ℝ) : StorageDual H where
  rho t := -y (.inr (.inl t))
  nuLo t := -y (.inl t) - y (.inr (.inl t)) + nextRho (fun i ↦ y (.inr (.inl i))) 0 t
  nuHi t := -y (.inl t)

private def freeDualEncode {H : ℕ} (ψ : StorageDual H) : LPRow H Empty → ℝ
  | .inl t => -ψ.nuHi t
  | .inr (.inl t) => -ψ.rho t
  | .inr (.inr u) => Empty.elim u

private def constrainedDualDecode {H : ℕ} (y : LPRow H Unit → ℝ) : ConstrainedStorageDual H where
  rho t := -y (.inr (.inl t))
  nuLo t :=
    -y (.inl t) - y (.inr (.inl t)) + nextRho (fun i ↦ y (.inr (.inl i))) 0 t -
      (if (t : ℕ) + 1 = H then y (.inr (.inr ())) else 0)
  nuHi t := -y (.inl t)
  xi := y (.inr (.inr ()))

private def constrainedDualEncode {H : ℕ} (ψc : ConstrainedStorageDual H) : LPRow H Unit → ℝ
  | .inl t => -ψc.nuHi t
  | .inr (.inl t) => -ψc.rho t
  | .inr (.inr ()) => ψc.xi

private lemma nextRho_neg {H : ℕ} (f : Fin H → ℝ) (xiOpt : ℝ) (t : Fin H) :
    nextRho (fun i ↦ -f i) xiOpt t = -nextRho f (-xiOpt) t := by
  by_cases h : (t : ℕ) + 1 < H
  · simp [nextRho_of_lt _ _ h]
  · simp [nextRho_of_not_lt _ _ h]

private lemma sum_neg_initTerm_neg {H : ℕ} (S E₀ : ℝ) (f g : Fin H → ℝ) :
    (∑ i : Fin H, S * (-f i)) + initTerm E₀ (fun i ↦ -g i) =
      -((∑ i : Fin H, S * f i) + initTerm E₀ g) := by
  have h1 : ∑ i : Fin H, S * (-f i) = -(∑ i : Fin H, S * f i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h2 : initTerm E₀ (fun i ↦ -g i) = -initTerm E₀ g := by
    simp only [initTerm_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [h1, h2]
  ring

private lemma freeDualDecode_feasible {H : ℕ} {price : Fin H → ℝ} {y : LPRow H Empty → ℝ}
    (hy : LinearProgramming.IsDualFeasible (lpA H (Empty.elim : Empty → Fin H → ℝ))
      (lpC H price) y) :
    IsFreeStorageDualFeasible price (freeDualDecode y) := by
  obtain ⟨h1, h2, h3, h4⟩ := lpA_transpose_mulVec (Empty.elim : Empty → Fin H → ℝ) y
  rw [isFreeStorageDualFeasible_iff_nextRho]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩⟩
  · have h3t := hy.le (.inr (.inr (.inl t)))
    have h4t := hy.le (.inr (.inr (.inr t)))
    rw [h3 t] at h3t; rw [h4 t] at h4t
    dsimp [lpC, freeDualDecode] at h3t h4t ⊢
    linarith
  · dsimp [freeDualDecode]
    rw [nextRho_neg, neg_zero]
    ring
  · have h1t := hy.le (.inl t)
    rw [h1 t] at h1t
    simp only [Fintype.sum_empty, add_zero, lpC] at h1t
    dsimp [freeDualDecode]
    linarith
  · have h2t := hy.le (.inr (.inl t))
    rw [h2 t] at h2t
    dsimp [lpC, freeDualDecode] at h2t ⊢
    linarith

private lemma lpDualFeasible_freeDualEncode {H : ℕ} {price : Fin H → ℝ} {ψ : StorageDual H}
    (hψ : IsFreeStorageDualFeasible price ψ) :
    LinearProgramming.IsDualFeasible (lpA H (Empty.elim : Empty → Fin H → ℝ))
      (lpC H price) (freeDualEncode ψ) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    lpA_transpose_mulVec (Empty.elim : Empty → Fin H → ℝ) (freeDualEncode ψ)
  have hψ' := isFreeStorageDualFeasible_iff_nextRho.mp hψ
  rintro (t | t | t | t)
  · rw [h1 t]
    simp only [Fintype.sum_empty, add_zero, lpC]
    dsimp [freeDualEncode]
    rw [nextRho_neg, neg_zero]
    linarith [hψ'.2.1 t, hψ.nuLo_nonneg t]
  · rw [h2 t]; dsimp [lpC, freeDualEncode]; linarith [hψ.nuHi_nonneg t]
  · rw [h3 t]; dsimp [lpC, freeDualEncode]; linarith [hψ.rho_eq t]
  · rw [h4 t]; dsimp [lpC, freeDualEncode]; linarith [hψ.rho_eq t]

private lemma lpB_dotProduct_freeDualDecode {H : ℕ} (S E₀ : ℝ) (y : LPRow H Empty → ℝ) :
    lpB H S E₀ Empty.elim ⬝ᵥ y = -freeStorageDualObj S E₀ (freeDualDecode y) := by
  rw [lpB_dotProduct, freeStorageDualObj_def]
  simp only [Fintype.sum_empty, add_zero]
  dsimp [freeDualDecode]
  have h12 := sum_neg_initTerm_neg S E₀ (fun i ↦ y (.inl i)) (fun i ↦ y (.inr (.inl i)))
  linarith

private lemma lpB_dotProduct_freeDualEncode {H : ℕ} (S E₀ : ℝ) (ψ : StorageDual H) :
    lpB H S E₀ Empty.elim ⬝ᵥ freeDualEncode ψ = -freeStorageDualObj S E₀ ψ := by
  rw [lpB_dotProduct, freeStorageDualObj_def]
  simp only [Fintype.sum_empty, add_zero]
  dsimp [freeDualEncode]
  exact sum_neg_initTerm_neg S E₀ ψ.nuHi ψ.rho

private def endLastCoeff (H : ℕ) : Unit → Fin H → ℝ :=
  fun _ t ↦ if (t : ℕ) + 1 = H then 1 else 0

private lemma constrainedDualDecode_feasible {H : ℕ} {price : Fin H → ℝ} {y : LPRow H Unit → ℝ}
    (hy : LinearProgramming.IsDualFeasible (lpA H (endLastCoeff H)) (lpC H price) y) :
    IsConstrainedStorageDualFeasible price (constrainedDualDecode y) := by
  obtain ⟨h1, h2, h3, h4⟩ := lpA_transpose_mulVec (endLastCoeff H) y
  rw [isConstrainedStorageDualFeasible_iff_nextRho]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩⟩
  · have h3t := hy.le (.inr (.inr (.inl t)))
    have h4t := hy.le (.inr (.inr (.inr t)))
    rw [h3 t] at h3t; rw [h4 t] at h4t
    dsimp [lpC, constrainedDualDecode] at h3t h4t ⊢
    linarith
  · dsimp [constrainedDualDecode]
    by_cases ht : (t : ℕ) + 1 < H
    · have hne : (t : ℕ) + 1 ≠ H := ht.ne
      rw [nextRho_of_lt _ _ ht, nextRho_of_lt _ _ ht, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      ring
    · have heq : (t : ℕ) + 1 = H := by omega
      rw [nextRho_of_not_lt _ _ ht, nextRho_of_not_lt _ _ ht]
      simp only [heq, ↓reduceIte]
      ring
  · have h1t := hy.le (.inl t)
    rw [h1 t] at h1t
    simp only [Fintype.sum_unique, endLastCoeff, lpC] at h1t
    dsimp [constrainedDualDecode]
    split_ifs at h1t ⊢ <;> linarith
  · have h2t := hy.le (.inr (.inl t))
    rw [h2 t] at h2t
    dsimp [lpC, constrainedDualDecode] at h2t ⊢
    linarith

private lemma lpDualFeasible_constrainedDualEncode {H : ℕ} {price : Fin H → ℝ}
    {ψc : ConstrainedStorageDual H} (hψ : IsConstrainedStorageDualFeasible price ψc) :
    LinearProgramming.IsDualFeasible (lpA H (endLastCoeff H)) (lpC H price)
      (constrainedDualEncode ψc) := by
  obtain ⟨h1, h2, h3, h4⟩ := lpA_transpose_mulVec (endLastCoeff H) (constrainedDualEncode ψc)
  have hψ' := isConstrainedStorageDualFeasible_iff_nextRho.mp hψ
  rintro (t | t | t | t)
  · rw [h1 t]
    simp only [Fintype.sum_unique, endLastCoeff, lpC]
    dsimp [constrainedDualEncode]
    by_cases ht : (t : ℕ) + 1 < H
    · have hne : (t : ℕ) + 1 ≠ H := ht.ne
      rw [nextRho_of_lt _ _ ht, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      have htl := hψ'.2.1 t
      rw [nextRho_of_lt _ _ ht] at htl
      linarith [hψ.nuLo_nonneg t]
    · have heq : (t : ℕ) + 1 = H := by omega
      rw [nextRho_of_not_lt _ _ ht]
      have htl := hψ'.2.1 t
      rw [nextRho_of_not_lt _ _ ht] at htl
      simp only [heq, ↓reduceIte, one_mul]
      linarith [hψ.nuLo_nonneg t]
  · rw [h2 t]; dsimp [lpC, constrainedDualEncode]; linarith [hψ.nuHi_nonneg t]
  · rw [h3 t]; dsimp [lpC, constrainedDualEncode]; linarith [hψ.rho_eq t]
  · rw [h4 t]; dsimp [lpC, constrainedDualEncode]; linarith [hψ.rho_eq t]

private lemma lpB_dotProduct_constrainedDualDecode {H : ℕ} (S E₀ E₁ : ℝ)
    (y : LPRow H Unit → ℝ) :
    lpB H S E₀ (fun _ ↦ E₁) ⬝ᵥ y =
      -constrainedStorageDualObj S E₀ E₁ (constrainedDualDecode y) := by
  rw [lpB_dotProduct, constrainedStorageDualObj_eq_sum]
  simp only [Fintype.sum_unique]
  dsimp [constrainedDualDecode]
  have h12 := sum_neg_initTerm_neg S E₀ (fun i ↦ y (.inl i)) (fun i ↦ y (.inr (.inl i)))
  linarith

private lemma lpB_dotProduct_constrainedDualEncode {H : ℕ} (S E₀ E₁ : ℝ)
    (ψc : ConstrainedStorageDual H) :
    lpB H S E₀ (fun _ ↦ E₁) ⬝ᵥ constrainedDualEncode ψc =
      -constrainedStorageDualObj S E₀ E₁ ψc := by
  rw [lpB_dotProduct, constrainedStorageDualObj_eq_sum]
  simp only [Fintype.sum_unique]
  dsimp [constrainedDualEncode]
  have h12 := sum_neg_initTerm_neg S E₀ ψc.nuHi ψc.rho
  linarith

private lemma isConstrainedStorageFeasible_of_lpPrimalFeasible {H : ℕ} {S E₀ E₁ : ℝ}
    {x : LPCol H → ℝ} (hx : LinearProgramming.IsPrimalFeasible (lpA H (endLastCoeff H))
      (lpB H S E₀ (fun _ ↦ E₁)) x) :
    IsConstrainedStorageFeasible S E₀ E₁ (primalDecode x) := by
  rw [isConstrainedStorageFeasible_iff]
  refine ⟨isFreeStorageFeasible_of_lpPrimalFeasible hx, fun t ht ↦ ?_⟩
  have hrow := congrFun hx.mulVec_eq (.inr (.inr ()))
  simp only [Matrix.mulVec, dotProduct, lpA, lpB, Matrix.of_apply, Fintype.sum_sum_type,
    zero_mul, Finset.sum_const_zero, add_zero] at hrow
  rw [Finset.sum_eq_single t] at hrow
  · simpa [endLastCoeff, ht, primalDecode] using hrow
  · intro t' _ ht'
    have hne : (t' : ℕ) + 1 ≠ H := fun heq ↦ ht' (Fin.ext (by omega))
    simp [endLastCoeff, hne]
  · intro ht'; exact False.elim (ht' (Finset.mem_univ t))

/-! ### Strong duality and KKT optimality equivalence -/

section StrongDuality
variable {H : ℕ} {S E₀ E₁ : ℝ} {price : Fin H → ℝ} {s : StorageDispatch H}
  {ψ : StorageDual H} {ψc : ConstrainedStorageDual H}

/-- Existence of a KKT dual multiplier at any free-endpoint storage primal optimum. -/
theorem exists_isFreeStorageKKT_of_isFreeStorageOptimal
    (hs : IsFreeStorageOptimal S E₀ price s) :
    ∃ ψ, IsFreeStorageKKT S E₀ price s ψ := by
  have hxOpt : LinearProgramming.IsPrimalOptimal (lpA H (Empty.elim : Empty → Fin H → ℝ))
      (lpB H S E₀ Empty.elim) (lpC H price) (primalEncode S s) := by
    refine ⟨lpPrimalFeasible_of_free hs.to_isFreeStorageFeasible (fun u : Empty ↦ Empty.elim u),
      fun x' hx' ↦ ?_⟩
    rw [lpC_dotProduct_primalEncode, lpC_dotProduct_primalDecode]
    exact neg_le_neg (hs.le_storageProfit (isFreeStorageFeasible_of_lpPrimalFeasible hx'))
  obtain ⟨y, hy, hEq⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hxOpt
  have hψ : IsFreeStorageDualFeasible price (freeDualDecode y) := freeDualDecode_feasible hy
  rw [lpB_dotProduct_freeDualDecode, lpC_dotProduct_primalEncode, neg_inj] at hEq
  have hcs : IsFreeStorageCompSlack S s (freeDualDecode y) :=
    (isFreeStorageCompSlack_iff_profit_eq hs.to_isFreeStorageFeasible hψ).mpr hEq.symm
  refine ⟨freeDualDecode y, ?_⟩
  rw [isFreeStorageKKT_iff]
  exact ⟨hs.to_isFreeStorageFeasible, hψ, hcs⟩

/-- Existence of a dual optimum achieving zero duality gap from a free-endpoint primal optimum. -/
theorem exists_isFreeStorageDualOptimal_of_isFreeStorageOptimal
    (hs : IsFreeStorageOptimal S E₀ price s) :
    ∃ ψ, IsFreeStorageDualOptimal S E₀ price ψ ∧
      storageProfit price s = freeStorageDualObj S E₀ ψ := by
  obtain ⟨ψ, hkkt⟩ := exists_isFreeStorageKKT_of_isFreeStorageOptimal hs
  exact ⟨ψ, hkkt.to_isFreeStorageDualOptimal, hkkt.storageProfit_eq_freeStorageDualObj⟩

/-- Existence of a KKT primal dispatch at any free-endpoint storage dual optimum. -/
theorem exists_isFreeStorageKKT_of_isFreeStorageDualOptimal
    (hψ : IsFreeStorageDualOptimal S E₀ price ψ) :
    ∃ s, IsFreeStorageKKT S E₀ price s ψ := by
  have hyOpt : LinearProgramming.IsDualOptimal (lpA H (Empty.elim : Empty → Fin H → ℝ))
      (lpB H S E₀ Empty.elim) (lpC H price) (freeDualEncode ψ) := by
    refine ⟨lpDualFeasible_freeDualEncode hψ.to_isFreeStorageDualFeasible, fun y' hy' ↦ ?_⟩
    rw [lpB_dotProduct_freeDualDecode, lpB_dotProduct_freeDualEncode]
    exact neg_le_neg (hψ.le_freeStorageDualObj (freeDualDecode_feasible hy'))
  obtain ⟨x, hx, hEq⟩ := LinearProgramming.exists_isPrimalFeasible_of_isDualOptimal hyOpt
  have hs : IsFreeStorageFeasible S E₀ (primalDecode x) :=
    isFreeStorageFeasible_of_lpPrimalFeasible hx
  rw [lpC_dotProduct_primalDecode, lpB_dotProduct_freeDualEncode, neg_inj] at hEq
  have hcs : IsFreeStorageCompSlack S (primalDecode x) ψ :=
    (isFreeStorageCompSlack_iff_profit_eq hs hψ.to_isFreeStorageDualFeasible).mpr hEq
  refine ⟨primalDecode x, ?_⟩
  rw [isFreeStorageKKT_iff]
  exact ⟨hs, hψ.to_isFreeStorageDualFeasible, hcs⟩

/-- Equivalence between KKT conditions and joint primal–dual optimality for free-endpoint
storage profit maximization. -/
theorem isFreeStorageKKT_iff_optimal :
    IsFreeStorageKKT S E₀ price s ψ ↔
      IsFreeStorageOptimal S E₀ price s ∧ IsFreeStorageDualOptimal S E₀ price ψ := by
  refine ⟨fun hkkt ↦ ⟨hkkt.to_isFreeStorageOptimal, hkkt.to_isFreeStorageDualOptimal⟩,
      fun ⟨hs, hψ⟩ ↦ ?_⟩
  obtain ⟨ψ', hkkt'⟩ := exists_isFreeStorageKKT_of_isFreeStorageOptimal hs
  have hle1 : storageProfit price s ≤ freeStorageDualObj S E₀ ψ :=
    freeStorage_weak_duality hs.to_isFreeStorageFeasible hψ.to_isFreeStorageDualFeasible
  have hle2 : freeStorageDualObj S E₀ ψ ≤ storageProfit price s := by
    rw [hkkt'.storageProfit_eq_freeStorageDualObj]
    exact hψ.le_freeStorageDualObj hkkt'.to_isFreeStorageDualFeasible
  have hcs : IsFreeStorageCompSlack S s ψ :=
    (isFreeStorageCompSlack_iff_profit_eq hs.to_isFreeStorageFeasible
      hψ.to_isFreeStorageDualFeasible).mpr (le_antisymm hle1 hle2)
  rw [isFreeStorageKKT_iff]
  exact ⟨hs.to_isFreeStorageFeasible, hψ.to_isFreeStorageDualFeasible, hcs⟩

/-- Existence of a KKT dual multiplier at any constrained-endpoint storage primal optimum. -/
theorem exists_isConstrainedStorageKKT_of_isConstrainedStorageOptimal (hH : 0 < H)
    (hs : IsConstrainedStorageOptimal S E₀ E₁ price s) :
    ∃ ψc, IsConstrainedStorageKKT S E₀ E₁ price s ψc := by
  have hxOpt : LinearProgramming.IsPrimalOptimal (lpA H (endLastCoeff H))
      (lpB H S E₀ (fun _ ↦ E₁)) (lpC H price) (primalEncode S s) := by
    refine ⟨lpPrimalFeasible_of_free hs.to_isConstrainedStorageFeasible.to_isFreeStorageFeasible
        fun _ ↦ ?_, fun x' hx' ↦ ?_⟩
    · let tLast : Fin H := ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩
      rw [Finset.sum_eq_single tLast]
      · simp [endLastCoeff, tLast, Nat.sub_add_cancel hH,
          hs.to_isConstrainedStorageFeasible.energy_last (t := tLast) (Nat.sub_add_cancel hH)]
      · intro t _ ht
        have hne : (t : ℕ) + 1 ≠ H := fun heq ↦ ht (Fin.ext (by dsimp [tLast]; omega))
        simp [endLastCoeff, hne]
      · intro ht; exact False.elim (ht (Finset.mem_univ _))
    · rw [lpC_dotProduct_primalEncode, lpC_dotProduct_primalDecode]
      exact neg_le_neg (hs.le_storageProfit (isConstrainedStorageFeasible_of_lpPrimalFeasible hx'))
  obtain ⟨y, hy, hEq⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hxOpt
  have hψ : IsConstrainedStorageDualFeasible price (constrainedDualDecode y) :=
    constrainedDualDecode_feasible hy
  rw [lpB_dotProduct_constrainedDualDecode, lpC_dotProduct_primalEncode, neg_inj] at hEq
  have hcs : IsConstrainedStorageCompSlack S s (constrainedDualDecode y) :=
    (isConstrainedStorageCompSlack_iff_profit_eq hH
      hs.to_isConstrainedStorageFeasible hψ).mpr hEq.symm
  refine ⟨constrainedDualDecode y, ?_⟩
  rw [isConstrainedStorageKKT_iff]
  exact ⟨hs.to_isConstrainedStorageFeasible, hψ, hcs⟩

/-- Existence of a dual optimum achieving zero duality gap from a constrained-endpoint primal
optimum. -/
theorem exists_isConstrainedStorageDualOptimal_of_isConstrainedStorageOptimal (hH : 0 < H)
    (hs : IsConstrainedStorageOptimal S E₀ E₁ price s) :
    ∃ ψc, IsConstrainedStorageDualOptimal S E₀ E₁ price ψc ∧
      storageProfit price s = constrainedStorageDualObj S E₀ E₁ ψc := by
  obtain ⟨ψc, hkkt⟩ := exists_isConstrainedStorageKKT_of_isConstrainedStorageOptimal hH hs
  exact ⟨ψc, hkkt.to_isConstrainedStorageDualOptimal hH,
    hkkt.storageProfit_eq_constrainedStorageDualObj hH⟩

/-- Existence of a KKT primal dispatch at any constrained-endpoint storage dual optimum. -/
theorem exists_isConstrainedStorageKKT_of_isConstrainedStorageDualOptimal (hH : 0 < H)
    (hψ : IsConstrainedStorageDualOptimal S E₀ E₁ price ψc) :
    ∃ s, IsConstrainedStorageKKT S E₀ E₁ price s ψc := by
  have hyOpt : LinearProgramming.IsDualOptimal (lpA H (endLastCoeff H))
      (lpB H S E₀ (fun _ ↦ E₁)) (lpC H price) (constrainedDualEncode ψc) := by
    refine ⟨lpDualFeasible_constrainedDualEncode hψ.to_isConstrainedStorageDualFeasible,
        fun y' hy' ↦ ?_⟩
    rw [lpB_dotProduct_constrainedDualDecode, lpB_dotProduct_constrainedDualEncode]
    exact neg_le_neg (hψ.le_constrainedStorageDualObj (constrainedDualDecode_feasible hy'))
  obtain ⟨x, hx, hEq⟩ := LinearProgramming.exists_isPrimalFeasible_of_isDualOptimal hyOpt
  have hs : IsConstrainedStorageFeasible S E₀ E₁ (primalDecode x) :=
    isConstrainedStorageFeasible_of_lpPrimalFeasible hx
  rw [lpC_dotProduct_primalDecode, lpB_dotProduct_constrainedDualEncode, neg_inj] at hEq
  have hcs : IsConstrainedStorageCompSlack S (primalDecode x) ψc :=
    (isConstrainedStorageCompSlack_iff_profit_eq hH hs
      hψ.to_isConstrainedStorageDualFeasible).mpr hEq
  refine ⟨primalDecode x, ?_⟩
  rw [isConstrainedStorageKKT_iff]
  exact ⟨hs, hψ.to_isConstrainedStorageDualFeasible, hcs⟩

/-- Equivalence between KKT conditions and joint primal–dual optimality for constrained-endpoint
storage profit maximization. -/
theorem isConstrainedStorageKKT_iff_optimal (hH : 0 < H) :
    IsConstrainedStorageKKT S E₀ E₁ price s ψc ↔
      IsConstrainedStorageOptimal S E₀ E₁ price s ∧
        IsConstrainedStorageDualOptimal S E₀ E₁ price ψc := by
  refine ⟨fun hkkt ↦ ⟨hkkt.to_isConstrainedStorageOptimal hH,
      hkkt.to_isConstrainedStorageDualOptimal hH⟩, fun ⟨hs, hψ⟩ ↦ ?_⟩
  obtain ⟨ψc', hkkt'⟩ := exists_isConstrainedStorageKKT_of_isConstrainedStorageOptimal hH hs
  have hle1 : storageProfit price s ≤ constrainedStorageDualObj S E₀ E₁ ψc :=
    constrainedStorage_weak_duality hH hs.to_isConstrainedStorageFeasible
      hψ.to_isConstrainedStorageDualFeasible
  have hle2 : constrainedStorageDualObj S E₀ E₁ ψc ≤ storageProfit price s := by
    rw [hkkt'.storageProfit_eq_constrainedStorageDualObj hH]
    exact hψ.le_constrainedStorageDualObj hkkt'.to_isConstrainedStorageDualFeasible
  have hcs : IsConstrainedStorageCompSlack S s ψc :=
    (isConstrainedStorageCompSlack_iff_profit_eq hH hs.to_isConstrainedStorageFeasible
      hψ.to_isConstrainedStorageDualFeasible).mpr (le_antisymm hle1 hle2)
  rw [isConstrainedStorageKKT_iff]
  exact ⟨hs.to_isConstrainedStorageFeasible, hψ.to_isConstrainedStorageDualFeasible, hcs⟩

end StrongDuality

end Papers.arxiv_2210_05305
