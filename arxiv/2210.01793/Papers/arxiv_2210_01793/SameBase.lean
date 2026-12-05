module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Martinian, Andrés R. Vindas-Meléndez,
   "On the critical group of hinge graphs", arXiv:2210.01793, https://arxiv.org/abs/2210.01793.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2210_01793.CoreReduction

import Mathlib.Algebra.Module.ZMod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2210_01793.DivisorArithmetic

/-!
# Critical Group Structure of Hinge Graphs with Identical Base Shapes

This module formalizes the order, divisor-order formulas, torsion linear independence,
non-cyclicity, and explicit invariant-factor decomposition of the critical group of
`sameBaseHingeGraph k n` for *On the critical group of hinge graphs* (`arXiv:2210.01793v3`)
by Aren Martinian and Andrés R. Vindas-Meléndez, proved under standard Lean axioms:

1. **Order and spanning-tree recurrence (`spanningTreeCount_sameBaseHingeGraph_succ`,
   `natCard_criticalGroup_sameBaseHingeGraph_two`,
   `natCard_criticalGroup_sameBaseHingeGraph_of_one_le`,
   `natCard_criticalGroup_sameBaseHingeGraph`)**:
   `S(n + 1) = (k - 1) S(n) + (k - 1)^n`, base case `k^2 - 1`, and
   `|K(H_{k,n})| = (k - 1)^{n - 2} (k - 1) (k + n - 1)`.
2. **Orders of special divisors (`sameBaseDeltaFiringVec`, `sameBaseEpsilonFiringVec`,
   `addOrderOf_sameBase_hingeEtaDiv`, `addOrderOf_sameBase_hingeDeltaDiv`,
   `addOrderOf_sameBase_hingeEpsilonDiv`, `orders_of_sameBase_divisors`)**:
   consecutive chip-firing potentials establishing orders `k - 1`, `k + n - 1`, and
   `(k - 1) (k + n - 1)`.
3. **`ℤ/(k - 1)ℤ`-independence (`divisorEquiv_sum_sameBase_hingeEtaAdj_zero_iff`,
   `eq_zero_of_divisorEquiv_sum_sameBase_hingeEtaAdj_of_bounds`, `sameBaseEtaComboHom`,
   `sameBaseEtaComboHom_injective`, `sameBaseEtaTorsionFamily`,
   `linearIndependent_sameBaseEtaTorsionFamily`, `sum_cyclic_hingeEta_eq_zero`)**.
4. **Rank lower bound and non-cyclicity (`rank_criticalGroup_sameBaseHingeGraph_ge`,
   `not_isAddCyclic_criticalGroup_sameBaseHingeGraph`)**.
5. **Explicit critical group structure (`sameBaseGenHom`, `sameBaseCriticalGroupEquivFactored`,
   `sameBaseCriticalGroupEquiv`, `invariantFactors_criticalGroup_sameBaseHingeGraph`,
   `rank_criticalGroup_sameBaseHingeGraph`)**.

## Main declarations

* `Papers.«arxiv-2210.01793».spanningTreeCount_sameBaseHingeGraph_succ`,
  `Papers.«arxiv-2210.01793».natCard_criticalGroup_sameBaseHingeGraph`.
* `Papers.«arxiv-2210.01793».sameBaseDeltaFiringVec`,
  `Papers.«arxiv-2210.01793».sameBaseEpsilonFiringVec`,
  `Papers.«arxiv-2210.01793».orders_of_sameBase_divisors`.
* `Papers.«arxiv-2210.01793».divisorEquiv_sum_sameBase_hingeEtaAdj_zero_iff`,
  `Papers.«arxiv-2210.01793».sameBaseEtaComboHom_injective`,
  `Papers.«arxiv-2210.01793».linearIndependent_sameBaseEtaTorsionFamily`,
  `Papers.«arxiv-2210.01793».not_isAddCyclic_criticalGroup_sameBaseHingeGraph`.
* `Papers.«arxiv-2210.01793».sameBaseCriticalGroupEquivFactored`,
  `Papers.«arxiv-2210.01793».sameBaseCriticalGroupEquiv`,
  `Papers.«arxiv-2210.01793».invariantFactors_criticalGroup_sameBaseHingeGraph`,
  `Papers.«arxiv-2210.01793».rank_criticalGroup_sameBaseHingeGraph`.

## Source correspondence

* Section 3 of `arXiv:2210.01793v3` (`arxiv.tex:386-690`):
  - Theorem 3.1 (`\label{thm:order}`, `arxiv.tex:391-453`), Figures 2–3 (`arxiv.tex:403-429`):
    `card_hingeVertex_sameBase_succ`, `card_edgeFinset_sameBaseHingeGraph_succ`,
    `spanningTreeCount_sameBaseHingeGraph_succ`, `natCard_criticalGroup_sameBaseHingeGraph_two`,
    `natCard_criticalGroup_sameBaseHingeGraph_of_one_le`,
    `natCard_criticalGroup_sameBaseHingeGraph`.
  - Proposition 3.3 (`\label{lemma:order_of_divisors}`, `arxiv.tex:458-619`), Figures 4–10:
    `sameBaseDeltaFiringVec`, `chipFire_sameBaseDeltaFiringVec`, `sameBaseEpsilonFiringVec`,
    `chipFire_sameBaseEpsilonFiringVec`, `addOrderOf_sameBase_hingeEtaDiv`,
    `addOrderOf_sameBase_hingeDeltaDiv`, `addOrderOf_sameBase_hingeEpsilonDiv`,
    `orders_of_sameBase_divisors`.
  - Lemma 3.4 (`\label{lemma:eta_basis}`, `arxiv.tex:629-646`) and Figure 11
    (`arxiv.tex:648-653`):
    `divisorEquiv_sum_sameBase_hingeEtaAdj_zero_iff`,
    `eq_zero_of_divisorEquiv_sum_sameBase_hingeEtaAdj_of_bounds`, `sameBaseEtaComboHom`,
    `sameBaseEtaComboHom_injective`, `sameBaseEtaTorsionFamily`,
    `linearIndependent_sameBaseEtaTorsionFamily`, `sum_cyclic_hingeEta_eq_zero`.
  - Corollary 3.5 (`arxiv.tex:655-661`): `rank_criticalGroup_sameBaseHingeGraph_ge`,
    `not_isAddCyclic_criticalGroup_sameBaseHingeGraph`.
  - Theorem 3.6 (`\label{thm:critical_group}`, `arxiv.tex:675-690`): `sameBaseGenHom`,
    `sameBaseCriticalGroupEquivFactored`, `sameBaseCriticalGroupEquiv`,
    `invariantFactors_criticalGroup_sameBaseHingeGraph`,
    `rank_criticalGroup_sameBaseHingeGraph`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_01793

open Finset Matrix SimpleGraph

/-- Local `Finite` instance for hinge graph critical groups. -/
local instance instFiniteHingeCriticalGroup {n : ℕ} (k : Fin n → ℕ) :
    Finite (hingeGraph k).criticalGroup :=
  (hingeGraph k).finite_criticalGroup

/-- Local `ZMod m`-module instance on `m`-torsion subgroups. -/
local instance instModuleZModTorsionBy {A : Type*} [AddCommGroup A] (m : ℕ) :
    Module (ZMod m) (AddSubgroup.torsionBy A (m : ℤ)) :=
  AddSubgroup.torsionBy.zmodModule

/-! ### 1. Critical Group Order and Spanning-Tree Recurrence -/

/-- Adding an `(n + 1)`-st copy of a `k`-cycle increases the vertex count by `k - 2`. -/
theorem card_hingeVertex_sameBase_succ (k n : ℕ) :
    Fintype.card (HingeVertex (fun _ : Fin (n + 1) ↦ k)) =
      Fintype.card (HingeVertex (fun _ : Fin n ↦ k)) + (k - 2) := by
  simp only [card_hingeVertex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Adding an `(n + 1)`-st copy of a `k`-cycle (`3 ≤ k`) increases the edge count by `k - 1`. -/
theorem card_edgeFinset_sameBaseHingeGraph_succ {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    (sameBaseHingeGraph k (n + 1)).edgeFinset.card =
      (sameBaseHingeGraph k n).edgeFinset.card + (k - 1) := by
  rw [card_edgeFinset_hingeGraph (fun _ ↦ hk), card_edgeFinset_hingeGraph (fun _ ↦ hk)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- Recursive spanning-tree identity for `sameBaseHingeGraph` when attaching a `k`-cycle. -/
theorem spanningTreeCount_sameBaseHingeGraph_succ {k n : ℕ} (hk : 3 ≤ k) :
    (sameBaseHingeGraph k (n + 1)).spanningTreeCount =
      (k - 1) * (sameBaseHingeGraph k n).spanningTreeCount + (k - 1) ^ n := by
  have hsnoc : Fin.snoc (α := fun _ : Fin (n + 1) ↦ ℕ) (fun _ : Fin n ↦ k) k =
      fun _ : Fin (n + 1) ↦ k := by
    ext j; rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · exact Fin.snoc_castSucc _ _ _
    · exact Fin.snoc_last _ _
  have hstep := spanningTreeCount_hingeGraph_snoc (k := fun _ : Fin n ↦ k) (m := k)
    (fun _ ↦ hk) hk
  rw [hsnoc] at hstep; simpa using hstep

/-- Order of the critical group of `sameBaseHingeGraph k n` for `3 ≤ k` and `1 ≤ n`. -/
theorem natCard_criticalGroup_sameBaseHingeGraph_of_one_le {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    Nat.card (sameBaseHingeGraph k n).criticalGroup = (k - 1) ^ (n - 1) * (k + n - 1) := by
  rw [(hingeGraph_connected (fun _ : Fin n ↦ k)).natCard_criticalGroup_eq_spanningTreeCount,
    spanningTreeCount_sameBaseHingeGraph hk hn]

/-- Base-case critical group order for two identical `k`-cycles (`n = 2`, `3 ≤ k`). -/
theorem natCard_criticalGroup_sameBaseHingeGraph_two {k : ℕ} (hk : 3 ≤ k) :
    Nat.card (sameBaseHingeGraph k 2).criticalGroup = k ^ 2 - 1 := by
  rw [natCard_criticalGroup_sameBaseHingeGraph_of_one_le hk (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  have hsq : (m + 3) ^ 2 = (m + 2) * (m + 4) + 1 := by ring
  rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one, show m + 3 - 1 = m + 2 by omega,
    show m + 3 + 2 - 1 = m + 4 by omega]; omega

/-- Inductive critical group order formula for `sameBaseHingeGraph k n` (`3 ≤ k`, `2 ≤ n`). -/
theorem natCard_criticalGroup_sameBaseHingeGraph {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    Nat.card (sameBaseHingeGraph k n).criticalGroup =
      (k - 1) ^ (n - 2) * (k - 1) * (k + n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero =>
    rw [natCard_criticalGroup_sameBaseHingeGraph_two hk]
    obtain ⟨c, rfl⟩ : ∃ c : ℕ, k = c + 3 := ⟨k - 3, by omega⟩
    have hsq : (c + 3) ^ 2 = 1 * (c + 2) * (c + 4) + 1 := by ring
    simp only [Nat.add_sub_cancel, pow_zero, show c + 3 - 1 = c + 2 by omega,
      show c + 3 + 2 - 1 = c + 4 by omega]; omega
  | succ m ih =>
    rw [(hingeGraph_connected _).natCard_criticalGroup_eq_spanningTreeCount,
      spanningTreeCount_sameBaseHingeGraph_succ hk,
      ← (hingeGraph_connected _).natCard_criticalGroup_eq_spanningTreeCount, ih (by omega)]
    obtain ⟨c, rfl⟩ : ∃ c : ℕ, k = c + 3 := ⟨k - 3, by omega⟩
    have hstep : (c + 2) * ((c + 2) ^ m * (c + 2) * (c + m + 4)) + (c + 2) ^ (m + 2) =
        (c + 2) ^ (m + 1) * (c + 2) * (c + m + 5) := by simp only [pow_succ]; ring
    simpa [Nat.add_sub_cancel, show c + 3 - 1 = c + 2 by omega,
      show c + 3 + (m + 2) - 1 = c + m + 4 by omega,
      show c + 3 + (m + 1 + 2) - 1 = c + m + 5 by omega] using hstep

/-! ### 2. Consecutive Firing Potentials and Orders of Special Divisors -/

private lemma gcd_natAbs_eq_one_of_exists_unit {V : Type*} [Fintype V] {r : V → ℤ}
    (h : ∃ v : V, (r v).natAbs = 1) : Finset.univ.gcd (fun v ↦ (r v).natAbs) = 1 := by
  obtain ⟨v, hv⟩ := h; exact Nat.dvd_one.mp (hv ▸ Finset.gcd_dvd (Finset.mem_univ v))

private lemma addOrderOf_toCriticalGroup_eq_of_chipFire_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {D : degZeroDivisors V} {m : ℕ} {r : V → ℤ} {v₀ : V}
    (hfire : G.chipFire ((m : ℤ) • D.1) r = 0) (hr0 : r v₀ = 0)
    (hgcd : Finset.univ.gcd (fun v ↦ (r v).natAbs) = 1) :
    addOrderOf (hG.toCriticalGroup D) = m := by
  set d := addOrderOf (hG.toCriticalGroup D)
  obtain ⟨q, hmq⟩ : d ∣ m :=
    (hG.dvd_iff_nsmul_divisorEquiv_zero D).mpr ((G.divisorEquiv_iff _ _).mpr ⟨r, hfire⟩)
  obtain ⟨s, hs⟩ := (G.divisorEquiv_iff _ _).mp
    ((hG.dvd_iff_nsmul_divisorEquiv_zero D).mp dvd_rfl)
  have hLs : G.lapMatrix ℤ *ᵥ s = (d : ℤ) • D.1 :=
    (sub_eq_zero.mp (G.chipFire_def ((d : ℤ) • D.1) s ▸ hs)).symm
  have hLr : G.lapMatrix ℤ *ᵥ r = (m : ℤ) • D.1 :=
    (sub_eq_zero.mp (G.chipFire_def ((m : ℤ) • D.1) r ▸ hfire)).symm
  have hdiff : G.lapMatrix ℤ *ᵥ (r - (q : ℤ) • s) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hLr, hLs, smul_smul, ← Nat.cast_mul,
      mul_comm q d, ← hmq, sub_self]
  obtain ⟨c, hc⟩ := hG.lapMatrix_mulVec_eq_zero_iff.mp hdiff
  have hq_dvd_gcd : q ∣ Finset.univ.gcd (fun v ↦ (r v + -c).natAbs) :=
    Finset.dvd_gcd fun v _ ↦ by
      have hv := congrFun hc v; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv
      rw [show r v + -c = (q : ℤ) * s v by linarith, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_right q (s v).natAbs
  rw [gcd_shift_const_eq_one_of_zero_entry hr0 hgcd (-c)] at hq_dvd_gcd
  rw [Nat.dvd_one.mp hq_dvd_gcd, mul_one] at hmq; exact hmq.symm

/-- Consecutive chip-firing potential annihilating `(k + n - 1) • hingeDelta` on
`sameBaseHingeGraph k n`. -/
def sameBaseDeltaFiringVec (k n : ℕ) : HingeVertex (fun _ : Fin n ↦ k) → ℤ :=
  (k - 1 : ℤ) • Pi.single hingeX 1 + ∑ j : Fin n, consecutiveFiringVec (fun _ ↦ k) j

/-- Definitional equation for `sameBaseDeltaFiringVec`. -/
theorem sameBaseDeltaFiringVec_def (k n : ℕ) :
    sameBaseDeltaFiringVec k n =
      (k - 1 : ℤ) • Pi.single hingeX 1 + ∑ j : Fin n, consecutiveFiringVec (fun _ ↦ k) j := by rfl

/-- `sameBaseDeltaFiringVec k n` takes value `k - 1` at `hingeX`. -/
@[simp] theorem sameBaseDeltaFiringVec_hingeX (k n : ℕ) :
    sameBaseDeltaFiringVec k n hingeX = (k : ℤ) - 1 := by
  simp [sameBaseDeltaFiringVec_def, Finset.sum_apply]

/-- `sameBaseDeltaFiringVec k n` vanishes at `hingeY`. -/
@[simp] theorem sameBaseDeltaFiringVec_hingeY (k n : ℕ) :
    sameBaseDeltaFiringVec k n hingeY = 0 := by
  simp [sameBaseDeltaFiringVec_def, Finset.sum_apply]

/-- Evaluation of `sameBaseDeltaFiringVec k n` on internal cycle vertices. -/
@[simp] theorem sameBaseDeltaFiringVec_cycleInternal (k n : ℕ) (i : Fin n) (s : Fin (k - 2)) :
    sameBaseDeltaFiringVec k n (cycleInternal i s) = (k - 2 - s.val : ℤ) := by
  simp only [sameBaseDeltaFiringVec_def, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_of_ne (show cycleInternal (k := fun _ : Fin n ↦ k) i s ≠ hingeX by simp),
    smul_zero, zero_add, Finset.sum_apply, consecutiveFiringVec_cycleInternal]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

private lemma lapMatrix_mulVec_single_hingeX {k n : ℕ} (hk : 3 ≤ k) :
    (sameBaseHingeGraph k n).lapMatrix ℤ *ᵥ Pi.single hingeX 1 =
      (n + 1 : ℤ) • Pi.single hingeX 1 - Pi.single hingeY 1 -
        ∑ j : Fin n, Pi.single (firstInternal (k := fun _ : Fin n ↦ k) j hk) 1 := by
  let eX : HingeVertex (fun _ : Fin n ↦ k) → ℤ := Pi.single hingeX 1
  let eF : Fin n → HingeVertex (fun _ : Fin n ↦ k) → ℤ :=
    fun j ↦ Pi.single (firstInternal (k := fun _ : Fin n ↦ k) j hk) 1
  change (sameBaseHingeGraph k n).lapMatrix ℤ *ᵥ eX =
    (n + 1 : ℤ) • eX - Pi.single hingeY 1 - ∑ j : Fin n, eF j
  ext w; rw [SimpleGraph.lapMatrix_mulVec_apply]
  rcases w with ((_ | _) | ⟨i, s⟩)
  · rw [degree_hingeX (fun _ ↦ hk), neighborFinset_hingeX (fun _ ↦ hk)]
    simp [eX, eF, Finset.sum_apply]
  · rw [neighborFinset_hingeY (fun _ ↦ hk), Finset.sum_insert (by simp)]
    simp [eX, eF, Finset.sum_apply]
  · simp only [eX, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
      Pi.single_eq_of_ne (show cycleInternal (k := fun _ : Fin n ↦ k) i s ≠ hingeX by simp),
      Pi.single_eq_of_ne (show cycleInternal (k := fun _ : Fin n ↦ k) i s ≠ hingeY by simp),
      mul_zero, smul_zero, sub_zero, zero_sub]
    by_cases hs0 : s.val = 0
    · have hw : (Sum.inr ⟨i, s⟩ : HingeVertex (fun _ : Fin n ↦ k)) = firstInternal i hk := by
        rw [firstInternal_def]; congr 2; exact Fin.ext hs0
      have hmem : hingeX ∈ (sameBaseHingeGraph k n).neighborFinset (cycleInternal i s) := by
        simp [hs0]
      rw [Finset.sum_eq_single hingeX (fun u _ hne ↦ Pi.single_eq_of_ne hne 1)
        (fun hnot ↦ absurd hmem hnot), hw,
        Finset.sum_eq_single i (fun j _ hji ↦ by simp [eF, hji.symm])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [eF]
    · have hnot : hingeX ∉ (sameBaseHingeGraph k n).neighborFinset (cycleInternal i s) := by
        simp [hs0]
      have hsum1 : ∑ u ∈ (sameBaseHingeGraph k n).neighborFinset (cycleInternal i s),
          (Pi.single hingeX (1 : ℤ) : HingeVertex (fun _ : Fin n ↦ k) → ℤ) u = 0 :=
        Finset.sum_eq_zero fun u hu ↦
          Pi.single_eq_of_ne (fun heq : u = hingeX ↦ by subst heq; exact hnot hu) 1
      have hsum2 : ∑ j : Fin n, eF j (cycleInternal i s) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Pi.single_eq_of_ne (fun heq ↦ by
          rw [firstInternal_def] at heq
          exact hs0 (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).2))) 1
      rw [hsum1, hsum2, neg_zero]

/-- Laplacian action of `sameBaseHingeGraph k n` on `sameBaseDeltaFiringVec k n`. -/
theorem lapMatrix_mulVec_sameBaseDeltaFiringVec {k n : ℕ} (hk : 3 ≤ k) :
    (sameBaseHingeGraph k n).lapMatrix ℤ *ᵥ sameBaseDeltaFiringVec k n =
      ((k : ℤ) + n - 1) • hingeDelta (fun _ : Fin n ↦ k) := by
  rw [sameBaseDeltaFiringVec_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    lapMatrix_mulVec_single_hingeX hk]
  have hsum : (sameBaseHingeGraph k n).lapMatrix ℤ *ᵥ
      (∑ j : Fin n, consecutiveFiringVec (fun _ : Fin n ↦ k) j) =
      ∑ j : Fin n, (sameBaseHingeGraph k n).lapMatrix ℤ *ᵥ
        consecutiveFiringVec (fun _ : Fin n ↦ k) j := by
    simpa only [Matrix.mulVecLin_apply] using
      map_sum ((sameBaseHingeGraph k n).lapMatrix ℤ).mulVecLin
        (fun j : Fin n ↦ consecutiveFiringVec (fun _ : Fin n ↦ k) j) Finset.univ
  rw [hsum]; simp only [lapMatrix_mulVec_consecutiveFiringVec (fun _ : Fin n ↦ k) _ hk]
  ext v
  simp only [hingeDelta_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum]; ring

/-- Firing `sameBaseDeltaFiringVec k n` transforms `((k + n - 1 : ℕ) : ℤ) • hingeDelta` into `0`. -/
theorem chipFire_sameBaseDeltaFiringVec {k n : ℕ} (hk : 3 ≤ k) :
    (sameBaseHingeGraph k n).chipFire (((k + n - 1 : ℕ) : ℤ) • hingeDelta (fun _ : Fin n ↦ k))
      (sameBaseDeltaFiringVec k n) = 0 := by
  rw [SimpleGraph.chipFire_def, lapMatrix_mulVec_sameBaseDeltaFiringVec hk,
    show ((k + n - 1 : ℕ) : ℤ) = (k : ℤ) + n - 1 by omega, sub_self]

/-- Consecutive chip-firing potential annihilating `((k - 1) * (k + n - 1)) • hingeEpsilon` on
`sameBaseHingeGraph k n`. -/
def sameBaseEpsilonFiringVec (k n : ℕ) (i : Fin n) : HingeVertex (fun _ : Fin n ↦ k) → ℤ :=
  (k + n - 1 : ℤ) • consecutiveFiringVec (fun _ ↦ k) i - sameBaseDeltaFiringVec k n

/-- Definitional equation for `sameBaseEpsilonFiringVec`. -/
theorem sameBaseEpsilonFiringVec_def (k n : ℕ) (i : Fin n) :
    sameBaseEpsilonFiringVec k n i =
      (k + n - 1 : ℤ) • consecutiveFiringVec (fun _ ↦ k) i - sameBaseDeltaFiringVec k n := by rfl

/-- `sameBaseEpsilonFiringVec k n i` takes value `-(k - 1)` at `hingeX`. -/
@[simp] theorem sameBaseEpsilonFiringVec_hingeX (k n : ℕ) (i : Fin n) :
    sameBaseEpsilonFiringVec k n i hingeX = -((k : ℤ) - 1) := by simp [sameBaseEpsilonFiringVec_def]

/-- `sameBaseEpsilonFiringVec k n i` vanishes at `hingeY`. -/
@[simp] theorem sameBaseEpsilonFiringVec_hingeY (k n : ℕ) (i : Fin n) :
    sameBaseEpsilonFiringVec k n i hingeY = 0 := by simp [sameBaseEpsilonFiringVec_def]

/-- Evaluation of `sameBaseEpsilonFiringVec k n i` on internal cycle vertices. -/
@[simp] theorem sameBaseEpsilonFiringVec_cycleInternal (k n : ℕ) (i j : Fin n)
    (s : Fin (k - 2)) :
    sameBaseEpsilonFiringVec k n i (cycleInternal j s) =
      (if j = i then (k + n - 1 : ℤ) * (k - 2 - s.val : ℤ) else 0) - (k - 2 - s.val : ℤ) := by
  simp [sameBaseEpsilonFiringVec_def, mul_ite]

/-- Firing `sameBaseEpsilonFiringVec k n i` transforms
`(((k - 1) * (k + n - 1) : ℕ) : ℤ) • hingeEpsilon` into `0`. -/
theorem chipFire_sameBaseEpsilonFiringVec {k n : ℕ} (hk : 3 ≤ k) (i : Fin n) :
    (sameBaseHingeGraph k n).chipFire
      ((((k - 1) * (k + n - 1) : ℕ) : ℤ) • hingeEpsilon (fun _ : Fin n ↦ k) i hk)
      (sameBaseEpsilonFiringVec k n i) = 0 := by
  have heps : (sameBaseHingeGraph k n).lapMatrix ℤ *ᵥ consecutiveFiringVec (fun _ ↦ k) i =
      ((k : ℤ) - 1) • hingeEpsilon (fun _ : Fin n ↦ k) i hk + hingeDelta (fun _ : Fin n ↦ k) := by
    have hfire := chipFire_hingeEpsilon_consecutiveFiringVec (fun _ : Fin n ↦ k) i hk
    rw [SimpleGraph.chipFire_def] at hfire; ext v; have hv := congrFun hfire v
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hv ⊢; linarith
  rw [SimpleGraph.chipFire_def, sameBaseEpsilonFiringVec_def, Matrix.mulVec_sub,
    Matrix.mulVec_smul, heps, lapMatrix_mulVec_sameBaseDeltaFiringVec hk,
    Nat.cast_mul, show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega,
    show ((k + n - 1 : ℕ) : ℤ) = (k : ℤ) + n - 1 by omega]
  ext v; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring

/-- Additive order of `hingeEtaDiv` on `sameBaseHingeGraph k n` for distinct cycles `i ≠ j`. -/
theorem addOrderOf_sameBase_hingeEtaDiv {k n : ℕ} (hk : 3 ≤ k) (i j : Fin n) (hij : i ≠ j) :
    addOrderOf ((hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
      (hingeEtaDiv (fun _ ↦ k) i j hk hk)) = k - 1 := by
  let r := consecutiveFiringVec (fun _ : Fin n ↦ k) i - consecutiveFiringVec (fun _ ↦ k) j
  refine addOrderOf_toCriticalGroup_eq_of_chipFire_zero (hingeGraph_connected _)
    (r := r) (v₀ := hingeY) ?_ (by simp [r]) ?_
  · rw [coe_hingeEtaDiv, show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega]
    exact chipFire_hingeEta_consecutiveFiringVec (fun _ : Fin n ↦ k) i j hk hk rfl
  · refine gcd_natAbs_eq_one_of_exists_unit ⟨cycleInternal i ⟨k - 3, by omega⟩, ?_⟩
    simp only [r, Pi.sub_apply, consecutiveFiringVec_cycleInternal, ↓reduceIte, hij, sub_zero]
    omega

/-- Additive order of `hingeDeltaDiv` on `sameBaseHingeGraph k n` (`3 ≤ k`, `1 ≤ n`). -/
theorem addOrderOf_sameBase_hingeDeltaDiv {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    addOrderOf ((hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
      (hingeDeltaDiv (fun _ ↦ k))) = k + n - 1 := by
  refine addOrderOf_toCriticalGroup_eq_of_chipFire_zero (hingeGraph_connected _)
    (r := sameBaseDeltaFiringVec k n) (v₀ := hingeY) ?_ (sameBaseDeltaFiringVec_hingeY k n) ?_
  · rw [coe_hingeDeltaDiv]; exact chipFire_sameBaseDeltaFiringVec hk
  · refine gcd_natAbs_eq_one_of_exists_unit ⟨cycleInternal ⟨0, hn⟩ ⟨k - 3, by omega⟩, ?_⟩
    rw [sameBaseDeltaFiringVec_cycleInternal]; dsimp; omega

/-- Additive order of `hingeEpsilonDiv` on `sameBaseHingeGraph k n` (`3 ≤ k`, `2 ≤ n`). -/
theorem addOrderOf_sameBase_hingeEpsilonDiv {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) (i : Fin n) :
    addOrderOf ((hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
      (hingeEpsilonDiv (fun _ ↦ k) i hk)) = (k - 1) * (k + n - 1) := by
  refine addOrderOf_toCriticalGroup_eq_of_chipFire_zero (hingeGraph_connected _)
    (r := sameBaseEpsilonFiringVec k n i) (v₀ := hingeY) ?_
    (sameBaseEpsilonFiringVec_hingeY k n i) ?_
  · rw [coe_hingeEpsilonDiv]; exact chipFire_sameBaseEpsilonFiringVec hk i
  · obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
      by_cases hi0 : i.val = 0
      · exact ⟨⟨1, hn⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
    refine gcd_natAbs_eq_one_of_exists_unit ⟨cycleInternal j ⟨k - 3, by omega⟩, ?_⟩
    rw [sameBaseEpsilonFiringVec_cycleInternal]; simp only [hji, ↓reduceIte, zero_sub]; omega

/-- Combined divisor-order theorem on `sameBaseHingeGraph k n` (`3 ≤ k`, `2 ≤ n`). -/
theorem orders_of_sameBase_divisors {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) (i j : Fin n)
    (hij : i ≠ j) (m : Fin n) :
    addOrderOf ((hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
        (hingeEtaDiv (fun _ ↦ k) i j hk hk)) = k - 1 ∧
      addOrderOf ((hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
        (hingeDeltaDiv (fun _ ↦ k))) = k + n - 1 ∧
      addOrderOf ((hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
        (hingeEpsilonDiv (fun _ ↦ k) m hk)) = (k - 1) * (k + n - 1) :=
  ⟨addOrderOf_sameBase_hingeEtaDiv hk i j hij,
    addOrderOf_sameBase_hingeDeltaDiv hk (by omega),
    addOrderOf_sameBase_hingeEpsilonDiv hk hn m⟩

/-! ### 3. Torsion Independence of Consecutive `η` Divisors -/

/-- Every consecutive `hingeEtaAdjDiv` class is annihilated by `k - 1` (`3 ≤ k`). -/
theorem nsmul_sameBase_hingeEtaAdjDiv_eq_zero {k n : ℕ} (hk : 3 ≤ k) (r : Fin (n - 1)) :
    (k - 1) • (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
        (hingeEtaAdjDiv (fun _ ↦ k) (fun _ ↦ hk) r) = 0 := by
  have hne : (⟨r.val, by omega⟩ : Fin n) ≠ ⟨r.val + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hdiv : hingeEtaAdjDiv (fun _ : Fin n ↦ k) (fun _ ↦ hk) r =
      hingeEtaDiv (fun _ ↦ k) ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ hk hk :=
    Subtype.ext (by simp [hingeEtaAdj_def])
  rw [hdiv, ← addOrderOf_sameBase_hingeEtaDiv hk _ _ hne]; exact addOrderOf_nsmul_eq_zero _

private def finAdjDiff {n : ℕ} (s : Fin (n - 1)) : Fin n → ℤ :=
  Pi.single ⟨s.val + 1, by omega⟩ 1 - Pi.single ⟨s.val, by omega⟩ 1

private lemma prefix_sum_finAdjDiff {n : ℕ} (a : Fin (n - 1) → ℤ) (r : Fin (n - 1)) :
    (∑ i : Fin n, if i.val ≤ r.val then (∑ s : Fin (n - 1), a s • finAdjDiff s) i else 0) =
      -a r := by
  have hswap :
      (∑ i : Fin n, if i.val ≤ r.val then (∑ s : Fin (n - 1), a s • finAdjDiff s) i else 0) =
        ∑ s : Fin (n - 1), a s * ∑ i : Fin n, if i.val ≤ r.val then finAdjDiff s i else 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext i
      rw [show (if i.val ≤ r.val then ∑ s : Fin (n - 1), a s * finAdjDiff s i else 0) =
        ∑ s : Fin (n - 1), if i.val ≤ r.val then a s * finAdjDiff s i else 0 by split_ifs <;> simp]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hinner : ∀ s : Fin (n - 1),
      (∑ i : Fin n, if i.val ≤ r.val then finAdjDiff s i else 0) =
        (if s.val + 1 ≤ r.val then (1 : ℤ) else 0) - if s.val ≤ r.val then 1 else 0 := fun s ↦ by
    have hsplit : ∀ i : Fin n, (if i.val ≤ r.val then finAdjDiff s i else 0) =
        (if i.val ≤ r.val then (Pi.single ⟨s.val + 1, by omega⟩ (1 : ℤ) : Fin n → ℤ) i else 0) -
        if i.val ≤ r.val then (Pi.single ⟨s.val, by omega⟩ (1 : ℤ) : Fin n → ℤ) i else 0 :=
      fun i ↦ by dsimp only [finAdjDiff, Pi.sub_apply]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib]; congr 1
    · rw [Finset.sum_eq_single (⟨s.val + 1, by omega⟩ : Fin n)
        (fun i _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    · rw [Finset.sum_eq_single (⟨s.val, by omega⟩ : Fin n)
        (fun i _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
  rw [hswap]; simp_rw [hinner]; rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hsr; have := Fin.val_ne_of_ne hsr
    by_cases hlt : s.val < r.val
    · simp [show s.val + 1 ≤ r.val by omega, show s.val ≤ r.val by omega]
    · simp [show ¬ s.val + 1 ≤ r.val by omega, show ¬ s.val ≤ r.val by omega]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- An integer linear combination of consecutive `hingeEtaAdj` divisors on
`sameBaseHingeGraph k n` (`3 ≤ k`) is linearly equivalent to `0` iff `k - 1` divides every `a_r`. -/
theorem divisorEquiv_sum_sameBase_hingeEtaAdj_zero_iff {k n : ℕ} (hk : 3 ≤ k)
    (a : Fin (n - 1) → ℤ) :
    (sameBaseHingeGraph k n).DivisorEquiv
      (∑ r : Fin (n - 1), a r • hingeEtaAdj (fun _ : Fin n ↦ k) (fun _ ↦ hk) r) 0 ↔
      ∀ r : Fin (n - 1), ((k - 1 : ℕ) : ℤ) ∣ a r := by
  let D : degZeroDivisors (HingeVertex (fun _ : Fin n ↦ k)) :=
    ∑ r : Fin (n - 1), a r • hingeEtaAdjDiv (fun _ : Fin n ↦ k) (fun _ ↦ hk) r
  have hD_coe : D.1 =
      ∑ r : Fin (n - 1), a r • hingeEtaAdj (fun _ : Fin n ↦ k) (fun _ ↦ hk) r := by simp [D]
  rw [← hD_coe, ← (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup_eq_zero_iff]
  constructor
  · intro hzero
    have himg := congrArg (hingeCriticalGroupEquiv (fun _ : Fin n ↦ k) (fun _ ↦ hk)) hzero
    let mkQ := Submodule.mkQ (LinearMap.range (hingeCoreMatrix (fun _ : Fin n ↦ k)).mulVecLin)
    have hmk : mkQ (∑ s : Fin (n - 1), a s • finAdjDiff s) = 0 := by
      rw [map_sum]
      simpa only [D, map_sum, map_zsmul, hingeCriticalGroupEquiv_hingeEtaAdjDiv, map_zero,
        mkQ, Submodule.mkQ_apply, finAdjDiff] using himg
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hmk
    obtain ⟨p, hp⟩ := hmk; rw [Matrix.mulVecLin_apply] at hp
    set v : Fin n → ℤ := ∑ s : Fin (n - 1), a s • finAdjDiff s
    have hv_sum : ∑ i : Fin n, v i = 0 := by
      simp only [v, finAdjDiff, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp
    have hcore_apply : ∀ i : Fin n,
        (hingeCoreMatrix (fun _ : Fin n ↦ k) *ᵥ p) i =
          ((k - 1 : ℕ) : ℤ) * p i + ∑ j : Fin n, p j := fun i ↦ by
      rw [hingeCoreMatrix_def, add_mulVec, Pi.add_apply, mulVec_diagonal]
      simp [mulVec, dotProduct, show (k - 1 : ℤ) = ((k - 1 : ℕ) : ℤ) by omega]
    have hp_sum_mul : ((k : ℤ) + n - 1) * ∑ j : Fin n, p j = 0 := by
      have hsum_eq : ∑ i : Fin n, (hingeCoreMatrix (fun _ : Fin n ↦ k) *ᵥ p) i = 0 := by
        rw [hp, hv_sum]
      simp only [hcore_apply, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_eq
      rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega] at hsum_eq; linarith
    have hp_sum : ∑ j : Fin n, p j = 0 := (mul_eq_zero.mp hp_sum_mul).resolve_left (by omega)
    have hv_dvd : ∀ i : Fin n, ((k - 1 : ℕ) : ℤ) ∣ v i := fun i ↦ by
      refine ⟨p i, ?_⟩; have hi := (congrFun hp i).symm
      rwa [hcore_apply i, hp_sum, add_zero] at hi
    intro r
    refine dvd_neg.mp ?_; rw [← prefix_sum_finAdjDiff a r]
    refine Finset.dvd_sum fun i _ ↦ ?_; split_ifs
    · exact hv_dvd i
    · exact dvd_zero _
  · intro hdvd; simp only [D, map_sum, map_zsmul]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    obtain ⟨q, hq⟩ := hdvd r
    rw [hq, mul_comm, mul_zsmul, natCast_zsmul, nsmul_sameBase_hingeEtaAdjDiv_eq_zero hk r,
      zsmul_zero]

/-- Bounded-coefficient independence criterion (`0 ≤ a_r ≤ k - 2`) for `hingeEtaAdj`. -/
theorem eq_zero_of_divisorEquiv_sum_sameBase_hingeEtaAdj_of_bounds {k n : ℕ} (hk : 3 ≤ k)
    (a : Fin (n - 1) → ℤ) (ha : ∀ r, 0 ≤ a r ∧ a r ≤ k - 2)
    (hdiv : (sameBaseHingeGraph k n).DivisorEquiv
      (∑ r : Fin (n - 1), a r • hingeEtaAdj (fun _ : Fin n ↦ k) (fun _ ↦ hk) r) 0) :
    ∀ r, a r = 0 := by
  have hdvd := (divisorEquiv_sum_sameBase_hingeEtaAdj_zero_iff hk a).mp hdiv
  intro r; obtain ⟨q, hq⟩ := hdvd r; obtain ⟨h0, hle⟩ := ha r
  rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega] at hq
  have hq0 : q = 0 := by nlinarith
  simp [hq, hq0]

/-- Additive homomorphism embedding `(Fin (n - 1) → ZMod (k - 1))` into
`(sameBaseHingeGraph k n).criticalGroup` via consecutive `hingeEtaAdjDiv` classes. -/
def sameBaseEtaComboHom {k n : ℕ} (hk : 3 ≤ k) :
    (Fin (n - 1) → ZMod (k - 1)) →+ (sameBaseHingeGraph k n).criticalGroup where
  toFun c := ∑ r : Fin (n - 1),
    (c r).val • (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
      (hingeEtaAdjDiv (fun _ ↦ k) (fun _ ↦ hk) r)
  map_zero' := by have : NeZero (k - 1) := ⟨by omega⟩; simp
  map_add' c₁ c₂ := by
    have : NeZero (k - 1) := ⟨by omega⟩
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Pi.add_apply, ZMod.val_add, ← add_nsmul,
      ← nsmul_eq_mod_nsmul ((c₁ r).val + (c₂ r).val)
        (nsmul_sameBase_hingeEtaAdjDiv_eq_zero hk r)]

/-- Unapplied definitional equation for `sameBaseEtaComboHom`. -/
theorem sameBaseEtaComboHom_def {k n : ℕ} (hk : 3 ≤ k) :
    ⇑(sameBaseEtaComboHom (n := n) hk) = fun c ↦
      ∑ r : Fin (n - 1), (c r).val • (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
        (hingeEtaAdjDiv (fun _ ↦ k) (fun _ ↦ hk) r) := by rfl

/-- Evaluation of `sameBaseEtaComboHom`. -/
@[simp] theorem sameBaseEtaComboHom_apply {k n : ℕ} (hk : 3 ≤ k)
    (c : Fin (n - 1) → ZMod (k - 1)) :
    sameBaseEtaComboHom hk c =
      ∑ r : Fin (n - 1), (c r).val • (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
        (hingeEtaAdjDiv (fun _ ↦ k) (fun _ ↦ hk) r) := by rfl

/-- `sameBaseEtaComboHom hk` is injective for all `3 ≤ k` and `n : ℕ`. -/
theorem sameBaseEtaComboHom_injective {k n : ℕ} (hk : 3 ≤ k) :
    Function.Injective (sameBaseEtaComboHom (n := n) hk) := by
  have : NeZero (k - 1) := ⟨by omega⟩
  rw [injective_iff_map_eq_zero]; intro c hc
  let a : Fin (n - 1) → ℤ := fun r ↦ ((c r).val : ℤ)
  let D : degZeroDivisors (HingeVertex (fun _ : Fin n ↦ k)) :=
    ∑ r : Fin (n - 1), a r • hingeEtaAdjDiv (fun _ : Fin n ↦ k) (fun _ ↦ hk) r
  have hD_cls : (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup D = 0 := by
    simp only [D, a, map_sum, natCast_zsmul, map_nsmul]; exact hc
  have hdiv : (sameBaseHingeGraph k n).DivisorEquiv
      (∑ r : Fin (n - 1), a r • hingeEtaAdj (fun _ : Fin n ↦ k) (fun _ ↦ hk) r) 0 := by
    simpa [D] using (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup_eq_zero_iff D |>.mp
      hD_cls
  have ha_bounds : ∀ r : Fin (n - 1), 0 ≤ a r ∧ a r ≤ k - 2 := fun r ↦ by
    have := ZMod.val_lt (c r); exact ⟨Nat.cast_nonneg _, by dsimp [a]; omega⟩
  have ha0 := eq_zero_of_divisorEquiv_sum_sameBase_hingeEtaAdj_of_bounds hk a ha_bounds hdiv
  ext r; exact (ZMod.val_eq_zero (c r)).mp (Int.ofNat_eq_zero.mp (ha0 r))

/-- The `(n - 1)` consecutive `hingeEtaAdjDiv` classes packaged in the `(k - 1)`-torsion
`ZMod (k - 1)`-module of `(sameBaseHingeGraph k n).criticalGroup`. -/
def sameBaseEtaTorsionFamily {k n : ℕ} (hk : 3 ≤ k) (r : Fin (n - 1)) :
    AddSubgroup.torsionBy (sameBaseHingeGraph k n).criticalGroup ((k - 1 : ℕ) : ℤ) :=
  ⟨(hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
      (hingeEtaAdjDiv (fun _ ↦ k) (fun _ ↦ hk) r),
    AddSubgroup.torsionBy.nsmul_iff.mpr (nsmul_sameBase_hingeEtaAdjDiv_eq_zero hk r)⟩

/-- Definitional equation for `sameBaseEtaTorsionFamily`. -/
theorem sameBaseEtaTorsionFamily_def {k n : ℕ} (hk : 3 ≤ k) (r : Fin (n - 1)) :
    sameBaseEtaTorsionFamily hk r =
      ⟨(hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
          (hingeEtaAdjDiv (fun _ ↦ k) (fun _ ↦ hk) r),
        AddSubgroup.torsionBy.nsmul_iff.mpr (nsmul_sameBase_hingeEtaAdjDiv_eq_zero hk r)⟩ := by rfl

/-- Underlying critical-group element of `sameBaseEtaTorsionFamily`. -/
@[simp] theorem coe_sameBaseEtaTorsionFamily {k n : ℕ} (hk : 3 ≤ k) (r : Fin (n - 1)) :
    ((sameBaseEtaTorsionFamily hk r :
      AddSubgroup.torsionBy (sameBaseHingeGraph k n).criticalGroup ((k - 1 : ℕ) : ℤ)) :
        (sameBaseHingeGraph k n).criticalGroup) =
      (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
        (hingeEtaAdjDiv (fun _ ↦ k) (fun _ ↦ hk) r) := by rfl

/-- The `(n - 1)` consecutive `hingeEtaAdjDiv` classes are `ZMod (k - 1)`-linearly independent
in `AddSubgroup.torsionBy (sameBaseHingeGraph k n).criticalGroup (k - 1)`. -/
theorem linearIndependent_sameBaseEtaTorsionFamily {k n : ℕ} (hk : 3 ≤ k) :
    LinearIndependent (ZMod (k - 1)) (sameBaseEtaTorsionFamily (n := n) hk) := by
  have : NeZero (k - 1) := ⟨by omega⟩
  rw [Fintype.linearIndependent_iff]; intro c hc
  let sub :=
    (AddSubgroup.torsionBy (sameBaseHingeGraph k n).criticalGroup ((k - 1 : ℕ) : ℤ)).subtype
  have hcoe := congrArg sub hc; rw [map_sum, map_zero] at hcoe
  have hhom : sameBaseEtaComboHom hk c = 0 := by
    rw [sameBaseEtaComboHom_apply, ← hcoe]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsmul : c r • sameBaseEtaTorsionFamily hk r =
        (c r).val • sameBaseEtaTorsionFamily hk r := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (c r), Nat.cast_smul_eq_nsmul]
    rw [hsmul, map_nsmul]; rfl
  exact congrFun (sameBaseEtaComboHom_injective hk (hhom.trans (map_zero _).symm))

/-- Cyclic three-cycle relation for `hingeEta` around any three cycles `i₀, i₁, i₂`. -/
theorem sum_cyclic_hingeEta_eq_zero {k n : ℕ} (hk : 3 ≤ k) (i₀ i₁ i₂ : Fin n) :
    hingeEta (fun _ : Fin n ↦ k) i₀ i₁ hk hk + hingeEta (fun _ : Fin n ↦ k) i₁ i₂ hk hk +
      hingeEta (fun _ : Fin n ↦ k) i₂ i₀ hk hk = 0 := by
  rw [hingeEta_def, hingeEta_def, hingeEta_def]; abel

/-! ### 4. Minimal Generator Rank Lower Bound and Non-Cyclicity -/

/-- The minimal number of generators `AddGroup.rank (sameBaseHingeGraph k n).criticalGroup` is at
least `n - 1` whenever `3 ≤ k`. -/
theorem rank_criticalGroup_sameBaseHingeGraph_ge {k n : ℕ} (hk : 3 ≤ k) :
    n - 1 ≤ AddGroup.rank (sameBaseHingeGraph k n).criticalGroup := by
  let G := (sameBaseHingeGraph k n).criticalGroup
  have : NeZero (k - 1) := ⟨by omega⟩
  let ψ : (Fin (n - 1) → ZMod (k - 1)) → (nsmulAddMonoidHom (α := G) (k - 1)).ker :=
    fun c ↦ ⟨sameBaseEtaComboHom hk c, by
      simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, sameBaseEtaComboHom_apply,
        Finset.smul_sum]
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [← mul_nsmul, mul_comm, mul_nsmul, nsmul_sameBase_hingeEtaAdjDiv_eq_zero hk r,
          nsmul_zero]⟩
  have hψ_inj : Function.Injective ψ := fun _ _ h ↦
    sameBaseEtaComboHom_injective hk (congrArg Subtype.val h)
  have hcard_le : (k - 1) ^ (n - 1) ≤ Nat.card (nsmulAddMonoidHom (α := G) (k - 1)).ker := by
    simpa [Nat.card_fun, Nat.card_zmod, Nat.card_fin] using Nat.card_le_card_of_injective ψ hψ_inj
  rw [← AddCommGroup.prod_gcd_invariantFactors_eq_card_ker_nsmul G (by omega : 0 < k - 1)]
    at hcard_le
  have hprod_le : (∏ i : Fin (AddCommGroup.invariantFactors G).length,
      Nat.gcd (k - 1) (AddCommGroup.invariantFactors G)[i]) ≤
      (k - 1) ^ (AddCommGroup.invariantFactors G).length :=
    (Finset.prod_le_prod fun _ _ ↦ Nat.gcd_le_left _ (by omega)).trans (by simp)
  rw [AddCommGroup.rank_eq_length_invariantFactors G]
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < k - 1)).mp (hcard_le.trans hprod_le)

/-- For `3 ≤ k` and `3 ≤ n`, `(sameBaseHingeGraph k n).criticalGroup` is not cyclic. -/
theorem not_isAddCyclic_criticalGroup_sameBaseHingeGraph {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n) :
    ¬ IsAddCyclic (sameBaseHingeGraph k n).criticalGroup := by
  rw [AddCommGroup.isAddCyclic_iff_length_invariantFactors_le_one,
    ← AddCommGroup.rank_eq_length_invariantFactors]
  have hge := rank_criticalGroup_sameBaseHingeGraph_ge (n := n) hk; omega

/-! ### 5. Explicit Critical Group Isomorphism and Invariant Factors -/

/-- Polynomial expansion of `(k - 1) * (k + n - 1)` for `3 ≤ k` and `2 ≤ n`. -/
theorem sameBaseLargeFactor_eq {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    (k - 1) * (k + n - 1) = k ^ 2 + n * k - 2 * k - n + 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, k = a + 3 := ⟨k - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = b + 2 := ⟨n - 2, by omega⟩
  have h1 : (a + 3) ^ 2 + (b + 2) * (a + 3) =
      (a ^ 2 + a * b + 6 * a + 3 * b + 9) + 2 * (a + 3) := by ring
  have h2 : a ^ 2 + a * b + 6 * a + 3 * b + 9 =
      (a ^ 2 + a * b + 6 * a + 2 * b + 7) + (b + 2) := by ring
  have h3 : (a + 2) * (a + b + 4) = a ^ 2 + a * b + 6 * a + 2 * b + 8 := by ring
  rw [show a + 3 - 1 = a + 2 by omega, show a + 3 + (b + 2) - 1 = a + b + 4 by omega, h3, h1,
    Nat.add_sub_cancel, h2, Nat.add_sub_cancel]

/-- Explicit generator homomorphism sending `(c, z)` in
`(Fin (n - 2) → ZMod (k - 1)) × ZMod ((k - 1) * (k + n - 1))` to
`∑ r : Fin (n - 2), c_r η_r + z ε_0` in `(sameBaseHingeGraph k n).criticalGroup`. -/
def sameBaseGenHom {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    (Fin (n - 2) → ZMod (k - 1)) × ZMod ((k - 1) * (k + n - 1)) →+
      (sameBaseHingeGraph k n).criticalGroup where
  toFun x :=
    (∑ r : Fin (n - 2), (x.1 r).val • (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
      (hingeEtaAdjDiv (fun _ ↦ k) (fun _ ↦ hk) ⟨r.val, by omega⟩)) +
      x.2.val • (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
        (hingeEpsilonDiv (fun _ ↦ k) ⟨0, by omega⟩ hk)
  map_zero' := by
    have : NeZero (k - 1) := ⟨by omega⟩
    have : NeZero ((k - 1) * (k + n - 1)) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩; simp
  map_add' x y := by
    have : NeZero (k - 1) := ⟨by omega⟩
    have : NeZero ((k - 1) * (k + n - 1)) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
    let η : Fin (n - 2) → (sameBaseHingeGraph k n).criticalGroup := fun r ↦
      (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
        (hingeEtaAdjDiv (fun _ ↦ k) (fun _ ↦ hk) ⟨r.val, by omega⟩)
    let ε : (sameBaseHingeGraph k n).criticalGroup :=
      (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
        (hingeEpsilonDiv (fun _ ↦ k) ⟨0, by omega⟩ hk)
    have heps_tor : ((k - 1) * (k + n - 1)) • ε = 0 := by
      rw [← addOrderOf_sameBase_hingeEpsilonDiv hk hn ⟨0, by omega⟩]
      exact addOrderOf_nsmul_eq_zero _
    have hsum : (∑ r : Fin (n - 2), ((x + y).1 r).val • η r) =
        (∑ r : Fin (n - 2), (x.1 r).val • η r) + ∑ r : Fin (n - 2), (y.1 r).val • η r := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Prod.fst_add, Pi.add_apply, ZMod.val_add, ← add_nsmul,
        ← nsmul_eq_mod_nsmul ((x.1 r).val + (y.1 r).val)
          (nsmul_sameBase_hingeEtaAdjDiv_eq_zero hk ⟨r.val, by omega⟩)]
    have heps : (x + y).2.val • ε = x.2.val • ε + y.2.val • ε := by
      rw [Prod.snd_add, ZMod.val_add, ← add_nsmul,
        ← nsmul_eq_mod_nsmul (x.2.val + y.2.val) heps_tor]
    change (∑ r, ((x + y).1 r).val • η r) + (x + y).2.val • ε =
      ((∑ r, (x.1 r).val • η r) + x.2.val • ε) + ((∑ r, (y.1 r).val • η r) + y.2.val • ε)
    rw [hsum, heps]; abel

/-- Unapplied definitional equation for `sameBaseGenHom`. -/
theorem sameBaseGenHom_def {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    ⇑(sameBaseGenHom hk hn) = fun x ↦
      (∑ r : Fin (n - 2), (x.1 r).val • (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
        (hingeEtaAdjDiv (fun _ ↦ k) (fun _ ↦ hk) ⟨r.val, by omega⟩)) +
        x.2.val • (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
          (hingeEpsilonDiv (fun _ ↦ k) ⟨0, by omega⟩ hk) := by rfl

/-- Evaluation of `sameBaseGenHom`. -/
@[simp] theorem sameBaseGenHom_apply {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (x : (Fin (n - 2) → ZMod (k - 1)) × ZMod ((k - 1) * (k + n - 1))) :
    sameBaseGenHom hk hn x =
      (∑ r : Fin (n - 2), (x.1 r).val • (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
        (hingeEtaAdjDiv (fun _ ↦ k) (fun _ ↦ hk) ⟨r.val, by omega⟩)) +
        x.2.val • (hingeGraph_connected (fun _ : Fin n ↦ k)).toCriticalGroup
          (hingeEpsilonDiv (fun _ ↦ k) ⟨0, by omega⟩ hk) := by rfl

/-- `sameBaseGenHom hk hn` is surjective onto `(sameBaseHingeGraph k n).criticalGroup`. -/
theorem sameBaseGenHom_surjective {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    Function.Surjective (sameBaseGenHom hk hn) := by
  have : Fact (1 < k - 1) := ⟨by omega⟩
  have : Fact (1 < (k - 1) * (k + n - 1)) :=
    ⟨by have : 2 ≤ k - 1 := by omega
        have : 4 ≤ k + n - 1 := by omega
        nlinarith⟩
  let e := hingeCriticalGroupEquiv (fun _ : Fin n ↦ k) (fun _ ↦ hk)
  let ψ := e.toAddMonoidHom.comp (sameBaseGenHom hk hn)
  let mkQ := Submodule.mkQ (LinearMap.range (hingeCoreMatrix (fun _ : Fin n ↦ k)).mulVecLin)
  suffices hψ : Function.Surjective ψ by
    intro g; obtain ⟨x, hx⟩ := hψ (e g); exact ⟨x, e.injective hx⟩
  have hsingle_init : ∀ m : ℕ, (hm : m ≤ n - 2) →
      mkQ (Pi.single (⟨m, by omega⟩ : Fin n) (1 : ℤ)) ∈ ψ.range := by
    intro m; induction m with
    | zero =>
      intro _; have hmem : ψ (0, 1) ∈ ψ.range := ⟨(0, 1), rfl⟩
      have hval : ψ (0, 1) = -mkQ (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℤ)) := by
        simp [ψ, e, mkQ, ZMod.val_one]
      rw [hval] at hmem; simpa using ψ.range.neg_mem hmem
    | succ m ih =>
      intro hm; let r₀ : Fin (n - 2) := ⟨m, by omega⟩
      have hr_mem : ψ (Pi.single r₀ 1, 0) ∈ ψ.range := ⟨(Pi.single r₀ 1, 0), rfl⟩
      have hr_val : ψ (Pi.single r₀ 1, 0) =
          mkQ (Pi.single (⟨m + 1, by omega⟩ : Fin n) (1 : ℤ)) -
            mkQ (Pi.single (⟨m, by omega⟩ : Fin n) 1) := by
        simp only [ψ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, sameBaseGenHom_apply,
          ZMod.val_zero, zero_smul, add_zero, map_sum, map_nsmul, e,
          hingeCriticalGroupEquiv_hingeEtaAdjDiv]
        rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ by simp [Pi.single_eq_of_ne hne])
          (fun hnot ↦ absurd (Finset.mem_univ r₀) hnot)]
        simp [r₀, mkQ, ZMod.val_one]
      rw [hr_val] at hr_mem; simpa using ψ.range.add_mem hr_mem (ih (by omega))
  have hn1 : n - 1 < n := by omega
  let j_last : Fin n := ⟨n - 1, hn1⟩
  let j0 : Fin n := ⟨0, by omega⟩
  have hsingle_all : ∀ j : Fin n, mkQ (Pi.single j (1 : ℤ)) ∈ ψ.range := fun j ↦ by
    by_cases hj : j.val ≤ n - 2
    · exact hsingle_init j.val hj
    · rw [show j = j_last from Fin.ext (by dsimp [j_last]; have := j.isLt; omega)]
      have hcol0 : mkQ (hingeCoreMatrix (fun _ : Fin n ↦ k) *ᵥ Pi.single j0 (1 : ℤ)) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨Pi.single j0 1, rfl⟩
      have hcol0_expand : hingeCoreMatrix (fun _ : Fin n ↦ k) *ᵥ Pi.single j0 (1 : ℤ) =
          Pi.single j_last 1 + (((k : ℤ) - 1) • Pi.single j0 1 +
            ∑ i ∈ Finset.univ.erase j_last, Pi.single i 1) := by
        ext i; rw [hingeCoreMatrix_def, add_mulVec, Pi.add_apply, mulVec_diagonal]
        simp only [mulVec, dotProduct, Matrix.of_apply, one_mul, Finset.sum_pi_single,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        by_cases hil : i = j_last
        · subst hil; simp; ring
        · simp [hil]
      have hrest_mem : mkQ (((k : ℤ) - 1) • Pi.single j0 (1 : ℤ) +
          ∑ i ∈ Finset.univ.erase j_last, Pi.single i 1) ∈ ψ.range := by
        rw [map_add, map_zsmul, map_sum]
        refine ψ.range.add_mem (ψ.range.zsmul_mem (hsingle_init 0 (by omega)) _)
          (ψ.range.sum_mem fun i hi ↦ ?_)
        have : i.val ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        exact hsingle_init i.val (by have := i.isLt; omega)
      rw [hcol0_expand, map_add] at hcol0; rw [eq_neg_of_add_eq_zero_left hcol0]
      exact ψ.range.neg_mem hrest_mem
  intro q; obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change mkQ w ∈ ψ.range
  have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ℤ) :=
    (Finset.univ_sum_single w).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ by ext i; by_cases hij : i = j <;> simp [hij])
  rw [hw, map_sum]
  exact ψ.range.sum_mem fun j _ ↦ by rw [map_zsmul]; exact ψ.range.zsmul_mem (hsingle_all j) (w j)

/-- `sameBaseGenHom hk hn` is bijective for `3 ≤ k` and `2 ≤ n`. -/
theorem sameBaseGenHom_bijective {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    Function.Bijective (sameBaseGenHom hk hn) := by
  have : NeZero (k - 1) := ⟨by omega⟩
  have : NeZero ((k - 1) * (k + n - 1)) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
  rw [Nat.bijective_iff_surjective_and_card]; refine ⟨sameBaseGenHom_surjective hk hn, ?_⟩
  rw [natCard_criticalGroup_sameBaseHingeGraph hk hn, Nat.card_prod, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin, Nat.card_zmod, mul_assoc]

/-- Explicit additive isomorphism between `(sameBaseHingeGraph k n).criticalGroup` and
`(Fin (n - 2) → ZMod (k - 1)) × ZMod ((k - 1) * (k + n - 1))` (`3 ≤ k`, `2 ≤ n`). -/
noncomputable def sameBaseCriticalGroupEquivFactored {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    (sameBaseHingeGraph k n).criticalGroup ≃+
      (Fin (n - 2) → ZMod (k - 1)) × ZMod ((k - 1) * (k + n - 1)) :=
  (AddEquiv.ofBijective (sameBaseGenHom hk hn) (sameBaseGenHom_bijective hk hn)).symm

/-- Unapplied definitional equation for `sameBaseCriticalGroupEquivFactored`. -/
theorem sameBaseCriticalGroupEquivFactored_def {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    sameBaseCriticalGroupEquivFactored hk hn =
      (AddEquiv.ofBijective (sameBaseGenHom hk hn) (sameBaseGenHom_bijective hk hn)).symm := by rfl

/-- Inverse evaluation of `sameBaseCriticalGroupEquivFactored` via `sameBaseGenHom`. -/
@[simp] theorem sameBaseCriticalGroupEquivFactored_symm_apply {k n : ℕ} (hk : 3 ≤ k)
    (hn : 2 ≤ n) (x : (Fin (n - 2) → ZMod (k - 1)) × ZMod ((k - 1) * (k + n - 1))) :
    (sameBaseCriticalGroupEquivFactored hk hn).symm x = sameBaseGenHom hk hn x := by rfl

/-- Explicit additive isomorphism between `(sameBaseHingeGraph k n).criticalGroup` and
`(Fin (n - 2) → ZMod (k - 1)) × ZMod (k ^ 2 + n * k - 2 * k - n + 1)` (`3 ≤ k`, `2 ≤ n`). -/
noncomputable def sameBaseCriticalGroupEquiv {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    (sameBaseHingeGraph k n).criticalGroup ≃+
      (Fin (n - 2) → ZMod (k - 1)) × ZMod (k ^ 2 + n * k - 2 * k - n + 1) :=
  (sameBaseCriticalGroupEquivFactored hk hn).trans
    ((AddEquiv.refl _).prodCongr (ZMod.ringEquivCongr (sameBaseLargeFactor_eq hk hn)).toAddEquiv)

/-- Unapplied definitional equation for `sameBaseCriticalGroupEquiv`. -/
theorem sameBaseCriticalGroupEquiv_def {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    sameBaseCriticalGroupEquiv hk hn =
      (sameBaseCriticalGroupEquivFactored hk hn).trans
        ((AddEquiv.refl _).prodCongr
          (ZMod.ringEquivCongr (sameBaseLargeFactor_eq hk hn)).toAddEquiv) := by rfl

private lemma ringEquivCongr_toAddEquiv_symm_apply {a b : ℕ} (h : a = b) (y : ZMod b) :
    (ZMod.ringEquivCongr h).toAddEquiv.symm y = ZMod.ringEquivCongr h.symm y := by subst h; simp

/-- Inverse evaluation of `sameBaseCriticalGroupEquiv` on `(c, z)`. -/
@[simp] theorem sameBaseCriticalGroupEquiv_symm_apply {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (x : (Fin (n - 2) → ZMod (k - 1)) × ZMod (k ^ 2 + n * k - 2 * k - n + 1)) :
    (sameBaseCriticalGroupEquiv hk hn).symm x =
      sameBaseGenHom hk hn
        (x.1, ZMod.ringEquivCongr (sameBaseLargeFactor_eq hk hn).symm x.2) := by
  rw [sameBaseCriticalGroupEquiv_def, AddEquiv.symm_trans_apply,
    sameBaseCriticalGroupEquivFactored_symm_apply]
  congr 1; ext1
  · rfl
  · exact ringEquivCongr_toAddEquiv_symm_apply _ _

private lemma ringEquivCongr_cancel {a b : ℕ} (h₁ : a = b) (h₂ : b = a) (x : ZMod a) :
    ZMod.ringEquivCongr h₂ (ZMod.ringEquivCongr h₁ x) = x := by subst h₁; simp

private lemma replicate_append_getElem_left {m a b i : ℕ} (hi : i < m)
    (h : i < (List.replicate m a ++ [b]).length) : (List.replicate m a ++ [b])[i] = a := by
  rw [List.getElem_append_left (by simp [hi]), List.getElem_replicate]

private lemma replicate_append_getElem_last {m a b i : ℕ} (hi : ¬ i < m)
    (h : i < (List.replicate m a ++ [b]).length) : (List.replicate m a ++ [b])[i] = b := by
  have hlen : i < m + 1 := by simpa using h
  rw [List.getElem_append_right (by simp; omega)]; simp [show i - m = 0 by omega]

private def piReplicateAppendAddEquiv (m a b : ℕ) :
    ((Fin m → ZMod a) × ZMod b) ≃+
      ∀ i : Fin (List.replicate m a ++ [b]).length, ZMod (List.replicate m a ++ [b])[i] where
  toFun x i :=
    if hi : i.val < m then
      ZMod.ringEquivCongr (replicate_append_getElem_left hi i.isLt).symm (x.1 ⟨i.val, hi⟩)
    else
      ZMod.ringEquivCongr (replicate_append_getElem_last hi i.isLt).symm x.2
  invFun g :=
    (fun r ↦ ZMod.ringEquivCongr (replicate_append_getElem_left r.isLt (by simp))
        (g ⟨r.val, by simp⟩),
      ZMod.ringEquivCongr (replicate_append_getElem_last (Nat.lt_irrefl m) (by simp))
        (g ⟨m, by simp⟩))
  left_inv x := by
    ext1
    · ext r; simp [r.isLt, ringEquivCongr_cancel]
    · simp [ringEquivCongr_cancel]
  right_inv g := by
    ext i; by_cases hi : i.val < m
    · simp [hi, ringEquivCongr_cancel]
    · have hlen : i.val < m + 1 := by simpa using i.isLt
      have hi_eq : i = ⟨m, by simp⟩ := Fin.ext (by dsimp; omega)
      subst hi_eq; simp [ringEquivCongr_cancel]
  map_add' x y := by ext i; by_cases hi : i.val < m <;> simp [hi, map_add]

private lemma isInvariantFactorChain_replicate_append {m a b : ℕ} (ha : 1 < a) (hdvd : a ∣ b)
    (hb : 1 < b) : AddCommGroup.IsInvariantFactorChain (List.replicate m a ++ [b]) := by
  induction m with
  | zero => simp [hb]
  | succ m ih =>
    rcases m with _ | m
    · simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
      rw [AddCommGroup.isInvariantFactorChain_cons_cons_iff,
        AddCommGroup.isInvariantFactorChain_singleton_iff]; exact ⟨ha, hdvd, hb⟩
    · simp only [List.replicate_succ, List.cons_append] at ih ⊢
      rw [AddCommGroup.isInvariantFactorChain_cons_cons_iff]; exact ⟨ha, dvd_rfl, ih⟩

/-- Canonical invariant factors of `(sameBaseHingeGraph k n).criticalGroup` (`3 ≤ k`, `2 ≤ n`). -/
theorem invariantFactors_criticalGroup_sameBaseHingeGraph {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    AddCommGroup.invariantFactors (sameBaseHingeGraph k n).criticalGroup =
      List.replicate (n - 2) (k - 1) ++ [k ^ 2 + n * k - 2 * k - n + 1] := by
  have hM_eq := sameBaseLargeFactor_eq hk hn
  have hM_gt : 1 < k ^ 2 + n * k - 2 * k - n + 1 := by
    rw [← hM_eq]
    have h1 : 2 ≤ k - 1 := by omega
    have h2 : 4 ≤ k + n - 1 := by omega
    nlinarith
  have hdvd : k - 1 ∣ k ^ 2 + n * k - 2 * k - n + 1 :=
    hM_eq ▸ dvd_mul_right (k - 1) (k + n - 1)
  refine AddCommGroup.invariantFactors_eq_iff.mpr
    ⟨isInvariantFactorChain_replicate_append (by omega) hdvd hM_gt, ?_⟩
  exact ⟨(sameBaseCriticalGroupEquiv hk hn).trans
    (piReplicateAppendAddEquiv (n - 2) (k - 1) (k ^ 2 + n * k - 2 * k - n + 1))⟩

/-- Exact minimal generator rank `AddGroup.rank (sameBaseHingeGraph k n).criticalGroup = n - 1`
(`3 ≤ k`, `2 ≤ n`). -/
theorem rank_criticalGroup_sameBaseHingeGraph {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    AddGroup.rank (sameBaseHingeGraph k n).criticalGroup = n - 1 := by
  rw [AddCommGroup.rank_eq_length_invariantFactors,
    invariantFactors_criticalGroup_sameBaseHingeGraph hk hn]; simp; omega

/-! ### 6. Concrete Non-Vacuity Evaluation on `H_{5,3}` -/

/-- Concrete evaluation on the three-pentagon hinge graph `sameBaseHingeGraph 5 3`:
order `112`, divisor orders `(4, 7, 28)`, invariant factors `[4, 28]`, rank `2`, and
non-cyclicity. -/
theorem sameBaseHingeGraph_five_three_summary :
    Nat.card (sameBaseHingeGraph 5 3).criticalGroup = 112 ∧
      addOrderOf ((hingeGraph_connected (fun _ : Fin 3 ↦ 5)).toCriticalGroup
        (hingeEtaDiv (fun _ ↦ 5) 0 1 (by decide) (by decide))) = 4 ∧
      addOrderOf ((hingeGraph_connected (fun _ : Fin 3 ↦ 5)).toCriticalGroup
        (hingeDeltaDiv (fun _ ↦ 5))) = 7 ∧
      addOrderOf ((hingeGraph_connected (fun _ : Fin 3 ↦ 5)).toCriticalGroup
        (hingeEpsilonDiv (fun _ ↦ 5) 0 (by decide))) = 28 ∧
      AddCommGroup.invariantFactors (sameBaseHingeGraph 5 3).criticalGroup = [4, 28] ∧
      AddGroup.rank (sameBaseHingeGraph 5 3).criticalGroup = 2 ∧
      ¬ IsAddCyclic (sameBaseHingeGraph 5 3).criticalGroup := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [natCard_criticalGroup_sameBaseHingeGraph (k := 5) (n := 3) (by decide) (by decide)]; decide
  · rw [addOrderOf_sameBase_hingeEtaDiv (k := 5) (n := 3) (by decide) 0 1 (by decide)]
  · rw [addOrderOf_sameBase_hingeDeltaDiv (k := 5) (n := 3) (by decide) (by decide)]
  · rw [addOrderOf_sameBase_hingeEpsilonDiv (k := 5) (n := 3) (by decide) (by decide) 0]
  · rw [invariantFactors_criticalGroup_sameBaseHingeGraph (k := 5) (n := 3)
      (by decide) (by decide)]; decide
  · rw [rank_criticalGroup_sameBaseHingeGraph (k := 5) (n := 3) (by decide) (by decide)]
  · exact not_isAddCyclic_criticalGroup_sameBaseHingeGraph (k := 5) (n := 3)
      (by decide) (by decide)

/-- Concrete Figure 11 (`nonexample.pdf`) witness on `H_{5,3}`: forming a linear combination of
non-adjacent `η` divisors `3 • η_{0,1} + 2 • η_{2,1}` assigns `3` on cycle `0`, `2` on cycle `2`,
and `-5` on cycle `1`, violating the `|D(v)| < k - 1 = 4` bound used for adjacent `η` divisors. -/
theorem nonexample_eta_combo_H53 :
    let k : Fin 3 → ℕ := fun _ ↦ 5
    have hk : ∀ i : Fin 3, 3 ≤ k i := fun _ ↦ by decide
    let D : HingeVertex k → ℤ :=
      (3 : ℤ) • hingeEta k 0 1 (hk 0) (hk 1) + (2 : ℤ) • hingeEta k 2 1 (hk 2) (hk 1)
    D (firstInternal 0 (hk 0)) = 3 ∧
      D (firstInternal 2 (hk 2)) = 2 ∧
      D (firstInternal 1 (hk 1)) = -5 := by
  dsimp only []
  refine ⟨?_, ?_, ?_⟩ <;> simp [hingeEta_apply]

end Papers.arxiv_2210_01793
