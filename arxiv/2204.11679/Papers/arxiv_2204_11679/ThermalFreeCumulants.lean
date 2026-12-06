module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Pappalardi, Laura Foini, Jorge
   Kurchan, "Eigenstate Thermalization Hypothesis and Free Probability", arXiv:2204.11679 (v2),
   https://arxiv.org/abs/2204.11679, DOI: https://doi.org/10.1103/PhysRevLett.129.170603.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11679.ThermalCorrelators
public import Papers.arxiv_2204_11679.DiagramsAndNoncrossing
public import TauCeti.Probability.FreeProbability.Cumulant.Basic
public import TauCeti.Probability.FreeProbability.Cumulant.Free
public import TauCeti.Probability.FreeProbability.Cumulant.Series
public import TauCeti.Combinatorics.NoncrossingPartition.Kreweras
public import TauCeti.Analysis.CStarAlgebra.Action.Gibbs
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Data.Finset.Sort

/-!
# Thermal Free Cumulants, Kreweras Dual Face Loops, and Centered Moments

Formalization of `arXiv:2204.11679v2` (Eqs. (7)–(8), (10)–(13), SM Sec. 1 and Sec. 5)
on canonical `TauCeti` Gibbs states and free cumulants: Kreweras dual face-loop cycles and
explicit `NC(4)` duality, thermal free cumulants and diagonal variance decomposition,
time-translation invariance and the centered $q = 4$ formula, mixed $k_2$/fourth-moment
vanishing results, and Voiculescu's Stieltjes and $R$-transform generating series under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
namespace Papers.arxiv_2204_11679
open Finset
open scoped ComplexOrder MatrixOrder

/-! ## 1. Kreweras Dual Face Loops and Exact `q = 4` Correspondence -/
section KrewerasDualLoops

private lemma one_lt_of_lt {q : ℕ} [NeZero q] {a b : Fin q} (h : a < b) : 1 < q :=
  Nat.lt_of_le_of_ne (NeZero.pos q) fun hq =>
    h.ne (by have : q = 1 := hq.symm; subst this; exact Subsingleton.elim _ _)

private lemma finRotate_eq_add_one {q : ℕ} [NeZero q] (r : Fin q) : finRotate q r = r + 1 := by
  obtain ⟨_ | m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  · exact Subsingleton.elim _ _
  · by_cases hlt : r.val < m + 1
    · ext; simp [finRotate_of_lt hlt, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 2),
        Nat.mod_eq_of_lt (by omega : r.val + 1 < m + 2)]
    · have : r = Fin.last (m + 1) := Fin.ext (by rw [Fin.val_last]; omega)
      subst this; simp

private lemma mem_uIoc_succ_iff {q : ℕ} [NeZero q] (hq1 : 1 < q) {r : Fin q}
    (hr : r + 1 ≠ 0) (z : Fin q) : z ∈ Set.uIoc r (r + 1) ↔ z = r + 1 := by
  have hv : (r + 1).val = (r.val + 1) % q := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hq1]
  have hr1 : (r + 1).val = r.val + 1 := by
    rcases Nat.lt_or_ge (r.val + 1) q with hlt | hge
    · rwa [Nat.mod_eq_of_lt hlt] at hv
    · exfalso; apply hr; ext; rw [hv, show r.val + 1 = q by omega, Nat.mod_self, Fin.val_zero]
  simp only [Set.mem_uIoc, Fin.lt_def, Fin.le_def, hr1, Fin.ext_iff]; omega

private lemma mem_uIoc_last_iff {q : ℕ} [NeZero q] (hq1 : 1 < q) {r : Fin q}
    (hr : r + 1 = 0) (z : Fin q) : z ∈ Set.uIoc r 0 ↔ z ≠ 0 := by
  have hv : (r.val + 1) % q = 0 := by
    simpa [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hq1] using congrArg Fin.val hr
  have hle : z.val ≤ r.val := by
    by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  simp only [Set.mem_uIoc, Fin.lt_def, Fin.le_def, Fin.val_zero, ne_eq, Fin.ext_iff]; omega

/-- An adjacent pair `r, r + 1` belongs to the same block of `P.kreweras` iff
`{r + 1}` is a singleton block of `P`. -/
theorem mem_part_kreweras_succ_iff {q : ℕ} [NeZero q]
    (P : Finpartition (univ : Finset (Fin q))) (r : Fin q) :
    r + 1 ∈ P.kreweras.part r ↔ P.part (r + 1) = {r + 1} := by
  rcases eq_or_ne q 1 with rfl | hne
  · rw [Subsingleton.elim (r + 1) r]
    simp [P.kreweras.mem_part_self.mpr (mem_univ r),
      eq_singleton_iff_unique_mem.mpr ⟨P.mem_part_self.mpr (mem_univ r),
        fun _ _ => Subsingleton.elim _ _⟩]
  · have hq1 : 1 < q := Nat.lt_of_le_of_ne (NeZero.pos q) hne.symm
    rw [Finpartition.mem_part_kreweras_iff]
    by_cases hr : r + 1 = 0
    · simp only [hr, mem_univ, true_and, mem_uIoc_last_iff hq1 hr]
      exact ⟨fun h => eq_singleton_iff_unique_mem.mpr ⟨P.mem_part_self.mpr (mem_univ _),
        fun b hb => by_contra fun hb0 => h b 0 (Finpartition.mem_part_comm.mp hb) hb0 rfl⟩,
        fun h a b hb ha hb0 => by
          subst hb0; exact ha (mem_singleton.mp (h ▸ Finpartition.mem_part_comm.mp hb))⟩
    · simp only [mem_univ, true_and, mem_uIoc_succ_iff hq1 hr]
      exact ⟨fun h => eq_singleton_iff_unique_mem.mpr ⟨P.mem_part_self.mpr (mem_univ _),
        fun b hb => h (r + 1) b hb rfl⟩,
        fun h a b hb ha => by subst ha; rw [h] at hb; exact mem_singleton.mp hb⟩

private lemma toVertex_succ_eq_iff_mem_part {q : ℕ} [NeZero q]
    (P : Finpartition (univ : Finset (Fin q))) (r : Fin q) :
    toVertex P r = toVertex P (r + 1) ↔ r + 1 ∈ P.part r := by
  rw [toVertex_eq_iff]
  exact ⟨fun h => h ▸ P.mem_part_self.mpr (mem_univ _),
    fun h => (P.part_eq_of_mem (P.part_mem.mpr (mem_univ r)) h).symm⟩

/-- Adjacent vertices in the Kreweras dual diagram coincide iff `{r + 1}` is a singleton. -/
theorem toVertex_ethDualPartition_succ_eq_iff {q : ℕ} [NeZero q]
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q))) (r : Fin q) :
    toVertex (ethDualPartition π).1 r = toVertex (ethDualPartition π).1 (r + 1) ↔
      π.1.part (r + 1) = {r + 1} := by
  rw [toVertex_succ_eq_iff_mem_part, ethDualPartition_apply,
    TauCeti.NoncrossingPartition.coe_kreweras, mem_part_kreweras_succ_iff]

/-- Edge `r` is a self-loop in `DiagramVertex π.1` iff `{r}` is a singleton in dual. -/
theorem toVertex_succ_eq_iff_part_ethDualPartition_eq_singleton {q : ℕ} [NeZero q]
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q))) (r : Fin q) :
    toVertex π.1 r = toVertex π.1 (r + 1) ↔ (ethDualPartition π).1.part r = {r} := by
  have h1 : toVertex π.1 r = toVertex π.1 (r + 1) ↔
      (r - 1) + 1 ∈ ((TauCeti.NoncrossingPartition.rotate q).symm π).1.part (r - 1) := by
    rw [toVertex_succ_eq_iff_mem_part, TauCeti.NoncrossingPartition.mem_part_rotate_symm,
      finRotate_eq_add_one, finRotate_eq_add_one, sub_add_cancel]
  rw [h1, ← TauCeti.NoncrossingPartition.kreweras_kreweras π,
    TauCeti.NoncrossingPartition.coe_kreweras, mem_part_kreweras_succ_iff, sub_add_cancel,
    ethDualPartition_apply]

/-- Edge `r` connects two distinct vertices iff `r` is not a singleton in `ethDualPartition π`. -/
theorem edgeSrc_ne_edgeDst_iff {q : ℕ} [NeZero q]
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q))) (r : Fin q) :
    edgeSrc π.1 r ≠ edgeDst π.1 r ↔ (ethDualPartition π).1.part r ≠ {r} := by
  rw [edgeSrc_apply, edgeDst_apply, ne_eq, ne_eq,
    toVertex_succ_eq_iff_part_ethDualPartition_eq_singleton]

/-- A noncrossing partition and its Kreweras dual meet at `⊥`. -/
theorem inf_ethDualPartition_eq_bot {q : ℕ}
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q))) :
    π ⊓ ethDualPartition π = ⊥ := by
  refine Subtype.ext (Finpartition.ext_of_part fun a _ => ?_)
  rw [TauCeti.NoncrossingPartition.coe_inf, TauCeti.NoncrossingPartition.coe_bot,
    Finpartition.part_bot (mem_univ a)]
  refine eq_singleton_iff_unique_mem.mpr
    ⟨(π.1 ⊓ (ethDualPartition π).1).mem_part_self.mpr (mem_univ a), fun b hb => ?_⟩
  rw [Finpartition.part_inf, mem_inter] at hb
  have hle : (ethDualPartition π).1 ≤ π.1.kreweras := by
    rw [ethDualPartition_apply, TauCeti.NoncrossingPartition.coe_kreweras]
  rw [Finpartition.le_kreweras_iff] at hle
  by_contra hne; rcases lt_or_gt_of_ne hne with hba | hab
  · exact (hle b a (Finpartition.mem_part_comm.mp hb.2)
      b a (Finpartition.mem_part_comm.mp hb.1)).1 ⟨le_rfl, hba, le_rfl⟩
  · exact (hle a b hb.2 a b hb.1).1 ⟨le_rfl, hab, le_rfl⟩

/-- A noncrossing partition and its Kreweras dual join to `⊤`. -/
theorem sup_ethDualPartition_eq_top {q : ℕ}
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q))) :
    π ⊔ ethDualPartition π = ⊤ := TauCeti.NoncrossingPartition.sup_kreweras_eq_top π

/-- Every Kreweras dual block injects into `DiagramVertex π.1`. -/
theorem injOn_toVertex_mem_ethDualPartition {q : ℕ}
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q)))
    {B : Finset (Fin q)} (hB : B ∈ (ethDualPartition π).1.parts) :
    Set.InjOn (toVertex π.1) B := by
  intro a ha b hb heq; rw [toVertex_eq_iff] at heq
  have hinf : b ∈ (π ⊓ ethDualPartition π).1.part a := by
    rw [TauCeti.NoncrossingPartition.coe_inf, Finpartition.part_inf, mem_inter]
    exact ⟨heq ▸ π.1.mem_part_self.mpr (mem_univ b),
      by rwa [(ethDualPartition π).1.part_eq_of_mem hB ha]⟩
  rw [inf_ethDualPartition_eq_bot, TauCeti.NoncrossingPartition.coe_bot,
    Finpartition.part_bot (mem_univ a), mem_singleton] at hinf
  exact hinf.symm

private lemma fin_sub_one_val {q : ℕ} [NeZero q] (hq1 : 1 < q) {x : Fin q} (hx : x ≠ 0) :
    (x - 1).val = x.val - 1 := by
  have hx0 : 0 < x.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx)
  have h : q - 1 + x.val = (x.val - 1) + q := by omega
  simp only [Fin.sub_def, Fin.val_one', Nat.mod_eq_of_lt hq1]
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mem_Ioo_of_noncrossing {q : ℕ}
    (σ : TauCeti.NoncrossingPartition (univ : Finset (Fin q)))
    {B : Finset (Fin q)} (hB : B ∈ σ.1.parts) {x y a b : Fin q}
    (hx : x ∈ B) (hy : y ∈ B) (ha : σ.1.part a ≠ B) (hb : b ∈ σ.1.part a)
    (hxa : x < a) (hay : a < y) : x < b ∧ b < y := by
  have hBx := σ.1.part_eq_of_mem hB hx; have hBy := σ.1.part_eq_of_mem hB hy
  have hba := σ.1.part_eq_of_mem (σ.1.part_mem.mpr (mem_univ a)) hb
  have hbB : b ∉ B := fun h => ha (hba.symm.trans (σ.1.part_eq_of_mem hB h))
  refine ⟨by by_contra hle; exact ha (hba.symm.trans ((σ.2.part_eq_part (mem_univ b) (mem_univ x)
    hba (hBx.trans hBy.symm) (lt_of_le_of_ne (not_lt.mp hle) fun h => hbB (h ▸ hx))
    hxa hay).trans hBx)),
    by by_contra hle; exact ha ((σ.2.part_eq_part (mem_univ x) (mem_univ a)
      (hBx.trans hBy.symm) hba.symm hxa hay
      (lt_of_le_of_ne (not_lt.mp hle) fun h => hbB (h.symm ▸ hy))).symm.trans hBx)⟩

private lemma pred_mem_part_kreweras_of_consecutive {q : ℕ} [NeZero q]
    (σ : TauCeti.NoncrossingPartition (univ : Finset (Fin q)))
    {B : Finset (Fin q)} (hB : B ∈ σ.1.parts) (hBne : B.Nonempty) {u v : Fin q}
    (hu : u ∈ B) (hv : v ∈ B)
    (hstep : (u < v ∧ ∀ z ∈ B, ¬ (u < z ∧ z < v)) ∨ (u = B.max' hBne ∧ v = B.min' hBne)) :
    v - 1 ∈ σ.1.kreweras.part u := by
  have hBu := σ.1.part_eq_of_mem hB hu; have hBv := σ.1.part_eq_of_mem hB hv
  rcases hstep with ⟨huv, hgap⟩ | ⟨rfl, rfl⟩
  · by_cases hv1 : v = u + 1
    · simp [hv1, σ.1.kreweras.mem_part_self.mpr (mem_univ _)]
    · have hq1 := one_lt_of_lt huv
      have hv0 : v ≠ 0 := fun h => (Fin.zero_le u).not_gt (h ▸ huv)
      have hv1' := fin_sub_one_val hq1 hv0
      have huv1 : u.val + 1 < v.val := by
        by_contra hle; exact hv1 (Fin.ext (by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt (by omega)]
          omega))
      have huoc : ∀ z, z ∈ Set.uIoc u (v - 1) ↔ u < z ∧ z < v := fun z => by
        simp only [Set.mem_uIoc, Fin.lt_def, Fin.le_def, hv1']; omega
      rw [Finpartition.mem_part_kreweras_iff]; simp only [mem_univ, huoc, true_and]
      exact fun a b hb ⟨hua, hav⟩ => mem_Ioo_of_noncrossing σ hB hu hv
        (fun h => hgap a (h ▸ σ.1.mem_part_self.mpr (mem_univ a)) ⟨hua, hav⟩) hb hua hav
  · set m := B.min' hBne; set M := B.max' hBne
    rcases eq_or_lt_of_le (B.min'_le M hu) with hm_eq | hm_lt
    · have hBm : σ.1.part m = {m} := eq_singleton_iff_unique_mem.mpr
        ⟨σ.1.mem_part_self.mpr (mem_univ m), fun z hz => le_antisymm
          (le_trans (B.le_max' z (hBv ▸ hz)) (le_of_eq hm_eq.symm)) (B.min'_le z (hBv ▸ hz))⟩
      have hs := (mem_part_kreweras_succ_iff σ.1 (m - 1)).mpr (by rwa [sub_add_cancel])
      rw [sub_add_cancel] at hs; exact Finpartition.mem_part_comm.mp (hm_eq ▸ hs)
    · have hq1 := one_lt_of_lt hm_lt
      by_cases hm0 : m = 0
      · by_cases hlast : M = (0 : Fin q) - 1
        · rw [hm0, ← hlast]; exact σ.1.kreweras.mem_part_self.mpr (mem_univ _)
        · have h01 : ((0 : Fin q) - 1).val = q - 1 := by
            rw [Fin.sub_def, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hq1, Nat.add_zero]
            exact Nat.mod_eq_of_lt (by omega)
          have hu_lt : M.val < q - 1 := by by_contra hge; exact hlast (Fin.ext (by rw [h01]; omega))
          have huoc : ∀ z, z ∈ Set.uIoc M ((0 : Fin q) - 1) ↔ M < z := fun z => by
            simp only [Set.mem_uIoc, Fin.lt_def, Fin.le_def, h01]; omega
          rw [hm0, Finpartition.mem_part_kreweras_iff]; simp only [mem_univ, huoc, true_and]
          intro a b hb ha
          have hne : σ.1.part a ≠ B := fun h =>
            (B.le_max' a (h ▸ σ.1.mem_part_self.mpr (mem_univ a))).not_gt ha
          have hba := σ.1.part_eq_of_mem (σ.1.part_mem.mpr (mem_univ a)) hb
          have hbB : b ∉ B := fun h => hne (hba.symm.trans (σ.1.part_eq_of_mem hB h))
          by_contra hle
          exact hne (hba.symm.trans ((σ.2.part_eq_part (mem_univ m) (mem_univ b)
            (hBv.trans hBu.symm) hba (lt_of_le_of_ne (hm0 ▸ Fin.zero_le b) fun h =>
              hbB (by rw [← h]; exact B.min'_mem hBne))
            (lt_of_le_of_ne (not_lt.mp hle) fun h => hbB (h ▸ hu)) ha).symm.trans hBv))
      · have hm1 := fin_sub_one_val hq1 hm0
        have hmpos : 0 < m.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hm0)
        have hlt_val : m.val < M.val := hm_lt
        have huoc : ∀ z, z ∈ Set.uIoc M (m - 1) ↔ m ≤ z ∧ z ≤ M := fun z => by
          simp only [Set.mem_uIoc, Fin.lt_def, Fin.le_def, hm1]; omega
        rw [Finpartition.mem_part_kreweras_iff]; simp only [mem_univ, huoc, true_and]
        intro a b hb ⟨hma, haM⟩
        by_cases haB : a ∈ B
        · have hbB : b ∈ B := by rwa [← σ.1.part_eq_of_mem hB haB]
          exact ⟨B.min'_le b hbB, B.le_max' b hbB⟩
        · have h := mem_Ioo_of_noncrossing σ hB hv hu
            (fun h => haB (h ▸ σ.1.mem_part_self.mpr (mem_univ a))) hb
            (lt_of_le_of_ne hma fun h => haB (h ▸ hv))
            (lt_of_le_of_ne haM fun h => haB (h.symm ▸ hu))
          exact ⟨h.1.le, h.2.le⟩

/-- Consecutive elements in a block `B` of `ethDualPartition π` have matching endpoints. -/
theorem edgeDst_eq_edgeSrc_of_consecutive_ethDual {q : ℕ} [NeZero q]
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q)))
    {B : Finset (Fin q)} (hB : B ∈ (ethDualPartition π).1.parts) (hBne : B.Nonempty)
    {u v : Fin q} (hu : u ∈ B) (hv : v ∈ B)
    (hstep : (u < v ∧ ∀ z ∈ B, ¬ (u < z ∧ z < v)) ∨ (u = B.max' hBne ∧ v = B.min' hBne)) :
    edgeDst π.1 u = edgeSrc π.1 v := by
  have h1 := pred_mem_part_kreweras_of_consecutive (ethDualPartition π) hB hBne hu hv hstep
  rw [ethDualPartition_apply, ← TauCeti.NoncrossingPartition.coe_kreweras,
    TauCeti.NoncrossingPartition.kreweras_kreweras,
    TauCeti.NoncrossingPartition.mem_part_rotate_symm,
    finRotate_eq_add_one, finRotate_eq_add_one, sub_add_cancel] at h1
  rw [edgeDst_apply, edgeSrc_apply, toVertex_eq_iff]
  exact (π.1.part_eq_of_mem (π.1.part_mem.mpr (mem_univ (u + 1))) h1).symm

private lemma isDirectedWalk_of_isChain {q : ℕ} [NeZero q]
    (P : Finpartition (univ : Finset (Fin q))) :
    ∀ (w : List (Fin q)) (hw : w ≠ []) (v : DiagramVertex P),
      w.IsChain (fun u v => edgeDst P u = edgeSrc P v) → edgeDst P (w.getLast hw) = v →
      IsDirectedWalk P (edgeSrc P (w.head hw)) v w
  | [], hw, _, _, _ => absurd rfl hw
  | [x], _, _, _, h => by simpa [List.head_cons, List.getLast_singleton] using h
  | _ :: y :: xs, _, v, hc, hl => by
    rw [List.isChain_cons_cons] at hc; rw [List.head_cons, isDirectedWalk_cons]
    exact ⟨rfl, hc.1 ▸ isDirectedWalk_of_isChain P (y :: xs) (by simp) v hc.2 (by simpa using hl)⟩

private lemma getLast_pairwise_le {α : Type*} [LinearOrder α] :
    ∀ (l : List α) (hl : l ≠ []), l.Pairwise (· < ·) → ∀ y ∈ l, y ≤ l.getLast hl
  | [], hl, _, _, _ => absurd rfl hl
  | [_], _, _, _, hy => by simp at hy; simp [hy]
  | _ :: b :: l, _, hp, y, hy => by
    have ih := getLast_pairwise_le (b :: l) (List.cons_ne_nil b l) (List.pairwise_cons.mp hp).2
    rw [List.getLast_cons (List.cons_ne_nil b l)]
    rcases List.mem_cons.mp hy with rfl | hy'
    exacts [((List.pairwise_cons.mp hp).1 b (by simp)).le.trans (ih b (by simp)), ih y hy']

private lemma head_sort_eq_min' {q : ℕ} {B : Finset (Fin q)} (hB : B.Nonempty)
    (hne : B.sort ≠ []) : B.sort.head hne = B.min' hB := by
  refine le_antisymm ?_ (B.min'_le _ ((Finset.mem_sort _).mp (List.head_mem hne)))
  have hmin : B.min' hB ∈ B.sort := (Finset.mem_sort _).mpr (B.min'_mem hB)
  have hp : B.sort.Pairwise (· < ·) := B.sortedLT_sort.pairwise
  generalize B.sort = L at hne hmin hp ⊢
  cases L with
  | nil => exact absurd rfl hne
  | cons _ _ =>
    rw [List.head_cons]; rcases List.mem_cons.mp hmin with rfl | hl
    exacts [le_rfl, ((List.pairwise_cons.mp hp).1 _ hl).le]

/-- **Simple face-loop theorem**: every block `B` of `ethDualPartition π` ordered as `B.sort`
traces a simple directed cycle in `DiagramVertex π.1` visiting pairwise distinct vertices. -/
theorem ethDualPartition_block_isSimpleDirectedCycle {q : ℕ} [NeZero q]
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q)))
    {B : Finset (Fin q)} (hB : B ∈ (ethDualPartition π).1.parts)
    (hBne : B.Nonempty := (ethDualPartition π).1.nonempty_of_mem_parts hB) :
    B.sort ≠ [] ∧
      IsDirectedWalk π.1 (edgeSrc π.1 (B.min' hBne)) (edgeSrc π.1 (B.min' hBne)) B.sort ∧
      B.sort.Nodup ∧ (B.sort.map (edgeSrc π.1)).Nodup := by
  have hne : B.sort ≠ [] := fun h => by
    have hc := B.length_sort (· ≤ ·)
    rw [h, List.length_nil] at hc
    exact hBne.card_pos.ne' hc.symm
  have hchain : B.sort.IsChain (fun u v => edgeDst π.1 u = edgeSrc π.1 v) := by
    have h := (Finset.isChain_map_sort_iff (s := B)
      (r := fun u v => edgeDst π.1 u = edgeSrc π.1 v) (g := id)).mpr fun x hx y hy hxy hadj =>
      edgeDst_eq_edgeSrc_of_consecutive_ethDual π hB hBne hx hy
        (Or.inl ⟨hxy, fun z hz ⟨hxz, hzy⟩ => (hadj z hz).elim hxz.not_ge hzy.not_ge⟩)
    rwa [List.map_id] at h
  have hmax : B.sort.getLast hne = B.max' hBne :=
    le_antisymm (B.le_max' _ ((Finset.mem_sort _).mp (List.getLast_mem hne)))
      (getLast_pairwise_le B.sort hne B.sortedLT_sort.pairwise _
        ((Finset.mem_sort _).mpr (B.max'_mem hBne)))
  have hlast : edgeDst π.1 (B.sort.getLast hne) = edgeSrc π.1 (B.min' hBne) := by
    rw [hmax]; exact edgeDst_eq_edgeSrc_of_consecutive_ethDual π hB hBne (B.max'_mem hBne)
      (B.min'_mem hBne) (Or.inr ⟨rfl, rfl⟩)
  have hwalk := isDirectedWalk_of_isChain π.1 B.sort hne _ hchain hlast
  rw [head_sort_eq_min' hBne hne] at hwalk
  exact ⟨hne, hwalk, B.sortedLT_sort.nodup, B.sortedLT_sort.nodup.map_on fun a ha b hb =>
    injOn_toVertex_mem_ethDualPartition π hB ((Finset.mem_sort _).mp ha)
      ((Finset.mem_sort _).mp hb)⟩

/-! ### Explicit `q = 4` Noncrossing Partitions and Kreweras Dual Pairs -/

/-- `{{0, 1}, {2, 3}}` in `NC(4)`. -/
def ncFin4Pair0123 : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) :=
  ⟨⟨{{0, 1}, {2, 3}}, by decide, by decide, by decide⟩, by decide⟩
/-- `{{0, 3}, {1, 2}}` in `NC(4)`. -/
def ncFin4Pair0312 : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) :=
  ⟨⟨{{0, 3}, {1, 2}}, by decide, by decide, by decide⟩, by decide⟩
/-- `{{0, 2}, {1}, {3}}` in `NC(4)`. -/
def ncFin4Pair02 : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) :=
  ⟨⟨{{0, 2}, {1}, {3}}, by decide, by decide, by decide⟩, by decide⟩
/-- `{{1, 3}, {0}, {2}}` in `NC(4)`. -/
def ncFin4Pair13 : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) :=
  ⟨⟨{{1, 3}, {0}, {2}}, by decide, by decide, by decide⟩, by decide⟩
/-- `{{0, 1, 2}, {3}}` in `NC(4)`. -/
def ncFin4Triple012 : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) :=
  ⟨⟨{{0, 1, 2}, {3}}, by decide, by decide, by decide⟩, by decide⟩
/-- `{{1, 2, 3}, {0}}` in `NC(4)`. -/
def ncFin4Triple123 : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) :=
  ⟨⟨{{1, 2, 3}, {0}}, by decide, by decide, by decide⟩, by decide⟩
/-- `{{2, 3, 0}, {1}}` in `NC(4)`. -/
def ncFin4Triple230 : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) :=
  ⟨⟨{{2, 3, 0}, {1}}, by decide, by decide, by decide⟩, by decide⟩
/-- `{{3, 0, 1}, {2}}` in `NC(4)`. -/
def ncFin4Triple301 : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) :=
  ⟨⟨{{3, 0, 1}, {2}}, by decide, by decide, by decide⟩, by decide⟩
/-- `{{0, 1}, {2}, {3}}` in `NC(4)`. -/
def ncFin4Adj01 : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) :=
  ⟨⟨{{0, 1}, {2}, {3}}, by decide, by decide, by decide⟩, by decide⟩
/-- `{{1, 2}, {3}, {0}}` in `NC(4)`. -/
def ncFin4Adj12 : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) :=
  ⟨⟨{{1, 2}, {3}, {0}}, by decide, by decide, by decide⟩, by decide⟩
/-- `{{2, 3}, {0}, {1}}` in `NC(4)`. -/
def ncFin4Adj23 : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) :=
  ⟨⟨{{2, 3}, {0}, {1}}, by decide, by decide, by decide⟩, by decide⟩
/-- `{{3, 0}, {1}, {2}}` in `NC(4)`. -/
def ncFin4Adj30 : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) :=
  ⟨⟨{{3, 0}, {1}, {2}}, by decide, by decide, by decide⟩, by decide⟩

@[simp] theorem ncFin4Pair0123_parts : ncFin4Pair0123.1.parts = {{0, 1}, {2, 3}} := by rfl
@[simp] theorem ncFin4Pair0312_parts : ncFin4Pair0312.1.parts = {{0, 3}, {1, 2}} := by rfl
@[simp] theorem ncFin4Pair02_parts : ncFin4Pair02.1.parts = {{0, 2}, {1}, {3}} := by rfl
@[simp] theorem ncFin4Pair13_parts : ncFin4Pair13.1.parts = {{1, 3}, {0}, {2}} := by rfl
@[simp] theorem ncFin4Triple012_parts : ncFin4Triple012.1.parts = {{0, 1, 2}, {3}} := by rfl
@[simp] theorem ncFin4Triple123_parts : ncFin4Triple123.1.parts = {{1, 2, 3}, {0}} := by rfl
@[simp] theorem ncFin4Triple230_parts : ncFin4Triple230.1.parts = {{2, 3, 0}, {1}} := by rfl
@[simp] theorem ncFin4Triple301_parts : ncFin4Triple301.1.parts = {{3, 0, 1}, {2}} := by rfl
@[simp] theorem ncFin4Adj01_parts : ncFin4Adj01.1.parts = {{0, 1}, {2}, {3}} := by rfl
@[simp] theorem ncFin4Adj12_parts : ncFin4Adj12.1.parts = {{1, 2}, {3}, {0}} := by rfl
@[simp] theorem ncFin4Adj23_parts : ncFin4Adj23.1.parts = {{2, 3}, {0}, {1}} := by rfl
@[simp] theorem ncFin4Adj30_parts : ncFin4Adj30.1.parts = {{3, 0}, {1}, {2}} := by rfl
theorem ncFin4Pair02_coe : ncFin4Pair02.1 = fin4Pair02 :=
  Finpartition.ext (by rw [ncFin4Pair02_parts, fin4Pair02_parts])
theorem ncFin4Pair13_coe : ncFin4Pair13.1 = fin4Pair13 :=
  Finpartition.ext (by rw [ncFin4Pair13_parts, fin4Pair13_parts])

private lemma rot4_eq {π σ : TauCeti.NoncrossingPartition (univ : Finset (Fin 4))}
    {s₁ s₂ : Finset (Finset (Fin 4))} (hπ : π.1.parts = s₁) (hσ : σ.1.parts = s₂)
    (h : s₁.image (fun B => B.map (finRotate 4).toEmbedding) = s₂) :
    TauCeti.NoncrossingPartition.rotate 4 π = σ :=
  Subtype.ext (Finpartition.ext
    (by rw [TauCeti.NoncrossingPartition.parts_rotate, hπ, hσ]; exact h))

private lemma dual_of_rot {π₀ σ₀ π σ : TauCeti.NoncrossingPartition (univ : Finset (Fin 4))}
    {s₁ s₂ s₃ s₄ : Finset (Finset (Fin 4))} (h₀ : ethDualPartition π₀ = σ₀)
    (hπ₀ : π₀.1.parts = s₁) (hσ₀ : σ₀.1.parts = s₂) (hπ : π.1.parts = s₃) (hσ : σ.1.parts = s₄)
    (h1 : s₁.image (fun B => B.map (finRotate 4).toEmbedding) = s₃ := by decide)
    (h2 : s₂.image (fun B => B.map (finRotate 4).toEmbedding) = s₄ := by decide) :
    ethDualPartition π = σ := by
  rw [← rot4_eq hπ₀ hπ h1, ethDualPartition_apply,
    TauCeti.NoncrossingPartition.kreweras_rotate, ← ethDualPartition_apply, h₀]
  exact rot4_eq hσ₀ hσ h2

private lemma dual_symm_of_rot {π₀ σ₀ σ : TauCeti.NoncrossingPartition (univ : Finset (Fin 4))}
    {s₁ s₂ : Finset (Finset (Fin 4))} (h₀ : ethDualPartition π₀ = σ₀)
    (hσ : σ.1.parts = s₁) (hπ₀ : π₀.1.parts = s₂)
    (h : s₁.image (fun B => B.map (finRotate 4).toEmbedding) = s₂ := by decide) :
    ethDualPartition σ₀ = σ := by
  rw [← h₀, ethDualPartition_apply, ethDualPartition_apply,
    TauCeti.NoncrossingPartition.kreweras_kreweras]
  exact (OrderIso.symm_apply_eq _).mpr (rot4_eq hσ hπ₀ h).symm

private lemma kreweras_fin4_aux {π σ : TauCeti.NoncrossingPartition (univ : Finset (Fin 4))}
    {s₁ s₂ : Finset (Finset (Fin 4))} (hπ : π.1.parts = s₁) (hσ : σ.1.parts = s₂)
    (f g : Fin 4 → Finset (Fin 4))
    (hf : ∀ a : Fin 4, f a ∈ s₁ ∧ a ∈ f a) (hg : ∀ a : Fin 4, g a ∈ s₂ ∧ a ∈ g a)
    (hcheck : ∀ a y : Fin 4, y ∈ g a ↔ ∀ c : Fin 4,
      (a < c ∧ c ≤ y ∨ y < c ∧ c ≤ a) → ∀ b ∈ f c, a < b ∧ b ≤ y ∨ y < b ∧ b ≤ a) :
    ethDualPartition π = σ := by
  refine Subtype.ext (Finpartition.ext_of_part fun a _ => ?_)
  rw [ethDualPartition_apply, TauCeti.NoncrossingPartition.coe_kreweras]
  have hp : ∀ c, π.1.part c = f c := fun c => π.1.part_eq_of_mem (hπ ▸ (hf c).1) (hf c).2
  ext y; rw [Finpartition.mem_part_kreweras_iff, σ.1.part_eq_of_mem (hσ ▸ (hg a).1) (hg a).2,
    hcheck a y]; simp only [mem_univ, Set.mem_uIoc, true_and]
  exact ⟨fun h c hc b hb => h c b (by rwa [hp c]) hc,
    fun h c b hb hc => h c hc b (by rwa [← hp c])⟩

theorem ethDual_ncFin4Pair0123 : ethDualPartition ncFin4Pair0123 = ncFin4Pair13 :=
  kreweras_fin4_aux ncFin4Pair0123_parts ncFin4Pair13_parts
    (fun a => if a = 0 ∨ a = 1 then {0, 1} else {2, 3})
    (fun a => if a = 0 then {0} else if a = 2 then {2} else {1, 3})
    (by decide) (by decide) (by decide)
theorem ethDual_ncFin4Pair0312 : ethDualPartition ncFin4Pair0312 = ncFin4Pair02 :=
  dual_of_rot ethDual_ncFin4Pair0123 ncFin4Pair0123_parts ncFin4Pair13_parts
    ncFin4Pair0312_parts ncFin4Pair02_parts
theorem ethDual_ncFin4Pair13 : ethDualPartition ncFin4Pair13 = ncFin4Pair0312 :=
  dual_symm_of_rot ethDual_ncFin4Pair0123 ncFin4Pair0312_parts ncFin4Pair0123_parts
theorem ethDual_ncFin4Pair02 : ethDualPartition ncFin4Pair02 = ncFin4Pair0123 :=
  dual_symm_of_rot ethDual_ncFin4Pair0312 ncFin4Pair0123_parts ncFin4Pair0312_parts
theorem ethDual_ncFin4Triple012 : ethDualPartition ncFin4Triple012 = ncFin4Adj23 :=
  kreweras_fin4_aux ncFin4Triple012_parts ncFin4Adj23_parts
    (fun a => if a = 3 then {3} else {0, 1, 2})
    (fun a => if a = 0 then {0} else if a = 1 then {1} else {2, 3})
    (by decide) (by decide) (by decide)
theorem ethDual_ncFin4Triple123 : ethDualPartition ncFin4Triple123 = ncFin4Adj30 :=
  dual_of_rot ethDual_ncFin4Triple012 ncFin4Triple012_parts ncFin4Adj23_parts
    ncFin4Triple123_parts ncFin4Adj30_parts
theorem ethDual_ncFin4Triple230 : ethDualPartition ncFin4Triple230 = ncFin4Adj01 :=
  dual_of_rot ethDual_ncFin4Triple123 ncFin4Triple123_parts ncFin4Adj30_parts
    ncFin4Triple230_parts ncFin4Adj01_parts
theorem ethDual_ncFin4Triple301 : ethDualPartition ncFin4Triple301 = ncFin4Adj12 :=
  dual_of_rot ethDual_ncFin4Triple230 ncFin4Triple230_parts ncFin4Adj01_parts
    ncFin4Triple301_parts ncFin4Adj12_parts
theorem ethDual_ncFin4Adj23 : ethDualPartition ncFin4Adj23 = ncFin4Triple301 :=
  dual_symm_of_rot ethDual_ncFin4Triple012 ncFin4Triple301_parts ncFin4Triple012_parts
theorem ethDual_ncFin4Adj30 : ethDualPartition ncFin4Adj30 = ncFin4Triple012 :=
  dual_symm_of_rot ethDual_ncFin4Triple123 ncFin4Triple012_parts ncFin4Triple123_parts
theorem ethDual_ncFin4Adj01 : ethDualPartition ncFin4Adj01 = ncFin4Triple123 :=
  dual_symm_of_rot ethDual_ncFin4Triple230 ncFin4Triple123_parts ncFin4Triple230_parts
theorem ethDual_ncFin4Adj12 : ethDualPartition ncFin4Adj12 = ncFin4Triple230 :=
  dual_symm_of_rot ethDual_ncFin4Triple301 ncFin4Triple230_parts ncFin4Triple301_parts

end KrewerasDualLoops

/-! ## 2. Thermal Free Cumulants and Diagonal Variance Decomposition -/
section ThermalCumulants
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Canonical Gibbs state $\rho_\beta(\cdot) = Z(\beta)^{-1}\mathrm{Tr}(e^{-\beta H}\cdot)$. -/
noncomputable def gibbsStateOfEnergy (E : ι → ℝ) (β : ℝ) : Matrix ι ι ℂ →P[ℂ] ℂ :=
  Matrix.gibbsState (hamiltonianMatrix E) (isHermitian_hamiltonianMatrix E) β
theorem gibbsStateOfEnergy_def (E : ι → ℝ) (β : ℝ) : gibbsStateOfEnergy E β =
    Matrix.gibbsState (hamiltonianMatrix E) (isHermitian_hamiltonianMatrix E) β := by rfl
@[simp] theorem gibbsStateOfEnergy_apply (E : ι → ℝ) (β : ℝ) (A : Matrix ι ι ℂ) :
    gibbsStateOfEnergy E β A =
      Matrix.gibbsState (hamiltonianMatrix E) (isHermitian_hamiltonianMatrix E) β A := by rfl

theorem gibbsStateOfEnergy_eq_trace_div (E : ι → ℝ) (β : ℝ) (A : Matrix ι ι ℂ) :
    gibbsStateOfEnergy E β A = (Matrix.diagonal (fun i => (Real.exp (-β * E i) : ℂ)) * A).trace /
      (partitionFunction E β : ℂ) := by
  have h1 := thermalCorrelator_eq_gibbsState E A β (fun _ : Fin 1 => 0)
  have h2 := thermalCorrelator_apply E A β (fun _ : Fin 1 => 0)
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, heisenbergEvolve_zero] at h1 h2
  rw [← h2, h1, gibbsStateOfEnergy_apply]

theorem gibbsStateOfEnergy_one (E : ι → ℝ) (β : ℝ) : gibbsStateOfEnergy E β 1 = 1 := by
  rw [gibbsStateOfEnergy_eq_trace_div, Matrix.mul_one, Matrix.trace_diagonal,
    show (∑ i : ι, (Real.exp (-β * E i) : ℂ)) = (partitionFunction E β : ℂ) by
      rw [partitionFunction_apply, Complex.ofReal_sum],
    div_self (Complex.ofReal_ne_zero.mpr (partitionFunction_ne_zero E β))]

/-- Multi-operator thermal free cumulant on `s : Finset (Fin q)` under `gibbsStateOfEnergy`. -/
noncomputable def multiThermalFreeCumulant {q : ℕ} (E : ι → ℝ) (As : Fin q → Matrix ι ι ℂ)
    (β : ℝ) (t : Fin q → ℝ) (s : Finset (Fin q)) : ℂ :=
  TauCeti.freeCumulant (gibbsStateOfEnergy E β) (fun r => heisenbergEvolve E (As r) (t r)) s
theorem multiThermalFreeCumulant_def {q : ℕ} (E : ι → ℝ) (As : Fin q → Matrix ι ι ℂ)
    (β : ℝ) (t : Fin q → ℝ) : multiThermalFreeCumulant E As β t = fun s =>
      TauCeti.freeCumulant (gibbsStateOfEnergy E β)
        (fun r => heisenbergEvolve E (As r) (t r)) s := by rfl
@[simp] theorem multiThermalFreeCumulant_apply {q : ℕ} (E : ι → ℝ) (As : Fin q → Matrix ι ι ℂ)
    (β : ℝ) (t : Fin q → ℝ) (s : Finset (Fin q)) : multiThermalFreeCumulant E As β t s =
      TauCeti.freeCumulant (gibbsStateOfEnergy E β)
        (fun r => heisenbergEvolve E (As r) (t r)) s := by rfl

/-- Single-operator $q$-th thermal free cumulant $k_q^\beta(\vec{t})$. -/
noncomputable def thermalFreeCumulant {q : ℕ} (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ)
    (t : Fin q → ℝ) : ℂ :=
  TauCeti.freeCumulant (gibbsStateOfEnergy E β) (fun r => heisenbergEvolve E A (t r)) univ
theorem thermalFreeCumulant_def {q : ℕ} (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    thermalFreeCumulant (q := q) E A β = fun t => TauCeti.freeCumulant (gibbsStateOfEnergy E β)
      (fun r => heisenbergEvolve E A (t r)) univ := by rfl
@[simp] theorem thermalFreeCumulant_apply {q : ℕ} (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ)
    (t : Fin q → ℝ) : thermalFreeCumulant E A β t = TauCeti.freeCumulant (gibbsStateOfEnergy E β)
      (fun r => heisenbergEvolve E A (t r)) univ := by rfl
theorem multiThermalFreeCumulant_const {q : ℕ} (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ)
    (t : Fin q → ℝ) :
    multiThermalFreeCumulant E (fun _ => A) β t univ = thermalFreeCumulant E A β t := by rfl

/-- Multi-operator thermal moment–cumulant expansion over `NC(q)`. -/
theorem multiThermalCorrelator_eq_sum_prod_freeCumulant {q : ℕ} (E : ι → ℝ)
    (As : Fin q → Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    multiThermalCorrelator E As β t =
      ∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin q)),
        ∏ B ∈ π.1.parts, TauCeti.freeCumulant (gibbsStateOfEnergy E β)
          (fun r => heisenbergEvolve E (As r) (t r)) B := by
  rw [multiThermalCorrelator_eq_gibbsState]
  by_cases hq : q = 0
  · subst hq
    have hbot : ∀ b : TauCeti.NoncrossingPartition (univ : Finset (Fin 0)), b = ⊥ := fun b =>
      Subtype.ext (Finpartition.ext (by
        have he : ∀ P : Finpartition (univ : Finset (Fin 0)), P.parts = ∅ := fun P =>
          eq_empty_of_forall_notMem fun s hs => by
            have hs0 : s = ∅ := eq_empty_of_forall_notMem fun x _ => Fin.elim0 x
            rw [hs0] at hs
            exact P.bot_notMem hs
        exact (he b.1).trans (he _).symm))
    rw [← gibbsStateOfEnergy_apply, List.ofFn_zero, List.prod_nil, gibbsStateOfEnergy_one,
      Finset.sum_eq_single ⊥ (fun b _ hb => absurd (hbot b) hb) (fun h => absurd (mem_univ _) h),
      TauCeti.NoncrossingPartition.coe_bot, Finpartition.parts_bot, univ_eq_empty, map_empty,
      prod_empty]
  · exact TauCeti.apply_prod_ofFn_eq_sum_prod_freeCumulant (gibbsStateOfEnergy E β) hq _

/-- Single-operator thermal moment–cumulant expansion over `NC(q)`. -/
theorem thermalCorrelator_eq_sum_prod_freeCumulant {q : ℕ} (E : ι → ℝ) (A : Matrix ι ι ℂ)
    (β : ℝ) (t : Fin q → ℝ) :
    thermalCorrelator E A β t =
      ∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin q)),
        ∏ B ∈ π.1.parts, TauCeti.freeCumulant (gibbsStateOfEnergy E β)
          (fun r => heisenbergEvolve E A (t r)) B := by
  rw [← multiThermalCorrelator_const]; exact multiThermalCorrelator_eq_sum_prod_freeCumulant ..

theorem gibbsStateOfEnergy_heisenbergEvolve (E : ι → ℝ) (A : Matrix ι ι ℂ) (β τ : ℝ) :
    gibbsStateOfEnergy E β (heisenbergEvolve E A τ) = gibbsStateOfEnergy E β A := by
  rw [gibbsStateOfEnergy_eq_trace_div, gibbsStateOfEnergy_eq_trace_div]; congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i = j <;> simp [hij, heisenbergEvolve_apply]

theorem thermalCorrelator_fin1_eq_const (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin 1 → ℝ) :
    thermalCorrelator E A β t = gibbsStateOfEnergy E β A := by
  rw [thermalCorrelator_eq_gibbsState, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one]; exact gibbsStateOfEnergy_heisenbergEvolve E A β (t 0)

theorem thermalFreeCumulant_fin1 (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin 1 → ℝ) :
    thermalFreeCumulant E A β t = gibbsStateOfEnergy E β A := by
  rw [thermalFreeCumulant_apply, show (univ : Finset (Fin 1)) = {0} by decide,
    TauCeti.freeCumulant_singleton]; exact gibbsStateOfEnergy_heisenbergEvolve E A β (t 0)

theorem multiThermalFreeCumulant_fin2 (E : ι → ℝ) (As : Fin 2 → Matrix ι ι ℂ) (β : ℝ)
    (t : Fin 2 → ℝ) :
    multiThermalFreeCumulant E As β t univ =
      multiThermalCorrelator E As β t -
        gibbsStateOfEnergy E β (As 0) * gibbsStateOfEnergy E β (As 1) := by
  rw [multiThermalFreeCumulant_apply, show (univ : Finset (Fin 2)) = {0, 1} by decide,
    TauCeti.freeCumulant_pair _ _ (by decide : (0 : Fin 2) < 1),
    gibbsStateOfEnergy_heisenbergEvolve, gibbsStateOfEnergy_heisenbergEvolve,
    multiThermalCorrelator_eq_gibbsState]
  simp [List.ofFn_succ, List.ofFn_zero]

theorem thermalFreeCumulant_fin2 (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin 2 → ℝ) :
    thermalFreeCumulant E A β t = thermalCorrelator E A β t - gibbsStateOfEnergy E β A ^ 2 := by
  rw [← multiThermalFreeCumulant_const, multiThermalFreeCumulant_fin2,
    multiThermalCorrelator_const, sq]

/-- Diagonal Gibbs variance
$Z(\beta)^{-1}\sum_i e^{-\beta E_i} A_{ii}^2 - \langle A \rangle_\beta^2$. -/
noncomputable def diagonalGibbsVariance (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) : ℂ :=
  (1 / (partitionFunction E β : ℂ)) * ∑ i : ι, (Real.exp (-β * E i) : ℂ) * A i i ^ 2 -
    gibbsStateOfEnergy E β A ^ 2
theorem diagonalGibbsVariance_def (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    diagonalGibbsVariance E A β =
      (1 / (partitionFunction E β : ℂ)) * ∑ i : ι, (Real.exp (-β * E i) : ℂ) * A i i ^ 2 -
        gibbsStateOfEnergy E β A ^ 2 := by rfl
@[simp] theorem diagonalGibbsVariance_apply (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    diagonalGibbsVariance E A β =
      (1 / (partitionFunction E β : ℂ)) * ∑ i : ι, (Real.exp (-β * E i) : ℂ) * A i i ^ 2 -
        gibbsStateOfEnergy E β A ^ 2 := by rfl

private lemma gibbsStateOfEnergy_eq_sum_diag (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    gibbsStateOfEnergy E β A =
      (1 / (partitionFunction E β : ℂ)) * ∑ i : ι, (Real.exp (-β * E i) : ℂ) * A i i := by
  rw [gibbsStateOfEnergy_eq_trace_div, div_eq_inv_mul, one_div]; congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ hij => by simp [Ne.symm hij]) (fun hi => absurd (mem_univ i) hi)]
  simp

/-- Exact decomposition of `k_2^β` into `diagonalGibbsVariance` and `ethLoopCumulant`. -/
theorem thermalFreeCumulant_fin2_eq_diagonalVariance_add_ethLoop (E : ι → ℝ) (A : Matrix ι ι ℂ)
    (β : ℝ) (t : Fin 2 → ℝ) :
    thermalFreeCumulant E A β t = diagonalGibbsVariance E A β + ethLoopCumulant E A β t := by
  classical
  rw [thermalFreeCumulant_fin2, thermalCorrelator_eq_sum, ethLoopCumulant_apply,
    diagonalGibbsVariance_apply]
  let f : (Fin 2 → ι) → ℂ := fun idx => (Real.exp (-β * E (idx 0)) : ℂ) * ∏ r : Fin 2,
    Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
      A (idx r) (idx (r + 1))
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin 2 → ι))
    (fun idx => Function.Injective idx) f
  have hset : univ.filter (fun idx : Fin 2 → ι => ¬ Function.Injective idx) =
      univ.image (fun i _ => i) := by
    ext idx; simp only [mem_filter, mem_univ, true_and, mem_image]
    refine ⟨fun hni => ⟨idx 0, funext fun r => ?_⟩, fun ⟨i, hi⟩ hinj =>
      absurd (hinj (a₁ := (0 : Fin 2)) (a₂ := 1) (by rw [← hi])) (by decide)⟩
    fin_cases r; · rfl
    · by_contra hne; apply hni; intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hne | exact absurd hab.symm hne
  have hdiag : (∑ idx ∈ univ.filter (fun idx : Fin 2 → ι => ¬ Function.Injective idx), f idx) =
      ∑ i : ι, (Real.exp (-β * E i) : ℂ) * A i i ^ 2 := by
    rw [hset, sum_image (fun i _ j _ hij => congrFun hij 0)]
    exact sum_congr rfl fun i _ => by simp [f, sq]
  rw [← hsplit, mul_add, hdiag]; ring

theorem thermalFreeCumulant_fin2_eq_ethLoop_of_diag_const (E : ι → ℝ) {A : Matrix ι ι ℂ} {c : ℂ}
    (hdiag : ∀ i : ι, A i i = c) (β : ℝ) (t : Fin 2 → ℝ) :
    thermalFreeCumulant E A β t = ethLoopCumulant E A β t := by
  have hsum : (1 / (partitionFunction E β : ℂ)) * ∑ i : ι, (Real.exp (-β * E i) : ℂ) = 1 := by
    rw [show (∑ i : ι, (Real.exp (-β * E i) : ℂ)) = (partitionFunction E β : ℂ) by
        rw [partitionFunction_apply, Complex.ofReal_sum],
      one_div_mul_cancel (Complex.ofReal_ne_zero.mpr (partitionFunction_ne_zero E β))]
  rw [thermalFreeCumulant_fin2_eq_diagonalVariance_add_ethLoop, diagonalGibbsVariance_apply,
    gibbsStateOfEnergy_eq_sum_diag]
  simp_rw [hdiag, ← sum_mul, ← mul_assoc, hsum, one_mul, sub_self, zero_add]

theorem thermalFreeCumulant_fin2_eq_ethLoop_of_diag_zero (E : ι → ℝ) {A : Matrix ι ι ℂ}
    (hdiag : ∀ i : ι, A i i = 0) (β : ℝ) (t : Fin 2 → ℝ) :
    thermalFreeCumulant E A β t = ethLoopCumulant E A β t :=
  thermalFreeCumulant_fin2_eq_ethLoop_of_diag_const E hdiag β t

end ThermalCumulants

/-! ## 3. Time-Translation Invariance and Centered `q = 4` Moment–Cumulant Formula -/
section TimeTranslationAndCenteredFin4

private noncomputable def timeShiftDiag {ι : Type*} [DecidableEq ι] (E : ι → ℝ) (c : ℝ) :
    Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => Complex.exp (Complex.I * ((E i * c : ℝ) : ℂ)))

private lemma heisenbergEvolve_eq_timeShiftDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (c : ℝ) :
    heisenbergEvolve E A c = timeShiftDiag E c * A * timeShiftDiag E (-c) := by
  rw [heisenbergEvolve_eq_diagonal_mul]; congr 1; ext i j
  simp only [timeShiftDiag, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; congr 1; push_cast; ring
  · rfl

private lemma timeShiftDiag_mul_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (c : ℝ) : timeShiftDiag E c * timeShiftDiag E (-c) = 1 := by
  ext i j
  simp only [timeShiftDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h; rw [← Complex.exp_add, show Complex.I * ((E i * c : ℝ) : ℂ) +
      Complex.I * ((E i * -c : ℝ) : ℂ) = 0 by push_cast; ring, Complex.exp_zero]
  · rfl

private lemma timeShiftDiag_neg_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (c : ℝ) : timeShiftDiag E (-c) * timeShiftDiag E c = 1 := by
  simpa using timeShiftDiag_mul_neg E (-c)

private lemma prod_map_conj_timeShiftDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (c : ℝ) : ∀ L : List (Matrix ι ι ℂ),
      (L.map (fun M => timeShiftDiag E c * M * timeShiftDiag E (-c))).prod =
        timeShiftDiag E c * L.prod * timeShiftDiag E (-c)
  | [] => by simp [timeShiftDiag_mul_neg]
  | M :: Ms => by
    rw [List.map_cons, List.prod_cons, List.prod_cons, prod_map_conj_timeShiftDiag E c Ms]
    calc (timeShiftDiag E c * M * timeShiftDiag E (-c)) *
          (timeShiftDiag E c * Ms.prod * timeShiftDiag E (-c))
        = timeShiftDiag E c * M * (timeShiftDiag E (-c) * timeShiftDiag E c) *
            Ms.prod * timeShiftDiag E (-c) := by simp only [Matrix.mul_assoc]
      _ = timeShiftDiag E c * (M * Ms.prod) * timeShiftDiag E (-c) := by
            rw [timeShiftDiag_neg_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]

section GibbsTimeInvariance
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma gibbsStateOfEnergy_conj_timeShiftDiag (E : ι → ℝ) (β c : ℝ) (M : Matrix ι ι ℂ) :
    gibbsStateOfEnergy E β (timeShiftDiag E c * M * timeShiftDiag E (-c)) =
      gibbsStateOfEnergy E β M := by
  rw [gibbsStateOfEnergy_eq_trace_div, gibbsStateOfEnergy_eq_trace_div]; congr 1
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (Real.exp (-β * E i) : ℂ))
  have hcomm : D * timeShiftDiag E c = timeShiftDiag E c * D := by
    ext i j; simp only [D, timeShiftDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp [mul_comm]
  calc (D * (timeShiftDiag E c * M * timeShiftDiag E (-c))).trace
      = (D * timeShiftDiag E c * (M * timeShiftDiag E (-c))).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((timeShiftDiag E c * D * M) * timeShiftDiag E (-c)).trace := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = (timeShiftDiag E (-c) * (timeShiftDiag E c * D * M)).trace := Matrix.trace_mul_comm _ _
    _ = ((timeShiftDiag E (-c) * timeShiftDiag E c) * (D * M)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (D * M).trace := by rw [timeShiftDiag_neg_mul, Matrix.one_mul]

/-- Multi-operator thermal correlators are invariant under uniform real time translations. -/
theorem multiThermalCorrelator_add_const {q : ℕ} (E : ι → ℝ) (As : Fin q → Matrix ι ι ℂ)
    (β : ℝ) (t : Fin q → ℝ) (c : ℝ) :
    multiThermalCorrelator E As β (fun r => t r + c) = multiThermalCorrelator E As β t := by
  rw [multiThermalCorrelator_eq_gibbsState, multiThermalCorrelator_eq_gibbsState]
  have hmap : List.ofFn (fun r : Fin q => heisenbergEvolve E (As r) (t r + c)) =
      (List.ofFn (fun r : Fin q => heisenbergEvolve E (As r) (t r))).map
        (fun M => timeShiftDiag E c * M * timeShiftDiag E (-c)) := by
    rw [List.map_ofFn]; congr 1; funext r; dsimp only [Function.comp_apply]
    rw [add_comm, heisenbergEvolve_add, heisenbergEvolve_eq_timeShiftDiag]
  rw [hmap, prod_map_conj_timeShiftDiag]; exact gibbsStateOfEnergy_conj_timeShiftDiag E β c _

theorem thermalCorrelator_add_const {q : ℕ} (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ)
    (t : Fin q → ℝ) (c : ℝ) :
    thermalCorrelator E A β (fun r => t r + c) = thermalCorrelator E A β t := by
  rw [← multiThermalCorrelator_const, ← multiThermalCorrelator_const]
  exact multiThermalCorrelator_add_const E (fun _ => A) β t c

/-- Multi-operator thermal free cumulants on any block `s` are time-translation invariant. -/
theorem multiThermalFreeCumulant_add_const {q : ℕ} (E : ι → ℝ) (As : Fin q → Matrix ι ι ℂ)
    (β : ℝ) (t : Fin q → ℝ) (c : ℝ) (s : Finset (Fin q)) :
    multiThermalFreeCumulant E As β (fun r => t r + c) s =
      multiThermalFreeCumulant E As β t s := by
  rw [multiThermalFreeCumulant_apply, multiThermalFreeCumulant_apply,
    TauCeti.freeCumulant_eq_sum_mu_mul_partitionMoment,
    TauCeti.freeCumulant_eq_sum_mu_mul_partitionMoment]
  refine sum_congr rfl fun π _ => ?_; congr 1
  rw [TauCeti.partitionMoment_def, TauCeti.partitionMoment_def]
  refine prod_congr rfl fun B _ => ?_
  have hmap : B.sort.map (fun r => heisenbergEvolve E (As r) (t r + c)) =
      (B.sort.map (fun r => heisenbergEvolve E (As r) (t r))).map
        (fun M => timeShiftDiag E c * M * timeShiftDiag E (-c)) := by
    rw [List.map_map]; refine List.map_congr_left fun r _ => ?_
    dsimp only [Function.comp_apply]
    rw [add_comm, heisenbergEvolve_add, heisenbergEvolve_eq_timeShiftDiag]
  rw [hmap, prod_map_conj_timeShiftDiag]; exact gibbsStateOfEnergy_conj_timeShiftDiag E β c _

theorem thermalFreeCumulant_add_const {q : ℕ} (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ)
    (t : Fin q → ℝ) (c : ℝ) :
    thermalFreeCumulant E A β (fun r => t r + c) = thermalFreeCumulant E A β t := by
  rw [← multiThermalFreeCumulant_const, ← multiThermalFreeCumulant_const]
  exact multiThermalFreeCumulant_add_const E (fun _ => A) β t c univ

theorem thermalFreeCumulant_fin2_eq_diff (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ)
    (t : Fin 2 → ℝ) :
    thermalFreeCumulant E A β t = thermalFreeCumulant E A β ![t 0 - t 1, 0] := by
  have h := thermalFreeCumulant_add_const E A β t (-t 1)
  have harg : (fun r : Fin 2 => t r + -t 1) = ![t 0 - t 1, 0] := by
    ext r; fin_cases r <;> simp [sub_eq_add_neg]
  rw [harg] at h; exact h.symm

/-- When $\langle A \rangle_\beta = 0$, every partition with a singleton contributes `0`. -/
theorem prod_freeCumulant_eq_zero_of_singleton_mem {q : ℕ} (E : ι → ℝ) {A : Matrix ι ι ℂ} {β : ℝ}
    (hzero : gibbsStateOfEnergy E β A = 0) (t : Fin q → ℝ)
    (π : TauCeti.NoncrossingPartition (univ : Finset (Fin q))) {r : Fin q}
    (hr : {r} ∈ π.1.parts) :
    ∏ B ∈ π.1.parts, TauCeti.freeCumulant (gibbsStateOfEnergy E β)
      (fun j => heisenbergEvolve E A (t j)) B = 0 := by
  refine prod_eq_zero hr ?_
  rw [TauCeti.freeCumulant_singleton, gibbsStateOfEnergy_heisenbergEvolve, hzero]

end GibbsTimeInvariance

private lemma ncFin4_top_parts :
    (⊤ : TauCeti.NoncrossingPartition (univ : Finset (Fin 4))).1.parts = {univ} := by
  rw [TauCeti.NoncrossingPartition.coe_top,
    Finpartition.parts_top (univ_nonempty (α := Fin 4)).ne_empty]

private lemma nc4_ne {π σ : TauCeti.NoncrossingPartition (univ : Finset (Fin 4))}
    {s t : Finset (Finset (Fin 4))} (hs : π.1.parts = s) (ht : σ.1.parts = t)
    (hne : s ≠ t := by decide) : π ≠ σ :=
  fun h => hne (hs ▸ ht ▸ congrArg (fun p => p.1.parts) h)

private lemma has_singleton_of_parts
    {π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4))}
    {s : Finset (Finset (Fin 4))} (hp : π.1.parts = s) (r : Fin 4)
    (hr : {r} ∈ s := by decide) (h : ∀ r : Fin 4, {r} ∉ π.1.parts) : False :=
  h r (hp ▸ hr)

/-- Complete 14-element enumeration of `NC(4)`. -/
theorem univ_ncFin4_eq :
    (univ : Finset (TauCeti.NoncrossingPartition (univ : Finset (Fin 4)))) =
      {⊥, ⊤, ncFin4Pair0123, ncFin4Pair0312, ncFin4Pair02, ncFin4Pair13,
       ncFin4Triple012, ncFin4Triple123, ncFin4Triple230, ncFin4Triple301,
       ncFin4Adj01, ncFin4Adj12, ncFin4Adj23, ncFin4Adj30} := by
  let L : List (TauCeti.NoncrossingPartition (univ : Finset (Fin 4))) :=
    [⊥, ⊤, ncFin4Pair0123, ncFin4Pair0312, ncFin4Pair02, ncFin4Pair13, ncFin4Triple012,
     ncFin4Triple123, ncFin4Triple230, ncFin4Triple301, ncFin4Adj01, ncFin4Adj12,
     ncFin4Adj23, ncFin4Adj30]
  have hparts_nd : (L.map fun π => π.1.parts).Nodup := by
    have hbot : (⊥ : TauCeti.NoncrossingPartition (univ : Finset (Fin 4))).1.parts =
        {{0}, {1}, {2}, {3}} := by
      rw [TauCeti.NoncrossingPartition.coe_bot, Finpartition.parts_bot]; decide
    simp only [L, List.map_cons, List.map_nil, hbot, ncFin4_top_parts, ncFin4Pair0123_parts,
      ncFin4Pair0312_parts, ncFin4Pair02_parts, ncFin4Pair13_parts, ncFin4Triple012_parts,
      ncFin4Triple123_parts, ncFin4Triple230_parts, ncFin4Triple301_parts, ncFin4Adj01_parts,
      ncFin4Adj12_parts, ncFin4Adj23_parts, ncFin4Adj30_parts]; decide
  have hcard : L.toFinset.card =
      Fintype.card (TauCeti.NoncrossingPartition (univ : Finset (Fin 4))) := by
    rw [List.toFinset_card_of_nodup (List.Nodup.of_map _ hparts_nd),
      card_noncrossingPartition_fin4]; rfl
  rw [← eq_univ_of_card L.toFinset hcard]; ext π; simp [L]

/-- Only three partitions in `NC(4)` have no singleton block: `⊤`, `{{0, 1}, {2, 3}}`,
and `{{0, 3}, {1, 2}}`. -/
theorem ncFin4_no_singleton_iff (π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4))) :
    (∀ r : Fin 4, {r} ∉ π.1.parts) ↔ π = ⊤ ∨ π = ncFin4Pair0123 ∨ π = ncFin4Pair0312 := by
  have hbot : ({0} : Finset (Fin 4)) ∈
      (⊥ : TauCeti.NoncrossingPartition (univ : Finset (Fin 4))).1.parts := by
    rw [TauCeti.NoncrossingPartition.coe_bot, Finpartition.parts_bot]
    exact mem_map.mpr ⟨0, mem_univ 0, rfl⟩
  refine ⟨fun h => ?_, fun h r => ?_⟩
  · have hmem : π ∈ (univ : Finset (TauCeti.NoncrossingPartition (univ : Finset (Fin 4)))) :=
      mem_univ π
    rw [univ_ncFin4_eq] at hmem; simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
    · exact absurd hbot (h 0)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact False.elim (has_singleton_of_parts ncFin4Pair02_parts 1 (by decide) h)
    · exact False.elim (has_singleton_of_parts ncFin4Pair13_parts 0 (by decide) h)
    · exact False.elim (has_singleton_of_parts ncFin4Triple012_parts 3 (by decide) h)
    · exact False.elim (has_singleton_of_parts ncFin4Triple123_parts 0 (by decide) h)
    · exact False.elim (has_singleton_of_parts ncFin4Triple230_parts 1 (by decide) h)
    · exact False.elim (has_singleton_of_parts ncFin4Triple301_parts 2 (by decide) h)
    · exact False.elim (has_singleton_of_parts ncFin4Adj01_parts 2 (by decide) h)
    · exact False.elim (has_singleton_of_parts ncFin4Adj12_parts 3 (by decide) h)
    · exact False.elim (has_singleton_of_parts ncFin4Adj23_parts 0 (by decide) h)
    · exact False.elim (has_singleton_of_parts ncFin4Adj30_parts 1 (by decide) h)
  · rcases h with rfl | rfl | rfl
    · fin_cases r <;> rw [ncFin4_top_parts] <;> decide
    · fin_cases r <;> rw [ncFin4Pair0123_parts] <;> decide
    · fin_cases r <;> rw [ncFin4Pair0312_parts] <;> decide

private lemma freeCumulant_heisenbergEvolve_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin 4 → ℝ) {a b : Fin 4}
    (hab : a < b) :
    TauCeti.freeCumulant (gibbsStateOfEnergy E β) (fun r => heisenbergEvolve E A (t r)) {a, b} =
      thermalFreeCumulant E A β ![t a - t b, 0] := by
  have hdiff := thermalFreeCumulant_fin2_eq_diff E A β ![t a, t b]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdiff
  rw [← hdiff, thermalFreeCumulant_apply, show (univ : Finset (Fin 2)) = {0, 1} by decide,
    TauCeti.freeCumulant_pair _ _ (by decide : (0 : Fin 2) < 1),
    TauCeti.freeCumulant_pair _ _ hab]; simp

/-- General centered four-point thermal moment–cumulant formula at
$\langle A \rangle_\beta = 0$. -/
theorem thermalCorrelator_fin4_centered_eq_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (E : ι → ℝ) {A : Matrix ι ι ℂ} {β : ℝ} (hzero : gibbsStateOfEnergy E β A = 0)
    (t : Fin 4 → ℝ) :
    thermalCorrelator E A β t =
      thermalFreeCumulant E A β t +
        thermalFreeCumulant E A β ![t 0 - t 1, 0] *
          thermalFreeCumulant E A β ![t 2 - t 3, 0] +
        thermalFreeCumulant E A β ![t 0 - t 3, 0] *
          thermalFreeCumulant E A β ![t 1 - t 2, 0] := by
  let S : Finset (TauCeti.NoncrossingPartition (univ : Finset (Fin 4))) :=
    {⊤, ncFin4Pair0123, ncFin4Pair0312}
  let term : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)) → ℂ := fun π =>
    ∏ B ∈ π.1.parts, TauCeti.freeCumulant (gibbsStateOfEnergy E β)
      (fun r => heisenbergEvolve E A (t r)) B
  rw [thermalCorrelator_eq_sum_prod_freeCumulant]
  have hsub : (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin 4)), term π) =
      ∑ π ∈ S, term π := by
    refine (sum_subset (subset_univ S) fun π _ hπS => ?_).symm
    have hnot : ¬ ∀ r : Fin 4, {r} ∉ π.1.parts := by
      rw [ncFin4_no_singleton_iff]; exact fun hor => hπS (by simpa [S] using hor)
    push Not at hnot; obtain ⟨r, hr⟩ := hnot
    exact prod_freeCumulant_eq_zero_of_singleton_mem E hzero t π hr
  rw [hsub]; dsimp only [S]
  rw [sum_insert (by simp [nc4_ne ncFin4_top_parts ncFin4Pair0123_parts,
      nc4_ne ncFin4_top_parts ncFin4Pair0312_parts]),
    sum_insert (mem_singleton.not.mpr (nc4_ne ncFin4Pair0123_parts ncFin4Pair0312_parts)),
    sum_singleton]
  dsimp only [term]
  rw [ncFin4_top_parts, prod_singleton, thermalFreeCumulant_apply, ncFin4Pair0123_parts,
    prod_pair (by decide), ncFin4Pair0312_parts, prod_pair (by decide),
    freeCumulant_heisenbergEvolve_pair E A β t (by decide : (0 : Fin 4) < 1),
    freeCumulant_heisenbergEvolve_pair E A β t (by decide : (2 : Fin 4) < 3),
    freeCumulant_heisenbergEvolve_pair E A β t (by decide : (0 : Fin 4) < 3),
    freeCumulant_heisenbergEvolve_pair E A β t (by decide : (1 : Fin 4) < 2), add_assoc]

/-- Centered four-point thermal moment–cumulant formula evaluated at `(t₁, t₂, t₃, 0)`. -/
theorem thermalCorrelator_fin4_centered_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : ι → ℝ) {A : Matrix ι ι ℂ} {β : ℝ} (hzero : gibbsStateOfEnergy E β A = 0)
    (t₁ t₂ t₃ : ℝ) :
    thermalCorrelator E A β ![t₁, t₂, t₃, 0] =
      thermalFreeCumulant E A β ![t₁, t₂, t₃, 0] +
        thermalFreeCumulant E A β ![t₁ - t₂, 0] * thermalFreeCumulant E A β ![t₃, 0] +
        thermalFreeCumulant E A β ![t₁, 0] * thermalFreeCumulant E A β ![t₂ - t₃, 0] := by
  simpa [sub_zero] using thermalCorrelator_fin4_centered_eq_general E hzero ![t₁, t₂, t₃, 0]

end TimeTranslationAndCenteredFin4

/-! ## 4. Freeness and Vanishing Higher Cumulants -/
section FreenessAndGaussianLimit

/-- Mixed second-order free cumulant vanishing and moment factorization for freely independent
subalgebras under the canonical Gibbs state. -/
theorem gibbs_k2_eq_zero_of_isFreelyIndependent
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : ι → ℝ) (β : ℝ) (B : κ → Subalgebra ℂ (Matrix ι ι ℂ))
    (hfree : TauCeti.IsFreelyIndependent (gibbsStateOfEnergy E β).toLinearMap B)
    {k₁ k₂ : κ} (hk : k₁ ≠ k₂) {A C : Matrix ι ι ℂ} (hA : A ∈ B k₁) (hC : C ∈ B k₂) :
    TauCeti.freeCumulant (gibbsStateOfEnergy E β) ![A, C] univ = 0 ∧
      gibbsStateOfEnergy E β (A * C) = gibbsStateOfEnergy E β A * gibbsStateOfEnergy E β C := by
  have hk2 : TauCeti.freeCumulant (gibbsStateOfEnergy E β) ![A, C] univ = 0 :=
    hfree.freeCumulant_eq_zero (gibbsStateOfEnergy_one E β) (ℓ := ![k₁, k₂])
      (fun r _ => by fin_cases r <;> assumption) (mem_univ 0) (mem_univ 1) hk
  have hpair := TauCeti.freeCumulant_pair (gibbsStateOfEnergy E β) ![A, C]
    (by decide : (0 : Fin 2) < 1)
  rw [← show (univ : Finset (Fin 2)) = {0, 1} by decide, hk2] at hpair
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hpair
  exact ⟨hk2, eq_of_sub_eq_zero hpair.symm⟩

/-- Fourth-moment formula when the third and fourth free cumulants vanish. -/
theorem moment_pow_four_of_vanishing_higher_cumulants {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) {x : A}
    (hk₃ : TauCeti.freeCumulant φ (fun _ : Fin 3 => x) univ = 0)
    (hk₄ : TauCeti.freeCumulant φ (fun _ : Fin 4 => x) univ = 0) :
    φ (x ^ 4) =
      2 * TauCeti.freeCumulant φ (fun _ : Fin 2 => x) univ ^ 2 +
        6 * TauCeti.freeCumulant φ (fun _ : Fin 2 => x) univ *
          TauCeti.freeCumulant φ (fun _ : Fin 1 => x) univ ^ 2 +
        TauCeti.freeCumulant φ (fun _ : Fin 1 => x) univ ^ 4 := by
  rw [moment_pow_four_eq_freeCumulant φ x, hk₃, hk₄]; ring

/-- Centered fourth-moment formula $\varphi(x^4) = 2 k_2^2$ when $\varphi(x) = 0$ and
$k_3 = k_4 = 0$. -/
theorem moment_pow_four_of_centered_vanishing_higher_cumulants
    {R A : Type*} [CommRing R] [Monoid A] (φ : A → R) {x : A} (hk₁ : φ x = 0)
    (hk₃ : TauCeti.freeCumulant φ (fun _ : Fin 3 => x) univ = 0)
    (hk₄ : TauCeti.freeCumulant φ (fun _ : Fin 4 => x) univ = 0) :
    φ (x ^ 4) = 2 * TauCeti.freeCumulant φ (fun _ : Fin 2 => x) univ ^ 2 := by
  rw [moment_pow_four_of_vanishing_higher_cumulants φ hk₃ hk₄, freeCumulant_one_eq_moment, hk₁]
  ring

end FreenessAndGaussianLimit

/-! ## 5. Voiculescu's Stieltjes Transform and $R$-Transform (Eq. (13)) -/
section StieltjesAndRTransform

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Formal thermal moment generating series $M_\beta(w) = \sum_{n \ge 0}
\mathrm{Tr}(\rho_\beta A^n) w^n$. -/
noncomputable def thermalMomentSeries (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    PowerSeries ℂ :=
  TauCeti.momentSeries (gibbsStateOfEnergy E β) A

theorem thermalMomentSeries_def (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    thermalMomentSeries E A β = TauCeti.momentSeries (gibbsStateOfEnergy E β) A := by rfl

@[simp]
theorem coeff_thermalMomentSeries (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (n : ℕ) :
    PowerSeries.coeff n (thermalMomentSeries E A β) = gibbsStateOfEnergy E β (A ^ n) := by
  rw [thermalMomentSeries_def, TauCeti.coeff_momentSeries]

/-- Formal thermal free cumulant series
$C_\beta(w) = 1 + \sum_{q \ge 1} k_q^\beta(0) w^q$. -/
noncomputable def thermalFreeCumulantSeries (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    PowerSeries ℂ :=
  TauCeti.freeCumulantSeries (gibbsStateOfEnergy E β) A

theorem thermalFreeCumulantSeries_def (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    thermalFreeCumulantSeries E A β = TauCeti.freeCumulantSeries (gibbsStateOfEnergy E β) A := by
  rfl

/-- Voiculescu's formal thermal $R$-transform series
$R_\beta(w) = \sum_{q \ge 1} k_q^\beta(0) w^{q-1}$. -/
noncomputable def thermalRSeries (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) : PowerSeries ℂ :=
  TauCeti.rSeries (gibbsStateOfEnergy E β) A

theorem thermalRSeries_def (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    thermalRSeries E A β = TauCeti.rSeries (gibbsStateOfEnergy E β) A := by rfl

/-- The $n$-th coefficient of `thermalRSeries` equals the $(n + 1)$-th equal-times thermal free
cumulant $k_{n+1}^\beta(0)$. -/
theorem coeff_thermalRSeries (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (n : ℕ) :
    PowerSeries.coeff n (thermalRSeries E A β) =
      thermalFreeCumulant E A β (fun _ : Fin (n + 1) => 0) := by
  rw [thermalRSeries_def, TauCeti.coeff_rSeries, thermalFreeCumulant_apply]
  simp only [heisenbergEvolve_zero]

/-- Functional equation relating the thermal moment series and $R$-transform:
$M_\beta(w) = 1 + w M_\beta(w) R_\beta(w M_\beta(w))$. -/
theorem thermalRSeries_functional_eq (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    thermalMomentSeries E A β =
      1 + PowerSeries.X * thermalMomentSeries E A β *
        (thermalRSeries E A β).subst (PowerSeries.X * thermalMomentSeries E A β) := by
  rw [thermalMomentSeries_def, thermalRSeries_def]
  exact TauCeti.momentSeries_eq_one_add_X_mul_momentSeries_mul_rSeries_subst A
    (gibbsStateOfEnergy_one E β)

theorem isUnit_coeff_one_X_mul_thermalMomentSeries (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    IsUnit (PowerSeries.coeff 1 (PowerSeries.X * thermalMomentSeries E A β)) := by
  rw [thermalMomentSeries_def]
  exact TauCeti.isUnit_coeff_one_X_mul_momentSeries A (gibbsStateOfEnergy_one E β)

/-- Formal $R$-transform inversion identity $1 + w R_\beta(w) = M_\beta((w M_\beta)^{-1}(w))$,
equivalent to $R_\beta(w) = G_\beta^{-1}(w) - 1/w$. -/
theorem thermalFreeCumulantSeries_eq_substInv (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) :
    1 + PowerSeries.X * thermalRSeries E A β =
      (thermalMomentSeries E A β).subst
        ((PowerSeries.X * thermalMomentSeries E A β).substInvOfIsUnit
          (isUnit_coeff_one_X_mul_thermalMomentSeries E A β)) := by
  simp only [thermalRSeries_def, thermalMomentSeries_def]
  rw [← TauCeti.freeCumulantSeries_eq_one_add_X_mul_rSeries]
  exact TauCeti.freeCumulantSeries_eq_subst_substInvOfIsUnit A (gibbsStateOfEnergy_one E β)

/-- The analytic Stieltjes transform $G_\beta(z) = \mathrm{Tr}(\rho_\beta (z - A)^{-1})$. -/
noncomputable def thermalStieltjesTransform (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ)
    (z : ℂ) : ℂ :=
  gibbsStateOfEnergy E β ((z • (1 : Matrix ι ι ℂ) - A)⁻¹)

theorem thermalStieltjesTransform_def (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (z : ℂ) :
    thermalStieltjesTransform E A β z =
      gibbsStateOfEnergy E β ((z • (1 : Matrix ι ι ℂ) - A)⁻¹) := by rfl

section AnalyticExpansion
open scoped Matrix.Norms.L2Operator

/-- Outside the operator-norm disk ($\|A\| < \|z\|$), the analytic Stieltjes transform expands as
the convergent geometric moment series $G_\beta(z) = \sum_{n \ge 0} \mathrm{Tr}(\rho_\beta A^n)
z^{-(n + 1)}$. -/
theorem thermalStieltjesTransform_eq_tsum (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (z : ℂ)
    (hz : ‖A‖ < ‖z‖) :
    thermalStieltjesTransform E A β z =
      ∑' n : ℕ, gibbsStateOfEnergy E β (A ^ n) * z⁻¹ ^ (n + 1) := by
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    exact absurd (norm_nonneg A) (not_le.mpr hz)
  have hM : ‖z⁻¹ • A‖ < 1 := by
    rw [norm_smul, norm_inv]
    calc ‖z‖⁻¹ * ‖A‖ < ‖z‖⁻¹ * ‖z‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)
  have hsum_geom : Summable (fun n : ℕ => (z⁻¹ • A) ^ n) :=
    summable_geometric_of_norm_lt_one hM
  have hunit : (1 - z⁻¹ • A) * ∑' n : ℕ, (z⁻¹ • A) ^ n = 1 :=
    mul_neg_geom_series (z⁻¹ • A) hM
  have hright : (z • (1 : Matrix ι ι ℂ) - A) * (z⁻¹ • ∑' n : ℕ, (z⁻¹ • A) ^ n) = 1 := by
    have hfac : z • (1 : Matrix ι ι ℂ) - A = z • (1 - z⁻¹ • A) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
    rw [hfac, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hz_ne,
      one_smul, hunit]
  have hinv : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ = z⁻¹ • ∑' n : ℕ, (z⁻¹ • A) ^ n :=
    Matrix.inv_eq_right_inv hright
  have hseries : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ = ∑' n : ℕ, (z⁻¹ ^ (n + 1)) • A ^ n := by
    rw [hinv, ← tsum_const_smul'' z⁻¹]
    refine tsum_congr fun n => ?_
    rw [smul_pow, smul_smul, pow_succ']
  have hsummable : Summable (fun n : ℕ => (z⁻¹ ^ (n + 1)) • A ^ n) := by
    convert hsum_geom.const_smul z⁻¹ using 1
    ext n
    rw [smul_pow, smul_smul, pow_succ']
  let φCLM : Matrix ι ι ℂ →L[ℂ] ℂ :=
    ⟨(gibbsStateOfEnergy E β).toLinearMap,
      LinearMap.continuous_of_finiteDimensional (gibbsStateOfEnergy E β).toLinearMap⟩
  rw [thermalStieltjesTransform_def, hseries]
  change φCLM (∑' n : ℕ, (z⁻¹ ^ (n + 1)) • A ^ n) = _
  rw [φCLM.map_tsum hsummable]
  refine tsum_congr fun n => ?_
  change (gibbsStateOfEnergy E β).toLinearMap ((z⁻¹ ^ (n + 1)) • A ^ n) = _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

end AnalyticExpansion

end StieltjesAndRTransform

end Papers.arxiv_2204_11679
end
