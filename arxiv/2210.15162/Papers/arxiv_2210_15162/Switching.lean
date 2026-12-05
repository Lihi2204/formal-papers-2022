module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucas Blakeslee,
"On the Genus of Random Regular Graphs", arXiv:2210.15162 (v1),
https://arxiv.org/abs/2210.15162. Original paper copyright (c) 2022 Lucas Blakeslee,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2210_15162.EdgeSwitching

import PaperLib.Probability.Combinatorics.ConfigurationModel.SimpleProbBase
import PaperLib.Probability.ConfigurationModel.Conductance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Iterated Cycle-Switching Bounds and Connectedness for Random Regular Graphs

This module establishes the two probabilistic engines on the uniform prescribed-degree graph
measure `SimpleGraph.uniformPrescribedDegreeMeasure` needed for the asymptotic genus lower bound on
random regular graphs:

1. **Iterated $t$-cycle probability upper bound**: iterating the one-step conditional edge-switching
   bound `Papers.arxiv_2210_15162.uniformPrescribedDegreeMeasure_real_insert_edge_le` along a
   $t$-cycle ($t \ge 3$) on a constant degree sequence `fun _ ↦ d` ($d \ge 1$) yields the strict
   upper bound `((d : ℝ) / (Fintype.card V : ℝ)) ^ t` whenever
   `8 * d ^ 2 + 2 * t < Fintype.card V`.
2. **Connectedness transfer from the configuration model**: combining the exact conditioning
   equivalence `SimpleGraph.map_cond_isSimplePairing_configPairingMeasure`, the unconditional
   simplicity lower bound `SimpleGraph.configPairingMeasure_real_isSimplePairing_exp_lower`, and
   the zero-cut connectedness estimate
   `ProbabilityTheory.ConfigurationModel.configProb_not_connected_le` transfers $O(1 / n)$
   disconnection probability to `SimpleGraph.uniformPrescribedDegreeMeasure d` whenever every
   vertex has degree at least `3`.

## Main declarations

- `Papers.arxiv_2210_15162.uniformPrescribedDegreeMeasure_real_cycle_lt_div_pow`: strict upper
  bound `((d : ℝ) / (Fintype.card V : ℝ)) ^ t` on the probability that a random $d$-regular simple
  graph contains a given labelled $t$-cycle.
- `Papers.arxiv_2210_15162.uniformPrescribedDegreeMeasure_real_not_connected_le`: upper bound
  `1000 * Real.exp (20 * Δ ^ 2) / L` on the disconnection probability under
  `SimpleGraph.uniformPrescribedDegreeMeasure d` for `d v ≥ 3` and `1000 * Δ ^ 3 ≤ L`.
- `Papers.arxiv_2210_15162.exists_nontrivial_cycle_switching_witness`: concrete non-vacuity
  witness on `Fin 80` with constant degree `3` and cycle length `3`.

## Source correspondence

`arXiv:2210.15162v1`, Section 2 ("Results"):
- `\label{thm:one}` (cycle-presence probability bound `< (d / n) ^ t` via residual half-edge
  conditioning): `uniformPrescribedDegreeMeasure_real_cycle_lt_div_pow`.
- `\label{thm:two}` (connectedness of random $d$-regular graphs for $d \ge 3$ supporting the
  2-cell Euler-formula reduction): `uniformPrescribedDegreeMeasure_real_not_connected_le`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_15162

open SimpleGraph MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

public section

/-! ### 1. Iterated $t$-cycle probability bound -/

private lemma one_le_edgeDegreeIn_of_mem {V : Type*} [Finite V] {F : Set (Sym2 V)} {u w : V}
    (hw : s(u, w) ∈ F) : 1 ≤ edgeDegreeIn F u := by
  rw [edgeDegreeIn_def]
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw⟩

private lemma cycleEdge_ne_of_lt {V : Type*} {t : ℕ} (ht : 3 ≤ t) (f : Fin t ↪ V)
    {i j : ℕ} (hij : i < j) (hjt : j < t) :
    s(f ⟨i % t, Nat.mod_lt _ (by omega)⟩, f ⟨(i + 1) % t, Nat.mod_lt _ (by omega)⟩) ≠
      s(f ⟨j % t, Nat.mod_lt _ (by omega)⟩, f ⟨(j + 1) % t, Nat.mod_lt _ (by omega)⟩) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hi := congrArg Fin.val (f.injective h1)
    simp only [Nat.mod_eq_of_lt (hij.trans hjt), Nat.mod_eq_of_lt hjt] at hi
    omega
  · have hi := congrArg Fin.val (f.injective h1)
    have hj := congrArg Fin.val (f.injective h2)
    simp only [Nat.mod_eq_of_lt (hij.trans hjt), Nat.mod_eq_of_lt hjt] at hi hj
    have hij1 : (i + 1) % t = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hij1] at hj
    subst hj
    by_cases hlt : i + 1 + 1 < t
    · rw [Nat.mod_eq_of_lt hlt] at hi; omega
    · have heqt : i + 1 + 1 = t := by omega
      rw [heqt, Nat.mod_self] at hi
      omega

/-- **Iterated $t$-cycle probability bound**: for `1 ≤ d`, `3 ≤ t`,
`8 * d ^ 2 + 2 * t < Fintype.card V`, and an injective cycle vertex ordering `f : Fin t ↪ V`,
the probability under `SimpleGraph.uniformPrescribedDegreeMeasure (fun _ : V ↦ d)` that a random
$d$-regular simple graph contains all $t$ cycle edges is strictly less than
`((d : ℝ) / (Fintype.card V : ℝ)) ^ t`. -/
theorem uniformPrescribedDegreeMeasure_real_cycle_lt_div_pow
    {V : Type*} [Fintype V] {d t : ℕ} (hd : 1 ≤ d) (ht : 3 ≤ t)
    (hN : 8 * d ^ 2 + 2 * t < Fintype.card V) (f : Fin t ↪ V) :
    let C : Set (Sym2 V) :=
      {e | ∃ i : Fin t, e = s(f i, f ⟨(i.1 + 1) % t, Nat.mod_lt _ (by omega)⟩)}
    (uniformPrescribedDegreeMeasure (fun _ : V ↦ d)).real
        {G : SimpleGraph V | C ⊆ G.edgeSet} <
      ((d : ℝ) / (Fintype.card V : ℝ)) ^ t := by
  classical
  intro C
  set n : ℕ := Fintype.card V
  let r : V → ℕ := fun _ ↦ d
  have hn_pos : 0 < n := by omega
  have hV_ne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp hn_pos
  have hsup : Finset.univ.sup r = d := Finset.sup_const hV_ne d
  have hsum : ∑ w : V, r w = d * n := by
    simp only [r, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_comm n d
  set D : ℝ := (d : ℝ) * (n : ℝ) - 8 * (d : ℝ) ^ 2 - 2 * (t : ℝ)
  have hdn_gt : 8 * d ^ 2 + 2 * t < d * n :=
    hN.trans_le (Nat.le_mul_of_pos_left n hd)
  have hDpos : 0 < D := by
    have hcast : 8 * (d : ℝ) ^ 2 + 2 * (t : ℝ) < (d : ℝ) * (n : ℝ) := by exact_mod_cast hdn_gt
    dsimp only [D]; linarith
  let vtx : ℕ → V := fun j ↦ f ⟨j % t, Nat.mod_lt _ (by omega)⟩
  let cycEdge : ℕ → Sym2 V := fun j ↦ s(vtx j, vtx (j + 1))
  let F : ℕ → Set (Sym2 V) := fun k ↦ ((Finset.range k).image cycEdge : Set (Sym2 V))
  let p : ℕ → ℝ := fun k ↦
    (uniformPrescribedDegreeMeasure r).real {G : SimpleGraph V | F k ⊆ G.edgeSet}
  have hvtx_ne : ∀ j < t, vtx j ≠ vtx (j + 1) := by
    intro j hj heq
    have hval := congrArg Fin.val (f.injective heq)
    simp only [Nat.mod_eq_of_lt hj] at hval
    by_cases hj1 : j + 1 < t
    · rw [Nat.mod_eq_of_lt hj1] at hval; omega
    · have heqt : j + 1 = t := by omega
      rw [heqt, Nat.mod_self] at hval; omega
  have hp_nn : ∀ k, 0 ≤ p k := fun k ↦ by
    dsimp only [p]; rw [measureReal_def]; exact ENNReal.toReal_nonneg
  have hF_succ : ∀ j, F (j + 1) = insert (cycEdge j) (F j) := fun j ↦ by
    dsimp only [F]
    rw [Finset.range_add_one, Finset.image_insert, Finset.coe_insert]
  have hF_notMem : ∀ j < t, cycEdge j ∉ F j := by
    intro j hj hmem
    simp only [F, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hmem
    obtain ⟨i, hij, heq⟩ := hmem
    exact cycleEdge_ne_of_lt ht f hij hj heq
  have hF_nodiag : ∀ j ≤ t, ∀ e ∈ F j, ¬ e.IsDiag := by
    intro j hj e he
    simp only [F, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at he
    obtain ⟨i, hij, rfl⟩ := he
    exact Sym2.mk_isDiag_iff.not.mpr (hvtx_ne i (hij.trans_le hj))
  have hF_ncard_le : ∀ j, (F j).ncard ≤ j := fun j ↦ by
    dsimp only [F]
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by rw [Finset.card_range])
  have hstep : ∀ j < t,
      p (j + 1) ≤
        (((d - edgeDegreeIn (F j) (vtx j)) *
            (d - edgeDegreeIn (F j) (vtx (j + 1))) : ℕ) : ℝ) / D * p j := by
    intro j hj
    have hj_ncard : (F j).ncard < t := (hF_ncard_le j).trans_lt hj
    have hLj : 8 * (Finset.univ.sup r) ^ 2 + 2 * (F j).ncard < ∑ w : V, r w := by
      rw [hsup, hsum]; omega
    have hins := uniformPrescribedDegreeMeasure_real_insert_edge_le (r := r)
      (hvtx_ne j hj) (hF_notMem j hj) (hF_nodiag j hj.le) hLj
    dsimp only [p]
    rw [hF_succ j]
    refine hins.trans ?_
    have hden_ge : D ≤ ((∑ w : V, r w : ℕ) : ℝ) -
        8 * ((Finset.univ.sup r : ℕ) : ℝ) ^ 2 - 2 * ((F j).ncard : ℝ) := by
      rw [hsum, hsup]
      have hle : ((F j).ncard : ℝ) ≤ (t : ℝ) := by exact_mod_cast hj_ncard.le
      dsimp only [D]; push_cast; linarith
    refine mul_le_mul_of_nonneg_right ?_ (hp_nn j)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hDpos hden_ge
  have hp0_le : p 0 ≤ 1 := by
    dsimp only [p]
    rw [uniformPrescribedDegreeMeasure_real_eq_card_div]
    set Ω := (Set.toFinite (prescribedDegreeSet r)).toFinset
    rcases Nat.eq_zero_or_pos #Ω with h0 | hpos
    · simp [h0]
    · rw [div_le_one (Nat.cast_pos.mpr hpos)]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hdeg_pred : ∀ j, 1 ≤ j → 1 ≤ edgeDegreeIn (F j) (vtx j) := by
    intro j hj1
    have hmem : cycEdge (j - 1) ∈ F j := by
      simp only [F, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      exact ⟨j - 1, by omega, rfl⟩
    have heq : cycEdge (j - 1) = s(vtx j, vtx (j - 1)) := by
      dsimp only [cycEdge]
      rw [show j - 1 + 1 = j by omega, Sym2.eq_swap]
    exact one_le_edgeDegreeIn_of_mem (heq ▸ hmem)
  have hp_mid : ∀ k, 1 ≤ k → k ≤ t - 1 →
      p k ≤ ((d : ℝ) ^ 2 / D) * ((((d - 1 : ℕ) : ℝ) * (d : ℝ)) / D) ^ (k - 1) := by
    intro k hk1 hkt
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have h0 := hstep 0 (by omega)
        have hnum0 : (((d - edgeDegreeIn (F 0) (vtx 0)) *
            (d - edgeDegreeIn (F 0) (vtx 1)) : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by
          have hle : (d - edgeDegreeIn (F 0) (vtx 0)) * (d - edgeDegreeIn (F 0) (vtx 1)) ≤
              d * d := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
          calc _ ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast hle
            _ = (d : ℝ) ^ 2 := by push_cast; ring
        simp only [Nat.sub_self, pow_zero, mul_one]
        calc p 1 ≤ (((d - edgeDegreeIn (F 0) (vtx 0)) *
              (d - edgeDegreeIn (F 0) (vtx 1)) : ℕ) : ℝ) / D * p 0 := h0
          _ ≤ ((d : ℝ) ^ 2 / D) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right hnum0 hDpos.le) hp0_le
                (hp_nn 0) (by positivity)
          _ = (d : ℝ) ^ 2 / D := mul_one _
      · have hm1 : 1 ≤ m := by omega
        have hih := ih hm1 (by omega)
        have hm_step := hstep m (by omega)
        have hnum_m : (((d - edgeDegreeIn (F m) (vtx m)) *
            (d - edgeDegreeIn (F m) (vtx (m + 1))) : ℕ) : ℝ) ≤
            ((d - 1 : ℕ) : ℝ) * (d : ℝ) := by
          have h1 : d - edgeDegreeIn (F m) (vtx m) ≤ d - 1 :=
            Nat.sub_le_sub_left (hdeg_pred m hm1) d
          have hle : (d - edgeDegreeIn (F m) (vtx m)) * (d - edgeDegreeIn (F m) (vtx (m + 1))) ≤
              (d - 1) * d := Nat.mul_le_mul h1 (Nat.sub_le _ _)
          exact_mod_cast hle
        calc p (m + 1)
            ≤ ((((d - 1 : ℕ) : ℝ) * (d : ℝ)) / D) * p m :=
              hm_step.trans (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hnum_m hDpos.le) (hp_nn m))
          _ ≤ ((((d - 1 : ℕ) : ℝ) * (d : ℝ)) / D) *
                (((d : ℝ) ^ 2 / D) * ((((d - 1 : ℕ) : ℝ) * (d : ℝ)) / D) ^ (m - 1)) :=
              mul_le_mul_of_nonneg_left hih (by positivity)
          _ = ((d : ℝ) ^ 2 / D) * ((((d - 1 : ℕ) : ℝ) * (d : ℝ)) / D) ^ m := by
              have hexp : m = (m - 1) + 1 := by omega
              conv_rhs => rw [hexp, pow_succ]
              ring
  have hpt_le : p t ≤ (((d : ℝ) * ((d - 1 : ℕ) : ℝ)) / D) ^ t := by
    have hlast := hstep (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at hlast
    have hprev := hp_mid (t - 1) (by omega) le_rfl
    rw [show t - 1 - 1 = t - 2 by omega] at hprev
    have hdeg_end : 1 ≤ edgeDegreeIn (F (t - 1)) (vtx t) := by
      have hvtx_t : vtx t = vtx 0 := by
        dsimp only [vtx]
        congr 1; apply Fin.ext
        simp
      rw [hvtx_t]
      have hmem0 : cycEdge 0 ∈ F (t - 1) := by
        simp only [F, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
        exact ⟨0, by omega, rfl⟩
      exact one_le_edgeDegreeIn_of_mem hmem0
    have hnum_last : (((d - edgeDegreeIn (F (t - 1)) (vtx (t - 1))) *
        (d - edgeDegreeIn (F (t - 1)) (vtx t)) : ℕ) : ℝ) ≤
        ((d - 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : d - edgeDegreeIn (F (t - 1)) (vtx (t - 1)) ≤ d - 1 :=
        Nat.sub_le_sub_left (hdeg_pred (t - 1) (by omega)) d
      have h2 : d - edgeDegreeIn (F (t - 1)) (vtx t) ≤ d - 1 :=
        Nat.sub_le_sub_left hdeg_end d
      have hle := Nat.mul_le_mul h1 h2
      calc _ ≤ (((d - 1) * (d - 1) : ℕ) : ℝ) := by exact_mod_cast hle
        _ = ((d - 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
    calc p t
        ≤ (((d - 1 : ℕ) : ℝ) ^ 2 / D) * p (t - 1) :=
          hlast.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hnum_last hDpos.le) (hp_nn (t - 1)))
      _ ≤ (((d - 1 : ℕ) : ℝ) ^ 2 / D) *
            (((d : ℝ) ^ 2 / D) * ((((d - 1 : ℕ) : ℝ) * (d : ℝ)) / D) ^ (t - 2)) :=
          mul_le_mul_of_nonneg_left hprev (by positivity)
      _ = (((d : ℝ) * ((d - 1 : ℕ) : ℝ)) / D) ^ t := by
          have ht2 : t = (t - 2) + 2 := by omega
          conv_rhs => rw [ht2, pow_add, pow_two]
          rw [mul_comm ((d - 1 : ℕ) : ℝ) (d : ℝ)]
          ring
  have hFt_eq : F t = C := by
    ext e
    simp only [F, C, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j, hj⟩, ?_⟩
      dsimp only [cycEdge, vtx]
      have hfin : (⟨j % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = ⟨j, hj⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hfin]
    · rintro ⟨i, rfl⟩
      refine ⟨i.1, i.2, ?_⟩
      dsimp only [cycEdge, vtx]
      have hfin : (⟨i.1 % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.2)
      rw [hfin]
  have hbase_lt : ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) / D < (d : ℝ) / (n : ℝ) := by
    have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hNR : 8 * (d : ℝ) ^ 2 + 2 * (t : ℝ) < (n : ℝ) := by exact_mod_cast hN
    rw [Nat.cast_sub hd, Nat.cast_one, div_lt_div_iff₀ hDpos hnR_pos]
    dsimp only [D]
    nlinarith
  have hpow_lt : (((d : ℝ) * ((d - 1 : ℕ) : ℝ)) / D) ^ t < ((d : ℝ) / (n : ℝ)) ^ t :=
    pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
  rw [← hFt_eq]
  exact hpt_le.trans_lt hpow_lt

/-! ### 2. Connectedness transfer from the configuration model -/

private lemma configPairingMeasure_real_not_connected_eq_configProb
    {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    [MeasurableSpace (Equiv.Perm (HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge d))] :
    (configPairingMeasure d).real {σ | ¬ (pairingToSimpleGraph σ).Connected} =
      ProbabilityTheory.ConfigurationModel.configProb d (fun C ↦ ¬ C.toSimpleGraph.Connected) := by
  classical
  let E : Set (Equiv.Perm (HalfEdge d)) := {σ | ¬ (pairingToSimpleGraph σ).Connected}
  have hE : E =
      ((Finset.univ.filter
        (fun σ : Equiv.Perm (HalfEdge d) ↦ ¬ (pairingToSimpleGraph σ).Connected) :
          Finset (Equiv.Perm (HalfEdge d))) : Set (Equiv.Perm (HalfEdge d))) := by
    ext σ; simp [E]
  have hinter : pairingFinset (HalfEdge d) ∩
      Finset.univ.filter (fun σ : Equiv.Perm (HalfEdge d) ↦ ¬ (pairingToSimpleGraph σ).Connected) =
      (pairingFinset (HalfEdge d)).filter (fun σ ↦ ¬ (pairingToSimpleGraph σ).Connected) := by
    ext σ; simp
  change (configPairingMeasure d).real E = _
  rw [measureReal_def, configPairingMeasure_def, hE, ProbabilityTheory.uniformOn_apply_finset,
    hinter, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ProbabilityTheory.ConfigurationModel.configProb_def]
  have hgraph : ∀ C : ProbabilityTheory.ConfigurationModel.Configuration d,
      pairingToSimpleGraph C.toEquiv = C.toSimpleGraph := by
    intro C
    have hpair : IsPairing C.toEquiv := isPairing_iff.mpr ⟨C.involutive, C.no_fixed_point⟩
    ext u v
    rw [hpair.pairingToSimpleGraph_adj,
      ProbabilityTheory.ConfigurationModel.Configuration.toSimpleGraph_adj]
    rfl
  have hden : #(pairingFinset (HalfEdge d)) =
      Fintype.card (ProbabilityTheory.ConfigurationModel.Configuration d) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun σ ↦
          ProbabilityTheory.ConfigurationModel.FixedPointFreeInvolution.ofFun σ.1
            (mem_pairingFinset.mp σ.2).apply_apply (mem_pairingFinset.mp σ.2).apply_ne
        invFun := fun C ↦ ⟨C.toEquiv, mem_pairingFinset.mpr
          (isPairing_iff.mpr ⟨C.involutive, C.no_fixed_point⟩)⟩
        left_inv := fun σ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
        right_inv := fun C ↦
          ProbabilityTheory.ConfigurationModel.FixedPointFreeInvolution.ext fun _ ↦ rfl }
  have hnum : #((pairingFinset (HalfEdge d)).filter fun σ ↦ ¬ (pairingToSimpleGraph σ).Connected) =
      #(Finset.univ.filter fun C : ProbabilityTheory.ConfigurationModel.Configuration d ↦
          ¬ C.toSimpleGraph.Connected) := by
    symm
    refine Finset.card_bij (fun C _ ↦ C.toEquiv) ?_ ?_ ?_
    · intro C hC
      have hC' := (Finset.mem_filter.mp hC).2
      refine Finset.mem_filter.mpr
        ⟨mem_pairingFinset.mpr (isPairing_iff.mpr ⟨C.involutive, C.no_fixed_point⟩), ?_⟩
      rwa [hgraph C]
    · intro C₁ _ C₂ _ hEq
      exact ProbabilityTheory.ConfigurationModel.FixedPointFreeInvolution.ext fun x ↦
        congrArg (fun f : Equiv.Perm (HalfEdge d) ↦ f x) hEq
    · intro σ hσ
      obtain ⟨hσP, hσC⟩ := Finset.mem_filter.mp hσ
      have hp : IsPairing σ := mem_pairingFinset.mp hσP
      let C : ProbabilityTheory.ConfigurationModel.Configuration d :=
        ProbabilityTheory.ConfigurationModel.FixedPointFreeInvolution.ofFun σ
          hp.apply_apply hp.apply_ne
      have hCeq : C.toEquiv = σ := Equiv.ext fun _ ↦ rfl
      refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, ?_⟩, hCeq⟩
      rwa [← hgraph C, hCeq]
  rw [hnum, hden]

/-- **Connectedness transfer to `SimpleGraph.uniformPrescribedDegreeMeasure`**: for any finite
vertex type `V` with `2 ≤ Fintype.card V` and degree sequence `d : V → ℕ` satisfying `∀ v, 3 ≤ d v`,
`Even (∑ v, d v)`, and `1000 * Δ ^ 3 ≤ ∑ v, d v` (`Δ = Finset.univ.sup d`), the probability that a
uniformly chosen simple graph with degree sequence `d` is disconnected is at most
`1000 * Real.exp (20 * Δ ^ 2) / (∑ v, d v)`. -/
theorem uniformPrescribedDegreeMeasure_real_not_connected_le
    {V : Type*} [Fintype V] {d : V → ℕ}
    (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 3 ≤ d v)
    (heven : Even (∑ v : V, d v))
    (hL : 1000 * (Finset.univ.sup d) ^ 3 ≤ ∑ v : V, d v) :
    (uniformPrescribedDegreeMeasure d).real {G : SimpleGraph V | ¬ G.Connected} ≤
      1000 * Real.exp (20 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2) / ((∑ v : V, d v : ℕ) : ℝ) := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (HalfEdge d)) := ⊤
  have hms : MeasurableSingletonClass (Equiv.Perm (HalfEdge d)) := ⟨fun _ ↦ trivial⟩
  have hprob : IsProbabilityMeasure (configPairingMeasure d) :=
    isProbabilityMeasure_configPairingMeasure heven
  let S : Set (Equiv.Perm (HalfEdge d)) := {σ | IsSimplePairing σ}
  let A : Set (Equiv.Perm (HalfEdge d)) := {σ | ¬ (pairingToSimpleGraph σ).Connected}
  have hSmeas : MeasurableSet S := (Set.toFinite S).measurableSet
  have hGmeas : MeasurableSet {G : SimpleGraph V | ¬ G.Connected} :=
    (Set.toFinite _).measurableSet
  have hmap_meas : Measurable (pairingToSimpleGraph (d := d)) := measurable_of_finite _
  rw [← map_cond_isSimplePairing_configPairingMeasure d,
    measureReal_def, Measure.map_apply hmap_meas hGmeas]
  change ((configPairingMeasure d)[|S] A).toReal ≤ _
  rw [ProbabilityTheory.cond_apply hSmeas, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def]
  have hexp_pos : 0 < Real.exp (-20 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2) := Real.exp_pos _
  have hS_lower : Real.exp (-20 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2) ≤
      (configPairingMeasure d).real S :=
    configPairingMeasure_real_isSimplePairing_exp_lower d heven hL
  have hSA_le : (configPairingMeasure d).real (S ∩ A) ≤ (configPairingMeasure d).real A := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ A) (measure_mono Set.inter_subset_right)
  have hSA_nn : 0 ≤ (configPairingMeasure d).real (S ∩ A) := by
    rw [measureReal_def]; exact ENNReal.toReal_nonneg
  have hA_le : (configPairingMeasure d).real A ≤ 1000 / ((∑ v : V, d v : ℕ) : ℝ) := by
    rw [configPairingMeasure_real_not_connected_eq_configProb d]
    have heven' : Even (ProbabilityTheory.ConfigurationModel.degreeSequenceSum d) := by
      rwa [ProbabilityTheory.ConfigurationModel.degreeSequenceSum_def]
    exact (ProbabilityTheory.ConfigurationModel.configProb_not_connected_le hV hd heven').trans_eq
      (by rw [ProbabilityTheory.ConfigurationModel.degreeSequenceSum_def])
  calc ((configPairingMeasure d).real S)⁻¹ * (configPairingMeasure d).real (S ∩ A)
      ≤ (Real.exp (-20 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2))⁻¹ *
          (1000 / ((∑ v : V, d v : ℕ) : ℝ)) :=
        mul_le_mul (inv_anti₀ hexp_pos hS_lower) (hSA_le.trans hA_le)
          hSA_nn (inv_nonneg.mpr hexp_pos.le)
    _ = 1000 * Real.exp (20 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2) /
          ((∑ v : V, d v : ℕ) : ℝ) := by
        rw [show (-20 : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2 =
            -(20 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2) by ring,
          Real.exp_neg, inv_inv]
        ring

/-! ### 3. Concrete non-vacuity witness -/

private def k4Union80 : SimpleGraph (Fin 80) where
  Adj u v := u ≠ v ∧ u.1 / 4 = v.1 / 4
  symm := ⟨fun _ _ ⟨hne, hdiv⟩ ↦ ⟨hne.symm, hdiv.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma k4Union80_mem_prescribedDegreeSet :
    k4Union80 ∈ prescribedDegreeSet (fun _ : Fin 80 ↦ 3) := by
  rw [mem_prescribedDegreeSet]
  intro u
  have hu80 : u.1 < 80 := u.2
  let b : Fin 4 → Fin 80 := fun r ↦ ⟨4 * (u.1 / 4) + r.1, by have := r.2; omega⟩
  have hbinj : Function.Injective b := fun r₁ r₂ h ↦ by
    have hval : 4 * (u.1 / 4) + r₁.1 = 4 * (u.1 / 4) + r₂.1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hub : u ∈ Finset.univ.image b := by
    refine Finset.mem_image.mpr ⟨⟨u.1 % 4, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (by dsimp only [b]; omega)
  have hset : k4Union80.neighborSet u =
      (((Finset.univ.image b).erase u : Finset (Fin 80)) : Set (Fin 80)) := by
    ext v
    simp only [mem_neighborSet, k4Union80, Finset.mem_coe, Finset.mem_erase, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hdiv⟩
      refine ⟨hne.symm, ⟨v.1 % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
      exact Fin.ext (by dsimp only [b]; omega)
    · rintro ⟨hne, r, rfl⟩
      have hr : r.1 < 4 := r.2
      exact ⟨hne.symm, by dsimp only [b]; omega⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem hub,
    Finset.card_image_of_injective _ hbinj, Finset.card_univ, Fintype.card_fin]

/-- Active witness on `Fin 80` with constant degree `d = 3` and cycle length `t = 3`, verifying
that the hypotheses of
`Papers.arxiv_2210_15162.uniformPrescribedDegreeMeasure_real_cycle_lt_div_pow` (together with
nonemptiness of the 3-regular graph space `SimpleGraph.prescribedDegreeSet`) are simultaneously
satisfiable. -/
theorem exists_nontrivial_cycle_switching_witness :
    ∃ (f : Fin 3 ↪ Fin 80),
      (prescribedDegreeSet (fun _ : Fin 80 ↦ 3)).Nonempty ∧
      8 * 3 ^ 2 + 2 * 3 < Fintype.card (Fin 80) ∧
      (uniformPrescribedDegreeMeasure (fun _ : Fin 80 ↦ 3)).real
          {G : SimpleGraph (Fin 80) |
            {e | ∃ i : Fin 3, e = s(f i, f ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩)} ⊆
              G.edgeSet} <
        ((3 : ℝ) / (Fintype.card (Fin 80) : ℝ)) ^ 3 := by
  let f : Fin 3 ↪ Fin 80 := Fin.castLEEmb (by decide)
  have hN : 8 * 3 ^ 2 + 2 * 3 < Fintype.card (Fin 80) := by
    rw [Fintype.card_fin]; norm_num
  exact ⟨f, ⟨k4Union80, k4Union80_mem_prescribedDegreeSet⟩, hN,
    uniformPrescribedDegreeMeasure_real_cycle_lt_div_pow (by omega) (by omega) hN f⟩

end

end Papers.arxiv_2210_15162
