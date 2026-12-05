module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v1),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2207_00504.BeliefPropagation
public import Papers.arxiv_2207_00504.BetheEnergy
public import Papers.arxiv_2207_00504.MaxSumLimit
public import Papers.arxiv_2207_00504.Model

import PaperLib.Probability.GraphicalModel.MinSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tree Exactness of Max-Sum Beliefs and Bethe Minimal Energy

This module formalizes exactness of hard-constraint Max-Sum beliefs
(`maxSumBelief_eq_fiberMin_sub_div_two_of_isTree`), exactness of the repaired hard-constraint and
soft-`J` Bethe minimal energies on tree Tanner graphs (`betheEnergy_eq_minEnergy_of_isTree`,
`softBetheEnergy_eq_minEnergy_of_isTree`), and explicit counterexamples to the source sign errata
(`arXiv:2207.00504v1`, Section II.D, ) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

* `sections/definitions.tex:139, 150-167`: `maxSumBelief_eq_fiberMin_sub_div_two_of_isTree`,
  `betheEnergy_eq_minEnergy_of_isTree`, `softBetheEnergy_eq_minEnergy_of_isTree`.

## Formalization Notes

* `sections/definitions.tex:139` writes `h_i = E_i^{min}(+) - E_i^{min}(-)` instead of
  `(E_i^{min}(-) - E_i^{min}(+)) / 2` (`exists_maxSumBelief_ne_minEnergy_sub`).
* `sections/definitions.tex:154, 158, 166` write `+ ∑ E_{ia}` and `Θ(∏ h_{i→a})`, refuted on a
  2-variable, 1-factor tree in `exists_literalBetheEnergy_ne_minEnergy` and
  `exists_literalSoftBetheEnergy_ne_minEnergy`.
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

private lemma inf'_abs_eq_zero_of_prod_sign_eq_zero {ι : Type*} (S : Finset ι) (hne : S.Nonempty)
    {f : ι → ℝ} (hz : (∏ i ∈ S, Real.sign (f i)) = 0) : S.inf' hne (fun i ↦ |f i|) = 0 := by
  obtain ⟨j, hj, hs⟩ := Finset.prod_eq_zero_iff.mp hz
  exact le_antisymm (le_trans (Finset.inf'_le (fun i ↦ |f i|) hj)
    (by simp [Real.sign_eq_zero_iff.mp hs])) (Finset.le_inf' hne _ fun _ _ ↦ abs_nonneg _)

private lemma sup'_zmod2_spin_eq_abs (c : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun z : ZMod 2 ↦ c * spinOfBit z) = |c| := by
  refine le_antisymm (Finset.sup'_le _ _ fun z _ ↦ by
    rcases zmod2_cases z with rfl | rfl <;> [simp [le_abs_self]; simp [neg_le_abs]]) ?_
  rcases le_total 0 c with h | h
  · exact le_trans (by simp [abs_of_nonneg h]) (Finset.le_sup' _ (Finset.mem_univ 0))
  · exact le_trans (by simp [abs_of_nonpos h]) (Finset.le_sup' _ (Finset.mem_univ 1))

section BetheEnergyExactness

variable {V F : Type*} [Fintype V] [Fintype F]

private noncomputable def withTopToReal (w : WithTop ℝ) : ℝ := WithTop.recTopCoe 0 id w

private lemma coe_withTopToReal {w : WithTop ℝ} (hw : w ≠ ⊤) :
    ((withTopToReal w : ℝ) : WithTop ℝ) = w := by
  induction w using WithTop.recTopCoe with | top => exact absurd rfl hw | coe _ => rfl

private lemma withTop_coe_inf' {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ) :
    S.inf' hS (fun y ↦ ((f y : ℝ) : WithTop ℝ)) = ((S.inf' hS f : ℝ) : WithTop ℝ) := by
  obtain ⟨y, hy, hmin⟩ := S.exists_mem_eq_inf' hS f
  exact le_antisymm (hmin ▸ Finset.inf'_le (fun z ↦ (f z : WithTop ℝ)) hy)
    (Finset.le_inf' hS _ fun z hz ↦ WithTop.coe_le_coe.mpr (Finset.inf'_le f hz))

private lemma inf'_sub_eq_sub_sup' {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (c : ℝ)
    (g : ι → ℝ) : S.inf' hS (fun y ↦ c - g y) = c - S.sup' hS g := by
  obtain ⟨y, hy, hmax⟩ := S.exists_mem_eq_sup' hS g
  exact le_antisymm (hmax ▸ Finset.inf'_le (fun z ↦ c - g z) hy)
    (Finset.le_inf' hS _ fun z hz ↦ sub_le_sub_left (Finset.le_sup' g hz) c)

private lemma finset_sum_withTop_ne_top {ι : Type*} (S : Finset ι) (f : ι → WithTop ℝ)
    (hf : ∀ i ∈ S, f i ≠ ⊤) : ∑ i ∈ S, f i ≠ ⊤ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, WithTop.add_ne_top]
    exact ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma inf'_equiv {α β γ : Type*} [SemilatticeInf γ] [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) (f : β → γ) :
    (Finset.univ : Finset β).inf' Finset.univ_nonempty f =
      (Finset.univ : Finset α).inf' Finset.univ_nonempty (fun a ↦ f (e a)) :=
  le_antisymm (Finset.le_inf' _ _ fun a _ ↦ Finset.inf'_le f (Finset.mem_univ (e a)))
    (Finset.le_inf' _ _ fun b _ ↦ by
      simpa using Finset.inf'_le (fun a ↦ f (e a)) (Finset.mem_univ (e.symm b)))

private lemma inf'_subset_of_eq_top {α : Type*} {S P : Finset α} (hS : S.Nonempty)
    (hP : P.Nonempty) (hPS : P ⊆ S) (f : α → WithTop ℝ)
    (htop : ∀ x ∈ S, x ∉ P → f x = ⊤) : S.inf' hS f = P.inf' hP f := by
  classical
  exact le_antisymm (Finset.le_inf' hP _ fun x hx ↦ Finset.inf'_le f (hPS hx))
    (Finset.le_inf' hS _ fun x hx ↦
      if hxP : x ∈ P then Finset.inf'_le f hxP else (htop x hx hxP).symm ▸ le_top)

private def eraseAdjEquiv (FG : ProbabilityTheory.DiscreteFactorGraph V F (fun _ ↦ ZMod 2))
    (G : TannerGraph V F) [DecidableEq V] (hadj : ∀ i a, FG.adj i a ↔ G.adj i a) (a : F)
    (i : V) : ↥((G.vnNeighbors a).erase i) ≃ {j : V // FG.adj j a ∧ j ≠ i} :=
  ⟨fun j ↦ ⟨j.1, (hadj j.1 a).mpr ((G.mem_vnNeighbors a j.1).mp (Finset.mem_erase.mp j.2).2),
      (Finset.mem_erase.mp j.2).1⟩,
   fun j ↦ ⟨j.1, Finset.mem_erase.mpr
      ⟨j.2.2, (G.mem_vnNeighbors a j.1).mpr ((hadj j.1 a).mp j.2.1)⟩⟩,
   fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

private def eraseAdjFunEquiv (FG : ProbabilityTheory.DiscreteFactorGraph V F (fun _ ↦ ZMod 2))
    (G : TannerGraph V F) [DecidableEq V] (hadj : ∀ i a, FG.adj i a ↔ G.adj i a) (a : F)
    (i : V) :
    (↥((G.vnNeighbors a).erase i) → ZMod 2) ≃ ({j : V // FG.adj j a ∧ j ≠ i} → ZMod 2) :=
  ⟨fun y j ↦ y ((eraseAdjEquiv FG G hadj a i).symm j),
   fun y j ↦ y (eraseAdjEquiv FG G hadj a i j), fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def xorsatFG (G : TannerGraph V F) (s : V → ℝ) :
    ProbabilityTheory.DiscreteFactorGraph V F (fun _ ↦ ZMod 2) where
  adj := G.adj
  unary i b := ((-s i * spinOfBit b : ℝ) : WithTop ℝ)
  factor a x := by
    classical exact if ∑ i ∈ G.vnNeighbors a, x i = 0 then (0 : WithTop ℝ) else ⊤
  factor_local a x y hxy := by
    classical
    simp [Finset.sum_congr rfl fun i hi ↦ hxy i ((G.mem_vnNeighbors a i).mp hi)]

private noncomputable def softXorsatFG (G : TannerGraph V F) (J : ℝ) (s : V → ℝ) :
    ProbabilityTheory.DiscreteFactorGraph V F (fun _ ↦ ZMod 2) where
  adj := G.adj
  unary i b := ((-s i * spinOfBit b : ℝ) : WithTop ℝ)
  factor a x := ((-J * (checkProd G x a - 1) : ℝ) : WithTop ℝ)
  factor_local a x y hxy := by
    congr 1; simp only [checkProd_apply]
    exact congrArg (fun p ↦ -J * (p - 1)) (Finset.prod_congr rfl fun i hi ↦
      congrArg spinOfBit (hxy i ((G.mem_vnNeighbors a i).mp hi)))

private lemma xorsatFG_adj (G : TannerGraph V F) (s : V → ℝ) (i : V) (a : F) :
    (xorsatFG G s).adj i a ↔ G.adj i a := Iff.rfl

private lemma softXorsatFG_adj (G : TannerGraph V F) (J : ℝ) (s : V → ℝ) (i : V) (a : F) :
    (softXorsatFG G J s).adj i a ↔ G.adj i a := Iff.rfl

private lemma xorsatFG_factor_apply (G : TannerGraph V F) (s : V → ℝ) (a : F)
    (x : V → ZMod 2) : (xorsatFG G s).factor a x =
      if ∑ i ∈ G.vnNeighbors a, x i = 0 then (0 : WithTop ℝ) else ⊤ := by dsimp [xorsatFG]

private lemma softXorsatFG_factor_apply (G : TannerGraph V F) (J : ℝ) (s : V → ℝ) (a : F)
    (x : V → ZMod 2) :
    (softXorsatFG G J s).factor a x = ((-J * (checkProd G x a - 1) : ℝ) : WithTop ℝ) := rfl

private lemma tannerFG_bipartiteGraph_eq {α : V → Type*}
    (FG : ProbabilityTheory.DiscreteFactorGraph V F α) (G : TannerGraph V F)
    (hadj : ∀ i a, FG.adj i a ↔ G.adj i a) : FG.bipartiteGraph = tannerBipartiteGraph G := by
  ext u v; cases u <;> cases v <;> simp [hadj]

private lemma vnNeighbors_nonempty_of_isTree (G : TannerGraph V F) [Nonempty V]
    (hT : (tannerBipartiteGraph G).IsTree) (a : F) : (G.vnNeighbors a).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty V›; obtain ⟨w⟩ := hT.connected (.inr a) (.inl i₀)
  have hadj := w.adj_snd (SimpleGraph.Walk.not_nil_of_ne (by simp))
  cases hw : w.snd with
  | inl j => rw [hw, tannerBipartiteGraph_adj_inr_inl] at hadj
             exact ⟨j, (G.mem_vnNeighbors a j).mpr hadj⟩
  | inr b => rw [hw] at hadj; exact False.elim (tannerBipartiteGraph_adj_inr_inr G a b hadj)

private lemma xorsatFG_energy_of_mem (G : TannerGraph V F) (s : V → ℝ)
    {x : V → ZMod 2} (hx : x ∈ G.toBinaryMatrix.checkedBy) :
    (xorsatFG G s).energy x = ((xorsatEnergy s x : ℝ) : WithTop ℝ) := by
  rw [ProbabilityTheory.DiscreteFactorGraph.energy_def]
  have hf : ∀ a : F, (xorsatFG G s).factor a x = 0 := fun a ↦ (xorsatFG_factor_apply G s a x).trans
    (ite_eq_left_iff.mpr fun h ↦ absurd ((G.mem_checkedBy_toBinaryMatrix_iff x).mp hx a) h)
  have hs : (∑ i : V, (xorsatFG G s).unary i (x i)) = ((xorsatEnergy s x : ℝ) : WithTop ℝ) := by
    simp only [xorsatFG, xorsatEnergy_apply, neg_mul, ← WithTop.coe_sum, Finset.sum_neg_distrib]
  simp [hf, hs]

private lemma xorsatFG_energy_of_not_mem (G : TannerGraph V F) (s : V → ℝ)
    {x : V → ZMod 2} (hx : x ∉ G.toBinaryMatrix.checkedBy) :
    (xorsatFG G s).energy x = ⊤ := by
  classical
  rw [ProbabilityTheory.DiscreteFactorGraph.energy_def]
  obtain ⟨a₀, ha₀⟩ := not_forall.mp ((G.mem_checkedBy_toBinaryMatrix_iff x).not.mp hx)
  have hf : (xorsatFG G s).factor a₀ x = ⊤ :=
    (xorsatFG_factor_apply G s a₀ x).trans (ite_eq_right_iff.mpr fun h ↦ absurd h ha₀)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀), hf, WithTop.top_add,
    WithTop.add_top]

private lemma softXorsatFG_energy (G : TannerGraph V F) (J : ℝ) (s : V → ℝ) (x : V → ZMod 2) :
    (softXorsatFG G J s).energy x = ((softEnergy G J s x : ℝ) : WithTop ℝ) := by
  rw [ProbabilityTheory.DiscreteFactorGraph.energy_def, softEnergy_apply]
  simp only [softXorsatFG, neg_mul, ← WithTop.coe_sum, ← WithTop.coe_add, xorsatEnergy_apply]
  congr 1; simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring

private lemma extendAdjConfig_vnNeighbors_sum [DecidableEq V]
    (FG : ProbabilityTheory.DiscreteFactorGraph V F (fun _ ↦ ZMod 2)) (G : TannerGraph V F)
    (hadj : ∀ i a, FG.adj i a ↔ G.adj i a) {a : F} {i : V} (hia : G.adj i a) (b : ZMod 2)
    (y : ↥((G.vnNeighbors a).erase i) → ZMod 2) :
    (∑ k ∈ G.vnNeighbors a, FG.extendAdjConfig i b a (eraseAdjFunEquiv FG G hadj a i y) k) =
      b + ∑ j : ↥((G.vnNeighbors a).erase i), y j := by
  rw [← Finset.sum_coe_sort (G.vnNeighbors a),
    vnNeighbors_erase_sum G ((G.mem_vnNeighbors a i).mpr hia), FG.extendAdjConfig_self]
  refine congrArg (b + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [FG.extendAdjConfig_of_adj_ne i b a _
    ((hadj j.1 a).mpr ((G.mem_vnNeighbors a j.1).mp (Finset.mem_erase.mp j.2).2))
    (Finset.mem_erase.mp j.2).1]
  simp [eraseAdjFunEquiv, eraseAdjEquiv]

private lemma xorsatFG_msgs_ne_top (G : TannerGraph V F)
    (hA : (tannerBipartiteGraph G).IsAcyclic) (hdeg : ∀ a : F, 2 ≤ G.checkDegree a)
    (s : V → ℝ) :
    (∀ i a, G.adj i a → ∀ b, (xorsatFG G s).varToFactorMsg i a b ≠ ⊤) ∧
      (∀ a i, G.adj i a → ∀ b, (xorsatFG G s).factorToVarMsg a i b ≠ ⊤) := by
  classical
  let FG := xorsatFG G s
  have hAFG : FG.IsAcyclic := by
    rw [ProbabilityTheory.DiscreteFactorGraph.isAcyclic_iff,
      tannerFG_bipartiteGraph_eq FG G (xorsatFG_adj G s)]
    exact hA
  refine acyclic_edge_prop G hA (P := fun i a ↦ ∀ b, FG.varToFactorMsg i a b ≠ ⊤)
    (Q := fun a i ↦ ∀ b, FG.factorToVarMsg a i b ≠ ⊤) (fun i a hia hall b ↦ ?_)
    (fun a i hia hall b ↦ ?_)
  · rw [FG.varToFactorMsg_eq hAFG hia b, WithTop.add_ne_top]
    exact ⟨WithTop.coe_ne_top, finset_sum_withTop_ne_top _ _ fun c hc ↦
      have hc' := Finset.mem_filter.mp hc
      hall c (Finset.mem_erase.mpr ⟨hc'.2.2, (G.mem_checkNeighbors i c).mpr hc'.2.1⟩) b⟩
  · have hne : ((G.vnNeighbors a).erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ((G.mem_vnNeighbors a i).mpr hia)]
      have hd := hdeg a; rw [G.checkDegree_def] at hd; omega
    obtain ⟨j₀, hj₀⟩ := hne
    let y₀ : ↥((G.vnNeighbors a).erase i) → ZMod 2 := fun j ↦ if j.1 = j₀ then b else 0
    let y₀' := eraseAdjFunEquiv FG G (xorsatFG_adj G s) a i y₀
    have hsum0 : (∑ k ∈ G.vnNeighbors a, FG.extendAdjConfig i b a y₀' k) = 0 := by
      have hsy0 : ∑ j : ↥((G.vnNeighbors a).erase i), y₀ j = b := by
        rw [Finset.sum_eq_single (⟨j₀, hj₀⟩ : ↥((G.vnNeighbors a).erase i))
          (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hj)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte]
      rw [extendAdjConfig_vnNeighbors_sum FG G (xorsatFG_adj G s) hia b y₀, hsy0]
      rcases zmod2_cases b with rfl | rfl <;> decide
    have hf_ne : FG.factor a (FG.extendAdjConfig i b a y₀') ≠ ⊤ := by
      change (xorsatFG G s).factor a (FG.extendAdjConfig i b a y₀') ≠ ⊤
      rw [xorsatFG_factor_apply, ite_eq_left_iff.mpr fun h ↦ absurd hsum0 h]; simp
    have hsum_ne : (∑ j : {j : V // FG.adj j a ∧ j ≠ i}, FG.varToFactorMsg j.1 a (y₀' j)) ≠ ⊤ :=
      finset_sum_withTop_ne_top _ _ fun j _ ↦
        hall j.1 (Finset.mem_erase.mpr ⟨j.2.2, (G.mem_vnNeighbors a j.1).mpr j.2.1⟩) (y₀' j)
    refine ne_of_lt (lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr
      (WithTop.add_ne_top.mpr ⟨hf_ne, hsum_ne⟩)))
    rw [FG.factorToVarMsg_eq hAFG hia b]; exact Finset.inf'_le _ (Finset.mem_univ y₀')

private lemma softXorsatFG_msgs_ne_top (G : TannerGraph V F) (J : ℝ) (s : V → ℝ) :
    (∀ (i : V) (a : F) (b : ZMod 2), (softXorsatFG G J s).varToFactorMsg i a b ≠ ⊤) ∧
      (∀ (a : F) (i : V) (b : ZMod 2), (softXorsatFG G J s).factorToVarMsg a i b ≠ ⊤) := by
  classical
  let FG := softXorsatFG G J s
  have hreg : ∀ U x, FG.regionEnergy U x ≠ ⊤ := fun U x ↦ WithTop.add_ne_top.mpr
    ⟨finset_sum_withTop_ne_top _ _ fun _ _ ↦ WithTop.coe_ne_top,
     finset_sum_withTop_ne_top _ _ fun _ _ ↦ WithTop.coe_ne_top⟩
  refine ⟨fun i a b ↦ ?_, fun a i b ↦ ?_⟩ <;>
    obtain ⟨x, hx⟩ :=
      ProbabilityTheory.DiscreteFactorGraph.configFiber_nonempty (α := fun _ ↦ ZMod 2) i b
  · rw [ProbabilityTheory.DiscreteFactorGraph.varToFactorMsg_def]
    exact (lt_of_le_of_lt (Finset.inf'_le _ hx) (lt_top_iff_ne_top.mpr (hreg _ _))).ne
  · rw [ProbabilityTheory.DiscreteFactorGraph.factorToVarMsg_def]
    exact (lt_of_le_of_lt (Finset.inf'_le _ hx) (lt_top_iff_ne_top.mpr (hreg _ _))).ne

private lemma factor_u_cF_of_form (U : ZMod 2 → ℝ) (R P K : ℝ)
    (hP : P = 0 ∨ P = 1 ∨ P = -1) (hK0 : 0 ≤ K) (hPK : P = 0 → K = 0)
    (hU : ∀ z : ZMod 2, U z = R + (if P = -spinOfBit z then 2 * K else 0)) :
    (U 1 - U 0) / 2 = P * K ∧ (U 0 + U 1) / 2 - |(U 1 - U 0) / 2| = R := by
  have h0 := hU 0; have h1 := hU 1
  rw [spinOfBit_zero] at h0; rw [spinOfBit_one, neg_neg] at h1
  rcases hP with rfl | rfl | rfl
  · simp only [hPK rfl, mul_zero, ite_self, add_zero] at h0 h1; simp [h0, h1]
  · simp only [show (1 : ℝ) ≠ -1 by norm_num, ↓reduceIte, add_zero] at h0 h1
    rw [h0, h1, show (R + 2 * K - R) / 2 = K by ring, abs_of_nonneg hK0]; exact ⟨by ring, by ring⟩
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, add_zero] at h0 h1
    rw [h0, h1, show (R - (R + 2 * K)) / 2 = -K by ring, abs_neg, abs_of_nonneg hK0]
    exact ⟨by ring, by ring⟩

private lemma tree_bethe_telescoping [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (hT : (tannerBipartiteGraph G).IsTree) (s : V → ℝ) (Emin : ℝ)
    (h : V → F → ℝ) (u : F → V → ℝ) (cV : V → F → ℝ) (cF : F → V → ℝ) (facTerm : F → ℝ)
    (hV_sum : ∀ i : V, (∑ a ∈ G.checkNeighbors i, cF a i) -
      |s i + ∑ a ∈ G.checkNeighbors i, u a i| = Emin)
    (hV_edge : ∀ i a, G.adj i a → h i a = s i + ∑ b ∈ (G.checkNeighbors i).erase a, u b i)
    (hcV_edge : ∀ i a, G.adj i a → cV i a = ∑ b ∈ (G.checkNeighbors i).erase a, cF b i)
    (hcF_edge : ∀ a i, G.adj i a →
      cF a i - |u a i| = ∑ j ∈ (G.vnNeighbors a).erase i, (cV j a - |h j a|))
    (hE_edge : ∀ a i, G.adj i a → betheEnergyEdge h u i a = facTerm a)
    (hF_deg : ∀ a : F, (G.vnNeighbors a).Nonempty) :
    ∑ a : F, facTerm a + ∑ i : V, betheEnergyVar G s u i -
      ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2 = Emin := by
  let dV : V → F → ℝ := fun i a ↦ cV i a - |h i a|
  let dF : F → V → ℝ := fun a i ↦ cF a i - |u a i|
  have hvar : ∀ i : V, betheEnergyVar G s u i = Emin - ∑ a ∈ G.checkNeighbors i, dF a i :=
    fun i ↦ by
      rw [betheEnergyVar_apply, show -|s i + ∑ a ∈ G.checkNeighbors i, u a i| =
        Emin - ∑ a ∈ G.checkNeighbors i, cF a i by linarith [hV_sum i]]
      simp_rw [dF, Finset.sum_sub_distrib]; ring
  have hedge : ∀ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2 = Emin - dV e.1 e.2 - dF e.2 e.1 :=
    fun e he ↦ by
      have hia := (G.mem_edgeFinset e).mp he
      have ha_mem := (G.mem_checkNeighbors e.1 e.2).mpr hia
      have hu_split : u e.2 e.1 + h e.1 e.2 = s e.1 + ∑ b ∈ G.checkNeighbors e.1, u b e.1 := by
        rw [hV_edge e.1 e.2 hia, ← Finset.add_sum_erase _ (fun b ↦ u b e.1) ha_mem]; ring
      have hc_split : cF e.2 e.1 + cV e.1 e.2 = ∑ b ∈ G.checkNeighbors e.1, cF b e.1 := by
        rw [hcV_edge e.1 e.2 hia, ← Finset.add_sum_erase _ (fun b ↦ cF b e.1) ha_mem]
      rw [betheEnergyEdge_apply, hu_split]; have hv := hV_sum e.1; rw [← hc_split] at hv
      dsimp [dV, dF]; linarith
  have hfac : ∀ a : F, facTerm a = Emin - ∑ j ∈ G.vnNeighbors a, dV j a := fun a ↦ by
    obtain ⟨i, hi⟩ := hF_deg a; have hia := (G.mem_vnNeighbors a i).mp hi
    have he := hedge (i, a) ((G.mem_edgeFinset (i, a)).mpr hia)
    dsimp only at he; rw [hE_edge a i hia] at he
    rw [he, ← Finset.add_sum_erase _ (fun j ↦ dV j a) hi]
    dsimp [dV, dF]; rw [hcF_edge a i hia]; ring
  rw [Finset.sum_congr rfl fun a _ ↦ hfac a, Finset.sum_congr rfl fun i _ ↦ hvar i,
    Finset.sum_congr rfl hedge]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sum_vnNeighbors_eq_edgeFinset, sum_checkNeighbors_eq_edgeFinset]
  have hcard : (Fintype.card F : ℝ) + Fintype.card V - G.edgeFinset.card = 1 := by
    have hreal : (G.edgeFinset.card : ℝ) + 1 = Fintype.card V + Fintype.card F := by
      exact_mod_cast card_edgeFinset_add_one_of_isTree G hT
    linarith
  have hlin : (↑(Fintype.card F) * Emin - ∑ e ∈ G.edgeFinset, dV e.1 e.2) +
        (↑(Fintype.card V) * Emin - ∑ e ∈ G.edgeFinset, dF e.2 e.1) -
        (↑(#G.edgeFinset) * Emin - ∑ e ∈ G.edgeFinset, dV e.1 e.2 -
          ∑ e ∈ G.edgeFinset, dF e.2 e.1) =
      ((Fintype.card F : ℝ) + Fintype.card V - G.edgeFinset.card) * Emin := by ring
  rw [hlin, hcard, one_mul]

private lemma betheEnergy_congr_aux (G : TannerGraph V F) (s : V → ℝ)
    {f : (V → F → ℝ) → F → ℝ} {h₁ h₂ : V → F → ℝ} {u₁ u₂ : F → V → ℝ}
    (hf : ∀ a, (∀ i ∈ G.vnNeighbors a, h₁ i a = h₂ i a) → f h₁ a = f h₂ a)
    (hh : ∀ i a, G.adj i a → h₁ i a = h₂ i a) (hu : ∀ a i, G.adj i a → u₁ a i = u₂ a i) :
    (∑ a : F, f h₁ a + ∑ i : V, betheEnergyVar G s u₁ i -
      ∑ e ∈ G.edgeFinset, betheEnergyEdge h₁ u₁ e.1 e.2) =
    (∑ a : F, f h₂ a + ∑ i : V, betheEnergyVar G s u₂ i -
      ∑ e ∈ G.edgeFinset, betheEnergyEdge h₂ u₂ e.1 e.2) := by
  classical
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun a _ ↦ hf a fun i hi ↦ hh i a ((G.mem_vnNeighbors a i).mp hi))
    (Finset.sum_congr rfl fun i _ ↦ by
      simp only [betheEnergyVar_apply]
      rw [Finset.sum_congr rfl fun a ha ↦ hu a i ((G.mem_checkNeighbors i a).mp ha),
        Finset.sum_congr rfl fun a ha ↦ congrArg abs (hu a i ((G.mem_checkNeighbors i a).mp ha))]))
    (Finset.sum_congr rfl fun e he ↦ by
      have hia := (G.mem_edgeFinset e).mp he
      simp only [betheEnergyEdge_apply, hh e.1 e.2 hia, hu e.2 e.1 hia])

private lemma betheEnergy_congr_on_adj (G : TannerGraph V F) (s : V → ℝ)
    {h₁ h₂ : V → F → ℝ} {u₁ u₂ : F → V → ℝ}
    (hh : ∀ i a, G.adj i a → h₁ i a = h₂ i a) (hu : ∀ a i, G.adj i a → u₁ a i = u₂ a i) :
    betheEnergy G s h₁ u₁ = betheEnergy G s h₂ u₂ := by
  classical
  simpa only [betheEnergy_apply] using betheEnergy_congr_aux G s (f := betheEnergyFactor G)
    (fun a ha ↦ by
      by_cases hne : (G.vnNeighbors a).Nonempty
      · simp only [betheEnergyFactor_apply, hne, ↓reduceDIte]
        rw [Finset.inf'_congr hne rfl fun i hi ↦ congrArg abs (ha i hi),
          Finset.prod_congr rfl fun i hi ↦ ha i hi]
      · simp [betheEnergyFactor_apply, hne]) hh hu

private lemma softBetheEnergy_congr_on_adj (G : TannerGraph V F) (J : ℝ) (s : V → ℝ)
    {h₁ h₂ : V → F → ℝ} {u₁ u₂ : F → V → ℝ}
    (hh : ∀ i a, G.adj i a → h₁ i a = h₂ i a) (hu : ∀ a i, G.adj i a → u₁ a i = u₂ a i) :
    softBetheEnergy G J s h₁ u₁ = softBetheEnergy G J s h₂ u₂ := by
  classical
  simpa only [softBetheEnergy_apply] using betheEnergy_congr_aux G s
    (f := softBetheEnergyFactor G J) (fun a ha ↦ by
      by_cases hne : (G.vnNeighbors a).Nonempty
      · simp only [softBetheEnergyFactor_apply, hne, ↓reduceDIte]
        rw [Finset.inf'_congr hne rfl fun i hi ↦ congrArg abs (ha i hi),
          Finset.prod_congr rfl fun i hi ↦ ha i hi]
      · simp [softBetheEnergyFactor_apply, hne]) hh hu

private noncomputable def fgMsgDiff (m : ZMod 2 → WithTop ℝ) : ℝ :=
  (withTopToReal (m 1) - withTopToReal (m 0)) / 2

private noncomputable def fgMsgAvg (m : ZMod 2 → WithTop ℝ) : ℝ :=
  (withTopToReal (m 0) + withTopToReal (m 1)) / 2

private lemma fgMsg_coe {m : ZMod 2 → WithTop ℝ} (hm : ∀ b, m b ≠ ⊤) (b : ZMod 2) :
    m b = ((fgMsgAvg m - fgMsgDiff m * spinOfBit b : ℝ) : WithTop ℝ) := by
  rw [← coe_withTopToReal (hm b)]
  congr 1; rcases zmod2_cases b with rfl | rfl <;> simp [fgMsgAvg, fgMsgDiff] <;> ring

private lemma tannerFG_var_part [DecidableEq F]
    (FG : ProbabilityTheory.DiscreteFactorGraph V F (fun _ ↦ ZMod 2))
    (G : TannerGraph V F) (s : V → ℝ) (hadj : ∀ i a, FG.adj i a ↔ G.adj i a)
    (hunary : ∀ i b, FG.unary i b = ((-s i * spinOfBit b : ℝ) : WithTop ℝ))
    (hAFG : FG.IsAcyclic) (hneV : ∀ i a, G.adj i a → ∀ b, FG.varToFactorMsg i a b ≠ ⊤)
    (hneF : ∀ a i, G.adj i a → ∀ b, FG.factorToVarMsg a i b ≠ ⊤) :
    let h := fun i a ↦ fgMsgDiff (FG.varToFactorMsg i a)
    let cV := fun i a ↦ fgMsgAvg (FG.varToFactorMsg i a)
    let u := fun a i ↦ fgMsgDiff (FG.factorToVarMsg a i)
    let cF := fun a i ↦ fgMsgAvg (FG.factorToVarMsg a i)
    (∀ i a, G.adj i a → ∀ b, FG.varToFactorMsg i a b =
      ((cV i a - h i a * spinOfBit b : ℝ) : WithTop ℝ)) ∧
    (∀ a i, G.adj i a → ∀ b, FG.factorToVarMsg a i b =
      ((cF a i - u a i * spinOfBit b : ℝ) : WithTop ℝ)) ∧
    (∀ i a, G.adj i a → h i a = s i + ∑ b ∈ (G.checkNeighbors i).erase a, u b i) ∧
    (∀ i a, G.adj i a → cV i a = ∑ b ∈ (G.checkNeighbors i).erase a, cF b i) ∧
    (∀ i b, FG.minSumBelief i b =
      (((∑ a ∈ G.checkNeighbors i, cF a i) -
        maxSumBelief G s u i * spinOfBit b : ℝ) : WithTop ℝ)) := by
  classical
  intro h cV u cF
  have hV_coe : ∀ i a, G.adj i a → ∀ b,
      FG.varToFactorMsg i a b = ((cV i a - h i a * spinOfBit b : ℝ) : WithTop ℝ) :=
    fun i a hia b ↦ fgMsg_coe (hneV i a hia) b
  have hU_coe : ∀ a i, G.adj i a → ∀ b,
      FG.factorToVarMsg a i b = ((cF a i - u a i * spinOfBit b : ℝ) : WithTop ℝ) :=
    fun a i hia b ↦ fgMsg_coe (hneF a i hia) b
  have hV_rec : ∀ i a, G.adj i a → ∀ b : ZMod 2,
      withTopToReal (FG.varToFactorMsg i a b) = (∑ c ∈ (G.checkNeighbors i).erase a, cF c i) -
        (s i + ∑ c ∈ (G.checkNeighbors i).erase a, u c i) * spinOfBit b := fun i a hia b ↦ by
    have hr := FG.varToFactorMsg_eq hAFG ((hadj i a).mpr hia) b
    have hfil : Finset.univ.filter (fun c : F ↦ FG.adj i c ∧ c ≠ a) =
        (G.checkNeighbors i).erase a := by ext c; simp [hadj, G.mem_checkNeighbors, and_comm]
    have hsum : (∑ c ∈ (G.checkNeighbors i).erase a, FG.factorToVarMsg c i b) =
        ((∑ c ∈ (G.checkNeighbors i).erase a, (cF c i - u c i * spinOfBit b) : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_sum]
      exact Finset.sum_congr rfl fun c hc ↦
        hU_coe c i ((G.mem_checkNeighbors i c).mp (Finset.mem_erase.mp hc).2) b
    rw [hfil, ← coe_withTopToReal (hneV i a hia b), hsum, hunary, ← WithTop.coe_add,
      WithTop.coe_eq_coe] at hr
    rw [hr, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  refine ⟨hV_coe, hU_coe, fun i a hia ↦ ?_, fun i a hia ↦ ?_, fun i b ↦ ?_⟩
  · dsimp [h, fgMsgDiff]
    rw [hV_rec i a hia 1, hV_rec i a hia 0, spinOfBit_one, spinOfBit_zero]; ring
  · dsimp [cV, fgMsgAvg]
    rw [hV_rec i a hia 0, hV_rec i a hia 1, spinOfBit_zero, spinOfBit_one]; ring
  · rw [FG.minSumBelief_def, show Finset.univ.filter (fun a : F ↦ FG.adj i a) = G.checkNeighbors i
      by ext a; simp [hadj, G.mem_checkNeighbors]]
    have hsum : (∑ a ∈ G.checkNeighbors i, FG.factorToVarMsg a i b) =
        ((∑ a ∈ G.checkNeighbors i, (cF a i - u a i * spinOfBit b) : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_sum]
      exact Finset.sum_congr rfl fun a ha ↦ hU_coe a i ((G.mem_checkNeighbors i a).mp ha) b
    rw [hsum, hunary, ← WithTop.coe_add, WithTop.coe_eq_coe, Finset.sum_sub_distrib,
      ← Finset.sum_mul, maxSumBelief_apply]; ring

private lemma xorsatFG_solution [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (hA : (tannerBipartiteGraph G).IsAcyclic) (hdeg : ∀ a : F, 2 ≤ G.checkDegree a)
    (s : V → ℝ) :
    ∃ (h : V → F → ℝ) (u : F → V → ℝ) (cV : V → F → ℝ) (cF : F → V → ℝ),
      IsMaxSumFixedPoint G s h u ∧
      (∀ i a, G.adj i a → cV i a = ∑ b ∈ (G.checkNeighbors i).erase a, cF b i) ∧
      (∀ a i, G.adj i a →
        cF a i - |u a i| = ∑ j ∈ (G.vnNeighbors a).erase i, (cV j a - |h j a|)) ∧
      (∀ i : V, ∀ b : ZMod 2, (xorsatFG G s).minSumBelief i b =
        (((∑ a ∈ G.checkNeighbors i, cF a i) -
          maxSumBelief G s u i * spinOfBit b : ℝ) : WithTop ℝ)) := by
  classical
  let FG := xorsatFG G s
  have hAFG : FG.IsAcyclic := by
    rw [ProbabilityTheory.DiscreteFactorGraph.isAcyclic_iff,
      tannerFG_bipartiteGraph_eq FG G (xorsatFG_adj G s)]
    exact hA
  have hne_top := xorsatFG_msgs_ne_top G hA hdeg s
  obtain ⟨hV_coe, _, hV_eq, hcV_eq, hbel⟩ := tannerFG_var_part FG G s (xorsatFG_adj G s)
    (fun _ _ ↦ rfl) hAFG hne_top.1 hne_top.2
  let h := fun i a ↦ fgMsgDiff (FG.varToFactorMsg i a)
  let cV := fun i a ↦ fgMsgAvg (FG.varToFactorMsg i a)
  let u := fun a i ↦ fgMsgDiff (FG.factorToVarMsg a i)
  let cF := fun a i ↦ fgMsgAvg (FG.factorToVarMsg a i)
  have hF_rec : ∀ a i, G.adj i a → ∀ hne : ((G.vnNeighbors a).erase i).Nonempty,
      u a i = (∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a)) *
        ((G.vnNeighbors a).erase i).inf' hne (fun j ↦ |h j a|) ∧
      cF a i - |u a i| = ∑ j ∈ (G.vnNeighbors a).erase i, (cV j a - |h j a|) :=
    fun a i hia hne ↦ by
      let S := (G.vnNeighbors a).erase i; let R := (∑ j : S, cV j.1 a) - ∑ j : S, |h j.1 a|
      let P := ∏ j ∈ S, Real.sign (h j a); let M := S.inf' hne fun j ↦ |h j a|
      let eqF := eraseAdjEquiv FG G (xorsatFG_adj G s) a i
      let eqFun := eraseAdjFunEquiv FG G (xorsatFG_adj G s) a i
      have hU_form : ∀ b : ZMod 2, withTopToReal (FG.factorToVarMsg a i b) =
          R + (if P = -spinOfBit b then 2 * M else 0) := fun b ↦ by
        have hr := FG.factorToVarMsg_eq hAFG ((xorsatFG_adj G s i a).mpr hia) b
        rw [inf'_equiv eqFun] at hr
        have hinf_par : FG.factorToVarMsg a i b =
            (parityConfigs S b).inf' (parityConfigs_nonempty S hne b) (fun y ↦
              ((∑ j : S, (cV j.1 a - h j.1 a * spinOfBit (y j)) : ℝ) : WithTop ℝ)) := by
          rw [hr]
          refine (inf'_subset_of_eq_top Finset.univ_nonempty (parityConfigs_nonempty S hne b)
            (Finset.subset_univ _) _ fun y _ hy ↦ ?_).trans
            (Finset.inf'_congr (parityConfigs_nonempty S hne b) rfl fun y hy ↦ ?_)
          · have hne0 : (∑ k ∈ G.vnNeighbors a, FG.extendAdjConfig i b a (eqFun y) k) ≠ 0 := by
              rw [extendAdjConfig_vnNeighbors_sum FG G (xorsatFG_adj G s) hia b y]
              exact (mem_parityConfigs_iff S b y).not.mp hy
            rw [(xorsatFG_factor_apply G s a _).trans
              (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne0), WithTop.top_add]
          · have heq0 : (∑ k ∈ G.vnNeighbors a, FG.extendAdjConfig i b a (eqFun y) k) = 0 := by
              rw [extendAdjConfig_vnNeighbors_sum FG G (xorsatFG_adj G s) hia b y]
              exact (mem_parityConfigs_iff S b y).mp hy
            rw [(xorsatFG_factor_apply G s a _).trans
              (ite_eq_left_iff.mpr fun h0 ↦ absurd heq0 h0), zero_add,
              ← eqF.sum_comp (fun j ↦ FG.varToFactorMsg j.1 a (eqFun y j)), WithTop.coe_sum]
            exact Finset.sum_congr rfl fun j _ ↦
              hV_coe j.1 a ((G.mem_vnNeighbors a j.1).mp (Finset.mem_erase.mp j.2).2) (y j)
        rw [← coe_withTopToReal (hne_top.2 a i hia b), withTop_coe_inf',
          WithTop.coe_eq_coe] at hinf_par
        simp_rw [Finset.sum_sub_distrib] at hinf_par
        rw [inf'_sub_eq_sub_sup', sup'_parity_vals S hne (fun j ↦ h j a) b] at hinf_par
        rw [hinf_par]; dsimp [R, P, M]; ring
      have hres := factor_u_cF_of_form (fun b ↦ withTopToReal (FG.factorToVarMsg a i b)) R P M
        (prod_sign_cases S fun j ↦ h j a) (Finset.le_inf' hne _ fun _ _ ↦ abs_nonneg _)
        (fun hP0 ↦ inf'_abs_eq_zero_of_prod_sign_eq_zero S hne hP0) hU_form
      refine ⟨hres.1, hres.2.trans ?_⟩
      dsimp [R, S]; rw [Finset.sum_attach ((G.vnNeighbors a).erase i) (fun j ↦ cV j a),
        Finset.sum_attach ((G.vnNeighbors a).erase i) (fun j ↦ |h j a|), ← Finset.sum_sub_distrib]
  refine ⟨h, u, cV, cF,
    (isMaxSumFixedPoint_iff _ _ _ _).mpr ⟨hV_eq, fun a i hia hne ↦ (hF_rec a i hia hne).1⟩,
    hcV_eq, fun a i hia ↦ ?_, hbel⟩
  have hne : ((G.vnNeighbors a).erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ((G.mem_vnNeighbors a i).mpr hia)]
    have hd := hdeg a; rw [G.checkDegree_def] at hd; omega
  exact (hF_rec a i hia hne).2

private lemma softXorsatFG_solution [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (hA : (tannerBipartiteGraph G).IsAcyclic) {J : ℝ} (hJ : 0 ≤ J) (s : V → ℝ) :
    ∃ (h : V → F → ℝ) (u : F → V → ℝ) (cV : V → F → ℝ) (cF : F → V → ℝ),
      IsSoftMSFixedPoint G J s h u ∧
      (∀ i a, G.adj i a → cV i a = ∑ b ∈ (G.checkNeighbors i).erase a, cF b i) ∧
      (∀ a i, G.adj i a →
        cF a i - |u a i| = ∑ j ∈ (G.vnNeighbors a).erase i, (cV j a - |h j a|)) ∧
      (∀ i : V, ∀ b : ZMod 2, (softXorsatFG G J s).minSumBelief i b =
        (((∑ a ∈ G.checkNeighbors i, cF a i) -
          maxSumBelief G s u i * spinOfBit b : ℝ) : WithTop ℝ)) := by
  classical
  let FG := softXorsatFG G J s
  have hAFG : FG.IsAcyclic := by
    rw [ProbabilityTheory.DiscreteFactorGraph.isAcyclic_iff,
      tannerFG_bipartiteGraph_eq FG G (softXorsatFG_adj G J s)]
    exact hA
  have hne_top := softXorsatFG_msgs_ne_top G J s
  obtain ⟨hV_coe, _, hV_eq, hcV_eq, hbel⟩ := tannerFG_var_part FG G s (softXorsatFG_adj G J s)
    (fun _ _ ↦ rfl) hAFG (fun i a _ ↦ hne_top.1 i a) (fun a i _ ↦ hne_top.2 a i)
  let h := fun i a ↦ fgMsgDiff (FG.varToFactorMsg i a)
  let cV := fun i a ↦ fgMsgAvg (FG.varToFactorMsg i a)
  let u := fun a i ↦ fgMsgDiff (FG.factorToVarMsg a i)
  let cF := fun a i ↦ fgMsgAvg (FG.factorToVarMsg a i)
  have hF_rec : ∀ a i, G.adj i a →
      (u a i = if hne : ((G.vnNeighbors a).erase i).Nonempty then
        (∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a)) *
          min (((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) J else J) ∧
      cF a i - |u a i| = ∑ j ∈ (G.vnNeighbors a).erase i, (cV j a - |h j a|) := fun a i hia ↦ by
    let S := (G.vnNeighbors a).erase i
    let eqF := eraseAdjEquiv FG G (softXorsatFG_adj G J s) a i
    let eqFun := eraseAdjFunEquiv FG G (softXorsatFG_adj G J s) a i
    have hU_expr : ∀ b : ZMod 2, withTopToReal (FG.factorToVarMsg a i b) = (∑ j : S, cV j.1 a) -
        Finset.univ.sup' Finset.univ_nonempty (fun y : S → ZMod 2 ↦
          (if b + ∑ j, y j = 0 then (0 : ℝ) else -(2 * J)) +
            ∑ j : S, h j.1 a * spinOfBit (y j)) := fun b ↦ by
      have hr := FG.factorToVarMsg_eq hAFG ((softXorsatFG_adj G J s i a).mpr hia) b
      rw [inf'_equiv eqFun] at hr
      have hinf : FG.factorToVarMsg a i b =
          Finset.univ.inf' Finset.univ_nonempty (fun y : S → ZMod 2 ↦
          (((∑ j : S, cV j.1 a) - ((if b + ∑ j, y j = 0 then (0 : ℝ) else -(2 * J)) +
            ∑ j : S, h j.1 a * spinOfBit (y j)) : ℝ) : WithTop ℝ)) := by
        refine hr.trans (Finset.inf'_congr Finset.univ_nonempty rfl fun y _ ↦ ?_)
        have hf : FG.factor a (FG.extendAdjConfig i b a (eqFun y)) =
            ((if b + ∑ j, y j = 0 then (0 : ℝ) else 2 * J : ℝ) : WithTop ℝ) := by
          rw [softXorsatFG_factor_apply]; congr 1
          rw [checkProd_apply, ← spinOfBit_sum,
            extendAdjConfig_vnNeighbors_sum FG G (softXorsatFG_adj G J s) hia b y]
          change -J * (spinOfBit (b + ∑ j : ↥S, y j) - 1) =
            if b + ∑ j : ↥S, y j = 0 then (0 : ℝ) else 2 * J
          split_ifs with hz
          · rw [hz, spinOfBit_zero]; ring
          · rw [(zmod2_cases _).resolve_left hz, spinOfBit_one]; ring
        have hmsg : (∑ j : {j : V // FG.adj j a ∧ j ≠ i}, FG.varToFactorMsg j.1 a (eqFun y j)) =
            ((∑ j : S, (cV j.1 a - h j.1 a * spinOfBit (y j)) : ℝ) : WithTop ℝ) := by
          rw [← eqF.sum_comp (fun j ↦ FG.varToFactorMsg j.1 a (eqFun y j)), WithTop.coe_sum]
          exact Finset.sum_congr rfl fun j _ ↦
            hV_coe j.1 a ((G.mem_vnNeighbors a j.1).mp (Finset.mem_erase.mp j.2).2) (y j)
        rw [hf, hmsg, ← WithTop.coe_add, WithTop.coe_eq_coe, Finset.sum_sub_distrib]
        split_ifs <;> ring
      rw [← coe_withTopToReal (hne_top.2 a i b), withTop_coe_inf', WithTop.coe_eq_coe] at hinf
      rw [hinf, inf'_sub_eq_sub_sup']
    by_cases hne : S.Nonempty
    · let R := (∑ j : S, cV j.1 a) - ∑ j : S, |h j.1 a|
      let P := ∏ j ∈ S, Real.sign (h j a); let M := min (S.inf' hne fun j ↦ |h j a|) J
      have hU_form : ∀ b : ZMod 2, withTopToReal (FG.factorToVarMsg a i b) =
          R + (if P = -spinOfBit b then 2 * M else 0) := fun b ↦ by
        rw [hU_expr b, sup'_soft_parity_vals S hne (fun j ↦ h j a) b (p := 2 * J) (by linarith),
          show min (2 * J) (2 * S.inf' hne fun j ↦ |h j a|) = 2 * M by
            dsimp [M]; rw [min_comm, ← mul_min_of_nonneg _ _ zero_le_two]]
        dsimp [R, P]; ring
      have hres := factor_u_cF_of_form (fun b ↦ withTopToReal (FG.factorToVarMsg a i b)) R P M
        (prod_sign_cases S fun j ↦ h j a) (le_min (Finset.le_inf' hne _ fun _ _ ↦ abs_nonneg _) hJ)
        (fun hP0 ↦ by
          dsimp [M]; rw [inf'_abs_eq_zero_of_prod_sign_eq_zero S hne hP0, min_eq_left hJ])
        hU_form
      refine ⟨by dsimp only [S] at hne; simp only [hne, ↓reduceDIte]; exact hres.1, hres.2.trans ?_⟩
      dsimp [R, S]; rw [Finset.sum_attach ((G.vnNeighbors a).erase i) (fun j ↦ cV j a),
        Finset.sum_attach ((G.vnNeighbors a).erase i) (fun j ↦ |h j a|), ← Finset.sum_sub_distrib]
    · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have : IsEmpty S := ⟨fun j ↦ hne ⟨j.1, j.2⟩⟩
      have hU0 : withTopToReal (FG.factorToVarMsg a i 0) = 0 := by rw [hU_expr 0]; simp
      have hU1 : withTopToReal (FG.factorToVarMsg a i 1) = 2 * J := by
        rw [hU_expr 1, show Finset.univ.sup' Finset.univ_nonempty (fun y : S → ZMod 2 ↦
            (if (1 : ZMod 2) + ∑ j, y j = 0 then (0 : ℝ) else -(2 * J)) +
              ∑ j : S, h j.1 a * spinOfBit (y j)) = -(2 * J) by simp]
        simp
      have huJ : u a i = J := by dsimp [u, fgMsgDiff]; rw [hU1, hU0]; ring
      have hcFJ : cF a i = J := by dsimp [cF, fgMsgAvg]; rw [hU0, hU1]; ring
      refine ⟨by dsimp only [S] at hne; simp only [hne, ↓reduceDIte, huJ], ?_⟩
      rw [huJ, hcFJ, abs_of_nonneg hJ, sub_self, show (G.vnNeighbors a).erase i = ∅ from hemp,
        Finset.sum_empty]
  exact ⟨h, u, cV, cF,
    (isSoftMSFixedPoint_iff _ _ _ _ _).mpr ⟨hV_eq, fun a i hia ↦ (hF_rec a i hia).1⟩, hcV_eq,
    fun a i hia ↦ (hF_rec a i hia).2, hbel⟩

/-- On any finite tree Tanner graph with check degrees `≥ 2`, `maxSumBelief` equals half the
difference `(eMinus - ePlus) / 2` between the minimum codeword energy with `x_i = 1` and with
`x_i = 0`. -/
theorem maxSumBelief_eq_fiberMin_sub_div_two_of_isTree [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hT : (tannerBipartiteGraph G).IsTree)
    (hdeg : ∀ a : F, 2 ≤ G.checkDegree a) (s : V → ℝ)
    {h : V → F → ℝ} {u : F → V → ℝ} (hfp : IsMaxSumFixedPoint G s h u) (i : V) :
    ∃ (ePlus eMinus : ℝ),
      (∃ x ∈ G.toBinaryMatrix.checkedBy, x i = 0 ∧ xorsatEnergy s x = ePlus) ∧
      (∀ x ∈ G.toBinaryMatrix.checkedBy, x i = 0 → ePlus ≤ xorsatEnergy s x) ∧
      (∃ x ∈ G.toBinaryMatrix.checkedBy, x i = 1 ∧ xorsatEnergy s x = eMinus) ∧
      (∀ x ∈ G.toBinaryMatrix.checkedBy, x i = 1 → eMinus ≤ xorsatEnergy s x) ∧
      maxSumBelief G s u i = (eMinus - ePlus) / 2 := by
  classical
  obtain ⟨_, uFG, _, cF, hfpFG, _, _, hbel⟩ := xorsatFG_solution G hT.isAcyclic hdeg s
  have heq := isMaxSumFixedPoint_unique_of_isAcyclic G hT.isAcyclic hdeg s hfp hfpFG
  have hmb : maxSumBelief G s u i = maxSumBelief G s uFG i := by
    simp only [maxSumBelief_apply]
    exact congrArg (s i + ·) (Finset.sum_congr rfl fun a ha ↦
      heq.2 a i ((G.mem_checkNeighbors i a).mp ha))
  let FG := xorsatFG G s
  have hTFG : FG.IsTree := by
    rw [ProbabilityTheory.DiscreteFactorGraph.isTree_iff,
      tannerFG_bipartiteGraph_eq FG G fun _ _ ↦ Iff.rfl]
    exact hT
  let C := ∑ a ∈ G.checkNeighbors i, cF a i
  let eP := C - maxSumBelief G s uFG i; let eM := C + maxSumBelief G s uFG i
  have hm0 : FG.minMarginal i 0 = (eP : WithTop ℝ) := by
    rw [← FG.minSumBelief_eq_minMarginal hTFG i 0, hbel i 0, spinOfBit_zero]; simp [eP, C]
  have hm1 : FG.minMarginal i 1 = (eM : WithTop ℝ) := by
    rw [← FG.minSumBelief_eq_minMarginal hTFG i 1, hbel i 1, spinOfBit_one, WithTop.coe_eq_coe]
    dsimp [eM, C]; ring
  obtain ⟨x0, hx0i, hx0eq⟩ := FG.exists_eq_minMarginal i 0
  obtain ⟨x1, hx1i, hx1eq⟩ := FG.exists_eq_minMarginal i 1
  have hmem : ∀ {x b} {e : ℝ}, FG.minMarginal i b = (e : WithTop ℝ) →
      FG.minMarginal i b = FG.energy x →
      x ∈ G.toBinaryMatrix.checkedBy ∧ xorsatEnergy s x = e := by
    intro x b e hmb_eq hme
    have hxm : x ∈ G.toBinaryMatrix.checkedBy := by
      by_contra hn; rw [xorsatFG_energy_of_not_mem G s hn, hmb_eq] at hme
      exact WithTop.coe_ne_top hme
    rw [hmb_eq, xorsatFG_energy_of_mem G s hxm, WithTop.coe_eq_coe] at hme
    exact ⟨hxm, hme.symm⟩
  obtain ⟨hx0m, hx0e⟩ := hmem hm0 hx0eq; obtain ⟨hx1m, hx1e⟩ := hmem hm1 hx1eq
  refine ⟨eP, eM, ⟨x0, hx0m, hx0i, hx0e⟩, fun x hx hxi ↦ ?_, ⟨x1, hx1m, hx1i, hx1e⟩,
    fun x hx hxi ↦ ?_, ?_⟩
  · have hle := FG.minMarginal_le_energy i x
    rwa [hxi, hm0, xorsatFG_energy_of_mem G s hx, WithTop.coe_le_coe] at hle
  · have hle := FG.minMarginal_le_energy i x
    rwa [hxi, hm1, xorsatFG_energy_of_mem G s hx, WithTop.coe_le_coe] at hle
  · rw [hmb]; dsimp [eP, eM]; ring

private lemma tree_fg_bethe_eq_minEnergy [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    [Nonempty V] (hT : (tannerBipartiteGraph G).IsTree)
    (FG : ProbabilityTheory.DiscreteFactorGraph V F (fun _ ↦ ZMod 2))
    (hadj : ∀ i a, FG.adj i a ↔ G.adj i a) (s : V → ℝ) (Emin : ℝ)
    (hEmin : FG.minEnergy = (Emin : WithTop ℝ)) (h u : _) (cV : V → F → ℝ) (cF : F → V → ℝ)
    (facTerm : F → ℝ)
    (hV_edge : ∀ i a, G.adj i a → h i a = s i + ∑ b ∈ (G.checkNeighbors i).erase a, u b i)
    (hcV : ∀ i a, G.adj i a → cV i a = ∑ b ∈ (G.checkNeighbors i).erase a, cF b i)
    (hcF : ∀ a i, G.adj i a →
      cF a i - |u a i| = ∑ j ∈ (G.vnNeighbors a).erase i, (cV j a - |h j a|))
    (hbel : ∀ i b, FG.minSumBelief i b =
      (((∑ a ∈ G.checkNeighbors i, cF a i) - maxSumBelief G s u i * spinOfBit b : ℝ) : WithTop ℝ))
    (hE_edge : ∀ a i, G.adj i a → betheEnergyEdge h u i a = facTerm a) :
    ∑ a : F, facTerm a + ∑ i : V, betheEnergyVar G s u i -
      ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2 = Emin := by
  have hTFG : FG.IsTree := by
    rw [ProbabilityTheory.DiscreteFactorGraph.isTree_iff, tannerFG_bipartiteGraph_eq FG G hadj]
    exact hT
  refine tree_bethe_telescoping G hT s Emin h u cV cF facTerm (fun i ↦ ?_) hV_edge hcV hcF hE_edge
    (vnNeighbors_nonempty_of_isTree G hT)
  have hm := FG.minEnergy_eq_inf_minMarginal i; rw [hEmin] at hm
  have hinf : Finset.univ.inf' Finset.univ_nonempty (FG.minMarginal i) =
      (((∑ a ∈ G.checkNeighbors i, cF a i) -
        |s i + ∑ a ∈ G.checkNeighbors i, u a i| : ℝ) : WithTop ℝ) := by
    rw [Finset.inf'_congr Finset.univ_nonempty rfl fun b _ ↦
      (FG.minSumBelief_eq_minMarginal hTFG i b).symm.trans (hbel i b), withTop_coe_inf',
      inf'_sub_eq_sub_sup', maxSumBelief_apply, sup'_zmod2_spin_eq_abs]
  rw [hinf, WithTop.coe_eq_coe] at hm; exact hm.symm

/-- Exactness of the repaired hard-constraint Bethe minimal energy on any finite tree Tanner
graph with check degrees `≥ 2`. -/
theorem betheEnergy_eq_minEnergy_of_isTree [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hT : (tannerBipartiteGraph G).IsTree)
    (hdeg : ∀ a : F, 2 ≤ G.checkDegree a) (s : V → ℝ)
    {h : V → F → ℝ} {u : F → V → ℝ} (hfp : IsMaxSumFixedPoint G s h u) :
    betheEnergy G s h u = xorsatMinEnergy G s := by
  classical
  have hneV : Nonempty V := by
    by_contra hem; have hV := not_nonempty_iff.mp hem
    obtain ⟨w⟩ := hT.connected.nonempty; rcases w with i | a
    · exact hV.false i
    · have : G.checkDegree a = 0 := by rw [G.checkDegree_def]; simp [Finset.eq_empty_of_isEmpty]
      have hd := hdeg a; omega
  obtain ⟨hFG, uFG, cV, cF, hfpFG, hcV, hcF, hbel⟩ := xorsatFG_solution G hT.isAcyclic hdeg s
  have heq := isMaxSumFixedPoint_unique_of_isAcyclic G hT.isAcyclic hdeg s hfp hfpFG
  rw [betheEnergy_congr_on_adj G s heq.1 heq.2, betheEnergy_apply]
  have hEmin : (xorsatFG G s).minEnergy = ((xorsatMinEnergy G s : ℝ) : WithTop ℝ) := by
    rw [ProbabilityTheory.DiscreteFactorGraph.minEnergy_def]
    let P := Finset.univ.filter fun x : V → ZMod 2 ↦ x ∈ G.toBinaryMatrix.checkedBy
    have hP : P.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0,
      G.toBinaryMatrix.checkedBy.zero_mem⟩⟩
    rw [inf'_subset_of_eq_top (S := Finset.univ) Finset.univ_nonempty hP (Finset.subset_univ P) _
      fun x _ hx ↦ xorsatFG_energy_of_not_mem G s fun hm ↦
        hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hm⟩),
      Finset.inf'_congr hP rfl fun x hx ↦ xorsatFG_energy_of_mem G s (Finset.mem_filter.mp hx).2,
      withTop_coe_inf', xorsatMinEnergy_def]
  exact tree_fg_bethe_eq_minEnergy G hT (xorsatFG G s) (xorsatFG_adj G s) s
    (xorsatMinEnergy G s) hEmin hFG uFG cV cF (betheEnergyFactor G hFG)
    (fun i a hia ↦ ((isMaxSumFixedPoint_iff _ _ _ _).mp hfpFG).1 i a hia)
    hcV hcF hbel fun a i hia ↦ betheEnergyEdge_eq_betheEnergyFactor G hdeg s hfpFG hia

/-- Exactness of the repaired soft-`J` Bethe minimal energy on any finite tree Tanner graph
when `0 ≤ J`. -/
theorem softBetheEnergy_eq_minEnergy_of_isTree [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hT : (tannerBipartiteGraph G).IsTree) {J : ℝ} (hJ : 0 ≤ J)
    (s : V → ℝ) {h : V → F → ℝ} {u : F → V → ℝ} (hfp : IsSoftMSFixedPoint G J s h u) :
    softBetheEnergy G J s h u = softMinEnergy G J s := by
  classical
  by_cases hemV : IsEmpty V
  · have hv0 : ∀ a : F, ¬ (G.vnNeighbors a).Nonempty := fun a ⟨i, _⟩ ↦ hemV.false i
    have he0 : G.edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e _ ↦ hemV.false e.1
    have hsb0 : softBetheEnergy G J s h u = 0 := by
      rw [softBetheEnergy_apply, he0, Finset.sum_empty, sub_zero]
      simp [softBetheEnergyFactor_apply, hv0]
    have hsm0 : softMinEnergy G J s = 0 := by
      have hse : ∀ x : V → ZMod 2, softEnergy G J s x = 0 := fun x ↦ by
        simp [softEnergy_apply, checkProd_apply, xorsatEnergy_apply,
          Finset.eq_empty_of_isEmpty]
      rw [softMinEnergy_apply, Finset.inf'_congr Finset.univ_nonempty rfl fun x _ ↦ hse x,
        Finset.inf'_const]
    rw [hsb0, hsm0]
  · have hneV : Nonempty V := not_isEmpty_iff.mp hemV
    obtain ⟨hFG, uFG, cV, cF, hfpFG, hcV, hcF, hbel⟩ :=
      softXorsatFG_solution G hT.isAcyclic hJ s
    have heq := isSoftMSFixedPoint_unique_of_isAcyclic G hT.isAcyclic J s hfp hfpFG
    rw [softBetheEnergy_congr_on_adj G J s heq.1 heq.2, softBetheEnergy_apply]
    have hEmin : (softXorsatFG G J s).minEnergy = ((softMinEnergy G J s : ℝ) : WithTop ℝ) := by
      rw [ProbabilityTheory.DiscreteFactorGraph.minEnergy_def,
        Finset.inf'_congr Finset.univ_nonempty rfl fun x _ ↦ softXorsatFG_energy G J s x,
        withTop_coe_inf', softMinEnergy_apply]
    exact tree_fg_bethe_eq_minEnergy G hT (softXorsatFG G J s) (softXorsatFG_adj G J s) s
      (softMinEnergy G J s) hEmin hFG uFG cV cF (softBetheEnergyFactor G J hFG)
      (fun i a hia ↦ ((isSoftMSFixedPoint_iff _ _ _ _ _).mp hfpFG).1 i a hia) hcV hcF hbel
      fun a i hia ↦ betheEnergyEdge_eq_softBetheEnergyFactor G hJ s hfpFG hia

private noncomputable def twoVarG : TannerGraph (Fin 2) (Fin 1) := ⟨fun _ _ ↦ True⟩
private noncomputable def twoVarS : Fin 2 → ℝ := ![1, -1]
private noncomputable def twoVarH : Fin 2 → Fin 1 → ℝ := fun i _ ↦ twoVarS i
private noncomputable def twoVarU : Fin 1 → Fin 2 → ℝ := fun _ i ↦ -twoVarS i

private lemma twoVarOneFactor_stats :
    (tannerBipartiteGraph twoVarG).IsTree ∧ (∀ i : Fin 2, twoVarG.checkNeighbors i = {0}) ∧
      twoVarG.vnNeighbors 0 = {0, 1} ∧
      (∃ hne : (twoVarG.vnNeighbors 0).Nonempty,
        ((twoVarG.vnNeighbors 0).inf' hne fun i ↦ |twoVarH i 0|) = 1 ∧
        (∏ i ∈ twoVarG.vnNeighbors 0, twoVarH i 0) = -1) ∧
      (∑ i : Fin 2, betheEnergyVar twoVarG twoVarS twoVarU i = 2) ∧
      (∑ e ∈ twoVarG.edgeFinset, betheEnergyEdge twoVarH twoVarU e.1 e.2 = 4) := by
  classical
  let eqv : Fin 2 ⊕ Fin 1 ≃ Fin 3 :=
    ⟨fun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2,
     fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1,
     fun | .inl 0 | .inl 1 | .inr 0 => rfl, fun | 0 | 1 | 2 => rfl⟩
  let iso : tannerBipartiteGraph twoVarG ≃g SimpleGraph.pathGraph 3 :=
    { toEquiv := eqv
      map_rel_iff' := fun {a b} ↦ by
        rcases a with i | a <;> rcases b with j | b
        · fin_cases i <;> fin_cases j <;> simp [eqv, SimpleGraph.pathGraph_adj]
        · fin_cases i <;> fin_cases b <;> simp [twoVarG, eqv, SimpleGraph.pathGraph_adj]
        · fin_cases a; fin_cases j <;> simp [twoVarG, eqv, SimpleGraph.pathGraph_adj]
        · fin_cases a; fin_cases b; simp [eqv] }
  have hcN : ∀ i : Fin 2, twoVarG.checkNeighbors i = {0} := fun i ↦ by
    ext a; fin_cases a; simp [twoVarG, TannerGraph.mem_checkNeighbors]
  have hvN : twoVarG.vnNeighbors 0 = {0, 1} := by
    ext i; fin_cases i <;> simp [twoVarG, TannerGraph.mem_vnNeighbors]
  have heF : twoVarG.edgeFinset = {(0, 0), (1, 0)} := by
    ext ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp [twoVarG, TannerGraph.mem_edgeFinset]
  have hne : (twoVarG.vnNeighbors 0).Nonempty := ⟨0, by rw [hvN]; simp⟩
  refine ⟨⟨iso.connected_iff.mpr ((SimpleGraph.connected_pathGraph (n := 3)).mpr (by decide)),
      (SimpleGraph.isAcyclic_pathGraph 3).comap iso.toHom iso.injective⟩, hcN, hvN,
    ⟨hne, by rw [Finset.inf'_congr hne hvN fun _ _ ↦ rfl]
             simp [Finset.inf'_insert, twoVarH, twoVarS],
      by rw [hvN, Finset.prod_pair (by decide)]; simp [twoVarH, twoVarS]⟩, ?_, ?_⟩
  · simp [Fin.sum_univ_two, betheEnergyVar_apply, hcN, twoVarU, twoVarS]; norm_num
  · rw [heF, Finset.sum_pair (by decide)]
    simp [betheEnergyEdge_apply, twoVarU, twoVarH, twoVarS]; norm_num

/-- Concrete 2-variable, 1-factor tree witness (`∀ a, 2 ≤ G.checkDegree a`) showing that
`maxSumBelief` equals `(eMinus - ePlus) / 2` and differs from `ePlus - eMinus`. -/
theorem exists_maxSumBelief_ne_minEnergy_sub :
    ∃ (G : TannerGraph (Fin 2) (Fin 1)) (s : Fin 2 → ℝ) (h : Fin 2 → Fin 1 → ℝ)
      (u : Fin 1 → Fin 2 → ℝ) (ePlus eMinus : ℝ),
      (tannerBipartiteGraph G).IsTree ∧ (∀ a : Fin 1, 2 ≤ G.checkDegree a) ∧
      IsMaxSumFixedPoint G s h u ∧
      (∃ x ∈ G.toBinaryMatrix.checkedBy, x 0 = 0 ∧ xorsatEnergy s x = ePlus) ∧
      (∀ x ∈ G.toBinaryMatrix.checkedBy, x 0 = 0 → ePlus ≤ xorsatEnergy s x) ∧
      (∃ x ∈ G.toBinaryMatrix.checkedBy, x 0 = 1 ∧ xorsatEnergy s x = eMinus) ∧
      (∀ x ∈ G.toBinaryMatrix.checkedBy, x 0 = 1 → eMinus ≤ xorsatEnergy s x) ∧
      maxSumBelief G s u 0 = (eMinus - ePlus) / 2 ∧
      maxSumBelief G s u 0 ≠ ePlus - eMinus := by
  classical
  obtain ⟨hT, hcN, hvN, -, -, -⟩ := twoVarOneFactor_stats
  let s : Fin 2 → ℝ := fun _ ↦ 1
  let h : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let u : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hdeg : ∀ a : Fin 1, 2 ≤ twoVarG.checkDegree a := fun a ↦ by
    obtain rfl := Subsingleton.elim a 0
    rw [TannerGraph.checkDegree_def, hvN]; decide
  have hfp : IsMaxSumFixedPoint twoVarG s h u :=
    (isMaxSumFixedPoint_iff _ _ _ _).mpr <| by
    refine ⟨fun i a _ ↦ ?_, fun a i _ _ ↦ ?_⟩
    · fin_cases a; rw [hcN i]; simp [h, s]
    · fin_cases a; fin_cases i
      · have he : (twoVarG.vnNeighbors 0).erase 0 = {1} := by rw [hvN]; decide
        simp [he, u, h]
      · have he : (twoVarG.vnNeighbors 0).erase 1 = {0} := by rw [hvN]; decide
        simp [he, u, h]
  have hchk : ∀ x : Fin 2 → ZMod 2, x ∈ twoVarG.toBinaryMatrix.checkedBy → x 1 = x 0 :=
    fun x hx ↦ by
      have h0 := (twoVarG.mem_checkedBy_toBinaryMatrix_iff x).mp hx 0
      rw [hvN, Finset.sum_pair (by decide)] at h0
      revert h0; generalize x 0 = a; generalize x 1 = b; revert a b; decide
  have h1mem : (fun _ : Fin 2 ↦ (1 : ZMod 2)) ∈ twoVarG.toBinaryMatrix.checkedBy :=
    (twoVarG.mem_checkedBy_toBinaryMatrix_iff _).mpr fun a ↦ by
      obtain rfl := Subsingleton.elim a 0
      rw [hvN, Finset.sum_pair (by decide)]; decide
  refine ⟨twoVarG, s, h, u, -2, 2, hT, hdeg, hfp,
    ⟨0, twoVarG.toBinaryMatrix.checkedBy.zero_mem, rfl, by simp [xorsatEnergy_apply, s]⟩,
    fun x hx hx0 ↦ by
      have hx1 : x 1 = 0 := by rw [hchk x hx, hx0]
      simp [xorsatEnergy_apply, Fin.sum_univ_two, s, hx0, hx1]; norm_num,
    ⟨fun _ ↦ 1, h1mem, rfl, by simp [xorsatEnergy_apply, s]⟩,
    fun x hx hx0 ↦ by
      have hx1 : x 1 = 1 := by rw [hchk x hx, hx0]
      simp [xorsatEnergy_apply, Fin.sum_univ_two, s, hx0, hx1]; norm_num,
    by simp [maxSumBelief_apply, hcN, s, u]; norm_num,
    by simp [maxSumBelief_apply, hcN, s, u]; norm_num⟩

/-- Concrete 2-variable, 1-factor tree witness showing that literal sign variants of the hard
Bethe energy (`+ ∑ E_{ia}` or `Θ(∏ h_{i→a})`) fail to match `xorsatMinEnergy`, whereas
`betheEnergy` agrees with `xorsatMinEnergy`. -/
theorem exists_literalBetheEnergy_ne_minEnergy :
    ∃ (G : TannerGraph (Fin 2) (Fin 1)) (s : Fin 2 → ℝ) (h : Fin 2 → Fin 1 → ℝ)
      (u : Fin 1 → Fin 2 → ℝ),
      (tannerBipartiteGraph G).IsTree ∧ IsMaxSumFixedPoint G s h u ∧
      betheEnergy G s h u = xorsatMinEnergy G s ∧
      (∑ a : Fin 1, (if hne : (G.vnNeighbors a).Nonempty then
          2 * ((G.vnNeighbors a).inf' hne fun i ↦ |h i a|) *
            heaviside (∏ i ∈ G.vnNeighbors a, h i a) else 0) +
        ∑ i : Fin 2, betheEnergyVar G s u i +
        ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2) ≠ xorsatMinEnergy G s ∧
      (∑ a : Fin 1, betheEnergyFactor G h a + ∑ i : Fin 2, betheEnergyVar G s u i +
        ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2) ≠ xorsatMinEnergy G s ∧
      (∑ a : Fin 1, (if hne : (G.vnNeighbors a).Nonempty then
          2 * ((G.vnNeighbors a).inf' hne fun i ↦ |h i a|) *
            heaviside (∏ i ∈ G.vnNeighbors a, h i a) else 0) +
        ∑ i : Fin 2, betheEnergyVar G s u i -
        ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2) ≠ xorsatMinEnergy G s := by
  classical
  obtain ⟨hT, hcN, hvN, ⟨hne, hinf, hp⟩, hvar, hedge⟩ := twoVarOneFactor_stats
  have hfp : IsMaxSumFixedPoint twoVarG twoVarS twoVarH twoVarU :=
    (isMaxSumFixedPoint_iff _ _ _ _).mpr <| by
    refine ⟨fun i a _ ↦ ?_, fun a i _ _ ↦ ?_⟩
    · fin_cases a; rw [hcN i]; simp [twoVarH]
    · fin_cases a; fin_cases i
      · have he : (twoVarG.vnNeighbors 0).erase 0 = {1} := by rw [hvN]; decide
        simp [he, twoVarU, twoVarH, twoVarS, Real.sign_of_neg]
      · have he : (twoVarG.vnNeighbors 0).erase 1 = {0} := by rw [hvN]; decide
        simp [he, twoVarU, twoVarH, twoVarS, Real.sign_of_pos]
  have hmin0 : xorsatMinEnergy twoVarG twoVarS = 0 := by
    rw [xorsatMinEnergy_def]
    refine le_antisymm (le_trans (Finset.inf'_le _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ 0, twoVarG.toBinaryMatrix.checkedBy.zero_mem⟩))
      (by simp [xorsatEnergy_apply, twoVarS])) (Finset.le_inf' _ _ fun x hx ↦ ?_)
    have hsum := (twoVarG.mem_checkedBy_toBinaryMatrix_iff x).mp (Finset.mem_filter.mp hx).2 0
    rw [hvN, Finset.sum_pair (by decide)] at hsum
    rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1 <;>
      simp_all [xorsatEnergy_apply, twoVarS]
  have hph : (if hne : (twoVarG.vnNeighbors 0).Nonempty then 2 * ((twoVarG.vnNeighbors 0).inf' hne
      fun i ↦ |twoVarH i 0|) * heaviside (∏ i ∈ twoVarG.vnNeighbors 0, twoVarH i 0) else 0) =
      0 := by
    split_ifs; simp [hp, heaviside_apply]
  have hnh : betheEnergyFactor twoVarG twoVarH 0 = 2 := by
    rw [betheEnergyFactor_apply]; split_ifs; rw [hinf, hp, heaviside_apply]; norm_num
  refine ⟨twoVarG, twoVarS, twoVarH, twoVarU, hT, hfp, ?_, ?_, ?_, ?_⟩ <;>
    simp only [betheEnergy_apply, Fin.sum_univ_one, hvar, hedge, hmin0]
  · rw [hnh]; norm_num
  · rw [hph]; norm_num
  · rw [hnh]; norm_num
  · rw [hph]; norm_num

/-- Concrete 2-variable, 1-factor tree witness showing that literal sign variants of the soft-`J`
Bethe energy (`+ ∑ E_{ia}` or `Θ(∏ h_{i→a})`) fail to match `softMinEnergy`, whereas
`softBetheEnergy` agrees with `softMinEnergy`. -/
theorem exists_literalSoftBetheEnergy_ne_minEnergy :
    ∃ (G : TannerGraph (Fin 2) (Fin 1)) (s : Fin 2 → ℝ) (h : Fin 2 → Fin 1 → ℝ)
      (u : Fin 1 → Fin 2 → ℝ),
      (tannerBipartiteGraph G).IsTree ∧ IsSoftMSFixedPoint G 1 s h u ∧
      softBetheEnergy G 1 s h u = softMinEnergy G 1 s ∧
      (∑ a : Fin 1, (if hne : (G.vnNeighbors a).Nonempty then
          2 * min 1 ((G.vnNeighbors a).inf' hne fun i ↦ |h i a|) *
            heaviside (∏ i ∈ G.vnNeighbors a, h i a) else 0) +
        ∑ i : Fin 2, betheEnergyVar G s u i +
        ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2) ≠ softMinEnergy G 1 s ∧
      (∑ a : Fin 1, softBetheEnergyFactor G 1 h a + ∑ i : Fin 2, betheEnergyVar G s u i +
        ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2) ≠ softMinEnergy G 1 s ∧
      (∑ a : Fin 1, (if hne : (G.vnNeighbors a).Nonempty then
          2 * min 1 ((G.vnNeighbors a).inf' hne fun i ↦ |h i a|) *
            heaviside (∏ i ∈ G.vnNeighbors a, h i a) else 0) +
        ∑ i : Fin 2, betheEnergyVar G s u i -
        ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2) ≠ softMinEnergy G 1 s := by
  obtain ⟨hT, hcN, hvN, ⟨hne, hinf, hp⟩, hvar, hedge⟩ := twoVarOneFactor_stats
  have hfp : IsSoftMSFixedPoint twoVarG 1 twoVarS twoVarH twoVarU :=
    (isSoftMSFixedPoint_iff _ _ _ _ _).mpr <| by
    refine ⟨fun i a _ ↦ ?_, fun a i _ ↦ ?_⟩
    · fin_cases a; rw [hcN i]; simp [twoVarH]
    · fin_cases a; fin_cases i
      · have he : (twoVarG.vnNeighbors 0).erase 0 = {1} := by rw [hvN]; decide
        simp [he, twoVarU, twoVarH, twoVarS, Real.sign_of_neg]
      · have he : (twoVarG.vnNeighbors 0).erase 1 = {0} := by rw [hvN]; decide
        simp [he, twoVarU, twoVarH, twoVarS, Real.sign_of_pos]
  have hmin0 : softMinEnergy twoVarG 1 twoVarS = 0 := by
    rw [softMinEnergy_apply]; refine le_antisymm (le_trans (Finset.inf'_le _ (Finset.mem_univ 0))
      (by simp [softEnergy_apply, checkProd_apply, xorsatEnergy_apply, twoVarS]))
      (Finset.le_inf' _ _ fun x _ ↦ ?_)
    simp only [softEnergy_apply, checkProd_apply, xorsatEnergy_apply, Fin.sum_univ_one,
      Fin.sum_univ_two, hvN, Finset.prod_pair (show (0 : Fin 2) ≠ 1 by decide)]
    rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1 <;>
      simp [twoVarS, h0, h1]
  have hph : (if hne : (twoVarG.vnNeighbors 0).Nonempty then 2 * min 1
      ((twoVarG.vnNeighbors 0).inf' hne fun i ↦ |twoVarH i 0|) *
        heaviside (∏ i ∈ twoVarG.vnNeighbors 0, twoVarH i 0) else 0) = 0 := by
    split_ifs; simp [hp, heaviside_apply]
  have hnh : softBetheEnergyFactor twoVarG 1 twoVarH 0 = 2 := by
    rw [softBetheEnergyFactor_apply]; split_ifs; rw [hinf, hp, heaviside_apply]; norm_num
  refine ⟨twoVarG, twoVarS, twoVarH, twoVarU, hT, hfp, ?_, ?_, ?_, ?_⟩ <;>
    simp only [softBetheEnergy_apply, Fin.sum_univ_one, hvar, hedge, hmin0]
  · rw [hnh]; norm_num
  · rw [hph]; norm_num
  · rw [hnh]; norm_num
  · rw [hph]; norm_num


end BetheEnergyExactness

end Papers.arxiv_2207_00504
