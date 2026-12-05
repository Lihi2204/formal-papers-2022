module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Masanet, Pascal Moyal, "Perfect
   sampling of stochastic matching models with reneging", arXiv:2202.09341 (v2),
   https://arxiv.org/abs/2202.09341, DOI: https://doi.org/10.1017/apr.2023.62. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09341.FiniteUnichain
public import Papers.arxiv_2202_09341.ControlCFTP
public import Papers.arxiv_2202_09341.DeterministicWords

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Algorithm 3, Proposition 4, and Efficiency Bounds (Proposition 5, Corollary 2)

Formalizes Section 4.3.3 (`subsubsec:secondalgo`) and Section 4.3.4 (`subsubsec:effi`) of
Masanet and Moyal (`arXiv:2202.09341v2`) under standard Lean axioms:

* Last-`2p` window SRS `tildeY` (`defi:Ytilde`), `tildeG`, and `IsCompatibleOnlyPolicy` control.
* Algorithm 3 (`algo3`, horizons `-p * 2 ^ r`), a.e. agreement with Algorithm 1, and Prop. 4.
* Tail bound `P(I > n) ≤ (1 - q) ^ (2 ^ (n - 1))`, repaired Proposition 5 (`4p / q`),
  repaired uniform Corollary 2 wait-time bound, exact Corollary 2 iteration bound
  (`E[I] ≤ 1 - log q / log 2`), and counterexamples (`not_prop_saul`,
  `not_cor_borneNunif_waitTime`).

## Source correspondence and formalization notes

* `Perfect_Sample_Matching_R2_2.tex`:  (L947-973),  & Prop. 4
  (L993-1041),  (L1051-1059),  (L1110-1115).
* Prop. 4 needs `IsCompatibleOnlyPolicy` (`not_isControlledBy_p4CounterPolicy`). Literal Prop. 5
  and Corollary 2 (`2p / q`) fail (`not_prop_saul`, `not_cor_borneNunif_waitTime`);
  repaired bounds (`4p / q`) and `cor_borneNunif_iter` hold.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2202_09341

section TildeY

variable {V : Type*}

/-- State space `\tilde{\mathbb{Y}} = {∅} ∪ ⋃_{j=1}^{2p} V^j` of arrival words of length at most
`2 * p` (`defi:Ytilde`, L947-951). -/
@[expose] def tildeY (V : Type*) (p : ℕ) := { w : List V // w.length ≤ 2 * p }

/-- Canonical constructor for `tildeY V p` preserving syntactic type. -/
@[expose] def tildeY.mk {V : Type*} {p : ℕ} (w : List V) (hw : w.length ≤ 2 * p) : tildeY V p :=
  ⟨w, hw⟩

/-- Underlying list of `tildeY.mk`. -/
@[simp] theorem tildeY.mk_val {V : Type*} {p : ℕ} (w : List V) (hw : w.length ≤ 2 * p) :
    (tildeY.mk w hw).1 = w := by rfl

/-- Discrete measurable space on `tildeY V p`. -/
scoped instance instMeasurableSpaceTildeY (V : Type*) (p : ℕ) : MeasurableSpace (tildeY V p) := ⊤

/-- `tildeY V p` carries the discrete σ-algebra. -/
scoped instance instDiscreteMeasurableSpaceTildeY (V : Type*) (p : ℕ) :
    DiscreteMeasurableSpace (tildeY V p) := ⟨fun _ ↦ trivial⟩

/-- Decidable equality on `tildeY V p` inherited from `V`. -/
scoped instance instDecidableEqTildeY [DecidableEq V] (p : ℕ) : DecidableEq (tildeY V p) :=
  Subtype.instDecidableEq

/-- Finiteness of `tildeY V p` whenever `V` is finite. -/
noncomputable scoped instance instFintypeTildeY [Fintype V] (p : ℕ) : Fintype (tildeY V p) := by
  classical
  refine Fintype.ofInjective (fun (w : tildeY V p) (i : Fin (2 * p)) ↦ w.1[i.1]?) fun w₁ w₂ h ↦ ?_
  have hq : ∀ i < 2 * p, w₁.1[i]? = w₂.1[i]? := fun i hi ↦ congr_fun h ⟨i, hi⟩
  have hlen : w₁.1.length = w₂.1.length := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hq w₁.1.length (hlt.trans_le w₂.2); simp [hlt] at h1
    · have h1 := hq w₂.1.length (hgt.trans_le w₁.2); simp [hgt] at h1
  exact Subtype.ext (List.ext_getElem hlen fun i hi₁ hi₂ ↦ by
    simpa [hi₁, hi₂] using hq i (hi₁.trans_le w₁.2))

/-- Empty initial state `∅` of `\tilde{\mathbb{Y}}`. -/
@[expose] def tildeYEmpty (V : Type*) (p : ℕ) : tildeY V p := ⟨[], Nat.zero_le _⟩

/-- One-step transition `\tilde g(w, v)` of the last-`2p` arrival window SRS (`defi:Ytilde`,
L955-959). -/
@[expose] def tildeG (V : Type*) (p : ℕ) (w : tildeY V p) (v : V) : tildeY V p :=
  if h : w.1.length < 2 * p then ⟨w.1 ++ [v], by simp; omega⟩
  else if hp : 0 < p then ⟨w.1.drop 1 ++ [v], by have := w.2; simp; omega⟩
  else ⟨[], by simp⟩

/-- Underlying list of `tildeG` when `w.1.length < 2 * p`. -/
theorem tildeG_val_of_lt {p : ℕ} {w : tildeY V p} (h : w.1.length < 2 * p) (v : V) :
    (tildeG V p w v).1 = w.1 ++ [v] := by simp [tildeG, h]

/-- Underlying list of `tildeG` when `w.1.length = 2 * p` and `0 < p`. -/
theorem tildeG_val_of_eq {p : ℕ} (hp : 0 < p) {w : tildeY V p} (h : w.1.length = 2 * p)
    (v : V) : (tildeG V p w v).1 = w.1.drop 1 ++ [v] := by simp [tildeG, h, hp]

/-- Window history formula for `tildeG` started from `tildeYEmpty`: after `n` steps from time `k`,
the state holds the last `min n (2 * p)` arrivals. -/
theorem srsStepN_tildeG_val (p : ℕ) (v : ℤ → V) (k : ℤ) (n : ℕ) :
    (srsStepN (tildeG V p) v k n (tildeYEmpty V p)).1 =
      List.ofFn fun i : Fin (min n (2 * p)) ↦ v (k + ((n - min n (2 * p) + i.1 : ℕ) : ℤ)) := by
  induction n with
  | zero => rw [srsStepN_zero]; rfl
  | succ n ih =>
    rw [srsStepN_succ]
    by_cases hlt : n < 2 * p
    · rw [tildeG_val_of_lt (by rw [ih, List.length_ofFn, min_eq_left hlt.le]; exact hlt), ih]
      refine List.ext_getElem (by simp; omega) fun i hi₁ _ ↦ ?_
      rw [List.getElem_ofFn]; dsimp only
      rw [min_eq_left (Nat.succ_le_of_lt hlt), Nat.sub_self, zero_add]
      by_cases hi : i < n
      · rw [List.getElem_append_left (by simp [min_eq_left hlt.le, hi]), List.getElem_ofFn]
        simp [min_eq_left hlt.le]
      · obtain rfl : i = n := by simp [min_eq_left hlt.le] at hi₁; omega
        rw [List.getElem_append_right (by simp [min_eq_left hlt.le])]; simp [min_eq_left hlt.le]
    · by_cases hp : 0 < p
      · have hge : 2 * p ≤ n := Nat.le_of_not_lt hlt
        have hge1 : 2 * p ≤ n + 1 := hge.trans (Nat.le_succ n)
        rw [tildeG_val_of_eq hp (by rw [ih, List.length_ofFn, min_eq_right hge]), ih]
        refine List.ext_getElem (by simp [min_eq_right hge, min_eq_right hge1]; omega)
          fun i hi₁ _ ↦ ?_
        rw [List.getElem_ofFn]; dsimp only; rw [min_eq_right hge1]
        have hdrop : ((List.ofFn fun j : Fin (min n (2 * p)) ↦ v (k + ((n - min n (2 * p) +
            j.1 : ℕ) : ℤ))).drop 1).length = 2 * p - 1 := by simp [min_eq_right hge]
        by_cases hi : i + 1 < 2 * p
        · rw [List.getElem_append_left (by rw [hdrop]; omega), List.getElem_drop,
            List.getElem_ofFn]; dsimp only; rw [min_eq_right hge]; congr 2; omega
        · obtain rfl : i = 2 * p - 1 := by simp at hi₁; omega
          rw [List.getElem_append_right (by rw [hdrop])]
          simp only [hdrop, Nat.sub_self, List.getElem_singleton]; congr 2; omega
      · obtain rfl : p = 0 := by omega
        simp [tildeG]

/-- For `2 * p ≤ n`, `srsStepN (tildeG V p) v k n (tildeYEmpty V p)` holds the last `2 * p`
arrivals (`defi:Ytilde`, L972). -/
theorem srsStepN_tildeG_val_of_le {p : ℕ} (v : ℤ → V) (k : ℤ) {n : ℕ} (hn : 2 * p ≤ n) :
    (srsStepN (tildeG V p) v k n (tildeYEmpty V p)).1 =
      List.ofFn fun i : Fin (2 * p) ↦ v (k + ((n - 2 * p + i.1 : ℕ) : ℤ)) := by
  rw [srsStepN_tildeG_val]
  refine List.ext_getElem (by simp [min_eq_right hn]) fun i _ _ ↦ ?_
  rw [List.getElem_ofFn, List.getElem_ofFn]; dsimp only; rw [min_eq_right hn]

/-- Length of `srsStepN (tildeG V p) v k n (tildeYEmpty V p)` is `min n (2 * p)`. -/
theorem srsStepN_tildeG_length (p : ℕ) (v : ℤ → V) (k : ℤ) (n : ℕ) :
    (srsStepN (tildeG V p) v k n (tildeYEmpty V p)).1.length = min n (2 * p) := by
  rw [srsStepN_tildeG_val, List.length_ofFn]

/-- Forward `m`-step evaluation of `wordStep Φ` equals `wordEval Φ` on the arrival word of length
`m`. -/
theorem srsStepN_wordStep_eq_wordEval {p : ℕ}
    (Φ : (Fin p → Option V) → V → Option (Fin p)) (v : ℤ → V) (k : ℤ) (m : ℕ)
    (x : Fin p → Option V) :
    srsStepN (wordStep Φ) v k m x = wordEval Φ x (List.ofFn fun i : Fin m ↦ v (k + i.1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hofFn : (List.ofFn fun i : Fin (m + 1) ↦ v (k + i.1)) =
        (List.ofFn fun i : Fin m ↦ v (k + i.1)) ++ [v (k + m)] :=
      List.ext_getElem (by simp) fun i hi₁ _ ↦ by
        rw [List.getElem_ofFn]; dsimp only
        by_cases hi : i < m
        · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
        · obtain rfl : i = m := by simp at hi₁; omega
          rw [List.getElem_append_right (by simp)]; simp
    rw [srsStepN_succ, ih, hofFn, wordEval_append, wordEval_cons, wordEval_nil]

end TildeY

section ControlAndAlgo3

variable {V : Type*}

/-- Every constant word `List.replicate (2 * p) v₀` is strongly synchronizing for any simple graph
`G` (since `G` is loopless). -/
theorem isStronglySynchronizing_replicate (G : SimpleGraph V) (p : ℕ) (v₀ : V) :
    IsStronglySynchronizing G p (List.replicate (2 * p) v₀) :=
  (isStronglySynchronizing_iff G p _).mpr ⟨List.length_replicate, fun _ _ _ _ ↦ by
    simp only [List.getElem_replicate]; exact G.loopless.irrefl v₀⟩

/-- Under `IsCompatibleOnlyPolicy G p Φ`, the last-`2p` arrival window SRS `tildeG V p` controls
`wordStep Φ` over any family `b : Fin q → tildeY V p` of strongly synchronizing words. -/
theorem isControlledBy_wordStep_tildeG {G : SimpleGraph V} {p : ℕ}
    {Φ : (Fin p → Option V) → V → Option (Fin p)}
    (hcompat : IsCompatibleOnlyPolicy G p Φ) {q : ℕ} (b : Fin q → tildeY V p)
    (hb : ∀ i : Fin q, IsStronglySynchronizing G p (b i).1) :
    IsControlledBy (wordStep Φ) (tildeG V p)
      (fun i ↦ wordEval Φ (emptyBuffer V p) ((b i).1.drop p)) b (tildeYEmpty V p) := by
  rw [isControlledBy_iff]; intro v; rw [isControlledByAt_iff]; intro i k n hhit _
  have hbi := (isStronglySynchronizing_iff G p (b i).1).mp (hb i)
  have hn : 2 * p ≤ n :=
    ((by rw [← srsStepN_tildeG_length p v k n, hhit, hbi.1] : min n (2 * p) = 2 * p) ▸
      min_le_left n (2 * p))
  have hword : (b i).1 =
      List.ofFn fun j : Fin (2 * p) ↦ v (k + ((n - 2 * p + j.1 : ℕ) : ℤ)) := by
    rw [← hhit, srsStepN_tildeG_val_of_le v k hn]
  conv_lhs => rw [(Nat.sub_add_cancel hn).symm, srsStepN_add, srsStepN_wordStep_eq_wordEval]
  rw [show (List.ofFn fun j : Fin (2 * p) ↦ v (k + ((n - 2 * p : ℕ) : ℤ) + (j.1 : ℤ))) = (b i).1
    from by rw [hword]; congr 1; funext j; push_cast; ring_nf]
  exact wordEval_eq_emptyBuffer_of_isStronglySynchronizing hcompat (hb i) _

/-- Without `IsCompatibleOnlyPolicy`, `tildeG` fails to control `wordStep p4CounterPolicy` at the
strongly synchronizing word `p4CounterWord` (`not_thm_sufficient_general_admissible`). -/
theorem not_isControlledBy_p4CounterPolicy :
    ∀ a : Fin 1 → (Fin 3 → Option (Fin 4)),
      ¬ IsControlledBy (wordStep p4CounterPolicy) (tildeG (Fin 4) 3) a
          (fun _ ↦ tildeY.mk p4CounterWord (by decide)) (tildeYEmpty (Fin 4) 3) := by
  intro a hctrl
  obtain ⟨_, _, x₁, x₂, _, _, hne, _⟩ := not_thm_sufficient_general_admissible
  have hlen6 : p4CounterWord.length = 6 := by decide
  let v : ℤ → Fin 4 := fun z ↦
    if h : 0 ≤ z ∧ z < 6 then p4CounterWord[z.toNat]'(by omega) else 0
  have hlist : (List.ofFn fun i : Fin 6 ↦ v (0 + (i.1 : ℤ))) = p4CounterWord :=
    List.ext_getElem (by simp [hlen6]) fun i _ _ ↦ by
      simp only [List.getElem_ofFn, v]; simp [(by omega : (0 : ℤ) ≤ i), (by omega : (i : ℤ) < 6)]
  have hhit : srsStepN (tildeG (Fin 4) 3) v 0 6 (tildeYEmpty (Fin 4) 3) =
      tildeY.mk p4CounterWord (by decide) := by
    apply Subtype.ext; rw [srsStepN_tildeG_val_of_le v 0 (by omega), tildeY.mk_val]
    simpa [Nat.sub_self, zero_add] using hlist
  have hctrl0 := (isControlledByAt_iff _ _ _ _ _ _).mp ((isControlledBy_iff _ _ _ _ _).mp hctrl v)
  have hx1 := hctrl0 0 0 6 hhit x₁; have hx2 := hctrl0 0 0 6 hhit x₂
  rw [srsStepN_wordStep_eq_wordEval, hlist] at hx1 hx2; exact hne (hx1.trans hx2.symm)

/-- Finset of all strongly synchronizing words of length `2 * p` in `tildeY V p`. -/
noncomputable def strongSynchroWords [Fintype V] (G : SimpleGraph V) (p : ℕ) :
    Finset (tildeY V p) := by
  classical exact Finset.univ.filter fun w : tildeY V p ↦ IsStronglySynchronizing G p w.1

/-- Membership characterization for `strongSynchroWords`. -/
@[simp] theorem mem_strongSynchroWords [Fintype V] (G : SimpleGraph V) (p : ℕ) (w : tildeY V p) :
    w ∈ strongSynchroWords G p ↔ IsStronglySynchronizing G p w.1 := by
  classical simp [strongSynchroWords]

/-- Number `N(G, p)` of strongly synchronizing words of length `2 * p` for `(G, p)`. -/
noncomputable def strongSynchroCount [Fintype V] (G : SimpleGraph V) (p : ℕ) : ℕ :=
  (strongSynchroWords G p).card

/-- Definitional unfolding of `strongSynchroCount`. -/
theorem strongSynchroCount_def [Fintype V] (G : SimpleGraph V) (p : ℕ) :
    strongSynchroCount G p = (strongSynchroWords G p).card := by rfl

/-- `strongSynchroCount G p > 0` whenever `V` is finite and nonempty. -/
theorem strongSynchroCount_pos [Fintype V] [Nonempty V] (G : SimpleGraph V) (p : ℕ) :
    0 < strongSynchroCount G p := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let w₀ : tildeY V p := tildeY.mk (List.replicate (2 * p) v₀) (by simp)
  exact Finset.card_pos.mpr ⟨w₀, (mem_strongSynchroWords G p w₀).mpr
    (isStronglySynchronizing_replicate G p v₀)⟩

/-- `NeZero (strongSynchroCount G p)` for nonempty finite `V`. -/
scoped instance instNeZeroStrongSynchroCount [Fintype V] [Nonempty V] (G : SimpleGraph V) (p : ℕ) :
    NeZero (strongSynchroCount G p) := ⟨(strongSynchroCount_pos G p).ne'⟩

/-- Canonical enumeration `b : Fin N(G, p) → tildeY V p` of all strongly synchronizing words. -/
noncomputable def strongSynchroEnum [Fintype V] (G : SimpleGraph V) (p : ℕ) :
    Fin (strongSynchroCount G p) → tildeY V p :=
  fun i ↦ ((strongSynchroWords G p).equivFin.symm i).1

/-- Every word enumerated by `strongSynchroEnum` is strongly synchronizing. -/
theorem isStronglySynchronizing_strongSynchroEnum [Fintype V] (G : SimpleGraph V) (p : ℕ)
    (i : Fin (strongSynchroCount G p)) :
    IsStronglySynchronizing G p (strongSynchroEnum G p i).1 :=
  (mem_strongSynchroWords G p _).mp ((strongSynchroWords G p).equivFin.symm i).2

/-- Every strongly synchronizing word appears in the range of `strongSynchroEnum`. -/
theorem exists_strongSynchroEnum_eq [Fintype V] (G : SimpleGraph V) (p : ℕ) {w : tildeY V p}
    (hw : IsStronglySynchronizing G p w.1) :
    ∃ i : Fin (strongSynchroCount G p), strongSynchroEnum G p i = w :=
  ⟨(strongSynchroWords G p).equivFin ⟨w, (mem_strongSynchroWords G p w).mpr hw⟩,
    by simp [strongSynchroEnum]⟩

/-- Target buffer states `a_i = W^Φ(0_p, b_i.drop p)` paired with `strongSynchroEnum G p`. -/
noncomputable def strongSynchroTarget [Fintype V] (G : SimpleGraph V) (p : ℕ)
    (Φ : (Fin p → Option V) → V → Option (Fin p)) :
    Fin (strongSynchroCount G p) → (Fin p → Option V) :=
  fun i ↦ wordEval Φ (emptyBuffer V p) ((strongSynchroEnum G p i).1.drop p)

/-- Predicate asserting that Algorithm 3 detects a target `b i` by time `0` at outer-loop index
`k : ℕ`, corresponding to starting horizon `T_up = -p * 2 ^ (k + 1)` (`algo3`, L996-1023). -/
def Algo3HitsAt {Y : Type*} (p : ℕ) (g : Y → V → Y) {q : ℕ} (b : Fin q → Y) (y : Y)
    (v : ℤ → V) (k : ℕ) : Prop :=
  ∃ n ≤ p * 2 ^ (k + 1), ∃ i : Fin q, srsStepN g v (-(p * 2 ^ (k + 1) : ℤ)) n y = b i

/-- Equivalence characterization for `Algo3HitsAt`. -/
@[simp] theorem algo3HitsAt_iff {Y : Type*} (p : ℕ) (g : Y → V → Y) {q : ℕ} (b : Fin q → Y)
    (y : Y) (v : ℤ → V) (k : ℕ) :
    Algo3HitsAt p g b y v k ↔
      ∃ n ≤ p * 2 ^ (k + 1), ∃ i : Fin q, srsStepN g v (-(p * 2 ^ (k + 1) : ℤ)) n y = b i := by
  rfl

/-- Termination predicate of Algorithm 3 (`algo3`). -/
def Algo3Terminates {Y : Type*} (p : ℕ) (g : Y → V → Y) {q : ℕ} (b : Fin q → Y) (y : Y)
    (v : ℤ → V) : Prop :=
  ∃ k : ℕ, Algo3HitsAt p g b y v k

/-- Equivalence characterization for `Algo3Terminates`. -/
@[simp] theorem algo3Terminates_iff {Y : Type*} (p : ℕ) (g : Y → V → Y) {q : ℕ} (b : Fin q → Y)
    (y : Y) (v : ℤ → V) :
    Algo3Terminates p g b y v ↔ ∃ k : ℕ, Algo3HitsAt p g b y v k := by rfl

/-- Number of iterations `I ≥ 1` performed by Algorithm 3 before detecting coalescence (totalized
to `1` on the null non-terminating event). -/
noncomputable def algo3StopIter {Y : Type*} (p : ℕ) (g : Y → V → Y) {q : ℕ} (b : Fin q → Y)
    (y : Y) (v : ℤ → V) : ℕ := by
  classical
  exact if h : Algo3Terminates p g b y v then Nat.find h + 1 else 1

/-- Algorithm 3 always performs at least `1` iteration (`1 ≤ I`). -/
theorem one_le_algo3StopIter {Y : Type*} (p : ℕ) (g : Y → V → Y) {q : ℕ} (b : Fin q → Y)
    (y : Y) (v : ℤ → V) : 1 ≤ algo3StopIter p g b y v := by
  classical
  unfold algo3StopIter; split_ifs <;> omega

/-- When `Algo3Terminates`, Algorithm 3 hits at index `algo3StopIter - 1`. -/
theorem algo3HitsAt_stopIter_sub_one {Y : Type*} {p : ℕ} {g : Y → V → Y} {q : ℕ} {b : Fin q → Y}
    {y : Y} {v : ℤ → V} (ht : Algo3Terminates p g b y v) :
    Algo3HitsAt p g b y v (algo3StopIter p g b y v - 1) := by
  classical
  unfold algo3StopIter; split_ifs; exact Nat.find_spec ht

/-- If `n ≥ 1` and `n < algo3StopIter`, then Algorithm 3 did not hit at index `n - 1`. -/
theorem not_algo3HitsAt_of_lt_stopIter {Y : Type*} {p : ℕ} {g : Y → V → Y} {q : ℕ}
    {b : Fin q → Y} {y : Y} {v : ℤ → V} {n : ℕ} (hn : 1 ≤ n)
    (hlt : n < algo3StopIter p g b y v) : ¬ Algo3HitsAt p g b y v (n - 1) := by
  classical
  unfold algo3StopIter at hlt; split_ifs at hlt with ht
  · exact Nat.find_min ht (by omega)
  · omega

/-- If `Algo3Terminates` and `Algo3HitsAt` fails for all `k < n`, then `n < algo3StopIter`. -/
theorem lt_algo3StopIter_of_not_hitsAt {Y : Type*} {p : ℕ} {g : Y → V → Y} {q : ℕ}
    {b : Fin q → Y} {y : Y} {v : ℤ → V} (ht : Algo3Terminates p g b y v) {n : ℕ}
    (hfail : ∀ k < n, ¬ Algo3HitsAt p g b y v k) : n < algo3StopIter p g b y v := by
  classical
  unfold algo3StopIter; split_ifs; by_contra hle; push Not at hle
  exact hfail (Nat.find ht) (by omega) (Nat.find_spec ht)

/-- Starting time `T = -p * 2 ^ I` of Algorithm 3 (`prop:saul`, L1053). -/
noncomputable def algo3StartTime {Y : Type*} (p : ℕ) (g : Y → V → Y) {q : ℕ} (b : Fin q → Y)
    (y : Y) (v : ℤ → V) : ℤ := -(p : ℤ) * (2 : ℤ) ^ algo3StopIter p g b y v

/-- Definitional unfolding of `algo3StartTime`. -/
theorem algo3StartTime_def {Y : Type*} (p : ℕ) (g : Y → V → Y) {q : ℕ} (b : Fin q → Y) (y : Y)
    (v : ℤ → V) :
    algo3StartTime p g b y v = -(p : ℤ) * (2 : ℤ) ^ algo3StopIter p g b y v := by rfl

/-- Canonical deterministic output of Algorithm 3 (`algo3`) on trajectory `v`. -/
noncomputable def algo3Output {X Y : Type*} (p : ℕ) (f : X → V → X) (g : Y → V → Y) {q : ℕ}
    (a : Fin q → X) (b : Fin q → Y) (y : Y) (x₀ : X) (v : ℤ → V) : X := by
  classical
  exact if h : Algo3Terminates p g b y v then
    let k := Nat.find h; let hk : Algo3HitsAt p g b y v k := Nat.find_spec h; let n := Nat.find hk
    let hn : ∃ i : ℕ, ∃ hi : i < q, srsStepN g v (-(p * 2 ^ (k + 1) : ℤ)) n y = b ⟨i, hi⟩ :=
      let ⟨_, i, hi⟩ := Nat.find_spec hk; ⟨i.1, i.2, hi⟩
    srsStepN f v (-(p * 2 ^ (k + 1) : ℤ) + n) (p * 2 ^ (k + 1) - n)
      (a ⟨Nat.find hn, (Nat.find_spec hn).1⟩)
  else x₀

/-- Backwards coalescence identity for Algorithm 3: for every horizon `M ≥ p * 2 ^ I` and initial
state `x`, running `f` from `-M` to `0` yields `algo3Output`. -/
theorem srsStepN_eq_algo3Output_of_ge {X Y : Type*} {p : ℕ} {f : X → V → X} {g : Y → V → Y}
    {q : ℕ} {a : Fin q → X} {b : Fin q → Y} {y : Y} {x₀ : X} {v : ℤ → V}
    (hctrl : IsControlledByAt f g v a b y) (hterm : Algo3Terminates p g b y v)
    {M : ℕ} (hM : p * 2 ^ algo3StopIter p g b y v ≤ M) (x : X) :
    srsStepN f v (-(M : ℤ)) M x = algo3Output p f g a b y x₀ v := by
  classical
  rw [isControlledByAt_iff] at hctrl
  have hI : algo3StopIter p g b y v = Nat.find hterm + 1 := by unfold algo3StopIter; split_ifs; rfl
  rw [hI] at hM
  let k := Nat.find hterm; let hk : Algo3HitsAt p g b y v k := Nat.find_spec hterm
  let n := Nat.find hk; have hn_spec := Nat.find_spec hk
  have hex : ∃ i : ℕ, ∃ hi : i < q, srsStepN g v (-(p * 2 ^ (k + 1) : ℤ)) n y = b ⟨i, hi⟩ :=
    let ⟨i, hi⟩ := hn_spec.2; ⟨i.1, i.2, hi⟩
  let i := Nat.find hex; have hi_spec := Nat.find_spec hex
  have hout : algo3Output p f g a b y x₀ v = srsStepN f v (-(p * 2 ^ (k + 1) : ℤ) + n)
      (p * 2 ^ (k + 1) - n) (a ⟨i, hi_spec.1⟩) := by unfold algo3Output; split_ifs; rfl
  have hnH : n ≤ p * 2 ^ (k + 1) := hn_spec.1
  have hHM : p * 2 ^ (k + 1) ≤ M := hM
  have h1 := srsStepN_add f v (-(M : ℤ)) (M - p * 2 ^ (k + 1)) (n + (p * 2 ^ (k + 1) - n)) x
  rw [← show M = (M - p * 2 ^ (k + 1)) + (n + (p * 2 ^ (k + 1) - n)) by omega] at h1
  rw [hout, h1, show (-(M : ℤ)) + ((M - p * 2 ^ (k + 1) : ℕ) : ℤ) = -(p * 2 ^ (k + 1) : ℤ) by
      rw [Int.ofNat_sub hHM]; push_cast; ring,
    srsStepN_add, hctrl ⟨i, hi_spec.1⟩ (-(p * 2 ^ (k + 1) : ℤ)) n hi_spec.2]

/-- Pointwise agreement of `algo3Output` and `algo1Output` whenever both terminate under
`IsControlledByAt`. -/
theorem algo3Output_eq_algo1Output {X Y : Type*} {p : ℕ} {f : X → V → X} {g : Y → V → Y}
    {q : ℕ} {a : Fin q → X} {b : Fin q → Y} {y : Y} {x₀ : X} {v : ℤ → V}
    (hctrl : IsControlledByAt f g v a b y)
    (ht1 : Algo1Terminates g b y v) (ht3 : Algo3Terminates p g b y v) :
    algo3Output p f g a b y x₀ v = algo1Output f g a b y x₀ v := by
  let M : ℕ := max (2 ^ algo1StopIter g b y v) (p * 2 ^ algo3StopIter p g b y v)
  exact (srsStepN_eq_algo3Output_of_ge (M := M) hctrl ht3 (le_max_right _ _) x₀).symm.trans
    (srsStepN_eq_algo1Output_of_ge (M := M) hctrl ht1 (le_max_left _ _) x₀)

/-- Measurability of `{v | Algo3HitsAt p g b y v k}`. -/
theorem measurableSet_algo3HitsAt {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    (p : ℕ) {q : ℕ} (b : Fin q → Y) (y : Y) (k : ℕ) :
    MeasurableSet {v : ℤ → V | Algo3HitsAt p g b y v k} := by
  rw [show {v : ℤ → V | Algo3HitsAt p g b y v k} =
      ⋃ n ∈ Finset.range (p * 2 ^ (k + 1) + 1), ⋃ i : Fin q,
        {v : ℤ → V | srsStepN g v (-(p * 2 ^ (k + 1) : ℤ)) n y = b i} from by
    ext v; simp [Finset.mem_range]]
  exact Finset.measurableSet_biUnion _ fun n _ ↦ MeasurableSet.iUnion fun i ↦
    (measurableSet_singleton (b i)).preimage (measurable_srsStepN hg (-(p * 2 ^ (k + 1) : ℤ)) n y)

/-- Measurability of `{v | Algo3Terminates p g b y v}`. -/
theorem measurableSet_algo3Terminates {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    (p : ℕ) {q : ℕ} (b : Fin q → Y) (y : Y) :
    MeasurableSet {v : ℤ → V | Algo3Terminates p g b y v} := by
  rw [show {v : ℤ → V | Algo3Terminates p g b y v} = ⋃ k : ℕ, {v | Algo3HitsAt p g b y v k} from
    by ext v; simp [Algo3Terminates]]
  exact MeasurableSet.iUnion (measurableSet_algo3HitsAt hg p b y)

/-- Measurability of `algo3StopIter`. -/
theorem measurable_algo3StopIter {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] {g : Y → V → Y} (hg : Measurable (Function.uncurry g))
    (p : ℕ) {q : ℕ} (b : Fin q → Y) (y : Y) :
    Measurable (algo3StopIter p g b y) := by
  classical
  refine measurable_to_countable' fun r ↦ ?_
  rcases r with _ | _ | r
  · rw [show algo3StopIter p g b y ⁻¹' {0} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦
      by have := one_le_algo3StopIter p g b y v; simp at hv; omega]; exact MeasurableSet.empty
  · rw [show algo3StopIter p g b y ⁻¹' {1} =
        {v | ¬ Algo3Terminates p g b y v} ∪ {v | Algo3HitsAt p g b y v 0} from by
      ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
      unfold algo3StopIter; split_ifs with ht
      · simp only [ht, not_true_eq_false, false_or, Nat.add_eq_right]
        exact ⟨fun h0 ↦ h0 ▸ Nat.find_spec ht, fun h0 ↦ Nat.le_zero.mp (Nat.find_min' ht h0)⟩
      · simp only [ht, not_false_eq_true, true_or]]
    exact (measurableSet_algo3Terminates hg p b y).compl.union
      (measurableSet_algo3HitsAt hg p b y 0)
  · rw [show algo3StopIter p g b y ⁻¹' {r + 2} = {v | Algo3HitsAt p g b y v (r + 1)} ∩
        ⋂ m : Fin (r + 1), {v | Algo3HitsAt p g b y v m.1}ᶜ from by
      ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
      refine ⟨fun hv ↦ ?_, fun ⟨hr, hm⟩ ↦ ?_⟩
      · have ht : Algo3Terminates p g b y v := by
          by_contra hnt; unfold algo3StopIter at hv; split_ifs at hv; omega
        exact ⟨by simpa [hv] using algo3HitsAt_stopIter_sub_one ht, fun m hhit ↦
          not_algo3HitsAt_of_lt_stopIter (n := m.1 + 1) (by omega) (by rw [hv]; omega)
            (by simpa using hhit)⟩
      · have ht : Algo3Terminates p g b y v := ⟨r + 1, hr⟩
        have hgt := lt_algo3StopIter_of_not_hitsAt ht fun k hk ↦ hm ⟨k, hk⟩
        have hle : algo3StopIter p g b y v ≤ r + 2 := by
          unfold algo3StopIter; split_ifs; have := Nat.find_min' ht hr; omega
        omega]
    exact (measurableSet_algo3HitsAt hg p b y (r + 1)).inter
      (MeasurableSet.iInter fun m ↦ (measurableSet_algo3HitsAt hg p b y m.1).compl)

/-- Characterization of `Algo3HitsAt` for `tildeG` and `strongSynchroEnum`. -/
theorem algo3HitsAt_tildeG_iff [Fintype V] (G : SimpleGraph V) (p : ℕ) (v : ℤ → V) (k : ℕ) :
    Algo3HitsAt p (tildeG V p) (strongSynchroEnum G p) (tildeYEmpty V p) v k ↔
      ∃ t : ℕ, t + 2 * p ≤ p * 2 ^ (k + 1) ∧ IsStronglySynchronizing G p (List.ofFn
        fun j : Fin (2 * p) ↦ v (-(p * 2 ^ (k + 1) : ℤ) + (t : ℤ) + (j.1 : ℤ))) := by
  constructor
  · rintro ⟨n, _, i, hhit⟩
    have hsi :=
      (isStronglySynchronizing_iff G p _).mp (isStronglySynchronizing_strongSynchroEnum G p i)
    have h2p : 2 * p ≤ n :=
      (by rw [← srsStepN_tildeG_length p v (-(p * 2 ^ (k + 1) : ℤ)) n, hhit, hsi.1] :
        min n (2 * p) = 2 * p) ▸ min_le_left n (2 * p)
    refine ⟨n - 2 * p, by omega, ?_⟩
    have hval := srsStepN_tildeG_val_of_le v (-(p * 2 ^ (k + 1) : ℤ)) h2p; rw [hhit] at hval
    rw [show (List.ofFn fun j : Fin (2 * p) ↦
        v (-(p * 2 ^ (k + 1) : ℤ) + ((n - 2 * p : ℕ) : ℤ) + (j.1 : ℤ))) =
        (strongSynchroEnum G p i).1 from
      hval ▸ congrArg List.ofFn (funext fun j ↦ congrArg v (by push_cast; ring)),
      isStronglySynchronizing_iff]; exact hsi
  · rintro ⟨t, ht_le, hs⟩
    obtain ⟨i, hi⟩ := exists_strongSynchroEnum_eq G p
      (w := tildeY.mk (List.ofFn fun j : Fin (2 * p) ↦
        v (-(p * 2 ^ (k + 1) : ℤ) + (t : ℤ) + (j.1 : ℤ))) (by simp)) hs
    refine ⟨t + 2 * p, ht_le, i, Subtype.ext ?_⟩
    rw [srsStepN_tildeG_val_of_le v (-(p * 2 ^ (k + 1) : ℤ)) (by omega), hi]
    exact congrArg List.ofFn
      (funext fun j ↦ congrArg v (by simp only [Nat.add_sub_cancel]; push_cast; ring))

/-- Monotonicity of `Algo3HitsAt` for `tildeG` and `strongSynchroEnum`. -/
theorem algo3HitsAt_tildeG_mono [Fintype V] (G : SimpleGraph V) (p : ℕ) (v : ℤ → V)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h1 : Algo3HitsAt p (tildeG V p) (strongSynchroEnum G p) (tildeYEmpty V p) v k₁) :
    Algo3HitsAt p (tildeG V p) (strongSynchroEnum G p) (tildeYEmpty V p) v k₂ := by
  rw [algo3HitsAt_tildeG_iff] at h1 ⊢; rcases h1 with ⟨t, ht, hs⟩
  have hpow : p * 2 ^ (k₁ + 1) ≤ p * 2 ^ (k₂ + 1) :=
    Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by omega) (by omega))
  let δ : ℕ := p * 2 ^ (k₂ + 1) - p * 2 ^ (k₁ + 1)
  refine ⟨δ + t, by omega, ?_⟩
  rwa [show (List.ofFn fun j : Fin (2 * p) ↦
      v (-(p * 2 ^ (k₂ + 1) : ℤ) + ((δ + t : ℕ) : ℤ) + (j.1 : ℤ))) =
      List.ofFn fun j : Fin (2 * p) ↦ v (-(p * 2 ^ (k₁ + 1) : ℤ) + (t : ℤ) + (j.1 : ℤ)) from
    congrArg List.ofFn (funext fun j ↦ congrArg v (by
      have hδ : (δ : ℤ) = (p * 2 ^ (k₂ + 1) : ℤ) - (p * 2 ^ (k₁ + 1) : ℤ) := by
        dsimp [δ]; rw [Int.ofNat_sub hpow]; push_cast; rfl
      push_cast; rw [hδ]; ring))]

private lemma blockShift_mono (m : ℕ) {N : ℕ} (k₀ : ℤ) :
    ∀ a b : Fin N, a < b → (k₀ + ((a.1 * m : ℕ) : ℤ)) + (m : ℤ) ≤ k₀ + ((b.1 * m : ℕ) : ℤ) :=
  fun a b hab ↦ by
    have : ((a.1 * m : ℕ) : ℤ) + (m : ℤ) ≤ ((b.1 * m : ℕ) : ℤ) := by
      exact_mod_cast (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hab :
        a.1 * m + m ≤ b.1 * m)
    linarith

private lemma twoSidedIID_cylinder [MeasurableSpace V] (μ : Measure V) [IsProbabilityMeasure μ]
    (k : ℤ) (m : ℕ) (S : Fin m → Set V) (hS : ∀ j : Fin m, MeasurableSet (S j)) :
    twoSidedIID μ {v : ℤ → V | ∀ j : Fin m, v (k + (j.1 : ℤ)) ∈ S j} = ∏ j : Fin m, μ (S j) := by
  classical
  let φ : Fin m → ℤ := fun j ↦ k + (j.1 : ℤ)
  have hφ : Function.Injective φ := fun _ _ h ↦ Fin.ext (by dsimp [φ] at h; omega)
  let T : ℤ → Set V := fun z ↦ if h : ∃ j : Fin m, φ j = z then S h.choose else Set.univ
  have hT : ∀ j : Fin m, T (φ j) = S j := fun j ↦ by
    have hex : ∃ j' : Fin m, φ j' = φ j := ⟨j, rfl⟩
    simp only [T, hex, ↓reduceDIte]; rw [hφ hex.choose_spec]
  rw [show {v : ℤ → V | ∀ j : Fin m, v (k + (j.1 : ℤ)) ∈ S j} =
        Set.pi ((Finset.univ.image φ : Finset ℤ) : Set ℤ) T from by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun hv _ ⟨j, hj⟩ ↦ hj ▸ (hT j).symm ▸ hv j, fun hv j ↦ hT j ▸ hv (φ j) ⟨j, rfl⟩⟩,
    twoSidedIID_def, Measure.infinitePi_pi _ fun _ hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩; rw [hT j]; exact hS j,
    Finset.prod_image fun _ _ _ _ h ↦ hφ h]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [hT j]

private lemma twoSidedIID_iInter_disjoint_blocks_compl [mV : MeasurableSpace V] (μ : Measure V)
    [IsProbabilityMeasure μ] (N m : ℕ) (s : Fin N → ℤ)
    (hs : ∀ a b : Fin N, a < b → s a + (m : ℤ) ≤ s b)
    (S : Set (Fin m → V)) (hS : MeasurableSet S) :
    twoSidedIID μ (⋂ k : Fin N, {v : ℤ → V | (fun j : Fin m ↦ v (s k + (j.1 : ℤ))) ∉ S}) =
      (1 - twoSidedIID μ {v : ℤ → V | (fun j : Fin m ↦ v (j.1 : ℤ)) ∈ S}) ^ N := by
  classical
  have hi := ((isTwoSidedIID_iff _ _ _).mp (isTwoSidedIID_eval μ)).1
  let B : Fin N → Set ℤ := fun k ↦ {z : ℤ | s k ≤ z ∧ z < s k + (m : ℤ)}
  let E : Fin N → Set (ℤ → V) := fun k ↦ {v : ℤ → V | (fun j : Fin m ↦ v (s k + (j.1 : ℤ))) ∉ S}
  let mB : Fin N → MeasurableSpace (ℤ → V) :=
    fun k ↦ ⨆ z ∈ B k, MeasurableSpace.comap (fun v : ℤ → V ↦ v z) mV
  have hdisj : Pairwise fun a b ↦ Disjoint (B a) (B b) := fun a b hne ↦
    Set.disjoint_left.mpr fun _ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ by
      rcases lt_or_gt_of_ne hne with h | h <;> linarith [hs _ _ h]
  have hE_meas : ∀ k : Fin N, @MeasurableSet (ℤ → V) (mB k) (E k) := fun k ↦
    hS.compl.preimage ((@measurable_pi_iff _ _ _ (mB k) _).mpr fun j ↦
      (Measurable.of_comap_le le_rfl).mono (le_iSup₂_of_le _ ⟨by omega, by simp⟩ le_rfl) le_rfl)
  have hbi : ∀ t : Finset (Fin N),
      twoSidedIID μ (⋂ k ∈ t, E k) = ∏ k ∈ t, twoSidedIID μ (E k) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih]
      let mU : MeasurableSpace (ℤ → V) :=
        ⨆ z ∈ (⋃ k ∈ t, B k), MeasurableSpace.comap (fun v : ℤ → V ↦ v z) mV
      have hind : @Indep (ℤ → V) (mB a) mU MeasurableSpace.pi (twoSidedIID μ) :=
        indep_iSup_of_disjoint (fun z ↦ (measurable_pi_apply z).comap_le) hi
          (Set.disjoint_iUnion_right.mpr fun _ ↦ Set.disjoint_iUnion_right.mpr fun hkt ↦
            hdisj (fun h ↦ ha (h ▸ hkt)))
      have hm_t : @MeasurableSet (ℤ → V) mU (⋂ k ∈ t, E k) := Finset.measurableSet_biInter t
        fun k hkt ↦ (iSup₂_le fun z hzk ↦ le_iSup₂_of_le z (Set.mem_biUnion hkt hzk) le_rfl :
          mB k ≤ mU) _ (hE_meas k)
      exact (@Indep.indepSet_of_measurableSet (ℤ → V) (mB a) mU MeasurableSpace.pi
        (twoSidedIID μ) hind _ _ (hE_meas a) hm_t).measure_inter_eq_mul
  have hEk : ∀ k : Fin N, twoSidedIID μ (E k) =
      1 - twoSidedIID μ {v : ℤ → V | (fun j : Fin m ↦ v (j.1 : ℤ)) ∈ S} := fun k ↦ by
    have hSm : MeasurableSet {v : ℤ → V | (fun j : Fin m ↦ v (j.1 : ℤ)) ∈ S} :=
      hS.preimage (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hpre : shiftℤ (s k) ⁻¹' {v : ℤ → V | (fun j : Fin m ↦ v (j.1 : ℤ)) ∈ S} = (E k)ᶜ := by
      ext v; simp [E, shiftℤ_apply, add_comm]
    rw [← compl_compl (E k), prob_compl_eq_one_sub (hpre ▸ hSm.preimage (measurable_shiftℤ (s k))),
      ← hpre, ← Measure.map_apply (measurable_shiftℤ (s k)) hSm,
      (measurePreserving_shiftℤ μ (s k)).map_eq]
  simpa only [Finset.mem_univ, Set.iInter_true, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using (hbi Finset.univ).trans (Finset.prod_congr rfl fun k _ ↦ hEk k)

/-- Probability `q^{p,μ} = P(V_1 ⋯ V_{2p} is strongly synchronizing)` (`prop:saul`, L1058). -/
noncomputable def strongSynchroProb [MeasurableSpace V] (G : SimpleGraph V) (p : ℕ)
    (μ : Measure V) : ℝ :=
  (twoSidedIID μ).real
    {v : ℤ → V | IsStronglySynchronizing G p (List.ofFn fun i : Fin (2 * p) ↦ v (i.1 : ℤ))}

/-- Definitional unfolding of `strongSynchroProb`. -/
theorem strongSynchroProb_def [MeasurableSpace V] (G : SimpleGraph V) (p : ℕ) (μ : Measure V) :
    strongSynchroProb G p μ =
      (twoSidedIID μ).real
        {v : ℤ → V |
          IsStronglySynchronizing G p (List.ofFn fun i : Fin (2 * p) ↦ v (i.1 : ℤ))} := by rfl

private lemma twoSidedIID_window_strongSynchro [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : ℕ) (μ : Measure V)
    [IsProbabilityMeasure μ] :
    twoSidedIID μ {v : ℤ → V |
        IsStronglySynchronizing G p (List.ofFn fun j : Fin (2 * p) ↦ v (j.1 : ℤ))} =
      ∑ w ∈ @Finset.filter _ (fun w : Fin (2 * p) → V ↦
          IsStronglySynchronizing G p (List.ofFn w)) (Classical.decPred _) Finset.univ,
        ∏ j : Fin (2 * p), μ {w j} := by
  classical
  let S := @Finset.filter _ (fun w : Fin (2 * p) → V ↦
    IsStronglySynchronizing G p (List.ofFn w)) (Classical.decPred _) Finset.univ
  have hunion : {v : ℤ → V |
        IsStronglySynchronizing G p (List.ofFn fun j : Fin (2 * p) ↦ v (j.1 : ℤ))} =
      ⋃ w ∈ S, {v : ℤ → V | ∀ j : Fin (2 * p), v (j.1 : ℤ) ∈ ({w j} : Set V)} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_singleton_iff, S]
    exact ⟨fun hv ↦ ⟨fun j ↦ v (j.1 : ℤ), hv, fun _ ↦ rfl⟩,
      fun ⟨w, hw, hvw⟩ ↦ by rwa [show (fun j : Fin (2 * p) ↦ v (j.1 : ℤ)) = w from funext hvw]⟩
  rw [hunion, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (funext fun j ↦ (h1 j).symm.trans (h2 j))) (fun w _ ↦ by
      rw [show {v : ℤ → V | ∀ j : Fin (2 * p), v (j.1 : ℤ) ∈ ({w j} : Set V)} =
        ⋂ j : Fin (2 * p), (fun v : ℤ → V ↦ v (j.1 : ℤ)) ⁻¹' {w j} by ext v; simp]
      exact MeasurableSet.iInter fun _ ↦ (measurableSet_singleton _).preimage
        (measurable_pi_apply _))]
  exact Finset.sum_congr rfl fun w _ ↦ by
    simpa using twoSidedIID_cylinder μ 0 (2 * p) (fun j ↦ {w j}) (fun _ ↦ measurableSet_singleton _)

private lemma exists_singleton_pos_of_finite [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (μ : Measure V) [IsProbabilityMeasure μ] :
    ∃ v₀ : V, 0 < μ {v₀} := by
  cases nonempty_fintype V
  have hsum : ∑ v : V, μ {v} = 1 := by
    rw [← measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun _ _ ↦ measurableSet_singleton _),
      show (⋃ v ∈ (Finset.univ : Finset V), ({v} : Set V)) = Set.univ from by ext x; simp,
      measure_univ]
  by_contra hall; push Not at hall
  have h0 : ∀ v : V, μ {v} = 0 := fun v ↦ le_antisymm (hall v) zero_le; simp [h0] at hsum

/-- `strongSynchroProb G p μ` is bounded above by `1`. -/
theorem strongSynchroProb_le_one [MeasurableSpace V] (G : SimpleGraph V) (p : ℕ)
    (μ : Measure V) [IsProbabilityMeasure μ] : strongSynchroProb G p μ ≤ 1 := by
  rw [strongSynchroProb_def]; exact measureReal_le_one

/-- `strongSynchroProb G p μ > 0` for every probability measure `μ` on a finite space `V`. -/
theorem strongSynchroProb_pos [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (p : ℕ) (μ : Measure V) [IsProbabilityMeasure μ] :
    0 < strongSynchroProb G p μ := by
  cases nonempty_fintype V; classical
  obtain ⟨v₀, hv₀⟩ := exists_singleton_pos_of_finite μ
  have hmem : (fun _ : Fin (2 * p) ↦ v₀) ∈ @Finset.filter _ (fun w : Fin (2 * p) → V ↦
      IsStronglySynchronizing G p (List.ofFn w)) (Classical.decPred _) Finset.univ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_const]
    exact isStronglySynchronizing_replicate G p v₀
  have hmeas_pos : 0 < twoSidedIID μ {v : ℤ → V |
        IsStronglySynchronizing G p (List.ofFn fun i : Fin (2 * p) ↦ v (i.1 : ℤ))} := by
    rw [twoSidedIID_window_strongSynchro G p μ]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hmem)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact ENNReal.pow_pos hv₀ (2 * p)
  rw [strongSynchroProb_def, Measure.real_def]
  exact ENNReal.toReal_pos hmeas_pos.ne' (measure_ne_top _ _)

private lemma isProbabilityMeasure_uniform [Fintype V] [Nonempty V] [MeasurableSpace V] :
    IsProbabilityMeasure ((Fintype.card V : ℝ≥0∞)⁻¹ • Measure.count : Measure V) := by
  refine ⟨?_⟩; have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
  simp only [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)

private lemma strongSynchroCount_eq_card_pi [Fintype V] (G : SimpleGraph V) (p : ℕ) :
    strongSynchroCount G p = (@Finset.filter _ (fun w : Fin (2 * p) → V ↦
      IsStronglySynchronizing G p (List.ofFn w)) (Classical.decPred _) Finset.univ).card := by
  classical
  rw [strongSynchroCount_def]; symm
  refine Finset.card_bij (fun w _ ↦ tildeY.mk (List.ofFn w) (by simp))
    (fun w hw ↦ (mem_strongSynchroWords G p _).mpr (Finset.mem_filter.mp hw).2)
    (fun _ _ _ _ h ↦ funext fun i ↦ Option.some.inj
      (by simpa using congrArg (fun x : tildeY V p ↦ x.1[i.1]?) h)) fun u hu ↦ ?_
  have hsu := (isStronglySynchronizing_iff G p u.1).mp ((mem_strongSynchroWords G p u).mp hu)
  refine ⟨fun i ↦ u.1[i.1]'(by omega), ?_, Subtype.ext (List.ext_getElem (by simp [hsu.1])
    fun _ _ _ ↦ by simp [tildeY.mk_val])⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show (List.ofFn fun i : Fin (2 * p) ↦ u.1[i.1]'(by omega)) = u.1 from
    List.ext_getElem (by simp [hsu.1]) fun _ _ _ ↦ by rw [List.getElem_ofFn]]
  exact (mem_strongSynchroWords G p u).mp hu

/-- For uniform `μ` on finite `V`, `strongSynchroProb G p μ = N(G, p) / |V| ^ (2 * p)`. -/
theorem strongSynchroProb_uniform [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : ℕ) :
    strongSynchroProb G p ((Fintype.card V : ℝ≥0∞)⁻¹ • Measure.count) =
      (strongSynchroCount G p : ℝ) / (Fintype.card V : ℝ) ^ (2 * p) := by
  classical
  let μ : Measure V := (Fintype.card V : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniform
  rw [strongSynchroProb_def, Measure.real_def, twoSidedIID_window_strongSynchro G p μ]
  have hsingle : ∀ x : V, μ {x} = (Fintype.card V : ℝ≥0∞)⁻¹ := fun _ ↦ by simp [μ]
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
    nsmul_eq_mul]
  rw [← strongSynchroCount_eq_card_pi G p, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow, div_eq_mul_inv]

/-- Remark after Proposition 4 (L1039-1041): any word `w : tildeY V p` of length `2 * p` whose
letters all have positive `μ`-mass is reached in a.s. finitely many steps from `tildeYEmpty`. -/
theorem twoSidedIID_srsHittingSteps_tildeG_lt_top [MeasurableSpace V] [MeasurableSingletonClass V]
    (p : ℕ) (μ : Measure V) [IsProbabilityMeasure μ] (w : tildeY V p)
    (hlen : w.1.length = 2 * p) (hsupp : ∀ u ∈ w.1, 0 < μ {u}) :
    twoSidedIID μ {v | srsHittingSteps (tildeG V p) v w 0 (tildeYEmpty V p) < ⊤} = 1 := by
  have hmeas_lt : MeasurableSet
      {v : ℤ → V | srsHittingSteps (tildeG V p) v w 0 (tildeYEmpty V p) < ⊤} := by
    rw [show {v : ℤ → V | srsHittingSteps (tildeG V p) v w 0 (tildeYEmpty V p) < ⊤} =
        ⋃ n : ℕ, {v : ℤ → V | srsStepN (tildeG V p) v 0 n (tildeYEmpty V p) = w} from
      by ext v; simp [srsHittingSteps_lt_top_iff]]
    refine MeasurableSet.iUnion fun n ↦ ?_
    by_cases hn : 2 * p ≤ n
    · rw [show {v : ℤ → V | srsStepN (tildeG V p) v 0 n (tildeYEmpty V p) = w} =
          ⋂ j : Fin (2 * p), (fun v : ℤ → V ↦ v ((n - 2 * p + j.1 : ℕ) : ℤ)) ⁻¹'
            {w.1[j.1]'(by omega)} from by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
          Set.mem_singleton_iff]
        refine ⟨fun hv j ↦ ?_, fun hv ↦ Subtype.ext ?_⟩
        · have h1 := congrArg (fun x : tildeY V p ↦ x.1[j.1]?) hv
          rw [srsStepN_tildeG_val_of_le v 0 hn] at h1; simpa [hlen] using h1
        · rw [srsStepN_tildeG_val_of_le v 0 hn]
          exact List.ext_getElem (by simp [hlen]) fun j _ _ ↦ by simpa using hv ⟨j, by omega⟩]
      exact MeasurableSet.iInter fun _ ↦
        (measurableSet_singleton _).preimage (measurable_pi_apply _)
    · rw [show {v : ℤ → V | srsStepN (tildeG V p) v 0 n (tildeYEmpty V p) = w} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
          have := congrArg (fun x : tildeY V p ↦ x.1.length) hv
          rw [srsStepN_tildeG_length, hlen] at this; omega]; exact MeasurableSet.empty
  by_cases hp0 : p = 0
  · subst hp0; obtain rfl : w = tildeYEmpty V 0 := Subtype.ext (List.eq_nil_of_length_eq_zero hlen)
    rw [show {v : ℤ → V | srsHittingSteps (tildeG V 0) v (tildeYEmpty V 0) 0
        (tildeYEmpty V 0) < ⊤} = Set.univ from by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, srsHittingSteps_lt_top_iff]
      exact ⟨0, srsStepN_zero _ _ _ _⟩, measure_univ]
  · let target : Fin (2 * p) → V := fun j ↦ w.1[j.1]'(by omega)
    let q₀ : ℝ≥0∞ := ∏ j : Fin (2 * p), μ {target j}
    have hq₀_pos : 0 < q₀ := pos_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hsupp _ (List.getElem_mem _)).ne')
    have hcyl : twoSidedIID μ {v : ℤ → V | (fun j : Fin (2 * p) ↦ v (j.1 : ℤ)) ∈ ({target} :
        Set (Fin (2 * p) → V))} = q₀ := by
      rw [show {v : ℤ → V | (fun j : Fin (2 * p) ↦ v (j.1 : ℤ)) ∈ ({target} :
          Set (Fin (2 * p) → V))} = {v : ℤ → V | ∀ j : Fin (2 * p),
            v (0 + (j.1 : ℤ)) ∈ ({target j} : Set V)} from by ext v; simp [funext_iff]]
      exact twoSidedIID_cylinder μ 0 (2 * p) _ (fun _ ↦ measurableSet_singleton _)
    have hcompl_le : ∀ N : ℕ, twoSidedIID μ
        {v | srsHittingSteps (tildeG V p) v w 0 (tildeYEmpty V p) < ⊤}ᶜ ≤ (1 - q₀) ^ N := by
      intro N; let s : Fin N → ℤ := fun m ↦ (0 : ℤ) + ((m.1 * (2 * p) : ℕ) : ℤ)
      have hsub : {v | srsHittingSteps (tildeG V p) v w 0 (tildeYEmpty V p) < ⊤}ᶜ ⊆
          ⋂ m : Fin N, {v : ℤ → V | (fun j : Fin (2 * p) ↦ v (s m + (j.1 : ℤ))) ∉ ({target} :
            Set (Fin (2 * p) → V))} := fun v hv ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, srsHittingSteps_lt_top_iff, not_exists,
          Set.mem_iInter, Set.mem_singleton_iff] at hv ⊢
        intro m hm; apply hv ((m.1 + 1) * (2 * p)); apply Subtype.ext
        rw [srsStepN_tildeG_val_of_le v 0 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))]
        refine List.ext_getElem (by simp [hlen]) fun j _ _ ↦ ?_
        have hsub_eq : (m.1 + 1) * (2 * p) - 2 * p = m.1 * (2 * p) := by ring_nf; omega
        simpa [s, hsub_eq, Nat.cast_add, target] using congr_fun hm ⟨j, by omega⟩
      exact (measure_mono hsub).trans_eq (by
        rw [twoSidedIID_iInter_disjoint_blocks_compl μ N (2 * p) s (blockShift_mono (2 * p) 0) _
          (measurableSet_singleton target), hcyl])
    exact (prob_compl_eq_zero_iff hmeas_lt).mp (le_antisymm (ge_of_tendsto
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hq₀_pos.ne'))
      (Eventually.of_forall hcompl_le)) zero_le)

private lemma exists_strongSynchroEnum_hittingSteps_lt_top [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : ℕ) (μ : Measure V)
    [IsProbabilityMeasure μ] :
    ∃ i : Fin (strongSynchroCount G p), twoSidedIID μ {v |
      srsHittingSteps (tildeG V p) v (strongSynchroEnum G p i) 0 (tildeYEmpty V p) < ⊤} = 1 := by
  obtain ⟨v₀, hv₀⟩ := exists_singleton_pos_of_finite μ
  let w₀ : tildeY V p := tildeY.mk (List.replicate (2 * p) v₀) (by simp)
  obtain ⟨i, hi⟩ := exists_strongSynchroEnum_eq G p (w := w₀)
    (isStronglySynchronizing_replicate G p v₀)
  exact ⟨i, hi ▸ twoSidedIID_srsHittingSteps_tildeG_lt_top p μ w₀ (by simp [w₀])
    fun u hu ↦ (List.eq_of_mem_replicate hu) ▸ hv₀⟩

/-- Almost-sure termination of Algorithm 3 whenever at least one target `b i` is hit a.s. from `y`
and `0 < p`. -/
theorem twoSidedIID_algo3Terminates_eq_one {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace V] {g : Y → V → Y}
    (hg : Measurable (Function.uncurry g)) (p : ℕ) [NeZero p] (μ : Measure V)
    [IsProbabilityMeasure μ] {q : ℕ} {b : Fin q → Y} {y : Y}
    (hrec : ∃ i : Fin q, twoSidedIID μ {v | srsHittingSteps g v (b i) 0 y < ⊤} = 1) :
    twoSidedIID μ {v | Algo3Terminates p g b y v} = 1 := by
  obtain ⟨i, hi⟩ := hrec
  let E : ℕ → Set (ℤ → V) := fun k ↦
    {v | srsHittingSteps g v (b i) 0 y ≤ ((p * 2 ^ (k + 1) : ℕ) : ℕ∞)}
  have hmono : Monotone E := fun _ _ hk _ hv ↦ le_trans (Set.mem_ofPred_eq.mp hv)
    (by exact_mod_cast Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by omega) (by omega)))
  have hUnion : (⋃ k : ℕ, E k) = {v | srsHittingSteps g v (b i) 0 y < ⊤} := by
    ext v; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
    refine ⟨fun ⟨k, hk⟩ ↦ lt_of_le_of_lt hk (ENat.natCast_lt_top _), fun hlt ↦ ?_⟩
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    exact ⟨n, hn ▸ by exact_mod_cast le_trans ((Nat.lt_two_pow_self (n := n)).le.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))) (Nat.le_mul_of_pos_left _ NeZero.one_le)⟩
  have htend : Tendsto (fun k : ℕ ↦ twoSidedIID μ (E k)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := twoSidedIID μ) hmono; rwa [hUnion, hi] at ht
  refine le_antisymm prob_le_one (le_of_tendsto_of_tendsto' htend tendsto_const_nhds fun k ↦ ?_)
  rw [← twoSidedIID_srsHittingSteps_le hg μ (b i) (-(p * 2 ^ (k + 1) : ℤ)) y (p * 2 ^ (k + 1))]
  exact measure_mono fun v hv ↦ let ⟨n, hn, hbn⟩ := srsHittingSteps_le_iff.mp hv; ⟨k, n, hn, i, hbn⟩

/-- **Proposition 4 (`subsubsec:secondalgo`, L1026-1041, repaired under `IsCompatibleOnlyPolicy`)**:
for any finite nonempty graph `G`, patience `p ≥ 1`, compatible-only policy `Φ`, and arrival law
`μ`, `srsKernel (wordStep Φ) _ μ` is unichain with a unique invariant probability measure `π`, is
positive recurrent on its unique closed communicating class (hence admits positive recurrent
states), and Algorithms 1 and 3 terminate a.s. with identical a.e. output of law `π`. -/
theorem prop_detpatience_algo3 [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : ℕ) [NeZero p]
    [MeasurableSpace (Fin p → Option V)] [MeasurableSingletonClass (Fin p → Option V)]
    {Φ : (Fin p → Option V) → V → Option (Fin p)}
    (hcompat : IsCompatibleOnlyPolicy G p Φ) (μ : Measure V) [IsProbabilityMeasure μ] :
    let κ := srsKernel (wordStep Φ) (measurable_of_countable _) μ
    let b := strongSynchroEnum G p
    let a := strongSynchroTarget G p Φ
    ∃ hU : IsUnichainKernel κ,
      (∃ z : Fin p → Option V, κ.IsPositiveRecurrent z) ∧
      (∀ z ∈ hU.uniqueClosedClass, κ.IsPositiveRecurrent z) ∧
      twoSidedIID μ {v | Algo1Terminates (tildeG V p) b (tildeYEmpty V p) v} = 1 ∧
      twoSidedIID μ {v | Algo3Terminates p (tildeG V p) b (tildeYEmpty V p) v} = 1 ∧
      algo3Output p (wordStep Φ) (tildeG V p) a b (tildeYEmpty V p) (emptyBuffer V p) =ᵐ[
          twoSidedIID μ]
        algo1Output (wordStep Φ) (tildeG V p) a b (tildeYEmpty V p) (emptyBuffer V p) ∧
      ∃ π : Measure (Fin p → Option V),
        IsProbabilityMeasure π ∧ κ.Invariant π ∧
        (∀ π' : Measure (Fin p → Option V), IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
        HasLaw (algo1Output (wordStep Φ) (tildeG V p) a b (tildeYEmpty V p) (emptyBuffer V p))
          π (twoSidedIID μ) ∧
        HasLaw (algo3Output p (wordStep Φ) (tildeG V p) a b (tildeYEmpty V p) (emptyBuffer V p))
          π (twoSidedIID μ) := by
  intro κ b a
  have hf : Measurable (Function.uncurry (wordStep Φ)) := measurable_of_countable _
  have hg : Measurable (Function.uncurry (tildeG V p)) := measurable_of_countable _
  have hctrl := isControlledBy_wordStep_tildeG hcompat b
    (isStronglySynchronizing_strongSynchroEnum G p)
  have hrec := exists_strongSynchroEnum_hittingSteps_lt_top G p μ
  have ht1 := twoSidedIID_algo1Terminates_eq_one hg μ hrec
  have ht3 := twoSidedIID_algo3Terminates_eq_one hg p μ hrec
  have hae : algo3Output p (wordStep Φ) (tildeG V p) a b (tildeYEmpty V p) (emptyBuffer V p) =ᵐ[
      twoSidedIID μ]
      algo1Output (wordStep Φ) (tildeG V p) a b (tildeYEmpty V p) (emptyBuffer V p) := by
    filter_upwards
      [ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_algo1Terminates hg b _)).mpr ht1),
       ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_algo3Terminates hg p b _)).mpr ht3)]
      with v hv1 hv3
    exact algo3Output_eq_algo1Output ((isControlledBy_iff _ _ _ _ _).mp hctrl v) hv1 hv3
  let π₀ := algo1OutputLaw (wordStep Φ) (tildeG V p) a b (tildeYEmpty V p) (emptyBuffer V p) μ
  have hprob0 := isProbabilityMeasure_algo1OutputLaw hf hg a b (tildeYEmpty V p) (emptyBuffer V p) μ
  have hinv0 := invariant_algo1OutputLaw hf hg (emptyBuffer V p) μ hctrl hrec
  have hU : IsUnichainKernel κ :=
    (isUnichainKernel_iff_existsUnique_invariant_probabilityMeasure κ).mpr
      ⟨π₀, ⟨hprob0, hinv0⟩, fun _ ⟨_, hinv'⟩ ↦
        eq_algo1OutputLaw_of_invariant hf hg (emptyBuffer V p) μ hctrl hrec hinv'⟩
  have hpos_mem : ∀ z ∈ hU.uniqueClosedClass, κ.IsPositiveRecurrent z :=
    fun _ hz ↦ hU.isPositiveRecurrent_of_mem_uniqueClosedClass hz
  obtain ⟨z₀, hz₀⟩ := hU.nonempty_uniqueClosedClass
  have hlaw1 : HasLaw (algo1Output (wordStep Φ) (tildeG V p) a b (tildeYEmpty V p)
      (emptyBuffer V p)) π₀ (twoSidedIID μ) :=
    ⟨(measurable_algo1Output hf hg a b (tildeYEmpty V p) (emptyBuffer V p)).aemeasurable,
      (algo1OutputLaw_def _ _ _ _ _ _ _).symm⟩
  refine ⟨hU, ⟨z₀, hpos_mem z₀ hz₀⟩, hpos_mem, ht1, ht3, hae, π₀, hprob0, hinv0,
    fun _ _ hinv' ↦ eq_algo1OutputLaw_of_invariant hf hg (emptyBuffer V p) μ hctrl hrec hinv',
    hlaw1, ⟨hlaw1.aemeasurable.congr hae.symm, (Measure.map_congr hae).trans hlaw1.map_eq⟩⟩

end ControlAndAlgo3

section EfficiencyBounds

variable {V : Type*}

/-- Core tail bound for Algorithm 3 (`prop:saul`, L1079-1082): for every `n ≥ 1`, the probability
that Algorithm 3 needs more than `n` iterations is at most `(1 - q^{p,μ}) ^ (2 ^ (n - 1))`. -/
theorem twoSidedIID_algo3StopIter_gt_le [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : ℕ) (μ : Measure V)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) :
    twoSidedIID μ
        {v | n < algo3StopIter p (tildeG V p) (strongSynchroEnum G p) (tildeYEmpty V p) v} ≤
      ENNReal.ofReal ((1 - strongSynchroProb G p μ) ^ (2 ^ (n - 1))) := by
  let k : ℕ := n - 1
  let s : Fin (2 ^ k) → ℤ := fun m ↦ -(p * 2 ^ (k + 1) : ℤ) + ((m.1 * (2 * p) : ℕ) : ℤ)
  let S : Set (Fin (2 * p) → V) := {w | IsStronglySynchronizing G p (List.ofFn w)}
  have hsub : {v | n < algo3StopIter p (tildeG V p) (strongSynchroEnum G p) (tildeYEmpty V p) v} ⊆
      ⋂ m : Fin (2 ^ k), {v : ℤ → V | (fun j : Fin (2 * p) ↦ v (s m + (j.1 : ℤ))) ∉ S} := by
    intro v hv; have hnot := not_algo3HitsAt_of_lt_stopIter hn (Set.mem_ofPred_eq.mp hv)
    rw [algo3HitsAt_tildeG_iff] at hnot; simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
    intro m hm; refine hnot ⟨m.1 * (2 * p), ?_, hm⟩
    calc m.1 * (2 * p) + 2 * p = (m.1 + 1) * (2 * p) := by ring
      _ ≤ 2 ^ k * (2 * p) := Nat.mul_le_mul_right (2 * p) m.2
      _ = p * 2 ^ (k + 1) := by ring
  have h1 := twoSidedIID_iInter_disjoint_blocks_compl μ (2 ^ k) (2 * p) s
    (blockShift_mono (2 * p) (-(p * 2 ^ (k + 1) : ℤ))) S MeasurableSet.of_discrete
  rw [show twoSidedIID μ {v : ℤ → V | (fun j : Fin (2 * p) ↦ v (j.1 : ℤ)) ∈ S} =
      ENNReal.ofReal (strongSynchroProb G p μ) from by
    rw [strongSynchroProb_def, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl]
    at h1
  rw [ENNReal.ofReal_pow (sub_nonneg.mpr (strongSynchroProb_le_one G p μ)), ENNReal.ofReal_sub 1
    (by rw [strongSynchroProb_def]; exact measureReal_nonneg), ENNReal.ofReal_one]
  exact (measure_mono hsub).trans_eq h1

private lemma lintegral_algo3StopIter_tail_le [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : ℕ) (μ : Measure V)
    [IsProbabilityMeasure μ] (g : ℕ → ℝ≥0∞) (Δ : ℕ → ℝ≥0∞)
    (hg_sum : ∀ m : ℕ, 1 ≤ m → g m = g 1 + ∑ k ∈ Finset.range (m - 1), Δ k) :
    ∫⁻ v, g (algo3StopIter p (tildeG V p) (strongSynchroEnum G p) (tildeYEmpty V p) v)
        ∂twoSidedIID μ ≤
      g 1 + ∑' k : ℕ, Δ k * (ENNReal.ofReal (1 - strongSynchroProb G p μ)) ^ (2 ^ k) := by
  let b := strongSynchroEnum G p; let I := algo3StopIter p (tildeG V p) b (tildeYEmpty V p)
  have hmI : Measurable I := measurable_algo3StopIter (measurable_of_countable _) p b _
  have hms : ∀ k : ℕ, MeasurableSet {w : ℤ → V | k + 1 < I w} :=
    fun k ↦ (MeasurableSet.of_discrete (s := {n | k + 1 < n})).preimage hmI
  have hrewrite : (fun v ↦ g (I v)) = fun v ↦ g 1 + ∑' k : ℕ,
      ({w : ℤ → V | k + 1 < I w}).indicator (fun _ ↦ Δ k) v := funext fun v ↦ by
    rw [hg_sum (I v) (one_le_algo3StopIter p (tildeG V p) b (tildeYEmpty V p) v),
      tsum_eq_sum (s := Finset.range (I v - 1))]
    · congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Set.indicator_of_mem]; simp only [Finset.mem_range] at hk; simp only [Set.mem_ofPred_eq]
      omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega) _
  rw [hrewrite, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun k ↦ (measurable_const.indicator (hms k)).aemeasurable]
  refine add_le_add_right (tsum_le_tsum fun k ↦ ?_) _
  have htail := twoSidedIID_algo3StopIter_gt_le G p μ (n := k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at htail
  rw [ENNReal.ofReal_pow (sub_nonneg.mpr (strongSynchroProb_le_one G p μ))] at htail
  rw [lintegral_indicator_const (hms k)]; exact mul_le_mul_right htail (Δ k)

private lemma dyadic_sum_le_four_div {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (2 : ℝ≥0∞) + ∑' k : ℕ, ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal x) ^ (2 ^ k) ≤
      ENNReal.ofReal (4 / (1 - x)) := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have hpart : ∀ N : ℕ,
      (2 : ℝ) + ∑ k ∈ Finset.range N, (2 ^ (k + 1) : ℝ) * x ^ (2 ^ k) ≤ 4 / (1 - x) := by
    intro N; cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      rw [le_div_iff₀ h1mx]
      linarith
    | succ N =>
      have hgeom : ∀ M : ℕ, ∑ j ∈ Finset.range M, x ^ j ≤ 1 / (1 - x) := fun M ↦ by
        rw [geom_sum_eq hx1.ne, le_div_iff₀ h1mx, show (x ^ M - 1) / (x - 1) * (1 - x) =
          1 - x ^ M by field_simp [show x - 1 ≠ 0 by linarith]; ring]
        linarith [pow_nonneg hx0 M]
      have hdyad : ∀ n : ℕ,
          (2 : ℝ) + ∑ k ∈ Finset.range (n + 1), (2 ^ (k + 1) : ℝ) * x ^ (2 ^ k) ≤
            4 * ∑ j ∈ Finset.range (2 ^ n), x ^ j := fun n ↦ by
        induction n with
        | zero => simp; linarith
        | succ n ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ← Finset.sum_range_add_sum_Ico _
            (Nat.pow_le_pow_right (by omega) (Nat.le_succ n)), mul_add]
          have hblock : (2 ^ (n + 1 + 1) : ℝ) * x ^ (2 ^ (n + 1)) ≤
              4 * ∑ j ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), x ^ j := by
            rw [show (2 ^ (n + 1 + 1) : ℝ) * x ^ (2 ^ (n + 1)) =
                4 * ∑ _j ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), x ^ (2 ^ (n + 1)) by
              rw [Finset.sum_const, Nat.card_Ico,
                show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by rw [pow_succ]; omega, nsmul_eq_mul]
              push_cast; ring]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ hj ↦
              pow_le_pow_of_le_one hx0 hx1.le (Finset.mem_Ico.mp hj).2.le) (by norm_num)
          linarith
      exact (hdyad N).trans ((mul_le_mul_of_nonneg_left (hgeom (2 ^ N)) (by norm_num)).trans_eq
        (by ring))
  have htsum : (∑' k : ℕ, ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal x) ^ (2 ^ k)) ≤
      ENNReal.ofReal (4 / (1 - x) - 2) := ENNReal.tsum_le_of_sum_range_le fun N ↦ by
    rw [show ∑ k ∈ Finset.range N, ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal x) ^ (2 ^ k) =
        ENNReal.ofReal (∑ k ∈ Finset.range N, (2 ^ (k + 1) : ℝ) * x ^ (2 ^ k)) from by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hx0]; norm_cast]
    exact ENNReal.ofReal_le_ofReal (by linarith [hpart N])
  refine (add_le_add_right htsum (2 : ℝ≥0∞)).trans_eq ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_add (by norm_num) (by linarith [hpart 0])]; ring_nf

private lemma tsum_pow_two_pow_le_neg_log {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑' k : ℕ, (ENNReal.ofReal x) ^ (2 ^ k)) ≤
      ENNReal.ofReal (-Real.log (1 - x) / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep : ∀ t : ℝ, 0 ≤ t → t < 1 →
      t ≤ (Real.log (1 - t ^ 2) - Real.log (1 - t)) / Real.log 2 := fun t ht0 ht1 ↦ by
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    rw [← Real.log_div (by nlinarith : 0 < 1 - t ^ 2).ne' h1mt.ne',
      show (1 - t ^ 2) / (1 - t) = 1 + t by field_simp [h1mt.ne']; ring, le_div_iff₀ hlog2]
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
      (sub_nonneg.mpr ht1.le) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (by linarith)
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  rw [show ∑ k ∈ Finset.range N, (ENNReal.ofReal x) ^ (2 ^ k) =
      ENNReal.ofReal (∑ k ∈ Finset.range N, x ^ (2 ^ k)) from by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ pow_nonneg hx0 _]
    exact Finset.sum_congr rfl fun _ _ ↦ (ENNReal.ofReal_pow hx0 _).symm]
  refine ENNReal.ofReal_le_ofReal ?_
  have htele : ∑ k ∈ Finset.range N, x ^ (2 ^ k) ≤ ∑ k ∈ Finset.range N,
      (Real.log (1 - x ^ (2 ^ (k + 1))) / Real.log 2 -
        Real.log (1 - x ^ (2 ^ k)) / Real.log 2) := Finset.sum_le_sum fun k _ ↦ by
    have h := hstep (x ^ (2 ^ k)) (pow_nonneg hx0 _) (pow_lt_one₀ hx0 hx1 (by positivity))
    rwa [show (x ^ (2 ^ k)) ^ 2 = x ^ (2 ^ (k + 1)) by rw [← pow_mul, pow_succ], sub_div] at h
  rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.log (1 - x ^ (2 ^ k)) / Real.log 2) N,
    pow_zero, pow_one] at htele
  have hdivN : Real.log (1 - x ^ (2 ^ N)) / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (by linarith [pow_lt_one₀ hx0 hx1 (by positivity : 2 ^ N ≠ 0)])
      (by linarith [pow_nonneg hx0 (2 ^ N)])) hlog2.le
  rw [neg_div]; linarith

private lemma integrable_integral_le_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {f : Ω → ℝ} {C : ℝ} (hm : Measurable f) (hnn : ∀ v, 0 ≤ f v) (hC : 0 ≤ C)
    (hl : ∫⁻ v, ENNReal.ofReal (f v) ∂ν ≤ ENNReal.ofReal C) :
    Integrable f ν ∧ ∫ v, f v ∂ν ≤ C := by
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)).mpr
    (lt_of_le_of_lt hl ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal hC)

/-- **Repaired Proposition 5 (`prop:saul`, L1051-1059)**: for every finite nonempty graph `G`,
patience `p : ℕ`, and arrival law `μ`, the wait time `-T = p * 2 ^ I` of Algorithm 3 is integrable
and satisfies `E[-T] ≤ 4 * p / q^{p,μ}`. -/
theorem prop_saul_repaired [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (p : ℕ) (μ : Measure V) [IsProbabilityMeasure μ] :
    let b := strongSynchroEnum G p
    Integrable (fun v ↦ ((-algo3StartTime p (tildeG V p) b (tildeYEmpty V p) v : ℤ) : ℝ))
        (twoSidedIID μ) ∧
      ∫ v, ((-algo3StartTime p (tildeG V p) b (tildeYEmpty V p) v : ℤ) : ℝ) ∂twoSidedIID μ ≤
        4 * (p : ℝ) / strongSynchroProb G p μ := by
  intro b; have hmI := measurable_algo3StopIter
    (measurable_of_countable (f := Function.uncurry (tildeG V p))) p b (tildeYEmpty V p)
  let f : (ℤ → V) → ℝ := fun v ↦ ((-algo3StartTime p (tildeG V p) b (tildeYEmpty V p) v : ℤ) : ℝ)
  have hf_eq : ∀ v, f v =
      (p : ℝ) * ((2 ^ algo3StopIter p (tildeG V p) b (tildeYEmpty V p) v : ℕ) : ℝ) :=
    fun v ↦ by simp [f, algo3StartTime_def]
  have hf_meas : Measurable f := by
    rw [show f = (fun n : ℕ ↦ (p : ℝ) * ((2 ^ n : ℕ) : ℝ)) ∘ _ from funext hf_eq]
    exact (measurable_of_countable _).comp hmI
  let q : ℝ := strongSynchroProb G p μ
  have hq_pos := strongSynchroProb_pos G p μ; have hq_le1 := strongSynchroProb_le_one G p μ
  have hpow_sum : ∀ m : ℕ, 1 ≤ m → ((2 ^ m : ℕ) : ℝ≥0∞) =
      2 + ∑ k ∈ Finset.range (m - 1), ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) := fun m hm ↦ by
    have hnat : 2 ^ m = 2 + ∑ k ∈ Finset.range (m - 1), 2 ^ (k + 1) := by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ r hr ih =>
        rw [Nat.add_sub_cancel]; conv_rhs => rw [← Nat.sub_add_cancel hr]
        rw [Finset.sum_range_succ, Nat.sub_add_cancel hr, ← add_assoc, ← ih]; ring
    push_cast [hnat]; rfl
  have hpow_lint : ∫⁻ v, ((2 ^ algo3StopIter p (tildeG V p) b (tildeYEmpty V p) v : ℕ) : ℝ≥0∞)
      ∂twoSidedIID μ ≤ ENNReal.ofReal (4 / q) :=
    (lintegral_algo3StopIter_tail_le G p μ (fun m ↦ ((2 ^ m : ℕ) : ℝ≥0∞))
      (fun k ↦ ((2 ^ (k + 1) : ℕ) : ℝ≥0∞)) hpow_sum).trans
      ((dyadic_sum_le_four_div (sub_nonneg.mpr hq_le1) (by linarith)).trans_eq
        (congrArg ENNReal.ofReal (by dsimp [q]; ring)))
  have hm2 : Measurable (fun v ↦
      ((2 ^ algo3StopIter p (tildeG V p) b (tildeYEmpty V p) v : ℕ) : ℝ≥0∞)) :=
    (measurable_of_countable (f := fun n : ℕ ↦ ((2 ^ n : ℕ) : ℝ≥0∞))).comp hmI
  have hlint : ∫⁻ v, ENNReal.ofReal (f v) ∂twoSidedIID μ ≤ ENNReal.ofReal (4 * (p : ℝ) / q) := by
    rw [show (fun v ↦ ENNReal.ofReal (f v)) = fun v ↦ (p : ℝ≥0∞) *
        ((2 ^ algo3StopIter p (tildeG V p) b (tildeYEmpty V p) v : ℕ) : ℝ≥0∞) from
      funext fun v ↦ by rw [hf_eq v, ENNReal.ofReal_mul (Nat.cast_nonneg p)]; norm_cast,
      lintegral_const_mul (p : ℝ≥0∞) hm2]
    exact (mul_le_mul_right hpow_lint _).trans_eq (by
      rw [show (p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) by simp,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg p)]; ring_nf)
  exact integrable_integral_le_of_lintegral_le (twoSidedIID μ) hf_meas
    (fun v ↦ by change 0 ≤ f v; rw [hf_eq v]; positivity) (by positivity) hlint

/-- General iteration-count bound for Algorithm 3: `I` is integrable and
`E[I] ≤ 1 - Real.log (q^{p,μ}) / Real.log 2`. -/
theorem algo3StopIter_integral_le [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (p : ℕ) (μ : Measure V) [IsProbabilityMeasure μ] :
    let b := strongSynchroEnum G p
    Integrable (fun v ↦ (algo3StopIter p (tildeG V p) b (tildeYEmpty V p) v : ℝ))
        (twoSidedIID μ) ∧
      ∫ v, (algo3StopIter p (tildeG V p) b (tildeYEmpty V p) v : ℝ) ∂twoSidedIID μ ≤
        1 - Real.log (strongSynchroProb G p μ) / Real.log 2 := by
  intro b; have hmI := measurable_algo3StopIter
    (measurable_of_countable (f := Function.uncurry (tildeG V p))) p b (tildeYEmpty V p)
  let q : ℝ := strongSynchroProb G p μ
  have hq_pos := strongSynchroProb_pos G p μ; have hq_le1 := strongSynchroProb_le_one G p μ
  have hrhs_nn : 0 ≤ -Real.log q / Real.log 2 :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hq_pos.le hq_le1)) (Real.log_pos (by norm_num)).le
  have h1 := lintegral_algo3StopIter_tail_le G p μ (fun m ↦ (m : ℝ≥0∞)) (fun _ ↦ (1 : ℝ≥0∞))
    fun m hm ↦ by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_one]
      conv_lhs => rw [show m = 1 + (m - 1) by omega]; simp only [Nat.cast_add, Nat.cast_one]
  simp only [one_mul, Nat.cast_one] at h1
  have hlint : ∫⁻ v, ENNReal.ofReal (algo3StopIter p (tildeG V p) b (tildeYEmpty V p) v : ℝ)
      ∂twoSidedIID μ ≤ ENNReal.ofReal (1 - Real.log q / Real.log 2) := by
    rw [show (fun v ↦ ENNReal.ofReal (algo3StopIter p (tildeG V p) b (tildeYEmpty V p) v : ℝ)) =
        fun v ↦ (algo3StopIter p (tildeG V p) b (tildeYEmpty V p) v : ℝ≥0∞) from
      funext fun _ ↦ by simp]
    refine h1.trans ((add_le_add_right
      (tsum_pow_two_pow_le_neg_log (sub_nonneg.mpr hq_le1) (by linarith)) 1).trans_eq ?_)
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, show 1 - (1 - q) = q by ring,
      ← ENNReal.ofReal_add zero_le_one hrhs_nn]; ring_nf
  exact integrable_integral_le_of_lintegral_le (twoSidedIID μ)
    ((measurable_of_countable _).comp hmI) (fun _ ↦ Nat.cast_nonneg _)
    (by rw [neg_div] at hrhs_nn; linarith) hlint

/-- **Exact iteration bound of Corollary 2 (`cor:borneNunif`, L1110-1115)**: for uniform `μ` on
a finite nonempty graph `G` of size `n`, `E[I] ≤ 1 + (2p log n - log N(G, p)) / log 2`. -/
theorem cor_borneNunif_iter [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : ℕ) :
    let μ : Measure V := (Fintype.card V : ℝ≥0∞)⁻¹ • Measure.count
    let b := strongSynchroEnum G p
    ∫ v, (algo3StopIter p (tildeG V p) b (tildeYEmpty V p) v : ℝ) ∂twoSidedIID μ ≤
      1 + (2 * (p : ℝ) * Real.log (Fintype.card V) - Real.log (strongSynchroCount G p)) /
        Real.log 2 := by
  intro μ b; have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniform
  have hbound := (algo3StopIter_integral_le G p μ).2
  rw [strongSynchroProb_uniform G p,
    Real.log_div (by exact_mod_cast (strongSynchroCount_pos G p).ne')
      (pow_pos (by exact_mod_cast Fintype.card_pos (α := V)) _).ne', Real.log_pow] at hbound
  push_cast at hbound; exact hbound.trans_eq (by ring)

/-- **Repaired Corollary 2 (`cor:borneNunif`, L1110-1115)**: for uniform `μ` on finite nonempty
`G` of size `n`, both `E[-T] ≤ 4 * p * n ^ (2 * p) / N(G, p)` and
`E[I] ≤ 1 + (2p log n - log N(G, p)) / log 2` hold. -/
theorem cor_borneNunif_repaired [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : ℕ) :
    let μ : Measure V := (Fintype.card V : ℝ≥0∞)⁻¹ • Measure.count
    let b := strongSynchroEnum G p
    ∫ v, ((-algo3StartTime p (tildeG V p) b (tildeYEmpty V p) v : ℤ) : ℝ) ∂twoSidedIID μ ≤
        4 * (p : ℝ) * (Fintype.card V : ℝ) ^ (2 * p) / (strongSynchroCount G p : ℝ) ∧
      ∫ v, (algo3StopIter p (tildeG V p) b (tildeYEmpty V p) v : ℝ) ∂twoSidedIID μ ≤
        1 + (2 * (p : ℝ) * Real.log (Fintype.card V) - Real.log (strongSynchroCount G p)) /
          Real.log 2 := by
  intro μ b; have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniform
  have hwait := (prop_saul_repaired G p μ).2
  rw [strongSynchroProb_uniform G p] at hwait
  exact ⟨by simpa only [div_div_eq_mul_div] using hwait, cor_borneNunif_iter G p⟩

end EfficiencyBounds

section EfficiencyCounterexamples

private lemma algo3StartTime_lower_bound_p2 {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) (μ : Measure V)
    [IsProbabilityMeasure μ] :
    let b := strongSynchroEnum G 2
    (4 : ℝ) + 4 * (1 - strongSynchroProb G 2 μ) +
        8 * (twoSidedIID μ).real {v | ¬ Algo3HitsAt 2 (tildeG V 2) b (tildeYEmpty V 2) v 1} ≤
      ∫ v, ((-algo3StartTime 2 (tildeG V 2) b (tildeYEmpty V 2) v : ℤ) : ℝ) ∂twoSidedIID μ := by
  intro b; let I := algo3StopIter 2 (tildeG V 2) b (tildeYEmpty V 2)
  have hg : Measurable (Function.uncurry (tildeG V 2)) := measurable_of_countable _
  have hae3 : ∀ᵐ v ∂twoSidedIID μ, Algo3Terminates 2 (tildeG V 2) b (tildeYEmpty V 2) v :=
    ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_algo3Terminates hg 2 b _)).mpr
      (twoSidedIID_algo3Terminates_eq_one hg 2 μ
        (exists_strongSynchroEnum_hittingSteps_lt_top G 2 μ)))
  let A₁ : Set (ℤ → V) := {v | ¬ Algo3HitsAt 2 (tildeG V 2) b (tildeYEmpty V 2) v 0}
  let A₂ : Set (ℤ → V) := {v | ¬ Algo3HitsAt 2 (tildeG V 2) b (tildeYEmpty V 2) v 1}
  have hA₁m : MeasurableSet A₁ := (measurableSet_algo3HitsAt hg 2 b _ 0).compl
  have hA₂m : MeasurableSet A₂ := (measurableSet_algo3HitsAt hg 2 b _ 1).compl
  let lower : (ℤ → V) → ℝ :=
    fun v ↦ 4 + A₁.indicator (fun _ ↦ (4 : ℝ)) v + A₂.indicator (fun _ ↦ (8 : ℝ)) v
  let h4 := integrable_const (μ := twoSidedIID μ) (4 : ℝ)
  let hA1 := h4.indicator hA₁m
  let hA2 := (integrable_const (μ := twoSidedIID μ) (8 : ℝ)).indicator hA₂m
  have hle_ae : ∀ᵐ v ∂twoSidedIID μ,
      lower v ≤ ((-algo3StartTime 2 (tildeG V 2) b (tildeYEmpty V 2) v : ℤ) : ℝ) := by
    filter_upwards [hae3] with v hv
    rw [show ((-algo3StartTime 2 (tildeG V 2) b (tildeYEmpty V 2) v : ℤ) : ℝ) =
      2 * (2 : ℝ) ^ (I v) by simp [algo3StartTime_def, I]]
    by_cases hv1 : v ∈ A₁
    · have hI1 := lt_algo3StopIter_of_not_hitsAt hv (n := 1) fun k hk ↦
        (show k = 0 by omega) ▸ hv1
      by_cases hv2 : v ∈ A₂
      · have hI2 := lt_algo3StopIter_of_not_hitsAt hv (n := 2) fun k hk ↦ by
          rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> assumption
        simp only [lower, Set.indicator_of_mem hv1, Set.indicator_of_mem hv2]
        linarith [(show (8 : ℝ) = 2 ^ 3 by norm_num).trans_le
          (pow_le_pow_right₀ (by norm_num) hI2)]
      · simp only [lower, Set.indicator_of_mem hv1, Set.indicator_of_notMem hv2, add_zero]
        linarith [(show (4 : ℝ) = 2 ^ 2 by norm_num).trans_le
          (pow_le_pow_right₀ (by norm_num) hI1)]
    · have hv2 : v ∉ A₂ := fun h ↦ h (algo3HitsAt_tildeG_mono G 2 v (by omega) (not_not.mp hv1))
      simp only [lower, Set.indicator_of_notMem hv1, Set.indicator_of_notMem hv2, add_zero]
      linarith [(pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num)
        (one_le_algo3StopIter 2 (tildeG V 2) b (tildeYEmpty V 2) v))]
  have hA₁_prob : (twoSidedIID μ).real A₁ = 1 - strongSynchroProb G 2 μ := by
    have hA₁c : {v | Algo3HitsAt 2 (tildeG V 2) b (tildeYEmpty V 2) v 0} =
        shiftℤ (-4) ⁻¹' {v : ℤ → V | IsStronglySynchronizing G 2
          (List.ofFn fun j : Fin (2 * 2) ↦ v (j.1 : ℤ))} := by
      have hfn : ∀ v : ℤ → V, (List.ofFn fun j : Fin (2 * 2) ↦
            v (-(↑(2 : ℕ) * 2 ^ (0 + 1) : ℤ) + ((0 : ℕ) : ℤ) + (j.1 : ℤ))) =
            List.ofFn fun j : Fin (2 * 2) ↦ v ((j.1 : ℤ) + -4) := fun v ↦
        congrArg List.ofFn (funext fun j ↦ congrArg v (by push_cast; ring))
      ext v; dsimp only [b]; simp only [Set.mem_preimage, Set.mem_ofPred_eq, shiftℤ_apply]
      rw [algo3HitsAt_tildeG_iff]
      exact ⟨fun ⟨t, ht, hs⟩ ↦ by
        obtain rfl : t = 0 := by norm_num at ht; omega
        exact hfn v ▸ hs, fun hs ↦ ⟨0, by norm_num, (hfn v).symm ▸ hs⟩⟩
    have hSm : MeasurableSet {v : ℤ → V | IsStronglySynchronizing G 2
        (List.ofFn fun j : Fin (2 * 2) ↦ v (j.1 : ℤ))} :=
      (MeasurableSet.of_discrete (s := {w : Fin (2 * 2) → V |
        IsStronglySynchronizing G 2 (List.ofFn w)})).preimage
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    rw [show A₁ = {v | Algo3HitsAt 2 (tildeG V 2) b (tildeYEmpty V 2) v 0}ᶜ from rfl,
      Measure.real_def, prob_compl_eq_one_sub (measurableSet_algo3HitsAt hg 2 b _ 0), hA₁c,
      ← Measure.map_apply (measurable_shiftℤ (-4)) hSm, (measurePreserving_shiftℤ μ (-4)).map_eq,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← Measure.real_def, ← strongSynchroProb_def]
  have hint_lower : ∫ v, lower v ∂twoSidedIID μ =
      4 + 4 * (1 - strongSynchroProb G 2 μ) + 8 * (twoSidedIID μ).real A₂ := by
    dsimp only [lower]
    rw [integral_add (f := fun v ↦ 4 + A₁.indicator (fun _ ↦ (4 : ℝ)) v)
        (g := A₂.indicator (fun _ ↦ (8 : ℝ))) (h4.add hA1) hA2,
      integral_add (f := fun _ ↦ (4 : ℝ)) (g := A₁.indicator (fun _ ↦ (4 : ℝ))) h4 hA1,
      integral_const, probReal_univ, one_smul, integral_indicator_const _ hA₁m,
      integral_indicator_const _ hA₂m, smul_eq_mul, smul_eq_mul, hA₁_prob]; ring
  exact hint_lower ▸ integral_mono_ae ((h4.add hA1).add hA2) (prop_saul_repaired G 2 μ).1 hle_ae

private def noConst4At (k t : ℕ) : Bool :=
  let b0 := k.testBit t
  !((b0 == k.testBit (t + 1)) && (b0 == k.testBit (t + 2)) && (b0 == k.testBit (t + 3)))

private def noConst4Mask (k : ℕ) : Bool :=
  noConst4At k 0 && noConst4At k 1 && noConst4At k 2 && noConst4At k 3 && noConst4At k 4

private def bitProdWeight (tVal fVal k : ℕ) : ℕ :=
  ∏ j : Fin 8, if k.testBit j.1 then tVal else fVal

private lemma sum_prod_bitProdWeight {V : Type*} [MeasurableSpace V] (μ : Measure V) (v₀ : V)
    (masks : Finset ℕ) (tVal fVal : ℕ) (c : ℝ≥0∞) (ht : μ {v₀} = (tVal : ℝ≥0∞) * c)
    (hf : μ {v₀}ᶜ = (fVal : ℝ≥0∞) * c) :
    (∑ k ∈ masks, ∏ j : Fin 8, μ (if k.testBit j.1 then ({v₀} : Set V) else {v₀}ᶜ)) =
      ((∑ k ∈ masks, bitProdWeight tVal fVal k : ℕ) : ℝ≥0∞) * c ^ 8 := by
  have hterm : ∀ k ∈ masks,
      (∏ j : Fin 8, μ (if k.testBit j.1 then ({v₀} : Set V) else {v₀}ᶜ)) =
        (bitProdWeight tVal fVal k : ℝ≥0∞) * c ^ 8 := fun k _ ↦ by
    have hprod : (∏ j : Fin 8, μ (if k.testBit j.1 then ({v₀} : Set V) else {v₀}ᶜ)) =
        ∏ j : Fin 8, ((if k.testBit j.1 then tVal else fVal : ℕ) : ℝ≥0∞) * c :=
      Finset.prod_congr rfl fun j _ ↦ by cases k.testBit j.1 <;> simp [ht, hf]
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      bitProdWeight, Nat.cast_prod]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum]

private lemma twoSidedIID_noConst4_le {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (μ : Measure V) [IsProbabilityMeasure μ]
    (v₀ : V) (hG : ∀ w : Fin 4 → V, IsStronglySynchronizing G 2 (List.ofFn w) →
      (∀ i, w i = v₀) ∨ (∀ i, w i ≠ v₀))
    (masks : Finset ℕ) (hm : ∀ k ∈ masks, k < 256 ∧ noConst4Mask k = true) :
    (∑ k ∈ masks, ∏ j : Fin 8, μ (if k.testBit j.1 then ({v₀} : Set V) else {v₀}ᶜ)).toReal ≤
      (twoSidedIID μ).real {v | ¬ Algo3HitsAt 2 (tildeG V 2)
        (strongSynchroEnum G 2) (tildeYEmpty V 2) v 1} := by
  let cyl : ℕ → Set (ℤ → V) := fun k ↦ {v : ℤ → V | ∀ j : Fin 8,
    v ((-8 : ℤ) + (j.1 : ℤ)) ∈ (if k.testBit j.1 then ({v₀} : Set V) else {v₀}ᶜ)}
  have hsub : (⋃ k ∈ masks, cyl k) ⊆ {v | ¬ Algo3HitsAt 2 (tildeG V 2)
      (strongSynchroEnum G 2) (tildeYEmpty V 2) v 1} := by
    intro v hv; rcases Set.mem_iUnion₂.mp hv with ⟨k, hk, hvk⟩; have hnc := (hm k hk).2
    simp only [Set.mem_ofPred_eq, algo3HitsAt_tildeG_iff, not_exists, not_and]; intro t ht hs
    norm_num at ht
    rw [show (List.ofFn fun j : Fin 4 ↦ v (-(↑(2 : ℕ) * 2 ^ (1 + 1) : ℤ) + (t : ℤ) +
        (j.1 : ℤ))) = List.ofFn fun j : Fin 4 ↦ v ((-8 : ℤ) + (t : ℤ) + (j.1 : ℤ)) from
      by congr 1] at hs
    have hbit : ∀ i : ℕ, i < 4 → (v ((-8 : ℤ) + (t : ℤ) + (i : ℤ)) = v₀ ↔
        k.testBit (t + i) = true) := fun i hi ↦ by
      have hvj := hvk ⟨t + i, by omega⟩
      rw [show (-8 : ℤ) + (t : ℤ) + (i : ℤ) = (-8 : ℤ) + ((t + i : ℕ) : ℤ) by push_cast; ring]
      cases hb : k.testBit (t + i) <;>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff,
          iff_true, iff_false, ne_eq] at hvj ⊢ <;>
        exact hvj
    have hnc_t : noConst4At k t = true := by
      simp only [noConst4Mask, Bool.and_eq_true] at hnc
      rcases show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega with
        rfl | rfl | rfl | rfl | rfl <;> tauto
    simp only [noConst4At, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnc_t
    rcases hG _ hs with hall | hall
    · have hb : ∀ i < 4, k.testBit (t + i) = true := fun i hi ↦ (hbit i hi).mp (hall ⟨i, hi⟩)
      have h0 : k.testBit t = true := by simpa using hb 0 (by omega)
      simp [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)] at hnc_t
    · have hb : ∀ i < 4, k.testBit (t + i) = false :=
        fun i hi ↦ Bool.eq_false_iff.mpr fun h ↦ hall ⟨i, hi⟩ ((hbit i hi).mpr h)
      have h0 : k.testBit t = false := by simpa using hb 0 (by omega)
      simp [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)] at hnc_t
  have hdisj : Set.PairwiseDisjoint (masks : Set ℕ) cyl := fun k₁ hk₁ k₂ hk₂ hne ↦
    Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (Nat.eq_of_testBit_eq fun i ↦ by
      by_cases hi : i < 8
      · have h1 := hv₁ ⟨i, hi⟩; have h2 := hv₂ ⟨i, hi⟩
        cases hb1 : k₁.testBit i <;> cases hb2 : k₂.testBit i <;>
          simp_all [Set.mem_compl_iff, Set.mem_singleton_iff]
      · have hpow : 256 ≤ 2 ^ i :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi))
        rw [Nat.testBit_lt_two_pow ((hm k₁ hk₁).1.trans_le hpow),
          Nat.testBit_lt_two_pow ((hm k₂ hk₂).1.trans_le hpow)])
  have hle := measure_mono (μ := twoSidedIID μ) hsub
  rw [measure_biUnion_finset hdisj (fun k _ ↦ by
      rw [show cyl k = ⋂ j : Fin 8, (fun v : ℤ → V ↦ v ((-8 : ℤ) + (j.1 : ℤ))) ⁻¹'
        (if k.testBit j.1 then ({v₀} : Set V) else {v₀}ᶜ) by ext v; simp [cyl]]
      exact MeasurableSet.iInter fun _ ↦
        MeasurableSet.of_discrete.preimage (measurable_pi_apply _)),
    Finset.sum_congr rfl fun _ _ ↦
      twoSidedIID_cylinder μ (-8) 8 _ (fun _ ↦ MeasurableSet.of_discrete)] at hle
  rw [Measure.real_def]; exact ENNReal.toReal_mono (measure_ne_top _ _) hle

/-- Biased probability distribution on `Fin 2` with `μ {0} = 49 / 50` and `μ {1} = 1 / 50`. -/
noncomputable def k2BiasedMeasure : Measure (Fin 2) :=
  (49 / 50 : ℝ≥0∞) • Measure.dirac 0 + (1 / 50 : ℝ≥0∞) • Measure.dirac 1

/-- `k2BiasedMeasure` is a probability measure on `Fin 2`. -/
theorem isProbabilityMeasure_k2BiasedMeasure : IsProbabilityMeasure k2BiasedMeasure := by
  refine ⟨?_⟩
  simp only [k2BiasedMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.add_div, show (49 : ℝ≥0∞) + 1 = 50 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private lemma k2_strongSynchro_iff (w : Fin 4 → Fin 2) :
    IsStronglySynchronizing (⊤ : SimpleGraph (Fin 2)) 2 (List.ofFn w) ↔
      w = (fun _ ↦ 0) ∨ w = (fun _ ↦ 1) := by
  constructor
  · intro h; rw [isStronglySynchronizing_iff] at h
    have hadj : ∀ (i : Fin 2) (j : Fin (i.1 + 1)) (hi : i.1 < 4) (hj : 2 + j.1 < 4),
        w ⟨i.1, hi⟩ = w ⟨2 + j.1, hj⟩ := fun i j _ _ ↦ by
      have h2 := h.2 i j (by simp; omega) (by simp; omega)
      rw [List.getElem_ofFn, List.getElem_ofFn] at h2; simpa using h2
    have h02 := hadj 0 0 (by omega) (by omega); have h12 := hadj 1 0 (by omega) (by omega)
    have h13 := hadj 1 1 (by omega) (by omega)
    have hfin : w 0 = 0 ∨ w 0 = 1 :=
      (by have := (w 0).2; omega : (w 0).1 = 0 ∨ (w 0).1 = 1).imp Fin.ext Fin.ext
    rcases hfin with hw0 | hw0 <;> [left; right] <;>
      (funext i; fin_cases i; exact hw0; exact h12.trans (h02.symm.trans hw0)
       exact h02.symm.trans hw0; exact h13.symm.trans (h12.trans (h02.symm.trans hw0)))
  · rintro (rfl | rfl) <;> exact (isStronglySynchronizing_iff _ _ _).mpr
      ⟨by simp, fun i j _ _ ↦ by fin_cases i <;> fin_cases j <;> simp⟩

private def k2Masks : Finset ℕ :=
  ([238, 237, 221, 235, 219, 187, 231, 215, 183, 119] : List ℕ).toFinset

/-- **Counterexample 1 (`not_prop_saul`, refuting literal Proposition 5, L1051-1059)**:
on `K_2` (`⊤ : SimpleGraph (Fin 2)`), `p = 2`, with `μ = k2BiasedMeasure` (`μ {0} = 49/50`),
`E[-T] > 2p / q^{p,μ}` (`≈ 4.33887 > 4.33666`). -/
theorem not_prop_saul :
    IsProbabilityMeasure k2BiasedMeasure ∧
      2 * (2 : ℝ) / strongSynchroProb (⊤ : SimpleGraph (Fin 2)) 2 k2BiasedMeasure <
        ∫ v, ((-algo3StartTime 2 (tildeG (Fin 2) 2)
            (strongSynchroEnum (⊤ : SimpleGraph (Fin 2)) 2) (tildeYEmpty (Fin 2) 2) v : ℤ) : ℝ)
          ∂twoSidedIID k2BiasedMeasure := by
  have hk2_prob : IsProbabilityMeasure k2BiasedMeasure := isProbabilityMeasure_k2BiasedMeasure
  refine ⟨hk2_prob, ?_⟩
  have h0 : k2BiasedMeasure {0} = (49 : ℕ) * (50 : ℝ≥0∞)⁻¹ := by
    simp [k2BiasedMeasure, div_eq_mul_inv]
  have h1 : k2BiasedMeasure {1} = (1 : ℕ) * (50 : ℝ≥0∞)⁻¹ := by
    simp [k2BiasedMeasure, div_eq_mul_inv]
  have hq : strongSynchroProb (⊤ : SimpleGraph (Fin 2)) 2 k2BiasedMeasure =
      (49 / 50 : ℝ) ^ 4 + (1 / 50 : ℝ) ^ 4 := by
    classical
    rw [strongSynchroProb_def, Measure.real_def,
      twoSidedIID_window_strongSynchro (⊤ : SimpleGraph (Fin 2)) 2 k2BiasedMeasure]
    have hfilt : @Finset.filter _ (fun w : Fin 4 → Fin 2 ↦
        IsStronglySynchronizing (⊤ : SimpleGraph (Fin 2)) 2 (List.ofFn w))
        (Classical.decPred _) Finset.univ = {(fun _ ↦ 0), (fun _ ↦ 1)} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, k2_strongSynchro_iff]
    rw [hfilt, Finset.sum_pair (by intro h; exact absurd (congr_fun h 0) (by decide))]
    simp only [h0, h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul]; simp [div_eq_mul_inv]
  have h0c : ({0}ᶜ : Set (Fin 2)) = {1} := by ext x; fin_cases x <;> simp
  have hbase := twoSidedIID_noConst4_le (⊤ : SimpleGraph (Fin 2)) k2BiasedMeasure 0
    (fun w hw ↦ ((k2_strongSynchro_iff w).mp hw).imp (fun h _ ↦ by rw [h])
      (fun h _ ↦ by rw [h]; exact (by decide : (1 : Fin 2) ≠ 0))) k2Masks (by decide)
  rw [sum_prod_bitProdWeight k2BiasedMeasure 0 k2Masks 49 1 (50 : ℝ≥0∞)⁻¹ h0 (h0c ▸ h1),
    show (∑ k ∈ k2Masks, bitProdWeight 49 1 k) = 10 * 49 ^ 6 by decide] at hbase
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat] at hbase
  have hlow := algo3StartTime_lower_bound_p2 (⊤ : SimpleGraph (Fin 2)) k2BiasedMeasure
  rw [hq] at hlow ⊢; linarith [show 2 * (2 : ℝ) / ((49 / 50 : ℝ) ^ 4 + (1 / 50 : ℝ) ^ 4) <
    4 + 4 * (1 - ((49 / 50 : ℝ) ^ 4 + (1 / 50 : ℝ) ^ 4)) +
      8 * (10 * ((49 / 50 : ℝ) ^ 6 * (1 / 50 : ℝ) ^ 2)) by norm_num,
    show 10 * ((49 / 50 : ℝ) ^ 6 * (1 / 50 : ℝ) ^ 2) = 10 * 49 ^ 6 * (50 : ℝ)⁻¹ ^ 8 by norm_num]

/-- Star graph `K_{1,19}` on `Fin 20` with hub `0` adjacent to every leaf `1..19`. -/
@[expose] def starGraph19 : SimpleGraph (Fin 20) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

/-- Uniform probability measure on `Fin 20`. -/
noncomputable def uniformFin20 : Measure (Fin 20) := (20 : ℝ≥0∞)⁻¹ • Measure.count

/-- `uniformFin20` is a probability measure on `Fin 20`. -/
theorem isProbabilityMeasure_uniformFin20 : IsProbabilityMeasure uniformFin20 := by
  simpa only [uniformFin20, Fintype.card_fin, Nat.cast_ofNat] using
    (isProbabilityMeasure_uniform (V := Fin 20))

private lemma starGraph19_strongSynchro_iff (w : Fin 4 → Fin 20) :
    IsStronglySynchronizing starGraph19 2 (List.ofFn w) ↔
      (∀ i : Fin 4, w i = 0) ∨ (∀ i : Fin 4, w i ≠ 0) := by
  constructor
  · intro h; rw [isStronglySynchronizing_iff] at h
    have hadj : ∀ (i : Fin 2) (j : Fin (i.1 + 1)) (hi : i.1 < 4) (hj : 2 + j.1 < 4),
        w ⟨i.1, hi⟩ = 0 ↔ w ⟨2 + j.1, hj⟩ = 0 := fun i j _ _ ↦ by
      have h2 := h.2 i j (by simp; omega) (by simp; omega)
      simp only [List.getElem_ofFn, starGraph19, not_or, not_and_or, not_not] at h2; tauto
    have h02 := hadj 0 0 (by omega) (by omega); have h12 := hadj 1 0 (by omega) (by omega)
    have h13 := hadj 1 1 (by omega) (by omega)
    by_cases h0 : w 0 = 0
    · left; intro i; fin_cases i <;> tauto
    · right; intro i; fin_cases i <;> tauto
  · intro h; rw [isStronglySynchronizing_iff]; refine ⟨by simp, fun i j _ _ ↦ ?_⟩
    simp only [List.getElem_ofFn, starGraph19]
    rcases h with hall0 | hallne
    · simp [hall0 ⟨i.1, by omega⟩, hall0 ⟨2 + j.1, by omega⟩]
    · simp [hallne ⟨i.1, by omega⟩, hallne ⟨2 + j.1, by omega⟩]

/-- Exact strongly synchronizing word count `N(K_{1,19}, 2) = 19^4 + 1 = 130322`. -/
theorem strongSynchroCount_starGraph19 : strongSynchroCount starGraph19 2 = 130322 := by
  classical
  have heq : @Finset.filter _ (fun w : Fin (2 * 2) → Fin 20 ↦
      IsStronglySynchronizing starGraph19 2 (List.ofFn w)) (Classical.decPred _) Finset.univ =
      {(fun _ : Fin (2 * 2) ↦ (0 : Fin 20))} ∪
        Fintype.piFinset (fun _ : Fin (2 * 2) ↦ Finset.univ.erase (0 : Fin 20)) := by
    ext w
    have hw := starGraph19_strongSynchro_iff (fun i : Fin 4 ↦ w ⟨i.1, by omega⟩)
    rw [show List.ofFn (fun i : Fin 4 ↦ w ⟨i.1, by omega⟩) = List.ofFn w from
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw, Finset.mem_union,
      Finset.mem_singleton, Fintype.mem_piFinset, Finset.mem_erase, and_true, funext_iff]
  rw [strongSynchroCount_eq_card_pi, heq, Finset.card_union_of_disjoint]
  · rw [Finset.card_singleton, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]; norm_num
  · rw [Finset.disjoint_singleton_left, Fintype.mem_piFinset]; intro h
    exact (Finset.mem_erase.mp (h 0)).1 rfl

private def bitTreeSum : ℕ → ℕ → ℕ
  | 0, acc => if noConst4Mask acc then bitProdWeight 1 19 acc else 0
  | d + 1, acc => bitTreeSum d (2 * acc) + bitTreeSum d (2 * acc + 1)

private lemma bitTreeSum_eq (d acc : ℕ) :
    bitTreeSum d acc = ∑ r ∈ Finset.range (2 ^ d),
      if noConst4Mask (2 ^ d * acc + r) then bitProdWeight 1 19 (2 ^ d * acc + r) else 0 := by
  induction d generalizing acc with
  | zero => simp [bitTreeSum]
  | succ d ih =>
    rw [bitTreeSum, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by ring_nf

private lemma sum_noConst4Mask_weight :
    (∑ k ∈ (Finset.range 256).filter (fun k ↦ noConst4Mask k = true), bitProdWeight 1 19 k) =
      577860642 := by
  have h2 := bitTreeSum_eq 8 0
  simp only [zero_add, mul_zero, show 2 ^ 8 = 256 by norm_num] at h2
  rw [Finset.sum_filter, ← h2]; decide

/-- **Counterexample 2 (`not_cor_borneNunif_waitTime`, refuting literal Corollary 2 wait-time
bound, L1110-1115)**: on the star graph `K_{1,19}` (`starGraph19`) with `p = 2` and uniform `μ`,
`N(K_{1,19}, 2) = 130322` and `E[-T] > 2p * 20^4 / N(K_{1,19}, 2)` (`≈ 4.92253 > 4.91091`). -/
theorem not_cor_borneNunif_waitTime :
    IsProbabilityMeasure uniformFin20 ∧
      strongSynchroCount starGraph19 2 = 130322 ∧
      2 * (2 : ℝ) * (Fintype.card (Fin 20) : ℝ) ^ (2 * 2) /
          (strongSynchroCount starGraph19 2 : ℝ) <
        ∫ v, ((-algo3StartTime 2 (tildeG (Fin 20) 2)
            (strongSynchroEnum starGraph19 2) (tildeYEmpty (Fin 20) 2) v : ℤ) : ℝ)
          ∂twoSidedIID uniformFin20 := by
  have hprob : IsProbabilityMeasure uniformFin20 := isProbabilityMeasure_uniformFin20
  refine ⟨hprob, strongSynchroCount_starGraph19, ?_⟩
  have hq : strongSynchroProb starGraph19 2 uniformFin20 = (130322 : ℝ) / (20 : ℝ) ^ 4 := by
    have hu := strongSynchroProb_uniform starGraph19 2
    change strongSynchroProb starGraph19 2 uniformFin20 =
      (strongSynchroCount starGraph19 2 : ℝ) / (Fintype.card (Fin 20) : ℝ) ^ (2 * 2) at hu
    rw [hu, strongSynchroCount_starGraph19, Fintype.card_fin]; norm_num
  let masks : Finset ℕ := (Finset.range 256).filter (fun k ↦ noConst4Mask k = true)
  have hmu0 : uniformFin20 ({0} : Set (Fin 20)) = (1 : ℕ) * (20 : ℝ≥0∞)⁻¹ := by simp [uniformFin20]
  have hmu0c : uniformFin20 ({0}ᶜ : Set (Fin 20)) = (19 : ℕ) * (20 : ℝ≥0∞)⁻¹ := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton _), hmu0, Nat.cast_one, one_mul,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_sub_of_le (by simp) (by finiteness), ENNReal.toReal_one,
      ENNReal.toReal_mul, ENNReal.toReal_inv]; norm_num
  have hbase := twoSidedIID_noConst4_le starGraph19 uniformFin20 0
    (fun w hw ↦ (starGraph19_strongSynchro_iff w).mp hw) masks
    (fun k hk ↦ ⟨Finset.mem_range.mp (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩)
  rw [sum_prod_bitProdWeight uniformFin20 0 masks 1 19 (20 : ℝ≥0∞)⁻¹ hmu0 hmu0c,
    sum_noConst4Mask_weight, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow, ← div_eq_mul_inv] at hbase
  have hlow := algo3StartTime_lower_bound_p2 starGraph19 uniformFin20
  rw [hq] at hlow; conv_lhs => rw [strongSynchroCount_starGraph19, Fintype.card_fin]
  linarith [show 2 * (2 : ℝ) * (20 : ℝ) ^ (2 * 2) / (130322 : ℝ) <
    4 + 4 * (1 - (130322 : ℝ) / (20 : ℝ) ^ 4) + 8 * ((577860642 : ℝ) / (20 : ℝ) ^ 8) by norm_num]

end EfficiencyCounterexamples

end Papers.arxiv_2202_09341
