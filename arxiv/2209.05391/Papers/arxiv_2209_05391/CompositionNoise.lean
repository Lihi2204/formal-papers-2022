module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v2,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05391.WalshCircuit311

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Composed Circuit Output Error Formulas and Threshold Comparisons

Formalizes exact composition formulas and shared threshold equalities for `(greedySchedule
circuit913).toNoisyOps` (at all noise parameters) and for `(greedySchedule circuit511).toNoisyOps`
and `(greedySchedule circuit712).toNoisyOps` (at `pI = 0`), together with the strict lower
threshold separation at `(pI, pC, pT) = (0.001, 0.003, 0.003)`.

## Main declarations

- `Papers.«arxiv-2209.05391».pOut_circuit913_eq_comp`,
  `Papers.«arxiv-2209.05391».lowerThreshold_circuit913_eq`
- `Papers.«arxiv-2209.05391».pOut_circuit511_exact`,
  `Papers.«arxiv-2209.05391».pOut_circuit511_zero_idle`,
  `Papers.«arxiv-2209.05391».lowerThreshold_circuit511_zero_idle`
- `Papers.«arxiv-2209.05391».pOut_circuit712_exact`,
  `Papers.«arxiv-2209.05391».pOut_circuit712_zero_idle`,
  `Papers.«arxiv-2209.05391».lowerThreshold_circuit712_zero_idle`
- `Papers.«arxiv-2209.05391».lowerThreshold_circuit311_lt_circuit511_and_circuit712`

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 2.2 (`line 327`): composed `(5, 1, 1)`, `(7, 1, 2)`, and `(9, 1, 3)` circuits.
  - Section 4.1 (`line 826`): threshold comparison between `(3, 1, 1)` and `(5, 1, 1)`,
    `(7, 1, 2)`, `(9, 1, 3)`.

## Source notes

- At `purification.tex:826`, the paper writes that `(5, 1, 1)`, `(7, 1, 2)`, and `(9, 1, 3)` have
  the same thresholds as `(3, 1, 1)`. Under `pI = 0` all three agree identically
  (`lowerThreshold_circuit511_zero_idle`, `lowerThreshold_circuit712_zero_idle`,
  `lowerThreshold_circuit913_eq`), and `(9, 1, 3)` agrees for all `pI ∈ [0, 1]`; at positive idle
  noise `(pI, pC, pT) = (0.001, 0.003, 0.003)`, however, unpurified stage-1 wires in `(5, 1, 1)`
  and `(7, 1, 2)` accumulate idle errors and strictly increase the lower threshold
  (`lowerThreshold_circuit311_lt_circuit511_and_circuit712`).
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### Exact composition for `circuit913`, `circuit511`, `circuit712`, and threshold separation -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ a : ZMod 2, f a = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma unit_prod_le_one {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv1 : v ≤ 1) :
    u * v ≤ 1 :=
  (mul_le_of_le_one_right hu0 hv1).trans hu1

private lemma greedySchedule_circuit311_rounds :
    (greedySchedule circuit311).rounds =
      [ [Gate.cnot 0 1 (by decide)],
        [Gate.cnot 0 2 (by decide)],
        [Gate.toffoli 1 2 0 (by decide) (by decide) (by decide)] ] := rfl

private lemma toNoisyOps_circuit311_eq :
    (greedySchedule circuit311).toNoisyOps =
      [ .gate (.cnot 0 1 (by decide)), .idle 2,
        .gate (.cnot 0 2 (by decide)), .idle 1,
        .gate (.toffoli 1 2 0 (by decide) (by decide) (by decide)) ] := by
  rw [ParallelSchedule.toNoisyOps_def, greedySchedule_circuit311_rounds]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    roundToNoisyOps_def]
  rw [show (Finset.univ.filter fun q : Fin 3 ↦ q ∉ ([Gate.cnot (0 : Fin 3) 1 (by decide)].foldr
      (fun g s ↦ g.support ∪ s) ∅)) = {2} by decide,
    show (Finset.univ.filter fun q : Fin 3 ↦ q ∉ ([Gate.cnot (0 : Fin 3) 2 (by decide)].foldr
      (fun g s ↦ g.support ∪ s) ∅)) = {1} by decide,
    show (Finset.univ.filter fun q : Fin 3 ↦ q ∉ ([Gate.toffoli (1 : Fin 3) 2 0 (by decide)
      (by decide) (by decide)].foldr (fun g s ↦ g.support ∪ s) ∅)) = ∅ by decide]
  simp

private def gateBeq {ι : Type*} [DecidableEq ι] : Gate ι → Gate ι → Bool
  | .cnot c₁ t₁ _, .cnot c₂ t₂ _ => decide (c₁ = c₂ ∧ t₁ = t₂)
  | .toffoli a₁ b₁ c₁ _ _ _, .toffoli a₂ b₂ c₂ _ _ _ => decide (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂)
  | _, _ => false

private def noisyOpBeq {ι : Type*} [DecidableEq ι] : NoisyOp ι → NoisyOp ι → Bool
  | .idle q₁, .idle q₂ => decide (q₁ = q₂)
  | .gate g₁, .gate g₂ => gateBeq g₁ g₂
  | _, _ => false

private def listBeq {α : Type*} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && listBeq f xs ys
  | _, _ => false

private lemma eq_of_gateBeq {ι : Type*} [DecidableEq ι] {g₁ g₂ : Gate ι}
    (h : gateBeq g₁ g₂ = true) : g₁ = g₂ := by
  cases g₁ with
  | cnot c₁ t₁ h₁ =>
    cases g₂ with
    | cnot c₂ t₂ h₂ =>
      simp only [gateBeq, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    | toffoli _ _ _ _ _ _ => simp only [gateBeq, Bool.false_eq_true] at h
  | toffoli a₁ b₁ c₁ h₁₂ h₁ h₂ =>
    cases g₂ with
    | cnot _ _ _ => simp only [gateBeq, Bool.false_eq_true] at h
    | toffoli a₂ b₂ c₂ _ _ _ =>
      simp only [gateBeq, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl

private lemma eq_of_noisyOpBeq {ι : Type*} [DecidableEq ι] {x y : NoisyOp ι}
    (h : noisyOpBeq x y = true) : x = y := by
  cases x with
  | idle q₁ =>
    cases y with
    | idle q₂ => simp only [noisyOpBeq, decide_eq_true_eq] at h; subst h; rfl
    | gate _ => simp only [noisyOpBeq, Bool.false_eq_true] at h
  | gate g₁ =>
    cases y with
    | idle _ => simp only [noisyOpBeq, Bool.false_eq_true] at h
    | gate g₂ => simp only [noisyOpBeq] at h; rw [eq_of_gateBeq h]

private lemma eq_of_listBeq {α : Type*} {f : α → α → Bool}
    (hf : ∀ {x y : α}, f x y = true → x = y) :
    ∀ {l₁ l₂ : List α}, listBeq f l₁ l₂ = true → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [listBeq, Bool.false_eq_true] at h
  | _ :: _, [], h => by simp only [listBeq, Bool.false_eq_true] at h
  | x :: xs, y :: ys, h => by
    simp only [listBeq, Bool.and_eq_true] at h
    rw [hf h.1, eq_of_listBeq hf h.2]

private lemma eq_of_list_noisyOpBeq {ι : Type*} [DecidableEq ι]
    {l₁ l₂ : List (NoisyOp ι)} (h : listBeq noisyOpBeq l₁ l₂ = true) : l₁ = l₂ :=
  eq_of_listBeq eq_of_noisyOpBeq h

private lemma eq_of_list_list_gateBeq {ι : Type*} [DecidableEq ι]
    {l₁ l₂ : List (List (Gate ι))}
    (h : listBeq (listBeq gateBeq) l₁ l₂ = true) : l₁ = l₂ :=
  eq_of_listBeq (eq_of_listBeq eq_of_gateBeq) h

private def opSubFin3 {n : ℕ} (op : NoisyOp (Fin n)) : Bool :=
  match op with
  | .idle q => decide (q.1 < 3)
  | .gate (.cnot c t _) => decide (c.1 < 3 ∧ t.1 < 3)
  | .gate (.toffoli c₁ c₂ t _ _ _) => decide (c₁.1 < 3 ∧ c₂.1 < 3 ∧ t.1 < 3)

private def opOutsideFin3 {n : ℕ} (op : NoisyOp (Fin n)) : Bool :=
  match op with
  | .idle q => decide (3 ≤ q.1)
  | .gate (.cnot c t _) => decide (3 ≤ c.1 ∧ 3 ≤ t.1)
  | .gate (.toffoli c₁ c₂ t _ _ _) => decide (3 ≤ c₁.1 ∧ 3 ≤ c₂.1 ∧ 3 ≤ t.1)

private lemma opSubFin3_disjoint {n : ℕ} (ops : List (NoisyOp (Fin n)))
    (hall : ops.all (fun op ↦ opSubFin3 op || opOutsideFin3 op) = true) :
    ∀ a ∈ ops, ∀ b ∈ ops, opSubFin3 a = true → opSubFin3 b = false →
      Disjoint a.support b.support := by
  intro a _ b hb ha hbf
  have hbo : opOutsideFin3 b = true := by
    have h1 := List.all_eq_true.mp hall b hb
    simp only [hbf, Bool.false_or] at h1
    exact h1
  rw [Finset.disjoint_left]
  intro q hqa hqb
  have hlt : q.1 < 3 := by
    cases a with
    | idle i =>
      simp only [opSubFin3, decide_eq_true_eq] at ha
      simp only [NoisyOp.support_idle, Finset.mem_singleton] at hqa
      subst hqa; exact ha
    | gate g => cases g with
      | cnot c t _ =>
        simp only [opSubFin3, decide_eq_true_eq] at ha
        simp only [NoisyOp.support_gate, Gate.support_cnot, Finset.mem_insert,
          Finset.mem_singleton] at hqa
        rcases hqa with rfl | rfl <;> tauto
      | toffoli c₁ c₂ t _ _ _ =>
        simp only [opSubFin3, decide_eq_true_eq] at ha
        simp only [NoisyOp.support_gate, Gate.support_toffoli, Finset.mem_insert,
          Finset.mem_singleton] at hqa
        rcases hqa with rfl | rfl | rfl <;> tauto
  have hge : 3 ≤ q.1 := by
    cases b with
    | idle i =>
      simp only [opOutsideFin3, decide_eq_true_eq] at hbo
      simp only [NoisyOp.support_idle, Finset.mem_singleton] at hqb
      subst hqb; exact hbo
    | gate g => cases g with
      | cnot c t _ =>
        simp only [opOutsideFin3, decide_eq_true_eq] at hbo
        simp only [NoisyOp.support_gate, Gate.support_cnot, Finset.mem_insert,
          Finset.mem_singleton] at hqb
        rcases hqb with rfl | rfl <;> tauto
      | toffoli c₁ c₂ t _ _ _ =>
        simp only [opOutsideFin3, decide_eq_true_eq] at hbo
        simp only [NoisyOp.support_gate, Gate.support_toffoli, Finset.mem_insert,
          Finset.mem_singleton] at hqb
        rcases hqb with rfl | rfl | rfl <;> tauto
  omega

private def finRoundWith {n : ℕ} (r : List (Gate (Fin n))) : List (NoisyOp (Fin n)) :=
  r.map NoisyOp.gate ++
    (((List.finRange n).filter fun q ↦
      !r.any (fun g ↦ match g with
        | .cnot c t _ => decide (q = c ∨ q = t)
        | .toffoli c₁ c₂ t _ _ _ => decide (q = c₁ ∨ q = c₂ ∨ q = t))).map NoisyOp.idle)

private lemma roundToNoisyOpsWith_finRange_eq {n : ℕ} (r : List (Gate (Fin n))) :
    roundToNoisyOpsWith (List.finRange n) r = finRoundWith r := by
  rw [roundToNoisyOpsWith_def, finRoundWith]
  refine congrArg (r.map NoisyOp.gate ++ ·) (congrArg (List.map NoisyOp.idle) ?_)
  refine List.filter_congr fun q _ ↦ ?_
  have hmem : (q ∈ r.foldr (fun g s ↦ g.support ∪ s) ∅) ↔
      r.any (fun g ↦ match g with
        | .cnot c t _ => decide (q = c ∨ q = t)
        | .toffoli c₁ c₂ t _ _ _ => decide (q = c₁ ∨ q = c₂ ∨ q = t)) = true := by
    induction r with
    | nil => simp
    | cons g gs ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.any_cons, Bool.or_eq_true, ih]
      refine or_congr_left ?_
      cases g <;> simp [Finset.mem_insert, Finset.mem_singleton]
  have hrhs : decide (q ∉ r.foldr (fun g s ↦ g.support ∪ s) ∅) =
      !r.any (fun g ↦ match g with
        | .cnot c t _ => decide (q = c ∨ q = t)
        | .toffoli c₁ c₂ t _ _ _ => decide (q = c₁ ∨ q = c₂ ∨ q = t)) := by
    by_cases hq : q ∈ r.foldr (fun g s ↦ g.support ∪ s) ∅
    · rw [decide_eq_false (fun h ↦ h hq), hmem.mp hq, Bool.not_true]
    · rw [decide_eq_true hq, Bool.eq_false_iff.mpr (fun h ↦ hq (hmem.mpr h)), Bool.not_false]
  simpa using hrhs

private lemma toNoisyOpsWith_finRange_eq {n : ℕ} (S : ParallelSchedule (Fin n)) :
    S.toNoisyOpsWith (List.finRange n) = (S.rounds.map finRoundWith).flatten := by
  rw [ParallelSchedule.toNoisyOpsWith_def]
  exact congrArg List.flatten (List.map_congr_left fun r _ ↦ roundToNoisyOpsWith_finRange_eq r)

private lemma flatten_map_roundToNoisyOpsWith_finRange {n : ℕ} (rs : List (List (Gate (Fin n)))) :
    (rs.map (roundToNoisyOpsWith (List.finRange n))).flatten = (rs.map finRoundWith).flatten :=
  congrArg List.flatten (List.map_congr_left fun r _ ↦ roundToNoisyOpsWith_finRange_eq r)

private lemma noisyOpStep_idle_indepDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι) (pI pC pT : ℝ) (ps : ι → ℝ) :
    noisyOpStep (.idle q) pI pC pT (indepDist ps) =
      indepDist (Function.update ps q ((1 - pI) * ps q + pI / 2)) := by
  ext x; have h1 : (1 : Equiv.Perm (ι → ZMod 2)).symm = 1 := rfl
  rw [noisyOpStep_apply, depolarizeStep_apply, NoisyOp.support_idle, NoisyOp.errorProb_idle,
    NoisyOp.perm_idle, h1, Equiv.Perm.one_apply, Finset.card_singleton, pow_one,
    sum_suppSub_singleton, add_zero, indepDist_apply, indepDist_apply, indepDist_apply]
  have hs1 : (∏ i : ι, if x i = 0 then 1 - ps i else ps i) =
      (if x q = 0 then 1 - ps q else ps q) *
        ∏ i ∈ Finset.univ.erase q, (if x i = 0 then 1 - ps i else ps i) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ if x i = 0 then 1 - ps i else ps i)
      (Finset.mem_univ q)).symm
  have hs2 : (∏ i : ι, if (x + Pi.single q 1 : ι → ZMod 2) i = 0 then 1 - ps i else ps i) =
      (if (x + Pi.single q 1 : ι → ZMod 2) q = 0 then 1 - ps q else ps q) *
        ∏ i ∈ Finset.univ.erase q,
          (if (x + Pi.single q 1 : ι → ZMod 2) i = 0 then 1 - ps i else ps i) :=
    (Finset.mul_prod_erase Finset.univ
      (fun i ↦ if (x + Pi.single q 1 : ι → ZMod 2) i = 0 then 1 - ps i else ps i)
      (Finset.mem_univ q)).symm
  have hs3 : (∏ i : ι, if x i = 0 then 1 - Function.update ps q ((1 - pI) * ps q + pI / 2) i
        else Function.update ps q ((1 - pI) * ps q + pI / 2) i) =
      (if x q = 0 then 1 - Function.update ps q ((1 - pI) * ps q + pI / 2) q
        else Function.update ps q ((1 - pI) * ps q + pI / 2) q) *
        ∏ i ∈ Finset.univ.erase q,
          (if x i = 0 then 1 - Function.update ps q ((1 - pI) * ps q + pI / 2) i
            else Function.update ps q ((1 - pI) * ps q + pI / 2) i) :=
    (Finset.mul_prod_erase Finset.univ
      (fun i ↦ if x i = 0 then 1 - Function.update ps q ((1 - pI) * ps q + pI / 2) i
        else Function.update ps q ((1 - pI) * ps q + pI / 2) i) (Finset.mem_univ q)).symm
  rw [hs1, hs2, hs3]
  have hp1 : ∏ i ∈ Finset.univ.erase q,
      (if (x + Pi.single q 1 : ι → ZMod 2) i = 0 then 1 - ps i else ps i) =
      ∏ i ∈ Finset.univ.erase q, (if x i = 0 then 1 - ps i else ps i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1, add_zero]
  have hp2 : ∏ i ∈ Finset.univ.erase q,
      (if x i = 0 then 1 - Function.update ps q ((1 - pI) * ps q + pI / 2) i
        else Function.update ps q ((1 - pI) * ps q + pI / 2) i) =
      ∏ i ∈ Finset.univ.erase q, (if x i = 0 then 1 - ps i else ps i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hp1, hp2]; simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self]
  rcases zmod2_cases (x q) with h | h
  · simp [h]; ring
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h, h11]; ring

private lemma evalNoisyOps_three_idle_fin1 (p₀ pI pC pT : ℝ) :
    evalNoisyOps ([.idle 0, .idle 0, .idle 0] : List (NoisyOp (Fin 1))) pI pC pT (initDist p₀) =
      indepDist (fun _ ↦ (1 - (1 - pI) ^ 3 * (1 - 2 * p₀)) / 2) := by
  rw [← indepDist_const]; simp only [evalNoisyOps_cons, evalNoisyOps_nil,
    noisyOpStep_idle_indepDist]
  congr 1; ext i; match i with | 0 => simp only [Function.update_self]; ring

private lemma evalNoisyOps_six_idle_fin2 (p₀ pI pC pT : ℝ) :
    evalNoisyOps ([.idle 0, .idle 1, .idle 0, .idle 1, .idle 0, .idle 1] : List (NoisyOp (Fin 2)))
        pI pC pT (initDist p₀) =
      indepDist (fun _ ↦ (1 - (1 - pI) ^ 3 * (1 - 2 * p₀)) / 2) := by
  rw [← indepDist_const]; simp only [evalNoisyOps_cons, evalNoisyOps_nil,
    noisyOpStep_idle_indepDist]
  congr 1; ext i; match i with
  | 0 => simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]; ring
  | 1 => simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_self]; ring

private lemma evalNoisyOps_split_left_right {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β]
    (e : α₁ ⊕ α₂ ≃ β) (ops : List (NoisyOp β)) (p : NoisyOp β → Bool)
    (hd : ∀ a ∈ ops, ∀ b ∈ ops, p a = true → p b = false → Disjoint a.support b.support)
    (ops₁ : List (NoisyOp α₁)) (ops₂ : List (NoisyOp α₂))
    (h1 : ops.filter p = mapNoisyOps (sumLeftEmbed e) ops₁)
    (h2 : ops.filter (fun op ↦ !p op) = mapNoisyOps (sumRightEmbed e) ops₂)
    (p₀ pI pC pT : ℝ) (x : β → ZMod 2) :
    evalNoisyOps ops pI pC pT (initDist p₀) x =
      evalNoisyOps ops₁ pI pC pT (initDist p₀) (x ∘ sumLeftEmbed e) *
        evalNoisyOps ops₂ pI pC pT (initDist p₀) (x ∘ sumRightEmbed e) := by
  have hinit : indepDist (fun _ : β ↦ p₀) = fun y ↦
      indepDist (fun _ : α₁ ↦ p₀) (y ∘ sumLeftEmbed e) *
        indepDist (fun _ : α₂ ↦ p₀) (y ∘ sumRightEmbed e) :=
    funext fun y ↦ indepDist_prod_split e (fun _ ↦ p₀) y
  rw [evalNoisyOps_filter_commute p ops hd, h1, h2, ← indepDist_const p₀, hinit,
    evalNoisyOps_prod_split, indepDist_const, indepDist_const]

private lemma marginal₁_evalNoisyOps_idle_right {α₁ α₂ β : Type*} [Fintype α₂] [Fintype β]
    [DecidableEq α₂] [DecidableEq β] (e : α₁ ⊕ α₂ ≃ β) (qs : List β)
    (hqs : ∀ q ∈ qs, ∃ a : α₂, q = e (Sum.inr a)) (pI pC pT : ℝ) (μ : (β → ZMod 2) → ℝ) :
    marginal₁ e (evalNoisyOps (qs.map NoisyOp.idle) pI pC pT μ) = marginal₁ e μ := by
  induction qs generalizing μ with
  | nil => simp [evalNoisyOps_nil]
  | cons q qs ih =>
    obtain ⟨a, rfl⟩ := hqs q List.mem_cons_self; simp only [List.map_cons, evalNoisyOps_cons]
    rw [ih (fun q' hq' ↦ hqs q' (List.mem_cons_of_mem _ hq')),
      show NoisyOp.idle (e (Sum.inr a)) = mapNoisyOp (sumRightEmbed e) (.idle a) from rfl,
      noisyOpStep_sumCombine_right]

private lemma marginal₁_evalNoisyOps_idle_one {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β] (e : α₁ ⊕ α₂ ≃ β)
    (k : α₁) (qs : List β) (hnodup : qs.Nodup) (hmem : e (Sum.inl k) ∈ qs)
    (hqs : ∀ q ∈ qs, q = e (Sum.inl k) ∨ ∃ a : α₂, q = e (Sum.inr a)) (pI pC pT : ℝ)
    (μ : (β → ZMod 2) → ℝ) :
    marginal₁ e (evalNoisyOps (qs.map NoisyOp.idle) pI pC pT μ) =
      noisyOpStep (.idle k) pI pC pT (marginal₁ e μ) := by
  induction qs generalizing μ with
  | nil => simp at hmem
  | cons q qs ih =>
    rw [List.nodup_cons] at hnodup; simp only [List.map_cons, evalNoisyOps_cons]
    rcases hqs q List.mem_cons_self with rfl | ⟨a, rfl⟩
    · have hr : ∀ q' ∈ qs, ∃ a : α₂, q' = e (Sum.inr a) := fun q' hq' ↦
        (hqs q' (List.mem_cons_of_mem _ hq')).resolve_left fun h ↦ absurd (h ▸ hq') hnodup.1
      rw [marginal₁_evalNoisyOps_idle_right e qs hr,
        show NoisyOp.idle (e (Sum.inl k)) = mapNoisyOp (sumLeftEmbed e) (.idle k) from rfl,
        noisyOpStep_sumCombine_left]
    · have hm' : e (Sum.inl k) ∈ qs := (List.mem_cons.mp hmem).resolve_left
        fun h ↦ absurd (e.injective h) (by simp)
      rw [ih hnodup.2 hm' (fun q' hq' ↦ hqs q' (List.mem_cons_of_mem _ hq')),
        show NoisyOp.idle (e (Sum.inr a)) = mapNoisyOp (sumRightEmbed e) (.idle a) from rfl,
        noisyOpStep_sumCombine_right]

private lemma marginal₁_round_gate_idle {n : ℕ} {α₂ : Type*} [Fintype α₂] [DecidableEq α₂]
    (e : Fin 3 ⊕ α₂ ≃ Fin n) (g : Gate (Fin 3)) (k : Fin 3)
    (hk : k ∉ g.support) (hsub : ∀ i : Fin 3, i ∈ g.support ∨ i = k)
    (pI pC pT : ℝ) (ν : (Fin n → ZMod 2) → ℝ) :
    marginal₁ e (evalNoisyOps (roundToNoisyOpsWith (List.finRange n)
        [mapGate (sumLeftEmbed e) g]) pI pC pT ν) =
      evalNoisyOps [.gate g, .idle k] pI pC pT (marginal₁ e ν) := by
  rw [roundToNoisyOpsWith_def, List.map_singleton, List.foldr_cons, List.foldr_nil,
    Finset.union_empty, mapGate_support, evalNoisyOps_append, evalNoisyOps_cons, evalNoisyOps_nil]
  have hmem : e (Sum.inl k) ∈ (List.finRange n).filter
      (fun q ↦ q ∉ g.support.map (sumLeftEmbed e)) := by
    simp only [List.mem_filter, decide_eq_true_eq, Finset.mem_map]
    exact ⟨List.mem_finRange _, fun ⟨i, hi, heq⟩ ↦ hk ((Sum.inl.inj (e.injective heq)) ▸ hi)⟩
  have hqs : ∀ q ∈ (List.finRange n).filter (fun q ↦ q ∉ g.support.map (sumLeftEmbed e)),
      q = e (Sum.inl k) ∨ ∃ a : α₂, q = e (Sum.inr a) := fun q hq ↦ by
    simp only [List.mem_filter, decide_eq_true_eq, Finset.mem_map] at hq
    rcases h : e.symm q with i | a
    · left; rcases hsub i with hi | rfl
      · exact absurd ⟨i, hi, by rw [sumLeftEmbed_apply, ← h, e.apply_symm_apply]⟩ hq.2
      · rw [← h, e.apply_symm_apply]
    · right; exact ⟨a, by rw [← h, e.apply_symm_apply]⟩
  rw [marginal₁_evalNoisyOps_idle_one e k _ ((List.nodup_finRange n).filter _) hmem hqs,
    show NoisyOp.gate (mapGate (sumLeftEmbed e) g) =
      mapNoisyOp (sumLeftEmbed e) (.gate g) from rfl,
    noisyOpStep_sumCombine_left, evalNoisyOps_cons, evalNoisyOps_cons, evalNoisyOps_nil]

private lemma marginal₁_round_toffoli {n : ℕ} {α₂ : Type*} [Fintype α₂] [DecidableEq α₂]
    (e : Fin 3 ⊕ α₂ ≃ Fin n) (g : Gate (Fin 3)) (hsub : ∀ i : Fin 3, i ∈ g.support)
    (pI pC pT : ℝ) (ν : (Fin n → ZMod 2) → ℝ) :
    marginal₁ e (evalNoisyOps (roundToNoisyOpsWith (List.finRange n)
        [mapGate (sumLeftEmbed e) g]) pI pC pT ν) =
      noisyOpStep (.gate g) pI pC pT (marginal₁ e ν) := by
  rw [roundToNoisyOpsWith_def, List.map_singleton, List.foldr_cons, List.foldr_nil,
    Finset.union_empty, mapGate_support, evalNoisyOps_append, evalNoisyOps_cons, evalNoisyOps_nil]
  have hqs : ∀ q ∈ (List.finRange n).filter (fun q ↦ q ∉ g.support.map (sumLeftEmbed e)),
      ∃ a : α₂, q = e (Sum.inr a) := fun q hq ↦ by
    simp only [List.mem_filter, decide_eq_true_eq, Finset.mem_map] at hq
    rcases h : e.symm q with i | a
    · exact absurd ⟨i, hsub i, by rw [sumLeftEmbed_apply, ← h, e.apply_symm_apply]⟩ hq.2
    · exact ⟨a, by rw [← h, e.apply_symm_apply]⟩
  rw [marginal₁_evalNoisyOps_idle_right e _ hqs,
    show NoisyOp.gate (mapGate (sumLeftEmbed e) g) =
      mapNoisyOp (sumLeftEmbed e) (.gate g) from rfl,
    noisyOpStep_sumCombine_left]

private lemma marginal₁_stage2_circuit311 {n : ℕ} {α₂ : Type*} [Fintype α₂] [DecidableEq α₂]
    (e : Fin 3 ⊕ α₂ ≃ Fin n) (r₃ r₄ r₅ : List (Gate (Fin n)))
    (hr₃ : r₃ = [mapGate (sumLeftEmbed e) (.cnot 0 1 (by decide))])
    (hr₄ : r₄ = [mapGate (sumLeftEmbed e) (.cnot 0 2 (by decide))])
    (hr₅ : r₅ = [mapGate (sumLeftEmbed e) (.toffoli 1 2 0 (by decide) (by decide) (by decide))])
    (pI pC pT : ℝ) (ν : (Fin n → ZMod 2) → ℝ) :
    marginal₁ e (evalNoisyOps
      (([r₃, r₄, r₅].map (roundToNoisyOpsWith (List.finRange n))).flatten) pI pC pT ν) =
      evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (marginal₁ e ν) := by
  subst hr₃ hr₄ hr₅; simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, evalNoisyOps_append]
  rw [marginal₁_round_toffoli e _ (fun i ↦ by fin_cases i <;> decide),
    marginal₁_round_gate_idle e _ 1 (by decide) (fun i ↦ by fin_cases i <;> decide),
    marginal₁_round_gate_idle e _ 2 (by decide) (fun i ↦ by fin_cases i <;> decide),
    toNoisyOps_circuit311_eq]
  simp only [evalNoisyOps_cons, evalNoisyOps_nil]

private lemma marginal_circuit311_block (p₀ pI pC pT : ℝ) (b : ZMod 2) :
    (∑ w : Fin 2 → ZMod 2,
      evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀) ![b, w 0, w 1]) =
      if b = 0 then 1 - pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT
      else pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT := by
  let ρ := evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
  let eqv : ZMod 2 × (Fin 2 → ZMod 2) ≃ (Fin 3 → ZMod 2) :=
    { toFun := fun p ↦ ![p.1, p.2 0, p.2 1], invFun := fun x ↦ (x 0, ![x 1, x 2])
      left_inv := fun p ↦ Prod.ext rfl (by ext i; fin_cases i <;> rfl)
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
  have hsum1 : (∑ w : Fin 2 → ZMod 2, ρ ![0, w 0, w 1]) +
      (∑ w : Fin 2 → ZMod 2, ρ ![1, w 0, w 1]) = 1 := by
    have hs := sum_evalNoisyOps_initDist (greedySchedule circuit311).toNoisyOps p₀ pI pC pT
    rw [← Fintype.sum_equiv eqv (fun p ↦ ρ ![p.1, p.2 0, p.2 1]) ρ (fun _ ↦ rfl),
      Fintype.sum_prod_type, sum_zmod2] at hs; exact hs
  have hq : pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT =
      ∑ w : Fin 2 → ZMod 2, ρ ![1, w 0, w 1] := by
    rw [pOut_def, Finset.card_singleton, Nat.cast_one, div_one,
      ← Fintype.sum_equiv eqv (fun p ↦ ρ ![p.1, p.2 0, p.2 1] *
        (outputErrorWeight {0} ![p.1, p.2 0, p.2 1] : ℝ)) _ (fun _ ↦ rfl),
      Fintype.sum_prod_type, sum_zmod2]
    have h0 : ∀ w : Fin 2 → ZMod 2,
        (outputErrorWeight ({0} : Finset (Fin 3)) ![0, w 0, w 1] : ℝ) = 0 := fun w ↦ by
      simp [outputErrorWeight_def]
    have h1 : ∀ w : Fin 2 → ZMod 2,
        (outputErrorWeight ({0} : Finset (Fin 3)) ![1, w 0, w 1] : ℝ) = 1 := fun w ↦ by
      rw [outputErrorWeight_def, Finset.filter_singleton]
      have hne : (![1, w 0, w 1] : Fin 3 → ZMod 2) 0 ≠ 0 := by rw [vec3_0]; exact one_ne_zero
      simp
    simp [h0, h1]
  rcases zmod2_cases b with rfl | rfl
  · simp [hq]; linarith
  · simp [hq, one_ne_zero]; rfl

private lemma sum_sum2_prod {α₀ α₁ : Type*} [Fintype α₀] [Fintype α₁] [DecidableEq α₀]
    [DecidableEq α₁] (f₀ : (α₀ → ZMod 2) → ℝ) (f₁ : (α₁ → ZMod 2) → ℝ) :
    (∑ w : α₀ ⊕ α₁ → ZMod 2, f₀ (w ∘ Sum.inl) * f₁ (w ∘ Sum.inr)) =
      (∑ w₀ : α₀ → ZMod 2, f₀ w₀) * (∑ w₁ : α₁ → ZMod 2, f₁ w₁) := by
  let e : (α₀ → ZMod 2) × (α₁ → ZMod 2) ≃ (α₀ ⊕ α₁ → ZMod 2) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2, invFun := fun w ↦ (w ∘ Sum.inl, w ∘ Sum.inr)
      left_inv := fun p ↦ Prod.ext (by ext a; rfl) (by ext a; rfl)
      right_inv := fun w ↦ by ext x; cases x <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ f₀ p.1 * f₁ p.2) _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum Finset.univ f₁ (f₀ x)).symm

private lemma sum_fin2_3_prod (F : ZMod 2 → (Fin 2 → ZMod 2) → ℝ) (u₀ u₁ u₂ : ZMod 2) :
    (∑ w : Fin 2 ⊕ Fin 2 ⊕ Fin 2 → ZMod 2,
      F u₀ ![(w ∘ Sum.inl) 0, (w ∘ Sum.inl) 1] *
        (F u₁ ![(w ∘ Sum.inr ∘ Sum.inl) 0, (w ∘ Sum.inr ∘ Sum.inl) 1] *
          F u₂ ![(w ∘ Sum.inr ∘ Sum.inr) 0, (w ∘ Sum.inr ∘ Sum.inr) 1])) =
      (∑ w₀ : Fin 2 → ZMod 2, F u₀ ![w₀ 0, w₀ 1]) *
        ((∑ w₁ : Fin 2 → ZMod 2, F u₁ ![w₁ 0, w₁ 1]) *
          (∑ w₂ : Fin 2 → ZMod 2, F u₂ ![w₂ 0, w₂ 1])) := by
  refine (sum_sum2_prod (fun w₀ : Fin 2 → ZMod 2 ↦ F u₀ ![w₀ 0, w₀ 1])
    (fun w' : Fin 2 ⊕ Fin 2 → ZMod 2 ↦
      F u₁ ![(w' ∘ Sum.inl) 0, (w' ∘ Sum.inl) 1] *
        F u₂ ![(w' ∘ Sum.inr) 0, (w' ∘ Sum.inr) 1])).trans ?_
  congr 1
  exact sum_sum2_prod (fun w₁ : Fin 2 → ZMod 2 ↦ F u₁ ![w₁ 0, w₁ 1])
    (fun w₂ : Fin 2 → ZMod 2 ↦ F u₂ ![w₂ 0, w₂ 1])

private lemma sum_fin2_2_prod (F : ZMod 2 → (Fin 2 → ZMod 2) → ℝ) (u₀ u₁ : ZMod 2) :
    (∑ w : Fin 2 ⊕ Fin 2 → ZMod 2,
      F u₀ ![(w ∘ Sum.inl) 0, (w ∘ Sum.inl) 1] *
        F u₁ ![(w ∘ Sum.inr) 0, (w ∘ Sum.inr) 1]) =
      (∑ w₀ : Fin 2 → ZMod 2, F u₀ ![w₀ 0, w₀ 1]) *
        (∑ w₁ : Fin 2 → ZMod 2, F u₁ ![w₁ 0, w₁ 1]) :=
  sum_sum2_prod (fun w₀ : Fin 2 → ZMod 2 ↦ F u₀ ![w₀ 0, w₀ 1])
    (fun w₁ : Fin 2 → ZMod 2 ↦ F u₁ ![w₁ 0, w₁ 1])

private lemma pOut_of_stage1_marginal {n : ℕ} [NeZero n] {α₂ : Type*} [Fintype α₂] [DecidableEq α₂]
    (e : Fin 3 ⊕ α₂ ≃ Fin n) (he0 : e (Sum.inl 0) = 0)
    (S : ParallelSchedule (Fin n)) (s₁ : List (List (Gate (Fin n))))
    (r₃ r₄ r₅ : List (Gate (Fin n))) (hrounds : S.rounds = s₁ ++ [r₃, r₄, r₅])
    (hr₃ : r₃ = [mapGate (sumLeftEmbed e) (.cnot 0 1 (by decide))])
    (hr₄ : r₄ = [mapGate (sumLeftEmbed e) (.cnot 0 2 (by decide))])
    (hr₅ : r₅ = [mapGate (sumLeftEmbed e) (.toffoli 1 2 0 (by decide) (by decide) (by decide))])
    (p₀ pI pC pT : ℝ) (ps : Fin 3 → ℝ)
    (hmarg : marginal₁ e (evalNoisyOps
        ((s₁.map (roundToNoisyOpsWith (List.finRange n))).flatten) pI pC pT (initDist p₀)) =
      indepDist ps) :
    pOut {0} S.toNoisyOps p₀ pI pC pT =
      pOutIndep {0} (greedySchedule circuit311).toNoisyOps ps pI pC pT := by
  rw [← pOut_toNoisyOpsWith (List.nodup_finRange n) List.mem_finRange, pOut_def,
    Finset.card_singleton, Nat.cast_one, div_one, ParallelSchedule.toNoisyOpsWith_def,
    hrounds, List.map_append, List.flatten_append, evalNoisyOps_append,
    show ({0} : Finset (Fin n)) = ({0} : Finset (Fin 3)).map (sumLeftEmbed e) by
      ext q; simp [he0],
    sum_eq_marginal₁ e {0}, marginal₁_stage2_circuit311 e r₃ r₄ r₅ hr₃ hr₄ hr₅, hmarg]
  symm; rw [pOutIndep_def, Finset.card_singleton, Nat.cast_one, div_one]

private lemma lowerThreshold_eq_of_fixed_iff {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (ops₁ : List (NoisyOp (Fin n₁))) (ops₂ : List (NoisyOp (Fin n₂))) (pI pC pT : ℝ)
    (hiff : ∀ p₀ ∈ Set.Icc (0 : ℝ) (1 / 2),
      pOut {0} ops₁ p₀ pI pC pT = p₀ ↔ pOut {0} ops₂ p₀ pI pC pT = p₀) :
    lowerThreshold {0} ops₁ pI pC pT = lowerThreshold {0} ops₂ pI pC pT := by
  rw [lowerThreshold_def, lowerThreshold_def]; congr 1; ext p₀
  simp only [Set.mem_ofPred_eq]; exact and_congr_right (hiff p₀)

private def e9_s2 : Fin 3 ⊕ (Fin 2 ⊕ Fin 2 ⊕ Fin 2) ≃ Fin 9 where
  toFun := Sum.elim ![0, 3, 6] (Sum.elim ![1, 2] (Sum.elim ![4, 5] ![7, 8]))
  invFun := ![.inl 0, .inr (.inl 0), .inr (.inl 1), .inl 1, .inr (.inr (.inl 0)),
    .inr (.inr (.inl 1)), .inl 2, .inr (.inr (.inr 0)), .inr (.inr (.inr 1))]
  left_inv := by decide
  right_inv := by decide

private lemma toNoisyOpsWith_finRange_circuit311 :
    (greedySchedule circuit311).toNoisyOpsWith (List.finRange 3) =
      [ .gate (.cnot 0 1 (by decide)), .idle 2,
        .gate (.cnot 0 2 (by decide)), .idle 1,
        .gate (.toffoli 1 2 0 (by decide) (by decide) (by decide)) ] := by
  rw [toNoisyOpsWith_finRange_eq, greedySchedule_circuit311_rounds]
  exact eq_of_list_noisyOpBeq (by decide)

private lemma circuit913_stage1_eq :
    (((greedySchedule circuit913).rounds.take 3).map
        (roundToNoisyOpsWith (List.finRange 9))).flatten =
      [ .gate (.cnot 6 7 (by decide)), .gate (.cnot 3 4 (by decide)),
        .gate (.cnot 0 1 (by decide)), .idle 2, .idle 5, .idle 8,
        .gate (.cnot 6 8 (by decide)), .gate (.cnot 3 5 (by decide)),
        .gate (.cnot 0 2 (by decide)), .idle 1, .idle 4, .idle 7,
        .gate (.toffoli 7 8 6 (by decide) (by decide) (by decide)),
        .gate (.toffoli 4 5 3 (by decide) (by decide) (by decide)),
        .gate (.toffoli 1 2 0 (by decide) (by decide) (by decide)) ] := by
  rw [flatten_map_roundToNoisyOpsWith_finRange]
  exact eq_of_list_noisyOpBeq (by decide)

private lemma circuit511_stage1_eq :
    (((greedySchedule circuit511).rounds.take 3).map
        (roundToNoisyOpsWith (List.finRange 5))).flatten =
      [ .gate (.cnot 0 1 (by decide)), .idle 2, .idle 3, .idle 4,
        .gate (.cnot 0 2 (by decide)), .idle 1, .idle 3, .idle 4,
        .gate (.toffoli 1 2 0 (by decide) (by decide) (by decide)), .idle 3, .idle 4 ] := by
  rw [flatten_map_roundToNoisyOpsWith_finRange]
  exact eq_of_list_noisyOpBeq (by decide)

private lemma circuit712_stage1_eq :
    (((greedySchedule circuit712).rounds.take 3).map
        (roundToNoisyOpsWith (List.finRange 7))).flatten =
      [ .gate (.cnot 3 4 (by decide)), .gate (.cnot 0 1 (by decide)), .idle 2, .idle 5, .idle 6,
        .gate (.cnot 3 5 (by decide)), .gate (.cnot 0 2 (by decide)), .idle 1, .idle 4, .idle 6,
        .gate (.toffoli 4 5 3 (by decide) (by decide) (by decide)),
        .gate (.toffoli 1 2 0 (by decide) (by decide) (by decide)), .idle 6 ] := by
  rw [flatten_map_roundToNoisyOpsWith_finRange]
  exact eq_of_list_noisyOpBeq (by decide)

/-- Exact composition formula for `(greedySchedule circuit913).toNoisyOps`
(`purification.tex:327, 826`). -/
theorem pOut_circuit913_eq_comp (p₀ pI pC pT : ℝ) :
    pOut {0} (greedySchedule circuit913).toNoisyOps p₀ pI pC pT =
      pOut {0} (greedySchedule circuit311).toNoisyOps
        (pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT) pI pC pT := by
  nth_rw 2 [← pOutIndep_const]
  let s₁ := (greedySchedule circuit913).rounds.take 3
  let r₃ := [mapGate (sumLeftEmbed e9_s2) (.cnot 0 1 (by decide))]
  let r₄ := [mapGate (sumLeftEmbed e9_s2) (.cnot 0 2 (by decide))]
  let r₅ := [mapGate (sumLeftEmbed e9_s2) (.toffoli 1 2 0 (by decide) (by decide) (by decide))]
  have hrounds : (greedySchedule circuit913).rounds = s₁ ++ [r₃, r₄, r₅] :=
    (List.take_append_drop 3 _).symm.trans
      (congrArg (s₁ ++ ·) (eq_of_list_list_gateBeq (by decide)))
  refine pOut_of_stage1_marginal e9_s2 rfl (greedySchedule circuit913) s₁ r₃ r₄ r₅
    hrounds rfl rfl rfl p₀ pI pC pT _ ?_
  let ops₁ := (s₁.map (roundToNoisyOpsWith (List.finRange 9))).flatten
  let ops3 := (greedySchedule circuit311).toNoisyOpsWith (List.finRange 3)
  let ops6 : List (NoisyOp (Fin 6)) :=
    [ .gate (.cnot 3 4 (by decide)), .gate (.cnot 0 1 (by decide)), .idle 2, .idle 5,
      .gate (.cnot 3 5 (by decide)), .gate (.cnot 0 2 (by decide)), .idle 1, .idle 4,
      .gate (.toffoli 4 5 3 (by decide) (by decide) (by decide)),
      .gate (.toffoli 1 2 0 (by decide) (by decide) (by decide)) ]
  have hf1 : ops₁.filter (opSubFin3 (n := 9)) =
      mapNoisyOps (sumLeftEmbed (finSumFinEquiv (m := 3) (n := 6))) ops3 := by
    rw [show ops₁ = _ from circuit913_stage1_eq,
      show ops3 = _ from toNoisyOpsWith_finRange_circuit311]
    exact eq_of_list_noisyOpBeq (by decide)
  have hf2 : ops₁.filter (fun op ↦ !opSubFin3 (n := 9) op) =
      mapNoisyOps (sumRightEmbed (finSumFinEquiv (m := 3) (n := 6))) ops6 := by
    rw [show ops₁ = _ from circuit913_stage1_eq]
    exact eq_of_list_noisyOpBeq (by decide)
  have hf3 : ops6.filter (opSubFin3 (n := 6)) =
      mapNoisyOps (sumLeftEmbed (finSumFinEquiv (m := 3) (n := 3))) ops3 := by
    rw [show ops3 = _ from toNoisyOpsWith_finRange_circuit311]
    exact eq_of_list_noisyOpBeq (by decide)
  have hf4 : ops6.filter (fun op ↦ !opSubFin3 (n := 6) op) =
      mapNoisyOps (sumRightEmbed (finSumFinEquiv (m := 3) (n := 3))) ops3 := by
    rw [show ops3 = _ from toNoisyOpsWith_finRange_circuit311]
    exact eq_of_list_noisyOpBeq (by decide)
  have hd1 : ops₁.all (fun op ↦ opSubFin3 op || opOutsideFin3 op) = true := by
    rw [show ops₁ = _ from circuit913_stage1_eq]; decide
  have hd2 : ops6.all (fun op ↦ opSubFin3 op || opOutsideFin3 op) = true := by decide
  have hs1 : ∀ x : Fin 9 → ZMod 2, evalNoisyOps ops₁ pI pC pT (initDist p₀) x =
      evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          (x ∘ sumLeftEmbed (finSumFinEquiv (m := 3) (n := 6))) *
        evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          (x ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 6)) ∘
            sumLeftEmbed (finSumFinEquiv (m := 3) (n := 3))) *
        evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          (x ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 6)) ∘
            sumRightEmbed (finSumFinEquiv (m := 3) (n := 3))) := fun x ↦ by
    rw [evalNoisyOps_split_left_right (finSumFinEquiv (m := 3) (n := 6)) ops₁ _
        (opSubFin3_disjoint ops₁ hd1) ops3 ops6 hf1 hf2,
      evalNoisyOps_split_left_right (finSumFinEquiv (m := 3) (n := 3)) ops6 _
        (opSubFin3_disjoint ops6 hd2) ops3 ops3 hf3 hf4]
    have h3 : evalNoisyOps ops3 pI pC pT (initDist p₀) =
        evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀) :=
      evalNoisyOps_toNoisyOpsWith (List.nodup_finRange 3) List.mem_finRange _ _ _ _ _
    rw [h3, mul_assoc]; rfl
  ext u; rw [marginal₁_apply]
  change (∑ w : Fin 2 ⊕ Fin 2 ⊕ Fin 2 → ZMod 2,
      evalNoisyOps ops₁ pI pC pT (initDist p₀) (sumCombine e9_s2 u w)) = _
  simp_rw [hs1]
  have hcongr : ∀ w : Fin 2 ⊕ Fin 2 ⊕ Fin 2 → ZMod 2,
      evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          ((sumCombine e9_s2 u w) ∘ sumLeftEmbed (finSumFinEquiv (m := 3) (n := 6))) *
        evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          ((sumCombine e9_s2 u w) ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 6)) ∘
            sumLeftEmbed (finSumFinEquiv (m := 3) (n := 3))) *
        evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          ((sumCombine e9_s2 u w) ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 6)) ∘
            sumRightEmbed (finSumFinEquiv (m := 3) (n := 3))) =
      evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          ![u 0, (w ∘ Sum.inl) 0, (w ∘ Sum.inl) 1] *
        (evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
            ![u 1, (w ∘ Sum.inr ∘ Sum.inl) 0, (w ∘ Sum.inr ∘ Sum.inl) 1] *
          evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
            ![u 2, (w ∘ Sum.inr ∘ Sum.inr) 0, (w ∘ Sum.inr ∘ Sum.inr) 1]) := fun w ↦ by
    rw [show (sumCombine e9_s2 u w) ∘ sumLeftEmbed (finSumFinEquiv (m := 3) (n := 6)) =
          ![u 0, (w ∘ Sum.inl) 0, (w ∘ Sum.inl) 1] by ext i; fin_cases i <;> rfl,
      show (sumCombine e9_s2 u w) ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 6)) ∘
          sumLeftEmbed (finSumFinEquiv (m := 3) (n := 3)) =
          ![u 1, (w ∘ Sum.inr ∘ Sum.inl) 0, (w ∘ Sum.inr ∘ Sum.inl) 1] by
        ext i; fin_cases i <;> rfl,
      show (sumCombine e9_s2 u w) ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 6)) ∘
          sumRightEmbed (finSumFinEquiv (m := 3) (n := 3)) =
          ![u 2, (w ∘ Sum.inr ∘ Sum.inr) 0, (w ∘ Sum.inr ∘ Sum.inr) 1] by
        ext i; fin_cases i <;> rfl, mul_assoc]
  simp_rw [hcongr]
  let F3 : ZMod 2 → (Fin 2 → ZMod 2) → ℝ := fun b v ↦
    evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀) ![b, v 0, v 1]
  change (∑ w : Fin 2 ⊕ Fin 2 ⊕ Fin 2 → ZMod 2,
      F3 (u 0) ![(w ∘ Sum.inl) 0, (w ∘ Sum.inl) 1] *
        (F3 (u 1) ![(w ∘ Sum.inr ∘ Sum.inl) 0, (w ∘ Sum.inr ∘ Sum.inl) 1] *
          F3 (u 2) ![(w ∘ Sum.inr ∘ Sum.inr) 0, (w ∘ Sum.inr ∘ Sum.inr) 1])) = _
  rw [sum_fin2_3_prod F3 (u 0) (u 1) (u 2)]
  change (∑ w₀ : Fin 2 → ZMod 2, evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT
        (initDist p₀) ![u 0, w₀ 0, w₀ 1]) *
      ((∑ w₁ : Fin 2 → ZMod 2, evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT
        (initDist p₀) ![u 1, w₁ 0, w₁ 1]) *
      (∑ w₂ : Fin 2 → ZMod 2, evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT
        (initDist p₀) ![u 2, w₂ 0, w₂ 1])) = _
  rw [marginal_circuit311_block, marginal_circuit311_block, marginal_circuit311_block,
    indepDist_apply, Fin.prod_univ_three, mul_assoc]

/-- `(greedySchedule circuit913).toNoisyOps` has the exact same lower threshold as
`(greedySchedule circuit311).toNoisyOps` for all `pI, pC, pT ∈ [0, 1]` (`purification.tex:826`). -/
theorem lowerThreshold_circuit913_eq {pI pC pT : ℝ}
    (hpI : pI ∈ Set.Icc 0 1) (hpC : pC ∈ Set.Icc 0 1) (hpT : pT ∈ Set.Icc 0 1) :
    lowerThreshold {0} (greedySchedule circuit913).toNoisyOps pI pC pT =
      lowerThreshold {0} (greedySchedule circuit311).toNoisyOps pI pC pT := by
  refine lowerThreshold_eq_of_fixed_iff _ _ pI pC pT fun p₀ hp₀ ↦ ?_
  rw [pOut_circuit913_eq_comp]
  have hf0 : 0 ≤ pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT :=
    (pOut_mem_Icc {0} _ ⟨hp₀.1, hp₀.2.trans (by norm_num)⟩ hpI hpC hpT).1
  have hfhalf : pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT ≤ 1 / 2 := by
    have hle := pOut_circuit311_monotone hp₀.1 hp₀.2 le_rfl
      hpI.1 le_rfl hpI.2 hpC.1 le_rfl hpC.2 hpT.1 le_rfl hpT.2
    rwa [pOut_half (Finset.singleton_nonempty 0)] at hle
  constructor
  · intro hff
    rcases lt_trichotomy (pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT) p₀ with
        hlt | heq | hgt
    · have hle := pOut_circuit311_monotone hf0 hlt.le hp₀.2
        hpI.1 le_rfl hpI.2 hpC.1 le_rfl hpC.2 hpT.1 le_rfl hpT.2
      linarith
    · exact heq
    · have hle := pOut_circuit311_monotone hp₀.1 hgt.le hfhalf
        hpI.1 le_rfl hpI.2 hpC.1 le_rfl hpC.2 hpT.1 le_rfl hpT.2
      linarith
  · intro hf; rw [hf, hf]

private def e5_s2 : Fin 3 ⊕ Fin 2 ≃ Fin 5 where
  toFun := Sum.elim ![0, 3, 4] ![1, 2]
  invFun := ![.inl 0, .inr 0, .inr 1, .inl 1, .inl 2]
  left_inv := by decide
  right_inv := by decide

private lemma pOut_circuit511_eq_comp (p₀ pI pC pT : ℝ) :
    pOut {0} (greedySchedule circuit511).toNoisyOps p₀ pI pC pT =
      pOutIndep {0} (greedySchedule circuit311).toNoisyOps
        ![pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT,
          (1 - (1 - pI) ^ 3 * (1 - 2 * p₀)) / 2,
          (1 - (1 - pI) ^ 3 * (1 - 2 * p₀)) / 2] pI pC pT := by
  let s₁ := (greedySchedule circuit511).rounds.take 3
  let r₃ := [mapGate (sumLeftEmbed e5_s2) (.cnot 0 1 (by decide))]
  let r₄ := [mapGate (sumLeftEmbed e5_s2) (.cnot 0 2 (by decide))]
  let r₅ := [mapGate (sumLeftEmbed e5_s2) (.toffoli 1 2 0 (by decide) (by decide) (by decide))]
  have hrounds : (greedySchedule circuit511).rounds = s₁ ++ [r₃, r₄, r₅] :=
    (List.take_append_drop 3 _).symm.trans
      (congrArg (s₁ ++ ·) (eq_of_list_list_gateBeq (by decide)))
  refine pOut_of_stage1_marginal e5_s2 rfl (greedySchedule circuit511) s₁ r₃ r₄ r₅
    hrounds rfl rfl rfl p₀ pI pC pT _ ?_
  let ops₁ := (s₁.map (roundToNoisyOpsWith (List.finRange 5))).flatten
  let ops3 := (greedySchedule circuit311).toNoisyOpsWith (List.finRange 3)
  let ops2 : List (NoisyOp (Fin 2)) := [.idle 0, .idle 1, .idle 0, .idle 1, .idle 0, .idle 1]
  have hf1 : ops₁.filter (opSubFin3 (n := 5)) =
      mapNoisyOps (sumLeftEmbed (finSumFinEquiv (m := 3) (n := 2))) ops3 := by
    rw [show ops₁ = _ from circuit511_stage1_eq,
      show ops3 = _ from toNoisyOpsWith_finRange_circuit311]
    exact eq_of_list_noisyOpBeq (by decide)
  have hf2 : ops₁.filter (fun op ↦ !opSubFin3 (n := 5) op) =
      mapNoisyOps (sumRightEmbed (finSumFinEquiv (m := 3) (n := 2))) ops2 := by
    rw [show ops₁ = _ from circuit511_stage1_eq]
    exact eq_of_list_noisyOpBeq (by decide)
  have hd1 : ops₁.all (fun op ↦ opSubFin3 op || opOutsideFin3 op) = true := by
    rw [show ops₁ = _ from circuit511_stage1_eq]; decide
  have hs1 : ∀ x : Fin 5 → ZMod 2, evalNoisyOps ops₁ pI pC pT (initDist p₀) x =
      evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          (x ∘ sumLeftEmbed (finSumFinEquiv (m := 3) (n := 2))) *
        indepDist (fun _ : Fin 2 ↦ (1 - (1 - pI) ^ 3 * (1 - 2 * p₀)) / 2)
          (x ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 2))) := fun x ↦ by
    rw [evalNoisyOps_split_left_right (finSumFinEquiv (m := 3) (n := 2)) ops₁ _
        (opSubFin3_disjoint ops₁ hd1) ops3 ops2 hf1 hf2,
      show evalNoisyOps ops3 pI pC pT (initDist p₀) =
        evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀) from
        evalNoisyOps_toNoisyOpsWith (List.nodup_finRange 3) List.mem_finRange _ _ _ _ _,
      evalNoisyOps_six_idle_fin2]
  ext u; rw [marginal₁_apply]
  change (∑ w : Fin 2 → ZMod 2,
      evalNoisyOps ops₁ pI pC pT (initDist p₀) (sumCombine e5_s2 u w)) = _
  simp_rw [hs1]
  have hcongr : ∀ w : Fin 2 → ZMod 2,
      evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          ((sumCombine e5_s2 u w) ∘ sumLeftEmbed (finSumFinEquiv (m := 3) (n := 2))) *
        indepDist (fun _ : Fin 2 ↦ (1 - (1 - pI) ^ 3 * (1 - 2 * p₀)) / 2)
          ((sumCombine e5_s2 u w) ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 2))) =
      evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀) ![u 0, w 0, w 1] *
        indepDist (fun _ : Fin 2 ↦ (1 - (1 - pI) ^ 3 * (1 - 2 * p₀)) / 2) ![u 1, u 2] := fun w ↦ by
    rw [show (sumCombine e5_s2 u w) ∘ sumLeftEmbed (finSumFinEquiv (m := 3) (n := 2)) =
          ![u 0, w 0, w 1] by ext i; fin_cases i <;> rfl,
      show (sumCombine e5_s2 u w) ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 2)) =
          ![u 1, u 2] by ext i; fin_cases i <;> rfl]
  simp_rw [hcongr, ← Finset.sum_mul, marginal_circuit311_block, indepDist_apply, Fin.prod_univ_two,
    Fin.prod_univ_three]
  rw [vec3_0, vec3_1, vec3_2,
    show (![u 1, u 2] : Fin 2 → ZMod 2) 0 = u 1 from rfl,
    show (![u 1, u 2] : Fin 2 → ZMod 2) 1 = u 2 from rfl, mul_assoc]

private lemma circuit511_alg (a b c x : ℝ) :
    let Q := a * b + a + b - a ^ 2 * b * x ^ 2
    let y := b * c * x * Q / 2
    (1 - b * c * (a * b * (a ^ 3 * x) + a * (a ^ 3 * x) + b * y -
        a ^ 2 * b * y * (a ^ 3 * x) * (a ^ 3 * x)) / 2) / 2 =
      (1 - b * c * x * (a ^ 4 * (b + 1) + b ^ 2 * c * Q * (1 - a ^ 8 * x ^ 2) / 2) / 2) / 2 := by
  intro Q y; dsimp only [y, Q]; ring

/-- Exact closed-form output error rate of `(greedySchedule circuit511).toNoisyOps`. -/
theorem pOut_circuit511_exact (p₀ pI pC pT : ℝ) :
    pOut {0} (greedySchedule circuit511).toNoisyOps p₀ pI pC pT =
      (1 - (1 - pC) * (1 - pT) * (1 - 2 * p₀) *
        ((1 - pI) ^ 4 * (2 - pC) + (1 - pC) ^ 2 * (1 - pT) *
          ((1 - pI) * (1 - pC) + (1 - pI) + (1 - pC) -
            (1 - pI) ^ 2 * (1 - pC) * (1 - 2 * p₀) ^ 2) *
          (1 - (1 - pI) ^ 8 * (1 - 2 * p₀) ^ 2) / 2) / 2) / 2 := by
  rw [pOut_circuit511_eq_comp, pOutIndep_circuit311_exact]; dsimp only
  rw [vec3_0, vec3_1, vec3_2, pOut_circuit311_exact]
  have h0 : ∀ y : ℝ, 1 - 2 * ((1 - y) / 2) = y := fun y ↦ by ring
  rw [h0, h0, circuit511_alg (1 - pI) (1 - pC) (1 - pT) (1 - 2 * p₀),
    show (1 - pC) + 1 = 2 - pC by ring]

/-- Zero-idle output error rate of `(greedySchedule circuit511).toNoisyOps`. -/
theorem pOut_circuit511_zero_idle (p₀ pC pT : ℝ) :
    pOut {0} (greedySchedule circuit511).toNoisyOps p₀ 0 pC pT =
      (1 - (1 - pC) * (1 - pT) * (1 - 2 * p₀) *
        ((2 - pC) + (1 - pC) ^ 2 * (1 - pT) *
          (2 * (1 - pC) + 1 - (1 - pC) * (1 - 2 * p₀) ^ 2) *
          (1 - (1 - 2 * p₀) ^ 2) / 2) / 2) / 2 := by
  rw [pOut_circuit511_exact]
  have h1 : (1 - (0 : ℝ)) = 1 := sub_zero 1
  simp only [h1, one_pow, one_mul]
  rw [show (1 - pC) + 1 + (1 - pC) - (1 - pC) * (1 - 2 * p₀) ^ 2 =
      2 * (1 - pC) + 1 - (1 - pC) * (1 - 2 * p₀) ^ 2 by ring]

private lemma circuit511_zero_idle_factor (pC b c x p₀ : ℝ)
    (hb : b = 1 - pC) (hx : x = 1 - 2 * p₀) :
    (1 - b * c * x *
          ((2 - pC) + b ^ 2 * c * (2 * b + 1 - b * x ^ 2) * (1 - x ^ 2) / 2) / 2) / 2 - p₀ =
      (1 + b ^ 2 * c * (1 - x ^ 2) / 2) *
        ((1 - b * c * x * (b + 1 + b - b * x ^ 2) / 2) / 2 - p₀) := by
  subst hb hx; ring

/-- At `pI = 0`, `(greedySchedule circuit511).toNoisyOps` has the exact same lower threshold as
`(greedySchedule circuit311).toNoisyOps` for all `pC, pT ∈ [0, 1]` (`purification.tex:826`). -/
theorem lowerThreshold_circuit511_zero_idle {pC pT : ℝ}
    (hpC : pC ∈ Set.Icc 0 1) (hpT : pT ∈ Set.Icc 0 1) :
    lowerThreshold {0} (greedySchedule circuit511).toNoisyOps 0 pC pT =
      lowerThreshold {0} (greedySchedule circuit311).toNoisyOps 0 pC pT := by
  refine lowerThreshold_eq_of_fixed_iff _ _ 0 pC pT fun p₀ hp₀ ↦ ?_
  rw [pOut_circuit511_zero_idle, pOut_circuit311_exact]
  have hb0 : 0 ≤ 1 - pC := sub_nonneg.mpr hpC.2
  have hc0 : 0 ≤ 1 - pT := sub_nonneg.mpr hpT.2
  have hx0 : 0 ≤ 1 - 2 * p₀ := by linarith [hp₀.2]
  have hx1 : 1 - 2 * p₀ ≤ 1 := by linarith [hp₀.1]
  have hx2 : 0 ≤ 1 - (1 - 2 * p₀) ^ 2 :=
    sub_nonneg.mpr (by simpa [sq] using unit_prod_le_one hx0 hx1 hx1)
  have hfac : 0 < 1 + (1 - pC) ^ 2 * (1 - pT) * (1 - (1 - 2 * p₀) ^ 2) / 2 := by positivity
  rw [← sub_eq_zero, ← sub_eq_zero (b := p₀)]
  have h1 : (1 - (0 : ℝ)) = 1 := sub_zero 1
  simp only [h1, one_pow, one_mul]
  rw [circuit511_zero_idle_factor pC (1 - pC) (1 - pT) (1 - 2 * p₀) p₀ rfl rfl,
    mul_eq_zero, or_iff_right hfac.ne']

private def e7_s2 : Fin 3 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 7 where
  toFun := Sum.elim ![0, 3, 6] (Sum.elim ![1, 2] ![4, 5])
  invFun := ![.inl 0, .inr (.inl 0), .inr (.inl 1), .inl 1, .inr (.inr 0), .inr (.inr 1), .inl 2]
  left_inv := by decide
  right_inv := by decide

private lemma pOut_circuit712_eq_comp (p₀ pI pC pT : ℝ) :
    pOut {0} (greedySchedule circuit712).toNoisyOps p₀ pI pC pT =
      pOutIndep {0} (greedySchedule circuit311).toNoisyOps
        ![pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT,
          pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT,
          (1 - (1 - pI) ^ 3 * (1 - 2 * p₀)) / 2] pI pC pT := by
  let s₁ := (greedySchedule circuit712).rounds.take 3
  let r₃ := [mapGate (sumLeftEmbed e7_s2) (.cnot 0 1 (by decide))]
  let r₄ := [mapGate (sumLeftEmbed e7_s2) (.cnot 0 2 (by decide))]
  let r₅ := [mapGate (sumLeftEmbed e7_s2) (.toffoli 1 2 0 (by decide) (by decide) (by decide))]
  have hrounds : (greedySchedule circuit712).rounds = s₁ ++ [r₃, r₄, r₅] :=
    (List.take_append_drop 3 _).symm.trans
      (congrArg (s₁ ++ ·) (eq_of_list_list_gateBeq (by decide)))
  refine pOut_of_stage1_marginal e7_s2 rfl (greedySchedule circuit712) s₁ r₃ r₄ r₅
    hrounds rfl rfl rfl p₀ pI pC pT _ ?_
  let ops₁ := (s₁.map (roundToNoisyOpsWith (List.finRange 7))).flatten
  let ops3 := (greedySchedule circuit311).toNoisyOpsWith (List.finRange 3)
  let ops4 : List (NoisyOp (Fin 4)) :=
    [ .gate (.cnot 0 1 (by decide)), .idle 2, .idle 3, .gate (.cnot 0 2 (by decide)), .idle 1,
      .idle 3, .gate (.toffoli 1 2 0 (by decide) (by decide) (by decide)), .idle 3 ]
  have hf1 : ops₁.filter (opSubFin3 (n := 7)) =
      mapNoisyOps (sumLeftEmbed (finSumFinEquiv (m := 3) (n := 4))) ops3 := by
    rw [show ops₁ = _ from circuit712_stage1_eq,
      show ops3 = _ from toNoisyOpsWith_finRange_circuit311]
    exact eq_of_list_noisyOpBeq (by decide)
  have hf2 : ops₁.filter (fun op ↦ !opSubFin3 (n := 7) op) =
      mapNoisyOps (sumRightEmbed (finSumFinEquiv (m := 3) (n := 4))) ops4 := by
    rw [show ops₁ = _ from circuit712_stage1_eq]
    exact eq_of_list_noisyOpBeq (by decide)
  have hf3 : ops4.filter (opSubFin3 (n := 4)) =
      mapNoisyOps (sumLeftEmbed (finSumFinEquiv (m := 3) (n := 1))) ops3 := by
    rw [show ops3 = _ from toNoisyOpsWith_finRange_circuit311]
    exact eq_of_list_noisyOpBeq (by decide)
  have hf4 : ops4.filter (fun op ↦ !opSubFin3 (n := 4) op) =
      mapNoisyOps (sumRightEmbed (finSumFinEquiv (m := 3) (n := 1)))
        [.idle 0, .idle 0, .idle 0] :=
    eq_of_list_noisyOpBeq (by decide)
  have hd1 : ops₁.all (fun op ↦ opSubFin3 op || opOutsideFin3 op) = true := by
    rw [show ops₁ = _ from circuit712_stage1_eq]; decide
  have hd2 : ops4.all (fun op ↦ opSubFin3 op || opOutsideFin3 op) = true := by decide
  have hs1 : ∀ x : Fin 7 → ZMod 2, evalNoisyOps ops₁ pI pC pT (initDist p₀) x =
      evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          (x ∘ sumLeftEmbed (finSumFinEquiv (m := 3) (n := 4))) *
        evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          (x ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 4)) ∘
            sumLeftEmbed (finSumFinEquiv (m := 3) (n := 1))) *
        indepDist (fun _ : Fin 1 ↦ (1 - (1 - pI) ^ 3 * (1 - 2 * p₀)) / 2)
          (x ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 4)) ∘
            sumRightEmbed (finSumFinEquiv (m := 3) (n := 1))) := fun x ↦ by
    rw [evalNoisyOps_split_left_right (finSumFinEquiv (m := 3) (n := 4)) ops₁ _
        (opSubFin3_disjoint ops₁ hd1) ops3 ops4 hf1 hf2,
      evalNoisyOps_split_left_right (finSumFinEquiv (m := 3) (n := 1)) ops4 _
        (opSubFin3_disjoint ops4 hd2) ops3 _ hf3 hf4,
      evalNoisyOps_three_idle_fin1]
    have h3 : evalNoisyOps ops3 pI pC pT (initDist p₀) =
        evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀) :=
      evalNoisyOps_toNoisyOpsWith (List.nodup_finRange 3) List.mem_finRange _ _ _ _ _
    rw [h3, mul_assoc]; rfl
  ext u; rw [marginal₁_apply]
  change (∑ w : Fin 2 ⊕ Fin 2 → ZMod 2,
      evalNoisyOps ops₁ pI pC pT (initDist p₀) (sumCombine e7_s2 u w)) = _
  simp_rw [hs1]
  have hcongr : ∀ w : Fin 2 ⊕ Fin 2 → ZMod 2,
      evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          ((sumCombine e7_s2 u w) ∘ sumLeftEmbed (finSumFinEquiv (m := 3) (n := 4))) *
        evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          ((sumCombine e7_s2 u w) ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 4)) ∘
            sumLeftEmbed (finSumFinEquiv (m := 3) (n := 1))) *
        indepDist (fun _ : Fin 1 ↦ (1 - (1 - pI) ^ 3 * (1 - 2 * p₀)) / 2)
          ((sumCombine e7_s2 u w) ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 4)) ∘
            sumRightEmbed (finSumFinEquiv (m := 3) (n := 1))) =
      (evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          ![u 0, (w ∘ Sum.inl) 0, (w ∘ Sum.inl) 1] *
        evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀)
          ![u 1, (w ∘ Sum.inr) 0, (w ∘ Sum.inr) 1]) *
        indepDist (fun _ : Fin 1 ↦ (1 - (1 - pI) ^ 3 * (1 - 2 * p₀)) / 2) (fun _ ↦ u 2) :=
          fun w ↦ by
    rw [show (sumCombine e7_s2 u w) ∘ sumLeftEmbed (finSumFinEquiv (m := 3) (n := 4)) =
          ![u 0, (w ∘ Sum.inl) 0, (w ∘ Sum.inl) 1] by ext i; fin_cases i <;> rfl,
      show (sumCombine e7_s2 u w) ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 4)) ∘
          sumLeftEmbed (finSumFinEquiv (m := 3) (n := 1)) =
          ![u 1, (w ∘ Sum.inr) 0, (w ∘ Sum.inr) 1] by ext i; fin_cases i <;> rfl,
      show (sumCombine e7_s2 u w) ∘ sumRightEmbed (finSumFinEquiv (m := 3) (n := 4)) ∘
          sumRightEmbed (finSumFinEquiv (m := 3) (n := 1)) = fun _ ↦ u 2 by
        ext i; fin_cases i; rfl]
  simp_rw [hcongr, ← Finset.sum_mul]
  let F3 : ZMod 2 → (Fin 2 → ZMod 2) → ℝ := fun b v ↦
    evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT (initDist p₀) ![b, v 0, v 1]
  change (∑ w : Fin 2 ⊕ Fin 2 → ZMod 2,
      F3 (u 0) ![(w ∘ Sum.inl) 0, (w ∘ Sum.inl) 1] *
        F3 (u 1) ![(w ∘ Sum.inr) 0, (w ∘ Sum.inr) 1]) * _ = _
  rw [sum_fin2_2_prod F3 (u 0) (u 1)]
  change ((∑ w₀ : Fin 2 → ZMod 2, evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT
        (initDist p₀) ![u 0, w₀ 0, w₀ 1]) *
      (∑ w₁ : Fin 2 → ZMod 2, evalNoisyOps (greedySchedule circuit311).toNoisyOps pI pC pT
        (initDist p₀) ![u 1, w₁ 0, w₁ 1])) * _ = _
  rw [marginal_circuit311_block, marginal_circuit311_block,
    indepDist_apply, Fin.prod_univ_one, indepDist_apply, Fin.prod_univ_three, vec3_0, vec3_1,
      vec3_2]

private lemma circuit712_alg (a b c x : ℝ) :
    let y := b * c * x * (a * b + a + b - a ^ 2 * b * x ^ 2) / 2
    (1 - b * c * (a * b * y + a * (a ^ 3 * x) + b * y -
        a ^ 2 * b * y * y * (a ^ 3 * x)) / 2) / 2 =
      (1 - b * c * (a ^ 4 * x + (a + 1) * b * y - a ^ 5 * b * x * y ^ 2) / 2) / 2 := by
  intro y; dsimp only [y]; ring

/-- Exact closed-form output error rate of `(greedySchedule circuit712).toNoisyOps`. -/
theorem pOut_circuit712_exact (p₀ pI pC pT : ℝ) :
    pOut {0} (greedySchedule circuit712).toNoisyOps p₀ pI pC pT =
      (1 - (1 - pC) * (1 - pT) *
        ((1 - pI) ^ 4 * (1 - 2 * p₀) + (2 - pI) * (1 - pC) *
          ((1 - pC) * (1 - pT) * (1 - 2 * p₀) *
            ((1 - pI) * (1 - pC) + (1 - pI) + (1 - pC) -
              (1 - pI) ^ 2 * (1 - pC) * (1 - 2 * p₀) ^ 2) / 2) -
          (1 - pI) ^ 5 * (1 - pC) * (1 - 2 * p₀) *
            ((1 - pC) * (1 - pT) * (1 - 2 * p₀) *
              ((1 - pI) * (1 - pC) + (1 - pI) + (1 - pC) -
                (1 - pI) ^ 2 * (1 - pC) * (1 - 2 * p₀) ^ 2) / 2) ^ 2) / 2) / 2 := by
  rw [pOut_circuit712_eq_comp, pOutIndep_circuit311_exact]; dsimp only
  rw [vec3_0, vec3_1, vec3_2, pOut_circuit311_exact]
  have hy : ∀ y : ℝ, 1 - 2 * ((1 - y) / 2) = y := fun y ↦ by ring
  rw [hy, hy]
  rw [circuit712_alg (1 - pI) (1 - pC) (1 - pT) (1 - 2 * p₀),
    show (1 - pI) + 1 = 2 - pI by ring]

/-- Zero-idle output error rate of `(greedySchedule circuit712).toNoisyOps`. -/
theorem pOut_circuit712_zero_idle (p₀ pC pT : ℝ) :
    pOut {0} (greedySchedule circuit712).toNoisyOps p₀ 0 pC pT =
      (1 - (1 - pC) * (1 - pT) *
        ((1 - 2 * p₀) + 2 * (1 - pC) *
          ((1 - pC) * (1 - pT) * (1 - 2 * p₀) *
            (2 * (1 - pC) + 1 - (1 - pC) * (1 - 2 * p₀) ^ 2) / 2) -
          (1 - pC) * (1 - 2 * p₀) *
            ((1 - pC) * (1 - pT) * (1 - 2 * p₀) *
              (2 * (1 - pC) + 1 - (1 - pC) * (1 - 2 * p₀) ^ 2) / 2) ^ 2) / 2) / 2 := by
  rw [pOut_circuit712_exact]
  have h1 : (1 - (0 : ℝ)) = 1 := sub_zero 1
  have h2 : (2 - (0 : ℝ)) = 2 := sub_zero 2
  simp only [h1, h2, one_pow, one_mul]
  rw [show (1 - pC) + 1 + (1 - pC) - (1 - pC) * (1 - 2 * p₀) ^ 2 =
      2 * (1 - pC) + 1 - (1 - pC) * (1 - 2 * p₀) ^ 2 by ring]

private lemma circuit712_zero_idle_y_le_one {b c x : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    b * c * x * (2 * b + 1 - b * x ^ 2) / 2 ≤ 1 := by
  have hbc : 0 ≤ 1 - b * c := sub_nonneg.mpr (unit_prod_le_one hb0 hb1 hc1)
  have hsub : 0 ≤ 1 - b := sub_nonneg.mpr hb1
  have hx2 : 0 ≤ 2 - x := by linarith
  have hx1p : 0 ≤ x + 2 := by linarith
  have hid : 1 - b * c * x * (2 * b + 1 - b * x ^ 2) / 2 =
      (1 - b * c) + b * c * ((1 - b) * (2 - x) + b * (1 - x) ^ 2 * (x + 2)) / 2 := by ring
  have hnon : 0 ≤ 1 - b * c * x * (2 * b + 1 - b * x ^ 2) / 2 := by rw [hid]; positivity
  linarith

private lemma circuit712_zero_idle_factor (b c x p₀ : ℝ) (hx : x = 1 - 2 * p₀) :
    let y := b * c * x * (2 * b + 1 - b * x ^ 2) / 2
    (1 - b * c * (x + 2 * b * y - b * x * y ^ 2) / 2) / 2 - p₀ =
      (1 + b ^ 2 * c / 2 * (2 - x * (y + x))) *
        ((1 - b * c * x * (b + 1 + b - b * x ^ 2) / 2) / 2 - p₀) := by
  subst hx; intro y; dsimp only [y]; ring

/-- At `pI = 0`, `(greedySchedule circuit712).toNoisyOps` has the exact same lower threshold as
`(greedySchedule circuit311).toNoisyOps` for all `pC, pT ∈ [0, 1]` (`purification.tex:826`). -/
theorem lowerThreshold_circuit712_zero_idle {pC pT : ℝ}
    (hpC : pC ∈ Set.Icc 0 1) (hpT : pT ∈ Set.Icc 0 1) :
    lowerThreshold {0} (greedySchedule circuit712).toNoisyOps 0 pC pT =
      lowerThreshold {0} (greedySchedule circuit311).toNoisyOps 0 pC pT := by
  refine lowerThreshold_eq_of_fixed_iff _ _ 0 pC pT fun p₀ hp₀ ↦ ?_
  rw [pOut_circuit712_zero_idle, pOut_circuit311_exact]
  have hb0 : 0 ≤ 1 - pC := sub_nonneg.mpr hpC.2
  have hb1 : 1 - pC ≤ 1 := sub_le_self 1 hpC.1
  have hc0 : 0 ≤ 1 - pT := sub_nonneg.mpr hpT.2
  have hc1 : 1 - pT ≤ 1 := sub_le_self 1 hpT.1
  have hx0 : 0 ≤ 1 - 2 * p₀ := by linarith [hp₀.2]
  have hx1 : 1 - 2 * p₀ ≤ 1 := by linarith [hp₀.1]
  have hxsq : (1 - 2 * p₀) ^ 2 ≤ 1 := by
    simpa [sq] using unit_prod_le_one hx0 hx1 hx1
  have hbx : (1 - pC) * (1 - 2 * p₀) ^ 2 ≤ 1 - pC := mul_le_of_le_one_right hb0 hxsq
  have h2b : 0 ≤ 2 * (1 - pC) + 1 - (1 - pC) * (1 - 2 * p₀) ^ 2 := by linarith
  have hg0 : 0 ≤ (1 - pC) * (1 - pT) * (1 - 2 * p₀) *
      (2 * (1 - pC) + 1 - (1 - pC) * (1 - 2 * p₀) ^ 2) / 2 := by positivity
  have hg1 : (1 - pC) * (1 - pT) * (1 - 2 * p₀) *
      (2 * (1 - pC) + 1 - (1 - pC) * (1 - 2 * p₀) ^ 2) / 2 ≤ 1 :=
    circuit712_zero_idle_y_le_one hb0 hb1 hc0 hc1 hx0 hx1
  have hprod : (1 - 2 * p₀) * ((1 - pC) * (1 - pT) * (1 - 2 * p₀) *
      (2 * (1 - pC) + 1 - (1 - pC) * (1 - 2 * p₀) ^ 2) / 2 + (1 - 2 * p₀)) ≤ 1 * 2 :=
    mul_le_mul hx1 ((add_le_add hg1 hx1).trans_eq (by norm_num)) (add_nonneg hg0 hx0) zero_le_one
  have h2 : 0 ≤ 2 - (1 - 2 * p₀) * ((1 - pC) * (1 - pT) * (1 - 2 * p₀) *
      (2 * (1 - pC) + 1 - (1 - pC) * (1 - 2 * p₀) ^ 2) / 2 + (1 - 2 * p₀)) := by linarith
  have hfac : 0 < 1 + (1 - pC) ^ 2 * (1 - pT) / 2 * (2 - (1 - 2 * p₀) * ((1 - pC) * (1 - pT) *
      (1 - 2 * p₀) * (2 * (1 - pC) + 1 - (1 - pC) * (1 - 2 * p₀) ^ 2) / 2 + (1 - 2 * p₀))) := by
    positivity
  rw [← sub_eq_zero, ← sub_eq_zero (b := p₀)]
  have h1 : (1 - (0 : ℝ)) = 1 := sub_zero 1
  simp only [h1, one_pow, one_mul]
  rw [circuit712_zero_idle_factor (1 - pC) (1 - pT) (1 - 2 * p₀) p₀ rfl,
    mul_eq_zero, or_iff_right hfac.ne']

private lemma circuit511_712_wire_mono {p₀ p₀' pI pC pT : ℝ}
    (hp₀0 : 0 ≤ p₀) (hp₀ : p₀ ≤ p₀') (hp₀' : p₀' ≤ 1 / 2)
    (hpI : pI ∈ Set.Icc 0 1) (hpC : pC ∈ Set.Icc 0 1) (hpT : pT ∈ Set.Icc 0 1) :
    (0 ≤ pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT ∧
      pOut {0} (greedySchedule circuit311).toNoisyOps p₀ pI pC pT ≤
        pOut {0} (greedySchedule circuit311).toNoisyOps p₀' pI pC pT ∧
      pOut {0} (greedySchedule circuit311).toNoisyOps p₀' pI pC pT ≤ 1 / 2) ∧
    (0 ≤ (1 - (1 - pI) ^ 3 * (1 - 2 * p₀)) / 2 ∧
      (1 - (1 - pI) ^ 3 * (1 - 2 * p₀)) / 2 ≤ (1 - (1 - pI) ^ 3 * (1 - 2 * p₀')) / 2 ∧
      (1 - (1 - pI) ^ 3 * (1 - 2 * p₀')) / 2 ≤ 1 / 2) := by
  have h1pI : 0 ≤ 1 - pI := sub_nonneg.mpr hpI.2
  have h3h : pOut {0} (greedySchedule circuit311).toNoisyOps p₀' pI pC pT ≤ 1 / 2 := by
    have := pOut_circuit311_monotone (hp₀0.trans hp₀) hp₀' le_rfl
      hpI.1 le_rfl hpI.2 hpC.1 le_rfl hpC.2 hpT.1 le_rfl hpT.2
    rwa [pOut_half (Finset.singleton_nonempty 0)] at this
  have hi0 : (1 - pI) ^ 3 * (1 - 2 * p₀) ≤ 1 :=
    unit_prod_le_one (pow_nonneg h1pI 3) (pow_le_one₀ h1pI (sub_le_self 1 hpI.1)) (by linarith)
  have him : (1 - pI) ^ 3 * (1 - 2 * p₀') ≤ (1 - pI) ^ 3 * (1 - 2 * p₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg h1pI 3)
  have hih : 0 ≤ (1 - pI) ^ 3 * (1 - 2 * p₀') := mul_nonneg (pow_nonneg h1pI 3) (by linarith)
  exact ⟨⟨(pOut_mem_Icc {0} _ ⟨hp₀0, hp₀.trans (hp₀'.trans (by norm_num))⟩ hpI hpC hpT).1,
    pOut_circuit311_monotone hp₀0 hp₀ hp₀' hpI.1 le_rfl hpI.2 hpC.1 le_rfl hpC.2
      hpT.1 le_rfl hpT.2, h3h⟩, ⟨by linarith, by linarith, by linarith⟩⟩

/-- At positive idle noise `(pI, pC, pT) = (1/1000, 3/1000, 3/1000)`, `circuit311` has strictly
smaller lower threshold than both `circuit511` and `circuit712`, separated at `p₀ = 381/100000`
(`purification.tex:826`). -/
theorem lowerThreshold_circuit311_lt_circuit511_and_circuit712 :
    lowerThreshold {0} (greedySchedule circuit311).toNoisyOps
        (1 / 1000) (3 / 1000) (3 / 1000) < 381 / 100000 ∧
      381 / 100000 < lowerThreshold {0} (greedySchedule circuit511).toNoisyOps
        (1 / 1000) (3 / 1000) (3 / 1000) ∧
      381 / 100000 < lowerThreshold {0} (greedySchedule circuit712).toNoisyOps
        (1 / 1000) (3 / 1000) (3 / 1000) := by
  have hpI : (1 / 1000 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hpC : (3 / 1000 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hpT : (3 / 1000 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have h3 : lowerThreshold {0} (greedySchedule circuit311).toNoisyOps
      (1 / 1000) (3 / 1000) (3 / 1000) < 381 / 100000 := by
    have h0 : 0 < pOut {0} (greedySchedule circuit311).toNoisyOps
        0 (1 / 1000) (3 / 1000) (3 / 1000) := by
      rw [pOut_circuit311_exact]; norm_num
    have hw : pOut {0} (greedySchedule circuit311).toNoisyOps
        (381 / 100000) (1 / 1000) (3 / 1000) (3 / 1000) < 381 / 100000 := by
      rw [pOut_circuit311_exact]; norm_num
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have hfix := (lowerThreshold_mem (Finset.singleton_nonempty 0)
        (greedySchedule circuit311).toNoisyOps (1 / 1000) (3 / 1000) (3 / 1000)).2
      rw [← heq] at hfix; linarith
    · linarith [lt_pOut_of_lt_lowerThreshold (Finset.singleton_nonempty 0)
        (greedySchedule circuit311).toNoisyOps h0 (by norm_num) hlt]
  have h5m : ∀ {p₀ p₀'}, 0 ≤ p₀ → p₀ ≤ p₀' → p₀' ≤ 1 / 2 →
      pOut {0} (greedySchedule circuit511).toNoisyOps p₀ (1 / 1000) (3 / 1000) (3 / 1000) ≤
      pOut {0} (greedySchedule circuit511).toNoisyOps p₀' (1 / 1000) (3 / 1000) (3 / 1000) := by
    intro p₀ p₀' hpa hpb hpc; rw [pOut_circuit511_eq_comp, pOut_circuit511_eq_comp]
    have hm := circuit511_712_wire_mono hpa hpb hpc hpI hpC hpT
    exact pOutIndep_circuit311_monotone
      (fun i ↦ by fin_cases i <;> [exact hm.1; exact hm.2; exact hm.2])
      hpI.1 le_rfl hpI.2 hpC.1 le_rfl hpC.2 hpT.1 le_rfl hpT.2
  have h7m : ∀ {p₀ p₀'}, 0 ≤ p₀ → p₀ ≤ p₀' → p₀' ≤ 1 / 2 →
      pOut {0} (greedySchedule circuit712).toNoisyOps p₀ (1 / 1000) (3 / 1000) (3 / 1000) ≤
      pOut {0} (greedySchedule circuit712).toNoisyOps p₀' (1 / 1000) (3 / 1000) (3 / 1000) := by
    intro p₀ p₀' hpa hpb hpc; rw [pOut_circuit712_eq_comp, pOut_circuit712_eq_comp]
    have hm := circuit511_712_wire_mono hpa hpb hpc hpI hpC hpT
    exact pOutIndep_circuit311_monotone
      (fun i ↦ by fin_cases i <;> [exact hm.1; exact hm.1; exact hm.2])
      hpI.1 le_rfl hpI.2 hpC.1 le_rfl hpC.2 hpT.1 le_rfl hpT.2
  let f3Q : ℚ → ℚ := fun p ↦ (1 - (1 - 3 / 1000) * (1 - 3 / 1000) * (1 - 2 * p) *
    ((1 - 1 / 1000) * (1 - 3 / 1000) + (1 - 1 / 1000) + (1 - 3 / 1000) -
      (1 - 1 / 1000) ^ 2 * (1 - 3 / 1000) * (1 - 2 * p) ^ 2) / 2) / 2
  let fIndepQ : ℚ → ℚ → ℚ → ℚ := fun q₀ q₁ q₂ ↦
    (1 - (1 - 3 / 1000) * (1 - 3 / 1000) *
      ((1 - 1 / 1000) * (1 - 3 / 1000) * (1 - 2 * q₁) + (1 - 1 / 1000) * (1 - 2 * q₂) +
        (1 - 3 / 1000) * (1 - 2 * q₀) -
        (1 - 1 / 1000) ^ 2 * (1 - 3 / 1000) * (1 - 2 * q₀) * (1 - 2 * q₁) * (1 - 2 * q₂)) /
      2) / 2
  let wQ : ℚ → ℚ := fun p ↦ (1 - (1 - 1 / 1000) ^ 3 * (1 - 2 * p)) / 2
  have hf3_cast : ∀ p : ℚ,
      pOut {0} (greedySchedule circuit311).toNoisyOps (p : ℝ) (1 / 1000) (3 / 1000) (3 / 1000) =
        (f3Q p : ℝ) := fun p ↦ by
    rw [pOut_circuit311_exact]; simp only [f3Q]; push_cast; rfl
  have hf5_cast : ∀ p : ℚ,
      pOut {0} (greedySchedule circuit511).toNoisyOps (p : ℝ) (1 / 1000) (3 / 1000) (3 / 1000) =
        (fIndepQ (f3Q p) (wQ p) (wQ p) : ℝ) := fun p ↦ by
    rw [pOut_circuit511_eq_comp, pOutIndep_circuit311_exact]; dsimp only
    rw [vec3_0, vec3_1, vec3_2, hf3_cast p]
    simp only [fIndepQ, wQ]; push_cast; rfl
  have hf7_cast : ∀ p : ℚ,
      pOut {0} (greedySchedule circuit712).toNoisyOps (p : ℝ) (1 / 1000) (3 / 1000) (3 / 1000) =
        (fIndepQ (f3Q p) (f3Q p) (wQ p) : ℝ) := fun p ↦ by
    rw [pOut_circuit712_eq_comp, pOutIndep_circuit311_exact]; dsimp only
    rw [vec3_0, vec3_1, vec3_2, hf3_cast p]
    simp only [fIndepQ, wQ]; push_cast; rfl
  have h5 : 381 / 100000 < lowerThreshold {0} (greedySchedule circuit511).toNoisyOps
      (1 / 1000) (3 / 1000) (3 / 1000) := by
    have hm := lowerThreshold_mem (Finset.singleton_nonempty 0)
      (greedySchedule circuit511).toNoisyOps (1 / 1000) (3 / 1000) (3 / 1000)
    have h0 : 376 / 100000 < pOut {0} (greedySchedule circuit511).toNoisyOps
        0 (1 / 1000) (3 / 1000) (3 / 1000) := by
      have h0' : ((0 : ℚ) : ℝ) = (0 : ℝ) := Rat.cast_zero
      have hq' : ((376 / 100000 : ℚ) : ℝ) = 376 / 100000 := by push_cast; rfl
      rw [← h0', hf5_cast 0, ← hq']
      refine Rat.cast_lt.mpr (by simp only [fIndepQ, f3Q, wQ]; norm_num)
    have h1 : 381 / 100000 < pOut {0} (greedySchedule circuit511).toNoisyOps
        (376 / 100000) (1 / 1000) (3 / 1000) (3 / 1000) := by
      have hq : ((376 / 100000 : ℚ) : ℝ) = 376 / 100000 := by push_cast; rfl
      have hq' : ((381 / 100000 : ℚ) : ℝ) = 381 / 100000 := by push_cast; rfl
      rw [← hq, hf5_cast (376 / 100000), ← hq']
      refine Rat.cast_lt.mpr (by simp only [fIndepQ, f3Q, wQ]; norm_num)
    have s0 := (h5m le_rfl hm.1.1 hm.1.2).trans_eq hm.2
    have s1 := (h5m (p₀ := 376 / 100000) (by norm_num) (by linarith) hm.1.2).trans_eq hm.2
    linarith
  have h7 : 381 / 100000 < lowerThreshold {0} (greedySchedule circuit712).toNoisyOps
      (1 / 1000) (3 / 1000) (3 / 1000) := by
    have hm := lowerThreshold_mem (Finset.singleton_nonempty 0)
      (greedySchedule circuit712).toNoisyOps (1 / 1000) (3 / 1000) (3 / 1000)
    have h0 : 377 / 100000 < pOut {0} (greedySchedule circuit712).toNoisyOps
        0 (1 / 1000) (3 / 1000) (3 / 1000) := by
      have h0' : ((0 : ℚ) : ℝ) = (0 : ℝ) := Rat.cast_zero
      have hq' : ((377 / 100000 : ℚ) : ℝ) = 377 / 100000 := by push_cast; rfl
      rw [← h0', hf7_cast 0, ← hq']
      refine Rat.cast_lt.mpr (by simp only [fIndepQ, f3Q, wQ]; norm_num)
    have h1 : 381 / 100000 < pOut {0} (greedySchedule circuit712).toNoisyOps
        (377 / 100000) (1 / 1000) (3 / 1000) (3 / 1000) := by
      have hq : ((377 / 100000 : ℚ) : ℝ) = 377 / 100000 := by push_cast; rfl
      have hq' : ((381 / 100000 : ℚ) : ℝ) = 381 / 100000 := by push_cast; rfl
      rw [← hq, hf7_cast (377 / 100000), ← hq']
      refine Rat.cast_lt.mpr (by simp only [fIndepQ, f3Q, wQ]; norm_num)
    have s0 := (h7m le_rfl hm.1.1 hm.1.2).trans_eq hm.2
    have s1 := (h7m (p₀ := 377 / 100000) (by norm_num) (by linarith) hm.1.2).trans_eq hm.2
    linarith
  exact ⟨h3, h5, h7⟩

end Papers.arxiv_2209_05391
