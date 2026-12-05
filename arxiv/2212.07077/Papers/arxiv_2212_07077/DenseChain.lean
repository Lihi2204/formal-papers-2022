module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Illanes, Benjamin Vejnar, "The
   hyperspace of non-blockers of singletons, all the possible examples", arXiv:2212.07077,
   https://arxiv.org/abs/2212.07077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Connected.Continuum
public import PaperLib.Topology.Metrizable.HilbertCube

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Vanishing-Step Dense Sequences in Metric Continua and the Hilbert Cube

This module constructs dense sequences with vanishing consecutive steps inside arbitrary metric
continua and specializes the construction to compact connected subsets of `HilbertCube`:

1. **Finite $\varepsilon$-chains in continua**: `exists_epsChain_of_isContinuum` and
   `exists_epsChain_finset_of_isContinuum` connect any finite set of points inside a metric
   continuum by finite chains of step size strictly below $\varepsilon$.
2. **Vanishing-step tail-dense sequences**: `exists_vanishingStep_dense_seq_metric` constructs a
   sequence $c : \mathbb{N} \to K$ whose consecutive distances tend to $0$ and every tail of which
   is dense in $K$, and `exists_vanishingStep_dense_seq_hilbertCube` transfers these properties to
   coordinatewise differences and closures in `HilbertCube`.

## Main declarations

- `exists_epsChain_of_isContinuum`, `exists_epsChain_finset_of_isContinuum`,
  `exists_vanishingStep_dense_seq_metric`, `exists_vanishingStep_dense_seq_hilbertCube`.

## Source correspondence

- Specification file: `main.tex`
- Section 2 (limiting ends of one-ended and two-ended chains of pseudo-arcs onto target continua
  $C \in \mathcal{C}$ and $\overline{U}, \overline{V}$ for $U, V \in \mathcal{B}$):
  `exists_vanishingStep_dense_seq_hilbertCube`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07077

open Filter Set Topology TopologicalSpace

section MetricChain

private def IsEpsChainIn {M : Type*} [MetricSpace M] (K : Set M) (ε : ℝ)
    (l : List M) : Prop :=
  l ≠ [] ∧ (∀ x ∈ l, x ∈ K) ∧
    ∀ ⦃i : ℕ⦄ (hi : i + 1 < l.length), dist (l[i]'(by omega)) (l[i + 1]'hi) < ε

private lemma isEpsChainIn_singleton {M : Type*} [MetricSpace M] {K : Set M} {ε : ℝ}
    {a : M} (ha : a ∈ K) : IsEpsChainIn K ε [a] := by
  refine ⟨by simp, fun x hx ↦ ?_, fun i hi ↦ by simp at hi⟩
  rw [List.mem_singleton.mp hx]
  exact ha

private lemma isEpsChainIn_append {M : Type*} [MetricSpace M] {K : Set M} {ε : ℝ}
    {l₁ l₂ : List M} (h₁ : IsEpsChainIn K ε l₁) (h₂ : IsEpsChainIn K ε l₂)
    (hseam : dist (l₁.getLast h₁.1) (l₂.head h₂.1) < ε) :
    IsEpsChainIn K ε (l₁ ++ l₂) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil h₁.1 l₂, fun x hx ↦ ?_, fun i hi ↦ ?_⟩
  · rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact h₁.2.1 x hx₁
    · exact h₂.2.1 x hx₂
  · rw [List.length_append] at hi
    by_cases hi1 : i + 1 < l₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
      exact h₁.2.2 hi1
    · by_cases hi2 : i < l₁.length
      · have hieq : i = l₁.length - 1 := by omega
        rw [List.getElem_append_left hi2, List.getElem_append_right (by omega)]
        have hzero : i + 1 - l₁.length = 0 := by omega
        have hlast : l₁[i]'hi2 = l₁.getLast h₁.1 := by
          simp [hieq, List.getLast_eq_getElem h₁.1]
        have hhead : l₂[i + 1 - l₁.length]'(by omega) = l₂.head h₂.1 := by
          simp [hzero, List.head_eq_getElem_zero h₂.1]
        rw [hlast, hhead]
        exact hseam
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hidx : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
        have h := h₂.2.2 (i := i - l₁.length) (by omega)
        simpa [hidx] using h

private lemma head_append_ne_nil {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) :
    (l₁ ++ l₂).head (List.append_ne_nil_of_left_ne_nil h₁ l₂) = l₁.head h₁ := by
  cases l₁ with
  | nil => exact absurd rfl h₁
  | cons _ _ => rfl

private lemma getLast_append_ne_nil {α : Type*} {l₁ l₂ : List α} (h₂ : l₂ ≠ []) :
    (l₁ ++ l₂).getLast (List.append_ne_nil_of_right_ne_nil l₁ h₂) = l₂.getLast h₂ := by
  induction l₁ with
  | nil => rfl
  | cons _ t ih =>
    simpa [List.cons_append, List.getLast_cons (List.append_ne_nil_of_right_ne_nil t h₂)] using ih

/-- Any two points `a, b` in a metric continuum `K` can be joined by a finite chain inside `K`
with consecutive step distances strictly less than `ε > 0`. -/
theorem exists_epsChain_of_isContinuum {M : Type*} [MetricSpace M] {K : Set M}
    (hK : IsContinuum K) {ε : ℝ} (hε : 0 < ε) {a b : M} (ha : a ∈ K) (hb : b ∈ K) :
    ∃ (l : List M) (hne : l ≠ []),
      l.head hne = a ∧ l.getLast hne = b ∧ (∀ x ∈ l, x ∈ K) ∧
        ∀ ⦃i : ℕ⦄ (hi : i + 1 < l.length), dist (l[i]'(by omega)) (l[i + 1]'hi) < ε := by
  let Reach (x : M) : Prop :=
    ∃ (l : List M) (hne : l ≠ []),
      l.head hne = a ∧ l.getLast hne = x ∧ (∀ z ∈ l, z ∈ K) ∧
        ∀ ⦃i : ℕ⦄ (hi : i + 1 < l.length), dist (l[i]'(by omega)) (l[i + 1]'hi) < ε
  have hReach_self : Reach a :=
    ⟨[a], by simp, rfl, rfl, fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact ha,
      fun i hi ↦ by simp at hi⟩
  have hReach_step : ∀ {x y : M}, Reach x → y ∈ K → dist x y < ε → Reach y := by
    rintro x y ⟨l, hne, hlhead, hllast, hlmem, hlstep⟩ hy hxy
    have hch : IsEpsChainIn K ε (l ++ [y]) :=
      isEpsChainIn_append ⟨hne, hlmem, hlstep⟩ (isEpsChainIn_singleton hy)
        (by simpa [hllast] using hxy)
    refine ⟨l ++ [y], hch.1, ?_, ?_, hch.2.1, hch.2.2⟩
    · rw [head_append_ne_nil hne, hlhead]
    · rw [getLast_append_ne_nil (by simp)]
      rfl
  by_contra hnot
  let U : Set M := ⋃ x ∈ {x ∈ K | Reach x}, Metric.ball x ε
  let V : Set M := ⋃ x ∈ {x ∈ K | ¬ Reach x}, Metric.ball x ε
  have hUo : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hVo : IsOpen V := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hcov : K ⊆ U ∪ V := by
    intro y hy
    by_cases hRy : Reach y
    · exact Or.inl (mem_biUnion ⟨hy, hRy⟩ (Metric.mem_ball_self hε))
    · exact Or.inr (mem_biUnion ⟨hy, hRy⟩ (Metric.mem_ball_self hε))
  have haU : (K ∩ U).Nonempty :=
    ⟨a, ha, mem_biUnion ⟨ha, hReach_self⟩ (Metric.mem_ball_self hε)⟩
  have hbV : (K ∩ V).Nonempty :=
    ⟨b, hb, mem_biUnion ⟨hb, hnot⟩ (Metric.mem_ball_self hε)⟩
  obtain ⟨z, hzK, hzU, hzV⟩ := hK.isPreconnected U V hUo hVo hcov haU hbV
  rcases mem_iUnion₂.mp hzU with ⟨x₁, ⟨hx₁K, hx₁R⟩, hzx₁⟩
  rcases mem_iUnion₂.mp hzV with ⟨x₂, ⟨hx₂K, hx₂R⟩, hzx₂⟩
  have hRz : Reach z := hReach_step hx₁R hzK (by simpa [Metric.mem_ball, dist_comm] using hzx₁)
  exact hx₂R (hReach_step hRz hx₂K (Metric.mem_ball.mp hzx₂))

/-- Starting from `a ∈ K`, a finite subset `s ⊆ K` can be covered by a finite `ε`-chain inside
`K`. -/
theorem exists_epsChain_finset_of_isContinuum {M : Type*} [MetricSpace M] {K : Set M}
    (hK : IsContinuum K) {ε : ℝ} (hε : 0 < ε) {a : M} (ha : a ∈ K)
    (s : Finset M) (hs : ∀ x ∈ s, x ∈ K) :
    ∃ (l : List M) (hne : l ≠ []),
      l.head hne = a ∧ (∀ x ∈ s, x ∈ l) ∧ (∀ x ∈ l, x ∈ K) ∧
        ∀ ⦃i : ℕ⦄ (hi : i + 1 < l.length), dist (l[i]'(by omega)) (l[i + 1]'hi) < ε := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨[a], by simp, rfl, fun x hx ↦ by simp at hx,
      fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact ha, fun i hi ↦ by simp at hi⟩
  | @insert y s hy_not ih =>
    have hyK : y ∈ K := hs y (Finset.mem_insert_self y s)
    have hsK : ∀ x ∈ s, x ∈ K := fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨l₁, hne₁, hhead₁, hmem₁, hK₁, hstep₁⟩ := ih hsK
    let b : M := l₁.getLast hne₁
    have hbK : b ∈ K := hK₁ b (List.getLast_mem hne₁)
    obtain ⟨l₂, hne₂, hhead₂, hlast₂, hK₂, hstep₂⟩ :=
      exists_epsChain_of_isContinuum hK hε hbK hyK
    have hseam : dist (l₁.getLast hne₁) (l₂.head hne₂) < ε := by
      simpa [b, hhead₂] using hε
    have hch := isEpsChainIn_append ⟨hne₁, hK₁, hstep₁⟩ ⟨hne₂, hK₂, hstep₂⟩ hseam
    refine ⟨l₁ ++ l₂, hch.1, ?_, fun x hx ↦ ?_, hch.2.1, hch.2.2⟩
    · rw [head_append_ne_nil hne₁, hhead₁]
    · rcases Finset.mem_insert.mp hx with rfl | hx_s
      · exact List.mem_append.mpr (Or.inr (hlast₂ ▸ List.getLast_mem hne₂))
      · exact List.mem_append.mpr (Or.inl (hmem₁ x hx_s))

private noncomputable def stageNetFinset {M : Type*} [MetricSpace M] {K : Set M}
    (hK : IsContinuum K) (ε : ℝ) (hε : 0 < ε) :
    { s : Finset M // (∀ x ∈ s, x ∈ K) ∧ ∀ z ∈ K, ∃ x ∈ s, dist z x < ε } := by
  classical
  have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x ε := fun z hz ↦
    mem_biUnion hz (Metric.mem_ball_self hε)
  let ex := hK.isCompact.elim_finite_subcover_image (fun x _ ↦ Metric.isOpen_ball) hcov
  let ht_spec := ex.choose_spec
  let t : Finset M := ht_spec.2.1.toFinset
  refine ⟨t, fun x hx ↦ ht_spec.1 (ht_spec.2.1.mem_toFinset.mp hx), fun z hz ↦ ?_⟩
  rcases mem_iUnion₂.mp (ht_spec.2.2 hz) with ⟨x, hx, hzx⟩
  exact ⟨x, ht_spec.2.1.mem_toFinset.mpr hx, Metric.mem_ball.mp hzx⟩

private structure StageBlock {M : Type*} [MetricSpace M] (K : Set M) (m : ℕ) where
  list : List M
  ne_nil : list ≠ []
  mem_K : ∀ x ∈ list, x ∈ K
  step_lt : ∀ ⦃i : ℕ⦄ (hi : i + 1 < list.length),
    dist (list[i]'(by omega)) (list[i + 1]'hi) < 1 / ((m : ℝ) + 1)
  net_hit : ∀ z ∈ K, ∃ x ∈ list, dist z x < 1 / ((m : ℝ) + 1)

private noncomputable def makeStageBlock {M : Type*} [MetricSpace M] {K : Set M}
    (hK : IsContinuum K) (m : ℕ) {a : M} (ha : a ∈ K) :
    { b : StageBlock K m // b.list.head b.ne_nil = a } := by
  have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  let net := stageNetFinset hK (1 / ((m : ℝ) + 1)) hε
  let ex := exists_epsChain_finset_of_isContinuum hK hε ha net.1 net.2.1
  have hhead : ex.choose.head ex.choose_spec.choose = a :=
    ex.choose_spec.choose_spec.1
  have hhit : ∀ x ∈ net.1, x ∈ ex.choose := ex.choose_spec.choose_spec.2.1
  have hmem : ∀ x ∈ ex.choose, x ∈ K := ex.choose_spec.choose_spec.2.2.1
  have hstep : ∀ ⦃i : ℕ⦄ (hi : i + 1 < ex.choose.length),
      dist (ex.choose[i]'(by omega)) (ex.choose[i + 1]'hi) < 1 / ((m : ℝ) + 1) :=
    ex.choose_spec.choose_spec.2.2.2
  refine ⟨⟨ex.choose, ex.choose_spec.choose, hmem, hstep, fun z hz ↦ ?_⟩, hhead⟩
  obtain ⟨x, hxnet, hzx⟩ := net.2.2 z hz
  exact ⟨x, hhit x hxnet, hzx⟩

private noncomputable def buildStage {M : Type*} [MetricSpace M] {K : Set M}
    (hK : IsContinuum K) : ∀ m : ℕ, StageBlock K m
  | 0 => (makeStageBlock hK 0 hK.nonempty.some_mem).1
  | m + 1 =>
    let prev := buildStage hK m
    (makeStageBlock hK (m + 1) (prev.mem_K _ (List.getLast_mem prev.ne_nil))).1

private lemma buildStage_seam {M : Type*} [MetricSpace M] {K : Set M}
    (hK : IsContinuum K) (m : ℕ) :
    (buildStage hK (m + 1)).list.head (buildStage hK (m + 1)).ne_nil =
      (buildStage hK m).list.getLast (buildStage hK m).ne_nil :=
  (makeStageBlock hK (m + 1)
    ((buildStage hK m).mem_K _ (List.getLast_mem (buildStage hK m).ne_nil))).2

private noncomputable def cumLen {M : Type*} [MetricSpace M] {K : Set M}
    (B : ∀ m : ℕ, StageBlock K m) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cumLen B m + (B m).list.length

private lemma le_cumLen {M : Type*} [MetricSpace M] {K : Set M}
    (B : ∀ m : ℕ, StageBlock K m) : ∀ m : ℕ, m ≤ cumLen B m
  | 0 => le_rfl
  | m + 1 => by
    have hpos : 1 ≤ (B m).list.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil (B m).ne_nil)
    have ih := le_cumLen B m
    change m + 1 ≤ cumLen B m + (B m).list.length
    omega

private noncomputable def stepStageIdx {M : Type*} [MetricSpace M] {K : Set M}
    (B : ∀ m : ℕ, StageBlock K m) :
    (Σ m : ℕ, Fin (B m).list.length) → (Σ m : ℕ, Fin (B m).list.length)
  | ⟨m, i⟩ =>
    if h : i.1 + 1 < (B m).list.length then ⟨m, ⟨i.1 + 1, h⟩⟩
    else ⟨m + 1, ⟨0, List.length_pos_of_ne_nil (B (m + 1)).ne_nil⟩⟩

private noncomputable def flattenIdx {M : Type*} [MetricSpace M] {K : Set M}
    (B : ∀ m : ℕ, StageBlock K m) :
    ℕ → Σ m : ℕ, Fin (B m).list.length
  | 0 => ⟨0, ⟨0, List.length_pos_of_ne_nil (B 0).ne_nil⟩⟩
  | n + 1 => stepStageIdx B (flattenIdx B n)

private lemma flattenIdx_cumLen_zero_of_lt {M : Type*} [MetricSpace M] {K : Set M}
    (B : ∀ m : ℕ, StageBlock K m) :
    ∀ (k : ℕ) (hk : k < (B 0).list.length), flattenIdx B k = ⟨0, ⟨k, hk⟩⟩
  | 0, hk => rfl
  | k + 1, hk => by
    have hk0 : k < (B 0).list.length := by omega
    rw [flattenIdx, flattenIdx_cumLen_zero_of_lt B k hk0, stepStageIdx]
    simp [hk]

private lemma flattenIdx_cumLen_add_offset {M : Type*} [MetricSpace M] {K : Set M}
    (B : ∀ m : ℕ, StageBlock K m) (m : ℕ)
    (hbase : flattenIdx B (cumLen B m) =
      ⟨m, ⟨0, List.length_pos_of_ne_nil (B m).ne_nil⟩⟩) :
    ∀ (k : ℕ) (hk : k < (B m).list.length),
      flattenIdx B (cumLen B m + k) = ⟨m, ⟨k, hk⟩⟩
  | 0, hk => by simpa using hbase
  | k + 1, hk => by
    have hk0 : k < (B m).list.length := by omega
    rw [← add_assoc, flattenIdx, flattenIdx_cumLen_add_offset B m hbase k hk0, stepStageIdx]
    simp [hk]

private lemma flattenIdx_cumLen_zero {M : Type*} [MetricSpace M] {K : Set M}
    (B : ∀ m : ℕ, StageBlock K m) :
    ∀ m : ℕ,
      flattenIdx B (cumLen B m) =
        ⟨m, ⟨0, List.length_pos_of_ne_nil (B m).ne_nil⟩⟩
  | 0 => rfl
  | m + 1 => by
    have ih := flattenIdx_cumLen_zero B m
    have hlen : 1 ≤ (B m).list.length :=
      Nat.succ_le_of_lt (List.length_pos_of_ne_nil (B m).ne_nil)
    have hlast_lt : (B m).list.length - 1 < (B m).list.length := by omega
    have hprev := flattenIdx_cumLen_add_offset B m ih ((B m).list.length - 1) hlast_lt
    have heq : cumLen B (m + 1) = (cumLen B m + ((B m).list.length - 1)) + 1 := by
      change cumLen B m + (B m).list.length = (cumLen B m + ((B m).list.length - 1)) + 1
      omega
    rw [heq, flattenIdx, hprev, stepStageIdx]
    have hnot : ¬ ((B m).list.length - 1 + 1 < (B m).list.length) := by omega
    simp [hnot]

private lemma flattenIdx_cumLen {M : Type*} [MetricSpace M] {K : Set M}
    (B : ∀ m : ℕ, StageBlock K m) (m : ℕ) (i : Fin (B m).list.length) :
    flattenIdx B (cumLen B m + i.1) = ⟨m, i⟩ := by
  have h := flattenIdx_cumLen_add_offset B m (flattenIdx_cumLen_zero B m) i.1 i.isLt
  simpa using h

private lemma fst_flattenIdx_mono {M : Type*} [MetricSpace M] {K : Set M}
    (B : ∀ m : ℕ, StageBlock K m) : Monotone (fun n ↦ (flattenIdx B n).1) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [flattenIdx]
  rcases flattenIdx B n with ⟨m, i⟩
  dsimp only [stepStageIdx]
  split_ifs
  · exact le_rfl
  · exact Nat.le_succ m

private noncomputable def stagePt {M : Type*} [MetricSpace M] {K : Set M}
    (B : ∀ m : ℕ, StageBlock K m) (p : Σ m : ℕ, Fin (B m).list.length) : M :=
  (B p.1).list[p.2]

private lemma stagePt_eq {M : Type*} [MetricSpace M] {K : Set M}
    (B : ∀ m : ℕ, StageBlock K m) {p q : Σ m : ℕ, Fin (B m).list.length} (h : p = q) :
    stagePt B p = stagePt B q := by
  subst h
  rfl

private lemma stagePt_step_lt {M : Type*} [MetricSpace M] {K : Set M} (hK : IsContinuum K)
    (p : Σ m : ℕ, Fin (buildStage hK m).list.length) :
    dist (stagePt (buildStage hK) p) (stagePt (buildStage hK) (stepStageIdx (buildStage hK) p)) <
      1 / ((p.1 : ℝ) + 1) := by
  let B := buildStage hK
  rcases p with ⟨m, i⟩
  dsimp only [stepStageIdx]
  split_ifs with hi
  · exact (B m).step_lt hi
  · have hlen : 1 ≤ (B m).list.length :=
      Nat.succ_le_of_lt (List.length_pos_of_ne_nil (B m).ne_nil)
    have hilt : i.1 < (B m).list.length := i.isLt
    have hnot : ¬ (i.1 + 1 < (B m).list.length) := hi
    have hieq : i.1 = (B m).list.length - 1 := by omega
    have hleft : stagePt B ⟨m, i⟩ = (B m).list.getLast (B m).ne_nil := by
      simp [stagePt, hieq, List.getLast_eq_getElem (B m).ne_nil]
    have hright :
        stagePt B ⟨m + 1, ⟨0, List.length_pos_of_ne_nil (B (m + 1)).ne_nil⟩⟩ =
          (B (m + 1)).list.head (B (m + 1)).ne_nil := by
      simp [stagePt, List.head_eq_getElem_zero (B (m + 1)).ne_nil]
    change dist (stagePt B ⟨m, i⟩)
        (stagePt B ⟨m + 1, ⟨0, List.length_pos_of_ne_nil (B (m + 1)).ne_nil⟩⟩) <
      1 / ((m : ℝ) + 1)
    rw [hleft, hright, buildStage_seam hK m, dist_self]
    positivity

/-- In any metric continuum `K`, there exists a sequence `c : ℕ → M` contained in `K` whose
consecutive step distances tend to `0` and every tail of which is dense in `K`. -/
theorem exists_vanishingStep_dense_seq_metric {M : Type*} [MetricSpace M] {K : Set M}
    (hK : IsContinuum K) :
    ∃ c : ℕ → M, (∀ n : ℕ, c n ∈ K) ∧
      Tendsto (fun n : ℕ ↦ dist (c n) (c (n + 1))) atTop (𝓝 0) ∧
        ∀ N : ℕ, K ⊆ closure (c '' Set.Ici N) := by
  let B := buildStage hK
  let c : ℕ → M := fun n ↦ stagePt B (flattenIdx B n)
  have hc_mem : ∀ n : ℕ, c n ∈ K := fun n ↦
    (B (flattenIdx B n).1).mem_K _ (List.getElem_mem _)
  have hc_step : ∀ n : ℕ,
      dist (c n) (c (n + 1)) < 1 / (((flattenIdx B n).1 : ℝ) + 1) :=
    fun n ↦ stagePt_step_lt hK (flattenIdx B n)
  refine ⟨c, hc_mem, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hε
    refine ⟨cumLen B M₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    have hm_ge : M₀ ≤ (flattenIdx B n).1 := by
      have h0 : (flattenIdx B (cumLen B M₀)).1 = M₀ := by
        rw [flattenIdx_cumLen_zero]
      exact h0 ▸ fst_flattenIdx_mono B hn
    have hinv_le : 1 / (((flattenIdx B n).1 : ℝ) + 1) ≤ 1 / ((M₀ : ℝ) + 1) := by
      gcongr
    exact (hc_step n).trans (hinv_le.trans_lt hM₀)
  · intro N z hzK
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hε
    let m : ℕ := max N M₀
    have hM₀_le : M₀ ≤ m := le_max_right N M₀
    have hN_le : N ≤ m := le_max_left N M₀
    have hm_inv : 1 / ((m : ℝ) + 1) < ε := by
      have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((M₀ : ℝ) + 1) := by gcongr
      exact hle.trans_lt hM₀
    obtain ⟨x, hx_mem, hzx⟩ := (B m).net_hit z hzK
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx_mem
    let n : ℕ := cumLen B m + i
    have hn_ge : N ≤ n := hN_le.trans ((le_cumLen B m).trans (Nat.le_add_right _ _))
    have hcn : c n = stagePt B ⟨m, ⟨i, hi⟩⟩ :=
      stagePt_eq B (flattenIdx_cumLen B m ⟨i, hi⟩)
    refine ⟨c n, ⟨n, hn_ge, rfl⟩, ?_⟩
    rw [hcn]
    exact hzx.trans hm_inv

/-- For any continuum `K ⊆ HilbertCube`, there exists a sequence `c : ℕ → HilbertCube` contained in
`K` whose coordinatewise consecutive differences tend to `0` and every tail of which is dense in
`K`. -/
theorem exists_vanishingStep_dense_seq_hilbertCube {K : Set HilbertCube} (hK : IsContinuum K) :
    ∃ c : ℕ → HilbertCube, (∀ n : ℕ, c n ∈ K) ∧
      (∀ i : ℕ, Tendsto (fun n : ℕ ↦ |(c (n + 1) i : ℝ) - (c n i : ℝ)|) atTop (𝓝 0)) ∧
        ∀ N : ℕ, K ⊆ closure (c '' Set.Ici N) := by
  let mCube : MetricSpace HilbertCube := TopologicalSpace.metrizableSpaceMetric HilbertCube
  have htop : mCube.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace HilbertCube) := rfl
  obtain ⟨c, hc_mem, hc_step, hc_dense⟩ :=
    @exists_vanishingStep_dense_seq_metric HilbertCube mCube K (htop ▸ hK)
  refine ⟨c, hc_mem, fun i ↦ ?_, fun N ↦ ?_⟩
  · have hcont : Continuous (fun x : HilbertCube ↦ (x i : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    have huc : @UniformContinuous HilbertCube ℝ mCube.toUniformSpace inferInstance
        (fun x : HilbertCube ↦ (x i : ℝ)) :=
      @CompactSpace.uniformContinuous_of_continuous HilbertCube ℝ mCube.toUniformSpace _
        (htop ▸ (inferInstance : CompactSpace HilbertCube)) _ (htop ▸ hcont)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_map⟩ := (@Metric.uniformContinuous_iff HilbertCube ℝ mCube.toPseudoMetricSpace
      inferInstance (fun x : HilbertCube ↦ (x i : ℝ))).mp huc ε hε
    rw [@Metric.tendsto_atTop] at hc_step
    obtain ⟨N, hN⟩ := hc_step δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hstep := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (@dist_nonneg _ mCube.toPseudoMetricSpace _ _)]
      at hstep
    have hdist := hδ_map hstep
    rw [Real.dist_eq] at hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _), abs_sub_comm]
    exact hdist
  · simpa only [htop] using hc_dense N

end MetricChain

end Papers.arxiv_2212_07077
