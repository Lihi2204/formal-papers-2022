module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Mitrofanov, "Total orders on compact
   metric spaces and covering dimension", arXiv:2206.06099, https://arxiv.org/abs/2206.06099v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CoveringDimension
public import PaperLib.Topology.Dimension.InductiveDimension
public import Papers.arxiv_2206_06099.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Order.RelClasses
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import PaperLib.Topology.Dimension.SeparableCoincidenceExt

/-! # Lower Bound on Snake Number via Covering Dimension (Theorem A)

Formalizes Section 3 and Theorem A of `arXiv:2206.06099v1`: every ordered compact metric space
`(M, T)` with `snakeNumber M T ≤ s` satisfies `HasSmallInductiveDimensionLE M s`,
`HasCoveringDimLE M s`, and `coveringDim M ≤ s`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2206_06099.exists_frontier_order_of_cut_succ`: order induced on `frontier A`
  by a `T`-cut `M = A ⊔ B` with snake number reduced by `1`.
- `Papers.arxiv_2206_06099.exists_frontier_order_of_cut`: general cut-boundary order lemma.
- `Papers.arxiv_2206_06099.exists_fin_tConvex_cover_compl_ball`: finite cover of `M \ B_r(x₀)`
  by `T`-convex sets disjoint from a smaller ball around `x₀`.
- `Papers.arxiv_2206_06099.theoremA_hasSmallInductiveDimensionLE`,
  `Papers.arxiv_2206_06099.theoremA`, `Papers.arxiv_2206_06099.theoremA_coveringDim`:
  `snakeNumber M T ≤ s` implies `ind M ≤ s` and `dim M ≤ s`.
-/

public section

namespace Papers.arxiv_2206_06099

/-! ### 1. Cut-boundary order lemma -/

private lemma frontier_ball_inter_nonempty {M : Type*} [MetricSpace M] {A : Set M}
    (z : frontier A) {r : ℝ} (hr : 0 < r) : (Metric.ball z.1 r ∩ A).Nonempty := by
  obtain ⟨a, ha, hdist⟩ := Metric.mem_closure_iff.mp z.2.1 r hr
  exact ⟨a, Metric.mem_ball.mpr (by rw [dist_comm]; exact hdist), ha⟩

private lemma frontier_ball_inter_compl_nonempty {M : Type*} [MetricSpace M] {A B : Set M}
    (hcov : A ∪ B = Set.univ) (hdisj : Disjoint A B) (z : frontier A) {r : ℝ} (hr : 0 < r) :
    (Metric.ball z.1 r ∩ B).Nonempty := by
  have hAcB : Aᶜ = B := Set.ext fun w ↦
    ⟨fun hw ↦ (hcov ▸ Set.mem_univ w).resolve_left hw,
      fun hw ha ↦ Set.disjoint_left.mp hdisj ha hw⟩
  have hzcl : z.1 ∈ closure B := by
    rw [← hAcB, closure_compl]
    exact z.2.2
  obtain ⟨b, hbB, hdist⟩ := Metric.mem_closure_iff.mp hzcl r hr
  exact ⟨b, Metric.mem_ball.mpr (by rw [dist_comm]; exact hdist), hbB⟩

private def ltCut {M : Type*} [MetricSpace M] (T : LinearOrder M) (A : Set M)
    (x y : frontier A) : Prop :=
  x ≠ y ∧ ∀ ε > 0, ∃ a ∈ Metric.ball x.1 ε ∩ A, ∃ δ > 0,
    ∀ b ∈ Metric.ball y.1 δ ∩ A, T.lt a b

private lemma ltCut_irrefl {M : Type*} [MetricSpace M] (T : LinearOrder M) (A : Set M)
    (x : frontier A) : ¬ ltCut T A x x := fun h ↦ h.1 rfl

private lemma ltCut_total_at_radius {M : Type*} [MetricSpace M] (T : LinearOrder M) {s : ℕ}
    {A : Set M} {x y : frontier A} {ε₁ ε₂ r : ℝ} (hr_pos : 0 < r) (hr₁ : r ≤ ε₁) (hr₂ : r ≤ ε₂)
    (hr_dist : r ≤ dist x.1 y.1 / 2)
    (hno₁ : ¬ ContainsSnake T (Metric.ball x.1 ε₁) (Metric.ball y.1 ε₁) (s + 2))
    (hno₂ : ¬ ContainsSnake T (Metric.ball y.1 ε₂) (Metric.ball x.1 ε₂) (s + 2)) :
    (∃ a ∈ Metric.ball x.1 r ∩ A, ∀ b ∈ Metric.ball y.1 r ∩ A, T.lt a b) ∨
      (∃ b ∈ Metric.ball y.1 r ∩ A, ∀ a ∈ Metric.ball x.1 r ∩ A, T.lt b a) := by
  classical
  let _ := T
  let Xr : Set M := Metric.ball x.1 r ∩ A
  let Yr : Set M := Metric.ball y.1 r ∩ A
  have hXne : Xr.Nonempty := frontier_ball_inter_nonempty x hr_pos
  have hYne : Yr.Nonempty := frontier_ball_inter_nonempty y hr_pos
  have hdisj : Disjoint Xr Yr := by
    refine Set.disjoint_left.mpr fun w hwx hwy ↦ ?_
    have hdx : dist w x.1 < r := Metric.mem_ball.mp hwx.1
    have hdy : dist w y.1 < r := Metric.mem_ball.mp hwy.1
    have htri : dist x.1 y.1 ≤ dist x.1 w + dist w y.1 := dist_triangle x.1 w y.1
    rw [dist_comm x.1 w] at htri
    linarith
  have hnoX : ¬ ContainsSnake T Xr Yr (s + 2) := fun h ↦
    hno₁ (h.subset (Set.inter_subset_left.trans (Metric.ball_subset_ball hr₁))
      (Set.inter_subset_left.trans (Metric.ball_subset_ball hr₁)))
  have hnoY : ¬ ContainsSnake T Yr Xr (s + 2) := fun h ↦
    hno₂ (h.subset (Set.inter_subset_left.trans (Metric.ball_subset_ball hr₂))
      (Set.inter_subset_left.trans (Metric.ball_subset_ball hr₂)))
  let S : Finset ℕ := (Finset.range (s + 2)).filter fun m ↦
    ContainsSnake T Xr Yr m ∨ ContainsSnake T Yr Xr m
  have h0S : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl ?_⟩
    exact (containsSnake_zero_iff T Xr Yr).mpr hXne
  let m := S.max' ⟨0, h0S⟩
  have hmS : m ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hm_lt : m < s + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hmS).1
  have hm_snake : ContainsSnake T Xr Yr m ∨ ContainsSnake T Yr Xr m :=
    (Finset.mem_filter.mp hmS).2
  rcases hm_snake with hXm | hYm
  · refine Or.inl ?_
    rcases (containsSnake_iff T Xr Yr m).mp hXm with ⟨a, ha_lt, ha_mem⟩
    have ha0 : a 0 ∈ Xr := by simpa using ha_mem 0
    refine ⟨a 0, ha0, fun b hb ↦ ?_⟩
    by_contra hnot
    have hba_le : T.le b (a 0) := not_lt.mp hnot
    have hne : b ≠ a 0 := fun heq ↦ Set.disjoint_left.mp hdisj ha0 (heq ▸ hb)
    have hba : T.lt b (a 0) := lt_of_le_of_ne hba_le hne
    have hsucc : ContainsSnake T Yr Xr (m + 1) :=
      containsSnake_cons_swap_of_fn T hb a ha_lt ha_mem hba
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm_lt) with hm_lt' | hm_eq
    · have hm1S : m + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr hsucc⟩
      have hle : m + 1 ≤ m := Finset.le_max' S (m + 1) hm1S
      omega
    · rw [hm_eq] at hsucc
      exact hnoY hsucc
  · refine Or.inr ?_
    rcases (containsSnake_iff T Yr Xr m).mp hYm with ⟨a, ha_lt, ha_mem⟩
    have ha0 : a 0 ∈ Yr := by simpa using ha_mem 0
    refine ⟨a 0, ha0, fun b hb ↦ ?_⟩
    by_contra hnot
    have hba_le : T.le b (a 0) := not_lt.mp hnot
    have hne : b ≠ a 0 := fun heq ↦ Set.disjoint_left.mp hdisj hb (heq ▸ ha0)
    have hba : T.lt b (a 0) := lt_of_le_of_ne hba_le hne
    have hsucc : ContainsSnake T Xr Yr (m + 1) :=
      containsSnake_cons_swap_of_fn T hb a ha_lt ha_mem hba
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm_lt) with hm_lt' | hm_eq
    · have hm1S : m + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl hsucc⟩
      have hle : m + 1 ≤ m := Finset.le_max' S (m + 1) hm1S
      omega
    · rw [hm_eq] at hsucc
      exact hnoX hsucc

private lemma ltCut_total {M : Type*} [MetricSpace M] (T : LinearOrder M) {s : ℕ}
    (hs : snakeNumber M T ≤ ((s + 1 : ℕ) : ℕ∞)) {A : Set M} {x y : frontier A}
    (hxy : x ≠ y) : ltCut T A x y ∨ ltCut T A y x := by
  have hx1y1 : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  have hdist_pos : 0 < dist x.1 y.1 := dist_pos.mpr hx1y1
  obtain ⟨ε₁, hε₁, hno₁⟩ := snakeNumber_le_natCast_iff.mp hs hx1y1
  obtain ⟨ε₂, hε₂, hno₂⟩ := snakeNumber_le_natCast_iff.mp hs hx1y1.symm
  let ε₀ : ℝ := min (min ε₁ ε₂) (dist x.1 y.1 / 2)
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε₁ hε₂) (half_pos hdist_pos)
  let r : ℕ → ℝ := fun k ↦ min ε₀ (1 / ((k : ℝ) + 1))
  let P : ℕ → Prop := fun k ↦
    ∃ a ∈ Metric.ball x.1 (r k) ∩ A, ∀ b ∈ Metric.ball y.1 (r k) ∩ A, T.lt a b
  let Q : ℕ → Prop := fun k ↦
    ∃ b ∈ Metric.ball y.1 (r k) ∩ A, ∀ a ∈ Metric.ball x.1 (r k) ∩ A, T.lt b a
  have hPQ : ∀ k : ℕ, P k ∨ Q k := fun k ↦ by
    have hr_pos : 0 < r k := lt_min hε₀ (by positivity)
    have hr_le : r k ≤ ε₀ := min_le_left _ _
    exact ltCut_total_at_radius T hr_pos
      (hr_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hr_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hr_le.trans (min_le_right _ _)) hno₁ hno₂
  by_cases hP : ∀ N : ℕ, ∃ k ≥ N, P k
  · refine Or.inl ⟨hxy, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hkN, a, ha, hlt⟩ := hP N
    have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      gcongr
    have hr_lt : r k < ε := lt_of_le_of_lt ((min_le_right _ _).trans hk_le) hN
    have hr_pos : 0 < r k := lt_min hε₀ (by positivity)
    exact ⟨a, ⟨Metric.ball_subset_ball hr_lt.le ha.1, ha.2⟩, r k, hr_pos, hlt⟩
  · refine Or.inr ⟨hxy.symm, fun ε hε ↦ ?_⟩
    push Not at hP
    rcases hP with ⟨N₀, hN₀⟩
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hε
    let k := max N₀ N₁
    have hkQ : Q k := (hPQ k).resolve_left (hN₀ k (le_max_left _ _))
    rcases hkQ with ⟨b, hb, hlt⟩
    have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) := by
      gcongr
      exact_mod_cast le_max_right N₀ N₁
    have hr_lt : r k < ε := lt_of_le_of_lt ((min_le_right _ _).trans hk_le) hN₁
    have hr_pos : 0 < r k := lt_min hε₀ (by positivity)
    exact ⟨b, ⟨Metric.ball_subset_ball hr_lt.le hb.1, hb.2⟩, r k, hr_pos, hlt⟩

private lemma no_ltCut_cycle {M : Type*} [MetricSpace M] (T : LinearOrder M) {s : ℕ}
    (hs : snakeNumber M T ≤ ((s + 1 : ℕ) : ℕ∞)) {A : Set M} {m : ℕ} (hm : 2 ≤ m)
    (z : Fin m → frontier A) (hz01 : z ⟨0, by omega⟩ ≠ z ⟨1, by omega⟩)
    (hcycle : ∀ i : Fin m, ltCut T A (z i) (z ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    False := by
  let _ := T
  have hmpos : 0 < m := by omega
  let z0 := z ⟨0, hmpos⟩
  let z1 := z ⟨1, by omega⟩
  have hz10 : z0.1 ≠ z1.1 := fun h ↦ hz01 (Subtype.ext h)
  obtain ⟨ε, hε, hno⟩ := snakeNumber_le_natCast_iff.mp hs hz10
  let P : ℕ → M × ℝ → Prop := fun k p ↦
    0 < p.2 ∧ p.2 ≤ ε ∧ p.1 ∈ Metric.ball (z ⟨k % m, Nat.mod_lt k hmpos⟩).1 ε ∩ A ∧
      ∀ w ∈ Metric.ball (z ⟨(k + 1) % m, Nat.mod_lt (k + 1) hmpos⟩).1 p.2 ∩ A, T.lt p.1 w
  have hbase : ∃ p : M × ℝ, P 0 p := by
    obtain ⟨y₀, hy₀, δ₀, hδ₀, hlt₀⟩ := (hcycle ⟨0, hmpos⟩).2 ε hε
    refine ⟨(y₀, min δ₀ ε), lt_min hδ₀ hε, min_le_right _ _, ?_, ?_⟩
    · simpa [Nat.zero_mod] using hy₀
    · intro w hw
      have hw' : w ∈ Metric.ball (z ⟨(0 + 1) % m, Nat.mod_lt 1 hmpos⟩).1 δ₀ ∩ A :=
        ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
      exact hlt₀ w hw'
  have hstep : ∀ (k : ℕ) (p : M × ℝ), P k p → ∃ p' : M × ℝ, P (k + 1) p' ∧ T.lt p.1 p'.1 := by
    rintro k ⟨y, δ⟩ ⟨hδ_pos, hδ_le, _, hlt_next⟩
    let idx : Fin m := ⟨(k + 1) % m, Nat.mod_lt (k + 1) hmpos⟩
    obtain ⟨y', hy', δ', hδ', hlt'⟩ := (hcycle idx).2 δ hδ_pos
    have hidx_eq : ((idx.1 + 1) % m) = (k + 2) % m := by
      dsimp [idx]
      rw [Nat.mod_add_mod]
    have hidx_fin :
        (⟨(idx.1 + 1) % m, Nat.mod_lt _ hmpos⟩ : Fin m) =
          ⟨(k + 1 + 1) % m, Nat.mod_lt (k + 1 + 1) hmpos⟩ := by
      ext
      simpa [Nat.add_assoc] using hidx_eq
    refine ⟨(y', min δ' ε), ⟨lt_min hδ' hε, min_le_right _ _, ?_, ?_⟩, hlt_next y' hy'⟩
    · exact ⟨Metric.ball_subset_ball hδ_le hy'.1, hy'.2⟩
    · intro w hw
      have hw' : w ∈ Metric.ball (z ⟨(idx.1 + 1) % m, Nat.mod_lt _ hmpos⟩).1 δ' ∩ A := by
        rw [hidx_fin]
        exact ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
      exact hlt' w hw'
  let next (k : ℕ) (pk : {p : M × ℝ // P k p}) :
      {p' : M × ℝ // P (k + 1) p' ∧ T.lt pk.1.1 p'.1} :=
    Classical.indefiniteDescription _ (hstep k pk.1 pk.2)
  let seq : ∀ k : ℕ, {p : M × ℝ // P k p} :=
    Nat.rec (Classical.indefiniteDescription _ hbase)
      fun k pk ↦ ⟨(next k pk).1, (next k pk).2.1⟩
  have hseq_succ : ∀ k : ℕ, T.lt (seq k).1.1 (seq (k + 1)).1.1 := fun k ↦
    (next k (seq k)).2.2
  have hseq_lt : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → T.lt (seq k₁).1.1 (seq k₂).1.1 := by
    intro k₁ k₂ hlt
    induction hlt with
    | refl => exact hseq_succ k₁
    | @step k₂ _ ih => exact lt_trans ih (hseq_succ k₂)
  let idxFn : ℕ → ℕ := fun i ↦ (i / 2) * m + i % 2
  have hidx_mono : ∀ {i j : ℕ}, i < j → idxFn i < idxFn j := by
    intro i j hij
    by_cases hdiv : i / 2 < j / 2
    · have h1 : idxFn i < (i / 2 + 1) * m := by
        dsimp [idxFn]
        have him : i % 2 < 2 := Nat.mod_lt i (by omega)
        nlinarith
      have h2 : (i / 2 + 1) * m ≤ (j / 2) * m := Nat.mul_le_mul_right m hdiv
      have h3 : (j / 2) * m ≤ idxFn j := Nat.le_add_right _ _
      exact lt_of_lt_of_le h1 (h2.trans h3)
    · have hdiv_eq : i / 2 = j / 2 := by omega
      have hmod : i % 2 < j % 2 := by omega
      dsimp [idxFn]
      rw [hdiv_eq]
      exact Nat.add_lt_add_left hmod _
  refine hno ((containsSnake_iff T (Metric.ball z0.1 ε) (Metric.ball z1.1 ε) (s + 2)).mpr ?_)
  refine ⟨fun i ↦ (seq (idxFn i.1)).1.1, fun i j hij ↦ hseq_lt (hidx_mono hij), fun i ↦ ?_⟩
  have hmem := (seq (idxFn i.1)).2.2.2.1.1
  have hmod_m : idxFn i.1 % m = i.1 % 2 := by
    dsimp [idxFn]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt i.1 (by omega)) hm)
  split_ifs with hev
  · have hi0 : i.1 % 2 = 0 := Nat.even_iff.mp hev
    have hfin : (⟨idxFn i.1 % m, Nat.mod_lt _ hmpos⟩ : Fin m) = ⟨0, hmpos⟩ := by
      ext; exact hmod_m.trans hi0
    simpa [z0, hfin] using hmem
  · have hi1 : i.1 % 2 = 1 := Nat.not_even_iff.mp hev
    have hfin : (⟨idxFn i.1 % m, Nat.mod_lt _ hmpos⟩ : Fin m) = ⟨1, by omega⟩ := by
      ext; exact hmod_m.trans hi1
    simpa [z1, hfin] using hmem

private lemma exists_lt_chain_of_ltCut {M : Type*} [MetricSpace M] (T : LinearOrder M)
    {A : Set M} {n : ℕ} (t : Fin (n + 1) → frontier A)
    (ht : ∀ i : Fin n, ltCut T A (t i.castSucc) (t i.succ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Fin (n + 1) → M,
      (∀ i j : Fin (n + 1), i < j → T.lt (r i) (r j)) ∧
      (∀ i : Fin (n + 1), r i ∈ Metric.ball (t i).1 ε ∩ A) := by
  let _ := T
  induction n generalizing ε with
  | zero =>
    obtain ⟨r₀, hr₀⟩ := frontier_ball_inter_nonempty (t 0) hε
    refine ⟨fun _ ↦ r₀, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · exfalso; omega
    · have hi : i = 0 := Fin.ext (by omega)
      simpa [hi] using hr₀
  | succ n ih =>
    obtain ⟨r₀, hr₀, δ, hδ_pos, hlt_δ⟩ := (ht 0).2 ε hε
    let δ' : ℝ := min δ ε
    have hδ' : 0 < δ' := lt_min hδ_pos hε
    let t' : Fin (n + 1) → frontier A := fun i ↦ t i.succ
    have ht' : ∀ i : Fin n, ltCut T A (t' i.castSucc) (t' i.succ) := fun i ↦ ht i.succ
    obtain ⟨r', hr'_lt, hr'_mem⟩ := ih t' ht' hδ'
    refine ⟨Fin.cons r₀ r', ?_, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact False.elim (lt_irrefl _ hij)
        | succ j' =>
          have hr'0_mem : r' 0 ∈ Metric.ball (t 1).1 δ ∩ A := by
            have hm := hr'_mem 0
            exact ⟨Metric.ball_subset_ball (min_le_left _ _) hm.1, hm.2⟩
          have hr₀_lt0 : T.lt r₀ (r' 0) := hlt_δ (r' 0) hr'0_mem
          rcases Nat.eq_zero_or_pos j'.1 with hj0 | hjpos
          · have hj'0 : j' = 0 := Fin.ext hj0
            simpa [hj'0] using hr₀_lt0
          · exact lt_trans hr₀_lt0 (hr'_lt 0 j' hjpos)
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact False.elim (Fin.not_lt_zero _ hij)
        | succ j' =>
          simpa using hr'_lt i' j' (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hr₀
      | succ i' =>
        have hm := hr'_mem i'
        exact ⟨Metric.ball_subset_ball (min_le_right _ _) hm.1, hm.2⟩

/-- If a cut `M = A ⊔ B` separates `A <_T B` in an ordered metric space `(M, T)` with
`snakeNumber M T ≤ s + 1`, then `frontier A` admits a total order `T'` with
`snakeNumber (frontier A) T' ≤ s`. -/
theorem exists_frontier_order_of_cut_succ {M : Type*} [MetricSpace M]
    (T : LinearOrder M) {s : ℕ} (hs : snakeNumber M T ≤ ((s + 1 : ℕ) : ℕ∞))
    {A B : Set M} (hcov : A ∪ B = Set.univ) (hdisj : Disjoint A B)
    (hcut : ∀ x₁ ∈ A, ∀ x₂ ∈ B, T.lt x₁ x₂) :
    ∃ T' : LinearOrder (frontier A), snakeNumber (frontier A) T' ≤ (s : ℕ∞) := by
  let _ := T
  have hasymm : ∀ ⦃x y : frontier A⦄, ltCut T A x y → ¬ ltCut T A y x := by
    intro x y hxy hyx
    let z : Fin 2 → frontier A := ![x, y]
    refine no_ltCut_cycle T hs (le_refl 2) z (by simpa [z] using hxy.1) fun i ↦ ?_
    fin_cases i
    · simpa [z] using hxy
    · simpa [z] using hyx
  have htrans : ∀ ⦃x y w : frontier A⦄, ltCut T A x y → ltCut T A y w → ltCut T A x w := by
    intro x y w hxy hyw
    have hxw_ne : x ≠ w := by
      rintro rfl
      exact hasymm hxy hyw
    rcases ltCut_total T hs hxw_ne with hxw | hwx
    · exact hxw
    · exfalso
      let z : Fin 3 → frontier A := ![x, y, w]
      refine no_ltCut_cycle T hs (by omega) z (by simpa [z] using hxy.1) fun i ↦ ?_
      fin_cases i
      · simpa [z] using hxy
      · simpa [z] using hyw
      · simpa [z] using hwx
  have htrich : ∀ x y : frontier A, ltCut T A x y ∨ x = y ∨ ltCut T A y x := by
    intro x y
    rcases eq_or_ne x y with rfl | hne
    · exact Or.inr (Or.inl rfl)
    · rcases ltCut_total T hs hne with hxy | hyx
      · exact Or.inl hxy
      · exact Or.inr (Or.inr hyx)
  let hSTO : IsStrictTotalOrder (frontier A) (ltCut T A) :=
    { irrefl := ltCut_irrefl T A
      trans := htrans
      trichotomous := fun x y hxy hyx ↦ ((htrich x y).resolve_left hxy).resolve_right hyx }
  let T' : LinearOrder (frontier A) :=
    @linearOrderOfSTO (frontier A) (ltCut T A) hSTO (Classical.decRel (ltCut T A))
  refine ⟨T', ?_⟩
  by_contra hnot
  rw [snakeNumber_le_natCast_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨x, y, hxy, hsn⟩
  have hx1y1 : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  obtain ⟨η, hη_pos, hno_η⟩ := snakeNumber_le_natCast_iff.mp hs hx1y1
  let ε : ℝ := η / 2
  have hε_pos : 0 < ε := half_pos hη_pos
  obtain ⟨t, ht_lt, ht_mem⟩ :=
    (containsSnake_iff T' (Metric.ball x ε) (Metric.ball y ε) (s + 1)).mp (hsn ε hε_pos)
  have ht_cut : ∀ i : Fin (s + 1), ltCut T A (t i.castSucc) (t i.succ) := fun i ↦
    ht_lt Fin.castSucc_lt_succ
  obtain ⟨r, hr_lt, hr_mem⟩ := exists_lt_chain_of_ltCut T t ht_cut hε_pos
  let zTarget : frontier A := if Even (s + 2) then x else y
  obtain ⟨b, hb_ball, hb_B⟩ := frontier_ball_inter_compl_nonempty hcov hdisj zTarget hη_pos
  have hb_mem :
      if Even (s + 2) then b ∈ Metric.ball x.1 η else b ∈ Metric.ball y.1 η := by
    split_ifs with hev <;> simpa [zTarget, hev] using hb_ball
  have hr_last_B : T.lt (r ⟨s + 1, Nat.lt_succ_self (s + 1)⟩) b :=
    hcut _ (hr_mem ⟨s + 1, Nat.lt_succ_self (s + 1)⟩).2 _ hb_B
  have hr_snoc :
      ContainsSnake T (Metric.ball x.1 η) (Metric.ball y.1 η) (s + 2) := by
    refine containsSnake_snoc_of_fn T (s := s + 1) hb_mem r hr_lt (fun i ↦ ?_) hr_last_B
    have hti := ht_mem i
    have hri_dist : dist (r i) (t i).1 < ε := Metric.mem_ball.mp (hr_mem i).1
    dsimp only [ε] at hri_dist
    split_ifs with hev
    · have htix : dist (t i).1 x.1 < η / 2 := by
        simpa [ε, hev, Subtype.dist_eq] using hti
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle (r i) (t i).1 x.1) (by linarith))
    · have htiy : dist (t i).1 y.1 < η / 2 := by
        simpa [ε, hev, Subtype.dist_eq] using hti
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle (r i) (t i).1 y.1) (by linarith))
  exact hno_η hr_snoc

/-- Cut-boundary order lemma: if `M = A ⊔ B` with `A <_T B` and `snakeNumber M T ≤ n`, then
`frontier A` admits a total order `T'` with `snakeNumber (frontier A) T' ≤ n - 1`. -/
theorem exists_frontier_order_of_cut {M : Type*} [MetricSpace M]
    (T : LinearOrder M) {n : ℕ} (hn : snakeNumber M T ≤ (n : ℕ∞))
    {A B : Set M} (hcov : A ∪ B = Set.univ) (hdisj : Disjoint A B)
    (hcut : ∀ x₁ ∈ A, ∀ x₂ ∈ B, T.lt x₁ x₂) :
    ∃ T' : LinearOrder (frontier A), snakeNumber (frontier A) T' ≤ ((n - 1 : ℕ) : ℕ∞) := by
  cases n with
  | zero =>
    have hsub : Subsingleton M := snakeNumber_le_zero_iff_subsingleton.mp (by simpa using hn)
    have hsub_fr : Subsingleton (frontier A) := inferInstance
    let hSTO : IsStrictTotalOrder (frontier A) (fun _ _ ↦ False) :=
      { irrefl := fun _ h ↦ h
        trans := fun _ _ _ h _ ↦ h
        trichotomous := fun x y _ _ ↦ Subsingleton.elim x y }
    let T' : LinearOrder (frontier A) :=
      @linearOrderOfSTO (frontier A) (fun _ _ ↦ False) hSTO (fun _ _ ↦ instDecidableFalse)
    refine ⟨T', ?_⟩
    simpa using (snakeNumber_le_zero_iff_subsingleton (M := frontier A) (T := T')).mpr hsub_fr
  | succ s =>
    simpa using exists_frontier_order_of_cut_succ T hn hcov hdisj hcut

/-! ### 2. Finite `T`-convex cover of the complement of a ball -/

private lemma equiv_refl_of_compl_ball {M : Type*} [MetricSpace M] (T : LinearOrder M)
    {x₀ : M} {r ε : ℝ} (hε : ε ≤ r) {N : Set M} (hN_sub : ∀ a ∈ N, a ∉ Metric.ball x₀ r)
    (a : N) : Disjoint (tConvexHull T {a.1, a.1}) (Metric.ball x₀ ε) := by
  let _ := T
  refine Set.disjoint_left.mpr fun w hw hwb ↦ ?_
  rw [tConvexHull_pair_iff] at hw
  have hwa : w = a.1 := by
    rcases hw with ⟨haw, hwa⟩ | ⟨haw, hwa⟩ <;> exact le_antisymm hwa haw
  exact hN_sub a.1 a.2 (Metric.ball_subset_ball hε (hwa ▸ hwb))

private lemma equiv_trans_of_tConvexHull {M : Type*} (T : LinearOrder M) (U : Set M)
    {a b c : M} (hab : Disjoint (tConvexHull T {a, b}) U)
    (hbc : Disjoint (tConvexHull T {b, c}) U) :
    Disjoint (tConvexHull T {a, c}) U := by
  let _ := T
  refine Set.disjoint_left.mpr fun w hw hwU ↦ ?_
  rw [tConvexHull_pair_iff] at hw
  rcases hw with ⟨haw, hwc⟩ | ⟨hcw, hwa⟩
  · rcases le_total b w with hbw | hwb
    · exact Set.disjoint_left.mp hbc ((tConvexHull_pair_iff T).mpr (Or.inl ⟨hbw, hwc⟩)) hwU
    · exact Set.disjoint_left.mp hab ((tConvexHull_pair_iff T).mpr (Or.inl ⟨haw, hwb⟩)) hwU
  · rcases le_total b w with hbw | hwb
    · exact Set.disjoint_left.mp hab ((tConvexHull_pair_iff T).mpr (Or.inr ⟨hbw, hwa⟩)) hwU
    · exact Set.disjoint_left.mp hbc ((tConvexHull_pair_iff T).mpr (Or.inr ⟨hcw, hwb⟩)) hwU

private lemma snake_of_distinct_classes_in_ball {M : Type*} [MetricSpace M] (T : LinearOrder M)
    {x₀ : M} {r ε : ℝ} (hε : ε ≤ r) {N : Set M} (hN_sub : ∀ a ∈ N, a ∉ Metric.ball x₀ r)
    (S : Setoid N) (hS_iff : ∀ a b : N, S.r a b ↔ Disjoint (tConvexHull T {a.1, b.1})
      (Metric.ball x₀ ε))
    {s : ℕ} (hs_pos : 1 ≤ s) {y : N}
    (hno : ¬ ContainsSnake T (Metric.ball y.1 ε) (Metric.ball x₀ ε) s)
    (a : Fin (s + 1) → N) (ha_inj : Function.Injective fun i ↦ Quotient.mk S (a i))
    (ha_ball : ∀ i : Fin (s + 1), (a i).1 ∈ Metric.ball y.1 ε) : False := by
  let _ := T
  have ha_val_inj : Function.Injective fun i : Fin (s + 1) ↦ (a i).1 := fun i j hij ↦
    ha_inj (congrArg (Quotient.mk S) (Subtype.ext hij))
  let C : Finset M := Finset.univ.image fun i : Fin (s + 1) ↦ (a i).1
  have hC_card : C.card = s + 1 := by
    rw [Finset.card_image_of_injective _ ha_val_inj, Finset.card_fin]
  let cEmb : Fin (s + 1) ↪o M := C.orderEmbOfFin hC_card
  have hc_mem : ∀ j : Fin (s + 1), ∃ i : Fin (s + 1), cEmb j = (a i).1 := by
    intro j
    have hjC : cEmb j ∈ C := Finset.orderEmbOfFin_mem C hC_card j
    rcases Finset.mem_image.mp hjC with ⟨i, -, hi⟩
    exact ⟨i, hi.symm⟩
  choose idx hidx using hc_mem
  have hc_ball : ∀ j : Fin (s + 1), cEmb j ∈ Metric.ball y.1 ε := fun j ↦ by
    rw [hidx j]
    exact ha_ball (idx j)
  have hc_N : ∀ j : Fin (s + 1), cEmb j ∈ N := fun j ↦ by
    rw [hidx j]
    exact (a (idx j)).2
  have hc_not_rel : ∀ j : Fin s, ¬ S.r ⟨cEmb j.castSucc, hc_N j.castSucc⟩
      ⟨cEmb j.succ, hc_N j.succ⟩ := by
    intro j hrel
    have hj_ne : j.castSucc ≠ j.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
    have hc_ne : cEmb j.castSucc ≠ cEmb j.succ := cEmb.injective.ne hj_ne
    have hidx_ne : idx j.castSucc ≠ idx j.succ := fun heq ↦
      hc_ne ((hidx j.castSucc).trans (by rw [heq]; exact (hidx j.succ).symm))
    have ha_eq : a (idx j.castSucc) = ⟨cEmb j.castSucc, hc_N j.castSucc⟩ :=
      Subtype.ext (hidx j.castSucc).symm
    have ha_eq' : a (idx j.succ) = ⟨cEmb j.succ, hc_N j.succ⟩ :=
      Subtype.ext (hidx j.succ).symm
    apply hidx_ne
    apply ha_inj
    exact Quotient.sound (ha_eq ▸ ha_eq' ▸ hrel)
  have hb_ex : ∀ j : Fin s, ∃ b ∈ Metric.ball x₀ ε,
      T.lt (cEmb j.castSucc) b ∧ T.lt b (cEmb j.succ) := by
    intro j
    have hndisj :
        ¬ Disjoint (tConvexHull T {cEmb j.castSucc, cEmb j.succ}) (Metric.ball x₀ ε) :=
      fun hd ↦ hc_not_rel j ((hS_iff _ _).mpr hd)
    obtain ⟨b, hb_hull, hb_ball⟩ := Set.not_disjoint_iff.mp hndisj
    have hcc_lt : T.lt (cEmb j.castSucc) (cEmb j.succ) :=
      cEmb.strictMono Fin.castSucc_lt_succ
    have hb_ne1 : b ≠ cEmb j.castSucc := fun heq ↦
      hN_sub (cEmb j.castSucc) (hc_N j.castSucc) (Metric.ball_subset_ball hε (heq ▸ hb_ball))
    have hb_ne2 : b ≠ cEmb j.succ := fun heq ↦
      hN_sub (cEmb j.succ) (hc_N j.succ) (Metric.ball_subset_ball hε (heq ▸ hb_ball))
    rw [tConvexHull_pair_iff] at hb_hull
    rcases hb_hull with ⟨hle1, hle2⟩ | ⟨hle1, hle2⟩
    · exact ⟨b, hb_ball, lt_of_le_of_ne hle1 hb_ne1.symm, lt_of_le_of_ne hle2 hb_ne2⟩
    · exact False.elim (not_lt_of_ge (hle1.trans hle2) hcc_lt)
  choose b hb_ball hb_lt1 hb_lt2 using hb_ex
  let p : Fin (2 * s + 1) → M := fun k ↦
    if h : Even k.1 then cEmb ⟨k.1 / 2, by omega⟩
    else b ⟨k.1 / 2, by have := Nat.not_even_iff.mp h; omega⟩
  have hp_even : ∀ (k : ℕ) (hk : k < 2 * s + 1) (hev : Even k),
      p ⟨k, hk⟩ = cEmb ⟨k / 2, by omega⟩ := fun k hk hev ↦ by dsimp [p]; split_ifs; rfl
  have hp_odd : ∀ (k : ℕ) (hk : k < 2 * s + 1) (hodd : ¬ Even k),
      p ⟨k, hk⟩ = b ⟨k / 2, by have := Nat.not_even_iff.mp hodd; omega⟩ :=
    fun k hk hodd ↦ by dsimp [p]; split_ifs; rfl
  have hp_succ : ∀ k : ℕ, (hk : k + 1 < 2 * s + 1) →
      T.lt (p ⟨k, by omega⟩) (p ⟨k + 1, hk⟩) := by
    intro k hk
    by_cases hev : Even k
    · have hk2 : k % 2 = 0 := Nat.even_iff.mp hev
      have hodd : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      have hlt : k / 2 < s := by omega
      rw [hp_even k (by omega) hev, hp_odd (k + 1) hk hodd]
      have hfin1 : (⟨k / 2, by omega⟩ : Fin (s + 1)) = (⟨k / 2, hlt⟩ : Fin s).castSucc := rfl
      have hfin2 : (⟨(k + 1) / 2, by have := Nat.not_even_iff.mp hodd; omega⟩ : Fin s) =
          ⟨k / 2, hlt⟩ := Fin.ext hdiv
      rw [hfin1, hfin2]
      exact hb_lt1 ⟨k / 2, hlt⟩
    · have hk2 : k % 2 = 1 := Nat.not_even_iff.mp hev
      have hev1 : Even (k + 1) := (Nat.even_add_one).mpr hev
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      have hlt : k / 2 < s := by omega
      rw [hp_odd k (by omega) hev, hp_even (k + 1) hk hev1]
      have hfin1 : (⟨k / 2, by have := Nat.not_even_iff.mp hev; omega⟩ : Fin s) =
          ⟨k / 2, hlt⟩ := rfl
      have hfin2 : (⟨(k + 1) / 2, by omega⟩ : Fin (s + 1)) =
          (⟨k / 2, hlt⟩ : Fin s).succ := by ext; exact hdiv
      rw [hfin1, hfin2]
      exact hb_lt2 ⟨k / 2, hlt⟩
  have hp_lt : ∀ ⦃i j : Fin (2 * s + 1)⦄, i < j → T.lt (p i) (p j) := by
    intro i j hij
    have hnat : ∀ k₂ k₁ : ℕ, (hk : k₁ < k₂) → (hk₂ : k₂ < 2 * s + 1) →
        T.lt (p ⟨k₁, lt_trans hk hk₂⟩) (p ⟨k₂, hk₂⟩) := by
      intro k₂
      induction k₂ with
      | zero => intro k₁ hk; omega
      | succ k₂ ih =>
        intro k₁ hk hk₂
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact lt_trans (ih k₁ hlt (Nat.lt_of_succ_lt hk₂)) (hp_succ k₂ hk₂)
        · exact hp_succ k₁ hk₂
    exact hnat j.1 i.1 hij j.2
  have hsnake2s : ContainsSnake T (Metric.ball y.1 ε) (Metric.ball x₀ ε) (2 * s) := by
    refine (containsSnake_iff T (Metric.ball y.1 ε) (Metric.ball x₀ ε) (2 * s)).mpr
      ⟨p, hp_lt, fun k ↦ ?_⟩
    dsimp [p]
    split_ifs with hev
    · exact hc_ball _
    · exact hb_ball _
  exact hno (hsnake2s.mono (by omega : s ≤ 2 * s))

/-- In an ordered compact metric space `(M, T)` with `snakeNumber M T < ⊤`, the complement
`M \ B_r(x₀)` (`r > 0`) can be covered by finitely many `T`-convex subsets that are all disjoint
from `B_ε(x₀)` for some `ε > 0`. -/
theorem exists_fin_tConvex_cover_compl_ball {M : Type*} [MetricSpace M] [CompactSpace M]
    (T : LinearOrder M) (hfin : snakeNumber M T < ⊤) (x₀ : M) {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (X : Fin m → Set M) (ε : ℝ),
      0 < ε ∧ (∀ i, IsTConvex T (X i)) ∧
      Set.univ \ Metric.ball x₀ r ⊆ ⋃ i, X i ∧
      ∀ i, Disjoint (X i) (Metric.ball x₀ ε) := by
  let _ := T
  obtain ⟨s₀, hs₀⟩ := snakeNumber_lt_top_iff.mp hfin
  let s : ℕ := s₀ + 1
  have hs_pos : 1 ≤ s := by omega
  let N : Set M := Set.univ \ Metric.ball x₀ r
  have hN_sub : ∀ a ∈ N, a ∉ Metric.ball x₀ r := fun _ ha ↦ ha.2
  have hN_compl : N = (Metric.ball x₀ r)ᶜ := by rw [Set.compl_eq_univ_sdiff]
  have hN_cpt : IsCompact N := by
    rw [hN_compl]
    exact Metric.isOpen_ball.isClosed_compl.isCompact
  rcases N.eq_empty_or_nonempty with hN_emp | hN_ne
  · refine ⟨0, Fin.elim0, r, hr, fun i ↦ i.elim0, ?_, fun i ↦ i.elim0⟩
    change N ⊆ ⋃ i : Fin 0, Fin.elim0 i
    rw [hN_emp]
    exact Set.empty_subset _
  · have hε_pt : ∀ z : N, ∃ εz > 0,
        ¬ ContainsSnake T (Metric.ball z.1 εz) (Metric.ball x₀ εz) s := by
      intro z
      have hzne : z.1 ≠ x₀ := by
        intro heq
        exact hN_sub z.1 z.2 (heq ▸ Metric.mem_ball_self hr)
      exact snakeNumber_le_natCast_iff.mp hs₀ hzne
    choose ε_pt hε_pt_pos hε_pt_no using hε_pt
    obtain ⟨Z, hZ_cov⟩ := hN_cpt.elim_finite_subcover
      (fun z : N ↦ Metric.ball z.1 (ε_pt z / 2)) (fun _ ↦ Metric.isOpen_ball)
      fun x hx ↦ Set.mem_iUnion.mpr
        ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hε_pt_pos ⟨x, hx⟩))⟩
    have hZ_ne : Z.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hN_ne
      obtain ⟨z, hzZ, -⟩ := Set.mem_iUnion₂.mp (hZ_cov hz₀)
      exact ⟨z, hzZ⟩
    let ε₁ : ℝ := Z.inf' hZ_ne fun z ↦ ε_pt z / 2
    have hε₁_pos : 0 < ε₁ :=
      (Finset.lt_inf'_iff hZ_ne).mpr fun z _ ↦ half_pos (hε_pt_pos z)
    let ε : ℝ := min r ε₁
    have hε_pos : 0 < ε := lt_min hr hε₁_pos
    have hε_le_r : ε ≤ r := min_le_left _ _
    have hε_le_half : ∀ z ∈ Z, ε ≤ ε_pt z / 2 := fun z hz ↦
      (min_le_right r ε₁).trans (Finset.inf'_le _ hz)
    have hno_ball : ∀ y : N, ¬ ContainsSnake T (Metric.ball y.1 ε) (Metric.ball x₀ ε) s := by
      intro y hsn
      obtain ⟨z, hzZ, hyz⟩ := Set.mem_iUnion₂.mp (hZ_cov y.2)
      have hε_half : ε ≤ ε_pt z / 2 := hε_le_half z hzZ
      have hy_sub : Metric.ball y.1 ε ⊆ Metric.ball z.1 (ε_pt z) := fun w hw ↦ by
        have hwy : dist w y.1 < ε := Metric.mem_ball.mp hw
        have hyz_dist : dist y.1 z.1 < ε_pt z / 2 := Metric.mem_ball.mp hyz
        exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle w y.1 z.1) (by linarith))
      have hx₀_sub : Metric.ball x₀ ε ⊆ Metric.ball x₀ (ε_pt z) :=
        Metric.ball_subset_ball (by linarith [hε_pt_pos z])
      exact hε_pt_no z (hsn.subset hy_sub hx₀_sub)
    obtain ⟨Y, hY_cov⟩ := hN_cpt.elim_finite_subcover (fun z : N ↦ Metric.ball z.1 ε)
      (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hε_pos⟩
    let S : Setoid N :=
      { r := fun a b ↦ Disjoint (tConvexHull T {a.1, b.1}) (Metric.ball x₀ ε)
        iseqv :=
          { refl := equiv_refl_of_compl_ball T hε_le_r hN_sub
            symm := fun h ↦ by simpa [Set.pair_comm] using h
            trans := fun hab hbc ↦ equiv_trans_of_tConvexHull T (Metric.ball x₀ ε) hab hbc } }
    let Qy : N → Set (Quotient S) := fun y ↦
      {q | ∃ a : N, Quotient.mk S a = q ∧ a.1 ∈ Metric.ball y.1 ε}
    have hQy_fin : ∀ y : N, (Qy y).Finite := by
      intro y
      by_contra hinf
      have hinf' : (Qy y).Infinite := hinf
      let emb := hinf'.natEmbedding
      have hmem : ∀ i : Fin (s + 1), (emb i.1).1 ∈ Qy y := fun i ↦ (emb i.1).2
      choose a ha_mk ha_ball using hmem
      have ha_inj : Function.Injective fun i : Fin (s + 1) ↦ Quotient.mk S (a i) := by
        intro i j hij
        have hemb : emb i.1 = emb j.1 := Subtype.ext ((ha_mk i).symm.trans (hij.trans (ha_mk j)))
        exact Fin.ext (Fin.val_inj.mp (emb.injective hemb) ▸ rfl)
      exact snake_of_distinct_classes_in_ball T hε_le_r hN_sub S (fun _ _ ↦ Iff.rfl)
        hs_pos (hno_ball y) a ha_inj ha_ball
    have hQ_univ : (Set.univ : Set (Quotient S)) ⊆ ⋃ y ∈ Y, Qy y := by
      intro q _
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      obtain ⟨y, hyY, hay⟩ := Set.mem_iUnion₂.mp (hY_cov a.2)
      exact Set.mem_iUnion₂.mpr ⟨y, hyY, a, rfl, hay⟩
    have hQ_fin : Finite (Quotient S) := by
      have hU_fin : (⋃ y ∈ Y, Qy y).Finite := Y.finite_toSet.biUnion fun y _ ↦ hQy_fin y
      exact Set.finite_univ_iff.mp (hU_fin.subset hQ_univ)
    let _ : Fintype (Quotient S) := Fintype.ofFinite (Quotient S)
    let m := Fintype.card (Quotient S)
    let e := Fintype.equivFin (Quotient S)
    let X : Fin m → Set M := fun i ↦
      tConvexHull T {x : M | ∃ hx : x ∈ N, Quotient.mk S ⟨x, hx⟩ = e.symm i}
    refine ⟨m, X, ε, hε_pos, fun i ↦ isTConvex_tConvexHull T _, fun x hxN ↦ ?_, fun i ↦ ?_⟩
    · refine Set.mem_iUnion.mpr ⟨e (Quotient.mk S ⟨x, hxN⟩), ?_⟩
      exact subset_tConvexHull T _ ⟨hxN, (e.symm_apply_apply _).symm⟩
    · refine Set.disjoint_left.mpr fun w hwX hwb ↦ ?_
      rw [mem_tConvexHull_iff] at hwX
      rcases hwX with ⟨u, ⟨huN, huq⟩, v, ⟨hvN, hvq⟩, huw, hwv⟩
      have hrel : S.r ⟨u, huN⟩ ⟨v, hvN⟩ := Quotient.exact (huq.trans hvq.symm)
      have hw_pair : w ∈ tConvexHull T {u, v} := (tConvexHull_pair_iff T).mpr (Or.inl ⟨huw, hwv⟩)
      exact Set.disjoint_left.mp hrel hw_pair hwb

/-! ### 3. Theorem A -/

private lemma frontier_iUnion_fin_subset {M : Type*} [TopologicalSpace M] {m : ℕ}
    (X : Fin m → Set M) : frontier (⋃ i, X i) ⊆ ⋃ i, frontier (X i) := by
  intro x hx
  have hx_cl : x ∈ closure (⋃ i, X i) := hx.1
  rw [closure_iUnion_of_finite] at hx_cl
  rcases Set.mem_iUnion.mp hx_cl with ⟨i, hxi⟩
  refine Set.mem_iUnion.mpr ⟨i, hxi, fun hx_int ↦ ?_⟩
  exact hx.2 (interior_mono (Set.subset_iUnion X i) hx_int)

/-- **Theorem A** (small inductive dimension form): if `(M, T)` is an ordered compact metric
space with `snakeNumber M T ≤ s`, then `HasSmallInductiveDimensionLE M s`. -/
theorem theoremA_hasSmallInductiveDimensionLE {M : Type*} [MetricSpace M] [CompactSpace M]
    (T : LinearOrder M) {s : ℕ} (hs : snakeNumber M T ≤ (s : ℕ∞)) :
    HasSmallInductiveDimensionLE M s := by
  induction s generalizing M with
  | zero =>
    have hsub : Subsingleton M := snakeNumber_le_zero_iff_subsingleton.mp (by simpa using hs)
    exact (hasCoveringDimLE_zero_of_subsingleton M
      ).hasSmallInductiveDimensionLE_of_separable_metrizable
  | succ s ih =>
    have h_convex : ∀ K : Set M, IsTConvex T K → HasCoveringDimLE (frontier K) s := by
      intro K hK
      obtain ⟨B_L, B_R, hcov, hBLK, hKR, hBLR, hlt_LK, hlt_KR, hlt_LR⟩ := hK.exists_tripartition
      have hcov₁ : B_L ∪ (K ∪ B_R) = Set.univ := by rw [← Set.union_assoc, hcov]
      have hdisj₁ : Disjoint B_L (K ∪ B_R) := Set.disjoint_union_right.mpr ⟨hBLK, hBLR⟩
      have hcut₁ : ∀ x₁ ∈ B_L, ∀ x₂ ∈ K ∪ B_R, T.lt x₁ x₂ := by
        rintro x₁ hx₁ x₂ (hx₂ | hx₂)
        · exact hlt_LK x₁ hx₁ x₂ hx₂
        · exact hlt_LR x₁ hx₁ x₂ hx₂
      obtain ⟨T₁, hT₁⟩ := exists_frontier_order_of_cut_succ T hs hcov₁ hdisj₁ hcut₁
      have _ : CompactSpace (frontier B_L) :=
        isCompact_iff_compactSpace.mp isClosed_frontier.isCompact
      have hdim₁ : HasCoveringDimLE (frontier B_L) s :=
        (ih T₁ hT₁).hasCoveringDimLE_of_separable_metrizable
      have hcov₂ : (B_L ∪ K) ∪ B_R = Set.univ := hcov
      have hdisj₂ : Disjoint (B_L ∪ K) B_R := Set.disjoint_union_left.mpr ⟨hBLR, hKR⟩
      have hcut₂ : ∀ x₁ ∈ B_L ∪ K, ∀ x₂ ∈ B_R, T.lt x₁ x₂ := by
        rintro x₁ (hx₁ | hx₁) x₂ hx₂
        · exact hlt_LR x₁ hx₁ x₂ hx₂
        · exact hlt_KR x₁ hx₁ x₂ hx₂
      obtain ⟨T₂, hT₂⟩ := exists_frontier_order_of_cut_succ T hs hcov₂ hdisj₂ hcut₂
      have _ : CompactSpace (frontier (B_L ∪ K)) :=
        isCompact_iff_compactSpace.mp isClosed_frontier.isCompact
      have hdim₂' : HasCoveringDimLE (frontier (B_L ∪ K)) s :=
        (ih T₂ hT₂).hasCoveringDimLE_of_separable_metrizable
      have hBR_eq : (B_L ∪ K)ᶜ = B_R := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_union]
        constructor
        · intro hx
          have hmem : x ∈ (B_L ∪ K) ∪ B_R := hcov₂ ▸ Set.mem_univ x
          exact hmem.resolve_left hx
        · intro hx hmem
          exact Set.disjoint_right.mp hdisj₂ hx hmem
      have hfr_eq : frontier B_R = frontier (B_L ∪ K) := by rw [← hBR_eq, frontier_compl]
      have hdim₂ : HasCoveringDimLE (frontier B_R) s := by
        rw [hfr_eq]
        exact hdim₂'
      let F₁₂ : Set M := frontier B_L ∪ frontier B_R
      let pieces : Bool → Set F₁₂ := fun b ↦
        (Subtype.val : F₁₂ → M) ⁻¹' (if b then frontier B_L else frontier B_R)
      have hF₁₂_dim : HasCoveringDimLE F₁₂ s := by
        refine hasCoveringDimLE_of_finite_closed_cover (F := pieces) (fun b ↦ ?_) ?_ fun b ↦ ?_
        · cases b <;> exact isClosed_frontier.preimage continuous_subtype_val
        · ext ⟨x, hx⟩
          simp only [pieces, Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
          rcases hx with hxL | hxR
          · exact ⟨true, hxL⟩
          · exact ⟨false, hxR⟩
        · cases b
          · exact ((Set.subtypePreimageHomeomorph (Set.subset_union_right : frontier B_R ⊆ F₁₂)
              ).hasCoveringDimLE s).mpr hdim₂
          · exact ((Set.subtypePreimageHomeomorph (Set.subset_union_left : frontier B_L ⊆ F₁₂)
              ).hasCoveringDimLE s).mpr hdim₁
      have hKc_eq : Kᶜ = B_L ∪ B_R := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_union]
        constructor
        · intro hx
          have hmem : x ∈ B_L ∪ K ∪ B_R := hcov ▸ Set.mem_univ x
          rcases hmem with (hxL | hxK) | hxR
          · exact Or.inl hxL
          · exact False.elim (hx hxK)
          · exact Or.inr hxR
        · rintro (hxL | hxR) hxK
          · exact Set.disjoint_left.mp hBLK hxL hxK
          · exact Set.disjoint_right.mp hKR hxR hxK
      have hK_sub : frontier K ⊆ F₁₂ := by
        rw [← frontier_compl, hKc_eq]
        exact (frontier_union_subset B_L B_R).trans
          (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right)
      exact isClosed_frontier.hasCoveringDimLE_of_subset hK_sub hF₁₂_dim
    change HasSmallInductiveDimensionLT M (s + 2)
    rw [hasSmallInductiveDimensionLT_succ_iff]
    intro x W hW hxW
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW x hxW
    have hfin : snakeNumber M T < ⊤ :=
      lt_of_le_of_lt hs (ENat.natCast_lt_top (s + 1))
    obtain ⟨m, X, ε, hε, hX_conv, hX_cov, hX_disj⟩ :=
      exists_fin_tConvex_cover_compl_ball T hfin x hr
    let U : Set M := (closure (⋃ i, X i))ᶜ
    have hUo : IsOpen U := isClosed_closure.isOpen_compl
    have hxU : x ∈ U := by
      have hdisj_U : Disjoint (⋃ i, X i) (Metric.ball x ε) :=
        Set.disjoint_iUnion_left.mpr hX_disj
      have hdisj_cl : Disjoint (closure (⋃ i, X i)) (Metric.ball x ε) :=
        hdisj_U.closure_left Metric.isOpen_ball
      exact Set.disjoint_right.mp hdisj_cl (Metric.mem_ball_self hε)
    have hUW : U ⊆ W := by
      intro y hyU
      apply hrW
      by_contra hy_nball
      exact hyU (subset_closure (hX_cov ⟨Set.mem_univ y, hy_nball⟩))
    let F : Set M := ⋃ i, frontier (X i)
    have hF_dim : HasCoveringDimLE F s := by
      refine hasCoveringDimLE_of_finite_closed_cover
        (F := fun i : Fin m ↦ (Subtype.val : F → M) ⁻¹' frontier (X i))
        (fun i ↦ isClosed_frontier.preimage continuous_subtype_val) ?_ fun i ↦ ?_
      · ext ⟨y, hy⟩
        simpa [F] using hy
      · exact ((Set.subtypePreimageHomeomorph
          (Set.subset_iUnion (fun j ↦ frontier (X j)) i : frontier (X i) ⊆ F)
          ).hasCoveringDimLE s).mpr (h_convex (X i) (hX_conv i))
    have hfrU_sub : frontier U ⊆ F := by
      intro y hy
      rw [show frontier U = frontier (closure (⋃ i, X i)) from frontier_compl _] at hy
      exact frontier_iUnion_fin_subset X (frontier_closure_subset hy)
    have hfrU_dim : HasCoveringDimLE (frontier U) s :=
      isClosed_frontier.hasCoveringDimLE_of_subset hfrU_sub hF_dim
    have _ : CompactSpace (frontier U) :=
      isCompact_iff_compactSpace.mp isClosed_frontier.isCompact
    exact ⟨U, hUo, hxU, hUW, hfrU_dim.hasSmallInductiveDimensionLE_of_separable_metrizable⟩

/-- **Theorem A** (`HasCoveringDimLE` form): if `(M, T)` is an ordered compact metric space with
`snakeNumber M T ≤ s`, then `HasCoveringDimLE M s`. -/
theorem theoremA {M : Type*} [MetricSpace M] [CompactSpace M]
    (T : LinearOrder M) {s : ℕ} (hs : snakeNumber M T ≤ (s : ℕ∞)) :
    HasCoveringDimLE M s :=
  (theoremA_hasSmallInductiveDimensionLE T hs).hasCoveringDimLE_of_separable_metrizable

/-- **Theorem A** (`coveringDim` form): if `(M, T)` is an ordered compact metric space with
`snakeNumber M T ≤ s`, then `coveringDim M ≤ s`. -/
theorem theoremA_coveringDim {M : Type*} [MetricSpace M] [CompactSpace M]
    (T : LinearOrder M) {s : ℕ} (hs : snakeNumber M T ≤ (s : ℕ∞)) :
    coveringDim M ≤ (s : WithBot ℕ∞) :=
  coveringDim_le_iff.mpr (theoremA T hs)

end Papers.arxiv_2206_06099

end
