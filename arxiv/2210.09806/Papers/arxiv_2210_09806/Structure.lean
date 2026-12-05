module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Mömke, Hang Zhou, "Capacitated
   Vehicle Routing in Graphic Metrics", arXiv:2210.09806, https://arxiv.org/abs/2210.09806.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2210_09806.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Structure Lemma and Structure Theorem for Graphic CVRP

This module formalizes Section 3 and Figure 1 of Mömke and Zhou,
*Capacitated Vehicle Routing in Graphic Metrics* (`arXiv:2210.09806`):

* `fact_delta`: Fact `fact:Delta` (`main.tex:408-420`),
* `card_uA_le_sqrt`: Lemma `lem:U_A` (`main.tex:375-399`),
* `structure_lemma`: Lemma `lem:structure` (`main.tex:301-312`),
* `structure_theorem`: Theorem `thm:structure` (`main.tex:144-151`),
* `bouquetGraph` and `tight_instance_structure_theorem`: the tight family of Figure 1
  (`main.tex:167-179`), establishing both sharpness of the Structure Theorem and joint
  non-vacuity on non-degenerate graphic CVRP instances.

## Main definitions

* `Papers.arxiv_2210_09806.bouquetGraph`: a bouquet of $q$ cycles of length $k + 1$ sharing
  only the depot vertex.

## Main results

* `Papers.arxiv_2210_09806.fact_delta`:
  $2\Delta - \sqrt{4|U|\Delta + 1} \ge -\frac{|U|}{2} - \frac{1}{2|U|}$.
* `Papers.arxiv_2210_09806.card_uA_le_sqrt`:
  $|U_A| \le \sqrt{4|U|\Delta + 1}$ for the maximal-distance decomposition of a tour.
* `Papers.arxiv_2210_09806.structure_lemma`:
  $\mathrm{cost}(T) \ge \frac{2D}{|U|} + \frac{|U|}{2} - \frac{1}{2|U|}$.
* `Papers.arxiv_2210_09806.structure_theorem`:
  $\mathrm{opt} \ge \mathrm{rad} + \frac{n}{2} - \frac{n}{2k^2}$.
* `Papers.arxiv_2210_09806.tight_instance_structure_theorem`: exact equality in
  `structure_theorem` on `bouquetGraph q (2 * m + 1)`.
-/

public section

namespace Papers.arxiv_2210_09806

open SimpleGraph

variable {W : Type*}

/-! ### Fact `fact:Delta` and combinatorial deficit bound -/

/-- **Fact (`fact:Delta`, `main.tex:408-420`)**: for $u > 0$ and $\Delta \ge 0$,
$$2\Delta - \sqrt{4 u \Delta + 1} \ge -\frac{u}{2} - \frac{1}{2u}.$$ -/
theorem fact_delta {u Δ : ℝ} (hu : 0 < u) (hΔ : 0 ≤ Δ) :
    2 * Δ - Real.sqrt (4 * u * Δ + 1) ≥ -(u / 2) - 1 / (2 * u) := by
  set t : ℝ := Real.sqrt (4 * u * Δ + 1)
  have hnonneg : 0 ≤ 4 * u * Δ + 1 := by positivity
  have ht2 : t ^ 2 = 4 * u * Δ + 1 := Real.sq_sqrt hnonneg
  have hsq : 0 ≤ (t - u) ^ 2 / (2 * u) := by positivity
  have hΔ_eq : 2 * Δ = (t ^ 2 - 1) / (2 * u) := by
    field_simp
    linarith
  have hid : 2 * Δ - t + u / 2 + 1 / (2 * u) = (t - u) ^ 2 / (2 * u) := by
    rw [hΔ_eq]
    field_simp
    ring
  linarith

/-- Discrete intermediate value theorem for 1-Lipschitz sequences `f : ℕ → ℕ` (increasing). -/
private theorem exists_eq_of_lipschitz_le {f : ℕ → ℕ} {a b d : ℕ}
    (hab : a ≤ b)
    (hlip : ∀ i, a ≤ i → i < b → f (i + 1) ≤ f i + 1)
    (hlo : f a ≤ d) (hhi : d ≤ f b) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ f i = d := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha
    exact ⟨0, le_rfl, le_rfl, le_antisymm hlo hhi⟩
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨b + 1, le_rfl, le_rfl, le_antisymm hlo hhi⟩
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      by_cases hd : d ≤ f b
      · obtain ⟨i, hai, hib, hfi⟩ :=
          ih hab' (fun i hi1 hi2 => hlip i hi1 (Nat.lt_succ_of_lt hi2)) hd
        exact ⟨i, hai, Nat.le_succ_of_le hib, hfi⟩
      · have hstep := hlip b hab' (Nat.lt_succ_self b)
        exact ⟨b + 1, hab, le_rfl, by omega⟩

/-- Discrete intermediate value theorem for 1-Lipschitz sequences `f : ℕ → ℕ` (decreasing). -/
private theorem exists_eq_of_lipschitz_ge {f : ℕ → ℕ} {a b d : ℕ}
    (hab : a ≤ b)
    (hlip : ∀ i, a ≤ i → i < b → f i ≤ f (i + 1) + 1)
    (hlo : f b ≤ d) (hhi : d ≤ f a) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ f i = d := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha
    exact ⟨0, le_rfl, le_rfl, le_antisymm hlo hhi⟩
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨b + 1, le_rfl, le_rfl, le_antisymm hlo hhi⟩
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      by_cases hd : f b ≤ d
      · obtain ⟨i, hai, hib, hfi⟩ :=
          ih hab' (fun i hi1 hi2 => hlip i hi1 (Nat.lt_succ_of_lt hi2)) hd
        exact ⟨i, hai, Nat.le_succ_of_le hib, hfi⟩
      · have hstep := hlip b hab' (Nat.lt_succ_self b)
        exact ⟨b + 1, hab, le_rfl, by omega⟩

/-- Core layer-counting bound for the even and odd cases of Lemma `lem:U_A` (`main.tex:380-399`):
if at most one element of `S` has deficit `0` and at most two elements have each positive
deficit `k ≥ 1`, then `4 * ∑ i ∈ S, g i ≥ S.card ^ 2 - 1` (more precisely, `m ^ 2` when
`S.card = 2 * m` and `m * (m + 1)` when `S.card = 2 * m + 1`). -/
private theorem deficit_sum_lower_bound {α : Type*} (S : Finset α) (g : α → ℕ)
    (h0 : (S.filter fun i => g i = 0).card ≤ 1)
    (hpos : ∀ k : ℕ, 1 ≤ k → (S.filter fun i => g i = k).card ≤ 2) :
    S.card ^ 2 ≤ 4 * (∑ i ∈ S, g i) + 1 := by
  classical
  have hle_count : ∀ k : ℕ, (S.filter fun i => g i ≤ k).card ≤ 2 * k + 1 := by
    intro k
    induction k with
    | zero =>
      have : S.filter (fun i => g i ≤ 0) = S.filter (fun i => g i = 0) := by
        ext i; simp
      rw [this]
      omega
    | succ k ih =>
      have hpart : S.filter (fun i => g i ≤ k + 1) =
          S.filter (fun i => g i ≤ k) ∪ S.filter (fun i => g i = k + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hi, h⟩
          rcases Nat.eq_or_lt_of_le h with heq | hlt
          · exact Or.inr ⟨hi, heq⟩
          · exact Or.inl ⟨hi, Nat.le_of_lt_succ hlt⟩
        · rintro (⟨hi, h⟩ | ⟨hi, h⟩)
          · exact ⟨hi, Nat.le_succ_of_le h⟩
          · exact ⟨hi, h.le⟩
      have hdisj : Disjoint (S.filter fun i => g i ≤ k) (S.filter fun i => g i = k + 1) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter] at hi1 hi2
        omega
      rw [hpart, Finset.card_union_of_disjoint hdisj]
      have hstep := hpos (k + 1) (Nat.succ_pos k)
      omega
  have hgt_count : ∀ k : ℕ, S.card - (2 * k + 1) ≤ (S.filter fun i => k < g i).card := by
    intro k
    have hpart : S = S.filter (fun i => g i ≤ k) ∪ S.filter (fun i => k < g i) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        rcases le_or_gt (g i) k with h | h
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, h⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hdisj : Disjoint (S.filter fun i => g i ≤ k) (S.filter fun i => k < g i) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter] at hi1 hi2
      omega
    have hsum : (S.filter fun i => g i ≤ k).card + (S.filter fun i => k < g i).card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
    have hk := hle_count k
    omega
  have hsum_ge : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (S.card - (2 * k + 1)) ≤ ∑ i ∈ S, g i := by
    intro m
    calc
      ∑ k ∈ Finset.range m, (S.card - (2 * k + 1))
          ≤ ∑ k ∈ Finset.range m, (S.filter fun i => k < g i).card :=
            Finset.sum_le_sum fun k _ => hgt_count k
      _ = ∑ k ∈ Finset.range m, ∑ i ∈ S, (if k < g i then 1 else 0) := by
            congr 1; ext k; simp [Finset.sum_boole]
      _ = ∑ i ∈ S, ∑ k ∈ Finset.range m, (if k < g i then 1 else 0) := Finset.sum_comm
      _ ≤ ∑ i ∈ S, g i := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc
              ∑ k ∈ Finset.range m, (if k < g i then 1 else 0)
                  = ((Finset.range m).filter fun k => k < g i).card := by simp [Finset.sum_boole]
              _ ≤ (Finset.range (g i)).card := by
                    refine Finset.card_le_card fun k hk => ?_
                    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
                    exact hk.2
              _ = g i := Finset.card_range _
  have heven_sum : ∀ r : ℕ, ∑ k ∈ Finset.range r, (2 * r - (2 * k + 1)) = r ^ 2 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ]
      have hshift :
          ∑ k ∈ Finset.range r, (2 * (r + 1) - (2 * k + 1)) =
            ∑ k ∈ Finset.range r, ((2 * r - (2 * k + 1)) + 2) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        omega
      rw [hshift, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hlast : 2 * (r + 1) - (2 * r + 1) = 1 := by omega
      rw [hlast]
      ring
  have hodd_sum : ∀ r : ℕ, ∑ k ∈ Finset.range r, (2 * r + 1 - (2 * k + 1)) = r * (r + 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ]
      have hshift :
          ∑ k ∈ Finset.range r, (2 * (r + 1) + 1 - (2 * k + 1)) =
            ∑ k ∈ Finset.range r, ((2 * r + 1 - (2 * k + 1)) + 2) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        omega
      rw [hshift, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hlast : 2 * (r + 1) + 1 - (2 * r + 1) = 2 := by omega
      rw [hlast]
      ring
  rcases Nat.even_or_odd S.card with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hcard : S.card = 2 * m := by omega
    have h := hsum_ge m
    rw [hcard, heven_sum m] at h
    rw [hcard]
    nlinarith
  · have h := hsum_ge m
    rw [hm, hodd_sum m] at h
    rw [hm]
    nlinarith

/-! ### Lemma `lem:U_A` and the Structure Lemma (`lem:structure`) -/

/-- **Lemma (`lem:U_A`, `main.tex:375-399`)**: let `A` be a set of tour indices containing at most
one vertex at distance `R` from `O` and at most two vertices at each distance `i ∈ {1, ..., R - 1}`
(specifically `z_j, x_1, ..., x_{R-1}, y_1, ..., y_{R-1}`), and let `U_A ⊆ U` be the subset of
terminals covered by `A`, with `R ≥ dist(v, O)` for all `v ∈ U`, `D = ∑_{v ∈ U} dist(v, O)`, and
`Δ = R - D / |U|`. Then $|U_A| \le \sqrt{4 |U| \cdot \Delta + 1}$. -/
theorem card_uA_le_sqrt {G : SimpleGraph W} {O : W} {U U_A : Finset W} (hsub : U_A ⊆ U)
    (R : ℕ) (hR : ∀ v ∈ U, G.dist v O ≤ R)
    (h0 : (U_A.filter fun v => G.dist v O = R).card ≤ 1)
    (hpos : ∀ d : ℕ, d < R → (U_A.filter fun v => G.dist v O = d).card ≤ 2)
    (hU : U.Nonempty) :
    let D : ℝ := ∑ v ∈ U, (G.dist v O : ℝ)
    let Δ : ℝ := (R : ℝ) - D / (U.card : ℝ)
    (U_A.card : ℝ) ≤ Real.sqrt (4 * (U.card : ℝ) * Δ + 1) := by
  classical
  intro D Δ
  have hdef0 : (U_A.filter fun v => R - G.dist v O = 0).card ≤ 1 := by
    have heq : U_A.filter (fun v => R - G.dist v O = 0) = U_A.filter (fun v => G.dist v O = R) := by
      ext v
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hv, h⟩
        have hle := hR v (hsub hv)
        exact ⟨hv, by omega⟩
      · rintro ⟨hv, h⟩
        exact ⟨hv, by omega⟩
    rw [heq]
    exact h0
  have hdefpos : ∀ k : ℕ, 1 ≤ k → (U_A.filter fun v => R - G.dist v O = k).card ≤ 2 := by
    intro k hk
    by_cases hkR : k ≤ R
    · have heq :
          U_A.filter (fun v => R - G.dist v O = k) =
            U_A.filter (fun v => G.dist v O = R - k) := by
        ext v
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hv, h⟩
          have hle := hR v (hsub hv)
          exact ⟨hv, by omega⟩
        · rintro ⟨hv, h⟩
          exact ⟨hv, by omega⟩
      rw [heq]
      exact hpos (R - k) (by omega)
    · have hempty : U_A.filter (fun v => R - G.dist v O = k) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _
        omega
      rw [hempty]
      simp
  have hnat : U_A.card ^ 2 ≤ 4 * (∑ v ∈ U_A, (R - G.dist v O)) + 1 :=
    deficit_sum_lower_bound U_A (fun v => R - G.dist v O) hdef0 hdefpos
  have hmono : ∑ v ∈ U_A, (R - G.dist v O) ≤ ∑ v ∈ U, (R - G.dist v O) :=
    Finset.sum_le_sum_of_subset hsub
  have hsum_eq : (∑ v ∈ U, ((R - G.dist v O : ℕ) : ℝ)) = (U.card : ℝ) * (R : ℝ) - D := by
    have hcast :
        (∑ v ∈ U, ((R - G.dist v O : ℕ) : ℝ)) = ∑ v ∈ U, ((R : ℝ) - (G.dist v O : ℝ)) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      exact Nat.cast_sub (hR v hv)
    rw [hcast, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hmul : (U.card : ℝ) * Δ = (U.card : ℝ) * (R : ℝ) - D := by
    dsimp [Δ]
    field_simp
  have hsq : (U_A.card : ℝ) ^ 2 ≤ 4 * (U.card : ℝ) * Δ + 1 := by
    have hnatR : ((U_A.card ^ 2 : ℕ) : ℝ) ≤ ((4 * ∑ v ∈ U, (R - G.dist v O) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat.trans (by omega)
    push_cast at hnatR
    rw [hsum_eq, ← hmul] at hnatR
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- **Structure Lemma (`lem:structure`, `main.tex:301-312, 344-425`)**:
let $T$ be a tour starting and ending at $O$ covering a nonempty set of terminals
$U \subseteq V$, and let $D = \sum_{v \in U} \mathrm{dist}(v, O)$. Then
$$\mathrm{cost}(T) \ge \frac{2D}{|U|} + \frac{|U|}{2} - \frac{1}{2|U|}.$$ -/
theorem structure_lemma {G : SimpleGraph W} (hconn : G.Connected) {O : W}
    (T : G.Walk O O) {U : Finset W} (hU : U.Nonempty)
    (hUne : ∀ v ∈ U, v ≠ O) (hUsupp : ∀ v ∈ U, v ∈ T.support) :
    let D : ℝ := ∑ v ∈ U, (G.dist v O : ℝ)
    (T.length : ℝ) ≥ 2 * D / (U.card : ℝ) + (U.card : ℝ) / 2 - 1 / (2 * (U.card : ℝ)) := by
  classical
  intro D
  -- Index set W_idx of non-depot positions along the tour T.
  let f : ℕ → ℕ := fun i => G.dist (T.getVert i) O
  let W_idx : Finset (Fin (T.length + 1)) :=
    Finset.univ.filter fun i => T.getVert i.val ≠ O
  have hU_idx : ∀ v ∈ U, ∃ i ∈ W_idx, T.getVert i.val = v := by
    intro v hv
    obtain ⟨k, hkv, hklen⟩ := Walk.mem_support_iff_exists_getVert.mp (hUsupp v hv)
    refine ⟨⟨k, Nat.lt_succ_of_le hklen⟩, ?_, hkv⟩
    simp only [W_idx, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hkv]
    exact hUne v hv
  have hW_nonempty : W_idx.Nonempty := by
    obtain ⟨v, hv⟩ := hU
    obtain ⟨i, hi, _⟩ := hU_idx v hv
    exact ⟨i, hi⟩
  -- Tour has length ≥ 2 (so index 0 and index T.length are distinct and both equal O).
  have hT_pos : 0 < T.length := by
    obtain ⟨i, hi⟩ := hW_nonempty
    simp only [W_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra h0
    have hlen0 : T.length = 0 := by omega
    have hi0 : i.val = 0 := by omega
    rw [hi0, Walk.getVert_zero] at hi
    exact hi rfl
  have h0_notMem : (⟨0, Nat.succ_pos _⟩ : Fin (T.length + 1)) ∉ W_idx := by
    simp [W_idx]
  have hlast_notMem : (⟨T.length, Nat.lt_succ_self _⟩ : Fin (T.length + 1)) ∉ W_idx := by
    simp [W_idx]
  have hW_card : W_idx.card + 1 ≤ T.length := by
    have hdisj : Disjoint W_idx ({⟨0, Nat.succ_pos _⟩, ⟨T.length, Nat.lt_succ_self _⟩} :
        Finset (Fin (T.length + 1))) := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0_notMem
      · exact hlast_notMem
    have hpair_card :
        ({⟨0, Nat.succ_pos _⟩, ⟨T.length, Nat.lt_succ_self _⟩} :
          Finset (Fin (T.length + 1))).card = 2 := by
      rw [Finset.card_pair]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    have hunion :
        (W_idx ∪ {⟨0, Nat.succ_pos _⟩, ⟨T.length, Nat.lt_succ_self _⟩}).card ≤
          Fintype.card (Fin (T.length + 1)) :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hpair_card, Fintype.card_fin] at hunion
    omega
  -- Choose index j maximizing dist(z_j, O) over W_idx.
  obtain ⟨j, hjW, hjmax⟩ := Finset.exists_max_image W_idx (fun i => f i.val) hW_nonempty
  set R : ℕ := f j.val
  have hR_pos : 1 ≤ R := by
    simp only [W_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hjW
    exact hconn.pos_dist_of_ne hjW
  have hj_pos : 0 < j.val := by
    by_contra h
    have hj0 : j.val = 0 := by omega
    simp only [W_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hjW
    rw [hj0, Walk.getVert_zero] at hjW
    exact hjW rfl
  have hj_lt : j.val < T.length := by
    have hle : j.val ≤ T.length := Nat.le_of_lt_succ j.isLt
    by_contra h
    have hjeq : j.val = T.length := by omega
    simp only [W_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hjW
    rw [hjeq, Walk.getVert_length] at hjW
    exact hjW rfl
  -- Distance along the walk changes by at most 1 per step.
  have hlip_up : ∀ i, i < T.length → f (i + 1) ≤ f i + 1 := by
    intro i hi
    have hadj : G.Adj (T.getVert i) (T.getVert (i + 1)) := T.adj_getVert_succ hi
    have htri := hconn.dist_triangle (u := T.getVert (i + 1)) (v := T.getVert i) (w := O)
    have h1 : G.dist (T.getVert (i + 1)) (T.getVert i) ≤ 1 :=
      (G.dist_le (Walk.cons hadj.symm Walk.nil))
    dsimp [f]
    omega
  have hlip_down : ∀ i, i < T.length → f i ≤ f (i + 1) + 1 := by
    intro i hi
    have hadj : G.Adj (T.getVert i) (T.getVert (i + 1)) := T.adj_getVert_succ hi
    have htri := hconn.dist_triangle (u := T.getVert i) (v := T.getVert (i + 1)) (w := O)
    have h1 : G.dist (T.getVert i) (T.getVert (i + 1)) ≤ 1 :=
      (G.dist_le (Walk.cons hadj Walk.nil))
    dsimp [f]
    omega
  -- Pick x_d on P_1 = [0, j] and y_d on P_2 = [j, T.length] for each d ∈ [1, R - 1].
  have hx_exists : ∀ d, 1 ≤ d → d < R → ∃ i : Fin (T.length + 1), i.val < j.val ∧ f i.val = d := by
    intro d hd1 hdR
    obtain ⟨k, _, hkj, hfk⟩ :=
      exists_eq_of_lipschitz_le (f := f) (a := 0) (b := j.val) (d := d) (Nat.zero_le _)
        (fun i _ hi => hlip_up i (lt_trans hi hj_lt))
        (by simp [f]) (Nat.le_of_lt hdR)
    have hklt : k < j.val := by
      rcases lt_or_eq_of_le hkj with hlt | rfl
      · exact hlt
      · omega
    exact ⟨⟨k, lt_trans hklt j.isLt⟩, hklt, hfk⟩
  have hy_exists : ∀ d, 1 ≤ d → d < R → ∃ i : Fin (T.length + 1), j.val < i.val ∧ f i.val = d := by
    intro d hd1 hdR
    obtain ⟨k, hjk, hklen, hfk⟩ :=
      exists_eq_of_lipschitz_ge (f := f) (a := j.val) (b := T.length) (d := d) (le_of_lt hj_lt)
        (fun i _ hi => hlip_down i hi)
        (by simp [f]) (Nat.le_of_lt hdR)
    have hlt : j.val < k := by
      rcases lt_or_eq_of_le hjk with hlt | rfl
      · exact hlt
      · omega
    exact ⟨⟨k, Nat.lt_succ_of_le hklen⟩, hlt, hfk⟩
  let xIdx : ℕ → Fin (T.length + 1) := fun d =>
    if h : 1 ≤ d ∧ d < R then Classical.choose (hx_exists d h.1 h.2) else j
  let yIdx : ℕ → Fin (T.length + 1) := fun d =>
    if h : 1 ≤ d ∧ d < R then Classical.choose (hy_exists d h.1 h.2) else j
  have hx_spec : ∀ d, 1 ≤ d → d < R → (xIdx d).val < j.val ∧ f (xIdx d).val = d := by
    intro d hd1 hdR
    have hcond : 1 ≤ d ∧ d < R := ⟨hd1, hdR⟩
    simp only [xIdx, dite_eq_left hcond]
    exact Classical.choose_spec (hx_exists d hd1 hdR)
  have hy_spec : ∀ d, 1 ≤ d → d < R → j.val < (yIdx d).val ∧ f (yIdx d).val = d := by
    intro d hd1 hdR
    have hcond : 1 ≤ d ∧ d < R := ⟨hd1, hdR⟩
    simp only [yIdx, dite_eq_left hcond]
    exact Classical.choose_spec (hy_exists d hd1 hdR)
  let A_x : Finset (Fin (T.length + 1)) := (Finset.Ico 1 R).image xIdx
  let A_y : Finset (Fin (T.length + 1)) := (Finset.Ico 1 R).image yIdx
  let A_idx : Finset (Fin (T.length + 1)) := insert j (A_x ∪ A_y)
  have hA_sub_W : A_idx ⊆ W_idx := by
    intro i hi
    simp only [A_idx, A_x, A_y, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ico] at hi
    rcases hi with rfl | ⟨d, ⟨hd1, hdR⟩, rfl⟩ | ⟨d, ⟨hd1, hdR⟩, rfl⟩
    · exact hjW
    · simp only [W_idx, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hO
      have hfd := (hx_spec d hd1 hdR).2
      rw [show f (xIdx d).val = G.dist (T.getVert (xIdx d).val) O from rfl, hO,
        SimpleGraph.dist_self] at hfd
      omega
    · simp only [W_idx, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hO
      have hfd := (hy_spec d hd1 hdR).2
      rw [show f (yIdx d).val = G.dist (T.getVert (yIdx d).val) O from rfl, hO,
        SimpleGraph.dist_self] at hfd
      omega
  have hAx_card : A_x.card = R - 1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.coe_Ico, Set.mem_Ico] at hd₁ hd₂
    have h1 := (hx_spec d₁ hd₁.1 hd₁.2).2
    have h2 := (hx_spec d₂ hd₂.1 hd₂.2).2
    rw [heq] at h1
    exact h1.symm.trans h2
  have hAy_card : A_y.card = R - 1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.coe_Ico, Set.mem_Ico] at hd₁ hd₂
    have h1 := (hy_spec d₁ hd₁.1 hd₁.2).2
    have h2 := (hy_spec d₂ hd₂.1 hd₂.2).2
    rw [heq] at h1
    exact h1.symm.trans h2
  have hAx_Ay_disj : Disjoint A_x A_y := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [A_x, A_y, Finset.mem_image, Finset.mem_Ico] at hi1 hi2
    obtain ⟨d₁, ⟨h11, h12⟩, rfl⟩ := hi1
    obtain ⟨d₂, ⟨h21, h22⟩, heq⟩ := hi2
    have hxlt := (hx_spec d₁ h11 h12).1
    have hylt := (hy_spec d₂ h21 h22).1
    rw [heq] at hylt
    omega
  have hj_notMem : j ∉ A_x ∪ A_y := by
    simp only [Finset.mem_union, A_x, A_y, Finset.mem_image, Finset.mem_Ico, not_or, not_exists,
      not_and]
    refine ⟨fun d hd heq => ?_, fun d hd heq => ?_⟩
    · have := (hx_spec d hd.1 hd.2).1; rw [heq] at this; omega
    · have := (hy_spec d hd.1 hd.2).1; rw [heq] at this; omega
  have hA_card : A_idx.card = 2 * R - 1 := by
    rw [Finset.card_insert_of_notMem hj_notMem, Finset.card_union_of_disjoint hAx_Ay_disj,
      hAx_card, hAy_card]
    omega
  -- Define U_A and U_B.
  let A_verts : Finset W := A_idx.image (fun i => T.getVert i.val)
  let U_A : Finset W := U.filter (· ∈ A_verts)
  let U_B : Finset W := U \ U_A
  have hUA_sub : U_A ⊆ U := Finset.filter_subset _ _
  -- Bound |U_B| ≤ |W_idx \ A_idx|.
  have hUB_le : U_B.card ≤ (W_idx \ A_idx).card := by
    have hex : ∀ v ∈ U_B, ∃ i ∈ W_idx \ A_idx, T.getVert i.val = v := by
      intro v hv
      simp only [U_B, Finset.mem_sdiff, U_A, Finset.mem_filter, not_and] at hv
      obtain ⟨i, hiW, hvi⟩ := hU_idx v hv.1
      refine ⟨i, Finset.mem_sdiff.mpr ⟨hiW, fun hiA => hv.2 hv.1 ?_⟩, hvi⟩
      exact Finset.mem_image.mpr ⟨i, hiA, hvi⟩
    let pick : W → Fin (T.length + 1) := fun v =>
      if h : v ∈ U_B then Classical.choose (hex v h) else j
    have hsub : U_B.image pick ⊆ W_idx \ A_idx := by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      simp only [pick, dite_eq_left hv]
      exact (Classical.choose_spec (hex v hv)).1
    have hinj : Set.InjOn pick (U_B : Set W) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hv₁' : v₁ ∈ U_B := Finset.mem_coe.mp hv₁
      have hv₂' : v₂ ∈ U_B := Finset.mem_coe.mp hv₂
      have h1 := (Classical.choose_spec (hex v₁ hv₁')).2
      have h2 := (Classical.choose_spec (hex v₂ hv₂')).2
      have hp1 : pick v₁ = Classical.choose (hex v₁ hv₁') := by simp [pick, dite_eq_left hv₁']
      have hp2 : pick v₂ = Classical.choose (hex v₂ hv₂') := by simp [pick, dite_eq_left hv₂']
      rw [hp1, hp2] at heq
      rw [← h1, heq, h2]
    calc
      U_B.card = (U_B.image pick).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (W_idx \ A_idx).card := Finset.card_le_card hsub
  have hUB_card : U_B.card = U.card - U_A.card := by
    have h := Finset.card_sdiff_add_card_eq_card hUA_sub
    change U_B.card + U_A.card = U.card at h
    omega
  have hcost_nat : 2 * R + (U.card - U_A.card) ≤ T.length := by
    have hWA := Finset.card_sdiff_add_card_eq_card hA_sub_W
    omega
  -- Verify hypotheses of Lemma lem:U_A for U_A.
  have hR_ge : ∀ v ∈ U, G.dist v O ≤ R := by
    intro v hv
    obtain ⟨i, hiW, hvi⟩ := hU_idx v hv
    rw [← hvi]
    exact hjmax i hiW
  have hUA_0 : (U_A.filter fun v => G.dist v O = R).card ≤ 1 := by
    have hsub1 : U_A.filter (fun v => G.dist v O = R) ⊆ {T.getVert j.val} := by
      intro v hv
      simp only [Finset.mem_filter, U_A, A_verts, Finset.mem_image] at hv
      obtain ⟨⟨_, i, hiA, rfl⟩, hdist⟩ := hv
      simp only [A_idx, A_x, A_y, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_Ico] at hiA
      rcases hiA with rfl | ⟨d, ⟨hd1, hdR⟩, rfl⟩ | ⟨d, ⟨hd1, hdR⟩, rfl⟩
      · exact Finset.mem_singleton_self _
      · have hfd := (hx_spec d hd1 hdR).2
        dsimp [f] at hfd
        omega
      · have hfd := (hy_spec d hd1 hdR).2
        dsimp [f] at hfd
        omega
    exact (Finset.card_le_card hsub1).trans (by simp)
  have hUA_pos : ∀ d : ℕ, d < R → (U_A.filter fun v => G.dist v O = d).card ≤ 2 := by
    intro d hdR
    by_cases hd0 : d = 0
    · have hempty : U_A.filter (fun v => G.dist v O = d) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hv hdist
        have hposv := hconn.pos_dist_of_ne (hUne v (hUA_sub hv))
        omega
      rw [hempty]
      simp
    · have hd1 : 1 ≤ d := by omega
      have hsub2 : U_A.filter (fun v => G.dist v O = d) ⊆
          {T.getVert (xIdx d).val, T.getVert (yIdx d).val} := by
        intro v hv
        simp only [Finset.mem_filter, U_A, A_verts, Finset.mem_image] at hv
        obtain ⟨⟨_, i, hiA, rfl⟩, hdist⟩ := hv
        simp only [A_idx, A_x, A_y, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_Ico] at hiA
        rcases hiA with rfl | ⟨d', ⟨h1', h2'⟩, rfl⟩ | ⟨d', ⟨h1', h2'⟩, rfl⟩
        · dsimp [R, f] at hdR; omega
        · have hfd := (hx_spec d' h1' h2').2
          dsimp [f] at hfd
          have : d' = d := hfd.symm.trans hdist
          subst this
          exact Finset.mem_insert_self _ _
        · have hfd := (hy_spec d' h1' h2').2
          dsimp [f] at hfd
          have : d' = d := hfd.symm.trans hdist
          subst this
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub2).trans Finset.card_le_two
  -- Combine eqn:cost-T-1, Lemma lem:U_A, and Fact fact:Delta.
  set Δ : ℝ := (R : ℝ) - D / (U.card : ℝ)
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hΔ_nonneg : 0 ≤ Δ := by
    have hD_le : D ≤ (U.card : ℝ) * (R : ℝ) := by
      calc
        D = ∑ v ∈ U, (G.dist v O : ℝ) := rfl
        _ ≤ ∑ _v ∈ U, (R : ℝ) := Finset.sum_le_sum fun v hv => Nat.cast_le.mpr (hR_ge v hv)
        _ = (U.card : ℝ) * (R : ℝ) := by simp
    dsimp [Δ]
    rw [sub_nonneg, div_le_iff₀ hU_pos]
    linarith
  have hUA_le : (U_A.card : ℝ) ≤ Real.sqrt (4 * (U.card : ℝ) * Δ + 1) :=
    card_uA_le_sqrt hUA_sub R hR_ge hUA_0 hUA_pos hU
  have hfact := fact_delta hU_pos hΔ_nonneg
  have hUA_le_U : U_A.card ≤ U.card := Finset.card_le_card hUA_sub
  have hcost_real : (2 * (R : ℝ) + (U.card : ℝ) - (U_A.card : ℝ)) ≤ (T.length : ℝ) := by
    have hcast : ((2 * R + (U.card - U_A.card) : ℕ) : ℝ) ≤ (T.length : ℝ) :=
      Nat.cast_le.mpr hcost_nat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hUA_le_U] at hcast
    push_cast at hcast
    linarith
  have h2R : 2 * (R : ℝ) = 2 * D / (U.card : ℝ) + 2 * Δ := by
    dsimp [Δ]; ring
  linarith

/-! ### Structure Theorem (`thm:structure`) -/

/-- **Structure Theorem (`thm:structure`, `main.tex:144-151, 316-340`)**:
in any connected graphic CVRP instance with $n$ terminals, depot $O$, and tour capacity $k \ge 1$,
$$\mathrm{opt} \ge \mathrm{rad} + \frac{n}{2} - \frac{n}{2k^2}.$$ -/
theorem structure_theorem [Fintype W] {G : SimpleGraph W} (hconn : G.Connected) (O : W)
    {k : ℕ} (hk : 1 ≤ k) :
    (opt G O k : ℝ) ≥
      radiusCost G O k + ((terminals O).card : ℝ) / 2 -
        ((terminals O).card : ℝ) / (2 * (k : ℝ) ^ 2) := by
  obtain ⟨sol₀, hsol₀⟩ := exists_opt_solution hconn O hk
  set sol : FeasibleSolution G O k := sol₀.removeEmpty
  have hcost_le : (sol.cost : ℝ) ≤ (opt G O k : ℝ) := by
    rw [← hsol₀]
    exact Nat.cast_le.mpr sol₀.removeEmpty_cost_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  -- Per-tour lower bound combining Structure Lemma and nonnegativity of the per-tour term of Z.
  have htour : ∀ t ∈ sol.tours,
      (2 / (k : ℝ)) * (∑ v ∈ t.served, (G.dist v O : ℝ)) +
        (t.served.card : ℝ) / 2 - (t.served.card : ℝ) / (2 * (k : ℝ) ^ 2) ≤ (t.cost : ℝ) := by
    intro t ht
    have hne : t.served.Nonempty := sol₀.removeEmpty_nonempty t ht
    have hle_k : (t.served.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (sol.card_served_le t ht)
    have hU_pos : (0 : ℝ) < (t.served.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    set D : ℝ := ∑ v ∈ t.served, (G.dist v O : ℝ)
    set u : ℝ := (t.served.card : ℝ)
    have hD_ge_one : 1 ≤ D := by
      obtain ⟨v₀, hv₀⟩ := hne
      have h1 : (1 : ℝ) ≤ (G.dist v₀ O : ℝ) :=
        Nat.one_le_cast.mpr (hconn.pos_dist_of_ne (t.served_ne_depot v₀ hv₀))
      have hle_sum : (G.dist v₀ O : ℝ) ≤ ∑ v ∈ t.served, (G.dist v O : ℝ) :=
        Finset.single_le_sum (f := fun v => (G.dist v O : ℝ))
          (fun v _ => Nat.cast_nonneg _) hv₀
      linarith
    have hlem : (t.cost : ℝ) ≥ 2 * D / u + u / 2 - 1 / (2 * u) := by
      rw [ServedTour.cost_eq]
      exact structure_lemma hconn t.walk hne t.served_ne_depot t.served_subset_support
    -- Exact algebraic identity from main.tex:336:
    -- 2D/u - 1/(2u) - 2D/k + u/(2k^2) = (2k(k - u)(2D - 1) + (k - u)^2) / (2 k^2 u) ≥ 0.
    have hZ_nonneg :
        2 * D / u - 1 / (2 * u) - 2 / (k : ℝ) * D + u / (2 * (k : ℝ) ^ 2) ≥ 0 := by
      have hid :
          2 * D / u - 1 / (2 * u) - 2 / (k : ℝ) * D + u / (2 * (k : ℝ) ^ 2) =
            (2 * (k : ℝ) * ((k : ℝ) - u) * (2 * D - 1) + ((k : ℝ) - u) ^ 2) /
              (2 * (k : ℝ) ^ 2 * u) := by
        field_simp
        ring
      rw [hid]
      have hnum : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) - u) * (2 * D - 1) + ((k : ℝ) - u) ^ 2 := by
        have hku : 0 ≤ (k : ℝ) - u := sub_nonneg.mpr hle_k
        have h2D : 0 ≤ 2 * D - 1 := by linarith
        positivity
      have hden : 0 < 2 * (k : ℝ) ^ 2 * u := by positivity
      exact div_nonneg hnum hden.le
    linarith
  -- Sum the per-tour inequalities over all tours in sol.tours.
  have hsum_ineq :
      (sol.tours.map fun t =>
        (2 / (k : ℝ)) * (∑ v ∈ t.served, (G.dist v O : ℝ)) +
          (t.served.card : ℝ) / 2 - (t.served.card : ℝ) / (2 * (k : ℝ) ^ 2)).sum ≤
        (sol.tours.map fun t => (t.cost : ℝ)).sum :=
    List.sum_le_sum fun t ht => htour t ht
  have hsum_lhs :
      (sol.tours.map fun t =>
        (2 / (k : ℝ)) * (∑ v ∈ t.served, (G.dist v O : ℝ)) +
          (t.served.card : ℝ) / 2 - (t.served.card : ℝ) / (2 * (k : ℝ) ^ 2)).sum =
        radiusCost G O k + ((terminals O).card : ℝ) / 2 -
          ((terminals O).card : ℝ) / (2 * (k : ℝ) ^ 2) := by
    have hsplit : ∀ L : List (ServedTour G O),
        (L.map fun t =>
          (2 / (k : ℝ)) * (∑ v ∈ t.served, (G.dist v O : ℝ)) +
            (t.served.card : ℝ) / 2 - (t.served.card : ℝ) / (2 * (k : ℝ) ^ 2)).sum =
          (2 / (k : ℝ)) * (L.map fun t => ∑ v ∈ t.served, (G.dist v O : ℝ)).sum +
            (L.map fun t => (t.served.card : ℝ)).sum / 2 -
            (L.map fun t => (t.served.card : ℝ)).sum / (2 * (k : ℝ) ^ 2) := by
      intro L
      induction L with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    rw [hsplit sol.tours, sol.sum_served (fun v => (G.dist v O : ℝ))]
    have hcard_real :
        (sol.tours.map fun t => (t.served.card : ℝ)).sum = ((terminals O).card : ℝ) := by
      have hnat := sol.sum_card_served
      rw [← hnat]
      clear * -
      induction sol.tours with
      | nil => simp
      | cons t rest ih => simp [ih]
    rw [hcard_real, radiusCost_eq]
  have hsum_rhs : (sol.tours.map fun t => (t.cost : ℝ)).sum = (sol.cost : ℝ) := by
    rw [FeasibleSolution.cost_eq]
    clear * -
    induction sol.tours with
    | nil => simp
    | cons t rest ih => simp [ih]
  rw [hsum_lhs, hsum_rhs] at hsum_ineq
  linarith

/-! ### Tight instance for the Structure Theorem (Figure 1, `main.tex:167-179`) -/

/-- The bouquet of $q$ cycles of length $k + 1$ sharing only the depot `none`
(Figure 1, `main.tex:167-179`). Vertices are `Option (Fin q × Fin k)` where `none` is the depot
and `some (c, i)` is the $i$-th terminal on cycle $c$. -/
def bouquetGraph (q k : ℕ) : SimpleGraph (Option (Fin q × Fin k)) where
  Adj u v :=
    match u, v with
    | none, some (_, i) => i.val = 0 ∨ i.val + 1 = k
    | some (_, i), none => i.val = 0 ∨ i.val + 1 = k
    | some (c₁, i₁), some (c₂, i₂) =>
        c₁ = c₂ ∧ (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val)
    | none, none => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp only at h ⊢
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro u h
    cases u with
    | none => exact h
    | some p => omega⟩

/-- Walk from the depot `none` along the start of cycle `c` up to position `i` (length `i + 1`). -/
private def bouquetWalkForward {q k : ℕ} (c : Fin q) :
    (i : ℕ) → (hi : i < k) → (bouquetGraph q k).Walk none (some (c, ⟨i, hi⟩))
  | 0, hi =>
    Walk.cons (show (bouquetGraph q k).Adj none (some (c, ⟨0, hi⟩)) from Or.inl rfl) Walk.nil
  | i + 1, hi =>
    (bouquetWalkForward c i (Nat.lt_of_succ_lt hi)).concat
      (show (bouquetGraph q k).Adj (some (c, ⟨i, Nat.lt_of_succ_lt hi⟩))
        (some (c, ⟨i + 1, hi⟩)) from ⟨rfl, Or.inl rfl⟩)

private theorem length_bouquetWalkForward {q k : ℕ} (c : Fin q) (i : ℕ) (hi : i < k) :
    (bouquetWalkForward c i hi).length = i + 1 := by
  induction i with
  | zero => simp [bouquetWalkForward]
  | succ i ih => simp [bouquetWalkForward, ih]

private theorem mem_support_bouquetWalkForward {q k : ℕ} (c : Fin q) (i : ℕ) (hi : i < k)
    (j : ℕ) (hj : j ≤ i) :
    some (c, ⟨j, Nat.lt_of_le_of_lt hj hi⟩) ∈ (bouquetWalkForward c i hi).support := by
  induction i with
  | zero =>
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    simp [bouquetWalkForward]
  | succ i ih =>
    simp only [bouquetWalkForward, Walk.support_concat, List.mem_append, List.mem_singleton]
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl (ih (Nat.lt_of_succ_lt hi) (Nat.le_of_lt_succ hlt))

/-- Walk from position `i` to the depot `none` along the end of cycle `c` (length `k - i`). -/
private def bouquetWalkBackward {q k : ℕ} (c : Fin q) :
    (d : ℕ) → (i : ℕ) → (hi : i < k) → (hd : k - i = d) →
      (bouquetGraph q k).Walk (some (c, ⟨i, hi⟩)) none
  | 0, _, hi, hd => absurd hd (by omega)
  | 1, i, hi, hd =>
    Walk.cons
      (show (bouquetGraph q k).Adj (some (c, ⟨i, hi⟩)) none from Or.inr (by dsimp; omega)) Walk.nil
  | d + 2, i, hi, hd =>
    Walk.cons
      (show (bouquetGraph q k).Adj (some (c, ⟨i, hi⟩)) (some (c, ⟨i + 1, by omega⟩)) from
        ⟨rfl, Or.inl rfl⟩)
      (bouquetWalkBackward c (d + 1) (i + 1) (by omega) (by omega))

private theorem length_bouquetWalkBackward {q k : ℕ} (c : Fin q) (d i : ℕ) (hi : i < k)
    (hd : k - i = d) :
    (bouquetWalkBackward c d i hi hd).length = d := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => simp [bouquetWalkBackward]
    | succ d =>
      simp only [bouquetWalkBackward, Walk.length_cons]
      rw [ih (i + 1) (by omega) (by omega)]

/-- Every bouquet graph `bouquetGraph q k` is connected. -/
theorem bouquetGraph_connected (q k : ℕ) : (bouquetGraph q k).Connected := by
  refine Connected.mk fun u v => ?_
  have hreach : ∀ x : Option (Fin q × Fin k), (bouquetGraph q k).Reachable none x := by
    intro x
    cases x with
    | none => exact Reachable.refl _
    | some p => exact ⟨bouquetWalkForward p.1 p.2.val p.2.isLt⟩
  exact (hreach u).symm.trans (hreach v)

/-- Distance from any terminal `some (c, i)` to the depot `none` in `bouquetGraph q k`. -/
theorem bouquetGraph_dist_depot {q k : ℕ} (c : Fin q) (i : Fin k) :
    (bouquetGraph q k).dist (some (c, i)) none = min (i.val + 1) (k - i.val) := by
  apply le_antisymm
  · rw [le_min_iff]
    refine ⟨?_, ?_⟩
    · have h1 := (bouquetGraph q k).dist_le (bouquetWalkForward c i.val i.isLt).reverse
      rw [Walk.length_reverse, length_bouquetWalkForward] at h1
      exact h1
    · have h2 := (bouquetGraph q k).dist_le (bouquetWalkBackward c (k - i.val) i.val i.isLt rfl)
      rw [length_bouquetWalkBackward] at h2
      exact h2
  · have hconn := bouquetGraph_connected q k
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (some (c, i)) none
    rw [← hp]
    -- Potential function φ(none) = 0, φ(some (_, j)) = min (j + 1) (k - j) is 1-Lipschitz.
    let φ : Option (Fin q × Fin k) → ℕ
      | none => 0
      | some (_, j) => min (j.val + 1) (k - j.val)
    have hstep : ∀ {u v : Option (Fin q × Fin k)},
        (bouquetGraph q k).Adj u v → φ u ≤ φ v + 1 := by
      intro u v hadj
      cases u with
      | none => simp [φ]
      | some p₁ =>
        cases v with
        | none =>
          simp only [bouquetGraph] at hadj
          simp only [φ]
          rcases hadj with h | h <;> omega
        | some p₂ =>
          simp only [bouquetGraph] at hadj
          simp only [φ]
          rcases hadj.2 with h | h <;> omega
    have hwalk : ∀ {u v : Option (Fin q × Fin k)} (w : (bouquetGraph q k).Walk u v),
        φ u ≤ φ v + w.length := by
      intro u v w
      induction w with
      | nil => simp
      | cons hadj rest ih =>
        have hs := hstep hadj
        simp only [Walk.length_cons]
        omega
    have h := hwalk p
    simp only [φ, zero_add] at h
    exact h

/-- **Tightness of the Structure Theorem (Figure 1, `main.tex:167-179`)**:
for any odd capacity $k = 2m + 1$ and $q \ge 1$ cycles (so $n = qk$ terminals), the bouquet
graph `bouquetGraph q k` satisfies
$$\mathrm{opt} = q(k + 1) = \mathrm{rad} + \frac{n}{2} - \frac{n}{2k^2}.$$ -/
theorem tight_instance_structure_theorem (q m : ℕ) (hq : 1 ≤ q) :
    let k := 2 * m + 1
    let G := bouquetGraph q k
    G.Connected ∧
      (terminals (none : Option (Fin q × Fin k))).card = q * k ∧
      radiusCost G none k =
        ((q * k : ℕ) : ℝ) / 2 + ((q * k : ℕ) : ℝ) / (k : ℝ) +
          ((q * k : ℕ) : ℝ) / (2 * (k : ℝ) ^ 2) ∧
      (opt G none k : ℝ) =
        radiusCost G none k + ((q * k : ℕ) : ℝ) / 2 -
          ((q * k : ℕ) : ℝ) / (2 * (k : ℝ) ^ 2) := by
  classical
  intro k G
  have hk_pos : 1 ≤ k := by omega
  have hconn : G.Connected := bouquetGraph_connected q k
  have hcard : (terminals (none : Option (Fin q × Fin k))).card = q * k := by
    have h := card_terminals (none : Option (Fin q × Fin k))
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] at h
    omega
  -- Compute ∑_{i : Fin k} min (i + 1) (k - i) = (m + 1) ^ 2.
  have hcycle_sum : ∑ i : Fin k, min (i.val + 1) (k - i.val) = (m + 1) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => min (i + 1) (k - i)) k]
    have hsplit :
        ∑ i ∈ Finset.range (2 * m + 1), min (i + 1) (2 * m + 1 - i) =
          (∑ i ∈ Finset.range (m + 1), (i + 1)) + ∑ i ∈ Finset.range m, (m - i) := by
      have h1 : 2 * m + 1 = (m + 1) + m := by omega
      rw [h1, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        omega
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        omega
    rw [show k = 2 * m + 1 from rfl, hsplit]
    have hs1 : ∀ r : ℕ, 2 * ∑ i ∈ Finset.range r, (i + 1) = r * (r + 1) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, Nat.mul_add, ih]
        ring
    have hs2 : ∀ r : ℕ, 2 * ∑ i ∈ Finset.range r, (r - i) = r * (r + 1) := by
      intro r
      have hrev := Finset.sum_range_reflect (fun i => i + 1) r
      have hcongr : ∑ i ∈ Finset.range r, (r - i) = ∑ i ∈ Finset.range r, (r - 1 - i + 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        omega
      rw [hcongr, hrev]
      exact hs1 r
    have hA := hs1 (m + 1)
    have hB := hs2 m
    nlinarith
  -- Compute radiusCost G none k.
  have hsum_all :
      ∑ v ∈ terminals (none : Option (Fin q × Fin k)), (G.dist v none : ℝ) =
        (q : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have hbij :
        ∑ v ∈ terminals (none : Option (Fin q × Fin k)), (G.dist v none : ℝ) =
          ∑ p : Fin q × Fin k, (G.dist (some p) none : ℝ) := by
      refine Finset.sum_nbij (fun v => match v with | none => (⟨0, hq⟩, ⟨0, hk_pos⟩) | some p => p)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        cases a with
        | none => simp at ha
        | some pa =>
          cases b with
          | none => simp at hb
          | some pb =>
            simp only at hab
            exact congrArg some hab
      · intro p _
        exact ⟨some p, by simp, rfl⟩
      · intro v hv
        cases v with
        | none => simp at hv
        | some p => rfl
    rw [hbij, Fintype.sum_prod_type]
    have hinner : ∀ c : Fin q, ∑ i : Fin k, (G.dist (some (c, i)) none : ℝ) =
        ((m + 1 : ℕ) : ℝ) ^ 2 := by
      intro c
      have h1 : ∀ i : Fin k, (G.dist (some (c, i)) none : ℝ) =
          ((min (i.val + 1) (k - i.val) : ℕ) : ℝ) := fun i =>
        congrArg Nat.cast (bouquetGraph_dist_depot c i)
      simp_rw [h1]
      rw [← Nat.cast_sum, hcycle_sum, Nat.cast_pow]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrad :
      radiusCost G none k =
        ((q * k : ℕ) : ℝ) / 2 + ((q * k : ℕ) : ℝ) / (k : ℝ) +
          ((q * k : ℕ) : ℝ) / (2 * (k : ℝ) ^ 2) := by
    rw [radiusCost_eq, hsum_all]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_cast : (k : ℝ) = 2 * (m : ℝ) + 1 := by
      dsimp [k]; push_cast; ring
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [Nat.cast_mul, hm1]
    field_simp
    rw [hk_cast]
    ring
  -- Construct the explicit feasible CVRP solution of cost q * (k + 1).
  let cycleTour : Fin q → ServedTour G none := fun c =>
    let w : G.Walk none none :=
      (bouquetWalkForward c (k - 1) (by omega)).concat
        (show G.Adj (some (c, ⟨k - 1, by omega⟩)) none from Or.inr (by dsimp; omega))
    { walk := w
      served := (Finset.univ : Finset (Fin k)).image fun i => some (c, i)
      served_ne_depot := by
        intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact Option.some_ne_none _
      served_subset_support := by
        intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        simp only [w, Walk.support_concat, List.mem_append, List.mem_singleton]
        exact Or.inl (mem_support_bouquetWalkForward c (k - 1) (by omega) i.val
          (Nat.le_sub_one_of_lt i.isLt)) }
  let sol : FeasibleSolution G none k :=
    { tours := (List.finRange q).map cycleTour
      card_served_le := by
        intro t ht
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
        refine (Finset.card_image_le).trans ?_
        simp
      pairwise_disjoint := by
        rw [List.pairwise_map]
        refine (List.nodup_finRange q).imp fun {c₁ c₂} hne => ?_
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hv₁
        obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hv₂
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        exact hne heq.1.symm
      covers_all := by
        intro v hv
        cases v with
        | none => exact absurd rfl hv
        | some p =>
          refine ⟨cycleTour p.1, List.mem_map_of_mem (List.mem_finRange p.1), ?_⟩
          exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩ }
  have hsol_cost : sol.cost = q * (k + 1) := by
    rw [FeasibleSolution.cost_eq]
    have htour_cost : ∀ c : Fin q, (cycleTour c).cost = k + 1 := by
      intro c
      rw [ServedTour.cost_eq]
      simp only [cycleTour, Walk.length_concat, length_bouquetWalkForward]
      omega
    have hmap : sol.tours.map ServedTour.cost = (List.finRange q).map (fun _ => k + 1) := by
      simp [sol, List.map_map, Function.comp_def, htour_cost]
    rw [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  have hupper : (opt G none k : ℝ) ≤ (q : ℝ) * ((k : ℝ) + 1) := by
    have h1 : (opt G none k : ℝ) ≤ (sol.cost : ℝ) := Nat.cast_le.mpr (opt_le_cost sol)
    rw [hsol_cost] at h1
    push_cast at h1
    exact h1
  have hlower := structure_theorem hconn none hk_pos
  rw [hcard] at hlower
  have hrhs_eq :
      radiusCost G none k + ((q * k : ℕ) : ℝ) / 2 - ((q * k : ℕ) : ℝ) / (2 * (k : ℝ) ^ 2) =
        (q : ℝ) * ((k : ℝ) + 1) := by
    rw [hrad, Nat.cast_mul]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  refine ⟨hconn, hcard, hrad, ?_⟩
  linarith

end Papers.arxiv_2210_09806
