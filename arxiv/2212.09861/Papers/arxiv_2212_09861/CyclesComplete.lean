module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith,
   "Extending Grundy domination to $k$-Grundy domination", arXiv:2212.09861,
   https://arxiv.org/abs/2212.09861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.KGrundy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2212_09861.DegreeBounds
public import Papers.arxiv_2212_09861.KForcing
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Exact $k$-Grundy Domination Numbers for Cycles and Complete Graphs

Formalization under standard Lean axioms of Section 4, Subsections 4.1 and 4.2 of Rebekah
Herrman and Stephen G. Z. Smith, *Extending Grundy domination to $k$-Grundy domination*
(`arXiv:2212.09861`), computing all four $k$-Grundy domination numbers on $n$-cycles $C_n$ at
$k = 2$ ($n \ge 3$) and on complete graphs $K_n$ for $1 \le k \le n - 1$.

## Main declarations

- **Cycles at $k = 2$ (`subsec:cycle`)**: `kGrundyDominationNumber_two_cycleGraph`,
  `kLGrundyDominationNumber_two_cycleGraph`, `kZGrundyDominationNumber_two_cycleGraph`,
  `kTGrundyDominationNumber_two_cycleGraph`, `thm_cycles_two`, and the sharpness edge witness
  `cycleGraph_two_kGrundyDominationNumber_two` at $n = 2$.
- **Complete graphs (`subsec:complete`)**: `kGrundyDominationNumber_top`,
  `kZGrundyDominationNumber_top`, `kTGrundyDominationNumber_top`, `kLGrundyDominationNumber_top`,
  `kGrundyDominationNumber_top_fin`, `kLGrundyDominationNumber_top_fin`,
  `kZGrundyDominationNumber_top_fin`, `kTGrundyDominationNumber_top_fin`, `thm_complete_graphs`,
  `prop_comparison_tight_top`, `kZGrundyDominationNumber_add_kForcingNumber_top`, the
  comparison-tightness remark `complete_graphs_comparison_tight`, and the boundary edge checks
  `top_fin_three_kLGrundyDominationNumber_zero` ($k = 0$) and
  `top_fin_two_kLGrundyDominationNumber_two` ($k = n$).

## Source correspondence

Formalizes `Main.tex`:
- Subsection 4.1 (Theorem 4.1): exact $2$-Grundy domination numbers of $C_n$ for $n \ge 3$,
  together with the $n = 2$ sharpness check ($\delta(C_2) = 1 < 2$).
- Subsection 4.2 (Theorem 4.2): exact $k$-Grundy domination numbers of $K_n$ for
  $1 \le k \le n - 1$, the comparison-tightness remark from Section 2, and boundary checks
  confirming the standing condition $1 \le k$ and upper bound $k \le n - 1$.
-/

@[expose] public section

namespace Papers.arxiv_2212_09861

open SimpleGraph

/-! ### 1. Cycle Graphs at k = 2 -/

section CycleGraphs

private lemma fin_add_one_val_of_lt {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n)
    (ha : a.1 + 1 < n) : (a + 1).1 = a.1 + 1 := by
  have h1 : (1 : Fin n).1 = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt ha]

private lemma fin_add_one_last {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (⟨n - 1, by omega⟩ + 1 : Fin n) = ⟨0, by omega⟩ := by
  apply Fin.ext
  have h1 : (1 : Fin n).1 = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  rw [Fin.val_add, h1, show n - 1 + 1 = n by omega, Nat.mod_self]

private lemma ncard_lt_two_of_empty {α : Type*} {s : Set α}
    (hs : ∀ x, x ∉ s) : s.ncard < 2 := by
  have hempty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr hs
  rw [hempty, Set.ncard_empty]
  decide

private lemma ncard_lt_two_of_subset_singleton {α : Type*} [Finite α] {s : Set α} (a : α)
    (hs : ∀ x ∈ s, x = a) : s.ncard < 2 := by
  have hsub : s ⊆ {a} := fun x hx ↦ Set.mem_singleton_iff.mpr (hs x hx)
  exact lt_of_le_of_lt ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
    (Set.ncard_singleton a)) (by decide)

private lemma cycleGraph_isRegularOfDegree {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact fun _ ↦ cycleGraph_degree_three_le

private lemma cycleGraph_minDegree {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).minDegree = 2 := by
  have : NeZero n := ⟨by omega⟩
  exact (cycleGraph_isRegularOfDegree hn).minDegree_eq

private lemma isKZGrundySeq_two_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ∃ S : List (Fin n), (cycleGraph n).IsKZGrundySeq 2 S ∧ S.length = n - 1 := by
  have : NeZero n := ⟨by omega⟩
  let f : Fin (n - 1) → Fin n := fun i ↦ ⟨i.1, by omega⟩
  let S : List (Fin n) := (List.finRange (n - 1)).map f
  have hfinj : Function.Injective f := fun a b hab ↦
    Fin.ext (by simpa [f] using congrArg (Fin.val : Fin n → ℕ) hab)
  have hnd : S.Nodup := (List.nodup_finRange (n - 1)).map hfinj
  have hlen : S.length = n - 1 := by simp [S]
  refine ⟨S, (isKZGrundySeq_iff (cycleGraph n) 2 S).mpr ⟨hnd, fun i ↦ ?_⟩, hlen⟩
  have hi_lt : i.1 < n - 1 := by simpa [hlen] using i.2
  have hSi : S[i].1 = i.1 := by simp [S, f]
  by_cases hi : i.1 < n - 2
  · let w : Fin n := ⟨i.1 + 1, by omega⟩
    have hwv : w.1 = i.1 + 1 := rfl
    have hSw : S[i] + 1 = w := Fin.ext (by
      rw [fin_add_one_val_of_lt hn S[i] (by omega), hwv, hSi])
    have hw_adj : w ∈ (cycleGraph n).neighborSet S[i] := by
      rw [mem_neighborSet, ← hSw]
      exact TauCeti.cycleGraph_adj_add_one hn S[i]
    refine ⟨w, (mem_kZGrundyFootprint_iff ..).mpr ⟨hw_adj, ncard_lt_two_of_empty fun j hj ↦ ?_⟩⟩
    have hj_lt : j.1 < i.1 := hj.1
    have hSj : S[j].1 = j.1 := by simp [S, f]
    rcases (mem_closedNeighborSet (cycleGraph n) S[j] w).mp hj.2 with heq | hadj
    · have hval := congrArg Fin.val heq
      omega
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
      · have hval := congrArg Fin.val h1
        rw [fin_add_one_val_of_lt hn S[j] (by omega)] at hval
        omega
      · have hval := congrArg Fin.val h2
        rw [fin_add_one_val_of_lt hn w (by omega)] at hval
        omega
  · have hieq : i.1 = n - 2 := by omega
    let w : Fin n := ⟨n - 1, by omega⟩
    have hw : w = ⟨n - 1, by omega⟩ := rfl
    have hwv : w.1 = n - 1 := rfl
    have hSw : S[i] + 1 = w := Fin.ext (by
      rw [fin_add_one_val_of_lt hn S[i] (by omega), hwv, hSi, hieq]
      omega)
    have hw_adj : w ∈ (cycleGraph n).neighborSet S[i] := by
      rw [mem_neighborSet, ← hSw]
      exact TauCeti.cycleGraph_adj_add_one hn S[i]
    let j₀ : Fin S.length := ⟨0, by rw [hlen]; omega⟩
    refine ⟨w, (mem_kZGrundyFootprint_iff ..).mpr
      ⟨hw_adj, ncard_lt_two_of_subset_singleton j₀ fun j hj ↦ ?_⟩⟩
    have hj_lt : j.1 < n - 2 := by
      have : j.1 < i.1 := hj.1
      omega
    have hSj : S[j].1 = j.1 := by simp [S, f]
    apply Fin.ext
    rcases (mem_closedNeighborSet (cycleGraph n) S[j] w).mp hj.2 with heq | hadj
    · have hval := congrArg Fin.val heq
      omega
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
      · have hval := congrArg Fin.val h1
        rw [fin_add_one_val_of_lt hn S[j] (by omega)] at hval
        omega
      · have hval := congrArg Fin.val h2
        rw [hw, fin_add_one_last hn, hSj] at hval
        exact hval

private lemma isKTGrundySeq_two_finRange_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsKTGrundySeq 2 (List.finRange n) := by
  have : NeZero n := ⟨by omega⟩
  let S : List (Fin n) := List.finRange n
  have hlen : S.length = n := List.length_finRange
  refine (isKTGrundySeq_iff (cycleGraph n) 2 S).mpr ⟨List.nodup_finRange n, fun i ↦ ?_⟩
  have hi_lt : i.1 < n := by simpa [hlen] using i.2
  have hSi : S[i].1 = i.1 := by simp [S]
  by_cases hi1 : i.1 < n - 2
  · let w : Fin n := ⟨i.1 + 1, by omega⟩
    have hwv : w.1 = i.1 + 1 := rfl
    have hSw : S[i] + 1 = w := Fin.ext (by
      rw [fin_add_one_val_of_lt hn S[i] (by omega), hwv, hSi])
    have hw_adj : w ∈ (cycleGraph n).neighborSet S[i] := by
      rw [mem_neighborSet, ← hSw]
      exact TauCeti.cycleGraph_adj_add_one hn S[i]
    refine ⟨w, (mem_kTGrundyFootprint_iff ..).mpr ⟨hw_adj, ncard_lt_two_of_empty fun j hj ↦ ?_⟩⟩
    have hj_lt : j.1 < i.1 := hj.1
    have hSj : S[j].1 = j.1 := by simp [S]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hj.2 with h1 | h2
    · have hval := congrArg Fin.val h1
      rw [fin_add_one_val_of_lt hn S[j] (by omega)] at hval
      omega
    · have hval := congrArg Fin.val h2
      rw [fin_add_one_val_of_lt hn w (by omega)] at hval
      omega
  · by_cases hi2 : i.1 = n - 2
    · let w : Fin n := ⟨n - 3, by omega⟩
      have hwv : w.1 = n - 3 := rfl
      have hwS : w + 1 = S[i] := Fin.ext (by
        rw [fin_add_one_val_of_lt hn w (by omega), hwv, hSi, hi2]
        omega)
      have hw_adj : w ∈ (cycleGraph n).neighborSet S[i] := by
        rw [mem_neighborSet, ← hwS]
        exact (TauCeti.cycleGraph_adj_add_one hn w).symm
      let j₀ : Fin S.length := ⟨n - 4, by rw [hlen]; omega⟩
      refine ⟨w, (mem_kTGrundyFootprint_iff ..).mpr
        ⟨hw_adj, ncard_lt_two_of_subset_singleton j₀ fun j hj ↦ ?_⟩⟩
      have hj_lt : j.1 < n - 2 := by
        have : j.1 < i.1 := hj.1
        omega
      have hSj : S[j].1 = j.1 := by simp [S]
      apply Fin.ext
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hj.2 with h1 | h2
      · have hval := congrArg Fin.val h1
        rw [fin_add_one_val_of_lt hn S[j] (by omega)] at hval
        dsimp [j₀]
        omega
      · have hval := congrArg Fin.val h2
        rw [fin_add_one_val_of_lt hn w (by omega)] at hval
        omega
    · have hieq : i.1 = n - 1 := by omega
      let w : Fin n := ⟨0, by omega⟩
      have hwv : w.1 = 0 := rfl
      have hSi_last : S[i] = ⟨n - 1, by omega⟩ := Fin.ext (by rw [hSi, hieq])
      have hSw : S[i] + 1 = w := by
        rw [hSi_last]
        exact fin_add_one_last hn
      have hw_adj : w ∈ (cycleGraph n).neighborSet S[i] := by
        rw [mem_neighborSet, ← hSw]
        exact TauCeti.cycleGraph_adj_add_one hn S[i]
      let j₀ : Fin S.length := ⟨1, by rw [hlen]; omega⟩
      refine ⟨w, (mem_kTGrundyFootprint_iff ..).mpr
        ⟨hw_adj, ncard_lt_two_of_subset_singleton j₀ fun j hj ↦ ?_⟩⟩
      have hj_lt : j.1 < n - 1 := by
        have : j.1 < i.1 := hj.1
        omega
      have hSj : S[j].1 = j.1 := by simp [S]
      apply Fin.ext
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hj.2 with h1 | h2
      · have hval := congrArg Fin.val h1
        rw [fin_add_one_val_of_lt hn S[j] (by omega)] at hval
        omega
      · have hval := congrArg Fin.val h2
        rw [fin_add_one_val_of_lt hn w (by omega)] at hval
        dsimp [j₀]
        omega

/-- For every cycle $C_n$ on $n \ge 3$ vertices, $\gamma_{\mathrm{gr}}^2(C_n) = n - 1$. -/
theorem kGrundyDominationNumber_two_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).kGrundyDominationNumber 2 = n - 1 := by
  have : NeZero n := ⟨by omega⟩
  have hle : (cycleGraph n).kGrundyDominationNumber 2 ≤ n - 1 := by
    have hup := kGrundyDominationNumber_le_card_sub_minDegree_add_sub_one
      (cycleGraph n) (k := 2) (by decide) (by rw [cycleGraph_minDegree hn])
    rw [cycleGraph_minDegree hn, Fintype.card_fin] at hup
    omega
  obtain ⟨S, hS, hlen⟩ := isKZGrundySeq_two_cycleGraph hn
  have hge : n - 1 ≤ (cycleGraph n).kGrundyDominationNumber 2 :=
    hlen ▸ hS.isKGrundySeq.length_le_kGrundyDominationNumber
  exact le_antisymm hle hge

/-- For every cycle $C_n$ on $n \ge 3$ vertices, $\gamma_{\mathrm{gr}}^{L, 2}(C_n) = n$. -/
theorem kLGrundyDominationNumber_two_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).kLGrundyDominationNumber 2 = n := by
  have hle : (cycleGraph n).kLGrundyDominationNumber 2 ≤ n := by
    simpa [Fintype.card_fin] using (cycleGraph n).kLGrundyDominationNumber_le_card 2
  have hge : n ≤ (cycleGraph n).kLGrundyDominationNumber 2 := by
    simpa [List.length_finRange] using
      (isKTGrundySeq_two_finRange_cycleGraph hn).isKLGrundySeq.length_le_kLGrundyDominationNumber
  exact le_antisymm hle hge

/-- For every cycle $C_n$ on $n \ge 3$ vertices, $\gamma_{\mathrm{gr}}^{Z, 2}(C_n) = n - 1$. -/
theorem kZGrundyDominationNumber_two_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).kZGrundyDominationNumber 2 = n - 1 := by
  have hle : (cycleGraph n).kZGrundyDominationNumber 2 ≤ n - 1 :=
    ((cycleGraph n).kZGrundyDominationNumber_le_kGrundyDominationNumber 2).trans_eq
      (kGrundyDominationNumber_two_cycleGraph hn)
  obtain ⟨S, hS, hlen⟩ := isKZGrundySeq_two_cycleGraph hn
  have hge : n - 1 ≤ (cycleGraph n).kZGrundyDominationNumber 2 :=
    hlen ▸ hS.length_le_kZGrundyDominationNumber
  exact le_antisymm hle hge

/-- For every cycle $C_n$ on $n \ge 3$ vertices, $\gamma_{\mathrm{gr}}^{t, 2}(C_n) = n$. -/
theorem kTGrundyDominationNumber_two_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).kTGrundyDominationNumber 2 = n := by
  have hle : (cycleGraph n).kTGrundyDominationNumber 2 ≤ n :=
    ((cycleGraph n).kTGrundyDominationNumber_le_kLGrundyDominationNumber 2).trans_eq
      (kLGrundyDominationNumber_two_cycleGraph hn)
  have hge : n ≤ (cycleGraph n).kTGrundyDominationNumber 2 := by
    simpa [List.length_finRange] using
      (isKTGrundySeq_two_finRange_cycleGraph hn).length_le_kTGrundyDominationNumber
  exact le_antisymm hle hge

/-- Combined $2$-Grundy domination evaluations on every cycle $C_n$ with $n \ge 3$:
$\gamma_{\mathrm{gr}}^2(C_n) = n - 1$, $\gamma_{\mathrm{gr}}^{L, 2}(C_n) = n$,
$\gamma_{\mathrm{gr}}^{Z, 2}(C_n) = n - 1$, and $\gamma_{\mathrm{gr}}^{t, 2}(C_n) = n$. -/
theorem thm_cycles_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).kGrundyDominationNumber 2 = n - 1 ∧
      (cycleGraph n).kLGrundyDominationNumber 2 = n ∧
      (cycleGraph n).kZGrundyDominationNumber 2 = n - 1 ∧
      (cycleGraph n).kTGrundyDominationNumber 2 = n :=
  ⟨kGrundyDominationNumber_two_cycleGraph hn, kLGrundyDominationNumber_two_cycleGraph hn,
    kZGrundyDominationNumber_two_cycleGraph hn, kTGrundyDominationNumber_two_cycleGraph hn⟩

/-- Sharpness witness for $3 \le n$: `cycleGraph 2` equals $K_2$ with minimum degree $1 < 2$, and
$\gamma_{\mathrm{gr}}^2(C_2) = \gamma_{\mathrm{gr}}^{Z, 2}(C_2) = 2 \ne 2 - 1$. -/
theorem cycleGraph_two_kGrundyDominationNumber_two :
    (cycleGraph 2).minDegree = 1 ∧
      (cycleGraph 2).kGrundyDominationNumber 2 = 2 ∧
      (cycleGraph 2).kGrundyDominationNumber 2 ≠ 2 - 1 ∧
      (cycleGraph 2).kZGrundyDominationNumber 2 = 2 ∧
      (cycleGraph 2).kZGrundyDominationNumber 2 ≠ 2 - 1 := by
  have htop : cycleGraph 2 = ⊤ := cycleGraph_two_eq_top
  have hreg : (cycleGraph 2).IsRegularOfDegree 1 := fun v ↦ by
    rw [cycleGraph_degree_two_le]
    fin_cases v <;> decide
  have hmin : (cycleGraph 2).minDegree = 1 := hreg.minDegree_eq
  have hseq : (cycleGraph 2).IsKZGrundySeq 2 [0, 1] := by
    refine (isKZGrundySeq_iff (cycleGraph 2) 2 [0, 1]).mpr ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · refine ⟨1, (mem_kZGrundyFootprint_iff ..).mpr
        ⟨by rw [htop, mem_neighborSet, top_adj]; decide,
          ncard_lt_two_of_empty fun j hj ↦ absurd hj.1 (Fin.not_lt_zero j)⟩⟩
    · refine ⟨0, (mem_kZGrundyFootprint_iff ..).mpr
        ⟨by rw [htop, mem_neighborSet, top_adj]; decide,
          ncard_lt_two_of_subset_singleton ⟨0, by decide⟩ fun j hj ↦ ?_⟩⟩
      exact Fin.ext (Nat.lt_one_iff.mp hj.1)
  have hg2 : (cycleGraph 2).kGrundyDominationNumber 2 = 2 :=
    le_antisymm (by simpa using (cycleGraph 2).kGrundyDominationNumber_le_card 2)
      hseq.isKGrundySeq.length_le_kGrundyDominationNumber
  have hz2 : (cycleGraph 2).kZGrundyDominationNumber 2 = 2 :=
    le_antisymm (by simpa using (cycleGraph 2).kZGrundyDominationNumber_le_card 2)
      hseq.length_le_kZGrundyDominationNumber
  exact ⟨hmin, hg2, by omega, hz2, by omega⟩

end CycleGraphs

/-! ### 2. Complete Graphs -/

section CompleteGraphs

variable {V : Type*}

/-- Every complete graph on at least `k + 1` vertices (`1 ≤ k`) has
$\gamma_{\mathrm{gr}}^k(K_V) = k$. -/
theorem kGrundyDominationNumber_top [Finite V] {k : ℕ} (hk : 1 ≤ k) (hkV : k < Nat.card V) :
    (⊤ : SimpleGraph V).kGrundyDominationNumber k = k := by
  classical
  let _ := Fintype.ofFinite V
  have : Nonempty V := Nat.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k) hkV) |>.1
  have hle : (⊤ : SimpleGraph V).kGrundyDominationNumber k ≤ k := by
    have hreg := IsRegularOfDegree.top (V := V)
    have hup := isRegularOfDegree_kGrundyDominationNumber_le hreg hk
      (by rw [← Nat.card_eq_fintype_card]; omega)
    rw [← Nat.card_eq_fintype_card] at hup; omega
  have hge : k ≤ (⊤ : SimpleGraph V).kGrundyDominationNumber k := by
    have hlow := natCard_sub_kForcingNumber_le_kZGrundyDominationNumber (⊤ : SimpleGraph V) k
    rw [kForcingNumber_top hk hkV] at hlow
    have hcmp := (⊤ : SimpleGraph V).kZGrundyDominationNumber_le_kGrundyDominationNumber k
    omega
  exact le_antisymm hle hge

/-- Every complete graph on at least `k + 1` vertices (`1 ≤ k`) has
$\gamma_{\mathrm{gr}}^{Z, k}(K_V) = k$. -/
theorem kZGrundyDominationNumber_top [Finite V] {k : ℕ} (hk : 1 ≤ k) (hkV : k < Nat.card V) :
    (⊤ : SimpleGraph V).kZGrundyDominationNumber k = k := by
  refine le_antisymm (((⊤ : SimpleGraph V).kZGrundyDominationNumber_le_kGrundyDominationNumber k
      ).trans_eq (kGrundyDominationNumber_top hk hkV)) ?_
  have hlow := natCard_sub_kForcingNumber_le_kZGrundyDominationNumber (⊤ : SimpleGraph V) k
  rw [kForcingNumber_top hk hkV] at hlow; omega

/-- Every complete graph on at least `k + 1` vertices (`1 ≤ k`) has
$\gamma_{\mathrm{gr}}^{t, k}(K_V) = k + 1$. -/
theorem kTGrundyDominationNumber_top [Finite V] {k : ℕ} (hk : 1 ≤ k) (hkV : k < Nat.card V) :
    (⊤ : SimpleGraph V).kTGrundyDominationNumber k = k + 1 := by
  classical
  let _ := Fintype.ofFinite V
  have : Nonempty V := Nat.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k) hkV) |>.1
  have hle : (⊤ : SimpleGraph V).kTGrundyDominationNumber k ≤ k + 1 := by
    have hreg := IsRegularOfDegree.top (V := V)
    have hup := isRegularOfDegree_kLGrundyDominationNumber_le hreg k
    have hcmp := (⊤ : SimpleGraph V).kTGrundyDominationNumber_le_kLGrundyDominationNumber k
    rw [← Nat.card_eq_fintype_card] at hup; omega
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  have hn : Nat.card V = n := by rw [Nat.card_congr e, Nat.card_fin]
  let f : Fin (k + 1) → V := fun i ↦ e.symm ⟨i.1, by omega⟩
  have hfinj : Function.Injective f := fun i j hij ↦
    Fin.ext (by have := congrArg Fin.val (e.symm.injective hij); simpa using this)
  let S : List V := (List.finRange (k + 1)).map f
  have hS : (⊤ : SimpleGraph V).IsKTGrundySeq k S := by
    refine ⟨(List.nodup_finRange (k + 1)).map hfinj, fun i ↦ ?_⟩
    have hi : i.1 < k + 1 := by simpa [S] using i.2
    by_cases hi0 : i.1 = 0
    · refine ⟨f ⟨1, by omega⟩, (mem_kTGrundyFootprint_iff ..).mpr ⟨?_, ?_⟩⟩
      · rw [mem_neighborSet, top_adj]
        have hget : S[i] = f ⟨i.1, hi⟩ := by simp [S]
        rw [hget]
        exact hfinj.ne fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
      · have hemp : ({j : Fin S.length | j < i ∧
            f ⟨1, by omega⟩ ∈ (⊤ : SimpleGraph V).neighborSet S[j]}).ncard = 0 :=
          (Set.ncard_eq_zero (Set.toFinite _)).mpr (by
            ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hj; exfalso; change j.1 < i.1 at hj; omega)
        omega
    · refine ⟨f ⟨0, by omega⟩, (mem_kTGrundyFootprint_iff ..).mpr ⟨?_, ?_⟩⟩
      · rw [mem_neighborSet, top_adj]
        have hget : S[i] = f ⟨i.1, hi⟩ := by simp [S]
        rw [hget]
        exact hfinj.ne fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
      · let A := {j : Fin S.length | j < i ∧
            f ⟨0, by omega⟩ ∈ (⊤ : SimpleGraph V).neighborSet S[j]}
        have hsub : Fin.val '' A ⊆ (Finset.Ico 1 i.1 : Set ℕ) := by
          rintro _ ⟨j, ⟨hji, hjadj⟩, rfl⟩
          have hj0 : j.1 ≠ 0 := fun h0 ↦ by
            have hjlt : j.1 < k + 1 := by simpa [S] using j.2
            have hget : S[j] = f ⟨0, by omega⟩ := by
              have hs : S[j] = f ⟨j.1, hjlt⟩ := by simp [S]
              rw [hs]; congr 1; exact Fin.ext h0
            rw [hget] at hjadj; exact (⊤ : SimpleGraph V).loopless.irrefl _ hjadj
          exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj0, hji⟩
        calc
          A.ncard = (Fin.val '' A).ncard := (Set.ncard_image_of_injective A Fin.val_injective).symm
          _ ≤ (Finset.Ico 1 i.1 : Set ℕ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = (Finset.Ico 1 i.1).card := Set.ncard_coe_finset _
          _ = i.1 - 1 := Nat.card_Ico 1 i.1
          _ < k := by omega
  have hge := hS.length_le_kTGrundyDominationNumber
  simp only [S, List.length_map, List.length_finRange] at hge
  exact le_antisymm hle hge

/-- Every complete graph on at least `k + 1` vertices (`1 ≤ k`) has
$\gamma_{\mathrm{gr}}^{L, k}(K_V) = k + 1$. -/
theorem kLGrundyDominationNumber_top [Finite V] {k : ℕ} (hk : 1 ≤ k) (hkV : k < Nat.card V) :
    (⊤ : SimpleGraph V).kLGrundyDominationNumber k = k + 1 := by
  classical
  let _ := Fintype.ofFinite V
  have : Nonempty V := Nat.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k) hkV) |>.1
  have hle : (⊤ : SimpleGraph V).kLGrundyDominationNumber k ≤ k + 1 := by
    have hup := isRegularOfDegree_kLGrundyDominationNumber_le (IsRegularOfDegree.top (V := V)) k
    rw [← Nat.card_eq_fintype_card] at hup; omega
  have hge : k + 1 ≤ (⊤ : SimpleGraph V).kLGrundyDominationNumber k := by
    rw [← kTGrundyDominationNumber_top hk hkV]
    exact (⊤ : SimpleGraph V).kTGrundyDominationNumber_le_kLGrundyDominationNumber k
  exact le_antisymm hle hge

/-- For $1 \le k \le n - 1$, $\gamma_{\mathrm{gr}}^k(K_n) = k$. -/
theorem kGrundyDominationNumber_top_fin {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    (⊤ : SimpleGraph (Fin n)).kGrundyDominationNumber k = k :=
  kGrundyDominationNumber_top hk (by rw [Nat.card_fin]; omega)

/-- For $1 \le k \le n - 1$, $\gamma_{\mathrm{gr}}^{L, k}(K_n) = k + 1$. -/
theorem kLGrundyDominationNumber_top_fin {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    (⊤ : SimpleGraph (Fin n)).kLGrundyDominationNumber k = k + 1 :=
  kLGrundyDominationNumber_top hk (by rw [Nat.card_fin]; omega)

/-- For $1 \le k \le n - 1$, $\gamma_{\mathrm{gr}}^{Z, k}(K_n) = k$. -/
theorem kZGrundyDominationNumber_top_fin {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    (⊤ : SimpleGraph (Fin n)).kZGrundyDominationNumber k = k :=
  kZGrundyDominationNumber_top hk (by rw [Nat.card_fin]; omega)

/-- For $1 \le k \le n - 1$, $\gamma_{\mathrm{gr}}^{t, k}(K_n) = k + 1$. -/
theorem kTGrundyDominationNumber_top_fin {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    (⊤ : SimpleGraph (Fin n)).kTGrundyDominationNumber k = k + 1 :=
  kTGrundyDominationNumber_top hk (by rw [Nat.card_fin]; omega)

/-- Combined $k$-Grundy domination evaluations on every complete graph $K_n$ with
$1 \le k \le n - 1$:
$\gamma_{\mathrm{gr}}^k(K_n) = k$, $\gamma_{\mathrm{gr}}^{L, k}(K_n) = k + 1$,
$\gamma_{\mathrm{gr}}^{Z, k}(K_n) = k$, and $\gamma_{\mathrm{gr}}^{t, k}(K_n) = k + 1$. -/
theorem thm_complete_graphs {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    (⊤ : SimpleGraph (Fin n)).kGrundyDominationNumber k = k ∧
      (⊤ : SimpleGraph (Fin n)).kLGrundyDominationNumber k = k + 1 ∧
      (⊤ : SimpleGraph (Fin n)).kZGrundyDominationNumber k = k ∧
      (⊤ : SimpleGraph (Fin n)).kTGrundyDominationNumber k = k + 1 :=
  ⟨kGrundyDominationNumber_top_fin hk hkn, kLGrundyDominationNumber_top_fin hk hkn,
    kZGrundyDominationNumber_top_fin hk hkn, kTGrundyDominationNumber_top_fin hk hkn⟩

/-- Simultaneous tightness of the comparison inequalities on complete graphs $K_V$ with
$1 \le k < |V|$:
$\gamma_{\mathrm{gr}}^{Z, k}(K_V) = \gamma_{\mathrm{gr}}^k(K_V) =$
$\gamma_{\mathrm{gr}}^{L, k}(K_V) - 1$ and
$\gamma_{\mathrm{gr}}^{t, k}(K_V) = \gamma_{\mathrm{gr}}^{L, k}(K_V)$. -/
theorem prop_comparison_tight_top [Fintype V] {k : ℕ} (hk : 1 ≤ k) (hkV : k < Fintype.card V) :
    (⊤ : SimpleGraph V).kZGrundyDominationNumber k =
        (⊤ : SimpleGraph V).kGrundyDominationNumber k ∧
      (⊤ : SimpleGraph V).kGrundyDominationNumber k =
        (⊤ : SimpleGraph V).kLGrundyDominationNumber k - 1 ∧
      (⊤ : SimpleGraph V).kTGrundyDominationNumber k =
        (⊤ : SimpleGraph V).kLGrundyDominationNumber k := by
  have hkV' : k < Nat.card V := by simpa [Nat.card_eq_fintype_card] using hkV
  rw [kZGrundyDominationNumber_top hk hkV', kGrundyDominationNumber_top hk hkV',
    kTGrundyDominationNumber_top hk hkV', kLGrundyDominationNumber_top hk hkV']
  omega

/-- Equality holds in `thm_relation_to_kforcing` on every complete graph with `1 ≤ k < |V|`. -/
theorem kZGrundyDominationNumber_add_kForcingNumber_top [Finite V] {k : ℕ}
    (hk : 1 ≤ k) (hkV : k < Nat.card V) :
    (⊤ : SimpleGraph V).kZGrundyDominationNumber k + (⊤ : SimpleGraph V).kForcingNumber k =
      Nat.card V := by
  rw [kZGrundyDominationNumber_top hk hkV, kForcingNumber_top hk hkV]
  omega

/-- Tightness of the comparison inequalities on complete graphs for $1 \le k < n$:
$\gamma_{\mathrm{gr}}^{t, k}(K_n) = \gamma_{\mathrm{gr}}^{L, k}(K_n)$ and
$\gamma_{\mathrm{gr}}^k(K_n) = \gamma_{\mathrm{gr}}^{L, k}(K_n) - 1$. -/
theorem complete_graphs_comparison_tight {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (⊤ : SimpleGraph (Fin n)).kTGrundyDominationNumber k =
        (⊤ : SimpleGraph (Fin n)).kLGrundyDominationNumber k ∧
      (⊤ : SimpleGraph (Fin n)).kGrundyDominationNumber k =
        (⊤ : SimpleGraph (Fin n)).kLGrundyDominationNumber k - 1 := by
  have hkn' : k ≤ n - 1 := by omega
  rw [kTGrundyDominationNumber_top_fin hk hkn', kLGrundyDominationNumber_top_fin hk hkn',
    kGrundyDominationNumber_top_fin hk hkn']
  omega

/-- Edge check confirming the standing $1 \le k$ hypothesis: at $k = 0$ on $K_3$,
$\gamma_{\mathrm{gr}}^{L, 0}(K_3) = 0 \ne 0 + 1$. -/
theorem top_fin_three_kLGrundyDominationNumber_zero :
    (⊤ : SimpleGraph (Fin 3)).kLGrundyDominationNumber 0 = 0 ∧
      (⊤ : SimpleGraph (Fin 3)).kLGrundyDominationNumber 0 ≠ 0 + 1 := by
  have h0 : (⊤ : SimpleGraph (Fin 3)).kLGrundyDominationNumber 0 = 0 :=
    (⊤ : SimpleGraph (Fin 3)).kLGrundyDominationNumber_zero
  exact ⟨h0, by omega⟩

/-- Edge check confirming the upper bound $k \le n - 1$: at $k = n = 2$ on $K_2$,
$\gamma_{\mathrm{gr}}^{L, 2}(K_2) = 2 \ne 2 + 1$. -/
theorem top_fin_two_kLGrundyDominationNumber_two :
    (⊤ : SimpleGraph (Fin 2)).kLGrundyDominationNumber 2 = 2 ∧
      (⊤ : SimpleGraph (Fin 2)).kLGrundyDominationNumber 2 ≠ 2 + 1 := by
  have h2 : (⊤ : SimpleGraph (Fin 2)).kLGrundyDominationNumber 2 = 2 := by
    have hseq : (⊤ : SimpleGraph (Fin 2)).IsKLGrundySeq 2 [0, 1] := by
      refine (isKLGrundySeq_iff (⊤ : SimpleGraph (Fin 2)) 2 [0, 1]).mpr ⟨by decide, fun i ↦ ?_⟩
      fin_cases i <;> dsimp
      · refine ⟨0, (mem_kLGrundyFootprint_iff ..).mpr
          ⟨(⊤ : SimpleGraph (Fin 2)).self_mem_closedNeighborSet 0,
            ncard_lt_two_of_empty fun j hj ↦ absurd hj.1 (Fin.not_lt_zero j)⟩⟩
      · refine ⟨0, (mem_kLGrundyFootprint_iff ..).mpr
          ⟨by rw [mem_closedNeighborSet, top_adj]; right; decide,
            ncard_lt_two_of_subset_singleton ⟨0, by decide⟩ fun j hj ↦ ?_⟩⟩
        exact Fin.ext (Nat.lt_one_iff.mp hj.1)
    exact le_antisymm (by simpa using (⊤ : SimpleGraph (Fin 2)).kLGrundyDominationNumber_le_card 2)
      hseq.length_le_kLGrundyDominationNumber
  exact ⟨h2, by omega⟩

end CompleteGraphs

end Papers.arxiv_2212_09861
