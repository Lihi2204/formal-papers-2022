module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Balko, Marian Poljak, "On
   off-diagonal ordered Ramsey numbers of nested matchings", arXiv:2201.07637,
   https://arxiv.org/abs/2201.07637, DOI: https://doi.org/10.1016/j.disc.2022.113223. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrderedGraph.NestedMatching
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.Finset.Sort

/-!
# Off-Diagonal Ordered Ramsey Numbers of Nested Matchings

Formalization of the off-diagonal ordered Ramsey results for nested matchings versus complete
graphs from Balko and Poljak, *On off-diagonal ordered Ramsey numbers of nested matchings*,
`arXiv:2201.07637` (`main.tex`, lines 168–263, 371–385, 403–496,
and 600–665), proved under standard Lean axioms.

## Main declarations

- **General consecutive-clique lower bound**:
  `Papers.arxiv_2201_07637.le_orderedRamseyNumber₂_nestedMatchingGraph_top`.
- **Upper bounds for `K₃`**:
  `Papers.arxiv_2201_07637.orderedRamseyNumber₂_nestedMatchingGraph_top_three_le`,
  `Papers.arxiv_2201_07637.three_add_sqrt_five_mul_add_one_lt`,
  `Papers.arxiv_2201_07637.orderedRamseyNumber₂_nestedMatchingGraph_top_three_upper_bounds`.
- **Rohatgi's bounds and conjecture ( & )**:
  `Papers.arxiv_2201_07637.orderedRamseyNumber₂_nestedMatchingGraph_one_top_three`,
  `Papers.arxiv_2201_07637.orderedRamseyNumber₂_nestedMatchingGraph_top_three_rohatgi`,
  `Papers.arxiv_2201_07637.RohatgiNestedMatchingConjecture`.
- **Exact formula for `NM₂`**:
  `Papers.arxiv_2201_07637.orderedRamseyNumber₂_nestedMatchingGraph_two_top`,
  `Papers.arxiv_2201_07637.orderedRamseyNumber₂_nestedMatchingGraph_two_top_three`.
- **Linear-growth bounds and asymptotic equivalence**:
  `Papers.arxiv_2201_07637.orderedRamseyNumber₂_nestedMatchingGraph_top_succ_bounds`,
  `Papers.arxiv_2201_07637.isTheta_orderedRamseyNumber₂_nestedMatchingGraph_top`.
- **Open problem for `NM₃`**:
  `Papers.arxiv_2201_07637.NestedMatchingThreeProblem`.

## Source correspondence

Source: `main.tex` (`arXiv:2201.07637`, lines 168–263, 371–385,
403–496, 600–665):
- Lemma , Lemma , and Lemma
  are formalized in `PaperLib.Combinatorics.OrderedGraph.NestedMatching`
  (`orderedTuranNumber_nestedMatchingGraph`, `orderedFree_nestedMatchingGraph_of_route_cover`,
  `IsQueueGraph.colorable_three`) and re-exported here via `public import`.
- Proposition  (lines 170–174):
  `orderedRamseyNumber₂_nestedMatchingGraph_one_top_three` and
  `orderedRamseyNumber₂_nestedMatchingGraph_top_three_rohatgi`.
- Conjecture  (lines 178–182): `RohatgiNestedMatchingConjecture`.
- Theorem  (lines 216–220 and 485–495):
  `orderedRamseyNumber₂_nestedMatchingGraph_top_three_le`,
  `three_add_sqrt_five_mul_add_one_lt`, and
  `orderedRamseyNumber₂_nestedMatchingGraph_top_three_upper_bounds`.
- Theorem  (lines 250–253 and 603–621):
  `orderedRamseyNumber₂_nestedMatchingGraph_two_top` and
  `orderedRamseyNumber₂_nestedMatchingGraph_two_top_three`.
- Theorem  (lines 257–261 and 642–663):
  `orderedRamseyNumber₂_nestedMatchingGraph_top_succ_bounds` and
  `isTheta_orderedRamseyNumber₂_nestedMatchingGraph_top`.
- Problem  (lines 380–383): `NestedMatchingThreeProblem`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2201_07637

/-! ### 1. General consecutive-clique lower bound -/

section ConsecutiveCliqueLowerBound

private lemma isOrderedContained_top_of_finset {N k : ℕ} {H : SimpleGraph (Fin N)}
    {S : Finset (Fin N)} (hcard : k ≤ #S)
    (hadj : ∀ ⦃u v : Fin N⦄, u ∈ S → v ∈ S → u ≠ v → H.Adj u v) :
    (⊤ : SimpleGraph (Fin k)) ⊑ₒ H := by
  let e := S.orderEmbOfFin rfl
  refine ⟨OrderedCopy.ofStrictMono (fun i : Fin k ↦ e ⟨i.1, by omega⟩)
    (fun i j hij ↦ e.strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hij))) fun {i j} hij ↦ ?_⟩
  have hi : (⟨i.1, by omega⟩ : Fin #S) ≠ ⟨j.1, by omega⟩ := fun h ↦
    hij (Fin.ext (Fin.mk.inj h))
  exact hadj (Finset.orderEmbOfFin_mem S rfl _) (Finset.orderEmbOfFin_mem S rfl _)
    (e.injective.ne hi)

/-- Consecutive-clique lower bound for nested matchings versus complete graphs: for all
`1 ≤ m` and `1 ≤ n`, `(2 * m - 1) * (n - 1) + 1 ≤ OR(NM_m^<, K_n^<)`. -/
theorem le_orderedRamseyNumber₂_nestedMatchingGraph_top {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (2 * m - 1) * (n - 1) + 1 ≤
      orderedRamseyNumber₂ (nestedMatchingGraph m) (⊤ : SimpleGraph (Fin n)) := by
  refine Nat.succ_le_of_lt (lt_orderedRamseyNumber₂_iff.mpr ?_)
  rw [isOrderedRamsey₂_top_iff_compl]; push Not
  let b := 2 * m - 1
  have hb : 0 < b := by dsimp [b]; omega
  let G : SimpleGraph (Fin (b * (n - 1))) :=
    SimpleGraph.mk (fun u v ↦ u ≠ v ∧ u.1 / b = v.1 / b)
      ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ h.1 rfl⟩
  refine ⟨G, fun ⟨φ⟩ ↦ ?_, fun ⟨ψ⟩ ↦ ?_⟩
  · let u₀ : Fin (2 * m) := ⟨0, by omega⟩
    let v₀ : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    have hadj : (nestedMatchingGraph m).Adj u₀ v₀ :=
      nestedMatchingGraph_adj_iff_add.mpr (by dsimp [u₀, v₀]; omega)
    have hdiv : (φ u₀).1 / b = (φ v₀).1 / b := (φ.map_adj hadj).2
    have hgap := strictMono_fin_add_sub_le φ.strictMono (x := u₀) (y := v₀)
      (by change (0 : ℕ) ≤ 2 * m - 1; omega)
    dsimp [u₀, v₀] at hgap
    have hle : ((φ u₀).1 + b) / b ≤ (φ v₀).1 / b := Nat.div_le_div_right (by dsimp [b]; omega)
    rw [Nat.add_div_right _ hb, hdiv] at hle; omega
  · let f : Fin n → Fin (n - 1) := fun i ↦ ⟨(ψ i).1 / b, Nat.div_lt_of_lt_mul (ψ i).isLt⟩
    have hinj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      have hadj : Gᶜ.Adj (ψ i) (ψ j) := ψ.map_adj hne
      rw [compl_adj] at hadj
      exact hadj.2 ⟨hadj.1, congrArg Fin.val hij⟩
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard; omega

end ConsecutiveCliqueLowerBound

/-! ### 2. Improved upper bound for `K₃` and Rohatgi's bounds -/

section TriangleBounds

private lemma card_edgeFinset_add_compl {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    #G.edgeFinset + #Gᶜ.edgeFinset = N.choose 2 := by
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := Finset.disjoint_left.mpr fun e h₁ h₂ ↦ by
    induction e using Sym2.ind with | _ u v => exact (mem_edgeFinset.mp h₂).2 (mem_edgeFinset.mp h₁)
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin N)).edgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      exact ⟨fun hc ↦ hc.elim (fun ha ↦ ha.ne) (fun ha ↦ ha.1),
        fun hne ↦ (em (G.Adj u v)).imp id fun hna ↦ ⟨hne, hna⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

private lemma two_mul_choose_two_eq (N : ℕ) : 2 * N.choose 2 = N * (N - 1) := by
  rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self N).two_dvd]

/-- For every `n ≥ 1`, `OR(NM_n^<, K_3^<) ≤ (3 + √5) * n + 1`. -/
theorem orderedRamseyNumber₂_nestedMatchingGraph_top_three_le {n : ℕ} (hn : 1 ≤ n) :
    (orderedRamseyNumber₂ (nestedMatchingGraph n) (⊤ : SimpleGraph (Fin 3)) : ℝ) ≤
      (3 + Real.sqrt 5) * (n : ℝ) + 1 := by
  set M := orderedRamseyNumber₂ (nestedMatchingGraph n) (⊤ : SimpleGraph (Fin 3))
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · rw [hM0, Nat.cast_zero]; positivity
  set N := M - 1
  have hM_eq : (M : ℝ) = (N : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hMpos).symm
  rw [hM_eq]; suffices hN_le : (N : ℝ) ≤ (3 + Real.sqrt 5) * (n : ℝ) by linarith
  by_cases hN : N < 2 * n
  · have hN_real : (N : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hN
    have hsqrt : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith
  push Not at hN
  have hltM : N < M := Nat.sub_lt hMpos zero_lt_one
  rw [lt_orderedRamseyNumber₂_iff, isOrderedRamsey₂_top_iff_compl] at hltM; push Not at hltM
  obtain ⟨G, hG_red, hG_blue⟩ := hltM
  classical
  have hdeg : ∀ v : Fin N, Gᶜ.degree v < 2 * n := fun v ↦ by
    by_contra! hge
    rw [← card_neighborFinset_eq_degree] at hge
    have hadj_G : ∀ ⦃x y : Fin N⦄,
        x ∈ Gᶜ.neighborFinset v → y ∈ Gᶜ.neighborFinset v → x ≠ y → G.Adj x y :=
      fun {x y} hx hy hne ↦ by
        by_contra hna
        have hvc : Gᶜ.Adj v x := (Gᶜ.mem_neighborFinset v x).mp hx
        have hwc : Gᶜ.Adj v y := (Gᶜ.mem_neighborFinset v y).mp hy
        have hxy : Gᶜ.Adj x y := ⟨hne, hna⟩
        let f : Fin 3 → Fin N := ![v, x, y]
        have hinj : Function.Injective f := fun i j hij ↦ by
          fin_cases i <;> fin_cases j
          exacts [rfl, absurd hij hvc.ne, absurd hij hwc.ne, absurd hij.symm hvc.ne, rfl,
            absurd hij hne, absurd hij.symm hwc.ne, absurd hij.symm hne, rfl]
        have hf_adj : ∀ {i j : Fin 3}, (⊤ : SimpleGraph (Fin 3)).Adj i j → Gᶜ.Adj (f i) (f j) :=
          fun {i j} hij ↦ by
            fin_cases i <;> fin_cases j
            exacts [absurd rfl hij, hvc, hwc, hvc.symm, absurd rfl hij, hxy, hwc.symm, hxy.symm,
              absurd rfl hij]
        exact hG_blue (isOrderedContained_top_iff_isContained.mpr ⟨⟨⟨f, hf_adj⟩, hinj⟩⟩)
    exact hG_red ((isOrderedContained_top_of_finset hge hadj_G).mono_left le_top)
  have hblue_edges : 2 * #Gᶜ.edgeFinset ≤ 2 * n * N := by
    calc 2 * #Gᶜ.edgeFinset
        = ∑ v : Fin N, Gᶜ.degree v := Gᶜ.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _ : Fin N, (2 * n - 1) := Finset.sum_le_sum fun v _ ↦ by have hv := hdeg v; omega
      _ = N * (2 * n - 1) := by simp
      _ ≤ 2 * n * N := by rw [mul_comm N (2 * n - 1)]; exact Nat.mul_le_mul_right N (by omega)
  have hred_edges : #G.edgeFinset ≤ (n - 1) * (2 * N - 2 * n + 1) := by
    have hle := card_edgeFinset_le_orderedTuranNumber hG_red
    rwa [orderedTuranNumber_nestedMatchingGraph hn hN] at hle
  have hsum : N * (N - 1) ≤ 2 * ((n - 1) * (2 * N - 2 * n + 1)) + 2 * n * N := by
    have h := card_edgeFinset_add_compl G
    have h2 := two_mul_choose_two_eq N
    omega
  have hsumR : (N : ℝ) * ((N : ℝ) - 1) ≤
      2 * (((n : ℝ) - 1) * (2 * (N : ℝ) - 2 * (n : ℝ) + 1)) + 2 * (n : ℝ) * (N : ℝ) := by
    have hZ : (N : ℤ) * ((N : ℤ) - 1) ≤
        2 * (((n : ℤ) - 1) * (2 * (N : ℤ) - 2 * (n : ℤ) + 1)) + 2 * (n : ℤ) * (N : ℤ) := by
      zify [hn, show 1 ≤ N by omega, show 2 * n ≤ 2 * N by omega] at hsum; exact hsum
    exact_mod_cast hZ
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (2 * (N : ℝ) - (6 * (n : ℝ) - 3)) ^ 2 < (2 * Real.sqrt 5 * (n : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    nlinarith
  have hlt : 2 * (N : ℝ) - (6 * (n : ℝ) - 3) < 2 * Real.sqrt 5 * (n : ℝ) := by
    by_contra! hge
    have h0 : 0 ≤ 2 * Real.sqrt 5 * (n : ℝ) := by positivity
    have hnsq : (2 * Real.sqrt 5 * (n : ℝ)) ^ 2 ≤ (2 * (N : ℝ) - (6 * (n : ℝ) - 3)) ^ 2 := by
      nlinarith
    linarith
  linarith

/-- Strict numerical bound `(3 + √5) * n + 1 < 5.3 * n + 1` for `1 ≤ n`. -/
theorem three_add_sqrt_five_mul_add_one_lt {n : ℕ} (hn : 1 ≤ n) :
    (3 + Real.sqrt 5) * (n : ℝ) + 1 < (5.3 : ℝ) * (n : ℝ) + 1 := by
  have hsqrt : Real.sqrt 5 < 2.3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Combined upper bounds `OR(NM_n^<, K_3^<) ≤ (3 + √5) * n + 1 < 5.3 * n + 1` for `1 ≤ n`. -/
theorem orderedRamseyNumber₂_nestedMatchingGraph_top_three_upper_bounds {n : ℕ} (hn : 1 ≤ n) :
    (orderedRamseyNumber₂ (nestedMatchingGraph n) (⊤ : SimpleGraph (Fin 3)) : ℝ) ≤
        (3 + Real.sqrt 5) * (n : ℝ) + 1 ∧
      (3 + Real.sqrt 5) * (n : ℝ) + 1 < (5.3 : ℝ) * (n : ℝ) + 1 :=
  ⟨orderedRamseyNumber₂_nestedMatchingGraph_top_three_le hn,
    three_add_sqrt_five_mul_add_one_lt hn⟩

/-- Exact small evaluation: `OR(NM_1^<, K_3^<) = 3`. -/
theorem orderedRamseyNumber₂_nestedMatchingGraph_one_top_three :
    orderedRamseyNumber₂ (nestedMatchingGraph 1) (⊤ : SimpleGraph (Fin 3)) = 3 := by
  rw [nestedMatchingGraph_one_eq_top]
  exact (orderedRamseyNumber₂_top_eq_cliqueRamsey 2 3).trans (cliqueRamsey_two_left (by decide))

/-- Rohatgi's two-sided linear bounds: `4 * n - 1 ≤ OR(NM_n^<, K_3^<) ≤ 6 * n` for `1 ≤ n`. -/
theorem orderedRamseyNumber₂_nestedMatchingGraph_top_three_rohatgi {n : ℕ} (hn : 1 ≤ n) :
    4 * n - 1 ≤ orderedRamseyNumber₂ (nestedMatchingGraph n) (⊤ : SimpleGraph (Fin 3)) ∧
      orderedRamseyNumber₂ (nestedMatchingGraph n) (⊤ : SimpleGraph (Fin 3)) ≤ 6 * n := by
  refine ⟨?_, ?_⟩
  · have hlo := le_orderedRamseyNumber₂_nestedMatchingGraph_top hn (by decide : 1 ≤ 3)
    omega
  · have hup := orderedRamseyNumber₂_nestedMatchingGraph_top_three_upper_bounds hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hltR :
        (orderedRamseyNumber₂ (nestedMatchingGraph n) (⊤ : SimpleGraph (Fin 3)) : ℝ) <
          ((6 * n + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hlt : orderedRamseyNumber₂ (nestedMatchingGraph n) (⊤ : SimpleGraph (Fin 3)) < 6 * n + 1 :=
      by exact_mod_cast hltR
    omega

/-- Rohatgi's conjecture that `OR(NM_n^<, K_3^<) = 4 * n - 1` for every `n ≥ 1`. -/
def RohatgiNestedMatchingConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    orderedRamseyNumber₂ (nestedMatchingGraph n) (⊤ : SimpleGraph (Fin 3)) = 4 * n - 1

end TriangleBounds

/-! ### 3. Exact ordered Ramsey formula for `NM₂` -/

section NestedMatchingTwo

/-- Exact ordered Ramsey formula for `NM_2^<` versus `K_n^<`: for every `1 ≤ n`,
`OR(NM_2^<, K_n^<) = 3 * n - 2`. -/
@[simp]
theorem orderedRamseyNumber₂_nestedMatchingGraph_two_top {n : ℕ} (hn : 1 ≤ n) :
    orderedRamseyNumber₂ (nestedMatchingGraph 2) (⊤ : SimpleGraph (Fin n)) = 3 * n - 2 := by
  apply le_antisymm
  · rw [orderedRamseyNumber₂_le_iff, isOrderedRamsey₂_top_iff_compl]
    intro G; classical
    by_contra hno; rw [not_or] at hno
    have hq : IsQueueGraph 1 G := isQueueGraph_iff.mpr hno.1
    obtain ⟨c⟩ := hq.colorable_three
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin (3 * n - 2))))
      (t := (Finset.univ : Finset (Fin 3))) (f := c) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hex : ∃ i : Fin 3, n ≤ #(Finset.univ.filter (fun v : Fin (3 * n - 2) ↦ c v = i)) := by
      by_contra! hlt
      have hsum : 3 * n - 2 ≤ ∑ _ : Fin 3, (n - 1) := by
        rw [hpart]; exact Finset.sum_le_sum fun i _ ↦ by have hi' := hlt i; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      omega
    obtain ⟨i, hi⟩ := hex
    let S := Finset.univ.filter (fun v : Fin (3 * n - 2) ↦ c v = i)
    have hadj : ∀ ⦃u v : Fin (3 * n - 2)⦄, u ∈ S → v ∈ S → u ≠ v → Gᶜ.Adj u v :=
      fun {u v} hu hv hne ↦ ⟨hne, fun huv ↦
        c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)⟩
    exact hno.2 (isOrderedContained_top_of_finset hi hadj)
  · have hlo := le_orderedRamseyNumber₂_nestedMatchingGraph_top (by decide : 1 ≤ 2) hn
    omega

/-- Special case `OR(NM_2^<, K_3^<) = 7`. -/
theorem orderedRamseyNumber₂_nestedMatchingGraph_two_top_three :
    orderedRamseyNumber₂ (nestedMatchingGraph 2) (⊤ : SimpleGraph (Fin 3)) = 7 := by
  rw [orderedRamseyNumber₂_nestedMatchingGraph_two_top (by decide)]

end NestedMatchingTwo

/-! ### 4. Linear-growth bounds and `Θ(m * n)` asymptotic equivalence -/

section LinearAsymptotics

/-- Two-sided linear bounds for `NM_m^<` versus `K_{n+1}^<`: for all `1 ≤ m` and `1 ≤ n`,
`(2 * m - 1) * n + 1 ≤ OR(NM_m^<, K_{n+1}^<) ≤ 4 * m * n`. -/
theorem orderedRamseyNumber₂_nestedMatchingGraph_top_succ_bounds {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (2 * m - 1) * n + 1 ≤
        orderedRamseyNumber₂ (nestedMatchingGraph m) (⊤ : SimpleGraph (Fin (n + 1))) ∧
      orderedRamseyNumber₂ (nestedMatchingGraph m) (⊤ : SimpleGraph (Fin (n + 1))) ≤ 4 * m * n := by
  refine ⟨?_, ?_⟩
  · simpa using le_orderedRamseyNumber₂_nestedMatchingGraph_top hm (Nat.le_add_left 1 n)
  · set N := 4 * m * n
    have hN : 2 * m ≤ N := by dsimp [N]; nlinarith
    refine orderedRamseyNumber₂_le_of_orderedTuranNumber_add_lt ?_
    have hred : orderedTuranNumber N (nestedMatchingGraph m) = (m - 1) * (2 * N - 2 * m + 1) :=
      orderedTuranNumber_nestedMatchingGraph hm hN
    have hblue : orderedTuranNumber N (⊤ : SimpleGraph (Fin (n + 1))) ≤ turanNumber N n := by
      rw [orderedTuranNumber_top_eq_extremalNumber, ← Fintype.card_fin N, extremalNumber_le_iff]
      intro G _ hfree
      simpa only [Fintype.card_fin] using (cliqueFree_iff_free_top_fin.mpr hfree).card_edgeFinset_le
    have hmul_blue : 2 * n * turanNumber N n ≤ (n - 1) * N ^ 2 := mul_turanNumber_le
    have hmul_lt : 2 * n * ((m - 1) * (2 * N - 2 * m + 1)) + (n - 1) * N ^ 2 <
        n * (N * (N - 1)) := by
      zify [hm, hn, hN, show 1 ≤ N by omega, show 2 * m ≤ 2 * N by omega]
      have hquad : 0 < 2 * (m : ℤ) ^ 2 + 6 * (m : ℤ) * (n : ℤ) - 3 * (m : ℤ) + 1 := by nlinarith
      have hpos : 0 < 2 * (n : ℤ) *
          (2 * (m : ℤ) ^ 2 + 6 * (m : ℤ) * (n : ℤ) - 3 * (m : ℤ) + 1) := by nlinarith
      have hid : (n : ℤ) * ((N : ℤ) * ((N : ℤ) - 1)) -
          (2 * (n : ℤ) * (((m : ℤ) - 1) * (2 * (N : ℤ) - 2 * (m : ℤ) + 1)) +
            ((n : ℤ) - 1) * (N : ℤ) ^ 2) =
          2 * (n : ℤ) * (2 * (m : ℤ) ^ 2 + 6 * (m : ℤ) * (n : ℤ) - 3 * (m : ℤ) + 1) := by
        dsimp [N]; ring
      linarith
    have hsum_lt : 2 * n * (orderedTuranNumber N (nestedMatchingGraph m) +
        orderedTuranNumber N (⊤ : SimpleGraph (Fin (n + 1)))) < 2 * n * N.choose 2 := by
      calc 2 * n * (orderedTuranNumber N (nestedMatchingGraph m) +
              orderedTuranNumber N (⊤ : SimpleGraph (Fin (n + 1))))
          = 2 * n * ((m - 1) * (2 * N - 2 * m + 1)) +
              2 * n * orderedTuranNumber N (⊤ : SimpleGraph (Fin (n + 1))) := by
            rw [hred, mul_add]
        _ ≤ 2 * n * ((m - 1) * (2 * N - 2 * m + 1)) + 2 * n * turanNumber N n :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hblue) _
        _ ≤ 2 * n * ((m - 1) * (2 * N - 2 * m + 1)) + (n - 1) * N ^ 2 :=
            Nat.add_le_add_left hmul_blue _
        _ < n * (N * (N - 1)) := hmul_lt
        _ = 2 * n * N.choose 2 := by rw [← two_mul_choose_two_eq N]; ring
    exact Nat.lt_of_mul_lt_mul_left hsum_lt

/-- Asymptotic growth rate of off-diagonal ordered Ramsey numbers of nested matchings:
`OR(NM_m^<, K_{n+1}^<) = Θ(m * n)` along `Filter.atTop` on `ℕ × ℕ`. -/
theorem isTheta_orderedRamseyNumber₂_nestedMatchingGraph_top :
    (fun p : ℕ × ℕ ↦
        (orderedRamseyNumber₂ (nestedMatchingGraph p.1) (⊤ : SimpleGraph (Fin (p.2 + 1))) : ℝ))
      =Θ[Filter.atTop] (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ)) := by
  refine Asymptotics.IsBigO.antisymm (Asymptotics.IsBigO.of_bound 4 ?_)
    (Asymptotics.IsBigO.of_bound' ?_)
  · refine (Filter.eventually_ge_atTop (1, 1)).mono fun p hp ↦ ?_
    have hup : orderedRamseyNumber₂ (nestedMatchingGraph p.1) (⊤ : SimpleGraph (Fin (p.2 + 1))) ≤
        4 * p.1 * p.2 := (orderedRamseyNumber₂_nestedMatchingGraph_top_succ_bounds hp.1 hp.2).2
    have hupR :
        (orderedRamseyNumber₂ (nestedMatchingGraph p.1) (⊤ : SimpleGraph (Fin (p.2 + 1))) : ℝ) ≤
          4 * ((p.1 : ℝ) * (p.2 : ℝ)) := by
      have h' : ((orderedRamseyNumber₂ (nestedMatchingGraph p.1)
          (⊤ : SimpleGraph (Fin (p.2 + 1))) : ℕ) : ℝ) ≤ ((4 * p.1 * p.2 : ℕ) : ℝ) := by
        exact_mod_cast hup
      push_cast at h'; linarith
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] using hupR
  · refine (Filter.eventually_ge_atTop (1, 1)).mono fun p hp ↦ ?_
    have hlo := (orderedRamseyNumber₂_nestedMatchingGraph_top_succ_bounds hp.1 hp.2).1
    have hm_le : p.1 ≤ 2 * p.1 - 1 := by have hp1 := hp.1; omega
    have hleN : p.1 * p.2 ≤
        orderedRamseyNumber₂ (nestedMatchingGraph p.1) (⊤ : SimpleGraph (Fin (p.2 + 1))) :=
      ((Nat.mul_le_mul_right p.2 hm_le).trans (Nat.le_succ _)).trans hlo
    have hleR : (p.1 : ℝ) * (p.2 : ℝ) ≤
        (orderedRamseyNumber₂ (nestedMatchingGraph p.1) (⊤ : SimpleGraph (Fin (p.2 + 1))) : ℝ) := by
      exact_mod_cast hleN
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] using hleR

/-- Open problem for `NM_3^<`: does `OR(NM_3^<, K_n^<) = 5 * n - 4` hold for every `n ≥ 1`? -/
def NestedMatchingThreeProblem : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    orderedRamseyNumber₂ (nestedMatchingGraph 3) (⊤ : SimpleGraph (Fin n)) = 5 * n - 4

end LinearAsymptotics

end Papers.arxiv_2201_07637
