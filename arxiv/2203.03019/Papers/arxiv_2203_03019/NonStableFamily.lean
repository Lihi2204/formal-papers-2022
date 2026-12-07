module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Daneshpajouh, "A counterexample
   to a conjecture on the chromatic number of r-stable Kneser hypergraphs", arXiv:2203.03019 (v2),
   https://arxiv.org/abs/2203.03019. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03019.Defs

/-!
# Colorability Defect of `nonStableTwoHypergraph` and Disproof of Frick's Conjecture

This module proves the modular `r`-colorability defect formula for the first counterexample
hypergraph `nonStableTwoHypergraph n r` (`\mathcal{F}(n, r)` on `Fin n`) and derives the disproof
of Frick's `r`-stable Kneser hypergraph conjecture (`FrickStableKneserConjecture`) under standard
Lean axioms.

Specifically, we establish:
1. **Sliding-`r`-window periodicity and residue-class coloring**: in any proper `r`-coloring
   `c : Fin n → Fin r` of `nonStableTwoHypergraph n r`, vertices at distance `r` receive the same
   color (`c ⟨x + r, _⟩ = c ⟨x, _⟩`), forcing `c ⟨l * r + j, _⟩ = c ⟨j, _⟩`. Conversely, for
   `1 ≤ r`, deleting the remainder suffix `{x : Fin n | (n / r) * r ≤ x.val}` of cardinality `n % r`
   leaves `{0, ..., (n / r) * r - 1}`, on which `x ↦ ⟨x.val % r, _⟩` is a proper `r`-coloring; for
   `n ≤ r`, `nonStableTwoHypergraph n r` is already `r`-colorable with defect `0`.
2. **Exact modular colorability defect**: for all `2 ≤ r` and `r ≤ n`, every color fiber of a
   proper `r`-coloring of `(nonStableTwoHypergraph n r).deleteVertices S` is `r`-stable on `Fin n`
   of cardinality at most `n / r`, giving `(nonStableTwoHypergraph n r).colorabilityDefect r =
   n % r`. In particular, `nonStableTwoHypergraph n r` is `r`-colorable iff `r ∣ n`, and has
   `r`-colorability defect `1` when `n = k * r + 1` (`1 ≤ k`).
3. **Disproof of Frick's conjecture**: since `E((nonStableTwoHypergraph n r).sStableSub r) = ∅`,
   `FrickStableKneserBound r (nonStableTwoHypergraph n r)` holds iff `r ∣ n` (`2 ≤ r ≤ n`),
   failing whenever `¬ r ∣ n` (Footnote 1) and in particular for `n = k * r + 1` (`1 ≤ k`).
   Instantiating at `r = 3`, `n = 4` (`k = 1`) refutes `FrickStableKneserConjecture`.
4. **Concrete intended-domain checks**: joint verification at `(r = 3, n = 4)` and `(r = 3, n = 8)`.

## Main declarations

- **Sliding-`r`-window periodicity and upper bounds**:
  `isProperColoring_nonStableTwoHypergraph_periodic`,
  `isProperColoring_nonStableTwoHypergraph_mul_add`,
  `not_colorable_nonStableTwoHypergraph_mul_add_one`,
  `deleteVertices_suffix_nonStableTwoHypergraph_colorable`,
  `colorabilityDefect_nonStableTwoHypergraph_le_mod`,
  `colorable_nonStableTwoHypergraph_of_le`,
  `colorabilityDefect_nonStableTwoHypergraph_of_le`.
- **Exact modular defect and `n = k * r + 1` evaluation**:
  `colorabilityDefect_nonStableTwoHypergraph`,
  `colorable_nonStableTwoHypergraph_iff_dvd`,
  `colorabilityDefect_nonStableTwoHypergraph_mul_add_one`,
  `colorabilityDefect_nonStableTwoHypergraph_of_eq_mul_add_one`.
- **Characterization and disproof of Frick's conjecture**:
  `frickStableKneserBound_nonStableTwoHypergraph_iff`,
  `not_frickStableKneserBound_nonStableTwoHypergraph_of_not_dvd`,
  `not_frickStableKneserBound_nonStableTwoHypergraph_of_eq_mul_add_one`,
  `not_frickStableKneserConjecture`.
- **Intended-domain checks**:
  `nonStableTwoHypergraph_four_three_counterexample`,
  `nonStableTwoHypergraph_eight_three_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2203.03019v2`):
  - Section 2 first proposition (`lines 138–141`):
    `colorabilityDefect_nonStableTwoHypergraph_of_eq_mul_add_one`,
    `colorabilityDefect_nonStableTwoHypergraph_mul_add_one`.
  - Section 2 sliding-`r`-window periodicity and residue-class coloring proof (`lines 142–144`):
    `isProperColoring_nonStableTwoHypergraph_periodic`,
    `isProperColoring_nonStableTwoHypergraph_mul_add`,
    `not_colorable_nonStableTwoHypergraph_mul_add_one`,
    `deleteVertices_suffix_nonStableTwoHypergraph_colorable`,
    `colorabilityDefect_nonStableTwoHypergraph_le_mod`.
  - Section 2 Footnote 1 generalization to `n ≥ r` with `r ∤ n` (`line 145`):
    `colorabilityDefect_nonStableTwoHypergraph`,
    `colorable_nonStableTwoHypergraph_iff_dvd`,
    `frickStableKneserBound_nonStableTwoHypergraph_iff`,
    `not_frickStableKneserBound_nonStableTwoHypergraph_of_not_dvd`,
    `nonStableTwoHypergraph_eight_three_counterexample`.
  - Section 1 & 2 main disproof (`lines 132` and `145–146`):
    `not_frickStableKneserBound_nonStableTwoHypergraph_of_eq_mul_add_one`,
    `not_frickStableKneserConjecture`,
    `nonStableTwoHypergraph_four_three_counterexample`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_03019

open Hypergraph
open scoped Finset Hypergraph

/-! ### 1. Sliding-`r`-Window Periodicity and Residue-Class Coloring -/

section SlidingWindowAndColorings

private lemma ne_of_isProperColoring_nonStableTwoHypergraph {n r : ℕ} {c : Fin n → Fin r}
    (hc : (nonStableTwoHypergraph n r).IsProperColoring c) {u v : Fin n}
    (hmem : ({u, v} : Set (Fin n)) ∈ E(nonStableTwoHypergraph n r)) : c u ≠ c v := by
  obtain ⟨a, ha, b, hb, hne⟩ := hc {u, v} hmem
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [(hne rfl).elim, hne, hne.symm, (hne rfl).elim]

private lemma isSStable_pair_of_mod_eq {n r : ℕ} {u v : Fin n} (huv : u ≠ v)
    (hu : u.val < (n / r) * r) (hv : v.val < (n / r) * r) (hmod : u.val % r = v.val % r) :
    ({u, v} : Set (Fin n)).IsSStable r := by
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    simp [hr0] at hu
  suffices aux : ∀ {a b : Fin n}, a.val < b.val → a.val < (n / r) * r → b.val < (n / r) * r →
      a.val % r = b.val % r → r ≤ b.val - a.val ∧ b.val - a.val + r ≤ n by
    rw [Set.isSStable_pair_iff huv]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · obtain ⟨hlo, hhi⟩ := aux hlt hu hv hmod
      rw [abs_sub_comm, abs_of_nonneg (by omega)]
      omega
    · obtain ⟨hlo, hhi⟩ := aux hgt hv hu hmod.symm
      rw [abs_of_nonneg (by omega)]
      omega
  intro a b hab ha hb hmod_ab
  have hqa : a.val = r * (a.val / r) + a.val % r := (Nat.div_add_mod a.val r).symm
  have hqb : b.val = r * (b.val / r) + b.val % r := (Nat.div_add_mod b.val r).symm
  have hdiv_lt : a.val / r < b.val / r := by
    by_contra hge
    have := Nat.mul_le_mul_left r (by omega : b.val / r ≤ a.val / r)
    omega
  have hb_div_lt : b.val / r < n / r := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hdiff : b.val - a.val = r * (b.val / r - a.val / r) := by
    calc
      b.val - a.val = (r * (b.val / r) + b.val % r) - (r * (a.val / r) + a.val % r) := by
        rw [← hqa, ← hqb]
      _ = r * (b.val / r) - r * (a.val / r) := by rw [hmod_ab, Nat.add_sub_add_right]
      _ = r * (b.val / r - a.val / r) := (Nat.mul_sub r (b.val / r) (a.val / r)).symm
  have hmul_le : r * (b.val / r - a.val / r + 1) ≤ n := by
    calc
      r * (b.val / r - a.val / r + 1) ≤ r * (n / r) :=
        Nat.mul_le_mul_left r ((Nat.add_le_add_right (Nat.sub_le _ _) 1).trans hb_div_lt)
      _ ≤ n := Nat.mul_div_le n r
  rw [hdiff]
  refine ⟨Nat.le_mul_of_pos_right r (by omega), ?_⟩
  rw [← Nat.mul_add_one]
  exact hmul_le

/-- In any proper `r`-coloring `c : Fin n → Fin r` of `nonStableTwoHypergraph n r`, vertices at
distance `r` receive the same color: if `x + r < n`, then `c ⟨x + r, hxr⟩ = c ⟨x, _⟩`. -/
theorem isProperColoring_nonStableTwoHypergraph_periodic {n r : ℕ} {c : Fin n → Fin r}
    (hc : (nonStableTwoHypergraph n r).IsProperColoring c) {x : ℕ} (hxr : x + r < n) :
    c ⟨x + r, hxr⟩ = c ⟨x, Nat.lt_of_le_of_lt (Nat.le_add_right x r) hxr⟩ := by
  by_contra hne
  let f : Fin (r + 1) → Fin r := fun i ↦ c ⟨x + i.val, by have := i.2; omega⟩
  have hlt_ne : ∀ {a b : Fin (r + 1)}, a < b → f a ≠ f b := fun {a b} hab hEq ↦ by
    have hab_val : a.val < b.val := hab
    by_cases h0r : a.val = 0 ∧ b.val = r
    · have hfa : f a = c ⟨x, Nat.lt_of_le_of_lt (Nat.le_add_right x r) hxr⟩ :=
        congrArg c (Fin.ext (by simp [h0r.1]))
      have hfb : f b = c ⟨x + r, hxr⟩ := congrArg c (Fin.ext (by simp [h0r.2]))
      exact hne (hfb.symm.trans (hEq.symm.trans hfa))
    · have hb_le : b.val ≤ r := Nat.lt_succ_iff.mp b.2
      let u : Fin n := ⟨x + a.val, by have := a.2; omega⟩
      let v : Fin n := ⟨x + b.val, by have := b.2; omega⟩
      have huv_ne : u ≠ v := Fin.ne_of_val_ne (by dsimp [u, v]; omega)
      have hdist : |(u.val : ℤ) - (v.val : ℤ)| < (r : ℤ) := by
        dsimp [u, v]
        rw [abs_sub_comm, abs_of_nonneg (by omega)]
        omega
      have hmem : ({u, v} : Set (Fin n)) ∈ E(nonStableTwoHypergraph n r) :=
        (pair_mem_nonStableTwoHypergraph_edgeSet_iff huv_ne).mpr (Or.inl hdist)
      exact ne_of_isProperColoring_nonStableTwoHypergraph hc hmem hEq
  have hinj : Function.Injective f := fun a b hEq ↦ by
    by_contra hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hlt_ne hlt hEq
    · exact hlt_ne hgt hEq.symm
  have hcard := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_fin, Nat.card_fin] at hcard
  omega

/-- Iterated sliding-`r`-window periodicity: in any proper `r`-coloring `c : Fin n → Fin r` of
`nonStableTwoHypergraph n r`, `c ⟨l * r + j, hlj⟩ = c ⟨j, _⟩` whenever `l * r + j < n`. -/
theorem isProperColoring_nonStableTwoHypergraph_mul_add {n r : ℕ} {c : Fin n → Fin r}
    (hc : (nonStableTwoHypergraph n r).IsProperColoring c) {l j : ℕ} (hlj : l * r + j < n) :
    c ⟨l * r + j, hlj⟩ = c ⟨j, Nat.lt_of_le_of_lt (Nat.le_add_left j (l * r)) hlj⟩ := by
  induction l with
  | zero => exact congrArg c (Fin.ext (by simp))
  | succ l ih =>
    have hstep : (l + 1) * r + j = (l * r + j) + r := by ring
    have h1 := isProperColoring_nonStableTwoHypergraph_periodic hc (x := l * r + j) (by omega)
    have h2 := ih (by omega)
    have hfin : (⟨(l + 1) * r + j, hlj⟩ : Fin n) = ⟨(l * r + j) + r, by omega⟩ := Fin.ext hstep
    exact (congrArg c hfin).trans (h1.trans h2)

/-- For `2 ≤ r` and `1 ≤ k`, `nonStableTwoHypergraph (k * r + 1) r` is not `r`-colorable (direct
sliding-window contradiction between vertices `0` and `k * r`). -/
theorem not_colorable_nonStableTwoHypergraph_mul_add_one {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    ¬ (nonStableTwoHypergraph (k * r + 1) r).Colorable r := by
  rw [colorable_iff_exists_isProperColoring (by omega : 1 ≤ r)]
  rintro ⟨c, hc⟩
  have hlt : k * r + 0 < k * r + 1 := by omega
  have hper := isProperColoring_nonStableTwoHypergraph_mul_add hc (l := k) (j := 0) hlt
  let u : Fin (k * r + 1) := ⟨k * r, by omega⟩
  let v : Fin (k * r + 1) := ⟨0, by omega⟩
  have huv_ne : u ≠ v := Fin.ne_of_val_ne (by dsimp [u, v]; nlinarith)
  have hdist : ((k * r + 1 : ℕ) : ℤ) - (r : ℤ) < |(u.val : ℤ) - (v.val : ℤ)| := by
    dsimp [u, v]
    rw [sub_zero, abs_of_nonneg (by omega)]
    omega
  have hmem : ({u, v} : Set (Fin (k * r + 1))) ∈ E(nonStableTwoHypergraph (k * r + 1) r) :=
    (pair_mem_nonStableTwoHypergraph_edgeSet_iff huv_ne).mpr (Or.inr hdist)
  have hcu_cv : c u = c v := by
    have hu_eq : u = ⟨k * r + 0, hlt⟩ := Fin.ext (by simp [u])
    have hv_eq : v = ⟨0, Nat.lt_of_le_of_lt (Nat.le_add_left 0 (k * r)) hlt⟩ := rfl
    rw [hu_eq, hv_eq]
    exact hper
  exact ne_of_isProperColoring_nonStableTwoHypergraph hc hmem hcu_cv

/-- For `1 ≤ r`, deleting the remainder suffix `{x : Fin n | (n / r) * r ≤ x.val}` from
`nonStableTwoHypergraph n r` yields an `r`-colorable hypergraph via `x ↦ ⟨x.val % r, _⟩`. -/
theorem deleteVertices_suffix_nonStableTwoHypergraph_colorable {r n : ℕ} (hr : 1 ≤ r) :
    ((nonStableTwoHypergraph n r).deleteVertices
      {x : Fin n | (n / r) * r ≤ x.val}).Colorable r := by
  let S : Set (Fin n) := {x : Fin n | (n / r) * r ≤ x.val}
  let H' := (nonStableTwoHypergraph n r).deleteVertices S
  refine ⟨fun u ↦ ⟨u.1.val % r, Nat.mod_lt u.1.val hr⟩, fun e he ↦ ?_⟩
  obtain ⟨he_mem, he_disj⟩ := mem_deleteVertices_edgeSet_iff.mp he
  obtain ⟨hcard, hnot_stab⟩ := mem_nonStableTwoHypergraph_edgeSet_iff.mp he_mem
  obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp hcard
  have hu_notS : u ∉ S := fun huS ↦ he_disj.le_bot ⟨Set.mem_insert u {v}, huS⟩
  have hv_notS : v ∉ S :=
    fun hvS ↦ he_disj.le_bot ⟨Set.mem_insert_of_mem u (Set.mem_singleton v), hvS⟩
  have hu_lt : u.val < (n / r) * r := by simpa [S, Set.mem_ofPred_eq] using hu_notS
  have hv_lt : v.val < (n / r) * r := by simpa [S, Set.mem_ofPred_eq] using hv_notS
  have huV : u ∈ V(H') := H'.mem_vertexSet_of_mem_edgeSet he (Set.mem_insert u {v})
  have hvV : v ∈ V(H') :=
    H'.mem_vertexSet_of_mem_edgeSet he (Set.mem_insert_of_mem u (Set.mem_singleton v))
  refine ⟨⟨u, huV⟩, Set.mem_insert u {v}, ⟨v, hvV⟩,
    Set.mem_insert_of_mem u (Set.mem_singleton v), fun hEq ↦ ?_⟩
  exact hnot_stab (isSStable_pair_of_mod_eq huv hu_lt hv_lt (congrArg Fin.val hEq))

/-- For `1 ≤ r`, `(nonStableTwoHypergraph n r).colorabilityDefect r ≤ n % r`. -/
theorem colorabilityDefect_nonStableTwoHypergraph_le_mod {r n : ℕ} (hr : 1 ≤ r) :
    (nonStableTwoHypergraph n r).colorabilityDefect r ≤ n % r := by
  let S : Set (Fin n) := {x : Fin n | (n / r) * r ≤ x.val}
  have hadd : (n / r) * r + n % r = n := by rw [mul_comm]; exact Nat.div_add_mod n r
  let φ : Fin (n % r) ≃ ↥S :=
    { toFun := fun i ↦ ⟨⟨(n / r) * r + i.val, by have := i.2; omega⟩, by simp [S]⟩
      invFun := fun x ↦ ⟨x.1.val - (n / r) * r, by
        have := x.1.2
        have hx : (n / r) * r ≤ x.1.val := x.2
        omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; omega)
      right_inv := fun x ↦ Subtype.ext (Fin.ext (by
        have hx : (n / r) * r ≤ x.1.val := x.2
        dsimp; omega)) }
  have hS_ncard : S.ncard = n % r := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr φ.symm, Nat.card_fin]
  exact hS_ncard ▸ colorabilityDefect_le_ncard_of_colorable (Set.subset_univ S)
    (deleteVertices_suffix_nonStableTwoHypergraph_colorable hr)

/-- For `n ≤ r`, `nonStableTwoHypergraph n r` is `r`-colorable. -/
theorem colorable_nonStableTwoHypergraph_of_le {r n : ℕ} (hn : n ≤ r) :
    (nonStableTwoHypergraph n r).Colorable r := by
  have hord : V(nonStableTwoHypergraph n r).ncard ≤ r := by
    simpa [Set.ncard_univ, Nat.card_fin] using hn
  exact (colorable_ncard_vertexSet_of_forall_two_le_ncard (Set.toFinite _)
    fun _ he ↦ (mem_nonStableTwoHypergraph_edgeSet_iff.mp he).1.ge).mono hord

/-- For `n ≤ r`, `(nonStableTwoHypergraph n r).colorabilityDefect r = 0`. -/
theorem colorabilityDefect_nonStableTwoHypergraph_of_le {r n : ℕ} (hn : n ≤ r) :
    (nonStableTwoHypergraph n r).colorabilityDefect r = 0 :=
  (colorable_nonStableTwoHypergraph_of_le hn).colorabilityDefect_eq_zero

end SlidingWindowAndColorings

/-! ### 2. Exact Modular Colorability Defect and First Proposition -/

section ColorabilityDefectAndProposition

/-- **Exact modular colorability defect of `nonStableTwoHypergraph`**: for `2 ≤ r` and `r ≤ n`,
`(nonStableTwoHypergraph n r).colorabilityDefect r = n % r`. -/
theorem colorabilityDefect_nonStableTwoHypergraph {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) :
    (nonStableTwoHypergraph n r).colorabilityDefect r = n % r := by
  classical
  refine le_antisymm (colorabilityDefect_nonStableTwoHypergraph_le_mod (by omega)) ?_
  obtain ⟨S, _, hScard, c, hc⟩ :=
    exists_subset_ncard_eq_colorabilityDefect (hasNonemptyEdges_nonStableTwoHypergraph n r) r
  rw [← hScard]
  let H' := (nonStableTwoHypergraph n r).deleteVertices S
  let I : Fin r → Set (Fin n) := fun a ↦ {x : Fin n | ∃ hx : x ∈ V(H'), c ⟨x, hx⟩ = a}
  have hstab : ∀ a : Fin r, (I a).IsSStable r := fun a u hu v hv huv ↦ by
    obtain ⟨huV, hcu⟩ := hu
    obtain ⟨hvV, hcv⟩ := hv
    by_contra hnot
    have hnot_stab : ¬ ({u, v} : Set (Fin n)).IsSStable r := by
      rw [Set.isSStable_pair_iff huv]
      exact hnot
    have hedge : ({u, v} : Set (Fin n)) ∈ E(H') := by
      refine mem_deleteVertices_edgeSet_iff.mpr
        ⟨mem_nonStableTwoHypergraph_edgeSet_iff.mpr ⟨Set.ncard_pair huv, hnot_stab⟩, ?_⟩
      refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
      rcases hx with rfl | rfl
      · exact huV.2 hxS
      · exact hvV.2 hxS
    obtain ⟨u', hu', v', hv', hne⟩ := hc {u, v} hedge
    have hcu' : c u' = a := by
      rcases Set.mem_insert_iff.mp hu' with hEq | hEq
      · exact (congrArg c (Subtype.ext hEq)).trans hcu
      · exact (congrArg c (Subtype.ext (Set.mem_singleton_iff.mp hEq))).trans hcv
    have hcv' : c v' = a := by
      rcases Set.mem_insert_iff.mp hv' with hEq | hEq
      · exact (congrArg c (Subtype.ext hEq)).trans hcu
      · exact (congrArg c (Subtype.ext (Set.mem_singleton_iff.mp hEq))).trans hcv
    exact hne (hcu'.trans hcv'.symm)
  have hfiber_le : ∀ a : Fin r, (I a).ncard ≤ n / r := fun a ↦ by
    rcases le_or_gt (I a).ncard 1 with h1 | h2
    · have hdiv : 1 ≤ n / r := Nat.div_pos hn (by omega)
      omega
    · have hmul := Set.mul_le_of_isSStable (hstab a) h2
      exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr hmul
  have hVfin : V(H').Finite := Set.toFinite V(H')
  set B := hVfin.toFinset
  let f : {x // x ∈ B} → Fin r := fun x ↦ c ⟨x.1, hVfin.mem_toFinset.mp x.2⟩
  have hcard_fiber : ∀ a : Fin r, #{x ∈ B.attach | f x = a} ≤ n / r := fun a ↦ by
    let F : Finset (Fin n) :=
      (B.attach.filter (fun x ↦ f x = a)).map ⟨Subtype.val, Subtype.val_injective⟩
    have hF_sub : (F : Set (Fin n)) ⊆ I a := fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact ⟨hVfin.mem_toFinset.mp x.2, (Finset.mem_filter.mp hx).2⟩
    have hF_card : #{x ∈ B.attach | f x = a} = (F : Set (Fin n)).ncard := by
      rw [Set.ncard_coe_finset, Finset.card_map]
    exact hF_card ▸ (Set.ncard_le_ncard hF_sub (Set.toFinite _)).trans (hfiber_le a)
  have hV_le : V(H').ncard ≤ r * (n / r) := by
    rw [Set.ncard_eq_toFinset_card V(H') hVfin, ← Finset.card_attach]
    calc
      #B.attach = ∑ a ∈ (Finset.univ : Finset (Fin r)), #{x ∈ B.attach | f x = a} :=
        Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin r)), (n / r) :=
        Finset.sum_le_sum fun a _ ↦ hcard_fiber a
      _ = r * (n / r) := by simp
  have hV_eq : V(H').ncard = Sᶜ.ncard := by
    rw [show V(H') = Sᶜ by ext x; simp [H']]
  have hsum : Sᶜ.ncard + S.ncard = n := by
    have h := Set.ncard_add_ncard_compl S
    rw [Nat.card_fin] at h
    omega
  have hdiv := Nat.div_add_mod n r
  omega

/-- For `2 ≤ r` and `r ≤ n`, `nonStableTwoHypergraph n r` is `r`-colorable if and only if
`r ∣ n`. -/
theorem colorable_nonStableTwoHypergraph_iff_dvd {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) :
    (nonStableTwoHypergraph n r).Colorable r ↔ r ∣ n := by
  rw [← colorabilityDefect_eq_zero_iff (Set.toFinite _)
      (hasNonemptyEdges_nonStableTwoHypergraph n r),
    colorabilityDefect_nonStableTwoHypergraph hr hn, Nat.dvd_iff_mod_eq_zero]

/-- For `2 ≤ r` and `1 ≤ k`, `(nonStableTwoHypergraph (k * r + 1) r).colorabilityDefect r = 1`. -/
theorem colorabilityDefect_nonStableTwoHypergraph_mul_add_one {r k : ℕ} (hr : 2 ≤ r)
    (hk : 1 ≤ k) :
    (nonStableTwoHypergraph (k * r + 1) r).colorabilityDefect r = 1 := by
  have hn : r ≤ k * r + 1 := by nlinarith
  rw [colorabilityDefect_nonStableTwoHypergraph hr hn, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (by omega : 1 < r)]

/-- **First Main Proposition**: for `2 ≤ r`, `1 ≤ k`, and `n = k * r + 1`, the `r`-colorability
defect of `nonStableTwoHypergraph n r` equals `1`. -/
theorem colorabilityDefect_nonStableTwoHypergraph_of_eq_mul_add_one {r n k : ℕ} (hr : 2 ≤ r)
    (hk : 1 ≤ k) (hn : n = k * r + 1) :
    (nonStableTwoHypergraph n r).colorabilityDefect r = 1 := by
  subst hn
  exact colorabilityDefect_nonStableTwoHypergraph_mul_add_one hr hk

end ColorabilityDefectAndProposition

/-! ### 3. Disproof of Frick's `r`-Stable Kneser Conjecture -/

section DisproofOfFrickConjecture

/-- For `2 ≤ r` and `r ≤ n`, `nonStableTwoHypergraph n r` satisfies `FrickStableKneserBound r` if
and only if `r ∣ n`. -/
theorem frickStableKneserBound_nonStableTwoHypergraph_iff {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) :
    FrickStableKneserBound r (nonStableTwoHypergraph n r) ↔ r ∣ n := by
  rw [frickStableKneserBound_iff_colorabilityDefect_le hr]
  have hchr :
      (((nonStableTwoHypergraph n r).sStableSub r).kneserHypergraph r).chromaticNum = 0 := by
    rw [chromaticNum_kneserHypergraph_eq_zero_iff hr (Set.toFinite _)]
    exact sStableSub_nonStableTwoHypergraph_edgeSet n r
  rw [hchr, mul_zero, Nat.le_zero,
    colorabilityDefect_eq_zero_iff (Set.toFinite _) (hasNonemptyEdges_nonStableTwoHypergraph n r),
    colorable_nonStableTwoHypergraph_iff_dvd hr hn]

/-- **Footnote 1 generalization**: for `2 ≤ r`, `r ≤ n`, and `¬ r ∣ n`,
`nonStableTwoHypergraph n r` violates `FrickStableKneserBound r`. -/
theorem not_frickStableKneserBound_nonStableTwoHypergraph_of_not_dvd {r n : ℕ} (hr : 2 ≤ r)
    (hn : r ≤ n) (hdvd : ¬ r ∣ n) : ¬ FrickStableKneserBound r (nonStableTwoHypergraph n r) :=
  (frickStableKneserBound_nonStableTwoHypergraph_iff hr hn).not.mpr hdvd

/-- For `2 ≤ r`, `1 ≤ k`, and `n = k * r + 1`, `nonStableTwoHypergraph n r` violates
`FrickStableKneserBound r`. -/
theorem not_frickStableKneserBound_nonStableTwoHypergraph_of_eq_mul_add_one {r n k : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : n = k * r + 1) :
    ¬ FrickStableKneserBound r (nonStableTwoHypergraph n r) := by
  subst hn
  refine not_frickStableKneserBound_nonStableTwoHypergraph_of_not_dvd hr (by nlinarith) ?_
  intro hdvd
  have hmod := Nat.mod_eq_zero_of_dvd hdvd
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 < r)] at hmod
  omega

/-- **Disproof of Frick's `r`-stable Kneser hypergraph conjecture**
(`¬ FrickStableKneserConjecture`), witnessed at `n = 4`, `r = 3`, and
`G = nonStableTwoHypergraph 4 3`. -/
theorem not_frickStableKneserConjecture : ¬ FrickStableKneserConjecture := by
  intro hconj
  exact not_frickStableKneserBound_nonStableTwoHypergraph_of_eq_mul_add_one
    (r := 3) (n := 4) (k := 1) (by decide) (by decide) rfl
    (frickStableKneserConjecture_iff.mp hconj 4 3 le_rfl (nonStableTwoHypergraph 4 3) rfl
      (hasNonemptyEdges_nonStableTwoHypergraph 4 3))

end DisproofOfFrickConjecture

/-! ### 4. Concrete Intended-Domain Counterexamples -/

section ConcreteChecks

/-- Concrete counterexample at `r = 3`, `k = 1`, `n = 4`: verifies `V = Set.univ`, nonempty
hyperedges, exact `3`-colorability defect `1`, `0` chromatic number of the `3`-stable Kneser
hypergraph, and violation of `FrickStableKneserBound 3`. -/
theorem nonStableTwoHypergraph_four_three_counterexample :
    (3 : ℕ) ≤ 3 ∧
      V(nonStableTwoHypergraph 4 3) = Set.univ ∧
      (nonStableTwoHypergraph 4 3).HasNonemptyEdges ∧
      (nonStableTwoHypergraph 4 3).colorabilityDefect 3 = 1 ∧
      (((nonStableTwoHypergraph 4 3).sStableSub 3).kneserHypergraph 3).chromaticNumber = 0 ∧
      ¬ FrickStableKneserBound 3 (nonStableTwoHypergraph 4 3) :=
  ⟨le_rfl, rfl, hasNonemptyEdges_nonStableTwoHypergraph 4 3,
    colorabilityDefect_nonStableTwoHypergraph_of_eq_mul_add_one (k := 1)
      (by decide) (by decide) (by decide),
    chromaticNumber_kneserHypergraph_sStableSub_nonStableTwoHypergraph (by decide),
    not_frickStableKneserBound_nonStableTwoHypergraph_of_eq_mul_add_one (k := 1)
      (by decide) (by decide) (by decide)⟩

/-- Concrete Footnote 1 counterexample at `r = 3`, `n = 8` (`8 % 3 = 2`): verifies exact
`3`-colorability defect `2` and violation of `FrickStableKneserBound 3`. -/
theorem nonStableTwoHypergraph_eight_three_counterexample :
    (nonStableTwoHypergraph 8 3).colorabilityDefect 3 = 2 ∧
      ¬ FrickStableKneserBound 3 (nonStableTwoHypergraph 8 3) :=
  ⟨colorabilityDefect_nonStableTwoHypergraph (by decide) (by decide),
    not_frickStableKneserBound_nonStableTwoHypergraph_of_not_dvd
      (by decide) (by decide) (by decide)⟩

end ConcreteChecks

end Papers.arxiv_2203_03019
