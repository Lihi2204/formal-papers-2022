module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08167.TilingRecurrences
public import Papers.arxiv_2210_08167.CommonNodeDecomposition
public import Papers.arxiv_2210_08167.CommonNodeAlgebra

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Common-Node Bridge and Theorem 4.3 (`T:CN`) (`arXiv:2210.08167`)

Bridges the last-metatile recurrence (`TilingRecurrences`), the metatile-walk bijection
(`walkEquivMetatile`), the first-return walk decomposition at a common node
(`firstReturnWalkEquivCommonNode`), and the multinomial telescoping algebra
(`CommonNodeAlgebra`) to establish Theorem 4.3 (`T:CN`) for `tilingCount` ($B_n$) and
`tilingKCount` ($B_{n,k}$).

## Main declarations

- **Multinomial list-fiber cardinality**: `sum_count_fin_eq_length`,
  `list_map_sum_eq_sum_count_mul`, `finite_list_with_counts`, `card_list_with_counts`,
  `finite_list_sum_le`, `sum_list_le_eq_commonCircuitKSum`.
- **Conditioned common-node recurrences (`e:condCNn`, `e:condCNnk`)**:
  `tilingCount_cond_commonNode_of_equiv`, `tilingKCount_cond_commonNode_of_equiv`.
- **Theorem 4.3 (`T:CN`, `e:CNBn`, `e:CNBnk`)**:
  `tilingCount_commonNode_of_equiv`, `tilingKCount_commonNode_of_equiv`,
  `tilingCount_commonNode_rec`, `tilingKCount_commonNode_rec`.

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 4, lines 500–528 (Theorem 4.3, `T:CN`, equations `e:CNBn` and `e:CNBnk`):
  `tilingCount_commonNode_of_equiv`, `tilingKCount_commonNode_of_equiv`,
  `tilingCount_commonNode_rec`, `tilingKCount_commonNode_rec`.
- Section 4, lines 530–550 (proof of Theorem 4.3, conditioned equations `e:condCNn` and
  `e:condCNnk`, multinomial counting of inner-cycle arrangements):
  `card_list_with_counts`, `tilingCount_cond_commonNode_of_equiv`,
  `tilingKCount_cond_commonNode_of_equiv`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### Multinomial Fiber Cardinality for Ordered Lists -/

section MultinomialFiberCardinality

/-- For any list `cs : List (Fin N)`, the sum of element counts equals `cs.length`. -/
theorem sum_count_fin_eq_length {N : ℕ} (cs : List (Fin N)) :
    ∑ r : Fin N, cs.count r = cs.length := by
  induction cs with
  | nil => simp
  | cons a xs ih =>
    have hterm : ∑ r : Fin N, (if a == r then 1 else 0) = 1 := by
      have hite : ∀ r : Fin N, (if a == r then 1 else 0) = if r = a then 1 else 0 := fun r ↦ by
        by_cases har : r = a <;> simp [beq_iff_eq, har, Ne.symm]
      simp_rw [hite]; simp
    simp only [List.count_cons, Finset.sum_add_distrib, ih, hterm, List.length_cons]

/-- Grouping a mapped sum `(cs.map f).sum` by element multiplicities in `List (Fin N)`. -/
theorem list_map_sum_eq_sum_count_mul {N : ℕ} (cs : List (Fin N)) (f : Fin N → ℕ) :
    (cs.map f).sum = ∑ r : Fin N, cs.count r * f r := by
  induction cs with
  | nil => simp
  | cons a xs ih =>
    have hterm : ∑ r : Fin N, (if a == r then 1 else 0) * f r = f a := by
      have hite : ∀ r : Fin N,
          (if a == r then 1 else 0) * f r = if r = a then f a else 0 := fun r ↦ by
        by_cases har : r = a <;> simp [beq_iff_eq, har, Ne.symm]
      simp_rw [hite]; simp
    simp only [List.map_cons, List.sum_cons, List.count_cons, Nat.add_mul,
      Finset.sum_add_distrib, ih, hterm]
    omega

/-- There are finitely many lists over `Fin N` with a given count vector `j : Fin N → ℕ`. -/
theorem finite_list_with_counts {N : ℕ} (j : Fin N → ℕ) :
    Finite {cs : List (Fin N) // ∀ r : Fin N, cs.count r = j r} := by
  let m : ℕ := ∑ r : Fin N, j r
  have hlen : ∀ cs : {cs : List (Fin N) // ∀ r : Fin N, cs.count r = j r}, cs.1.length = m := by
    intro cs; rw [← sum_count_fin_eq_length cs.1]
    exact Finset.sum_congr rfl fun r _ ↦ cs.2 r
  refine Finite.of_injective
    (fun (cs : {cs : List (Fin N) // ∀ r : Fin N, cs.count r = j r}) (i : Fin m) ↦
      cs.1[i.1]'(by rw [hlen cs]; exact i.2)) ?_
  intro cs₁ cs₂ hEq; apply Subtype.ext
  refine List.ext_getElem ((hlen cs₁).trans (hlen cs₂).symm) fun i hi₁ _ ↦ ?_
  have hi_m : i < m := by rwa [← hlen cs₁]
  exact congrFun hEq ⟨i, hi_m⟩

private lemma sum_update_sub_one_fin {N : ℕ} (j : Fin N → ℕ) {r : Fin N} (hr : 0 < j r) :
    ∑ s : Fin N, Function.update j r (j r - 1) s = (∑ s : Fin N, j s) - 1 := by
  have h1 : ∑ s : Fin N, Function.update j r (j r - 1) s = (j r - 1) +
      ∑ s ∈ (Finset.univ : Finset (Fin N)).erase r, Function.update j r (j r - 1) s := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
  have h2 : ∑ s : Fin N, j s = j r + ∑ s ∈ (Finset.univ : Finset (Fin N)).erase r, j s :=
    (Finset.add_sum_erase Finset.univ j (Finset.mem_univ r)).symm
  have hcongr : ∑ s ∈ (Finset.univ : Finset (Fin N)).erase r, Function.update j r (j r - 1) s =
      ∑ s ∈ (Finset.univ : Finset (Fin N)).erase r, j s :=
    Finset.sum_congr rfl fun s hs ↦ Function.update_of_ne (Finset.ne_of_mem_erase hs) _ _
  rw [h1, h2, hcongr]; omega

private lemma card_list_with_counts_of_sum_eq {N : ℕ} :
    ∀ (m : ℕ) (j : Fin N → ℕ) [Fintype {cs : List (Fin N) // ∀ r : Fin N, cs.count r = j r}],
      (∑ r : Fin N, j r = m) →
      Fintype.card {cs : List (Fin N) // ∀ r : Fin N, cs.count r = j r} =
        Nat.multinomial Finset.univ j
  | 0, j, _, hm => by
    have hj0 : ∀ r : Fin N, j r = 0 := fun r ↦
      Finset.sum_eq_zero_iff.mp hm r (Finset.mem_univ r)
    have hlen0 : ∀ cs : {cs : List (Fin N) // ∀ r : Fin N, cs.count r = j r}, cs.1 = [] := by
      intro cs; apply List.eq_nil_of_length_eq_zero
      rw [← sum_count_fin_eq_length cs.1]
      exact Finset.sum_eq_zero fun r _ ↦ (cs.2 r).trans (hj0 r)
    let _instU : Unique {cs : List (Fin N) // ∀ r : Fin N, cs.count r = j r} :=
      { default := ⟨[], fun r ↦ by simp [hj0 r]⟩, uniq := fun cs ↦ Subtype.ext (hlen0 cs) }
    rw [Fintype.card_unique, Nat.multinomial_congr (fun r _ ↦ hj0 r), multinomial_const_zero]
  | m + 1, j, _, hm => by
    have hpos : 0 < ∑ r : Fin N, j r := by omega
    let e : {cs : List (Fin N) // ∀ r : Fin N, cs.count r = j r} ≃
        Σ r : {r : Fin N // 0 < j r},
          {tl : List (Fin N) // ∀ s : Fin N, tl.count s = Function.update j r.1 (j r.1 - 1) s} :=
      { toFun := fun cs ↦
          match hcs : cs.1 with
          | [] =>
            have h0 : ∑ r : Fin N, j r = 0 := by
              rw [← Finset.sum_congr rfl fun r _ ↦ cs.2 r, hcs]; simp
            (by omega : False).elim
          | a :: tl =>
            have ha_pos : 0 < j a := by
              have hca := cs.2 a; rw [hcs, List.count_cons_self] at hca; omega
            have htl : ∀ s : Fin N, tl.count s = Function.update j a (j a - 1) s := fun s ↦ by
              have hcs_s := cs.2 s; rw [hcs] at hcs_s
              by_cases hsa : s = a
              · subst hsa
                simp only [Function.update_self, List.count_cons_self] at hcs_s ⊢; omega
              · simp only [Function.update_of_ne hsa, List.count_cons_of_ne (Ne.symm hsa)]
                  at hcs_s ⊢
                exact hcs_s
            ⟨⟨a, ha_pos⟩, ⟨tl, htl⟩⟩
        invFun := fun ⟨r, tl⟩ ↦
          ⟨r.1 :: tl.1, fun s ↦ by
            by_cases hsr : s = r.1
            · subst hsr; have hr_pos := r.2; have htl_r := tl.2 r.1
              rw [Function.update_self] at htl_r; rw [List.count_cons_self, htl_r]; omega
            · have htl_s := tl.2 s; rw [Function.update_of_ne hsr] at htl_s
              rw [List.count_cons_of_ne (Ne.symm hsr), htl_s]⟩
        left_inv := fun ⟨cs, hcs⟩ ↦ by
          cases cs with
          | nil =>
            have h0 : ∑ r : Fin N, j r = 0 := by
              rw [← Finset.sum_congr rfl fun r _ ↦ hcs r]; simp
            omega
          | cons _ _ => rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let _instF : ∀ r : {r : Fin N // 0 < j r},
        Fintype {tl : List (Fin N) //
          ∀ s : Fin N, tl.count s = Function.update j r.1 (j r.1 - 1) s} :=
      fun _ ↦ @Fintype.ofFinite _ (finite_list_with_counts _)
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hih : ∀ r : {r : Fin N // 0 < j r},
        Fintype.card {tl : List (Fin N) //
          ∀ s : Fin N, tl.count s = Function.update j r.1 (j r.1 - 1) s} =
          Nat.multinomial Finset.univ (Function.update j r.1 (j r.1 - 1)) := fun r ↦ by
      refine card_list_with_counts_of_sum_eq m _ ?_
      rw [sum_update_sub_one_fin j r.2, hm]; omega
    simp_rw [hih]
    have hsub :
        (∑ r : {r : Fin N // 0 < j r},
            Nat.multinomial Finset.univ (Function.update j r.1 (j r.1 - 1))) =
          ∑ r ∈ (Finset.univ : Finset (Fin N)).filter (fun r ↦ 0 < j r),
            Nat.multinomial Finset.univ (Function.update j r (j r - 1)) :=
      (Finset.sum_subtype ((Finset.univ : Finset (Fin N)).filter (fun r ↦ 0 < j r))
        (fun _ ↦ by simp)
        (fun r ↦ Nat.multinomial Finset.univ (Function.update j r (j r - 1)))).symm
    rw [hsub, Finset.sum_filter, ← multinomial_eq_sum_ite_update Finset.univ j hpos]

/-- The number of ordered lists `cs : List (Fin N)` with multiplicity vector `j : Fin N → ℕ`
equals `Nat.multinomial Finset.univ j`. -/
theorem card_list_with_counts {N : ℕ} (j : Fin N → ℕ)
    [Fintype {cs : List (Fin N) // ∀ r : Fin N, cs.count r = j r}] :
    Fintype.card {cs : List (Fin N) // ∀ r : Fin N, cs.count r = j r} =
      Nat.multinomial Finset.univ j :=
  card_list_with_counts_of_sum_eq (∑ r : Fin N, j r) j rfl

end MultinomialFiberCardinality

/-! ### Fiberwise Grouping of Bounded-Length Lists -/

section CommonCircuitListSums

private lemma sigma_counts_ext {N M : ℕ} {P : (Fin N → Fin (M + 1)) → Prop}
    {j₁ j₂ : {j : Fin N → Fin (M + 1) // P j}} (hj : j₁ = j₂)
    {ds₁ : {ds : List (Fin N) // ∀ r : Fin N, ds.count r = (j₁.1 r : ℕ)}}
    {ds₂ : {ds : List (Fin N) // ∀ r : Fin N, ds.count r = (j₂.1 r : ℕ)}}
    (hds : ds₁.1 = ds₂.1) :
    (⟨j₁, ds₁⟩ : Σ j : {j : Fin N → Fin (M + 1) // P j},
      {ds : List (Fin N) // ∀ r : Fin N, ds.count r = (j.1 r : ℕ)}) = ⟨j₂, ds₂⟩ := by
  subst hj; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hds))

private def listLeEquivSigmaCounts {N : ℕ} {L : Fin N → ℕ} (hL : ∀ r, 1 ≤ L r) (M l_c : ℕ) :
    {ds : List (Fin N) // l_c + (ds.map L).sum ≤ M} ≃
      Σ j : {j : Fin N → Fin (M + 1) // l_c + ∑ r : Fin N, (j r : ℕ) * L r ≤ M},
        {ds : List (Fin N) // ∀ r : Fin N, ds.count r = (j.1 r : ℕ)} where
  toFun ds :=
    let jFun : Fin N → Fin (M + 1) := fun r ↦
      ⟨ds.1.count r, by
        have h1 : ds.1.count r ≤ ds.1.count r * L r := Nat.le_mul_of_pos_right _ (hL r)
        have h2 : ds.1.count r * L r ≤ ∑ s : Fin N, ds.1.count s * L s :=
          Finset.single_le_sum (f := fun s ↦ ds.1.count s * L s)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        have h3 : ∑ s : Fin N, ds.1.count s * L s = (ds.1.map L).sum :=
          (list_map_sum_eq_sum_count_mul ds.1 L).symm
        have h4 := ds.2; omega⟩
    have hjP : l_c + ∑ r : Fin N, (jFun r : ℕ) * L r ≤ M := by
      have hsum : ∑ r : Fin N, (jFun r : ℕ) * L r = (ds.1.map L).sum :=
        (list_map_sum_eq_sum_count_mul ds.1 L).symm
      rw [hsum]; exact ds.2
    ⟨⟨jFun, hjP⟩, ⟨ds.1, fun _ ↦ rfl⟩⟩
  invFun p :=
    ⟨p.2.1, by rw [list_map_sum_eq_sum_count_mul]; simp_rw [p.2.2]; exact p.1.2⟩
  left_inv ds := Subtype.ext rfl
  right_inv p := by rcases p with ⟨j, ds⟩; refine sigma_counts_ext ?_ rfl; ext r; exact ds.2 r

/-- For `∀ r, 1 ≤ L r`, there are finitely many lists `ds : List (Fin N)` with
`l_c + (ds.map L).sum ≤ M`. -/
theorem finite_list_sum_le {N : ℕ} {L : Fin N → ℕ} (hL : ∀ r, 1 ≤ L r) (M l_c : ℕ) :
    Finite {ds : List (Fin N) // l_c + (ds.map L).sum ≤ M} := by
  let _instF : ∀ j : {j : Fin N → Fin (M + 1) // l_c + ∑ r : Fin N, (j r : ℕ) * L r ≤ M},
      Finite {ds : List (Fin N) // ∀ r : Fin N, ds.count r = (j.1 r : ℕ)} :=
    fun j ↦ finite_list_with_counts (fun r ↦ (j.1 r : ℕ))
  exact Finite.of_equiv _ (listLeEquivSigmaCounts hL M l_c).symm

/-- Summing `Bk (n - l_c - ∑ r, count r * L r) (k - k_c - ∑ r, count r * K r)` over all lists
`ds : List (Fin N)` bounded by `l_c + (ds.map L).sum ≤ M` equals `commonCircuitKSum` whenever
`Bk` vanishes on negative first argument and `n ≤ M`. -/
theorem sum_list_le_eq_commonCircuitKSum {N : ℕ} {L K : Fin N → ℕ} (hL : ∀ r, 1 ≤ L r)
    {Bk : ℤ → ℤ → ℤ} (hBk_neg : ∀ m k', m < 0 → Bk m k' = 0)
    (M l_c k_c : ℕ) {n k : ℤ} (hn : n ≤ (M : ℤ))
    [Fintype {ds : List (Fin N) // l_c + (ds.map L).sum ≤ M}] :
    (∑ ds : {ds : List (Fin N) // l_c + (ds.map L).sum ≤ M},
      Bk (n - (l_c : ℤ) - ((ds.1.map L).sum : ℤ))
        (k - (k_c : ℤ) - ((ds.1.map K).sum : ℤ))) =
      commonCircuitKSum N L K Bk M l_c k_c n k := by
  let _instF : ∀ j : {j : Fin N → Fin (M + 1) // l_c + ∑ r : Fin N, (j r : ℕ) * L r ≤ M},
      Fintype {ds : List (Fin N) // ∀ r : Fin N, ds.count r = (j.1 r : ℕ)} :=
    fun j ↦ @Fintype.ofFinite _ (finite_list_with_counts (fun r ↦ (j.1 r : ℕ)))
  have hcast : ∀ ds : List (Fin N),
      ((ds.map L).sum : ℤ) = ∑ r : Fin N, ((ds.count r : ℕ) : ℤ) * (L r : ℤ) ∧
        ((ds.map K).sum : ℤ) = ∑ r : Fin N, ((ds.count r : ℕ) : ℤ) * (K r : ℤ) := fun ds ↦ by
    constructor <;>
    · rw [list_map_sum_eq_sum_count_mul, Nat.cast_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Nat.cast_mul _ _
  have hstep1 :
      (∑ ds : {ds : List (Fin N) // l_c + (ds.map L).sum ≤ M},
          Bk (n - (l_c : ℤ) - ((ds.1.map L).sum : ℤ))
            (k - (k_c : ℤ) - ((ds.1.map K).sum : ℤ))) =
        ∑ p : Σ j : {j : Fin N → Fin (M + 1) // l_c + ∑ r : Fin N, (j r : ℕ) * L r ≤ M},
            {ds : List (Fin N) // ∀ r : Fin N, ds.count r = (j.1 r : ℕ)},
          Bk (n - (l_c : ℤ) - ∑ r : Fin N, ((p.1.1 r : ℕ) : ℤ) * (L r : ℤ))
            (k - (k_c : ℤ) - ∑ r : Fin N, ((p.1.1 r : ℕ) : ℤ) * (K r : ℤ)) := by
    refine Fintype.sum_equiv (listLeEquivSigmaCounts hL M l_c) _ _ fun ds ↦ ?_
    dsimp only [listLeEquivSigmaCounts, Equiv.coe_fn_mk]
    rw [(hcast ds.1).1, (hcast ds.1).2]
  rw [hstep1, Fintype.sum_sigma]
  have hfib :
      (∑ j : {j : Fin N → Fin (M + 1) // l_c + ∑ r : Fin N, (j r : ℕ) * L r ≤ M},
          ∑ _ds : {ds : List (Fin N) // ∀ r : Fin N, ds.count r = (j.1 r : ℕ)},
            Bk (n - (l_c : ℤ) - ∑ r : Fin N, ((j.1 r : ℕ) : ℤ) * (L r : ℤ))
              (k - (k_c : ℤ) - ∑ r : Fin N, ((j.1 r : ℕ) : ℤ) * (K r : ℤ))) =
        ∑ j : {j : Fin N → Fin (M + 1) // l_c + ∑ r : Fin N, (j r : ℕ) * L r ≤ M},
          (Nat.multinomial Finset.univ (fun r ↦ (j.1 r : ℕ)) : ℤ) *
            Bk (n - (l_c : ℤ) - ∑ r : Fin N, ((j.1 r : ℕ) : ℤ) * (L r : ℤ))
              (k - (k_c : ℤ) - ∑ r : Fin N, ((j.1 r : ℕ) : ℤ) * (K r : ℤ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_list_with_counts (fun r ↦ (j.1 r : ℕ))]
  rw [hfib]
  let P : (Fin N → Fin (M + 1)) → Prop := fun j ↦ l_c + ∑ r : Fin N, (j r : ℕ) * L r ≤ M
  have hsub :
      (∑ j : {j : Fin N → Fin (M + 1) // P j},
          (Nat.multinomial Finset.univ (fun r ↦ (j.1 r : ℕ)) : ℤ) *
            Bk (n - (l_c : ℤ) - ∑ r : Fin N, ((j.1 r : ℕ) : ℤ) * (L r : ℤ))
              (k - (k_c : ℤ) - ∑ r : Fin N, ((j.1 r : ℕ) : ℤ) * (K r : ℤ))) =
        ∑ j ∈ (Finset.univ : Finset (Fin N → Fin (M + 1))).filter P,
          (Nat.multinomial Finset.univ (fun r ↦ (j r : ℕ)) : ℤ) *
            Bk (n - (l_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ))
              (k - (k_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (K r : ℤ)) :=
    (Finset.sum_subtype ((Finset.univ : Finset (Fin N → Fin (M + 1))).filter P)
      (fun j ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, P])
      (fun j ↦ (Nat.multinomial Finset.univ (fun r ↦ (j r : ℕ)) : ℤ) *
        Bk (n - (l_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ))
          (k - (k_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (K r : ℤ)))).symm
  rw [hsub, commonCircuitKSum_apply]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_le] at hj_not
  have hsum_cast :
      (l_c : ℤ) + ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ) =
        ((l_c + ∑ r : Fin N, (j r : ℕ) * L r : ℕ) : ℤ) := by
    push_cast; rfl
  have hneg : n - (l_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ) < 0 := by
    have hj_z : (M : ℤ) < (l_c : ℤ) + ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ) := by
      rw [hsum_cast]; exact_mod_cast hj_not
    omega
  rw [hBk_neg _ _ hneg, mul_zero]

end CommonCircuitListSums

/-! ### Common-Node Conditioning Bridge (`e:condCNn`, `e:condCNnk`) -/

section CommonNodeWalkBridge

private def listEquiv {α β : Type*} (e : α ≃ β) : List α ≃ List β where
  toFun := List.map e
  invFun := List.map e.symm
  left_inv l := by simp [List.map_map]
  right_inv l := by simp [List.map_map]

private def metatileEquivCommonNodeFin {C : Comb} {v : MetatileState} (hv : IsCommonNode C v)
    {N No Nc : ℕ}
    (eInner : {c : List TileStep // IsInnerCycle C v c} ≃ Fin N)
    (eOuter : {w : List TileStep // IsOuterCycle C v w} ≃ Fin No)
    (eCommon : {p : List TileStep × List TileStep // IsCommonCircuit C v p} ≃ Fin Nc) :
    Metatile C ≃ Fin No ⊕ (Fin Nc × List (Fin N)) :=
  ((walkEquivMetatile C).symm.trans (firstReturnWalkEquivCommonNode C v hv)).trans
    (Equiv.sumCongr eOuter (Equiv.prodCongr eCommon (listEquiv eInner)))

private def sumSubtypeEquiv {α β : Type*} (P : α → Prop) (Q : β → Prop) :
    {x : α ⊕ β // Sum.elim P Q x} ≃ {a : α // P a} ⊕ {b : β // Q b} where
  toFun
    | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, h⟩
    | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, h⟩
  invFun
    | Sum.inl a => ⟨Sum.inl a.1, a.2⟩
    | Sum.inr b => ⟨Sum.inr b.1, b.2⟩
  left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
  right_inv y := by cases y <;> rfl

private def prodSubtypeEquiv {α β : Type*} (P : α × β → Prop) :
    {p : α × β // P p} ≃ Σ a : α, {b : β // P (a, b)} where
  toFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  invFun p := ⟨(p.1, p.2.1), p.2.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl

private def metatileLeEquivCommonNodeFin {C : Comb} {v : MetatileState} (hv : IsCommonNode C v)
    {N No Nc : ℕ}
    (eInner : {c : List TileStep // IsInnerCycle C v c} ≃ Fin N)
    (eOuter : {w : List TileStep // IsOuterCycle C v w} ≃ Fin No)
    (eCommon : {p : List TileStep × List TileStep // IsCommonCircuit C v p} ≃ Fin Nc)
    {L : Fin N → ℕ} {lo : Fin No → ℕ} {lc : Fin Nc → ℕ}
    (hL : ∀ r, L r = walkLengthFrom C v (eInner.symm r).1)
    (hlo : ∀ i, lo i = walkLength C (eOuter.symm i).1)
    (hlc : ∀ i, lc i = walkLength C ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2))
    (M : ℕ) :
    {m : Metatile C // m.1 ≤ M} ≃
      {i : Fin No // lo i ≤ M} ⊕
        Σ i : Fin Nc, {ds : List (Fin N) // lc i + (ds.map L).sum ≤ M} :=
  let eBase := metatileEquivCommonNodeFin hv eInner eOuter eCommon
  let P : Fin No → Prop := fun i ↦ lo i ≤ M
  let Q : (Fin Nc × List (Fin N)) → Prop := fun p ↦ lc p.1 + (p.2.map L).sum ≤ M
  have hiff : ∀ m : Metatile C, m.1 ≤ M ↔ Sum.elim P Q (eBase m) := fun m ↦ by
    have hm : m = eBase.symm (eBase m) := (eBase.symm_apply_apply m).symm
    conv_lhs => rw [hm]
    cases eBase m with
    | inl i =>
      change ((walkEquivMetatile C ((firstReturnWalkEquivCommonNode C v hv).symm
        (Sum.inl (eOuter.symm i)))).1 ≤ M) ↔ lo i ≤ M
      rw [walkEquivMetatile_length, walkLength_firstReturnWalkEquivCommonNode_symm_inl, hlo i]
    | inr p =>
      change ((walkEquivMetatile C ((firstReturnWalkEquivCommonNode C v hv).symm
        (Sum.inr (eCommon.symm p.1, p.2.map eInner.symm)))).1 ≤ M) ↔ lc p.1 + (p.2.map L).sum ≤ M
      rw [walkEquivMetatile_length, walkLength_firstReturnWalkEquivCommonNode_symm_inr,
        List.map_map, hlc p.1]
      have hmap_L : (p.2.map ((fun c ↦ walkLengthFrom C v c.1) ∘ ⇑eInner.symm)).sum =
          (p.2.map L).sum := by
        congr 1; exact List.map_congr_left fun r _ ↦ (hL r).symm
      rw [hmap_L]
  (Equiv.subtypeEquiv eBase hiff).trans
    ((sumSubtypeEquiv P Q).trans (Equiv.sumCongr (Equiv.refl _) (prodSubtypeEquiv Q)))

private lemma sum_metatileSubtype_eq_commonNode_sum {C : Comb} {v : MetatileState}
    (hv : IsCommonNode C v) {N No Nc : ℕ}
    (eInner : {c : List TileStep // IsInnerCycle C v c} ≃ Fin N)
    (eOuter : {w : List TileStep // IsOuterCycle C v w} ≃ Fin No)
    (eCommon : {p : List TileStep × List TileStep // IsCommonCircuit C v p} ≃ Fin Nc)
    (L K : Fin N → ℕ) (lo ko : Fin No → ℕ) (lc kc : Fin Nc → ℕ)
    (hL : ∀ r, L r = walkLengthFrom C v (eInner.symm r).1)
    (hK : ∀ r, K r = walkCombs (eInner.symm r).1)
    (hlo : ∀ i, lo i = walkLength C (eOuter.symm i).1)
    (hko : ∀ i, ko i = walkCombs (eOuter.symm i).1)
    (hlc : ∀ i, lc i = walkLength C ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2))
    (hkc : ∀ i, kc i = walkCombs ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2))
    {Bk : ℤ → ℤ → ℤ} (hBk_neg : ∀ m k', m < 0 → Bk m k' = 0)
    (M : ℕ) {n k : ℤ} (hn : n ≤ (M : ℤ)) :
    (∑ m : {m : Metatile C // m.1 ≤ M},
        Bk (n - (m.1.1 : ℤ)) (k - (m.1.2.1.numCombs : ℤ))) =
      (∑ i : Fin No, Bk (n - (lo i : ℤ)) (k - (ko i : ℤ))) +
        ∑ i : Fin Nc, commonCircuitKSum N L K Bk M (lc i) (kc i) n k := by
  have hL_pos : ∀ r : Fin N, 1 ≤ L r := fun r ↦ by
    rw [hL r]; exact one_le_walkLength_of_isInnerCycle (eInner.symm r).2
  let _instDs : ∀ i : Fin Nc, Fintype {ds : List (Fin N) // lc i + (ds.map L).sum ≤ M} :=
    fun i ↦ @Fintype.ofFinite _ (finite_list_sum_le hL_pos M (lc i))
  let e := metatileLeEquivCommonNodeFin hv eInner eOuter eCommon hL hlo hlc M
  have hmap : ∀ m : {m : Metatile C // m.1 ≤ M},
      Bk (n - (m.1.1 : ℤ)) (k - (m.1.2.1.numCombs : ℤ)) =
        Sum.elim
          (fun i : {i : Fin No // lo i ≤ M} ↦ Bk (n - (lo i.1 : ℤ)) (k - (ko i.1 : ℤ)))
          (fun p : Σ i : Fin Nc, {ds : List (Fin N) // lc i + (ds.map L).sum ≤ M} ↦
            Bk (n - (lc p.1 : ℤ) - ((p.2.1.map L).sum : ℤ))
              (k - (kc p.1 : ℤ) - ((p.2.1.map K).sum : ℤ)))
          (e m) := by
    intro m
    have hm : m = e.symm (e m) := (e.symm_apply_apply m).symm
    conv_lhs => rw [hm]
    cases e m with
    | inl i =>
      dsimp only [Sum.elim_inl]
      have hlen : (e.symm (Sum.inl i)).1.1 = lo i.1 := by
        change (walkEquivMetatile C ((firstReturnWalkEquivCommonNode C v hv).symm
          (Sum.inl (eOuter.symm i.1)))).1 = lo i.1
        rw [walkEquivMetatile_length, walkLength_firstReturnWalkEquivCommonNode_symm_inl, hlo i.1]
      have hnum : (e.symm (Sum.inl i)).1.2.1.numCombs = ko i.1 := by
        change (walkEquivMetatile C ((firstReturnWalkEquivCommonNode C v hv).symm
          (Sum.inl (eOuter.symm i.1)))).2.1.numCombs = ko i.1
        rw [walkEquivMetatile_numCombs,
          walkCombs_firstReturnWalkEquivCommonNode_symm_inl, hko i.1]
      rw [hnum, hlen]
    | inr p =>
      dsimp only [Sum.elim_inr]
      have hlen : (e.symm (Sum.inr p)).1.1 = lc p.1 + (p.2.1.map L).sum := by
        change (walkEquivMetatile C ((firstReturnWalkEquivCommonNode C v hv).symm
          (Sum.inr (eCommon.symm p.1, p.2.1.map eInner.symm)))).1 = lc p.1 + (p.2.1.map L).sum
        rw [walkEquivMetatile_length, walkLength_firstReturnWalkEquivCommonNode_symm_inr,
          List.map_map]
        congr 1
        · exact (hlc p.1).symm
        · congr 1; exact List.map_congr_left fun r _ ↦ (hL r).symm
      have hnum : (e.symm (Sum.inr p)).1.2.1.numCombs = kc p.1 + (p.2.1.map K).sum := by
        change (walkEquivMetatile C ((firstReturnWalkEquivCommonNode C v hv).symm
          (Sum.inr (eCommon.symm p.1, p.2.1.map eInner.symm)))).2.1.numCombs =
          kc p.1 + (p.2.1.map K).sum
        rw [walkEquivMetatile_numCombs, walkCombs_firstReturnWalkEquivCommonNode_symm_inr,
          List.map_map]
        congr 1
        · exact (hkc p.1).symm
        · congr 1; exact List.map_congr_left fun r _ ↦ (hK r).symm
      rw [hnum, hlen]; push_cast; rw [sub_sub, sub_sub]
  rw [Fintype.sum_equiv e _ _ hmap, Fintype.sum_sum_type, Fintype.sum_sigma]
  dsimp only [Sum.elim_inl, Sum.elim_inr]
  have houter :
      (∑ i : {i : Fin No // lo i ≤ M}, Bk (n - (lo i.1 : ℤ)) (k - (ko i.1 : ℤ))) =
        ∑ i : Fin No, Bk (n - (lo i : ℤ)) (k - (ko i : ℤ)) := by
    have hsub :
        (∑ i : {i : Fin No // lo i ≤ M}, Bk (n - (lo i.1 : ℤ)) (k - (ko i.1 : ℤ))) =
          ∑ i ∈ (Finset.univ : Finset (Fin No)).filter (fun i ↦ lo i ≤ M),
            Bk (n - (lo i : ℤ)) (k - (ko i : ℤ)) :=
      (Finset.sum_subtype ((Finset.univ : Finset (Fin No)).filter (fun i ↦ lo i ≤ M))
        (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun i ↦ Bk (n - (lo i : ℤ)) (k - (ko i : ℤ)))).symm
    rw [hsub]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi_not ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi_not
    have hi_z : (M : ℤ) < (lo i : ℤ) := by exact_mod_cast hi_not
    exact hBk_neg _ _ (by omega)
  have hcommon :
      (∑ i : Fin Nc, ∑ ds : {ds : List (Fin N) // lc i + (ds.map L).sum ≤ M},
          Bk (n - (lc i : ℤ) - ((ds.1.map L).sum : ℤ))
            (k - (kc i : ℤ) - ((ds.1.map K).sum : ℤ))) =
        ∑ i : Fin Nc, commonCircuitKSum N L K Bk M (lc i) (kc i) n k :=
    Finset.sum_congr rfl fun i _ ↦ sum_list_le_eq_commonCircuitKSum hL_pos hBk_neg M _ _ hn
  rw [houter, hcommon]

/-- Conditioned common-node recurrence (`e:condCNn`) for `tilingCount`, parameterized by explicit
`Fin`-indexed bijections for the inner cycles, outer cycles, and common circuits at `v`. -/
theorem tilingCount_cond_commonNode_of_equiv {C : Comb} {v : MetatileState}
    (hv : IsCommonNode C v) {N No Nc : ℕ}
    (eInner : {c : List TileStep // IsInnerCycle C v c} ≃ Fin N)
    (eOuter : {w : List TileStep // IsOuterCycle C v w} ≃ Fin No)
    (eCommon : {p : List TileStep × List TileStep // IsCommonCircuit C v p} ≃ Fin Nc)
    (L : Fin N → ℕ) (lo : Fin No → ℕ) (lc : Fin Nc → ℕ)
    (hL : ∀ r, L r = walkLengthFrom C v (eInner.symm r).1)
    (hlo : ∀ i, lo i = walkLength C (eOuter.symm i).1)
    (hlc : ∀ i, lc i = walkLength C ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2))
    (n : ℤ) :
    (tilingCount C n : ℤ) =
      (if n = 0 then (1 : ℤ) else 0) +
        (∑ i : Fin No, (tilingCount C (n - (lo i : ℤ)) : ℤ)) +
        ∑ i : Fin Nc,
          commonCircuitSum N L (fun m ↦ (tilingCount C m : ℤ)) n.toNat (lc i) n := by
  by_cases hn_neg : n < 0
  · have hite0 : (if n = 0 then (1 : ℤ) else 0) = 0 := ite_eq_right_iff.mpr (by omega)
    have houter0 : (∑ i : Fin No, (tilingCount C (n - (lo i : ℤ)) : ℤ)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [tilingCount_of_neg (by omega), Nat.cast_zero]
    have hcommon0 :
        (∑ i : Fin Nc,
            commonCircuitSum N L (fun m ↦ (tilingCount C m : ℤ)) n.toNat (lc i) n) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [commonCircuitSum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hsum_nn : 0 ≤ ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ) :=
          Finset.sum_nonneg fun r _ ↦ mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        rw [tilingCount_of_neg (by omega), Nat.cast_zero, mul_zero]
    rw [tilingCount_of_neg hn_neg, Nat.cast_zero, hite0, houter0, hcommon0]; norm_num
  · have hnat := congrArg (Nat.cast (R := ℤ)) (tilingCount_eq_ite_add_sum_metatileSubtype C n)
    have hite : ((if n = 0 then (1 : ℕ) else 0 : ℕ) : ℤ) =
        if n = 0 then (1 : ℤ) else 0 := by split_ifs <;> rfl
    rw [Nat.cast_add, hite, Nat.cast_sum] at hnat
    have hbridge := sum_metatileSubtype_eq_commonNode_sum hv eInner eOuter eCommon
      L (fun r ↦ walkCombs (eInner.symm r).1)
      lo (fun i ↦ walkCombs (eOuter.symm i).1)
      lc (fun i ↦ walkCombs ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2))
      hL (fun _ ↦ rfl) hlo (fun _ ↦ rfl) hlc (fun _ ↦ rfl)
      (Bk := fun m _ ↦ (tilingCount C m : ℤ))
      (fun m _ hm ↦ by rw [tilingCount_of_neg hm, Nat.cast_zero])
      n.toNat (k := 0) (by omega : n ≤ (n.toNat : ℤ))
    have hcsum : ∀ i : Fin Nc,
        commonCircuitSum N L (fun m ↦ (tilingCount C m : ℤ)) n.toNat (lc i) n =
          commonCircuitKSum N L (fun r ↦ walkCombs (eInner.symm r).1)
            (fun m _ ↦ (tilingCount C m : ℤ)) n.toNat (lc i)
            (walkCombs ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2)) n 0 := fun i ↦ by
      rw [commonCircuitSum_apply, commonCircuitKSum_apply]
    simp_rw [hcsum]; rw [hnat, hbridge]; ring

/-- Conditioned common-node recurrence (`e:condCNnk`) for `tilingKCount`, parameterized by
explicit `Fin`-indexed bijections for the inner cycles, outer cycles, and common circuits at
`v`. -/
theorem tilingKCount_cond_commonNode_of_equiv {C : Comb} {v : MetatileState}
    (hv : IsCommonNode C v) {N No Nc : ℕ}
    (eInner : {c : List TileStep // IsInnerCycle C v c} ≃ Fin N)
    (eOuter : {w : List TileStep // IsOuterCycle C v w} ≃ Fin No)
    (eCommon : {p : List TileStep × List TileStep // IsCommonCircuit C v p} ≃ Fin Nc)
    (L K : Fin N → ℕ) (lo ko : Fin No → ℕ) (lc kc : Fin Nc → ℕ)
    (hL : ∀ r, L r = walkLengthFrom C v (eInner.symm r).1)
    (hK : ∀ r, K r = walkCombs (eInner.symm r).1)
    (hlo : ∀ i, lo i = walkLength C (eOuter.symm i).1)
    (hko : ∀ i, ko i = walkCombs (eOuter.symm i).1)
    (hlc : ∀ i, lc i = walkLength C ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2))
    (hkc : ∀ i, kc i = walkCombs ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2))
    (n k : ℤ) :
    (tilingKCount C n k : ℤ) =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) +
        (∑ i : Fin No, (tilingKCount C (n - (lo i : ℤ)) (k - (ko i : ℤ)) : ℤ)) +
        ∑ i : Fin Nc,
          commonCircuitKSum N L K (fun m m' ↦ (tilingKCount C m m' : ℤ))
            n.toNat (lc i) (kc i) n k := by
  by_cases hn_neg : n < 0
  · have hite0 : (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) = 0 :=
      ite_eq_right_iff.mpr (fun h ↦ by omega)
    have houter0 :
        (∑ i : Fin No, (tilingKCount C (n - (lo i : ℤ)) (k - (ko i : ℤ)) : ℤ)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [tilingKCount_of_neg_left (by omega), Nat.cast_zero]
    have hcommon0 :
        (∑ i : Fin Nc,
            commonCircuitKSum N L K (fun m m' ↦ (tilingKCount C m m' : ℤ))
              n.toNat (lc i) (kc i) n k) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [commonCircuitKSum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hsum_nn : 0 ≤ ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ) :=
          Finset.sum_nonneg fun r _ ↦ mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        rw [tilingKCount_of_neg_left (by omega), Nat.cast_zero, mul_zero]
    rw [tilingKCount_of_neg_left hn_neg, Nat.cast_zero, hite0, houter0, hcommon0]; norm_num
  · have hnat := congrArg (Nat.cast (R := ℤ)) (tilingKCount_eq_ite_add_sum_metatileSubtype C n k)
    have hite : ((if n = 0 ∧ k = 0 then (1 : ℕ) else 0 : ℕ) : ℤ) =
        if n = 0 ∧ k = 0 then (1 : ℤ) else 0 := by split_ifs <;> rfl
    rw [Nat.cast_add, hite, Nat.cast_sum] at hnat
    have hbridge := sum_metatileSubtype_eq_commonNode_sum hv eInner eOuter eCommon
      L K lo ko lc kc hL hK hlo hko hlc hkc
      (Bk := fun m m' ↦ (tilingKCount C m m' : ℤ))
      (fun m _ hm ↦ by rw [tilingKCount_of_neg_left hm, Nat.cast_zero])
      n.toNat (k := k) (by omega : n ≤ (n.toNat : ℤ))
    rw [hnat, hbridge]; ring

end CommonNodeWalkBridge

/-! ### Theorem 4.3 (`T:CN`, Equations `e:CNBn` and `e:CNBnk`) -/

section Theorem4_3

/-- Theorem 4.3 (`T:CN`), Equation `(1a)` (`e:CNBn`) parameterized by explicit `Fin`-indexed
bijections for the inner cycles, outer cycles, and common circuits at a common node `v`. -/
theorem tilingCount_commonNode_of_equiv {C : Comb} {v : MetatileState}
    (hv : IsCommonNode C v) {N No Nc : ℕ}
    (eInner : {c : List TileStep // IsInnerCycle C v c} ≃ Fin N)
    (eOuter : {w : List TileStep // IsOuterCycle C v w} ≃ Fin No)
    (eCommon : {p : List TileStep × List TileStep // IsCommonCircuit C v p} ≃ Fin Nc)
    (L : Fin N → ℕ) (lo : Fin No → ℕ) (lc : Fin Nc → ℕ)
    (hL : ∀ r, L r = walkLengthFrom C v (eInner.symm r).1)
    (hlo : ∀ i, lo i = walkLength C (eOuter.symm i).1)
    (hlc : ∀ i, lc i = walkLength C ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2))
    (n : ℤ) :
    (tilingCount C n : ℤ) =
      (if n = 0 then (1 : ℤ) else 0) +
        ∑ r : Fin N,
          ((tilingCount C (n - (L r : ℤ)) : ℤ) -
            if n = (L r : ℤ) then (1 : ℤ) else 0) +
        (∑ i : Fin No,
          ((tilingCount C (n - (lo i : ℤ)) : ℤ) -
            ∑ r : Fin N, (tilingCount C (n - (lo i : ℤ) - (L r : ℤ)) : ℤ))) +
        ∑ i : Fin Nc, (tilingCount C (n - (lc i : ℤ)) : ℤ) := by
  have hL_pos : ∀ r : Fin N, 1 ≤ L r := fun r ↦ by
    rw [hL r]; exact one_le_walkLength_of_isInnerCycle (eInner.symm r).2
  exact commonNode_recurrence_of_cond_B_fin hL_pos (fun i ↦ (lo i, 0)) (fun i ↦ (lc i, 0))
    (B := fun m ↦ (tilingCount C m : ℤ))
    (fun m hm ↦ by rw [tilingCount_of_neg hm, Nat.cast_zero])
    (tilingCount_cond_commonNode_of_equiv hv eInner eOuter eCommon L lo lc hL hlo hlc) n

/-- Theorem 4.3 (`T:CN`), Equation `(1b)` (`e:CNBnk`) parameterized by explicit `Fin`-indexed
bijections for the inner cycles, outer cycles, and common circuits at a common node `v`. -/
theorem tilingKCount_commonNode_of_equiv {C : Comb} {v : MetatileState}
    (hv : IsCommonNode C v) {N No Nc : ℕ}
    (eInner : {c : List TileStep // IsInnerCycle C v c} ≃ Fin N)
    (eOuter : {w : List TileStep // IsOuterCycle C v w} ≃ Fin No)
    (eCommon : {p : List TileStep × List TileStep // IsCommonCircuit C v p} ≃ Fin Nc)
    (L K : Fin N → ℕ) (lo ko : Fin No → ℕ) (lc kc : Fin Nc → ℕ)
    (hL : ∀ r, L r = walkLengthFrom C v (eInner.symm r).1)
    (hK : ∀ r, K r = walkCombs (eInner.symm r).1)
    (hlo : ∀ i, lo i = walkLength C (eOuter.symm i).1)
    (hko : ∀ i, ko i = walkCombs (eOuter.symm i).1)
    (hlc : ∀ i, lc i = walkLength C ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2))
    (hkc : ∀ i, kc i = walkCombs ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2))
    (n k : ℤ) :
    (tilingKCount C n k : ℤ) =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) +
        ∑ r : Fin N,
          ((tilingKCount C (n - (L r : ℤ)) (k - (K r : ℤ)) : ℤ) -
            if n = (L r : ℤ) ∧ k = (K r : ℤ) then (1 : ℤ) else 0) +
        (∑ i : Fin No,
          ((tilingKCount C (n - (lo i : ℤ)) (k - (ko i : ℤ)) : ℤ) -
            ∑ r : Fin N,
              (tilingKCount C (n - (lo i : ℤ) - (L r : ℤ))
                (k - (ko i : ℤ) - (K r : ℤ)) : ℤ))) +
        ∑ i : Fin Nc, (tilingKCount C (n - (lc i : ℤ)) (k - (kc i : ℤ)) : ℤ) := by
  have hL_pos : ∀ r : Fin N, 1 ≤ L r := fun r ↦ by
    rw [hL r]; exact one_le_walkLength_of_isInnerCycle (eInner.symm r).2
  exact commonNode_recurrence_of_cond_Bk_fin hL_pos
    (fun i ↦ (lo i, ko i)) (fun i ↦ (lc i, kc i))
    (Bk := fun m m' ↦ (tilingKCount C m m' : ℤ))
    (fun m _ hm ↦ by rw [tilingKCount_of_neg_left hm, Nat.cast_zero])
    (tilingKCount_cond_commonNode_of_equiv hv eInner eOuter eCommon L K lo ko lc kc
      hL hK hlo hko hlc hkc)
    n k

private lemma sum_equivFin_subtype_eq {α β : Type*} [AddCommMonoid β]
    {P : α → Prop} [Fintype {x : α // P x}] {s : Finset α}
    (hs : ∀ x, x ∈ s ↔ P x) (f : α → β) :
    ∑ r : Fin (Fintype.card {x : α // P x}),
        f ((Fintype.equivFin {x : α // P x}).symm r).1 =
      ∑ x ∈ s, f x := by
  rw [← Finset.sum_coe_sort s f]
  let eSub : {x : α // P x} ≃ {x : α // x ∈ s} :=
    ⟨fun x ↦ ⟨x.1, (hs x.1).mpr x.2⟩, fun x ↦ ⟨x.1, (hs x.1).mp x.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Fintype.sum_equiv ((Fintype.equivFin {x : α // P x}).symm.trans eSub)
    _ (fun x ↦ f x.1) (fun _ ↦ rfl)

/-- Theorem 4.3 (`T:CN`), Equation `(1a)` (`e:CNBn`) directly in terms of `innerCycleFinset`,
`outerCycleFinset`, and `commonCircuitFinset` for any common node `v` of `C`. -/
theorem tilingCount_commonNode_rec {C : Comb} {v : MetatileState} (hv : IsCommonNode C v)
    (n : ℤ) :
    (tilingCount C n : ℤ) =
      (if n = 0 then (1 : ℤ) else 0) +
        ∑ c ∈ innerCycleFinset C v,
          ((tilingCount C (n - (walkLengthFrom C v c : ℤ)) : ℤ) -
            if n = (walkLengthFrom C v c : ℤ) then (1 : ℤ) else 0) +
        ∑ w ∈ outerCycleFinset C v,
          ((tilingCount C (n - (walkLength C w : ℤ)) : ℤ) -
            ∑ c ∈ innerCycleFinset C v,
              (tilingCount C (n - (walkLength C w : ℤ) - (walkLengthFrom C v c : ℤ)) : ℤ)) +
        ∑ p ∈ commonCircuitFinset C v,
          (tilingCount C (n - (walkLength C (p.1 ++ p.2) : ℤ)) : ℤ) := by
  let eInner := Fintype.equivFin {c : List TileStep // IsInnerCycle C v c}
  let eOuter := Fintype.equivFin {w : List TileStep // IsOuterCycle C v w}
  let eCommon := Fintype.equivFin {p : List TileStep × List TileStep // IsCommonCircuit C v p}
  have h := tilingCount_commonNode_of_equiv hv eInner eOuter eCommon
    (fun r ↦ walkLengthFrom C v (eInner.symm r).1)
    (fun i ↦ walkLength C (eOuter.symm i).1)
    (fun i ↦ walkLength C ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) n
  rw [h]
  dsimp only [eInner, eOuter, eCommon]
  rw [sum_equivFin_subtype_eq (fun _ ↦ mem_innerCycleFinset)
      (fun c ↦ (tilingCount C (n - (walkLengthFrom C v c : ℤ)) : ℤ) -
        if n = (walkLengthFrom C v c : ℤ) then (1 : ℤ) else 0),
    sum_equivFin_subtype_eq (fun _ ↦ mem_outerCycleFinset)
      (fun w ↦ (tilingCount C (n - (walkLength C w : ℤ)) : ℤ) -
        ∑ r : Fin (Fintype.card {c : List TileStep // IsInnerCycle C v c}),
          (tilingCount C (n - (walkLength C w : ℤ) -
            (walkLengthFrom C v
              ((Fintype.equivFin {c : List TileStep // IsInnerCycle C v c}).symm r).1 : ℤ)) :
            ℤ)),
    sum_equivFin_subtype_eq (fun _ ↦ mem_commonCircuitFinset)
      (fun p ↦ (tilingCount C (n - (walkLength C (p.1 ++ p.2) : ℤ)) : ℤ))]
  congr 2
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [sum_equivFin_subtype_eq (fun _ ↦ mem_innerCycleFinset)
    (fun c ↦ (tilingCount C (n - (walkLength C w : ℤ) - (walkLengthFrom C v c : ℤ)) : ℤ))]

/-- Theorem 4.3 (`T:CN`), Equation `(1b)` (`e:CNBnk`) directly in terms of `innerCycleFinset`,
`outerCycleFinset`, and `commonCircuitFinset` for any common node `v` of `C`. -/
theorem tilingKCount_commonNode_rec {C : Comb} {v : MetatileState} (hv : IsCommonNode C v)
    (n k : ℤ) :
    (tilingKCount C n k : ℤ) =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) +
        ∑ c ∈ innerCycleFinset C v,
          ((tilingKCount C (n - (walkLengthFrom C v c : ℤ)) (k - (walkCombs c : ℤ)) : ℤ) -
            if n = (walkLengthFrom C v c : ℤ) ∧ k = (walkCombs c : ℤ) then (1 : ℤ) else 0) +
        ∑ w ∈ outerCycleFinset C v,
          ((tilingKCount C (n - (walkLength C w : ℤ)) (k - (walkCombs w : ℤ)) : ℤ) -
            ∑ c ∈ innerCycleFinset C v,
              (tilingKCount C (n - (walkLength C w : ℤ) - (walkLengthFrom C v c : ℤ))
                (k - (walkCombs w : ℤ) - (walkCombs c : ℤ)) : ℤ)) +
        ∑ p ∈ commonCircuitFinset C v,
          (tilingKCount C (n - (walkLength C (p.1 ++ p.2) : ℤ))
            (k - (walkCombs (p.1 ++ p.2) : ℤ)) : ℤ) := by
  let eInner := Fintype.equivFin {c : List TileStep // IsInnerCycle C v c}
  let eOuter := Fintype.equivFin {w : List TileStep // IsOuterCycle C v w}
  let eCommon := Fintype.equivFin {p : List TileStep × List TileStep // IsCommonCircuit C v p}
  have h := tilingKCount_commonNode_of_equiv hv eInner eOuter eCommon
    (fun r ↦ walkLengthFrom C v (eInner.symm r).1)
    (fun r ↦ walkCombs (eInner.symm r).1)
    (fun i ↦ walkLength C (eOuter.symm i).1)
    (fun i ↦ walkCombs (eOuter.symm i).1)
    (fun i ↦ walkLength C ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2))
    (fun i ↦ walkCombs ((eCommon.symm i).1.1 ++ (eCommon.symm i).1.2))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) n k
  rw [h]
  dsimp only [eInner, eOuter, eCommon]
  rw [sum_equivFin_subtype_eq (fun _ ↦ mem_innerCycleFinset)
      (fun c ↦ (tilingKCount C (n - (walkLengthFrom C v c : ℤ)) (k - (walkCombs c : ℤ)) : ℤ) -
        if n = (walkLengthFrom C v c : ℤ) ∧ k = (walkCombs c : ℤ) then (1 : ℤ) else 0),
    sum_equivFin_subtype_eq (fun _ ↦ mem_outerCycleFinset)
      (fun w ↦ (tilingKCount C (n - (walkLength C w : ℤ)) (k - (walkCombs w : ℤ)) : ℤ) -
        ∑ r : Fin (Fintype.card {c : List TileStep // IsInnerCycle C v c}),
          (tilingKCount C
            (n - (walkLength C w : ℤ) -
              (walkLengthFrom C v
                ((Fintype.equivFin {c : List TileStep // IsInnerCycle C v c}).symm r).1 : ℤ))
            (k - (walkCombs w : ℤ) -
              (walkCombs
                ((Fintype.equivFin {c : List TileStep // IsInnerCycle C v c}).symm r).1 : ℤ)) :
            ℤ)),
    sum_equivFin_subtype_eq (fun _ ↦ mem_commonCircuitFinset)
      (fun p ↦ (tilingKCount C (n - (walkLength C (p.1 ++ p.2) : ℤ))
        (k - (walkCombs (p.1 ++ p.2) : ℤ)) : ℤ))]
  congr 2
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [sum_equivFin_subtype_eq (fun _ ↦ mem_innerCycleFinset)
    (fun c ↦ (tilingKCount C (n - (walkLength C w : ℤ) - (walkLengthFrom C v c : ℤ))
      (k - (walkCombs w : ℤ) - (walkCombs c : ℤ)) : ℤ))]

end Theorem4_3

end Papers.arxiv_2210_08167
