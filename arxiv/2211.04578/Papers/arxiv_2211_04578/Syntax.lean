module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander,
   "Formal differential variables and an abstract chain rule", arXiv:2211.04578,
   https://arxiv.org/abs/2211.04578, ACMS Conference Proceedings 2022.
   Original paper copyright (c) 2022 Samuel Allen Alexander, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated, repaired where necessary, and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2211_04578.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Differential Calculus Terms: Readability, Independence, Equivalence, and OFV Order

This module proves the syntactic and semantic structural lemmas from Section 5 of Samuel Allen
Alexander, *Formal differential variables and an abstract chain rule* (`arXiv:2211.04578`,
`faa.tex:354-566`).

## Main declarations

- `Papers.arxiv_2211_04578.Var.unique_readability_precalc`,
  `Papers.arxiv_2211_04578.Var.diff_injective`,
  `Papers.arxiv_2211_04578.Var.diff_ne_precalc`: repaired unique readability for precalculus
  variables.
- `Papers.arxiv_2211_04578.Assignment.update_self`: assignment shift identity.
- `Papers.arxiv_2211_04578.Term.eval_update_of_not_mem_fv`: independence of term interpretation
  from non-free variables.
- `Papers.arxiv_2211_04578.Term.SemanticEquiv.refl`, `SemanticEquiv.symm`,
  `SemanticEquiv.trans`, congruence laws, and semiring laws under semantic equivalence.
- `Papers.arxiv_2211_04578.Term.ofv_ordered_order`,
  `Papers.arxiv_2211_04578.Term.ofv_ordered_index`,
  `Papers.arxiv_2211_04578.Term.ofv_paper_example`: canonical ordering properties of
  $\mathrm{OFV}(T)$.
-/

public section

namespace Papers.arxiv_2211_04578

namespace Var

/-- The formal differential constructor `Var.diff` is injective. -/
theorem diff_injective : Function.Injective diff := fun _ _ h ↦ by
  injection h

/-- No differential variable equals a precalculus variable. -/
theorem diff_ne_precalc (v : Var) (n : ℕ) : v.diff ≠ precalc n := fun h ↦ by
  cases h

/-- Repaired Unique Readability: if $d^n v = d^m w$ for precalculus variables $v$ and $w$,
then $n = m$ and $v = w$. -/
theorem unique_readability_precalc {n m : ℕ} {v w : Var}
    (hv : v.isPrecalc) (hw : w.isPrecalc) (h : dPow n v = dPow m w) :
    n = m ∧ v = w := by
  rw [isPrecalc_def] at hv hw
  rcases hv with ⟨i, rfl⟩
  rcases hw with ⟨j, rfl⟩
  have ho := congrArg order h
  have hb := congrArg baseIndex h
  simp only [order_dPow, order_precalc, Nat.add_zero, baseIndex_dPow, baseIndex_precalc] at ho hb
  exact ⟨ho, congrArg precalc hb⟩

/-- Injectivity of $(n, i) \mapsto d^n x_i$. -/
theorem dPow_precalc_inj {n m i j : ℕ}
    (h : dPow n (precalc i) = dPow m (precalc j)) : n = m ∧ i = j := by
  have h1 := unique_readability_precalc (isPrecalc_precalc i) (isPrecalc_precalc j) h
  exact ⟨h1.1, by injection h1.2⟩

/-- Strict order monotonicity in differential order (`n < m`, including `n = 0`). -/
theorem dPow_lt_of_order_lt {n m i j : ℕ} (h : n < m) :
    dPow n (precalc i) < dPow m (precalc j) := by
  rw [lt_def]
  left
  simpa using h

/-- Strict order monotonicity in base index for fixed differential order (`i < j`,
including `i = 0`). -/
theorem dPow_lt_of_index_lt {n i j : ℕ} (h : i < j) :
    dPow n (precalc i) < dPow n (precalc j) := by
  rw [lt_def]
  right
  simpa using h

end Var

namespace Assignment

/-- Shifting an assignment at a single variable, $s(v|s(v)) = s$. -/
theorem update_self (s : Assignment) (v : Var) : Function.update s v (s v) = s :=
  Function.update_eq_self v s

end Assignment

namespace Term

/-- Free variables of `sumList L` are contained in the union of the free variables of elements
of `L`. -/
lemma fv_sumList_subset {L : List Term} {v : Var} (hv : v ∈ (sumList L).fv) :
    ∃ t ∈ L, v ∈ t.fv := by
  induction L with
  | nil => simp at hv
  | cons t ts ih =>
    cases ts with
    | nil => exact ⟨t, by simp, by simpa using hv⟩
    | cons u us =>
      rw [sumList_cons_cons, fv_add, Finset.mem_union] at hv
      rcases hv with ht | hts
      · exact ⟨t, by simp, ht⟩
      · obtain ⟨s, hs, hsv⟩ := ih hts
        exact ⟨s, by simp [hs], hsv⟩

/-- Free variables of `sum m Ts` are contained in the union of `(Ts i).fv`. -/
lemma fv_sum_subset {m : ℕ} {Ts : Fin m → Term} {v : Var} (hv : v ∈ (sum m Ts).fv) :
    ∃ i : Fin m, v ∈ (Ts i).fv := by
  rw [sum_def] at hv
  obtain ⟨t, ht, hvt⟩ := fv_sumList_subset hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  exact ⟨i, hvt⟩

/-- Free variables of `prodList L` are contained in the union of the free variables of elements
of `L`. -/
lemma fv_prodList_subset {L : List Term} {v : Var} (hv : v ∈ (prodList L).fv) :
    ∃ t ∈ L, v ∈ t.fv := by
  induction L with
  | nil => simp at hv
  | cons t ts ih =>
    cases ts with
    | nil => exact ⟨t, by simp, by simpa using hv⟩
    | cons u us =>
      rw [prodList_cons_cons, fv_mul, Finset.mem_union] at hv
      rcases hv with ht | hts
      · exact ⟨t, by simp, ht⟩
      · obtain ⟨s, hs, hsv⟩ := ih hts
        exact ⟨s, by simp [hs], hsv⟩

/-- Subterm membership is transitive. -/
theorem subterms_trans {T U V : Term} (hV : V ∈ U.subterms) (hU : U ∈ T.subterms) :
    V ∈ T.subterms := by
  induction T with
  | var w =>
    simp only [subterms_var, List.mem_singleton] at hU
    rwa [hU] at hV
  | const r =>
    simp only [subterms_const, List.mem_singleton] at hU
    rwa [hU] at hV
  | app n hn f args ih =>
    rw [mem_subterms_app_iff] at hU
    rcases hU with rfl | ⟨i, hi⟩
    · exact hV
    · exact mem_subterms_app_of_mem (ih i hi)

/-- Free variables of any subterm of $T$ are free variables of $T$. -/
theorem fv_subset_of_mem_subterms {T U : Term} (hU : U ∈ T.subterms) : U.fv ⊆ T.fv := by
  induction T with
  | var w =>
    simp only [subterms_var, List.mem_singleton] at hU
    simp [hU]
  | const r =>
    simp only [subterms_const, List.mem_singleton] at hU
    simp [hU]
  | app n hn f args ih =>
    rw [mem_subterms_app_iff] at hU
    rcases hU with rfl | ⟨i, hi⟩
    · exact Finset.Subset.rfl
    · intro v hv
      rw [fv_app]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ih i hi hv⟩

/-- If two assignments agree on all free variables of $T$, they yield the same interpretation. -/
theorem eval_eq_of_eqOn_fv (T : Term) {s₁ s₂ : Assignment}
    (h : ∀ v ∈ T.fv, s₁ v = s₂ v) : T.eval s₁ = T.eval s₂ := by
  induction T with
  | var v => simpa using h v (by simp)
  | const r => simp
  | app n hn f args ih =>
    simp only [eval_app]
    congr 1
    ext i
    exact ih i fun v hv ↦ h v (by
      rw [fv_app]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)

/-- Independence of $T^s$ from non-free variables: changing $s(v)$ when $v \notin \mathrm{FV}(T)$
leaves $T^s$ unchanged. -/
theorem eval_update_of_not_mem_fv {T : Term} {v : Var} (hv : v ∉ T.fv)
    (s : Assignment) (r : ℝ) :
    T.eval (Function.update s v r) = T.eval s := by
  refine T.eval_eq_of_eqOn_fv fun w hw ↦ ?_
  have hne : w ≠ v := fun hweq ↦ hv (hweq ▸ hw)
  exact Function.update_of_ne hne r s

/-- Independence of $T^s$ from $s(v)$ when $v \notin \mathrm{FV}(T)$, in two-assignment form. -/
theorem eval_eq_of_forall_ne_eq {T : Term} {v : Var} (hv : v ∉ T.fv)
    {s₁ s₂ : Assignment} (h : ∀ w, w ≠ v → s₁ w = s₂ w) :
    T.eval s₁ = T.eval s₂ := by
  refine T.eval_eq_of_eqOn_fv fun w hw ↦ ?_
  exact h w (fun hweq ↦ hv (hweq ▸ hw))

/-- Reflexivity of semantic equivalence. -/
@[refl]
theorem SemanticEquiv.refl (T : Term) : T ≡ₜ T := fun _ ↦ rfl

/-- Symmetry of semantic equivalence. -/
@[symm]
theorem SemanticEquiv.symm {T U : Term} (h : T ≡ₜ U) : U ≡ₜ T := fun s ↦ (h s).symm

/-- Transitivity of semantic equivalence. -/
@[trans]
theorem SemanticEquiv.trans {T U V : Term} (h₁ : T ≡ₜ U) (h₂ : U ≡ₜ V) : T ≡ₜ V :=
  fun s ↦ (h₁ s).trans (h₂ s)

/-- `SemanticEquiv` is an equivalence relation on `Term`. -/
theorem SemanticEquiv.equivalence : Equivalence SemanticEquiv :=
  ⟨SemanticEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Semantic equivalence respects $n$-ary function application. -/
theorem SemanticEquiv.app_congr {n : ℕ} {hn : 0 < n} {f : (Fin n → ℝ) → ℝ}
    {args₁ args₂ : Fin n → Term} (h : ∀ i : Fin n, args₁ i ≡ₜ args₂ i) :
    app n hn f args₁ ≡ₜ app n hn f args₂ := fun s ↦ by
  simp only [eval_app]
  congr 1
  ext i
  exact h i s

/-- Semantic equivalence respects unary function application. -/
theorem SemanticEquiv.app1_congr {f : ℝ → ℝ} {T₁ T₂ : Term} (h : T₁ ≡ₜ T₂) :
    app1 f T₁ ≡ₜ app1 f T₂ := fun s ↦ by
  simp [h s]

/-- Semantic equivalence respects binary function application. -/
theorem SemanticEquiv.app2_congr {f : ℝ → ℝ → ℝ} {T₁ T₂ U₁ U₂ : Term}
    (h₁ : T₁ ≡ₜ T₂) (h₂ : U₁ ≡ₜ U₂) : app2 f T₁ U₁ ≡ₜ app2 f T₂ U₂ := fun s ↦ by
  simp [h₁ s, h₂ s]

/-- Semantic equivalence respects term addition. -/
theorem SemanticEquiv.add_congr {T₁ T₂ U₁ U₂ : Term}
    (h₁ : T₁ ≡ₜ T₂) (h₂ : U₁ ≡ₜ U₂) : add T₁ U₁ ≡ₜ add T₂ U₂ := fun s ↦ by
  simp [h₁ s, h₂ s]

/-- Semantic equivalence respects term multiplication. -/
theorem SemanticEquiv.mul_congr {T₁ T₂ U₁ U₂ : Term}
    (h₁ : T₁ ≡ₜ T₂) (h₂ : U₁ ≡ₜ U₂) : mul T₁ U₁ ≡ₜ mul T₂ U₂ := fun s ↦ by
  simp [h₁ s, h₂ s]

/-- Semantic equivalence respects finite indexed sums `Term.sum`. -/
theorem SemanticEquiv.sum_congr {m : ℕ} {Ts Us : Fin m → Term}
    (h : ∀ i : Fin m, Ts i ≡ₜ Us i) : sum m Ts ≡ₜ sum m Us := fun s ↦ by
  simp only [eval_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h i s

/-- Semantic equivalence respects list sums `Term.sumList`. -/
theorem SemanticEquiv.sumList_congr {L₁ L₂ : List Term}
    (h : List.Forall₂ SemanticEquiv L₁ L₂) : sumList L₁ ≡ₜ sumList L₂ := by
  induction h with
  | nil => exact SemanticEquiv.refl _
  | cons hhead _ ih =>
    intro s
    simp only [eval_sumList, List.map_cons, List.sum_cons]
    have hs := ih s
    simp only [eval_sumList] at hs
    rw [hhead s, hs]

/-- Semantic equivalence respects finite indexed products `Term.prod`. -/
theorem SemanticEquiv.prod_congr {m : ℕ} {Ts Us : Fin m → Term}
    (h : ∀ i : Fin m, Ts i ≡ₜ Us i) : prod m Ts ≡ₜ prod m Us := fun s ↦ by
  simp only [eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ h i s

/-- Semantic equivalence respects list products `Term.prodList`. -/
theorem SemanticEquiv.prodList_congr {L₁ L₂ : List Term}
    (h : List.Forall₂ SemanticEquiv L₁ L₂) : prodList L₁ ≡ₜ prodList L₂ := by
  induction h with
  | nil => exact SemanticEquiv.refl _
  | cons hhead _ ih =>
    intro s
    simp only [eval_prodList, List.map_cons, List.prod_cons]
    have hs := ih s
    simp only [eval_prodList] at hs
    rw [hhead s, hs]

/-- Commutativity of term addition under semantic equivalence. -/
theorem SemanticEquiv.add_comm (T U : Term) : add T U ≡ₜ add U T := fun s ↦ by
  simp [_root_.add_comm]

/-- Associativity of term addition under semantic equivalence. -/
theorem SemanticEquiv.add_assoc (T U V : Term) : add (add T U) V ≡ₜ add T (add U V) :=
  fun s ↦ by simp [_root_.add_assoc]

/-- Left additive identity under semantic equivalence. -/
theorem SemanticEquiv.zero_add (T : Term) : add (.const 0) T ≡ₜ T := fun s ↦ by
  simp

/-- Right additive identity under semantic equivalence. -/
theorem SemanticEquiv.add_zero (T : Term) : add T (.const 0) ≡ₜ T := fun s ↦ by
  simp

/-- Commutativity of term multiplication under semantic equivalence. -/
theorem SemanticEquiv.mul_comm (T U : Term) : mul T U ≡ₜ mul U T := fun s ↦ by
  simp [_root_.mul_comm]

/-- Associativity of term multiplication under semantic equivalence. -/
theorem SemanticEquiv.mul_assoc (T U V : Term) : mul (mul T U) V ≡ₜ mul T (mul U V) :=
  fun s ↦ by simp [_root_.mul_assoc]

/-- Left multiplicative identity under semantic equivalence. -/
theorem SemanticEquiv.one_mul (T : Term) : mul (.const 1) T ≡ₜ T := fun s ↦ by
  simp

/-- Right multiplicative identity under semantic equivalence. -/
theorem SemanticEquiv.mul_one (T : Term) : mul T (.const 1) ≡ₜ T := fun s ↦ by
  simp

/-- Left multiplicative annihilation by zero under semantic equivalence. -/
theorem SemanticEquiv.zero_mul (T : Term) : mul (.const 0) T ≡ₜ .const 0 := fun s ↦ by
  simp

/-- Right multiplicative annihilation by zero under semantic equivalence. -/
theorem SemanticEquiv.mul_zero (T : Term) : mul T (.const 0) ≡ₜ .const 0 := fun s ↦ by
  simp

/-- Left distributivity of term multiplication over addition under semantic equivalence. -/
theorem SemanticEquiv.mul_add (T U V : Term) : mul T (add U V) ≡ₜ add (mul T U) (mul T V) :=
  fun s ↦ by simp [_root_.mul_add]

/-- Right distributivity of term multiplication over addition under semantic equivalence. -/
theorem SemanticEquiv.add_mul (T U V : Term) : mul (add T U) V ≡ₜ add (mul T V) (mul U V) :=
  fun s ↦ by simp [_root_.add_mul]

/-- In `T.ofv`, variables of lower differential order precede variables of higher differential
order (covering both `0 < n < m` and `0 ≤ n < m`). -/
theorem ofv_ordered_order (T : Term) {a b n m i j : ℕ}
    (ha : a < T.ofv.length) (hb : b < T.ofv.length)
    (hva : T.ofv[a] = Var.dPow n (.precalc i))
    (hvb : T.ofv[b] = Var.dPow m (.precalc j))
    (hnm : n < m) : a < b := by
  by_contra hba
  have hab : b ≤ a := Nat.le_of_not_lt hba
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have h1 := hva.symm.trans hvb
    have := (Var.dPow_precalc_inj h1).1
    omega
  · have hpair : T.ofv[b] < T.ofv[a] :=
      List.pairwise_iff_getElem.mp (ofv_pairwise_lt T) b a hb ha hlt
    rw [hva, hvb] at hpair
    have hlt2 := Var.dPow_lt_of_order_lt (i := i) (j := j) hnm
    exact absurd (lt_trans hpair hlt2) (lt_irrefl _)

/-- In `T.ofv`, among variables of the same differential order, smaller base index precedes
larger base index (covering both `0 < i < j` and `0 ≤ i < j`). -/
theorem ofv_ordered_index (T : Term) {a b n i j : ℕ}
    (ha : a < T.ofv.length) (hb : b < T.ofv.length)
    (hva : T.ofv[a] = Var.dPow n (.precalc i))
    (hvb : T.ofv[b] = Var.dPow n (.precalc j))
    (hij : i < j) : a < b := by
  by_contra hba
  have hab : b ≤ a := Nat.le_of_not_lt hba
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have h1 := hva.symm.trans hvb
    have := (Var.dPow_precalc_inj h1).2
    omega
  · have hpair : T.ofv[b] < T.ofv[a] :=
      List.pairwise_iff_getElem.mp (ofv_pairwise_lt T) b a hb ha hlt
    rw [hva, hvb] at hpair
    have hlt2 := Var.dPow_lt_of_index_lt (n := n) hij
    exact absurd (lt_trans hpair hlt2) (lt_irrefl _)

/-- Concrete check on the paper's `OFV` example:
`OFV(e^{x₁ + x₃ + x₂ + x₂ + x₉₉} dx₁ d³x₁ dx₂ d⁵⁰x₀) = [x₁, x₂, x₃, x₉₉, dx₁, dx₂, d³x₁, d⁵⁰x₀]`. -/
theorem ofv_paper_example :
    let x1 : Term := .var (.precalc 1)
    let x2 : Term := .var (.precalc 2)
    let x3 : Term := .var (.precalc 3)
    let x99 : Term := .var (.precalc 99)
    let dx1 : Term := .var (Var.dPow 1 (.precalc 1))
    let dx2 : Term := .var (Var.dPow 1 (.precalc 2))
    let d3x1 : Term := .var (Var.dPow 3 (.precalc 1))
    let d50x0 : Term := .var (Var.dPow 50 (.precalc 0))
    let T : Term :=
      mul (mul (mul (mul (app1 (fun z ↦ z) (add (add (add (add x1 x3) x2) x2) x99)) dx1) d3x1)
        dx2) d50x0
    T.ofv =
      [.precalc 1, .precalc 2, .precalc 3, .precalc 99,
       Var.dPow 1 (.precalc 1), Var.dPow 1 (.precalc 2),
       Var.dPow 3 (.precalc 1), Var.dPow 50 (.precalc 0)] := by
  intro x1 x2 x3 x99 dx1 dx2 d3x1 d50x0 T
  let target : List Var :=
    [.precalc 1, .precalc 2, .precalc 3, .precalc 99,
     Var.dPow 1 (.precalc 1), Var.dPow 1 (.precalc 2),
     Var.dPow 3 (.precalc 1), Var.dPow 50 (.precalc 0)]
  have hlt : target.Pairwise (· < ·) := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
        (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ .nil))))))) <;>
      simp [Var.lt_def]
  rw [ofv_def]
  refine List.Perm.eq_of_pairwise' (T.fv.pairwise_sort (· ≤ ·)) (hlt.imp le_of_lt) ?_
  refine (List.perm_of_nodup_nodup_toFinset_eq (hlt.imp ne_of_lt)
    (T.fv.sort_nodup (· ≤ ·)) ?_).symm
  rw [Finset.sort_toFinset]
  ext v
  dsimp only [T, target, x1, x2, x3, x99, dx1, dx2, d3x1, d50x0]
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
    fv_mul, fv_app1, fv_add, fv_var, Finset.mem_union, Finset.mem_singleton]
  tauto

end Term

end Papers.arxiv_2211_04578
