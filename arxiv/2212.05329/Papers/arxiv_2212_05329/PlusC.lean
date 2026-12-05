module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nayana Shibu Deepthi, "Super edge-magic
   total strength of some unicyclic graphs", arXiv:2212.05329, https://arxiv.org/abs/2212.05329v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_05329.Basic
public import Papers.arxiv_2212_05329.SwaminathanJeyanthi
public import Papers.arxiv_2212_05329.Uniform

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unicyclic Graphs with Added Pendants at One Vertex ($G_{n,k,c}$)

This module formalizes Section 2 of Nayana Shibu Deepthi,
*Super edge-magic total strength of some unicyclic graphs*, `arXiv:2212.05329`
(`main.tex`, lines 171–346), proving Theorem `\label{thm:k+c}` and
Examples 1–2 (`G_{5,2,3}` and `G_{9,3,4}`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_05329`:

* `Papers.arxiv_2212_05329.kPlus`, `Papers.arxiv_2212_05329.kPlus_def`,
  `Papers.arxiv_2212_05329.unicyclicPlusGraph`,
  `Papers.arxiv_2212_05329.unicyclicPlusGraph_def`, `Papers.arxiv_2212_05329.sum_kPlus_eq`,
  `Papers.arxiv_2212_05329.card_vertex_unicyclicPlusGraph`,
  `Papers.arxiv_2212_05329.card_edgeFinset_unicyclicPlusGraph`,
  `Papers.arxiv_2212_05329.edgeSet_ncard_unicyclicPlusGraph`: the unicyclic graph family
  `G_{n,k,c}`.
* `Papers.arxiv_2212_05329.antitone_kPlus_comp_swap`,
  `Papers.arxiv_2212_05329.le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPlusGraph`:
  lower bound on magic constants of `G_{n,k,c}` (`\eqref{eq:lb_k+c}`).
* `Papers.arxiv_2212_05329.unicyclicPlusIsoAttachSingle`,
  `Papers.arxiv_2212_05329.unicyclicPlusIsoAttachSingle_def`,
  `Papers.arxiv_2212_05329.exists_isSuperEdgeMagicTotalWith_unicyclicPlusGraph`,
  `Papers.arxiv_2212_05329.unicyclicPlusGraph_isSuperEdgeMagicTotal`:
  pendant-attachment realization and super edge-magic total labeling of `G_{n,k,c}` via
  Theorem `\label{thm:new}` (`SimpleGraph.IsSuperEdgeMagicTotalWith.attachPendants_single`).
* `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPlusGraph`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPlusGraph_of_lt_div`:
  exact super edge-magic total strength `2 * n * (k + 1) + 2 * c + (n + 3) / 2`.
* `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPlusGraph_five_two_three`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPlusGraph_nine_three_four`:
  Examples 1 and 2 (`sm(G_{5,2,3}) = 40` and `sm(G_{9,3,4}) = 86`).

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{sec:3}`,
lines 171–346):

* Definition of `G_{n,k,c}` (line 173): `Papers.arxiv_2212_05329.kPlus`,
  `Papers.arxiv_2212_05329.unicyclicPlusGraph`.
* Theorem `\label{thm:k+c}` (lines 258–338):
  `Papers.arxiv_2212_05329.unicyclicPlusGraph_isSuperEdgeMagicTotal`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPlusGraph`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPlusGraph_of_lt_div`.
* Examples (lines 340–346):
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPlusGraph_five_two_three`,
  `Papers.arxiv_2212_05329.superEdgeMagicTotalStrength_unicyclicPlusGraph_nine_three_four`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_05329

open SimpleGraph

/-! ### 1. Definition and Combinatorics of `G_{n,k,c}` -/

section PlusGraphDefs

/-- Pendant-count sequence for `G_{n,k,c} := G(n; k, ..., k, k + c)`: assigns `k + c` pendants to
the last cycle vertex `⟨n - 1, _⟩` and `k` pendants to all earlier vertices. -/
def kPlus (n k c : ℕ) : Fin n → ℕ :=
  fun i ↦ if i.1 + 1 = n then k + c else k

lemma kPlus_def (n k c : ℕ) :
    kPlus n k c = fun i : Fin n ↦ if i.1 + 1 = n then k + c else k := by
  rfl

@[simp]
lemma kPlus_apply_last {n k c : ℕ} {i : Fin n} (hi : i.1 + 1 = n) :
    kPlus n k c i = k + c :=
  ite_eq_left hi

@[simp]
lemma kPlus_apply_ne {n k c : ℕ} {i : Fin n} (hi : i.1 + 1 ≠ n) :
    kPlus n k c i = k :=
  ite_eq_right hi

/-- The unicyclic graph `G_{n,k,c} := G(n; k, ..., k, k + c)` on `n * (k + 1) + c` vertices. -/
abbrev unicyclicPlusGraph (n k c : ℕ) :
    SimpleGraph (Fin n ⊕ Σ i : Fin n, Fin (kPlus n k c i)) :=
  unicyclicPendantGraph n (kPlus n k c)

lemma unicyclicPlusGraph_def (n k c : ℕ) :
    unicyclicPlusGraph n k c = unicyclicPendantGraph n (kPlus n k c) := rfl

/-- Total number of attached pendant vertices in `G_{n,k,c}` (`1 ≤ n`). -/
theorem sum_kPlus_eq {n : ℕ} (hn : 1 ≤ n) (k c : ℕ) :
    ∑ i : Fin n, kPlus n k c i = n * k + c := by
  have hsplit : ∀ i : Fin n, kPlus n k c i = k + if i = ⟨n - 1, by omega⟩ then c else 0 := by
    intro i
    by_cases hi : i.1 + 1 = n
    · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [kPlus_apply_last hi, ite_eq_left hieq]
    · have hine : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ hi (by subst h; dsimp only; omega)
      rw [kPlus_apply_ne hi, ite_eq_right hine, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- Vertex cardinality (`Nat.card`) of `unicyclicPlusGraph n k c` (`1 ≤ n`). -/
theorem card_vertex_unicyclicPlusGraph {n : ℕ} (hn : 1 ≤ n) (k c : ℕ) :
    Nat.card (Fin n ⊕ Σ i : Fin n, Fin (kPlus n k c i)) = n * (k + 1) + c := by
  rw [natCard_vertex_unicyclicPendantGraph, sum_kPlus_eq hn k c]
  ring

/-- Edge cardinality (`edgeFinset.card`) of `unicyclicPlusGraph n k c` (`3 ≤ n`). -/
theorem card_edgeFinset_unicyclicPlusGraph {n : ℕ} (hn : 3 ≤ n) (k c : ℕ) :
    (unicyclicPlusGraph n k c).edgeFinset.card = n * (k + 1) + c := by
  rw [card_edgeFinset_unicyclicPendantGraph hn (kPlus n k c), sum_kPlus_eq (by omega) k c]
  ring

/-- Edge cardinality (`edgeSet.ncard`) of `unicyclicPlusGraph n k c` (`3 ≤ n`). -/
theorem edgeSet_ncard_unicyclicPlusGraph {n : ℕ} (hn : 3 ≤ n) (k c : ℕ) :
    (unicyclicPlusGraph n k c).edgeSet.ncard = n * (k + 1) + c := by
  rw [edgeSet_ncard_unicyclicPendantGraph hn (kPlus n k c), sum_kPlus_eq (by omega) k c]
  ring

end PlusGraphDefs

/-! ### 2. Lower Bound on Magic Constants (`\eqref{eq:lb_k+c}`) -/

section PlusLowerBound

private lemma two_mul_sum_fin_val_plus (n : ℕ) : 2 * ∑ j : Fin n, j.1 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

/-- Swapping `0` and `n - 1` orders `kPlus n k c` descendingly when `3 ≤ n`. -/
theorem antitone_kPlus_comp_swap {n : ℕ} (hn : 3 ≤ n) (k c : ℕ) :
    Antitone (kPlus n k c ∘ Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩) := by
  intro i j hij
  let z : Fin n := ⟨0, by omega⟩
  let lst : Fin n := ⟨n - 1, by omega⟩
  change kPlus n k c (Equiv.swap z lst j) ≤ kPlus n k c (Equiv.swap z lst i)
  by_cases hi0 : i = z
  · rw [hi0, Equiv.swap_apply_left, kPlus_apply_last (i := lst) (by dsimp only [lst]; omega)]
    by_cases hj : (Equiv.swap z lst j).1 + 1 = n
    · rw [kPlus_apply_last hj]
    · rw [kPlus_apply_ne hj]; omega
  · have hiz : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    have hj_lt : 0 < j.1 := lt_of_lt_of_le (Nat.pos_of_ne_zero hiz) hij
    have hne_z : j ≠ z := fun h ↦ by have := congrArg Fin.val h; dsimp only [z] at this; omega
    have hne_lst : Equiv.swap z lst j ≠ lst := fun h ↦
      hne_z ((Equiv.swap z lst).injective (h.trans (Equiv.swap_apply_left z lst).symm))
    have hval : (Equiv.swap z lst j).1 + 1 ≠ n := fun h ↦ by
      have h1 : (Equiv.swap z lst j).1 = n - 1 := by omega
      exact hne_lst (Fin.ext (h1.trans (show n - 1 = lst.1 from rfl)))
    rw [kPlus_apply_ne hval]
    by_cases hi_last : (Equiv.swap z lst i).1 + 1 = n
    · rw [kPlus_apply_last hi_last]; omega
    · rw [kPlus_apply_ne hi_last]

/-- Lower bound on magic constants of `unicyclicPlusGraph n k c`: for odd `n ≥ 3` and
`(n - 3) * c < 2 * n * (k + 1)`, every super edge-magic total labeling has magic constant at least
`2 * n * (k + 1) + 2 * c + (n + 3) / 2`. -/
theorem le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPlusGraph
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k c : ℕ)
    (hbound : (n - 3) * c < 2 * n * (k + 1))
    {f : (Fin n ⊕ Σ i : Fin n, Fin (kPlus n k c i)) ⊕ (unicyclicPlusGraph n k c).edgeSet → ℕ}
    {c' : ℕ} (hf : (unicyclicPlusGraph n k c).IsSuperEdgeMagicTotalWith f c') :
    2 * n * (k + 1) + 2 * c + (n + 3) / 2 ≤ c' := by
  obtain ⟨s, rfl⟩ := hodd
  have hs : 1 ≤ s := by omega
  let z : Fin (2 * s + 1) := ⟨0, by omega⟩
  let lst : Fin (2 * s + 1) := ⟨2 * s + 1 - 1, by omega⟩
  let σ : Equiv.Perm (Fin (2 * s + 1)) := Equiv.swap z lst
  have hanti := antitone_kPlus_comp_swap hn k c
  have hlb := le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPendantGraph
    hn (kPlus (2 * s + 1) k c) hanti hf
  have hsum_k : ∑ i : Fin (2 * s + 1), kPlus (2 * s + 1) k c i = (2 * s + 1) * k + c :=
    sum_kPlus_eq (by omega) k c
  have hterm : ∀ j : Fin (2 * s + 1),
      (j.1 : ℚ) * (kPlus (2 * s + 1) k c (σ j) : ℚ) = (j.1 : ℚ) * (k : ℚ) := by
    intro j
    by_cases hj : j = z
    · subst hj; simp [z]
    · have hne_lst : σ j ≠ lst := fun h ↦
        hj (σ.injective (h.trans (Equiv.swap_apply_left z lst).symm))
      have hval : (σ j).1 + 1 ≠ 2 * s + 1 := fun h ↦
        hne_lst (Fin.ext (show (σ j).1 = lst.1 by dsimp only [lst]; omega))
      rw [kPlus_apply_ne hval]
  have h2j : (∑ j : Fin (2 * s + 1), (j.1 : ℚ)) = (2 * s + 1 : ℚ) * (s : ℚ) := by
    have hnat := two_mul_sum_fin_val_plus (2 * s + 1)
    have hq : (2 : ℚ) * ∑ j : Fin (2 * s + 1), (j.1 : ℚ) =
        (2 * s + 1 : ℚ) * (2 * (s : ℚ)) := by
      calc (2 : ℚ) * ∑ j : Fin (2 * s + 1), (j.1 : ℚ)
          = ((2 * ∑ j : Fin (2 * s + 1), j.1 : ℕ) : ℚ) := by push_cast; rfl
        _ = (((2 * s + 1) * (2 * s) : ℕ) : ℚ) := by rw [hnat, Nat.add_sub_cancel]
        _ = (2 * s + 1 : ℚ) * (2 * (s : ℚ)) := by push_cast; rfl
    linarith
  have hnum_eq :
      ∑ j : Fin (2 * s + 1), (j.1 : ℚ) * (kPlus (2 * s + 1) k c (σ j) : ℚ) +
          (2 * s + 1 : ℚ) * ((2 * s + 1 : ℚ) - 1) / 2 =
        (2 * s + 1 : ℚ) * (s : ℚ) * ((k : ℚ) + 1) := by
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), ← Finset.sum_mul, h2j]
    ring
  have hden_eq :
      ((2 * s + 1 + ∑ i : Fin (2 * s + 1), kPlus (2 * s + 1) k c i : ℕ) : ℚ) =
        (2 * s + 1 : ℚ) * ((k : ℚ) + 1) + (c : ℚ) := by
    rw [hsum_k]
    push_cast
    ring
  have hsum_cast : (2 * s + 1 : ℚ) + ∑ i : Fin (2 * s + 1), (kPlus (2 * s + 1) k c i : ℚ) =
      (2 * s + 1 : ℚ) * ((k : ℚ) + 1) + (c : ℚ) := by
    simpa using hden_eq
  let q : ℚ := (2 * s + 1 : ℚ) * ((k : ℚ) + 1) + (c : ℚ)
  have hq_pos : 0 < q := by
    have hq_nat : 0 < (2 * s + 1) * (k + 1) + c := by nlinarith
    dsimp only [q]
    exact_mod_cast hq_nat
  have hbound_rat : ((s : ℚ) - 1) * (c : ℚ) < (2 * s + 1 : ℚ) * ((k : ℚ) + 1) := by
    have hnat : (2 * s - 2) * c < 2 * (2 * s + 1) * (k + 1) := by
      simpa [show 2 * s + 1 - 3 = 2 * s - 2 by omega] using hbound
    have hcast : ((2 * s - 2 : ℕ) : ℚ) * (c : ℚ) < 2 * (2 * s + 1 : ℚ) * ((k : ℚ) + 1) := by
      exact_mod_cast hnat
    have hsub : ((2 * s - 2 : ℕ) : ℚ) = 2 * ((s : ℚ) - 1) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsub] at hcast
    linarith
  have hs_lt : (s : ℚ) - 1 < ((2 * s + 1 : ℚ) * (s : ℚ) * ((k : ℚ) + 1)) / q := by
    rw [lt_div_iff₀ hq_pos]
    dsimp only [q]
    linarith
  have hlb' : (2 : ℚ) * q + 2 + ((s : ℚ) - 1) < (c' : ℚ) := by
    push_cast at hlb
    have hden_rat :
        (2 * (s : ℚ) + 1 + ∑ i : Fin (2 * s + 1), (kPlus (2 * s + 1) k c i : ℚ)) = q := by
      simpa [q] using hsum_cast
    have hnum_rat :
        ∑ j : Fin (2 * s + 1),
            (j.1 : ℚ) * (kPlus (2 * s + 1) k c ((Equiv.swap ⟨0, by omega⟩ ⟨2 * s, by omega⟩) j) :
              ℚ) + (2 * (s : ℚ) + 1) * ((2 * (s : ℚ) + 1) - 1) / 2 =
          (2 * (s : ℚ) + 1) * (s : ℚ) * ((k : ℚ) + 1) := by
      simpa [σ, z, lst] using hnum_eq
    rw [hden_rat, hnum_rat] at hlb
    linarith
  have hnat_lt : 2 * ((2 * s + 1) * (k + 1) + c) + s + 1 < c' := by
    have hq_sub : ((2 * ((2 * s + 1) * (k + 1) + c) + s + 1 : ℕ) : ℚ) < (c' : ℚ) := by
      push_cast
      dsimp only [q] at hlb'
      linarith
    exact_mod_cast hq_sub
  have hdiv_s : (2 * s + 1 + 3) / 2 = s + 2 := by omega
  have hfinal :
      2 * (2 * s + 1) * (k + 1) + 2 * c + (2 * s + 1 + 3) / 2 =
        2 * ((2 * s + 1) * (k + 1) + c) + s + 2 := by
    rw [hdiv_s]; ring
  rw [hfinal]
  omega

end PlusLowerBound

/-! ### 3. Pendant-Attachment Realization and Upper Bound -/

section PlusUpperBound

private lemma sigma_fin_eq_plus {α : Type*} {f : α → ℕ} {a b : α}
    {x : Fin (f a)} {y : Fin (f b)} (hab : a = b) (hval : x.1 = y.1) :
    (⟨a, x⟩ : Σ i, Fin (f i)) = ⟨b, y⟩ := by
  subst hab
  exact congrArg (Sigma.mk a) (Fin.ext hval)

/-- Graph isomorphism realizing `unicyclicPlusGraph n k c` as attaching `c` pendant vertices to
`Sum.inl ⟨n - 1, _⟩` in the uniform graph `unicyclicPendantGraph n (fun _ ↦ k)`. -/
def unicyclicPlusIsoAttachSingle {n : ℕ} (hn : 1 ≤ n) (k c : ℕ) :
    unicyclicPlusGraph n k c ≃g
      (unicyclicPendantGraph n (fun _ ↦ k)).attachPendants
        (fun v ↦ if v = Sum.inl ⟨n - 1, by omega⟩ then c else 0) where
  toFun
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr ⟨i, j⟩ =>
      if hi : i.1 + 1 = n then
        if hj : j.1 < k then Sum.inl (Sum.inr ⟨i, ⟨j.1, hj⟩⟩)
        else
          Sum.inr ⟨Sum.inl ⟨n - 1, by omega⟩, ⟨j.1 - k, by
            have hjlt : j.1 < k + c := Nat.lt_of_lt_of_eq j.isLt (kPlus_apply_last hi)
            rw [ite_eq_left rfl]
            omega⟩⟩
      else
        Sum.inl (Sum.inr ⟨i, ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (kPlus_apply_ne hi)⟩⟩)
  invFun
    | Sum.inl (Sum.inl i) => Sum.inl i
    | Sum.inl (Sum.inr ⟨i, j⟩) =>
      Sum.inr ⟨i, ⟨j.1, by
        have hjlt := j.isLt
        by_cases hi : i.1 + 1 = n
        · rw [kPlus_apply_last hi]; omega
        · rw [kPlus_apply_ne hi]; exact hjlt⟩⟩
    | Sum.inr ⟨v, j⟩ =>
      if hv : v = Sum.inl ⟨n - 1, by omega⟩ then
        Sum.inr ⟨⟨n - 1, by omega⟩, ⟨k + j.1, by
          have hjlt : j.1 < c :=
            Nat.lt_of_lt_of_eq j.isLt (by rw [hv, ite_eq_left rfl])
          rw [kPlus_apply_last (by dsimp only; omega)]
          omega⟩⟩
      else Fin.elim0 (Fin.cast (by simp [hv]) j)
  left_inv := by
    rintro (i | ⟨i, j⟩)
    · rfl
    · dsimp only
      by_cases hi : i.1 + 1 = n
      · rw [dite_eq_left hi]
        by_cases hj : j.1 < k
        · rw [dite_eq_left hj]
        · rw [dite_eq_right hj]; dsimp only; rw [dite_eq_left rfl]
          have hi_eq : (⟨n - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
          refine congrArg Sum.inr (sigma_fin_eq_plus hi_eq ?_)
          dsimp only
          omega
      · rw [dite_eq_right hi]
  right_inv := by
    rintro ((i | ⟨i, j⟩) | ⟨v, j⟩)
    · rfl
    · dsimp only
      by_cases hi : i.1 + 1 = n
      · rw [dite_eq_left hi, dite_eq_left j.isLt]
      · rw [dite_eq_right hi]
    · dsimp only
      rcases v with i | p
      · by_cases hi : i = ⟨n - 1, by omega⟩
        · cases hi
          rw [dite_eq_left rfl]
          dsimp only
          rw [dite_eq_left (by omega), dite_eq_right (by omega)]
          refine congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
          dsimp only
          omega
        · exact Fin.elim0 (Fin.cast (by simp [hi]) j)
      · exact Fin.elim0 (Fin.cast (by simp) j)
  map_rel_iff' := by
    intro x y
    rcases x with i₁ | ⟨i₁, j₁⟩ <;> rcases y with i₂ | ⟨i₂, j₂⟩ <;>
      dsimp only [Equiv.coe_fn_mk]
    · simp [unicyclicPlusGraph]
    · by_cases hi₂ : i₂.1 + 1 = n
      · rw [dite_eq_left hi₂]
        by_cases hj₂ : j₂.1 < k
        · rw [dite_eq_left hj₂]; simp [unicyclicPlusGraph]
        · rw [dite_eq_right hj₂]
          simp only [attachPendants_adj_inl_inr, Sum.inl.injEq, unicyclicPlusGraph,
            unicyclicPendantGraph_def]
          exact ⟨fun h ↦ by subst h; exact Fin.ext (by dsimp only; omega),
            fun h ↦ by subst h; exact Fin.ext (by dsimp only; omega)⟩
      · rw [dite_eq_right hi₂]; simp [unicyclicPlusGraph]
    · by_cases hi₁ : i₁.1 + 1 = n
      · rw [dite_eq_left hi₁]
        by_cases hj₁ : j₁.1 < k
        · rw [dite_eq_left hj₁]; simp [unicyclicPlusGraph]
        · rw [dite_eq_right hj₁]
          simp only [attachPendants_adj_inr_inl, Sum.inl.injEq, unicyclicPlusGraph,
            unicyclicPendantGraph_def]
          exact ⟨fun h ↦ by subst h; exact Fin.ext (by dsimp only; omega),
            fun h ↦ by subst h; exact Fin.ext (by dsimp only; omega)⟩
      · rw [dite_eq_right hi₁]; simp [unicyclicPlusGraph]
    · by_cases hi₁ : i₁.1 + 1 = n <;> by_cases hi₂ : i₂.1 + 1 = n
      · rw [dite_eq_left hi₁, dite_eq_left hi₂]
        by_cases hj₁ : j₁.1 < k <;> by_cases hj₂ : j₂.1 < k <;>
          simp [hj₁, hj₂, unicyclicPlusGraph]
      · rw [dite_eq_left hi₁, dite_eq_right hi₂]
        by_cases hj₁ : j₁.1 < k <;> simp [hj₁, unicyclicPlusGraph]
      · rw [dite_eq_right hi₁, dite_eq_left hi₂]
        by_cases hj₂ : j₂.1 < k <;> simp [hj₂, unicyclicPlusGraph]
      · rw [dite_eq_right hi₁, dite_eq_right hi₂]; simp [unicyclicPlusGraph]

lemma unicyclicPlusIsoAttachSingle_def {n : ℕ} (hn : 1 ≤ n) (k c : ℕ) :
    (unicyclicPlusIsoAttachSingle hn k c :
        (Fin n ⊕ Σ i : Fin n, Fin (kPlus n k c i)) →
          (Fin n ⊕ Σ _ : Fin n, Fin k) ⊕
            Σ v : (Fin n ⊕ Σ _ : Fin n, Fin k),
              Fin (if v = Sum.inl ⟨n - 1, by omega⟩ then c else 0)) = fun
      | Sum.inl i => Sum.inl (Sum.inl i)
      | Sum.inr ⟨i, j⟩ =>
        if hi : i.1 + 1 = n then
          if hj : j.1 < k then Sum.inl (Sum.inr ⟨i, ⟨j.1, hj⟩⟩)
          else
            Sum.inr ⟨Sum.inl ⟨n - 1, by omega⟩, ⟨j.1 - k, by
              have hjlt : j.1 < k + c := Nat.lt_of_lt_of_eq j.isLt (kPlus_apply_last hi)
              rw [ite_eq_left rfl]
              omega⟩⟩
        else
          Sum.inl (Sum.inr ⟨i, ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (kPlus_apply_ne hi)⟩⟩) := by
  simp only [unicyclicPlusIsoAttachSingle]
  rfl

@[simp]
lemma unicyclicPlusIsoAttachSingle_apply_inl {n : ℕ} (hn : 1 ≤ n) (k c : ℕ) (i : Fin n) :
    unicyclicPlusIsoAttachSingle hn k c (Sum.inl i) = Sum.inl (Sum.inl i) := by
  simp only [unicyclicPlusIsoAttachSingle]
  rfl

@[simp]
lemma unicyclicPlusIsoAttachSingle_apply_inr_ne {n : ℕ} (hn : 1 ≤ n) (k c : ℕ)
    {i : Fin n} (hi : i.1 + 1 ≠ n) (j : Fin (kPlus n k c i)) :
    unicyclicPlusIsoAttachSingle hn k c (Sum.inr ⟨i, j⟩) =
      Sum.inl (Sum.inr ⟨i, ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (kPlus_apply_ne hi)⟩⟩) := by
  change (if hi' : i.1 + 1 = n then _ else _) = _
  rw [dite_eq_right hi]

@[simp]
lemma unicyclicPlusIsoAttachSingle_apply_inr_lt {n : ℕ} (hn : 1 ≤ n) (k c : ℕ)
    {i : Fin n} (hi : i.1 + 1 = n) {j : Fin (kPlus n k c i)} (hj : j.1 < k) :
    unicyclicPlusIsoAttachSingle hn k c (Sum.inr ⟨i, j⟩) =
      Sum.inl (Sum.inr ⟨i, ⟨j.1, hj⟩⟩) := by
  change (if hi' : i.1 + 1 = n then _ else _) = _
  rw [dite_eq_left hi, dite_eq_left hj]

@[simp]
lemma unicyclicPlusIsoAttachSingle_apply_inr_le {n : ℕ} (hn : 1 ≤ n) (k c : ℕ)
    {i : Fin n} (hi : i.1 + 1 = n) {j : Fin (kPlus n k c i)} (hj : k ≤ j.1) :
    unicyclicPlusIsoAttachSingle hn k c (Sum.inr ⟨i, j⟩) =
      Sum.inr ⟨Sum.inl ⟨n - 1, by omega⟩, ⟨j.1 - k, by
        have hjlt : j.1 < k + c := Nat.lt_of_lt_of_eq j.isLt (kPlus_apply_last hi)
        rw [ite_eq_left rfl]
        omega⟩⟩ := by
  change (if hi' : i.1 + 1 = n then _ else _) = _
  rw [dite_eq_left hi, dite_eq_right (Nat.not_lt.mpr hj)]

@[simp]
lemma unicyclicPlusIsoAttachSingle_symm_apply_inl_inl {n : ℕ} (hn : 1 ≤ n) (k c : ℕ)
    (i : Fin n) :
    (unicyclicPlusIsoAttachSingle hn k c).symm (Sum.inl (Sum.inl i)) = Sum.inl i := by
  simp only [unicyclicPlusIsoAttachSingle]
  rfl

@[simp]
lemma unicyclicPlusIsoAttachSingle_symm_apply_inl_inr {n : ℕ} (hn : 1 ≤ n) (k c : ℕ)
    (i : Fin n) (j : Fin k) :
    (unicyclicPlusIsoAttachSingle hn k c).symm (Sum.inl (Sum.inr ⟨i, j⟩)) =
      Sum.inr ⟨i, ⟨j.1, by
        have hjlt := j.isLt
        by_cases hi : i.1 + 1 = n
        · rw [kPlus_apply_last hi]; omega
        · rw [kPlus_apply_ne hi]; exact hjlt⟩⟩ := by
  simp only [unicyclicPlusIsoAttachSingle]
  rfl

@[simp]
lemma unicyclicPlusIsoAttachSingle_symm_apply_inr {n : ℕ} (hn : 1 ≤ n) (k c : ℕ)
    {v : Fin n ⊕ Σ _ : Fin n, Fin k} (hv : v = Sum.inl ⟨n - 1, by omega⟩)
    (j : Fin (if v = Sum.inl ⟨n - 1, by omega⟩ then c else 0)) :
    (unicyclicPlusIsoAttachSingle hn k c).symm (Sum.inr ⟨v, j⟩) =
      Sum.inr ⟨⟨n - 1, by omega⟩, ⟨k + j.1, by
        have hjlt : j.1 < c := Nat.lt_of_lt_of_eq j.isLt (by rw [hv, ite_eq_left rfl])
        rw [kPlus_apply_last (by dsimp only; omega)]
        omega⟩⟩ := by
  change (if hv' : v = Sum.inl ⟨n - 1, by omega⟩ then _ else _) = _
  rw [dite_eq_left hv]

/-- Upper-bound super edge-magic total labeling of `unicyclicPlusGraph n k c` for odd `n ≥ 3`
and `1 ≤ c`, achieving magic constant `2 * n * (k + 1) + 2 * c + (n + 3) / 2`. -/
theorem exists_isSuperEdgeMagicTotalWith_unicyclicPlusGraph
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : ℕ) {c : ℕ} (hc1 : 1 ≤ c) :
    ∃ f, (unicyclicPlusGraph n k c).IsSuperEdgeMagicTotalWith f
      (2 * n * (k + 1) + 2 * c + (n + 3) / 2) := by
  let a : Fin n ⊕ Σ _ : Fin n, Fin k := Sum.inl ⟨n - 1, by omega⟩
  have hf := isSuperEdgeMagicTotalWith_uniformUnicyclicLabeling hn hodd k
  have hConn : (unicyclicPendantGraph n (fun _ ↦ k)).Connected :=
    (isUnicyclic_unicyclicPendantGraph hn (fun _ ↦ k)).1
  have hp : 3 ≤ Nat.card (Fin n ⊕ Σ _ : Fin n, Fin k) := by
    rw [natCard_vertex_unicyclicPendantGraph]
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    nlinarith
  have hmax :
      IsGreatest
        (Set.range fun e : (unicyclicPendantGraph n (fun _ ↦ k)).edgeSet ↦
          edgeVertexSum (fun v ↦ uniformUnicyclicLabeling n k (Sum.inl v)) e.1)
        (Nat.card (Fin n ⊕ Σ _ : Fin n, Fin k) + (n + 1) / 2) := by
    have hcard : Nat.card (Fin n ⊕ Σ _ : Fin n, Fin k) = n * (k + 1) := by
      rw [natCard_vertex_unicyclicPendantGraph]; simp; ring
    rw [hcard]
    simpa [uniformUnicyclicLabeling_inl] using
      isGreatest_edgeVertexSum_uniformUnicyclicVertexLabeling hn hodd k
  have ha : uniformUnicyclicLabeling n k (Sum.inl a) = (n + 1) / 2 := by
    obtain ⟨s, rfl⟩ := hodd
    have heven : Even ((⟨2 * s + 1 - 1, by omega⟩ : Fin (2 * s + 1)).1) := ⟨s, by dsimp; omega⟩
    dsimp only [a]
    rw [uniformUnicyclicLabeling_inl, uniformUnicyclicVertexLabeling_inl, ite_eq_left heven]
    dsimp only
    omega
  obtain ⟨f', hf'⟩ := hf.attachPendants_single hConn hp hmax ha hc1
  let φ := unicyclicPlusIsoAttachSingle (by omega : 1 ≤ n) k c
  refine ⟨f' ∘ Sum.map φ φ.mapEdgeSet, ?_⟩
  rw [show 2 * n * (k + 1) + 2 * c + (n + 3) / 2 =
      2 * n * (k + 1) + (n + 3) / 2 + 2 * c by omega]
  exact (φ.isSuperEdgeMagicTotalWith_pullback_iff f' _).mpr hf'

/-- Every unicyclic graph `unicyclicPlusGraph n k c` on an odd cycle `n ≥ 3` is super edge-magic
total. -/
theorem unicyclicPlusGraph_isSuperEdgeMagicTotal
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k c : ℕ) :
    (unicyclicPlusGraph n k c).IsSuperEdgeMagicTotal :=
  unicyclicPendantGraph_isSuperEdgeMagicTotal hn hodd (kPlus n k c)

/-- Exact super edge-magic total strength of `G_{n,k,c}`: for odd `n ≥ 3`, `1 ≤ c`, and
`(n - 3) * c < 2 * n * (k + 1)` (covering both `n = 3` unconditionally and
`c < 2 * n * (k + 1) / (n - 3)` for `n ≥ 5`),
`sm(G_{n,k,c}) = 2 * n * (k + 1) + 2 * c + (n + 3) / 2`. -/
theorem superEdgeMagicTotalStrength_unicyclicPlusGraph
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : ℕ) {c : ℕ} (hc1 : 1 ≤ c)
    (hbound : (n - 3) * c < 2 * n * (k + 1)) :
    (unicyclicPlusGraph n k c).superEdgeMagicTotalStrength =
      ((2 * n * (k + 1) + 2 * c + (n + 3) / 2 : ℕ) : ℕ∞) := by
  have hne := edgeSet_nonempty_unicyclicPendantGraph hn (kPlus n k c)
  obtain ⟨f, hf⟩ := exists_isSuperEdgeMagicTotalWith_unicyclicPlusGraph hn hodd k hc1
  refine le_antisymm (superEdgeMagicTotalStrength_le_of_isSuperEdgeMagicTotalWith hne hf) ?_
  rw [le_superEdgeMagicTotalStrength_iff]
  intro _ g c' hg
  exact Nat.cast_le.mpr
    (le_magicConstant_of_isSuperEdgeMagicTotalWith_unicyclicPlusGraph hn hodd k c hbound hg)

/-- Rational-bound form of the exact super edge-magic total strength of `G_{n,k,c}` for odd
`n ≥ 5`: if `1 ≤ c` and `(c : ℚ) < 2 * n * (k + 1) / (n - 3)`, then
`sm(G_{n,k,c}) = 2 * n * (k + 1) + 2 * c + (n + 3) / 2`. -/
theorem superEdgeMagicTotalStrength_unicyclicPlusGraph_of_lt_div
    {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) (k : ℕ) {c : ℕ} (hc1 : 1 ≤ c)
    (hbound : (c : ℚ) < 2 * (n : ℚ) * ((k : ℚ) + 1) / ((n : ℚ) - 3)) :
    (unicyclicPlusGraph n k c).superEdgeMagicTotalStrength =
      ((2 * n * (k + 1) + 2 * c + (n + 3) / 2 : ℕ) : ℕ∞) := by
  have hn3 : (0 : ℚ) < (n : ℚ) - 3 := by
    have : (5 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hq : ((n - 3 : ℕ) : ℚ) * (c : ℚ) < ((2 * n * (k + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [lt_div_iff₀ hn3] at hbound
    linarith
  have hnat : (n - 3) * c < 2 * n * (k + 1) := by exact_mod_cast hq
  exact superEdgeMagicTotalStrength_unicyclicPlusGraph (by omega) hodd k hc1 hnat

end PlusUpperBound

/-! ### 4. Concrete Examples (`G_{5,2,3}` and `G_{9,3,4}`) -/

section PlusExamples

/-- Concrete strength evaluation `sm(G_{5,2,3}) = 40`. -/
theorem superEdgeMagicTotalStrength_unicyclicPlusGraph_five_two_three :
    (unicyclicPlusGraph 5 2 3).superEdgeMagicTotalStrength = 40 := by
  have h := superEdgeMagicTotalStrength_unicyclicPlusGraph (n := 5) (k := 2) (c := 3)
    (by decide) ⟨2, rfl⟩ (by decide) (by decide)
  norm_num at h
  exact h

/-- Concrete strength evaluation `sm(G_{9,3,4}) = 86`. -/
theorem superEdgeMagicTotalStrength_unicyclicPlusGraph_nine_three_four :
    (unicyclicPlusGraph 9 3 4).superEdgeMagicTotalStrength = 86 := by
  have h := superEdgeMagicTotalStrength_unicyclicPlusGraph (n := 9) (k := 3) (c := 4)
    (by decide) ⟨4, rfl⟩ (by decide) (by decide)
  norm_num at h
  exact h

end PlusExamples

end Papers.arxiv_2212_05329
