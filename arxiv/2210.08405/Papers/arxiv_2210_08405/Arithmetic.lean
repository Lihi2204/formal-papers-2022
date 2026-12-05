module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhad Naderian, "Non-Transferability in
   Communication Channels and Tarski`s Truth Theorem", arXiv:2210.08405,
   https://arxiv.org/abs/2210.08405. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08405.Defs
public import Mathlib.Computability.Primrec.Basic

import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Godel.GodelBetaFunction

/-!
# Arithmetical Definability, Gödel Numbering, Diagonal Lemma, and Tarski's Theorem

This module builds the arithmetic foundations for Section 3 of Farhad Naderian,
*"Non-Transferability in Communication Channels and Tarski`s Truth Theorem"* (`arXiv:2210.08405`),
proving Tarski's Truth Undefinability Theorem unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on `(arithLanguage, ℕ)`.

## Main definitions

- `encTerm`, `encFormula`, `godelNumber`, `formulaCode`: injective `Nat.pair`-based Gödel
  numbering of `arithLanguage` terms, bounded formulas, sentences, and 1-variable formulas.
- `substNumeral`: substitutes the numeral `numeral n` for the free variable of a 1-variable
  formula `φ : arithLanguage.Formula (Fin 1)` to produce an `arithLanguage.Sentence`.
- `numeralCode`, `substTermCode`, `substFormCode`, `diagCode`: primitive recursive arithmetic
  operations computing the Gödel number of numeral substitution and diagonalization.

## Main results

- `definableFun_of_natPrimrec` and `definable₂_graph_of_natPrimrec`: every primitive recursive
  function `f : ℕ → ℕ` is `∅`-definable in `(arithLanguage, ℕ)` via Gödel's `Nat.beta` function.
- `godelNumber_injective`: injectivity of `godelNumber : arithLanguage.Sentence → ℕ`.
- `diagonal_lemma`: for every `∅`-definable unary predicate `P` on `ℕ`, there exists a sentence
  `σ : arithLanguage.Sentence` with `(ℕ ⊨ σ) ↔ P (godelNumber σ)`.
- `tarski_undefinability_arith`: Tarski's Undefinability of Truth Theorem for
  `(arithLanguage, ℕ, godelNumber)`.
-/

public section

namespace Papers.arxiv_2210_08405

open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-! ### Part 1: Definability Combinators for `(arithLanguage, ℕ)` -/

section DefinabilityHelpers

private lemma definable_exists1 {α : Type*} {S : Set ((α ⊕ Unit) → ℕ)}
    (hS : (∅ : Set ℕ).Definable arithLanguage S) :
    (∅ : Set ℕ).Definable arithLanguage {v : α → ℕ | ∃ u : ℕ, Sum.elim v (fun _ => u) ∈ S} := by
  have h := Set.Definable.exists_of_finite (β := Unit) hS
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨fun _ => u, hu⟩
  · rintro ⟨u, hu⟩
    refine ⟨u (), ?_⟩
    have heq : (fun _ : Unit => u ()) = u := funext fun x => by cases x; rfl
    simpa [heq] using hu

private lemma definable_forall1 {α : Type*} {S : Set ((α ⊕ Unit) → ℕ)}
    (hS : (∅ : Set ℕ).Definable arithLanguage S) :
    (∅ : Set ℕ).Definable arithLanguage {v : α → ℕ | ∀ u : ℕ, Sum.elim v (fun _ => u) ∈ S} := by
  have h := Set.Definable.forall_of_finite (β := Unit) hS
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hv u
    have heq : u = (fun _ : Unit => u ()) := funext fun x => by cases x; rfl
    rw [heq]
    exact hv (u ())
  · intro hv u
    exact hv (fun _ => u)

private lemma definableFun_const_nat {α : Type*} (k : ℕ) :
    (∅ : Set ℕ).DefinableFun arithLanguage (fun _ : α → ℕ => k) := by
  have h := (numeral k : arithLanguage.Term α).definableFun_realize (M := ℕ)
  convert h using 1
  ext v
  simp

private lemma definableFun_add {α : Type*} {f g : (α → ℕ) → ℕ}
    (hf : (∅ : Set ℕ).DefinableFun arithLanguage f)
    (hg : (∅ : Set ℕ).DefinableFun arithLanguage g) :
    (∅ : Set ℕ).DefinableFun arithLanguage (fun v => f v + g v) := by
  have hadd : (∅ : Set ℕ).DefinableFun arithLanguage
      (fun u : Fin 2 → ℕ => u 0 + u 1) := by
    have h := (arithAdd (Term.var (0 : Fin 2)) (Term.var (1 : Fin 2))).definableFun_realize
      (M := ℕ)
    convert h using 1
    ext u
    simp
  have hmap : (∅ : Set ℕ).DefinableMap arithLanguage (fun v : α → ℕ => ![f v, g v]) := by
    intro i
    match i with
    | ⟨0, _⟩ => exact hf
    | ⟨1, _⟩ => exact hg
  simpa using Set.DefinableFun.comp hmap hadd

private lemma definableFun_mul {α : Type*} {f g : (α → ℕ) → ℕ}
    (hf : (∅ : Set ℕ).DefinableFun arithLanguage f)
    (hg : (∅ : Set ℕ).DefinableFun arithLanguage g) :
    (∅ : Set ℕ).DefinableFun arithLanguage (fun v => f v * g v) := by
  have hmul : (∅ : Set ℕ).DefinableFun arithLanguage
      (fun u : Fin 2 → ℕ => u 0 * u 1) := by
    have h := (arithMul (Term.var (0 : Fin 2)) (Term.var (1 : Fin 2))).definableFun_realize
      (M := ℕ)
    convert h using 1
    ext u
    simp
  have hmap : (∅ : Set ℕ).DefinableMap arithLanguage (fun v : α → ℕ => ![f v, g v]) := by
    intro i
    match i with
    | ⟨0, _⟩ => exact hf
    | ⟨1, _⟩ => exact hg
  simpa using Set.DefinableFun.comp hmap hmul

private lemma definableFun_comp_map {α β : Type*} {f : (α → ℕ) → ℕ}
    (hf : (∅ : Set ℕ).DefinableFun arithLanguage f) (π : α → β) :
    (∅ : Set ℕ).DefinableFun arithLanguage (fun v : β → ℕ => f (v ∘ π)) := by
  have hpre := hf.preimage_comp (Option.map π)
  change (∅ : Set ℕ).Definable arithLanguage (fun v : β → ℕ => f (v ∘ π)).tupleGraph
  convert hpre using 1
  ext w
  simp only [Function.tupleGraph, Set.mem_preimage, Set.mem_ofPred_eq]
  have hcomp : ((w ∘ Option.map π) ∘ some) = (w ∘ some) ∘ π := by
    ext a
    rfl
  simp [hcomp]

private lemma definable_lt {α : Type*} {f g : (α → ℕ) → ℕ}
    (hf : (∅ : Set ℕ).DefinableFun arithLanguage f)
    (hg : (∅ : Set ℕ).DefinableFun arithLanguage g) :
    (∅ : Set ℕ).Definable arithLanguage {v : α → ℕ | f v < g v} := by
  have hbody : (∅ : Set ℕ).Definable arithLanguage
      {w : α ⊕ Unit → ℕ | f (w ∘ Sum.inl) + w (Sum.inr ()) + 1 = g (w ∘ Sum.inl)} :=
    Set.DefinableFun.ofPred_eq
      (definableFun_add
        (definableFun_add (definableFun_comp_map hf Sum.inl)
          (arithLanguage.definableFun_var (Sum.inr ())))
        (definableFun_const_nat 1))
      (definableFun_comp_map hg Sum.inl)
  have hex := definable_exists1 hbody
  convert hex using 1
  ext v
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨g v - f v - 1, by omega⟩
  · rintro ⟨u, hu⟩
    omega

private lemma definableFun_natPair {α : Type*} {f g : (α → ℕ) → ℕ}
    (hf : (∅ : Set ℕ).DefinableFun arithLanguage f)
    (hg : (∅ : Set ℕ).DefinableFun arithLanguage g) :
    (∅ : Set ℕ).DefinableFun arithLanguage (fun v => Nat.pair (f v) (g v)) := by
  have hcond : (∅ : Set ℕ).Definable arithLanguage (Set.ofPred fun v => f v < g v) :=
    definable_lt hf hg
  have hthen : (∅ : Set ℕ).DefinableFun arithLanguage (fun v => g v * g v + f v) :=
    definableFun_add (definableFun_mul hg hg) hf
  have helse : (∅ : Set ℕ).DefinableFun arithLanguage (fun v => f v * f v + f v + g v) :=
    definableFun_add (definableFun_add (definableFun_mul hf hf) hf) hg
  have hite := Set.DefinableFun.ite (L := arithLanguage) (A := (∅ : Set ℕ)) hcond hthen helse
  convert hite using 1
  ext v
  simp [Nat.pair]

private lemma definableFun_unpair_fst {α : Type*} {f : (α → ℕ) → ℕ}
    (hf : (∅ : Set ℕ).DefinableFun arithLanguage f) :
    (∅ : Set ℕ).DefinableFun arithLanguage (fun v => (f v).unpair.1) := by
  have hbody : (∅ : Set ℕ).Definable arithLanguage
      {w : Option α ⊕ Unit → ℕ |
        Nat.pair (w (Sum.inl none)) (w (Sum.inr ())) = f ((w ∘ Sum.inl) ∘ some)} :=
    Set.DefinableFun.ofPred_eq
      (definableFun_natPair
        (arithLanguage.definableFun_var (Sum.inl none))
        (arithLanguage.definableFun_var (Sum.inr ())))
      (definableFun_comp_map hf (fun a => Sum.inl (some a)))
  have hex := definable_exists1 hbody
  change (∅ : Set ℕ).Definable arithLanguage (fun v => (f v).unpair.1).tupleGraph
  convert hex using 1
  ext w
  simp only [Function.tupleGraph, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl]
  constructor
  · intro h
    refine ⟨(f (w ∘ some)).unpair.2, ?_⟩
    rw [← h, Nat.pair_unpair]
  · rintro ⟨b, hb⟩
    rw [← hb, Nat.unpair_pair]

private lemma definableFun_unpair_snd {α : Type*} {f : (α → ℕ) → ℕ}
    (hf : (∅ : Set ℕ).DefinableFun arithLanguage f) :
    (∅ : Set ℕ).DefinableFun arithLanguage (fun v => (f v).unpair.2) := by
  have hbody : (∅ : Set ℕ).Definable arithLanguage
      {w : Option α ⊕ Unit → ℕ |
        Nat.pair (w (Sum.inr ())) (w (Sum.inl none)) = f ((w ∘ Sum.inl) ∘ some)} :=
    Set.DefinableFun.ofPred_eq
      (definableFun_natPair
        (arithLanguage.definableFun_var (Sum.inr ()))
        (arithLanguage.definableFun_var (Sum.inl none)))
      (definableFun_comp_map hf (fun a => Sum.inl (some a)))
  have hex := definable_exists1 hbody
  change (∅ : Set ℕ).Definable arithLanguage (fun v => (f v).unpair.2).tupleGraph
  convert hex using 1
  ext w
  simp only [Function.tupleGraph, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl]
  constructor
  · intro h
    refine ⟨(f (w ∘ some)).unpair.1, ?_⟩
    rw [← h, Nat.pair_unpair]
  · rintro ⟨a, ha⟩
    rw [← ha, Nat.unpair_pair]

private lemma definableFun_beta {α : Type*} {fc fi : (α → ℕ) → ℕ}
    (hfc : (∅ : Set ℕ).DefinableFun arithLanguage fc)
    (hfi : (∅ : Set ℕ).DefinableFun arithLanguage fi) :
    (∅ : Set ℕ).DefinableFun arithLanguage (fun v => Nat.beta (fc v) (fi v)) := by
  let aFn : (Option α → ℕ) → ℕ := fun w => (fc (w ∘ some)).unpair.1
  let dFn : (Option α → ℕ) → ℕ := fun w => (fi (w ∘ some) + 1) * (fc (w ∘ some)).unpair.2 + 1
  have ha : (∅ : Set ℕ).DefinableFun arithLanguage aFn :=
    definableFun_unpair_fst (definableFun_comp_map hfc some)
  have hd : (∅ : Set ℕ).DefinableFun arithLanguage dFn :=
    definableFun_add
      (definableFun_mul
        (definableFun_add (definableFun_comp_map hfi some) (definableFun_const_nat 1))
        (definableFun_unpair_snd (definableFun_comp_map hfc some)))
      (definableFun_const_nat 1)
  have hlt : (∅ : Set ℕ).Definable arithLanguage {w : Option α → ℕ | w none < dFn w} :=
    definable_lt (arithLanguage.definableFun_var none) hd
  have hdivBody : (∅ : Set ℕ).Definable arithLanguage
      {u : Option α ⊕ Unit → ℕ |
        aFn (u ∘ Sum.inl) = dFn (u ∘ Sum.inl) * u (Sum.inr ()) + u (Sum.inl none)} :=
    Set.DefinableFun.ofPred_eq
      (definableFun_comp_map ha Sum.inl)
      (definableFun_add
        (definableFun_mul (definableFun_comp_map hd Sum.inl)
          (arithLanguage.definableFun_var (Sum.inr ())))
        (arithLanguage.definableFun_var (Sum.inl none)))
  have hdiv := definable_exists1 hdivBody
  have hinter := hlt.inter hdiv
  change (∅ : Set ℕ).Definable arithLanguage (fun v => Nat.beta (fc v) (fi v)).tupleGraph
  convert hinter using 1
  ext w
  simp only [Function.tupleGraph, Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.elim_comp_inl,
    Sum.elim_inl, Sum.elim_inr, Nat.beta, aFn, dFn]
  constructor
  · intro h
    rw [← h]
    have hdpos : 0 < (fi (w ∘ some) + 1) * (fc (w ∘ some)).unpair.2 + 1 := Nat.succ_pos _
    refine ⟨Nat.mod_lt _ hdpos, (fc (w ∘ some)).unpair.1 /
      ((fi (w ∘ some) + 1) * (fc (w ∘ some)).unpair.2 + 1), ?_⟩
    exact (Nat.div_add_mod _ _).symm
  · rintro ⟨hrlt, q, hq⟩
    rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]

private lemma definableFun_unary_comp {α : Type*} {f : ℕ → ℕ} {g : (α → ℕ) → ℕ}
    (hf : (∅ : Set ℕ).DefinableFun arithLanguage (fun v : Fin 1 → ℕ => f (v 0)))
    (hg : (∅ : Set ℕ).DefinableFun arithLanguage g) :
    (∅ : Set ℕ).DefinableFun arithLanguage (fun v => f (g v)) := by
  have hmap : (∅ : Set ℕ).DefinableMap arithLanguage (fun v : α → ℕ => fun _ : Fin 1 => g v) :=
    fun _ => hg
  exact Set.DefinableFun.comp hmap hf

end DefinabilityHelpers

/-! ### Part 2: Primitive Recursive Functions are Arithmetically Definable -/

/-- Every primitive recursive function `f : ℕ → ℕ` is `∅`-definable as a unary function in
`(arithLanguage, ℕ)`, proved by structural induction on `Nat.Primrec` using Gödel's
`Nat.beta` / `Nat.unbeta` lemma. -/
public theorem definableFun_of_natPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    (∅ : Set ℕ).DefinableFun arithLanguage (fun v : Fin 1 → ℕ => f (v 0)) := by
  induction hf with
  | zero => exact definableFun_const_nat 0
  | succ =>
    exact definableFun_add (arithLanguage.definableFun_var (0 : Fin 1)) (definableFun_const_nat 1)
  | left =>
    exact definableFun_unpair_fst (arithLanguage.definableFun_var (0 : Fin 1))
  | right =>
    exact definableFun_unpair_snd (arithLanguage.definableFun_var (0 : Fin 1))
  | pair _ _ ihf ihg =>
    exact definableFun_natPair ihf ihg
  | comp _ _ ihf ihg =>
    exact definableFun_unary_comp ihf ihg
  | @prec f g _ _ ihf ihg =>
    let h : ℕ → ℕ :=
      Nat.unpaired fun z n => n.rec (f z) fun y IH => g (Nat.pair z (Nat.pair y IH))
    let zFn : (Option (Fin 1) ⊕ Unit → ℕ) → ℕ := fun u => (u (Sum.inl (some 0))).unpair.1
    let nFn : (Option (Fin 1) ⊕ Unit → ℕ) → ℕ := fun u => (u (Sum.inl (some 0))).unpair.2
    let cFn : (Option (Fin 1) ⊕ Unit → ℕ) → ℕ := fun u => u (Sum.inr ())
    let rFn : (Option (Fin 1) ⊕ Unit → ℕ) → ℕ := fun u => u (Sum.inl none)
    have hz : (∅ : Set ℕ).DefinableFun arithLanguage zFn :=
      definableFun_unpair_fst (arithLanguage.definableFun_var (Sum.inl (some 0)))
    have hn : (∅ : Set ℕ).DefinableFun arithLanguage nFn :=
      definableFun_unpair_snd (arithLanguage.definableFun_var (Sum.inl (some 0)))
    have hc : (∅ : Set ℕ).DefinableFun arithLanguage cFn :=
      arithLanguage.definableFun_var (Sum.inr ())
    have hr : (∅ : Set ℕ).DefinableFun arithLanguage rFn :=
      arithLanguage.definableFun_var (Sum.inl none)
    have hbase : (∅ : Set ℕ).Definable arithLanguage
        {u : Option (Fin 1) ⊕ Unit → ℕ | Nat.beta (cFn u) 0 = f (zFn u)} :=
      Set.DefinableFun.ofPred_eq
        (definableFun_beta hc (definableFun_const_nat 0))
        (definableFun_unary_comp ihf hz)
    have hstepBody : (∅ : Set ℕ).Definable arithLanguage
        {w : (Option (Fin 1) ⊕ Unit) ⊕ Unit → ℕ |
          w (Sum.inr ()) < nFn (w ∘ Sum.inl) →
          Nat.beta (cFn (w ∘ Sum.inl)) (w (Sum.inr ()) + 1) =
            g (Nat.pair (zFn (w ∘ Sum.inl))
              (Nat.pair (w (Sum.inr ()))
                (Nat.beta (cFn (w ∘ Sum.inl)) (w (Sum.inr ())))))} := by
      have hlt : (∅ : Set ℕ).Definable arithLanguage
          {w : (Option (Fin 1) ⊕ Unit) ⊕ Unit → ℕ | w (Sum.inr ()) < nFn (w ∘ Sum.inl)} :=
        definable_lt (arithLanguage.definableFun_var (Sum.inr ()))
          (definableFun_comp_map hn Sum.inl)
      have heq : (∅ : Set ℕ).Definable arithLanguage
          {w : (Option (Fin 1) ⊕ Unit) ⊕ Unit → ℕ |
            Nat.beta (cFn (w ∘ Sum.inl)) (w (Sum.inr ()) + 1) =
              g (Nat.pair (zFn (w ∘ Sum.inl))
                (Nat.pair (w (Sum.inr ()))
                  (Nat.beta (cFn (w ∘ Sum.inl)) (w (Sum.inr ())))))} :=
        Set.DefinableFun.ofPred_eq
          (definableFun_beta (definableFun_comp_map hc Sum.inl)
            (definableFun_add (arithLanguage.definableFun_var (Sum.inr ()))
              (definableFun_const_nat 1)))
          (definableFun_unary_comp ihg
            (definableFun_natPair (definableFun_comp_map hz Sum.inl)
              (definableFun_natPair (arithLanguage.definableFun_var (Sum.inr ()))
                (definableFun_beta (definableFun_comp_map hc Sum.inl)
                  (arithLanguage.definableFun_var (Sum.inr ()))))))
      exact hlt.himp heq
    have hstep := definable_forall1 hstepBody
    have hend : (∅ : Set ℕ).Definable arithLanguage
        {u : Option (Fin 1) ⊕ Unit → ℕ | Nat.beta (cFn u) (nFn u) = rFn u} :=
      Set.DefinableFun.ofPred_eq (definableFun_beta hc hn) hr
    have hall := definable_exists1 ((hbase.inter hstep).inter hend)
    change (∅ : Set ℕ).Definable arithLanguage (fun v : Fin 1 → ℕ => h (v 0)).tupleGraph
    convert hall using 1
    ext w
    simp only [Function.tupleGraph, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply, zFn, nFn, cFn, rFn]
    set p := w (some 0)
    set z := p.unpair.1
    set n := p.unpair.2
    have hval0 : h (Nat.pair z 0) = f z := by simp [h, Nat.unpaired]
    have hvalS : ∀ k : ℕ, h (Nat.pair z (k + 1)) =
        g (Nat.pair z (Nat.pair k (h (Nat.pair z k)))) := fun k => by
      simp [h, Nat.unpaired]
    have hpn : h (Nat.pair z n) = h p := by simp [z, n, Nat.pair_unpair]
    constructor
    · intro hEq
      let seq : List ℕ := List.ofFn fun k : Fin (n + 1) => h (Nat.pair z k.val)
      have hlen : seq.length = n + 1 := by simp [seq]
      have hbeta : ∀ k : ℕ, k ≤ n → Nat.beta (Nat.unbeta seq) k = h (Nat.pair z k) := by
        intro k hk
        have h0 := Nat.beta_unbeta_coe seq ⟨k, by omega⟩
        rw [h0]
        have hklt : k < (List.ofFn fun j : Fin (n + 1) => h (Nat.pair z j.val)).length := by
          rw [List.length_ofFn]; omega
        change (List.ofFn fun j : Fin (n + 1) => h (Nat.pair z j.val))[k]'hklt = h (Nat.pair z k)
        exact List.getElem_ofFn hklt
      refine ⟨Nat.unbeta seq, ⟨?_, ?_⟩, ?_⟩
      · rw [hbeta 0 (Nat.zero_le n), hval0]
      · intro i hi
        rw [hbeta (i + 1) hi, hbeta i (Nat.le_of_lt hi), hvalS i]
      · rw [hbeta n (le_refl n), hpn, hEq]
    · rintro ⟨c, ⟨hb0, hbstep⟩, hbn⟩
      have hind : ∀ k : ℕ, k ≤ n → Nat.beta c k = h (Nat.pair z k) := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [hb0, hval0]
        | succ k ihk =>
          intro hk
          have hklt : k < n := Nat.lt_of_succ_le hk
          rw [hbstep k hklt, ihk (Nat.le_of_lt hklt), hvalS k]
      rw [← hbn, hind n (le_refl n), hpn]

/-- Every primitive recursive function `f : ℕ → ℕ` has an `∅`-definable graph in
`(arithLanguage, ℕ)`. -/
public theorem definable₂_graph_of_natPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    (∅ : Set ℕ).Definable₂ arithLanguage f.graph := by
  have hfun := definableFun_of_natPrimrec hf
  have hpred : (∅ : Set ℕ).Definable arithLanguage
      {v : Fin 2 → ℕ | f (v 0) = v 1} :=
    Set.DefinableFun.ofPred_eq
      (definableFun_unary_comp hfun (arithLanguage.definableFun_var (0 : Fin 2)))
      (arithLanguage.definableFun_var (1 : Fin 2))
  simpa [Set.Definable₂, Function.graph] using hpred

/-! ### Part 3: Canonical Gödel Numbering of `arithLanguage` -/

/-- Encodes an `arithLanguage` term with free variables mapped by `varCode : α → ℕ` and
`k` bound variables into `ℕ` via `Nat.pair`. -/
public def encTerm {α : Type} (varCode : α → ℕ) {k : ℕ} :
    arithLanguage.Term (α ⊕ Fin k) → ℕ
  | Term.var (Sum.inl a) => Nat.pair 0 (varCode a)
  | Term.var (Sum.inr j) => Nat.pair 1 j.val
  | Term.func ArithFunc.zero _ => Nat.pair 2 0
  | Term.func ArithFunc.one _ => Nat.pair 3 0
  | Term.func ArithFunc.add ts =>
      Nat.pair 4 (Nat.pair (encTerm varCode (ts 0)) (encTerm varCode (ts 1)))
  | Term.func ArithFunc.mul ts =>
      Nat.pair 5 (Nat.pair (encTerm varCode (ts 0)) (encTerm varCode (ts 1)))

/-- Encodes an `arithLanguage` bounded formula with free variables mapped by `varCode : α → ℕ`
into `ℕ` via `Nat.pair`. -/
public def encFormula {α : Type} (varCode : α → ℕ) :
    ∀ {k : ℕ}, arithLanguage.BoundedFormula α k → ℕ
  | _, BoundedFormula.falsum => Nat.pair 0 0
  | _, BoundedFormula.equal t₁ t₂ =>
      Nat.pair 1 (Nat.pair (encTerm varCode t₁) (encTerm varCode t₂))
  | _, BoundedFormula.rel r _ => Empty.elim r
  | _, BoundedFormula.imp φ₁ φ₂ =>
      Nat.pair 2 (Nat.pair (encFormula varCode φ₁) (encFormula varCode φ₂))
  | _, BoundedFormula.all φ =>
      Nat.pair 3 (encFormula varCode φ)

/-- Canonical Gödel numbering `⌈φ⌉ : ℕ` of sentences in `arithLanguage`. -/
public def godelNumber (φ : arithLanguage.Sentence) : ℕ :=
  encFormula Empty.elim φ

/-- Canonical Gödel code of a 1-variable formula `φ : arithLanguage.Formula (Fin 1)`. -/
public def formulaCode (φ : arithLanguage.Formula (Fin 1)) : ℕ :=
  encFormula (fun _ : Fin 1 => 0) φ

private lemma encTerm_injective {α : Type} {varCode : α → ℕ} (hvar : Function.Injective varCode)
    {k : ℕ} : Function.Injective (encTerm varCode (k := k)) := by
  intro t₁
  induction t₁ with
  | var x =>
    intro t₂ h
    cases x with
    | inl a =>
      cases t₂ with
      | var y =>
        cases y with
        | inl b =>
          simp only [encTerm, Nat.pair_eq_pair, true_and] at h
          exact congrArg (Term.var ∘ Sum.inl) (hvar h)
        | inr j => simp [encTerm, Nat.pair_eq_pair] at h
      | func f ts => cases f <;> simp [encTerm, Nat.pair_eq_pair] at h
    | inr i =>
      cases t₂ with
      | var y =>
        cases y with
        | inl b => simp [encTerm, Nat.pair_eq_pair] at h
        | inr j =>
          simp only [encTerm, Nat.pair_eq_pair, true_and] at h
          exact congrArg (Term.var ∘ Sum.inr) (Fin.ext h)
      | func f ts => cases f <;> simp [encTerm, Nat.pair_eq_pair] at h
  | func f ts ih =>
    intro t₂ h
    cases f with
    | zero =>
      cases t₂ with
      | var y => cases y <;> simp [encTerm, Nat.pair_eq_pair] at h
      | func g us =>
        cases g with
        | zero => congr 1; exact Subsingleton.elim _ _
        | one | add | mul => simp [encTerm, Nat.pair_eq_pair] at h
    | one =>
      cases t₂ with
      | var y => cases y <;> simp [encTerm, Nat.pair_eq_pair] at h
      | func g us =>
        cases g with
        | one => congr 1; exact Subsingleton.elim _ _
        | zero | add | mul => simp [encTerm, Nat.pair_eq_pair] at h
    | add =>
      cases t₂ with
      | var y => cases y <;> simp [encTerm, Nat.pair_eq_pair] at h
      | func g us =>
        cases g with
        | add =>
          simp only [encTerm, Nat.pair_eq_pair, true_and] at h
          congr 1
          funext i
          match i with
          | ⟨0, _⟩ => exact ih 0 h.1
          | ⟨1, _⟩ => exact ih 1 h.2
        | zero | one | mul => simp [encTerm, Nat.pair_eq_pair] at h
    | mul =>
      cases t₂ with
      | var y => cases y <;> simp [encTerm, Nat.pair_eq_pair] at h
      | func g us =>
        cases g with
        | mul =>
          simp only [encTerm, Nat.pair_eq_pair, true_and] at h
          congr 1
          funext i
          match i with
          | ⟨0, _⟩ => exact ih 0 h.1
          | ⟨1, _⟩ => exact ih 1 h.2
        | zero | one | add => simp [encTerm, Nat.pair_eq_pair] at h

private lemma encFormula_injective {α : Type} {varCode : α → ℕ}
    (hvar : Function.Injective varCode) :
    ∀ {k : ℕ}, Function.Injective (encFormula varCode (k := k)) := by
  intro k φ₁
  induction φ₁ with
  | falsum =>
    intro φ₂ h
    cases φ₂ with
    | falsum => rfl
    | equal _ _ | imp _ _ | all _ => simp [encFormula, Nat.pair_eq_pair] at h
    | rel r _ => exact Empty.elim r
  | equal t₁ t₂ =>
    intro φ₂ h
    cases φ₂ with
    | equal u₁ u₂ =>
      simp only [encFormula, Nat.pair_eq_pair, true_and] at h
      rw [encTerm_injective hvar h.1, encTerm_injective hvar h.2]
    | falsum | imp _ _ | all _ => simp [encFormula, Nat.pair_eq_pair] at h
    | rel r _ => exact Empty.elim r
  | rel r _ => exact Empty.elim r
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro φ₂ h
    cases φ₂ with
    | imp χ₁ χ₂ =>
      simp only [encFormula, Nat.pair_eq_pair, true_and] at h
      rw [ih₁ h.1, ih₂ h.2]
    | falsum | equal _ _ | all _ => simp [encFormula, Nat.pair_eq_pair] at h
    | rel r _ => exact Empty.elim r
  | all ψ ih =>
    intro φ₂ h
    cases φ₂ with
    | all χ =>
      simp only [encFormula, Nat.pair_eq_pair, true_and] at h
      rw [ih h]
    | falsum | equal _ _ | imp _ _ => simp [encFormula, Nat.pair_eq_pair] at h
    | rel r _ => exact Empty.elim r

/-- Gödel numbering of `arithLanguage` sentences is injective. -/
public theorem godelNumber_injective : Function.Injective godelNumber :=
  encFormula_injective (fun a => Empty.elim a)

/-! ### Part 4: Numeral Substitution, Diagonalization, and Primitive Recursiveness -/

/-- Substitutes `numeral n` for the single free variable of `φ : arithLanguage.Formula (Fin 1)`,
yielding an `arithLanguage.Sentence`. -/
public def substNumeral (φ : arithLanguage.Formula (Fin 1)) (n : ℕ) :
    arithLanguage.Sentence :=
  φ.subst (fun _ : Fin 1 => numeral n)

/-- Semantic evaluation of `substNumeral φ n` in `ℕ` equals `φ.Realize ![n]`. -/
public theorem realize_substNumeral (φ : arithLanguage.Formula (Fin 1)) (n : ℕ) :
    (ℕ ⊨ substNumeral φ n) ↔ φ.Realize ![n] := by
  simp only [Sentence.Realize, Formula.Realize, substNumeral, BoundedFormula.realize_subst,
    realize_numeral]
  have hfun : (fun _ : Fin 1 => n) = ![n] := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
  rw [hfun]

/-- Primitive recursive computation of the Gödel code of `numeral n`. -/
public def numeralCode : ℕ → ℕ
  | 0 => Nat.pair 2 0
  | n + 1 => Nat.pair 4 (Nat.pair (numeralCode n) (Nat.pair 3 0))

private lemma encTerm_numeral {α : Type} (varCode : α → ℕ) {k : ℕ} (n : ℕ) :
    encTerm varCode (numeral n : arithLanguage.Term (α ⊕ Fin k)) = numeralCode n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.pair 4 (Nat.pair (encTerm varCode (numeral n)) (Nat.pair 3 0)) =
      Nat.pair 4 (Nat.pair (numeralCode n) (Nat.pair 3 0))
    rw [ih]

private lemma primrec_numeralCode : Primrec numeralCode := by
  have hstep : Primrec₂ fun (_ : ℕ) (ih : ℕ) =>
      Nat.pair 4 (Nat.pair ih (Nat.pair 3 0)) :=
    Primrec₂.natPair.comp (Primrec.const 4)
      (Primrec₂.natPair.comp Primrec.snd (Primrec.const (Nat.pair 3 0)))
  have hrec := Primrec.nat_rec₁ (Nat.pair 2 0) hstep
  exact hrec.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [numeralCode, ih]

private lemma unpair_snd_lt_of_fst_pos {c : ℕ} (h : 0 < c.unpair.1) : c.unpair.2 < c := by
  have hsum := Nat.unpair_add_le c
  omega

private lemma unpair_snd_fst_lt_of_fst_pos {c : ℕ} (h : 0 < c.unpair.1) :
    c.unpair.2.unpair.1 < c := by
  have h1 := unpair_snd_lt_of_fst_pos h
  have h2 := Nat.unpair_left_le c.unpair.2
  omega

private lemma unpair_snd_snd_lt_of_fst_pos {c : ℕ} (h : 0 < c.unpair.1) :
    c.unpair.2.unpair.2 < c := by
  have h1 := unpair_snd_lt_of_fst_pos h
  have h2 := Nat.unpair_right_le c.unpair.2
  omega

/-- Arithmetic function on Gödel codes performing substitution of `numeral n` for the free
variable code `Nat.pair 0 0` inside an encoded `arithLanguage` term. -/
public def substTermCode (n : ℕ) (c : ℕ) : ℕ :=
  if c.unpair.1 = 0 then
    numeralCode n
  else if c.unpair.1 = 4 then
    Nat.pair 4 (Nat.pair (substTermCode n c.unpair.2.unpair.1)
      (substTermCode n c.unpair.2.unpair.2))
  else if c.unpair.1 = 5 then
    Nat.pair 5 (Nat.pair (substTermCode n c.unpair.2.unpair.1)
      (substTermCode n c.unpair.2.unpair.2))
  else
    c
termination_by c
decreasing_by
  · exact unpair_snd_fst_lt_of_fst_pos (by omega)
  · exact unpair_snd_snd_lt_of_fst_pos (by omega)
  · exact unpair_snd_fst_lt_of_fst_pos (by omega)
  · exact unpair_snd_snd_lt_of_fst_pos (by omega)

/-- Arithmetic function on Gödel codes performing substitution of `numeral n` for the free
variable code `Nat.pair 0 0` inside an encoded `arithLanguage` bounded formula. -/
public def substFormCode (n : ℕ) (c : ℕ) : ℕ :=
  if c.unpair.1 = 1 then
    Nat.pair 1 (Nat.pair (substTermCode n c.unpair.2.unpair.1)
      (substTermCode n c.unpair.2.unpair.2))
  else if c.unpair.1 = 2 then
    Nat.pair 2 (Nat.pair (substFormCode n c.unpair.2.unpair.1)
      (substFormCode n c.unpair.2.unpair.2))
  else if c.unpair.1 = 3 then
    Nat.pair 3 (substFormCode n c.unpair.2)
  else
    c
termination_by c
decreasing_by
  · exact unpair_snd_fst_lt_of_fst_pos (by omega)
  · exact unpair_snd_snd_lt_of_fst_pos (by omega)
  · exact unpair_snd_lt_of_fst_pos (by omega)

/-- Diagonalization function on Gödel codes: `diagCode c = substFormCode c c`. -/
public def diagCode (c : ℕ) : ℕ :=
  substFormCode c c

private lemma getD_map_range {f : ℕ → ℕ} {c j : ℕ} (hj : j < c) :
    ((List.range c).map f).getD j 0 = f j := by
  simp [List.getD, List.getElem?_map, List.getElem?_range hj]

private lemma primrec₂_substTermCode : Primrec₂ substTermCode := by
  let step : ℕ → List ℕ → Option ℕ := fun n prev =>
    let c := prev.length
    let tag := c.unpair.1
    let p1 := c.unpair.2.unpair.1
    let p2 := c.unpair.2.unpair.2
    if tag = 0 then some (numeralCode n)
    else if tag = 4 then some (Nat.pair 4 (Nat.pair (prev.getD p1 0) (prev.getD p2 0)))
    else if tag = 5 then some (Nat.pair 5 (Nat.pair (prev.getD p1 0) (prev.getD p2 0)))
    else some c
  have hstep : Primrec₂ step := by
    let cP : Primrec (fun p : ℕ × List ℕ => p.2.length) := Primrec.list_length.comp Primrec.snd
    let tagP : Primrec (fun p : ℕ × List ℕ => p.2.length.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp cP)
    let payP : Primrec (fun p : ℕ × List ℕ => p.2.length.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp cP)
    let p1P : Primrec (fun p : ℕ × List ℕ => p.2.length.unpair.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp payP)
    let p2P : Primrec (fun p : ℕ × List ℕ => p.2.length.unpair.2.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp payP)
    let v1P : Primrec (fun p : ℕ × List ℕ => p.2.getD p.2.length.unpair.2.unpair.1 0) :=
      (Primrec.list_getD 0).comp Primrec.snd p1P
    let v2P : Primrec (fun p : ℕ × List ℕ => p.2.getD p.2.length.unpair.2.unpair.2 0) :=
      (Primrec.list_getD 0).comp Primrec.snd p2P
    refine Primrec.ite (Primrec.eq.comp tagP (Primrec.const 0))
      (Primrec.option_some.comp (primrec_numeralCode.comp Primrec.fst)) ?_
    refine Primrec.ite (Primrec.eq.comp tagP (Primrec.const 4))
      (Primrec.option_some.comp
        (Primrec₂.natPair.comp (Primrec.const 4) (Primrec₂.natPair.comp v1P v2P))) ?_
    refine Primrec.ite (Primrec.eq.comp tagP (Primrec.const 5))
      (Primrec.option_some.comp
        (Primrec₂.natPair.comp (Primrec.const 5) (Primrec₂.natPair.comp v1P v2P)))
      (Primrec.option_some.comp cP)
  refine Primrec.nat_strong_rec substTermCode hstep fun n c => ?_
  have hlen : ((List.range c).map (substTermCode n)).length = c := by simp
  dsimp only [step]
  rw [hlen]
  by_cases h0 : c.unpair.1 = 0
  · simp only [h0, ↓reduceIte]
    conv_rhs => rw [substTermCode]
    simp [h0]
  · by_cases h4 : c.unpair.1 = 4
    · have h1 := unpair_snd_fst_lt_of_fst_pos (c := c) (by omega)
      have h2 := unpair_snd_snd_lt_of_fst_pos (c := c) (by omega)
      simp only [h4, OfNat.ofNat_ne_zero, ↓reduceIte, getD_map_range h1, getD_map_range h2]
      conv_rhs => rw [substTermCode]
      simp [h4]
    · by_cases h5 : c.unpair.1 = 5
      · have h1 := unpair_snd_fst_lt_of_fst_pos (c := c) (by omega)
        have h2 := unpair_snd_snd_lt_of_fst_pos (c := c) (by omega)
        simp only [h5, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
          getD_map_range h1, getD_map_range h2]
        conv_rhs => rw [substTermCode]
        simp [h5]
      · simp only [h0, h4, h5, ↓reduceIte]
        conv_rhs => rw [substTermCode]
        simp [h0, h4, h5]

private lemma primrec₂_substFormCode : Primrec₂ substFormCode := by
  let step : ℕ → List ℕ → Option ℕ := fun n prev =>
    let c := prev.length
    let tag := c.unpair.1
    let pay := c.unpair.2
    let p1 := pay.unpair.1
    let p2 := pay.unpair.2
    if tag = 1 then
      some (Nat.pair 1 (Nat.pair (substTermCode n p1) (substTermCode n p2)))
    else if tag = 2 then
      some (Nat.pair 2 (Nat.pair (prev.getD p1 0) (prev.getD p2 0)))
    else if tag = 3 then
      some (Nat.pair 3 (prev.getD pay 0))
    else
      some c
  have hstep : Primrec₂ step := by
    let cP : Primrec (fun p : ℕ × List ℕ => p.2.length) := Primrec.list_length.comp Primrec.snd
    let tagP : Primrec (fun p : ℕ × List ℕ => p.2.length.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp cP)
    let payP : Primrec (fun p : ℕ × List ℕ => p.2.length.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp cP)
    let p1P : Primrec (fun p : ℕ × List ℕ => p.2.length.unpair.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp payP)
    let p2P : Primrec (fun p : ℕ × List ℕ => p.2.length.unpair.2.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp payP)
    let t1P : Primrec (fun p : ℕ × List ℕ => substTermCode p.1 p.2.length.unpair.2.unpair.1) :=
      primrec₂_substTermCode.comp Primrec.fst p1P
    let t2P : Primrec (fun p : ℕ × List ℕ => substTermCode p.1 p.2.length.unpair.2.unpair.2) :=
      primrec₂_substTermCode.comp Primrec.fst p2P
    let v1P : Primrec (fun p : ℕ × List ℕ => p.2.getD p.2.length.unpair.2.unpair.1 0) :=
      (Primrec.list_getD 0).comp Primrec.snd p1P
    let v2P : Primrec (fun p : ℕ × List ℕ => p.2.getD p.2.length.unpair.2.unpair.2 0) :=
      (Primrec.list_getD 0).comp Primrec.snd p2P
    let vpayP : Primrec (fun p : ℕ × List ℕ => p.2.getD p.2.length.unpair.2 0) :=
      (Primrec.list_getD 0).comp Primrec.snd payP
    refine Primrec.ite (Primrec.eq.comp tagP (Primrec.const 1))
      (Primrec.option_some.comp
        (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp t1P t2P))) ?_
    refine Primrec.ite (Primrec.eq.comp tagP (Primrec.const 2))
      (Primrec.option_some.comp
        (Primrec₂.natPair.comp (Primrec.const 2) (Primrec₂.natPair.comp v1P v2P))) ?_
    refine Primrec.ite (Primrec.eq.comp tagP (Primrec.const 3))
      (Primrec.option_some.comp (Primrec₂.natPair.comp (Primrec.const 3) vpayP))
      (Primrec.option_some.comp cP)
  refine Primrec.nat_strong_rec substFormCode hstep fun n c => ?_
  have hlen : ((List.range c).map (substFormCode n)).length = c := by simp
  dsimp only [step]
  rw [hlen]
  by_cases h1 : c.unpair.1 = 1
  · simp only [h1, ↓reduceIte]
    conv_rhs => rw [substFormCode]
    simp [h1]
  · by_cases h2 : c.unpair.1 = 2
    · have ha := unpair_snd_fst_lt_of_fst_pos (c := c) (by omega)
      have hb := unpair_snd_snd_lt_of_fst_pos (c := c) (by omega)
      simp only [h2, Nat.reduceEqDiff, ↓reduceIte, getD_map_range ha, getD_map_range hb]
      conv_rhs => rw [substFormCode]
      simp [h2]
    · by_cases h3 : c.unpair.1 = 3
      · have hp := unpair_snd_lt_of_fst_pos (c := c) (by omega)
        simp only [h3, Nat.reduceEqDiff, ↓reduceIte, getD_map_range hp]
        conv_rhs => rw [substFormCode]
        simp [h3]
      · simp only [h1, h2, h3, ↓reduceIte]
        conv_rhs => rw [substFormCode]
        simp [h1, h2, h3]

/-- The diagonalization function `diagCode` is primitive recursive (`Nat.Primrec`). -/
public theorem natPrimrec_diagCode : Nat.Primrec diagCode :=
  Primrec.nat_iff.mp (primrec₂_substFormCode.comp Primrec.id Primrec.id)

private lemma encTerm_subst_numeral {k : ℕ} (n : ℕ)
    (t : arithLanguage.Term (Fin 1 ⊕ Fin k)) :
    encTerm Empty.elim
      (t.subst (Sum.elim (Term.relabel Sum.inl ∘ fun _ : Fin 1 => numeral n)
        (Term.var ∘ Sum.inr))) =
      substTermCode n (encTerm (fun _ : Fin 1 => 0) t) := by
  induction t with
  | var x =>
    cases x with
    | inl a =>
      simp only [Term.subst, Sum.elim_inl, Function.comp_apply, relabel_numeral, encTerm]
      rw [substTermCode]
      simp only [Nat.unpair_pair]
      exact encTerm_numeral Empty.elim n
    | inr j =>
      simp only [Term.subst, Sum.elim_inr, Function.comp_apply, encTerm]
      rw [substTermCode]
      simp [Nat.unpair_pair]
  | func f ts ih =>
    cases f with
    | zero =>
      simp only [Term.subst, encTerm]
      rw [substTermCode]
      simp [Nat.unpair_pair]
    | one =>
      simp only [Term.subst, encTerm]
      rw [substTermCode]
      simp [Nat.unpair_pair]
    | add =>
      simp only [Term.subst, encTerm]
      conv_rhs => rw [substTermCode]
      simp [Nat.unpair_pair, ih 0, ih 1]
    | mul =>
      simp only [Term.subst, encTerm]
      conv_rhs => rw [substTermCode]
      simp [Nat.unpair_pair, ih 0, ih 1]

private lemma encFormula_subst_numeral {k : ℕ} (n : ℕ)
    (φ : arithLanguage.BoundedFormula (Fin 1) k) :
    encFormula Empty.elim (φ.subst (fun _ : Fin 1 => numeral n)) =
      substFormCode n (encFormula (fun _ : Fin 1 => 0) φ) := by
  induction φ with
  | falsum =>
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel, encFormula]
    rw [substFormCode]
    simp [Nat.unpair_pair]
  | equal t₁ t₂ =>
    simp only [BoundedFormula.subst, BoundedFormula.mapTermRel, encFormula]
    conv_rhs => rw [substFormCode]
    simp [Nat.unpair_pair, encTerm_subst_numeral]
  | rel r _ => exact Empty.elim r
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.subst] at ih₁ ih₂ ⊢
    simp only [BoundedFormula.mapTermRel, encFormula]
    conv_rhs => rw [substFormCode]
    simp [Nat.unpair_pair, ih₁, ih₂]
  | all φ ih =>
    simp only [BoundedFormula.subst] at ih ⊢
    simp only [BoundedFormula.mapTermRel, id_eq, encFormula]
    conv_rhs => rw [substFormCode]
    simp [Nat.unpair_pair, ih]

/-- Substituting the numeral `n` into a 1-variable formula `φ` yields Gödel number
`substFormCode n (formulaCode φ)`. -/
public theorem godelNumber_substNumeral (φ : arithLanguage.Formula (Fin 1)) (n : ℕ) :
    godelNumber (substNumeral φ n) = substFormCode n (formulaCode φ) :=
  encFormula_subst_numeral n φ

/-! ### Part 5: Diagonal Lemma and Tarski's Truth Undefinability Theorem -/

/-- **Diagonal (Fixed-Point) Lemma** for `(arithLanguage, ℕ, godelNumber)`:
for every `∅`-definable unary predicate `P : ℕ → Prop`, there exists an arithmetic sentence `σ`
such that `(ℕ ⊨ σ) ↔ P (godelNumber σ)`. -/
public theorem diagonal_lemma {P : ℕ → Prop}
    (hP : (∅ : Set ℕ).Definable₁ arithLanguage {n | P n}) :
    ∃ σ : arithLanguage.Sentence, (ℕ ⊨ σ) ↔ P (godelNumber σ) := by
  have hdiag : (∅ : Set ℕ).DefinableFun arithLanguage (fun v : Fin 1 → ℕ => diagCode (v 0)) :=
    definableFun_of_natPrimrec natPrimrec_diagCode
  have hmap : (∅ : Set ℕ).DefinableMap arithLanguage
      (fun v : Fin 1 → ℕ => fun _ : Fin 1 => diagCode (v 0)) := fun _ => hdiag
  have hcomp : (∅ : Set ℕ).Definable arithLanguage {v : Fin 1 → ℕ | P (diagCode (v 0))} := by
    simpa [Set.Definable₁] using Set.Definable.preimage_map hmap hP
  rw [Set.empty_definable_iff] at hcomp
  obtain ⟨θ, hθ⟩ := hcomp
  let e : ℕ := formulaCode θ
  let σ : arithLanguage.Sentence := substNumeral θ e
  refine ⟨σ, ?_⟩
  have hcode : godelNumber σ = diagCode e := godelNumber_substNumeral θ e
  rw [realize_substNumeral, hcode]
  have hmem : (![e] : Fin 1 → ℕ) ∈ {v : Fin 1 → ℕ | P (diagCode (v 0))} ↔
      (![e] : Fin 1 → ℕ) ∈ Set.ofPred θ.Realize := by
    rw [hθ]
  simpa using hmem.symm

/-- **Tarski's Truth Undefinability Theorem** (Tarski, 1956) for first-order arithmetic
`(arithLanguage, ℕ, godelNumber)`, proved unconditionally under standard Lean axioms:
there is no `∅`-definable unary predicate `T` on `ℕ` satisfying `T (godelNumber φ) ↔ (ℕ ⊨ φ)`
for every arithmetic sentence `φ`. -/
public theorem tarski_undefinability_arith :
    TarskiUndefinability arithLanguage ℕ godelNumber := by
  rintro ⟨T, hTdef, hTspec⟩
  have hnotT : (∅ : Set ℕ).Definable₁ arithLanguage {n | ¬ T n} := by
    change (∅ : Set ℕ).Definable arithLanguage {x : Fin 1 → ℕ | ¬ T (x 0)}
    exact hTdef.compl
  obtain ⟨σ, hσ⟩ := diagonal_lemma hnotT
  have hTσ := hTspec σ
  tauto

end Papers.arxiv_2210_08405

end
