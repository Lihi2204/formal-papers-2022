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

public import Papers.arxiv_2210_08405.Arithmetic

/-!
# Equivalence of Channel Non-Transferability and Tarski's Theorem (Theorems 1–2)

This module formalizes Theorems 1 and 2 of Farhad Naderian,
*"Non-Transferability in Communication Channels and Tarski`s Truth Theorem"* (`arXiv:2210.08405`,
Sections 2–3, `paper.md:120–296`).

## Main results

- `theorem_2_part_a_for_ts`, `theorem_2_part_b_for_ts`, `theorem_2_for_ts`, and
  `theorem_2_general`: parametric equivalence between definable active-channel non-transferability
  and Tarski's truth undefinability for any first-order structure `(L, M)` and sentence encoding
  `encode : L.Sentence → M`, faithfully following the paper's Proof (a) (`Decode(y) := T(TS⁻¹(y))`,
  Eqs. 3.1–3.4) and Proof (b) (`T(n) := Decode(TS(n))`, Eqs. 3.5–3.9) without invoking Tarski's
  theorem.
- `nonvacuity_theorem_2_truth_definable`: concrete finite-structure instance where `TruthDefinable`
  holds and `DefinableChannelNonTransferable` fails, confirming the parametric equivalence is
  non-vacuous in both truth regimes.
- `theorem_2_arith` and `theorem_2_arith_for_ts`: specialization of Theorem 2 to first-order
  arithmetic `(arithLanguage, ℕ, godelNumber)`.
- `theorem_1_arith` and `theorem_1_arith_liar_witness`: repaired Theorem 1 for arithmetical active
  communication channels, together with an explicit Diagonal-Lemma witness `σ` satisfying
  `(ℕ ⊨ σ) ↔ ¬ C.decode (C.ts (godelNumber σ))`.
- `nonvacuity_definableActiveChannel_arith`: concrete non-degenerate inhabitant of
  `DefinableActiveChannel arithLanguage ℕ godelNumber` with non-identity `ts n = 2 * n + 1`.
- `transferable_undefinable_arith` and `nonTransferable_undefinable_arith`: proof that neither
  the transferability predicate `Tr` nor the non-transferability predicate `NT` of an arithmetical
  active channel is arithmetically definable.
-/

public section

namespace Papers.arxiv_2210_08405

open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-! ### General Definability Closure Lemmas for Channel Composition -/

section DefinableChannelClosure

variable {L : FirstOrder.Language} {M : Type*} [L.Structure M]

private lemma definable_exists_unit {α : Type*} {S : Set ((α ⊕ Unit) → M)}
    (hS : (∅ : Set M).Definable L S) :
    (∅ : Set M).Definable L {v : α → M | ∃ u : M, Sum.elim v (fun _ => u) ∈ S} := by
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

/-- Forward transport along a definable function graph (`Decode(y) := ∃ x, ts x = y ∧ T x`,
formalizing `T (TS⁻¹ y)` on the range of `ts`, Section 3, Eq. 3.3, `paper.md:243`). -/
public theorem definable₁_image_of_graph {ts : M → M} {T : M → Prop}
    (hts : (∅ : Set M).Definable₂ L ts.graph)
    (hT : (∅ : Set M).Definable₁ L {n | T n}) :
    (∅ : Set M).Definable₁ L {y | ∃ x : M, ts x = y ∧ T x} := by
  have hgraph : (∅ : Set M).Definable L
      {w : Fin 1 ⊕ Unit → M | ts (w (Sum.inr ())) = w (Sum.inl 0)} := by
    let π : Fin 2 → Fin 1 ⊕ Unit := ![Sum.inr (), Sum.inl 0]
    have hpre := hts.preimage_comp π
    convert hpre using 1
    ext w
    simp [Function.graph, π]
  have hTpull : (∅ : Set M).Definable L
      {w : Fin 1 ⊕ Unit → M | T (w (Sum.inr ()))} := by
    let π : Fin 1 → Fin 1 ⊕ Unit := fun _ => Sum.inr ()
    have hpre := hT.preimage_comp π
    convert hpre using 1
    ext w
    simp [π]
  have hex := definable_exists_unit (hgraph.inter hTpull)
  change (∅ : Set M).Definable L {v : Fin 1 → M | ∃ x : M, ts x = v 0 ∧ T x}
  convert hex using 1
  ext v
  simp

/-- Pullback of a definable predicate along a definable function (`T(n) := Decode(TS(n))`,
formalizing Section 3, Eq. 3.7, `paper.md:276`). -/
public theorem definable₁_preimage_of_graph {ts : M → M} {D : M → Prop}
    (hts : (∅ : Set M).Definable₂ L ts.graph)
    (hD : (∅ : Set M).Definable₁ L {y | D y}) :
    (∅ : Set M).Definable₁ L {x | D (ts x)} := by
  have hgraph : (∅ : Set M).Definable L
      {w : Fin 1 ⊕ Unit → M | ts (w (Sum.inl 0)) = w (Sum.inr ())} := by
    let π : Fin 2 → Fin 1 ⊕ Unit := ![Sum.inl 0, Sum.inr ()]
    have hpre := hts.preimage_comp π
    convert hpre using 1
    ext w
    simp [Function.graph, π]
  have hDpull : (∅ : Set M).Definable L
      {w : Fin 1 ⊕ Unit → M | D (w (Sum.inr ()))} := by
    let π : Fin 1 → Fin 1 ⊕ Unit := fun _ => Sum.inr ()
    have hpre := hD.preimage_comp π
    convert hpre using 1
    ext w
    simp [π]
  have hex := definable_exists_unit (hgraph.inter hDpull)
  change (∅ : Set M).Definable L {v : Fin 1 → M | D (ts (v 0))}
  convert hex using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨ts (v 0), rfl, h⟩
  · rintro ⟨y, rfl, hy⟩
    exact hy

/-- The identity transmission system `id : M → M` always has an `∅`-definable graph. -/
public theorem definable₂_graph_id :
    (∅ : Set M).Definable₂ L (id : M → M).graph := by
  have hdiag := Set.Definable.diagonal L (∅ : Set M)
  convert hdiag using 1
  ext ⟨a, b⟩
  simp [Function.graph, Set.diagonal]

/-- Boolean biconditional of two `∅`-definable unary predicates is `∅`-definable. -/
public theorem definable₁_iff {P Q : M → Prop}
    (hP : (∅ : Set M).Definable₁ L {n | P n})
    (hQ : (∅ : Set M).Definable₁ L {n | Q n}) :
    (∅ : Set M).Definable₁ L {n | P n ↔ Q n} := by
  have hcomb : (∅ : Set M).Definable L
      (({x : Fin 1 → M | P (x 0)} ∩ {x : Fin 1 → M | Q (x 0)}) ∪
        ({x : Fin 1 → M | P (x 0)}ᶜ ∩ {x : Fin 1 → M | Q (x 0)}ᶜ)) :=
    (hP.inter hQ).union (hP.compl.inter hQ.compl)
  change (∅ : Set M).Definable L {x : Fin 1 → M | P (x 0) ↔ Q (x 0)}
  convert hcomb using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
  tauto

end DefinableChannelClosure

/-! ### Theorem 2: Parametric Equivalence with Tarski's Undefinability (`paper.md:218–296`) -/

section ParametricTheorem2

variable {L : FirstOrder.Language} {M : Type*} [L.Structure M]
variable {encode : L.Sentence → M}

/-- **Theorem 2, Part (a)** for a fixed definable injective transmission system `ts`
(`paper.md:225–256`, Eqs. 3.1–3.4): if every definable decoder over `(encode, ts)` has a
non-transferable sentence, then truth is undefinable in `(L, M, encode)`. Proof by contradiction:
from a definable truth predicate `T`, define `decode y := ∃ x, ts x = y ∧ T x` (i.e.
`T (TS⁻¹ y)` on the range of `ts`), transferring every sentence `φ`. -/
public theorem theorem_2_part_a_for_ts {ts : M → M}
    (hinj : Function.Injective ts)
    (hts : (∅ : Set M).Definable₂ L ts.graph)
    (hNT : ChannelNonTransferableForTS L M encode ts) :
    TarskiUndefinability L M encode := by
  rintro ⟨T, hTdef, hTspec⟩
  let decode : M → Prop := fun y => ∃ x : M, ts x = y ∧ T x
  have hdecode : (∅ : Set M).Definable₁ L {y | decode y} :=
    definable₁_image_of_graph hts hTdef
  obtain ⟨φ, hφ⟩ := hNT decode hdecode
  apply hφ
  change (∃ x : M, ts x = ts (encode φ) ∧ T x) ↔ M ⊨ φ
  constructor
  · rintro ⟨x, hx, hTx⟩
    rw [hinj hx] at hTx
    exact (hTspec φ).mp hTx
  · intro hM
    exact ⟨encode φ, rfl, (hTspec φ).mpr hM⟩

/-- **Theorem 2, Part (b)** for a fixed definable transmission system `ts` (`paper.md:257–295`,
Eqs. 3.5–3.9): if truth is undefinable in `(L, M, encode)`, then no definable decoder over
`(encode, ts)` can transfer every sentence. Proof by contradiction: from a definable decoder
transferring every sentence, define `T n := decode (ts n)`, contradicting truth undefinability. -/
public theorem theorem_2_part_b_for_ts {ts : M → M}
    (hts : (∅ : Set M).Definable₂ L ts.graph)
    (hTarski : TarskiUndefinability L M encode) :
    ChannelNonTransferableForTS L M encode ts := by
  intro decode hdecode
  by_contra hAll
  push Not at hAll
  apply hTarski
  refine ⟨fun n => decode (ts n), definable₁_preimage_of_graph hts hdecode, ?_⟩
  exact hAll

/-- **Theorem 2 (Parametric, Fixed Active `TS`)** (`paper.md:218–296`): for any first-order
structure `(L, M)`, sentence encoding `encode : L.Sentence → M`, and `∅`-definable injective
transmission system `ts : M → M`, channel non-transferability over `(encode, ts)` is equivalent
to Tarski's truth undefinability for `(L, M, encode)`. -/
public theorem theorem_2_for_ts {ts : M → M}
    (hinj : Function.Injective ts)
    (hts : (∅ : Set M).Definable₂ L ts.graph) :
    ChannelNonTransferableForTS L M encode ts ↔ TarskiUndefinability L M encode :=
  ⟨theorem_2_part_a_for_ts hinj hts, theorem_2_part_b_for_ts hts⟩

/-- **Theorem 2 (Parametric, All Definable Active Channels)** (`paper.md:218–296`): for any
first-order structure `(L, M)` and sentence encoding `encode : L.Sentence → M`, non-transferability
of all definable active channels is equivalent to Tarski's truth undefinability for
`(L, M, encode)`. -/
public theorem theorem_2_general :
    DefinableChannelNonTransferable L M encode ↔ TarskiUndefinability L M encode := by
  constructor
  · intro hAll
    refine theorem_2_part_a_for_ts Function.injective_id (definable₂_graph_id (L := L) (M := M)) ?_
    intro decode hdecode
    let C : DefinableActiveChannel L M encode :=
      { ts := id
        ts_injective := Function.injective_id
        ts_definable := definable₂_graph_id
        decode := decode
        decode_definable := hdecode }
    exact hAll C
  · intro hTarski C
    exact theorem_2_part_b_for_ts C.ts_definable hTarski C.decode C.decode_definable

end ParametricTheorem2

/-! ### Non-Vacuity of Parametric Theorem 2 in the Truth-Definable Regime -/

section TruthDefinableWitness

/-- Non-vacuity witness showing that on `(boolConstLanguage, Bool)` with semantic truth encoding
`φ ↦ decide (Bool ⊨ φ)`, truth IS `∅`-definable and consequently a definable active channel
transfers every sentence (both sides of `theorem_2_general` are `False`). -/
public theorem nonvacuity_theorem_2_truth_definable :
    ∃ encode : boolConstLanguage.Sentence → Bool,
      TruthDefinable boolConstLanguage Bool encode ∧
        ¬ DefinableChannelNonTransferable boolConstLanguage Bool encode := by
  classical
  let encode : boolConstLanguage.Sentence → Bool := fun φ => decide (Bool ⊨ φ)
  have hTruth : TruthDefinable boolConstLanguage Bool encode := by
    refine ⟨fun b => b = true, ?_, ?_⟩
    · rw [Set.Definable₁, Set.empty_definable_iff]
      refine ⟨((Term.var (0 : Fin 1)).equal (Term.func BoolConstFunc.ff default)).not, ?_⟩
      ext v
      simp only [Set.mem_ofPred_eq, Formula.realize_not, Formula.realize_equal, Term.realize_var]
      change v 0 = true ↔ ¬ v 0 = false
      cases v 0 <;> simp
    · intro φ
      simp [encode]
  refine ⟨encode, hTruth, ?_⟩
  intro hNT
  exact (theorem_2_general.mp hNT) hTruth

end TruthDefinableWitness

/-! ### Arithmetic Specializations: Theorems 1 and 2 on `(arithLanguage, ℕ, godelNumber)` -/

/-- **Theorem 2 (Arithmetic Form)** (`paper.md:218–296`): non-transferability over all
arithmetically definable active channels on `(arithLanguage, ℕ, godelNumber)` is equivalent to
Tarski's Truth Undefinability Theorem for first-order arithmetic. -/
public theorem theorem_2_arith :
    DefinableChannelNonTransferable arithLanguage ℕ godelNumber ↔
      TarskiUndefinability arithLanguage ℕ godelNumber :=
  theorem_2_general

/-- **Theorem 2 (Arithmetic Form, Fixed Active `TS`)** (`paper.md:218–296`): for any
`∅`-definable injective transmission system `ts : ℕ → ℕ`, channel non-transferability over
`(godelNumber, ts)` is equivalent to Tarski's Truth Undefinability Theorem. -/
public theorem theorem_2_arith_for_ts {ts : ℕ → ℕ}
    (hinj : Function.Injective ts)
    (hts : (∅ : Set ℕ).Definable₂ arithLanguage ts.graph) :
    ChannelNonTransferableForTS arithLanguage ℕ godelNumber ts ↔
      TarskiUndefinability arithLanguage ℕ godelNumber :=
  theorem_2_for_ts hinj hts

/-- **Theorem 1 (Arithmetical Active Channels)** (`paper.md:120–213`, repaired with the
arithmetical definability hypothesis of Section 3): every arithmetically definable active
communication channel over `(arithLanguage, ℕ, godelNumber)` has at least one non-transferable
sentence. -/
public theorem theorem_1_arith :
    DefinableChannelNonTransferable arithLanguage ℕ godelNumber :=
  theorem_2_arith.mpr tarski_undefinability_arith

/-- **Direct Diagonal Witness for Theorem 1 (Communication-Channel Liar Sentence)**
(`paper.md:156–213, 312–343`): for every arithmetically definable active channel `C`, applying the
Diagonal Lemma to `¬ C.decode (C.ts x)` constructs an explicit arithmetic sentence `σ` satisfying
`(ℕ ⊨ σ) ↔ ¬ C.decode (C.ts (godelNumber σ))`, which is unconditionally non-transferable over `C`.
This repairs Proof B's diagonalization (`paper.md:183–212`), where diagonalizing on `NT` instead
of `¬ Decode(TS(·))` fails to force non-transferability. -/
public theorem theorem_1_arith_liar_witness
    (C : DefinableActiveChannel arithLanguage ℕ godelNumber) :
    ∃ σ : arithLanguage.Sentence,
      ((ℕ ⊨ σ) ↔ ¬ C.decode (C.ts (godelNumber σ))) ∧
        C.toActiveChannel.NonTransferable (fun φ => ℕ ⊨ φ) σ := by
  have hpred : (∅ : Set ℕ).Definable₁ arithLanguage {n | C.decode (C.ts n)} :=
    definable₁_preimage_of_graph C.ts_definable C.decode_definable
  have hneg : (∅ : Set ℕ).Definable₁ arithLanguage {n | ¬ C.decode (C.ts n)} := by
    change (∅ : Set ℕ).Definable arithLanguage {x : Fin 1 → ℕ | ¬ C.decode (C.ts (x 0))}
    exact hpred.compl
  obtain ⟨σ, hσ⟩ := diagonal_lemma hneg
  refine ⟨σ, hσ, ?_⟩
  intro hTr
  change C.decode (C.ts (godelNumber σ)) ↔ ℕ ⊨ σ at hTr
  tauto

/-- Joint non-vacuity witness for `DefinableActiveChannel arithLanguage ℕ godelNumber`: constructs
a concrete non-degenerate arithmetical active channel with non-identity injective transmission
system `ts n = 2 * n + 1` and non-trivial decoder accepting `2 * godelNumber ⊤ + 1`. -/
public theorem nonvacuity_definableActiveChannel_arith :
    ∃ C : DefinableActiveChannel arithLanguage ℕ godelNumber,
      (∀ n, C.ts n = 2 * n + 1) ∧
        C.toActiveChannel.Transferable (fun φ => ℕ ⊨ φ) (⊤ : arithLanguage.Sentence) ∧
        C.toActiveChannel.HasNonTransferable (fun φ => ℕ ⊨ φ) := by
  have hts_prim : Nat.Primrec (fun n : ℕ => 2 * n + 1) :=
    Primrec.nat_iff.mp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
  have hts_def : (∅ : Set ℕ).Definable₂ arithLanguage (fun n : ℕ => 2 * n + 1).graph :=
    definable₂_graph_of_natPrimrec hts_prim
  let target : ℕ := 2 * godelNumber (⊤ : arithLanguage.Sentence) + 1
  have hdec_def : (∅ : Set ℕ).Definable₁ arithLanguage {n | n = target} := by
    rw [Set.Definable₁, Set.empty_definable_iff]
    refine ⟨(Term.var (0 : Fin 1)).equal (numeral target), ?_⟩
    ext v
    simp
  let C : DefinableActiveChannel arithLanguage ℕ godelNumber :=
    { ts := fun n => 2 * n + 1
      ts_injective := fun a b h => by dsimp only at h; omega
      ts_definable := hts_def
      decode := fun n => n = target
      decode_definable := hdec_def }
  refine ⟨C, fun _ => rfl, ?_, theorem_1_arith C⟩
  change (2 * godelNumber (⊤ : arithLanguage.Sentence) + 1 = target) ↔
    (ℕ ⊨ (⊤ : arithLanguage.Sentence))
  simp [target]

/-! ### Arithmetical Undefinability of `Tr` and `NT` (`paper.md:123–135, 183–212`) -/

/-- For any arithmetically definable active channel `C`, its transferability predicate `Tr`
(`paper.md:132`, Eq. 2.2) is NOT `∅`-definable in `(arithLanguage, ℕ)`: defining `Tr` would
immediately define truth via `(ℕ ⊨ φ) ↔ (C.decode (C.ts ⌈φ⌉) ↔ Tr ⌈φ⌉)`. -/
public theorem transferable_undefinable_arith
    (C : DefinableActiveChannel arithLanguage ℕ godelNumber) :
    ¬ ∃ Tr : ℕ → Prop, (∅ : Set ℕ).Definable₁ arithLanguage {n | Tr n} ∧
      ∀ φ : arithLanguage.Sentence,
        Tr (godelNumber φ) ↔ C.toActiveChannel.Transferable (fun ψ => ℕ ⊨ ψ) φ := by
  rintro ⟨Tr, hTrDef, hTrSpec⟩
  apply tarski_undefinability_arith
  have hDecTS : (∅ : Set ℕ).Definable₁ arithLanguage {n | C.decode (C.ts n)} :=
    definable₁_preimage_of_graph C.ts_definable C.decode_definable
  refine ⟨fun n => C.decode (C.ts n) ↔ Tr n, definable₁_iff hDecTS hTrDef, ?_⟩
  intro φ
  have hφ := hTrSpec φ
  change Tr (godelNumber φ) ↔ (C.decode (C.ts (godelNumber φ)) ↔ ℕ ⊨ φ) at hφ
  tauto

/-- For any arithmetically definable active channel `C`, its non-transferability predicate `NT`
(`paper.md:131`, Eq. 2.2) is NOT `∅`-definable in `(arithLanguage, ℕ)`. This explains why Proof B's
assumption (`paper.md:183`) that `NT` and `Tr` appear in the enumerated arithmetic predicate table
cannot hold in general. -/
public theorem nonTransferable_undefinable_arith
    (C : DefinableActiveChannel arithLanguage ℕ godelNumber) :
    ¬ ∃ NT : ℕ → Prop, (∅ : Set ℕ).Definable₁ arithLanguage {n | NT n} ∧
      ∀ φ : arithLanguage.Sentence,
        NT (godelNumber φ) ↔ C.toActiveChannel.NonTransferable (fun ψ => ℕ ⊨ ψ) φ := by
  rintro ⟨NT, hNTDef, hNTSpec⟩
  apply transferable_undefinable_arith C
  refine ⟨fun n => ¬ NT n, ?_, ?_⟩
  · change (∅ : Set ℕ).Definable arithLanguage {x : Fin 1 → ℕ | ¬ NT (x 0)}
    exact hNTDef.compl
  · intro φ
    have hφ := hNTSpec φ
    change NT (godelNumber φ) ↔ ¬ C.toActiveChannel.Transferable (fun ψ => ℕ ⊨ ψ) φ at hφ
    tauto

end Papers.arxiv_2210_08405

end
