module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Emdin, Alexander S. Kulikov, Ivan
   Mihajlin, and Nikita Slezkin, "CNF Encodings of Parity", lipics-mfcs-2022-47, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.47. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.Bounds.Defs
import CslibFrontier.Logics.Propositional.CNF.Parity
import CslibFrontier.Logics.Propositional.Parity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# CNF Encodings, Depth-3 Circuits, and Exact CNF Size of Parity

This module defines CNF encodings of Boolean functions with non-deterministic (auxiliary) variables,
depth-3 `Σ₃`-formulas and `Σ₃`-circuits, and auxiliary-variable restriction/projection operations,
following Section 2 of *CNF Encodings of Parity* (`doi:10.4230/LIPIcs.MFCS.2022.47`).

## Main definitions

* `Papers.lipics_mfcs_2022_47.IsCNFEncoding`: a CNF formula over `Fin n ⊕ Fin s` encodes
  `f : BitString n → Bool` when `f x = true ↔ ∃ y : BitString s, F.eval (Sum.elim x y) = true`.
* `Papers.lipics_mfcs_2022_47.projectDet`, `Papers.lipics_mfcs_2022_47.restrictAux`:
  projection of a clause onto deterministic variables and restriction of a CNF encoding by an
  assignment to its auxiliary variables.
* `Papers.lipics_mfcs_2022_47.SigmaThreeFormula`,
  `Papers.lipics_mfcs_2022_47.SigmaThreeCircuit`:
  depth-3 `OR ∘ AND ∘ OR` formulas and circuits (the latter allowing shared clauses).
* `Papers.lipics_mfcs_2022_47.par4Encoding`: explicit 10-clause CNF encoding of `PAR₄` with
  2 auxiliary variables.

## Main results

* `Papers.lipics_mfcs_2022_47.lemma2_parity_cnf_min_size`: Lemma 2 — the minimum size of a CNF
  computing `PARₙ` (`n ≥ 1`) is `2 ^ (n - 1)`.
* `Papers.lipics_mfcs_2022_47.isCNFEncoding_par4Encoding`: `par4Encoding` encodes `PAR₄` with
  `10` clauses and `2` auxiliary variables.
-/

public section

namespace Papers.lipics_mfcs_2022_47

open Cslib Cslib.Logic.PL Finset

/-! ### CNF encodings with non-deterministic variables -/

/-- A CNF formula `F` over `n` deterministic variables (`Sum.inl`) and `s` non-deterministic
(auxiliary) variables (`Sum.inr`) *encodes* `f : BitString n → Bool` if `f x = true` holds if and
only if there exists an assignment `y : BitString s` such that `F.eval (Sum.elim x y) = true`
(Section 2.3, Equation (5)). -/
def IsCNFEncoding {n s : ℕ} (f : BitString n → Bool) (F : CNF (Fin n ⊕ Fin s)) : Prop :=
  ∀ x : BitString n, f x = true ↔ ∃ y : BitString s, F.eval (Sum.elim x y) = true

/-- Characterization of `IsCNFEncoding`. -/
theorem isCNFEncoding_iff {n s : ℕ} {f : BitString n → Bool} {F : CNF (Fin n ⊕ Fin s)} :
    IsCNFEncoding f F ↔
      ∀ x : BitString n, f x = true ↔ ∃ y : BitString s, F.eval (Sum.elim x y) = true :=
  Iff.rfl

/-- An encoding of a function that is not identically `true` has at least one clause. -/
theorem one_le_length_of_isCNFEncoding_of_exists_false {n s : ℕ} {f : BitString n → Bool}
    {F : CNF (Fin n ⊕ Fin s)} (hF : IsCNFEncoding f F) (hf : ∃ x, f x = false) :
    1 ≤ F.length := by
  obtain ⟨x, hx⟩ := hf
  rcases hlen : F with _ | ⟨c, rest⟩
  · have htrue : f x = true := (hF x).2 ⟨fun _ ↦ false, by simp [hlen]⟩
    exact absurd (hx.symm.trans htrue) Bool.false_ne_true
  · simp

/-- Any CNF encoding of `parity n` for `n ≥ 1` has at least one clause. -/
theorem one_le_length_of_isCNFEncoding_parity {n s : ℕ}
    {F : CNF (Fin n ⊕ Fin s)} (hF : IsCNFEncoding (parity n) F) : 1 ≤ F.length :=
  one_le_length_of_isCNFEncoding_of_exists_false hF
    ⟨fun _ ↦ false, by simp [parity, parityOn_eq_sum, show false = (0 : Bool) from rfl]⟩

/-! ### Auxiliary-variable projection and restriction -/

/-- The deterministic projection of a clause over `Fin n ⊕ Fin s`: removes all literals on
non-deterministic variables. -/
def projectDet {n s : ℕ} (c : Clause (Fin n ⊕ Fin s)) : Clause (Fin n) :=
  c.filterMap fun l ↦
    match l.1 with
    | Sum.inl i => some (i, l.2)
    | Sum.inr _ => none

/-- A literal `(i, b)` belongs to `projectDet c` iff `(Sum.inl i, b) ∈ c`. -/
@[simp] theorem mem_projectDet {n s : ℕ} {c : Clause (Fin n ⊕ Fin s)} {l : Literal (Fin n)} :
    l ∈ projectDet c ↔ (Sum.inl l.1, l.2) ∈ c := by
  rcases l with ⟨i, b⟩
  simp only [projectDet, List.mem_filterMap]
  constructor
  · rintro ⟨⟨v | j, b'⟩, hmem, hsome⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      exact hmem
    · simp at hsome
  · intro hmem
    exact ⟨(Sum.inl i, b), hmem, rfl⟩

/-- `projectDet c` has at most as many literals as `c`. -/
theorem length_projectDet_le {n s : ℕ} (c : Clause (Fin n ⊕ Fin s)) :
    (projectDet c).length ≤ c.length :=
  List.length_filterMap_le _ c

/-- Whether a clause over `Fin n ⊕ Fin s` is satisfied by the auxiliary assignment `y`. -/
def auxSatisfies {n s : ℕ} (y : BitString s) (c : Clause (Fin n ⊕ Fin s)) : Bool :=
  c.any fun l ↦
    match l.1 with
    | Sum.inl _ => false
    | Sum.inr j => y j == l.2

/-- Characterization of `auxSatisfies`. -/
theorem auxSatisfies_eq_true_iff {n s : ℕ} (y : BitString s) (c : Clause (Fin n ⊕ Fin s)) :
    auxSatisfies y c = true ↔ ∃ j : Fin s, ∃ b : Bool, (Sum.inr j, b) ∈ c ∧ y j = b := by
  simp only [auxSatisfies, List.any_eq_true]
  constructor
  · rintro ⟨⟨_ | j, b⟩, hmem, hval⟩
    · simp at hval
    · exact ⟨j, b, hmem, beq_iff_eq.mp hval⟩
  · rintro ⟨j, b, hmem, hy⟩
    exact ⟨(Sum.inr j, b), hmem, beq_iff_eq.mpr hy⟩

/-- A clause evaluates to `true` on `(x, y)` iff `y` satisfies one of its auxiliary literals or `x`
satisfies its deterministic projection. -/
theorem eval_clause_sum_elim {n s : ℕ} (x : BitString n) (y : BitString s)
    (c : Clause (Fin n ⊕ Fin s)) :
    c.eval (Sum.elim x y) = (auxSatisfies y c || (projectDet c).eval x) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Clause.eval_eq_true_iff, auxSatisfies_eq_true_iff,
    Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨⟨i | j, b⟩, hmem, hval⟩
    · exact Or.inr ⟨(i, b), mem_projectDet.mpr hmem, hval⟩
    · exact Or.inl ⟨j, b, hmem, hval⟩
  · rintro (⟨j, b, hmem, hy⟩ | ⟨⟨i, b⟩, hmem, hx⟩)
    · exact ⟨(Sum.inr j, b), hmem, hy⟩
    · exact ⟨(Sum.inl i, b), mem_projectDet.mp hmem, hx⟩

/-- Restrict a CNF formula over `Fin n ⊕ Fin s` by fixing the auxiliary variables to `y`: drop
clauses satisfied by `y` and project the remaining clauses onto `Fin n`. -/
def restrictAux {n s : ℕ} (F : CNF (Fin n ⊕ Fin s)) (y : BitString s) : CNF (Fin n) :=
  (F.filter fun c ↦ !auxSatisfies y c).map projectDet

/-- Membership in `restrictAux F y`. -/
theorem mem_restrictAux {n s : ℕ} {F : CNF (Fin n ⊕ Fin s)} {y : BitString s}
    {d : Clause (Fin n)} :
    d ∈ restrictAux F y ↔ ∃ c ∈ F, auxSatisfies y c = false ∧ projectDet c = d := by
  simp only [restrictAux, List.mem_map, List.mem_filter, Bool.not_eq_true']
  exact ⟨fun ⟨c, ⟨hc, haux⟩, hproj⟩ ↦ ⟨c, hc, haux, hproj⟩,
    fun ⟨c, hc, haux, hproj⟩ ↦ ⟨c, ⟨hc, haux⟩, hproj⟩⟩

/-- `restrictAux F y` evaluates at `x` to `F.eval (Sum.elim x y)`. -/
@[simp] theorem eval_restrictAux {n s : ℕ} (F : CNF (Fin n ⊕ Fin s)) (y : BitString s)
    (x : BitString n) : (restrictAux F y).eval x = F.eval (Sum.elim x y) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    rw [eval_clause_sum_elim, Bool.or_eq_true]
    cases haux : auxSatisfies y c
    · exact Or.inr (h (projectDet c) (mem_restrictAux.mpr ⟨c, hc, haux, rfl⟩))
    · exact Or.inl rfl
  · intro h d hd
    obtain ⟨c, hc, haux, rfl⟩ := mem_restrictAux.mp hd
    have hcx := h c hc
    rw [eval_clause_sum_elim, haux, Bool.false_or] at hcx
    exact hcx

/-- `restrictAux F y` has at most as many clauses as `F`. -/
theorem length_restrictAux_le {n s : ℕ} (F : CNF (Fin n ⊕ Fin s)) (y : BitString s) :
    (restrictAux F y).length ≤ F.length := by
  rw [restrictAux, List.length_map]
  exact List.length_filter_le _ _

/-- Every clause of `restrictAux F y` has length bounded by the maximum clause length of `F`. -/
theorem length_le_of_mem_restrictAux {n s k : ℕ} {F : CNF (Fin n ⊕ Fin s)}
    (hk : ∀ c ∈ F, c.length ≤ k) (y : BitString s) {d : Clause (Fin n)}
    (hd : d ∈ restrictAux F y) : d.length ≤ k := by
  obtain ⟨c, hc, -, rfl⟩ := mem_restrictAux.mp hd
  exact (length_projectDet_le c).trans (hk c hc)

/-! ### Depth-3 `Σ₃`-formulas and `Σ₃`-circuits -/

/-- A depth-3 `Σ₃`-formula (`OR ∘ AND ∘ OR`) over `n` Boolean variables is a list of CNF formulas
evaluated disjunctively without sharing clauses (Section 2.5). -/
abbrev SigmaThreeFormula (n : ℕ) : Type := List (CNF (Fin n))

/-- Evaluate a `Σ₃`-formula on `x : BitString n`. -/
def SigmaThreeFormula.eval {n : ℕ} (Fs : SigmaThreeFormula n) (x : BitString n) : Bool :=
  Fs.any fun F ↦ F.eval x

/-- The number of second-layer AND gates in a `Σ₃`-formula. -/
def SigmaThreeFormula.numAnds {n : ℕ} (Fs : SigmaThreeFormula n) : ℕ :=
  Fs.length

/-- The number of third-layer OR gates (clauses, counted without sharing) in a `Σ₃`-formula. -/
def SigmaThreeFormula.numOrs {n : ℕ} (Fs : SigmaThreeFormula n) : ℕ :=
  (Fs.map List.length).sum

/-- The size of a `Σ₃`-formula (excluding the output OR gate): `numAnds + numOrs`. -/
def SigmaThreeFormula.size {n : ℕ} (Fs : SigmaThreeFormula n) : ℕ :=
  Fs.numAnds + Fs.numOrs

/-- Evaluation of a `Σ₃`-formula as `List.any`. -/
@[simp] theorem SigmaThreeFormula.eval_def {n : ℕ} (Fs : SigmaThreeFormula n) (x : BitString n) :
    Fs.eval x = Fs.any (fun F ↦ F.eval x) := by rfl

/-- Number of AND gates in a `Σ₃`-formula is `Fs.length`. -/
@[simp] theorem SigmaThreeFormula.numAnds_def {n : ℕ} (Fs : SigmaThreeFormula n) :
    Fs.numAnds = Fs.length := by rfl

/-- Number of OR gates in a `Σ₃`-formula is `(Fs.map List.length).sum`. -/
@[simp] theorem SigmaThreeFormula.numOrs_def {n : ℕ} (Fs : SigmaThreeFormula n) :
    Fs.numOrs = (Fs.map List.length).sum := by rfl

/-- Size of a `Σ₃`-formula is `Fs.numAnds + Fs.numOrs`. -/
@[simp] theorem SigmaThreeFormula.size_def {n : ℕ} (Fs : SigmaThreeFormula n) :
    Fs.size = Fs.numAnds + Fs.numOrs := by rfl

/-- Predicate stating that `Fs` is a `Σ₃(t, r)`-formula computing `f`. -/
def SigmaThreeFormula.IsSigmaThree {n : ℕ} (t r : ℕ) (f : BitString n → Bool)
    (Fs : SigmaThreeFormula n) : Prop :=
  Fs.numAnds ≤ t ∧ Fs.numOrs ≤ r ∧ ∀ x : BitString n, Fs.eval x = f x

/-- Characterization of `SigmaThreeFormula.IsSigmaThree`. -/
theorem SigmaThreeFormula.isSigmaThree_iff {n : ℕ} {t r : ℕ} {f : BitString n → Bool}
    {Fs : SigmaThreeFormula n} :
    Fs.IsSigmaThree t r f ↔
      Fs.numAnds ≤ t ∧ Fs.numOrs ≤ r ∧ ∀ x : BitString n, Fs.eval x = f x :=
  Iff.rfl

/-- A `Σ₃(t, r)`-circuit over `n` Boolean variables: an OR of `t` second-layer AND gates over a
shared pool of `r` third-layer OR gates (clauses) (Section 2.5). -/
@[ext] structure SigmaThreeCircuit (n t r : ℕ) where
  /-- The `r` third-layer OR gates (shared clauses). -/
  clauses : Fin r → Clause (Fin n)
  /-- For each of the `t` second-layer AND gates, the set of clauses it conjoins. -/
  ands : Fin t → Finset (Fin r)

/-- Evaluate a `Σ₃(t, r)`-circuit on `x : BitString n`. -/
def SigmaThreeCircuit.eval {n t r : ℕ} (C : SigmaThreeCircuit n t r) (x : BitString n) : Bool :=
  decide (∃ j : Fin t, ∀ i ∈ C.ands j, (C.clauses i).eval x = true)

/-- The size of a `Σ₃(t, r)`-circuit (excluding the output OR gate): `t + r`. -/
def SigmaThreeCircuit.size {n t r : ℕ} (_C : SigmaThreeCircuit n t r) : ℕ :=
  t + r

/-- Size of a `Σ₃(t, r)`-circuit is `t + r`. -/
@[simp] theorem SigmaThreeCircuit.size_def {n t r : ℕ} (C : SigmaThreeCircuit n t r) :
    C.size = t + r := by rfl

/-- Evaluation characterization for `SigmaThreeCircuit`. -/
theorem SigmaThreeCircuit.eval_eq_true_iff {n t r : ℕ} (C : SigmaThreeCircuit n t r)
    (x : BitString n) :
    C.eval x = true ↔ ∃ j : Fin t, ∀ i ∈ C.ands j, (C.clauses i).eval x = true := by
  simp [SigmaThreeCircuit.eval]

/-- A `Σ₃(t, r)`-circuit computes `f` when `C.eval x = f x` for all `x`. -/
def SigmaThreeCircuit.Computes {n t r : ℕ} (C : SigmaThreeCircuit n t r)
    (f : BitString n → Bool) : Prop :=
  ∀ x : BitString n, C.eval x = f x

/-- Characterization of `SigmaThreeCircuit.Computes`. -/
theorem SigmaThreeCircuit.computes_iff {n t r : ℕ} {C : SigmaThreeCircuit n t r}
    {f : BitString n → Bool} :
    C.Computes f ↔ ∀ x : BitString n, C.eval x = f x :=
  Iff.rfl

/-! ### Lemma 2: Minimum CNF size of `PARₙ` -/

/-- Exact clause count of `CNF.parityOnEq univ c` on `Fin n` (`n ≥ 1`): `2 ^ (n - 1)`. -/
private theorem length_parityOnEq_univ_eq {n : ℕ} (hn : 1 ≤ n) (c : Bool) :
    (CNF.parityOnEq (Finset.univ : Finset (Fin n)) c).length = 2 ^ (n - 1) := by
  rw [CNF.parityOnEq, List.length_map, Finset.length_toList]
  let e : {A : Finset (Fin n) // A ∈ (Finset.univ : Finset (Fin n)).powerset ∧
      parityOn Finset.univ (fun i ↦ decide (i ∈ A)) ≠ c} ≃
      {x : BitString n // parity n x = !c} :=
    { toFun := fun ⟨A, _, hA⟩ ↦
        ⟨fun i ↦ decide (i ∈ A), by
          change parityOn Finset.univ (fun i ↦ decide (i ∈ A)) = !c
          cases h : parityOn Finset.univ (fun i ↦ decide (i ∈ A)) <;> cases c <;> simp_all⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨Finset.univ.filter fun i ↦ x i = true, Finset.mem_powerset.mpr (Finset.subset_univ _), by
          have hcongr : (fun i : Fin n ↦ decide (i ∈ Finset.univ.filter fun i ↦ x i = true)) =
              x := by
            funext i
            cases hi : x i <;> simp [hi]
          rw [hcongr]
          change parity n x ≠ c
          rw [hx]
          cases c <;> decide⟩
      left_inv := fun ⟨A, _, _⟩ ↦ by
        ext i
        simp
      right_inv := fun ⟨x, _⟩ ↦ by
        ext i
        cases hi : x i <;> simp [hi] }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_subtype] at hcard
  have hfilter :
      #{A ∈ (Finset.univ : Finset (Fin n)).powerset |
          parityOn Finset.univ (fun i ↦ decide (i ∈ A)) ≠ c} =
        #{A : Finset (Fin n) | A ∈ (Finset.univ : Finset (Fin n)).powerset ∧
          parityOn Finset.univ (fun i ↦ decide (i ∈ A)) ≠ c} := by
    congr 1
    ext A
    simp
  rw [hfilter, hcard]
  cases c
  · exact card_filter_parity_eq_true hn
  · exact card_filter_parity_eq_false hn

/-- **Lemma 2** (Section 2.2): For `n ≥ 1`, the minimum number of clauses in a CNF formula
computing `PARₙ` is `2 ^ (n - 1)`. -/
theorem lemma2_parity_cnf_min_size {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {m : ℕ | ∃ F : CNF (Fin n), (∀ x, F.eval x = parity n x) ∧ F.length = m}
      (2 ^ (n - 1)) := by
  refine ⟨⟨CNF.parityOnEq Finset.univ true, fun x ↦ ?_, length_parityOnEq_univ_eq hn true⟩, ?_⟩
  · rw [Bool.eq_iff_iff, CNF.eval_parityOnEq_eq_true_iff]
    rfl
  · rintro m ⟨F, hF, rfl⟩
    exact CNF.two_pow_le_length_of_eval_eq_parity hn hF

/-! ### Equation (6): Explicit 10-clause CNF encoding of `PAR₄` -/

/-- The explicit 10-clause CNF encoding of `PAR₄` with `2` non-deterministic variables
(adapted from Section 2.3, Equation (6), with the final two clauses enforcing `y₂ = ¬x₄` so that
`x₁ ⊕ x₂ ⊕ x₃ ⊕ x₄ = 1`). -/
def par4Encoding : CNF (Fin 4 ⊕ Fin 2) :=
  let x1 : Fin 4 ⊕ Fin 2 := Sum.inl 0
  let x2 : Fin 4 ⊕ Fin 2 := Sum.inl 1
  let x3 : Fin 4 ⊕ Fin 2 := Sum.inl 2
  let x4 : Fin 4 ⊕ Fin 2 := Sum.inl 3
  let y1 : Fin 4 ⊕ Fin 2 := Sum.inr 0
  let y2 : Fin 4 ⊕ Fin 2 := Sum.inr 1
  [ [(x1, true), (x2, true), (y1, false)],
    [(x1, true), (x2, false), (y1, true)],
    [(x1, false), (x2, true), (y1, true)],
    [(x1, false), (x2, false), (y1, false)],
    [(y1, true), (x3, true), (y2, false)],
    [(y1, true), (x3, false), (y2, true)],
    [(y1, false), (x3, true), (y2, true)],
    [(y1, false), (x3, false), (y2, false)],
    [(x4, true), (y2, true)],
    [(x4, false), (y2, false)] ]

/-- `par4Encoding` has `10` clauses. -/
theorem length_par4Encoding : par4Encoding.length = 10 := by
  simp [par4Encoding]

/-- Every clause of `par4Encoding` has width at most `3`. -/
theorem width_par4Encoding : ∀ c ∈ par4Encoding, c.length ≤ 3 := by
  simp [par4Encoding]

/-- `par4Encoding` is a valid CNF encoding of `PAR₄` with `2` non-deterministic variables. -/
theorem isCNFEncoding_par4Encoding : IsCNFEncoding (parity 4) par4Encoding := by
  intro x
  have h1 : ∀ y : BitString 2, par4Encoding.eval (Sum.elim x y) = true ↔
      (y 0 = (x 0 ^^ x 1) ∧ y 1 = (y 0 ^^ x 2) ∧ y 1 = !x 3) := by
    intro y
    simp only [par4Encoding, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Sum.elim_inl, Sum.elim_inr, Bool.and_true, Bool.or_false,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases y 0 <;> cases y 1 <;> decide
  have hpar : parity 4 x = (x 0 ^^ x 1 ^^ x 2 ^^ x 3) := by
    rw [parity, parityOn_eq_sum, Fin.sum_univ_four]
    simp [Bool.add_eq_xor]
  constructor
  · intro hx
    refine ⟨fun r ↦ if r = 0 then x 0 ^^ x 1 else (x 0 ^^ x 1) ^^ x 2, (h1 _).2 ⟨rfl, rfl, ?_⟩⟩
    rw [hpar] at hx
    cases h0 : x 0 <;> cases h1' : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> simp_all
  · rintro ⟨y, hy⟩
    obtain ⟨hy0, hy1, hy2⟩ := (h1 y).1 hy
    rw [hpar, ← hy0, ← hy1, hy2]
    cases x 3 <;> rfl

/-- The literal 10-clause CNF printed in Equation (6) of the paper (whose final two clauses are
`(¬x₄ ∨ y₂) ∧ (x₄ ∨ ¬y₂)`). -/
def par4EncodingLiteralEq6 : CNF (Fin 4 ⊕ Fin 2) :=
  let x1 : Fin 4 ⊕ Fin 2 := Sum.inl 0
  let x2 : Fin 4 ⊕ Fin 2 := Sum.inl 1
  let x3 : Fin 4 ⊕ Fin 2 := Sum.inl 2
  let x4 : Fin 4 ⊕ Fin 2 := Sum.inl 3
  let y1 : Fin 4 ⊕ Fin 2 := Sum.inr 0
  let y2 : Fin 4 ⊕ Fin 2 := Sum.inr 1
  [ [(x1, true), (x2, true), (y1, false)],
    [(x1, true), (x2, false), (y1, true)],
    [(x1, false), (x2, true), (y1, true)],
    [(x1, false), (x2, false), (y1, false)],
    [(y1, true), (x3, true), (y2, false)],
    [(y1, true), (x3, false), (y2, true)],
    [(y1, false), (x3, true), (y2, true)],
    [(y1, false), (x3, false), (y2, false)],
    [(x4, false), (y2, true)],
    [(x4, true), (y2, false)] ]

/-- The literal formula in Equation (6) encodes `¬PAR₄` rather than `PAR₄` (for example, it is
satisfied at `x = (0, 0, 0, 0)` with `y = (0, 0)`). -/
theorem not_isCNFEncoding_par4EncodingLiteralEq6 :
    ¬ IsCNFEncoding (parity 4) par4EncodingLiteralEq6 := by
  intro h
  have hzero : par4EncodingLiteralEq6.eval (Sum.elim (fun _ ↦ false) (fun _ ↦ false)) = true := by
    decide
  have hpar := (h (fun _ ↦ false)).2 ⟨fun _ ↦ false, hzero⟩
  have hfalse : parity 4 (fun _ ↦ false) = false := by decide
  exact Bool.false_ne_true (hfalse.symm.trans hpar)

end Papers.lipics_mfcs_2022_47

end
