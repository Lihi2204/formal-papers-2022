module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapani Hyttinen, Jouko Väänänen, "On highly
   equivalent non-isomorphic countable models of arithmetic and set theory", arXiv:2208.13052,
   https://arxiv.org/abs/2208.13052. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13052.Defs
public import PaperLib.ModelTheory.BackAndForth.PartialIsomorphism
import PaperLib.ModelTheory.BackAndForth.GraphExpanded
import PaperLib.ModelTheory.BackAndForth.RelationalBridge
import PaperLib.ModelTheory.Scott.QuantifierRank
import Mathlib.Tactic.FinCases
import TauCeti.ModelTheory.BackAndForth.Countable
import TauCeti.ModelTheory.BackAndForth.Presentation
import TauCeti.ModelTheory.Infinitary.CodedConnectives
import TauCeti.ModelTheory.Infinitary.Equiv
import TauCeti.ModelTheory.Infinitary.IndexCoding
import TauCeti.ModelTheory.Infinitary.QuantifierRank

/-!
# Karp Back-and-Forth Equivalence, Standard Arithmetic, and Barwise–Scott Rigidity

This module establishes the foundational `L_{∞ω}` and `L_{ω₁ω}` infrastructure for
`arXiv:2208.13052v1`, under standard Lean axioms:

1. **Karp Characterization (Proposition 1)**: exact-rank `L_{∞ω}` sentence equivalence
   `InfEquivWLe L α M N` (and limit-ordinal strict-rank equivalence `InfEquivWLt L α M N`)
   coincides with the existence of an `α`-back-and-forth sequence of finite partial isomorphisms
   (`FirstOrder.Language.IsFiniteBackAndForthSeq`), for arbitrary structures `M` and `N`.
2. **Standard Arithmetic Characteristic Sentence**: the `L_{ω₁ω}` sentence
   `natCharacteristicSentence` (`∀ x ⋁_n ∃ x₁ … xₙ ∀ y (y < x → y = x₁ ∨ … ∨ y = xₙ)`) has
   quantifier rank `ω + 1`, holds in `ℕ`, and characterizes `ℕ` up to isomorphism among models of
   `FirstOrder.Arithmetic.peanoTheory`.
3. **Barwise–Scott Stabilization & Rigidity**: internal `L_{ω₁ω}` stabilization at `α`
   propagates to every ordinal `β`, and for countable structures `M` and `N`,
   `InfEquivLt L ℕ (scottHeightGeneral L M + ω) M N` implies `Nonempty (M ≃[L] N)`.
4. **Strict-Rank vs Exact-Rank Discrepancy Witnesses**: explicit counterexamples separating
   strict-rank equivalence `InfEquivWLt` / `TupleInfEquivLt` from exact-rank back-and-forth
   sequences and stabilization at finite and limit+1 ordinals.

## Main declarations

- `Papers.arxiv_2208_13052.infEquivLe_iff_exists_isFiniteBackAndForthSeq`,
  `Papers.arxiv_2208_13052.infEquivLt_limit_iff_exists_isFiniteBackAndForthSeq`,
  `Papers.arxiv_2208_13052.infEquivLe_nat_iff_exists_isFiniteBackAndForthSeq`,
  `Papers.arxiv_2208_13052.infEquivLt_nat_limit_iff_exists_isFiniteBackAndForthSeq`
- `Papers.arxiv_2208_13052.natCharacteristicSentence`,
  `Papers.arxiv_2208_13052.qrank_natCharacteristicSentence`,
  `Papers.arxiv_2208_13052.nat_realize_natCharacteristicSentence`,
  `Papers.arxiv_2208_13052.nonempty_equiv_nat_of_realize_natCharacteristicSentence`,
  `Papers.arxiv_2208_13052.infEquivLe_omega_add_one_nat_iff_isomorphic`,
  `Papers.arxiv_2208_13052.infEquivLt_omega_add_two_nat_iff_isomorphic`
- `Papers.arxiv_2208_13052.SelfStabilizesInfLe.propagate`,
  `Papers.arxiv_2208_13052.nonempty_equiv_of_infEquivLt_scottHeightGeneral_add_omega`,
  `Papers.arxiv_2208_13052.lt_scottHeightGeneral_of_infEquivLt_add_omega`
- `Papers.arxiv_2208_13052.exists_infEquivLt_zero_not_exists_isFiniteBackAndForthSeq`,
  `Papers.arxiv_2208_13052.exists_infEquivLt_one_not_exists_isFiniteBackAndForthSeq`,
  `Papers.arxiv_2208_13052.infEquivLt_two_fin1_fin2_not_exists_isFiniteBackAndForthSeq`,
  `Papers.arxiv_2208_13052.tupleInfEquivLt_limit_add_one_iff`

## Source correspondence

- `main.tex` (`arXiv:2208.13052v1`), lines 75–92 (`\equiv^\alpha`,
  standard-model sentence of rank `ω + 1`, Proposition 1), and lines 202–213 (Scott
  height `SH(M)` and Barwise–Scott rigidity `M ≡_{SH(M)+ω} N → M ≅ N`).
-/

public section

namespace Papers.arxiv_2208_13052

open FirstOrder FirstOrder.Language FirstOrder.Arithmetic
open scoped Ordinal

section KarpCharacterization

universe u v o w w'

/-- **Karp Characterization (exact-rank `L_{∞ω}` form)**: arbitrary `L`-structures `M` and `N`
satisfy the same `L_{∞ω}` sentences of quantifier rank at most `α` if and only if there exists a
depth-`α` back-and-forth sequence of finite partial `L`-isomorphisms between `M` and `N`. -/
theorem infEquivLe_iff_exists_isFiniteBackAndForthSeq {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (α : Ordinal.{o}) :
    InfEquivWLe L α M N ↔
      ∃ P : Ordinal.{o} → Set (FinitePartialIso L M N), IsFiniteBackAndForthSeq α P :=
  ⟨fun h ↦ exists_isFiniteBackAndForthSeq_of_infEquiv_qrank_le
      (TauCeti.IndexCoding.sumInr M N) (h (M ⊕ N)),
    fun ⟨_, hP⟩ _ φ hφ ↦ hP.realize_sentenceInf_iff_of_qrank_le φ hφ⟩

/-- **Karp Characterization (limit-ordinal strict-rank `L_{∞ω}` form)**: at any limit ordinal `α`,
strict-rank `L_{∞ω}` equivalence `InfEquivWLt L α M N` is equivalent to the existence of a
depth-`α` back-and-forth sequence of finite partial `L`-isomorphisms. -/
theorem infEquivLt_limit_iff_exists_isFiniteBackAndForthSeq {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {α : Ordinal.{o}} (hα : Order.IsSuccLimit α) :
    InfEquivWLt L α M N ↔
      ∃ P : Ordinal.{o} → Set (FinitePartialIso L M N), IsFiniteBackAndForthSeq α P :=
  (infEquivWLt_limit_iff_infEquivWLe hα).trans (infEquivLe_iff_exists_isFiniteBackAndForthSeq α)

/-- **Karp Characterization (exact-rank countable `L_{ω₁ω}` specialization)**: when `N` is
countable, `InfEquivLe L ℕ α M N` coincides with existence of a depth-`α` finite back-and-forth
sequence. -/
theorem infEquivLe_nat_iff_exists_isFiniteBackAndForthSeq {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Countable N]
    (α : Ordinal.{0}) :
    InfEquivLe L ℕ α M N ↔
      ∃ P : Ordinal.{0} → Set (FinitePartialIso L M N), IsFiniteBackAndForthSeq α P := by
  let _ := Encodable.ofCountable N
  exact (infEquivLe_iff).trans
    (FirstOrder.Language.exists_isFiniteBackAndForthSeq_iff_infEquiv_qrank_le
      (TauCeti.IndexCoding.ofEncodable N) α).symm

/-- **Karp Characterization (limit-ordinal strict-rank countable `L_{ω₁ω}` specialization)**: at
any limit ordinal `α`, `InfEquivLt L ℕ α M N` for countable `N` coincides with existence of a
depth-`α` finite back-and-forth sequence. -/
theorem infEquivLt_nat_limit_iff_exists_isFiniteBackAndForthSeq {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Countable N]
    {α : Ordinal.{0}} (hα : Order.IsSuccLimit α) :
    InfEquivLt L ℕ α M N ↔
      ∃ P : Ordinal.{0} → Set (FinitePartialIso L M N), IsFiniteBackAndForthSeq α P :=
  (infEquivLt_limit_iff_infEquivLe hα).trans (infEquivLe_nat_iff_exists_isFiniteBackAndForthSeq α)

end KarpCharacterization

section StandardArithmeticSentence

universe w

private theorem qrank_arithLtFormula_toInf :
    (BoundedFormula.toInf (ι := ℕ) arithLtFormula).qrank = 0 := by
  rw [arithLtFormula_def, Term.lt]
  simp [Term.le, Relations.boundedFormula₂, Relations.boundedFormula]

private theorem realize_foldr_sup {L : Language} {ι α : Type*} {M : Type w} [L.Structure M]
    {m : ℕ} {v : α → M} {xs : Fin m → M} (l : List (L.BoundedFormulaInf ι α m)) :
    (l.foldr (· ⊔ ·) ⊥).Realize v xs ↔ ∃ φ ∈ l, φ.Realize v xs := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

private theorem qrank_foldr_sup_eq_zero {L : Language} {ι α : Type*} {m : ℕ}
    (l : List (L.BoundedFormulaInf ι α m)) (hl : ∀ φ ∈ l, φ.qrank = 0) :
    (l.foldr (· ⊔ ·) ⊥).qrank = 0 := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    simp only [List.foldr_cons, BoundedFormulaInf.qrank_sup]
    rw [hl φ List.mem_cons_self, ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ), max_self]

private theorem qrank_exsLast {L : Language} {ι α : Type*} :
    ∀ {n k : ℕ} (φ : L.BoundedFormulaInf ι α (n + k)),
      (BoundedFormulaInf.exsLast φ).qrank = φ.qrank + k
  | _, 0, φ => by simp
  | _, k + 1, φ => by
    rw [BoundedFormulaInf.exsLast_succ, qrank_exsLast φ.ex, BoundedFormulaInf.qrank_ex,
      Order.succ_eq_add_one, add_assoc, Nat.cast_succ, Nat.cast_add_one_comm]

private def yLtXFormula (n : ℕ) : Language.arithmetic.BoundedFormulaInf ℕ Empty ((1 + n) + 1) :=
  (BoundedFormula.toInf (ι := ℕ) arithLtFormula).mapBound
    ![Fin.last (1 + n), (Fin.castAdd n (0 : Fin 1)).castSucc]

private theorem qrank_yLtXFormula (n : ℕ) : (yLtXFormula n).qrank = 0 := by
  rw [yLtXFormula, BoundedFormulaInf.qrank_mapBound, qrank_arithLtFormula_toInf]

private theorem realize_yLtXFormula {M : Type w} [Preorder M] [Language.arithmetic.Structure M]
    [Language.arithmetic.OrderedStructure M] {n : ℕ} (x : M) (ys : Fin n → M) (y : M) :
    (yLtXFormula n).Realize Empty.elim (Fin.snoc (Fin.append ![x] ys) y) ↔ y < x := by
  rw [yLtXFormula, BoundedFormulaInf.realize_mapBound, BoundedFormula.realize_toInf,
    realize_arithLtFormula]
  have harg :
      (Fin.snoc (Fin.append ![x] ys) y ∘
        ![Fin.last (1 + n), (Fin.castAdd n (0 : Fin 1)).castSucc]) = ![y, x] := by
    ext i
    fin_cases i <;> simp [Fin.append_left]
  rw [harg]
  rfl

private def eqSomePredFormula (n : ℕ) :
    Language.arithmetic.BoundedFormulaInf ℕ Empty ((1 + n) + 1) :=
  List.foldr (· ⊔ ·) ⊥ (List.ofFn fun i : Fin n ↦
    BoundedFormulaInf.equal (&(Fin.last (1 + n))) (&((Fin.natAdd 1 i).castSucc)))

private theorem qrank_eqSomePredFormula (n : ℕ) : (eqSomePredFormula n).qrank = 0 := by
  refine qrank_foldr_sup_eq_zero _ fun φ hφ ↦ ?_
  rw [List.mem_ofFn] at hφ
  obtain ⟨i, rfl⟩ := hφ
  simp

private theorem realize_eqSomePredFormula {M : Type w} [Language.arithmetic.Structure M]
    {n : ℕ} (x : M) (ys : Fin n → M) (y : M) :
    (eqSomePredFormula n).Realize Empty.elim (Fin.snoc (Fin.append ![x] ys) y) ↔
      ∃ i : Fin n, y = ys i := by
  rw [eqSomePredFormula, realize_foldr_sup]
  simp only [List.mem_ofFn, exists_exists_eq_and, BoundedFormulaInf.realize_equal,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Fin.append_right]

private def exFinBoundsBody (n : ℕ) : Language.arithmetic.BoundedFormulaInf ℕ Empty (1 + n) :=
  ((yLtXFormula n).imp (eqSomePredFormula n)).all

private def exFinBounds (n : ℕ) : Language.arithmetic.BoundedFormulaInf ℕ Empty 1 :=
  BoundedFormulaInf.exsLast (n := 1) (k := n) (exFinBoundsBody n)

private theorem qrank_exFinBounds (n : ℕ) : (exFinBounds n).qrank = 1 + (n : Ordinal.{0}) := by
  rw [exFinBounds, qrank_exsLast, exFinBoundsBody, BoundedFormulaInf.qrank_all,
    BoundedFormulaInf.qrank_imp, qrank_yLtXFormula, qrank_eqSomePredFormula, max_self,
    Order.succ_eq_add_one, zero_add]

/-- The `L_{ω₁ω}` sentence characterizing `ℕ` up to isomorphism among models of Peano arithmetic:
`∀ x ⋁_n ∃ x₁ … xₙ ∀ y (y < x → y = x₁ ∨ … ∨ y = xₙ)`. -/
def natCharacteristicSentence : Language.arithmetic.SentenceInf ℕ :=
  (BoundedFormulaInf.iSup exFinBounds).all

/-- Semantic characterization of `natCharacteristicSentence` in any preordered
`Language.arithmetic.OrderedStructure`. -/
@[simp, grind =]
theorem realize_natCharacteristicSentence_iff {M : Type w} [Preorder M]
    [Language.arithmetic.Structure M] [Language.arithmetic.OrderedStructure M] :
    natCharacteristicSentence.Realize M ↔
      ∀ x : M, ∃ (n : ℕ) (ys : Fin n → M), ∀ y : M, y < x → ∃ i : Fin n, y = ys i := by
  rw [natCharacteristicSentence, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_all]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h x
    rw [BoundedFormulaInf.realize_iSup] at hx
    obtain ⟨n, hn⟩ := hx
    rw [exFinBounds, BoundedFormulaInf.realize_exsLast] at hn
    obtain ⟨ys, hys⟩ := hn
    refine ⟨n, ys, fun y hy ↦ ?_⟩
    rw [exFinBoundsBody, BoundedFormulaInf.realize_all] at hys
    have hysy := hys y
    rw [BoundedFormulaInf.realize_imp] at hysy
    have hx0 : (Fin.snoc (default : Fin 0 → M) x) = ![x] := by
      ext i; fin_cases i; rfl
    rw [hx0] at hysy
    exact (realize_eqSomePredFormula x ys y).mp (hysy ((realize_yLtXFormula x ys y).mpr hy))
  · obtain ⟨n, ys, hys⟩ := h x
    rw [BoundedFormulaInf.realize_iSup]
    refine ⟨n, ?_⟩
    rw [exFinBounds, BoundedFormulaInf.realize_exsLast, exFinBoundsBody]
    refine ⟨ys, ?_⟩
    rw [BoundedFormulaInf.realize_all]
    intro y
    rw [BoundedFormulaInf.realize_imp]
    have hx0 : (Fin.snoc (default : Fin 0 → M) x) = ![x] := by
      ext i; fin_cases i; rfl
    rw [hx0]
    intro hy
    exact (realize_eqSomePredFormula x ys y).mpr (hys y ((realize_yLtXFormula x ys y).mp hy))

/-- The quantifier rank of `natCharacteristicSentence` is `ω + 1`. -/
theorem qrank_natCharacteristicSentence : natCharacteristicSentence.qrank = ω + 1 := by
  rw [natCharacteristicSentence, BoundedFormulaInf.qrank_all, BoundedFormulaInf.qrank_iSup,
    Order.succ_eq_add_one]
  have hsup : (⨆ n : ℕ, (exFinBounds n).qrank) = ω := by
    simp_rw [qrank_exFinBounds]
    rw [← Ordinal.add_iSup, Ordinal.iSup_natCast, Ordinal.one_add_omega0]
  rw [hsup]

/-- The standard model `ℕ` satisfies `natCharacteristicSentence`. -/
theorem nat_realize_natCharacteristicSentence : natCharacteristicSentence.Realize ℕ := by
  rw [realize_natCharacteristicSentence_iff]
  intro x
  exact ⟨x, fun i ↦ i.val, fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

/-- Every model `M ⊨ peanoTheory` realizing `natCharacteristicSentence` is isomorphic to `ℕ`. -/
theorem nonempty_equiv_nat_of_realize_natCharacteristicSentence {M : Type w}
    [Language.arithmetic.Structure M] [M ⊨ FirstOrder.Arithmetic.peanoTheory]
    (hM : natCharacteristicSentence.Realize M) :
    Nonempty (ℕ ≃[Language.arithmetic] M) := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  rw [nonempty_equiv_nat_iff_surjective_standardEmbedding]
  intro a
  by_contra ha
  obtain ⟨n, ys, hys⟩ := realize_natCharacteristicSentence_iff.mp hM a
  have hmem : ∀ k : Fin (n + 1), ∃ i : Fin n, standardEmbedding M k.val = ys i :=
    fun k ↦ hys _ (standardEmbedding_lt_of_notMem_range ha k.val)
  choose f hf using hmem
  have hinj : Function.Injective f := by
    intro k₁ k₂ hfk
    have heq : standardEmbedding M k₁.val = standardEmbedding M k₂.val :=
      (hf k₁).trans (hfk ▸ (hf k₂).symm)
    exact Fin.ext ((standardEmbedding M).injective heq)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Among models of `peanoTheory`, `InfEquivLe Language.arithmetic ℕ (ω + 1) ℕ M` holds if and
only if `M` is isomorphic to `ℕ`. -/
theorem infEquivLe_omega_add_one_nat_iff_isomorphic {M : Type w}
    [Language.arithmetic.Structure M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] :
    InfEquivLe Language.arithmetic ℕ (ω + 1 : Ordinal.{0}) ℕ M ↔
      Nonempty (ℕ ≃[Language.arithmetic] M) := by
  constructor
  · intro h
    have hle : Ordinal.lift.{0} natCharacteristicSentence.qrank ≤
        Ordinal.lift.{0} (ω + 1 : Ordinal.{0}) := by
      simp [qrank_natCharacteristicSentence]
    have hreal : natCharacteristicSentence.Realize M :=
      (h natCharacteristicSentence hle).mp nat_realize_natCharacteristicSentence
    exact nonempty_equiv_nat_of_realize_natCharacteristicSentence hreal
  · rintro ⟨e⟩ φ _
    exact StrongHomClass.realize_sentenceInf e φ

/-- Among models of `peanoTheory`, `InfEquivLt Language.arithmetic ℕ (ω + 2) ℕ M` holds if and
only if `M` is isomorphic to `ℕ`. -/
theorem infEquivLt_omega_add_two_nat_iff_isomorphic {M : Type w}
    [Language.arithmetic.Structure M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] :
    InfEquivLt Language.arithmetic ℕ (ω + 2 : Ordinal.{0}) ℕ M ↔
      Nonempty (ℕ ≃[Language.arithmetic] M) := by
  constructor
  · intro h
    have hlt : Ordinal.lift.{0} natCharacteristicSentence.qrank <
        Ordinal.lift.{0} (ω + 2 : Ordinal.{0}) := by
      rw [qrank_natCharacteristicSentence, Ordinal.lift_uzero, Ordinal.lift_uzero]
      have h12 : (1 : Ordinal.{0}) < 2 := by
        rw [← one_add_one_eq_two]
        exact lt_add_one 1
      exact add_lt_add_right h12 ω
    have hreal : natCharacteristicSentence.Realize M :=
      (h natCharacteristicSentence hlt).mp nat_realize_natCharacteristicSentence
    exact nonempty_equiv_nat_of_realize_natCharacteristicSentence hreal
  · rintro ⟨e⟩ φ _
    exact StrongHomClass.realize_sentenceInf e φ

end StandardArithmeticSentence

section BarwiseScottRigidity

universe u v w w'

private theorem sep_of_not_tupleInfEquivLe {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {α : Ordinal.{0}} {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} (h : ¬ TupleInfEquivLe L ℕ α a b) :
    ∃ χ : L.BoundedFormulaInf ℕ Empty n,
      χ.qrank ≤ α ∧ χ.Realize Empty.elim a ∧ ¬ χ.Realize Empty.elim b := by
  classical
  rw [tupleInfEquivLe_iff] at h
  push Not at h
  obtain ⟨φ, hrank, hφ⟩ := h
  rw [Ordinal.lift_uzero, Ordinal.lift_uzero] at hrank
  rcases hφ with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨φ, hrank, ha, hb⟩
  · exact ⟨φ.not, by simpa only [BoundedFormulaInf.qrank_not] using hrank,
      by simpa using ha, by simpa using hb⟩

private theorem exists_snoc_tupleInfEquivLe_forth {L : Language.{u, v}} {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] [Countable N] {α : Ordinal.{0}} {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} (hab : TupleInfEquivLe L ℕ (α + 1) a b) (x : M) :
    ∃ y : N, TupleInfEquivLe L ℕ α (Fin.snoc a x) (Fin.snoc b y) := by
  classical
  let _ := Encodable.ofCountable N
  by_contra hne
  choose ψ hrank hψa hψb using fun y : N ↦
    sep_of_not_tupleInfEquivLe (L := L) (M := M) (N := N) (α := α)
      (a := Fin.snoc a x) (b := Fin.snoc b y) fun h ↦ hne ⟨y, h⟩
  let cN := TauCeti.IndexCoding.ofEncodable N
  let Φ : L.BoundedFormulaInf ℕ Empty n := (BoundedFormulaInf.iInfAlong cN ψ).ex
  have hΦrank : Φ.qrank ≤ α + 1 := by
    dsimp only [Φ]
    rw [BoundedFormulaInf.qrank_ex, BoundedFormulaInf.qrank_iInfAlong, Order.succ_eq_add_one]
    exact add_le_add_left (Ordinal.iSup_le hrank) 1
  have hΘ := hab Φ (by rw [Ordinal.lift_uzero, Ordinal.lift_uzero]; exact hΦrank)
  simp only [Φ, BoundedFormulaInf.realize_ex, BoundedFormulaInf.realize_iInfAlong] at hΘ
  obtain ⟨y, hy⟩ := hΘ.mp ⟨x, hψa⟩
  exact hψb y (hy y)

private noncomputable def isolatingFormula (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [Countable M] (σ : Ordinal.{0}) {n : ℕ} (a₀ : Fin n → M) :
    L.BoundedFormulaInf ℕ Empty n :=
  let _ := Encodable.ofCountable (Fin n → M)
  let _ := Classical.propDecidable
  let branch (b : Fin n → M) : L.BoundedFormulaInf ℕ Empty n :=
    if h : TupleInfEquivLe L ℕ σ a₀ b then ⊤
    else (sep_of_not_tupleInfEquivLe h).choose
  BoundedFormulaInf.iInfAlong (TauCeti.IndexCoding.ofEncodable (Fin n → M)) branch

private theorem qrank_isolatingFormula_le {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Countable M] (σ : Ordinal.{0}) {n : ℕ} (a₀ : Fin n → M) :
    (isolatingFormula L M σ a₀).qrank ≤ σ := by
  let _ := Encodable.ofCountable (Fin n → M)
  let _ := Classical.propDecidable
  rw [isolatingFormula, BoundedFormulaInf.qrank_iInfAlong]
  refine Ordinal.iSup_le fun b ↦ ?_
  split_ifs with h
  · simp
  · exact (sep_of_not_tupleInfEquivLe h).choose_spec.1

private theorem realize_isolatingFormula_self {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Countable M] (σ : Ordinal.{0}) {n : ℕ} (a₀ : Fin n → M) :
    (isolatingFormula L M σ a₀).Realize Empty.elim a₀ := by
  let _ := Encodable.ofCountable (Fin n → M)
  let _ := Classical.propDecidable
  rw [isolatingFormula, BoundedFormulaInf.realize_iInfAlong]
  intro b
  split_ifs with h
  · simp
  · exact (sep_of_not_tupleInfEquivLe h).choose_spec.2.1

private theorem tupleInfEquivLe_of_realize_isolatingFormula {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable M] {σ : Ordinal.{0}} {n : ℕ} {a₀ a' : Fin n → M}
    (ha' : (isolatingFormula L M σ a₀).Realize Empty.elim a') :
    TupleInfEquivLe L ℕ σ a₀ a' := by
  let _ := Encodable.ofCountable (Fin n → M)
  let _ := Classical.propDecidable
  rw [isolatingFormula, BoundedFormulaInf.realize_iInfAlong] at ha'
  have hb := ha' a'
  split_ifs at hb with h
  · exact h
  · exact False.elim ((sep_of_not_tupleInfEquivLe h).choose_spec.2.2 hb)

private theorem tupleInfEquivLe_succ_of_le {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Countable M] {α γ : Ordinal.{0}}
    (ih : ∀ {n : ℕ} (a b : Fin n → M),
      TupleInfEquivLe L ℕ α a b → TupleInfEquivLe L ℕ γ a b) :
    ∀ {n : ℕ} (φ : L.BoundedFormulaInf ℕ Empty n) (a b : Fin n → M),
      TupleInfEquivLe L ℕ α a b → TupleInfEquivLe L ℕ (α + 1) a b →
      φ.qrank ≤ γ + 1 → (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) := by
  intro n φ
  induction φ with
  | falsum => intro _ _ _ _ _; simp
  | equal t₁ t₂ =>
    intro a b hab _ _
    exact hab (.equal t₁ t₂) (by simp)
  | rel R ts =>
    intro a b hab _ _
    exact hab (.rel R ts) (by simp)
  | imp φ ψ ihφ ihψ =>
    intro a b hab hab_succ hφ
    rw [BoundedFormulaInf.qrank_imp] at hφ
    simp only [BoundedFormulaInf.realize_imp,
      ihφ a b hab hab_succ (le_trans (le_max_left _ _) hφ),
      ihψ a b hab hab_succ (le_trans (le_max_right _ _) hφ)]
  | all ψ _ =>
    intro a b _ hab_succ hφ
    rw [BoundedFormulaInf.qrank_all] at hφ
    have hψ : ψ.qrank ≤ γ := Order.succ_le_succ_iff.mp (by simpa [Order.succ_eq_add_one] using hφ)
    simp only [BoundedFormulaInf.realize_all]
    constructor
    · intro h y
      obtain ⟨x, hx⟩ := exists_snoc_tupleInfEquivLe_forth hab_succ.symm y
      have hγ := ih (Fin.snoc b y) (Fin.snoc a x) hx
      exact (hγ ψ (by rw [Ordinal.lift_uzero, Ordinal.lift_uzero]; exact hψ)).mpr (h x)
    · intro h x
      obtain ⟨y, hy⟩ := exists_snoc_tupleInfEquivLe_forth hab_succ x
      have hγ := ih (Fin.snoc a x) (Fin.snoc b y) hy
      exact (hγ ψ (by rw [Ordinal.lift_uzero, Ordinal.lift_uzero]; exact hψ)).mpr (h y)
  | iSup φs ihs =>
    intro a b hab hab_succ hφ
    rw [BoundedFormulaInf.qrank_iSup] at hφ
    simp only [BoundedFormulaInf.realize_iSup]
    exact exists_congr fun i ↦ ihs i a b hab hab_succ ((Ordinal.le_iSup _ i).trans hφ)
  | iInf φs ihs =>
    intro a b hab hab_succ hφ
    rw [BoundedFormulaInf.qrank_iInf] at hφ
    simp only [BoundedFormulaInf.realize_iInf]
    exact forall_congr' fun i ↦ ihs i a b hab hab_succ ((Ordinal.le_iSup _ i).trans hφ)

/-- **Stabilization Propagation**: if a countable structure `M` stabilizes internally at `α` with
respect to `L_{ω₁ω}` formulas of quantifier rank `≤ α`, then `TupleInfEquivLe L ℕ α a b` implies
`TupleInfEquivLe L ℕ β a b` for every ordinal `β : Ordinal.{0}`. -/
theorem SelfStabilizesInfLe.propagate {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Countable M] {α : Ordinal.{0}} (hstab : SelfStabilizesInfLe L M α) :
    ∀ β : Ordinal.{0}, ∀ {n : ℕ} (a b : Fin n → M),
      TupleInfEquivLe L ℕ α a b → TupleInfEquivLe L ℕ β a b := by
  intro β
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro n a b hab
    exact hab.mono zero_le
  | limit β hlim ih =>
    intro n a b hab
    refine (tupleInfEquivLt_limit_iff_tupleInfEquivLe hlim).mp ?_
    rw [tupleInfEquivLt_iff]
    intro φ hφ
    rw [Ordinal.lift_uzero, Ordinal.lift_uzero] at hφ
    exact ih φ.qrank hφ a b hab φ (by simp)
  | add_one γ ih =>
    intro n a b hab
    by_cases hle : γ + 1 ≤ α
    · exact hab.mono hle
    · have hab_succ : TupleInfEquivLe L ℕ (α + 1) a b := hstab n a b hab
      rw [tupleInfEquivLe_iff]
      intro φ hφ
      rw [Ordinal.lift_uzero, Ordinal.lift_uzero] at hφ
      exact tupleInfEquivLe_succ_of_le (fun a b h ↦ ih a b h) φ a b hab hab_succ hφ

private theorem realize_of_infEquivLt_scottHeightGeneral_add_omega {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Countable M]
    (h : InfEquivLt L ℕ (scottHeightGeneral L M + ω) M N) {n : ℕ}
    {a₀ : Fin n → M} {b₀ : Fin n → N}
    (hb : (isolatingFormula L M (scottHeightGeneral L M) a₀).Realize Empty.elim b₀) :
    TupleInfEquivLe L ℕ (scottHeightGeneral L M) a₀ b₀ := by
  let σ := scottHeightGeneral L M
  rw [tupleInfEquivLe_iff]
  intro φ hφ
  rw [Ordinal.lift_uzero, Ordinal.lift_uzero] at hφ
  have hlt : σ + (n : Ordinal.{0}) < σ + ω :=
    add_lt_add_right (Ordinal.natCast_lt_omega0 n) σ
  constructor
  · intro ha₀
    let Θ : L.SentenceInf ℕ := ((isolatingFormula L M σ a₀).imp φ).alls
    have hΘrank : Θ.qrank < σ + ω := by
      dsimp only [Θ]
      rw [BoundedFormulaInf.qrank_alls, BoundedFormulaInf.qrank_imp]
      exact (add_le_add_left (max_le (qrank_isolatingFormula_le σ a₀) hφ) n).trans_lt hlt
    have hM : Θ.Realize M := by
      rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_alls]
      intro a' ha'
      exact ((tupleInfEquivLe_of_realize_isolatingFormula ha') φ
        (by rw [Ordinal.lift_uzero, Ordinal.lift_uzero]; exact hφ)).mp ha₀
    have hN := (h Θ (by rw [Ordinal.lift_uzero, Ordinal.lift_uzero]; exact hΘrank)).mp hM
    rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_alls] at hN
    exact hN b₀ hb
  · intro hb₀
    by_contra ha₀
    let Θ : L.SentenceInf ℕ := ((isolatingFormula L M σ a₀).imp φ.not).alls
    have hΘrank : Θ.qrank < σ + ω := by
      dsimp only [Θ]
      rw [BoundedFormulaInf.qrank_alls, BoundedFormulaInf.qrank_imp, BoundedFormulaInf.qrank_not]
      exact (add_le_add_left (max_le (qrank_isolatingFormula_le σ a₀) hφ) n).trans_lt hlt
    have hM : Θ.Realize M := by
      rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_alls]
      intro a' ha'
      exact ((tupleInfEquivLe_of_realize_isolatingFormula ha') φ.not
        (by
          rw [Ordinal.lift_uzero, Ordinal.lift_uzero, BoundedFormulaInf.qrank_not]
          exact hφ)).mp ha₀
    have hN := (h Θ (by rw [Ordinal.lift_uzero, Ordinal.lift_uzero]; exact hΘrank)).mp hM
    rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_alls] at hN
    exact hN b₀ hb hb₀

/-- **Barwise–Scott Rigidity**: two countable `L`-structures `M` and `N` that satisfy the same
`L_{ω₁ω}` sentences of quantifier rank strictly below `scottHeightGeneral L M + ω` are
isomorphic. -/
theorem nonempty_equiv_of_infEquivLt_scottHeightGeneral_add_omega {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Countable M] [Countable N] (h : InfEquivLt L ℕ (scottHeightGeneral L M + ω) M N) :
    Nonempty (M ≃[L] N) := by
  let _ := Encodable.ofCountable M
  let σ := scottHeightGeneral L M
  have hstab := selfStabilizesInfLe_scottHeightGeneral L M
  let S : Set (Σ n, (Fin n → L.GraphExpanded M) × (Fin n → L.GraphExpanded N)) :=
    {p | ∃ a₀ : Fin p.1 → M, p.2.1 = L.toGraphExpanded ∘ a₀ ∧
      (isolatingFormula L M σ a₀).Realize Empty.elim (L.ofGraphExpanded ∘ p.2.2)}
  have hS : TauCeti.IsTupleBFSystem (L := L.graphLanguage) S :=
    { empty_mem := by
        refine ⟨Fin.elim0, Subsingleton.elim _ _, ?_⟩
        let Θ : L.SentenceInf ℕ := isolatingFormula L M σ (Fin.elim0 : Fin 0 → M)
        have hΘrank : Θ.qrank < σ + ω :=
          (qrank_isolatingFormula_le σ Fin.elim0).trans_lt
            (lt_add_of_pos_right σ Ordinal.omega0_pos)
        have hM : Θ.Realize M := by
          rw [SentenceInf.realize_def, FormulaInf.realize_def]
          simpa only [Subsingleton.elim (default : Fin 0 → M) Fin.elim0] using
            realize_isolatingFormula_self (L := L) (M := M) σ Fin.elim0
        have hN := (h Θ (by rw [Ordinal.lift_uzero, Ordinal.lift_uzero]; exact hΘrank)).mp hM
        rw [SentenceInf.realize_def, FormulaInf.realize_def] at hN
        have h0 : L.ofGraphExpanded ∘ (Fin.elim0 : Fin 0 → L.GraphExpanded N) = default :=
          Subsingleton.elim _ _
        change (isolatingFormula L M σ Fin.elim0).Realize Empty.elim
          (L.ofGraphExpanded ∘ (Fin.elim0 : Fin 0 → L.GraphExpanded N))
        rw [h0]
        exact hN
      sameAtomicType := by
        rintro n a b ⟨a₀, ha, hb⟩
        dsimp only at ha hb
        have hbn : L.toGraphExpanded ∘ (L.ofGraphExpanded ∘ b) = b := rfl
        rw [ha, ← hbn, sameAtomicType_graphExpanded_iff]
        have heqv := realize_of_infEquivLt_scottHeightGeneral_add_omega h hb
        refine ⟨fun i j ↦ ?_, fun {k} f g r ↦ ?_, fun {l} R g ↦ ?_⟩
        · have h0 := heqv (BoundedFormulaInf.equal (&i) (&j)) (by simp)
          simpa only [BoundedFormulaInf.realize_equal, Function.comp_apply, Term.realize_var,
            Sum.elim_inr] using h0
        · have h0 := heqv (BoundedFormulaInf.equal
            (Term.func f fun i ↦ &(g i)) (&r)) (by simp)
          simpa only [BoundedFormulaInf.realize_equal, Term.realize_func, Function.comp_def,
            Term.realize_var, Sum.elim_inr] using h0
        · have h0 := heqv (BoundedFormulaInf.rel R fun i ↦ &(g i)) (by simp)
          simpa only [BoundedFormulaInf.realize_rel, Function.comp_def, Term.realize_var,
            Sum.elim_inr] using h0
      forth := by
        rintro n a b ⟨a₀, ha, hb⟩ x_gr
        dsimp only at ha hb
        let x : M := L.ofGraphExpanded x_gr
        let Φ : L.BoundedFormulaInf ℕ Empty n :=
          (isolatingFormula L M σ (Fin.snoc a₀ x)).ex
        let Θ : L.SentenceInf ℕ := ((isolatingFormula L M σ a₀).imp Φ).alls
        have hΘrank : Θ.qrank < σ + ω := by
          dsimp only [Θ, Φ]
          rw [BoundedFormulaInf.qrank_alls, BoundedFormulaInf.qrank_imp,
            BoundedFormulaInf.qrank_ex, Order.succ_eq_add_one]
          have hle : max (isolatingFormula L M σ a₀).qrank
              ((isolatingFormula L M σ (Fin.snoc a₀ x)).qrank + 1) ≤ σ + 1 :=
            max_le ((qrank_isolatingFormula_le σ a₀).trans le_self_add)
              (add_le_add_left (qrank_isolatingFormula_le σ _) 1)
          have h1n : (1 : Ordinal.{0}) + n < ω := by
            exact_mod_cast Ordinal.natCast_lt_omega0 (1 + n)
          calc max (isolatingFormula L M σ a₀).qrank
                ((isolatingFormula L M σ (Fin.snoc a₀ x)).qrank + 1) + n
              ≤ (σ + 1) + n := add_le_add_left hle n
            _ = σ + (1 + (n : Ordinal.{0})) := by rw [add_assoc]
            _ < σ + ω := add_lt_add_right h1n σ
        have hM : Θ.Realize M := by
          rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_alls]
          intro a' ha'
          have ha'1 : TupleInfEquivLe L ℕ (σ + 1) a₀ a' :=
            hstab n a₀ a' (tupleInfEquivLe_of_realize_isolatingFormula ha')
          have hΦrank : Φ.qrank ≤ σ + 1 := by
            dsimp only [Φ]
            rw [BoundedFormulaInf.qrank_ex, Order.succ_eq_add_one]
            exact add_le_add_left (qrank_isolatingFormula_le σ _) 1
          have hΦ0 : Φ.Realize Empty.elim a₀ := by
            dsimp only [Φ]
            rw [BoundedFormulaInf.realize_ex]
            exact ⟨x, realize_isolatingFormula_self σ (Fin.snoc a₀ x)⟩
          exact (ha'1 Φ (by rw [Ordinal.lift_uzero, Ordinal.lift_uzero]; exact hΦrank)).mp hΦ0
        have hN := (h Θ (by rw [Ordinal.lift_uzero, Ordinal.lift_uzero]; exact hΘrank)).mp hM
        rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_alls] at hN
        have hNb := hN (L.ofGraphExpanded ∘ b) hb
        dsimp only [Φ] at hNb
        rw [BoundedFormulaInf.realize_ex] at hNb
        obtain ⟨y, hy⟩ := hNb
        refine ⟨L.toGraphExpanded y, Fin.snoc a₀ x, ?_, ?_⟩
        · change Fin.snoc a x_gr = L.toGraphExpanded ∘ Fin.snoc a₀ x
          rw [ha]
          ext i
          induction i using Fin.lastCases <;> simp [x]
        · have hsnoc : L.ofGraphExpanded ∘ Fin.snoc b (L.toGraphExpanded y) =
              Fin.snoc (L.ofGraphExpanded ∘ b) y := by
            ext i
            induction i using Fin.lastCases <;> simp
          change (isolatingFormula L M σ (Fin.snoc a₀ x)).Realize Empty.elim
            (L.ofGraphExpanded ∘ Fin.snoc b (L.toGraphExpanded y))
          rw [hsnoc]
          exact hy
      back := by
        rintro n a b ⟨a₀, ha, hb⟩ y_gr
        dsimp only at ha hb
        let y : N := L.ofGraphExpanded y_gr
        let Φ : L.BoundedFormulaInf ℕ Empty (n + 1) :=
          BoundedFormulaInf.iSupAlong (TauCeti.IndexCoding.ofEncodable M)
            fun x ↦ isolatingFormula L M σ (Fin.snoc a₀ x)
        let Θ : L.SentenceInf ℕ := ((isolatingFormula L M σ a₀).imp Φ.all).alls
        have hΦrank : Φ.qrank ≤ σ := by
          dsimp only [Φ]
          rw [BoundedFormulaInf.qrank_iSupAlong]
          exact Ordinal.iSup_le fun x ↦ qrank_isolatingFormula_le σ (Fin.snoc a₀ x)
        have hΘrank : Θ.qrank < σ + ω := by
          dsimp only [Θ]
          rw [BoundedFormulaInf.qrank_alls, BoundedFormulaInf.qrank_imp,
            BoundedFormulaInf.qrank_all, Order.succ_eq_add_one]
          have hle : max (isolatingFormula L M σ a₀).qrank (Φ.qrank + 1) ≤ σ + 1 :=
            max_le ((qrank_isolatingFormula_le σ a₀).trans le_self_add)
              (add_le_add_left hΦrank 1)
          have h1n : (1 : Ordinal.{0}) + n < ω := by
            exact_mod_cast Ordinal.natCast_lt_omega0 (1 + n)
          calc max (isolatingFormula L M σ a₀).qrank (Φ.qrank + 1) + n
              ≤ (σ + 1) + n := add_le_add_left hle n
            _ = σ + (1 + (n : Ordinal.{0})) := by rw [add_assoc]
            _ < σ + ω := add_lt_add_right h1n σ
        have hM : Θ.Realize M := by
          rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_alls]
          intro a' ha'
          have ha'1 : TupleInfEquivLe L ℕ (σ + 1) a₀ a' :=
            hstab n a₀ a' (tupleInfEquivLe_of_realize_isolatingFormula ha')
          have hΦall_rank : Φ.all.qrank ≤ σ + 1 := by
            rw [BoundedFormulaInf.qrank_all, Order.succ_eq_add_one]
            exact add_le_add_left hΦrank 1
          have hΦ0 : Φ.all.Realize Empty.elim a₀ := by
            rw [BoundedFormulaInf.realize_all]
            intro x'
            dsimp only [Φ]
            rw [BoundedFormulaInf.realize_iSupAlong]
            exact ⟨x', realize_isolatingFormula_self σ (Fin.snoc a₀ x')⟩
          exact (ha'1 Φ.all
            (by rw [Ordinal.lift_uzero, Ordinal.lift_uzero]; exact hΦall_rank)).mp hΦ0
        have hN := (h Θ (by rw [Ordinal.lift_uzero, Ordinal.lift_uzero]; exact hΘrank)).mp hM
        rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_alls] at hN
        have hNy := (hN (L.ofGraphExpanded ∘ b) hb) y
        dsimp only [Φ] at hNy
        rw [BoundedFormulaInf.realize_iSupAlong] at hNy
        obtain ⟨x, hx⟩ := hNy
        refine ⟨L.toGraphExpanded x, Fin.snoc a₀ x, ?_, ?_⟩
        · change Fin.snoc a (L.toGraphExpanded x) = L.toGraphExpanded ∘ Fin.snoc a₀ x
          rw [ha]
          ext i
          induction i using Fin.lastCases <;> simp
        · have hsnoc : L.ofGraphExpanded ∘ Fin.snoc b y_gr =
              Fin.snoc (L.ofGraphExpanded ∘ b) y := by
            ext i
            induction i using Fin.lastCases <;> simp [y]
          change (isolatingFormula L M σ (Fin.snoc a₀ x)).Realize Empty.elim
            (L.ofGraphExpanded ∘ Fin.snoc b y_gr)
          rw [hsnoc]
          exact hx }
  exact TauCeti.countable_potentialIso_iff_iso.mp
    (FirstOrder.Language.potentialIso_iff_graphExpanded.mpr hS.potentialIso)

/-- If countable structures `M` and `N` are not isomorphic yet `InfEquivLt L ℕ (α + ω) M N`,
then `α < scottHeightGeneral L M`. -/
theorem lt_scottHeightGeneral_of_infEquivLt_add_omega {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Countable M] [Countable N] (hne : IsEmpty (M ≃[L] N)) {α : Ordinal.{0}}
    (h : InfEquivLt L ℕ (α + ω) M N) :
    α < scottHeightGeneral L M := by
  by_contra hle
  have hω : scottHeightGeneral L M + ω ≤ α + ω := add_le_add_left (not_lt.mp hle) ω
  rcases nonempty_equiv_of_infEquivLt_scottHeightGeneral_add_omega (h.mono hω) with ⟨e⟩
  exact hne.false e

end BarwiseScottRigidity

section DiscrepancyCounterexamples

universe u v uκ o w w'

/-- **Exact-rank vs strict-rank separation at `0`**: in a relational language with one `0`-ary
relation symbol, two `Unit` structures interpreting that symbol as `True` and `False` satisfy
`InfEquivWLt L 0` vacuously, yet admit no depth-`0` back-and-forth sequence. -/
theorem exists_infEquivLt_zero_not_exists_isFiniteBackAndForthSeq :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (s₁ s₂ : L.Structure Unit),
      @InfEquivWLt L (0 : Ordinal.{0}) Unit Unit s₁ s₂ ∧
        ¬ ∃ P : Ordinal.{0} → Set (@FinitePartialIso L Unit Unit s₁ s₂),
          @IsFiniteBackAndForthSeq L Unit Unit s₁ s₂ 0 P := by
  let L : Language.{0, 0} :=
    { Functions := fun _ ↦ Empty
      Relations := fun
        | 0 => Unit
        | _ + 1 => Empty }
  let s₁ : L.Structure Unit :=
    { funMap := fun f _ ↦ f.elim
      RelMap := fun _ _ ↦ True }
  let s₂ : L.Structure Unit :=
    { funMap := fun f _ ↦ f.elim
      RelMap := fun _ _ ↦ False }
  have hrel : L.IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)
  refine ⟨L, hrel, s₁, s₂, ?_, ?_⟩
  · intro _ φ hφ
    rw [Ordinal.lift_uzero, Ordinal.lift_uzero] at hφ
    exact False.elim (not_lt_of_ge zero_le hφ)
  · rintro ⟨P, hP⟩
    rcases hP with ⟨⟨f, _⟩, _, _, _⟩
    have hmap := @FinitePartialIso.map_rel L Unit Unit s₁ s₂ f 0 0
      (() : L.Relations 0) Fin.elim0 Fin.elim0
    exact hmap.mp trivial

/-- **Exact-rank vs strict-rank separation at `1`**: in a relational language with one unary
relation symbol, two nonempty structures on `Unit` (interpreting the relation as `True` vs
`False`) satisfy `InfEquivWLt L 1 Unit Unit` yet admit no depth-`1` back-and-forth sequence. -/
theorem exists_infEquivLt_one_not_exists_isFiniteBackAndForthSeq :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational)
      (s₁ s₂ : L.Structure Unit),
      @InfEquivWLt L (1 : Ordinal.{0}) Unit Unit s₁ s₂ ∧
        ¬ ∃ P : Ordinal.{0} → Set (@FinitePartialIso L Unit Unit s₁ s₂),
          @IsFiniteBackAndForthSeq L Unit Unit s₁ s₂ 1 P := by
  let L : Language.{0, 0} :=
    { Functions := fun _ ↦ Empty
      Relations := fun
        | 1 => Unit
        | _ => Empty }
  let s₁ : L.Structure Unit :=
    { funMap := fun f _ ↦ f.elim
      RelMap := fun _ _ ↦ True }
  let s₂ : L.Structure Unit :=
    { funMap := fun f _ ↦ f.elim
      RelMap := fun _ _ ↦ False }
  have hrel : L.IsRelational := fun _ ↦ inferInstanceAs (IsEmpty Empty)
  have hrel0 : IsEmpty (L.Relations 0) := inferInstanceAs (IsEmpty Empty)
  refine ⟨L, hrel, s₁, s₂, ?_, ?_⟩
  · let P0 : Ordinal.{0} → Set (@FinitePartialIso L Unit Unit s₁ s₂) :=
      fun _ ↦ {@FinitePartialIso.empty L Unit Unit s₁ s₂ hrel hrel0}
    have hP0 : @IsFiniteBackAndForthSeq L Unit Unit s₁ s₂ 0 P0 :=
      @IsFiniteBackAndForthSeq.mk L Unit Unit s₁ s₂ 0 P0
        ⟨@FinitePartialIso.empty L Unit Unit s₁ s₂ hrel hrel0, rfl⟩
        (fun _ _ _ _ _ hf ↦ hf)
        (fun _ h ↦ False.elim (not_lt_of_ge zero_le h))
        (fun _ h ↦ False.elim (not_lt_of_ge zero_le h))
    intro κ φ hφ
    rw [Ordinal.lift_uzero, Ordinal.lift_uzero, ← zero_add (1 : Ordinal.{0}),
      Order.lt_add_one_iff] at hφ
    exact @IsFiniteBackAndForthSeq.realize_sentenceInf_iff_of_qrank_le L Unit Unit s₁ s₂ 0 P0
      hP0 κ φ (by rw [Ordinal.lift_uzero, Ordinal.lift_uzero]; exact hφ)
  · rintro ⟨P, hP⟩
    rcases hP with ⟨⟨f, hf⟩, _, hforth, _⟩
    obtain ⟨g, _, _, hdom⟩ := hforth zero_lt_one f (by rwa [zero_add]) ()
    have hmap := @FinitePartialIso.map_rel L Unit Unit s₁ s₂ g 1 1
      (() : L.Relations 1) ![⟨(), hdom⟩] ![Term.var 0]
    exact hmap.mp trivial

/-- **Exact-rank vs strict-rank separation at `2`**: in `Language.empty`, `Fin 1` and `Fin 2`
satisfy `InfEquivWLt Language.empty 2 (Fin 1) (Fin 2)` yet admit no depth-`2` back-and-forth
sequence. -/
theorem infEquivLt_two_fin1_fin2_not_exists_isFiniteBackAndForthSeq :
    @InfEquivWLt Language.empty (2 : Ordinal.{0}) (Fin 1) (Fin 2)
        Language.emptyStructure Language.emptyStructure ∧
      ¬ ∃ P : Ordinal.{0} → Set (@FinitePartialIso Language.empty (Fin 1) (Fin 2)
          Language.emptyStructure Language.emptyStructure),
        @IsFiniteBackAndForthSeq Language.empty (Fin 1) (Fin 2)
          Language.emptyStructure Language.emptyStructure 2 P := by
  let _ := (Language.emptyStructure : Language.empty.Structure (Fin 1))
  let _ := (Language.emptyStructure : Language.empty.Structure (Fin 2))
  refine ⟨?_, not_exists_isFiniteBackAndForthSeq_two_fin1_fin2⟩
  obtain ⟨P, hP⟩ := exists_isFiniteBackAndForthSeq_one_fin1_fin2
  intro _ φ hφ
  rw [Ordinal.lift_uzero, Ordinal.lift_uzero, ← one_add_one_eq_two,
    Order.lt_add_one_iff] at hφ
  exact hP.realize_sentenceInf_iff_of_qrank_le φ
    (by rw [Ordinal.lift_uzero, Ordinal.lift_uzero]; exact hφ)

/-- **Limit+1 collapse of strict-rank equivalence**: at any limit ordinal `α`, strict-rank tuple
equivalence at `α + 1` is equivalent to strict-rank tuple equivalence at `α`, showing why
Barwise–Scott stabilization cannot be formulated using strict rank `< α`. -/
theorem tupleInfEquivLt_limit_add_one_iff {L : Language.{u, v}} {κ : Type uκ}
    {α : Ordinal.{o}} (hα : Order.IsSuccLimit α) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    TupleInfEquivLt L κ (α + 1) a b ↔ TupleInfEquivLt L κ α a b := by
  have hle : TupleInfEquivLt L κ (α + 1) a b ↔ TupleInfEquivLe L κ α a b := by
    simp only [tupleInfEquivLt_iff, tupleInfEquivLe_iff, Ordinal.lift_add_one,
      Order.lt_add_one_iff]
  exact hle.trans (tupleInfEquivLt_limit_iff_tupleInfEquivLe hα).symm

end DiscrepancyCounterexamples

end Papers.arxiv_2208_13052
