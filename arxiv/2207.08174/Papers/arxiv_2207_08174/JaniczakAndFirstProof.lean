module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Pakhomov, Juvenal Murwanashyaka,
   Albert Visser, "There are no minimal essentially undecidable Theories", arXiv:2207.08174,
   https://arxiv.org/abs/2207.08174. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08174.Interpretability
public import PaperLib.Computability.Halting.Completeness
public import PaperLib.ModelTheory.Decidability.JaniczakDecidability

import PaperLib.Computability.Primrec.NormalForm
import PaperLib.ModelTheory.Interpretation.PiecewiseCoding
import PaperLib.ModelTheory.Interpretation.PiecewiseRaw
import PaperLib.ModelTheory.Interpretation.PiecewiseValidityCoding
import TauCeti.Computability.Inseparable

/-!
# Janiczak's Theory and First Proof of Non-Minimality

Formalizes Sections 4.1 and 4.2 of Fedor Pakhomov, Juvenal Murwanashyaka, and Albert Visser,
*There are no minimal essentially undecidable Theories* (`arXiv:2207.08174`):

- **Janiczak's theorem and quantifier elimination** (`§4.1`): over `theoryJ`,
  every `langEquiv`-sentence is effectively equivalent to a Boolean combination `e.toSentence`
  of the class-size sentences `sentA n`, the sentences `sentA n` are mutually independent over
  `theoryJ`, `theoryJ` admits quantifier elimination in the extended signature `langEquivExt`,
  and `theoryJ` is decidable.
- **`J, X`-theories and avoiding fixed essentially undecidable RE theories** (`§4.2`): for any
  essentially undecidable RE theory `U`
  over a computable finite signature, one can effectively compute from an RE index of `U` a
  computable set `X : Set ℕ` such that no consistent `J, X`-theory piecewise-interprets `U`, and
  hence effectively compute an RE index for a consistent RE essentially undecidable theory
  `W` in `langEquiv` that does not piecewise-interpret `U`.
- **First proof of the main theorem** (`§4.2`): there is
  no interpretability-minimum and no interpretability-minimal recursively enumerable essentially
  undecidable theory over computable finite signatures.

## Main declarations

- `Papers.arxiv_2207_08174.janicz`, `Papers.arxiv_2207_08174.janicz_effective`:
  Janiczak's Boolean-combination normal form theorem.
- `Papers.arxiv_2207_08174.IsJXTheory`: predicate characterizing `J, X`-theories.
- `Papers.arxiv_2207_08174.supersmurf`: uniform effective construction of a decidable index-set
  `X` from an RE index of `U` avoiding `U`-interpreting `J, X`-theories.
- `Papers.arxiv_2207_08174.aanzienlijkesmurf`: uniform effective construction of an RE
  essentially undecidable theory `W` not piecewise-interpreting `U`.
- `Papers.arxiv_2207_08174.hulpsmurf_first_proof`,
  `Papers.arxiv_2207_08174.grotesmurf_first_proof`: first proof of non-existence of an
  interpretability-minimum and interpretability-minimal RE essentially undecidable theory.

## Source correspondence

- `main.tex` (`arXiv:2207.08174`, Sections 4.1–4.2):
  - `\label{janicz}`: `janicz`, `janicz_effective`, `sentA_mutually_independent`,
    `janicz_extended_quantifier_elimination`, `theoryJ_isDecidable`.
  - `\label{supersmurf}`: `IsJXTheory`, `supersmurf`.
  - `\label{aanzienlijkesmurf}`: `aanzienlijkesmurf`.
  - `\label{hulpsmurf}`, `\label{grotesmurf}` (first proof): `hulpsmurf_first_proof`,
    `grotesmurf_first_proof`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08174

open FirstOrder FirstOrder.Language
open Nat.Partrec (Code)

private local instance instFiniteLangEquivFuncs : Finite (Σ n, langEquiv.Functions n) :=
  Finite.of_equiv Empty
    { toFun := fun x ↦ Empty.elim x, invFun := fun ⟨_, f⟩ ↦ Empty.elim f
      left_inv := fun x ↦ Empty.elim x, right_inv := fun ⟨_, f⟩ ↦ Empty.elim f }

private local instance instFiniteLangEquivRels : Finite (Σ n, langEquiv.Relations n) :=
  Finite.of_equiv Unit
    { toFun := fun _ ↦ ⟨2, .eqv⟩, invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, r⟩ ↦ by cases r; rfl }

section JaniczakTheory

/-- **Theorem `\ref{janicz}` (Janiczak)**: over `theoryJ`, every `langEquiv`-sentence `φ` is
provably equivalent to a Boolean combination `e.toSentence` of the class-size sentences `sentA n`.
-/
theorem janicz (φ : langEquiv.Sentence) :
    ∃ e : JaniczakBoolExpr, theoryJ ⊨ᵇ (φ ⇔ e.toSentence) :=
  FirstOrder.Language.janicz φ

/-- Effective form of Janiczak's theorem: `janiczCompile` is computable and reduces every
`langEquiv`-sentence code to an equivalent `JaniczakBoolExpr` modulo `theoryJ`. -/
theorem janicz_effective :
    ∃ comp : ℕ → Option JaniczakBoolExpr, Computable comp ∧
      ∀ σ : langEquiv.Sentence, ∃ e : JaniczakBoolExpr,
        comp (encodeSentence σ) = some e ∧ theoryJ ⊨ᵇ (σ ⇔ e.toSentence) :=
  ⟨janiczCompile, computable_janiczCompile, janiczCompile_encodeSentence⟩

/-- Mutual independence of the sentences `sentA n` over `theoryJ` and over any consistent
disjoint extension `janiczExt B C`. -/
theorem sentA_mutually_independent {B C : Set ℕ} (hBC : Disjoint B C)
    {n : ℕ} (hnB : n ∉ B) (hnC : n ∉ C) :
    ¬ (janiczExt B C ⊨ᵇ sentA n) ∧ ¬ (janiczExt B C ⊨ᵇ ∼(sentA n)) :=
  sentA_independent hBC hnB hnC

/-- Quantifier elimination of `theoryJ` in the extended signature `langEquivExt` adjoining the
class-size predicates `predA` and `predB` (Section 4.1, first remark). -/
theorem janicz_extended_quantifier_elimination {k : ℕ}
    (φ : langEquiv.BoundedFormula Empty k) :
    ∃ ψ : langEquivExt.BoundedFormula Empty k, ψ.IsQF ∧
      theoryJExt ⊨ᵇ (langEquivToExt.onBoundedFormula φ ⇔ ψ).alls :=
  exists_isQF_ext_iff φ

/-- Janiczak's theory `theoryJ` is decidable (Section 4.1, second remark). -/
theorem theoryJ_isDecidable : theoryJ.IsDecidable :=
  isDecidable_theoryJ

end JaniczakTheory

section FirstProof

/-- A theory `W` in `langEquiv` is a **`J, X`-theory** if it has the same models as `theoryJ`
extended by a set `Φ` of Boolean combinations `e.toSentence` of sentences `sentA s` with every
occurring index `s ∈ X`. -/
def IsJXTheory (X : Set ℕ) (W : langEquiv.Theory) : Prop :=
  ∃ Φ : Set JaniczakBoolExpr,
    (∀ e ∈ Φ, ∀ s ∈ e.atoms, s ∈ X) ∧
    ∀ M : Type, [langEquiv.Structure M] →
      (M ⊨ W ↔ M ⊨ theoryJ ∧ ∀ e ∈ Φ, M ⊨ e.toSentence)

/-- Definitional unfolding of `IsJXTheory`. -/
theorem isJXTheory_def (X : Set ℕ) (W : langEquiv.Theory) :
    IsJXTheory X W =
      ∃ Φ : Set JaniczakBoolExpr,
        (∀ e ∈ Φ, ∀ s ∈ e.atoms, s ∈ X) ∧
        ∀ M : Type, [langEquiv.Structure M] →
          (M ⊨ W ↔ M ⊨ theoryJ ∧ ∀ e ∈ Φ, M ⊨ e.toSentence) := by rfl

/-- Characterization of `IsJXTheory`. -/
@[simp] theorem isJXTheory_iff (X : Set ℕ) (W : langEquiv.Theory) :
    IsJXTheory X W ↔
      ∃ Φ : Set JaniczakBoolExpr,
        (∀ e ∈ Φ, ∀ s ∈ e.atoms, s ∈ X) ∧
        ∀ M : Type, [langEquiv.Structure M] →
          (M ⊨ W ↔ M ⊨ theoryJ ∧ ∀ e ∈ Φ, M ⊨ e.toSentence) := Iff.rfl

private lemma eval_congr_atoms {v₁ v₂ : ℕ → Bool} :
    ∀ {e : JaniczakBoolExpr}, (∀ s ∈ e.atoms, v₁ s = v₂ s) → e.eval v₁ = e.eval v₂
  | .bot, _ => by simp
  | .atom n, h => by simp [h n (by simp)]
  | .imp e₁ e₂, h => by
    have h1 := eval_congr_atoms (e := e₁) fun s hs ↦
      h s (by rw [JaniczakBoolExpr.atoms_imp]; exact Finset.mem_union_left _ hs)
    have h2 := eval_congr_atoms (e := e₂) fun s hs ↦
      h s (by rw [JaniczakBoolExpr.atoms_imp]; exact Finset.mem_union_right _ hs)
    simp [h1, h2]

private lemma realize_bot_iff_false (M : Type*) [langEquiv.Structure M] :
    (M ⊨ (⊥ : langEquiv.Sentence)) ↔ False := by
  change (⊥ : langEquiv.BoundedFormula Empty 0).Realize (Empty.elim : Empty → M) default ↔ False
  exact BoundedFormula.realize_bot

private lemma eval_toSentence_iff {M : Type} [langEquiv.Structure M] (S : Set ℕ)
    (hS : ∀ s : ℕ, (M ⊨ sentA s) ↔ s ∈ S) :
    ∀ e : JaniczakBoolExpr,
      (M ⊨ e.toSentence) ↔ e.eval (fun s ↦ @decide (s ∈ S) (Classical.propDecidable _)) = true
  | .bot => by
    simp only [JaniczakBoolExpr.toSentence_bot, JaniczakBoolExpr.eval_bot, Bool.false_eq_true,
      iff_false]
    intro h
    exact (realize_bot_iff_false M).1 h
  | .atom n => by
    simp [JaniczakBoolExpr.toSentence_atom, JaniczakBoolExpr.eval_atom, hS n]
  | .imp e₁ e₂ => by
    rw [JaniczakBoolExpr.toSentence_imp, Sentence.realize_imp, JaniczakBoolExpr.eval_imp,
      Bool.or_eq_true, Bool.not_eq_true', eval_toSentence_iff S hS e₁,
      eval_toSentence_iff S hS e₂]
    cases e₁.eval _ <;> cases e₂.eval _ <;> simp

private lemma computable_ite {α β : Type*} [Primcodable α] [Primcodable β]
    {b : α → Bool} {t f : α → β} (hb : Computable b) (ht : Computable t)
    (hf : Computable f) :
    Computable fun a ↦ if b a = true then t a else f a :=
  (Computable.cond hb ht hf).of_eq fun a ↦ by cases b a <;> rfl

private lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).all (p a) :=
  (Primrec.list_foldr hf (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a ↦ by
    induction f a with
    | nil => rfl
    | cons _ _ ih => simp [List.all_cons, ih]

private lemma primrec_nat_pow2 : Primrec fun n : ℕ ↦ 2 ^ n := by
  have h : ∀ n : ℕ, (Nat.rec 1 (fun _ IH ↦ 2 * IH) n : ℕ) = 2 ^ n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => change 2 * Nat.rec 1 (fun _ IH ↦ 2 * IH) n = 2 ^ (n + 1); rw [ih, pow_succ']
  exact (Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)).to₂).of_eq h

private lemma testBit_eq_decide (n i : ℕ) : n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  induction i generalizing n with
  | zero => simp [Nat.testBit_zero]
  | succ _ ih => rw [Nat.testBit_succ, ih (n / 2), Nat.div_div_eq_div_mul, Nat.pow_succ']

private lemma primrec₂_testBit : Primrec₂ Nat.testBit :=
  (Primrec.eq.decide.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
    (primrec_nat_pow2.comp Primrec.snd)) (Primrec.const 2)) (Primrec.const 1)).to₂.of_eq
    fun n i ↦ (testBit_eq_decide n i).symm

private def evalConjBitsMask (n j : ℕ) (e : JaniczakBoolExpr) : Bool :=
  (List.range (2 ^ e.bound)).all fun mask ↦
    (!(List.range e.bound).all fun i ↦ decide (n ≤ i) || (mask.testBit i == j.testBit i)) ||
      e.eval mask.testBit

private lemma primrec_maskBitCompat :
    Primrec fun z : (((ℕ × ℕ) × JaniczakBoolExpr) × ℕ) × ℕ ↦
      decide (z.1.1.1.1 ≤ z.2) || (z.1.2.testBit z.2 == z.1.1.1.2.testBit z.2) := by
  let Z := (((ℕ × ℕ) × JaniczakBoolExpr) × ℕ) × ℕ
  have hn : Primrec fun z : Z ↦ z.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hj : Primrec fun z : Z ↦ z.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hmask : Primrec fun z : Z ↦ z.1.2 := Primrec.snd.comp Primrec.fst
  have hi : Primrec fun z : Z ↦ z.2 := Primrec.snd
  exact Primrec.or.comp ((PrimrecRel.decide Primrec.nat_le).comp hn hi)
    (Primrec.beq.comp (primrec₂_testBit.comp hmask hi) (primrec₂_testBit.comp hj hi))

private lemma primrec_evalConjBitsMask :
    Primrec fun q : (ℕ × ℕ) × JaniczakBoolExpr ↦ evalConjBitsMask q.1.1 q.1.2 q.2 := by
  let Q := (ℕ × ℕ) × JaniczakBoolExpr
  have he : Primrec fun q : Q ↦ q.2 := Primrec.snd
  have hb : Primrec fun q : Q ↦ q.2.bound := primrec_bound_janiczakBoolExpr.comp he
  have hcompat : Primrec₂ fun (q : Q) (mask : ℕ) ↦
      (List.range q.2.bound).all fun i ↦
        decide (q.1.1 ≤ i) || (mask.testBit i == q.1.2.testBit i) :=
    (primrec_list_all (Primrec.list_range.comp (hb.comp Primrec.fst))
      (primrec_maskBitCompat.to₂)).to₂
  have hbody : Primrec₂ fun (q : Q) (mask : ℕ) ↦
      (!(List.range q.2.bound).all fun i ↦
        decide (q.1.1 ≤ i) || (mask.testBit i == q.1.2.testBit i)) ||
      q.2.eval mask.testBit :=
    (Primrec.or.comp (Primrec.not.comp (hcompat.comp Primrec.fst Primrec.snd))
      (primrec₂_eval_testBit.comp Primrec.snd (he.comp Primrec.fst))).to₂
  exact (primrec_list_all (Primrec.list_range.comp (primrec_nat_pow2.comp hb)) hbody).of_eq
    fun _ ↦ rfl

private lemma evalConjBitsMask_iff (n j : ℕ) (e : JaniczakBoolExpr) :
    evalConjBitsMask n j e = true ↔ theoryJ ⊨ᵇ (conjBits n j ⟹ e.toSentence) := by
  rw [theoryJ_models_conjBits_imp_iff]
  simp only [evalConjBitsMask, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · intro h v hv
    obtain ⟨mask, hlt, hmask⟩ := exists_mask_testBit_eq v e.bound
    rw [e.eval_congr_lt fun i hi ↦ (hmask i hi).symm]
    rcases h mask hlt with hnot | hev
    · exfalso; apply Bool.false_ne_true
      rw [← hnot]
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      intro i hi
      by_cases hin : n ≤ i
      · exact Or.inl hin
      · right; rw [hmask i hi, hv i (Nat.lt_of_not_ge hin)]
    · exact hev
  · intro h mask _
    by_cases hall : ∀ i < e.bound, n ≤ i ∨ mask.testBit i = j.testBit i
    · right
      let v : ℕ → Bool := fun i ↦ if i < e.bound then mask.testBit i else j.testBit i
      have hv : ∀ i < n, v i = j.testBit i := fun i hin ↦ by
        dsimp only [v]
        split_ifs with hib
        · exact (hall i hib).resolve_left (Nat.not_le_of_lt hin)
        · rfl
      rw [← e.eval_congr_lt (v₁ := v) (v₂ := mask.testBit) fun i hi ↦
        ite_eq_left_iff.mpr fun hnot ↦ (hnot hi).elim]
      exact h v hv
    · left
      refine Bool.eq_false_iff.2 fun h' ↦ hall ?_
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq] at h'
      exact h'

private noncomputable def decConjBits (n j c : ℕ) : Bool :=
  ((janiczCompile c).map (evalConjBitsMask n j)).getD false

private lemma computable_decConjBits :
    Computable fun q : (ℕ × ℕ) × ℕ ↦ decConjBits q.1.1 q.1.2 q.2 :=
  Primrec.option_getD.to_comp.comp
    (Computable.option_map (computable_janiczCompile.comp Computable.snd)
      (primrec_evalConjBitsMask.to_comp.comp
        ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂)
    (Computable.const false)

private lemma models_congr_equiv {T : langEquiv.Theory} {σ τ : langEquiv.Sentence}
    (heq : T ⊨ᵇ (σ ⇔ τ)) : T ⊨ᵇ σ ↔ T ⊨ᵇ τ := by
  rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩ <;>
    have hm := (Sentence.realize_iff (↑M)).1 (heq.realize_sentence M)
  · exact hm.1 (h M)
  · exact hm.2 (h M)

private lemma decConjBits_eq_true_iff (n j c : ℕ) :
    decConjBits n j c = true ↔ (insert (conjBits n j) theoryJ).consequenceCodes c := by
  constructor
  · intro hp
    cases hc : janiczCompile c with
    | none => simp [decConjBits, hc] at hp
    | some e =>
      have hsc : isSentenceCode langEquiv c := by
        by_contra hns
        exact absurd (hc.symm.trans (janiczCompile_none_iff.2 hns)) (by simp)
      obtain ⟨σ, rfl, hequiv⟩ := janiczCompile_spec hsc hc
      simp only [decConjBits, hc, Option.map_some, Option.getD_some, evalConjBitsMask_iff] at hp
      have hmodE : (insert (conjBits n j) theoryJ) ⊨ᵇ e.toSentence := by
        rw [Theory.models_sentence_iff]
        intro M
        have hMJ : (↑M : Type _) ⊨ theoryJ := M.is_model.mono (Set.subset_insert _ _)
        have hMcb : (↑M : Type _) ⊨ conjBits n j :=
          M.is_model.realize_of_mem _ (Set.mem_insert _ _)
        exact ((Sentence.realize_imp (↑M)).1
          (hp.realize_sentence (@Theory.ModelType.mk _ _ (↑M) M.struc hMJ M.nonempty'))) hMcb
      have hequiv' : insert (conjBits n j) theoryJ ⊨ᵇ (σ ⇔ e.toSentence) :=
        Theory.models_sentence_iff.2 fun M ↦
          hequiv.realize_sentence (@Theory.ModelType.mk _ _ (↑M) M.struc
            (M.is_model.mono (Set.subset_insert _ _)) M.nonempty')
      exact (Theory.consequenceCodes_encodeSentence_iff _ σ).2
        ((models_congr_equiv hequiv').2 hmodE)
  · rintro ⟨σ, hmod, rfl⟩
    obtain ⟨e, hc, hequiv⟩ := janiczCompile_encodeSentence σ
    have hequiv' : insert (conjBits n j) theoryJ ⊨ᵇ (σ ⇔ e.toSentence) :=
      Theory.models_sentence_iff.2 fun M ↦
        hequiv.realize_sentence (@Theory.ModelType.mk _ _ (↑M) M.struc
          (M.is_model.mono (Set.subset_insert _ _)) M.nonempty')
    have hmodE : insert (conjBits n j) theoryJ ⊨ᵇ e.toSentence :=
      (models_congr_equiv hequiv').1 hmod
    have himp : theoryJ ⊨ᵇ (conjBits n j ⟹ e.toSentence) := by
      rw [Theory.models_sentence_iff]
      intro M
      rw [Sentence.realize_imp]
      intro hcb
      have hMin : (↑M : Type _) ⊨ insert (conjBits n j) theoryJ :=
        Theory.model_insert_iff.2 ⟨hcb, M.is_model⟩
      exact hmodE.realize_sentence (@Theory.ModelType.mk _ _ (↑M) M.struc hMin M.nonempty')
    simp only [decConjBits, hc, Option.map_some, Option.getD_some, evalConjBitsMask_iff]
    exact himp

private noncomputable def firstFailStep (n j : ℕ) (l : List ℕ) (k : ℕ)
    (acc : Option ℕ) : Option ℕ :=
  Option.casesOn acc
    (Option.casesOn l[k]? none fun c ↦ if decConjBits n j c then none else some c)
    some

private noncomputable def firstFail (n j : ℕ) (l : List ℕ) : Option ℕ :=
  Nat.rec (motive := fun _ ↦ Option ℕ) none (firstFailStep n j l) l.length

private lemma computable_firstFail :
    Computable fun q : (ℕ × ℕ) × List ℕ ↦ firstFail q.1.1 q.1.2 q.2 := by
  have hn : Computable fun z : ((ℕ × ℕ) × List ℕ) × (ℕ × Option ℕ) ↦ z.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hj : Computable fun z : ((ℕ × ℕ) × List ℕ) × (ℕ × Option ℕ) ↦ z.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hl : Computable fun z : ((ℕ × ℕ) × List ℕ) × (ℕ × Option ℕ) ↦ z.1.2 :=
    Computable.snd.comp Computable.fst
  have hk : Computable fun z : ((ℕ × ℕ) × List ℕ) × (ℕ × Option ℕ) ↦ z.2.1 :=
    Computable.fst.comp Computable.snd
  have hacc : Computable fun z : ((ℕ × ℕ) × List ℕ) × (ℕ × Option ℕ) ↦ z.2.2 :=
    Computable.snd.comp Computable.snd
  have hget : Computable fun z : ((ℕ × ℕ) × List ℕ) × (ℕ × Option ℕ) ↦ z.1.2[z.2.1]? :=
    Computable.list_getElem?.comp hl hk
  have hdec : Computable fun p : (((ℕ × ℕ) × List ℕ) × (ℕ × Option ℕ)) × ℕ ↦
      decConjBits p.1.1.1.1 p.1.1.1.2 p.2 :=
    (computable_decConjBits.comp
      (((hn.comp Computable.fst).pair (hj.comp Computable.fst)).pair Computable.snd)).of_eq
      fun _ ↦ rfl
  have hinner : Computable₂ fun (z : ((ℕ × ℕ) × List ℕ) × (ℕ × Option ℕ)) (c : ℕ) ↦
      if decConjBits z.1.1.1 z.1.1.2 c = true then (none : Option ℕ) else some c :=
    (computable_ite hdec (Computable.const none) (Computable.option_some.comp Computable.snd)).to₂
  have hcases := Computable.option_casesOn hacc
    (Computable.option_casesOn hget (Computable.const none) hinner)
    (Computable.option_some.comp Computable.snd).to₂
  have hstep : Computable₂ fun (q : (ℕ × ℕ) × List ℕ) (p : ℕ × Option ℕ) ↦
      firstFailStep q.1.1 q.1.2 q.2 p.1 p.2 :=
    hcases.to₂.of_eq fun ⟨q, p⟩ ↦ by simp only [firstFailStep]
  exact (Computable.nat_rec (Computable.list_length.comp Computable.snd)
    (Computable.const none) hstep).of_eq fun q ↦ by simp only [firstFail]

private lemma firstFail_prefix (n j : ℕ) (l : List ℕ) : ∀ k ≤ l.length,
    let res := Nat.rec (motive := fun _ ↦ Option ℕ) none (firstFailStep n j l) k
    (res = none ↔ ∀ m < k, ∀ (hm : m < l.length), decConjBits n j l[m] = true) ∧
      (∀ c, res = some c → c ∈ l ∧ decConjBits n j c = false)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := firstFail_prefix n j l k (Nat.le_of_lt hk)
    dsimp only at ih ⊢
    cases hprev : Nat.rec (motive := fun _ ↦ Option ℕ) none (firstFailStep n j l) k with
    | some c =>
      have hmem := ih.2 c hprev
      refine ⟨⟨fun h ↦ by simp [firstFailStep] at h, fun h ↦ ?_⟩, fun c' hc' ↦ ?_⟩
      · have hnone : (some c : Option ℕ) = none := hprev.symm.trans
          (ih.1.2 fun m hm hml ↦ h m (Nat.lt_succ_of_lt hm) hml)
        cases hnone
      · simp only [firstFailStep, Option.some.injEq] at hc'
        subst hc'
        exact hmem
    | none =>
      have hall := ih.1.1 hprev
      rw [firstFailStep, List.getElem?_eq_getElem hk]
      simp only
      by_cases hdec : decConjBits n j l[k] = true
      · simp only [hdec, ↓reduceIte]
        refine ⟨⟨fun _ m hm _ ↦ ?_, fun _ ↦ trivial⟩, fun c hc ↦ (by cases hc)⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hm) with hlt | rfl
        · exact hall m hlt (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt hk))
        · exact hdec
      · have hfal : decConjBits n j l[k] = false := Bool.eq_false_iff.2 hdec
        simp only [hfal, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨fun h ↦ (by cases h),
            fun h ↦ False.elim (hdec (h k (Nat.lt_succ_self k) hk))⟩,
          fun c hc ↦ ?_⟩
        simp only [Option.some.injEq] at hc
        subst hc
        exact ⟨List.getElem_mem hk, hfal⟩

private lemma firstFail_eq_none_iff (n j : ℕ) (l : List ℕ) :
    firstFail n j l = none ↔ ∀ c ∈ l, decConjBits n j c = true := by
  have h := (firstFail_prefix n j l l.length le_rfl).1
  rw [firstFail]
  refine h.trans ⟨fun hall c hc ↦ ?_, fun hall m _ hm ↦ hall l[m] (List.getElem_mem hm)⟩
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hc
  exact hall m hm hm

private lemma firstFail_eq_some_spec {n j c : ℕ} {l : List ℕ} (h : firstFail n j l = some c) :
    c ∈ l ∧ decConjBits n j c = false :=
  (firstFail_prefix n j l l.length le_rfl).2 c h

private def indexedTheory (L : Language.{0, 0}) [ComputableLanguage L] (u : ℕ) : L.Theory :=
  { σ : L.Sentence | encodeSentence σ ∈ (Denumerable.ofNat Code u).domSet }

private lemma rePred_indexedTheory_codes (L : Language.{0, 0}) [ComputableLanguage L] :
    REPred fun p : ℕ × ℕ ↦ theoryCodes L (indexedTheory L p.1) p.2 := by
  have hdom : REPred fun p : ℕ × ℕ ↦ p.2 ∈ (Denumerable.ofNat Code p.1).domSet (α := ℕ) :=
    (Code.eval_part.comp ((Primrec.ofNat Code).to_comp.comp Computable.fst)
      Computable.snd).dom_re.of_eq fun p ↦ by simp
  have hsc : REPred fun p : ℕ × ℕ ↦ isSentenceCode L p.2 :=
    REPred.of_manyOneReducible ⟨Prod.snd, Computable.snd, fun _ ↦ Iff.rfl⟩
      (computablePred_isSentenceCode L).to_re
  refine (hsc.and hdom).of_eq fun ⟨u, c⟩ ↦ ?_
  simp only [theoryCodes_iff, indexedTheory, Set.mem_ofPred_eq, isSentenceCode_iff]
  constructor
  · rintro ⟨⟨σ, rfl⟩, hmem⟩
    exact ⟨σ, hmem, rfl⟩
  · rintro ⟨σ, hmem, rfl⟩
    exact ⟨⟨σ, rfl⟩, hmem⟩

private def defaultRaw : RawPiecewiseInterp := ⟨0, [], 0, 0, [], [], [], []⟩

private noncomputable def decodeRaw (i : ℕ) : RawPiecewiseInterp :=
  (Encodable.decode (α := RawPiecewiseInterp) i).getD defaultRaw

private lemma computable_decodeRaw : Computable decodeRaw := by
  have hdec : Primrec (Encodable.decode (α := RawPiecewiseInterp)) := Primrec.decode
  have hopt : Primrec (fun p : Option RawPiecewiseInterp × RawPiecewiseInterp ↦ p.1.getD p.2) :=
    (Primrec.option_casesOn Primrec.fst Primrec.snd Primrec.snd.to₂).of_eq
      fun ⟨o, d⟩ ↦ by cases o <;> rfl
  exact (hopt.comp (hdec.pair (Primrec.const defaultRaw))).to_comp

private noncomputable def isRawCode (i : ℕ) : Bool :=
  (Encodable.decode (α := RawPiecewiseInterp) i).isSome

private lemma computable_isRawCode : Computable isRawCode := by
  have hdec : Primrec (Encodable.decode (α := RawPiecewiseInterp)) := Primrec.decode
  have his : Primrec fun o : Option RawPiecewiseInterp ↦ o.isSome :=
    (Primrec.option_casesOn Primrec.id (Primrec.const false)
      (Primrec.const true).to₂).of_eq fun o ↦ by cases o <;> rfl
  exact (his.comp hdec).to_comp

private noncomputable def decWellFormed (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    (i : ℕ) : Bool :=
  isRawCode i && @decide ((decodeRaw i).WellFormed langEquiv L) (Classical.propDecidable _)

private lemma computable_decWellFormed (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] :
    Computable (decWellFormed L) := by
  classical
  have hwf : ComputablePred fun r : RawPiecewiseInterp ↦ r.WellFormed langEquiv L :=
    RawPiecewiseInterp.computablePred_wellFormed langEquiv L
  have hdec : Computable fun i : ℕ ↦
      @decide ((decodeRaw i).WellFormed langEquiv L) (Classical.propDecidable _) :=
    (hwf.decide.comp computable_decodeRaw).of_eq fun _ ↦ rfl
  exact Primrec.and.to_comp.comp computable_isRawCode hdec

private noncomputable def decSentenceCode (L : Language.{0, 0}) [ComputableLanguage L]
    (c : ℕ) : Bool :=
  @decide (isSentenceCode L c) (Classical.propDecidable _)

private lemma computable_decSentenceCode (L : Language.{0, 0}) [ComputableLanguage L] :
    Computable (decSentenceCode L) := by
  classical
  exact (computablePred_isSentenceCode L).decide.of_eq fun _ ↦ rfl

private noncomputable def packQ (u n i j : ℕ) : ℕ :=
  Nat.pair (Nat.pair u n) (Nat.pair i j)

private noncomputable def qU (q : ℕ) : ℕ := q.unpair.1.unpair.1
private noncomputable def qN (q : ℕ) : ℕ := q.unpair.1.unpair.2
private noncomputable def qI (q : ℕ) : ℕ := q.unpair.2.unpair.1
private noncomputable def qJ (q : ℕ) : ℕ := q.unpair.2.unpair.2

private lemma computable_qU : Computable qU :=
  (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp
private lemma computable_qN : Computable qN :=
  (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp
private lemma computable_qI : Computable qI :=
  (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp
private lemma computable_qJ : Computable qJ :=
  (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp

private lemma computable_packQ : Computable fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦
    packQ z.1.1 z.1.2 z.2.1 z.2.2 :=
  (Primrec₂.natPair.comp
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to_comp

private noncomputable def pBoundStep (L : Language.{0, 0}) [ComputableLanguage L]
    (R : ℕ × ℕ → ℕ → Bool) (q w : ℕ) : Option ℕ :=
  if decSentenceCode L w.unpair.1 && R (qU q, w.unpair.1) w.unpair.2 &&
      !decConjBits (qN q) (qJ q) ((decodeRaw (qI q)).translateSentenceCode w.unpair.1)
  then some ((decodeRaw (qI q)).translateSentenceCode w.unpair.1)
  else none

private lemma computable₂_pBoundStep (L : Language.{0, 0}) [ComputableLanguage L]
    {R : ℕ × ℕ → ℕ → Bool} (hR : Primrec₂ R) :
    Computable₂ (pBoundStep L R) := by
  have hq : Computable fun z : ℕ × ℕ ↦ z.1 := Computable.fst
  have hc₀ : Computable fun z : ℕ × ℕ ↦ z.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hs : Computable fun z : ℕ × ℕ ↦ z.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have htr : Computable fun z : ℕ × ℕ ↦
      (decodeRaw (qI z.1)).translateSentenceCode z.2.unpair.1 :=
    (RawPiecewiseInterp.primrec₂_translateSentenceCode.to_comp.comp
      (computable_decodeRaw.comp (computable_qI.comp hq)) hc₀).of_eq fun _ ↦ rfl
  have hcb := (computable_decConjBits.comp
    (((computable_qN.comp hq).pair (computable_qJ.comp hq)).pair htr)).of_eq fun _ ↦ rfl
  have hpred : Computable fun z : ℕ × ℕ ↦
      decSentenceCode L z.2.unpair.1 && R (qU z.1, z.2.unpair.1) z.2.unpair.2 &&
        !decConjBits (qN z.1) (qJ z.1)
          ((decodeRaw (qI z.1)).translateSentenceCode z.2.unpair.1) :=
    (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp ((computable_decSentenceCode L).comp hc₀)
        (hR.to_comp.comp ((computable_qU.comp hq).pair hc₀) hs))
      (Primrec.not.to_comp.comp hcb)).of_eq fun _ ↦ rfl
  exact (computable_ite hpred (Computable.option_some.comp htr) (Computable.const none)).to₂.of_eq
    fun ⟨_, _⟩ ↦ by simp only [pBoundStep]

private noncomputable def pBoundQuick (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] (q : ℕ) : ℕ :=
  if decWellFormed L (qI q) then
    ((janiczCompile
      ((firstFail (qN q) (qJ q) ((decodeRaw (qI q)).rawValidityCodes L)).getD 0)).getD
        (.bot : JaniczakBoolExpr)).bound
  else 0

private lemma computable_pBoundQuick (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] :
    Computable (pBoundQuick L) := by
  have hwf : Computable fun q : ℕ ↦ decWellFormed L (qI q) :=
    ((computable_decWellFormed L).comp computable_qI).of_eq fun _ ↦ rfl
  have hval : Computable fun q : ℕ ↦ (decodeRaw (qI q)).rawValidityCodes L :=
    ((RawPiecewiseInterp.primrec_rawValidityCodes L).to_comp.comp
      (computable_decodeRaw.comp computable_qI)).of_eq fun _ ↦ rfl
  have hff : Computable fun q : ℕ ↦
      firstFail (qN q) (qJ q) ((decodeRaw (qI q)).rawValidityCodes L) :=
    (computable_firstFail.comp ((computable_qN.pair computable_qJ).pair hval)).of_eq fun _ ↦ rfl
  have hbound : Computable fun c : ℕ ↦
      ((janiczCompile c).getD (.bot : JaniczakBoolExpr)).bound :=
    (primrec_bound_janiczakBoolExpr.to_comp.comp
      (Computable.option_getD computable_janiczCompile
        (Computable.const (.bot : JaniczakBoolExpr)))).of_eq fun _ ↦ rfl
  exact (computable_ite hwf
    (hbound.comp (Computable.option_getD hff (Computable.const 0)))
    (Computable.const 0)).of_eq fun q ↦ by simp only [pBoundQuick]

private noncomputable def pBoundNeedSearch (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] (q : ℕ) : Option Unit :=
  if decWellFormed L (qI q) &&
      (firstFail (qN q) (qJ q) ((decodeRaw (qI q)).rawValidityCodes L)).isNone
  then some () else none

private lemma computable_pBoundNeedSearch (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] :
    Computable (pBoundNeedSearch L) := by
  have hwf : Computable fun q : ℕ ↦ decWellFormed L (qI q) :=
    ((computable_decWellFormed L).comp computable_qI).of_eq fun _ ↦ rfl
  have hval : Computable fun q : ℕ ↦ (decodeRaw (qI q)).rawValidityCodes L :=
    ((RawPiecewiseInterp.primrec_rawValidityCodes L).to_comp.comp
      (computable_decodeRaw.comp computable_qI)).of_eq fun _ ↦ rfl
  have hff : Computable fun q : ℕ ↦
      firstFail (qN q) (qJ q) ((decodeRaw (qI q)).rawValidityCodes L) :=
    (computable_firstFail.comp ((computable_qN.pair computable_qJ).pair hval)).of_eq fun _ ↦ rfl
  have hisNone : Computable fun o : Option ℕ ↦ o.isNone :=
    (Primrec.option_casesOn Primrec.id (Primrec.const true)
      (Primrec.const false).to₂).to_comp.of_eq fun o ↦ by cases o <;> rfl
  exact (computable_ite (Primrec.and.to_comp.comp hwf (hisNone.comp hff))
    (Computable.const (some ())) (Computable.const none)).of_eq fun q ↦ by
      simp only [pBoundNeedSearch]

private noncomputable def pBoundCore (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    (R : ℕ × ℕ → ℕ → Bool) (q : ℕ) : Part ℕ :=
  if decWellFormed L (qI q) then
    match firstFail (qN q) (qJ q) ((decodeRaw (qI q)).rawValidityCodes L) with
    | some cVal => Part.some (((janiczCompile cVal).getD (.bot : JaniczakBoolExpr)).bound)
    | none =>
      (Nat.rfindOpt (pBoundStep L R q)).map fun cJ ↦
        ((janiczCompile cJ).getD (.bot : JaniczakBoolExpr)).bound
  else Part.some 0

private lemma partrec_pBoundCore (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {R : ℕ × ℕ → ℕ → Bool} (hR : Primrec₂ R) :
    Partrec (pBoundCore L R) := by
  have hbound : Computable fun c : ℕ ↦
      ((janiczCompile c).getD (.bot : JaniczakBoolExpr)).bound :=
    (primrec_bound_janiczakBoolExpr.to_comp.comp
      (Computable.option_getD computable_janiczCompile
        (Computable.const (.bot : JaniczakBoolExpr)))).of_eq fun _ ↦ rfl
  have hrfind : Partrec fun q : ℕ ↦
      (Nat.rfindOpt (pBoundStep L R q)).map fun cJ ↦
        ((janiczCompile cJ).getD (.bot : JaniczakBoolExpr)).bound :=
    (Partrec.rfindOpt (computable₂_pBoundStep L hR)).map (hbound.comp Computable.snd).to₂
  refine (Partrec.optionCasesOn_right (computable_pBoundNeedSearch L)
    (computable_pBoundQuick L) (hrfind.comp Computable.fst).to₂).of_eq fun q ↦ ?_
  simp only [pBoundNeedSearch, pBoundQuick, pBoundCore]
  cases decWellFormed L (qI q) <;>
    cases firstFail (qN q) (qJ q) ((decodeRaw (qI q)).rawValidityCodes L) <;>
    simp

private lemma pBoundCore_dom_and_spec (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {R : ℕ × ℕ → ℕ → Bool}
    (hR_spec : ∀ u c, (indexedTheory L u).consequenceCodes c ↔ ∃ s, R (u, c) s = true)
    {u : ℕ} (hess : (indexedTheory L u).IsEssentiallyUndecidable) (n i j : ℕ) :
    ∃ p : ℕ, p ∈ pBoundCore L R (packQ u n i j) ∧
      ∀ (r : RawPiecewiseInterp) (hr : r.WellFormed langEquiv L),
        Encodable.decode (α := RawPiecewiseInterp) i = some r →
        ∃ θ : langEquiv.Sentence,
          (∀ (W : langEquiv.Theory), W.PiecewiseInterpretsVia (indexedTheory L u) (r.toInterp hr) →
            W ⊨ᵇ θ) ∧
          ¬ (insert (conjBits n j) theoryJ ⊨ᵇ θ) ∧
          ∃ e : JaniczakBoolExpr, janiczCompile (encodeSentence θ) = some e ∧
            theoryJ ⊨ᵇ (θ ⇔ e.toSentence) ∧ e.bound = p := by
  have hU : qU (packQ u n i j) = u := by simp [qU, packQ]
  have hN : qN (packQ u n i j) = n := by simp [qN, packQ]
  have hI : qI (packQ u n i j) = i := by simp [qI, packQ]
  have hJ : qJ (packQ u n i j) = j := by simp [qJ, packQ]
  cases hdec : Encodable.decode (α := RawPiecewiseInterp) i with
  | none =>
    have hwf : decWellFormed L i = false := by simp [decWellFormed, isRawCode, hdec]
    exact ⟨0, by simp [pBoundCore, hI, hwf], fun r _ h ↦ by simp at h⟩
  | some r =>
    have hraw : decodeRaw i = r := by simp [decodeRaw, hdec]
    have his : isRawCode i = true := by simp [isRawCode, hdec]
    by_cases hr : r.WellFormed langEquiv L
    · have hwf : decWellFormed L i = true := by
        classical
        simp [decWellFormed, his, hraw, hr]
      cases hff : firstFail n j (r.rawValidityCodes L) with
      | some cVal =>
        obtain ⟨hcMem, hcFalse⟩ := firstFail_eq_some_spec hff
        obtain ⟨σ, hσMem, hσEq⟩ := (r.rawValidityCodes_toInterp hr cVal).1 hcMem
        let eB := ((janiczCompile cVal).getD (.bot : JaniczakBoolExpr)).bound
        refine ⟨eB, ?_, fun r' hr' h' ↦ ?_⟩
        · simp [pBoundCore, hI, hN, hJ, hwf, hraw, hff, eB]
        · obtain rfl : r' = r := (Option.some.inj h').symm
          refine ⟨σ, fun W hW ↦ hW.1 σ hσMem, ?_, ?_⟩
          · intro hmod
            have htrue : decConjBits n j cVal = true :=
              (decConjBits_eq_true_iff n j cVal).2 ⟨σ, hmod, hσEq⟩
            rw [hcFalse] at htrue; cases htrue
          · obtain ⟨e, he, hequiv⟩ := janiczCompile_encodeSentence σ
            refine ⟨e, he, hequiv, ?_⟩
            dsimp only [eB]
            rw [← hσEq, he]
            rfl
      | none =>
        have hallVal : ∀ c ∈ r.rawValidityCodes L, decConjBits n j c = true :=
          (firstFail_eq_none_iff n j _).1 hff
        let I := r.toInterp hr
        have hvalJ : ∀ σ ∈ I.validityTheory, insert (conjBits n j) theoryJ ⊨ᵇ σ := fun σ hσ ↦ by
          have htrue := hallVal (encodeSentence σ)
            ((r.rawValidityCodes_toInterp hr _).2 ⟨σ, hσ, rfl⟩)
          exact (Theory.consequenceCodes_encodeSentence_iff _ σ).1
            ((decConjBits_eq_true_iff n j _).1 htrue)
        have hnotAll : ¬ ∀ σ ∈ indexedTheory L u,
            insert (conjBits n j) theoryJ ⊨ᵇ I.translateSentence σ := by
          intro htrans
          have hpi : (insert (conjBits n j) theoryJ).PiecewiseInterprets (indexedTheory L u) :=
            ⟨I, hvalJ, htrans⟩
          exact hess.undecidable_of_piecewiseInterprets
            (isSatisfiable_theoryJ_insert_conjBits n j) hpi
            (isDecidable_theoryJ_insert_conjBits n j)
        push Not at hnotAll
        obtain ⟨σ, hσMem, hσNot⟩ := hnotAll
        have hcons : (indexedTheory L u).consequenceCodes (encodeSentence σ) :=
          ⟨σ, Theory.models_sentence_of_mem hσMem, rfl⟩
        obtain ⟨s, hs⟩ := (hR_spec u (encodeSentence σ)).1 hcons
        have hsc : decSentenceCode L (encodeSentence σ) = true := by
          classical
          exact decide_eq_true ⟨σ, rfl⟩
        have hndec : decConjBits n j (r.translateSentenceCode (encodeSentence σ)) = false := by
          rw [Bool.eq_false_iff]; intro htr
          have hcon := (decConjBits_eq_true_iff n j _).1 htr
          rw [r.translateSentenceCode_toInterp hr σ,
            Theory.consequenceCodes_encodeSentence_iff] at hcon
          exact hσNot hcon
        have hexDom : (Nat.rfindOpt (pBoundStep L R (packQ u n i j))).Dom := by
          refine Nat.rfindOpt_dom.2 ⟨Nat.pair (encodeSentence σ) s,
            r.translateSentenceCode (encodeSentence σ), ?_⟩
          simp [pBoundStep, hU, hN, hI, hJ, hraw, hsc, hs, hndec]
        obtain ⟨cJ, hcJ⟩ := Part.dom_iff_mem.1 hexDom
        obtain ⟨w, hw⟩ := Nat.rfindOpt_spec hcJ
        simp only [pBoundStep, hU, hN, hI, hJ, hraw] at hw
        split_ifs at hw with hcond
        · rw [Option.mem_def, Option.some.injEq] at hw
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          have hscW : isSentenceCode L w.unpair.1 := by
            classical
            exact of_decide_eq_true hcond.1.1
          obtain ⟨τ, hτeq⟩ := (isSentenceCode_iff (L := L) w.unpair.1).1 hscW
          obtain ⟨τ', hτ'ent, hτ'eq⟩ := (hR_spec u w.unpair.1).2 ⟨w.unpair.2, hcond.1.2⟩
          have hτeq' : τ' = τ := encodeSentence_injective (hτ'eq.trans hτeq.symm)
          rw [hτeq'] at hτ'ent
          have hcJeq : cJ = encodeSentence (I.translateSentence τ) := by
            rw [← hw, ← hτeq, r.translateSentenceCode_toInterp hr τ]
          refine ⟨((janiczCompile cJ).getD (.bot : JaniczakBoolExpr)).bound,
              ?_, fun r' hr' h' ↦ ?_⟩
          · simp only [pBoundCore, hI, hN, hJ, hwf, hraw, hff, ↓reduceIte, Part.mem_map_iff]
            exact ⟨cJ, hcJ, rfl⟩
          · have hreq : r = r' := Option.some.inj h'
            have hIeq : r'.toInterp hr' = I := by cases hreq; rfl
            refine ⟨I.translateSentence τ, fun W hW ↦ ?_, ?_, ?_⟩
            · rw [hIeq] at hW
              rw [Theory.models_sentence_iff]
              intro M
              have hV := hW.validIn_of_models (↑M)
              refine (I.realize_translateSentence_quotient_iff hV τ).2 fun w' hw' ↦ ?_
              let Q := I.InterpretedQuotient (↑M) w' (hV.validAt hw').equivalence
              let _ : L.Structure Q := (hV.validAt hw').quotientStructure
              have _ : Nonempty Q :=
                let ⟨x, hx⟩ := (hV.validAt hw').nonempty
                ⟨I.quotientMk _ ⟨x, hx⟩⟩
              have _ : Q ⊨ indexedTheory L u := hW.models_quotient (↑M) hV hw'
              exact hτ'ent.realize_sentence (Theory.ModelType.of (indexedTheory L u) Q)
            · intro hmod
              have htrue : decConjBits n j cJ = true :=
                (decConjBits_eq_true_iff n j cJ).2 ⟨I.translateSentence τ, hmod, hcJeq.symm⟩
              rw [← hw, hcond.2] at htrue
              cases htrue
            · obtain ⟨e, he, hequiv⟩ := janiczCompile_encodeSentence (I.translateSentence τ)
              refine ⟨e, he, hequiv, ?_⟩
              rw [hcJeq, he]; rfl
        · simp at hw
    · have hwf : decWellFormed L i = false := by
        classical
        simp [decWellFormed, his, hraw, hr]
      exact ⟨0, by simp [pBoundCore, hI, hwf],
        fun r' hr' h' ↦ absurd ((Option.some.inj h').symm ▸ hr') hr⟩

private noncomputable def fBoundStep (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    (R : ℕ × ℕ → ℕ → Bool) (q : ℕ × (ℕ × ℕ)) (p : ℕ × ℕ) : Part ℕ :=
  (pBoundCore L R (packQ q.1 q.2.1 q.2.2 p.1)).map (max p.2)

private lemma partrec₂_fBoundStep (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {R : ℕ × ℕ → ℕ → Bool} (hR : Primrec₂ R) :
    Partrec₂ (fBoundStep L R) := by
  have hz11 : Computable fun z : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) ↦ z.1.1 :=
    Computable.fst.comp Computable.fst
  have hz121 : Computable fun z : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) ↦ z.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hz122 : Computable fun z : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) ↦ z.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hz21 : Computable fun z : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) ↦ z.2.1 :=
    Computable.fst.comp Computable.snd
  have hq : Computable fun z : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) ↦ packQ z.1.1 z.1.2.1 z.1.2.2 z.2.1 :=
    (computable_packQ.comp ((hz11.pair hz121).pair (hz122.pair hz21))).of_eq fun _ ↦ rfl
  have hmax : Computable₂ fun (z : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) (p : ℕ) ↦ max z.2.2 p :=
    (Primrec₂.comp Primrec.nat_max
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to_comp
  have h1 : Partrec fun z : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) ↦
      pBoundCore L R (packQ z.1.1 z.1.2.1 z.1.2.2 z.2.1) :=
    ((partrec_pBoundCore L hR).comp hq).of_eq fun _ ↦ rfl
  exact (h1.map hmax).to₂.of_eq fun ⟨_, _⟩ ↦ by simp only [fBoundStep]

private noncomputable def fBoundCore (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    (R : ℕ × ℕ → ℕ → Bool) (q : ℕ × (ℕ × ℕ)) : Part ℕ :=
  (2 ^ q.2.1).rec (motive := fun _ ↦ Part ℕ) (Part.some q.2.1)
    fun j IH ↦ IH.bind fun acc ↦ fBoundStep L R q (j, acc)

private lemma partrec_fBoundCore (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {R : ℕ × ℕ → ℕ → Bool} (hR : Primrec₂ R) :
    Partrec (fBoundCore L R) :=
  Partrec.nat_rec (primrec_nat_pow2.to_comp.comp (Computable.fst.comp Computable.snd))
    (Computable.fst.comp Computable.snd).partrec (partrec₂_fBoundStep L hR)

private lemma fBoundCore_spec (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {R : ℕ × ℕ → ℕ → Bool}
    (hR_spec : ∀ u c, (indexedTheory L u).consequenceCodes c ↔ ∃ s, R (u, c) s = true)
    {u : ℕ} (hess : (indexedTheory L u).IsEssentiallyUndecidable) (n i : ℕ) :
    ∃ m : ℕ, m ∈ fBoundCore L R (u, n, i) ∧ n ≤ m ∧
      ∀ j < 2 ^ n, ∃ p ∈ pBoundCore L R (packQ u n i j), p ≤ m := by
  suffices ∀ k : ℕ, ∃ m : ℕ,
      m ∈ k.rec (motive := fun _ ↦ Part ℕ) (Part.some n)
        (fun j IH ↦ IH.bind fun acc ↦ fBoundStep L R (u, n, i) (j, acc)) ∧
      n ≤ m ∧ ∀ j < k, ∃ p ∈ pBoundCore L R (packQ u n i j), p ≤ m from this (2 ^ n)
  intro k
  induction k with
  | zero => exact ⟨n, by simp, le_rfl, fun j hj ↦ by omega⟩
  | succ k ih =>
    obtain ⟨m, hmMem, hnm, hlt⟩ := ih
    obtain ⟨p, hpMem, -⟩ := pBoundCore_dom_and_spec L hR_spec hess n i k
    refine ⟨max m p, ?_, le_trans hnm (le_max_left _ _), fun j hj ↦ ?_⟩
    · exact Part.mem_bind_iff.2 ⟨m, hmMem, (Part.mem_map_iff _).2 ⟨p, hpMem, rfl⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · obtain ⟨p', hp'Mem, hp'le⟩ := hlt j hj'
        exact ⟨p', hp'Mem, le_trans hp'le (le_max_left _ _)⟩
      · exact ⟨p, hpMem, le_max_right _ _⟩

private noncomputable def seqFCore (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    (R : ℕ × ℕ → ℕ → Bool) (q : ℕ × ℕ) : Part ℕ :=
  q.2.rec (motive := fun _ ↦ Part ℕ) (Part.some 0)
    fun k IH ↦ IH.bind fun v ↦ fBoundCore L R (q.1, v + 1, k)

private lemma partrec_seqFCore (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {R : ℕ × ℕ → ℕ → Bool} (hR : Primrec₂ R) :
    Partrec (seqFCore L R) := by
  have hstep : Partrec₂ fun (q : ℕ × ℕ) (p : ℕ × ℕ) ↦ fBoundCore L R (q.1, p.2 + 1, p.1) :=
    ((partrec_fBoundCore L hR).comp
      ((Computable.fst.comp Computable.fst).pair
        ((Computable.succ.comp (Computable.snd.comp Computable.snd)).pair
          (Computable.fst.comp Computable.snd)))).to₂
  exact Partrec.nat_rec Computable.snd (Computable.const 0).partrec hstep

private lemma exists_seqFCode (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] :
    ∃ (R : ℕ × ℕ → ℕ → Bool) (codeF : Code),
      Primrec₂ R ∧
      (∀ u c, (indexedTheory L u).consequenceCodes c ↔ ∃ s, R (u, c) s = true) ∧
      (∀ u k, codeF.eval (Nat.pair u k) = seqFCore L R (u, k)) := by
  have hcons : REPred fun p : ℕ × ℕ ↦ (indexedTheory L p.1).consequenceCodes p.2 :=
    Theory.rePred_consequenceCodes_family (rePred_indexedTheory_codes L)
  obtain ⟨R, hR, hR_spec⟩ := rePred_iff_exists_primrec₂_bool.1 hcons
  have hpart : Nat.Partrec (fun n : ℕ ↦ seqFCore L R n.unpair) :=
    Partrec.nat_iff.1 ((partrec_seqFCore L hR).comp Computable.unpair)
  obtain ⟨codeF, hcodeF⟩ := Code.exists_code.1 hpart
  refine ⟨R, codeF, hR, fun u c ↦ hR_spec (u, c), fun u k ↦ ?_⟩
  rw [congrFun hcodeF _, Nat.unpair_pair]

private lemma exists_seqFun_of_essUndec (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {R : ℕ × ℕ → ℕ → Bool} {codeF : Code}
    (hR_spec : ∀ u c, (indexedTheory L u).consequenceCodes c ↔ ∃ s, R (u, c) s = true)
    (hcodeF : ∀ u k, codeF.eval (Nat.pair u k) = seqFCore L R (u, k))
    {u : ℕ} (hess : (indexedTheory L u).IsEssentiallyUndecidable) :
    ∃ F : ℕ → ℕ, F 0 = 0 ∧ StrictMono F ∧
      (∀ k, F k ∈ codeF.eval (Nat.pair u k)) ∧
      (∀ k, ∀ j < 2 ^ (F k + 1), ∃ p ∈ pBoundCore L R (packQ u (F k + 1) k j), p ≤ F (k + 1)) := by
  have hall : ∀ k, ∃ v : ℕ, v ∈ seqFCore L R (u, k) := by
    intro k; induction k with
    | zero => exact ⟨0, by simp [seqFCore]⟩
    | succ k ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨m, hm, -, -⟩ := fBoundCore_spec L hR_spec hess (v + 1) k
      exact ⟨m, Part.mem_bind_iff.2 ⟨v, hv, hm⟩⟩
  choose F hF using hall
  have hF0 : F 0 = 0 := Part.mem_unique (hF 0) (by simp [seqFCore])
  have hstep : ∀ k, F k + 1 ≤ F (k + 1) ∧
      ∀ j < 2 ^ (F k + 1), ∃ p ∈ pBoundCore L R (packQ u (F k + 1) k j), p ≤ F (k + 1) := by
    intro k
    obtain ⟨m, hm, hle, hpb⟩ := fBoundCore_spec L hR_spec hess (F k + 1) k
    have hmem : m ∈ seqFCore L R (u, k + 1) :=
      Part.mem_bind_iff.2 ⟨F k, hF k, hm⟩
    have hmeq : m = F (k + 1) := Part.mem_unique hmem (hF (k + 1))
    subst hmeq
    exact ⟨hle, hpb⟩
  refine ⟨F, hF0, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (hstep k).1, fun k ↦ (hcodeF u k).symm ▸ hF k, fun k ↦ (hstep k).2⟩

private lemma exists_supersmurf_decider (codeF : Code) :
    ∃ decCode : ℕ → Code, Computable decCode ∧
      ∀ {u : ℕ} {F : ℕ → ℕ}, StrictMono F → (∀ k, F k ∈ codeF.eval (Nat.pair u k)) →
        ∀ x : ℕ, (decCode u).eval x =
          Part.some (@decide (x ∈ Set.range F) (Classical.propDecidable _) |>.toNat) := by
  classical
  let search : ℕ × ℕ →. Bool := fun p ↦
    Nat.rec (motive := fun _ ↦ Part Bool) (Part.some false)
      (fun k IH ↦ IH.bind fun b ↦
        if b then Part.some true
        else (codeF.eval (Nat.pair p.1 k)).map fun v ↦ decide (v = p.2))
      (p.2 + 1)
  have hsearch : Partrec search := by
    have hlen : Computable fun p : ℕ × ℕ ↦ p.2 + 1 := Computable.succ.comp Computable.snd
    have heval : Partrec fun z : (ℕ × ℕ) × (ℕ × Bool) ↦
        (codeF.eval (Nat.pair z.1.1 z.2.1)).map fun v ↦ decide (v = z.1.2) :=
      (Code.eval_part.comp (Computable.const codeF)
        (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp Computable.snd))).map
        (Primrec.eq.decide.to_comp.comp Computable.snd
          (Computable.snd.comp (Computable.fst.comp Computable.fst))).to₂
    have hopt : Computable fun z : (ℕ × ℕ) × (ℕ × Bool) ↦
        if z.2.2 then none else some () :=
      (Computable.cond (Computable.snd.comp Computable.snd)
        (Computable.const none) (Computable.const (some ()))).of_eq fun z ↦ by
        cases z.2.2 <;> rfl
    have hstep : Partrec₂ fun (p : ℕ × ℕ) (q : ℕ × Bool) ↦
        if q.2 then Part.some true
        else (codeF.eval (Nat.pair p.1 q.1)).map fun v ↦ decide (v = p.2) :=
      (Partrec.optionCasesOn_right hopt (Computable.const true)
        (heval.comp Computable.fst).to₂).of_eq fun z ↦ by
          cases h : z.2.2 <;> simp [h]
    exact Partrec.nat_rec hlen (Computable.const false).partrec hstep
  have htoNat : Computable₂ fun (_ : ℕ × ℕ) (b : Bool) ↦ b.toNat :=
    ((Computable.cond Computable.id (Computable.const (1 : ℕ)) (Computable.const 0)).comp
      Computable.snd).to₂.of_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl
  have hpart : Nat.Partrec fun n : ℕ ↦ (search n.unpair).map Bool.toNat :=
    Partrec.nat_iff.1 ((hsearch.map htoNat).comp Computable.unpair)
  obtain ⟨rawDec, hrawDec⟩ := Code.exists_code.1 hpart
  refine ⟨Code.curry rawDec,
    (Code.primrec₂_curry.comp (_root_.Primrec.const rawDec) _root_.Primrec.id).to_comp, ?_⟩
  intro u F hFmono hFeval x
  rw [Code.eval_curry, congrFun hrawDec _, Nat.unpair_pair]
  have hstepSpec : ∀ m ≤ x + 1,
      Nat.rec (motive := fun _ ↦ Part Bool) (Part.some false)
        (fun k IH ↦ IH.bind fun b ↦
          if b then Part.some true
          else (codeF.eval (Nat.pair u k)).map fun v ↦ decide (v = x)) m =
        Part.some (decide (∃ k < m, F k = x)) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      dsimp only
      rw [ih (Nat.le_of_lt hm), Part.bind_some]
      by_cases hprev : ∃ k < m, F k = x
      · have hprev' : ∃ k < m + 1, F k = x :=
          let ⟨k, hk, heq⟩ := hprev
          ⟨k, Nat.lt_succ_of_lt hk, heq⟩
        simp only [decide_eq_true hprev, decide_eq_true hprev', ↓reduceIte]
      · simp only [hprev, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [Part.eq_some_iff.2 (hFeval m), Part.map_some]
        congr 1; rw [decide_eq_decide]
        constructor
        · intro heq; exact ⟨m, Nat.lt_succ_self m, heq⟩
        · rintro ⟨k, hk, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
          · exact False.elim (hprev ⟨k, hlt, rfl⟩)
          · rfl
  have hfinal := hstepSpec (x + 1) le_rfl
  dsimp only [search] at *
  rw [hfinal, Part.map_some]
  congr 2
  rw [decide_eq_decide]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_, hk⟩⟩
  have hle : k ≤ F k := hFmono.id_le k
  omega

private lemma exists_consistent_conjBits_of_consistent (W : langEquiv.Theory)
    (hW : W.IsSatisfiable) (n : ℕ) :
    ∃ j < 2 ^ n, (W ∪ {conjBits n j}).IsSatisfiable := by
  obtain ⟨M⟩ := hW
  let v : ℕ → Bool := fun i ↦ @decide ((↑M : Type) ⊨ sentA i) (Classical.propDecidable _)
  obtain ⟨j, hjlt, hj⟩ := exists_mask_testBit_eq v n
  refine ⟨j, hjlt, ?_⟩
  have hcb : (↑M : Type) ⊨ conjBits n j := (realize_conjBits n j).2 fun i hi ↦ by
    rw [hj i hi]; simp [v]
  have hmod : (↑M : Type) ⊨ (W ∪ {conjBits n j}) :=
    Theory.model_union_iff.2 ⟨M.is_model, Theory.model_singleton_iff.2 hcb⟩
  exact ⟨@Theory.ModelType.mk _ _ (↑M) M.struc hmod M.nonempty'⟩

private lemma no_piecewiseInterprets_of_supersmurf {L : Language.{0, 0}} [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]
    {R : ℕ × ℕ → ℕ → Bool} {u : ℕ} {U : L.Theory}
    (hU_eq : U = indexedTheory L u) (hUess : U.IsEssentiallyUndecidable)
    (hR_spec : ∀ u' c, (indexedTheory L u').consequenceCodes c ↔ ∃ s, R (u', c) s = true)
    {F : ℕ → ℕ} (hFmono : StrictMono F)
    (hFstep : ∀ k, ∀ j < 2 ^ (F k + 1),
      ∃ p ∈ pBoundCore L R (packQ u (F k + 1) k j), p ≤ F (k + 1))
    {W : langEquiv.Theory} (hWsat : W.IsSatisfiable) (hWJX : IsJXTheory (Set.range F) W)
    (hWint : W.PiecewiseInterprets U) : False := by
  classical
  obtain ⟨I, hI⟩ := hWint
  have hI' : W.PiecewiseInterpretsVia (indexedTheory L u) I := hU_eq ▸ hI
  let nStar : ℕ := Encodable.encode I.toRaw
  have hdec : Encodable.decode (α := RawPiecewiseInterp) nStar = some I.toRaw :=
    Encodable.encodek I.toRaw
  have hWF : I.toRaw.WellFormed langEquiv L := I.wellFormed_toRaw
  obtain ⟨Φ, hΦX, hWiff⟩ := (isJXTheory_iff _ _).1 hWJX
  obtain ⟨jStar, hjStarLt, hWcbSat⟩ := exists_consistent_conjBits_of_consistent W hWsat
    (F nStar + 1)
  obtain ⟨pStar, hpStarMem, hpStarSpec⟩ :=
    pBoundCore_dom_and_spec L hR_spec (hU_eq ▸ hUess) (F nStar + 1) nStar jStar
  obtain ⟨p', hp'Mem, hp'Le⟩ := hFstep nStar jStar hjStarLt
  have hpEq : pStar = p' := Part.mem_unique hpStarMem hp'Mem
  subst hpEq
  obtain ⟨θ, hWθ, hnotJ, e, _, hequiv, heBound⟩ := hpStarSpec I.toRaw hWF hdec
  have hWθ_mod : W ⊨ᵇ θ := hWθ W (I.toInterp_toRaw.symm ▸ hI')
  have hnotImp : ¬ (theoryJ ⊨ᵇ (conjBits (F nStar + 1) jStar ⟹ e.toSentence)) := by
    intro himp
    apply hnotJ
    rw [Theory.models_sentence_iff]
    intro M
    have hMJ : (↑M : Type) ⊨ theoryJ := M.is_model.mono (Set.subset_insert _ _)
    have hMcb : (↑M : Type) ⊨ conjBits (F nStar + 1) jStar :=
      M.is_model.realize_of_mem _ (Set.mem_insert _ _)
    have hMe : (↑M : Type) ⊨ e.toSentence := ((Sentence.realize_imp (↑M)).1
      (himp.realize_sentence (@Theory.ModelType.mk _ _ (↑M) M.struc hMJ M.nonempty'))) hMcb
    have hMeq := (Sentence.realize_iff (↑M)).1
      (hequiv.realize_sentence (@Theory.ModelType.mk _ _ (↑M) M.struc hMJ M.nonempty'))
    exact hMeq.2 hMe
  rw [theoryJ_models_conjBits_imp_iff] at hnotImp
  push Not at hnotImp
  obtain ⟨v, hv, hev⟩ := hnotImp
  obtain ⟨M₀⟩ := hWcbSat
  have hM₀W : (↑M₀ : Type) ⊨ W := M₀.is_model.mono Set.subset_union_left
  have hM₀cb : (↑M₀ : Type) ⊨ conjBits (F nStar + 1) jStar :=
    M₀.is_model.realize_of_mem _ (Set.mem_union_right _ rfl)
  let S₀ : Set ℕ := { s | (↑M₀ : Type) ⊨ sentA s }
  let S' : Set ℕ := { s | if F nStar < s ∧ s < F (nStar + 1) then v s = true else s ∈ S₀ }
  have hM'W : JaniczakCarrier S' ⊨ W := by
    refine (hWiff (JaniczakCarrier S')).2 ⟨janiczakCarrier_models_theoryJ S', fun g hg ↦ ?_⟩
    have hMg : (↑M₀ : Type) ⊨ g.toSentence := ((hWiff (↑M₀)).1 hM₀W).2 g hg
    rw [eval_toSentence_iff S' (janiczakCarrier_realize_sentA_iff S') g]
    rw [eval_toSentence_iff S₀ (fun _ ↦ Iff.rfl) g] at hMg
    rw [← hMg]
    refine eval_congr_atoms fun s hs ↦ ?_
    obtain ⟨k, rfl⟩ := hΦX g hg s hs
    have hnotBetween : ¬ (F nStar < F k ∧ F k < F (nStar + 1)) := by
      rintro ⟨hlt₁, hlt₂⟩
      have hkgt : nStar < k := hFmono.lt_iff_lt.1 hlt₁
      have hle : F (nStar + 1) ≤ F k := hFmono.monotone hkgt
      omega
    simp [S', S₀, hnotBetween]
  have hM'θ : JaniczakCarrier S' ⊨ θ :=
    hWθ_mod.realize_sentence (@Theory.ModelType.mk _ _ (JaniczakCarrier S') _ hM'W inferInstance)
  have hM'e : JaniczakCarrier S' ⊨ e.toSentence := by
    have _ := janiczakCarrier_models_theoryJ S'
    exact ((Sentence.realize_iff (JaniczakCarrier S')).1
      (hequiv.realize_sentence (JaniczakCarrier S'))).1 hM'θ
  rw [eval_toSentence_iff S' (janiczakCarrier_realize_sentA_iff S') e] at hM'e
  have hagree : ∀ s < e.bound,
      @decide (s ∈ S') (Classical.propDecidable _) = v s := fun s hs ↦ by
    have hsLt : s < F (nStar + 1) := lt_of_lt_of_le hs (heBound.symm ▸ hp'Le)
    rw [Bool.eq_iff_iff, @decide_eq_true_eq (s ∈ S') (Classical.propDecidable _)]
    by_cases hgt : F nStar < s
    · simp [S', hgt, hsLt]
    · have hlt : s < F nStar + 1 := by omega
      have hcb := (realize_conjBits (F nStar + 1) jStar).1 hM₀cb s hlt
      have hS₀ : s ∈ S₀ ↔ (↑M₀ : Type) ⊨ sentA s := Iff.rfl
      have hS' : s ∈ S' ↔ s ∈ S₀ := by
        simp [S', show ¬ (F nStar < s ∧ s < F (nStar + 1)) from fun h ↦ hgt h.1]
      rw [hS', hS₀, hcb, hv s hlt]
  rw [e.eval_congr_lt hagree] at hM'e
  exact hev hM'e

private lemma supersmurf_core (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] :
    ∃ (codeF : Code) (decCode : ℕ → Code), Computable decCode ∧
      ∀ (u : ℕ) (U : L.Theory),
        (∀ σ : L.Sentence, σ ∈ U ↔ encodeSentence σ ∈ (Denumerable.ofNat Code u).domSet) →
        U.IsEssentiallyUndecidable →
        ∃ F : ℕ → ℕ, F 0 = 0 ∧ StrictMono F ∧
          (∀ k, F k ∈ codeF.eval (Nat.pair u k)) ∧
          (∀ x, (decCode u).eval x =
            Part.some (@decide (x ∈ Set.range F) (Classical.propDecidable _) |>.toNat)) ∧
          ComputablePred (· ∈ Set.range F) ∧
          ∀ W : langEquiv.Theory, W.IsSatisfiable → IsJXTheory (Set.range F) W →
            ¬ W.PiecewiseInterprets U := by
  classical
  obtain ⟨R, codeF, _, hR_spec, hcodeF⟩ := exists_seqFCode L
  obtain ⟨decCode, hdecComp, hdecSpec⟩ := exists_supersmurf_decider codeF
  refine ⟨codeF, decCode, hdecComp, fun u U hU hUess ↦ ?_⟩
  have hU_eq : U = indexedTheory L u := Set.ext hU
  obtain ⟨F, hF0, hFmono, hFeval, hFstep⟩ :=
    exists_seqFun_of_essUndec L hR_spec hcodeF (hU_eq ▸ hUess)
  have hdecF := hdecSpec hFmono hFeval
  have hcompPred : ComputablePred (· ∈ Set.range F) := by
    refine Computable.computablePred (p := fun x ↦ x ∈ Set.range F) ?_
    have hcompEval : Computable fun x : ℕ ↦
        (@decide (x ∈ Set.range F) (Classical.propDecidable _)).toNat :=
      (Code.eval_part.comp (Computable.const (decCode u)) Computable.id).of_eq
        fun x ↦ hdecF x
    exact (Primrec.eq.decide.to_comp.comp hcompEval (Computable.const 1)).of_eq fun x ↦ by
      by_cases hx : x ∈ Set.range F <;> simp [hx]
  exact ⟨F, hF0, hFmono, hFeval, hdecF, hcompPred, fun W hWsat hWJX hWint ↦
    no_piecewiseInterprets_of_supersmurf hU_eq hUess hR_spec hFmono hFstep hWsat hWJX hWint⟩

/-- **Theorem `\ref{supersmurf}`**: for every computable finite signature `L`, there is a computable
compiler `decCode : ℕ → Code` taking any RE index `u` of an essentially undecidable `L`-theory
`U` to a decider for a computable set `X : Set ℕ` such that no consistent `J, X`-theory
piecewise-interprets `U`. -/
theorem supersmurf (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] :
    ∃ decCode : ℕ → Code, Computable decCode ∧
      ∀ (u : ℕ) (U : L.Theory),
        (∀ σ : L.Sentence, σ ∈ U ↔ encodeSentence σ ∈ (Denumerable.ofNat Code u).domSet) →
        U.IsEssentiallyUndecidable →
        let X : Set ℕ := { x | (decCode u).eval x = Part.some 1 }
        (∀ x, (x ∈ X → (decCode u).eval x = Part.some 1) ∧
          (x ∉ X → (decCode u).eval x = Part.some 0)) ∧
          ComputablePred (· ∈ X) ∧
          ∀ W : langEquiv.Theory, W.IsSatisfiable → IsJXTheory X W → ¬ W.PiecewiseInterprets U := by
  classical
  obtain ⟨_, decCode, hdecComp, hspec⟩ := supersmurf_core L
  refine ⟨decCode, hdecComp, fun u U hU hUess ↦ ?_⟩
  obtain ⟨F, _, _, _, hdecF, hcompPred, hno⟩ := hspec u U hU hUess
  have hXeq : { x | (decCode u).eval x = Part.some 1 } = Set.range F := by
    ext x
    rw [Set.mem_ofPred_eq, hdecF x, Part.some_inj]
    by_cases hx : x ∈ Set.range F <;> simp [hx]
  dsimp only
  rw [hXeq]
  refine ⟨fun x ↦ ⟨fun hx ↦ by simp [hdecF x, hx], fun hx ↦ by simp [hdecF x, hx]⟩,
    hcompPred, hno⟩

private lemma computablyInseparable_image {F : ℕ → ℕ} (hFcomp : Computable F)
    (hFinj : Function.Injective F) {Y₀ Z₀ : Set ℕ} (hsep : Y₀.ComputablyInseparable Z₀) :
    (F '' Y₀).ComputablyInseparable (F '' Z₀) := by
  refine ⟨Set.disjoint_image_of_injective hFinj hsep.disjoint, fun D hD hFD ↦ ?_⟩
  have hpre : ComputablePred fun k ↦ k ∈ F ⁻¹' D :=
    ComputablePred.computable_of_manyOneReducible ⟨F, hFcomp, fun _ ↦ Iff.rfl⟩ hD
  have hsub : Y₀ ⊆ F ⁻¹' D := fun k hk ↦ hFD ⟨k, hk, rfl⟩
  obtain ⟨k, hkD, hkZ⟩ := hsep.inter_nonempty (F ⁻¹' D) hpre hsub
  exact ⟨F k, hkD, ⟨k, hkZ, rfl⟩⟩

private lemma isJXTheory_janiczExt {X B C : Set ℕ} (hBX : B ⊆ X) (hCX : C ⊆ X) :
    IsJXTheory X (janiczExt B C) := by
  let Φ : Set JaniczakBoolExpr :=
    (JaniczakBoolExpr.atom '' B) ∪ ((fun i ↦ (JaniczakBoolExpr.atom i).imp .bot) '' C)
  refine ⟨Φ, ?_, fun M _ ↦ ?_⟩
  · rintro e (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) s hs
    · simp only [JaniczakBoolExpr.atoms_atom, Finset.mem_singleton] at hs
      exact hs ▸ hBX hi
    · simp only [JaniczakBoolExpr.atoms_imp, JaniczakBoolExpr.atoms_atom,
        JaniczakBoolExpr.atoms_bot, Finset.union_empty, Finset.mem_singleton] at hs
      exact hs ▸ hCX hi
  · rw [model_janiczExt_iff]
    constructor
    · rintro ⟨hMJ, hMB, hMC⟩
      refine ⟨hMJ, ?_⟩
      rintro e (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · simpa [JaniczakBoolExpr.toSentence_atom] using hMB i hi
      · rw [JaniczakBoolExpr.toSentence_imp, JaniczakBoolExpr.toSentence_atom,
          JaniczakBoolExpr.toSentence_bot, Sentence.realize_imp]
        intro ha
        exact (realize_bot_iff_false M).2 (hMC i hi ha)
    · rintro ⟨hMJ, hMΦ⟩
      refine ⟨hMJ, fun i hi ↦ ?_, fun i hi ha ↦ ?_⟩
      · have h1 := hMΦ (.atom i) (Or.inl ⟨i, hi, rfl⟩)
        simpa [JaniczakBoolExpr.toSentence_atom] using h1
      · have h2 := hMΦ ((JaniczakBoolExpr.atom i).imp .bot) (Or.inr ⟨i, hi, rfl⟩)
        rw [JaniczakBoolExpr.toSentence_imp, JaniczakBoolExpr.toSentence_atom,
          JaniczakBoolExpr.toSentence_bot, Sentence.realize_imp] at h2
        exact (realize_bot_iff_false M).1 (h2 ha)

private noncomputable def aanzBranch0 (RJ : ℕ → ℕ → Bool) (q w : ℕ) : Option Unit :=
  if RJ q.unpair.2 w.unpair.2 then some () else none

private lemma computable₂_aanzBranch0 {RJ : ℕ → ℕ → Bool} (hRJ : Primrec₂ RJ) :
    Computable₂ (aanzBranch0 RJ) :=
  (Computable.cond
    (hRJ.to_comp.comp
      (Computable.snd.comp (Computable.unpair.comp Computable.fst))
      (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
    (Computable.const (some ())) (Computable.const none)).to₂.of_eq fun _ ↦ by simp [aanzBranch0]

private noncomputable def aanzBranchLit (codeF c₀ : Code) (target : ℕ → ℕ) (q w : ℕ) :
    Option Unit :=
  let k := w.unpair.2.unpair.1
  let b := w.unpair.2.unpair.2
  let mOpt := Code.evaln b codeF (Nat.pair q.unpair.1 k)
  let sOpt := Code.evaln b c₀ k
  if mOpt.isSome && sOpt.isSome && decide (q.unpair.2 = target (mOpt.getD 0))
  then some () else none

private lemma computable₂_aanzBranchLit (codeF c₀ : Code) {target : ℕ → ℕ}
    (htarget : Primrec target) : Computable₂ (aanzBranchLit codeF c₀ target) := by
  have hu : Computable fun z : ℕ × ℕ ↦ z.1.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.fst)
  have hc : Computable fun z : ℕ × ℕ ↦ z.1.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.fst)
  have hk : Computable fun z : ℕ × ℕ ↦ z.2.unpair.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp
      (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
  have hb : Computable fun z : ℕ × ℕ ↦ z.2.unpair.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp
      (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
  have hm := (Code.primrec_evaln.to_comp.comp
    ((hb.pair (Computable.const codeF)).pair (Primrec₂.natPair.to_comp.comp hu hk))).of_eq
    fun _ ↦ rfl
  have hs := (Code.primrec_evaln.to_comp.comp ((hb.pair (Computable.const c₀)).pair hk)).of_eq
    fun _ ↦ rfl
  have his : Primrec fun o : Option ℕ ↦ o.isSome :=
    (Primrec.option_casesOn Primrec.id (Primrec.const false) (Primrec.const true).to₂).of_eq
      fun o ↦ by cases o <;> rfl
  have hsent := (htarget.to_comp.comp
    (Primrec.option_getD.to_comp.comp hm (Computable.const 0))).of_eq fun _ ↦ rfl
  have hpred := Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (his.to_comp.comp hm) (his.to_comp.comp hs))
    ((Primrec.eq (α := ℕ)).decide.to_comp.comp hc hsent)
  exact (Computable.cond hpred (Computable.const (some ()))
    (Computable.const none)).to₂.of_eq fun _ ↦ by
    simp only [aanzBranchLit, Bool.cond_eq_ite]

private noncomputable def aanzStep (RJ : ℕ → ℕ → Bool) (codeF cY₀ cZ₀ : Code)
    (q w : ℕ) : Option Unit :=
  if w.unpair.1 = 0 then aanzBranch0 RJ q w
  else if w.unpair.1 = 1 then aanzBranchLit codeF cY₀ (fun m ↦ encodeSentence (sentA m)) q w
  else if w.unpair.1 = 2 then
    aanzBranchLit codeF cZ₀ (fun m ↦ negCode (encodeSentence (sentA m))) q w
  else none

private lemma computable₂_aanzStep {RJ : ℕ → ℕ → Bool} (hRJ : Primrec₂ RJ)
    (codeF cY₀ cZ₀ : Code) : Computable₂ (aanzStep RJ codeF cY₀ cZ₀) := by
  have htag : Computable fun z : ℕ × ℕ ↦ z.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  exact (Computable.cond ((Primrec.eq (α := ℕ)).decide.to_comp.comp htag (Computable.const 0))
    (computable₂_aanzBranch0 hRJ)
    (Computable.cond ((Primrec.eq (α := ℕ)).decide.to_comp.comp htag (Computable.const 1))
      (computable₂_aanzBranchLit codeF cY₀ primrec_encodeSentence_sentA)
      (Computable.cond ((Primrec.eq (α := ℕ)).decide.to_comp.comp htag (Computable.const 2))
        (computable₂_aanzBranchLit codeF cZ₀ (primrec_negCode.comp primrec_encodeSentence_sentA))
        (Computable.const none)))).to₂.of_eq fun _ ↦ by
    simp only [aanzStep, Bool.cond_eq_ite, decide_eq_true_eq]

private lemma aanzStep_mem_dom_iff {RJ : ℕ → ℕ → Bool}
    (hRJ : ∀ c, theoryCodes langEquiv theoryJ c ↔ ∃ s, RJ c s = true)
    {codeF cY₀ cZ₀ : Code} {u : ℕ} {F : ℕ → ℕ} (hFeval : ∀ k, F k ∈ codeF.eval (Nat.pair u k))
    (c : ℕ) :
    (∃ w, (aanzStep RJ codeF cY₀ cZ₀ (Nat.pair u c) w).isSome) ↔
      theoryCodes langEquiv (janiczExt (F '' cY₀.domSet) (F '' cZ₀.domSet)) c := by
  have hneg : ∀ m, negCode (encodeSentence (sentA m)) = encodeSentence (∼(sentA m)) := fun m ↦ by
    change negCode (encodeBoundedFormula (sentA m)) = encodeBoundedFormula (sentA m).not
    exact encodeBoundedFormula_not (sentA m)
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨_, hwu⟩ := Option.isSome_iff_exists.1 hw
    simp only [aanzStep] at hwu
    split_ifs at hwu with h0 h1 h2
    · simp only [aanzBranch0, Nat.unpair_pair] at hwu
      split_ifs at hwu with hJ
      obtain ⟨σ, hσJ, rfl⟩ := (theoryCodes_iff theoryJ c).1 ((hRJ c).2 ⟨w.unpair.2, hJ⟩)
      exact ⟨σ, Or.inl (Or.inl hσJ), rfl⟩
    · simp only [aanzBranchLit, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq] at hwu
      split_ifs at hwu with hc
      rcases hc with ⟨⟨hmIs, hyIs⟩, hcEq⟩
      obtain ⟨m, hF⟩ := Option.isSome_iff_exists.1 hmIs
      obtain ⟨y, hY⟩ := Option.isSome_iff_exists.1 hyIs
      have hm : m = F w.unpair.2.unpair.1 :=
        Part.mem_unique (Code.evaln_sound hF) (hFeval w.unpair.2.unpair.1)
      have hk : w.unpair.2.unpair.1 ∈ cY₀.domSet (α := ℕ) :=
        Code.mem_domSet.2 (Part.dom_iff_mem.2 ⟨y, Code.evaln_sound hY⟩)
      have hget : (Code.evaln w.unpair.2.unpair.2 codeF
          (Nat.pair u w.unpair.2.unpair.1)).getD 0 = m := by simp [hF]
      rw [hget] at hcEq
      exact ⟨sentA m, Or.inl (Or.inr ⟨m, ⟨w.unpair.2.unpair.1, hk, hm.symm⟩, rfl⟩), hcEq.symm⟩
    · simp only [aanzBranchLit, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq] at hwu
      split_ifs at hwu with hc
      rcases hc with ⟨⟨hmIs, hzIs⟩, hcEq⟩
      obtain ⟨m, hF⟩ := Option.isSome_iff_exists.1 hmIs
      obtain ⟨z, hZ⟩ := Option.isSome_iff_exists.1 hzIs
      have hm : m = F w.unpair.2.unpair.1 :=
        Part.mem_unique (Code.evaln_sound hF) (hFeval w.unpair.2.unpair.1)
      have hk : w.unpair.2.unpair.1 ∈ cZ₀.domSet (α := ℕ) :=
        Code.mem_domSet.2 (Part.dom_iff_mem.2 ⟨z, Code.evaln_sound hZ⟩)
      have hget : (Code.evaln w.unpair.2.unpair.2 codeF
          (Nat.pair u w.unpair.2.unpair.1)).getD 0 = m := by simp [hF]
      rw [hget, hneg] at hcEq
      exact ⟨∼(sentA m), Or.inr ⟨m, ⟨w.unpair.2.unpair.1, hk, hm.symm⟩, rfl⟩, hcEq.symm⟩
  · rintro ⟨σ, (hσJ | ⟨m, ⟨k, hk, rfl⟩, rfl⟩) | ⟨m, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
    · obtain ⟨s, hs⟩ := (hRJ (encodeSentence σ)).1 ⟨σ, hσJ, rfl⟩
      exact ⟨Nat.pair 0 s, by simp [aanzStep, aanzBranch0, hs]⟩
    · obtain ⟨b₁, hb₁⟩ := Code.evaln_complete.1 (hFeval k)
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 (Code.mem_domSet.1 hk)
      obtain ⟨b₂, hb₂⟩ := Code.evaln_complete.1 hy
      let b := max b₁ b₂
      have hb₁' : Code.evaln b codeF (Nat.pair u k) = some (F k) :=
        Code.evaln_mono (le_max_left _ _) hb₁
      have hb₂' : Code.evaln b cY₀ k = some y := Code.evaln_mono (le_max_right _ _) hb₂
      exact ⟨Nat.pair 1 (Nat.pair k b),
        by simp [aanzStep, aanzBranchLit, hb₁', hb₂']⟩
    · obtain ⟨b₁, hb₁⟩ := Code.evaln_complete.1 (hFeval k)
      obtain ⟨z, hz⟩ := Part.dom_iff_mem.1 (Code.mem_domSet.1 hk)
      obtain ⟨b₂, hb₂⟩ := Code.evaln_complete.1 hz
      let b := max b₁ b₂
      have hb₁' : Code.evaln b codeF (Nat.pair u k) = some (F k) :=
        Code.evaln_mono (le_max_left _ _) hb₁
      have hb₂' : Code.evaln b cZ₀ k = some z := Code.evaln_mono (le_max_right _ _) hb₂
      exact ⟨Nat.pair 2 (Nat.pair k b),
        by simp [aanzStep, aanzBranchLit, hb₁', hb₂', hneg]⟩

private lemma rePred_image_computable {F : ℕ → ℕ} (hF : Computable F) {S : Set ℕ}
    (hS : REPred (· ∈ S)) : REPred (· ∈ F '' S) := by
  obtain ⟨cS, hcS⟩ := Code.rePred_iff_exists_domSet.1 hS
  let step : ℕ → ℕ → Option Unit := fun k w ↦
    if (Code.evaln w.unpair.2 cS w.unpair.1).isSome && decide (F w.unpair.1 = k)
    then some () else none
  have hi : Computable fun z : ℕ × ℕ ↦ z.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hb : Computable fun z : ℕ × ℕ ↦ z.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have his : Primrec fun o : Option ℕ ↦ o.isSome :=
    (Primrec.option_casesOn Primrec.id (Primrec.const false) (Primrec.const true).to₂).of_eq
      fun o ↦ by cases o <;> rfl
  have hev : Computable fun z : ℕ × ℕ ↦ (Code.evaln z.2.unpair.2 cS z.2.unpair.1).isSome :=
    his.to_comp.comp (Code.primrec_evaln.to_comp.comp ((hb.pair (Computable.const cS)).pair hi))
  have heq : Computable fun z : ℕ × ℕ ↦ decide (F z.2.unpair.1 = z.1) :=
    (Primrec.eq (α := ℕ)).decide.to_comp.comp (hF.comp hi) Computable.fst
  have hstep : Computable₂ step :=
    (Computable.cond (Primrec.and.to_comp.comp hev heq)
      (Computable.const (some ())) (Computable.const none)).to₂.of_eq fun ⟨k, w⟩ ↦ by
        simp [step]
  refine (Partrec.rfindOpt hstep).dom_re.of_eq fun k ↦ ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨w, _, hw⟩
    simp only [step] at hw
    split_ifs at hw with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hc.1
      refine ⟨w.unpair.1, ?_, hc.2⟩
      rw [← hcS, Code.mem_domSet]
      exact Part.dom_iff_mem.2 ⟨y, Code.evaln_sound hy⟩
    · cases hw
  · rintro ⟨i, hiS, rfl⟩
    rw [← hcS, Code.mem_domSet] at hiS
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hiS
    obtain ⟨b, hb⟩ := Code.evaln_complete.1 hy
    rw [Encodable.encode_nat, Option.mem_def] at hb
    refine ⟨Nat.pair i b, (), ?_⟩
    simp only [step, Nat.unpair_pair, hb, Option.isSome_some, Bool.true_and, decide_true,
      ↓reduceIte, Option.mem_def]

/-- **Theorem `\ref{aanzienlijkesmurf}`**: for every computable finite signature `L`, there is a
computable compiler `wCode : ℕ → Code` taking any RE index `u` of an essentially undecidable
`L`-theory `U` to an RE index of an essentially undecidable RE `langEquiv`-theory `W` that does not
piecewise-interpret `U`. -/
theorem aanzienlijkesmurf (L : Language.{0, 0}) [ComputableLanguage L]
    [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] :
    ∃ wCode : ℕ → Code, Computable wCode ∧
      ∀ (u : ℕ) (U : L.Theory),
        (∀ σ : L.Sentence, σ ∈ U ↔ encodeSentence σ ∈ (Denumerable.ofNat Code u).domSet) →
        U.IsEssentiallyUndecidable →
        let W : langEquiv.Theory :=
          { σ : langEquiv.Sentence | encodeSentence σ ∈ (wCode u).domSet }
        W.IsRE ∧ W.IsEssentiallyUndecidable ∧ ¬ W.PiecewiseInterprets U := by
  obtain ⟨codeF, _, _, hspec⟩ := supersmurf_core L
  obtain ⟨Y₀, Z₀, hY₀, hZ₀, hYZsep⟩ := TauCeti.exists_computablyInseparable_rePred
  obtain ⟨cY₀, hcY₀⟩ := Code.rePred_iff_exists_domSet.1 hY₀
  obtain ⟨cZ₀, hcZ₀⟩ := Code.rePred_iff_exists_domSet.1 hZ₀
  obtain ⟨RJ, hRJ_prim, hRJ_spec⟩ := rePred_iff_exists_primrec₂_bool.1 theoryJ_isRE
  have hpart : Nat.Partrec fun n : ℕ ↦
      (Nat.rfindOpt (aanzStep RJ codeF cY₀ cZ₀ n)).map fun _ ↦ (0 : ℕ) :=
    Partrec.nat_iff.1
      ((Partrec.rfindOpt (computable₂_aanzStep hRJ_prim codeF cY₀ cZ₀)).map
        (Computable.const (0 : ℕ)).to₂)
  obtain ⟨rawW, hrawW⟩ := Code.exists_code.1 hpart
  refine ⟨Code.curry rawW,
    (Code.primrec₂_curry.comp (_root_.Primrec.const rawW) _root_.Primrec.id).to_comp,
    fun u U hU hUess ↦ ?_⟩
  obtain ⟨F, _, hFmono, hFeval, _, _, hno⟩ := hspec u U hU hUess
  have hFcomp : Computable F :=
    (Code.eval_part.comp (Computable.const codeF)
      (Primrec₂.natPair.to_comp.comp (Computable.const u) Computable.id)).of_eq
      fun k ↦ Part.eq_some_iff.2 (hFeval k)
  have hsep : (F '' Y₀).ComputablyInseparable (F '' Z₀) :=
    computablyInseparable_image hFcomp hFmono.injective hYZsep
  have hdomEq : (Code.curry rawW u).domSet (α := ℕ) =
      { c | theoryCodes langEquiv (janiczExt (F '' Y₀) (F '' Z₀)) c } := by
    ext c
    rw [Code.mem_domSet, Encodable.encode_nat, Code.eval_curry, congrFun hrawW _]
    have hmapDom : ((Nat.rfindOpt (aanzStep RJ codeF cY₀ cZ₀ (Nat.pair u c))).map
        fun _ ↦ (0 : ℕ)).Dom ↔
        (Nat.rfindOpt (aanzStep RJ codeF cY₀ cZ₀ (Nat.pair u c))).Dom :=
      ⟨fun h ↦ by
        obtain ⟨_, hy⟩ := Part.dom_iff_mem.1 h
        obtain ⟨a, ha, _⟩ := (Part.mem_map_iff _).1 hy
        exact Part.dom_iff_mem.2 ⟨a, ha⟩,
       fun h ↦ by
        obtain ⟨a, ha⟩ := Part.dom_iff_mem.1 h
        exact Part.dom_iff_mem.2 ⟨0, (Part.mem_map_iff _).2 ⟨a, ha, rfl⟩⟩⟩
    have hs1 : (∃ n a, a ∈ aanzStep RJ codeF cY₀ cZ₀ (Nat.pair u c) n) ↔
        ∃ w, (aanzStep RJ codeF cY₀ cZ₀ (Nat.pair u c) w).isSome :=
      exists_congr fun _ ↦ Option.isSome_iff_exists.symm
    rw [hmapDom, Nat.rfindOpt_dom, hs1, Set.mem_ofPred_eq, ← hcY₀, ← hcZ₀]
    exact aanzStep_mem_dom_iff hRJ_spec hFeval c
  let W : langEquiv.Theory :=
    { σ : langEquiv.Sentence | encodeSentence σ ∈ (Code.curry rawW u).domSet }
  have hWeq : W = janiczExt (F '' Y₀) (F '' Z₀) := by
    ext σ
    change encodeSentence σ ∈ (Code.curry rawW u).domSet ↔ _
    rw [hdomEq, Set.mem_ofPred_eq, theoryCodes_encodeSentence_iff]
  have hWre : W.IsRE := by
    rw [Theory.isRE_iff, hWeq]
    exact isRE_janiczExt (rePred_image_computable hFcomp hY₀) (rePred_image_computable hFcomp hZ₀)
  have hWess : W.IsEssentiallyUndecidable := by
    rw [hWeq]
    exact isEssentiallyUndecidable_janiczExt_of_computablyInseparable hsep
  have hWJX : IsJXTheory (Set.range F) (janiczExt (F '' Y₀) (F '' Z₀)) :=
    isJXTheory_janiczExt (Set.image_subset_range _ _) (Set.image_subset_range _ _)
  refine ⟨hWre, hWess, ?_⟩
  change ¬ W.PiecewiseInterprets U
  rw [hWeq]
  exact hno _ (hWeq ▸ hWess.1) hWJX

/-- **Lemma `\ref{hulpsmurf}` (First Proof)**: there is no recursively enumerable essentially
undecidable theory over a computable finite signature that is the interpretability-minimum among all
such theories. -/
theorem hulpsmurf_first_proof :
    ¬ ∃ (L : Language.{0, 0}) (_ : ComputableLanguage L)
      (_ : Finite (Σ n, L.Functions n)) (_ : Finite (Σ n, L.Relations n)) (U : L.Theory),
      IsInterpretabilityMinimum
        (fun {_} _ _ _ T ↦ T.IsRE ∧ T.IsEssentiallyUndecidable) U := by
  rintro ⟨L, _, _, _, U, hmin⟩
  have hmin' := (isInterpretabilityMinimum_iff _ _).1 hmin
  have hreSet : REPred (· ∈ { c : ℕ | theoryCodes L U c }) := hmin'.1.1
  obtain ⟨cU, hcU⟩ := Code.rePred_iff_exists_domSet.1 hreSet
  let u := Encodable.encode cU
  have hUidx : ∀ σ : L.Sentence,
      σ ∈ U ↔ encodeSentence σ ∈ (Denumerable.ofNat Code u).domSet := fun σ ↦ by
    rw [Denumerable.ofNat_encode, hcU]
    exact (theoryCodes_encodeSentence_iff U σ).symm
  obtain ⟨wCode, _, hwSpec⟩ := aanzienlijkesmurf L
  obtain ⟨hWre, hWess, hWno⟩ := hwSpec u U hUidx hmin'.1.2
  exact hWno (hmin'.2 _ ⟨hWre, hWess⟩)

/-- **Theorem `\ref{grotesmurf}` (First Proof)**: there is no interpretability-minimal recursively
enumerable essentially undecidable theory over computable finite signatures. -/
theorem grotesmurf_first_proof :
    ¬ ∃ (L : Language.{0, 0}) (_ : ComputableLanguage L)
      (_ : Finite (Σ n, L.Functions n)) (_ : Finite (Σ n, L.Relations n)) (U : L.Theory),
      IsInterpretabilityMinimal
        (fun {_} _ _ _ T ↦ T.IsRE ∧ T.IsEssentiallyUndecidable) U :=
  fun h ↦ hulpsmurf_first_proof (exists_minimum_of_exists_minimal_re_essUndec h)

end FirstProof

end Papers.arxiv_2207_08174
