module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhiguang Zhao, "Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic
Modal Logic", arXiv:2210.02216, https://arxiv.org/abs/2210.02216. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_02216.CorrespondenceLanguage

/-!
# Pure First-Order Frame Translation and Universal Nominal Closure (Stage 3)

This module formalizes Stage 3 of $\mathsf{ALBA}$ from Section 7 of `arXiv:2210.02216`: translating
pure formulas, pure inequalities, and pure quasi-inequalities into the pure frame language
`fmFrameLang` (free of propositional predicate symbols), universally quantifying over all occurring
nominal individual variables to produce genuine first-order frame sentences `fmFrameLang.Sentence`,
and proving full frame-validity adequacy (`validOn_all_pureQuasi_iff_realize_frameSentence`).

## Main declarations

- `Papers.arxiv_2210_02216.Formula.pureFrameTranslation`,
  `Papers.arxiv_2210_02216.Inequality.pureFrameTranslation`,
  `Papers.arxiv_2210_02216.QuasiInequality.pureFrameTranslation`: pure refined regular open
  translation into `fmFrameLang`.
- `Papers.arxiv_2210_02216.Formula.realize_pureFrameTranslation_iff`,
  `Papers.arxiv_2210_02216.QuasiInequality.globallyTrue_iff_realize_pureFrameTranslation`:
  Tarskian adequacy of the pure frame translation on `F.toFirstOrderStructure`.
- `Papers.arxiv_2210_02216.foUnivClose`, `Papers.arxiv_2210_02216.realize_foUnivClose`:
  universal closure of a bounded first-order formula over all free variables into an `L.Sentence`.
- `Papers.arxiv_2210_02216.QuasiInequality.toFrameSentence`,
  `Papers.arxiv_2210_02216.pureQuasiListToFrameSentence`,
  `Papers.arxiv_2210_02216.QuasiInequality.validOn_iff_realize_toFrameSentence`,
  `Papers.arxiv_2210_02216.validOn_all_pureQuasi_iff_realize_frameSentence`: Stage 3 sentence
  construction and frame-validity adequacy for arbitrary modal FM frames (empty or nonempty).

## Source correspondence

All references are to `Bi_Relational.tex`:
- Section 7 Stage 3 (lines 579–583): `Formula.pureFrameTranslation`,
  `Inequality.pureFrameTranslation`, `QuasiInequality.pureFrameTranslation`, `foUnivClose`,
  `QuasiInequality.toFrameSentence`, `pureQuasiListToFrameSentence`,
  `QuasiInequality.validOn_iff_realize_toFrameSentence`, and
  `validOn_all_pureQuasi_iff_realize_frameSentence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02216

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Pure first-order frame translation (Stage 3 output) -/

section FrameTranslation

variable {P : Type u} {N : Type v}

/-- Pure refined regular open translation into `fmFrameLang` for pure formulas (where propositional
variables do not occur; on any unreachable `.prop _` branch it defaults to `⊥`). -/
def Formula.pureFrameTranslation :
    ∀ {n : ℕ}, Fin n → Formula P N → fmFrameLang.BoundedFormula N n
  | _, _, .prop _ => BoundedFormula.falsum
  | _, x, .bot => ∼(bvar x =' bvar x)
  | _, x, .top => bvar x =' bvar x
  | n, x, .nom i => ro12FrameFO x (fvar i =' bvar (Fin.last n))
  | _, x, .and φ ψ => φ.pureFrameTranslation x ⊓ ψ.pureFrameTranslation x
  | n, x, .or φ ψ =>
      let y : Fin (n + 1) := Fin.last n
      let z : Fin (n + 2) := Fin.last (n + 1)
      (fmFrameRelAtom .le1 (bvar x.castSucc) (bvar y) ⟹
        (fmFrameRelAtom .le2 (bvar y.castSucc) (bvar z) ⊓
          (φ.pureFrameTranslation z ⊔ ψ.pureFrameTranslation z)).ex).all
  | n, x, .imp φ ψ =>
      let y : Fin (n + 1) := Fin.last n
      (fmFrameRelAtom .le1 (bvar x.castSucc) (bvar y) ⟹
        (φ.pureFrameTranslation y ⟹ ψ.pureFrameTranslation y)).all
  | n, x, .box φ =>
      let y : Fin (n + 1) := Fin.last n
      (fmFrameRelAtom .acc (bvar x.castSucc) (bvar y) ⟹ φ.pureFrameTranslation y).all
  | n, x, .blackDia φ =>
      let z' : Fin (n + 1) := Fin.last n
      let y : Fin (n + 2) := Fin.last (n + 1)
      ro12FrameFO x ((fmFrameRelAtom .acc (bvar y) (bvar z'.castSucc) ⊓
        φ.pureFrameTranslation y).ex)

@[simp] lemma Formula.pureFrameTranslation_prop {n : ℕ} (x : Fin n) (p : P) :
    (Formula.prop p : Formula P N).pureFrameTranslation x = BoundedFormula.falsum := by rfl
@[simp] lemma Formula.pureFrameTranslation_bot {n : ℕ} (x : Fin n) :
    (Formula.bot : Formula P N).pureFrameTranslation x = ∼(bvar x =' bvar x) := by rfl
@[simp] lemma Formula.pureFrameTranslation_top {n : ℕ} (x : Fin n) :
    (Formula.top : Formula P N).pureFrameTranslation x = (bvar x =' bvar x) := by rfl
@[simp] lemma Formula.pureFrameTranslation_nom {n : ℕ} (x : Fin n) (i : N) :
    (Formula.nom i : Formula P N).pureFrameTranslation x =
      ro12FrameFO x (fvar i =' bvar (Fin.last n)) := by rfl
@[simp] lemma Formula.pureFrameTranslation_and {n : ℕ} (x : Fin n) (φ ψ : Formula P N) :
    (φ.and ψ).pureFrameTranslation x =
      φ.pureFrameTranslation x ⊓ ψ.pureFrameTranslation x := by rfl
@[simp] lemma Formula.pureFrameTranslation_or {n : ℕ} (x : Fin n) (φ ψ : Formula P N) :
    (φ.or ψ).pureFrameTranslation x =
      (fmFrameRelAtom .le1 (bvar x.castSucc) (bvar (Fin.last n)) ⟹
        (fmFrameRelAtom .le2 (bvar (Fin.last n).castSucc) (bvar (Fin.last (n + 1))) ⊓
          (φ.pureFrameTranslation (Fin.last (n + 1)) ⊔
            ψ.pureFrameTranslation (Fin.last (n + 1)))).ex).all := by rfl
@[simp] lemma Formula.pureFrameTranslation_imp {n : ℕ} (x : Fin n) (φ ψ : Formula P N) :
    (φ.imp ψ).pureFrameTranslation x =
      (fmFrameRelAtom .le1 (bvar x.castSucc) (bvar (Fin.last n)) ⟹
        (φ.pureFrameTranslation (Fin.last n) ⟹
          ψ.pureFrameTranslation (Fin.last n))).all := by rfl
@[simp] lemma Formula.pureFrameTranslation_box {n : ℕ} (x : Fin n) (φ : Formula P N) :
    φ.box.pureFrameTranslation x =
      (fmFrameRelAtom .acc (bvar x.castSucc) (bvar (Fin.last n)) ⟹
        φ.pureFrameTranslation (Fin.last n)).all := by rfl
@[simp] lemma Formula.pureFrameTranslation_blackDia {n : ℕ} (x : Fin n) (φ : Formula P N) :
    φ.blackDia.pureFrameTranslation x =
      ro12FrameFO x ((fmFrameRelAtom .acc (bvar (Fin.last (n + 1))) (bvar (Fin.last n).castSucc) ⊓
        φ.pureFrameTranslation (Fin.last (n + 1))).ex) := by rfl

/-- For any pure formula, `pureFrameTranslation` realized in `F.toFirstOrderStructure` coincides
with modal satisfaction under any valuation having the same nominal assignment. -/
theorem Formula.realize_pureFrameTranslation_iff {X : Type w} (M : FMModel X P N) :
    ∀ {φ : Formula P N}, φ.IsPure → ∀ {n : ℕ} (x : Fin n) (xs : Fin n → X),
      @BoundedFormula.Realize fmFrameLang X M.frame.toFirstOrderStructure N n
          (φ.pureFrameTranslation x) M.val.nomPoint xs ↔ φ.Satisfies M (xs x) := by
  intro φ
  induction φ with
  | prop p =>
    intro hp
    exact absurd ((Formula.hasProp_prop p p).mpr rfl) ((Formula.isPure_iff.mp hp) p)
  | bot =>
    intro _ n x xs
    let _ := M.frame.toFirstOrderStructure
    simp only [pureFrameTranslation, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      not_true_eq_false, Formula.satisfies_bot]
  | top =>
    intro _ n x xs
    let _ := M.frame.toFirstOrderStructure
    simp only [pureFrameTranslation, BoundedFormula.realize_bdEqual, Formula.satisfies_top]
  | nom i =>
    intro _ n x xs
    let _ := M.frame.toFirstOrderStructure
    rw [pureFrameTranslation, realize_ro12FrameFO]
    simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Fin.snoc_last, Formula.satisfies_nom]
    exact ⟨fun h v hv ↦ let ⟨u, hvu, hiu⟩ := h v hv; ⟨u, hvu, by simpa [eq_comm] using hiu⟩,
      fun h v hv ↦ let ⟨u, hvu, hiu⟩ := h v hv; ⟨u, hvu, by simpa [eq_comm] using hiu⟩⟩
  | and φ ψ ihφ ihψ =>
    intro hp n x xs
    let _ := M.frame.toFirstOrderStructure
    have hps := Formula.isPure_and.mp hp
    simp only [pureFrameTranslation, BoundedFormula.realize_inf, ihφ hps.1, ihψ hps.2,
      Formula.satisfies_and]
  | or φ ψ ihφ ihψ =>
    intro hp n x xs
    let _ := M.frame.toFirstOrderStructure
    have hps := Formula.isPure_or.mp hp
    simp only [pureFrameTranslation, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
      realize_fmFrameRelAtom_le1, realize_fmFrameRelAtom_le2, Term.realize_var, Sum.elim_inr,
      Fin.snoc_castSucc, Fin.snoc_last, ihφ hps.1, ihψ hps.2, Formula.satisfies_or]
  | imp φ ψ ihφ ihψ =>
    intro hp n x xs
    let _ := M.frame.toFirstOrderStructure
    have hps := Formula.isPure_imp.mp hp
    simp only [pureFrameTranslation, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_fmFrameRelAtom_le1, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
      Fin.snoc_last, ihφ hps.1, ihψ hps.2, Formula.satisfies_imp]
  | box φ ih =>
    intro hp n x xs
    let _ := M.frame.toFirstOrderStructure
    have hpφ := Formula.isPure_box.mp hp
    simp only [pureFrameTranslation, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_fmFrameRelAtom_acc, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
      Fin.snoc_last, ih hpφ, Formula.satisfies_box]
  | blackDia φ ih =>
    intro hp n x xs
    let _ := M.frame.toFirstOrderStructure
    have hpφ := Formula.isPure_blackDia.mp hp
    rw [pureFrameTranslation, realize_ro12FrameFO]
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fmFrameRelAtom_acc,
      Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, ih hpφ,
      Formula.satisfies_blackDia]

/-- Pure first-order frame translation of an inequality (free variables are the nominals `N`). -/
def Inequality.pureFrameTranslation (ineq : Inequality P N) : fmFrameLang.Formula N :=
  (ineq.lhs.pureFrameTranslation (Fin.last 0) ⟹
    ineq.rhs.pureFrameTranslation (Fin.last 0)).all

/-- Definitional expansion of `Inequality.pureFrameTranslation`. -/
lemma Inequality.pureFrameTranslation_def (ineq : Inequality P N) :
    ineq.pureFrameTranslation =
      (ineq.lhs.pureFrameTranslation (Fin.last 0) ⟹
        ineq.rhs.pureFrameTranslation (Fin.last 0)).all := by rfl

/-- Pure first-order frame translation of a quasi-inequality (free variables are the nominals
`N`). -/
def QuasiInequality.pureFrameTranslation (q : QuasiInequality P N) : fmFrameLang.Formula N :=
  bigAndFO (q.premises.map Inequality.pureFrameTranslation) ⟹ q.concl.pureFrameTranslation

/-- Definitional expansion of `QuasiInequality.pureFrameTranslation`. -/
lemma QuasiInequality.pureFrameTranslation_def (q : QuasiInequality P N) :
    q.pureFrameTranslation =
      (bigAndFO (q.premises.map Inequality.pureFrameTranslation) ⟹
        q.concl.pureFrameTranslation) := by rfl

/-- Adequacy of `QuasiInequality.pureFrameTranslation` on pure quasi-inequalities. -/
theorem QuasiInequality.globallyTrue_iff_realize_pureFrameTranslation {X : Type w}
    (M : FMModel X P N) {q : QuasiInequality P N} (hq : q.IsPure) :
    q.GloballyTrue M ↔
      @FirstOrder.Language.Formula.Realize fmFrameLang X M.frame.toFirstOrderStructure N
        q.pureFrameTranslation M.val.nomPoint := by
  let _ := M.frame.toFirstOrderStructure
  have hqs := QuasiInequality.isPure_iff.mp hq
  have hineq : ∀ ineq : Inequality P N, ineq.IsPure →
      (ineq.GloballyTrue M ↔ ineq.pureFrameTranslation.Realize M.val.nomPoint) := by
    intro ineq hi
    have his := Inequality.isPure_iff.mp hi
    rw [Inequality.globallyTrue_iff, Inequality.pureFrameTranslation,
      FirstOrder.Language.Formula.Realize, BoundedFormula.realize_all]
    refine forall_congr' fun w ↦ ?_
    rw [BoundedFormula.realize_imp, Formula.realize_pureFrameTranslation_iff M his.1,
      Formula.realize_pureFrameTranslation_iff M his.2, Fin.snoc_last]
  rw [QuasiInequality.globallyTrue_iff, QuasiInequality.pureFrameTranslation,
    FirstOrder.Language.Formula.Realize, BoundedFormula.realize_imp, realize_bigAndFO]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h hprems
    exact (hineq q.concl hqs.2).mp (h fun ineq hi ↦
      (hineq ineq (hqs.1 ineq hi)).mpr (hprems ineq hi))
  · intro h hprems
    exact (hineq q.concl hqs.2).mpr (h fun ineq hi ↦
      (hineq ineq (hqs.1 ineq hi)).mp (hprems ineq hi))

/-! ### Universal closure to `fmFrameLang.Sentence` -/

/-- Free variable occurrence in a first-order term `L.Term (α ⊕ Fin k)`. -/
def termHasFreeVar {α : Type*} {L : FirstOrder.Language} {k : ℕ} (a : α) :
    L.Term (α ⊕ Fin k) → Prop
  | .var (Sum.inl b) => b = a
  | .var (Sum.inr _) => False
  | .func _ ts => ∃ i, termHasFreeVar a (ts i)

/-- Free variable occurrence in a bounded formula `L.BoundedFormula α k`. -/
def formulaHasFreeVar {α : Type*} {L : FirstOrder.Language} (a : α) :
    ∀ {k : ℕ}, L.BoundedFormula α k → Prop
  | _, .falsum => False
  | _, .equal t₁ t₂ => termHasFreeVar a t₁ ∨ termHasFreeVar a t₂
  | _, .rel _ ts => ∃ i, termHasFreeVar a (ts i)
  | _, .imp φ₁ φ₂ => formulaHasFreeVar a φ₁ ∨ formulaHasFreeVar a φ₂
  | _, .all φ => formulaHasFreeVar a φ

/-- Computable list of free variables occurring in a term `L.Term (α ⊕ Fin k)`. -/
def termFreeVarList {α : Type*} {L : FirstOrder.Language} {k : ℕ} :
    L.Term (α ⊕ Fin k) → List α
  | .var (Sum.inl a) => [a]
  | .var (Sum.inr _) => []
  | .func _ ts => (List.finRange _).flatMap (fun i ↦ termFreeVarList (ts i))

/-- Computable list of free variables occurring in a bounded formula `L.BoundedFormula α k`. -/
def formulaFreeVarList {α : Type*} {L : FirstOrder.Language} :
    ∀ {k : ℕ}, L.BoundedFormula α k → List α
  | _, .falsum => []
  | _, .equal t₁ t₂ => termFreeVarList t₁ ++ termFreeVarList t₂
  | _, .rel _ ts => (List.finRange _).flatMap (fun i ↦ termFreeVarList (ts i))
  | _, .imp φ₁ φ₂ => formulaFreeVarList φ₁ ++ formulaFreeVarList φ₂
  | _, .all φ => formulaFreeVarList φ

/-- Every free variable occurring in a first-order term belongs to `termFreeVarList`. -/
lemma mem_termFreeVarList {α : Type*} {L : FirstOrder.Language} {k : ℕ} {a : α} :
    ∀ {t : L.Term (α ⊕ Fin k)}, termHasFreeVar a t → a ∈ termFreeVarList t
  | .var (Sum.inl b), h => by
    simp only [termHasFreeVar] at h
    subst h
    simp [termFreeVarList]
  | .var (Sum.inr _), h => False.elim h
  | .func _ _, ⟨i, hi⟩ => by
    simp only [termFreeVarList, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨i, mem_termFreeVarList hi⟩

/-- Every free variable occurring in a bounded first-order formula belongs to
`formulaFreeVarList`. -/
lemma mem_formulaFreeVarList {α : Type*} {L : FirstOrder.Language} {a : α} :
    ∀ {k : ℕ} {φ : L.BoundedFormula α k}, formulaHasFreeVar a φ → a ∈ formulaFreeVarList φ := by
  intro k φ h
  induction φ with
  | falsum => exact False.elim h
  | equal _ _ =>
    exact h.elim (fun h ↦ List.mem_append_left _ (mem_termFreeVarList h))
      (fun h ↦ List.mem_append_right _ (mem_termFreeVarList h))
  | rel _ _ =>
    obtain ⟨i, hi⟩ := h
    simp only [formulaFreeVarList, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨i, mem_termFreeVarList hi⟩
  | imp _ _ ih₁ ih₂ =>
    exact h.elim (fun h ↦ List.mem_append_left _ (ih₁ h))
      (fun h ↦ List.mem_append_right _ (ih₂ h))
  | all _ ih => exact ih h

/-- Relabel free variables of a term lying in `vs` into `Fin vs.length`. -/
def termRestrictToList {α : Type*} [DecidableEq α] {L : FirstOrder.Language} (vs : List α)
    {k : ℕ} :
    ∀ (t : L.Term (α ⊕ Fin k)), (∀ a, termHasFreeVar a t → a ∈ vs) →
      L.Term (Fin vs.length ⊕ Fin k)
  | .var (Sum.inl b), ht =>
      .var (Sum.inl ⟨vs.idxOf b, List.idxOf_lt_length_of_mem (ht b rfl)⟩)
  | .var (Sum.inr j), _ => .var (Sum.inr j)
  | .func f ts, ht => .func f fun i ↦ termRestrictToList vs (ts i) fun a ha ↦ ht a ⟨i, ha⟩

/-- Relabel free variables of a bounded formula lying in `vs` into `Fin vs.length`. -/
def formulaRestrictToList {α : Type*} [DecidableEq α] {L : FirstOrder.Language}
    (vs : List α) :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k), (∀ a, formulaHasFreeVar a φ → a ∈ vs) →
      L.BoundedFormula (Fin vs.length) k
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, h =>
      .equal (termRestrictToList vs t₁ fun a ha ↦ h a (Or.inl ha))
        (termRestrictToList vs t₂ fun a ha ↦ h a (Or.inr ha))
  | _, .rel R ts, h =>
      .rel R fun i ↦ termRestrictToList vs (ts i) fun a ha ↦ h a ⟨i, ha⟩
  | _, .imp φ₁ φ₂, h =>
      .imp (formulaRestrictToList vs φ₁ fun a ha ↦ h a (Or.inl ha))
        (formulaRestrictToList vs φ₂ fun a ha ↦ h a (Or.inr ha))
  | _, .all φ, h => (formulaRestrictToList vs φ fun a ha ↦ h a ha).all

private lemma realize_termRestrictToList {α : Type*} [DecidableEq α] {L : FirstOrder.Language}
    {X : Type w} [L.Structure X] {k : ℕ} (vs : List α) (v : α → X) (xs : Fin vs.length → X)
    (hmatch : ∀ a (ha : a ∈ vs), xs ⟨vs.idxOf a, List.idxOf_lt_length_of_mem ha⟩ = v a) :
    ∀ (t : L.Term (α ⊕ Fin k)) (ht : ∀ a, termHasFreeVar a t → a ∈ vs)
      (ys : Fin k → X),
      (termRestrictToList vs t ht).realize (Sum.elim xs ys) = t.realize (Sum.elim v ys)
  | .var (Sum.inl b), ht, _ => hmatch b (ht b rfl)
  | .var (Sum.inr _), _, _ => rfl
  | .func f ts, ht, ys => by
    simp only [termRestrictToList, Term.realize]
    congr 1
    funext i
    exact realize_termRestrictToList vs v xs hmatch (ts i) (fun a ha ↦ ht a ⟨i, ha⟩) ys

private lemma realize_formulaRestrictToList {α : Type*} [DecidableEq α]
    {L : FirstOrder.Language} {X : Type w} [L.Structure X] (vs : List α) (v : α → X)
    (xs : Fin vs.length → X)
    (hmatch : ∀ a (ha : a ∈ vs), xs ⟨vs.idxOf a, List.idxOf_lt_length_of_mem ha⟩ = v a) :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k) (hφ : ∀ a, formulaHasFreeVar a φ → a ∈ vs)
      (ys : Fin k → X),
      (formulaRestrictToList vs φ hφ).Realize xs ys ↔ φ.Realize v ys
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, hφ, ys => by
    simp only [formulaRestrictToList, BoundedFormula.Realize]
    rw [realize_termRestrictToList vs v xs hmatch t₁ _ ys,
      realize_termRestrictToList vs v xs hmatch t₂ _ ys]
  | _, .rel R ts, hφ, ys => by
    simp only [formulaRestrictToList, BoundedFormula.Realize]
    have hts : (fun i ↦ (termRestrictToList vs (ts i) fun a ha ↦ hφ a ⟨i, ha⟩).realize
        (Sum.elim xs ys)) = fun i ↦ (ts i).realize (Sum.elim v ys) := by
      funext i; exact realize_termRestrictToList vs v xs hmatch (ts i) _ ys
    simp only [hts]
  | _, .imp φ₁ φ₂, hφ, ys => by
    simp only [formulaRestrictToList, BoundedFormula.Realize]
    rw [realize_formulaRestrictToList vs v xs hmatch φ₁ _ ys,
      realize_formulaRestrictToList vs v xs hmatch φ₂ _ ys]
  | _, .all φ, hφ, ys => by
    simp only [formulaRestrictToList, BoundedFormula.Realize]
    refine forall_congr' fun x ↦
      realize_formulaRestrictToList vs v xs hmatch φ hφ (Fin.snoc ys x)

/-- Universal closure of a first-order formula `φ : L.Formula α` into a genuine `L.Sentence`
quantifying universally over every free variable occurring in `φ`. -/
def foUnivClose {α : Type*} [DecidableEq α] {L : FirstOrder.Language}
    (φ : L.Formula α) : L.Sentence :=
  let vs := (formulaFreeVarList φ).dedup
  let restricted : L.Formula (Fin vs.length) :=
    formulaRestrictToList vs φ (fun _ ha ↦ List.mem_dedup.mpr (mem_formulaFreeVarList ha))
  (BoundedFormula.relabel Sum.inr restricted).alls

/-- On any nonempty structure, `foUnivClose φ` holds iff `φ` holds under every free-variable
assignment. -/
theorem realize_foUnivClose {α : Type*} [DecidableEq α] {L : FirstOrder.Language} {X : Type w}
    [L.Structure X] [Nonempty X] (φ : L.Formula α) :
    @FirstOrder.Language.Sentence.Realize L X _ (foUnivClose φ) ↔ ∀ v : α → X, φ.Realize v := by
  let vs := (formulaFreeVarList φ).dedup
  have hsub : ∀ a, formulaHasFreeVar a φ → a ∈ vs :=
    fun _ ha ↦ List.mem_dedup.mpr (mem_formulaFreeVarList ha)
  rw [foUnivClose, FirstOrder.Language.Sentence.Realize, BoundedFormula.realize_alls]
  simp only [FirstOrder.Language.Formula.realize_relabel_sumInr]
  constructor
  · intro h v
    let xs : Fin vs.length → X := fun idx ↦ v (vs[idx.1]'idx.2)
    have hmatch : ∀ a (ha : a ∈ vs),
        xs ⟨vs.idxOf a, List.idxOf_lt_length_of_mem ha⟩ = v a := by
      intro a ha
      simp only [xs, List.getElem_idxOf]
    exact (realize_formulaRestrictToList vs v xs hmatch φ hsub default).mp (h xs)
  · intro h xs
    let v : α → X := fun a ↦
      if ha : a ∈ vs then xs ⟨vs.idxOf a, List.idxOf_lt_length_of_mem ha⟩
      else Classical.arbitrary X
    have hmatch : ∀ a (ha : a ∈ vs),
        xs ⟨vs.idxOf a, List.idxOf_lt_length_of_mem ha⟩ = v a := by
      intro a ha
      simp only [v, ha, ↓reduceDIte]
    exact (realize_formulaRestrictToList vs v xs hmatch φ hsub default).mpr (h v)

/-- Pure first-order frame sentence `fmFrameLang.Sentence` associated to a pure quasi-inequality
`q`, obtained by universally quantifying over all occurring nominal individual variables. -/
def QuasiInequality.toFrameSentence [DecidableEq N] (q : QuasiInequality P N) :
    fmFrameLang.Sentence :=
  foUnivClose q.pureFrameTranslation

/-- Definitional expansion of `QuasiInequality.toFrameSentence`. -/
lemma QuasiInequality.toFrameSentence_def [DecidableEq N] (q : QuasiInequality P N) :
    q.toFrameSentence = foUnivClose q.pureFrameTranslation := by rfl

/-- Frame validity of a pure quasi-inequality `q` is equivalent to satisfaction of the pure
first-order sentence `q.toFrameSentence` in `F.toFirstOrderStructure` (for every modal FM frame
`F`, whether `X` is empty or nonempty). -/
theorem QuasiInequality.validOn_iff_realize_toFrameSentence [DecidableEq N] {X : Type w}
    (F : FMModalFrame X) {q : QuasiInequality P N} (hq : q.IsPure) :
    q.ValidOn F ↔
      @Sentence.Realize fmFrameLang X F.toFirstOrderStructure q.toFrameSentence := by
  let _ := F.toFirstOrderStructure
  by_cases hne : Nonempty X
  · rw [toFrameSentence, realize_foUnivClose]
    constructor
    · intro h v
      let V : Valuation F P N := ⟨fun _ ↦ ⊥, v⟩
      exact (q.globallyTrue_iff_realize_pureFrameTranslation ⟨F, V⟩ hq).mp
        ((QuasiInequality.validOn_iff F q).mp h V)
    · intro h
      rw [QuasiInequality.validOn_iff]
      intro V
      exact (q.globallyTrue_iff_realize_pureFrameTranslation ⟨F, V⟩ hq).mpr (h V.nomPoint)
  · have hEmpty : IsEmpty X := not_nonempty_iff.mp hne
    have hval : q.ValidOn F := by
      simp only [QuasiInequality.validOn_iff, QuasiInequality.globallyTrue_iff,
        Inequality.globallyTrue_iff]
      exact fun V _ w ↦ hEmpty.elim w
    have hsent : @Sentence.Realize fmFrameLang X F.toFirstOrderStructure q.toFrameSentence := by
      rw [toFrameSentence, foUnivClose, Sentence.Realize, BoundedFormula.realize_alls]
      intro xs
      rw [FirstOrder.Language.Formula.realize_relabel_sumInr, FirstOrder.Language.Formula.Realize]
      simp only [QuasiInequality.pureFrameTranslation, Inequality.pureFrameTranslation,
        formulaRestrictToList]
      intro _ x
      exact hEmpty.elim x
    exact ⟨fun _ ↦ hsent, fun _ ↦ hval⟩

/-- Stage 3 first-order frame correspondent sentence of a list of pure quasi-inequalities: the
conjunction of their universally closed refined regular open frame sentences. -/
def pureQuasiListToFrameSentence [DecidableEq N] (qs : List (QuasiInequality P N)) :
    fmFrameLang.Sentence :=
  bigAndFO (qs.map QuasiInequality.toFrameSentence)

/-- Definitional expansion of `pureQuasiListToFrameSentence`. -/
lemma pureQuasiListToFrameSentence_def [DecidableEq N] (qs : List (QuasiInequality P N)) :
    pureQuasiListToFrameSentence qs = bigAndFO (qs.map QuasiInequality.toFrameSentence) := by rfl

/-- Stage 3 adequacy theorem: a list `qs` of pure quasi-inequalities is valid on a modal FM frame
`F` iff `F.toFirstOrderStructure` satisfies `pureQuasiListToFrameSentence qs`. -/
theorem validOn_all_pureQuasi_iff_realize_frameSentence [DecidableEq N] {X : Type w}
    (F : FMModalFrame X) {qs : List (QuasiInequality P N)} (hqs : ∀ q ∈ qs, q.IsPure) :
    (∀ q ∈ qs, q.ValidOn F) ↔
      @Sentence.Realize fmFrameLang X F.toFirstOrderStructure
        (pureQuasiListToFrameSentence qs) := by
  let _ := F.toFirstOrderStructure
  rw [pureQuasiListToFrameSentence, Sentence.Realize, FirstOrder.Language.Formula.Realize,
    realize_bigAndFO]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h q hq
    exact (q.validOn_iff_realize_toFrameSentence F (hqs q hq)).mp (h q hq)
  · intro h q hq
    exact (q.validOn_iff_realize_toFrameSentence F (hqs q hq)).mpr (h q hq)

end FrameTranslation

end Papers.arxiv_2210_02216
