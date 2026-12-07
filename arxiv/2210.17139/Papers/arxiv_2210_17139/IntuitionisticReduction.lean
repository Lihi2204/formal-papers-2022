module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v2),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.ClassicalCompleteness
public import Papers.arxiv_2210_17139.StructuralRefinement

/-!
# Modal Double-Negation Reduction from Classical to Intuitionistic Grammar Logics

Syntactic sequent translations between the classical calculus
$\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$ and the refined intuitionistic calculus
$\mathbf{L}^*_\Sigma(\mathcal{A})$, establishing the faithful embedding
$A \in \mathsf{K_m}(\Sigma, \mathcal{A}) \iff A^\mathrm{N} \in \mathsf{IK_m}(\Sigma, \mathcal{A})$
from Section 6.2 of Tim S. Lyon (`arXiv:2210.17139v2`), under standard Lean axioms.

## Source correspondence
* `lem:double-neg-implies-ddn-trans` (`body-6.tex:253-311`) -> `rcalcDeriv_neg_neg_ddn`,
  `rcalcDeriv_neg_neg_classicalDdn`
* `lem:dn-classical-to-int` (`body-6.tex:314-379`) -> `negDdnCtx`, `rcalcDeriv_bot_of_ccalcDeriv`
* `lem:dn-int-to-classical` (`body-6.tex:390-467`) -> `negClassicalCtx`,
  `ccalcDeriv_of_rcalcDeriv`
* `thm:classical-intuitionistic-reduction` (`body-6.tex:470-477`) -> `kmThm_iff_ikmThm_ddn`,
  `classicalValid_iff_valid_ddn`
-/

public section
namespace Papers.arxiv_2210_17139

section Helpers
variable {L P α : Type*} {𝒜 : Set (AxiomSchema α)}

private theorem fneg_eq (A : Formula P α) : A.neg = A.imp .bot := rfl
@[simp] private theorem fddn_atom (p : P) :
    (Formula.atom p : Formula P α).ddn = (Formula.atom p).neg.neg := rfl
@[simp] private theorem fddn_bot : (Formula.bot : Formula P α).ddn = Formula.bot.neg.neg := rfl
@[simp] private theorem fddn_or (A B : Formula P α) :
    (A.or B).ddn = (A.ddn.neg.and B.ddn.neg).neg := rfl
@[simp] private theorem fddn_and (A B : Formula P α) : (A.and B).ddn = A.ddn.and B.ddn := rfl
@[simp] private theorem fddn_imp (A B : Formula P α) : (A.imp B).ddn = A.ddn.imp B.ddn := rfl
@[simp] private theorem fddn_dia (x : ModalChar α) (A : Formula P α) :
    (A.dia x).ddn = (A.ddn.neg.box x).neg := rfl
@[simp] private theorem fddn_box (x : ModalChar α) (A : Formula P α) :
    (A.box x).ddn = A.ddn.box x := rfl

@[simp] private theorem cddn_posAtom (p : P) :
    (ClassicalFormula.posAtom p : ClassicalFormula P α).ddn = (Formula.atom p).neg.neg := rfl
@[simp] private theorem cddn_negAtom (p : P) :
    (ClassicalFormula.negAtom p : ClassicalFormula P α).ddn = (Formula.atom p).neg.neg.neg := rfl
@[simp] private theorem cddn_or (A B : ClassicalFormula P α) :
    (A.or B).ddn = (A.ddn.neg.and B.ddn.neg).neg := rfl
@[simp] private theorem cddn_and (A B : ClassicalFormula P α) :
    (A.and B).ddn = A.ddn.and B.ddn := rfl
@[simp] private theorem cddn_dia (x : ModalChar α) (A : ClassicalFormula P α) :
    (A.dia x).ddn = (A.ddn.neg.box x).neg := rfl
@[simp] private theorem cddn_box (x : ModalChar α) (A : ClassicalFormula P α) :
    (A.box x).ddn = A.ddn.box x := rfl

private theorem ddnClassical_eq (p₀ : P) (A : ClassicalFormula P α) :
    A.ddnClassical p₀ = A.ddn.toClassical p₀ := rfl
@[simp] private theorem toC_atom (p : P) (p₀ : P) :
    (Formula.atom p : Formula P α).toClassical p₀ = .posAtom p := rfl
@[simp] private theorem toC_bot (p₀ : P) :
    (Formula.bot : Formula P α).toClassical p₀ = .bot p₀ := rfl
@[simp] private theorem toC_or (p₀ : P) (A B : Formula P α) :
    (A.or B).toClassical p₀ = (A.toClassical p₀).or (B.toClassical p₀) := rfl
@[simp] private theorem toC_and (p₀ : P) (A B : Formula P α) :
    (A.and B).toClassical p₀ = (A.toClassical p₀).and (B.toClassical p₀) := rfl
@[simp] private theorem toC_imp (p₀ : P) (A B : Formula P α) :
    (A.imp B).toClassical p₀ = (A.toClassical p₀).imp (B.toClassical p₀) := rfl
@[simp] private theorem toC_dia (p₀ : P) (x : ModalChar α) (A : Formula P α) :
    (A.dia x).toClassical p₀ = (A.toClassical p₀).dia x := rfl
@[simp] private theorem toC_box (p₀ : P) (x : ModalChar α) (A : Formula P α) :
    (A.box x).toClassical p₀ = (A.toClassical p₀).box x := rfl

@[simp] private theorem cneg_posAtom (p : P) :
    (ClassicalFormula.posAtom p : ClassicalFormula P α).neg = .negAtom p := rfl
@[simp] private theorem cneg_negAtom (p : P) :
    (ClassicalFormula.negAtom p : ClassicalFormula P α).neg = .posAtom p := rfl
@[simp] private theorem cneg_or (A B : ClassicalFormula P α) :
    (A.or B).neg = A.neg.and B.neg := rfl
@[simp] private theorem cneg_and (A B : ClassicalFormula P α) :
    (A.and B).neg = A.neg.or B.neg := rfl
@[simp] private theorem cneg_dia (x : ModalChar α) (A : ClassicalFormula P α) :
    (A.dia x).neg = A.neg.box x := rfl
@[simp] private theorem cneg_box (x : ModalChar α) (A : ClassicalFormula P α) :
    (A.box x).neg = A.neg.dia x := rfl
private theorem cimp_eq (A B : ClassicalFormula P α) : A.imp B = A.neg.or B := rfl
private theorem cbot_eq (p₀ : P) : (ClassicalFormula.bot p₀ : ClassicalFormula P α) =
    (ClassicalFormula.posAtom p₀).and (.negAtom p₀) := rfl

private theorem mem_labelsCtx_iff {z : L} {Γ : Multiset (LabeledFormula L P α)} :
    z ∈ labelsCtx Γ ↔ ∃ lf ∈ Γ, z = lf.label := Iff.rfl
private theorem mem_labelsClassicalCtx_iff {z : L} {Γ : Multiset (ClassicalLabeledFormula L P α)} :
    z ∈ labelsClassicalCtx Γ ↔ ∃ lf ∈ Γ, z = lf.label := Iff.rfl
@[simp] private theorem lseq_labels_eq (R : Multiset (RelAtom L α))
    (Γ : Multiset (LabeledFormula L P α)) (w : L) (A : Formula P α) :
    (LabeledSequent.mk R Γ w A).labels = labelsRel R ∪ labelsCtx Γ ∪ {w} := rfl
@[simp] private theorem cseq_labels_eq (R : Multiset (RelAtom L α))
    (Γ : Multiset (ClassicalLabeledFormula L P α)) :
    (ClassicalSequent.mk R Γ).labels = labelsRel R ∪ labelsClassicalCtx Γ := rfl

private theorem rcalc_perm {R : Multiset (RelAtom L α)}
    {Γ₁ Γ₂ : Multiset (LabeledFormula L P α)} {w : L} {A : Formula P α}
    (hd : RCalcDeriv 𝒜 ⟨R, Γ₁, w, A⟩)
    (heq : Γ₁ = Γ₂ := by simp only [← Multiset.singleton_add]; ac_rfl) :
    RCalcDeriv 𝒜 ⟨R, Γ₂, w, A⟩ := heq ▸ hd
private theorem ccalc_perm {R : Multiset (RelAtom L α)}
    {Γ₁ Γ₂ : Multiset (ClassicalLabeledFormula L P α)}
    (hd : CCalcDeriv 𝒜 ⟨R, Γ₁⟩)
    (heq : Γ₁ = Γ₂ := by simp only [← Multiset.singleton_add]; ac_rfl) :
    CCalcDeriv 𝒜 ⟨R, Γ₂⟩ := heq ▸ hd

private theorem rcalc_gen_id [Infinite L] (R : Multiset (RelAtom L α))
    (Γ : Multiset (LabeledFormula L P α)) (w : L) (A : Formula P α) :
    RCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ, w, A⟩ :=
  rcalc_of_lcalc (lcalc_gen_id 𝒜 A R Γ w)

private theorem rcalc_id_mem [Infinite L] {R : Multiset (RelAtom L α)}
    {Γ : Multiset (LabeledFormula L P α)} (w : L) (A : Formula P α)
    (h : ⟨w, A⟩ ∈ Γ := by simp) : RCalcDeriv 𝒜 ⟨R, Γ, w, A⟩ := by
  classical rcases Multiset.exists_cons_of_mem h with ⟨Γ', rfl⟩; exact rcalc_gen_id R Γ' w A

private theorem rcalc_wk_cons [Infinite L] (lf : LabeledFormula L P α)
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)} {w : L} {A : Formula P α}
    (hd : RCalcDeriv 𝒜 ⟨R, Γ, w, A⟩) :
    RCalcDeriv 𝒜 ⟨R, lf ::ₘ Γ, w, A⟩ := by
  rw [← Multiset.singleton_add, add_comm]
  simpa using (rcalc_wk_admiss (R' := 0) (Γ' := {lf}) hd)

private theorem rcalc_botL (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α))
    (w u : L) (A : Formula P α) :
    RCalcDeriv 𝒜 ⟨R, ⟨w, .bot⟩ ::ₘ Γ, u, A⟩ := ⟨0, .botL R Γ w u A⟩
private theorem rcalc_impR {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w : L} {A B : Formula P α} (hd : RCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ, w, B⟩) :
    RCalcDeriv 𝒜 ⟨R, Γ, w, A.imp B⟩ := let ⟨h, d⟩ := hd; ⟨h + 1, .impR d⟩
private theorem rcalc_negR {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w : L} {A : Formula P α} (hd : RCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ, w, .bot⟩) :
    RCalcDeriv 𝒜 ⟨R, Γ, w, A.neg⟩ := let ⟨h, d⟩ := hd; ⟨h + 1, .impR d⟩
private theorem rcalc_impL {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u : L} {A B C : Formula P α}
    (d₁ : RCalcDeriv 𝒜 ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, w, A⟩)
    (d₂ : RCalcDeriv 𝒜 ⟨R, ⟨w, B⟩ ::ₘ Γ, u, C⟩) :
    RCalcDeriv 𝒜 ⟨R, ⟨w, A.imp B⟩ ::ₘ Γ, u, C⟩ :=
  let ⟨h₁, hd₁⟩ := d₁; let ⟨h₂, hd₂⟩ := d₂; ⟨max h₁ h₂ + 1, .impL hd₁ hd₂⟩
private theorem rcalc_negL {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u : L} {A C : Formula P α}
    (hd : RCalcDeriv 𝒜 ⟨R, ⟨w, A.neg⟩ ::ₘ Γ, w, A⟩) :
    RCalcDeriv 𝒜 ⟨R, ⟨w, A.neg⟩ ::ₘ Γ, u, C⟩ :=
  rcalc_impL hd (rcalc_botL R Γ w u C)
private theorem rcalc_negL_mem {R : Multiset (RelAtom L α)}
    {Γ : Multiset (LabeledFormula L P α)} (w : L) (A : Formula P α) {u : L} {C : Formula P α}
    (hd : RCalcDeriv 𝒜 ⟨R, Γ, w, A⟩) (h : ⟨w, A.neg⟩ ∈ Γ := by simp) :
    RCalcDeriv 𝒜 ⟨R, Γ, u, C⟩ := by
  classical rcases Multiset.exists_cons_of_mem h with ⟨Γ', rfl⟩; exact rcalc_negL hd
private theorem rcalc_andR {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w : L} {A B : Formula P α}
    (d₁ : RCalcDeriv 𝒜 ⟨R, Γ, w, A⟩) (d₂ : RCalcDeriv 𝒜 ⟨R, Γ, w, B⟩) :
    RCalcDeriv 𝒜 ⟨R, Γ, w, A.and B⟩ :=
  let ⟨h₁, hd₁⟩ := d₁; let ⟨h₂, hd₂⟩ := d₂; ⟨max h₁ h₂ + 1, .andR hd₁ hd₂⟩
private theorem rcalc_andL {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u : L} {A B C : Formula P α}
    (hd : RCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ, u, C⟩) :
    RCalcDeriv 𝒜 ⟨R, ⟨w, A.and B⟩ ::ₘ Γ, u, C⟩ := let ⟨h, d⟩ := hd; ⟨h + 1, .andL d⟩
private theorem rcalc_boxR {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u : L} {x : ModalChar α} {A : Formula P α}
    (hfresh : u ∉ (LabeledSequent.mk R Γ w (A.box x)).labels)
    (hd : RCalcDeriv 𝒜 ⟨⟨w, x, u⟩ ::ₘ R, Γ, u, A⟩) :
    RCalcDeriv 𝒜 ⟨R, Γ, w, A.box x⟩ := let ⟨h, d⟩ := hd; ⟨h + 1, .boxR hfresh d⟩
private theorem rcalc_boxL_mem {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u v : L} {x : ModalChar α} {A C : Formula P α} (hmem : RelAtom.mk w x u ∈ R)
    (hd : RCalcDeriv 𝒜 ⟨R, ⟨w, A.box x⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ, v, C⟩) :
    RCalcDeriv 𝒜 ⟨R, ⟨w, A.box x⟩ ::ₘ Γ, v, C⟩ :=
  let ⟨h, d⟩ := hd; ⟨h + 1, rcalc_boxL_of_mem hmem d⟩
private theorem rcalc_cut_one [Infinite L] {R : Multiset (RelAtom L α)}
    {Γ : Multiset (LabeledFormula L P α)} {w : L} {A B : Formula P α}
    (d₁ : RCalcDeriv 𝒜 ⟨R, Γ, w, A⟩)
    (d₂ : RCalcDeriv 𝒜 ⟨0, {⟨w, A⟩}, w, B⟩) :
    RCalcDeriv 𝒜 ⟨R, Γ, w, B⟩ := by
  rw [← Multiset.cons_zero] at d₂
  simpa using rcalc_cut_admiss d₁ d₂

private theorem rcalc_triple_neg [Infinite L] (w : L) (X : Formula P α) :
    RCalcDeriv 𝒜 ⟨0, {⟨w, X.neg.neg.neg⟩}, w, X.neg⟩ :=
  rcalc_negR <| rcalc_negL_mem w X.neg.neg <| rcalc_negR <|
    rcalc_negL_mem w X <| rcalc_id_mem w X

private theorem rcalc_ddn_and [Infinite L] (w : L) {B C : Formula P α}
    (ihB : RCalcDeriv 𝒜 ⟨0, {⟨w, B.neg.neg⟩}, w, B⟩)
    (ihC : RCalcDeriv 𝒜 ⟨0, {⟨w, C.neg.neg⟩}, w, C⟩) :
    RCalcDeriv 𝒜 ⟨0, {⟨w, (B.and C).neg.neg⟩}, w, B.and C⟩ := by
  have stepL : RCalcDeriv 𝒜 ⟨0, {⟨w, (B.and C).neg.neg⟩}, w, B.neg.neg⟩ :=
    rcalc_negR <| rcalc_negL_mem w (B.and C).neg <| rcalc_negR <|
      rcalc_andL <| rcalc_negL_mem w B <| rcalc_id_mem w B
  have stepR : RCalcDeriv 𝒜 ⟨0, {⟨w, (B.and C).neg.neg⟩}, w, C.neg.neg⟩ :=
    rcalc_negR <| rcalc_negL_mem w (B.and C).neg <| rcalc_negR <|
      rcalc_andL <| rcalc_negL_mem w C <| rcalc_id_mem w C
  exact rcalc_andR (rcalc_cut_one stepL ihB) (rcalc_cut_one stepR ihC)

private theorem rcalc_ddn_imp [Infinite L] (w : L) (B : Formula P α) {C : Formula P α}
    (ihC : RCalcDeriv 𝒜 ⟨0, {⟨w, C.neg.neg⟩}, w, C⟩) :
    RCalcDeriv 𝒜 ⟨0, {⟨w, (B.imp C).neg.neg⟩}, w, B.imp C⟩ := by
  refine rcalc_impR (rcalc_cut_one ?_ ihC)
  exact rcalc_negR <| rcalc_negL_mem w (B.imp C).neg <| rcalc_negR <|
    rcalc_impL (rcalc_id_mem w B) (rcalc_negL_mem w C (rcalc_id_mem w C))

private theorem rcalc_ddn_box [Infinite L] (w : L) (x : ModalChar α) {B : Formula P α}
    (ihB : ∀ u : L, RCalcDeriv 𝒜 ⟨0, {⟨u, B.neg.neg⟩}, u, B⟩) :
    RCalcDeriv 𝒜 ⟨0, {⟨w, (B.box x).neg.neg⟩}, w, B.box x⟩ := by
  let S : LabeledSequent L P α := ⟨0, {⟨w, (B.box x).neg.neg⟩}, w, B.box x⟩
  rcases Infinite.exists_notMem_finset S.labels_finite.toFinset with ⟨u, hu⟩
  refine rcalc_boxR (by simpa [S] using hu) (rcalc_cut_one ?_ (ihB u))
  exact rcalc_negR <| rcalc_negL_mem w (B.box x).neg <| rcalc_negR <|
    rcalc_boxL_mem (Multiset.mem_cons_self _ _) (rcalc_negL_mem u B (rcalc_id_mem u B))

/-- For every intuitionistic formula $A \in \mathcal{L}(\Sigma)$, the sequent
$w : \neg \neg A^\mathrm{N} \vdash w : A^\mathrm{N}$ is derivable in
$\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalcDeriv_neg_neg_ddn [Infinite L] (w : L) (A : Formula P α) :
    RCalcDeriv 𝒜 ⟨0, {⟨w, A.ddn.neg.neg⟩}, w, A.ddn⟩ := by
  induction A generalizing w with
  | atom p => exact rcalc_triple_neg w (Formula.atom p).neg
  | bot => exact rcalc_triple_neg w Formula.bot.neg
  | or B C _ _ => exact rcalc_triple_neg w (B.ddn.neg.and C.ddn.neg)
  | and B C ihB ihC => exact rcalc_ddn_and w (ihB w) (ihC w)
  | imp B C _ ihC => exact rcalc_ddn_imp w B.ddn (ihC w)
  | dia x B _ => exact rcalc_triple_neg w (B.ddn.neg.box x)
  | box x B ihB => exact rcalc_ddn_box w x ihB

/-- For every classical formula $A \in \mathcal{L}^\mathrm{C}(\Sigma)$, the sequent
$w : \neg \neg A^\mathrm{N} \vdash w : A^\mathrm{N}$ is derivable in
$\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalcDeriv_neg_neg_classicalDdn [Infinite L] (w : L) (A : ClassicalFormula P α) :
    RCalcDeriv 𝒜 ⟨0, {⟨w, A.ddn.neg.neg⟩}, w, A.ddn⟩ := by
  induction A generalizing w with
  | posAtom p => exact rcalc_triple_neg w (Formula.atom p).neg
  | negAtom p => exact rcalc_triple_neg w (Formula.atom p).neg.neg
  | or B C _ _ => exact rcalc_triple_neg w (B.ddn.neg.and C.ddn.neg)
  | and B C ihB ihC => exact rcalc_ddn_and w (ihB w) (ihC w)
  | dia x B _ => exact rcalc_triple_neg w (B.ddn.neg.box x)
  | box x B ihB => exact rcalc_ddn_box w x ihB

/-- Negated modal double-negation translation $\neg \Gamma^\mathrm{N}$ of a classical labeled
context. -/
def negDdnCtx {L P α : Type*} (Γ : Multiset (ClassicalLabeledFormula L P α)) :
    Multiset (LabeledFormula L P α) :=
  Γ.map fun lf => ⟨lf.label, lf.form.ddn.neg⟩

/-- Explicit definition of `negDdnCtx`. -/
theorem negDdnCtx_def {L P α : Type*} (Γ : Multiset (ClassicalLabeledFormula L P α)) :
    negDdnCtx Γ = Γ.map fun lf => ⟨lf.label, lf.form.ddn.neg⟩ := by rfl

/-- `negDdnCtx` maps the empty context to `0`. -/
@[simp] theorem negDdnCtx_zero {L P α : Type*} :
    negDdnCtx (0 : Multiset (ClassicalLabeledFormula L P α)) = 0 := by rfl

/-- `negDdnCtx` commutes with multiset cons. -/
@[simp] theorem negDdnCtx_cons {L P α : Type*} (lf : ClassicalLabeledFormula L P α)
    (Γ : Multiset (ClassicalLabeledFormula L P α)) :
    negDdnCtx (lf ::ₘ Γ) = ⟨lf.label, lf.form.ddn.neg⟩ ::ₘ negDdnCtx Γ := by
  exact Multiset.map_cons _ lf Γ

/-- `negDdnCtx` maps a singleton context to a singleton context. -/
@[simp] theorem negDdnCtx_singleton {L P α : Type*} (lf : ClassicalLabeledFormula L P α) :
    negDdnCtx {lf} = {⟨lf.label, lf.form.ddn.neg⟩} := by
  rw [← Multiset.cons_zero, negDdnCtx_cons, negDdnCtx_zero, Multiset.cons_zero]

/-- `negDdnCtx` commutes with multiset addition. -/
@[simp] theorem negDdnCtx_add {L P α : Type*}
    (Γ₁ Γ₂ : Multiset (ClassicalLabeledFormula L P α)) :
    negDdnCtx (Γ₁ + Γ₂) = negDdnCtx Γ₁ + negDdnCtx Γ₂ := by
  exact Multiset.map_add _ Γ₁ Γ₂

@[simp] private theorem labelsCtx_negDdnCtx (Γ : Multiset (ClassicalLabeledFormula L P α)) :
    labelsCtx (negDdnCtx Γ) = labelsClassicalCtx Γ := by
  induction Γ using Multiset.induction_on with
  | empty => simp
  | cons lf Γ ih => simp [ih]

/-- Every sequent $\mathcal{R} \vdash \Gamma$ derivable in
$\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$ translates to a derivation of
$\mathcal{R}, \neg \Gamma^\mathrm{N} \vdash w : \bot$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalcDeriv_bot_of_ccalcDeriv [Infinite L] {R : Multiset (RelAtom L α)}
    {Γ : Multiset (ClassicalLabeledFormula L P α)} (w : L)
    (hd : CCalcDeriv 𝒜 ⟨R, Γ⟩) :
    RCalcDeriv 𝒜 ⟨R, negDdnCtx Γ, w, .bot⟩ := by
  suffices aux : ∀ {h : ℕ} {Λ : ClassicalSequent L P α}, CCalcDerivAt 𝒜 h Λ →
      ∀ w : L, RCalcDeriv 𝒜 ⟨Λ.rels, negDdnCtx Λ.ctx, w, .bot⟩ by
    rcases hd with ⟨h, d⟩; exact aux d w
  intro h Λ hd; induction hd with
  | id R₀ Γ₀ u p =>
    intro w; dsimp only; simp only [negDdnCtx_cons, cddn_posAtom, cddn_negAtom]
    exact rcalc_negL_mem u (Formula.atom p).neg.neg.neg (rcalc_id_mem u _)
  | @orR _ R₀ Γ₀ u A B _ ih =>
    intro w; dsimp only at ih ⊢; simp only [negDdnCtx_cons, cddn_or] at ih ⊢
    have d₁ : RCalcDeriv 𝒜 ⟨R₀, ⟨u, A.ddn.neg.and B.ddn.neg⟩ ::ₘ negDdnCtx Γ₀, u, .bot⟩ :=
      rcalc_andL (ih u)
    have d₂ : RCalcDeriv 𝒜
        ⟨R₀, ⟨u, (A.ddn.neg.and B.ddn.neg).neg.neg⟩ ::ₘ negDdnCtx Γ₀, u,
          (A.ddn.neg.and B.ddn.neg).neg⟩ :=
      rcalc_negR (rcalc_perm (rcalc_wk_cons ⟨u, (A.ddn.neg.and B.ddn.neg).neg.neg⟩ d₁)
        (Multiset.cons_swap _ _ _))
    exact rcalc_negL d₂
  | @andR _ _ R₀ Γ₀ u A B _ _ ih₁ ih₂ =>
    intro w; dsimp only at ih₁ ih₂ ⊢; simp only [negDdnCtx_cons, cddn_and] at ih₁ ih₂ ⊢
    let Fn : Formula P α := (A.ddn.and B.ddn).neg
    have dA₀ : RCalcDeriv 𝒜 ⟨R₀, ⟨u, Fn⟩ ::ₘ negDdnCtx Γ₀, u, A.ddn.neg.neg⟩ :=
      rcalc_negR (rcalc_perm (rcalc_wk_cons ⟨u, Fn⟩ (ih₁ u)) (Multiset.cons_swap _ _ _))
    have dB₀ : RCalcDeriv 𝒜 ⟨R₀, ⟨u, Fn⟩ ::ₘ negDdnCtx Γ₀, u, B.ddn.neg.neg⟩ :=
      rcalc_negR (rcalc_perm (rcalc_wk_cons ⟨u, Fn⟩ (ih₂ u)) (Multiset.cons_swap _ _ _))
    exact rcalc_negL (rcalc_andR
      (rcalc_cut_one dA₀ (rcalcDeriv_neg_neg_classicalDdn u A))
      (rcalc_cut_one dB₀ (rcalcDeriv_neg_neg_classicalDdn u B)))
  | @boxR _ R₀ Γ₀ u v x A hfresh _ ih =>
    intro w; dsimp only at ih ⊢; simp only [negDdnCtx_cons, cddn_box] at ih ⊢
    let Fn : Formula P α := (A.ddn.box x).neg
    have dNN : RCalcDeriv 𝒜 ⟨⟨u, x, v⟩ ::ₘ R₀, ⟨u, Fn⟩ ::ₘ negDdnCtx Γ₀, v, A.ddn.neg.neg⟩ :=
      rcalc_negR (rcalc_perm (rcalc_wk_cons ⟨u, Fn⟩ (ih v)) (Multiset.cons_swap _ _ _))
    have dV := rcalc_cut_one dNN (rcalcDeriv_neg_neg_classicalDdn v A)
    have hf : v ∉ (LabeledSequent.mk R₀ (⟨u, Fn⟩ ::ₘ negDdnCtx Γ₀) u (A.ddn.box x)).labels :=
      fun hv => hfresh (by simp_all)
    exact rcalc_negL (rcalc_boxR hf dV)
  | @serD _ R₀ Γ₀ u v x hser hfresh hne _ ih =>
    intro w; dsimp only at ih ⊢; rcases ih u with ⟨k, dk⟩
    have hf : v ∉ (LabeledSequent.mk R₀ (negDdnCtx Γ₀) u .bot).labels := by
      intro hv; simp only [lseq_labels_eq, labelsCtx_negDdnCtx, Set.mem_union,
        Set.mem_singleton_iff] at hv
      rcases hv with (hvR | hvΓ) | rfl
      · exact hfresh (Or.inl hvR)
      · exact hfresh (Or.inr hvΓ)
      · exact hne rfl
    exact rcalc_botR_admiss ⟨k + 1, .serD hser hf dk⟩
  | @diaR _ R₀ Γ₀ u v x A hpath _ ih =>
    intro w; dsimp only at ih ⊢; simp only [negDdnCtx_cons, cddn_dia] at ih ⊢
    have d₁ : RCalcDeriv 𝒜
        ⟨R₀, ⟨u, A.ddn.neg.box x⟩ ::ₘ ⟨v, A.ddn.neg⟩ ::ₘ
          ⟨u, (A.ddn.neg.box x).neg.neg⟩ ::ₘ negDdnCtx Γ₀, u, .bot⟩ :=
      rcalc_perm (rcalc_wk_cons ⟨u, A.ddn.neg.box x⟩ (ih u))
    rcases d₁ with ⟨k, dk⟩
    exact rcalc_negL (rcalc_negR ⟨k + 1, .propBox hpath dk⟩)

/-- Classical negated context $\neg \Gamma$ interpreting $\bot$ as $p_0 \land \neg p_0$. -/
def negClassicalCtx {L P α : Type*} (p₀ : P) (Γ : Multiset (LabeledFormula L P α)) :
    Multiset (ClassicalLabeledFormula L P α) :=
  Γ.map fun lf => ⟨lf.label, (lf.form.toClassical p₀).neg⟩

/-- Explicit definition of `negClassicalCtx`. -/
theorem negClassicalCtx_def {L P α : Type*} (p₀ : P) (Γ : Multiset (LabeledFormula L P α)) :
    negClassicalCtx p₀ Γ = Γ.map fun lf => ⟨lf.label, (lf.form.toClassical p₀).neg⟩ := by rfl

/-- `negClassicalCtx` maps the empty context to `0`. -/
@[simp] theorem negClassicalCtx_zero {L P α : Type*} (p₀ : P) :
    negClassicalCtx p₀ (0 : Multiset (LabeledFormula L P α)) = 0 := by rfl

/-- `negClassicalCtx` commutes with multiset cons. -/
@[simp] theorem negClassicalCtx_cons {L P α : Type*} (p₀ : P) (lf : LabeledFormula L P α)
    (Γ : Multiset (LabeledFormula L P α)) :
    negClassicalCtx p₀ (lf ::ₘ Γ) =
      ⟨lf.label, (lf.form.toClassical p₀).neg⟩ ::ₘ negClassicalCtx p₀ Γ := by
  exact Multiset.map_cons _ lf Γ

/-- `negClassicalCtx` maps a singleton context to a singleton context. -/
@[simp] theorem negClassicalCtx_singleton {L P α : Type*} (p₀ : P) (lf : LabeledFormula L P α) :
    negClassicalCtx p₀ {lf} = {⟨lf.label, (lf.form.toClassical p₀).neg⟩} := by
  rw [← Multiset.cons_zero, negClassicalCtx_cons, negClassicalCtx_zero, Multiset.cons_zero]

/-- `negClassicalCtx` commutes with multiset addition. -/
@[simp] theorem negClassicalCtx_add {L P α : Type*} (p₀ : P)
    (Γ₁ Γ₂ : Multiset (LabeledFormula L P α)) :
    negClassicalCtx p₀ (Γ₁ + Γ₂) = negClassicalCtx p₀ Γ₁ + negClassicalCtx p₀ Γ₂ := by
  exact Multiset.map_add _ Γ₁ Γ₂

@[simp] private theorem labelsClassicalCtx_negClassicalCtx (p₀ : P)
    (Γ : Multiset (LabeledFormula L P α)) :
    labelsClassicalCtx (negClassicalCtx p₀ Γ) = labelsCtx Γ := by
  induction Γ using Multiset.induction_on with
  | empty => simp
  | cons lf Γ ih => simp [ih]

/-- Every sequent $\mathcal{R}, \Gamma \vdash w : A$ derivable in $\mathbf{L}^*_\Sigma(\mathcal{A})$
translates to a derivation of $\mathcal{R} \vdash \neg \Gamma, w : A$ in
$\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$. -/
theorem ccalcDeriv_of_rcalcDeriv [Infinite L] (p₀ : P) {Λ : LabeledSequent L P α}
    (hd : RCalcDeriv 𝒜 Λ) :
    CCalcDeriv 𝒜 ⟨Λ.rels, ⟨Λ.conclLabel, Λ.conclForm.toClassical p₀⟩ ::ₘ
      negClassicalCtx p₀ Λ.ctx⟩ := by
  rcases hd with ⟨h, hd⟩; induction hd with
  | id R Γ w p =>
    dsimp only; simp only [negClassicalCtx_cons, toC_atom, cneg_posAtom]
    exact ⟨0, .id R (negClassicalCtx p₀ Γ) w p⟩
  | botL R Γ w u A =>
    dsimp only; simp only [negClassicalCtx_cons, toC_bot, cbot_eq]
    simp only [cneg_and, cneg_posAtom, cneg_negAtom]
    have d₀ : CCalcDeriv 𝒜 ⟨R, ⟨w, .negAtom p₀⟩ ::ₘ ⟨w, .posAtom p₀⟩ ::ₘ
        ⟨u, A.toClassical p₀⟩ ::ₘ negClassicalCtx p₀ Γ⟩ :=
      ccalc_perm ⟨0, .id R _ w p₀⟩ (Multiset.cons_swap _ _ _)
    rcases d₀ with ⟨k, dk⟩
    exact ccalc_perm ⟨k + 1, .orR dk⟩ (Multiset.cons_swap _ _ _)
  | @serD _ R Γ w u v x A hser hfresh _ ih =>
    dsimp only at ih ⊢
    have hf : u ∉ (ClassicalSequent.mk R
        (⟨v, A.toClassical p₀⟩ ::ₘ negClassicalCtx p₀ Γ)).labels :=
      fun hu => hfresh (by simp_all)
    rcases ih with ⟨k, dk⟩
    by_cases hwu : u = w
    · subst hwu
      have hdisj : Disjoint (ClassicalSequent.mk R
          (⟨v, A.toClassical p₀⟩ ::ₘ negClassicalCtx p₀ Γ)).labels
          (labelsRel ({⟨u, x, u⟩} : Multiset (RelAtom L α))) := by
        refine Set.disjoint_left.mpr fun z hz hzr => ?_
        rcases hzr with ⟨r, hr, hzr⟩
        rw [Multiset.mem_singleton] at hr; subst hr
        rcases hzr with rfl | rfl <;> exact hf hz
      have dk' : CCalcDerivAt 𝒜 k ⟨R + {⟨u, x, u⟩},
          ⟨v, A.toClassical p₀⟩ ::ₘ negClassicalCtx p₀ Γ⟩ := by
        rw [← Multiset.singleton_add, add_comm] at dk; exact dk
      rcases ccalc_prune_disconnected hdisj dk' with ⟨m, _, dm⟩
      exact ⟨m, dm⟩
    · exact ⟨k + 1, .serD hser hf hwu dk⟩
  | @orL _ _ R Γ w u A B C _ _ ih₁ ih₂ =>
    dsimp only at ih₁ ih₂ ⊢; simp only [negClassicalCtx_cons, toC_or, cneg_or] at ih₁ ih₂ ⊢
    rcases ccalc_perm ih₁ (Multiset.cons_swap _ _ _) with ⟨a, da⟩
    rcases ccalc_perm ih₂ (Multiset.cons_swap _ _ _) with ⟨b, db⟩
    exact ccalc_perm ⟨max a b + 1, .andR da db⟩ (Multiset.cons_swap _ _ _)
  | @orR₁ _ R Γ w A₁ A₂ _ ih =>
    dsimp only at ih ⊢; simp only [toC_or]
    rcases ccalc_perm (ccalc_wkR w (A₂.toClassical p₀) ih) (Multiset.cons_swap _ _ _) with ⟨k, dk⟩
    exact ⟨k + 1, .orR dk⟩
  | @orR₂ _ R Γ w A₁ A₂ _ ih =>
    dsimp only at ih ⊢; simp only [toC_or]
    rcases ccalc_wkR w (A₁.toClassical p₀) ih with ⟨k, dk⟩
    exact ⟨k + 1, .orR dk⟩
  | @andL _ R Γ w u A B C _ ih =>
    dsimp only at ih ⊢; simp only [negClassicalCtx_cons, toC_and, cneg_and] at ih ⊢
    have d₁ : CCalcDeriv 𝒜 ⟨R, ⟨w, (A.toClassical p₀).neg⟩ ::ₘ ⟨w, (B.toClassical p₀).neg⟩ ::ₘ
        ⟨u, C.toClassical p₀⟩ ::ₘ negClassicalCtx p₀ Γ⟩ := ccalc_perm ih
    rcases d₁ with ⟨k, dk⟩
    exact ccalc_perm ⟨k + 1, .orR dk⟩ (Multiset.cons_swap _ _ _)
  | andR _ _ ih₁ ih₂ =>
    dsimp only at ih₁ ih₂ ⊢; simp only [toC_and]
    rcases ih₁ with ⟨a, da⟩; rcases ih₂ with ⟨b, db⟩
    exact ⟨max a b + 1, .andR da db⟩
  | @impL _ _ R Γ w u A B C _ _ ih₁ ih₂ =>
    dsimp only at ih₁ ih₂ ⊢
    simp only [negClassicalCtx_cons, toC_imp, cimp_eq, cneg_or] at ih₁ ih₂ ⊢
    rw [ClassicalFormula.neg_neg] at ih₁ ⊢
    let Fn : ClassicalFormula P α := (A.toClassical p₀).and (B.toClassical p₀).neg
    have d₁ : CCalcDeriv 𝒜 ⟨R, ⟨w, A.toClassical p₀⟩ ::ₘ ⟨u, C.toClassical p₀⟩ ::ₘ
        ⟨w, Fn⟩ ::ₘ negClassicalCtx p₀ Γ⟩ :=
      ccalc_perm (ccalc_wkR u (C.toClassical p₀) ih₁) (Multiset.cons_swap _ _ _)
    have d₂ : CCalcDeriv 𝒜 ⟨R, ⟨w, (B.toClassical p₀).neg⟩ ::ₘ ⟨u, C.toClassical p₀⟩ ::ₘ
        ⟨w, Fn⟩ ::ₘ negClassicalCtx p₀ Γ⟩ :=
      ccalc_perm (ccalc_wkR w Fn ih₂)
    rcases d₁ with ⟨a, da⟩; rcases d₂ with ⟨b, db⟩
    have dAnd : CCalcDeriv 𝒜
        ⟨R, ⟨w, Fn⟩ ::ₘ ⟨w, Fn⟩ ::ₘ ⟨u, C.toClassical p₀⟩ ::ₘ negClassicalCtx p₀ Γ⟩ :=
      ccalc_perm ⟨max a b + 1, .andR da db⟩
    exact ccalc_perm (ccalc_ctrForm dAnd) (Multiset.cons_swap _ _ _)
  | impR _ ih =>
    dsimp only at ih ⊢; simp only [negClassicalCtx_cons, toC_imp, cimp_eq] at ih ⊢
    rcases ccalc_perm ih (Multiset.cons_swap _ _ _) with ⟨k, dk⟩
    exact ⟨k + 1, .orR dk⟩
  | @diaL _ R Γ w u v x A B hfresh _ ih =>
    dsimp only at ih ⊢; simp only [negClassicalCtx_cons, toC_dia, cneg_dia] at ih ⊢
    have hf : u ∉ (ClassicalSequent.mk R (⟨w, (A.toClassical p₀).neg.box x⟩ ::ₘ
        ⟨v, B.toClassical p₀⟩ ::ₘ negClassicalCtx p₀ Γ)).labels :=
      fun hu => hfresh (by simp_all)
    rcases ccalc_perm ih (Multiset.cons_swap _ _ _) with ⟨k, dk⟩
    exact ccalc_perm ⟨k + 1, .boxR hf dk⟩ (Multiset.cons_swap _ _ _)
  | @boxR _ R Γ w u x A hfresh _ ih =>
    dsimp only at ih ⊢; simp only [toC_box]
    have hf : u ∉ (ClassicalSequent.mk R (⟨w, (A.toClassical p₀).box x⟩ ::ₘ
        negClassicalCtx p₀ Γ)).labels := fun hu => hfresh (by simp_all)
    rcases ih with ⟨k, dk⟩; exact ⟨k + 1, .boxR hf dk⟩
  | @propDia _ R Γ w u x A hpath _ ih =>
    dsimp only at ih ⊢; simp only [toC_dia]
    rcases ccalc_wkR w ((A.toClassical p₀).dia x) ih with ⟨k, dk⟩
    exact ⟨k + 1, .diaR hpath dk⟩
  | @propBox _ R Γ w u v x A B hpath _ ih =>
    dsimp only at ih ⊢; simp only [negClassicalCtx_cons, toC_box, cneg_box] at ih ⊢
    have d₁ : CCalcDeriv 𝒜 ⟨R, ⟨w, (A.toClassical p₀).neg.dia x⟩ ::ₘ
        ⟨u, (A.toClassical p₀).neg⟩ ::ₘ ⟨v, B.toClassical p₀⟩ ::ₘ negClassicalCtx p₀ Γ⟩ :=
      ccalc_perm ih
    rcases d₁ with ⟨k, dk⟩
    exact ccalc_perm ⟨k + 1, .diaR hpath dk⟩ (Multiset.cons_swap _ _ _)

private def ClassicalFormula.firstAtom : ClassicalFormula P α → P
  | .posAtom p | .negAtom p => p
  | .or A _ | .and A _ | .dia _ A | .box _ A => A.firstAtom

/-- Modal double-negation reduction from classical to intuitionistic grammar logics:
$A \in \mathsf{K_m}(\Sigma, \mathcal{A})$ if and only if
$A^\mathrm{N} \in \mathsf{IK_m}(\Sigma, \mathcal{A})$. -/
theorem kmThm_iff_ikmThm_ddn (A : ClassicalFormula P α) :
    KmThm 𝒜 A ↔ IKmThm 𝒜 A.ddn := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hdC : CCalcDeriv 𝒜 ⟨0, {⟨(0 : ℕ), A⟩}⟩ := (kmThm_iff_ccalcDeriv (0 : ℕ)).mp h
    have hdR : RCalcDeriv 𝒜 ⟨0, ⟨(0 : ℕ), A.ddn.neg⟩ ::ₘ 0, (0 : ℕ), .bot⟩ := by
      rw [Multiset.cons_zero]
      simpa using rcalcDeriv_bot_of_ccalcDeriv (0 : ℕ) hdC
    have hdNN : RCalcDeriv 𝒜 ⟨0, 0, (0 : ℕ), A.ddn.neg.neg⟩ := rcalc_impR hdR
    have hdDdn := rcalc_cut_one hdNN (rcalcDeriv_neg_neg_classicalDdn (0 : ℕ) A)
    exact ikmThm_iff_valid.mpr ((rcalc_empty_iff_valid (w₀ := (0 : ℕ))).mp hdDdn)
  · let p₀ : P := A.firstAtom
    have hdR : RCalcDeriv 𝒜 ⟨0, 0, (0 : ℕ), A.ddn⟩ :=
      (rcalc_empty_iff_valid (w₀ := (0 : ℕ))).mpr (ikmThm_iff_valid.mp h)
    have hdC₁ : CCalcDeriv 𝒜 ⟨0, {⟨(0 : ℕ), A.ddnClassical p₀⟩}⟩ := by
      rw [← Multiset.cons_zero]
      simpa [ddnClassical_eq] using ccalcDeriv_of_rcalcDeriv p₀ hdR
    have hdC₁' : CCalcDeriv 𝒜 ⟨0, ⟨(0 : ℕ), A.ddnClassical p₀⟩ ::ₘ {⟨(0 : ℕ), A⟩}⟩ :=
      ccalc_perm (ccalc_wkR (0 : ℕ) A hdC₁) (Multiset.cons_swap _ _ _)
    have hdC₂ : CCalcDeriv 𝒜 ⟨0, ⟨(0 : ℕ), (A.ddnClassical p₀).neg⟩ ::ₘ {⟨(0 : ℕ), A⟩}⟩ := by
      simpa using ccalcDeriv_neg_ddnClassical p₀ (0 : ℕ) A
    exact (kmThm_iff_ccalcDeriv (0 : ℕ)).mpr (ccalc_cut hdC₁' hdC₂)

/-- Semantic modal double-negation reduction: a classical formula $A$ is classically
$(\Sigma, \mathcal{A})$-valid if and only if $A^\mathrm{N}$ is intuitionistically
$(\Sigma, \mathcal{A})$-valid. -/
theorem classicalValid_iff_valid_ddn (A : ClassicalFormula P α) :
    ClassicalValid 𝒜 A ↔ Valid 𝒜 A.ddn :=
  kmThm_iff_classicalValid.symm.trans ((kmThm_iff_ikmThm_ddn A).trans ikmThm_iff_valid)

end Helpers
end Papers.arxiv_2210_17139
