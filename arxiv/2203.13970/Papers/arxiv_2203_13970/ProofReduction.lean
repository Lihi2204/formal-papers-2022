module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.ProofSystem

/-!
# Proof-Theoretic Reductions and Expressive Equivalence ($\mathbf{PALKh\Pi} \equiv \mathbf{EL\Pi}$)

Proof-theoretic elimination of know-how modalities $\mathsf{Kh}$ (`SKhPALPiProvable.reduceKh`),
announcement rank (`PALKhPiFormula.arank`), rank-decreasing elimination of public announcements
(`SKhPALPiProvable.reduceAnnounceRank`, `SKhPALPiProvable.reduceAnnounce`), provable translation
to $\mathbf{EL\Pi}$ (`SKhPALPiProvable.reduceToELPi`), semantic expressive equivalence
(`PALKhPiFormula.exists_isELPi_valid_biimp`), and the derived announcement principles $\Anid$
(`SKhPALPiProvable.anid`) and $\Anexists$ (`SKhPALPiProvable.anexists`), proved in Lean with
standard axioms.

## Main declarations

- Derived rules & combinators: `SKhPALPiProvable.biimp_neg`, `SKhPALPiProvable.biimp_ex`,
  `SKhPALPiProvable.all_and_biimp`, `SKhPALPiProvable.all_imp_biimp`.
- Reductions & expressivity: `SKhPALPiProvable.reduceKh`, `PALKhPiFormula.arank`,
  `SKhPALPiProvable.reduceAnnounceRank`, `SKhPALPiProvable.reduceAnnounce`,
  `SKhPALPiProvable.reduceToELPi`, `PALKhPiFormula.exists_isELPi_valid_biimp`.
- Derived announcement schemas: `SKhPALPiProvable.anid`, `SKhPALPiProvable.anexists`.

## Source correspondence

Corresponds to Section 4 (Subsections 4 & 4.1) of `arXiv:2203.13970v1` (`arxivtensor.tex`):
- Derived proposition (`\Anid`, `\Anexists`): `SKhPALPiProvable.anid`,
  `SKhPALPiProvable.anexists`.
- `\label{lem.redkh}`: `SKhPALPiProvable.reduceKh`.
- Definition (Announcement rank `\arank`): `PALKhPiFormula.arank`.
- `\label{lem.anrank}`: `SKhPALPiProvable.reduceAnnounceRank`.
- `\label{lem.redan}`: `SKhPALPiProvable.reduceAnnounce`.
- `\label{lem.express}`: `SKhPALPiProvable.reduceToELPi`.
- `\label{thm.express}`: `PALKhPiFormula.exists_isELPi_valid_biimp`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w

/-! ### Derived Combinators and Quantifier/Negation Helpers -/

section Helpers
variable {P : Type u}

lemma SKhPALPiProvable.biimp_of_imps {φ ψ : PALKhPiFormula P}
    (h₁ : SKhPALPiProvable P (φ.imp ψ)) (h₂ : SKhPALPiProvable P (ψ.imp φ)) :
    SKhPALPiProvable P (φ.biimp ψ) :=
  .mp h₁ (.mp h₂ (.taut fun b ↦ by
    simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp, PALKhPiFormula.evalProp_and]
    cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl))

lemma SKhPALPiProvable.biimp_neg {φ ψ : PALKhPiFormula P}
    (h : SKhPALPiProvable P (φ.biimp ψ)) : SKhPALPiProvable P (φ.neg.biimp ψ.neg) :=
  biimp_imp h (biimp_refl .bot)

lemma SKhPALPiProvable.biimp_ex (p : P) {φ ψ : PALKhPiFormula P}
    (h : SKhPALPiProvable P (φ.biimp ψ)) :
    SKhPALPiProvable P ((PALKhPiFormula.ex p φ).biimp (PALKhPiFormula.ex p ψ)) :=
  biimp_neg (biimp_all p (biimp_neg h))

private lemma isFreeFor_var_self (p : P) (φ : PALKhPiFormula P) :
    (PALKhPiFormula.var p).IsFreeFor p φ := by
  induction φ with
  | var _ | bot | kh _ => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | k _ ih => exact ih
  | all q _ ih =>
    by_cases h : q = p
    · exact Or.inl h
    · exact Or.inr ⟨fun _ hfree ↦ h hfree, ih⟩

lemma SKhPALPiProvable.all_and_biimp (p : P) (φ ψ : PALKhPiFormula P) :
    SKhPALPiProvable P
      (((PALKhPiFormula.all p φ).and (PALKhPiFormula.all p ψ)).biimp
        (PALKhPiFormula.all p (φ.and ψ))) := by
  have hsubφ : SKhPALPiProvable P ((PALKhPiFormula.all p φ).imp φ) := by
    have h := SKhPALPiProvable.subforall (P := P)
      (PALKhPiFormula.admissibleSubst_var (isFreeFor_var_self p φ))
    rwa [PALKhPiFormula.substVar_var_self_eq] at h
  have hsubψ : SKhPALPiProvable P ((PALKhPiFormula.all p ψ).imp ψ) := by
    have h := SKhPALPiProvable.subforall (P := P)
      (PALKhPiFormula.admissibleSubst_var (isFreeFor_var_self p ψ))
    rwa [PALKhPiFormula.substVar_var_self_eq] at h
  have hand_sub : SKhPALPiProvable P
      (((PALKhPiFormula.all p φ).and (PALKhPiFormula.all p ψ)).imp (φ.and ψ)) :=
    .mp hsubφ (.mp hsubψ (.taut fun b ↦ by
      simp only [PALKhPiFormula.evalProp_imp, PALKhPiFormula.evalProp_and]
      cases (PALKhPiFormula.all p φ).evalProp b <;> cases (PALKhPiFormula.all p ψ).evalProp b <;>
        cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl))
  have hf : ¬ ((PALKhPiFormula.all p φ).and (PALKhPiFormula.all p ψ)).IsFreeIn p := by
    rintro (h | h) <;> exact h.1 rfl
  have h1 : SKhPALPiProvable P
      (((PALKhPiFormula.all p φ).and (PALKhPiFormula.all p ψ)).imp
        (PALKhPiFormula.all p (φ.and ψ))) :=
    .gen hf hand_sub
  have hall₁ : SKhPALPiProvable P
      ((PALKhPiFormula.all p (φ.and ψ)).imp (PALKhPiFormula.all p φ)) :=
    all_imp_all p (.taut fun b ↦ by
      simp only [PALKhPiFormula.evalProp_imp, PALKhPiFormula.evalProp_and]
      cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl)
  have hall₂ : SKhPALPiProvable P
      ((PALKhPiFormula.all p (φ.and ψ)).imp (PALKhPiFormula.all p ψ)) :=
    all_imp_all p (.taut fun b ↦ by
      simp only [PALKhPiFormula.evalProp_imp, PALKhPiFormula.evalProp_and]
      cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl)
  have h2 : SKhPALPiProvable P
      ((PALKhPiFormula.all p (φ.and ψ)).imp
        ((PALKhPiFormula.all p φ).and (PALKhPiFormula.all p ψ))) :=
    .mp hall₁ (.mp hall₂ (.taut fun b ↦ by
      simp only [PALKhPiFormula.evalProp_imp, PALKhPiFormula.evalProp_and]
      cases (PALKhPiFormula.all p (φ.and ψ)).evalProp b <;>
        cases (PALKhPiFormula.all p φ).evalProp b <;>
        cases (PALKhPiFormula.all p ψ).evalProp b <;> rfl))
  exact biimp_of_imps h1 h2

lemma SKhPALPiProvable.all_imp_biimp {p : P} {χ ψ : PALKhPiFormula P} (hp : ¬ χ.IsFreeIn p) :
    SKhPALPiProvable P
      ((PALKhPiFormula.all p (χ.imp ψ)).biimp (χ.imp (PALKhPiFormula.all p ψ))) := by
  have hχ : SKhPALPiProvable P (χ.biimp (PALKhPiFormula.all p χ)) :=
    not_isFreeIn_biimp_all hp
  have h1 : SKhPALPiProvable P
      ((PALKhPiFormula.all p (χ.imp ψ)).imp (χ.imp (PALKhPiFormula.all p ψ))) :=
    .mp (.distA p χ ψ) (.mp hχ (.taut fun b ↦ by
      simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
        PALKhPiFormula.evalProp_and]
      cases (PALKhPiFormula.all p (χ.imp ψ)).evalProp b <;>
        cases (PALKhPiFormula.all p χ).evalProp b <;>
        cases (PALKhPiFormula.all p ψ).evalProp b <;> cases χ.evalProp b <;> rfl))
  have hsub : SKhPALPiProvable P ((PALKhPiFormula.all p ψ).imp ψ) := by
    have h := SKhPALPiProvable.subforall (P := P)
      (PALKhPiFormula.admissibleSubst_var (isFreeFor_var_self p ψ))
    rwa [PALKhPiFormula.substVar_var_self_eq] at h
  have hpre : SKhPALPiProvable P ((χ.imp (PALKhPiFormula.all p ψ)).imp (χ.imp ψ)) :=
    .mp hsub (.taut fun b ↦ by
      simp only [PALKhPiFormula.evalProp_imp]
      cases χ.evalProp b <;> cases (PALKhPiFormula.all p ψ).evalProp b <;> cases ψ.evalProp b <;>
        rfl)
  have hnf : ¬ (χ.imp (PALKhPiFormula.all p ψ)).IsFreeIn p := by
    rintro (h | h)
    · exact hp h
    · exact h.1 rfl
  have h2 : SKhPALPiProvable P
      ((χ.imp (PALKhPiFormula.all p ψ)).imp (PALKhPiFormula.all p (χ.imp ψ))) :=
    .gen hnf hpre
  exact biimp_of_imps h1 h2

end Helpers

/-! ### Elimination of $\mathsf{Kh}$ (`lem.redkh`) -/

section KhElimination
variable {P : Type u} [Infinite P]

private lemma reduceKhCore (α : PLTensorFormula P) :
    ∃ φ : PALKhPiFormula P, φ.IsKhFree ∧ SKhPALPiProvable P ((PALKhPiFormula.kh α).biimp φ) := by
  induction α with
  | var p =>
    refine ⟨.k (.var p), trivial, ?_⟩
    have hk : SKhPALPiProvable P ((PALKhPiFormula.kh (.var p)).imp (.k (.var p))) := by
      have h := SKhPALPiProvable.khK (.var p)
      rwa [PALKhPiFormula.ofPL_var] at h
    exact SKhPALPiProvable.biimp_of_imps hk (.kKhp p)
  | bot => exact ⟨.bot, trivial, .khBot⟩
  | and α β ih₁ ih₂ =>
    rcases ih₁ with ⟨φ₁, hkh₁, h₁⟩
    rcases ih₂ with ⟨φ₂, hkh₂, h₂⟩
    exact ⟨φ₁.and φ₂, ⟨hkh₁, hkh₂⟩,
      SKhPALPiProvable.biimp_trans (.khAnd α β) (SKhPALPiProvable.biimp_and h₁ h₂)⟩
  | or α β ih₁ ih₂ =>
    rcases ih₁ with ⟨φ₁, hkh₁, h₁⟩
    rcases ih₂ with ⟨φ₂, hkh₂, h₂⟩
    exact ⟨φ₁.or φ₂, ⟨hkh₁, hkh₂⟩,
      SKhPALPiProvable.biimp_trans (.khOr α β) (SKhPALPiProvable.biimp_or h₁ h₂)⟩
  | imp α β ih₁ ih₂ =>
    rcases ih₁ with ⟨φ₁, hkh₁, h₁⟩
    rcases ih₂ with ⟨φ₂, hkh₂, h₂⟩
    let p : P := freshVar (α.varList ++ β.varList)
    have hp : p ∉ α.varList ++ β.varList := freshVar_notMem (α.varList ++ β.varList)
    have hpα : p ∉ α.varSet := fun hm ↦
      hp (List.mem_append_left _ (PLTensorFormula.mem_varList_iff.mpr hm))
    have hpβ : p ∉ β.varSet := fun hm ↦
      hp (List.mem_append_right _ (PLTensorFormula.mem_varList_iff.mpr hm))
    refine ⟨.k (.all p (.announce (.var p) (φ₁.imp φ₂))), ⟨trivial, hkh₁, hkh₂⟩, ?_⟩
    exact SKhPALPiProvable.biimp_trans (.khImp hpα hpβ)
      (SKhPALPiProvable.biimp_k (SKhPALPiProvable.biimp_all p
        (SKhPALPiProvable.biimp_announce (SKhPALPiProvable.biimp_refl (.var p))
          (SKhPALPiProvable.biimp_imp h₁ h₂))))
  | tensor α β ih₁ ih₂ =>
    rcases ih₁ with ⟨φ₁, hkh₁, h₁⟩
    rcases ih₂ with ⟨φ₂, hkh₂, h₂⟩
    let p : P := freshVar (α.varList ++ β.varList)
    have hp : p ∉ α.varList ++ β.varList := freshVar_notMem (α.varList ++ β.varList)
    have hpα : p ∉ α.varSet := fun hm ↦
      hp (List.mem_append_left _ (PLTensorFormula.mem_varList_iff.mpr hm))
    have hpβ : p ∉ β.varSet := fun hm ↦
      hp (List.mem_append_right _ (PLTensorFormula.mem_varList_iff.mpr hm))
    refine ⟨PALKhPiFormula.ex p
        (.k ((PALKhPiFormula.announce (PALKhPiFormula.var p) φ₁).and
          (PALKhPiFormula.announce (PALKhPiFormula.var p).neg φ₂))),
      ?_, ?_⟩
    · simp [PALKhPiFormula.ex_def, PALKhPiFormula.neg_def, hkh₁, hkh₂]
    · exact SKhPALPiProvable.biimp_trans (.khTensor hpα hpβ)
        (SKhPALPiProvable.biimp_ex p (SKhPALPiProvable.biimp_k
          (SKhPALPiProvable.biimp_and
            (SKhPALPiProvable.biimp_announce
              (SKhPALPiProvable.biimp_refl (PALKhPiFormula.var p)) h₁)
            (SKhPALPiProvable.biimp_announce
              (SKhPALPiProvable.biimp_refl (PALKhPiFormula.var p).neg) h₂))))

/-- **Lemma (`lem.redkh`)**: Every $\mathbf{PALKh\Pi}$-formula is provably equivalent in
$\mathsf{S5KhPAL\Pi^+}$ to a $\mathsf{Kh}$-free formula ($\mathbf{PAL\Pi}$). -/
theorem SKhPALPiProvable.reduceKh (φ : PALKhPiFormula P) :
    ∃ φ' : PALKhPiFormula P, φ'.IsKhFree ∧ SKhPALPiProvable P (φ.biimp φ') := by
  induction φ with
  | var p => exact ⟨.var p, trivial, biimp_refl _⟩
  | bot => exact ⟨.bot, trivial, biimp_refl _⟩
  | and _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨ψ₁, hkh₁, h₁⟩
    rcases ih₂ with ⟨ψ₂, hkh₂, h₂⟩
    exact ⟨ψ₁.and ψ₂, ⟨hkh₁, hkh₂⟩, biimp_and h₁ h₂⟩
  | or _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨ψ₁, hkh₁, h₁⟩
    rcases ih₂ with ⟨ψ₂, hkh₂, h₂⟩
    exact ⟨ψ₁.or ψ₂, ⟨hkh₁, hkh₂⟩, biimp_or h₁ h₂⟩
  | tensor _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨ψ₁, hkh₁, h₁⟩
    rcases ih₂ with ⟨ψ₂, hkh₂, h₂⟩
    exact ⟨ψ₁.tensor ψ₂, ⟨hkh₁, hkh₂⟩, biimp_tensor h₁ h₂⟩
  | imp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨ψ₁, hkh₁, h₁⟩
    rcases ih₂ with ⟨ψ₂, hkh₂, h₂⟩
    exact ⟨ψ₁.imp ψ₂, ⟨hkh₁, hkh₂⟩, biimp_imp h₁ h₂⟩
  | k _ ih =>
    rcases ih with ⟨ψ, hkh, h⟩
    exact ⟨.k ψ, hkh, biimp_k h⟩
  | kh α => exact reduceKhCore α
  | all p _ ih =>
    rcases ih with ⟨ψ, hkh, h⟩
    exact ⟨.all p ψ, hkh, biimp_all p h⟩
  | announce _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨χ', hkh₁, h₁⟩
    rcases ih₂ with ⟨ψ', hkh₂, h₂⟩
    exact ⟨.announce χ' ψ', ⟨hkh₁, hkh₂⟩, biimp_announce h₁ h₂⟩

end KhElimination

/-! ### Announcement Rank and Elimination of $[\cdot]$ (`lem.anrank`, `lem.redan`, `lem.express`) -/

namespace PALKhPiFormula

/-- Structural formula size invariant under variable-for-variable substitution. -/
def formulaSize {P : Type u} : PALKhPiFormula P → ℕ
  | var _ | bot | kh _ => 1
  | and φ ψ | or φ ψ | tensor φ ψ | imp φ ψ | announce φ ψ => φ.formulaSize + ψ.formulaSize + 1
  | k φ | all _ φ => φ.formulaSize + 1

@[simp] lemma formulaSize_var {P : Type u} (p : P) : (var p).formulaSize = 1 := rfl
@[simp] lemma formulaSize_bot {P : Type u} : (bot : PALKhPiFormula P).formulaSize = 1 := rfl
@[simp] lemma formulaSize_kh {P : Type u} (α : PLTensorFormula P) :
    (kh α).formulaSize = 1 := rfl
@[simp] lemma formulaSize_and {P : Type u} (φ ψ : PALKhPiFormula P) :
    (φ.and ψ).formulaSize = φ.formulaSize + ψ.formulaSize + 1 := rfl
@[simp] lemma formulaSize_or {P : Type u} (φ ψ : PALKhPiFormula P) :
    (φ.or ψ).formulaSize = φ.formulaSize + ψ.formulaSize + 1 := rfl
@[simp] lemma formulaSize_tensor {P : Type u} (φ ψ : PALKhPiFormula P) :
    (φ.tensor ψ).formulaSize = φ.formulaSize + ψ.formulaSize + 1 := rfl
@[simp] lemma formulaSize_imp {P : Type u} (φ ψ : PALKhPiFormula P) :
    (φ.imp ψ).formulaSize = φ.formulaSize + ψ.formulaSize + 1 := rfl
@[simp] lemma formulaSize_k {P : Type u} (φ : PALKhPiFormula P) :
    (k φ).formulaSize = φ.formulaSize + 1 := rfl
@[simp] lemma formulaSize_all {P : Type u} (p : P) (φ : PALKhPiFormula P) :
    (all p φ).formulaSize = φ.formulaSize + 1 := rfl
@[simp] lemma formulaSize_announce {P : Type u} (χ φ : PALKhPiFormula P) :
    (announce χ φ).formulaSize = χ.formulaSize + φ.formulaSize + 1 := rfl

lemma formulaSize_substVar_var {P : Type u} (p q : P) (φ : PALKhPiFormula P) :
    (φ.substVar p (.var q)).formulaSize = φ.formulaSize := by
  induction φ with
  | var r => by_cases h : r = p <;> simp [h]
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | k _ ih => simp [ih]
  | kh α =>
    change (substVar (kh α) p (var q)).formulaSize = 1
    dsimp only [substVar]
    cases (var q : PALKhPiFormula P).toPL? <;> rfl
  | all r _ ih => by_cases h : r = p <;> simp [h, ih]

/-- Announcement rank $\arank(\varphi)$ measuring nested public announcements. -/
def arank {P : Type u} : PALKhPiFormula P → ℕ
  | var _ | bot | kh _ => 0
  | and φ ψ | or φ ψ | tensor φ ψ | imp φ ψ => max φ.arank ψ.arank
  | k φ | all _ φ => φ.arank
  | announce χ φ => φ.arank + χ.arank + 1

@[simp] lemma arank_var {P : Type u} (p : P) : (var p).arank = 0 := rfl
@[simp] lemma arank_bot {P : Type u} : (bot : PALKhPiFormula P).arank = 0 := rfl
@[simp] lemma arank_kh {P : Type u} (α : PLTensorFormula P) : (kh α).arank = 0 := rfl
@[simp] lemma arank_and {P : Type u} (φ ψ : PALKhPiFormula P) :
    (φ.and ψ).arank = max φ.arank ψ.arank := rfl
@[simp] lemma arank_or {P : Type u} (φ ψ : PALKhPiFormula P) :
    (φ.or ψ).arank = max φ.arank ψ.arank := rfl
@[simp] lemma arank_tensor {P : Type u} (φ ψ : PALKhPiFormula P) :
    (φ.tensor ψ).arank = max φ.arank ψ.arank := rfl
@[simp] lemma arank_imp {P : Type u} (φ ψ : PALKhPiFormula P) :
    (φ.imp ψ).arank = max φ.arank ψ.arank := rfl
@[simp] lemma arank_k {P : Type u} (φ : PALKhPiFormula P) : (k φ).arank = φ.arank := rfl
@[simp] lemma arank_all {P : Type u} (p : P) (φ : PALKhPiFormula P) :
    (all p φ).arank = φ.arank := rfl
@[simp] lemma arank_announce {P : Type u} (χ φ : PALKhPiFormula P) :
    (announce χ φ).arank = φ.arank + χ.arank + 1 := rfl

lemma arank_eq_zero_of_isAnnounceFree {P : Type u} {φ : PALKhPiFormula P}
    (h : φ.IsAnnounceFree) : φ.arank = 0 := by
  induction φ with
  | var _ | bot | kh _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [ih₁ h.1, ih₂ h.2]
  | k _ ih | all _ _ ih => exact ih h
  | announce _ _ => exact h.elim

end PALKhPiFormula

section AnnounceElimination
variable {P : Type u} [Infinite P]

private lemma reduceAnnounce_of_isELPi (n : ℕ) :
    ∀ ψ : PALKhPiFormula P, ψ.formulaSize ≤ n → ψ.IsELPi →
      ∀ χ : PALKhPiFormula P, χ.IsELPi →
        ∃ φ : PALKhPiFormula P, φ.IsELPi ∧
          SKhPALPiProvable P ((PALKhPiFormula.announce χ ψ).biimp φ) := by
  induction n with
  | zero =>
    intro ψ hsz _ _ _
    cases ψ <;> simp at hsz
  | succ n ih =>
    intro ψ hsz hψ χ hχ
    cases ψ with
    | var p =>
      exact ⟨χ.imp (.var p), ⟨⟨hχ.1, trivial⟩, ⟨hχ.2, trivial⟩⟩, .anVar χ p⟩
    | bot =>
      exact ⟨χ.imp .bot, ⟨⟨hχ.1, trivial⟩, ⟨hχ.2, trivial⟩⟩, .anBot χ⟩
    | and ψ₁ ψ₂ =>
      simp only [PALKhPiFormula.formulaSize_and] at hsz
      rcases ih ψ₁ (by omega) ⟨hψ.1.1, hψ.2.1⟩ χ hχ with ⟨φ₁, hφ₁, h₁⟩
      rcases ih ψ₂ (by omega) ⟨hψ.1.2, hψ.2.2⟩ χ hχ with ⟨φ₂, hφ₂, h₂⟩
      exact ⟨φ₁.and φ₂, ⟨⟨hφ₁.1, hφ₂.1⟩, ⟨hφ₁.2, hφ₂.2⟩⟩,
        SKhPALPiProvable.biimp_trans (.anAnd χ ψ₁ ψ₂) (SKhPALPiProvable.biimp_and h₁ h₂)⟩
    | or ψ₁ ψ₂ =>
      simp only [PALKhPiFormula.formulaSize_or] at hsz
      rcases ih ψ₁ (by omega) ⟨hψ.1.1, hψ.2.1⟩ χ hχ with ⟨φ₁, hφ₁, h₁⟩
      rcases ih ψ₂ (by omega) ⟨hψ.1.2, hψ.2.2⟩ χ hχ with ⟨φ₂, hφ₂, h₂⟩
      exact ⟨φ₁.or φ₂, ⟨⟨hφ₁.1, hφ₂.1⟩, ⟨hφ₁.2, hφ₂.2⟩⟩,
        SKhPALPiProvable.biimp_trans (.anOr χ ψ₁ ψ₂) (SKhPALPiProvable.biimp_or h₁ h₂)⟩
    | tensor ψ₁ ψ₂ =>
      simp only [PALKhPiFormula.formulaSize_tensor] at hsz
      rcases ih ψ₁ (by omega) ⟨hψ.1.1, hψ.2.1⟩ χ hχ with ⟨φ₁, hφ₁, h₁⟩
      rcases ih ψ₂ (by omega) ⟨hψ.1.2, hψ.2.2⟩ χ hχ with ⟨φ₂, hφ₂, h₂⟩
      exact ⟨φ₁.tensor φ₂, ⟨⟨hφ₁.1, hφ₂.1⟩, ⟨hφ₁.2, hφ₂.2⟩⟩,
        SKhPALPiProvable.biimp_trans (.anTensor χ ψ₁ ψ₂)
          (SKhPALPiProvable.biimp_tensor h₁ h₂)⟩
    | imp ψ₁ ψ₂ =>
      simp only [PALKhPiFormula.formulaSize_imp] at hsz
      rcases ih ψ₁ (by omega) ⟨hψ.1.1, hψ.2.1⟩ χ hχ with ⟨φ₁, hφ₁, h₁⟩
      rcases ih ψ₂ (by omega) ⟨hψ.1.2, hψ.2.2⟩ χ hχ with ⟨φ₂, hφ₂, h₂⟩
      exact ⟨φ₁.imp φ₂, ⟨⟨hφ₁.1, hφ₂.1⟩, ⟨hφ₁.2, hφ₂.2⟩⟩,
        SKhPALPiProvable.biimp_trans (.anImp χ ψ₁ ψ₂) (SKhPALPiProvable.biimp_imp h₁ h₂)⟩
    | k ψ' =>
      simp only [PALKhPiFormula.formulaSize_k] at hsz
      rcases ih ψ' (by omega) hψ χ hχ with ⟨φ', hφ', h'⟩
      exact ⟨χ.imp (.k φ'), ⟨⟨hχ.1, hφ'.1⟩, ⟨hχ.2, hφ'.2⟩⟩,
        SKhPALPiProvable.biimp_trans (.anK χ ψ')
          (SKhPALPiProvable.biimp_imp (SKhPALPiProvable.biimp_refl χ)
            (SKhPALPiProvable.biimp_k h'))⟩
    | kh _ => exact hψ.1.elim
    | announce _ _ => exact hψ.2.elim
    | all p ψ' =>
      simp only [PALKhPiFormula.formulaSize_all] at hsz
      let q : P := freshVar (χ.allVarList ++ ψ'.allVarList)
      have hq : q ∉ χ.allVarList ++ ψ'.allVarList := freshVar_notMem (χ.allVarList ++ ψ'.allVarList)
      have hqχ : ¬ χ.IsFreeIn q := fun hf ↦
        hq (List.mem_append_left _ (PALKhPiFormula.mem_allVarList_of_isFreeIn hf))
      have hqψ' : q ∉ ψ'.allVarList := fun hm ↦ hq (List.mem_append_right _ hm)
      have hα := SKhPALPiProvable.all_biimp_all_substVar (p := p) hqψ'
      let ψ'' : PALKhPiFormula P := ψ'.substVar p (.var q)
      have hψ''_el : ψ''.IsELPi :=
        PALKhPiFormula.IsELPi.substVar ⟨trivial, trivial⟩ hψ
      have hψ''_sz : ψ''.formulaSize ≤ n := by
        dsimp only [ψ'']
        rw [PALKhPiFormula.formulaSize_substVar_var]
        omega
      rcases ih ψ'' hψ''_sz hψ''_el χ hχ with ⟨φ', hφ', h'⟩
      refine ⟨.all q φ', hφ', ?_⟩
      exact SKhPALPiProvable.biimp_trans
        (SKhPALPiProvable.biimp_announce (SKhPALPiProvable.biimp_refl χ) hα)
        (SKhPALPiProvable.biimp_trans (.anAll hqχ) (SKhPALPiProvable.biimp_all q h'))

/-- **Lemma (`lem.redan`)**: Every $\mathsf{Kh}$-free formula ($\mathbf{PAL\Pi}$) is provably
equivalent in $\mathsf{S5KhPAL\Pi^+}$ to an $\mathbf{EL\Pi}$-formula. -/
theorem SKhPALPiProvable.reduceAnnounce {φ : PALKhPiFormula P} (h : φ.IsKhFree) :
    ∃ φ' : PALKhPiFormula P, φ'.IsELPi ∧ SKhPALPiProvable P (φ.biimp φ') := by
  induction φ with
  | var p => exact ⟨.var p, ⟨trivial, trivial⟩, biimp_refl _⟩
  | bot => exact ⟨.bot, ⟨trivial, trivial⟩, biimp_refl _⟩
  | and _ _ ih₁ ih₂ =>
    rcases ih₁ h.1 with ⟨ψ₁, h₁, hp₁⟩
    rcases ih₂ h.2 with ⟨ψ₂, h₂, hp₂⟩
    exact ⟨ψ₁.and ψ₂, ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩, biimp_and hp₁ hp₂⟩
  | or _ _ ih₁ ih₂ =>
    rcases ih₁ h.1 with ⟨ψ₁, h₁, hp₁⟩
    rcases ih₂ h.2 with ⟨ψ₂, h₂, hp₂⟩
    exact ⟨ψ₁.or ψ₂, ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩, biimp_or hp₁ hp₂⟩
  | tensor _ _ ih₁ ih₂ =>
    rcases ih₁ h.1 with ⟨ψ₁, h₁, hp₁⟩
    rcases ih₂ h.2 with ⟨ψ₂, h₂, hp₂⟩
    exact ⟨ψ₁.tensor ψ₂, ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩, biimp_tensor hp₁ hp₂⟩
  | imp _ _ ih₁ ih₂ =>
    rcases ih₁ h.1 with ⟨ψ₁, h₁, hp₁⟩
    rcases ih₂ h.2 with ⟨ψ₂, h₂, hp₂⟩
    exact ⟨ψ₁.imp ψ₂, ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩, biimp_imp hp₁ hp₂⟩
  | k _ ih =>
    rcases ih h with ⟨ψ, hψ, hp⟩
    exact ⟨.k ψ, hψ, biimp_k hp⟩
  | kh _ => exact h.elim
  | all p _ ih =>
    rcases ih h with ⟨ψ, hψ, hp⟩
    exact ⟨.all p ψ, hψ, biimp_all p hp⟩
  | announce χ ψ ih₁ ih₂ =>
    rcases ih₁ h.1 with ⟨χ', hχ', h₁⟩
    rcases ih₂ h.2 with ⟨ψ', hψ', h₂⟩
    rcases reduceAnnounce_of_isELPi ψ'.formulaSize ψ' le_rfl hψ' χ' hχ' with ⟨φ', hφ', h₃⟩
    exact ⟨φ', hφ', biimp_trans (biimp_announce h₁ h₂) h₃⟩

/-- **Lemma (`lem.anrank`)**: Every $\mathbf{PAL\Pi}$-formula of the form $[\chi]\psi$ is provably
equivalent in $\mathsf{S5KhPAL\Pi^+}$ to a $\mathbf{PAL\Pi}$-formula of strictly lower
announcement rank. -/
theorem SKhPALPiProvable.reduceAnnounceRank {χ ψ : PALKhPiFormula P}
    (hχ : χ.IsKhFree) (hψ : ψ.IsKhFree) :
    ∃ φ : PALKhPiFormula P, φ.IsKhFree ∧
      φ.arank < (PALKhPiFormula.announce χ ψ).arank ∧
      SKhPALPiProvable P ((PALKhPiFormula.announce χ ψ).biimp φ) := by
  rcases SKhPALPiProvable.reduceAnnounce (φ := PALKhPiFormula.announce χ ψ) ⟨hχ, hψ⟩ with
    ⟨φ, hEL, hprov⟩
  refine ⟨φ, hEL.1, ?_, hprov⟩
  rw [PALKhPiFormula.arank_eq_zero_of_isAnnounceFree hEL.2, PALKhPiFormula.arank_announce]
  omega

/-- **Lemma (`lem.express`)**: Every $\mathbf{PALKh\Pi}$-formula is provably equivalent in
$\mathsf{S5KhPAL\Pi^+}$ to an $\mathbf{EL\Pi}$-formula. -/
theorem SKhPALPiProvable.reduceToELPi (φ : PALKhPiFormula P) :
    ∃ φ' : PALKhPiFormula P, φ'.IsELPi ∧ SKhPALPiProvable P (φ.biimp φ') := by
  rcases SKhPALPiProvable.reduceKh φ with ⟨ψ, hkh, h₁⟩
  rcases SKhPALPiProvable.reduceAnnounce hkh with ⟨φ', hEL, h₂⟩
  exact ⟨φ', hEL, biimp_trans h₁ h₂⟩

/-- **Theorem (`thm.express`)**: Over infinite atom vocabularies, $\mathbf{PALKh\Pi}$ and
$\mathbf{EL\Pi}$ are equally expressive across all epistemic models: every formula $\varphi$ is
globally equivalent to an $\mathbf{EL\Pi}$-formula $\varphi'$. -/
theorem PALKhPiFormula.exists_isELPi_valid_biimp (φ : PALKhPiFormula P) :
    ∃ φ' : PALKhPiFormula P, φ'.IsELPi ∧ (φ.biimp φ').Valid.{u, w} := by
  rcases SKhPALPiProvable.reduceToELPi φ with ⟨φ', hEL, hprov⟩
  exact ⟨φ', hEL, hprov.valid⟩

end AnnounceElimination

/-! ### Derived Announcement Principles $\Anid$ and $\Anexists$ -/

section AnidAndAnexists
variable {P : Type u} [Infinite P]

private lemma anid_of_isELPi (n : ℕ) :
    ∀ φ : PALKhPiFormula P, φ.formulaSize ≤ n → φ.IsELPi →
      ∀ χ : PALKhPiFormula P,
        SKhPALPiProvable P ((PALKhPiFormula.announce χ φ).biimp
          (χ.imp (PALKhPiFormula.announce χ φ))) := by
  induction n with
  | zero =>
    intro φ hsz _ _
    cases φ <;> simp at hsz
  | succ n ih =>
    intro φ hsz hEL χ
    cases φ with
    | var p =>
      exact SKhPALPiProvable.biimp_trans (.anVar χ p)
        (SKhPALPiProvable.biimp_trans
          (.taut fun b ↦ by
            simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
              PALKhPiFormula.evalProp_and]
            cases χ.evalProp b <;> cases (PALKhPiFormula.var p).evalProp b <;> rfl)
          (SKhPALPiProvable.biimp_imp (SKhPALPiProvable.biimp_refl χ)
            (SKhPALPiProvable.biimp_symm (.anVar χ p))))
    | bot =>
      exact SKhPALPiProvable.biimp_trans (.anBot χ)
        (SKhPALPiProvable.biimp_trans
          (.taut fun b ↦ by
            simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
              PALKhPiFormula.evalProp_and, PALKhPiFormula.evalProp_bot]
            cases χ.evalProp b <;> rfl)
          (SKhPALPiProvable.biimp_imp (SKhPALPiProvable.biimp_refl χ)
            (SKhPALPiProvable.biimp_symm (.anBot χ))))
    | and φ₁ φ₂ =>
      simp only [PALKhPiFormula.formulaSize_and] at hsz
      have ih₁ := ih φ₁ (by omega) ⟨hEL.1.1, hEL.2.1⟩ χ
      have ih₂ := ih φ₂ (by omega) ⟨hEL.1.2, hEL.2.2⟩ χ
      exact SKhPALPiProvable.biimp_trans (.anAnd χ φ₁ φ₂)
        (SKhPALPiProvable.biimp_trans (SKhPALPiProvable.biimp_and ih₁ ih₂)
          (SKhPALPiProvable.biimp_trans
            (.taut fun b ↦ by
              simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
                PALKhPiFormula.evalProp_and]
              cases χ.evalProp b <;>
                cases (PALKhPiFormula.announce χ φ₁).evalProp b <;>
                cases (PALKhPiFormula.announce χ φ₂).evalProp b <;> rfl)
            (SKhPALPiProvable.biimp_imp (SKhPALPiProvable.biimp_refl χ)
              (SKhPALPiProvable.biimp_symm (.anAnd χ φ₁ φ₂)))))
    | or φ₁ φ₂ =>
      simp only [PALKhPiFormula.formulaSize_or] at hsz
      have ih₁ := ih φ₁ (by omega) ⟨hEL.1.1, hEL.2.1⟩ χ
      have ih₂ := ih φ₂ (by omega) ⟨hEL.1.2, hEL.2.2⟩ χ
      exact SKhPALPiProvable.biimp_trans (.anOr χ φ₁ φ₂)
        (SKhPALPiProvable.biimp_trans (SKhPALPiProvable.biimp_or ih₁ ih₂)
          (SKhPALPiProvable.biimp_trans
            (.taut fun b ↦ by
              simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
                PALKhPiFormula.evalProp_and, PALKhPiFormula.evalProp_or]
              cases χ.evalProp b <;>
                cases (PALKhPiFormula.announce χ φ₁).evalProp b <;>
                cases (PALKhPiFormula.announce χ φ₂).evalProp b <;> rfl)
            (SKhPALPiProvable.biimp_imp (SKhPALPiProvable.biimp_refl χ)
              (SKhPALPiProvable.biimp_symm (.anOr χ φ₁ φ₂)))))
    | tensor φ₁ φ₂ =>
      simp only [PALKhPiFormula.formulaSize_tensor] at hsz
      have ih₁ := ih φ₁ (by omega) ⟨hEL.1.1, hEL.2.1⟩ χ
      have ih₂ := ih φ₂ (by omega) ⟨hEL.1.2, hEL.2.2⟩ χ
      exact SKhPALPiProvable.biimp_trans (.anTensor χ φ₁ φ₂)
        (SKhPALPiProvable.biimp_trans (SKhPALPiProvable.biimp_tensor ih₁ ih₂)
          (SKhPALPiProvable.biimp_trans
            (.taut fun b ↦ by
              simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
                PALKhPiFormula.evalProp_and, PALKhPiFormula.evalProp_tensor]
              cases χ.evalProp b <;>
                cases (PALKhPiFormula.announce χ φ₁).evalProp b <;>
                cases (PALKhPiFormula.announce χ φ₂).evalProp b <;> rfl)
            (SKhPALPiProvable.biimp_imp (SKhPALPiProvable.biimp_refl χ)
              (SKhPALPiProvable.biimp_symm (.anTensor χ φ₁ φ₂)))))
    | imp φ₁ φ₂ =>
      simp only [PALKhPiFormula.formulaSize_imp] at hsz
      have ih₁ := ih φ₁ (by omega) ⟨hEL.1.1, hEL.2.1⟩ χ
      have ih₂ := ih φ₂ (by omega) ⟨hEL.1.2, hEL.2.2⟩ χ
      exact SKhPALPiProvable.biimp_trans (.anImp χ φ₁ φ₂)
        (SKhPALPiProvable.biimp_trans (SKhPALPiProvable.biimp_imp ih₁ ih₂)
          (SKhPALPiProvable.biimp_trans
            (.taut fun b ↦ by
              simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
                PALKhPiFormula.evalProp_and]
              cases χ.evalProp b <;>
                cases (PALKhPiFormula.announce χ φ₁).evalProp b <;>
                cases (PALKhPiFormula.announce χ φ₂).evalProp b <;> rfl)
            (SKhPALPiProvable.biimp_imp (SKhPALPiProvable.biimp_refl χ)
              (SKhPALPiProvable.biimp_symm (.anImp χ φ₁ φ₂)))))
    | k ψ =>
      exact SKhPALPiProvable.biimp_trans (.anK χ ψ)
        (SKhPALPiProvable.biimp_trans
          (.taut fun b ↦ by
            simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
              PALKhPiFormula.evalProp_and]
            cases χ.evalProp b <;>
              cases (PALKhPiFormula.k (PALKhPiFormula.announce χ ψ)).evalProp b <;> rfl)
          (SKhPALPiProvable.biimp_imp (SKhPALPiProvable.biimp_refl χ)
            (SKhPALPiProvable.biimp_symm (.anK χ ψ))))
    | kh _ => exact hEL.1.elim
    | announce _ _ => exact hEL.2.elim
    | all p ψ =>
      simp only [PALKhPiFormula.formulaSize_all] at hsz
      let q : P := freshVar (χ.allVarList ++ ψ.allVarList)
      have hq : q ∉ χ.allVarList ++ ψ.allVarList := freshVar_notMem (χ.allVarList ++ ψ.allVarList)
      have hqχ : ¬ χ.IsFreeIn q := fun hf ↦
        hq (List.mem_append_left _ (PALKhPiFormula.mem_allVarList_of_isFreeIn hf))
      have hqψ : q ∉ ψ.allVarList := fun hm ↦ hq (List.mem_append_right _ hm)
      have hα := SKhPALPiProvable.all_biimp_all_substVar (p := p) hqψ
      let ψ' : PALKhPiFormula P := ψ.substVar p (.var q)
      have hψ'_el : ψ'.IsELPi := PALKhPiFormula.IsELPi.substVar ⟨trivial, trivial⟩ hEL
      have hψ'_sz : ψ'.formulaSize ≤ n := by
        dsimp only [ψ']
        rw [PALKhPiFormula.formulaSize_substVar_var]
        omega
      have ih' := ih ψ' hψ'_sz hψ'_el χ
      have hqstep : SKhPALPiProvable P
          ((PALKhPiFormula.announce χ (PALKhPiFormula.all q ψ')).biimp
            (χ.imp (PALKhPiFormula.announce χ (PALKhPiFormula.all q ψ')))) :=
        SKhPALPiProvable.biimp_trans (.anAll hqχ)
          (SKhPALPiProvable.biimp_trans (SKhPALPiProvable.biimp_all q ih')
            (SKhPALPiProvable.biimp_trans (SKhPALPiProvable.all_imp_biimp hqχ)
              (SKhPALPiProvable.biimp_imp (SKhPALPiProvable.biimp_refl χ)
                (SKhPALPiProvable.biimp_symm (.anAll hqχ)))))
      have hleft := SKhPALPiProvable.biimp_announce (SKhPALPiProvable.biimp_refl χ) hα
      have hright := SKhPALPiProvable.biimp_imp (SKhPALPiProvable.biimp_refl χ)
        (SKhPALPiProvable.biimp_symm hleft)
      exact SKhPALPiProvable.biimp_trans hleft (SKhPALPiProvable.biimp_trans hqstep hright)

/-- **Derived principle (`\Anid`)**: for any formulas $\chi, \varphi \in \mathbf{PALKh\Pi}$,
$\vdash [\chi]\varphi \leftrightarrow (\chi \to [\chi]\varphi)$. -/
theorem SKhPALPiProvable.anid (χ φ : PALKhPiFormula P) :
    SKhPALPiProvable P
      ((PALKhPiFormula.announce χ φ).biimp (χ.imp (PALKhPiFormula.announce χ φ))) := by
  rcases SKhPALPiProvable.reduceToELPi φ with ⟨φ', hEL, heq⟩
  have h1 := biimp_announce (biimp_refl χ) heq
  have h2 := anid_of_isELPi φ'.formulaSize φ' le_rfl hEL χ
  have h3 := biimp_imp (biimp_refl χ) (biimp_symm h1)
  exact biimp_trans h1 (biimp_trans h2 h3)

/-- **Derived principle (`\Anexists`)**: for any $p$ not free in $\chi$,
$\vdash [\chi]\exists p\,\varphi \leftrightarrow \exists p\,[\chi]\varphi$. -/
theorem SKhPALPiProvable.anexists {χ φ : PALKhPiFormula P} {p : P} (hp : ¬ χ.IsFreeIn p) :
    SKhPALPiProvable P
      ((PALKhPiFormula.announce χ (PALKhPiFormula.ex p φ)).biimp
        (PALKhPiFormula.ex p (PALKhPiFormula.announce χ φ))) := by
  have s106 : SKhPALPiProvable P
      ((PALKhPiFormula.announce χ (PALKhPiFormula.ex p φ)).biimp
        ((PALKhPiFormula.announce χ (PALKhPiFormula.all p φ.neg)).imp
          (PALKhPiFormula.announce χ .bot))) :=
    .anImp χ (PALKhPiFormula.all p φ.neg) .bot
  have s107 : SKhPALPiProvable P
      (((PALKhPiFormula.announce χ (PALKhPiFormula.all p φ.neg)).imp
          (PALKhPiFormula.announce χ .bot)).biimp
        ((PALKhPiFormula.all p (PALKhPiFormula.announce χ φ.neg)).imp (χ.imp .bot))) :=
    biimp_imp (.anAll hp) (.anBot χ)
  have s108 : SKhPALPiProvable P
      (((PALKhPiFormula.all p (PALKhPiFormula.announce χ φ.neg)).imp (χ.imp .bot)).biimp
        (((PALKhPiFormula.all p (PALKhPiFormula.announce χ φ.neg)).and χ).imp .bot)) :=
    .taut fun b ↦ by
      simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
        PALKhPiFormula.evalProp_and, PALKhPiFormula.evalProp_bot]
      cases (PALKhPiFormula.all p (PALKhPiFormula.announce χ φ.neg)).evalProp b <;>
        cases χ.evalProp b <;> rfl
  have s109 : SKhPALPiProvable P
      ((((PALKhPiFormula.all p (PALKhPiFormula.announce χ φ.neg)).and χ).imp .bot).biimp
        (((PALKhPiFormula.all p (PALKhPiFormula.announce χ φ.neg)).and
          (PALKhPiFormula.all p χ)).imp .bot)) :=
    biimp_imp (biimp_and (biimp_refl _) (not_isFreeIn_biimp_all hp)) (biimp_refl .bot)
  have s110 : SKhPALPiProvable P
      ((((PALKhPiFormula.all p (PALKhPiFormula.announce χ φ.neg)).and
          (PALKhPiFormula.all p χ)).imp .bot).biimp
        ((PALKhPiFormula.all p ((PALKhPiFormula.announce χ φ.neg).and χ)).imp .bot)) :=
    biimp_imp (all_and_biimp p (PALKhPiFormula.announce χ φ.neg) χ) (biimp_refl .bot)
  have hbot : SKhPALPiProvable P
      (((PALKhPiFormula.announce χ φ.neg).and χ).biimp
        (((PALKhPiFormula.announce χ φ).imp .bot).and χ)) := by
    have h1 : SKhPALPiProvable P
        ((PALKhPiFormula.announce χ φ.neg).biimp
          ((PALKhPiFormula.announce χ φ).imp (PALKhPiFormula.announce χ .bot))) :=
      .anImp χ φ .bot
    have h2 : SKhPALPiProvable P
        (((PALKhPiFormula.announce χ φ).imp (PALKhPiFormula.announce χ .bot)).biimp
          ((PALKhPiFormula.announce χ φ).imp (χ.imp .bot))) :=
      biimp_imp (biimp_refl _) (.anBot χ)
    have h3 : SKhPALPiProvable P
        ((((PALKhPiFormula.announce χ φ).imp (χ.imp .bot)).and χ).biimp
          (((PALKhPiFormula.announce χ φ).imp .bot).and χ)) :=
      .taut fun b ↦ by
        simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
          PALKhPiFormula.evalProp_and, PALKhPiFormula.evalProp_bot]
        cases (PALKhPiFormula.announce χ φ).evalProp b <;> cases χ.evalProp b <;> rfl
    exact biimp_trans (biimp_and (biimp_trans h1 h2) (biimp_refl χ)) h3
  have hanid_step : SKhPALPiProvable P
      ((((PALKhPiFormula.announce χ φ).imp .bot).and χ).biimp
        ((PALKhPiFormula.announce χ φ).imp .bot)) := by
    have h := anid χ φ
    have ht : SKhPALPiProvable P
        ((((χ.imp (PALKhPiFormula.announce χ φ)).imp .bot).and χ).biimp
          ((χ.imp (PALKhPiFormula.announce χ φ)).imp .bot)) :=
      .taut fun b ↦ by
        simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
          PALKhPiFormula.evalProp_and, PALKhPiFormula.evalProp_bot]
        cases χ.evalProp b <;> cases (PALKhPiFormula.announce χ φ).evalProp b <;> rfl
    exact biimp_trans
      (biimp_and (biimp_imp h (biimp_refl .bot)) (biimp_refl χ))
      (biimp_trans ht (biimp_imp (biimp_symm h) (biimp_refl .bot)))
  have s111_114 : SKhPALPiProvable P
      ((PALKhPiFormula.all p ((PALKhPiFormula.announce χ φ.neg).and χ)).imp .bot |>.biimp
        (PALKhPiFormula.ex p (PALKhPiFormula.announce χ φ))) :=
    biimp_imp (biimp_all p (biimp_trans hbot hanid_step)) (biimp_refl .bot)
  exact biimp_trans s106 (biimp_trans s107 (biimp_trans s108
    (biimp_trans s109 (biimp_trans s110 s111_114))))

end AnidAndAnexists

end Papers.arxiv_2203_13970
