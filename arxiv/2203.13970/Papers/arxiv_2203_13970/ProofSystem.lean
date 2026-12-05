module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.Substitution

/-!
# Proof Systems $\mathsf{S5KhPAL\Pi^+}$ and $\mathsf{S5\Pi^+}$ and Soundness

Formalization of the Hilbert-style proof systems $\mathsf{S5KhPAL\Pi^+}$ (`SKhPALPiProvable`) and
$\mathsf{S5\Pi^+}$ (`S5PiProvable`), soundness over all epistemic models (`SKhPALPiProvable.valid`,
`S5PiProvable.valid`), embedding of $\mathsf{S5\Pi^+}$ into $\mathsf{S5KhPAL\Pi^+}$, injective atom
renaming in $\mathsf{S5\Pi^+}$, derived equivalence combinators, and quantifier alpha-renaming,
proved under standard Lean axioms.

## Main declarations

- Proof systems: `SKhPALPiProvable`, `S5PiProvable`, `S5PiProvable.isELPi`,
  `S5PiProvable.to_skhPALPi`, `S5PiProvable.mapVar_of_injective`.
- Soundness (`thm.soundness`): `SKhPALPiProvable.valid`, `S5PiProvable.valid`.
- Derived combinators & variable management: `SKhPALPiProvable.biimp_refl`,
  `SKhPALPiProvable.biimp_symm`, `SKhPALPiProvable.biimp_trans`, `SKhPALPiProvable.biimp_and`,
  `SKhPALPiProvable.biimp_or`, `SKhPALPiProvable.biimp_tensor`, `SKhPALPiProvable.biimp_imp`,
  `SKhPALPiProvable.biimp_k`, `SKhPALPiProvable.biimp_all`, `SKhPALPiProvable.biimp_announce`,
  `freshVar`, `SKhPALPiProvable.all_biimp_all_substVar`,
  `SKhPALPiProvable.not_isFreeIn_biimp_all`.

## Source correspondence

Corresponds to Section 4 (`\label{sec.axiom}`) of `arXiv:2203.13970v1` (`arxivtensor.tex`):
- System $\mathsf{S5KhPAL\Pi^+}$ (pp. 8–9): `SKhPALPiProvable`.
- $\mathsf{S5\Pi^+}$ (`\label{prop.s5+}`): `S5PiProvable`.
- `\label{thm.soundness}`: `SKhPALPiProvable.valid`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w

/-! ### Proof Systems $\mathsf{S5KhPAL\Pi^+}$ and $\mathsf{S5\Pi^+}$ -/

section ProofSystems
variable {P : Type u}

/-- Hilbert-style proof system $\mathsf{S5KhPAL\Pi^+}$ for $\mathbf{PALKh\Pi}$, with the sharp
admissibility side condition `PALKhPiFormula.AdmissibleSubst` on `subforall`. -/
inductive SKhPALPiProvable (P : Type u) : PALKhPiFormula P → Prop where
  | taut {φ : PALKhPiFormula P} (h : φ.IsPropTaut) : SKhPALPiProvable P φ
  | tensoror (φ ψ : PALKhPiFormula P) : SKhPALPiProvable P ((φ.tensor ψ).biimp (φ.or ψ))
  | distK (φ ψ : PALKhPiFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.k (φ.imp ψ)).imp
        ((PALKhPiFormula.k φ).imp (PALKhPiFormula.k ψ)))
  | axTK (φ : PALKhPiFormula P) : SKhPALPiProvable P ((PALKhPiFormula.k φ).imp φ)
  | axTransK (φ : PALKhPiFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.k φ).imp (PALKhPiFormula.k (PALKhPiFormula.k φ)))
  | axEucK (φ : PALKhPiFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.k φ).neg.imp
        (PALKhPiFormula.k (PALKhPiFormula.k φ).neg))
  | anVar (χ : PALKhPiFormula P) (p : P) :
      SKhPALPiProvable P ((PALKhPiFormula.announce χ (.var p)).biimp (χ.imp (.var p)))
  | anBot (χ : PALKhPiFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.announce χ .bot).biimp (χ.imp .bot))
  | anAnd (χ φ ψ : PALKhPiFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.announce χ (φ.and ψ)).biimp
        ((PALKhPiFormula.announce χ φ).and (PALKhPiFormula.announce χ ψ)))
  | anOr (χ φ ψ : PALKhPiFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.announce χ (φ.or ψ)).biimp
        ((PALKhPiFormula.announce χ φ).or (PALKhPiFormula.announce χ ψ)))
  | anTensor (χ φ ψ : PALKhPiFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.announce χ (φ.tensor ψ)).biimp
        ((PALKhPiFormula.announce χ φ).tensor (PALKhPiFormula.announce χ ψ)))
  | anImp (χ φ ψ : PALKhPiFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.announce χ (φ.imp ψ)).biimp
        ((PALKhPiFormula.announce χ φ).imp (PALKhPiFormula.announce χ ψ)))
  | anK (χ φ : PALKhPiFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.announce χ (PALKhPiFormula.k φ)).biimp
        (χ.imp (PALKhPiFormula.k (PALKhPiFormula.announce χ φ))))
  | anAll {χ φ : PALKhPiFormula P} {p : P} (hp : ¬ χ.IsFreeIn p) :
      SKhPALPiProvable P ((PALKhPiFormula.announce χ (PALKhPiFormula.all p φ)).biimp
        (PALKhPiFormula.all p (PALKhPiFormula.announce χ φ)))
  | distA (p : P) (φ ψ : PALKhPiFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.all p (φ.imp ψ)).imp
        ((PALKhPiFormula.all p φ).imp (PALKhPiFormula.all p ψ)))
  | subforall {p : P} {ψ φ : PALKhPiFormula P} (hadm : PALKhPiFormula.AdmissibleSubst p ψ φ) :
      SKhPALPiProvable P ((PALKhPiFormula.all p φ).imp (φ.substVar p ψ))
  | su {p q : P} (hpq : p ≠ q) :
      SKhPALPiProvable P (PALKhPiFormula.ex p
        ((PALKhPiFormula.var p).and
          (PALKhPiFormula.all q ((PALKhPiFormula.var q).imp
            (PALKhPiFormula.k ((PALKhPiFormula.var p).imp (PALKhPiFormula.var q)))))))
  | barcan (p : P) (φ : PALKhPiFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.all p (PALKhPiFormula.k φ)).imp
        (PALKhPiFormula.k (PALKhPiFormula.all p φ)))
  | khK (α : PLTensorFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.kh α).imp
        (PALKhPiFormula.k (PALKhPiFormula.ofPL α)))
  | kKhp (p : P) :
      SKhPALPiProvable P ((PALKhPiFormula.k (.var p)).imp (PALKhPiFormula.kh (.var p)))
  | khBot : SKhPALPiProvable P ((PALKhPiFormula.kh .bot).biimp .bot)
  | khOr (α β : PLTensorFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.kh (α.or β)).biimp
        ((PALKhPiFormula.kh α).or (PALKhPiFormula.kh β)))
  | khAnd (α β : PLTensorFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.kh (α.and β)).biimp
        ((PALKhPiFormula.kh α).and (PALKhPiFormula.kh β)))
  | khImp {α β : PLTensorFormula P} {p : P} (hpα : p ∉ α.varSet) (hpβ : p ∉ β.varSet) :
      SKhPALPiProvable P ((PALKhPiFormula.kh (α.imp β)).biimp
        (PALKhPiFormula.k (PALKhPiFormula.all p
          (PALKhPiFormula.announce (.var p) ((PALKhPiFormula.kh α).imp (PALKhPiFormula.kh β))))))
  | khTensor {α β : PLTensorFormula P} {p : P} (hpα : p ∉ α.varSet) (hpβ : p ∉ β.varSet) :
      SKhPALPiProvable P ((PALKhPiFormula.kh (α.tensor β)).biimp
        (PALKhPiFormula.ex p (PALKhPiFormula.k
          ((PALKhPiFormula.announce (.var p) (PALKhPiFormula.kh α)).and
            (PALKhPiFormula.announce (PALKhPiFormula.var p).neg (PALKhPiFormula.kh β))))))
  | axTransKh (α : PLTensorFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.kh α).imp (PALKhPiFormula.k (PALKhPiFormula.kh α)))
  | axEucKh (α : PLTensorFormula P) :
      SKhPALPiProvable P ((PALKhPiFormula.kh α).neg.imp
        (PALKhPiFormula.k (PALKhPiFormula.kh α).neg))
  | mp {φ ψ : PALKhPiFormula P} :
      SKhPALPiProvable P φ → SKhPALPiProvable P (φ.imp ψ) → SKhPALPiProvable P ψ
  | necK {φ : PALKhPiFormula P} :
      SKhPALPiProvable P φ → SKhPALPiProvable P (PALKhPiFormula.k φ)
  | gen {p : P} {φ ψ : PALKhPiFormula P} (hp : ¬ φ.IsFreeIn p) :
      SKhPALPiProvable P (φ.imp ψ) → SKhPALPiProvable P (φ.imp (PALKhPiFormula.all p ψ))
  | rRE {φ ψ χ χ' : PALKhPiFormula P} (hr : PALKhPiFormula.ReplacesOutsideKh φ ψ χ χ') :
      SKhPALPiProvable P (φ.biimp ψ) → SKhPALPiProvable P (χ'.biimp χ)

/-- Fine's axiomatization $\mathsf{S5\Pi^+}$ over the $\mathbf{EL\Pi}$ fragment (formulas free
of $\mathsf{Kh}$ and $[\cdot]$), with every derivable formula guaranteed in $\mathbf{EL\Pi}$. -/
inductive S5PiProvable (P : Type u) : PALKhPiFormula P → Prop where
  | taut {φ : PALKhPiFormula P} (hEL : φ.IsELPi) (h : φ.IsPropTaut) : S5PiProvable P φ
  | tensoror {φ ψ : PALKhPiFormula P} (hφ : φ.IsELPi) (hψ : ψ.IsELPi) :
      S5PiProvable P ((φ.tensor ψ).biimp (φ.or ψ))
  | distK {φ ψ : PALKhPiFormula P} (hφ : φ.IsELPi) (hψ : ψ.IsELPi) :
      S5PiProvable P ((PALKhPiFormula.k (φ.imp ψ)).imp
        ((PALKhPiFormula.k φ).imp (PALKhPiFormula.k ψ)))
  | axTK {φ : PALKhPiFormula P} (hφ : φ.IsELPi) :
      S5PiProvable P ((PALKhPiFormula.k φ).imp φ)
  | axTransK {φ : PALKhPiFormula P} (hφ : φ.IsELPi) :
      S5PiProvable P ((PALKhPiFormula.k φ).imp (PALKhPiFormula.k (PALKhPiFormula.k φ)))
  | axEucK {φ : PALKhPiFormula P} (hφ : φ.IsELPi) :
      S5PiProvable P ((PALKhPiFormula.k φ).neg.imp
        (PALKhPiFormula.k (PALKhPiFormula.k φ).neg))
  | distA (p : P) {φ ψ : PALKhPiFormula P} (hφ : φ.IsELPi) (hψ : ψ.IsELPi) :
      S5PiProvable P ((PALKhPiFormula.all p (φ.imp ψ)).imp
        ((PALKhPiFormula.all p φ).imp (PALKhPiFormula.all p ψ)))
  | subforall {p : P} {ψ φ : PALKhPiFormula P} (hψ : ψ.IsELPi) (hφ : φ.IsELPi)
      (hff : ψ.IsFreeFor p φ) :
      S5PiProvable P ((PALKhPiFormula.all p φ).imp (φ.substVar p ψ))
  | su {p q : P} (hpq : p ≠ q) :
      S5PiProvable P (PALKhPiFormula.ex p
        ((PALKhPiFormula.var p).and
          (PALKhPiFormula.all q ((PALKhPiFormula.var q).imp
            (PALKhPiFormula.k ((PALKhPiFormula.var p).imp (PALKhPiFormula.var q)))))))
  | barcan (p : P) {φ : PALKhPiFormula P} (hφ : φ.IsELPi) :
      S5PiProvable P ((PALKhPiFormula.all p (PALKhPiFormula.k φ)).imp
        (PALKhPiFormula.k (PALKhPiFormula.all p φ)))
  | mp {φ ψ : PALKhPiFormula P} :
      S5PiProvable P φ → S5PiProvable P (φ.imp ψ) → S5PiProvable P ψ
  | necK {φ : PALKhPiFormula P} :
      S5PiProvable P φ → S5PiProvable P (PALKhPiFormula.k φ)
  | gen {p : P} {φ ψ : PALKhPiFormula P} (hp : ¬ φ.IsFreeIn p) :
      S5PiProvable P (φ.imp ψ) → S5PiProvable P (φ.imp (PALKhPiFormula.all p ψ))

lemma S5PiProvable.isELPi {φ : PALKhPiFormula P} (h : S5PiProvable P φ) : φ.IsELPi := by
  induction h with
  | taut hEL _ => exact hEL
  | tensoror hφ hψ =>
    simp [PALKhPiFormula.isELPi_def, PALKhPiFormula.biimp_def, hφ.1, hφ.2, hψ.1, hψ.2]
  | distK hφ hψ =>
    simp [PALKhPiFormula.isELPi_def, hφ.1, hφ.2, hψ.1, hψ.2]
  | axTK hφ => simp [PALKhPiFormula.isELPi_def, hφ.1, hφ.2]
  | axTransK hφ => simp [PALKhPiFormula.isELPi_def, hφ.1, hφ.2]
  | axEucK hφ => simp [PALKhPiFormula.isELPi_def, PALKhPiFormula.neg_def, hφ.1, hφ.2]
  | distA _ hφ hψ => simp [PALKhPiFormula.isELPi_def, hφ.1, hφ.2, hψ.1, hψ.2]
  | subforall hψ hφ _ =>
    exact ⟨⟨hφ.1, PALKhPiFormula.IsKhFree.substVar hψ.1 hφ.1⟩,
      ⟨hφ.2, PALKhPiFormula.IsAnnounceFree.substVar hψ.2 hφ.2⟩⟩
  | su _ => simp [PALKhPiFormula.isELPi_def, PALKhPiFormula.ex_def, PALKhPiFormula.neg_def]
  | barcan _ hφ => simp [PALKhPiFormula.isELPi_def, hφ.1, hφ.2]
  | mp _ _ _ ih₂ => exact ⟨ih₂.1.2, ih₂.2.2⟩
  | necK _ ih => exact ih
  | gen _ _ ih => exact ih

/-- Every theorem of $\mathsf{S5\Pi^+}$ is a theorem of $\mathsf{S5KhPAL\Pi^+}$. -/
theorem S5PiProvable.to_skhPALPi {φ : PALKhPiFormula P} (h : S5PiProvable P φ) :
    SKhPALPiProvable P φ := by
  induction h with
  | taut _ ht => exact .taut ht
  | tensoror => exact .tensoror _ _
  | distK => exact .distK _ _
  | axTK => exact .axTK _
  | axTransK => exact .axTransK _
  | axEucK => exact .axEucK _
  | distA p => exact .distA p _ _
  | subforall _ hφ hff => exact .subforall (PALKhPiFormula.admissibleSubst_of_isELPi hff hφ)
  | su hpq => exact .su hpq
  | barcan p => exact .barcan p _
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | necK _ ih => exact .necK ih
  | gen hp _ ih => exact .gen hp ih

private lemma isFreeIn_mapVar_of_injective {Q : Type*} {f : P → Q} (hf : Function.Injective f)
    {φ : PALKhPiFormula P} {p : P} : (φ.mapVar f).IsFreeIn (f p) ↔ φ.IsFreeIn p := by
  induction φ with
  | var q => exact hf.eq_iff
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | k _ ih => exact ih
  | kh α =>
    simp only [PALKhPiFormula.mapVar_kh, PALKhPiFormula.isFreeIn_kh, PLTensorFormula.varSet_mapVar]
    exact hf.mem_set_image
  | all q φ ih =>
    simp only [PALKhPiFormula.mapVar_all, PALKhPiFormula.isFreeIn_all, ne_eq, hf.eq_iff, ih]

private lemma isELPi_mapVar {Q : Type*} (f : P → Q) {φ : PALKhPiFormula P} (h : φ.IsELPi) :
    (φ.mapVar f).IsELPi := by
  induction φ with
  | var _ | bot => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    have h₁ := ih₁ ⟨h.1.1, h.2.1⟩
    have h₂ := ih₂ ⟨h.1.2, h.2.2⟩
    exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩
  | k _ ih => exact ih h
  | kh _ => exact h.1.elim
  | all _ _ ih => exact ih h
  | announce _ _ => exact h.2.elim

private lemma isFreeFor_mapVar_of_injective {Q : Type*} {f : P → Q} (hf : Function.Injective f)
    {ψ φ : PALKhPiFormula P} {p : P} (h : ψ.IsFreeFor p φ) :
    (ψ.mapVar f).IsFreeFor (f p) (φ.mapVar f) := by
  induction φ with
  | var _ | bot | kh _ => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | k _ ih => exact ih h
  | all q φ ih =>
    rcases h with rfl | ⟨hq, hff⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨fun hp hψ ↦ hq ?_ ?_, ih hff⟩
      · exact (isFreeIn_mapVar_of_injective hf).mp hp
      · exact (isFreeIn_mapVar_of_injective hf).mp hψ

private lemma substVar_mapVar_of_injective {Q : Type*} {f : P → Q} (hf : Function.Injective f)
    {p : P} {ψ φ : PALKhPiFormula P} (hφ : φ.IsKhFree) :
    (φ.substVar p ψ).mapVar f = (φ.mapVar f).substVar (f p) (ψ.mapVar f) := by
  induction φ with
  | var q =>
    by_cases h : q = p
    · subst h; simp
    · simp [h, hf.ne h]
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => simp [ih₁ hφ.1, ih₂ hφ.2]
  | k _ ih => simp [ih hφ]
  | kh _ => exact hφ.elim
  | all q _ ih =>
    by_cases h : q = p
    · subst h; simp
    · simp [h, hf.ne h, ih hφ]

/-- Injective atom renaming preserves derivability in $\mathsf{S5\Pi^+}$. -/
theorem S5PiProvable.mapVar_of_injective {Q : Type*} {f : P → Q} (hf : Function.Injective f)
    {φ : PALKhPiFormula P} (h : S5PiProvable P φ) : S5PiProvable Q (φ.mapVar f) := by
  induction h with
  | taut hEL ht => exact .taut (isELPi_mapVar f hEL) (ht.mapVar f)
  | tensoror hφ hψ => exact .tensoror (isELPi_mapVar f hφ) (isELPi_mapVar f hψ)
  | distK hφ hψ => exact .distK (isELPi_mapVar f hφ) (isELPi_mapVar f hψ)
  | axTK hφ => exact .axTK (isELPi_mapVar f hφ)
  | axTransK hφ => exact .axTransK (isELPi_mapVar f hφ)
  | axEucK hφ => exact .axEucK (isELPi_mapVar f hφ)
  | distA p hφ hψ => exact .distA (f p) (isELPi_mapVar f hφ) (isELPi_mapVar f hψ)
  | @subforall p ψ φ hψ hφ hff =>
    rw [PALKhPiFormula.mapVar_imp, substVar_mapVar_of_injective hf hφ.1]
    exact .subforall (isELPi_mapVar f hψ) (isELPi_mapVar f hφ)
      (isFreeFor_mapVar_of_injective hf hff)
  | su hpq => exact .su (hf.ne hpq)
  | barcan p hφ => exact .barcan (f p) (isELPi_mapVar f hφ)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | necK _ ih => exact .necK ih
  | gen hp _ ih =>
    exact .gen (mt (isFreeIn_mapVar_of_injective hf).mp hp) ih

/-- **Theorem (`thm.soundness`)**: Every formula provable in $\mathsf{S5KhPAL\Pi^+}$ is globally
valid across all epistemic models in every world universe `w`. -/
theorem SKhPALPiProvable.valid {φ : PALKhPiFormula P} (h : SKhPALPiProvable P φ) :
    φ.Valid.{u, w} := by
  induction h with
  | taut ht => exact ht.valid
  | tensoror φ ψ => intro M x; simp [PALKhPiFormula.satisfies_biimp]
  | distK φ ψ => intro M x h₁ h₂ v; exact h₁ v (h₂ v)
  | axTK φ => intro M x h; exact h x
  | axTransK φ => intro M x h _ v; exact h v
  | axEucK φ => intro M x h _; exact h
  | anVar χ p => exact PALKhPiFormula.valid_anVar χ p
  | anBot χ => exact PALKhPiFormula.valid_anBot χ
  | anAnd χ φ ψ => exact PALKhPiFormula.valid_anAnd χ φ ψ
  | anOr χ φ ψ => exact PALKhPiFormula.valid_anOr χ φ ψ
  | anTensor χ φ ψ => exact PALKhPiFormula.valid_anTensor χ φ ψ
  | anImp χ φ ψ => exact PALKhPiFormula.valid_anImp χ φ ψ
  | anK χ φ => exact PALKhPiFormula.valid_anK χ φ
  | anAll hp => exact PALKhPiFormula.valid_anAll hp
  | distA p φ ψ => intro M x h₁ h₂ U; exact h₁ U (h₂ U)
  | subforall hadm =>
    intro M x hall
    exact (PALKhPiFormula.satisfies_substVar_iff hadm M x).mpr (hall _)
  | @su p q hpq =>
    intro M x
    rw [PALKhPiFormula.satisfies_ex]
    refine ⟨{x}, ?_⟩
    refine ⟨?_, fun U hv v hvp ↦ ?_⟩
    · change x ∈ (M.update p {x}).val p
      rw [EpistemicModel.update_val_self]
      rfl
    · let v' : M.World := v
      have hvp' : v' ∈ ((M.update p {x}).update q U).val p := hvp
      rw [EpistemicModel.update_val_of_ne _ U hpq, EpistemicModel.update_val_self] at hvp'
      have hvw : v' = x := Set.mem_singleton_iff.mp hvp'
      change v' ∈ ((M.update p {x}).update q U).val q
      change x ∈ ((M.update p {x}).update q U).val q at hv
      exact hvw.symm ▸ hv
  | barcan p φ => intro M x h v U; exact h U v
  | khK α => exact PALKhPiFormula.valid_kh_imp_k α
  | kKhp p => exact PALKhPiFormula.valid_kkhp p
  | khBot => exact PALKhPiFormula.valid_khBot
  | khOr α β => exact PALKhPiFormula.valid_khOr α β
  | khAnd α β => exact PALKhPiFormula.valid_khAnd α β
  | khImp hpα hpβ => exact PALKhPiFormula.valid_khImp hpα hpβ
  | khTensor hpα hpβ => exact PALKhPiFormula.valid_khTensor hpα hpβ
  | axTransKh α => intro M x h v; exact h
  | axEucKh α => intro M x h v; exact h
  | mp _ _ ih₁ ih₂ => exact fun M x ↦ ih₂ M x (ih₁ M x)
  | necK _ ih => exact fun M _ v ↦ ih M v
  | gen hp _ ih =>
    intro M x hφ U
    exact ih (M.update _ U) x
      ((PALKhPiFormula.satisfies_update_of_not_isFreeIn (U := U) hp).mpr hφ)
  | rRE hr _ ih => exact PALKhPiFormula.valid_biimp_of_replacesOutsideKh ih hr

/-- Soundness of $\mathsf{S5\Pi^+}$ over all epistemic models in every world universe `w`. -/
theorem S5PiProvable.valid {φ : PALKhPiFormula P} (h : S5PiProvable P φ) : φ.Valid.{u, w} :=
  h.to_skhPALPi.valid

end ProofSystems

/-! ### Derived Combinators and Variable Alpha-Renaming -/

section DerivedSKhPALPi
variable {P : Type u}

lemma SKhPALPiProvable.biimp_refl (φ : PALKhPiFormula P) : SKhPALPiProvable P (φ.biimp φ) :=
  .taut fun b ↦ by simp [PALKhPiFormula.biimp_def]

lemma SKhPALPiProvable.biimp_symm {φ ψ : PALKhPiFormula P}
    (h : SKhPALPiProvable P (φ.biimp ψ)) : SKhPALPiProvable P (ψ.biimp φ) :=
  .mp h (.taut fun b ↦ by
    simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
      PALKhPiFormula.evalProp_and]
    cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl)

lemma SKhPALPiProvable.biimp_trans {φ ψ χ : PALKhPiFormula P}
    (h₁ : SKhPALPiProvable P (φ.biimp ψ)) (h₂ : SKhPALPiProvable P (ψ.biimp χ)) :
    SKhPALPiProvable P (φ.biimp χ) :=
  .mp h₁ (.mp h₂ (.taut fun b ↦ by
    simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
      PALKhPiFormula.evalProp_and]
    cases φ.evalProp b <;> cases ψ.evalProp b <;> cases χ.evalProp b <;> rfl))

lemma SKhPALPiProvable.imp_trans {φ ψ χ : PALKhPiFormula P}
    (h₁ : SKhPALPiProvable P (φ.imp ψ)) (h₂ : SKhPALPiProvable P (ψ.imp χ)) :
    SKhPALPiProvable P (φ.imp χ) :=
  .mp h₁ (.mp h₂ (.taut fun b ↦ by
    simp only [PALKhPiFormula.evalProp_imp]
    cases φ.evalProp b <;> cases ψ.evalProp b <;> cases χ.evalProp b <;> rfl))

lemma SKhPALPiProvable.biimp_and {φ₁ φ₂ ψ₁ ψ₂ : PALKhPiFormula P}
    (h₁ : SKhPALPiProvable P (φ₁.biimp φ₂)) (h₂ : SKhPALPiProvable P (ψ₁.biimp ψ₂)) :
    SKhPALPiProvable P ((φ₁.and ψ₁).biimp (φ₂.and ψ₂)) :=
  .mp h₁ (.mp h₂ (.taut fun b ↦ by
    simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
      PALKhPiFormula.evalProp_and]
    cases φ₁.evalProp b <;> cases φ₂.evalProp b <;>
      cases ψ₁.evalProp b <;> cases ψ₂.evalProp b <;> rfl))

lemma SKhPALPiProvable.biimp_or {φ₁ φ₂ ψ₁ ψ₂ : PALKhPiFormula P}
    (h₁ : SKhPALPiProvable P (φ₁.biimp φ₂)) (h₂ : SKhPALPiProvable P (ψ₁.biimp ψ₂)) :
    SKhPALPiProvable P ((φ₁.or ψ₁).biimp (φ₂.or ψ₂)) :=
  .mp h₁ (.mp h₂ (.taut fun b ↦ by
    simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
      PALKhPiFormula.evalProp_and, PALKhPiFormula.evalProp_or]
    cases φ₁.evalProp b <;> cases φ₂.evalProp b <;>
      cases ψ₁.evalProp b <;> cases ψ₂.evalProp b <;> rfl))

lemma SKhPALPiProvable.biimp_tensor {φ₁ φ₂ ψ₁ ψ₂ : PALKhPiFormula P}
    (h₁ : SKhPALPiProvable P (φ₁.biimp φ₂)) (h₂ : SKhPALPiProvable P (ψ₁.biimp ψ₂)) :
    SKhPALPiProvable P ((φ₁.tensor ψ₁).biimp (φ₂.tensor ψ₂)) :=
  .mp h₁ (.mp h₂ (.taut fun b ↦ by
    simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
      PALKhPiFormula.evalProp_and, PALKhPiFormula.evalProp_tensor]
    cases φ₁.evalProp b <;> cases φ₂.evalProp b <;>
      cases ψ₁.evalProp b <;> cases ψ₂.evalProp b <;> rfl))

lemma SKhPALPiProvable.biimp_imp {φ₁ φ₂ ψ₁ ψ₂ : PALKhPiFormula P}
    (h₁ : SKhPALPiProvable P (φ₁.biimp φ₂)) (h₂ : SKhPALPiProvable P (ψ₁.biimp ψ₂)) :
    SKhPALPiProvable P ((φ₁.imp ψ₁).biimp (φ₂.imp ψ₂)) :=
  .mp h₁ (.mp h₂ (.taut fun b ↦ by
    simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
      PALKhPiFormula.evalProp_and]
    cases φ₁.evalProp b <;> cases φ₂.evalProp b <;>
      cases ψ₁.evalProp b <;> cases ψ₂.evalProp b <;> rfl))

lemma SKhPALPiProvable.biimp_k {φ ψ : PALKhPiFormula P} (h : SKhPALPiProvable P (φ.biimp ψ)) :
    SKhPALPiProvable P ((PALKhPiFormula.k φ).biimp (PALKhPiFormula.k ψ)) := by
  have h₁ : SKhPALPiProvable P (φ.imp ψ) :=
    .mp h (.taut fun b ↦ by
      simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
        PALKhPiFormula.evalProp_and]
      cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl)
  have h₂ : SKhPALPiProvable P (ψ.imp φ) :=
    .mp h (.taut fun b ↦ by
      simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
        PALKhPiFormula.evalProp_and]
      cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl)
  have hk₁ : SKhPALPiProvable P ((PALKhPiFormula.k φ).imp (PALKhPiFormula.k ψ)) :=
    .mp (.necK h₁) (.distK φ ψ)
  have hk₂ : SKhPALPiProvable P ((PALKhPiFormula.k ψ).imp (PALKhPiFormula.k φ)) :=
    .mp (.necK h₂) (.distK ψ φ)
  exact .mp hk₁ (.mp hk₂ (.taut fun b ↦ by
    simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
      PALKhPiFormula.evalProp_and]
    cases (PALKhPiFormula.k φ).evalProp b <;> cases (PALKhPiFormula.k ψ).evalProp b <;> rfl))

lemma SKhPALPiProvable.all_imp_all (p : P) {φ ψ : PALKhPiFormula P}
    (h : SKhPALPiProvable P (φ.imp ψ)) :
    SKhPALPiProvable P ((PALKhPiFormula.all p φ).imp (PALKhPiFormula.all p ψ)) := by
  have htop : SKhPALPiProvable P (PALKhPiFormula.top.imp (φ.imp ψ)) :=
    .mp h (.taut fun b ↦ by
      simp only [PALKhPiFormula.evalProp_imp, PALKhPiFormula.evalProp_top]
      cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl)
  have hgen : SKhPALPiProvable P (PALKhPiFormula.top.imp (PALKhPiFormula.all p (φ.imp ψ))) :=
    .gen (by simp) htop
  have hall : SKhPALPiProvable P (PALKhPiFormula.all p (φ.imp ψ)) :=
    .mp (.taut fun b ↦ by simp) hgen
  exact .mp hall (.distA p φ ψ)

lemma SKhPALPiProvable.biimp_all (p : P) {φ ψ : PALKhPiFormula P}
    (h : SKhPALPiProvable P (φ.biimp ψ)) :
    SKhPALPiProvable P ((PALKhPiFormula.all p φ).biimp (PALKhPiFormula.all p ψ)) := by
  have h₁ : SKhPALPiProvable P ((PALKhPiFormula.all p φ).imp (PALKhPiFormula.all p ψ)) :=
    all_imp_all p (.mp h (.taut fun b ↦ by
      simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
        PALKhPiFormula.evalProp_and]
      cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl))
  have h₂ : SKhPALPiProvable P ((PALKhPiFormula.all p ψ).imp (PALKhPiFormula.all p φ)) :=
    all_imp_all p (.mp h (.taut fun b ↦ by
      simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
        PALKhPiFormula.evalProp_and]
      cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl))
  exact .mp h₁ (.mp h₂ (.taut fun b ↦ by
    simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
      PALKhPiFormula.evalProp_and]
    cases (PALKhPiFormula.all p φ).evalProp b <;>
      cases (PALKhPiFormula.all p ψ).evalProp b <;> rfl))

lemma SKhPALPiProvable.biimp_announce {χ₁ χ₂ φ₁ φ₂ : PALKhPiFormula P}
    (hχ : SKhPALPiProvable P (χ₁.biimp χ₂))
    (hφ : SKhPALPiProvable P (φ₁.biimp φ₂)) :
    SKhPALPiProvable P
      ((PALKhPiFormula.announce χ₁ φ₁).biimp (PALKhPiFormula.announce χ₂ φ₂)) :=
  have step₁ : SKhPALPiProvable P
      ((PALKhPiFormula.announce χ₂ φ₁).biimp (PALKhPiFormula.announce χ₁ φ₁)) :=
    .rRE (.announce .hit (.refl φ₁)) hχ
  have step₂ : SKhPALPiProvable P
      ((PALKhPiFormula.announce χ₂ φ₂).biimp (PALKhPiFormula.announce χ₂ φ₁)) :=
    .rRE (.announce (.refl χ₂) .hit) hφ
  SKhPALPiProvable.biimp_trans (SKhPALPiProvable.biimp_symm step₁)
    (SKhPALPiProvable.biimp_symm step₂)

/-- Exists-fresh-atom helper when `P` is infinite: given a list `L : List P`, returns an atom
`q ∉ L`. -/
noncomputable def freshVar [Infinite P] (L : List P) : P := by
  classical
  exact (Infinite.exists_notMem_finset (L.toFinset)).choose

lemma freshVar_notMem [Infinite P] (L : List P) : freshVar L ∉ L := by
  classical
  have h := (Infinite.exists_notMem_finset (L.toFinset)).choose_spec
  exact fun hm ↦ h (List.mem_toFinset.mpr hm)

private lemma substSingle_var_swap_eq {p q : P} (α : PLTensorFormula P) (hq : q ∉ α.varList) :
    PLTensorFormula.substSingle q (.var p) (PLTensorFormula.substSingle p (.var q) α) = α := by
  induction α with
  | var r =>
    by_cases hrp : r = p
    · rw [hrp, PLTensorFormula.substSingle_var_self, PLTensorFormula.substSingle_var_self]
    · have hrq : r ≠ q := fun heq ↦ hq (by simp [heq])
      simp [hrp, hrq]
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ =>
    simp only [PLTensorFormula.varList_and, PLTensorFormula.varList_or,
      PLTensorFormula.varList_imp, PLTensorFormula.varList_tensor, List.mem_append, not_or] at hq
    simp [ih₁ hq.1, ih₂ hq.2]

private lemma substVar_var_swap_eq {p q : P} (φ : PALKhPiFormula P) (hq : q ∉ φ.allVarList) :
    (φ.substVar p (.var q)).substVar q (.var p) = φ := by
  induction φ with
  | var r =>
    by_cases hrp : r = p
    · subst hrp; simp
    · have hrq : r ≠ q := fun heq ↦ hq (by simp [heq])
      simp [hrp, hrq]
  | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ =>
    simp only [PALKhPiFormula.allVarList_and, PALKhPiFormula.allVarList_or,
      PALKhPiFormula.allVarList_tensor, PALKhPiFormula.allVarList_imp,
      PALKhPiFormula.allVarList_announce, List.mem_append, not_or] at hq
    simp [ih₁ hq.1, ih₂ hq.2]
  | k _ ih => exact congrArg PALKhPiFormula.k (ih hq)
  | kh α =>
    change PALKhPiFormula.kh
      (PLTensorFormula.substSingle q (.var p) (PLTensorFormula.substSingle p (.var q) α)) =
        PALKhPiFormula.kh α
    rw [substSingle_var_swap_eq α hq]
  | all r φ ih =>
    simp only [PALKhPiFormula.allVarList_all, List.mem_cons, not_or] at hq
    by_cases hrp : r = p
    · subst hrp
      rw [PALKhPiFormula.substVar_all_self]
      exact PALKhPiFormula.substVar_of_not_isFreeIn
        fun hf ↦ hq.2 (PALKhPiFormula.mem_allVarList_of_isFreeIn hf.2)
    · simp [hrp, Ne.symm hq.1, ih hq.2]

private lemma isFreeFor_var_substVar_var {p q : P} (φ : PALKhPiFormula P) (hq : q ∉ φ.allVarList) :
    (PALKhPiFormula.var p).IsFreeFor q (φ.substVar p (.var q)) := by
  induction φ with
  | var r =>
    by_cases h : r = p
    · simp only [h, PALKhPiFormula.substVar_var_self]; trivial
    · simp only [PALKhPiFormula.substVar_var_of_ne h]; trivial
  | bot | kh _ => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ =>
    simp only [PALKhPiFormula.allVarList_and, PALKhPiFormula.allVarList_or,
      PALKhPiFormula.allVarList_tensor, PALKhPiFormula.allVarList_imp,
      PALKhPiFormula.allVarList_announce, List.mem_append, not_or] at hq
    exact ⟨ih₁ hq.1, ih₂ hq.2⟩
  | k _ ih => exact ih hq
  | all r φ ih =>
    simp only [PALKhPiFormula.allVarList_all, List.mem_cons, not_or] at hq
    by_cases hrp : r = p
    · subst hrp
      rw [PALKhPiFormula.substVar_all_self]
      exact PALKhPiFormula.isFreeFor_of_not_isFreeIn (.var r) fun hcontra ↦
        hq.2 (PALKhPiFormula.mem_allVarList_of_isFreeIn hcontra.2)
    · rw [PALKhPiFormula.substVar_all_of_ne hrp]
      exact Or.inr ⟨fun _ hfree ↦ hrp hfree, ih hq.2⟩

private lemma notMem_varSet_substSingle_of_ne {p q : P} (hpq : p ≠ q) (α : PLTensorFormula P) :
    p ∉ (PLTensorFormula.substSingle p (.var q) α).varSet := by
  induction α with
  | var r =>
    by_cases hrp : r = p
    · subst hrp; simp [hpq]
    · rw [PLTensorFormula.substSingle_var_of_ne hrp]; simp [Ne.symm hrp]
  | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂]

private lemma not_isFreeIn_substVar_of_ne {p q : P} (hpq : p ≠ q) (φ : PALKhPiFormula P) :
    ¬ (φ.substVar p (.var q)).IsFreeIn p := by
  induction φ with
  | var r =>
    by_cases hrp : r = p
    · subst hrp; simp [hpq]
    · rw [PALKhPiFormula.substVar_var_of_ne hrp]; simp [Ne.symm hrp]
  | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | k _ ih => exact ih
  | kh α => exact notMem_varSet_substSingle_of_ne hpq α
  | all r _ ih =>
    by_cases hrp : r = p
    · subst hrp; simp
    · rw [PALKhPiFormula.substVar_all_of_ne hrp]; simp [Ne.symm hrp, ih]

/-- Alpha-renaming equivalence in $\mathsf{S5KhPAL\Pi^+}$: for any `q` not occurring anywhere in
`φ`, $\vdash \forall p\,\varphi \leftrightarrow \forall q\,\varphi[q/p]$. -/
theorem SKhPALPiProvable.all_biimp_all_substVar {p q : P} {φ : PALKhPiFormula P}
    (hq : q ∉ φ.allVarList) :
    SKhPALPiProvable P
      ((PALKhPiFormula.all p φ).biimp (PALKhPiFormula.all q (φ.substVar p (.var q)))) := by
  have hff1 : (PALKhPiFormula.var q).IsFreeFor p φ :=
    PALKhPiFormula.isFreeFor_of_not_isFreeIn_var hq
  have hq_not_all : ¬ (PALKhPiFormula.all p φ).IsFreeIn q :=
    fun hfree ↦ hq (PALKhPiFormula.mem_allVarList_of_isFreeIn hfree.2)
  have h1 : SKhPALPiProvable P ((PALKhPiFormula.all p φ).imp
      (PALKhPiFormula.all q (φ.substVar p (.var q)))) :=
    .gen hq_not_all (.subforall (PALKhPiFormula.admissibleSubst_var hff1))
  have hre_back : (φ.substVar p (.var q)).substVar q (.var p) = φ :=
    substVar_var_swap_eq φ hq
  have hff2 : (PALKhPiFormula.var p).IsFreeFor q (φ.substVar p (.var q)) :=
    isFreeFor_var_substVar_var φ hq
  have hp_not_all : ¬ (PALKhPiFormula.all q (φ.substVar p (.var q))).IsFreeIn p := by
    by_cases hpq : p = q
    · subst hpq; simp
    · exact fun hfree ↦ not_isFreeIn_substVar_of_ne hpq φ hfree.2
  have h2_raw : SKhPALPiProvable P ((PALKhPiFormula.all q (φ.substVar p (.var q))).imp
      (PALKhPiFormula.all p ((φ.substVar p (.var q)).substVar q (.var p)))) :=
    .gen hp_not_all (.subforall (PALKhPiFormula.admissibleSubst_var hff2))
  rw [hre_back] at h2_raw
  exact .mp h1 (.mp h2_raw (.taut fun b ↦ by
    simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
      PALKhPiFormula.evalProp_and]
    cases (PALKhPiFormula.all p φ).evalProp b <;>
      cases (PALKhPiFormula.all q (φ.substVar p (.var q))).evalProp b <;> rfl))

/-- Vacuous quantification equivalence: when `p` is not free in `χ`,
$\vdash \chi \leftrightarrow \forall p\,\chi$. -/
theorem SKhPALPiProvable.not_isFreeIn_biimp_all {p : P} {χ : PALKhPiFormula P}
    (hp : ¬ χ.IsFreeIn p) : SKhPALPiProvable P (χ.biimp (PALKhPiFormula.all p χ)) := by
  have h1 : SKhPALPiProvable P (χ.imp (PALKhPiFormula.all p χ)) :=
    .gen hp (.taut fun b ↦ by simp only [PALKhPiFormula.evalProp_imp]; cases χ.evalProp b <;> rfl)
  have hff : (PALKhPiFormula.var p).IsFreeFor p χ :=
    PALKhPiFormula.isFreeFor_of_not_isFreeIn (.var p) hp
  have hsub : SKhPALPiProvable P ((PALKhPiFormula.all p χ).imp (χ.substVar p (.var p))) :=
    .subforall (PALKhPiFormula.admissibleSubst_var hff)
  rw [PALKhPiFormula.substVar_var_self_eq] at hsub
  exact .mp h1 (.mp hsub (.taut fun b ↦ by
    simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
      PALKhPiFormula.evalProp_and]
    cases χ.evalProp b <;> cases (PALKhPiFormula.all p χ).evalProp b <;> rfl))

end DerivedSKhPALPi

end Papers.arxiv_2203_13970
