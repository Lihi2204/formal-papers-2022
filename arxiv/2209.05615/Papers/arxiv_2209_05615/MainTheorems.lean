module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Harrison-Trainor, Miles Kretschmer,
   "INFINITARY LOGIC HAS NO EXPRESSIVE EFFICIENCY OVER FINITARY LOGIC", arXiv:2209.05615,
   https://arxiv.org/abs/2209.05615, DOI: https://doi.org/10.1017/jsl.2023.19. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import Mathlib.ModelTheory.Equivalence
public import Papers.arxiv_2209_05615.AlternationHierarchy
public import Papers.arxiv_2209_05615.WeakForcing
public import TauCeti.ModelTheory.Infinitary.Satisfiability
public import TauCeti.ModelTheory.Infinitary.Symbols
public import TauCeti.ModelTheory.RelationalConfiguration.ModelsOf

import PaperLib.ModelTheory.Saturation.ElementaryChain
import Mathlib.ModelTheory.Encoding
import Papers.arxiv_2209_05615.AlternationPreservation
import Papers.arxiv_2209_05615.BorelCoding
import Papers.arxiv_2209_05615.Definability
import Papers.arxiv_2209_05615.MalitzPreservation
import TauCeti.ModelTheory.Infinitary.Equiv
import TauCeti.ModelTheory.Infinitary.Sublanguage
import TauCeti.ModelTheory.Interpolation.Malitz
import TauCeti.ModelTheory.ModelExistence.CountableModel

/-!
# Section 4 Main Theorems: No Expressive Efficiency and Preservation by Elementary Extensions

This module formalizes the main theorems of Section 1 and Section 4 of Harrison-Trainor–Kretschmer
(arXiv:2209.05615): no expressive efficiency for infinitary $\exists_n / \forall_n$ formulas
equivalent to finitary formulas over a theory $T$, the direct amalgamation proof of weak-forcing
preservation, the Borel complexity and countable-model observations of Remark 4.2,
$\mathcal{L}_{\infty,\omega}$ elementary preservation, Malitz interpolation and preservation
bridges, and $\mathcal{L}_{\omega_1,\omega}$ elementary preservation over countable theories.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2209_05615`:

- `exists_isFinitaryQF_of_equiv_isInfQF`, `theorem_interpolation_exists`,
  `theorem_interpolation_forall`, `theorem_interpolation`, `theorem_interpolation_universe`:
  no expressive efficiency for $\exists_n / \forall_n$ formulas (`n : ℕ`).
- `weakForcingInf_of_isNElementary_via_amalgamation`: direct amalgamation proof of upward
  weak-forcing preservation.
- `isBoldfaceSigma0_modelsOf_of_isFinitaryExists`, `isBoldfacePi0_modelsOf_of_isFinitaryForall`,
  `theorem_interpolation_from_countable_equiv`: Borel complexity bounds and countable-model
  sufficiency.
- `theorem_preservation`, `theorem_preservation_alt`, `preservation_exists_succ_of_isNElementary`,
  `preservation_forall_succ_of_isNElementary`: $\mathcal{L}_{\infty,\omega}$ elementary
  preservation.
- `theorem_malitz_interpolation`, `theorem_malitz_preservation`, `theorem_preservationctble`,
  `theorem_preservationctble_alt`,
  `exists_isExistsOverFinitary_and_isForallOverFinitary_of_isQFOverFinitary`,
  `theorem_malitz_preservation_consequence`: Malitz bridges and $\mathcal{L}_{\omega_1,\omega}$
  elementary preservation.

## Source correspondence

Source file: `main6-relative-version.tex` (arXiv:2209.05615).

- Section 1 & Section 4.1: `exists_isFinitaryQF_of_equiv_isInfQF`,
  `theorem_interpolation_exists`, `theorem_interpolation_forall`, `theorem_interpolation`,
  `theorem_interpolation_universe`.
- Section 4.1 (Remark following , lines 544–552):
  `isBoldfaceSigma0_modelsOf_of_isFinitaryExists`, `isBoldfacePi0_modelsOf_of_isFinitaryForall`,
  `theorem_interpolation_from_countable_equiv`.
- Section 4.1 (Alternative amalgamation proof of ,
  lines 554–565): `weakForcingInf_of_isNElementary_via_amalgamation`.
- Section 1 & Section 4.2.1 (, lines 136–148 & 570–578):
  `theorem_preservation`, `theorem_preservation_alt`, `preservation_exists_succ_of_isNElementary`,
  `preservation_forall_succ_of_isNElementary`.
- Section 4.2.2: `theorem_malitz_interpolation`,
  `theorem_malitz_preservation`,
  `exists_isExistsOverFinitary_and_isForallOverFinitary_of_isQFOverFinitary`,
  `theorem_malitz_preservation_consequence`.
- Section 1 & Section 4.2.2 (, lines 151–158 & 614–648):
  `theorem_preservationctble`, `theorem_preservationctble_alt`.

## Formalization Notes

None.
-/

public section

universe u v uι w w₀ w₁ w₂

namespace Papers.arxiv_2209_05615

open FirstOrder FirstOrder.Language PaperLib

/-! ### 1. Constant-Substitution Bridges and Weak-Forcing Equivalences -/

section Helpers

variable {L : Language.{u, v}}

private def bdToConstSent {m : ℕ} (φ : L.BoundedFormula Empty m) : L[[Fin m]].Sentence :=
  Formula.equivSentence (φ.toFormula.relabel (Sum.elim Empty.elim id))

private def constSentToBd {m : ℕ} (σ : L[[Fin m]].Sentence) : L.BoundedFormula Empty m :=
  BoundedFormula.relabel (β := Empty) Sum.inr (Formula.equivSentence.symm σ)

private def bdToConstSentInf {ι : Type uι} {m : ℕ} (ψ : L.BoundedFormulaInf ι Empty m) :
    L[[Fin m]].SentenceInf ι :=
  BoundedFormulaInf.substBounds (fun i : Fin m ↦ (L.con i).term)
    ((L.lhomWithConstants (Fin m)).onBoundedFormulaInf ψ)

private theorem withConstantsStructure_eq_self {m : ℕ} {M : Type w}
    [instM : L[[Fin m]].Structure M] :
    instM = @withConstantsStructure L M ((L.lhomWithConstants (Fin m)).reduct M) (Fin m)
      (constantsOn.structure fun i : Fin m ↦ (L.con i : M)) := by
  refine Structure.ext (funext fun k ↦ funext fun F ↦ funext fun ys ↦ ?_)
    (funext fun k ↦ funext fun R ↦ funext fun ys ↦ ?_)
  · cases F with
    | inl _ => rfl
    | inr c => cases k with
      | zero => rw [Subsingleton.elim ys default]; rfl
      | succ _ => exact c.elim
  · cases R with | inl _ => rfl | inr r => exact r.elim

private theorem realize_bdToConstSent_withConstants {m : ℕ} {M : Type w} [L.Structure M]
    (xs : Fin m → M) (φ : L.BoundedFormula Empty m) :
    @Sentence.Realize L[[Fin m]] M
        (@withConstantsStructure L M _ (Fin m) (constantsOn.structure xs)) (bdToConstSent φ) ↔
      φ.Realize Empty.elim xs := by
  let _ : (constantsOn (Fin m)).Structure M := constantsOn.structure xs
  rw [bdToConstSent, Formula.realize_equivSentence, Formula.realize_relabel,
    BoundedFormula.realize_toFormula]
  have h1 : (fun a : Fin m ↦ (L.con a : M)) ∘ Sum.elim Empty.elim id =
      Sum.elim Empty.elim xs := by
    ext x; cases x with | inl e => exact e.elim | inr _ => rfl
  rw [h1, Sum.elim_comp_inl, Sum.elim_comp_inr]

private theorem realize_bdToConstSent {m : ℕ} {M : Type w} [instM : L[[Fin m]].Structure M]
    (φ : L.BoundedFormula Empty m) :
    M ⊨ bdToConstSent φ ↔
      @BoundedFormula.Realize L M ((L.lhomWithConstants (Fin m)).reduct M) Empty m φ
        Empty.elim (fun i : Fin m ↦ (L.con i : M)) :=
  (Eq.to_iff (congrArg (fun S ↦ @Sentence.Realize L[[Fin m]] M S (bdToConstSent φ))
    (@withConstantsStructure_eq_self L m M instM))).trans
    (@realize_bdToConstSent_withConstants L m M ((L.lhomWithConstants (Fin m)).reduct M)
      (fun i : Fin m ↦ (L.con i : M)) φ)

private theorem realize_constSentToBd {m : ℕ} {M : Type w} [L.Structure M]
    (xs : Fin m → M) (σ : L[[Fin m]].Sentence) :
    (constSentToBd σ).Realize Empty.elim xs ↔
      @Sentence.Realize L[[Fin m]] M
        (@withConstantsStructure L M _ (Fin m) (constantsOn.structure xs)) σ := by
  let _ : (constantsOn (Fin m)).Structure M := constantsOn.structure xs
  simp only [constSentToBd, BoundedFormula.realize_relabel]
  have hv : (Sum.elim (Empty.elim : Empty → M) (xs ∘ Fin.castAdd 0) ∘ Sum.inr) = xs := by
    ext i; simp [Fin.castAdd]
  rw [hv, Subsingleton.elim (α := Fin 0 → M) (xs ∘ Fin.natAdd m) default]
  exact Formula.realize_equivSentence_symm M σ xs

private theorem realize_bdToConstSentInf {ι : Type uι} {m : ℕ} {M : Type w}
    [L[[Fin m]].Structure M] (ψ : L.BoundedFormulaInf ι Empty m) :
    SentenceInf.Realize (bdToConstSentInf ψ) M ↔
      @BoundedFormulaInf.Realize L ι Empty M ((L.lhomWithConstants (Fin m)).reduct M) m ψ
        Empty.elim (fun i : Fin m ↦ (L.con i : M)) := by
  let _ : L.Structure M := (L.lhomWithConstants (Fin m)).reduct M
  have _ : (L.lhomWithConstants (Fin m)).IsExpansionOn M :=
    (L.lhomWithConstants (Fin m)).isExpansionOn_reduct M
  rw [bdToConstSentInf, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_substBounds, LHom.realize_onBoundedFormulaInf]
  have hcon : (fun i : Fin m ↦ Term.realize (L := L[[Fin m]])
      (Sum.elim Empty.elim (default : Fin 0 → M)) ((L.con i).term)) =
      fun i : Fin m ↦ (L.con i : M) := by
    ext i; exact Term.realize_constants
  rw [hcon]

private theorem altSigned_bdToConstSentInf {ι : Type uι} {m : ℕ} (s : Bool) (n : ℕ)
    (ψ : L.BoundedFormulaInf ι Empty m) :
    altSigned s n (bdToConstSentInf ψ) ↔ altSigned s n ψ := by
  rw [bdToConstSentInf, altSigned_substBounds, altSigned_onBoundedFormulaInf]

private theorem finitaryAltSigned_mapTermRel_local {L₁ L₂ : Language} {α β : Type*} {m : ℕ}
    (ft : ∀ k, L₁.Term (α ⊕ Fin k) → L₂.Term (β ⊕ Fin k))
    (fr : ∀ k, L₁.Relations k → L₂.Relations k)
    (s : Bool) (n : ℕ) (φ : L₁.BoundedFormula α m) :
    finitaryAltSigned s n (φ.mapTermRel ft fr fun _ ↦ id) ↔ finitaryAltSigned s n φ := by
  induction φ generalizing s n with
  | falsum | equal _ _ | rel _ _ => exact iff_of_true trivial trivial
  | imp φ₁ φ₂ ih₁ ih₂ => exact and_congr (ih₁ (!s) n) (ih₂ s n)
  | all φ ih =>
    cases n with
    | zero => cases s <;> exact iff_of_false id id
    | succ n' =>
      change finitaryAltSigned s (n' + 1) (φ.mapTermRel ft fr fun _ ↦ id).all ↔ _
      rw [finitaryAltSigned_all_succ, finitaryAltSigned_all_succ]
      cases s with
      | false =>
        cases n' with
        | zero => simp
        | succ k =>
          simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, true_and]; exact ih true _
      | true => exact ih true (n' + 1)

private theorem finitaryAltSigned_constSentToBd {m : ℕ} (s : Bool) (n : ℕ)
    (σ : L[[Fin m]].Sentence) :
    finitaryAltSigned s n (constSentToBd σ) ↔ finitaryAltSigned s n σ := by
  rw [constSentToBd, finitaryAltSigned_relabel]
  exact (finitaryAltSigned_mapTermRel_local _ _ s n _).trans
    (finitaryAltSigned_mapTermRel_local (L₁ := L[[Fin m]]) (L₂ := L)
      (fun _ ↦ Term.constantsVarsEquivLeft)
      (fun k (R : L[[Fin m]].Relations k) ↦ Equiv.sumEmpty (L.Relations k) Empty R) s n σ)

private theorem weakForcing_iff_realize_of_generic {ι : Type uι} {m : ℕ}
    {A : FragmentInf L ι} {M : Type w₁} {G : Type w₂} [L.Structure M] [L.Structure G]
    (j : M ↪ₑ[L] G) (hG : IsGeneric A G) {ψ : ForcingFormula L ι Empty m}
    (hψ : (⟨m, ψ⟩ : Σ k, ForcingFormula L ι Empty k) ∈ A) (xs : Fin m → M) :
    WeakForcing M ψ Empty.elim xs ↔ ψ.Realize Empty.elim (j ∘ xs) := by
  rw [weakForcing_iff_of_elementaryEmbedding j ψ Empty.elim xs,
    Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim, ← generic_forcing_iff_realize hG hψ (j ∘ xs)]
  refine ⟨fun hw ↦ ?_, StrongForcing.toWeakForcing⟩
  rcases hG hψ (j ∘ xs) with hpos | hneg
  · exact hpos
  · exact False.elim ((weakForcing_not ψ Empty.elim (j ∘ xs)).1 hneg.toWeakForcing hw)

private theorem weakForcingInf_iff_realize_of_equiv_finitary {ι : Type uι} {m : ℕ}
    {T : L.Theory} {ψ : L.BoundedFormulaInf ι Empty m} {φ : L.BoundedFormula Empty m}
    (heq : ∀ (N : Type (max u v uι w)) [L.Structure N] [Nonempty N], N ⊨ T →
      ∀ ys : Fin m → N, ψ.Realize Empty.elim ys ↔ φ.Realize Empty.elim ys)
    {M : Type w} [L.Structure M] [Nonempty M] (hMT : M ⊨ T) (xs : Fin m → M) :
    WeakForcingInf M ψ Empty.elim xs ↔ φ.Realize Empty.elim xs := by
  let ψf := ForcingFormula.ofBoundedFormulaInf ψ
  obtain ⟨G, _, j, hG⟩ := exists_generic_elementaryExtension M (FragmentInf.ofFormula ψf)
  have _ : Nonempty G := ⟨j (Classical.arbitrary M)⟩
  have hGT : G ⊨ T :=
    (Theory.model_iff T).2 fun σ hσ ↦ (j.map_sentence σ).1 ((Theory.model_iff T).1 hMT σ hσ)
  rw [weakForcingInf_iff_weakForcing_ofBoundedFormulaInf,
    weakForcing_iff_realize_of_generic j hG (FragmentInf.mem_ofFormula ψf) xs,
    ForcingFormula.realize_ofBoundedFormulaInf, heq G hGT (j ∘ xs)]
  have hmap := j.map_boundedFormula φ Empty.elim xs
  rwa [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim] at hmap

private theorem equiv_down_ulift {ι : Type uι} {m : ℕ} {T : L.Theory}
    {ψ : L.BoundedFormulaInf ι Empty m} {φ : L.BoundedFormula Empty m}
    (heq : ∀ (M : Type (max w₁ w₂)) [L.Structure M] [Nonempty M], M ⊨ T →
      ∀ xs : Fin m → M, ψ.Realize Empty.elim xs ↔ φ.Realize Empty.elim xs)
    (M : Type w₁) [L.Structure M] [Nonempty M] (hMT : M ⊨ T) (xs : Fin m → M) :
    ψ.Realize Empty.elim xs ↔ φ.Realize Empty.elim xs := by
  let _ := L.uliftStructure.{u, v, w₁, w₂} M
  let e : M ≃[L] ULift.{w₂} M := L.uliftStructureEquiv M
  have _ : Nonempty (ULift.{w₂} M) := ⟨ULift.up (Classical.arbitrary M)⟩
  have hMT' : ULift.{w₂} M ⊨ T := StrongHomClass.theory_model e
  have h1 : ψ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim (e ∘ xs) := by
    have h := (StrongHomClass.realize_boundedFormulaInf e ψ (v := Empty.elim) (xs := xs)).symm
    rwa [Subsingleton.elim (⇑e ∘ Empty.elim) Empty.elim] at h
  have h2 : φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (e ∘ xs) := by
    have h := (StrongHomClass.realize_boundedFormula e φ (v := Empty.elim) (xs := xs)).symm
    rwa [Subsingleton.elim (⇑e ∘ Empty.elim) Empty.elim] at h
  exact h1.trans ((heq (ULift.{w₂} M) hMT' (e ∘ xs)).trans h2.symm)

end Helpers

/-! ### 2. Theorem 1.1 / Section 4.1: No Expressive Efficiency -/

section NoExpressiveEfficiency

variable {L : Language.{u, v}}

private theorem realize_isInfQF_iff_of_qf_equiv {ι : Type uι} {m : ℕ}
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    {xs : Fin m → M} {ys : Fin m → N}
    (hqf : ∀ δ : L.BoundedFormula Empty m, δ.IsQF →
      (δ.Realize Empty.elim xs ↔ δ.Realize Empty.elim ys)) :
    ∀ {ψ : L.BoundedFormulaInf ι Empty m}, IsInfQF ψ →
      (ψ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim ys)
  | .falsum, _ => Iff.rfl
  | .equal t₁ t₂, _ => hqf (.equal t₁ t₂) (BoundedFormula.IsAtomic.equal t₁ t₂).isQF
  | .rel R ts, _ => hqf (.rel R ts) (BoundedFormula.IsAtomic.rel R ts).isQF
  | .imp _ _, h =>
    imp_congr (realize_isInfQF_iff_of_qf_equiv hqf h.1) (realize_isInfQF_iff_of_qf_equiv hqf h.2)
  | .all _, h => h.elim
  | .iSup _, h => exists_congr fun i ↦ realize_isInfQF_iff_of_qf_equiv hqf (h i)
  | .iInf _, h => forall_congr' fun i ↦ realize_isInfQF_iff_of_qf_equiv hqf (h i)

private theorem isQF_foldr_inf {m : ℕ} (l : List (L.BoundedFormula Empty m))
    (hl : ∀ δ ∈ l, δ.IsQF) : (l.foldr (· ⊓ ·) ⊤).IsQF := by
  induction l with
  | nil => exact (finitaryAltSigned_zero_iff_isQF false ⊤).1 (by simp)
  | cons δ _ ih =>
    exact (hl δ (List.mem_cons_self ..)).inf (ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem _ hχ))

private theorem isQF_foldr_sup {m : ℕ} (l : List (L.BoundedFormula Empty m))
    (hl : ∀ δ ∈ l, δ.IsQF) : (l.foldr (· ⊔ ·) ⊥).IsQF := by
  induction l with
  | nil => exact (finitaryAltSigned_zero_iff_isQF false ⊥).1 (by simp)
  | cons δ _ ih =>
    exact (hl δ (List.mem_cons_self ..)).sup (ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem _ hχ))

/-- **Quantifier-free (`n = 0`) compactness lemma**: if a quantifier-free infinitary formula `ψ` is
equivalent to a finitary formula `φ` in all nonempty models of a finitary theory `T` in
`Type (max u v uι)`, then `φ` is equivalent modulo `T` to a finitary quantifier-free formula `θ`. -/
theorem exists_isFinitaryQF_of_equiv_isInfQF {ι : Type uι} {m : ℕ}
    {T : L.Theory} {ψ : L.BoundedFormulaInf ι Empty m} {φ : L.BoundedFormula Empty m}
    (hψ : IsInfQF ψ)
    (heq : ∀ (M : Type (max u v uι)) [L.Structure M] [Nonempty M], M ⊨ T →
      ∀ xs : Fin m → M, ψ.Realize Empty.elim xs ↔ φ.Realize Empty.elim xs) :
    ∃ θ : L.BoundedFormula Empty m, θ.IsQF ∧ (φ ⇔[T] θ) := by
  classical
  have heq₀ : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T →
      ∀ xs : Fin m → M, ψ.Realize Empty.elim xs ↔ φ.Realize Empty.elim xs :=
    fun M _ _ hMT xs ↦ equiv_down_ulift.{u, v, uι, max u v, uι} heq M hMT xs
  let Lc := L[[Fin m]]; let ιc : L →ᴸ Lc := L.lhomWithConstants (Fin m)
  let Tc : Lc.Theory := ιc.onTheory T
  let Δ : Set (L.BoundedFormula Empty m) :=
    {δ | δ.IsQF ∧ ∀ (N : Type (max u v)) [L.Structure N] [Nonempty N], N ⊨ T →
      ∀ ys : Fin m → N, δ.Realize Empty.elim ys → φ.Realize Empty.elim ys}
  have hstep1 : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T →
      ∀ xs : Fin m → M, φ.Realize Empty.elim xs → ∃ δ ∈ Δ, δ.Realize Empty.elim xs := by
    intro M _ _ hMT xs hφM
    let TM : Lc.Theory := Tc ∪ {σ | ∃ δ : L.BoundedFormula Empty m,
      δ.IsQF ∧ δ.Realize Empty.elim xs ∧ σ = bdToConstSent δ} ∪ {(bdToConstSent φ).not}
    have hunsat : ¬ TM.IsSatisfiable := by
      rintro ⟨N⟩
      let _ : L.Structure N := ιc.reduct N; have _ : ιc.IsExpansionOn N := ιc.isExpansionOn_reduct N
      have hNT : N ⊨ T := (LHom.onTheory_model ιc T).1
        (N.is_model.mono (Set.subset_union_left.trans Set.subset_union_left))
      have hqf_eq : ∀ δ : L.BoundedFormula Empty m, δ.IsQF →
          (δ.Realize Empty.elim xs ↔ δ.Realize Empty.elim fun i ↦ (L.con i : N)) := fun δ hδ ↦
        ⟨fun hMδ ↦ (realize_bdToConstSent δ).1
            (N.is_model.realize_of_mem _ (Or.inl (Or.inr ⟨δ, hδ, hMδ, rfl⟩))),
         fun hNδ ↦ by
           by_contra hMδ
           exact BoundedFormula.realize_not.1 ((realize_bdToConstSent δ.not).1
             (N.is_model.realize_of_mem _
               (Or.inl (Or.inr ⟨δ.not, hδ.not, BoundedFormula.realize_not.2 hMδ, rfl⟩)))) hNδ⟩
      exact (Sentence.realize_not N).1 (N.is_model.realize_of_mem _ (Or.inr rfl))
        ((realize_bdToConstSent φ).2 ((heq₀ N hNT _).1
          ((realize_isInfQF_iff_of_qf_equiv hqf_eq hψ).1 ((heq₀ M hMT xs).2 hφM))))
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hunsat
    simp only [Theory.IsFinitelySatisfiable, not_forall] at hunsat
    obtain ⟨F₀, hF₀sub, hF₀unsat⟩ := hunsat
    let U := F₀.subtype fun σ ↦
      ∃ δ : L.BoundedFormula Empty m, δ.IsQF ∧ δ.Realize Empty.elim xs ∧ σ = bdToConstSent δ
    let S : Finset (L.BoundedFormula Empty m) := U.image fun x ↦ x.2.choose
    have hSspec : ∀ δ ∈ S, δ.IsQF ∧ δ.Realize Empty.elim xs := fun δ hδ ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hδ; exact ⟨x.2.choose_spec.1, x.2.choose_spec.2.1⟩
    refine ⟨S.toList.foldr (· ⊓ ·) ⊤,
      ⟨isQF_foldr_inf _ fun δ hδ ↦ (hSspec δ (Finset.mem_toList.1 hδ)).1, ?_⟩,
      (BoundedFormula.realize_foldr_inf _ _ _).2 fun δ hδ ↦
        (hSspec δ (Finset.mem_toList.1 hδ)).2⟩
    intro N _ _ hNT ys hδN; by_contra hφN
    let _ : (constantsOn (Fin m)).Structure N := constantsOn.structure ys
    have _ : N ⊨ (F₀ : Lc.Theory) := (Theory.model_iff _).2 fun σ hσ ↦ by
      rcases hF₀sub hσ with (hTc | hq) | hnot
      · exact ((LHom.onTheory_model ιc T).2 hNT).realize_of_mem σ hTc
      · rw [hq.choose_spec.2.2]
        exact (realize_bdToConstSent_withConstants ys hq.choose).2
          (((BoundedFormula.realize_foldr_inf _ _ _).1 hδN) hq.choose
            (Finset.mem_toList.2 (Finset.mem_image.2 ⟨⟨σ, hq⟩, Finset.mem_subtype.2 hσ, rfl⟩)))
      · rw [Set.mem_singleton_iff.1 hnot, Sentence.realize_not]
        exact fun h ↦ hφN ((realize_bdToConstSent_withConstants ys φ).1 h)
    exact hF₀unsat (Theory.Model.isSatisfiable N)
  let Γ : Lc.Theory := Tc ∪ {bdToConstSent φ} ∪ {σ | ∃ δ ∈ Δ, σ = (bdToConstSent δ).not}
  have hΓunsat : ¬ Γ.IsSatisfiable := by
    rintro ⟨M⟩
    let _ : L.Structure M := ιc.reduct M; have _ : ιc.IsExpansionOn M := ιc.isExpansionOn_reduct M
    have hMT : M ⊨ T := (LHom.onTheory_model ιc T).1
      (M.is_model.mono (Set.subset_union_left.trans Set.subset_union_left))
    obtain ⟨δ, hδΔ, hδM⟩ := hstep1 M hMT _
      ((realize_bdToConstSent φ).1 (M.is_model.realize_of_mem _ (Or.inl (Or.inr rfl))))
    exact (Sentence.realize_not M).1 (M.is_model.realize_of_mem _ (Or.inr ⟨δ, hδΔ, rfl⟩))
      ((realize_bdToConstSent δ).2 hδM)
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hΓunsat
  simp only [Theory.IsFinitelySatisfiable, not_forall] at hΓunsat
  obtain ⟨G₀, hG₀sub, hG₀unsat⟩ := hΓunsat
  let D₀ : Finset (L.BoundedFormula Empty m) :=
    (G₀.subtype fun σ ↦ ∃ δ ∈ Δ, σ = (bdToConstSent δ).not).image fun x ↦ x.2.choose
  have hD₀sub : ∀ δ ∈ D₀, δ ∈ Δ := fun δ hδ ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hδ; exact x.2.choose_spec.1
  refine ⟨D₀.toList.foldr (· ⊔ ·) ⊥,
    isQF_foldr_sup _ fun δ hδ ↦ (hD₀sub δ (Finset.mem_toList.1 hδ)).1, fun M v xs ↦ ?_⟩
  rw [BoundedFormula.realize_iff, Subsingleton.elim v Empty.elim]
  refine ⟨fun hφM ↦ ?_, fun hθM ↦ ?_⟩
  · by_contra hθM
    let _ : (constantsOn (Fin m)).Structure M := constantsOn.structure xs
    have _ : M ⊨ (G₀ : Lc.Theory) := (Theory.model_iff _).2 fun σ hσ ↦ by
      rcases hG₀sub hσ with (hTc | hφs) | hnotδ
      · exact ((LHom.onTheory_model ιc T).2 M.is_model).realize_of_mem σ hTc
      · rw [Set.mem_singleton_iff.1 hφs]; exact (realize_bdToConstSent_withConstants xs φ).2 hφM
      · rw [hnotδ.choose_spec.2, Sentence.realize_not]
        exact fun hδc ↦ hθM ((BoundedFormula.realize_foldr_sup _ _ _).2 ⟨hnotδ.choose,
          Finset.mem_toList.2 (Finset.mem_image.2 ⟨⟨σ, hnotδ⟩, Finset.mem_subtype.2 hσ, rfl⟩),
          (realize_bdToConstSent_withConstants xs hnotδ.choose).1 hδc⟩)
    exact hG₀unsat (Theory.Model.isSatisfiable (M : Type (max u v)))
  · obtain ⟨δ, hδmem, hδM⟩ := (BoundedFormula.realize_foldr_sup _ _ _).1 hθM
    exact (hD₀sub δ (Finset.mem_toList.1 hδmem)).2 M M.is_model xs hδM

/-- **No expressive efficiency ($\exists_n$ case)**: if an infinitary $\exists_n$ formula `ψ` is
equivalent to a finitary formula `φ` in all nonempty models of a finitary theory `T` in
`Type (max u v uι)`, then `ψ` and `φ` are equivalent over `T` to a finitary $\exists_n$ formula
`θ`. -/
theorem theorem_interpolation_exists {ι : Type uι} {m n : ℕ} {T : L.Theory}
    {ψ : L.BoundedFormulaInf ι Empty m} {φ : L.BoundedFormula Empty m}
    (hψ : IsInfExists n ψ)
    (heq : ∀ (M : Type (max u v uι)) [L.Structure M] [Nonempty M], M ⊨ T →
      ∀ xs : Fin m → M, ψ.Realize Empty.elim xs ↔ φ.Realize Empty.elim xs) :
    ∃ θ : L.BoundedFormula Empty m, IsFinitaryExists n θ ∧ (φ ⇔[T] θ) ∧
      ∀ (M : Type (max u v uι)) [L.Structure M] [Nonempty M], M ⊨ T → ∀ xs : Fin m → M,
        (ψ.Realize Empty.elim xs ↔ θ.Realize Empty.elim xs) ∧
        (φ.Realize Empty.elim xs ↔ θ.Realize Empty.elim xs) := by
  have hmain : ∃ θ : L.BoundedFormula Empty m, IsFinitaryExists n θ ∧ (φ ⇔[T] θ) := by
    cases n with
    | zero =>
      obtain ⟨θ, hθqf, hiff⟩ :=
        exists_isFinitaryQF_of_equiv_isInfQF ((altSigned_zero_iff_isQF false ψ).1 hψ) heq
      exact ⟨θ, (finitaryAltSigned_zero_iff_isQF false θ).2 hθqf, hiff⟩
    | succ k =>
      refine (exists_isFinitaryExists_iff_preserved_of_isNElementary (n := k) (T := T)
        (φ := φ)).1 fun A B _ _ _ _ hAT hBT f hf xs hAφ ↦ ?_
      have hBψ : WeakForcingInf B ψ Empty.elim (f ∘ xs) := by
        have h := weakForcingInf_of_isNElementary hf hψ
          ((weakForcingInf_iff_realize_of_equiv_finitary heq hAT xs).2 hAφ)
        rwa [Subsingleton.elim (⇑f ∘ Empty.elim) Empty.elim] at h
      exact (weakForcingInf_iff_realize_of_equiv_finitary heq hBT (f ∘ xs)).1 hBψ
  obtain ⟨θ, hθ, hiff⟩ := hmain
  refine ⟨θ, hθ, hiff, fun M _ _ hMT xs ↦ ?_⟩
  have hφθ : φ.Realize Empty.elim xs ↔ θ.Realize Empty.elim xs := hiff.realize_bd_iff
  exact ⟨(heq M hMT xs).trans hφθ, hφθ⟩

/-- **No expressive efficiency ($\forall_n$ case)**: if an infinitary $\forall_n$ formula `ψ` is
equivalent to a finitary formula `φ` in all nonempty models of a finitary theory `T` in
`Type (max u v uι)`, then `ψ` and `φ` are equivalent over `T` to a finitary $\forall_n$ formula
`θ`. -/
theorem theorem_interpolation_forall {ι : Type uι} {m n : ℕ} {T : L.Theory}
    {ψ : L.BoundedFormulaInf ι Empty m} {φ : L.BoundedFormula Empty m}
    (hψ : IsInfForall n ψ)
    (heq : ∀ (M : Type (max u v uι)) [L.Structure M] [Nonempty M], M ⊨ T →
      ∀ xs : Fin m → M, ψ.Realize Empty.elim xs ↔ φ.Realize Empty.elim xs) :
    ∃ θ : L.BoundedFormula Empty m, IsFinitaryForall n θ ∧ (φ ⇔[T] θ) ∧
      ∀ (M : Type (max u v uι)) [L.Structure M] [Nonempty M], M ⊨ T → ∀ xs : Fin m → M,
        (ψ.Realize Empty.elim xs ↔ θ.Realize Empty.elim xs) ∧
        (φ.Realize Empty.elim xs ↔ θ.Realize Empty.elim xs) := by
  obtain ⟨θ₀, hθ₀ex, hiff₀, _⟩ :=
    theorem_interpolation_exists (n := n) (T := T) (ψ := ψ.not) (φ := φ.not)
      (by simpa using hψ) (fun M _ _ hMT xs ↦ not_congr (heq M hMT xs))
  have hiff : φ ⇔[T] θ₀.not := (BoundedFormula.iff_not_not (T := T) φ).trans hiff₀.not
  refine ⟨θ₀.not, by simpa using hθ₀ex, hiff, fun M _ _ hMT xs ↦ ?_⟩
  have hφθ : φ.Realize Empty.elim xs ↔ θ₀.not.Realize Empty.elim xs := hiff.realize_bd_iff
  exact ⟨(heq M hMT xs).trans hφθ, hφθ⟩

/-- **No expressive efficiency (unified signed form)**: for any polarity `s : Bool` and level
`n : ℕ`, if an infinitary formula `ψ` with `altSigned s n ψ` is equivalent to a finitary formula
`φ` in all nonempty models of a finitary theory `T` in `Type (max u v uι)`, then `ψ` and `φ` are
equivalent over `T` to a finitary formula `θ` with `finitaryAltSigned s n θ`. -/
theorem theorem_interpolation {ι : Type uι} {m n : ℕ} {s : Bool} {T : L.Theory}
    {ψ : L.BoundedFormulaInf ι Empty m} {φ : L.BoundedFormula Empty m}
    (hψ : altSigned s n ψ)
    (heq : ∀ (M : Type (max u v uι)) [L.Structure M] [Nonempty M], M ⊨ T →
      ∀ xs : Fin m → M, ψ.Realize Empty.elim xs ↔ φ.Realize Empty.elim xs) :
    ∃ θ : L.BoundedFormula Empty m, finitaryAltSigned s n θ ∧ (φ ⇔[T] θ) ∧
      ∀ (M : Type (max u v uι)) [L.Structure M] [Nonempty M], M ⊨ T → ∀ xs : Fin m → M,
        (ψ.Realize Empty.elim xs ↔ θ.Realize Empty.elim xs) ∧
        (φ.Realize Empty.elim xs ↔ θ.Realize Empty.elim xs) := by
  cases s with
  | false => exact theorem_interpolation_exists hψ heq
  | true => exact theorem_interpolation_forall hψ heq

/-- Universe-polymorphic corollary of `theorem_interpolation`: when `ψ` and `φ` are equivalent in
all nonempty models of `T` in `Type (max u v uι w)`, the resulting finitary `finitaryAltSigned s n`
formula `θ` is equivalent to both `ψ` and `φ` across all nonempty models of `T` in
`Type (max u v uι w)`. -/
theorem theorem_interpolation_universe {ι : Type uι} {m n : ℕ} {s : Bool} {T : L.Theory}
    {ψ : L.BoundedFormulaInf ι Empty m} {φ : L.BoundedFormula Empty m}
    (hψ : altSigned s n ψ)
    (heq : ∀ (M : Type (max u v uι w)) [L.Structure M] [Nonempty M], M ⊨ T →
      ∀ xs : Fin m → M, ψ.Realize Empty.elim xs ↔ φ.Realize Empty.elim xs) :
    ∃ θ : L.BoundedFormula Empty m, finitaryAltSigned s n θ ∧ (φ ⇔[T] θ) ∧
      ∀ (M : Type (max u v uι w)) [L.Structure M] [Nonempty M], M ⊨ T → ∀ xs : Fin m → M,
        (ψ.Realize Empty.elim xs ↔ θ.Realize Empty.elim xs) ∧
        (φ.Realize Empty.elim xs ↔ θ.Realize Empty.elim xs) := by
  obtain ⟨θ, hθ, hiff, _⟩ := theorem_interpolation hψ
    (fun M _ _ hMT xs ↦ equiv_down_ulift.{u, v, uι, max u v uι, w} heq M hMT xs)
  refine ⟨θ, hθ, hiff, fun M _ _ hMT xs ↦ ?_⟩
  have hφθ : φ.Realize Empty.elim xs ↔ θ.Realize Empty.elim xs := hiff.realize_bd_iff
  exact ⟨(heq M hMT xs).trans hφθ, hφθ⟩

/-! ### 3. Alternative Amalgamation Proof of Weak-Forcing Preservation -/

private theorem snoc_comp_of_comm {α β γ : Type*} {m : ℕ} {g : α → β} {h : β → γ}
    {p : α → γ} (hp : ∀ a, h (g a) = p a) (xs : Fin m → α) (y : β) :
    Fin.snoc (p ∘ xs) (h y) = h ∘ Fin.snoc (g ∘ xs) y := by
  ext r; refine Fin.lastCases (by simp) (fun r₀ ↦ ?_) r
  simp only [Fin.snoc_castSucc, Function.comp_apply]; exact (hp (xs r₀)).symm

private theorem weakForcingInf_of_isNElementary_amalg_step {ι : Type uι} (n : ℕ)
    (ih_prev : ∀ k, n = k + 1 →
      ∀ {A B : Type (max u v w)} [L.Structure A] [L.Structure B] {f : A ↪[L] B},
        IsNElementary k f → ∀ {m : ℕ} (ψ : L.BoundedFormulaInf ι Empty m),
          altSigned true (k + 1) ψ → ∀ xs : Fin m → A,
            WeakForcingInf B ψ Empty.elim (f ∘ xs) → WeakForcingInf A ψ Empty.elim xs) :
    ∀ {m : ℕ} (ψ : L.BoundedFormulaInf ι Empty m) (s : Bool)
      {A B : Type (max u v w)} [L.Structure A] [L.Structure B] {f : A ↪[L] B},
      IsNElementary n f → altSigned s (n + 1) ψ → ∀ xs : Fin m → A,
        if s then WeakForcingInf B ψ Empty.elim (f ∘ xs) → WeakForcingInf A ψ Empty.elim xs
        else WeakForcingInf A ψ Empty.elim xs → WeakForcingInf B ψ Empty.elim (f ∘ xs) := by
  intro m ψ
  induction ψ with
  | falsum => intro s _ _ _ _ _ _ _ _; cases s <;> simp
  | equal t₁ t₂ =>
    intro s A B _ _ f _ _ xs
    have heq := (BoundedFormula.IsAtomic.equal t₁ t₂).isQF.realize_embedding f
      (v := Empty.elim) (xs := xs)
    rw [Subsingleton.elim (⇑f ∘ Empty.elim) Empty.elim] at heq
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, weakForcingInf_equal]
    · exact heq.2
    · exact heq.1
  | rel R ts =>
    intro s A B _ _ f _ _ xs
    have heq := (BoundedFormula.IsAtomic.rel R ts).isQF.realize_embedding f
      (v := Empty.elim) (xs := xs)
    rw [Subsingleton.elim (⇑f ∘ Empty.elim) Empty.elim] at heq
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, weakForcingInf_rel]
    · exact heq.2
    · exact heq.1
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro s A B _ _ f hf hψ xs
    obtain ⟨h₁, h₂⟩ := (altSigned_imp s (n + 1) ψ₁ ψ₂).1 hψ
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, weakForcingInf_imp]
    · exact fun hA hB₁ ↦ ih₂ false hf h₂ xs (hA (ih₁ true hf h₁ xs hB₁))
    · exact fun hB hA₁ ↦ ih₂ true hf h₂ xs (hB (ih₁ false hf h₁ xs hA₁))
  | iSup ψs ih =>
    intro s A B _ _ f hf hψ xs
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, weakForcingInf_iSup]
    · exact fun ⟨i, hi⟩ ↦ ⟨i, ih i false hf (hψ i) xs hi⟩
    · exact fun ⟨i, hi⟩ ↦ ⟨i, ih i true hf (hψ i) xs hi⟩
  | iInf ψs ih =>
    intro s A B _ _ f hf hψ xs
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, weakForcingInf_iInf]
    · exact fun hA i ↦ ih i false hf (hψ i) xs (hA i)
    · exact fun hB i ↦ ih i true hf (hψ i) xs (hB i)
  | all φ ih =>
    intro s A B _ _ f hf hψ xs
    cases s with
    | true =>
      simp only [↓reduceIte]
      intro hB; rw [weakForcingInf_all]; intro A' _ g a'
      rw [Subsingleton.elim (⇑g ∘ Empty.elim) Empty.elim]
      obtain ⟨B', _, j, h, hh, hcomm⟩ := exists_amalgamation_one f hf g
      have hB' := hB.all_elim j (h a')
      rw [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim, ← Function.comp_assoc (⇑j) (⇑f) xs,
        snoc_comp_of_comm (g := ⇑g) (h := ⇑h) (p := ⇑j ∘ ⇑f)
          (fun a ↦ DFunLike.congr_fun hcomm a) xs a'] at hB'
      exact ih true hh ((altSigned_succ_true_all n φ).1 hψ) (Fin.snoc (⇑g ∘ xs) a') hB'
    | false =>
      cases n with
      | zero => exact ((altSigned_one_false_all φ).1 hψ).elim
      | succ k =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro hA; rw [weakForcingInf_all]; intro B' _ j b'
        rw [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim]
        obtain ⟨C, _, g, h, hh, hcomm⟩ := exists_amalgamation_two (j.toEmbedding.comp f)
          (IsNElementary.comp (IsNElementary.of_elementaryEmbedding j (k + 1)) hf)
        have hC := hA.all_elim g (h b')
        rw [Subsingleton.elim (⇑g ∘ Empty.elim) Empty.elim,
          snoc_comp_of_comm (g := ⇑j ∘ ⇑f) (h := ⇑h) (p := ⇑g)
            (fun a ↦ DFunLike.congr_fun hcomm a) xs b'] at hC
        exact ih_prev k rfl hh φ ((altSigned_add_two_false_all k φ).1 hψ)
          (Fin.snoc (⇑j ∘ ⇑f ∘ xs) b') hC

private theorem weakForcingInf_of_isNElementary_amalg_aux {ι : Type uι} :
    ∀ (n : ℕ) {m : ℕ} (ψ : L.BoundedFormulaInf ι Empty m) (s : Bool)
      {A B : Type (max u v w)} [L.Structure A] [L.Structure B] {f : A ↪[L] B},
      IsNElementary n f → altSigned s (n + 1) ψ → ∀ xs : Fin m → A,
        if s then WeakForcingInf B ψ Empty.elim (f ∘ xs) → WeakForcingInf A ψ Empty.elim xs
        else WeakForcingInf A ψ Empty.elim xs → WeakForcingInf B ψ Empty.elim (f ∘ xs)
  | 0 => weakForcingInf_of_isNElementary_amalg_step 0 fun _ h ↦ nomatch h
  | k + 1 => weakForcingInf_of_isNElementary_amalg_step (k + 1) fun k' hk ↦ by
      cases hk; exact fun {_ _} _ _ {_} hf {_} ψ hψ xs ↦
        weakForcingInf_of_isNElementary_amalg_aux k ψ true hf hψ xs

/-- **Alternative amalgamation proof of upward weak-forcing preservation**: directly by induction on
`n` and formula structure via `exists_amalgamation_one` and `exists_amalgamation_two` (without
invoking `forceNF`), weak forcing of any infinitary $\exists_{n+1}$ formula is preserved upwards
along every `n`-elementary embedding across arbitrary carrier universes. -/
theorem weakForcingInf_of_isNElementary_via_amalgamation {ι : Type uι} {n m : ℕ}
    {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B] {f : A ↪[L] B}
    (hf : IsNElementary n f) {ψ : L.BoundedFormulaInf ι Empty m} (hψ : IsInfExists (n + 1) ψ)
    {xs : Fin m → A} (hA : WeakForcingInf A ψ Empty.elim xs) :
    WeakForcingInf B ψ Empty.elim (f ∘ xs) := by
  let _ := L.uliftStructure.{u, v, w₁, max u v w₂} A
  let _ := L.uliftStructure.{u, v, w₂, max u v w₁} B
  let eA : A ≃[L] ULift.{max u v w₂} A := L.uliftStructureEquiv A
  let eB : B ≃[L] ULift.{max u v w₁} B := L.uliftStructureEquiv B
  let f' : ULift.{max u v w₂} A ↪[L] ULift.{max u v w₁} B :=
    (eB.toEmbedding.comp f).comp eA.symm.toEmbedding
  have hf' : IsNElementary n f' :=
    IsNElementary.comp (IsNElementary.comp
      (IsNElementary.of_elementaryEmbedding eB.toElementaryEmbedding n) hf)
      (IsNElementary.of_elementaryEmbedding eA.symm.toElementaryEmbedding n)
  have hA' : WeakForcingInf (ULift.{max u v w₂} A) ψ Empty.elim (eA ∘ xs) := by
    have h := (weakForcingInf_iff_of_elementaryEmbedding eA.toElementaryEmbedding ψ Empty.elim xs).1
      hA
    rwa [Subsingleton.elim (⇑eA.toElementaryEmbedding ∘ Empty.elim) Empty.elim] at h
  have hB' := weakForcingInf_of_isNElementary_amalg_aux.{u, v, uι, max w₁ w₂} n ψ false hf' hψ
    (eA ∘ xs) hA'
  have hcomp : ⇑f' ∘ ⇑eA ∘ xs = ⇑eB.toElementaryEmbedding ∘ ⇑f ∘ xs := by ext i; rfl
  rw [hcomp] at hB'
  exact (weakForcingInf_iff_of_elementaryEmbedding eB.toElementaryEmbedding ψ Empty.elim
    (f ∘ xs)).2 (by rwa [Subsingleton.elim (⇑eB.toElementaryEmbedding ∘ Empty.elim) Empty.elim])

/-! ### 4. Remark 4.2: Borel Complexity Bounds and Countable-Model Sufficiency -/

private abbrev configSet [L.IsRelational] {m : ℕ} (φ : L.BoundedFormula Empty m)
    (xs : Fin m → ℕ) : Set (TauCeti.RelationalConfiguration L ℕ) :=
  {c | @BoundedFormula.Realize L ℕ c.toStructure Empty m φ Empty.elim xs}

private theorem isBoldface_of_isClopen {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsClopen s) (s' : Bool) (n : ℕ) :
    if s' then Descriptive.IsBoldfacePi0 n s else Descriptive.IsBoldfaceSigma0 n s := by
  cases s'
  · exact Descriptive.isBoldfaceSigma0_of_isClopen hs n
  · exact Descriptive.isBoldfacePi0_of_isClopen hs n

private theorem isBoldface_setOf_realize_finitary [L.IsRelational] :
    ∀ {m : ℕ} (φ : L.BoundedFormula Empty m) (s : Bool) (n : ℕ),
      finitaryAltSigned s n φ → ∀ xs : Fin m → ℕ,
        if s then Descriptive.IsBoldfacePi0 n (configSet φ xs)
        else Descriptive.IsBoldfaceSigma0 n (configSet φ xs)
  | m, .falsum, s, n, _, xs =>
    isBoldface_of_isClopen (by
      have heq : configSet (L := L) (.falsum : L.BoundedFormula Empty m) xs = ∅ := by
        ext c; exact iff_of_false id id
      rw [heq]; exact isClopen_empty) s n
  | m, .equal t₁ t₂, s, n, _, xs => by
    obtain ⟨a, rfl⟩ := t₁.exists_eq_var_of_isRelational
    obtain ⟨b, rfl⟩ := t₂.exists_eq_var_of_isRelational
    refine isBoldface_of_isClopen ?_ s n
    by_cases h : Sum.elim Empty.elim xs a = Sum.elim Empty.elim xs b
    · have heq : configSet (L := L) (.equal (.var a) (.var b)) xs = Set.univ := by
        ext c; exact iff_of_true h trivial
      rw [heq]; exact isClopen_univ
    · have heq : configSet (L := L) (.equal (.var a) (.var b)) xs = ∅ := by
        ext c; exact iff_of_false h id
      rw [heq]; exact isClopen_empty
  | m, .rel R ts, s, n, _, xs => by
    choose a ha using fun i ↦ (ts i).exists_eq_var_of_isRelational
    have heq : configSet (L := L) (.rel R ts) xs =
        {c | c.eval (TauCeti.RelationalConfiguration.atom R fun i ↦
          Sum.elim Empty.elim xs (a i)) = true} := by
      ext c; change c.toStructure.RelMap R _ ↔ _
      simp only [ha, Term.realize_var, TauCeti.RelationalConfiguration.toStructure_relMap]; rfl
    exact isBoldface_of_isClopen
      (heq ▸ TauCeti.RelationalConfiguration.isClopen_setOf_eval _ true) s n
  | _, .imp φ₁ φ₂, s, n, h, xs => by
    obtain ⟨h₁, h₂⟩ := (finitaryAltSigned_imp s n φ₁ φ₂).1 h
    have heq : configSet (φ₁.imp φ₂) xs = (configSet φ₁ xs)ᶜ ∪ configSet φ₂ xs := by
      ext c; simp only [configSet, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff,
        BoundedFormula.realize_imp, imp_iff_not_or]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [heq]
      exact (Descriptive.IsBoldfacePi0.isBoldfaceSigma0_compl
        (isBoldface_setOf_realize_finitary φ₁ true n h₁ xs)).union
        (isBoldface_setOf_realize_finitary φ₂ false n h₂ xs)
    · simp only [↓reduceIte]; rw [heq]
      exact (Descriptive.IsBoldfaceSigma0.isBoldfacePi0_compl
        (isBoldface_setOf_realize_finitary φ₁ false n h₁ xs)).union
        (isBoldface_setOf_realize_finitary φ₂ true n h₂ xs)
  | _, .all φ₁, s, n, h, xs => by
    have heq : configSet φ₁.all xs = ⋂ y : ℕ, configSet φ₁ (Fin.snoc xs y) := by
      ext c; simp only [configSet, Set.mem_ofPred_eq, Set.mem_iInter, BoundedFormula.realize_all]
    cases n with
    | zero => cases s <;> exact h.elim
    | succ n' =>
      cases s with
      | true =>
        simp only [↓reduceIte]; rw [heq]
        exact Descriptive.IsBoldfacePi0.iInter_nat fun y ↦
          isBoldface_setOf_realize_finitary φ₁ true (n' + 1)
            ((finitaryAltSigned_all_succ true n' φ₁).1 h) (Fin.snoc xs y)
      | false =>
        cases n' with
        | zero => exact h.elim
        | succ k =>
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [heq]
          exact (Descriptive.IsBoldfacePi0.iInter_nat fun y ↦
            isBoldface_setOf_realize_finitary φ₁ true (k + 1)
              ((finitaryAltSigned_all_succ false (k + 1) φ₁).1 h).2
              (Fin.snoc xs y)).isBoldfaceSigma0_succ

private theorem modelsOf_toOmega_eq_of_nat_equiv [L.IsRelational] {φ θ : L.Sentence}
    (heq : ∀ [L.Structure ℕ], (ℕ ⊨ φ ↔ ℕ ⊨ θ)) :
    TauCeti.RelationalConfiguration.modelsOf (V := ℕ) φ.toOmega = configSet θ default := by
  ext c
  simp only [TauCeti.RelationalConfiguration.mem_modelsOf, configSet, Set.mem_ofPred_eq,
    Sentence.realize_toInf]
  have h := @heq c.toStructure
  simp only [Sentence.Realize, Formula.Realize] at h ⊢
  convert h

/-- **Borel pointclass bound for finitary $\exists_n$ sentences**: over any relational language
`L`, if a finitary sentence `φ` is equivalent on `ℕ`-structures to a finitary $\exists_n$
sentence, then `modelsOf φ.toOmega` belongs to $\boldsymbol{\Sigma}^0_n$ in
`TauCeti.RelationalConfiguration L ℕ`. -/
theorem isBoldfaceSigma0_modelsOf_of_isFinitaryExists [L.IsRelational] {n : ℕ} {φ : L.Sentence}
    (h : ∃ θ : L.Sentence, IsFinitaryExists n θ ∧ ∀ [L.Structure ℕ], (ℕ ⊨ φ ↔ ℕ ⊨ θ)) :
    Descriptive.IsBoldfaceSigma0 n
      (TauCeti.RelationalConfiguration.modelsOf (V := ℕ) φ.toOmega) := by
  obtain ⟨θ, hθ, heq⟩ := h
  rw [modelsOf_toOmega_eq_of_nat_equiv heq]
  exact isBoldface_setOf_realize_finitary θ false n hθ default

/-- **Borel pointclass bound for finitary $\forall_n$ sentences**: over any relational language
`L`, if a finitary sentence `φ` is equivalent on `ℕ`-structures to a finitary $\forall_n$
sentence, then `modelsOf φ.toOmega` belongs to $\boldsymbol{\Pi}^0_n$ in
`TauCeti.RelationalConfiguration L ℕ`. -/
theorem isBoldfacePi0_modelsOf_of_isFinitaryForall [L.IsRelational] {n : ℕ} {φ : L.Sentence}
    (h : ∃ θ : L.Sentence, IsFinitaryForall n θ ∧ ∀ [L.Structure ℕ], (ℕ ⊨ φ ↔ ℕ ⊨ θ)) :
    Descriptive.IsBoldfacePi0 n
      (TauCeti.RelationalConfiguration.modelsOf (V := ℕ) φ.toOmega) := by
  obtain ⟨θ, hθ, heq⟩ := h
  rw [modelsOf_toOmega_eq_of_nat_equiv heq]
  exact isBoldface_setOf_realize_finitary θ true n hθ default

private theorem sentenceω_entails_all_of_countable {ψ χ : L.Sentenceω}
    (hcount : ∀ (M : Type w₀) [L.Structure M] [Countable M] [Nonempty M],
      SentenceInf.Realize ψ M → SentenceInf.Realize χ M)
    (M : Type w) [L.Structure M] [Nonempty M] (hψM : SentenceInf.Realize ψ M) :
    SentenceInf.Realize χ M := by
  by_contra hχM
  have hTM : ({ψ, χ.not} : L.Theoryω).Model M := by
    simp [Theoryω.model_insert_iff, Theoryω.model_singleton_iff, hψM, hχM]
  obtain ⟨N, _, _, _, hTN⟩ := Theoryω.Model.exists_countable_model.{u, v, w, w₀} (by simp) hTM
  exact SentenceInf.realize_not.1
    (hTN.realize_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (hcount N (hTN.realize_of_mem (Set.mem_insert _ _)))

private theorem sentenceω_equiv_finitary_of_countable {ψ : L.Sentenceω} {φ : L.Sentence}
    (hcount : ∀ (M : Type w₀) [L.Structure M] [Countable M] [Nonempty M],
      SentenceInf.Realize ψ M ↔ M ⊨ φ)
    (M : Type w) [L.Structure M] [Nonempty M] :
    SentenceInf.Realize ψ M ↔ M ⊨ φ :=
  ⟨fun h ↦ (Sentence.realize_toInf φ M).1 (sentenceω_entails_all_of_countable (fun N _ _ _ hN ↦
      (Sentence.realize_toInf φ N).2 ((hcount N).1 hN)) M h),
   fun h ↦ sentenceω_entails_all_of_countable (fun N _ _ _ hN ↦
      (hcount N).2 ((Sentence.realize_toInf φ N).1 hN)) M ((Sentence.realize_toInf φ M).2 h)⟩

/-- **Countable-model no expressive efficiency**: if a finitary sentence `φ` and an
$\mathcal{L}_{\omega_1,\omega}$ sentence `ψ` with `altSigned s n ψ` are equivalent in all
countable nonempty structures in `Type w₀`, then by downward Löwenheim–Skolem they are equivalent
in all nonempty structures in every universe, and hence both are equivalent to a finitary
`finitaryAltSigned s n` sentence. -/
theorem theorem_interpolation_from_countable_equiv {s : Bool} {n : ℕ}
    {ψ : L.Sentenceω} {φ : L.Sentence} (hψ : altSigned s n ψ)
    (hcount : ∀ (M : Type w₀) [L.Structure M] [Countable M] [Nonempty M],
      SentenceInf.Realize ψ M ↔ M ⊨ φ) :
    ∃ θ : L.Sentence, finitaryAltSigned s n θ ∧ (φ ⇔[(∅ : L.Theory)] θ) ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M],
        (SentenceInf.Realize ψ M ↔ M ⊨ θ) ∧ (M ⊨ φ ↔ M ⊨ θ) := by
  have heq : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ (∅ : L.Theory) →
      ∀ xs : Fin 0 → M, ψ.Realize Empty.elim xs ↔ BoundedFormula.Realize φ Empty.elim xs := by
    intro M _ _ _ xs
    rw [Subsingleton.elim xs default, ← FormulaInf.realize_def, ← SentenceInf.realize_def,
      Subsingleton.elim (Empty.elim : Empty → M) default]
    exact sentenceω_equiv_finitary_of_countable hcount M
  obtain ⟨θ, hθ, hiff, _⟩ := theorem_interpolation (T := ∅) (ι := ℕ) hψ heq
  refine ⟨θ, hθ, hiff, fun M _ _ ↦ ?_⟩
  have _ : M ⊨ (∅ : L.Theory) := (Theory.model_iff ∅).2 fun _ h ↦ h.elim
  have hφθ : M ⊨ φ ↔ M ⊨ θ := hiff.models_sentence_iff
  exact ⟨(sentenceω_equiv_finitary_of_countable hcount M).trans hφθ, hφθ⟩

end NoExpressiveEfficiency

/-! ### 5. Theorem 1.2 / Section 4.2.1: Preservation by Elementary Extensions in `L_{∞,ω}` -/

section ElementaryPreservationInf

variable {L : Language.{u, v}}

private theorem realize_iff_weakForcingInf_of_preserved {ι : Type uι} {m : ℕ} {T : L.Theory}
    {ψ : L.BoundedFormulaInf ι Empty m}
    (hpres : ∀ (M N : Type (max u v uι)) [L.Structure M] [L.Structure N], M ⊨ T → N ⊨ T →
      ∀ (j : M ↪ₑ[L] N) (xs : Fin m → M),
        ψ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim (j ∘ xs))
    {M : Type (max u v uι)} [L.Structure M] (hMT : M ⊨ T) (xs : Fin m → M) :
    ψ.Realize Empty.elim xs ↔ WeakForcingInf M ψ Empty.elim xs := by
  let ψf := ForcingFormula.ofBoundedFormulaInf ψ
  obtain ⟨G, _, j, hG⟩ := exists_generic_elementaryExtension M (FragmentInf.ofFormula ψf)
  have hGT : G ⊨ T :=
    (Theory.model_iff T).2 fun σ hσ ↦ (j.map_sentence σ).1 ((Theory.model_iff T).1 hMT σ hσ)
  rw [weakForcingInf_iff_weakForcing_ofBoundedFormulaInf,
    weakForcing_iff_realize_of_generic j hG (FragmentInf.mem_ofFormula ψf) xs,
    ForcingFormula.realize_ofBoundedFormulaInf]
  exact hpres M G hMT hGT j xs

/-- **Preservation by elementary extensions in $\mathcal{L}_{\infty,\omega}$**: an
$\mathcal{L}_{\infty,\omega}$ formula `ψ` transfers across elementary extensions of models of a
finitary theory `T` in `Type (max u v uι)` if and only if it is equivalent in all models of `T` in
`Type (max u v uι)` to an elementary formula `⋁_i ⋀_j θ_{i,j}` of finitary formulas. -/
theorem theorem_preservation {ι : Type uι} {m : ℕ} (T : L.Theory)
    (ψ : L.BoundedFormulaInf ι Empty m) :
    (∀ (M N : Type (max u v uι)) [L.Structure M] [L.Structure N], M ⊨ T → N ⊨ T →
      ∀ (j : M ↪ₑ[L] N) (xs : Fin m → M),
        ψ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim (j ∘ xs)) ↔
    ∃ (κ : Type uι) (θ : κ → κ → L.BoundedFormula Empty m),
      ∀ (M : Type (max u v uι)) [L.Structure M], M ⊨ T → ∀ xs : Fin m → M,
        ψ.Realize Empty.elim xs ↔
          (BoundedFormulaInf.iSup fun i : κ ↦
            BoundedFormulaInf.iInf fun j : κ ↦ (θ i j).toInf).Realize Empty.elim xs := by
  constructor
  · intro hpres
    obtain ⟨κ, θ, hforce, _⟩ := exists_elementary_force_formula.{u, v, 0, uι, max u v uι} ψ
    exact ⟨κ, θ, fun M _ hMT xs ↦
      (realize_iff_weakForcingInf_of_preserved hpres hMT xs).trans (hforce M Empty.elim xs)⟩
  · rintro ⟨κ, θ, heq⟩ M N _ _ hMT hNT j xs
    rw [heq M hMT xs, heq N hNT (j ∘ xs)]
    simp only [BoundedFormulaInf.realize_iSup, BoundedFormulaInf.realize_iInf,
      BoundedFormula.realize_toInf]
    refine exists_congr fun i ↦ forall_congr' fun k ↦ ?_
    have hmap := j.map_boundedFormula (θ i k) Empty.elim xs
    rw [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim] at hmap; exact hmap.symm

/-- **Alternation-preserving clause of elementary preservation in $\mathcal{L}_{\infty,\omega}$**:
if `ψ` transfers across elementary extensions of models of `T` and satisfies `altSigned s n ψ`,
then `ψ` is equivalent in all models of `T` in `Type (max u v uι)` to `⋁_i ⋀_j θ_{i,j}` with every
finitary conjunct `θ i j` satisfying `finitaryAltSigned s n (θ i j)`. -/
theorem theorem_preservation_alt {ι : Type uι} {m n : ℕ} {s : Bool} {T : L.Theory}
    {ψ : L.BoundedFormulaInf ι Empty m} (hψ : altSigned s n ψ)
    (hpres : ∀ (M N : Type (max u v uι)) [L.Structure M] [L.Structure N], M ⊨ T → N ⊨ T →
      ∀ (j : M ↪ₑ[L] N) (xs : Fin m → M),
        ψ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim (j ∘ xs)) :
    ∃ (κ : Type uι) (θ : κ → κ → L.BoundedFormula Empty m),
      (∀ i j, finitaryAltSigned s n (θ i j)) ∧
      ∀ (M : Type (max u v uι)) [L.Structure M], M ⊨ T → ∀ xs : Fin m → M,
        ψ.Realize Empty.elim xs ↔
          (BoundedFormulaInf.iSup fun i : κ ↦
            BoundedFormulaInf.iInf fun j : κ ↦ (θ i j).toInf).Realize Empty.elim xs := by
  obtain ⟨κ, θ, hforce, halt⟩ := exists_elementary_force_formula.{u, v, 0, uι, max u v uι} ψ
  exact ⟨κ, θ, halt s n hψ, fun M _ hMT xs ↦
    (realize_iff_weakForcingInf_of_preserved hpres hMT xs).trans (hforce M Empty.elim xs)⟩

/-- Consequence of `theorem_preservation_alt`: if an infinitary $\exists_{n+1}$ formula `ψ`
transfers across elementary extensions of models of `T`, then `ψ` is preserved upwards along every
`n`-elementary embedding between models of `T`. -/
theorem preservation_exists_succ_of_isNElementary {ι : Type uι} {m n : ℕ} {T : L.Theory}
    {ψ : L.BoundedFormulaInf ι Empty m} (hψ : IsInfExists (n + 1) ψ)
    (hpres : ∀ (M N : Type (max u v uι)) [L.Structure M] [L.Structure N], M ⊨ T → N ⊨ T →
      ∀ (j : M ↪ₑ[L] N) (xs : Fin m → M),
        ψ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim (j ∘ xs))
    {M N : Type (max u v uι)} [L.Structure M] [L.Structure N] (hMT : M ⊨ T) (hNT : N ⊨ T)
    {f : M ↪[L] N} (hf : IsNElementary n f) {xs : Fin m → M} (hM : ψ.Realize Empty.elim xs) :
    ψ.Realize Empty.elim (f ∘ xs) := by
  have hwN : WeakForcingInf N ψ Empty.elim (f ∘ xs) := by
    have h := weakForcingInf_of_isNElementary hf hψ
      ((realize_iff_weakForcingInf_of_preserved hpres hMT xs).1 hM)
    rwa [Subsingleton.elim (⇑f ∘ Empty.elim) Empty.elim] at h
  exact (realize_iff_weakForcingInf_of_preserved hpres hNT (f ∘ xs)).2 hwN

/-- Dual consequence of `theorem_preservation_alt`: if an infinitary $\forall_{n+1}$ formula `ψ`
transfers across elementary extensions of models of `T`, then `ψ` is preserved downwards along
every `n`-elementary embedding between models of `T`. -/
theorem preservation_forall_succ_of_isNElementary {ι : Type uι} {m n : ℕ} {T : L.Theory}
    {ψ : L.BoundedFormulaInf ι Empty m} (hψ : IsInfForall (n + 1) ψ)
    (hpres : ∀ (M N : Type (max u v uι)) [L.Structure M] [L.Structure N], M ⊨ T → N ⊨ T →
      ∀ (j : M ↪ₑ[L] N) (xs : Fin m → M),
        ψ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim (j ∘ xs))
    {M N : Type (max u v uι)} [L.Structure M] [L.Structure N] (hMT : M ⊨ T) (hNT : N ⊨ T)
    {f : M ↪[L] N} (hf : IsNElementary n f) {xs : Fin m → M}
    (hN : ψ.Realize Empty.elim (f ∘ xs)) :
    ψ.Realize Empty.elim xs :=
  (realize_iff_weakForcingInf_of_preserved hpres hMT xs).2
    (weakForcingInf_of_isNElementary_forall hf hψ (by
      have h := (realize_iff_weakForcingInf_of_preserved hpres hNT (f ∘ xs)).1 hN
      rwa [Subsingleton.elim (⇑f ∘ Empty.elim) Empty.elim]))

end ElementaryPreservationInf

/-! ### 6. Malitz Interpolation, Malitz Preservation, and `L_{ω₁,ω}` Preservation -/

section MalitzAndCountablePreservation

variable {L : Language.{u, v}}

/-- **Malitz interpolation theorem**: over a relational language `L`, if `φ` entails an infinitary
$\forall_1$ sentence `ψ`, then there is an infinitary $\forall_1$ sentence `θ` in the shared
relation symbols of `φ` and `ψ` with `φ ⊨ θ` and `θ ⊨ ψ`. -/
theorem theorem_malitz_interpolation [L.IsRelational] (φ ψ : L.Sentenceω)
    (hψ : IsInfForall 1 ψ) (h : φ.Entails ψ) :
    ∃ θ : L.Sentenceω, IsInfForall 1 θ ∧ θ.relationsIn ⊆ φ.relationsIn ∩ ψ.relationsIn ∧
      φ.Entails θ ∧ θ.Entails ψ := by
  obtain ⟨θ, hθu, hrel, hφθ, hθψ⟩ :=
    FirstOrder.Language.malitz_interpolation φ ψ ((altSigned_one_iff_universalSigned true ψ).1 hψ) h
  exact ⟨θ, (altSigned_one_iff_universalSigned true θ).2 hθu, hrel, hφθ, hθψ⟩

/-- **Malitz preservation theorem**: for any $\mathcal{L}_{\omega_1,\omega}$ sentences `φ` and `σ`
over an arbitrary first-order language `L`, `φ` is preserved upwards under `L`-embeddings between
models of `σ` if and only if `φ` is equivalent modulo `σ` to an infinitary $\exists_1$ sentence. -/
theorem theorem_malitz_preservation (φ σ : L.Sentenceω) :
    (∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] (_ : M ↪[L] N),
      SentenceInf.Realize σ M → SentenceInf.Realize σ N →
      SentenceInf.Realize φ M → SentenceInf.Realize φ N) ↔
    ∃ θ : L.Sentenceω, IsInfExists 1 θ ∧
      ∀ (M : Type w) [L.Structure M],
        SentenceInf.Realize σ M → (SentenceInf.Realize φ M ↔ SentenceInf.Realize θ M) := by
  rw [malitz_preservation.{u, v, w} φ σ]
  exact exists_congr fun θ ↦ and_congr_left' (altSigned_one_iff_universalSigned false θ).symm

/-! #### Definable constant-parameter expansion from a symbol sublanguage -/

section SublanguageExpansion

variable (F : Set (Σ k, L.Functions k)) (R : Set (Σ k, L.Relations k))

@[instance_reducible]
private noncomputable def constParamExpansion {M : Type w} [(symbSublang F R).Structure M]
    (c : M) : L.Structure M where
  funMap {k} f xs := by
    classical exact if hf : ⟨k, f⟩ ∈ F then
      Structure.funMap (L := symbSublang F R) ⟨f, hf⟩ xs else c
  RelMap {k} r xs := by
    classical exact if hr : ⟨k, r⟩ ∈ R then
      Structure.RelMap (L := symbSublang F R) ⟨r, hr⟩ xs else False

private theorem isExpansionOn_constParamExpansion {M : Type w} [(symbSublang F R).Structure M]
    (c : M) :
    @LHom.IsExpansionOn (symbSublang F R) L (symbSublangIncl F R) M _
      (constParamExpansion F R c) :=
  @LHom.IsExpansionOn.mk (symbSublang F R) L (symbSublangIncl F R) M _
    (constParamExpansion F R c)
    (fun f xs ↦ by
      classical
      simp only [symbSublangIncl_onFunction]
      change (if hf : ⟨_, f.1⟩ ∈ F then Structure.funMap (L := symbSublang F R) ⟨f.1, hf⟩ xs
        else c) = _
      rw [dite_eq_left f.2])
    (fun r xs ↦ propext (by
      classical
      simp only [symbSublangIncl_onRelation]
      change (if hr : ⟨_, r.1⟩ ∈ R then Structure.RelMap (L := symbSublang F R) ⟨r.1, hr⟩ xs
        else False) ↔ _
      rw [dite_eq_left r.2]))

private noncomputable def transTerm {α : Type*} {k : ℕ} :
    L.Term (α ⊕ Fin k) → (symbSublang F R).Term (Option α ⊕ Fin k)
  | .var (.inl a) => .var (.inl (some a))
  | .var (.inr i) => .var (.inr i)
  | .func (l := l) f ts => by
      classical exact if hf : ⟨l, f⟩ ∈ F then
        Term.func (⟨f, hf⟩ : (symbSublang F R).Functions l) fun i ↦ transTerm (ts i)
      else Term.var (.inl none)

private theorem realize_transTerm {α : Type*} {k : ℕ} {M : Type w} [(symbSublang F R).Structure M]
    (c : M) (v : α → M) (xs : Fin k → M) (t : L.Term (α ⊕ Fin k)) :
    (transTerm F R t).realize (Sum.elim (fun o ↦ o.elim c v) xs) =
      @Term.realize L M (constParamExpansion F R c) _ (Sum.elim v xs) t := by
  induction t with
  | var x => cases x <;> rfl
  | func f ts ih =>
    dsimp only [transTerm]; classical
    split_ifs with hf
    · change Structure.funMap (L := symbSublang F R) ⟨f, hf⟩ _ =
        (if hf' : ⟨_, f⟩ ∈ F then Structure.funMap (L := symbSublang F R) ⟨f, hf'⟩ _ else c)
      rw [dite_eq_left hf]; exact congrArg _ (funext ih)
    · change c = (if hf' : ⟨_, f⟩ ∈ F then _ else c); rw [dite_eq_right hf]

private noncomputable def transFormula {α : Type*} :
    ∀ {k : ℕ}, L.BoundedFormula α k → (symbSublang F R).BoundedFormula (Option α) k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (transTerm F R t₁) (transTerm F R t₂)
  | _, .rel (l := l) r ts => by
      classical exact if hr : ⟨l, r⟩ ∈ R then
        BoundedFormula.rel (⟨r, hr⟩ : (symbSublang F R).Relations l) fun i ↦ transTerm F R (ts i)
      else .falsum
  | _, .imp φ ψ => (transFormula φ).imp (transFormula ψ)
  | _, .all φ => (transFormula φ).all

private theorem realize_transFormula {α : Type*} {M : Type w} [(symbSublang F R).Structure M]
    (c : M) : ∀ {k : ℕ} (φ : L.BoundedFormula α k) (v : α → M) (xs : Fin k → M),
      (transFormula F R φ).Realize (fun o ↦ o.elim c v) xs ↔
        @BoundedFormula.Realize L M (constParamExpansion F R c) α k φ v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    change (transTerm F R t₁).realize _ = (transTerm F R t₂).realize _ ↔ _ = _
    simp_rw [realize_transTerm]
  | _, .rel r ts, v, xs => by
    dsimp only [transFormula]; classical
    split_ifs with hr
    · change Structure.RelMap (L := symbSublang F R) ⟨r, hr⟩ _ ↔
        (if hr' : ⟨_, r⟩ ∈ R then Structure.RelMap (L := symbSublang F R) ⟨r, hr'⟩ _ else False)
      rw [dite_eq_left hr]; simp_rw [realize_transTerm]
    · change False ↔ (if hr' : ⟨_, r⟩ ∈ R then _ else False); rw [dite_eq_right hr]
  | _, .imp _ _, _, _ => by
    simp only [transFormula, BoundedFormula.realize_imp, realize_transFormula]
  | _, .all _, _, _ => by
    simp only [transFormula, BoundedFormula.realize_all, realize_transFormula]

private noncomputable def liftElementaryOfSublang {M : Type w₁} {N : Type w₂}
    [(symbSublang F R).Structure M] [(symbSublang F R).Structure N]
    (j₀ : M ↪ₑ[symbSublang F R] N) (m₀ : M) :
    @ElementaryEmbedding L M N (constParamExpansion F R m₀) (constParamExpansion F R (j₀ m₀)) :=
  let _ := constParamExpansion F R m₀
  let _ := constParamExpansion F R (j₀ m₀)
  { toFun := j₀
    map_formula' := fun {k} φ xs ↦ by
      rw [Formula.Realize, Formula.Realize, ← realize_transFormula F R (j₀ m₀) φ (j₀ ∘ xs) default,
        ← realize_transFormula F R m₀ φ xs default]
      let gM : Option (Fin k) → M := fun o ↦ o.elim m₀ xs
      have hcomp : (fun o : Option (Fin k) ↦ o.elim (j₀ m₀) (⇑j₀ ∘ xs)) = ⇑j₀ ∘ gM := by
        ext (⟨⟩ | i) <;> rfl
      rw [hcomp]
      let e : Option (Fin k) ≃ Fin (k + 1) := (finSuccEquiv k).symm
      have hmap := j₀.map_formula (Formula.relabel e (transFormula F R φ)) (gM ∘ e.symm)
      simp only [Formula.realize_relabel] at hmap
      have h1 : (⇑j₀ ∘ gM ∘ ⇑e.symm) ∘ ⇑e = ⇑j₀ ∘ gM := by ext o; simp
      have h2 : (gM ∘ ⇑e.symm) ∘ ⇑e = gM := by ext o; simp
      rwa [h1, h2] at hmap }

private def restrictFinFormula {α : Type*} :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k),
      (φ.toOmega : L.BoundedFormulaω α k).functionsIn ⊆ F →
      (φ.toOmega : L.BoundedFormulaω α k).relationsIn ⊆ R →
      (symbSublang F R).BoundedFormula α k
  | _, .falsum, _, _ => .falsum
  | _, .equal t₁ t₂, hF, _ =>
      .equal (t₁.restrictSymbols (Set.union_subset_iff.1 (by simpa using hF)).1)
        (t₂.restrictSymbols (Set.union_subset_iff.1 (by simpa using hF)).2)
  | _, .rel r ts, hF, hR =>
      .rel ⟨r, Set.singleton_subset_iff.1 (by simpa using hR)⟩ fun i ↦
        (ts i).restrictSymbols (Set.iUnion_subset_iff.1 (by simpa using hF) i)
  | _, .imp φ ψ, hF, hR =>
      (restrictFinFormula φ (Set.union_subset_iff.1 (by simpa using hF)).1
        (Set.union_subset_iff.1 (by simpa using hR)).1).imp
      (restrictFinFormula ψ (Set.union_subset_iff.1 (by simpa using hF)).2
        (Set.union_subset_iff.1 (by simpa using hR)).2)
  | _, .all φ, hF, hR => (restrictFinFormula φ (by simpa using hF) (by simpa using hR)).all

private theorem onBoundedFormula_restrictFinFormula {α : Type*} :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k)
      (hF : (φ.toOmega : L.BoundedFormulaω α k).functionsIn ⊆ F)
      (hR : (φ.toOmega : L.BoundedFormulaω α k).relationsIn ⊆ R),
      (symbSublangIncl F R).onBoundedFormula (restrictFinFormula F R φ hF hR) = φ
  | _, .falsum, _, _ => rfl
  | _, .equal _ _, _, _ => by simp [restrictFinFormula]; rfl
  | _, .rel r ts, hF, hR => by
    simp only [restrictFinFormula, LHom.onBoundedFormula, Relations.boundedFormula,
      symbSublangIncl_onRelation]
    exact congrArg (BoundedFormula.rel r) (funext fun i ↦ Term.onTerm_restrictSymbols _ _)
  | _, .imp _ _, _, _ => by simp [restrictFinFormula, onBoundedFormula_restrictFinFormula]
  | _, .all _, _, _ => by simp [restrictFinFormula, onBoundedFormula_restrictFinFormula]

end SublanguageExpansion

/-! #### `L_{ω₁,ω}` elementary preservation core -/

private def infQFToQFOver {m : ℕ} : L.BoundedFormulaω Empty m → L.BoundedFormulaω Empty m
  | .falsum | .all _ => (BoundedFormula.falsum : L.BoundedFormula Empty m).toInf
  | .equal t₁ t₂ => (BoundedFormula.equal t₁ t₂ : L.BoundedFormula Empty m).toInf
  | .rel R ts => (BoundedFormula.rel R ts : L.BoundedFormula Empty m).toInf
  | .imp φ ψ => .iSup fun k : ℕ ↦ if k = 0 then (infQFToQFOver φ).not else infQFToQFOver ψ
  | .iSup φs => .iSup fun i ↦ infQFToQFOver (φs i)
  | .iInf φs => .iInf fun i ↦ infQFToQFOver (φs i)

private theorem isQFOverFinitaryAlt_zero_infQFToQFOver {m : ℕ} (φ : L.BoundedFormulaω Empty m) :
    IsQFOverFinitaryAlt 0 (infQFToQFOver φ) := by
  induction φ with
  | falsum | equal _ _ | rel _ _ | all _ => exact .of_exists trivial
  | imp _ _ ih₁ ih₂ => exact .iSup fun k ↦ by by_cases hk : k = 0 <;> simp [hk, ih₁.not, ih₂]
  | iSup _ ih => exact .iSup ih
  | iInf _ ih => exact .iInf ih

private theorem realize_infQFToQFOver {m : ℕ} {M : Type w} [L.Structure M] :
    ∀ {φ : L.BoundedFormulaω Empty m}, IsInfQF φ → ∀ xs : Fin m → M,
      (infQFToQFOver φ).Realize Empty.elim xs ↔ φ.Realize Empty.elim xs
  | .falsum, _, _ | .equal _ _, _, _ | .rel _ _, _, _ => by simp [infQFToQFOver]
  | .all _, hφ, _ => hφ.elim
  | .imp φ₁ φ₂, hφ, xs => by
    simp only [infQFToQFOver, BoundedFormulaInf.realize_iSup, BoundedFormulaInf.realize_imp]
    refine ⟨fun ⟨k, hk⟩ h₁ ↦ ?_, fun himp ↦ ?_⟩
    · split_ifs at hk
      · exact False.elim ((BoundedFormulaInf.realize_not.1 hk)
          ((realize_infQFToQFOver hφ.1 xs).2 h₁))
      · exact (realize_infQFToQFOver hφ.2 xs).1 hk
    · by_cases h₁ : φ₁.Realize Empty.elim xs
      · exact ⟨1, by simp [(realize_infQFToQFOver hφ.2 xs).2 (himp h₁)]⟩
      · exact ⟨0, by simp [realize_infQFToQFOver hφ.1 xs, h₁]⟩
  | .iSup _, hφ, xs => exists_congr fun i ↦ realize_infQFToQFOver (hφ i) xs
  | .iInf _, hφ, xs => forall_congr' fun i ↦ realize_infQFToQFOver (hφ i) xs

private def nonemptySent (L₀ : Language.{u, v}) : L₀.Sentence :=
  (BoundedFormula.equal (.var (.inr (0 : Fin 1))) (.var (.inr (0 : Fin 1)))).ex

private theorem realize_nonemptySent_iff {L₀ : Language.{u, v}} (M : Type w) [L₀.Structure M] :
    M ⊨ nonemptySent L₀ ↔ Nonempty M := by
  simp only [nonemptySent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
  exact ⟨fun ⟨a, _⟩ ↦ ⟨a⟩, fun ⟨a⟩ ↦ ⟨a, rfl⟩⟩

private theorem isFinitaryExists_nonemptySent {L₀ : Language.{u, v}} (k : ℕ) :
    IsFinitaryExists (k + 1) (nonemptySent L₀) := (finitaryAltSigned_ex_succ false k _).2 trivial

private theorem realize_iff_weakForcingInf_of_preserved_nonempty {L₀ : Language.{u, v}}
    {T₀ : L₀.Theory} {ψ₀ : L₀.Sentenceω}
    (hpres : ∀ (M N : Type (max u v)) [L₀.Structure M] [L₀.Structure N] [Nonempty M] [Nonempty N],
      M ⊨ T₀ → N ⊨ T₀ → (M ↪ₑ[L₀] N) → (SentenceInf.Realize ψ₀ M ↔ SentenceInf.Realize ψ₀ N))
    {M : Type (max u v)} [L₀.Structure M] [Nonempty M] (hMT : M ⊨ T₀) :
    SentenceInf.Realize ψ₀ M ↔ WeakForcingInf M ψ₀ Empty.elim default := by
  let ψf := ForcingFormula.ofBoundedFormulaInf ψ₀
  obtain ⟨G, _, j, hG⟩ := exists_generic_elementaryExtension M (FragmentInf.ofFormula ψf)
  have _ : Nonempty G := ⟨j (Classical.arbitrary M)⟩
  have hGT : G ⊨ T₀ :=
    (Theory.model_iff T₀).2 fun σ hσ ↦ (j.map_sentence σ).1 ((Theory.model_iff T₀).1 hMT σ hσ)
  rw [weakForcingInf_iff_weakForcing_ofBoundedFormulaInf,
    weakForcing_iff_realize_of_generic j hG (FragmentInf.mem_ofFormula ψf) default,
    ForcingFormula.realize_ofBoundedFormulaInf,
    Subsingleton.elim (⇑j ∘ (default : Fin 0 → M)) default,
    ← FormulaInf.realize_def, ← SentenceInf.realize_def]
  exact hpres M G hMT hGT j

private theorem preservationctble_core {m : ℕ} {T : L.Theory} (hT : T.Countable)
    (ψ : L.BoundedFormulaω Empty m)
    (hpres : ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N],
      M ⊨ T → N ⊨ T → ∀ (j : M ↪ₑ[L] N) (xs : Fin m → M),
        ψ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim (j ∘ xs))
    (P : ∀ (L₀ : Language.{u, v}), L₀.Sentence → Prop)
    (hP_bot : ∀ L₀, P L₀ ⊥) (hP_ne : ∀ L₀, P L₀ (nonemptySent L₀))
    (hP_rel0 : ∀ L₀ (r : L₀.Relations 0), P L₀ (BoundedFormula.rel r finZeroElim))
    (hP_force : ∀ (F₀ R₀) (ψ₀ : (symbSublang F₀ R₀).Sentenceω),
      (symbSublangIncl F₀ R₀).onBoundedFormulaInf ψ₀ = bdToConstSentInf ψ →
      ∀ (i : (forceNF ψ₀).I) (j : (forceNF ψ₀).J i),
        P (symbSublang F₀ R₀) ((forceNF ψ₀).θ i j) ∨
        P (symbSublang F₀ R₀) ((forceNF ψ₀).θ i j).not) :
    ∃ (F₀ : Set (Σ k, L[[Fin m]].Functions k)) (R₀ : Set (Σ k, L[[Fin m]].Relations k))
      (φ : L.BoundedFormulaω Empty m),
      let atomForm : {σ : (symbSublang F₀ R₀).Sentence // P (symbSublang F₀ R₀) σ} →
          L.BoundedFormula Empty m :=
        fun d ↦ constSentToBd ((symbSublangIncl F₀ R₀).onSentence d.1)
      BuiltFrom (Set.range fun d ↦ (atomForm d).toInf)
        (Set.range fun d ↦ (∼(atomForm d)).toInf) φ ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T → ∀ xs : Fin m → M,
        ψ.Realize Empty.elim xs ↔ φ.Realize Empty.elim xs := by
  classical
  let Lc := L[[Fin m]]; let ιc : L →ᴸ Lc := L.lhomWithConstants (Fin m)
  let Tc : Lc.Theory := ιc.onTheory T; let ψc : Lc.Sentenceω := bdToConstSentInf ψ
  have hTc_count : Tc.Countable := hT.image _
  let F₀ : Set (Σ k, Lc.Functions k) :=
    ψc.functionsIn ∪ ⋃ σ ∈ Tc, (σ.toOmega : Lc.Sentenceω).functionsIn
  let R₀ : Set (Σ k, Lc.Relations k) :=
    ψc.relationsIn ∪ ⋃ σ ∈ Tc, (σ.toOmega : Lc.Sentenceω).relationsIn
  have _ : Countable F₀ := (ψc.functionsIn_countable.union
    (hTc_count.biUnion fun σ _ ↦ (σ.toOmega : Lc.Sentenceω).functionsIn_countable)).to_subtype
  have _ : Countable R₀ := (ψc.relationsIn_countable.union
    (hTc_count.biUnion fun σ _ ↦ (σ.toOmega : Lc.Sentenceω).relationsIn_countable)).to_subtype
  let L₀ := symbSublang F₀ R₀; let incl := symbSublangIncl F₀ R₀
  let ψ₀ : L₀.Sentenceω := ψc.restrictSymbols Set.subset_union_left Set.subset_union_left
  have hψ₀ : incl.onBoundedFormulaInf ψ₀ = ψc :=
    BoundedFormulaInf.onBoundedFormulaInf_restrictSymbols ψc _ _
  have hFT : ∀ σ ∈ Tc, (σ.toOmega : Lc.Sentenceω).functionsIn ⊆ F₀ := fun σ hσ ↦
    (Set.subset_biUnion_of_mem (u := fun τ : Lc.Sentence ↦
      (τ.toOmega : Lc.Sentenceω).functionsIn) hσ).trans Set.subset_union_right
  have hRT : ∀ σ ∈ Tc, (σ.toOmega : Lc.Sentenceω).relationsIn ⊆ R₀ := fun σ hσ ↦
    (Set.subset_biUnion_of_mem (u := fun τ : Lc.Sentence ↦
      (τ.toOmega : Lc.Sentenceω).relationsIn) hσ).trans Set.subset_union_right
  let T₀ : L₀.Theory := Set.range fun σ : Tc ↦
    restrictFinFormula F₀ R₀ σ.1 (hFT σ.1 σ.2) (hRT σ.1 σ.2)
  have hT₀_eq : incl.onTheory T₀ = Tc := by
    ext σ; simp only [LHom.onTheory, Set.mem_image, T₀, Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨_, ⟨τ, hτ, rfl⟩, h⟩ ↦ h ▸ by rwa [LHom.onSentence, LHom.onFormula,
        onBoundedFormula_restrictFinFormula],
      fun hσ ↦ ⟨_, ⟨σ, hσ, rfl⟩, onBoundedFormula_restrictFinFormula F₀ R₀ σ _ _⟩⟩
  have hpres_c : ∀ (M N : Type (max u v)) [Lc.Structure M] [Lc.Structure N]
      [Nonempty M] [Nonempty N], M ⊨ Tc → N ⊨ Tc → (M ↪ₑ[Lc] N) →
      (SentenceInf.Realize ψc M ↔ SentenceInf.Realize ψc N) := by
    intro M N _ _ _ _ hMTc hNTc jc
    let _ : L.Structure M := ιc.reduct M; let _ : L.Structure N := ιc.reduct N
    have _ : ιc.IsExpansionOn M := ιc.isExpansionOn_reduct M
    have _ : ιc.IsExpansionOn N := ιc.isExpansionOn_reduct N
    let jL : M ↪ₑ[L] N :=
      { toFun := jc
        map_formula' := fun {k} χ xs ↦ by
          simpa only [LHom.onFormula, Formula.Realize, LHom.realize_onBoundedFormula] using
            jc.map_formula (ιc.onFormula χ) xs }
    have hcon : (fun i : Fin m ↦ (L.con i : N)) = ⇑jL ∘ fun i : Fin m ↦ (L.con i : M) := by
      ext i; have h := jc.toEmbedding.map_fun (L := Lc) (L.con i) default
      rw [Subsingleton.elim (⇑jc.toEmbedding ∘ (default : Fin 0 → M)) default] at h; exact h.symm
    rw [realize_bdToConstSentInf, realize_bdToConstSentInf, hcon]
    exact hpres M N ((LHom.onTheory_model ιc T).1 hMTc) ((LHom.onTheory_model ιc T).1 hNTc) jL _
  have hpres₀ : ∀ (M N : Type (max u v)) [L₀.Structure M] [L₀.Structure N]
      [Nonempty M] [Nonempty N], M ⊨ T₀ → N ⊨ T₀ → (M ↪ₑ[L₀] N) →
      (SentenceInf.Realize ψ₀ M ↔ SentenceInf.Realize ψ₀ N) := by
    intro M N _ _ _ _ hMT₀ hNT₀ j₀
    let m₀ : M := Classical.arbitrary M
    let SM := constParamExpansion F₀ R₀ m₀; let SN := constParamExpansion F₀ R₀ (j₀ m₀)
    have hexpM := isExpansionOn_constParamExpansion F₀ R₀ m₀
    have hexpN := isExpansionOn_constParamExpansion F₀ R₀ (j₀ m₀)
    have hψM : SentenceInf.Realize ψ₀ M ↔ @SentenceInf.Realize Lc ℕ ψc M SM := by
      rw [← hψ₀]; exact (@LHom.realize_sentenceInf_onBoundedFormulaInf L₀ Lc ℕ incl M _ SM hexpM
        ψ₀).symm
    have hψN : SentenceInf.Realize ψ₀ N ↔ @SentenceInf.Realize Lc ℕ ψc N SN := by
      rw [← hψ₀]; exact (@LHom.realize_sentenceInf_onBoundedFormulaInf L₀ Lc ℕ incl N _ SN hexpN
        ψ₀).symm
    exact hψM.trans ((@hpres_c M N SM SN _ _
      (hT₀_eq ▸ (@LHom.onTheory_model L₀ Lc M _ SM incl hexpM T₀).2 hMT₀)
      (hT₀_eq ▸ (@LHom.onTheory_model L₀ Lc N _ SN incl hexpN T₀).2 hNT₀)
      (liftElementaryOfSublang F₀ R₀ j₀ m₀)).trans hψN.symm)
  let D := {σ : L₀.Sentence // P L₀ σ}
  have _ : Nonempty D := ⟨⟨⊥, hP_bot L₀⟩⟩
  have _ : Countable L₀.Symbols := inferInstance
  have _ : Countable L₀.Sentence := Function.Injective.countable (f := fun σ : L₀.Sentence ↦
    (⟨0, σ⟩ : Σ k, L₀.BoundedFormula Empty k)) fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  have _ : Countable D := inferInstance
  let atomSent : D → L₀.Sentence := Subtype.val
  have h_agree : ∀ (M N : Type (max u v)) [L₀.Structure M] [L₀.Structure N],
      M ⊨ T₀ → N ⊨ T₀ → (∀ d : D, M ⊨ atomSent d ↔ N ⊨ atomSent d) →
      (SentenceInf.Realize ψ₀ M ↔ SentenceInf.Realize ψ₀ N) := by
    intro M N _ _ hMT₀ hNT₀ hd
    have hne_iff : Nonempty M ↔ Nonempty N := by
      rw [← realize_nonemptySent_iff (L₀ := L₀) M, ← realize_nonemptySent_iff (L₀ := L₀) N]
      exact hd ⟨nonemptySent L₀, hP_ne L₀⟩
    rcases isEmpty_or_nonempty M with _ | _
    · have _ : IsEmpty N := not_nonempty_iff.1 fun h ↦ not_nonempty_iff.2 ‹IsEmpty M› (hne_iff.2 h)
      let eIso : M ≃[L₀] N :=
        { toEquiv := Equiv.equivOfIsEmpty M N
          map_fun' := fun {k} f xs ↦ by
            cases k with
            | zero => exact isEmptyElim (Structure.funMap (L := L₀) f finZeroElim : M)
            | succ _ => exact isEmptyElim (xs 0)
          map_rel' := fun {k} r xs ↦ by
            cases k with
            | zero =>
              have hr := hd ⟨BoundedFormula.rel r finZeroElim, hP_rel0 L₀ r⟩
              change Structure.RelMap r _ ↔ Structure.RelMap r _ at hr
              convert hr.symm
            | succ _ => exact isEmptyElim (xs 0) }
      exact StrongHomClass.realize_sentenceInf eIso ψ₀
    · have _ : Nonempty N := hne_iff.1 inferInstance
      rw [realize_iff_weakForcingInf_of_preserved_nonempty hpres₀ hMT₀,
        realize_iff_weakForcingInf_of_preserved_nonempty hpres₀ hNT₀,
        weakForcingInf_iff_realize_forceNF, weakForcingInf_iff_realize_forceNF]
      refine exists_congr fun i ↦ forall_congr' fun j ↦ ?_
      rw [Subsingleton.elim (Empty.elim : Empty → M) default,
        Subsingleton.elim (Empty.elim : Empty → N) default]
      rcases hP_force F₀ R₀ ψ₀ hψ₀ i j with hpos | hneg
      · simpa only [atomSent, Sentence.Realize, Formula.Realize] using
          hd ⟨(forceNF ψ₀).θ i j, hpos⟩
      · simpa only [atomSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_not,
          not_iff_not] using hd ⟨((forceNF ψ₀).θ i j).not, hneg⟩
  let atomForm : D → L.BoundedFormula Empty m := fun d ↦ constSentToBd (incl.onSentence d.1)
  obtain ⟨φ, hbuilt, hφ_real⟩ := borel_decoder (L := L) (α := Empty) (k := m) atomForm
    (measurableSet_thModelSet T₀ atomSent ψ₀ h_agree)
  refine ⟨F₀, R₀, φ, hbuilt, fun M _ _ hMT xs ↦ ?_⟩
  let _ : (constantsOn (Fin m)).Structure M := constantsOn.structure xs
  let _ : L₀.Structure M := incl.reduct M
  have _ : incl.IsExpansionOn M := incl.isExpansionOn_reduct M
  have hMT₀ : M ⊨ T₀ :=
    (LHom.onTheory_model incl T₀).1 (hT₀_eq.symm ▸ (LHom.onTheory_model ιc T).2 hMT)
  have hψ_eq : ψ.Realize Empty.elim xs ↔ SentenceInf.Realize ψ₀ M := by
    rw [← LHom.realize_sentenceInf_onBoundedFormulaInf incl ψ₀, hψ₀, realize_bdToConstSentInf]; rfl
  let S : D → Bool := fun d ↦ decide (M ⊨ atomSent d)
  have hS : ∀ d : D, (atomForm d).Realize Empty.elim xs ↔ S d = true := fun d ↦ by
    rw [show (atomForm d).Realize Empty.elim xs ↔ M ⊨ atomSent d from
      (realize_constSentToBd xs (incl.onSentence d.1)).trans (LHom.realize_onSentence M incl d.1)]
    simp [S, atomSent]
  have hMth : M ⊨ thTheory T₀ atomSent S := model_thTheory_iff.2 ⟨hMT₀, fun d ↦ by simp [S]⟩
  have hTth_count : (BoundedFormula.toOmega '' thTheory T₀ atomSent S).Countable :=
    (Set.to_countable _).image _
  rw [hψ_eq, hφ_real M Empty.elim xs S hS, thModelSet_def, Set.mem_ofPred_eq]
  refine ⟨fun hψM ↦ ⟨Theory.Model.isSatisfiable M, fun N _ hNth ↦ ?_⟩, fun ⟨_, hall⟩ ↦ ?_⟩
  · obtain ⟨M', _, _, _, hTM'⟩ := Theoryω.Model.exists_countable_model.{u, v, w, max u v}
      (hTth_count.insert ψ₀)
      (Theoryω.model_insert_iff.2 ⟨hψM, Theoryω.model_image_toOmega_iff.2 hMth⟩)
    rw [Theoryω.model_insert_iff, Theoryω.model_image_toOmega_iff] at hTM'
    have hM'th := model_thTheory_iff.1 hTM'.2; have hNth' := model_thTheory_iff.1 hNth
    exact (h_agree M' N hM'th.1 hNth'.1 fun d ↦ (hM'th.2 d).trans (hNth'.2 d).symm).1 hTM'.1
  · by_contra hψM
    obtain ⟨N, _, _, _, hTN⟩ := Theoryω.Model.exists_countable_model.{u, v, w, max u v}
      (hTth_count.insert ψ₀.not)
      (Theoryω.model_insert_iff.2 ⟨SentenceInf.realize_not.2 hψM,
        Theoryω.model_image_toOmega_iff.2 hMth⟩)
    rw [Theoryω.model_insert_iff, Theoryω.model_image_toOmega_iff] at hTN
    exact SentenceInf.realize_not.1 hTN.1 (hall N hTN.2)

private theorem boundedFormulaω_entails_transfer {m : ℕ} {T : L.Theory} (hT : T.Countable)
    {ψ φ : L.BoundedFormulaω Empty m}
    (hent : ∀ (M : Type w₁) [L.Structure M] [Nonempty M], M ⊨ T → ∀ xs : Fin m → M,
      ψ.Realize Empty.elim xs → φ.Realize Empty.elim xs)
    (M : Type w₂) [L.Structure M] [Nonempty M] (hMT : M ⊨ T) (xs : Fin m → M)
    (hψM : ψ.Realize Empty.elim xs) : φ.Realize Empty.elim xs := by
  let Lc := L[[Fin m]]; let ιc : L →ᴸ Lc := L.lhomWithConstants (Fin m)
  let Tc : Lc.Theoryω := BoundedFormula.toOmega '' ιc.onTheory T
  let _ : (constantsOn (Fin m)).Structure M := constantsOn.structure xs
  by_contra hφM
  have hTM : (insert (bdToConstSentInf ψ) (insert (bdToConstSentInf φ).not Tc)).Model M :=
    Theoryω.model_insert_iff.2 ⟨(realize_bdToConstSentInf ψ).2 hψM,
      Theoryω.model_insert_iff.2 ⟨SentenceInf.realize_not.2 fun h ↦
        hφM ((realize_bdToConstSentInf φ).1 h),
        Theoryω.model_image_toOmega_iff.2 ((LHom.onTheory_model ιc T).2 hMT)⟩⟩
  obtain ⟨K, _, _, _, hTK⟩ := Theoryω.Model.exists_countable_model.{u, v, w₂, w₁}
    ((((hT.image _).image _).insert _).insert _) hTM
  rw [Theoryω.model_insert_iff, Theoryω.model_insert_iff, Theoryω.model_image_toOmega_iff] at hTK
  let _ : L.Structure K := ιc.reduct K; have _ : ιc.IsExpansionOn K := ιc.isExpansionOn_reduct K
  exact SentenceInf.realize_not.1 hTK.2.1 ((realize_bdToConstSentInf φ).2
    (hent K ((LHom.onTheory_model ιc T).1 hTK.2.2) _ ((realize_bdToConstSentInf ψ).1 hTK.1)))

private theorem boundedFormulaω_equiv_transfer {m : ℕ} {T : L.Theory} (hT : T.Countable)
    {ψ φ : L.BoundedFormulaω Empty m}
    (heq : ∀ (M : Type w₁) [L.Structure M] [Nonempty M], M ⊨ T → ∀ xs : Fin m → M,
      ψ.Realize Empty.elim xs ↔ φ.Realize Empty.elim xs)
    (M : Type w₂) [L.Structure M] [Nonempty M] (hMT : M ⊨ T) (xs : Fin m → M) :
    ψ.Realize Empty.elim xs ↔ φ.Realize Empty.elim xs :=
  ⟨boundedFormulaω_entails_transfer hT (fun K _ _ hK ys h ↦ (heq K hK ys).1 h) M hMT xs,
   boundedFormulaω_entails_transfer hT (fun K _ _ hK ys h ↦ (heq K hK ys).2 h) M hMT xs⟩

/-- **Preservation by elementary extensions in $\mathcal{L}_{\omega_1,\omega}$**: for any language
`L`, countable finitary theory `T`, and $\mathcal{L}_{\omega_1,\omega}$ formula `ψ`, `ψ` transfers
across elementary extensions of nonempty models of `T` if and only if `ψ` is equivalent in all
nonempty models of `T` (in every universe `w`) to an $\mathcal{L}_{\omega_1,\omega}$ formula
quantifier-free over finitary formulas. -/
theorem theorem_preservationctble {m : ℕ} {T : L.Theory} (hT : T.Countable)
    (ψ : L.BoundedFormulaω Empty m) :
    (∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N],
      M ⊨ T → N ⊨ T → ∀ (j : M ↪ₑ[L] N) (xs : Fin m → M),
        ψ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim (j ∘ xs)) ↔
    ∃ φ : L.BoundedFormulaω Empty m, IsQFOverFinitary φ ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T → ∀ xs : Fin m → M,
        ψ.Realize Empty.elim xs ↔ φ.Realize Empty.elim xs := by
  constructor
  · intro hpres
    obtain ⟨F₀, R₀, φ, hbuilt, heq⟩ :=
      preservationctble_core.{u, v, w} hT ψ hpres (fun _ _ ↦ True)
        (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ _ ↦ trivial)
        (fun _ _ _ _ _ _ ↦ Or.inl trivial)
    have hqf : IsQFOverFinitary φ := by
      clear heq
      induction hbuilt with
      | of_pos h => obtain ⟨d, rfl⟩ := h; exact .of_finitary _
      | of_neg h => obtain ⟨d, rfl⟩ := h; exact .of_finitary _
      | not _ ih => exact .not ih
      | iSup _ ih => exact .iSup ih
    exact ⟨φ, hqf, heq⟩
  · rintro ⟨φ, hqf, heq⟩ M N _ _ _ _ hMT hNT j xs
    have hj := hqf.realize_iff_of_elementary j Empty.elim xs
    rw [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim] at hj
    exact (boundedFormulaω_equiv_transfer hT heq M hMT xs).trans
      (hj.symm.trans (boundedFormulaω_equiv_transfer hT heq N hNT (j ∘ xs)).symm)

/-- **Alternation-preserving clause of elementary preservation in $\mathcal{L}_{\omega_1,\omega}$**:
if `ψ` transfers across elementary extensions of nonempty models of a countable finitary theory
`T` and `ψ` is $\forall_n$ or $\exists_n$, then `ψ` is equivalent in all nonempty models of `T`
(in every universe `w`) to an $\mathcal{L}_{\omega_1,\omega}$ formula quantifier-free over finitary
$\exists_n$ and $\forall_n$ formulas. -/
theorem theorem_preservationctble_alt {m n : ℕ} {T : L.Theory} (hT : T.Countable)
    {ψ : L.BoundedFormulaω Empty m} (hψ : IsInfForall n ψ ∨ IsInfExists n ψ)
    (hpres : ∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N],
      M ⊨ T → N ⊨ T → ∀ (j : M ↪ₑ[L] N) (xs : Fin m → M),
        ψ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim (j ∘ xs)) :
    ∃ φ : L.BoundedFormulaω Empty m, IsQFOverFinitaryAlt n φ ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T → ∀ xs : Fin m → M,
        ψ.Realize Empty.elim xs ↔ φ.Realize Empty.elim xs := by
  cases n with
  | zero =>
    have hqf : IsInfQF ψ := hψ.elim (altSigned_zero_iff_isQF true ψ).1
      (altSigned_zero_iff_isQF false ψ).1
    exact ⟨infQFToQFOver ψ, isQFOverFinitaryAlt_zero_infQFToQFOver ψ,
      fun M _ _ _ xs ↦ (realize_infQFToQFOver hqf xs).symm⟩
  | succ k =>
    obtain ⟨F₀, R₀, φ, hbuilt, heq⟩ :=
      preservationctble_core.{u, v, w} hT ψ hpres (fun _ σ ↦ IsFinitaryExists (k + 1) σ)
        (fun _ ↦ trivial) (fun _ ↦ isFinitaryExists_nonemptySent k) (fun _ _ ↦ trivial)
        (fun F₀ R₀ ψ₀ hψ₀ i j ↦ by
          rcases hψ with hA | hE
          · have hψ₀A : altSigned true (k + 1) ψ₀ := by
              rw [← altSigned_onBoundedFormulaInf (symbSublangIncl F₀ R₀), hψ₀,
                altSigned_bdToConstSentInf]; exact hA
            exact Or.inr (by simpa using forceNF_allAltSigned ψ₀ true (k + 1) hψ₀A i j)
          · have hψ₀E : altSigned false (k + 1) ψ₀ := by
              rw [← altSigned_onBoundedFormulaInf (symbSublangIncl F₀ R₀), hψ₀,
                altSigned_bdToConstSentInf]; exact hE
            exact Or.inl (forceNF_allAltSigned ψ₀ false (k + 1) hψ₀E i j))
    have halt : IsQFOverFinitaryAlt (k + 1) φ := by
      clear heq
      induction hbuilt with
      | of_pos h =>
        obtain ⟨d, rfl⟩ := h; refine .of_exists ?_
        change finitaryAltSigned false (k + 1)
          (constSentToBd ((symbSublangIncl F₀ R₀).onSentence _))
        rw [finitaryAltSigned_constSentToBd, LHom.onSentence, LHom.onFormula,
          finitaryAltSigned_onBoundedFormula]; exact d.2
      | of_neg h =>
        obtain ⟨d, rfl⟩ := h; refine .of_forall ?_
        change finitaryAltSigned true (k + 1)
          (constSentToBd ((symbSublangIncl F₀ R₀).onSentence _)).not
        rw [finitaryAltSigned_not, Bool.not_true, finitaryAltSigned_constSentToBd, LHom.onSentence,
          LHom.onFormula, finitaryAltSigned_onBoundedFormula]; exact d.2
      | not _ ih => exact .not ih
      | iSup _ ih => exact .iSup ih
    exact ⟨φ, halt, heq⟩

/-- **De Morgan negation push over finitary formulas**: every `L_{ω₁,ω}` formula quantifier-free
over finitary formulas is logically equivalent (in all structures, across all universes) to a
single formula that is simultaneously $\exists_1$ over finitary formulas and $\forall_1$ over
finitary formulas. -/
theorem exists_isExistsOverFinitary_and_isForallOverFinitary_of_isQFOverFinitary {m : ℕ}
    {φ : L.BoundedFormulaω Empty m} (hφ : IsQFOverFinitary φ) :
    ∃ γ : L.BoundedFormulaω Empty m,
      IsExistsOverFinitary γ ∧ IsForallOverFinitary γ ∧
      ∀ (M : Type w) [L.Structure M] (xs : Fin m → M),
        φ.Realize Empty.elim xs ↔ γ.Realize Empty.elim xs := by
  suffices H : ∀ {k : ℕ} {ψ : L.BoundedFormulaω Empty k}, IsQFOverFinitary ψ →
      ∃ (γPos γNeg : L.BoundedFormulaω Empty k),
        IsExistsOverFinitary γPos ∧ IsForallOverFinitary γPos ∧
        IsExistsOverFinitary γNeg ∧ IsForallOverFinitary γNeg ∧
        ∀ (M : Type w) [L.Structure M] (xs : Fin k → M),
          (ψ.Realize Empty.elim xs ↔ γPos.Realize Empty.elim xs) ∧
          (¬ ψ.Realize Empty.elim xs ↔ γNeg.Realize Empty.elim xs) by
    obtain ⟨γ, _, hE, hA, _, _, heq⟩ := H hφ
    exact ⟨γ, hE, hA, fun M _ xs ↦ (heq M xs).1⟩
  intro k ψ hψ
  induction hψ with
  | of_finitary θ =>
    exact ⟨θ.toInf, (∼θ).toInf, .of_finitary θ, .of_finitary θ, .of_finitary (∼θ),
      .of_finitary (∼θ), fun _ _ _ ↦ by simp⟩
  | not _ ih =>
    obtain ⟨γP, γN, hEP, hAP, hEN, hAN, heq⟩ := ih
    refine ⟨γN, γP, hEN, hAN, hEP, hAP, fun M _ xs ↦ ?_⟩
    have := heq M xs; simp only [BoundedFormulaInf.realize_not]; tauto
  | iSup _ ih =>
    choose γP γN hEP hAP hEN hAN heq using ih
    exact ⟨.iSup γP, .iInf γN, .iSup hEP, .iSup hAP, .iInf hEN, .iInf hAN, fun M _ xs ↦
      ⟨exists_congr fun i ↦ (heq i M xs).1, by
        simp only [BoundedFormulaInf.realize_iSup, BoundedFormulaInf.realize_iInf, not_exists]
        exact forall_congr' fun i ↦ (heq i M xs).2⟩⟩
  | iInf _ ih =>
    choose γP γN hEP hAP hEN hAN heq using ih
    exact ⟨.iInf γP, .iSup γN, .iInf hEP, .iInf hAP, .iSup hEN, .iSup hAN, fun M _ xs ↦
      ⟨forall_congr' fun i ↦ (heq i M xs).1, by
        simp only [BoundedFormulaInf.realize_iInf, BoundedFormulaInf.realize_iSup, not_forall]
        exact exists_congr fun i ↦ (heq i M xs).2⟩⟩

/-- **Consequence of Malitz preservation**: an $\mathcal{L}_{\omega_1,\omega}$ formula `ψ`
transfers across elementary extensions of nonempty structures if and only if it is equivalent
(across all nonempty structures in every universe `w`) to both a formula $\forall_1$ over finitary
formulas and a formula $\exists_1$ over finitary formulas. -/
theorem theorem_malitz_preservation_consequence {m : ℕ} (ψ : L.BoundedFormulaω Empty m) :
    (∀ (M N : Type (max u v)) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
      (j : M ↪ₑ[L] N) (xs : Fin m → M),
        ψ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim (j ∘ xs)) ↔
    ∃ (α β : L.BoundedFormulaω Empty m),
      IsForallOverFinitary α ∧ IsExistsOverFinitary β ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M] (xs : Fin m → M),
        (ψ.Realize Empty.elim xs ↔ α.Realize Empty.elim xs) ∧
        (ψ.Realize Empty.elim xs ↔ β.Realize Empty.elim xs) := by
  constructor
  · intro hpres
    obtain ⟨φ, hqf, heq⟩ :=
      (theorem_preservationctble.{u, v, w} (T := (∅ : L.Theory)) Set.countable_empty ψ).1
        (fun M N _ _ _ _ _ _ j xs ↦ hpres M N j xs)
    obtain ⟨γ, hE, hA, hγ⟩ :=
      exists_isExistsOverFinitary_and_isForallOverFinitary_of_isQFOverFinitary.{u, v, w} hqf
    exact ⟨γ, γ, hA, hE, fun M _ _ xs ↦
      have h := (heq M ((Theory.model_iff ∅).2 fun _ h ↦ h.elim) xs).trans (hγ M xs); ⟨h, h⟩⟩
  · rintro ⟨α, β, hA, hE, heq⟩ M N _ _ _ _ j xs
    have hMT : M ⊨ (∅ : L.Theory) := (Theory.model_iff ∅).2 fun _ h ↦ h.elim
    have hNT : N ⊨ (∅ : L.Theory) := (Theory.model_iff ∅).2 fun _ h ↦ h.elim
    have hαM := boundedFormulaω_equiv_transfer (T := ∅) Set.countable_empty
      (fun K _ _ _ ys ↦ (heq K ys).1) M hMT xs
    have hαN := boundedFormulaω_equiv_transfer (T := ∅) Set.countable_empty
      (fun K _ _ _ ys ↦ (heq K ys).1) N hNT (j ∘ xs)
    have hβM := boundedFormulaω_equiv_transfer (T := ∅) Set.countable_empty
      (fun K _ _ _ ys ↦ (heq K ys).2) M hMT xs
    have hβN := boundedFormulaω_equiv_transfer (T := ∅) Set.countable_empty
      (fun K _ _ _ ys ↦ (heq K ys).2) N hNT (j ∘ xs)
    refine ⟨fun hM ↦ ?_, fun hN ↦ ?_⟩
    · have h := hE.realize_of_elementary j Empty.elim xs (hβM.1 hM)
      rw [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim] at h; exact hβN.2 h
    · exact hαM.2 (hA.realize_of_elementary j Empty.elim xs
        (by rw [Subsingleton.elim (⇑j ∘ Empty.elim) Empty.elim]; exact hαN.1 hN))

end MalitzAndCountablePreservation

end Papers.arxiv_2209_05615
