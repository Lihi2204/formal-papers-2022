module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fausto Barbero and Fan Yang, "Characterizing counterfactuals and dependencies over causal and
generalized causal teams", arXiv:2201.08750v1 (2022-01-21), https://arxiv.org/abs/2201.08750.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2201_08750.DeductionCOVC
public import Papers.arxiv_2201_08750.DeductionCOD
public import Papers.arxiv_2201_08750.ExpressivityExt

/-!
# Axiomatizing `COd` over Causal Teams

Formalizes the `COd` part of Section 5.4
(`\subsection{Axiomatizing \COv and \COd over causal teams}`) of
`BarberoYang.tex` (`arXiv:2201.08750v1`):

- `ProvableCODC`: natural deduction system `Γ ⊢^c φ` for `COd` over causal teams extending
  `ProvableCODG` (, inheriting `xs.Nodup` and `2 ≤ xs.length` in `recur` from
  `co-system-df`) with the rule `funE` (`\textsf{FunE}`).
- `unfDSet` and `ProvableCODCUnf`: alternative natural deduction system extending `ProvableCODG`
  with the uniformity axiom schema `unfD` (`\textsf{Unf}_{\textsf{D}}` := `Ξ^{{st₁, st₂}}` for
  `st₁, st₂ ∈ SEM` with `st₁.eqns ≁ st₂.eqns`).
- Uniformity characterization by `\textsf{Unf}_{\textsf{D}}` (`modelsGCT_unfD_iff_isUniform`,
  `modelsGCT_unfDSet_iff_isUniform`) and inter-derivability with `\textsf{Unf}_{\vvee}` in
  `ProvableCOVG` (`provableCOVG_unfCOV_of_unfDSet`, `provableCOVG_unfD_of_unfCOV`).
- Soundness (`ProvableCODC.soundCT`, `ProvableCODCUnf.soundCT`), structural properties (`mono`,
  `subst`, `cut`, `compact`), Lemma  (`funE_lm_cod`), completeness over causal
  teams (`ProvableCODC.completenessCT`, `ProvableCODCUnf.completenessCT`), and equivalence
  `ProvableCODC.iff_provableCODCUnf`.

## Main declarations

- `Papers.arxiv_2201_08750.unfDSet`, `Papers.arxiv_2201_08750.ProvableCODC`,
  `Papers.arxiv_2201_08750.ProvableCODCUnf`
- `Papers.arxiv_2201_08750.modelsGCT_unfD_iff_isUniform`,
  `Papers.arxiv_2201_08750.modelsGCT_unfDSet_iff_isUniform`
- `Papers.arxiv_2201_08750.provableCOVG_unfCOV_of_unfDSet`,
  `Papers.arxiv_2201_08750.provableCOVG_unfD_of_unfCOV`
- `Papers.arxiv_2201_08750.funE_lm_cod`
- `Papers.arxiv_2201_08750.ProvableCODC.completenessCT`,
  `Papers.arxiv_2201_08750.ProvableCODCUnf.completenessCT`,
  `Papers.arxiv_2201_08750.ProvableCODC.iff_provableCODCUnf`

## Source correspondence

- `BarberoYang.tex` (`arXiv:2201.08750v1`), Section 5.4
  (, L4330–4397): `FunE` (`COd`), Lemma  (`COd`), Completeness
  (`COd`), `\textsf{Unf}_{\textsf{D}}`, Lemma L4386, and equivalence of `\textsf{FunE}`,
  `\textsf{Unf}_{\vvee}`, and `\textsf{Unf}_{\textsf{D}}`.

## Formalization Notes

- Inherits the explicit `xs.Nodup` and `2 ≤ xs.length` side conditions in `recur` from
  Definition  (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2201_08750

universe u v

section DeductionCODC
variable {sig : CausalSignature.{u, v}}

/-! ### Axiom Schema `Unf_D` and Deduction Systems `ProvableCODC` and `ProvableCODCUnf` -/

/-- Set of all instances `Ξ^{{st₁, st₂}}` (`st₁, st₂ ∈ SEM`, `st₁.eqns ≁ st₂.eqns`) of the axiom
schema `\textsf{Unf}_{\textsf{D}}`. -/
def unfDSet (sig : CausalSignature.{u, v}) : Set (FormulaCOD sig) :=
  {φ | ∃ st₁ st₂ : RecCausalState sig, ¬ st₁.eqns.Similar st₂.eqns ∧ φ = xiExtFormula {st₁, st₂}}

lemma unfDSet_def (sig : CausalSignature.{u, v}) :
    unfDSet sig =
      {φ | ∃ st₁ st₂ : RecCausalState sig,
        ¬ st₁.eqns.Similar st₂.eqns ∧ φ = xiExtFormula {st₁, st₂}} := rfl

@[simp] theorem mem_unfDSet_iff {φ : FormulaCOD sig} :
    φ ∈ unfDSet sig ↔
      ∃ st₁ st₂ : RecCausalState sig, ¬ st₁.eqns.Similar st₂.eqns ∧ φ = xiExtFormula {st₁, st₂} :=
  .rfl

/-- Natural deduction system `Γ ⊢^c φ` for `COd` over causal teams, extending
`ProvableCODG` with the rule `funE` (`\textsf{FunE}`). -/
inductive ProvableCODC : Set (FormulaCOD sig) → FormulaCOD sig → Prop where
  | ax {Γ φ} (h : φ ∈ Γ) : ProvableCODC Γ φ
  | valDef (Γ : Set (FormulaCOD sig)) (w : sig.Dom) : ProvableCODC Γ
      (FormulaCOD.bigOr sig ((Finset.univ : Finset (sig.Ran w)).toList.map fun x ↦ .eq w x))
  | valUnq {Γ w} {x x' : sig.Ran w} (hne : x ≠ x') :
      ProvableCODC Γ (.eq w x) → ProvableCODC Γ (.neg (.eq w x'))
  | andI {Γ φ ψ} : ProvableCODC Γ φ → ProvableCODC Γ ψ → ProvableCODC Γ (.and φ ψ)
  | andEL {Γ φ ψ} : ProvableCODC Γ (.and φ ψ) → ProvableCODC Γ φ
  | andER {Γ φ ψ} : ProvableCODC Γ (.and φ ψ) → ProvableCODC Γ ψ
  | orIL {Γ φ ψ} : ProvableCODC Γ φ → ProvableCODC Γ (.or φ ψ)
  | orIR {Γ φ ψ} : ProvableCODC Γ ψ → ProvableCODC Γ (.or φ ψ)
  | orE {Γ φ ψ} {α : FormulaCO sig} : ProvableCODC Γ (.or φ ψ) →
      ProvableCODC (insert φ Γ) α.toCOD → ProvableCODC (insert ψ Γ) α.toCOD → ProvableCODC Γ α.toCOD
  | negI {Γ} {α : FormulaCO sig} :
      ProvableCODC (insert α.toCOD Γ) (FormulaCO.bot sig).toCOD → ProvableCODC Γ (.neg α)
  | negE {Γ} {α : FormulaCO sig} {φ} :
      ProvableCODC Γ α.toCOD → ProvableCODC Γ (.neg α) → ProvableCODC Γ φ
  | raa {Γ} {α : FormulaCO sig} :
      ProvableCODC (insert (.neg α) Γ) (FormulaCO.bot sig).toCOD → ProvableCODC Γ α.toCOD
  | cfEff {Γ ant w} {y : sig.Ran w} (hmem : ⟨w, y⟩ ∈ ant) : ProvableCODC Γ (.cf ant (.eq w y))
  | cfI {Γ ant} {θ : FormulaCOD sig} (hcf : θ.IsCfFree) :
      ProvableCODC Γ (FormulaCO.eqSeq sig ant).toCOD → ProvableCODC Γ θ → ProvableCODC Γ (.cf ant θ)
  | exFalsoCf {Γ ant} (φ) (hinc : ¬ IsConsistentAnt ant) : ProvableCODC Γ (.cf ant φ)
  | cfBotE {Γ ant φ} (hcons : IsConsistentAnt ant) :
      ProvableCODC Γ (.cf ant (FormulaCO.bot sig).toCOD) → ProvableCODC Γ φ
  | cfRplA {Γ ant₁ ant₂ φ} : ProvableCODC Γ (.cf ant₁ φ) →
      ProvableCODC {(FormulaCO.eqSeq sig ant₁).toCOD} (FormulaCO.eqSeq sig ant₂).toCOD →
      ProvableCODC {(FormulaCO.eqSeq sig ant₂).toCOD} (FormulaCO.eqSeq sig ant₁).toCOD →
      ProvableCODC Γ (.cf ant₂ φ)
  | cfRplC {Γ a φ ψ} : ProvableCODC Γ (.cf a φ) → ProvableCODC {φ} ψ → ProvableCODC Γ (.cf a ψ)
  | cfAndI {Γ ant φ ψ} :
      ProvableCODC Γ (.cf ant φ) → ProvableCODC Γ (.cf ant ψ) → ProvableCODC Γ (.cf ant (.and φ ψ))
  | negCfE {Γ ant α} : ProvableCODC Γ (.neg (.cf ant α)) → ProvableCODC Γ (.cf ant (.neg α))
  | cfExtr {Γ} {ant₁ : List (Σ w : sig.Dom, sig.Ran w)} {ant₂ φ} (hcons : IsConsistentAnt ant₁) :
      ProvableCODC Γ (.cf ant₁ (.cf ant₂ φ)) → ProvableCODC Γ (.cf (antDiff ant₁ ant₂ ++ ant₂) φ)
  | cfExp {Γ ant₁ ant₂ φ} (hdisj : Disjoint (antVars ant₁) (antVars ant₂)) :
      ProvableCODC Γ (.cf (ant₁ ++ ant₂) φ) → ProvableCODC Γ (.cf ant₁ (.cf ant₂ φ))
  | recur {Γ} (xs : List sig.Dom) (hnd : xs.Nodup) (hlen : 2 ≤ xs.length) :
      (∀ (i : ℕ) (hi : i + 1 < xs.length), ProvableCODC Γ (affects sig xs[i] xs[i + 1]).toCOD) →
      ProvableCODC Γ (.neg (affects sig (xs[xs.length - 1]'(by omega)) (xs[0]'(by omega))))
  | orCom {Γ φ ψ} : ProvableCODC Γ (.or φ ψ) → ProvableCODC Γ (.or ψ φ)
  | orAss {Γ φ ψ χ} : ProvableCODC Γ (.or (.or φ ψ) χ) → ProvableCODC Γ (.or φ (.or ψ χ))
  | orRpl {Γ φ ψ χ} :
      ProvableCODC Γ (.or φ ψ) → ProvableCODC (insert φ Γ) χ → ProvableCODC Γ (.or χ ψ)
  | cfOrDst {Γ a φ ψ} : ProvableCODC Γ (.cf a (.or φ ψ)) → ProvableCODC Γ (.or (.cf a φ) (.cf a ψ))
  | cfOrDstInv {Γ a φ ψ} :
      ProvableCODC Γ (.or (.cf a φ) (.cf a ψ)) → ProvableCODC Γ (.cf a (.or φ ψ))
  | conI {Γ w} {x : sig.Ran w} : ProvableCODC Γ (.eq w x) → ProvableCODC Γ (FormulaCOD.conAtom w)
  | depE {Γ xs y} : ProvableCODC Γ (.dep xs y) →
      (∀ x ∈ xs, ProvableCODC Γ (FormulaCOD.conAtom x)) → ProvableCODC Γ (FormulaCOD.conAtom y)
  | conE {Γ ψ} (C : CODCtx sig) (w : sig.Dom) : ProvableCODC Γ (C.plug (FormulaCOD.conAtom w)) →
      (∀ x : sig.Ran w, ProvableCODC (insert (C.plug (.eq w x)) Γ) ψ) → ProvableCODC Γ ψ
  | depI {Γ xs y} :
      ProvableCODC (Γ ∪ (FormulaCOD.conAtom '' {x | x ∈ xs})) (FormulaCOD.conAtom y) →
      ProvableCODC Γ (.dep xs y)
  | funE {Γ ψ} :
      (∀ F : CausalEqns sig, ProvableCODC (insert (phiEqns F).toCOD Γ) ψ) → ProvableCODC Γ ψ

/-- Alternative natural deduction system for `COd` over causal teams, extending
`ProvableCODG` with the axiom schema `unfD` (`\textsf{Unf}_{\textsf{D}}`). -/
inductive ProvableCODCUnf : Set (FormulaCOD sig) → FormulaCOD sig → Prop where
  | ax {Γ φ} (h : φ ∈ Γ) : ProvableCODCUnf Γ φ
  | valDef (Γ : Set (FormulaCOD sig)) (w : sig.Dom) : ProvableCODCUnf Γ
      (FormulaCOD.bigOr sig ((Finset.univ : Finset (sig.Ran w)).toList.map fun x ↦ .eq w x))
  | valUnq {Γ w} {x x' : sig.Ran w} (hne : x ≠ x') :
      ProvableCODCUnf Γ (.eq w x) → ProvableCODCUnf Γ (.neg (.eq w x'))
  | andI {Γ φ ψ} : ProvableCODCUnf Γ φ → ProvableCODCUnf Γ ψ → ProvableCODCUnf Γ (.and φ ψ)
  | andEL {Γ φ ψ} : ProvableCODCUnf Γ (.and φ ψ) → ProvableCODCUnf Γ φ
  | andER {Γ φ ψ} : ProvableCODCUnf Γ (.and φ ψ) → ProvableCODCUnf Γ ψ
  | orIL {Γ φ ψ} : ProvableCODCUnf Γ φ → ProvableCODCUnf Γ (.or φ ψ)
  | orIR {Γ φ ψ} : ProvableCODCUnf Γ ψ → ProvableCODCUnf Γ (.or φ ψ)
  | orE {Γ φ ψ} {α : FormulaCO sig} : ProvableCODCUnf Γ (.or φ ψ) →
      ProvableCODCUnf (insert φ Γ) α.toCOD → ProvableCODCUnf (insert ψ Γ) α.toCOD →
      ProvableCODCUnf Γ α.toCOD
  | negI {Γ} {α : FormulaCO sig} :
      ProvableCODCUnf (insert α.toCOD Γ) (FormulaCO.bot sig).toCOD → ProvableCODCUnf Γ (.neg α)
  | negE {Γ} {α : FormulaCO sig} {φ} :
      ProvableCODCUnf Γ α.toCOD → ProvableCODCUnf Γ (.neg α) → ProvableCODCUnf Γ φ
  | raa {Γ} {α : FormulaCO sig} :
      ProvableCODCUnf (insert (.neg α) Γ) (FormulaCO.bot sig).toCOD → ProvableCODCUnf Γ α.toCOD
  | cfEff {Γ ant w} {y : sig.Ran w} (hmem : ⟨w, y⟩ ∈ ant) : ProvableCODCUnf Γ (.cf ant (.eq w y))
  | cfI {Γ ant} {θ : FormulaCOD sig} (hcf : θ.IsCfFree) :
      ProvableCODCUnf Γ (FormulaCO.eqSeq sig ant).toCOD → ProvableCODCUnf Γ θ →
      ProvableCODCUnf Γ (.cf ant θ)
  | exFalsoCf {Γ ant} (φ) (hinc : ¬ IsConsistentAnt ant) : ProvableCODCUnf Γ (.cf ant φ)
  | cfBotE {Γ ant φ} (hcons : IsConsistentAnt ant) :
      ProvableCODCUnf Γ (.cf ant (FormulaCO.bot sig).toCOD) → ProvableCODCUnf Γ φ
  | cfRplA {Γ ant₁ ant₂ φ} : ProvableCODCUnf Γ (.cf ant₁ φ) →
      ProvableCODCUnf {(FormulaCO.eqSeq sig ant₁).toCOD} (FormulaCO.eqSeq sig ant₂).toCOD →
      ProvableCODCUnf {(FormulaCO.eqSeq sig ant₂).toCOD} (FormulaCO.eqSeq sig ant₁).toCOD →
      ProvableCODCUnf Γ (.cf ant₂ φ)
  | cfRplC {Γ a φ ψ} :
      ProvableCODCUnf Γ (.cf a φ) → ProvableCODCUnf {φ} ψ → ProvableCODCUnf Γ (.cf a ψ)
  | cfAndI {Γ ant φ ψ} : ProvableCODCUnf Γ (.cf ant φ) → ProvableCODCUnf Γ (.cf ant ψ) →
      ProvableCODCUnf Γ (.cf ant (.and φ ψ))
  | negCfE {Γ ant α} : ProvableCODCUnf Γ (.neg (.cf ant α)) → ProvableCODCUnf Γ (.cf ant (.neg α))
  | cfExtr {Γ} {ant₁ : List (Σ w : sig.Dom, sig.Ran w)} {ant₂ φ} (hcons : IsConsistentAnt ant₁) :
      ProvableCODCUnf Γ (.cf ant₁ (.cf ant₂ φ)) →
      ProvableCODCUnf Γ (.cf (antDiff ant₁ ant₂ ++ ant₂) φ)
  | cfExp {Γ ant₁ ant₂ φ} (hdisj : Disjoint (antVars ant₁) (antVars ant₂)) :
      ProvableCODCUnf Γ (.cf (ant₁ ++ ant₂) φ) → ProvableCODCUnf Γ (.cf ant₁ (.cf ant₂ φ))
  | recur {Γ} (xs : List sig.Dom) (hnd : xs.Nodup) (hlen : 2 ≤ xs.length) :
      (∀ (i : ℕ) (hi : i + 1 < xs.length), ProvableCODCUnf Γ (affects sig xs[i] xs[i + 1]).toCOD) →
      ProvableCODCUnf Γ (.neg (affects sig (xs[xs.length - 1]'(by omega)) (xs[0]'(by omega))))
  | orCom {Γ φ ψ} : ProvableCODCUnf Γ (.or φ ψ) → ProvableCODCUnf Γ (.or ψ φ)
  | orAss {Γ φ ψ χ} : ProvableCODCUnf Γ (.or (.or φ ψ) χ) → ProvableCODCUnf Γ (.or φ (.or ψ χ))
  | orRpl {Γ φ ψ χ} :
      ProvableCODCUnf Γ (.or φ ψ) → ProvableCODCUnf (insert φ Γ) χ → ProvableCODCUnf Γ (.or χ ψ)
  | cfOrDst {Γ a φ ψ} :
      ProvableCODCUnf Γ (.cf a (.or φ ψ)) → ProvableCODCUnf Γ (.or (.cf a φ) (.cf a ψ))
  | cfOrDstInv {Γ a φ ψ} :
      ProvableCODCUnf Γ (.or (.cf a φ) (.cf a ψ)) → ProvableCODCUnf Γ (.cf a (.or φ ψ))
  | conI {Γ w} {x : sig.Ran w} :
      ProvableCODCUnf Γ (.eq w x) → ProvableCODCUnf Γ (FormulaCOD.conAtom w)
  | depE {Γ xs y} : ProvableCODCUnf Γ (.dep xs y) →
      (∀ x ∈ xs, ProvableCODCUnf Γ (FormulaCOD.conAtom x)) →
      ProvableCODCUnf Γ (FormulaCOD.conAtom y)
  | conE {Γ ψ} (C : CODCtx sig) (w : sig.Dom) :
      ProvableCODCUnf Γ (C.plug (FormulaCOD.conAtom w)) →
      (∀ x : sig.Ran w, ProvableCODCUnf (insert (C.plug (.eq w x)) Γ) ψ) → ProvableCODCUnf Γ ψ
  | depI {Γ xs y} :
      ProvableCODCUnf (Γ ∪ (FormulaCOD.conAtom '' {x | x ∈ xs})) (FormulaCOD.conAtom y) →
      ProvableCODCUnf Γ (.dep xs y)
  | unfD (Γ : Set (FormulaCOD sig)) (st₁ st₂ : RecCausalState sig)
      (hnsim : ¬ st₁.eqns.Similar st₂.eqns) : ProvableCODCUnf Γ (xiExtFormula {st₁, st₂})

/-! ### Embeddings and Structural Properties -/

/-- Every `ProvableCODG` derivation embeds into `ProvableCODC` (`⊢^g` extends to `⊢^c`). -/
theorem ProvableCODC.of_provableCODG {Γ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (h : ProvableCODG Γ φ) : ProvableCODC Γ φ := by
  induction h with
  | ax hm => exact ax hm | valDef _ w => exact valDef _ w | cfEff hm => exact cfEff hm
  | exFalsoCf _ hi => exact exFalsoCf _ hi | recur xs hnd hl _ ih => exact recur xs hnd hl ih
  | orE _ _ _ i0 i1 i2 => exact orE i0 i1 i2 | negI _ ih => exact negI ih | raa _ ih => exact raa ih
  | orRpl _ _ i1 i2 => exact orRpl i1 i2 | depE _ _ i1 i2 => exact depE i1 i2
  | cfRplA _ _ _ ih i12 i21 => exact cfRplA ih i12 i21 | cfRplC _ _ ih ic => exact cfRplC ih ic
  | conE C w _ _ i1 i2 => exact conE C w i1 i2 | depI _ ih => exact depI ih
  | _ =>
    first
    | ( rename_i ih; first
        | exact valUnq ‹_› ih | exact andEL ih | exact andER ih | exact orIL ih | exact orIR ih
        | exact cfBotE ‹_› ih | exact negCfE ih | exact cfExtr ‹_› ih | exact cfExp ‹_› ih
        | exact orCom ih | exact orAss ih | exact cfOrDst ih | exact cfOrDstInv ih | exact conI ih )
    | ( rename_i i1 i2; first
        | exact andI i1 i2 | exact negE i1 i2 | exact cfI ‹_› i1 i2 | exact cfAndI i1 i2 )

/-- Every `ProvableCODG` derivation embeds into `ProvableCODCUnf`. -/
theorem ProvableCODCUnf.of_provableCODG {Γ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (h : ProvableCODG Γ φ) : ProvableCODCUnf Γ φ := by
  induction h with
  | ax hm => exact ax hm | valDef _ w => exact valDef _ w | cfEff hm => exact cfEff hm
  | exFalsoCf _ hi => exact exFalsoCf _ hi | recur xs hnd hl _ ih => exact recur xs hnd hl ih
  | orE _ _ _ i0 i1 i2 => exact orE i0 i1 i2 | negI _ ih => exact negI ih | raa _ ih => exact raa ih
  | orRpl _ _ i1 i2 => exact orRpl i1 i2 | depE _ _ i1 i2 => exact depE i1 i2
  | cfRplA _ _ _ ih i12 i21 => exact cfRplA ih i12 i21 | cfRplC _ _ ih ic => exact cfRplC ih ic
  | conE C w _ _ i1 i2 => exact conE C w i1 i2 | depI _ ih => exact depI ih
  | _ =>
    first
    | ( rename_i ih; first
        | exact valUnq ‹_› ih | exact andEL ih | exact andER ih | exact orIL ih | exact orIR ih
        | exact cfBotE ‹_› ih | exact negCfE ih | exact cfExtr ‹_› ih | exact cfExp ‹_› ih
        | exact orCom ih | exact orAss ih | exact cfOrDst ih | exact cfOrDstInv ih | exact conI ih )
    | ( rename_i i1 i2; first
        | exact andI i1 i2 | exact negE i1 i2 | exact cfI ‹_› i1 i2 | exact cfAndI i1 i2 )

private theorem ProvableCODC.codc_map {Γ Δ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (R : Set (FormulaCOD sig) → Set (FormulaCOD sig) → Prop)
    (hax : ∀ {A B ψ}, R A B → ψ ∈ A → ProvableCODC B ψ)
    (hins : ∀ {A B χ}, R A B → R (insert χ A) (insert χ B))
    (huni : ∀ {A B S}, R A B → R (A ∪ S) (B ∪ S)) (hR : R Γ Δ) (h : ProvableCODC Γ φ) :
    ProvableCODC Δ φ := by
  induction h generalizing Δ with
  | ax hm => exact hax hR hm | depI _ ih => exact depI (ih (huni hR))
  | funE _ ih => exact funE fun F ↦ ih F (hins hR)
  | orRpl _ _ i1 i2 => exact orRpl (i1 hR) (i2 (hins hR))
  | orE _ _ _ i0 i1 i2 => exact orE (i0 hR) (i1 (hins hR)) (i2 (hins hR))
  | negI _ ih => exact negI (ih (hins hR)) | raa _ ih => exact raa (ih (hins hR))
  | cfRplA _ h12 h21 ih => exact cfRplA (ih hR) h12 h21 | cfRplC _ hc ih => exact cfRplC (ih hR) hc
  | recur xs hnd hlen _ ih => exact recur xs hnd hlen fun i hi ↦ ih i hi hR
  | depE _ _ i1 i2 => exact depE (i1 hR) fun x hx ↦ i2 x hx hR
  | conE C w _ _ i1 i2 => exact conE C w (i1 hR) fun x ↦ i2 x (hins hR)
  | _ =>
    first
    | exact valDef _ _ | exact cfEff ‹_› | exact exFalsoCf _ ‹_›
    | ( rename_i ih; first
        | exact valUnq ‹_› (ih hR) | exact andEL (ih hR) | exact andER (ih hR) | exact orIL (ih hR)
        | exact orIR (ih hR) | exact cfBotE ‹_› (ih hR) | exact negCfE (ih hR) | exact orCom (ih hR)
        | exact cfExtr ‹_› (ih hR) | exact cfExp ‹_› (ih hR) | exact orAss (ih hR)
        | exact cfOrDst (ih hR) | exact cfOrDstInv (ih hR) | exact conI (ih hR) )
    | ( rename_i i1 i2; first
        | exact andI (i1 hR) (i2 hR) | exact negE (i1 hR) (i2 hR)
        | exact cfI ‹_› (i1 hR) (i2 hR) | exact cfAndI (i1 hR) (i2 hR) )

theorem ProvableCODC.mono {Γ Δ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (hsub : Γ ⊆ Δ) (h : ProvableCODC Γ φ) : ProvableCODC Δ φ :=
  codc_map (· ⊆ ·) (fun h hm ↦ ax (h hm)) (fun h ↦ Set.insert_subset_insert h)
    (fun h ↦ Set.union_subset_union_left _ h) hsub h

theorem ProvableCODC.subst {Γ Δ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (h : ProvableCODC Γ φ) (hsub : ∀ γ ∈ Γ, ProvableCODC Δ γ) : ProvableCODC Δ φ :=
  codc_map (fun A B ↦ ∀ γ ∈ A, ProvableCODC B γ) (fun h hm ↦ h _ hm) (fun h _ hm ↦ hm.elim
    (· ▸ ax (Or.inl rfl)) fun h' ↦ (h _ h').mono (Set.subset_insert _ _)) (fun h _ hm ↦ hm.elim
    (fun h' ↦ (h _ h').mono Set.subset_union_left) fun h' ↦ ax (Or.inr h')) hsub h

theorem ProvableCODC.cut {Γ : Set (FormulaCOD sig)} {φ ψ : FormulaCOD sig}
    (hφ : ProvableCODC Γ φ) (hψ : ProvableCODC (insert φ Γ) ψ) : ProvableCODC Γ ψ :=
  hψ.subst fun _ hm ↦ hm.elim (· ▸ hφ) ax

private theorem ProvableCODCUnf.codcunf_map {Γ Δ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (R : Set (FormulaCOD sig) → Set (FormulaCOD sig) → Prop)
    (hax : ∀ {A B ψ}, R A B → ψ ∈ A → ProvableCODCUnf B ψ)
    (hins : ∀ {A B χ}, R A B → R (insert χ A) (insert χ B))
    (huni : ∀ {A B S}, R A B → R (A ∪ S) (B ∪ S)) (hR : R Γ Δ) (h : ProvableCODCUnf Γ φ) :
    ProvableCODCUnf Δ φ := by
  induction h generalizing Δ with
  | ax hm => exact hax hR hm | depI _ ih => exact depI (ih (huni hR))
  | unfD _ st₁ st₂ hnsim => exact unfD Δ st₁ st₂ hnsim
  | orRpl _ _ i1 i2 => exact orRpl (i1 hR) (i2 (hins hR))
  | orE _ _ _ i0 i1 i2 => exact orE (i0 hR) (i1 (hins hR)) (i2 (hins hR))
  | negI _ ih => exact negI (ih (hins hR)) | raa _ ih => exact raa (ih (hins hR))
  | cfRplA _ h12 h21 ih => exact cfRplA (ih hR) h12 h21 | cfRplC _ hc ih => exact cfRplC (ih hR) hc
  | recur xs hnd hlen _ ih => exact recur xs hnd hlen fun i hi ↦ ih i hi hR
  | depE _ _ i1 i2 => exact depE (i1 hR) fun x hx ↦ i2 x hx hR
  | conE C w _ _ i1 i2 => exact conE C w (i1 hR) fun x ↦ i2 x (hins hR)
  | _ =>
    first
    | exact valDef _ _ | exact cfEff ‹_› | exact exFalsoCf _ ‹_›
    | ( rename_i ih; first
        | exact valUnq ‹_› (ih hR) | exact andEL (ih hR) | exact andER (ih hR) | exact orIL (ih hR)
        | exact orIR (ih hR) | exact cfBotE ‹_› (ih hR) | exact negCfE (ih hR) | exact orCom (ih hR)
        | exact cfExtr ‹_› (ih hR) | exact cfExp ‹_› (ih hR) | exact orAss (ih hR)
        | exact cfOrDst (ih hR) | exact cfOrDstInv (ih hR) | exact conI (ih hR) )
    | ( rename_i i1 i2; first
        | exact andI (i1 hR) (i2 hR) | exact negE (i1 hR) (i2 hR)
        | exact cfI ‹_› (i1 hR) (i2 hR) | exact cfAndI (i1 hR) (i2 hR) )

theorem ProvableCODCUnf.mono {Γ Δ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (hsub : Γ ⊆ Δ) (h : ProvableCODCUnf Γ φ) : ProvableCODCUnf Δ φ :=
  codcunf_map (· ⊆ ·) (fun h hm ↦ ax (h hm)) (fun h ↦ Set.insert_subset_insert h)
    (fun h ↦ Set.union_subset_union_left _ h) hsub h

theorem ProvableCODCUnf.subst {Γ Δ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (h : ProvableCODCUnf Γ φ) (hsub : ∀ γ ∈ Γ, ProvableCODCUnf Δ γ) : ProvableCODCUnf Δ φ :=
  codcunf_map (fun A B ↦ ∀ γ ∈ A, ProvableCODCUnf B γ) (fun h hm ↦ h _ hm) (fun h _ hm ↦ hm.elim
    (· ▸ ax (Or.inl rfl)) fun h' ↦ (h _ h').mono (Set.subset_insert _ _)) (fun h _ hm ↦ hm.elim
    (fun h' ↦ (h _ h').mono Set.subset_union_left) fun h' ↦ ax (Or.inr h')) hsub h

theorem ProvableCODCUnf.cut {Γ : Set (FormulaCOD sig)} {φ ψ : FormulaCOD sig}
    (hφ : ProvableCODCUnf Γ φ) (hψ : ProvableCODCUnf (insert φ Γ) ψ) : ProvableCODCUnf Γ ψ :=
  hψ.subst fun _ hm ↦ hm.elim (· ▸ hφ) ax

/-! ### Uniformity Characterization by `Unf_D` and Soundness over Causal Teams -/

/-- Lemma (, L4386): a generalized causal team `T` satisfies all instances
`Ξ^{{st₁, st₂}}` (`st₁.eqns ≁ st₂.eqns`) of `\textsf{Unf}_{\textsf{D}}` iff `T` is uniform. -/
theorem modelsGCT_unfD_iff_isUniform (T : GenCausalTeam sig) :
    (∀ st₁ st₂ : RecCausalState sig,
      ¬ st₁.eqns.Similar st₂.eqns → (xiExtFormula {st₁, st₂}).ModelsGCT T) ↔ T.IsUniform := by
  constructor
  · intro h st₁ h1 st₂ h2
    by_contra hnsim
    have hmod := h st₁ st₂ hnsim
    rw [modelsGCT_xiExtFormula (Set.insert_nonempty st₁ {st₂})] at hmod
    exact hmod ⟨{st₁, st₂}, GenCausalTeam.Equiv.refl _,
      Set.insert_subset h1 (Set.singleton_subset_iff.mpr h2)⟩
  · intro hunif st₁ st₂ hnsim
    rw [modelsGCT_xiExtFormula (Set.insert_nonempty st₁ {st₂})]
    intro hpre
    have hp := (GenCausalTeam.preceq_iff_forall_singleton _ T).mp hpre
    obtain ⟨rt₁, hrt₁, -, hs₁⟩ := GenCausalTeam.singleton_preceq_iff.mp (hp st₁ (Or.inl rfl))
    obtain ⟨rt₂, hrt₂, -, hs₂⟩ := GenCausalTeam.singleton_preceq_iff.mp (hp st₂ (Or.inr rfl))
    exact hnsim (hs₁.symm.trans ((hunif rt₁ hrt₁ rt₂ hrt₂).trans hs₂))

/-- Set-form of Lemma L4386: `T` models `unfDSet sig` iff `T` is uniform. -/
theorem modelsGCT_unfDSet_iff_isUniform (T : GenCausalTeam sig) :
    (∀ φ ∈ unfDSet sig, φ.ModelsGCT T) ↔ T.IsUniform := by
  rw [← modelsGCT_unfD_iff_isUniform]
  exact ⟨fun h st₁ st₂ hns ↦ h _ ⟨st₁, st₂, hns, rfl⟩,
    by rintro h _ ⟨st₁, st₂, hns, rfl⟩; exact h st₁ st₂ hns⟩

/-- Every instance of `\textsf{Unf}_{\textsf{D}}` is valid over causal teams. -/
theorem modelsCT_unfD {st₁ st₂ : RecCausalState sig} (hnsim : ¬ st₁.eqns.Similar st₂.eqns)
    (T : CausalTeam sig) : (xiExtFormula {st₁, st₂}).ModelsCT T := by
  rw [FormulaCOD.modelsCT_iff_modelsGCT_toGen]
  exact (modelsGCT_unfD_iff_isUniform T.toGen).mpr (GenCausalTeam.isUniform_toGen T) st₁ st₂ hnsim

/-- Every instance of `Unf_D` is derivable in `ProvableCODC` (`FunE`). -/
theorem ProvableCODC.unfD (Γ : Set (FormulaCOD sig)) (st₁ st₂ : RecCausalState sig)
    (hnsim : ¬ st₁.eqns.Similar st₂.eqns) : ProvableCODC Γ (xiExtFormula {st₁, st₂}) :=
  funE fun F ↦ (of_provableCODG <| (ProvableCODG.completenessGCT {(phiEqns F).toCOD} _).mp
    fun T hT ↦ (modelsGCT_unfD_iff_isUniform T).mpr
      (GenCausalTeam.isUniform_of_modelsGCT_phiEqns ((FormulaCO.modelsGCT_toCOD T _).mp (hT _ rfl)))
      st₁ st₂ hnsim).mono (Set.singleton_subset_iff.mpr (.inl rfl))

/-- Every `ProvableCODCUnf` derivation embeds into `ProvableCODC`. -/
theorem ProvableCODC.of_provableCODCUnf {Γ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (h : ProvableCODCUnf Γ φ) : ProvableCODC Γ φ := by
  induction h with
  | ax hm => exact ax hm | valDef _ w => exact valDef _ w | cfEff hm => exact cfEff hm
  | exFalsoCf _ hi => exact exFalsoCf _ hi | recur xs hnd hl _ ih => exact recur xs hnd hl ih
  | orE _ _ _ i0 i1 i2 => exact orE i0 i1 i2 | negI _ ih => exact negI ih | raa _ ih => exact raa ih
  | orRpl _ _ i1 i2 => exact orRpl i1 i2 | depE _ _ i1 i2 => exact depE i1 i2
  | cfRplA _ _ _ ih i12 i21 => exact cfRplA ih i12 i21 | cfRplC _ _ ih ic => exact cfRplC ih ic
  | conE C w _ _ i1 i2 => exact conE C w i1 i2 | depI _ ih => exact depI ih
  | unfD Δ st₁ st₂ hnsim => exact unfD Δ st₁ st₂ hnsim
  | _ =>
    first
    | ( rename_i ih; first
        | exact valUnq ‹_› ih | exact andEL ih | exact andER ih | exact orIL ih | exact orIR ih
        | exact cfBotE ‹_› ih | exact negCfE ih | exact cfExtr ‹_› ih | exact cfExp ‹_› ih
        | exact orCom ih | exact orAss ih | exact cfOrDst ih | exact cfOrDstInv ih | exact conI ih )
    | ( rename_i i1 i2; first
        | exact andI i1 i2 | exact negE i1 i2 | exact cfI ‹_› i1 i2 | exact cfAndI i1 i2 )

private lemma cod_lift0 {φ : FormulaCOD sig} (hp : ProvableCODG ∅ φ) (T : CausalTeam sig) :
    φ.ModelsCT T :=
  (FormulaCOD.modelsCT_iff_modelsGCT_toGen T φ).mpr (hp.soundGCT T.toGen (by simp))

private lemma cod_lift1 {ψ φ : FormulaCOD sig} (hp : ProvableCODG {ψ} φ) {T : CausalTeam sig}
    (hψ : ψ.ModelsCT T) : φ.ModelsCT T :=
  (FormulaCOD.modelsCT_iff_modelsGCT_toGen T φ).mpr
    (hp.soundGCT T.toGen (by simpa [FormulaCOD.modelsCT_iff_modelsGCT_toGen] using hψ))

private lemma cod_lift2 {ψ₁ ψ₂ φ : FormulaCOD sig} (hp : ProvableCODG {ψ₁, ψ₂} φ)
    {T : CausalTeam sig} (h1 : ψ₁.ModelsCT T) (h2 : ψ₂.ModelsCT T) : φ.ModelsCT T :=
  (FormulaCOD.modelsCT_iff_modelsGCT_toGen T φ).mpr (hp.soundGCT T.toGen fun _ hm ↦
    (Set.mem_insert_iff.mp hm).elim (· ▸ (FormulaCOD.modelsCT_iff_modelsGCT_toGen T ψ₁).mp h1)
      fun hm' ↦ (Set.mem_singleton_iff.mp hm') ▸
        (FormulaCOD.modelsCT_iff_modelsGCT_toGen T ψ₂).mp h2)

private lemma modelsCT_insert_cod {Γ : Set (FormulaCOD sig)} {S T : CausalTeam sig}
    {χ : FormulaCOD sig} (hsub : S.Subteam T) (hχ : χ.ModelsCT S)
    (hΓ : ∀ γ ∈ Γ, γ.ModelsCT T) : ∀ γ ∈ insert χ Γ, γ.ModelsCT S := fun _ hm ↦
  (Set.mem_insert_iff.mp hm).elim (· ▸ hχ) fun h ↦ FormulaCOD.modelsCT_mono hsub (hΓ _ h)

/-- Soundness of `ProvableCODC` over causal teams (`Γ ⊢^c φ → Γ ⊨^c φ`). -/
theorem ProvableCODC.soundCT {Γ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (h : ProvableCODC Γ φ) : FormulaCOD.SemEntailsCT Γ φ := by
  induction h with
  | ax hm => exact fun _ hΓ ↦ hΓ _ hm
  | valDef _ w => exact fun T _ ↦ cod_lift0 (.valDef ∅ w) T
  | valUnq hne _ ih => exact fun T hΓ ↦ cod_lift1 (.valUnq hne (.ax rfl)) (ih T hΓ)
  | andI _ _ i1 i2 => exact fun T hΓ ↦ ⟨i1 T hΓ, i2 T hΓ⟩
  | andEL _ ih => exact fun T hΓ ↦ (ih T hΓ).1 | andER _ ih => exact fun T hΓ ↦ (ih T hΓ).2
  | orIL _ ih => exact fun T hΓ ↦ cod_lift1 (.orIL (.ax rfl)) (ih T hΓ)
  | orIR _ ih => exact fun T hΓ ↦ cod_lift1 (.orIR (.ax rfl)) (ih T hΓ)
  | orE _ _ _ i0 i1 i2 =>
    intro T hΓ; obtain ⟨T₁, T₂, hs1, hs2, hU, hm1, hm2⟩ := i0 T hΓ
    have ha1 := (FormulaCO.modelsCT_iff_modelsGCT_toGen T₁ _).mp
      ((FormulaCO.modelsCT_toCOD T₁ _).mp (i1 T₁ (modelsCT_insert_cod hs1 hm1 hΓ)))
    have ha2 := (FormulaCO.modelsCT_iff_modelsGCT_toGen T₂ _).mp
      ((FormulaCO.modelsCT_toCOD T₂ _).mp (i2 T₂ (modelsCT_insert_cod hs2 hm2 hΓ)))
    exact (FormulaCO.modelsCT_toCOD T _).mpr ((FormulaCO.modelsCT_iff_modelsGCT_toGen T _).mpr
      (CausalTeam.toGen_union_of_subteams hs1 hs2 hU ▸ FormulaCO.modelsGCT_union ha1 ha2))
  | negI _ ih =>
    intro T hΓ; cases T with
    | empty => exact FormulaCOD.modelsCT_empty _
    | ofNonempty t hne F hrec hcomp =>
      intro s hs hα
      have hsub : (CausalTeam.singleton s F hrec (hcomp s hs)).Subteam
          (CausalTeam.ofNonempty t hne F hrec hcomp) := ⟨Set.singleton_subset_iff.mpr hs, rfl⟩
      have hbot := (FormulaCO.modelsCT_toCOD _ _).mp
        (ih _ (modelsCT_insert_cod hsub ((FormulaCO.modelsCT_toCOD _ _).mpr hα) hΓ))
      rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, CausalTeam.toGen_singleton,
        FormulaCO.modelsGCT_bot] at hbot
      exact Set.singleton_ne_empty _ hbot
  | negE _ _ i1 i2 =>
    exact fun T hΓ ↦ cod_lift2 (.negE (.ax (.inl rfl)) (.ax (.inr rfl))) (i1 T hΓ) (i2 T hΓ)
  | @raa _ α _ ih =>
    intro T hΓ; rw [FormulaCO.modelsCT_toCOD, FormulaCO.modelsCT_iff_singleton]
    cases T with
    | empty => simp
    | ofNonempty t hne F hrec hcomp =>
      intro s hs; by_contra hn
      have hsub : (CausalTeam.singleton s F hrec (hcomp s hs)).Subteam
          (CausalTeam.ofNonempty t hne F hrec hcomp) := ⟨Set.singleton_subset_iff.mpr hs, rfl⟩
      have hneg : (FormulaCOD.neg α).ModelsCT (CausalTeam.singleton s F hrec (hcomp s hs)) := by
        rw [← FormulaCO.toCOD_neg, FormulaCO.modelsCT_toCOD, FormulaCO.modelsCT_neg_singleton]
        exact hn
      have hbot := (FormulaCO.modelsCT_toCOD _ _).mp (ih _ (modelsCT_insert_cod hsub hneg hΓ))
      rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, CausalTeam.toGen_singleton,
        FormulaCO.modelsGCT_bot] at hbot
      exact Set.singleton_ne_empty _ hbot
  | cfEff hm => exact fun T _ ↦ cod_lift0 (.cfEff hm) T
  | cfI hcf _ _ i1 i2 =>
    exact fun T hΓ ↦ cod_lift2 (.cfI hcf (.ax (.inl rfl)) (.ax (.inr rfl))) (i1 T hΓ) (i2 T hΓ)
  | exFalsoCf φ hi => exact fun T _ ↦ cod_lift0 (.exFalsoCf φ hi) T
  | cfBotE hc _ ih => exact fun T hΓ ↦ cod_lift1 (.cfBotE hc (.ax rfl)) (ih T hΓ)
  | @cfRplA _ ant₁ ant₂ _ _ _ _ ih i12 i21 =>
    intro T hΓ
    have p12 : ProvableCODG {(FormulaCO.eqSeq sig ant₁).toCOD} (FormulaCO.eqSeq sig ant₂).toCOD :=
      Set.image_singleton ▸ ProvableCODG.of_provableCO ((ProvableCO.completenessCT _ _).mp
        fun S hS ↦ (FormulaCO.modelsCT_toCOD S _).mp
          (i12 S fun _ hm ↦ hm ▸ (FormulaCO.modelsCT_toCOD S _).mpr (hS _ rfl)))
    have p21 : ProvableCODG {(FormulaCO.eqSeq sig ant₂).toCOD} (FormulaCO.eqSeq sig ant₁).toCOD :=
      Set.image_singleton ▸ ProvableCODG.of_provableCO ((ProvableCO.completenessCT _ _).mp
        fun S hS ↦ (FormulaCO.modelsCT_toCOD S _).mp
          (i21 S fun _ hm ↦ hm ▸ (FormulaCO.modelsCT_toCOD S _).mpr (hS _ rfl)))
    exact cod_lift1 (.cfRplA (.ax rfl) p12 p21) (ih T hΓ)
  | cfRplC _ _ ih ic =>
    exact fun T hΓ hc ↦ ic _ fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ ih T hΓ hc
  | cfAndI _ _ i1 i2 =>
    exact fun T hΓ ↦ cod_lift2 (.cfAndI (.ax (.inl rfl)) (.ax (.inr rfl))) (i1 T hΓ) (i2 T hΓ)
  | negCfE _ ih => exact fun T hΓ ↦ cod_lift1 (.negCfE (.ax rfl)) (ih T hΓ)
  | cfExtr hc _ ih => exact fun T hΓ ↦ cod_lift1 (.cfExtr hc (.ax rfl)) (ih T hΓ)
  | cfExp hd _ ih => exact fun T hΓ ↦ cod_lift1 (.cfExp hd (.ax rfl)) (ih T hΓ)
  | recur xs hnd hl _ ih =>
    intro T hΓ; rw [FormulaCOD.modelsCT_iff_modelsGCT_toGen]
    let Δ : Set (FormulaCOD sig) :=
      {ψ | ∃ (i : ℕ) (hi : i + 1 < xs.length), ψ = (affects sig xs[i] xs[i + 1]).toCOD}
    exact (ProvableCODG.recur (Γ := Δ) xs hnd hl fun i hi ↦ .ax ⟨i, hi, rfl⟩).soundGCT T.toGen
      fun _ ⟨i, hi, hEq⟩ ↦ hEq ▸ (FormulaCOD.modelsCT_iff_modelsGCT_toGen T _).mp (ih i hi T hΓ)
  | orCom _ ih => exact fun T hΓ ↦ cod_lift1 (.orCom (.ax rfl)) (ih T hΓ)
  | orAss _ ih => exact fun T hΓ ↦ cod_lift1 (.orAss (.ax rfl)) (ih T hΓ)
  | orRpl _ _ i1 i2 =>
    intro T hΓ; obtain ⟨T₁, T₂, hs1, hs2, hU, hm1, hm2⟩ := i1 T hΓ
    exact ⟨T₁, T₂, hs1, hs2, hU, i2 T₁ (modelsCT_insert_cod hs1 hm1 hΓ), hm2⟩
  | cfOrDst _ ih => exact fun T hΓ ↦ cod_lift1 (.cfOrDst (.ax rfl)) (ih T hΓ)
  | cfOrDstInv _ ih => exact fun T hΓ ↦ cod_lift1 (.cfOrDstInv (.ax rfl)) (ih T hΓ)
  | conI _ ih => exact fun T hΓ ↦ cod_lift1 (.conI (.ax rfl)) (ih T hΓ)
  | @depE _ xs y _ _ i1 i2 =>
    intro T hΓ; rw [FormulaCOD.modelsCT_iff_modelsGCT_toGen]
    let Δ : Set (FormulaCOD sig) := insert (.dep xs y) {ψ | ∃ x ∈ xs, ψ = FormulaCOD.conAtom x}
    exact (ProvableCODG.depE (Γ := Δ) (.ax (Or.inl rfl))
      fun x hx ↦ .ax (Or.inr ⟨x, hx, rfl⟩)).soundGCT T.toGen fun _ hm ↦
        (Set.mem_insert_iff.mp hm).elim
          (· ▸ (FormulaCOD.modelsCT_iff_modelsGCT_toGen T _).mp (i1 T hΓ))
          fun ⟨x, hx, he⟩ ↦ he ▸ (FormulaCOD.modelsCT_iff_modelsGCT_toGen T _).mp (i2 x hx T hΓ)
  | conE C w _ _ i1 i2 =>
    intro T hΓ
    have hm := (FormulaCOD.modelsCT_iff_modelsGCT_toGen T _).mp (i1 T hΓ)
    rw [← CODTemplate.erase_toTemplate, instantiation_form] at hm
    obtain ⟨f, hf⟩ := hm
    rw [CODTemplate.instantiate_toTemplate, ← FormulaCOD.modelsCT_iff_modelsGCT_toGen] at hf
    exact i2 (f 0) T (modelsCT_insert_cod (.refl T) hf hΓ)
  | @depI _ xs y _ ih =>
    intro T hΓ; cases T with
    | empty => exact FormulaCOD.modelsCT_empty _
    | ofNonempty t hne F hrec hcomp =>
      intro s₁ hs₁ s₂ hs₂ hagree
      have hcpair : ∀ a ∈ ({s₁, s₂} : Set (Assignment sig)), F.Compatible a := fun a ha ↦
        ha.elim (· ▸ hcomp s₁ hs₁) fun ha' ↦ (Set.mem_singleton_iff.mp ha') ▸ hcomp s₂ hs₂
      let S := CausalTeam.ofNonempty {s₁, s₂} (Set.insert_nonempty s₁ {s₂}) F hrec hcpair
      have hsub : S.Subteam (CausalTeam.ofNonempty t hne F hrec hcomp) :=
        ⟨Set.insert_subset hs₁ (Set.singleton_subset_iff.mpr hs₂), rfl⟩
      have hy : (FormulaCOD.conAtom y).ModelsCT S := ih S fun γ hγ ↦ hγ.elim
        (fun hm ↦ FormulaCOD.modelsCT_mono hsub (hΓ γ hm)) fun ⟨x, hx, he⟩ ↦ he ▸ by
          rw [FormulaCOD.conAtom_def, FormulaCOD.modelsCT_dep]
          rintro a (rfl | rfl) b (rfl | rfl) _
          exacts [rfl, hagree x hx, (hagree x hx).symm, rfl]
      rw [FormulaCOD.conAtom_def, FormulaCOD.modelsCT_dep] at hy
      exact hy s₁ (Or.inl rfl) s₂ (Or.inr rfl) (by simp)
  | funE _ ih =>
    intro T hΓ; cases T with
    | empty => exact FormulaCOD.modelsCT_empty _
    | ofNonempty t hne F hrec hcomp =>
      have hphi : (phiEqns F).toCOD.ModelsCT (CausalTeam.ofNonempty t hne F hrec hcomp) := by
        rw [FormulaCO.modelsCT_toCOD, modelsCT_phiEqns]; exact CausalEqns.Similar.refl F
      exact ih F _ (modelsCT_insert_cod (.refl _) hphi hΓ)

/-- Soundness of `ProvableCODCUnf` over causal teams (`Γ ⊢ φ → Γ ⊨^c φ`). -/
theorem ProvableCODCUnf.soundCT {Γ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (h : ProvableCODCUnf Γ φ) : FormulaCOD.SemEntailsCT Γ φ :=
  (ProvableCODC.of_provableCODCUnf h).soundCT

/-! ### Lemma `FunE_lm`, Completeness over Causal Teams, and Equivalence with `Unf_D` -/

/-- Lemma  for `COd`:
`Γ, ⋎_{F ∈ FUN} Φ^F ⊨^g ψ ↔ (∀ F, Γ, Φ^F ⊨^g ψ) ↔ Γ ⊢^c ψ`. -/
theorem funE_lm_cod (Γ : Set (FormulaCOD sig)) (ψ : FormulaCOD sig) :
    (FormulaCOV.SemEntailsGCT (insert (unfCOV sig) (FormulaCOD.toCOV '' Γ)) ψ.toCOV ↔
      ∀ F : CausalEqns sig, FormulaCOD.SemEntailsGCT (insert (phiEqns F).toCOD Γ) ψ) ∧
    ((∀ F : CausalEqns sig, FormulaCOD.SemEntailsGCT (insert (phiEqns F).toCOD Γ) ψ) ↔
      ProvableCODC Γ ψ) := by
  have h1 : FormulaCOV.SemEntailsGCT (insert (unfCOV sig) (FormulaCOD.toCOV '' Γ)) ψ.toCOV ↔
      ∀ F : CausalEqns sig, FormulaCOD.SemEntailsGCT (insert (phiEqns F).toCOD Γ) ψ := by
    refine ⟨fun h F T hT ↦ (FormulaCOD.modelsGCT_toCOV T ψ).mp <| h T fun γ hγ ↦
      (Set.mem_insert_iff.mp hγ).elim
        (fun he ↦ he ▸ (isUniform_iff_modelsGCT_unfCOV T).mp
          (GenCausalTeam.isUniform_of_modelsGCT_phiEqns
            ((FormulaCO.modelsGCT_toCOD T _).mp (hT _ (.inl rfl)))))
        fun ⟨δ, hδ, he⟩ ↦ he ▸ (FormulaCOD.modelsGCT_toCOV T δ).mpr (hT δ (.inr hδ)),
      fun h T hT ↦ (FormulaCOD.modelsGCT_toCOV T ψ).mpr ?_⟩
    obtain ⟨F, hF⟩ := exists_phiEqns_of_modelsGCT_unfCOV (hT _ (.inl rfl))
    exact h F T fun γ hγ ↦ (Set.mem_insert_iff.mp hγ).elim
      (fun he ↦ he ▸ (FormulaCO.modelsGCT_toCOD T _).mpr hF)
      fun hm ↦ (FormulaCOD.modelsGCT_toCOV T γ).mp (hT γ.toCOV (.inr ⟨γ, hm, rfl⟩))
  refine ⟨h1, fun hall ↦ .funE fun F ↦ .of_provableCODG
    ((ProvableCODG.completenessGCT _ _).mp (hall F)), fun hp ↦ h1.mp
      ((FormulaCOD.semEntailsCT_iff_unfCOV Γ ψ).mp hp.soundCT)⟩

/-- Completeness of `ProvableCODC` over causal teams (, L4355):
`Γ ⊨^c ψ ↔ Γ ⊢^c ψ` for `COd`. -/
theorem ProvableCODC.completenessCT (Γ : Set (FormulaCOD sig)) (ψ : FormulaCOD sig) :
    FormulaCOD.SemEntailsCT Γ ψ ↔ ProvableCODC Γ ψ := by
  rw [FormulaCOD.semEntailsCT_iff_unfCOV, (funE_lm_cod Γ ψ).1, (funE_lm_cod Γ ψ).2]

/-- In `ProvableCOVG`, `Unf_⋎` is derivable from the axiom schema `Unf_D` (, L4396).
-/
theorem provableCOVG_unfCOV_of_unfDSet :
    ProvableCOVG (FormulaCOD.toCOV '' unfDSet sig) (unfCOV sig) :=
  (ProvableCOVG.completenessGCT _ _).mp fun T hT ↦ (isUniform_iff_modelsGCT_unfCOV T).mp <|
    (modelsGCT_unfDSet_iff_isUniform T).mp fun φ hφ ↦
      (FormulaCOD.modelsGCT_toCOV T φ).mp (hT φ.toCOV ⟨φ, hφ, rfl⟩)

/-- In `ProvableCOVG`, every instance of `Unf_D` is derivable from `Unf_⋎`
(, L4396). -/
theorem provableCOVG_unfD_of_unfCOV {φ : FormulaCOD sig} (hφ : φ ∈ unfDSet sig) :
    ProvableCOVG {unfCOV sig} φ.toCOV :=
  (ProvableCOVG.completenessGCT _ _).mp fun T hT ↦ (FormulaCOD.modelsGCT_toCOV T φ).mpr <|
    (modelsGCT_unfDSet_iff_isUniform T).mpr
      ((isUniform_iff_modelsGCT_unfCOV T).mpr (hT _ rfl)) φ hφ

/-- Completeness of the alternative axiom system `ProvableCODCUnf` (`Unf_D`) over causal teams
(, L4396). -/
theorem ProvableCODCUnf.completenessCT (Γ : Set (FormulaCOD sig)) (ψ : FormulaCOD sig) :
    FormulaCOD.SemEntailsCT Γ ψ ↔ ProvableCODCUnf Γ ψ := by
  refine ⟨fun hsem ↦ ?_, ProvableCODCUnf.soundCT⟩
  have hgct : FormulaCOD.SemEntailsGCT (Γ ∪ unfDSet sig) ψ := fun T hT ↦ by
    have hunf : (unfCOV sig).ModelsGCT T := (isUniform_iff_modelsGCT_unfCOV T).mp
      ((modelsGCT_unfDSet_iff_isUniform T).mp fun φ hφ ↦ hT φ (.inr hφ))
    exact (FormulaCOD.modelsGCT_toCOV T ψ).mp <|
      (FormulaCOD.semEntailsCT_iff_unfCOV Γ ψ).mp hsem T fun γ hγ ↦
        (Set.mem_insert_iff.mp hγ).elim (· ▸ hunf)
          fun ⟨δ, hδ, he⟩ ↦ he ▸ (FormulaCOD.modelsGCT_toCOV T δ).mpr (hT δ (.inl hδ))
  exact (ProvableCODCUnf.of_provableCODG ((ProvableCODG.completenessGCT _ _).mp hgct)).subst
    fun γ hγ ↦ hγ.elim ProvableCODCUnf.ax fun ⟨st₁, st₂, hns, he⟩ ↦ he ▸ .unfD Γ st₁ st₂ hns

/-- Equivalence of `ProvableCODC` (`FunE`) and `ProvableCODCUnf` (`Unf_D`)
(, L4396). -/
theorem ProvableCODC.iff_provableCODCUnf (Γ : Set (FormulaCOD sig)) (ψ : FormulaCOD sig) :
    ProvableCODC Γ ψ ↔ ProvableCODCUnf Γ ψ := by
  rw [← ProvableCODC.completenessCT, ← ProvableCODCUnf.completenessCT]

/-- `FunE` is admissible in `ProvableCODCUnf` (`Unf_D`). -/
theorem ProvableCODCUnf.funE {Γ : Set (FormulaCOD sig)} {ψ : FormulaCOD sig}
    (h : ∀ F : CausalEqns sig, ProvableCODCUnf (insert (phiEqns F).toCOD Γ) ψ) :
    ProvableCODCUnf Γ ψ :=
  (ProvableCODC.iff_provableCODCUnf Γ ψ).mp
    (.funE fun F ↦ (ProvableCODC.iff_provableCODCUnf _ _).mpr (h F))

/-- Compactness of `ProvableCODCUnf`: every derivation uses finitely many premises. -/
theorem ProvableCODCUnf.compact {Γ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (h : ProvableCODCUnf Γ φ) :
    ∃ s : Finset (FormulaCOD sig), (s : Set _) ⊆ Γ ∧ ProvableCODCUnf (s : Set _) φ := by
  have hg : ProvableCODG (Γ ∪ unfDSet sig) φ := (ProvableCODG.completenessGCT _ _).mp fun T hT ↦
    let hunf := (isUniform_iff_modelsGCT_unfCOV T).mp
      ((modelsGCT_unfDSet_iff_isUniform T).mp fun χ hχ ↦ hT χ (.inr hχ))
    (FormulaCOD.modelsGCT_toCOV T φ).mp <|
      (FormulaCOD.semEntailsCT_iff_unfCOV Γ φ).mp h.soundCT T fun γ hγ ↦
        (Set.mem_insert_iff.mp hγ).elim (· ▸ hunf)
          fun ⟨δ, hδ, he⟩ ↦ he ▸ (FormulaCOD.modelsGCT_toCOV T δ).mpr (hT δ (.inl hδ))
  obtain ⟨s, hs, hp⟩ := hg.compact
  classical
  exact ⟨s.filter (· ∈ Γ), fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2,
    (ProvableCODCUnf.of_provableCODG hp).subst fun γ hγ ↦ (hs hγ).elim
      (fun hΓ ↦ .ax (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hγ, hΓ⟩)))
      fun ⟨st₁, st₂, hns, he⟩ ↦ he ▸ .unfD _ st₁ st₂ hns⟩

/-- Compactness of `ProvableCODC`. -/
theorem ProvableCODC.compact {Γ : Set (FormulaCOD sig)} {φ : FormulaCOD sig}
    (h : ProvableCODC Γ φ) :
    ∃ s : Finset (FormulaCOD sig), (s : Set _) ⊆ Γ ∧ ProvableCODC (s : Set _) φ :=
  (((ProvableCODC.iff_provableCODCUnf Γ φ).mp h).compact).imp fun _ ⟨hs, hp⟩ ↦
    ⟨hs, (ProvableCODC.iff_provableCODCUnf _ _).mpr hp⟩

end DeductionCODC

end Papers.arxiv_2201_08750
