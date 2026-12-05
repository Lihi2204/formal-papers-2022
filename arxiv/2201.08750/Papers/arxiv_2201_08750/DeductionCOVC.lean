module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fausto Barbero and Fan Yang, "Characterizing counterfactuals and dependencies over causal and
generalized causal teams", arXiv:2201.08750v1 (2022-01-21), https://arxiv.org/abs/2201.08750.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2201_08750.DeductionCOV

/-!
# Axiomatizing `COv` over Causal Teams

Formalizes the `COv` part of Section 5.4
(`\subsection{Axiomatizing \COv and \COd over causal teams}`) of
`BarberoYang.tex` (`arXiv:2201.08750v1`):

- `ProvableCOVC`: natural deduction system `Γ ⊢^c φ` for `COv` over causal teams extending
  `ProvableCOVG` (, inheriting `xs.Nodup` and `2 ≤ xs.length` in `recur`
  from `co-system-df`) with the rule `funE` (`\textsf{FunE}`).
- `ProvableCOVCUnf`: alternative natural deduction system extending `ProvableCOVG` with the
  uniformity axiom `unfVvee` (`\textsf{Unf}_{\vvee}` := `⋎_{F ∈ FUN} Φ^F`).
- Syntactic inter-derivability `ProvableCOVC.iff_provableCOVCUnf` proved from `⋎I` and `⋎E`.
- Soundness (`ProvableCOVC.soundCT`, `ProvableCOVCUnf.soundCT`), structural properties (`mono`,
  `subst`, `cut`, `compact`), Lemma  (`funE_lm_cov`), and completeness over causal
  teams (`ProvableCOVC.completenessCT`, `ProvableCOVCUnf.completenessCT`).

## Main declarations

- `Papers.arxiv_2201_08750.ProvableCOVC`, `Papers.arxiv_2201_08750.ProvableCOVCUnf`
- `Papers.arxiv_2201_08750.ProvableCOVC.iff_provableCOVCUnf`
- `Papers.arxiv_2201_08750.ProvableCOVC.soundCT`,
  `Papers.arxiv_2201_08750.ProvableCOVCUnf.soundCT`
- `Papers.arxiv_2201_08750.funE_lm_cov`
- `Papers.arxiv_2201_08750.ProvableCOVC.completenessCT`,
  `Papers.arxiv_2201_08750.ProvableCOVCUnf.completenessCT`

## Source correspondence

- `BarberoYang.tex` (`arXiv:2201.08750v1`), Section 5.4
  (, L4330–4374): `FunE`, Lemma  (`COv`), Completeness (`COv`),
  and `\textsf{Unf}_{\vvee}`.

## Formalization Notes

- Inherits the explicit `xs.Nodup` and `2 ≤ xs.length` side conditions in `recur` from
  Definition  (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2201_08750

universe u v

section DeductionCOVC
variable {sig : CausalSignature.{u, v}}

/-! ### Natural Deduction Systems `ProvableCOVC` (`FunE`) and `ProvableCOVCUnf` (`Unf_⋎`) -/

/-- Natural deduction system `Γ ⊢^c φ` for `COv` over causal teams, extending
`ProvableCOVG` with the rule `funE` (`\textsf{FunE}`). -/
inductive ProvableCOVC : Set (FormulaCOV sig) → FormulaCOV sig → Prop where
  | ax {Γ} {φ : FormulaCOV sig} (h : φ ∈ Γ) : ProvableCOVC Γ φ
  | valDef (Γ : Set (FormulaCOV sig)) (w : sig.Dom) : ProvableCOVC Γ
      (FormulaCOV.bigOr sig ((Finset.univ : Finset (sig.Ran w)).toList.map fun x ↦ .eq w x))
  | valUnq {Γ w} {x x' : sig.Ran w} (hne : x ≠ x') :
      ProvableCOVC Γ (.eq w x) → ProvableCOVC Γ (.neg (.eq w x'))
  | andI {Γ φ ψ} : ProvableCOVC Γ φ → ProvableCOVC Γ ψ → ProvableCOVC Γ (.and φ ψ)
  | andEL {Γ φ ψ} : ProvableCOVC Γ (.and φ ψ) → ProvableCOVC Γ φ
  | andER {Γ φ ψ} : ProvableCOVC Γ (.and φ ψ) → ProvableCOVC Γ ψ
  | orIL {Γ φ ψ} : ProvableCOVC Γ φ → ProvableCOVC Γ (.or φ ψ)
  | orIR {Γ φ ψ} : ProvableCOVC Γ ψ → ProvableCOVC Γ (.or φ ψ)
  | orE {Γ φ ψ} {α : FormulaCO sig} : ProvableCOVC Γ (.or φ ψ) →
      ProvableCOVC (insert φ Γ) α.toCOV → ProvableCOVC (insert ψ Γ) α.toCOV →
      ProvableCOVC Γ α.toCOV
  | negI {Γ} {α : FormulaCO sig} :
      ProvableCOVC (insert α.toCOV Γ) (FormulaCO.bot sig).toCOV → ProvableCOVC Γ (.neg α)
  | negE {Γ} {α : FormulaCO sig} {φ : FormulaCOV sig} :
      ProvableCOVC Γ α.toCOV → ProvableCOVC Γ (.neg α) → ProvableCOVC Γ φ
  | raa {Γ} {α : FormulaCO sig} :
      ProvableCOVC (insert (.neg α) Γ) (FormulaCO.bot sig).toCOV → ProvableCOVC Γ α.toCOV
  | cfEff {Γ ant w} {y : sig.Ran w} (hmem : ⟨w, y⟩ ∈ ant) : ProvableCOVC Γ (.cf ant (.eq w y))
  | cfI {Γ ant} {θ : FormulaCOV sig} (hcf : θ.IsCfFree) :
      ProvableCOVC Γ (FormulaCO.eqSeq sig ant).toCOV → ProvableCOVC Γ θ → ProvableCOVC Γ (.cf ant θ)
  | exFalsoCf {Γ ant} (φ : FormulaCOV sig) (hinc : ¬ IsConsistentAnt ant) :
      ProvableCOVC Γ (.cf ant φ)
  | cfBotE {Γ ant} {φ : FormulaCOV sig} (hcons : IsConsistentAnt ant) :
      ProvableCOVC Γ (.cf ant (FormulaCO.bot sig).toCOV) → ProvableCOVC Γ φ
  | cfRplA {Γ ant₁ ant₂ φ} : ProvableCOVC Γ (.cf ant₁ φ) →
      ProvableCOVC {(FormulaCO.eqSeq sig ant₁).toCOV} (FormulaCO.eqSeq sig ant₂).toCOV →
      ProvableCOVC {(FormulaCO.eqSeq sig ant₂).toCOV} (FormulaCO.eqSeq sig ant₁).toCOV →
      ProvableCOVC Γ (.cf ant₂ φ)
  | cfRplC {Γ ant φ ψ} :
      ProvableCOVC Γ (.cf ant φ) → ProvableCOVC {φ} ψ → ProvableCOVC Γ (.cf ant ψ)
  | cfAndI {Γ ant φ ψ} :
      ProvableCOVC Γ (.cf ant φ) → ProvableCOVC Γ (.cf ant ψ) → ProvableCOVC Γ (.cf ant (.and φ ψ))
  | negCfE {Γ ant} {α : FormulaCO sig} :
      ProvableCOVC Γ (.neg (.cf ant α)) → ProvableCOVC Γ (.cf ant (.neg α))
  | cfExtr {Γ ant₁ ant₂ φ} (hcons : IsConsistentAnt ant₁) :
      ProvableCOVC Γ (.cf ant₁ (.cf ant₂ φ)) → ProvableCOVC Γ (.cf (antDiff ant₁ ant₂ ++ ant₂) φ)
  | cfExp {Γ ant₁ ant₂ φ} (hdisj : Disjoint (antVars ant₁) (antVars ant₂)) :
      ProvableCOVC Γ (.cf (ant₁ ++ ant₂) φ) → ProvableCOVC Γ (.cf ant₁ (.cf ant₂ φ))
  | recur {Γ} (xs : List sig.Dom) (hnd : xs.Nodup) (hlen : 2 ≤ xs.length) :
      (∀ (i : ℕ) (hi : i + 1 < xs.length), ProvableCOVC Γ (affects sig xs[i] xs[i + 1]).toCOV) →
      ProvableCOVC Γ (.neg (affects sig (xs[xs.length - 1]'(by omega)) (xs[0]'(by omega))))
  | orCom {Γ φ ψ} : ProvableCOVC Γ (.or φ ψ) → ProvableCOVC Γ (.or ψ φ)
  | orAss {Γ φ ψ χ} : ProvableCOVC Γ (.or (.or φ ψ) χ) → ProvableCOVC Γ (.or φ (.or ψ χ))
  | orRpl {Γ φ ψ χ} :
      ProvableCOVC Γ (.or φ ψ) → ProvableCOVC (insert φ Γ) χ → ProvableCOVC Γ (.or χ ψ)
  | cfOrDst {Γ ant φ ψ} :
      ProvableCOVC Γ (.cf ant (.or φ ψ)) → ProvableCOVC Γ (.or (.cf ant φ) (.cf ant ψ))
  | cfOrDstInv {Γ ant φ ψ} :
      ProvableCOVC Γ (.or (.cf ant φ) (.cf ant ψ)) → ProvableCOVC Γ (.cf ant (.or φ ψ))
  | vveeIL {Γ φ ψ} : ProvableCOVC Γ φ → ProvableCOVC Γ (.vvee φ ψ)
  | vveeIR {Γ φ ψ} : ProvableCOVC Γ ψ → ProvableCOVC Γ (.vvee φ ψ)
  | vveeE {Γ φ ψ χ} : ProvableCOVC Γ (.vvee φ ψ) →
      ProvableCOVC (insert φ Γ) χ → ProvableCOVC (insert ψ Γ) χ → ProvableCOVC Γ χ
  | orVveeDst {Γ φ ψ χ} :
      ProvableCOVC Γ (.or φ (.vvee ψ χ)) → ProvableCOVC Γ (.vvee (.or φ ψ) (.or φ χ))
  | cfVveeDst {Γ ant ψ χ} :
      ProvableCOVC Γ (.cf ant (.vvee ψ χ)) → ProvableCOVC Γ (.vvee (.cf ant ψ) (.cf ant χ))
  | funE {Γ ψ} :
      (∀ F : CausalEqns sig, ProvableCOVC (insert (phiEqns F).toCOV Γ) ψ) → ProvableCOVC Γ ψ

/-- Alternative natural deduction system for `COv` over causal teams, extending
`ProvableCOVG` with the uniformity axiom `unfVvee` (`\textsf{Unf}_{\vvee}` := `⋎_{F ∈ FUN} Φ^F`). -/
inductive ProvableCOVCUnf : Set (FormulaCOV sig) → FormulaCOV sig → Prop where
  | ax {Γ} {φ : FormulaCOV sig} (h : φ ∈ Γ) : ProvableCOVCUnf Γ φ
  | valDef (Γ : Set (FormulaCOV sig)) (w : sig.Dom) : ProvableCOVCUnf Γ
      (FormulaCOV.bigOr sig ((Finset.univ : Finset (sig.Ran w)).toList.map fun x ↦ .eq w x))
  | valUnq {Γ w} {x x' : sig.Ran w} (hne : x ≠ x') :
      ProvableCOVCUnf Γ (.eq w x) → ProvableCOVCUnf Γ (.neg (.eq w x'))
  | andI {Γ φ ψ} : ProvableCOVCUnf Γ φ → ProvableCOVCUnf Γ ψ → ProvableCOVCUnf Γ (.and φ ψ)
  | andEL {Γ φ ψ} : ProvableCOVCUnf Γ (.and φ ψ) → ProvableCOVCUnf Γ φ
  | andER {Γ φ ψ} : ProvableCOVCUnf Γ (.and φ ψ) → ProvableCOVCUnf Γ ψ
  | orIL {Γ φ ψ} : ProvableCOVCUnf Γ φ → ProvableCOVCUnf Γ (.or φ ψ)
  | orIR {Γ φ ψ} : ProvableCOVCUnf Γ ψ → ProvableCOVCUnf Γ (.or φ ψ)
  | orE {Γ φ ψ} {α : FormulaCO sig} : ProvableCOVCUnf Γ (.or φ ψ) →
      ProvableCOVCUnf (insert φ Γ) α.toCOV → ProvableCOVCUnf (insert ψ Γ) α.toCOV →
      ProvableCOVCUnf Γ α.toCOV
  | negI {Γ} {α : FormulaCO sig} :
      ProvableCOVCUnf (insert α.toCOV Γ) (FormulaCO.bot sig).toCOV → ProvableCOVCUnf Γ (.neg α)
  | negE {Γ} {α : FormulaCO sig} {φ : FormulaCOV sig} :
      ProvableCOVCUnf Γ α.toCOV → ProvableCOVCUnf Γ (.neg α) → ProvableCOVCUnf Γ φ
  | raa {Γ} {α : FormulaCO sig} :
      ProvableCOVCUnf (insert (.neg α) Γ) (FormulaCO.bot sig).toCOV → ProvableCOVCUnf Γ α.toCOV
  | cfEff {Γ ant w} {y : sig.Ran w} (hmem : ⟨w, y⟩ ∈ ant) : ProvableCOVCUnf Γ (.cf ant (.eq w y))
  | cfI {Γ ant} {θ : FormulaCOV sig} (hcf : θ.IsCfFree) :
      ProvableCOVCUnf Γ (FormulaCO.eqSeq sig ant).toCOV → ProvableCOVCUnf Γ θ →
      ProvableCOVCUnf Γ (.cf ant θ)
  | exFalsoCf {Γ ant} (φ : FormulaCOV sig) (hinc : ¬ IsConsistentAnt ant) :
      ProvableCOVCUnf Γ (.cf ant φ)
  | cfBotE {Γ ant} {φ : FormulaCOV sig} (hcons : IsConsistentAnt ant) :
      ProvableCOVCUnf Γ (.cf ant (FormulaCO.bot sig).toCOV) → ProvableCOVCUnf Γ φ
  | cfRplA {Γ ant₁ ant₂ φ} : ProvableCOVCUnf Γ (.cf ant₁ φ) →
      ProvableCOVCUnf {(FormulaCO.eqSeq sig ant₁).toCOV} (FormulaCO.eqSeq sig ant₂).toCOV →
      ProvableCOVCUnf {(FormulaCO.eqSeq sig ant₂).toCOV} (FormulaCO.eqSeq sig ant₁).toCOV →
      ProvableCOVCUnf Γ (.cf ant₂ φ)
  | cfRplC {Γ ant φ ψ} :
      ProvableCOVCUnf Γ (.cf ant φ) → ProvableCOVCUnf {φ} ψ → ProvableCOVCUnf Γ (.cf ant ψ)
  | cfAndI {Γ ant φ ψ} : ProvableCOVCUnf Γ (.cf ant φ) → ProvableCOVCUnf Γ (.cf ant ψ) →
      ProvableCOVCUnf Γ (.cf ant (.and φ ψ))
  | negCfE {Γ ant} {α : FormulaCO sig} :
      ProvableCOVCUnf Γ (.neg (.cf ant α)) → ProvableCOVCUnf Γ (.cf ant (.neg α))
  | cfExtr {Γ ant₁ ant₂ φ} (hcons : IsConsistentAnt ant₁) :
      ProvableCOVCUnf Γ (.cf ant₁ (.cf ant₂ φ)) →
      ProvableCOVCUnf Γ (.cf (antDiff ant₁ ant₂ ++ ant₂) φ)
  | cfExp {Γ ant₁ ant₂ φ} (hdisj : Disjoint (antVars ant₁) (antVars ant₂)) :
      ProvableCOVCUnf Γ (.cf (ant₁ ++ ant₂) φ) → ProvableCOVCUnf Γ (.cf ant₁ (.cf ant₂ φ))
  | recur {Γ} (xs : List sig.Dom) (hnd : xs.Nodup) (hlen : 2 ≤ xs.length) :
      (∀ (i : ℕ) (hi : i + 1 < xs.length),
        ProvableCOVCUnf Γ (affects sig xs[i] xs[i + 1]).toCOV) →
      ProvableCOVCUnf Γ (.neg (affects sig (xs[xs.length - 1]'(by omega)) (xs[0]'(by omega))))
  | orCom {Γ φ ψ} : ProvableCOVCUnf Γ (.or φ ψ) → ProvableCOVCUnf Γ (.or ψ φ)
  | orAss {Γ φ ψ χ} : ProvableCOVCUnf Γ (.or (.or φ ψ) χ) → ProvableCOVCUnf Γ (.or φ (.or ψ χ))
  | orRpl {Γ φ ψ χ} :
      ProvableCOVCUnf Γ (.or φ ψ) → ProvableCOVCUnf (insert φ Γ) χ → ProvableCOVCUnf Γ (.or χ ψ)
  | cfOrDst {Γ ant φ ψ} :
      ProvableCOVCUnf Γ (.cf ant (.or φ ψ)) → ProvableCOVCUnf Γ (.or (.cf ant φ) (.cf ant ψ))
  | cfOrDstInv {Γ ant φ ψ} :
      ProvableCOVCUnf Γ (.or (.cf ant φ) (.cf ant ψ)) → ProvableCOVCUnf Γ (.cf ant (.or φ ψ))
  | vveeIL {Γ φ ψ} : ProvableCOVCUnf Γ φ → ProvableCOVCUnf Γ (.vvee φ ψ)
  | vveeIR {Γ φ ψ} : ProvableCOVCUnf Γ ψ → ProvableCOVCUnf Γ (.vvee φ ψ)
  | vveeE {Γ φ ψ χ} : ProvableCOVCUnf Γ (.vvee φ ψ) →
      ProvableCOVCUnf (insert φ Γ) χ → ProvableCOVCUnf (insert ψ Γ) χ → ProvableCOVCUnf Γ χ
  | orVveeDst {Γ φ ψ χ} :
      ProvableCOVCUnf Γ (.or φ (.vvee ψ χ)) → ProvableCOVCUnf Γ (.vvee (.or φ ψ) (.or φ χ))
  | cfVveeDst {Γ ant ψ χ} :
      ProvableCOVCUnf Γ (.cf ant (.vvee ψ χ)) → ProvableCOVCUnf Γ (.vvee (.cf ant ψ) (.cf ant χ))
  | unfVvee (Γ : Set (FormulaCOV sig)) : ProvableCOVCUnf Γ (unfCOV sig)

/-! ### Embeddings, Structural Properties, and Syntactic `FunE` ↔ `Unf_⋎` Equivalence -/

/-- Every `ProvableCOVG` derivation embeds into `ProvableCOVC` (`⊢^g` extends to `⊢^c`). -/
theorem ProvableCOVC.of_provableCOVG {Γ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVG Γ φ) : ProvableCOVC Γ φ := by
  induction h with
  | ax hm => exact ax hm | valDef _ w => exact valDef _ w | cfEff hm => exact cfEff hm
  | exFalsoCf _ hi => exact exFalsoCf _ hi | recur xs hnd hl _ ih => exact recur xs hnd hl ih
  | orE _ _ _ i0 i1 i2 => exact orE i0 i1 i2 | vveeE _ _ _ i0 i1 i2 => exact vveeE i0 i1 i2
  | negI _ ih => exact negI ih | raa _ ih => exact raa ih | orRpl _ _ i1 i2 => exact orRpl i1 i2
  | cfRplA _ _ _ ih i12 i21 => exact cfRplA ih i12 i21 | cfRplC _ _ ih ic => exact cfRplC ih ic
  | _ =>
    first
    | ( rename_i ih; first
        | exact valUnq ‹_› ih | exact andEL ih | exact andER ih | exact orIL ih | exact orIR ih
        | exact cfBotE ‹_› ih | exact negCfE ih | exact cfExtr ‹_› ih | exact cfExp ‹_› ih
        | exact orCom ih | exact orAss ih | exact cfOrDst ih | exact cfOrDstInv ih
        | exact vveeIL ih | exact vveeIR ih | exact orVveeDst ih | exact cfVveeDst ih )
    | ( rename_i i1 i2; first
        | exact andI i1 i2 | exact negE i1 i2 | exact cfI ‹_› i1 i2 | exact cfAndI i1 i2 )

/-- Every `ProvableCOVG` derivation embeds into `ProvableCOVCUnf`. -/
theorem ProvableCOVCUnf.of_provableCOVG {Γ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVG Γ φ) : ProvableCOVCUnf Γ φ := by
  induction h with
  | ax hm => exact ax hm | valDef _ w => exact valDef _ w | cfEff hm => exact cfEff hm
  | exFalsoCf _ hi => exact exFalsoCf _ hi | recur xs hnd hl _ ih => exact recur xs hnd hl ih
  | orE _ _ _ i0 i1 i2 => exact orE i0 i1 i2 | vveeE _ _ _ i0 i1 i2 => exact vveeE i0 i1 i2
  | negI _ ih => exact negI ih | raa _ ih => exact raa ih | orRpl _ _ i1 i2 => exact orRpl i1 i2
  | cfRplA _ _ _ ih i12 i21 => exact cfRplA ih i12 i21 | cfRplC _ _ ih ic => exact cfRplC ih ic
  | _ =>
    first
    | ( rename_i ih; first
        | exact valUnq ‹_› ih | exact andEL ih | exact andER ih | exact orIL ih | exact orIR ih
        | exact cfBotE ‹_› ih | exact negCfE ih | exact cfExtr ‹_› ih | exact cfExp ‹_› ih
        | exact orCom ih | exact orAss ih | exact cfOrDst ih | exact cfOrDstInv ih
        | exact vveeIL ih | exact vveeIR ih | exact orVveeDst ih | exact cfVveeDst ih )
    | ( rename_i i1 i2; first
        | exact andI i1 i2 | exact negE i1 i2 | exact cfI ‹_› i1 i2 | exact cfAndI i1 i2 )

private theorem ProvableCOVCUnf.covcunf_map {Γ Δ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (R : Set (FormulaCOV sig) → Set (FormulaCOV sig) → Prop)
    (hax : ∀ {A B ψ}, R A B → ψ ∈ A → ProvableCOVCUnf B ψ)
    (hins : ∀ {A B χ}, R A B → R (insert χ A) (insert χ B))
    (hR : R Γ Δ) (h : ProvableCOVCUnf Γ φ) : ProvableCOVCUnf Δ φ := by
  induction h generalizing Δ with
  | ax hm => exact hax hR hm | unfVvee => exact unfVvee Δ
  | orRpl _ _ i1 i2 => exact orRpl (i1 hR) (i2 (hins hR))
  | orE _ _ _ i0 i1 i2 => exact orE (i0 hR) (i1 (hins hR)) (i2 (hins hR))
  | negI _ ih => exact negI (ih (hins hR)) | raa _ ih => exact raa (ih (hins hR))
  | cfRplA _ h12 h21 ih => exact cfRplA (ih hR) h12 h21 | cfRplC _ hc ih => exact cfRplC (ih hR) hc
  | recur xs hnd hlen _ ih => exact recur xs hnd hlen fun i hi ↦ ih i hi hR
  | vveeE _ _ _ i0 i1 i2 => exact vveeE (i0 hR) (i1 (hins hR)) (i2 (hins hR))
  | _ =>
    first
    | exact valDef _ _ | exact cfEff ‹_› | exact exFalsoCf _ ‹_›
    | ( rename_i ih; first
        | exact valUnq ‹_› (ih hR) | exact andEL (ih hR) | exact andER (ih hR) | exact orIL (ih hR)
        | exact orIR (ih hR) | exact cfBotE ‹_› (ih hR) | exact negCfE (ih hR) | exact orCom (ih hR)
        | exact cfExtr ‹_› (ih hR) | exact cfExp ‹_› (ih hR) | exact orAss (ih hR)
        | exact cfOrDst (ih hR) | exact cfOrDstInv (ih hR) | exact vveeIL (ih hR)
        | exact vveeIR (ih hR) | exact orVveeDst (ih hR) | exact cfVveeDst (ih hR) )
    | ( rename_i i1 i2; first
        | exact andI (i1 hR) (i2 hR) | exact negE (i1 hR) (i2 hR)
        | exact cfI ‹_› (i1 hR) (i2 hR) | exact cfAndI (i1 hR) (i2 hR) )

theorem ProvableCOVCUnf.mono {Γ Δ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (hsub : Γ ⊆ Δ) (h : ProvableCOVCUnf Γ φ) : ProvableCOVCUnf Δ φ :=
  covcunf_map (· ⊆ ·) (fun h hm ↦ ax (h hm)) (fun h ↦ Set.insert_subset_insert h) hsub h

theorem ProvableCOVCUnf.subst {Γ Δ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVCUnf Γ φ) (hsub : ∀ γ ∈ Γ, ProvableCOVCUnf Δ γ) : ProvableCOVCUnf Δ φ :=
  covcunf_map (fun A B ↦ ∀ γ ∈ A, ProvableCOVCUnf B γ) (fun h hm ↦ h _ hm)
    (fun h _ hm ↦ (Set.mem_insert_iff.mp hm).elim (· ▸ ax (Or.inl rfl))
      fun h' ↦ (h _ h').mono (Set.subset_insert _ _)) hsub h

theorem ProvableCOVCUnf.cut {Γ : Set (FormulaCOV sig)} {φ ψ : FormulaCOV sig}
    (hφ : ProvableCOVCUnf Γ φ) (hψ : ProvableCOVCUnf (insert φ Γ) ψ) : ProvableCOVCUnf Γ ψ :=
  hψ.subst fun _ hm ↦ (Set.mem_insert_iff.mp hm).elim (· ▸ hφ) ax

theorem ProvableCOVCUnf.botE {Γ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVCUnf Γ (FormulaCO.bot sig).toCOV) : ProvableCOVCUnf Γ φ :=
  let h' := FormulaCO.bot_def sig ▸ h; negE (andEL h') (andER h')

theorem ProvableCOVCUnf.bigVveeE {Γ : Set (FormulaCOV sig)} {l : List (FormulaCOV sig)}
    {χ : FormulaCOV sig} (h : ProvableCOVCUnf Γ (FormulaCOV.bigVvee sig l))
    (hbr : ∀ φ ∈ l, ProvableCOVCUnf (insert φ Γ) χ) : ProvableCOVCUnf Γ χ := match l with
  | [] => botE h | [φ] => cut h (hbr φ List.mem_cons_self)
  | φ :: _ :: _ => vveeE h (hbr φ List.mem_cons_self) (bigVveeE (ax (Or.inl rfl)) fun ψ hψ ↦
      (hbr ψ (List.mem_cons_of_mem _ hψ)).mono (Set.insert_subset_insert (Set.subset_insert _ _)))

/-- `FunE` is derivable in `ProvableCOVCUnf` from `Unf_⋎` and `⋎E` (, L4373). -/
theorem ProvableCOVCUnf.funE {Γ : Set (FormulaCOV sig)} {ψ : FormulaCOV sig}
    (h : ∀ F : CausalEqns sig, ProvableCOVCUnf (insert (phiEqns F).toCOV Γ) ψ) :
    ProvableCOVCUnf Γ ψ := by
  refine bigVveeE (unfCOV_def sig ▸ unfVvee Γ) fun χ hχ ↦ ?_
  obtain ⟨F, -, rfl⟩ := List.mem_map.mp hχ
  exact h F

theorem ProvableCOVC.bigVveeI {Γ : Set (FormulaCOV sig)} {l : List (FormulaCOV sig)}
    {φ : FormulaCOV sig} (hmem : φ ∈ l) (h : ProvableCOVC Γ φ) :
    ProvableCOVC Γ (FormulaCOV.bigVvee sig l) := match l with
  | [] => (List.not_mem_nil hmem).elim | [_] => (List.mem_singleton.mp hmem) ▸ h
  | _ :: _ :: _ => (List.mem_cons.mp hmem).elim (· ▸ vveeIL h) fun hm ↦ vveeIR (bigVveeI hm h)

/-- `Unf_⋎` is derivable in `ProvableCOVC` from `FunE` and `⋎I` (, L4373). -/
theorem ProvableCOVC.unfVvee (Γ : Set (FormulaCOV sig)) : ProvableCOVC Γ (unfCOV sig) := by
  rw [unfCOV_def]
  exact funE fun F ↦ bigVveeI (List.mem_map_of_mem (mem_causalEqnsList F)) (ax (Set.mem_insert _ _))

/-- Syntactic inter-derivability of `ProvableCOVC` (`FunE`) and `ProvableCOVCUnf` (`Unf_⋎`)
via `⋎I` and `⋎E` (, L4373). -/
theorem ProvableCOVC.iff_provableCOVCUnf (Γ : Set (FormulaCOV sig)) (ψ : FormulaCOV sig) :
    ProvableCOVC Γ ψ ↔ ProvableCOVCUnf Γ ψ := by
  constructor
  · intro h; induction h with
    | ax hm => exact .ax hm | valDef _ w => exact .valDef _ w | cfEff hm => exact .cfEff hm
    | exFalsoCf _ hi => exact .exFalsoCf _ hi | recur xs hnd hl _ ih => exact .recur xs hnd hl ih
    | orE _ _ _ i0 i1 i2 => exact .orE i0 i1 i2 | vveeE _ _ _ i0 i1 i2 => exact .vveeE i0 i1 i2
    | negI _ ih => exact .negI ih | raa _ ih => exact .raa ih
    | orRpl _ _ i1 i2 => exact .orRpl i1 i2
    | cfRplA _ _ _ ih i12 i21 => exact .cfRplA ih i12 i21 | cfRplC _ _ ih ic => exact .cfRplC ih ic
    | funE _ ih => exact ProvableCOVCUnf.funE ih
    | _ =>
      first
      | ( rename_i ih; first
          | exact .valUnq ‹_› ih | exact .andEL ih | exact .andER ih | exact .orIL ih
          | exact .orIR ih | exact .cfBotE ‹_› ih | exact .negCfE ih | exact .cfExtr ‹_› ih
          | exact .cfExp ‹_› ih | exact .orCom ih | exact .orAss ih | exact .cfOrDst ih
          | exact .cfOrDstInv ih | exact .vveeIL ih | exact .vveeIR ih | exact .orVveeDst ih
          | exact .cfVveeDst ih )
      | ( rename_i i1 i2; first
          | exact .andI i1 i2 | exact .negE i1 i2 | exact .cfI ‹_› i1 i2 | exact .cfAndI i1 i2 )
  · intro h; induction h with
    | ax hm => exact .ax hm | valDef _ w => exact .valDef _ w | cfEff hm => exact .cfEff hm
    | exFalsoCf _ hi => exact .exFalsoCf _ hi | recur xs hnd hl _ ih => exact .recur xs hnd hl ih
    | orE _ _ _ i0 i1 i2 => exact .orE i0 i1 i2 | vveeE _ _ _ i0 i1 i2 => exact .vveeE i0 i1 i2
    | negI _ ih => exact .negI ih | raa _ ih => exact .raa ih
    | orRpl _ _ i1 i2 => exact .orRpl i1 i2
    | cfRplA _ _ _ ih i12 i21 => exact .cfRplA ih i12 i21 | cfRplC _ _ ih ic => exact .cfRplC ih ic
    | unfVvee Δ => exact ProvableCOVC.unfVvee Δ
    | _ =>
      first
      | ( rename_i ih; first
          | exact .valUnq ‹_› ih | exact .andEL ih | exact .andER ih | exact .orIL ih
          | exact .orIR ih | exact .cfBotE ‹_› ih | exact .negCfE ih | exact .cfExtr ‹_› ih
          | exact .cfExp ‹_› ih | exact .orCom ih | exact .orAss ih | exact .cfOrDst ih
          | exact .cfOrDstInv ih | exact .vveeIL ih | exact .vveeIR ih | exact .orVveeDst ih
          | exact .cfVveeDst ih )
      | ( rename_i i1 i2; first
          | exact .andI i1 i2 | exact .negE i1 i2 | exact .cfI ‹_› i1 i2 | exact .cfAndI i1 i2 )

theorem ProvableCOVC.mono {Γ Δ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (hsub : Γ ⊆ Δ) (h : ProvableCOVC Γ φ) : ProvableCOVC Δ φ :=
  (iff_provableCOVCUnf _ _).mpr (((iff_provableCOVCUnf _ _).mp h).mono hsub)

theorem ProvableCOVC.subst {Γ Δ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVC Γ φ) (hsub : ∀ γ ∈ Γ, ProvableCOVC Δ γ) : ProvableCOVC Δ φ :=
  (iff_provableCOVCUnf _ _).mpr (((iff_provableCOVCUnf _ _).mp h).subst
    fun γ hγ ↦ (iff_provableCOVCUnf _ _).mp (hsub γ hγ))

theorem ProvableCOVC.cut {Γ : Set (FormulaCOV sig)} {φ ψ : FormulaCOV sig}
    (hφ : ProvableCOVC Γ φ) (hψ : ProvableCOVC (insert φ Γ) ψ) : ProvableCOVC Γ ψ :=
  hψ.subst fun _ hm ↦ (Set.mem_insert_iff.mp hm).elim (· ▸ hφ) ax

/-! ### Soundness, Lemma `FunE_lm`, and Completeness for `COv` over Causal Teams -/

/-- For causal subteams `T₁, T₂` of `T` covering `T.teamComp`, `T₁.toGen ∪ T₂.toGen = T.toGen`. -/
theorem CausalTeam.toGen_union_of_subteams {T₁ T₂ T : CausalTeam sig} (h1 : T₁.Subteam T)
    (h2 : T₂.Subteam T) (hU : T₁.teamComp ∪ T₂.teamComp = T.teamComp) :
    T₁.toGen ∪ T₂.toGen = T.toGen := by
  ext st; simp only [Set.mem_union]
  refine ⟨fun h ↦ h.elim (fun hm ↦ GenCausalTeam.toGen_subteam_iff.mpr h1 hm)
    (fun hm ↦ GenCausalTeam.toGen_subteam_iff.mpr h2 hm), fun hst ↦ ?_⟩
  cases T with
  | empty => simp at hst
  | ofNonempty t hne F hrec hcomp =>
    obtain ⟨hs, rfl⟩ := CausalTeam.mem_toGen_ofNonempty.mp hst
    rcases (hU ▸ hs : st.assign ∈ T₁.teamComp ∪ T₂.teamComp) with hm1 | hm2
    · cases T₁ with
      | empty => exact hm1.elim
      | ofNonempty t₁ _ F₁ _ _ =>
        exact Or.inl (CausalTeam.mem_toGen_ofNonempty.mpr ⟨hm1, h1.2.symm⟩)
    · cases T₂ with
      | empty => exact hm2.elim
      | ofNonempty t₂ _ F₂ _ _ =>
        exact Or.inr (CausalTeam.mem_toGen_ofNonempty.mpr ⟨hm2, h2.2.symm⟩)

private lemma cov_lift0 {φ : FormulaCOV sig} (hp : ProvableCOVG ∅ φ) (T : CausalTeam sig) :
    φ.ModelsCT T :=
  (FormulaCOV.modelsCT_iff_modelsGCT_toGen T φ).mpr (hp.soundGCT T.toGen (by simp))

private lemma cov_lift1 {ψ φ : FormulaCOV sig} (hp : ProvableCOVG {ψ} φ) {T : CausalTeam sig}
    (hψ : ψ.ModelsCT T) : φ.ModelsCT T :=
  (FormulaCOV.modelsCT_iff_modelsGCT_toGen T φ).mpr
    (hp.soundGCT T.toGen (by simpa [FormulaCOV.modelsCT_iff_modelsGCT_toGen] using hψ))

private lemma cov_lift2 {ψ₁ ψ₂ φ : FormulaCOV sig} (hp : ProvableCOVG {ψ₁, ψ₂} φ)
    {T : CausalTeam sig} (h1 : ψ₁.ModelsCT T) (h2 : ψ₂.ModelsCT T) : φ.ModelsCT T :=
  (FormulaCOV.modelsCT_iff_modelsGCT_toGen T φ).mpr (hp.soundGCT T.toGen fun _ hm ↦
    (Set.mem_insert_iff.mp hm).elim (· ▸ (FormulaCOV.modelsCT_iff_modelsGCT_toGen T ψ₁).mp h1)
      fun hm' ↦ (Set.mem_singleton_iff.mp hm') ▸
        (FormulaCOV.modelsCT_iff_modelsGCT_toGen T ψ₂).mp h2)

private lemma modelsCT_insert_cov {Γ : Set (FormulaCOV sig)} {S T : CausalTeam sig}
    {χ : FormulaCOV sig} (hsub : S.Subteam T) (hχ : χ.ModelsCT S)
    (hΓ : ∀ γ ∈ Γ, γ.ModelsCT T) : ∀ γ ∈ insert χ Γ, γ.ModelsCT S := fun _ hm ↦
  (Set.mem_insert_iff.mp hm).elim (· ▸ hχ) fun h ↦ FormulaCOV.modelsCT_mono hsub (hΓ _ h)

/-- Soundness of `ProvableCOVC` over causal teams (`Γ ⊢^c φ → Γ ⊨^c φ`). -/
theorem ProvableCOVC.soundCT {Γ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVC Γ φ) : FormulaCOV.SemEntailsCT Γ φ := by
  induction h with
  | ax hm => exact fun _ hΓ ↦ hΓ _ hm
  | valDef _ w => exact fun T _ ↦ cov_lift0 (.valDef ∅ w) T
  | valUnq hne _ ih => exact fun T hΓ ↦ cov_lift1 (.valUnq hne (.ax rfl)) (ih T hΓ)
  | andI _ _ i1 i2 => exact fun T hΓ ↦ ⟨i1 T hΓ, i2 T hΓ⟩
  | andEL _ ih => exact fun T hΓ ↦ (ih T hΓ).1 | andER _ ih => exact fun T hΓ ↦ (ih T hΓ).2
  | orIL _ ih => exact fun T hΓ ↦ cov_lift1 (.orIL (.ax rfl)) (ih T hΓ)
  | orIR _ ih => exact fun T hΓ ↦ cov_lift1 (.orIR (.ax rfl)) (ih T hΓ)
  | orE _ _ _ i0 i1 i2 =>
    intro T hΓ; obtain ⟨T₁, T₂, hs1, hs2, hU, hm1, hm2⟩ := i0 T hΓ
    have ha1 := (FormulaCO.modelsCT_iff_modelsGCT_toGen T₁ _).mp
      ((FormulaCO.modelsCT_toCOV T₁ _).mp (i1 T₁ (modelsCT_insert_cov hs1 hm1 hΓ)))
    have ha2 := (FormulaCO.modelsCT_iff_modelsGCT_toGen T₂ _).mp
      ((FormulaCO.modelsCT_toCOV T₂ _).mp (i2 T₂ (modelsCT_insert_cov hs2 hm2 hΓ)))
    exact (FormulaCO.modelsCT_toCOV T _).mpr ((FormulaCO.modelsCT_iff_modelsGCT_toGen T _).mpr
      (CausalTeam.toGen_union_of_subteams hs1 hs2 hU ▸ FormulaCO.modelsGCT_union ha1 ha2))
  | negI _ ih =>
    intro T hΓ; cases T with
    | empty => exact FormulaCOV.modelsCT_empty _
    | ofNonempty t hne F hrec hcomp =>
      intro s hs hα
      have hsub : (CausalTeam.singleton s F hrec (hcomp s hs)).Subteam
          (CausalTeam.ofNonempty t hne F hrec hcomp) := ⟨Set.singleton_subset_iff.mpr hs, rfl⟩
      have hbot := (FormulaCO.modelsCT_toCOV _ _).mp
        (ih _ (modelsCT_insert_cov hsub ((FormulaCO.modelsCT_toCOV _ _).mpr hα) hΓ))
      rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, CausalTeam.toGen_singleton,
        FormulaCO.modelsGCT_bot] at hbot
      exact Set.singleton_ne_empty _ hbot
  | negE _ _ i1 i2 =>
    exact fun T hΓ ↦ cov_lift2 (.negE (.ax (.inl rfl)) (.ax (.inr rfl))) (i1 T hΓ) (i2 T hΓ)
  | @raa _ α _ ih =>
    intro T hΓ; rw [FormulaCO.modelsCT_toCOV, FormulaCO.modelsCT_iff_singleton]
    cases T with
    | empty => simp
    | ofNonempty t hne F hrec hcomp =>
      intro s hs; by_contra hn
      have hsub : (CausalTeam.singleton s F hrec (hcomp s hs)).Subteam
          (CausalTeam.ofNonempty t hne F hrec hcomp) := ⟨Set.singleton_subset_iff.mpr hs, rfl⟩
      have hneg : (FormulaCOV.neg α).ModelsCT (CausalTeam.singleton s F hrec (hcomp s hs)) := by
        rw [← FormulaCO.toCOV_neg, FormulaCO.modelsCT_toCOV, FormulaCO.modelsCT_neg_singleton]
        exact hn
      have hbot := (FormulaCO.modelsCT_toCOV _ _).mp (ih _ (modelsCT_insert_cov hsub hneg hΓ))
      rw [FormulaCO.modelsCT_iff_modelsGCT_toGen, CausalTeam.toGen_singleton,
        FormulaCO.modelsGCT_bot] at hbot
      exact Set.singleton_ne_empty _ hbot
  | cfEff hm => exact fun T _ ↦ cov_lift0 (.cfEff hm) T
  | cfI hcf _ _ i1 i2 =>
    exact fun T hΓ ↦ cov_lift2 (.cfI hcf (.ax (.inl rfl)) (.ax (.inr rfl))) (i1 T hΓ) (i2 T hΓ)
  | exFalsoCf φ hi => exact fun T _ ↦ cov_lift0 (.exFalsoCf φ hi) T
  | cfBotE hc _ ih => exact fun T hΓ ↦ cov_lift1 (.cfBotE hc (.ax rfl)) (ih T hΓ)
  | @cfRplA _ ant₁ ant₂ _ _ _ _ ih i12 i21 =>
    intro T hΓ
    have p12 : ProvableCOVG {(FormulaCO.eqSeq sig ant₁).toCOV} (FormulaCO.eqSeq sig ant₂).toCOV :=
      Set.image_singleton ▸ ProvableCOVG.of_provableCO ((ProvableCO.completenessCT _ _).mp
        fun S hS ↦ (FormulaCO.modelsCT_toCOV S _).mp
          (i12 S fun _ hm ↦ hm ▸ (FormulaCO.modelsCT_toCOV S _).mpr (hS _ rfl)))
    have p21 : ProvableCOVG {(FormulaCO.eqSeq sig ant₂).toCOV} (FormulaCO.eqSeq sig ant₁).toCOV :=
      Set.image_singleton ▸ ProvableCOVG.of_provableCO ((ProvableCO.completenessCT _ _).mp
        fun S hS ↦ (FormulaCO.modelsCT_toCOV S _).mp
          (i21 S fun _ hm ↦ hm ▸ (FormulaCO.modelsCT_toCOV S _).mpr (hS _ rfl)))
    exact cov_lift1 (.cfRplA (.ax rfl) p12 p21) (ih T hΓ)
  | cfRplC _ _ ih ic =>
    exact fun T hΓ hc ↦ ic _ fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ ih T hΓ hc
  | cfAndI _ _ i1 i2 =>
    exact fun T hΓ ↦ cov_lift2 (.cfAndI (.ax (.inl rfl)) (.ax (.inr rfl))) (i1 T hΓ) (i2 T hΓ)
  | negCfE _ ih => exact fun T hΓ ↦ cov_lift1 (.negCfE (.ax rfl)) (ih T hΓ)
  | cfExtr hc _ ih => exact fun T hΓ ↦ cov_lift1 (.cfExtr hc (.ax rfl)) (ih T hΓ)
  | cfExp hd _ ih => exact fun T hΓ ↦ cov_lift1 (.cfExp hd (.ax rfl)) (ih T hΓ)
  | recur xs hnd hl _ ih =>
    intro T hΓ; rw [FormulaCOV.modelsCT_iff_modelsGCT_toGen]
    let Δ : Set (FormulaCOV sig) :=
      {ψ | ∃ (i : ℕ) (hi : i + 1 < xs.length), ψ = (affects sig xs[i] xs[i + 1]).toCOV}
    exact (ProvableCOVG.recur (Γ := Δ) xs hnd hl fun i hi ↦ .ax ⟨i, hi, rfl⟩).soundGCT T.toGen
      fun _ ⟨i, hi, hEq⟩ ↦ hEq ▸ (FormulaCOV.modelsCT_iff_modelsGCT_toGen T _).mp (ih i hi T hΓ)
  | orCom _ ih => exact fun T hΓ ↦ cov_lift1 (.orCom (.ax rfl)) (ih T hΓ)
  | orAss _ ih => exact fun T hΓ ↦ cov_lift1 (.orAss (.ax rfl)) (ih T hΓ)
  | orRpl _ _ i1 i2 =>
    intro T hΓ; obtain ⟨T₁, T₂, hs1, hs2, hU, hm1, hm2⟩ := i1 T hΓ
    exact ⟨T₁, T₂, hs1, hs2, hU, i2 T₁ (modelsCT_insert_cov hs1 hm1 hΓ), hm2⟩
  | cfOrDst _ ih => exact fun T hΓ ↦ cov_lift1 (.cfOrDst (.ax rfl)) (ih T hΓ)
  | cfOrDstInv _ ih => exact fun T hΓ ↦ cov_lift1 (.cfOrDstInv (.ax rfl)) (ih T hΓ)
  | vveeIL _ ih => exact fun T hΓ ↦ Or.inl (ih T hΓ)
  | vveeIR _ ih => exact fun T hΓ ↦ Or.inr (ih T hΓ)
  | vveeE _ _ _ i0 i1 i2 =>
    exact fun T hΓ ↦ (i0 T hΓ).elim (fun h1 ↦ i1 T (modelsCT_insert_cov (.refl T) h1 hΓ))
      (fun h2 ↦ i2 T (modelsCT_insert_cov (.refl T) h2 hΓ))
  | orVveeDst _ ih => exact fun T hΓ ↦ cov_lift1 (.orVveeDst (.ax rfl)) (ih T hΓ)
  | cfVveeDst _ ih => exact fun T hΓ ↦ cov_lift1 (.cfVveeDst (.ax rfl)) (ih T hΓ)
  | funE _ ih =>
    intro T hΓ; cases T with
    | empty => exact FormulaCOV.modelsCT_empty _
    | ofNonempty t hne F hrec hcomp =>
      have hphi : (phiEqns F).toCOV.ModelsCT (CausalTeam.ofNonempty t hne F hrec hcomp) := by
        rw [FormulaCO.modelsCT_toCOV, modelsCT_phiEqns]; exact CausalEqns.Similar.refl F
      exact ih F _ (modelsCT_insert_cov (.refl _) hphi hΓ)

/-- Soundness of `ProvableCOVCUnf` over causal teams (`Γ ⊢ φ → Γ ⊨^c φ`). -/
theorem ProvableCOVCUnf.soundCT {Γ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVCUnf Γ φ) : FormulaCOV.SemEntailsCT Γ φ :=
  ((ProvableCOVC.iff_provableCOVCUnf Γ φ).mpr h).soundCT

/-- Any generalized causal team satisfying `Φ^F` is uniform. -/
theorem GenCausalTeam.isUniform_of_modelsGCT_phiEqns {T : GenCausalTeam sig} {F : CausalEqns sig}
    (h : (phiEqns F).ModelsGCT T) : T.IsUniform := fun st₁ h1 st₂ h2 ↦
  let hp := (modelsGCT_phiEqns T F).mp h; (hp st₁ h1).trans (hp st₂ h2).symm

/-- Every generalized causal team satisfying `unfCOV` satisfies `Φ^F` for some `F`. -/
theorem exists_phiEqns_of_modelsGCT_unfCOV {T : GenCausalTeam sig}
    (h : (unfCOV sig).ModelsGCT T) : ∃ F : CausalEqns sig, (phiEqns F).ModelsGCT T := by
  obtain ⟨st₀, hst₀⟩ | hE := T.eq_empty_or_nonempty.symm
  · have hunif := (isUniform_iff_modelsGCT_unfCOV T).mpr h
    exact ⟨st₀.eqns, (modelsGCT_phiEqns T st₀.eqns).mpr fun st hst ↦ hunif st hst st₀ hst₀⟩
  · subst hE
    exact ⟨⟨∅, fun _ ↦ ∅, fun _ h ↦ h, fun _ _ ↦ rfl, fun w _ ↦ Classical.arbitrary (sig.Ran w),
      fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, FormulaCO.modelsGCT_empty _⟩

/-- Lemma  for `COv`:
`Γ, ⋎_{F ∈ FUN} Φ^F ⊨^g ψ ↔ (∀ F, Γ, Φ^F ⊨^g ψ) ↔ Γ ⊢^c ψ`. -/
theorem funE_lm_cov (Γ : Set (FormulaCOV sig)) (ψ : FormulaCOV sig) :
    (FormulaCOV.SemEntailsGCT (insert (unfCOV sig) Γ) ψ ↔
      ∀ F : CausalEqns sig, FormulaCOV.SemEntailsGCT (insert (phiEqns F).toCOV Γ) ψ) ∧
    ((∀ F : CausalEqns sig, FormulaCOV.SemEntailsGCT (insert (phiEqns F).toCOV Γ) ψ) ↔
      ProvableCOVC Γ ψ) := by
  have h1 : FormulaCOV.SemEntailsGCT (insert (unfCOV sig) Γ) ψ ↔
      ∀ F : CausalEqns sig, FormulaCOV.SemEntailsGCT (insert (phiEqns F).toCOV Γ) ψ := by
    refine ⟨fun h F T hT ↦ h T fun γ hγ ↦ (Set.mem_insert_iff.mp hγ).elim
      (fun he ↦ he ▸ (isUniform_iff_modelsGCT_unfCOV T).mp
        (GenCausalTeam.isUniform_of_modelsGCT_phiEqns
          ((FormulaCO.modelsGCT_toCOV T _).mp (hT _ (.inl rfl)))))
      fun hm ↦ hT γ (.inr hm), fun h T hT ↦ ?_⟩
    obtain ⟨F, hF⟩ := exists_phiEqns_of_modelsGCT_unfCOV (hT _ (.inl rfl))
    exact h F T fun γ hγ ↦ (Set.mem_insert_iff.mp hγ).elim
      (fun he ↦ he ▸ (FormulaCO.modelsGCT_toCOV T _).mpr hF) fun hm ↦ hT γ (.inr hm)
  refine ⟨h1, fun hall ↦ .funE fun F ↦ .of_provableCOVG
    ((ProvableCOVG.completenessGCT _ _).mp (hall F)), fun hp ↦ h1.mp
      ((FormulaCOV.semEntailsCT_iff_unfCOV Γ ψ).mp hp.soundCT)⟩

/-- Completeness of `ProvableCOVC` over causal teams (, L4355):
`Γ ⊨^c ψ ↔ Γ ⊢^c ψ` for `COv`. -/
theorem ProvableCOVC.completenessCT (Γ : Set (FormulaCOV sig)) (ψ : FormulaCOV sig) :
    FormulaCOV.SemEntailsCT Γ ψ ↔ ProvableCOVC Γ ψ := by
  rw [FormulaCOV.semEntailsCT_iff_unfCOV, (funE_lm_cov Γ ψ).1, (funE_lm_cov Γ ψ).2]

/-- Completeness of the alternative axiom system `ProvableCOVCUnf` (`Unf_⋎`) over causal teams
(, L4373). -/
theorem ProvableCOVCUnf.completenessCT (Γ : Set (FormulaCOV sig)) (ψ : FormulaCOV sig) :
    FormulaCOV.SemEntailsCT Γ ψ ↔ ProvableCOVCUnf Γ ψ := by
  rw [ProvableCOVC.completenessCT, ProvableCOVC.iff_provableCOVCUnf]

/-- Compactness of `ProvableCOVC`: every `⊢^c` derivation uses finitely many premises. -/
theorem ProvableCOVC.compact {Γ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVC Γ φ) :
    ∃ s : Finset (FormulaCOV sig), (s : Set _) ⊆ Γ ∧ ProvableCOVC (s : Set _) φ := by
  have hg := (ProvableCOVG.completenessGCT (insert (unfCOV sig) Γ) φ).mp
    ((FormulaCOV.semEntailsCT_iff_unfCOV Γ φ).mp h.soundCT)
  obtain ⟨s, hs, hp⟩ := hg.compact
  classical
  exact ⟨s.filter (· ∈ Γ), fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2,
    (ProvableCOVC.of_provableCOVG hp).subst fun γ hγ ↦ (Set.mem_insert_iff.mp (hs hγ)).elim
      (· ▸ ProvableCOVC.unfVvee _) fun hΓ ↦
        .ax (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hγ, hΓ⟩))⟩

/-- Compactness of `ProvableCOVCUnf`. -/
theorem ProvableCOVCUnf.compact {Γ : Set (FormulaCOV sig)} {φ : FormulaCOV sig}
    (h : ProvableCOVCUnf Γ φ) :
    ∃ s : Finset (FormulaCOV sig), (s : Set _) ⊆ Γ ∧ ProvableCOVCUnf (s : Set _) φ :=
  (((ProvableCOVC.iff_provableCOVCUnf Γ φ).mpr h).compact).imp fun _ ⟨hs, hp⟩ ↦
    ⟨hs, (ProvableCOVC.iff_provableCOVCUnf _ _).mp hp⟩

end DeductionCOVC

end Papers.arxiv_2201_08750
