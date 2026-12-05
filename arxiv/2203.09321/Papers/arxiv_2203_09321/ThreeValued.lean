module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalia Papuc, Alban Ponse, "Non-commutative
   propositional logic with short-circuited biconditional and NAND", arXiv:2203.09321,
   https://arxiv.org/abs/2203.09321. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09321.ThreeValuedCP
public import Papers.arxiv_2203_09321.Nand

/-!
# Three-Valued $\mathrm{MSCL}^{\mathsf{U}}$, $\ell\mathrm{NAND}$, and Normal Forms

This module formalizes the core of Section 7 of Papuc and Ponse,
*Non-commutative propositional logic with short-circuited biconditional and NAND*
(`arXiv:2203.09321`): $\mathrm{MSCL}^{\mathsf{U}}$, $\mathrm{EqMSCL}^{\mathsf{U}}$,
$\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$, Theorem 7.1, Definitions 7.2–7.3, Lemma 7.4,
Theorem 7.5, the bijection between $\mathrm{MBF}_A^{\mathsf{U}}$ and $\mathrm{MF}_A^{\mathsf{U}}$,
and completeness of $\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$ and
$\mathrm{EqMSCL}^{\mathsf{U}}$.

## Main definitions

* `Papers.arxiv_2203_09321.SCLUTerm`, `Papers.arxiv_2203_09321.MSCLUProv`,
  `Papers.arxiv_2203_09321.EqMSCLUProv`: $\Sigma_{\mathrm{SCL}}^{\mathsf{U}}$,
  $\mathrm{MSCL}^{\mathsf{U}}$, and $\mathrm{EqMSCL}^{\mathsf{U}} = \mathrm{EqMSCL} \cup
  \{\text{(Und)}\}$.
* `Papers.arxiv_2203_09321.NandUTerm`, `Papers.arxiv_2203_09321.NandUAxiom`,
  `Papers.arxiv_2203_09321.EqMSCLNandUProvFrom`,
  `Papers.arxiv_2203_09321.EqMSCLNandUProv`: $\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$
  (Tables 5 and 6).
* `Papers.arxiv_2203_09321.MUNBF`, `Papers.arxiv_2203_09321.IsMUNBF`:
  memorising $\mathsf{U}$-Nand basic forms $\mathrm{MF}_A^{\mathsf{U}}$
  (Definition 7.2, ).
* `Papers.arxiv_2203_09321.MUNBF.trueRed`, `Papers.arxiv_2203_09321.MUNBF.falseRed`:
  reduction functions $\mathsf{T}_a^{\mathsf{U}}$ and $\mathsf{F}_a^{\mathsf{U}}$
  (Definition 7.3, ).
* `Papers.arxiv_2203_09321.BasicFormU.toMUNBF`,
  `Papers.arxiv_2203_09321.MUNBF.toBasicFormU`: bijection between
  $\mathrm{MBF}_A^{\mathsf{U}}$ and $\mathrm{MF}_A^{\mathsf{U}}$.

## Main results

* `Papers.arxiv_2203_09321.eqMSCLU_of_nandUPlusDefs`,
  `Papers.arxiv_2203_09321.eqMSCLNandU_of_eqMSCLUPlusNand`,
  `Papers.arxiv_2203_09321.eqMSCLNandU_independent`: Theorem 7.1.
* `Papers.arxiv_2203_09321.eqMSCLNandU_trueRed` and
  `Papers.arxiv_2203_09321.eqMSCLNandU_falseRed`: Lemma 7.4.
* `Papers.arxiv_2203_09321.exists_munbf_eqMSCLNandU`: Theorem 7.5.
* `Papers.arxiv_2203_09321.eqMSCLNandUProv_iff_cpMemMixedU` and
  `Papers.arxiv_2203_09321.eqMSCLUProv_iff_msclUProv`: completeness of
  $\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$ and $\mathrm{EqMSCL}^{\mathsf{U}}$.
-/

public section

namespace Papers.arxiv_2203_09321

universe u v w

/-! ### $\mathrm{MSCL}^{\mathsf{U}}$ and $\mathrm{EqMSCL}^{\mathsf{U}}$ -/

/-- Three-valued short-circuit logic terms over
$\Sigma_{\mathrm{SCL}}^{\mathsf{U}} = \Sigma_{\mathrm{SCL}} \cup \{\mathsf{U}\}$. -/
inductive SCLUTerm (A : Type u) (V : Type v) : Type max u v
  | tr : SCLUTerm A V
  | fa : SCLUTerm A V
  | und : SCLUTerm A V
  | atom : A → SCLUTerm A V
  | var : V → SCLUTerm A V
  | neg : SCLUTerm A V → SCLUTerm A V
  | land : SCLUTerm A V → SCLUTerm A V → SCLUTerm A V
  | lor : SCLUTerm A V → SCLUTerm A V → SCLUTerm A V
  deriving DecidableEq

/-- Closed $\Sigma_{\mathrm{SCL}}^{\mathsf{U}}$-terms over atoms `A`. -/
abbrev ClosedSCLUTerm (A : Type u) : Type u := SCLUTerm A PEmpty.{1}

/-- Embedding `SCLUTerm` into `MixedUTerm`. -/
@[expose] def SCLUTerm.toMixedU {A : Type u} {V : Type v} : SCLUTerm A V → MixedUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.toMixedU
  | .land p q => .land p.toMixedU q.toMixedU
  | .lor p q => .lor p.toMixedU q.toMixedU

/-- Memorising short-circuit logic with undefinedness $\mathrm{MSCL}^{\mathsf{U}}$ (Section 7):
the part of the equational theory of
$\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}(\neg, \land_\ell, \lor_\ell)$ expressed in
$\Sigma_{\mathrm{SCL}}^{\mathsf{U}}$. -/
def MSCLUProv {A : Type u} {V : Type v} (s t : SCLUTerm A V) : Prop :=
  CPMemMixedUProv s.toMixedU t.toMixedU

/-- Characterization of `MSCLUProv`. -/
theorem msclUProv_iff {A : Type u} {V : Type v} {s t : SCLUTerm A V} :
    MSCLUProv s t ↔ CPMemMixedUProv s.toMixedU t.toMixedU := Iff.rfl

/-- Equational derivability in $\mathrm{EqMSCL}^{\mathsf{U}} = \mathrm{EqMSCL} \cup
\{\text{(Und)}: \neg\mathsf{U} = \mathsf{U}\}$ (Section 7, Table 6). -/
inductive EqMSCLUProv {A : Type u} {V : Type v} : SCLUTerm A V → SCLUTerm A V → Prop
  | neg : EqMSCLUProv .fa (.neg .tr)
  | or (x y : SCLUTerm A V) : EqMSCLUProv (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | tand (x : SCLUTerm A V) : EqMSCLUProv (.land .tr x) x
  | abs (x y : SCLUTerm A V) : EqMSCLUProv (.land x (.lor x y)) x
  | mem (x y z : SCLUTerm A V) :
      EqMSCLUProv (.land (.lor x y) z) (.lor (.land (.neg x) (.land y z)) (.land x z))
  | und : EqMSCLUProv (.neg .und) .und
  | refl (x : SCLUTerm A V) : EqMSCLUProv x x
  | symm {x y : SCLUTerm A V} : EqMSCLUProv x y → EqMSCLUProv y x
  | trans {x y z : SCLUTerm A V} :
      EqMSCLUProv x y → EqMSCLUProv y z → EqMSCLUProv x z
  | neg_congr {x₁ x₂ : SCLUTerm A V} :
      EqMSCLUProv x₁ x₂ → EqMSCLUProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : SCLUTerm A V} :
      EqMSCLUProv x₁ x₂ → EqMSCLUProv y₁ y₂ → EqMSCLUProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : SCLUTerm A V} :
      EqMSCLUProv x₁ x₂ → EqMSCLUProv y₁ y₂ → EqMSCLUProv (.lor x₁ y₁) (.lor x₂ y₂)

private def evalSCLInSCLU {A : Type u} {V : Type v} :
    SCLTerm (SCLUTerm A V) PEmpty.{1} → SCLUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom t => t
  | .var x => PEmpty.elim x
  | .neg p => .neg (evalSCLInSCLU p)
  | .land p q => .land (evalSCLInSCLU p) (evalSCLInSCLU q)
  | .lor p q => .lor (evalSCLInSCLU p) (evalSCLInSCLU q)

private theorem liftEqMSCL_to_eqMSCLU {A : Type u} {V : Type v}
    {s t : SCLTerm (SCLUTerm A V) PEmpty.{1}} (h : EqMSCLProv s t) :
    EqMSCLUProv (evalSCLInSCLU s) (evalSCLInSCLU t) := by
  induction h with
  | neg => exact .neg
  | or => exact .or _ _
  | tand => exact .tand _
  | abs => exact .abs _ _
  | mem => exact .mem _ _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂

/-- Section 7: $\mathrm{EqMSCL}^{\mathsf{U}} \vdash \mathsf{U} \land_\ell x = \mathsf{U}$. -/
theorem eqMSCLU_und_land {A : Type u} {V : Type v} (x : SCLUTerm A V) :
    EqMSCLUProv (.land .und x) .und := by
  have hIdem : EqMSCLUProv (.land .und .und) .und :=
    .trans (.land_congr (.refl .und) (.symm (.tand .und))) <|
    .trans (liftEqMSCL_to_eqMSCLU (eqMSCL_c1 (.atom (.und : SCLUTerm A V)) .tr))
      (liftEqMSCL_to_eqMSCLU (eqMSCL_f5 (.atom (.und : SCLUTerm A V))))
  have hNegF : EqMSCLUProv (A := A) (V := V) (.land .und (.neg .und)) (.land .und .fa) := by
    have h0 : EqMSCLProv (A := PEmpty.{1}) (V := Fin 1)
        (.land (.var 0) (.neg (.var 0))) (.land (.var 0) .fa) :=
      (eqMSCLProv_iff_msclProv _ _).mpr <| msclProv_iff.mpr <|
        (cpMemMixedProv_iff_mbfMixed_asClosed _ _).mpr (mbfMixed_eq_of_mfEval rfl)
    have hsub : ∀ {p q : SCLTerm PEmpty.{1} (Fin 1)}, EqMSCLProv p q →
        EqMSCLUProv (A := A) (V := V)
          (p.rec .tr .fa PEmpty.elim (fun _ ↦ .und) (fun _ ih ↦ .neg ih)
            (fun _ _ ih₁ ih₂ ↦ .land ih₁ ih₂) (fun _ _ ih₁ ih₂ ↦ .lor ih₁ ih₂))
          (q.rec .tr .fa PEmpty.elim (fun _ ↦ .und) (fun _ ih ↦ .neg ih)
            (fun _ _ ih₁ ih₂ ↦ .land ih₁ ih₂) (fun _ _ ih₁ ih₂ ↦ .lor ih₁ ih₂)) := by
      intro p q hpq
      induction hpq with
      | neg => exact .neg
      | or => exact .or _ _
      | tand => exact .tand _
      | abs => exact .abs _ _
      | mem => exact .mem _ _ _
      | refl => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
      | neg_congr _ ih => exact .neg_congr ih
      | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
      | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
    exact hsub h0
  have hUF : EqMSCLUProv (A := A) (V := V) .und (.land .und .fa) :=
    .trans (.symm hIdem) (.trans (.land_congr (.refl .und) (.symm .und)) hNegF)
  have hAssoc : EqMSCLUProv (.land (.land .und .fa) x) (.land .und (.land .fa x)) :=
    liftEqMSCL_to_eqMSCLU (eqMSCL_f7 (.atom (.und : SCLUTerm A V)) .fa (.atom x))
  have hF6 : EqMSCLUProv (.land .fa x) .fa :=
    liftEqMSCL_to_eqMSCLU (eqMSCL_f6 (.atom x))
  exact .trans (.land_congr hUF (.refl x)) <|
    .trans hAssoc <| .trans (.land_congr (.refl .und) hF6) (.symm hUF)

/-! ### Three-Valued $\ell\mathrm{NAND}$ Terms and
$\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$ -/

/-- Terms over the three-valued $\ell\mathrm{NAND}$ signature
$\{\mathsf{T}, \mathsf{F}, \mathsf{U}, \uparrow_\ell\}$. -/
inductive NandUTerm (A : Type u) (V : Type v) : Type max u v
  | tr : NandUTerm A V
  | fa : NandUTerm A V
  | und : NandUTerm A V
  | atom : A → NandUTerm A V
  | var : V → NandUTerm A V
  | lnand : NandUTerm A V → NandUTerm A V → NandUTerm A V
  deriving DecidableEq

/-- Closed three-valued $\ell\mathrm{NAND}$ terms over atoms `A`. -/
abbrev ClosedNandUTerm (A : Type u) : Type u := NandUTerm A PEmpty.{1}

/-- Shorthand $x' = x \uparrow_\ell \mathsf{T}$ in `NandUTerm`. -/
@[expose] def NandUTerm.prime {A : Type u} {V : Type v} (x : NandUTerm A V) : NandUTerm A V :=
  .lnand x .tr

/-- Translating `NandUTerm` into `SCLUTerm` via $x \uparrow_\ell y = \neg(x \land_\ell y)$. -/
@[expose] def NandUTerm.toSCLU {A : Type u} {V : Type v} : NandUTerm A V → SCLUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => .atom a
  | .var x => .var x
  | .lnand p q => .neg (.land p.toSCLU q.toSCLU)

/-- Translating `NandUTerm` into `MixedUTerm` via `toSCLU`. -/
@[expose] def NandUTerm.toMixedU {A : Type u} {V : Type v} (p : NandUTerm A V) : MixedUTerm A V :=
  p.toSCLU.toMixedU

/-- Translating `SCLUTerm` into `NandUTerm` via `(1l)`, `(2l)`, `(3l)`. -/
@[expose] def SCLUTerm.toNandU {A : Type u} {V : Type v} : SCLUTerm A V → NandUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => p.toNandU.prime
  | .land p q => (NandUTerm.lnand p.toNandU q.toNandU).prime
  | .lor p q => .lnand p.toNandU.prime q.toNandU.prime

/-- The four axioms of $\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$ (Tables 5 and 6):
`N1`, `N2`, `N3`, and `NU`. -/
inductive NandUAxiom : Type
  | n1 : NandUAxiom
  | n2 : NandUAxiom
  | n3 : NandUAxiom
  | nu : NandUAxiom
  deriving DecidableEq

/-- Equational derivability from a subset `ax` of the axioms of
$\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$. -/
inductive EqMSCLNandUProvFrom {A : Type u} {V : Type v} (ax : NandUAxiom → Prop) :
    NandUTerm A V → NandUTerm A V → Prop
  | n1 (h : ax .n1) : EqMSCLNandUProvFrom ax .fa (.lnand .tr .tr)
  | n2 (h : ax .n2) (x y : NandUTerm A V) :
      EqMSCLNandUProvFrom ax (.lnand (.lnand .tr x) (.lnand x y)) x
  | n3 (h : ax .n3) (x y z : NandUTerm A V) :
      EqMSCLNandUProvFrom ax (.lnand (.lnand x y.prime) z)
        (NandUTerm.lnand (.lnand x (NandUTerm.lnand y z).prime) (.lnand x.prime z)).prime
  | nu (h : ax .nu) (x : NandUTerm A V) :
      EqMSCLNandUProvFrom ax (.lnand .und x) .und
  | refl (x : NandUTerm A V) : EqMSCLNandUProvFrom ax x x
  | symm {x y : NandUTerm A V} :
      EqMSCLNandUProvFrom ax x y → EqMSCLNandUProvFrom ax y x
  | trans {x y z : NandUTerm A V} :
      EqMSCLNandUProvFrom ax x y → EqMSCLNandUProvFrom ax y z → EqMSCLNandUProvFrom ax x z
  | lnand_congr {x₁ x₂ y₁ y₂ : NandUTerm A V} :
      EqMSCLNandUProvFrom ax x₁ x₂ → EqMSCLNandUProvFrom ax y₁ y₂ →
      EqMSCLNandUProvFrom ax (.lnand x₁ y₁) (.lnand x₂ y₂)

/-- Equational derivability in $\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$
(Tables 5 and 6). -/
abbrev EqMSCLNandUProv {A : Type u} {V : Type v} (s t : NandUTerm A V) : Prop :=
  EqMSCLNandUProvFrom (fun _ ↦ True) s t

/-- Congruence for `NandUTerm.prime` in `EqMSCLNandUProvFrom`. -/
theorem EqMSCLNandUProvFrom.prime_congr {A : Type u} {V : Type v} {ax : NandUAxiom → Prop}
    {x y : NandUTerm A V} (h : EqMSCLNandUProvFrom ax x y) :
    EqMSCLNandUProvFrom ax x.prime y.prime :=
  .lnand_congr h (.refl .tr)

private def evalNandInNandU {A : Type u} {V : Type v} :
    NandTerm (NandUTerm A V) PEmpty.{1} → NandUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom t => t
  | .var x => PEmpty.elim x
  | .lnand p q => .lnand (evalNandInNandU p) (evalNandInNandU q)

private theorem liftNand_to_nandU {A : Type u} {V : Type v}
    {s t : NandTerm (NandUTerm A V) PEmpty.{1}} (h : EqMSCLNandProv s t) :
    EqMSCLNandUProv (evalNandInNandU s) (evalNandInNandU t) := by
  induction h with
  | n1 => exact .n1 trivial
  | n2 => exact .n2 trivial _ _
  | n3 => exact .n3 trivial _ _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | lnand_congr _ _ ih₁ ih₂ => exact .lnand_congr ih₁ ih₂

/-- Section 7: $\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}} \vdash
\mathsf{F} \uparrow_\ell \mathsf{U} = \mathsf{T}$. -/
theorem eqMSCLNandU_fa_lnand_und {A : Type u} {V : Type v} :
    EqMSCLNandUProv (A := A) (V := V) (.lnand .fa .und) .tr :=
  liftNand_to_nandU (eqMSCLNand_b2 (.atom (.und : NandUTerm A V)))

/-! ### Theorem 7.1: Equivalence and Independence -/

/-- Combined three-valued signature $\Sigma_{\mathrm{SCL}}^{\mathsf{U}} \cup \{\uparrow_\ell\}$
for Theorem 7.1. -/
inductive SCLNandUTerm (A : Type u) (V : Type v) : Type max u v
  | tr : SCLNandUTerm A V
  | fa : SCLNandUTerm A V
  | und : SCLNandUTerm A V
  | atom : A → SCLNandUTerm A V
  | var : V → SCLNandUTerm A V
  | neg : SCLNandUTerm A V → SCLNandUTerm A V
  | land : SCLNandUTerm A V → SCLNandUTerm A V → SCLNandUTerm A V
  | lor : SCLNandUTerm A V → SCLNandUTerm A V → SCLNandUTerm A V
  | lnand : SCLNandUTerm A V → SCLNandUTerm A V → SCLNandUTerm A V
  deriving DecidableEq

/-- Embedding `SCLUTerm` into `SCLNandUTerm`. -/
@[expose] def SCLUTerm.toSCLNandU {A : Type u} {V : Type v} :
    SCLUTerm A V → SCLNandUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.toSCLNandU
  | .land p q => .land p.toSCLNandU q.toSCLNandU
  | .lor p q => .lor p.toSCLNandU q.toSCLNandU

/-- Embedding `NandUTerm` into `SCLNandUTerm`. -/
@[expose] def NandUTerm.toSCLNandU {A : Type u} {V : Type v} :
    NandUTerm A V → SCLNandUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => .atom a
  | .var x => .var x
  | .lnand p q => .lnand p.toSCLNandU q.toSCLNandU

/-- Derivability in $\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}} \cup
\{\text{(1l)}, \text{(2l)}, \text{(3l)}\}$ (Theorem 7.1(1)). -/
inductive NandUPlusDefsProv {A : Type u} {V : Type v} :
    SCLNandUTerm A V → SCLNandUTerm A V → Prop
  | n1 : NandUPlusDefsProv .fa (.lnand .tr .tr)
  | n2 (x y : SCLNandUTerm A V) :
      NandUPlusDefsProv (.lnand (.lnand .tr x) (.lnand x y)) x
  | n3 (x y z : SCLNandUTerm A V) :
      NandUPlusDefsProv (.lnand (.lnand x (.lnand y .tr)) z)
        (.lnand (.lnand (.lnand x (.lnand (.lnand y z) .tr))
          (.lnand (.lnand x .tr) z)) .tr)
  | nu (x : SCLNandUTerm A V) : NandUPlusDefsProv (.lnand .und x) .und
  | defNeg (x : SCLNandUTerm A V) : NandUPlusDefsProv (.neg x) (.lnand x .tr)
  | defAnd (x y : SCLNandUTerm A V) :
      NandUPlusDefsProv (.land x y) (.lnand (.lnand x y) .tr)
  | defOr (x y : SCLNandUTerm A V) :
      NandUPlusDefsProv (.lor x y) (.lnand (.lnand x .tr) (.lnand y .tr))
  | refl (x : SCLNandUTerm A V) : NandUPlusDefsProv x x
  | symm {x y : SCLNandUTerm A V} : NandUPlusDefsProv x y → NandUPlusDefsProv y x
  | trans {x y z : SCLNandUTerm A V} :
      NandUPlusDefsProv x y → NandUPlusDefsProv y z → NandUPlusDefsProv x z
  | neg_congr {x₁ x₂ : SCLNandUTerm A V} :
      NandUPlusDefsProv x₁ x₂ → NandUPlusDefsProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : SCLNandUTerm A V} :
      NandUPlusDefsProv x₁ x₂ → NandUPlusDefsProv y₁ y₂ →
      NandUPlusDefsProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : SCLNandUTerm A V} :
      NandUPlusDefsProv x₁ x₂ → NandUPlusDefsProv y₁ y₂ →
      NandUPlusDefsProv (.lor x₁ y₁) (.lor x₂ y₂)
  | lnand_congr {x₁ x₂ y₁ y₂ : SCLNandUTerm A V} :
      NandUPlusDefsProv x₁ x₂ → NandUPlusDefsProv y₁ y₂ →
      NandUPlusDefsProv (.lnand x₁ y₁) (.lnand x₂ y₂)

/-- Derivability in $\mathrm{EqMSCL}^{\mathsf{U}} \cup \{x \uparrow_\ell y =
\neg(x \land_\ell y)\}$ (Theorem 7.1(2)). -/
inductive EqMSCLUPlusNandProv {A : Type u} {V : Type v} :
    SCLNandUTerm A V → SCLNandUTerm A V → Prop
  | neg : EqMSCLUPlusNandProv .fa (.neg .tr)
  | or (x y : SCLNandUTerm A V) :
      EqMSCLUPlusNandProv (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | tand (x : SCLNandUTerm A V) : EqMSCLUPlusNandProv (.land .tr x) x
  | abs (x y : SCLNandUTerm A V) : EqMSCLUPlusNandProv (.land x (.lor x y)) x
  | mem (x y z : SCLNandUTerm A V) :
      EqMSCLUPlusNandProv (.land (.lor x y) z)
        (.lor (.land (.neg x) (.land y z)) (.land x z))
  | und : EqMSCLUPlusNandProv (.neg .und) .und
  | defNand (x y : SCLNandUTerm A V) :
      EqMSCLUPlusNandProv (.lnand x y) (.neg (.land x y))
  | refl (x : SCLNandUTerm A V) : EqMSCLUPlusNandProv x x
  | symm {x y : SCLNandUTerm A V} : EqMSCLUPlusNandProv x y → EqMSCLUPlusNandProv y x
  | trans {x y z : SCLNandUTerm A V} :
      EqMSCLUPlusNandProv x y → EqMSCLUPlusNandProv y z → EqMSCLUPlusNandProv x z
  | neg_congr {x₁ x₂ : SCLNandUTerm A V} :
      EqMSCLUPlusNandProv x₁ x₂ → EqMSCLUPlusNandProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : SCLNandUTerm A V} :
      EqMSCLUPlusNandProv x₁ x₂ → EqMSCLUPlusNandProv y₁ y₂ →
      EqMSCLUPlusNandProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : SCLNandUTerm A V} :
      EqMSCLUPlusNandProv x₁ x₂ → EqMSCLUPlusNandProv y₁ y₂ →
      EqMSCLUPlusNandProv (.lor x₁ y₁) (.lor x₂ y₂)
  | lnand_congr {x₁ x₂ y₁ y₂ : SCLNandUTerm A V} :
      EqMSCLUPlusNandProv x₁ x₂ → EqMSCLUPlusNandProv y₁ y₂ →
      EqMSCLUPlusNandProv (.lnand x₁ y₁) (.lnand x₂ y₂)

private def evalSCLNandInSCLNandU {A : Type u} {V : Type v} :
    SCLNandTerm (SCLNandUTerm A V) PEmpty.{1} → SCLNandUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom t => t
  | .var x => PEmpty.elim x
  | .neg p => .neg (evalSCLNandInSCLNandU p)
  | .land p q => .land (evalSCLNandInSCLNandU p) (evalSCLNandInSCLNandU q)
  | .lor p q => .lor (evalSCLNandInSCLNandU p) (evalSCLNandInSCLNandU q)
  | .lnand p q => .lnand (evalSCLNandInSCLNandU p) (evalSCLNandInSCLNandU q)

private theorem liftNandPlusDefs_to_U {A : Type u} {V : Type v}
    {s t : SCLNandTerm (SCLNandUTerm A V) PEmpty.{1}} (h : NandPlusDefsProv s t) :
    NandUPlusDefsProv (evalSCLNandInSCLNandU s) (evalSCLNandInSCLNandU t) := by
  induction h with
  | n1 => exact .n1
  | n2 => exact .n2 _ _
  | n3 => exact .n3 _ _ _
  | defNeg => exact .defNeg _
  | defAnd => exact .defAnd _ _
  | defOr => exact .defOr _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | lnand_congr _ _ ih₁ ih₂ => exact .lnand_congr ih₁ ih₂

/-- Theorem 7.1(1):
$\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}} \cup \{\text{(1l)}, \text{(2l)}, \text{(3l)}\}
\vdash \mathrm{EqMSCL}^{\mathsf{U}}$. -/
theorem eqMSCLU_of_nandUPlusDefs {A : Type u} {V : Type v} {s t : SCLUTerm A V}
    (h : EqMSCLUProv s t) : NandUPlusDefsProv s.toSCLNandU t.toSCLNandU := by
  induction h with
  | neg =>
    exact liftNandPlusDefs_to_U (eqMSCL_of_nandPlusDefs (A := SCLNandUTerm A V) (V := PEmpty.{1})
      .neg)
  | or x y =>
    exact liftNandPlusDefs_to_U (eqMSCL_of_nandPlusDefs (.or (.atom x.toSCLNandU)
      (.atom y.toSCLNandU)))
  | tand x =>
    exact liftNandPlusDefs_to_U (eqMSCL_of_nandPlusDefs (.tand (.atom x.toSCLNandU)))
  | abs x y =>
    exact liftNandPlusDefs_to_U (eqMSCL_of_nandPlusDefs (.abs (.atom x.toSCLNandU)
      (.atom y.toSCLNandU)))
  | mem x y z =>
    exact liftNandPlusDefs_to_U (eqMSCL_of_nandPlusDefs (.mem (.atom x.toSCLNandU)
      (.atom y.toSCLNandU) (.atom z.toSCLNandU)))
  | und =>
    exact .trans (.defNeg .und) (.nu .tr)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂

/-- Translating `EqMSCLNandUProv` into `EqMSCLUProv` via `toSCLU`. -/
theorem eqMSCLU_of_eqMSCLNandU {A : Type u} {V : Type v} {s t : NandUTerm A V}
    (h : EqMSCLNandUProv s t) : EqMSCLUProv s.toSCLU t.toSCLU := by
  induction h with
  | n1 =>
    exact liftEqMSCL_to_eqMSCLU
      (eqMSCL_of_eqMSCLNand (A := SCLUTerm A V) (V := PEmpty.{1}) (.n1 trivial))
  | n2 _ x y =>
    exact liftEqMSCL_to_eqMSCLU
      (eqMSCL_of_eqMSCLNand (.n2 trivial (.atom x.toSCLU) (.atom y.toSCLU)))
  | n3 _ x y z =>
    exact liftEqMSCL_to_eqMSCLU
      (eqMSCL_of_eqMSCLNand (.n3 trivial (.atom x.toSCLU) (.atom y.toSCLU) (.atom z.toSCLU)))
  | nu _ x =>
    exact .trans (.neg_congr (eqMSCLU_und_land x.toSCLU)) .und
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | lnand_congr _ _ ih₁ ih₂ => exact .neg_congr (.land_congr ih₁ ih₂)

/-- Theorem 7.1(2):
$\mathrm{EqMSCL}^{\mathsf{U}} \cup \{x \uparrow_\ell y = \neg(x \land_\ell y)\} \vdash
\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$. -/
theorem eqMSCLNandU_of_eqMSCLUPlusNand {A : Type u} {V : Type v} {s t : NandUTerm A V}
    (h : EqMSCLNandUProv s t) : EqMSCLUPlusNandProv s.toSCLNandU t.toSCLNandU := by
  have hconv : ∀ u : NandUTerm A V, EqMSCLUPlusNandProv u.toSCLNandU u.toSCLU.toSCLNandU := by
    intro u
    induction u with
    | tr | fa | und | atom _ | var _ => exact .refl _
    | lnand p q ihp ihq => exact .trans (.defNand _ _) (.neg_congr (.land_congr ihp ihq))
  have hlift : ∀ {p q : SCLUTerm A V}, EqMSCLUProv p q →
      EqMSCLUPlusNandProv p.toSCLNandU q.toSCLNandU := by
    intro p q hpq
    induction hpq with
    | neg => exact .neg
    | or => exact .or _ _
    | tand => exact .tand _
    | abs => exact .abs _ _
    | mem => exact .mem _ _ _
    | und => exact .und
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | neg_congr _ ih => exact .neg_congr ih
    | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
    | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  exact .trans (hconv s) (.trans (hlift (eqMSCLU_of_eqMSCLNandU h)) (.symm (hconv t)))

/-! #### Finite Models and Theorem 7.1(3): Independence of
$\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$ -/

/-- Algebraic structure for the three-valued $\ell\mathrm{NAND}$ signature
$\{\mathsf{T}, \mathsf{F}, \mathsf{U}, \uparrow_\ell\}$. -/
@[ext] structure NandUModel (M : Type w) where
  /-- Interpretation of $\mathsf{T}$. -/
  tr : M
  /-- Interpretation of $\mathsf{F}$. -/
  fa : M
  /-- Interpretation of $\mathsf{U}$. -/
  und : M
  /-- Interpretation of $\uparrow_\ell$. -/
  lnand : M → M → M

/-- Evaluation of a `NandUTerm` in a `NandUModel`. -/
@[expose] def NandUModel.eval {M : Type w} {A : Type u} {V : Type v}
    (m : NandUModel M) (envA : A → M) (envV : V → M) : NandUTerm A V → M
  | .tr => m.tr
  | .fa => m.fa
  | .und => m.und
  | .atom a => envA a
  | .var x => envV x
  | .lnand p q => m.lnand (m.eval envA envV p) (m.eval envA envV q)

/-- Validity of a `NandUAxiom` in a `NandUModel`. -/
@[expose] def NandUModel.Satisfies {M : Type w} (m : NandUModel M) : NandUAxiom → Prop
  | .n1 => m.fa = m.lnand m.tr m.tr
  | .n2 => ∀ x y : M, m.lnand (m.lnand m.tr x) (m.lnand x y) = x
  | .n3 => ∀ x y z : M,
      m.lnand (m.lnand x (m.lnand y m.tr)) z =
        m.lnand (m.lnand (m.lnand x (m.lnand (m.lnand y z) m.tr))
          (m.lnand (m.lnand x m.tr) z)) m.tr
  | .nu => ∀ x : M, m.lnand m.und x = m.und

/-- Soundness of `EqMSCLNandUProvFrom` with respect to `NandUModel`. -/
theorem NandUModel.sound {M : Type w} {A : Type u} {V : Type v}
    (m : NandUModel M) {ax : NandUAxiom → Prop} (hm : ∀ a, ax a → m.Satisfies a)
    (envA : A → M) (envV : V → M) {s t : NandUTerm A V}
    (h : EqMSCLNandUProvFrom ax s t) : m.eval envA envV s = m.eval envA envV t := by
  induction h with
  | n1 ha => exact hm .n1 ha
  | n2 ha _ _ => exact hm .n2 ha _ _
  | n3 ha _ _ _ => exact hm .n3 ha _ _ _
  | nu ha _ => exact hm .nu ha _
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | lnand_congr _ _ ih₁ ih₂ => simp [NandUModel.eval, ih₁, ih₂]

private def nandUModelN1 : NandUModel (Fin 3) where
  tr := 0
  fa := 0
  und := 2
  lnand x y := match x, y with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2
    | 1, _ => 0
    | 2, _ => 2

private def nandUModelN2 : NandUModel (Fin 2) where
  tr := 0
  fa := 0
  und := 0
  lnand _ _ := 0

private def nandUModelN3 : NandUModel (Fin 3) where
  tr := 0
  fa := 0
  und := 2
  lnand x y := match x, y with
    | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1
    | 1, _ => 2
    | 2, _ => 2

private def nandUModelNU : NandUModel (Fin 3) where
  tr := 0
  fa := 1
  und := 0
  lnand x y := match x, y with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2
    | 1, _ => 0
    | 2, _ => 2

/-- Theorem 7.1(3): the four axioms `N1`, `N2`, `N3`, `NU` of
$\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$ in Tables 5 and 6 are independent. -/
theorem eqMSCLNandU_independent :
    (¬EqMSCLNandUProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .n1) .fa (.lnand .tr .tr)) ∧
    (¬EqMSCLNandUProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .n2)
      (.lnand (.lnand .tr (.var 0)) (.lnand (.var 0) (.var 1))) (.var 0)) ∧
    (¬EqMSCLNandUProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .n3)
      (.lnand (.lnand (.var 0) (NandUTerm.var 1).prime) (.var 2))
      (NandUTerm.lnand (.lnand (.var 0) (NandUTerm.lnand (.var 1) (.var 2)).prime)
        (.lnand (NandUTerm.var 0).prime (.var 2))).prime) ∧
    (¬EqMSCLNandUProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .nu)
      (.lnand .und (.var 0)) .und) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hm : ∀ a : NandUAxiom, a ≠ .n1 → nandUModelN1.Satisfies a := by
      rintro (_ | _ | _ | _) ha
      · exact (ha rfl).elim
      · dsimp [NandUModel.Satisfies, nandUModelN1]; decide
      · dsimp [NandUModel.Satisfies, nandUModelN1]; decide
      · dsimp [NandUModel.Satisfies, nandUModelN1]; decide
    have he := nandUModelN1.sound hm PEmpty.elim (fun _ ↦ 0) h
    revert he; decide
  · intro h
    have hm : ∀ a : NandUAxiom, a ≠ .n2 → nandUModelN2.Satisfies a := by
      rintro (_ | _ | _ | _) ha
      · rfl
      · exact (ha rfl).elim
      · dsimp [NandUModel.Satisfies, nandUModelN2]; decide
      · dsimp [NandUModel.Satisfies, nandUModelN2]; decide
    have he := nandUModelN2.sound hm PEmpty.elim (fun i ↦ if i = 0 then 1 else 0) h
    revert he; decide
  · intro h
    have hm : ∀ a : NandUAxiom, a ≠ .n3 → nandUModelN3.Satisfies a := by
      rintro (_ | _ | _ | _) ha
      · rfl
      · dsimp [NandUModel.Satisfies, nandUModelN3]; decide
      · exact (ha rfl).elim
      · dsimp [NandUModel.Satisfies, nandUModelN3]; decide
    have he := nandUModelN3.sound hm PEmpty.elim (fun i ↦ if i = 2 then 2 else 0) h
    revert he; decide
  · intro h
    have hm : ∀ a : NandUAxiom, a ≠ .nu → nandUModelNU.Satisfies a := by
      rintro (_ | _ | _ | _) ha
      · rfl
      · dsimp [NandUModel.Satisfies, nandUModelNU]; decide
      · dsimp [NandUModel.Satisfies, nandUModelNU]; decide
      · exact (ha rfl).elim
    have he := nandUModelNU.sound hm PEmpty.elim (fun _ ↦ 0) h
    revert he; decide

/-! ### Definitions 7.2–7.3, Lemma 7.4, Theorem 7.5, and $\mathrm{MBF}^{\mathsf{U}} \simeq
\mathrm{MF}^{\mathsf{U}}$ -/

/-- Tree representation of $\mathsf{U}$-Nand basic forms over atoms `A`
(Definition 7.2, ). -/
inductive MUNBF (A : Type u) : Type u
  | tr : MUNBF A
  | fa : MUNBF A
  | und : MUNBF A
  | branch : A → MUNBF A → MUNBF A → MUNBF A
  deriving DecidableEq

/-- Interpreting a `MUNBF` tree as a closed three-valued $\ell\mathrm{NAND}$ term:
`branch a P Q` represents $(a \uparrow_\ell P) \uparrow_\ell (a' \uparrow_\ell Q)$
(Definition 7.2). -/
@[expose] def MUNBF.toNandU {A : Type u} : MUNBF A → ClosedNandUTerm A
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .branch a p q =>
      .lnand (.lnand (.atom a) p.toNandU) (.lnand (NandUTerm.atom a).prime q.toNandU)

/-- Atom occurrence predicate on `MUNBF`. -/
@[expose] def MUNBF.occurs {A : Type u} (a : A) : MUNBF A → Prop
  | .tr => False
  | .fa => False
  | .und => False
  | .branch b p q => b = a ∨ p.occurs a ∨ q.occurs a

/-- Memorising $\mathsf{U}$-Nand basic forms $\mathrm{MF}_A^{\mathsf{U}}$
(Definition 7.2, ): $\mathsf{T}, \mathsf{F}, \mathsf{U}$ are in
$\mathrm{MF}_A^{\mathsf{U}}$, and $(a \uparrow_\ell P) \uparrow_\ell (a' \uparrow_\ell Q)
\in \mathrm{MF}_A^{\mathsf{U}}$ when $P, Q \in \mathrm{MF}_A^{\mathsf{U}}$ do not contain
$a$. -/
inductive IsMUNBF {A : Type u} : MUNBF A → Prop
  | tr : IsMUNBF .tr
  | fa : IsMUNBF .fa
  | und : IsMUNBF .und
  | branch {p q : MUNBF A} (a : A) :
      IsMUNBF p → IsMUNBF q → ¬p.occurs a → ¬q.occurs a → IsMUNBF (.branch a p q)

/-- Function $\mathsf{T}_a^{\mathsf{U}} : \mathrm{MF}_A^{\mathsf{U}} \to
\mathrm{MF}_A^{\mathsf{U}}$ (Definition 7.3, ): removes occurrences of $a$
under the assumption that $a$ evaluates to $\mathsf{T}$. -/
@[expose] def MUNBF.trueRed {A : Type u} [DecidableEq A] (a : A) : MUNBF A → MUNBF A
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .branch b p q => if b = a then p else .branch b (p.trueRed a) (q.trueRed a)

/-- Function $\mathsf{F}_a^{\mathsf{U}} : \mathrm{MF}_A^{\mathsf{U}} \to
\mathrm{MF}_A^{\mathsf{U}}$ (Definition 7.3, ): removes occurrences of $a$
under the assumption that $a$ evaluates to $\mathsf{F}$. -/
@[expose] def MUNBF.falseRed {A : Type u} [DecidableEq A] (a : A) : MUNBF A → MUNBF A
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .branch b p q => if b = a then q else .branch b (p.falseRed a) (q.falseRed a)

private theorem MUNBF.occurs_of_occurs_trueRed {A : Type u} [DecidableEq A]
    {a c : A} {p : MUNBF A} (h : (p.trueRed a).occurs c) : p.occurs c := by
  induction p with
  | tr | fa | und => exact h
  | branch b p₁ p₂ ih₁ ih₂ =>
    simp only [MUNBF.trueRed] at h
    split at h
    · exact Or.inr (Or.inl h)
    · rcases h with rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ih₁ h1))
      · exact Or.inr (Or.inr (ih₂ h2))

private theorem MUNBF.occurs_of_occurs_falseRed {A : Type u} [DecidableEq A]
    {a c : A} {p : MUNBF A} (h : (p.falseRed a).occurs c) : p.occurs c := by
  induction p with
  | tr | fa | und => exact h
  | branch b p₁ p₂ ih₁ ih₂ =>
    simp only [MUNBF.falseRed] at h
    split at h
    · exact Or.inr (Or.inr h)
    · rcases h with rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ih₁ h1))
      · exact Or.inr (Or.inr (ih₂ h2))

/-- For $P \in \mathrm{MF}_A^{\mathsf{U}}$, $\mathsf{T}_a^{\mathsf{U}}(P) \in
\mathrm{MF}_A^{\mathsf{U}}$ and does not contain $a$ (Definition 7.3). -/
theorem MUNBF.isMUNBF_trueRed {A : Type u} [DecidableEq A] (a : A) {p : MUNBF A}
    (hp : IsMUNBF p) : IsMUNBF (p.trueRed a) ∧ ¬(p.trueRed a).occurs a := by
  induction hp with
  | tr => exact ⟨.tr, id⟩
  | fa => exact ⟨.fa, id⟩
  | und => exact ⟨.und, id⟩
  | @branch p₁ p₂ b hp₁ hp₂ hnb₁ hnb₂ ih₁ ih₂ =>
    simp only [MUNBF.trueRed]
    split
    · rename_i hba
      subst hba
      exact ⟨hp₁, hnb₁⟩
    · rename_i hne
      refine ⟨.branch b ih₁.1 ih₂.1 (fun h ↦ hnb₁ (MUNBF.occurs_of_occurs_trueRed h))
        (fun h ↦ hnb₂ (MUNBF.occurs_of_occurs_trueRed h)), ?_⟩
      simp only [MUNBF.occurs, not_or]
      exact ⟨hne, ih₁.2, ih₂.2⟩

/-- For $P \in \mathrm{MF}_A^{\mathsf{U}}$, $\mathsf{F}_a^{\mathsf{U}}(P) \in
\mathrm{MF}_A^{\mathsf{U}}$ and does not contain $a$ (Definition 7.3). -/
theorem MUNBF.isMUNBF_falseRed {A : Type u} [DecidableEq A] (a : A) {p : MUNBF A}
    (hp : IsMUNBF p) : IsMUNBF (p.falseRed a) ∧ ¬(p.falseRed a).occurs a := by
  induction hp with
  | tr => exact ⟨.tr, id⟩
  | fa => exact ⟨.fa, id⟩
  | und => exact ⟨.und, id⟩
  | @branch p₁ p₂ b hp₁ hp₂ hnb₁ hnb₂ ih₁ ih₂ =>
    simp only [MUNBF.falseRed]
    split
    · rename_i hba
      subst hba
      exact ⟨hp₂, hnb₂⟩
    · rename_i hne
      refine ⟨.branch b ih₁.1 ih₂.1 (fun h ↦ hnb₁ (MUNBF.occurs_of_occurs_falseRed h))
        (fun h ↦ hnb₂ (MUNBF.occurs_of_occurs_falseRed h)), ?_⟩
      simp only [MUNBF.occurs, not_or]
      exact ⟨hne, ih₁.2, ih₂.2⟩

private theorem MUNBF.trueRed_of_not_occurs {A : Type u} [DecidableEq A]
    {a : A} {p : MUNBF A} (h : ¬p.occurs a) : p.trueRed a = p := by
  induction p with
  | tr | fa | und => rfl
  | branch b p₁ p₂ ih₁ ih₂ =>
    simp only [MUNBF.occurs, not_or] at h
    simp only [MUNBF.trueRed, h.1, ↓reduceIte, ih₁ h.2.1, ih₂ h.2.2]

private theorem MUNBF.falseRed_of_not_occurs {A : Type u} [DecidableEq A]
    {a : A} {p : MUNBF A} (h : ¬p.occurs a) : p.falseRed a = p := by
  induction p with
  | tr | fa | und => rfl
  | branch b p₁ p₂ ih₁ ih₂ =>
    simp only [MUNBF.occurs, not_or] at h
    simp only [MUNBF.falseRed, h.1, ↓reduceIte, ih₁ h.2.1, ih₂ h.2.2]

/-- Lemma 7.4(1): for all $a \in A$ and $P \in \mathrm{MF}_A^{\mathsf{U}}$,
$\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}} \vdash a \uparrow_\ell P =
a \uparrow_\ell \mathsf{T}_a^{\mathsf{U}}(P)$ and
$a \uparrow_\ell P' = a \uparrow_\ell \mathsf{T}_a^{\mathsf{U}}(P)'$. -/
theorem eqMSCLNandU_trueRed {A : Type u} [DecidableEq A] (a : A) {p : MUNBF A}
    (hp : IsMUNBF p) :
    EqMSCLNandUProv (.lnand (.atom a) p.toNandU) (.lnand (.atom a) (p.trueRed a).toNandU) ∧
    EqMSCLNandUProv (.lnand (.atom a) p.toNandU.prime)
      (.lnand (.atom a) (p.trueRed a).toNandU.prime) := by
  have hb4 : ∀ x y z : ClosedNandUTerm A,
      EqMSCLNandUProv (.lnand x (.lnand (.lnand x y) (.lnand x.prime z))) (.lnand x y) :=
    fun x y z ↦ liftNand_to_nandU (eqMSCLNand_b4 (.atom x) (.atom y) (.atom z))
  have hchar : ∀ x y z : ClosedNandUTerm A,
      EqMSCLNandUProv (NandUTerm.lnand (.lnand x y) (.lnand x.prime z)).prime
        (.lnand (.lnand x y.prime) (.lnand x.prime z.prime)) :=
    fun x y z ↦ liftNand_to_nandU (eqMSCLNand_char (.atom x) (.atom y) (.atom z))
  have hb5 : ∀ x y z w : ClosedNandUTerm A,
      EqMSCLNandUProv (.lnand x (.lnand (.lnand y z) (.lnand y.prime w)))
        (.lnand x (.lnand (.lnand y (.lnand x z.prime)) (.lnand y.prime (.lnand x w.prime)))) :=
    fun x y z w ↦ liftNand_to_nandU (eqMSCLNand_b5 (.atom x) (.atom y) (.atom z) (.atom w))
  have hpp : ∀ x : ClosedNandUTerm A, EqMSCLNandUProv x.prime.prime x :=
    fun x ↦ liftNand_to_nandU (eqMSCLNand_prime_prime (.atom x))
  induction hp with
  | tr | fa | und => exact ⟨.refl _, .refl _⟩
  | @branch p₁ p₂ b _ _ hnb₁ _ ih₁ ih₂ =>
    simp only [MUNBF.trueRed]
    split
    · rename_i hba
      subst hba
      have h1 : EqMSCLNandUProv (.lnand (.atom b) (MUNBF.branch b p₁ p₂).toNandU)
          (.lnand (.atom b) p₁.toNandU) :=
        hb4 (.atom b) p₁.toNandU p₂.toNandU
      have h2 : EqMSCLNandUProv (.lnand (.atom b) (MUNBF.branch b p₁ p₂).toNandU.prime)
          (.lnand (.atom b) p₁.toNandU.prime) :=
        .trans (.lnand_congr (.refl _) (hchar (.atom b) p₁.toNandU p₂.toNandU))
          (hb4 (.atom b) p₁.toNandU.prime p₂.toNandU.prime)
      exact ⟨h1, h2⟩
    · have h1 : EqMSCLNandUProv (.lnand (.atom a) (MUNBF.branch b p₁ p₂).toNandU)
          (.lnand (.atom a) (MUNBF.branch b (p₁.trueRed a) (p₂.trueRed a)).toNandU) :=
        .trans (hb5 (.atom a) (.atom b) p₁.toNandU p₂.toNandU) <|
        .trans (.lnand_congr (.refl _) (.lnand_congr (.lnand_congr (.refl _) ih₁.2)
          (.lnand_congr (.refl _) ih₂.2)))
          (.symm (hb5 (.atom a) (.atom b) (p₁.trueRed a).toNandU (p₂.trueRed a).toNandU))
      have h2 : EqMSCLNandUProv (.lnand (.atom a) (MUNBF.branch b p₁ p₂).toNandU.prime)
          (.lnand (.atom a) (MUNBF.branch b (p₁.trueRed a) (p₂.trueRed a)).toNandU.prime) :=
        .trans (.lnand_congr (.refl _) (hchar (.atom b) p₁.toNandU p₂.toNandU)) <|
        .trans (hb5 (.atom a) (.atom b) p₁.toNandU.prime p₂.toNandU.prime) <|
        .trans (.lnand_congr (.refl _) (.lnand_congr
          (.lnand_congr (.refl _) (.trans (.lnand_congr (.refl _) (hpp _))
            (.trans ih₁.1 (.lnand_congr (.refl _) (.symm (hpp _))))))
          (.lnand_congr (.refl _) (.trans (.lnand_congr (.refl _) (hpp _))
            (.trans ih₂.1 (.lnand_congr (.refl _) (.symm (hpp _)))))))) <|
        .trans (.symm (hb5 (.atom a) (.atom b) (p₁.trueRed a).toNandU.prime
          (p₂.trueRed a).toNandU.prime))
          (.lnand_congr (.refl _) (.symm (hchar (.atom b) (p₁.trueRed a).toNandU
            (p₂.trueRed a).toNandU)))
      exact ⟨h1, h2⟩

/-- Lemma 7.4(2): for all $a \in A$ and $P \in \mathrm{MF}_A^{\mathsf{U}}$,
$\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}} \vdash a' \uparrow_\ell P =
a' \uparrow_\ell \mathsf{F}_a^{\mathsf{U}}(P)$ and
$a' \uparrow_\ell P' = a' \uparrow_\ell \mathsf{F}_a^{\mathsf{U}}(P)'$. -/
theorem eqMSCLNandU_falseRed {A : Type u} [DecidableEq A] (a : A) {p : MUNBF A}
    (hp : IsMUNBF p) :
    EqMSCLNandUProv (.lnand (NandUTerm.atom a).prime p.toNandU)
      (.lnand (NandUTerm.atom a).prime (p.falseRed a).toNandU) ∧
    EqMSCLNandUProv (.lnand (NandUTerm.atom a).prime p.toNandU.prime)
      (.lnand (NandUTerm.atom a).prime (p.falseRed a).toNandU.prime) := by
  have hpp : ∀ x : ClosedNandUTerm A, EqMSCLNandUProv x.prime.prime x :=
    fun x ↦ liftNand_to_nandU (eqMSCLNand_prime_prime (.atom x))
  have hb4' : ∀ x y z : ClosedNandUTerm A,
      EqMSCLNandUProv (.lnand x.prime (.lnand (.lnand x y) (.lnand x.prime z)))
        (.lnand x.prime z) := fun x y z ↦
    .trans (.lnand_congr (.refl _) (.lnand_congr (.lnand_congr (.symm (hpp x)) (.refl _))
      (.refl _))) (liftNand_to_nandU (eqMSCLNand_b4_alt (.atom x.prime) (.atom y) (.atom z)))
  have hchar : ∀ x y z : ClosedNandUTerm A,
      EqMSCLNandUProv (NandUTerm.lnand (.lnand x y) (.lnand x.prime z)).prime
        (.lnand (.lnand x y.prime) (.lnand x.prime z.prime)) :=
    fun x y z ↦ liftNand_to_nandU (eqMSCLNand_char (.atom x) (.atom y) (.atom z))
  have hb5 : ∀ x y z w : ClosedNandUTerm A,
      EqMSCLNandUProv (.lnand x (.lnand (.lnand y z) (.lnand y.prime w)))
        (.lnand x (.lnand (.lnand y (.lnand x z.prime)) (.lnand y.prime (.lnand x w.prime)))) :=
    fun x y z w ↦ liftNand_to_nandU (eqMSCLNand_b5 (.atom x) (.atom y) (.atom z) (.atom w))
  induction hp with
  | tr | fa | und => exact ⟨.refl _, .refl _⟩
  | @branch p₁ p₂ b _ _ _ _ ih₁ ih₂ =>
    simp only [MUNBF.falseRed]
    split
    · rename_i hba
      subst hba
      have h1 : EqMSCLNandUProv
          (.lnand (NandUTerm.atom b).prime (MUNBF.branch b p₁ p₂).toNandU)
          (.lnand (NandUTerm.atom b).prime p₂.toNandU) :=
        hb4' (.atom b) p₁.toNandU p₂.toNandU
      have h2 : EqMSCLNandUProv
          (.lnand (NandUTerm.atom b).prime (MUNBF.branch b p₁ p₂).toNandU.prime)
          (.lnand (NandUTerm.atom b).prime p₂.toNandU.prime) :=
        .trans (.lnand_congr (.refl _) (hchar (.atom b) p₁.toNandU p₂.toNandU))
          (hb4' (.atom b) p₁.toNandU.prime p₂.toNandU.prime)
      exact ⟨h1, h2⟩
    · have h1 : EqMSCLNandUProv
          (.lnand (NandUTerm.atom a).prime (MUNBF.branch b p₁ p₂).toNandU)
          (.lnand (NandUTerm.atom a).prime
            (MUNBF.branch b (p₁.falseRed a) (p₂.falseRed a)).toNandU) :=
        .trans (hb5 (NandUTerm.atom a).prime (.atom b) p₁.toNandU p₂.toNandU) <|
        .trans (.lnand_congr (.refl _) (.lnand_congr (.lnand_congr (.refl _) ih₁.2)
          (.lnand_congr (.refl _) ih₂.2)))
          (.symm (hb5 (NandUTerm.atom a).prime (.atom b) (p₁.falseRed a).toNandU
            (p₂.falseRed a).toNandU))
      have h2 : EqMSCLNandUProv
          (.lnand (NandUTerm.atom a).prime (MUNBF.branch b p₁ p₂).toNandU.prime)
          (.lnand (NandUTerm.atom a).prime
            (MUNBF.branch b (p₁.falseRed a) (p₂.falseRed a)).toNandU.prime) :=
        .trans (.lnand_congr (.refl _) (hchar (.atom b) p₁.toNandU p₂.toNandU)) <|
        .trans (hb5 (NandUTerm.atom a).prime (.atom b) p₁.toNandU.prime p₂.toNandU.prime) <|
        .trans (.lnand_congr (.refl _) (.lnand_congr
          (.lnand_congr (.refl _) (.trans (.lnand_congr (.refl _) (hpp _))
            (.trans ih₁.1 (.lnand_congr (.refl _) (.symm (hpp _))))))
          (.lnand_congr (.refl _) (.trans (.lnand_congr (.refl _) (hpp _))
            (.trans ih₂.1 (.lnand_congr (.refl _) (.symm (hpp _)))))))) <|
        .trans (.symm (hb5 (NandUTerm.atom a).prime (.atom b) (p₁.falseRed a).toNandU.prime
          (p₂.falseRed a).toNandU.prime))
          (.lnand_congr (.refl _) (.symm (hchar (.atom b) (p₁.falseRed a).toNandU
            (p₂.falseRed a).toNandU)))
      exact ⟨h1, h2⟩

private theorem exists_munbf_tr_lnand {A : Type u} {q : MUNBF A} (hq : IsMUNBF q) :
    ∃ r : MUNBF A, IsMUNBF r ∧ (∀ c, r.occurs c → q.occurs c) ∧
      EqMSCLNandUProv (.lnand .tr q.toNandU) r.toNandU := by
  have heq16 : ∀ x : ClosedNandUTerm A, EqMSCLNandUProv (.lnand .tr x) x.prime :=
    fun x ↦ liftNand_to_nandU (eqMSCLNand_tr_lnand (.atom x))
  have hb1 : ∀ x y z v : ClosedNandUTerm A,
      EqMSCLNandUProv (.lnand (.lnand (.lnand x y) (.lnand x.prime z)) v)
        (.lnand (.lnand x (.lnand y v)) (.lnand x.prime (.lnand z v))) :=
    fun x y z v ↦ liftNand_to_nandU (eqMSCLNand_b1 (.atom x) (.atom y) (.atom z) (.atom v))
  induction hq with
  | tr => exact ⟨.fa, .fa, fun _ h ↦ h, .symm (.n1 trivial)⟩
  | fa =>
    exact ⟨.tr, .tr, fun _ h ↦ h,
      .trans (heq16 .fa) (liftNand_to_nandU eqMSCLNand_prime_fa)⟩
  | und =>
    exact ⟨.und, .und, fun _ h ↦ h, .trans (heq16 .und) (.nu trivial .tr)⟩
  | @branch q₁ q₂ a _ _ hna₁ hna₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨r₁, hr₁, hocc₁, heq₁⟩
    rcases ih₂ with ⟨r₂, hr₂, hocc₂, heq₂⟩
    refine ⟨.branch a r₁ r₂,
      .branch a hr₁ hr₂ (fun h ↦ hna₁ (hocc₁ a h)) (fun h ↦ hna₂ (hocc₂ a h)), ?_, ?_⟩
    · intro c hc
      rcases hc with rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hocc₁ c h1))
      · exact Or.inr (Or.inr (hocc₂ c h2))
    · exact .trans (heq16 _) <|
        .trans (hb1 (.atom a) q₁.toNandU q₂.toNandU .tr) <|
        .lnand_congr (.lnand_congr (.refl _) (.trans (.symm (heq16 q₁.toNandU)) heq₁))
          (.lnand_congr (.refl _) (.trans (.symm (heq16 q₂.toNandU)) heq₂))

private theorem exists_munbf_lnand {A : Type u} {p q : MUNBF A}
    (hp : IsMUNBF p) (hq : IsMUNBF q) :
    ∃ r : MUNBF A, IsMUNBF r ∧ EqMSCLNandUProv (.lnand p.toNandU q.toNandU) r.toNandU := by
  classical
  have hb1 : ∀ x y z v : ClosedNandUTerm A,
      EqMSCLNandUProv (.lnand (.lnand (.lnand x y) (.lnand x.prime z)) v)
        (.lnand (.lnand x (.lnand y v)) (.lnand x.prime (.lnand z v))) :=
    fun x y z v ↦ liftNand_to_nandU (eqMSCLNand_b1 (.atom x) (.atom y) (.atom z) (.atom v))
  have hb2 : ∀ x : ClosedNandUTerm A, EqMSCLNandUProv (.lnand .fa x) .tr :=
    fun x ↦ liftNand_to_nandU (eqMSCLNand_b2 (.atom x))
  induction hp with
  | tr =>
    rcases exists_munbf_tr_lnand hq with ⟨r, hr, _, heq⟩
    exact ⟨r, hr, heq⟩
  | fa => exact ⟨.tr, .tr, hb2 q.toNandU⟩
  | und => exact ⟨.und, .und, .nu trivial q.toNandU⟩
  | @branch p₁ p₂ a _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨r₁, hr₁, heq₁⟩
    rcases ih₂ with ⟨r₂, hr₂, heq₂⟩
    have htr := MUNBF.isMUNBF_trueRed a hr₁
    have hfa := MUNBF.isMUNBF_falseRed a hr₂
    refine ⟨.branch a (r₁.trueRed a) (r₂.falseRed a),
      .branch a htr.1 hfa.1 htr.2 hfa.2, ?_⟩
    exact .trans (hb1 (.atom a) p₁.toNandU p₂.toNandU q.toNandU) <|
      .lnand_congr
        (.trans (.lnand_congr (.refl _) heq₁) (eqMSCLNandU_trueRed a hr₁).1)
        (.trans (.lnand_congr (.refl _) heq₂) (eqMSCLNandU_falseRed a hr₂).1)

/-- Theorem 7.5: for each closed term $P$ constructed from
$\{\uparrow_\ell, \mathsf{T}, \mathsf{F}, \mathsf{U}, a \mid a \in A\}$, there exists
$Q \in \mathrm{MF}_A^{\mathsf{U}}$ such that
$\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}} \vdash P = Q$. -/
theorem exists_munbf_eqMSCLNandU {A : Type u} (p : ClosedNandUTerm A) :
    ∃ q : MUNBF A, IsMUNBF q ∧ EqMSCLNandUProv p q.toNandU := by
  induction p with
  | tr => exact ⟨.tr, .tr, .refl _⟩
  | fa => exact ⟨.fa, .fa, .refl _⟩
  | und => exact ⟨.und, .und, .refl _⟩
  | atom a =>
    exact ⟨.branch a .tr .fa, .branch a .tr .fa id id,
      .symm (liftNand_to_nandU (eqMSCLNand_b3 (.atom (.atom a : ClosedNandUTerm A))))⟩
  | var x => exact PEmpty.elim x
  | lnand p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨q₁, hq₁, heq₁⟩
    rcases ih₂ with ⟨q₂, hq₂, heq₂⟩
    rcases exists_munbf_lnand hq₁ hq₂ with ⟨r, hr, heqr⟩
    exact ⟨r, hr, .trans (.lnand_congr heq₁ heq₂) heqr⟩

/-! ### Bijection between $\mathrm{MBF}_A^{\mathsf{U}}$ and $\mathrm{MF}_A^{\mathsf{U}}$ -/

/-- The map $f : \mathrm{MBF}_A^{\mathsf{U}} \to \mathrm{MF}_A^{\mathsf{U}}$ (Section 7). -/
@[expose] def BasicFormU.toMUNBF {A : Type u} : BasicFormU A → MUNBF A
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .cond p a q => .branch a p.toMUNBF q.toMUNBF

/-- The map $g : \mathrm{MF}_A^{\mathsf{U}} \to \mathrm{MBF}_A^{\mathsf{U}}$ (Section 7). -/
@[expose] def MUNBF.toBasicFormU {A : Type u} : MUNBF A → BasicFormU A
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .branch a p q => .cond p.toBasicFormU a q.toBasicFormU

/-- Section 7: $g \circ f = \mathrm{id}$ on `BasicFormU`. -/
@[simp] theorem BasicFormU.toBasicFormU_toMUNBF {A : Type u} (b : BasicFormU A) :
    b.toMUNBF.toBasicFormU = b := by
  induction b with
  | tr | fa | und => rfl
  | cond _ _ _ ih₁ ih₂ => simp [BasicFormU.toMUNBF, MUNBF.toBasicFormU, ih₁, ih₂]

/-- Section 7: $f \circ g = \mathrm{id}$ on `MUNBF`. -/
@[simp] theorem MUNBF.toMUNBF_toBasicFormU {A : Type u} (q : MUNBF A) :
    q.toBasicFormU.toMUNBF = q := by
  induction q with
  | tr | fa | und => rfl
  | branch _ _ _ ih₁ ih₂ => simp [BasicFormU.toMUNBF, MUNBF.toBasicFormU, ih₁, ih₂]

private theorem BasicFormU.occurs_toMUNBF {A : Type u} (a : A) (b : BasicFormU A) :
    b.toMUNBF.occurs a ↔ b.occurs a := by
  induction b with
  | tr | fa | und => exact Iff.rfl
  | cond _ _ _ ih₁ ih₂ =>
    simp [BasicFormU.toMUNBF, BasicFormU.occurs_cond, MUNBF.occurs, ih₁, ih₂]

private theorem MUNBF.occurs_toBasicFormU {A : Type u} (a : A) (q : MUNBF A) :
    q.toBasicFormU.occurs a ↔ q.occurs a := by
  induction q with
  | tr | fa | und => exact Iff.rfl
  | branch _ _ _ ih₁ ih₂ =>
    simp [MUNBF.toBasicFormU, BasicFormU.occurs_cond, MUNBF.occurs, ih₁, ih₂]

/-- $f$ maps $\mathrm{MBF}_A^{\mathsf{U}}$ into $\mathrm{MF}_A^{\mathsf{U}}$. -/
theorem BasicFormU.isMUNBF_toMUNBF {A : Type u} {b : BasicFormU A} (hb : IsMemBasicFormU b) :
    IsMUNBF b.toMUNBF := by
  induction hb with
  | tr => exact .tr
  | fa => exact .fa
  | und => exact .und
  | cond a _ _ h₁ h₂ ih₁ ih₂ =>
    exact .branch a ih₁ ih₂ (fun h ↦ h₁ ((BasicFormU.occurs_toMUNBF a _).mp h))
      (fun h ↦ h₂ ((BasicFormU.occurs_toMUNBF a _).mp h))

/-- $g$ maps $\mathrm{MF}_A^{\mathsf{U}}$ into $\mathrm{MBF}_A^{\mathsf{U}}$. -/
theorem MUNBF.isMemBasicFormU_toBasicFormU {A : Type u} {q : MUNBF A} (hq : IsMUNBF q) :
    IsMemBasicFormU q.toBasicFormU := by
  induction hq with
  | tr => exact .tr
  | fa => exact .fa
  | und => exact .und
  | branch a _ _ h₁ h₂ ih₁ ih₂ =>
    exact .cond a ih₁ ih₂ (fun h ↦ h₁ ((MUNBF.occurs_toBasicFormU a _).mp h))
      (fun h ↦ h₂ ((MUNBF.occurs_toBasicFormU a _).mp h))

/-! ### Completeness of $\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$ and
$\mathrm{EqMSCL}^{\mathsf{U}}$ -/

private def evalMixedU3 {A : Type u} {V : Type v} (x y z : MixedUTerm A V) :
    MixedUTerm PEmpty.{1} (Fin 3) → MixedUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => PEmpty.elim a
  | .var 0 => x
  | .var 1 => y
  | .var 2 => z
  | .cond p q r => .cond (evalMixedU3 x y z p) (evalMixedU3 x y z q) (evalMixedU3 x y z r)
  | .neg p => .neg (evalMixedU3 x y z p)
  | .land p q => .land (evalMixedU3 x y z p) (evalMixedU3 x y z q)
  | .lor p q => .lor (evalMixedU3 x y z p) (evalMixedU3 x y z q)

private theorem cpMemMixedU_of_mbf3 {A : Type u} {V : Type v}
    {p q : MixedUTerm PEmpty.{1} (Fin 3)}
    (h : mbfMixedU p.asClosed = mbfMixedU q.asClosed) (x y z : MixedUTerm A V) :
    CPMemMixedUProv (evalMixedU3 x y z p) (evalMixedU3 x y z q) := by
  have hpq : CPMemMixedUProv p q := (cpMemMixedUProv_iff_mbfMixedU_asClosed p q).mpr h
  clear h
  induction hpq with
  | cp1 => exact .cp1 _ _
  | cp2 => exact .cp2 _ _
  | cp3 => exact .cp3 _
  | cp4 => exact .cp4 _ _ _ _ _
  | cpmem => exact .cpmem _ _ _ _ _ _
  | cpU => exact .cpU _ _
  | negDef => exact .negDef _
  | andDef => exact .andDef _ _
  | orDef => exact .orDef _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₁ ih₂ ih₃
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂

/-- Soundness of $\mathrm{EqMSCL}^{\mathsf{U}}$ with respect to $\mathrm{MSCL}^{\mathsf{U}}$. -/
theorem msclUProv_of_eqMSCLUProv {A : Type u} {V : Type v} {s t : SCLUTerm A V}
    (h : EqMSCLUProv s t) : MSCLUProv s t := by
  induction h with
  | neg => exact .trans (.symm (.cp1 .fa .tr)) (.symm (.negDef .tr))
  | or => exact .orDef _ _
  | tand x => exact .trans (.andDef .tr _) (.cp1 _ .fa)
  | abs x y =>
    exact cpMemMixedU_of_mbf3
      (p := .land (.var 0) (.lor (.var 0) (.var 1))) (q := .var 0)
      (mbfMixedU_eq_of_mfEvalU rfl) x.toMixedU y.toMixedU .tr
  | mem x y z =>
    exact cpMemMixedU_of_mbf3
      (p := .land (.lor (.var 0) (.var 1)) (.var 2))
      (q := .lor (.land (.neg (.var 0)) (.land (.var 1) (.var 2)))
        (.land (.var 0) (.var 2))) (mbfMixedU_eq_of_mfEvalU rfl)
      x.toMixedU y.toMixedU z.toMixedU
  | und => exact .trans (.negDef .und) (.cpU .fa .tr)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂

/-- Soundness of `EqMSCLNandUProv` with respect to
$\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}(\neg, \land_\ell, \lor_\ell)$. -/
theorem cpMemMixedU_of_eqMSCLNandU {A : Type u} {V : Type v} {s t : NandUTerm A V}
    (h : EqMSCLNandUProv s t) : CPMemMixedUProv s.toMixedU t.toMixedU :=
  msclUProv_of_eqMSCLUProv (eqMSCLU_of_eqMSCLNandU h)

private theorem cpMemMixedU_munbf_eq_toBasicFormU {A : Type u} (q : MUNBF A) :
    CPMemMixedUProv q.toNandU.toMixedU q.toBasicFormU.toCPUTerm.toMixedU := by
  have hbranch : ∀ x y z : MixedUTerm A PEmpty.{1},
      CPMemMixedUProv
        (.neg (.land (.neg (.land x y)) (.neg (.land (.neg (.land x .tr)) z))))
        (.cond y x z) := fun x y z ↦
    cpMemMixedU_of_mbf3
      (p := .neg (.land (.neg (.land (.var 0) (.var 1)))
        (.neg (.land (.neg (.land (.var 0) .tr)) (.var 2)))))
      (q := .cond (.var 1) (.var 0) (.var 2)) (mbfMixedU_eq_of_mfEvalU rfl) x y z
  induction q with
  | tr | fa | und => exact .refl _
  | branch a p₁ p₂ ih₁ ih₂ =>
    exact .trans (hbranch (.atom a) p₁.toNandU.toMixedU p₂.toNandU.toMixedU)
      (.cond_congr ih₁ (.refl (.atom a)) ih₂)

/-- Closed completeness of $\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$. -/
theorem eqMSCLNandUProv_iff_cpMemMixedU_closed {A : Type u} (p q : ClosedNandUTerm A) :
    EqMSCLNandUProv p q ↔ CPMemMixedUProv p.toMixedU q.toMixedU := by
  classical
  constructor
  · exact cpMemMixedU_of_eqMSCLNandU
  · intro h
    rcases exists_munbf_eqMSCLNandU p with ⟨mp, hmp, hp⟩
    rcases exists_munbf_eqMSCLNandU q with ⟨mq, hmq, hq⟩
    have hcp : CPMemMixedUProv mp.toBasicFormU.toCPUTerm.toMixedU
        mq.toBasicFormU.toCPUTerm.toMixedU :=
      .trans (.symm (cpMemMixedU_munbf_eq_toBasicFormU mp)) <|
      .trans (.symm (cpMemMixedU_of_eqMSCLNandU hp)) <|
      .trans h <|
      .trans (cpMemMixedU_of_eqMSCLNandU hq) (cpMemMixedU_munbf_eq_toBasicFormU mq)
    have hmbf := (cpMemMixedUProv_iff_mbfMixedU _ _).mp hcp
    rw [mbfMixedU_of_isMemBasicFormU (MUNBF.isMemBasicFormU_toBasicFormU hmp),
      mbfMixedU_of_isMemBasicFormU (MUNBF.isMemBasicFormU_toBasicFormU hmq)] at hmbf
    have hmeq : mp = mq := by
      have := congrArg BasicFormU.toMUNBF hmbf
      simpa [MUNBF.toMUNBF_toBasicFormU] using this
    rw [hmeq] at hp
    exact .trans hp (.symm hq)

private def NandUTerm.asClosed {A : Type u} {V : Type v} :
    NandUTerm A V → ClosedNandUTerm (A ⊕ V)
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => .atom (.inl a)
  | .var x => .atom (.inr x)
  | .lnand p q => .lnand p.asClosed q.asClosed

private def NandUTerm.ofClosedSum {A : Type u} {V : Type v} :
    ClosedNandUTerm (A ⊕ V) → NandUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom (.inl a) => .atom a
  | .atom (.inr x) => .var x
  | .var x => PEmpty.elim x
  | .lnand p q => .lnand p.ofClosedSum q.ofClosedSum

private theorem NandUTerm.ofClosedSum_asClosed {A : Type u} {V : Type v} (p : NandUTerm A V) :
    p.asClosed.ofClosedSum = p := by
  induction p with
  | tr | fa | und | atom _ | var _ => rfl
  | lnand _ _ ih₁ ih₂ => simp [NandUTerm.asClosed, NandUTerm.ofClosedSum, ih₁, ih₂]

private theorem NandUTerm.toMixedU_asClosed {A : Type u} {V : Type v} (p : NandUTerm A V) :
    p.asClosed.toMixedU = p.toMixedU.asClosed := by
  induction p with
  | tr | fa | und | atom _ | var _ => rfl
  | lnand _ _ ih₁ ih₂ =>
    simp only [NandUTerm.asClosed, NandUTerm.toMixedU, NandUTerm.toSCLU, SCLUTerm.toMixedU,
      MixedUTerm.asClosed_neg, MixedUTerm.asClosed_land] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]

private theorem eqMSCLNandUProv_ofClosedSum {A : Type u} {V : Type v}
    {s t : ClosedNandUTerm (A ⊕ V)} (h : EqMSCLNandUProv s t) :
    EqMSCLNandUProv s.ofClosedSum t.ofClosedSum := by
  induction h with
  | n1 => exact .n1 trivial
  | n2 => exact .n2 trivial _ _
  | n3 => exact .n3 trivial _ _ _
  | nu => exact .nu trivial _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | lnand_congr _ _ ih₁ ih₂ => exact .lnand_congr ih₁ ih₂

/-- Soundness and completeness of $\mathrm{EqMSCL}_{\ell\mathrm{N}}^{\mathsf{U}}$ for all
(open or closed) terms over $\{\mathsf{T}, \mathsf{F}, \mathsf{U}, \uparrow_\ell\}$. -/
theorem eqMSCLNandUProv_iff_cpMemMixedU {A : Type u} {V : Type v} (s t : NandUTerm A V) :
    EqMSCLNandUProv s t ↔ CPMemMixedUProv s.toMixedU t.toMixedU := by
  classical
  constructor
  · exact cpMemMixedU_of_eqMSCLNandU
  · intro h
    have hcl : CPMemMixedUProv s.asClosed.toMixedU t.asClosed.toMixedU := by
      rw [NandUTerm.toMixedU_asClosed, NandUTerm.toMixedU_asClosed]
      exact (cpMemMixedUProv_iff_mbfMixedU _ _).mpr
        ((cpMemMixedUProv_iff_mbfMixedU_asClosed s.toMixedU t.toMixedU).mp h)
    have hn := (eqMSCLNandUProv_iff_cpMemMixedU_closed s.asClosed t.asClosed).mpr hcl
    simpa [NandUTerm.ofClosedSum_asClosed] using eqMSCLNandUProv_ofClosedSum hn

private theorem eqMSCLU_eq_toNandU_toSCLU {A : Type u} {V : Type v} (p : SCLUTerm A V) :
    EqMSCLUProv p p.toNandU.toSCLU := by
  have h1 : ∀ u : SCLUTerm A V, EqMSCLUProv (.neg u) (.neg (.land u .tr)) := fun u ↦
    .neg_congr (.symm (liftEqMSCL_to_eqMSCLU (eqMSCL_f5 (.atom u))))
  have h2 : ∀ u v : SCLUTerm A V,
      EqMSCLUProv (.land u v) (.neg (.land (.neg (.land u v)) .tr)) := fun u v ↦
    .trans (.symm (liftEqMSCL_to_eqMSCLU (eqMSCL_f3 (.atom (.land u v))))) (h1 _)
  have h3 : ∀ u v : SCLUTerm A V,
      EqMSCLUProv (.lor u v) (.neg (.land (.neg (.land u .tr)) (.neg (.land v .tr)))) :=
    fun u v ↦ .trans (.or u v) (.neg_congr (.land_congr (h1 u) (h1 v)))
  induction p with
  | tr | fa | und | atom _ | var _ => exact .refl _
  | neg p ih => exact .trans (.neg_congr ih) (h1 _)
  | land p q ihp ihq => exact .trans (.land_congr ihp ihq) (h2 _ _)
  | lor p q ihp ihq => exact .trans (.lor_congr ihp ihq) (h3 _ _)

/-- Section 7: completeness of $\mathrm{EqMSCL}^{\mathsf{U}}$ for $\mathrm{MSCL}^{\mathsf{U}}$:
for all terms $s, t$ over $\Sigma_{\mathrm{SCL}}^{\mathsf{U}}$,
$\mathrm{EqMSCL}^{\mathsf{U}} \vdash s = t \iff \mathrm{MSCL}^{\mathsf{U}} \vdash s = t$. -/
theorem eqMSCLUProv_iff_msclUProv {A : Type u} {V : Type v} (s t : SCLUTerm A V) :
    EqMSCLUProv s t ↔ MSCLUProv s t := by
  constructor
  · exact msclUProv_of_eqMSCLUProv
  · intro h
    have hs : CPMemMixedUProv s.toMixedU s.toNandU.toMixedU :=
      msclUProv_of_eqMSCLUProv (eqMSCLU_eq_toNandU_toSCLU s)
    have ht : CPMemMixedUProv t.toMixedU t.toNandU.toMixedU :=
      msclUProv_of_eqMSCLUProv (eqMSCLU_eq_toNandU_toSCLU t)
    have hn : EqMSCLNandUProv s.toNandU t.toNandU :=
      (eqMSCLNandUProv_iff_cpMemMixedU _ _).mpr (.trans (.symm hs) (.trans h ht))
    exact .trans (eqMSCLU_eq_toNandU_toSCLU s)
      (.trans (eqMSCLU_of_eqMSCLNandU hn) (.symm (eqMSCLU_eq_toNandU_toSCLU t)))

end Papers.arxiv_2203_09321
