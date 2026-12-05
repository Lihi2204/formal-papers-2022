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

public import Papers.arxiv_2203_09321.ThreeValued
public import Papers.arxiv_2203_09321.Biconditional
import Mathlib.Logic.Function.Basic

/-!
# Three-Valued $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$ and Conclusions Results

This module completes Section 7 and Section 8 of
Papuc and Ponse, *Non-commutative propositional logic with short-circuited biconditional and
NAND* (`arXiv:2203.09321`).

## Main definitions

* `Papers.arxiv_2203_09321.IffUTerm`, `Papers.arxiv_2203_09321.IffUAxiom`,
  `Papers.arxiv_2203_09321.EqMSCLIffUProvFrom`,
  `Papers.arxiv_2203_09321.EqMSCLIffUProv`: three-valued biconditional calculus
  $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$ (Tables 4 and 6).
* `Papers.arxiv_2203_09321.IffUModel`: algebraic semantics for
  $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$.
* `Papers.arxiv_2203_09321.IffXorOnlyTerm`: closed terms over
  $\{\mathsf{T}, \mathsf{F}, \neg, \Leftrightarrow_\ell, \oplus_\ell\}$ (omitting $\land_\ell$
  and $\lor_\ell$, Conclusions item 1).

## Main results

* `Papers.arxiv_2203_09321.eqMSCLIffU_und_land`,
  `Papers.arxiv_2203_09321.eqMSCLIffU_und_lor`,
  `Papers.arxiv_2203_09321.eqMSCLIffU_und_liff`,
  `Papers.arxiv_2203_09321.eqMSCLIffU_fa_land_und`: Section 7 consequences for $\mathsf{U}$.
* `Papers.arxiv_2203_09321.eqMSCLIffUProv_iff_eqMSCLU_toSCLU` and
  `Papers.arxiv_2203_09321.eqMSCLIffUProv_iff_msclUProv`: completeness of
  $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$ for $\mathrm{MSCL}^{\mathsf{U}}$.
* `Papers.arxiv_2203_09321.eqMSCLIffU_independent`: independence of all seven axioms of
  $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$ (Section 7).
* `Papers.arxiv_2203_09321.mscl_atom_lor_neg_ne_tr`,
  `Papers.arxiv_2203_09321.mscl_atom_land_neg_ne_fa`,
  `Papers.arxiv_2203_09321.mscl_atom_land_fa_ne_fa_land_atom`: non-definability of constants
  and non-commutativity in $\mathrm{MSCL}$ (Conclusions).
* `Papers.arxiv_2203_09321.iffXorOnly_cannot_express_land`: non-expressibility of
  $a \land_\ell b$ using only $\{\Leftrightarrow_\ell, \oplus_\ell, \neg, \mathsf{T},
  \mathsf{F}\}$ modulo memorising valuation congruence (Conclusions item 1).
* `Papers.arxiv_2203_09321.cpMixed_f9`, `Papers.arxiv_2203_09321.cp_prime_cond_self`,
  `Papers.arxiv_2203_09321.cpMixedIff_liff_assoc`: direct conditional-calculus proofs without
  `(CPmem)` (Conclusions).
-/

public section

namespace Papers.arxiv_2203_09321

universe u v w

/-! ### Three-Valued $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$ (Section 7) -/

/-- Three-valued $\ell\mathrm{IFF}$ terms over
$\Sigma_{\mathrm{SCL}}^{\ell\mathrm{I},\mathsf{U}}$. -/
inductive IffUTerm (A : Type u) (V : Type v) : Type max u v
  | tr : IffUTerm A V
  | fa : IffUTerm A V
  | und : IffUTerm A V
  | atom : A → IffUTerm A V
  | var : V → IffUTerm A V
  | neg : IffUTerm A V → IffUTerm A V
  | land : IffUTerm A V → IffUTerm A V → IffUTerm A V
  | lor : IffUTerm A V → IffUTerm A V → IffUTerm A V
  | liff : IffUTerm A V → IffUTerm A V → IffUTerm A V
  deriving DecidableEq

/-- Embedding `SCLUTerm` into `IffUTerm`. -/
@[expose] def SCLUTerm.toIffU {A : Type u} {V : Type v} : SCLUTerm A V → IffUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.toIffU
  | .land p q => .land p.toIffU q.toIffU
  | .lor p q => .lor p.toIffU q.toIffU

/-- Eliminating $\Leftrightarrow_\ell$ from `IffUTerm` into `SCLUTerm` via
$x \Leftrightarrow_\ell y \mapsto (x \land_\ell y) \lor_\ell (\neg x \land_\ell \neg y)$. -/
@[expose] def IffUTerm.toSCLU {A : Type u} {V : Type v} : IffUTerm A V → SCLUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.toSCLU
  | .land p q => .land p.toSCLU q.toSCLU
  | .lor p q => .lor p.toSCLU q.toSCLU
  | .liff p q => .lor (.land p.toSCLU q.toSCLU) (.land (.neg p.toSCLU) (.neg q.toSCLU))

/-- `toSCLU` is a left inverse to `SCLUTerm.toIffU`. -/
@[simp] theorem SCLUTerm.toSCLU_toIffU {A : Type u} {V : Type v} (p : SCLUTerm A V) :
    p.toIffU.toSCLU = p := by
  induction p with
  | tr | fa | und | atom _ | var _ => rfl
  | neg _ ih => simp [SCLUTerm.toIffU, IffUTerm.toSCLU, ih]
  | land _ _ ih₁ ih₂ => simp [SCLUTerm.toIffU, IffUTerm.toSCLU, ih₁, ih₂]
  | lor _ _ ih₁ ih₂ => simp [SCLUTerm.toIffU, IffUTerm.toSCLU, ih₁, ih₂]

/-- The seven axioms of $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$ (Tables 4 and 6). -/
inductive IffUAxiom : Type
  | or : IffUAxiom
  | abs : IffUAxiom
  | assoc : IffUAxiom
  | tx : IffUAxiom
  | xf : IffUAxiom
  | andIff : IffUAxiom
  | und : IffUAxiom
  deriving DecidableEq

/-- Equational derivability from a subset `ax` of the axioms of
$\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$. -/
inductive EqMSCLIffUProvFrom {A : Type u} {V : Type v} (ax : IffUAxiom → Prop) :
    IffUTerm A V → IffUTerm A V → Prop
  | or (h : ax .or) (x y : IffUTerm A V) :
      EqMSCLIffUProvFrom ax (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | abs (h : ax .abs) (x y : IffUTerm A V) :
      EqMSCLIffUProvFrom ax (.land x (.lor x y)) x
  | assoc (h : ax .assoc) (x y z : IffUTerm A V) :
      EqMSCLIffUProvFrom ax (.land (.land x y) z) (.land x (.land y z))
  | tx (h : ax .tx) (x : IffUTerm A V) :
      EqMSCLIffUProvFrom ax (.liff .tr x) x
  | xf (h : ax .xf) (x : IffUTerm A V) :
      EqMSCLIffUProvFrom ax (.liff x .fa) (.neg x)
  | andIff (h : ax .andIff) (x y z : IffUTerm A V) :
      EqMSCLIffUProvFrom ax (.liff (.land x y) z)
        (.lor (.land x (.liff y z)) (.land (.neg x) (.neg z)))
  | und (h : ax .und) : EqMSCLIffUProvFrom ax (.neg .und) .und
  | refl (x : IffUTerm A V) : EqMSCLIffUProvFrom ax x x
  | symm {x y : IffUTerm A V} :
      EqMSCLIffUProvFrom ax x y → EqMSCLIffUProvFrom ax y x
  | trans {x y z : IffUTerm A V} :
      EqMSCLIffUProvFrom ax x y → EqMSCLIffUProvFrom ax y z → EqMSCLIffUProvFrom ax x z
  | neg_congr {x₁ x₂ : IffUTerm A V} :
      EqMSCLIffUProvFrom ax x₁ x₂ → EqMSCLIffUProvFrom ax (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : IffUTerm A V} :
      EqMSCLIffUProvFrom ax x₁ x₂ → EqMSCLIffUProvFrom ax y₁ y₂ →
      EqMSCLIffUProvFrom ax (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : IffUTerm A V} :
      EqMSCLIffUProvFrom ax x₁ x₂ → EqMSCLIffUProvFrom ax y₁ y₂ →
      EqMSCLIffUProvFrom ax (.lor x₁ y₁) (.lor x₂ y₂)
  | liff_congr {x₁ x₂ y₁ y₂ : IffUTerm A V} :
      EqMSCLIffUProvFrom ax x₁ x₂ → EqMSCLIffUProvFrom ax y₁ y₂ →
      EqMSCLIffUProvFrom ax (.liff x₁ y₁) (.liff x₂ y₂)

/-- Equational derivability in $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$
(Tables 4 and 6). -/
abbrev EqMSCLIffUProv {A : Type u} {V : Type v} (s t : IffUTerm A V) : Prop :=
  EqMSCLIffUProvFrom (fun _ ↦ True) s t

private def evalIffInIffU {A : Type u} {V : Type v} :
    IffTerm (IffUTerm A V) PEmpty.{1} → IffUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom t => t
  | .var x => PEmpty.elim x
  | .neg p => .neg (evalIffInIffU p)
  | .land p q => .land (evalIffInIffU p) (evalIffInIffU q)
  | .lor p q => .lor (evalIffInIffU p) (evalIffInIffU q)
  | .liff p q => .liff (evalIffInIffU p) (evalIffInIffU q)

private theorem liftIff_to_iffU {A : Type u} {V : Type v}
    {s t : IffTerm (IffUTerm A V) PEmpty.{1}} (h : EqMSCLIffProv s t) :
    EqMSCLIffUProv (evalIffInIffU s) (evalIffInIffU t) := by
  induction h with
  | or => exact .or trivial _ _
  | abs => exact .abs trivial _ _
  | assoc => exact .assoc trivial _ _ _
  | tx => exact .tx trivial _
  | xf => exact .xf trivial _
  | andIff => exact .andIff trivial _ _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | liff_congr _ _ ih₁ ih₂ => exact .liff_congr ih₁ ih₂

/-- Lifting `EqMSCLUProv` into `EqMSCLIffUProv` via `SCLUTerm.toIffU`. -/
theorem eqMSCLIffU_of_eqMSCLU {A : Type u} {V : Type v} {s t : SCLUTerm A V}
    (h : EqMSCLUProv s t) : EqMSCLIffUProv s.toIffU t.toIffU := by
  induction h with
  | neg =>
    exact liftIff_to_iffU (eqMSCLIff_neg (A := IffUTerm A V) (V := PEmpty.{1}))
  | or => exact .or trivial _ _
  | tand x =>
    exact liftIff_to_iffU (eqMSCLIff_tand (.atom x.toIffU))
  | abs => exact .abs trivial _ _
  | mem x y z =>
    exact liftIff_to_iffU (eqMSCLIff_mem (.atom x.toIffU) (.atom y.toIffU) (.atom z.toIffU))
  | und => exact .und trivial
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂

private theorem eqMSCLIffU_toSCLU_toIffU {A : Type u} {V : Type v} (p : IffUTerm A V) :
    EqMSCLIffUProv p p.toSCLU.toIffU := by
  induction p with
  | tr | fa | und | atom _ | var _ => exact .refl _
  | neg _ ih => exact .neg_congr ih
  | land _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | liff p q ih₁ ih₂ =>
    exact .trans (.liff_congr ih₁ ih₂)
      (liftIff_to_iffU (eqMSCLIff_iffDef (.atom p.toSCLU.toIffU) (.atom q.toSCLU.toIffU)))

private theorem eqMSCLU_of_eqMSCLIffU_toSCLU {A : Type u} {V : Type v} {s t : IffUTerm A V}
    (h : EqMSCLIffUProv s t) : EqMSCLUProv s.toSCLU t.toSCLU := by
  have hlift : ∀ {p q : SCLTerm (SCLUTerm A V) PEmpty.{1}}, EqMSCLProv p q →
      EqMSCLUProv
        (p.rec .tr .fa id PEmpty.elim (fun _ ih ↦ .neg ih)
          (fun _ _ ih₁ ih₂ ↦ .land ih₁ ih₂) (fun _ _ ih₁ ih₂ ↦ .lor ih₁ ih₂))
        (q.rec .tr .fa id PEmpty.elim (fun _ ih ↦ .neg ih)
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
  induction h with
  | or _ x y => exact .or x.toSCLU y.toSCLU
  | abs _ x y => exact .abs x.toSCLU y.toSCLU
  | assoc _ x y z =>
    exact hlift (eqMSCL_f7 (.atom x.toSCLU) (.atom y.toSCLU) (.atom z.toSCLU))
  | tx _ x =>
    exact hlift ((eqMSCLIffProv_iff_eqMSCL_toSCL
      (IffTerm.liff .tr (.atom x.toSCLU)) (.atom x.toSCLU)).mp (.tx trivial _))
  | xf _ x =>
    exact hlift ((eqMSCLIffProv_iff_eqMSCL_toSCL
      (IffTerm.liff (.atom x.toSCLU) .fa) (.neg (.atom x.toSCLU))).mp (.xf trivial _))
  | andIff _ x y z =>
    exact hlift ((eqMSCLIffProv_iff_eqMSCL_toSCL
      (IffTerm.liff (.land (.atom x.toSCLU) (.atom y.toSCLU)) (.atom z.toSCLU))
      (.lor (.land (.atom x.toSCLU) (.liff (.atom y.toSCLU) (.atom z.toSCLU)))
        (.land (.neg (.atom x.toSCLU)) (.neg (.atom z.toSCLU))))).mp (.andIff trivial _ _ _))
  | und => exact .und
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | liff_congr _ _ ih₁ ih₂ =>
    exact .lor_congr (.land_congr ih₁ ih₂) (.land_congr (.neg_congr ih₁) (.neg_congr ih₂))

/-- Section 7: conservative equivalence between $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$
and $\mathrm{EqMSCL}^{\mathsf{U}}$. -/
theorem eqMSCLIffUProv_iff_eqMSCLU_toSCLU {A : Type u} {V : Type v} (s t : IffUTerm A V) :
    EqMSCLIffUProv s t ↔ EqMSCLUProv s.toSCLU t.toSCLU :=
  ⟨eqMSCLU_of_eqMSCLIffU_toSCLU, fun h ↦
    .trans (eqMSCLIffU_toSCLU_toIffU s)
      (.trans (eqMSCLIffU_of_eqMSCLU h) (.symm (eqMSCLIffU_toSCLU_toIffU t)))⟩

/-- Section 7: completeness of $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$ for
$\mathrm{MSCL}^{\mathsf{U}}$: for all $s, t$ over $\Sigma_{\mathrm{SCL}}^{\mathsf{U}}$,
$\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}} \vdash s = t \iff
\mathrm{MSCL}^{\mathsf{U}} \vdash s = t$. -/
theorem eqMSCLIffUProv_iff_msclUProv {A : Type u} {V : Type v} (s t : SCLUTerm A V) :
    EqMSCLIffUProv s.toIffU t.toIffU ↔ MSCLUProv s t := by
  rw [eqMSCLIffUProv_iff_eqMSCLU_toSCLU, SCLUTerm.toSCLU_toIffU, SCLUTerm.toSCLU_toIffU,
    eqMSCLUProv_iff_msclUProv]

/-- Section 7: $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}} \vdash
\mathsf{U} \land_\ell x = \mathsf{U}$. -/
theorem eqMSCLIffU_und_land {A : Type u} {V : Type v} (x : IffUTerm A V) :
    EqMSCLIffUProv (.land .und x) .und := by
  rw [eqMSCLIffUProv_iff_eqMSCLU_toSCLU]
  exact eqMSCLU_und_land x.toSCLU

/-- Section 7: $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}} \vdash
\mathsf{U} \lor_\ell x = \mathsf{U}$. -/
theorem eqMSCLIffU_und_lor {A : Type u} {V : Type v} (x : IffUTerm A V) :
    EqMSCLIffUProv (.lor .und x) .und :=
  .trans (.or trivial .und x) <|
  .trans (.neg_congr (.land_congr (.und trivial) (.refl (.neg x)))) <|
  .trans (.neg_congr (eqMSCLIffU_und_land (.neg x))) (.und trivial)

/-- Section 7: $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}} \vdash
\mathsf{U} \Leftrightarrow_\ell x = \mathsf{U}$. -/
theorem eqMSCLIffU_und_liff {A : Type u} {V : Type v} (x : IffUTerm A V) :
    EqMSCLIffUProv (.liff .und x) .und :=
  .trans (liftIff_to_iffU (eqMSCLIff_iffDef (.atom (.und : IffUTerm A V)) (.atom x))) <|
  .trans (.lor_congr (eqMSCLIffU_und_land x)
    (.trans (.land_congr (.und trivial) (.refl (.neg x))) (eqMSCLIffU_und_land (.neg x))))
    (eqMSCLIffU_und_lor .und)

/-- Section 7: $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}} \vdash
\mathsf{F} \land_\ell \mathsf{U} = \mathsf{F}$. -/
theorem eqMSCLIffU_fa_land_und {A : Type u} {V : Type v} :
    EqMSCLIffUProv (A := A) (V := V) (.land .fa .und) .fa :=
  liftIff_to_iffU (eqMSCLIff_f6 (.atom (.und : IffUTerm A V)))

/-! #### Finite Models and Independence of $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$ -/

/-- Algebraic structure for the three-valued $\ell\mathrm{IFF}$ signature. -/
@[ext] structure IffUModel (M : Type w) where
  /-- Interpretation of $\mathsf{T}$. -/
  tr : M
  /-- Interpretation of $\mathsf{F}$. -/
  fa : M
  /-- Interpretation of $\mathsf{U}$. -/
  und : M
  /-- Interpretation of $\neg$. -/
  neg : M → M
  /-- Interpretation of $\land_\ell$. -/
  land : M → M → M
  /-- Interpretation of $\lor_\ell$. -/
  lor : M → M → M
  /-- Interpretation of $\Leftrightarrow_\ell$. -/
  liff : M → M → M

/-- Evaluation of an `IffUTerm` in an `IffUModel`. -/
@[expose] def IffUModel.eval {M : Type w} {A : Type u} {V : Type v}
    (m : IffUModel M) (envA : A → M) (envV : V → M) : IffUTerm A V → M
  | .tr => m.tr
  | .fa => m.fa
  | .und => m.und
  | .atom a => envA a
  | .var x => envV x
  | .neg p => m.neg (m.eval envA envV p)
  | .land p q => m.land (m.eval envA envV p) (m.eval envA envV q)
  | .lor p q => m.lor (m.eval envA envV p) (m.eval envA envV q)
  | .liff p q => m.liff (m.eval envA envV p) (m.eval envA envV q)

/-- Validity of an `IffUAxiom` in an `IffUModel`. -/
@[expose] def IffUModel.Satisfies {M : Type w} (m : IffUModel M) : IffUAxiom → Prop
  | .or => ∀ x y : M, m.lor x y = m.neg (m.land (m.neg x) (m.neg y))
  | .abs => ∀ x y : M, m.land x (m.lor x y) = x
  | .assoc => ∀ x y z : M, m.land (m.land x y) z = m.land x (m.land y z)
  | .tx => ∀ x : M, m.liff m.tr x = x
  | .xf => ∀ x : M, m.liff x m.fa = m.neg x
  | .andIff => ∀ x y z : M,
      m.liff (m.land x y) z = m.lor (m.land x (m.liff y z)) (m.land (m.neg x) (m.neg z))
  | .und => m.neg m.und = m.und

/-- Soundness of `EqMSCLIffUProvFrom` with respect to `IffUModel`. -/
theorem IffUModel.sound {M : Type w} {A : Type u} {V : Type v}
    (m : IffUModel M) {ax : IffUAxiom → Prop} (hm : ∀ a, ax a → m.Satisfies a)
    (envA : A → M) (envV : V → M) {s t : IffUTerm A V}
    (h : EqMSCLIffUProvFrom ax s t) : m.eval envA envV s = m.eval envA envV t := by
  induction h with
  | or ha _ _ => exact hm .or ha _ _
  | abs ha _ _ => exact hm .abs ha _ _
  | assoc ha _ _ _ => exact hm .assoc ha _ _ _
  | tx ha _ => exact hm .tx ha _
  | xf ha _ => exact hm .xf ha _
  | andIff ha _ _ _ => exact hm .andIff ha _ _ _
  | und ha => exact hm .und ha
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | neg_congr _ ih => simp [IffUModel.eval, ih]
  | land_congr _ _ ih₁ ih₂ => simp [IffUModel.eval, ih₁, ih₂]
  | lor_congr _ _ ih₁ ih₂ => simp [IffUModel.eval, ih₁, ih₂]
  | liff_congr _ _ ih₁ ih₂ => simp [IffUModel.eval, ih₁, ih₂]

private def iffUModelOr : IffUModel (Fin 2) where
  tr := 1
  fa := 0
  und := 0
  neg _ := 0
  land x y := if x = 1 ∧ y = 1 then 1 else 0
  lor x _ := if x = 1 then 1 else 0
  liff x y := if x = 1 ∧ y = 1 then 1 else 0

private def iffUModelAbs : IffUModel (Fin 2) where
  tr := 1
  fa := 0
  und := 0
  neg _ := 0
  land _ _ := 0
  lor _ _ := 0
  liff x y := if x = 1 ∧ y = 1 then 1 else 0

private def iffUModelTx : IffUModel (Fin 2) where
  tr := 0
  fa := 0
  und := 0
  neg _ := 0
  land x _ := x
  lor _ _ := 0
  liff _ _ := 0

private def iffUModelXF : IffUModel (Fin 3) where
  tr := 0
  fa := 0
  und := 2
  neg x := match x with | 0 => 1 | 1 => 0 | 2 => 2
  land x y := match x with | 0 => y | 1 => 1 | 2 => 2
  lor x y := match x with | 0 => 0 | 1 => y | 2 => 2
  liff x y := match x with
    | 0 => y
    | 1 => match y with | 0 => 1 | 1 => 0 | 2 => 2
    | 2 => 2

private def iffUModelAndIff : IffUModel (Fin 2) where
  tr := 0
  fa := 0
  und := 0
  neg _ := 0
  land x _ := x
  lor _ _ := 0
  liff x y := if x = 0 ∧ y = 1 then 1 else 0

private def iffUModelUnd : IffUModel (Fin 3) where
  tr := 0
  fa := 1
  und := 0
  neg x := match x with | 0 => 1 | 1 => 0 | 2 => 2
  land x y := match x with | 0 => y | 1 => 1 | 2 => 2
  lor x y := match x with | 0 => 0 | 1 => y | 2 => 2
  liff x y := match x with
    | 0 => y
    | 1 => match y with | 0 => 1 | 1 => 0 | 2 => 2
    | 2 => 2

private def assocUNeg : Fin 8 → Fin 8
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 6 | 7 => 7

private def assocUAnd : Fin 8 → Fin 8 → Fin 8
  | 0, y => y
  | 1, _ => 1
  | 2, _ => 2
  | 3, y => match y with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | 6 => 6 | 7 => 6
  | 4, y => match y with | 7 => 2 | _ => 4
  | 5, y => match y with | 0 => 5 | 1 => 4 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 6
  | 6, _ => 6
  | 7, _ => 7

private def assocUIff : Fin 8 → Fin 8 → Fin 8
  | 0, y => y
  | 1, y => match y with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 6 | 7 => 7
  | 2, y => match y with | 0 => 2 | 1 => 3 | 2 => 3 | 3 => 2 | 4 => 3 | 5 => 2 | 6 => 6 | 7 => 6
  | 3, y => match y with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | 6 => 6 | 7 => 6
  | 4, y => match y with | 0 => 4 | 1 => 5 | 2 => 5 | 3 => 4 | 4 => 5 | 5 => 4 | 6 => 6 | 7 => 6
  | 5, y => match y with | 0 => 5 | 1 => 4 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 6
  | 6, _ => 6
  | 7, _ => 7

private def iffUModelAssoc : IffUModel (Fin 8) where
  tr := 0
  fa := 1
  und := 6
  neg := assocUNeg
  land := assocUAnd
  lor x y := assocUNeg (assocUAnd (assocUNeg x) (assocUNeg y))
  liff := assocUIff

private theorem iffUModelAssoc_sat (a : IffUAxiom) (ha : a ≠ .assoc) :
    iffUModelAssoc.Satisfies a := by
  cases a with
  | or => intro x y; rfl
  | abs => intro x y; revert x y; decide
  | assoc => exact (ha rfl).elim
  | tx => intro x; revert x; decide
  | xf => intro x; revert x; decide
  | und => rfl
  | andIff =>
    intro x y z
    match x with
    | 0 => revert y z; decide
    | 1 => revert y z; decide
    | 2 => revert y z; decide
    | 3 => revert y z; decide
    | 4 => revert y z; decide
    | 5 => revert y z; decide
    | 6 => revert y z; decide
    | 7 => revert y z; decide

/-- Section 7: the seven axioms of $\mathrm{EqMSCL}_{\ell\mathrm{I}}^{\mathsf{U}}$
(`Or`, `Abs`, `Assoc`, `Tx`, `xF`, `AndIff`, `Und`) are independent. -/
theorem eqMSCLIffU_independent :
    (¬EqMSCLIffUProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .or)
      (.lor (.var 0) (.var 1)) (.neg (.land (.neg (.var 0)) (.neg (.var 1))))) ∧
    (¬EqMSCLIffUProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .abs)
      (.land (.var 0) (.lor (.var 0) (.var 1))) (.var 0)) ∧
    (¬EqMSCLIffUProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .assoc)
      (.land (.land (.var 0) (.var 1)) (.var 2)) (.land (.var 0) (.land (.var 1) (.var 2)))) ∧
    (¬EqMSCLIffUProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .tx)
      (.liff .tr (.var 0)) (.var 0)) ∧
    (¬EqMSCLIffUProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .xf)
      (.liff (.var 0) .fa) (.neg (.var 0))) ∧
    (¬EqMSCLIffUProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .andIff)
      (.liff (.land (.var 0) (.var 1)) (.var 2))
      (.lor (.land (.var 0) (.liff (.var 1) (.var 2)))
        (.land (.neg (.var 0)) (.neg (.var 2))))) ∧
    (¬EqMSCLIffUProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .und)
      (.neg .und) .und) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hm : ∀ a : IffUAxiom, a ≠ .or → iffUModelOr.Satisfies a := by
      rintro (_ | _ | _ | _ | _ | _ | _) ha
      · exact (ha rfl).elim
      · dsimp [IffUModel.Satisfies, iffUModelOr]; decide
      · dsimp [IffUModel.Satisfies, iffUModelOr]; decide
      · dsimp [IffUModel.Satisfies, iffUModelOr]; decide
      · dsimp [IffUModel.Satisfies, iffUModelOr]; decide
      · dsimp [IffUModel.Satisfies, iffUModelOr]; decide
      · rfl
    have he := iffUModelOr.sound hm PEmpty.elim (fun i ↦ if i = 0 then 1 else 0) h
    revert he; decide
  · intro h
    have hm : ∀ a : IffUAxiom, a ≠ .abs → iffUModelAbs.Satisfies a := by
      rintro (_ | _ | _ | _ | _ | _ | _) ha
      · dsimp [IffUModel.Satisfies, iffUModelAbs]; decide
      · exact (ha rfl).elim
      · dsimp [IffUModel.Satisfies, iffUModelAbs]; decide
      · dsimp [IffUModel.Satisfies, iffUModelAbs]; decide
      · dsimp [IffUModel.Satisfies, iffUModelAbs]; decide
      · dsimp [IffUModel.Satisfies, iffUModelAbs]; decide
      · rfl
    have he := iffUModelAbs.sound hm PEmpty.elim (fun i ↦ if i = 0 then 1 else 0) h
    revert he; decide
  · intro h
    have he := iffUModelAssoc.sound iffUModelAssoc_sat PEmpty.elim
      (fun i ↦ match i with | 0 => 4 | 1 => 1 | 2 => 7) h
    revert he; decide
  · intro h
    have hm : ∀ a : IffUAxiom, a ≠ .tx → iffUModelTx.Satisfies a := by
      rintro (_ | _ | _ | _ | _ | _ | _) ha
      · dsimp [IffUModel.Satisfies, iffUModelTx]; decide
      · dsimp [IffUModel.Satisfies, iffUModelTx]; decide
      · dsimp [IffUModel.Satisfies, iffUModelTx]; decide
      · exact (ha rfl).elim
      · dsimp [IffUModel.Satisfies, iffUModelTx]; decide
      · dsimp [IffUModel.Satisfies, iffUModelTx]; decide
      · rfl
    have he := iffUModelTx.sound hm PEmpty.elim (fun i ↦ if i = 0 then 1 else 0) h
    revert he; decide
  · intro h
    have hm : ∀ a : IffUAxiom, a ≠ .xf → iffUModelXF.Satisfies a := by
      rintro (_ | _ | _ | _ | _ | _ | _) ha
      · dsimp [IffUModel.Satisfies, iffUModelXF]; decide
      · dsimp [IffUModel.Satisfies, iffUModelXF]; decide
      · dsimp [IffUModel.Satisfies, iffUModelXF]; decide
      · dsimp [IffUModel.Satisfies, iffUModelXF]; decide
      · exact (ha rfl).elim
      · dsimp [IffUModel.Satisfies, iffUModelXF]; decide
      · rfl
    have he := iffUModelXF.sound hm PEmpty.elim (fun _ ↦ 0) h
    revert he; decide
  · intro h
    have hm : ∀ a : IffUAxiom, a ≠ .andIff → iffUModelAndIff.Satisfies a := by
      rintro (_ | _ | _ | _ | _ | _ | _) ha
      · dsimp [IffUModel.Satisfies, iffUModelAndIff]; decide
      · dsimp [IffUModel.Satisfies, iffUModelAndIff]; decide
      · dsimp [IffUModel.Satisfies, iffUModelAndIff]; decide
      · dsimp [IffUModel.Satisfies, iffUModelAndIff]; decide
      · dsimp [IffUModel.Satisfies, iffUModelAndIff]; decide
      · exact (ha rfl).elim
      · rfl
    have he := iffUModelAndIff.sound hm PEmpty.elim
      (fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 1) h
    revert he; decide
  · intro h
    have hm : ∀ a : IffUAxiom, a ≠ .und → iffUModelUnd.Satisfies a := by
      rintro (_ | _ | _ | _ | _ | _ | _) ha
      · dsimp [IffUModel.Satisfies, iffUModelUnd]; decide
      · dsimp [IffUModel.Satisfies, iffUModelUnd]; decide
      · dsimp [IffUModel.Satisfies, iffUModelUnd]; decide
      · dsimp [IffUModel.Satisfies, iffUModelUnd]; decide
      · dsimp [IffUModel.Satisfies, iffUModelUnd]; decide
      · dsimp [IffUModel.Satisfies, iffUModelUnd]; decide
      · exact (ha rfl).elim
    have he := iffUModelUnd.sound hm PEmpty.elim (fun _ ↦ 0) h
    revert he; decide

/-! ### Section 8 / Conclusions -/

/-- Conclusions: for no atom $a$ does $\mathrm{MSCL} \vdash
a \lor_\ell \neg a = \mathsf{T}$. -/
theorem mscl_atom_lor_neg_ne_tr {A : Type u} (a : A) :
    ¬MSCLProv (A := A) (V := PEmpty.{1}) (.lor (.atom a) (.neg (.atom a))) .tr := by
  classical
  intro h
  have hm := (cpMemMixedProv_iff_memValCong _ _).mp (msclProv_iff.mp h)
  rw [mixedMemValCong_iff, mbfMixed_eq_mf_bf_toCP, mbfMixed_eq_mf_bf_toCP] at hm
  simp only [SCLTerm.toMixed_lor, SCLTerm.toMixed_neg, SCLTerm.toMixed_atom, SCLTerm.toMixed_tr,
    MixedTerm.toCP_lor, MixedTerm.toCP_neg, MixedTerm.toCP_atom, MixedTerm.toCP_tr,
    bf_cond, bf_tr, bf_fa, bf_atom, BasicForm.leafSubst_cond, BasicForm.leafSubst_tr,
    BasicForm.leafSubst_fa, BasicForm.mf_cond, BasicForm.mf_tr, BasicForm.leftRed_tr,
    BasicForm.rightRed_cond, BasicForm.rightRed_tr, ↓reduceIte] at hm
  cases hm

/-- Conclusions: for no atom $a$ does $\mathrm{MSCL} \vdash
a \land_\ell \neg a = \mathsf{F}$. -/
theorem mscl_atom_land_neg_ne_fa {A : Type u} (a : A) :
    ¬MSCLProv (A := A) (V := PEmpty.{1}) (.land (.atom a) (.neg (.atom a))) .fa := by
  classical
  intro h
  have hm := (cpMemMixedProv_iff_memValCong _ _).mp (msclProv_iff.mp h)
  rw [mixedMemValCong_iff, mbfMixed_eq_mf_bf_toCP, mbfMixed_eq_mf_bf_toCP] at hm
  simp only [SCLTerm.toMixed_land, SCLTerm.toMixed_neg, SCLTerm.toMixed_atom, SCLTerm.toMixed_fa,
    MixedTerm.toCP_land, MixedTerm.toCP_neg, MixedTerm.toCP_atom, MixedTerm.toCP_fa,
    bf_cond, bf_tr, bf_fa, bf_atom, BasicForm.leafSubst_cond, BasicForm.leafSubst_tr,
    BasicForm.leafSubst_fa, BasicForm.mf_cond, BasicForm.mf_fa, BasicForm.leftRed_cond,
    BasicForm.leftRed_fa, BasicForm.rightRed_fa, ↓reduceIte] at hm
  cases hm

/-- Conclusions: non-commutativity of $\land_\ell$ with $\mathsf{F}$:
for no atom $a$ does $\mathrm{MSCL} \vdash a \land_\ell \mathsf{F} = \mathsf{F} \land_\ell a$. -/
theorem mscl_atom_land_fa_ne_fa_land_atom {A : Type u} (a : A) :
    ¬MSCLProv (A := A) (V := PEmpty.{1}) (.land (.atom a) .fa) (.land .fa (.atom a)) :=
  mscl_land_noncomm (V := PEmpty.{1}) a

/-- Conclusions item 1: definability of $\neg$ via $\Leftrightarrow_\ell$ and $\oplus_\ell$ in
$\mathrm{EqMSCL}_{\ell\mathrm{I}\ell\mathrm{X}}$. -/
theorem eqMSCLIffXor_neg_definable {A : Type u} {V : Type v} (x : IffXorTerm A V) :
    EqMSCLIffXorProv (.neg x) (.liff .fa x) ∧
    EqMSCLIffXorProv (.neg x) (.liff x .fa) ∧
    EqMSCLIffXorProv (.neg x) (.lxor .tr x) ∧
    EqMSCLIffXorProv (.neg x) (.lxor x .tr) := by
  have h1 : EqMSCLIffXorProv (.neg x) (.liff x .fa) := .symm (.xf x)
  have h2 : EqMSCLIffXorProv (.neg x) (.liff .fa x) := by
    rw [eqMSCLIffXorProv_iff_toIff]
    exact .symm (.trans (eqMSCLIff_fa_comm x.toIff) (.xf trivial x.toIff))
  have h3 : EqMSCLIffXorProv (.neg x) (.lxor .tr x) :=
    .trans (.symm (.tx (.neg x))) (.symm (.xorDef .tr x))
  have h4 : EqMSCLIffXorProv (.neg x) (.lxor x .tr) := by
    rw [eqMSCLIffXorProv_iff_toIff]
    exact .trans (.symm (.xf trivial x.toIff)) (.liff_congr (.refl _) eqMSCLIff_neg)
  exact ⟨h2, h1, h3, h4⟩

/-! #### Non-expressibility of $a \land_\ell b$ using only $\{\Leftrightarrow_\ell,
\oplus_\ell, \neg, \mathsf{T}, \mathsf{F}\}$ -/

/-- Closed terms built from atoms, $\mathsf{T}$, $\mathsf{F}$, $\neg$, $\Leftrightarrow_\ell$,
and $\oplus_\ell$ (omitting $\land_\ell$ and $\lor_\ell$, Conclusions item 1). -/
inductive IffXorOnlyTerm (A : Type u) : Type u
  | tr : IffXorOnlyTerm A
  | fa : IffXorOnlyTerm A
  | atom : A → IffXorOnlyTerm A
  | neg : IffXorOnlyTerm A → IffXorOnlyTerm A
  | liff : IffXorOnlyTerm A → IffXorOnlyTerm A → IffXorOnlyTerm A
  | lxor : IffXorOnlyTerm A → IffXorOnlyTerm A → IffXorOnlyTerm A
  deriving DecidableEq

/-- Translating an `IffXorOnlyTerm` into a closed `MixedIffTerm` (using
$x \oplus_\ell y = \neg(x \Leftrightarrow_\ell y)$). -/
@[expose] def IffXorOnlyTerm.toMixedIff {A : Type u} :
    IffXorOnlyTerm A → MixedIffTerm A PEmpty.{1}
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .neg p => .neg p.toMixedIff
  | .liff p q => .liff p.toMixedIff q.toMixedIff
  | .lxor p q => .neg (.liff p.toMixedIff q.toMixedIff)

private def BasicForm.sameShape {A : Type u} : BasicForm A → BasicForm A → Prop
  | .tr, .tr => True
  | .tr, .fa => True
  | .fa, .tr => True
  | .fa, .fa => True
  | .cond p₁ a q₁, .cond p₂ b q₂ => a = b ∧ p₁.sameShape p₂ ∧ q₁.sameShape q₂
  | _, _ => False

private def BasicForm.flipLeaves {A : Type u} : BasicForm A → BasicForm A
  | .tr => .fa
  | .fa => .tr
  | .cond p a q => .cond p.flipLeaves a q.flipLeaves

private def evalIffOnlyEnv {A : Type u} [DecidableEq A] (ρ : A → Option Bool) :
    BasicForm A → BasicForm A
  | .tr => .tr
  | .fa => .fa
  | .cond p a q =>
    match ρ a with
    | some true => evalIffOnlyEnv ρ p
    | some false => evalIffOnlyEnv ρ q
    | none =>
      .cond (evalIffOnlyEnv (Function.update ρ a (some true)) p) a
        (evalIffOnlyEnv (Function.update ρ a (some false)) q)

private def substIffOnlyEnv {A : Type u} [DecidableEq A] (ρ : A → Option Bool)
    (b : BasicForm A) (fT fF : (A → Option Bool) → BasicForm A) : BasicForm A :=
  match b with
  | .tr => fT ρ
  | .fa => fF ρ
  | .cond p a q =>
    .cond (substIffOnlyEnv (Function.update ρ a (some true)) p fT fF) a
      (substIffOnlyEnv (Function.update ρ a (some false)) q fT fF)

private theorem evalIffOnlyEnv_leafSubst {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (q p r : BasicForm A) :
    evalIffOnlyEnv ρ (q.leafSubst p r) =
      substIffOnlyEnv ρ (evalIffOnlyEnv ρ q)
        (fun ρ' ↦ evalIffOnlyEnv ρ' p) (fun ρ' ↦ evalIffOnlyEnv ρ' r) := by
  induction q generalizing ρ with
  | tr | fa => rfl
  | cond q₁ a q₂ ih₁ ih₂ =>
    simp only [BasicForm.leafSubst_cond, evalIffOnlyEnv]
    cases hρa : ρ a with
    | none =>
      dsimp only [substIffOnlyEnv]
      rw [ih₁, ih₂]
    | some v =>
      cases v with
      | true => exact ih₁ ρ
      | false => exact ih₂ ρ

private theorem substIffOnlyEnv_fa_tr {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (b : BasicForm A) :
    substIffOnlyEnv ρ b (fun _ ↦ .fa) (fun _ ↦ .tr) = b.flipLeaves := by
  induction b generalizing ρ with
  | tr | fa => rfl
  | cond p a q ihp ihq =>
    simp only [substIffOnlyEnv, BasicForm.flipLeaves, ihp, ihq]

private theorem evalIffOnlyEnv_neg {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (p : ClosedCPTerm A) :
    evalIffOnlyEnv ρ (bf (.cond .fa p .tr)) = (evalIffOnlyEnv ρ (bf p)).flipLeaves := by
  simp only [bf_cond, bf_fa, bf_tr, evalIffOnlyEnv_leafSubst]
  exact substIffOnlyEnv_fa_tr ρ (evalIffOnlyEnv ρ (bf p))

private theorem BasicForm.sameShape_flip_left {A : Type u} {b₁ b₂ : BasicForm A}
    (h : b₁.sameShape b₂) : b₁.flipLeaves.sameShape b₂ := by
  induction b₁ generalizing b₂ with
  | tr => cases b₂ <;> exact h
  | fa => cases b₂ <;> exact h
  | cond p₁ a q₁ ihp ihq =>
    cases b₂ with
    | tr | fa => exact False.elim h
    | cond p₂ b q₂ => exact ⟨h.1, ihp h.2.1, ihq h.2.2⟩

private theorem BasicForm.sameShape_flip_right {A : Type u} {b₁ b₂ : BasicForm A}
    (h : b₁.sameShape b₂) : b₁.sameShape b₂.flipLeaves := by
  induction b₁ generalizing b₂ with
  | tr => cases b₂ <;> exact h
  | fa => cases b₂ <;> exact h
  | cond p₁ a q₁ ihp ihq =>
    cases b₂ with
    | tr | fa => exact False.elim h
    | cond p₂ b q₂ => exact ⟨h.1, ihp h.2.1, ihq h.2.2⟩

private def SameDom {A : Type u} (ρ₁ ρ₂ : A → Option Bool) : Prop :=
  ∀ c, ρ₁ c = none ↔ ρ₂ c = none

private theorem sameDom_update {A : Type u} [DecidableEq A] {ρ₁ ρ₂ : A → Option Bool}
    (h : SameDom ρ₁ ρ₂) (a : A) (v₁ v₂ : Bool) :
    SameDom (Function.update ρ₁ a (some v₁)) (Function.update ρ₂ a (some v₂)) := by
  intro c
  by_cases hca : c = a
  · subst hca; simp
  · rw [Function.update_of_ne hca, Function.update_of_ne hca]; exact h c

private theorem substIffOnlyEnv_sameShape {A : Type u} [DecidableEq A]
    {ρ₁ ρ₂ : A → Option Bool} (hdom : SameDom ρ₁ ρ₂)
    {b₁ b₂ : BasicForm A} (hb : b₁.sameShape b₂)
    {fT₁ fF₁ fT₂ fF₂ : (A → Option Bool) → BasicForm A}
    (hTT : ∀ r₁ r₂, SameDom r₁ r₂ → (fT₁ r₁).sameShape (fT₂ r₂))
    (hTF : ∀ r₁ r₂, SameDom r₁ r₂ → (fT₁ r₁).sameShape (fF₂ r₂))
    (hFT : ∀ r₁ r₂, SameDom r₁ r₂ → (fF₁ r₁).sameShape (fT₂ r₂))
    (hFF : ∀ r₁ r₂, SameDom r₁ r₂ → (fF₁ r₁).sameShape (fF₂ r₂)) :
    (substIffOnlyEnv ρ₁ b₁ fT₁ fF₁).sameShape (substIffOnlyEnv ρ₂ b₂ fT₂ fF₂) := by
  induction b₁ generalizing b₂ ρ₁ ρ₂ with
  | tr =>
    cases b₂ with
    | tr => exact hTT ρ₁ ρ₂ hdom
    | fa => exact hTF ρ₁ ρ₂ hdom
    | cond _ _ _ => exact False.elim hb
  | fa =>
    cases b₂ with
    | tr => exact hFT ρ₁ ρ₂ hdom
    | fa => exact hFF ρ₁ ρ₂ hdom
    | cond _ _ _ => exact False.elim hb
  | cond p₁ a q₁ ihp ihq =>
    cases b₂ with
    | tr | fa => exact False.elim hb
    | cond p₂ b q₂ =>
      rcases hb with ⟨rfl, hp, hq⟩
      exact ⟨rfl, ihp (sameDom_update hdom a true true) hp,
        ihq (sameDom_update hdom a false false) hq⟩

private theorem iffXorOnly_sameShape {A : Type u} [DecidableEq A] (t : IffXorOnlyTerm A) :
    ∀ ρ₁ ρ₂ : A → Option Bool, SameDom ρ₁ ρ₂ →
      (evalIffOnlyEnv ρ₁ (bf t.toMixedIff.toMixed.toCP)).sameShape
        (evalIffOnlyEnv ρ₂ (bf t.toMixedIff.toMixed.toCP)) := by
  induction t with
  | tr | fa => intro _ _ _; trivial
  | atom a =>
    intro ρ₁ ρ₂ hdom
    simp only [IffXorOnlyTerm.toMixedIff, MixedIffTerm.toMixed_atom, MixedTerm.toCP_atom,
      bf_atom, evalIffOnlyEnv]
    cases h₁ : ρ₁ a with
    | none =>
      have h₂ : ρ₂ a = none := (hdom a).mp h₁
      simp [h₂, BasicForm.sameShape]
    | some v₁ =>
      cases h₂ : ρ₂ a with
      | none => exact absurd ((hdom a).mpr h₂) (by simp [h₁])
      | some v₂ => cases v₁ <;> cases v₂ <;> trivial
  | neg p ih =>
    intro ρ₁ ρ₂ hdom
    simp only [IffXorOnlyTerm.toMixedIff, MixedIffTerm.toMixed_neg, MixedTerm.toCP_neg]
    rw [evalIffOnlyEnv_neg, evalIffOnlyEnv_neg]
    exact BasicForm.sameShape_flip_right (BasicForm.sameShape_flip_left (ih ρ₁ ρ₂ hdom))
  | liff p q ihp ihq =>
    intro ρ₁ ρ₂ hdom
    simp only [IffXorOnlyTerm.toMixedIff, MixedIffTerm.toMixed_liff, MixedTerm.toCP_cond,
      MixedTerm.toCP_fa, MixedTerm.toCP_tr, bf_cond, bf_fa, bf_tr, evalIffOnlyEnv_leafSubst]
    refine substIffOnlyEnv_sameShape hdom (ihp ρ₁ ρ₂ hdom)
      (fun r₁ r₂ hr ↦ ihq r₁ r₂ hr)
      (fun r₁ r₂ hr ↦ by
        simp only [evalIffOnlyEnv]
        rw [substIffOnlyEnv_fa_tr]
        exact BasicForm.sameShape_flip_right (ihq r₁ r₂ hr))
      (fun r₁ r₂ hr ↦ by
        simp only [evalIffOnlyEnv]
        rw [substIffOnlyEnv_fa_tr]
        exact BasicForm.sameShape_flip_left (ihq r₁ r₂ hr))
      (fun r₁ r₂ hr ↦ by
        simp only [evalIffOnlyEnv]
        rw [substIffOnlyEnv_fa_tr, substIffOnlyEnv_fa_tr]
        exact BasicForm.sameShape_flip_right (BasicForm.sameShape_flip_left (ihq r₁ r₂ hr)))
  | lxor p q ihp ihq =>
    intro ρ₁ ρ₂ hdom
    simp only [IffXorOnlyTerm.toMixedIff, MixedIffTerm.toMixed_neg, MixedTerm.toCP_neg]
    rw [evalIffOnlyEnv_neg, evalIffOnlyEnv_neg]
    have hstep :
        (evalIffOnlyEnv ρ₁ (bf (IffXorOnlyTerm.liff p q).toMixedIff.toMixed.toCP)).sameShape
          (evalIffOnlyEnv ρ₂ (bf (IffXorOnlyTerm.liff p q).toMixedIff.toMixed.toCP)) := by
      simp only [IffXorOnlyTerm.toMixedIff, MixedIffTerm.toMixed_liff, MixedTerm.toCP_cond,
        MixedTerm.toCP_fa, MixedTerm.toCP_tr, bf_cond, bf_fa, bf_tr, evalIffOnlyEnv_leafSubst]
      refine substIffOnlyEnv_sameShape hdom (ihp ρ₁ ρ₂ hdom)
        (fun r₁ r₂ hr ↦ ihq r₁ r₂ hr)
        (fun r₁ r₂ hr ↦ by
          simp only [evalIffOnlyEnv]
          rw [substIffOnlyEnv_fa_tr]
          exact BasicForm.sameShape_flip_right (ihq r₁ r₂ hr))
        (fun r₁ r₂ hr ↦ by
          simp only [evalIffOnlyEnv]
          rw [substIffOnlyEnv_fa_tr]
          exact BasicForm.sameShape_flip_left (ihq r₁ r₂ hr))
        (fun r₁ r₂ hr ↦ by
          simp only [evalIffOnlyEnv]
          rw [substIffOnlyEnv_fa_tr, substIffOnlyEnv_fa_tr]
          exact BasicForm.sameShape_flip_right (BasicForm.sameShape_flip_left (ihq r₁ r₂ hr)))
    exact BasicForm.sameShape_flip_right (BasicForm.sameShape_flip_left hstep)

private theorem evalIffOnlyEnv_leftRed {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (a : A) (ha : ρ a = some true) (b : BasicForm A) :
    evalIffOnlyEnv ρ (b.leftRed a) = evalIffOnlyEnv ρ b := by
  induction b generalizing ρ with
  | tr | fa => rfl
  | cond p c q ihp ihq =>
    simp only [BasicForm.leftRed_cond]
    split
    · rename_i hca; subst hca; simp only [evalIffOnlyEnv, ha]; exact ihp ρ ha
    · rename_i hne
      simp only [evalIffOnlyEnv]
      cases hρc : ρ c with
      | none =>
        dsimp only; congr 1
        · apply ihp; rw [Function.update_of_ne (Ne.symm hne)]; exact ha
        · apply ihq; rw [Function.update_of_ne (Ne.symm hne)]; exact ha
      | some v => cases v with | true => exact ihp ρ ha | false => exact ihq ρ ha

private theorem evalIffOnlyEnv_rightRed {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (a : A) (ha : ρ a = some false) (b : BasicForm A) :
    evalIffOnlyEnv ρ (b.rightRed a) = evalIffOnlyEnv ρ b := by
  induction b generalizing ρ with
  | tr | fa => rfl
  | cond p c q ihp ihq =>
    simp only [BasicForm.rightRed_cond]
    split
    · rename_i hca; subst hca; simp only [evalIffOnlyEnv, ha]; exact ihq ρ ha
    · rename_i hne
      simp only [evalIffOnlyEnv]
      cases hρc : ρ c with
      | none =>
        dsimp only; congr 1
        · apply ihp; rw [Function.update_of_ne (Ne.symm hne)]; exact ha
        · apply ihq; rw [Function.update_of_ne (Ne.symm hne)]; exact ha
      | some v => cases v with | true => exact ihp ρ ha | false => exact ihq ρ ha

private theorem evalIffOnlyEnv_mf {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (b : BasicForm A) :
    evalIffOnlyEnv ρ b.mf = evalIffOnlyEnv ρ b := by
  match b with
  | .tr => rw [BasicForm.mf_tr]
  | .fa => rw [BasicForm.mf_fa]
  | .cond p a q =>
    rw [BasicForm.mf_cond]
    simp only [evalIffOnlyEnv]
    cases hρa : ρ a with
    | none =>
      dsimp only; congr 1
      · rw [evalIffOnlyEnv_mf _ (p.leftRed a),
          evalIffOnlyEnv_leftRed _ a (Function.update_self a (some true) ρ)]
      · rw [evalIffOnlyEnv_mf _ (q.rightRed a),
          evalIffOnlyEnv_rightRed _ a (Function.update_self a (some false) ρ)]
    | some v =>
      cases v with
      | true => rw [evalIffOnlyEnv_mf _ (p.leftRed a), evalIffOnlyEnv_leftRed ρ a hρa]
      | false => rw [evalIffOnlyEnv_mf _ (q.rightRed a), evalIffOnlyEnv_rightRed ρ a hρa]
termination_by b.size
decreasing_by
  all_goals first
    | (have := BasicForm.size_leftRed_le a p; rw [BasicForm.size_cond]; omega)
    | (have := BasicForm.size_rightRed_le a q; rw [BasicForm.size_cond]; omega)

/-- Conclusions item 1: omitting $\land_\ell$ and $\lor_\ell$, the
connectives $\{\Leftrightarrow_\ell, \oplus_\ell, \neg, \mathsf{T}, \mathsf{F}\}$ cannot
express $a \land_\ell b$ (for distinct atoms $a \neq b$) modulo memorising valuation
congruence. -/
theorem iffXorOnly_cannot_express_land {A : Type u} {a b : A} (hab : a ≠ b)
    (t : IffXorOnlyTerm A) :
    ¬CPMemMixedIffProv t.toMixedIff (.land (.atom a) (.atom b)) := by
  classical
  intro h
  have hm := (cpMemMixedProv_iff_memValCong _ _).mp ((cpMemMixedIffProv_iff_toMixed _ _).mp h)
  rw [mixedMemValCong_iff] at hm
  have hland : mbfMixed (MixedTerm.land (.atom a) (.atom b)) = .cond (.cond .tr b .fa) a .fa := by
    rw [mbfMixed_eq_mf_bf_toCP]
    simp only [MixedTerm.toCP_land, MixedTerm.toCP_atom, bf_cond, bf_atom, bf_fa,
      BasicForm.leafSubst_cond, BasicForm.leafSubst_tr, BasicForm.leafSubst_fa,
      BasicForm.mf_cond, BasicForm.mf_tr, BasicForm.mf_fa, BasicForm.leftRed_cond,
      BasicForm.leftRed_tr, BasicForm.leftRed_fa, BasicForm.rightRed_fa, hab.symm, ↓reduceIte]
  rw [MixedIffTerm.toMixed_land, MixedIffTerm.toMixed_atom, MixedIffTerm.toMixed_atom, hland] at hm
  let ρ₁ : A → Option Bool := Function.update (fun _ ↦ none) a (some true)
  let ρ₂ : A → Option Bool := Function.update (fun _ ↦ none) a (some false)
  have hdom : SameDom ρ₁ ρ₂ := sameDom_update (fun _ ↦ Iff.rfl) a true false
  have hs := iffXorOnly_sameShape t ρ₁ ρ₂ hdom
  rw [← evalIffOnlyEnv_mf ρ₁, ← evalIffOnlyEnv_mf ρ₂] at hs
  rw [mbfMixed_eq_mf_bf_toCP] at hm
  rw [hm] at hs
  have hρ₁a : ρ₁ a = some true := by simp [ρ₁]
  have hρ₁b : ρ₁ b = none := by simp [ρ₁, hab.symm]
  have hρ₂a : ρ₂ a = some false := by simp [ρ₂]
  simp [evalIffOnlyEnv, hρ₁a, hρ₁b, hρ₂a, BasicForm.sameShape] at hs

/-! #### Conditional-Calculus Proofs without `(CPmem)` (Conclusions) -/

/-- Conclusions: equation `(F9)` holds already in
$\mathrm{CP}(\neg, \land_\ell, \lor_\ell)$ without axiom `(CPmem)`:
$(x \land_\ell \mathsf{F}) \lor_\ell y = (x \lor_\ell \mathsf{T}) \land_\ell y$. -/
theorem cpMixed_f9 {A : Type u} {V : Type v} (x y : MixedTerm A V) :
    CPMixedProv (.lor (.land x .fa) y) (.land (.lor x .tr) y) := by
  have h1 : CPMixedProv (.lor (.land x .fa) y) (.cond .tr (.cond .fa x .fa) y) :=
    .trans (cpMixed_lor_eq_cond (.land x .fa) y)
      (.cond_congr (.refl .tr) (.andDef x .fa) (.refl y))
  have h2 : CPMixedProv (.cond .tr (.cond .fa x .fa) y) (.cond y x y) :=
    .trans (.cp4 .tr .fa x .fa y) (.cond_congr (.cp2 .tr y) (.refl x) (.cp2 .tr y))
  have h3 : CPMixedProv (.cond y x y) (.cond y (.cond .tr x .tr) .fa) :=
    .symm <| .trans (.cp4 y .tr x .tr .fa) (.cond_congr (.cp1 y .fa) (.refl x) (.cp1 y .fa))
  have h4 : CPMixedProv (.cond y (.cond .tr x .tr) .fa) (.land (.lor x .tr) y) :=
    .trans (.cond_congr (.refl y) (.symm (cpMixed_lor_eq_cond x .tr)) (.refl .fa))
      (.symm (.andDef (.lor x .tr) y))
  exact .trans h1 (.trans h2 (.trans h3 h4))

/-- Conclusions: in $\mathrm{CP}$ with $x' := \mathsf{F} \triangleleft x
\triangleright \mathsf{T}$, $(x \triangleleft y \triangleright x')' =
x \triangleleft y' \triangleright x'$. -/
theorem cp_prime_cond_self {A : Type u} {V : Type v} (x y : CPTerm A V) :
    CPProv (.cond .fa (.cond x y (.cond .fa x .tr)) .tr)
      (.cond x (.cond .fa y .tr) (.cond .fa x .tr)) := by
  have hnn : CPProv (.cond .fa (.cond .fa x .tr) .tr) x :=
    .trans (.cp4 .fa .fa x .tr .tr) <|
    .trans (.cond_congr (.cp2 .fa .tr) (.refl x) (.cp1 .fa .tr)) (.cp3 x)
  have hswap : CPProv (.cond (.cond .fa x .tr) y x)
      (.cond x (.cond .fa y .tr) (.cond .fa x .tr)) :=
    .symm <| .trans (.cp4 x .fa y .tr (.cond .fa x .tr))
      (.cond_congr (.cp2 x (.cond .fa x .tr)) (.refl y) (.cp1 x (.cond .fa x .tr)))
  exact .trans (.cp4 .fa x y (.cond .fa x .tr) .tr) <|
    .trans (.cond_congr (.refl _) (.refl y) hnn) hswap

/-- Conclusions: associativity of $\Leftrightarrow_\ell$ holds already in
$\mathrm{CP}(\neg, \land_\ell, \lor_\ell, \Leftrightarrow_\ell)$ without axiom `(CPmem)`. -/
theorem cpMixedIff_liff_assoc {A : Type u} {V : Type v} (x y z : MixedIffTerm A V) :
    CPMixedIffProv (.liff (.liff x y) z) (.liff x (.liff y z)) := by
  have hprime : ∀ a b : MixedIffTerm A V,
      CPMixedIffProv (.cond .fa (.cond a b (.cond .fa a .tr)) .tr)
        (.cond a (.cond .fa b .tr) (.cond .fa a .tr)) := fun a b ↦ by
    have hnn : CPMixedIffProv (.cond .fa (.cond .fa a .tr) .tr) a :=
      .trans (.cp4 .fa .fa a .tr .tr) <|
      .trans (.cond_congr (.cp2 .fa .tr) (.refl a) (.cp1 .fa .tr)) (.cp3 a)
    have hswap : CPMixedIffProv (.cond (.cond .fa a .tr) b a)
        (.cond a (.cond .fa b .tr) (.cond .fa a .tr)) :=
      .symm <| .trans (.cp4 a .fa b .tr (.cond .fa a .tr))
        (.cond_congr (.cp2 a (.cond .fa a .tr)) (.refl b) (.cp1 a (.cond .fa a .tr)))
    exact .trans (.cp4 .fa a b (.cond .fa a .tr) .tr) <|
      .trans (.cond_congr (.refl _) (.refl b) hnn) hswap
  exact .trans (.iffDef (.liff x y) z) <|
    .trans (.cond_congr (.refl z) (.iffDef x y) (.refl (.cond .fa z .tr))) <|
    .trans (.cp4 z y x (.cond .fa y .tr) (.cond .fa z .tr)) <|
    .trans (.cond_congr (.refl _) (.refl x) (.symm (hprime z y))) <|
    .trans (.cond_congr (.symm (.iffDef y z)) (.refl x)
      (.cond_congr (.refl .fa) (.symm (.iffDef y z)) (.refl .tr)))
      (.symm (.iffDef x (.liff y z)))

end Papers.arxiv_2203_09321
