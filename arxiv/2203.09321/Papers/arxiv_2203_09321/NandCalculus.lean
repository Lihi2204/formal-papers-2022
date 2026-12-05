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

public import Papers.arxiv_2203_09321.MSCL

/-!
# $\mathrm{EqMSCL}_{\ell\mathrm{N}}$: Signature, Axioms, and Core Equational Derivations

This module defines the $\ell\mathrm{NAND}$ signature and the three-axiom equational calculus
$\mathrm{EqMSCL}_{\ell\mathrm{N}}$ (Table 5 of Papuc and Ponse, `arXiv:2203.09321`, Section 6)
and derives its core syntactic consequences `(15)`–`(17)`, `(char)`, and `(b1)`–`(b5)`.

## Main definitions

* `Papers.arxiv_2203_09321.NandTerm`: open terms over $\{\uparrow_\ell, \mathsf{T}, \mathsf{F},
  a \mid a \in A\}$ with schematic variables in `V`.
* `Papers.arxiv_2203_09321.NandAxiom`: enumeration of `N1`, `N2`, `N3` (Table 5).
* `Papers.arxiv_2203_09321.EqMSCLNandProvFrom` and `Papers.arxiv_2203_09321.EqMSCLNandProv`:
  equational derivability from subsets of / all of $\mathrm{EqMSCL}_{\ell\mathrm{N}}$.

## Main results

* `Papers.arxiv_2203_09321.eqMSCLNand_prime_prime`,
  `Papers.arxiv_2203_09321.eqMSCLNand_tr_lnand`,
  `Papers.arxiv_2203_09321.eqMSCLNand_eq17`: equations `(15)`–`(17)`.
* `Papers.arxiv_2203_09321.eqMSCLNand_char`: equation `(char)`.
* `Papers.arxiv_2203_09321.eqMSCLNand_b1` through `Papers.arxiv_2203_09321.eqMSCLNand_b5`:
  equations `(b1)`–`(b5)`.
-/

public section

namespace Papers.arxiv_2203_09321

universe u v w

/-- Open terms over the $\ell\mathrm{NAND}$ signature
$\{\uparrow_\ell, \mathsf{T}, \mathsf{F}, a \mid a \in A\}$ with schematic variables in `V`. -/
inductive NandTerm (A : Type u) (V : Type v) : Type max u v
  | tr : NandTerm A V
  | fa : NandTerm A V
  | atom : A → NandTerm A V
  | var : V → NandTerm A V
  | lnand : NandTerm A V → NandTerm A V → NandTerm A V
  deriving DecidableEq

/-- Closed terms over the $\ell\mathrm{NAND}$ signature. -/
abbrev ClosedNandTerm (A : Type u) : Type u := NandTerm A PEmpty.{1}

/-- The abbreviation $x' := x \uparrow_\ell \mathsf{T}$ (Section 6). -/
@[expose] def NandTerm.prime {A : Type u} {V : Type v} (p : NandTerm A V) : NandTerm A V :=
  .lnand p .tr

/-- Simultaneous variable substitution on `NandTerm`. -/
@[expose] def NandTerm.subst {A : Type u} {V : Type v} {W : Type w}
    (σ : V → NandTerm A W) : NandTerm A V → NandTerm A W
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => σ x
  | .lnand p q => .lnand (p.subst σ) (q.subst σ)

/-- Translation of `NandTerm` into `SCLTerm` via $x \uparrow_\ell y = \neg(x \land_\ell y)$. -/
@[expose] def NandTerm.toSCL {A : Type u} {V : Type v} : NandTerm A V → SCLTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .lnand p q => .neg (.land p.toSCL q.toSCL)

/-- Translation of `NandTerm` into `MixedTerm`. -/
@[expose] def NandTerm.toMixed {A : Type u} {V : Type v} (p : NandTerm A V) : MixedTerm A V :=
  p.toSCL.toMixed

/-- Translation of `SCLTerm` into `NandTerm` via equations `(1l)`–`(3l)`. -/
@[expose] def SCLTerm.toNand {A : Type u} {V : Type v} : SCLTerm A V → NandTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => p.toNand.prime
  | .land p q => (NandTerm.lnand p.toNand q.toNand).prime
  | .lor p q => .lnand p.toNand.prime q.toNand.prime

/-- The three axioms of $\mathrm{EqMSCL}_{\ell\mathrm{N}}$ in Table 5. -/
inductive NandAxiom : Type
  | n1 : NandAxiom
  | n2 : NandAxiom
  | n3 : NandAxiom
  deriving DecidableEq

/-- Equational derivability from a subset `ax` of the axioms of
$\mathrm{EqMSCL}_{\ell\mathrm{N}}$ (Table 5). -/
inductive EqMSCLNandProvFrom {A : Type u} {V : Type v} (ax : NandAxiom → Prop) :
    NandTerm A V → NandTerm A V → Prop
  | n1 (h : ax .n1) : EqMSCLNandProvFrom ax .fa (.lnand .tr .tr)
  | n2 (h : ax .n2) (x y : NandTerm A V) :
      EqMSCLNandProvFrom ax (.lnand (.lnand .tr x) (.lnand x y)) x
  | n3 (h : ax .n3) (x y z : NandTerm A V) :
      EqMSCLNandProvFrom ax (.lnand (.lnand x y.prime) z)
        (NandTerm.lnand (.lnand x (NandTerm.lnand y z).prime) (.lnand x.prime z)).prime
  | refl (x : NandTerm A V) : EqMSCLNandProvFrom ax x x
  | symm {x y : NandTerm A V} :
      EqMSCLNandProvFrom ax x y → EqMSCLNandProvFrom ax y x
  | trans {x y z : NandTerm A V} :
      EqMSCLNandProvFrom ax x y → EqMSCLNandProvFrom ax y z → EqMSCLNandProvFrom ax x z
  | lnand_congr {x₁ x₂ y₁ y₂ : NandTerm A V} :
      EqMSCLNandProvFrom ax x₁ x₂ → EqMSCLNandProvFrom ax y₁ y₂ →
      EqMSCLNandProvFrom ax (.lnand x₁ y₁) (.lnand x₂ y₂)

/-- Equational derivability in $\mathrm{EqMSCL}_{\ell\mathrm{N}}$ (Table 5). -/
abbrev EqMSCLNandProv {A : Type u} {V : Type v} (s t : NandTerm A V) : Prop :=
  EqMSCLNandProvFrom (fun _ ↦ True) s t

/-- Substitution admissibility for `EqMSCLNandProvFrom`. -/
theorem EqMSCLNandProvFrom.subst {A : Type u} {V : Type v} {W : Type w}
    {ax : NandAxiom → Prop} (σ : V → NandTerm A W) {s t : NandTerm A V}
    (h : EqMSCLNandProvFrom ax s t) :
    EqMSCLNandProvFrom ax (s.subst σ) (t.subst σ) := by
  induction h with
  | n1 h => exact .n1 h
  | n2 h _ _ => exact .n2 h _ _
  | n3 h _ _ _ => exact .n3 h _ _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | lnand_congr _ _ ih₁ ih₂ => exact .lnand_congr ih₁ ih₂

/-- Congruence for the abbreviation `NandTerm.prime`. -/
theorem EqMSCLNandProvFrom.prime_congr {A : Type u} {V : Type v} {ax : NandAxiom → Prop}
    {x y : NandTerm A V} (h : EqMSCLNandProvFrom ax x y) :
    EqMSCLNandProvFrom ax x.prime y.prime :=
  .lnand_congr h (.refl .tr)

section NandDerivations

variable {A : Type u} {V : Type v}

private abbrev NPr (s t : NandTerm A V) : Prop := EqMSCLNandProv s t
private abbrev nT : NandTerm A V := .tr
private abbrev nF : NandTerm A V := .fa
private abbrev nd (x y : NandTerm A V) : NandTerm A V := .lnand x y
private abbrev pr (x : NandTerm A V) : NandTerm A V := x.prime

private theorem n1' : NPr (A := A) (V := V) (pr nT) nF := .symm (.n1 trivial)
private theorem n2' (x y : NandTerm A V) : NPr (nd (nd nT x) (nd x y)) x := .n2 trivial x y
private theorem n3' (x y z : NandTerm A V) :
    NPr (nd (nd x (pr y)) z) (pr (nd (nd x (pr (nd y z))) (nd (pr x) z))) := .n3 trivial x y z

private theorem cL {x₁ x₂ y : NandTerm A V} (h : NPr x₁ x₂) : NPr (nd x₁ y) (nd x₂ y) :=
  .lnand_congr h (.refl y)
private theorem cR {x y₁ y₂ : NandTerm A V} (h : NPr y₁ y₂) : NPr (nd x y₁) (nd x y₂) :=
  .lnand_congr (.refl x) h

private theorem p_4 (x : NandTerm A V) : NPr (nd nF (nd nT x)) nT :=
  .trans (cL (.n1 trivial)) (n2' nT x)

private theorem p_5 (x : NandTerm A V) : NPr (nd (nd nT x) (pr x)) x := n2' x nT

private theorem p_6 (x : NandTerm A V) : NPr (nd (nd nT (nd nT x)) x) (nd nT x) :=
  .trans (cR (.symm (p_5 x))) (n2' (nd nT x) (pr x))

private theorem p_7 : NPr (A := A) (V := V) (nd nF nF) nT :=
  .trans (cR (.n1 trivial)) (p_4 nT)

private theorem p_8 : NPr (A := A) (V := V) (pr (nd nT nF)) nF :=
  .trans (cR (.symm (p_4 nT))) (n2' nF (nd nT nT))

private theorem p_10 (x y : NandTerm A V) :
    NPr (pr (nd (nd x (pr (pr y))) (pr (pr x)))) (pr (nd x (pr y))) := .symm (n3' x y nT)

private theorem p_13 (x : NandTerm A V) :
    NPr (pr (nd (nd x nF) (nd (pr x) nF))) (nd (nd x (pr nF)) nF) :=
  .symm <| .trans (n3' x nF nF) (.prime_congr (cL (cR (.trans (.prime_congr p_7) n1'))))

private theorem p_14 (x : NandTerm A V) :
    NPr (nd (nd x (pr nF)) nF) (nd (nd x nF) nF) := by
  have h1 : NPr (nd (nd x nF) nF) (pr (nd (nd x nF) (nd (pr x) nF))) :=
    .trans (cL (cR (.n1 trivial))) (.trans (n3' x nT nF) (.prime_congr (cL (cR p_8))))
  exact .trans (.symm (p_13 x)) (.symm h1)

private theorem p_18 (x y : NandTerm A V) :
    NPr (nd (nd x (pr (nd nT (nd nT y)))) y) (nd (nd x nF) y) := by
  have h1 : NPr (nd (nd x (pr (nd nT (nd nT y)))) y)
      (pr (nd (nd x (pr (nd nT y))) (nd (pr x) y))) :=
    .trans (n3' x (nd nT (nd nT y)) y) (.prime_congr (cL (cR (.prime_congr (p_6 y)))))
  have h3 : NPr (nd (nd x nF) y) (pr (nd (nd x (pr (nd nT y))) (nd (pr x) y))) :=
    .trans (cL (cR (.n1 trivial))) (n3' x nT y)
  exact .trans h1 (.symm h3)

private theorem p_20 : NPr (A := A) (V := V) (nd (nd (nd nT nF) nF) nF) nT :=
  .trans (.symm (p_14 (nd nT nF))) (.trans (cL (p_5 nF)) p_7)

private theorem p_36 : NPr (A := A) (V := V) (nd (nd nT nF) nF) (pr nF) :=
  .trans (.symm (p_14 nT)) <| .trans (.symm (p_13 nT)) <|
  .prime_congr (.trans (cR (cL n1')) (.trans (cR p_7) p_8))

private theorem p_50 : NPr (A := A) (V := V) (nd (pr nF) nF) nT :=
  .trans (cL (.symm p_36)) p_20

private theorem p_54 : NPr (A := A) (V := V) (nd nT nF) (pr nF) := by
  have hL : NPr (A := A) (V := V) (pr (nd (nd nF nF) (nd (pr nF) nF))) (pr nF) :=
    .prime_congr (.trans (.lnand_congr p_7 p_50) n1')
  have hR : NPr (A := A) (V := V) (nd (nd nF (pr nF)) nF) (nd nT nF) := .trans (p_14 nF) (cL p_7)
  exact .trans (.symm hR) (.trans (.symm (p_13 nF)) hL)

/-- $\mathrm{EqMSCL}_{\ell\mathrm{N}} \vdash \mathsf{F}' = \mathsf{T}$. -/
theorem eqMSCLNand_prime_fa :
    EqMSCLNandProv (A := A) (V := V) (NandTerm.fa.prime) .tr := by
  have hL : NPr (A := A) (V := V) (nd (nd nT (nd nT nF)) nF) nT :=
    .trans (cL (cR p_54)) <| .trans (p_14 nT) <| .trans (cL p_54) p_50
  exact .trans (.symm p_54) (.trans (.symm (p_6 nF)) hL)

private theorem p_55 (x : NandTerm A V) : NPr (nd (pr nF) (nd nF x)) nF :=
  .trans (cL (.symm p_54)) (n2' nF x)

private theorem p_67 (x : NandTerm A V) : NPr (nd nT (nd nF x)) nF :=
  .trans (cL (.symm eqMSCLNand_prime_fa)) (p_55 x)

private theorem p_68 (x y : NandTerm A V) : NPr (nd nF (nd (nd nF x) y)) (nd nF x) :=
  .trans (cL (.symm (p_67 x))) (n2' (nd nF x) y)

private theorem p_69 (x : NandTerm A V) : NPr (nd nF (pr (nd nF x))) (nd nF x) := p_68 x nT

private theorem p_74 (x : NandTerm A V) : NPr (pr (nd (nd nF x) (nd nT x))) (nd nT x) := by
  have hL : NPr (nd (nd nF (pr nF)) x) (nd nT x) :=
    .trans (cL (cR eqMSCLNand_prime_fa)) (cL eqMSCLNand_prime_fa)
  have hR : NPr (pr (nd (nd nF (pr (nd nF x))) (nd (pr nF) x)))
      (pr (nd (nd nF x) (nd nT x))) :=
    .prime_congr (.lnand_congr (p_69 x) (cL eqMSCLNand_prime_fa))
  exact .trans (.symm hR) (.trans (.symm (n3' nF nF x)) hL)

private theorem p_64 (x : NandTerm A V) :
    NPr (pr (nd (nd nF (pr (pr x))) nF)) (pr (nd nF (pr x))) := by
  have hR : NPr (pr (nd (nd nF (pr (pr x))) (nd (pr nF) nT)))
      (pr (nd (nd nF (pr (pr x))) nF)) :=
    .prime_congr (cR (.trans (cL eqMSCLNand_prime_fa) n1'))
  exact .trans (.symm hR) (.symm (n3' nF x nT))

private theorem p_75 (x : NandTerm A V) : NPr (nd nF (pr (nd nT (nd nT x)))) nT :=
  .trans (.symm (p_68 (pr (nd nT (nd nT x))) x)) <|
  .trans (cR (p_18 nF x)) <| .trans (cR (cL p_7)) (p_4 x)

private theorem p_76 (x : NandTerm A V) :
    NPr (pr (nd nT (nd nT (nd nT x)))) (nd nT (nd nT x)) := by
  have hL : NPr (nd (nd nF (pr nT)) (nd nT x)) (nd nT (nd nT x)) :=
    .trans (cL (cR n1')) (cL p_7)
  have hR : NPr (pr (nd (nd nF (pr (nd nT (nd nT x)))) (nd (pr nF) (nd nT x))))
      (pr (nd nT (nd nT (nd nT x)))) :=
    .prime_congr (.lnand_congr (p_75 x) (cL eqMSCLNand_prime_fa))
  exact .trans (.symm hR) (.trans (.symm (n3' nF nT (nd nT x))) hL)

private theorem p_332 (x : NandTerm A V) :
    NPr (pr (pr (nd nT (pr (pr x))))) (pr (nd nT (pr x))) :=
  .trans (.prime_congr (cR (.symm (.trans (.prime_congr n1') eqMSCLNand_prime_fa)))) (p_10 nT x)

private theorem p_137 (x : NandTerm A V) :
    NPr (pr (nd (nd nF (pr (nd nT x))) nF)) nF := by
  have hL : NPr (pr (nd (nd nF (pr (pr (nd (nd nF x) (nd nT x))))) nF))
      (pr (nd (nd nF (pr (nd nT x))) nF)) :=
    .prime_congr (cL (cR (.prime_congr (p_74 x))))
  have hR : NPr (pr (nd nF (pr (nd (nd nF x) (nd nT x))))) nF :=
    .trans (.prime_congr (cR (p_74 x))) (.trans (.prime_congr (p_4 x)) n1')
  exact .trans (.symm hL) (.trans (p_64 (nd (nd nF x) (nd nT x))) hR)

private theorem p_60 (x : NandTerm A V) : NPr (nd (nd x nF) nF) (nd (pr x) nF) :=
  .trans (.symm (p_14 x)) (cL (cR eqMSCLNand_prime_fa))

private theorem p_73 (x : NandTerm A V) : NPr (nd (pr (nd x nF)) nF) (nd (pr (pr x)) nF) :=
  .trans (.symm (p_60 (nd x nF))) (.trans (cL (p_60 x)) (p_60 (pr x)))

private theorem p_142 (x : NandTerm A V) :
    NPr (nd (pr (pr (nd nF (pr (nd nT x))))) nF) nT :=
  .trans (.symm (p_73 (nd nF (pr (nd nT x))))) (.trans (cL (p_137 x)) p_7)

private theorem p_71 (x y : NandTerm A V) :
    NPr (nd (nd x (pr (nd y nF))) nF) (nd (nd x (pr (pr y))) nF) :=
  .trans (n3' x (nd y nF) nF) <|
  .trans (.prime_congr (cL (cR (.prime_congr (p_60 y))))) (.symm (n3' x (pr y) nF))

private theorem p_132 (x : NandTerm A V) :
    NPr (pr (nd nF (nd (pr x) nF))) (pr (nd nF (pr (pr x)))) := by
  have h13 : NPr (pr (nd (nd x nF) (nd (pr x) nF))) (nd (pr x) nF) :=
    .trans (p_13 x) (cL (cR eqMSCLNand_prime_fa))
  have hB : NPr (pr (nd nF (nd (pr x) nF))) (pr (nd (nd nF (pr (nd (pr x) nF))) nF)) :=
    .trans (.prime_congr (cR (.symm h13))) <|
    .trans (.symm (p_64 (nd (nd x nF) (nd (pr x) nF))))
      (.prime_congr (cL (cR (.prime_congr h13))))
  exact .trans hB (.trans (.prime_congr (p_71 nF (pr x))) (p_64 (pr x)))

private theorem p_163 (x : NandTerm A V) : NPr (nd nF (nd (pr x) nF)) (nd nF (pr (pr x))) :=
  .trans (.symm (p_69 (nd (pr x) nF))) (.trans (cR (p_132 x)) (p_69 (pr (pr x))))

private theorem p_182 (x : NandTerm A V) :
    NPr (nd nF (pr (pr (pr (nd nF (pr (nd nT x))))))) nT :=
  .trans (.symm (p_163 (pr (nd nF (pr (nd nT x)))))) (.trans (cR (p_142 x)) eqMSCLNand_prime_fa)

private theorem p_194 (x : NandTerm A V) :
    NPr (pr (nd nF (pr (pr (nd nF (pr (nd nT x))))))) nF :=
  .trans (.symm (p_64 (pr (nd nF (pr (nd nT x)))))) <|
  .trans (.prime_congr (cL (p_182 x))) <|
  .trans (.prime_congr (.trans p_54 eqMSCLNand_prime_fa)) n1'

private theorem p_195 (x : NandTerm A V) :
    NPr (nd nF (pr (pr (nd nF (pr (nd nT x)))))) nT :=
  .trans (.symm (p_69 (pr (pr (nd nF (pr (nd nT x))))))) (.trans (cR (p_194 x)) p_7)

private theorem p_197 (x : NandTerm A V) : NPr (pr (nd nF (pr (nd nT x)))) nF :=
  .trans (.prime_congr (.symm (p_69 (pr (nd nT x))))) <|
  .trans (.symm (p_64 (nd nF (pr (nd nT x))))) <|
  .trans (.prime_congr (cL (p_195 x))) <|
  .trans (.prime_congr (.trans p_54 eqMSCLNand_prime_fa)) n1'

private theorem p_198 (x : NandTerm A V) : NPr (nd nF (pr (nd nT x))) nT :=
  .trans (.symm (p_69 (pr (nd nT x)))) (.trans (cR (p_197 x)) p_7)

private theorem p_200 (x : NandTerm A V) : NPr (pr (nd nT (nd nT x))) (nd nT x) := by
  have hL : NPr (nd (nd nF (pr nT)) x) (nd nT x) := .trans (cL (cR n1')) (cL p_7)
  have hR : NPr (pr (nd (nd nF (pr (nd nT x))) (nd (pr nF) x))) (pr (nd nT (nd nT x))) :=
    .prime_congr (.lnand_congr (p_198 x) (cL eqMSCLNand_prime_fa))
  exact .trans (.symm hR) (.trans (.symm (n3' nF nT x)) hL)

private theorem p_368 (x : NandTerm A V) : NPr (nd nT (nd nT x)) (pr (nd nT x)) := by
  have hy1 := p_76 x
  have hy2 : NPr (pr (pr (nd nT (nd nT (nd nT x))))) (nd nT x) :=
    .trans (.prime_congr hy1) (p_200 x)
  have hL : NPr (pr (pr (nd nT (pr (pr (nd nT (nd nT (nd nT x)))))))) (pr (nd nT x)) :=
    .trans (.prime_congr (.prime_congr (cR hy2))) (.prime_congr (p_200 x))
  have hR : NPr (pr (nd nT (pr (nd nT (nd nT (nd nT x)))))) (nd nT (nd nT x)) :=
    .trans (.prime_congr (cR hy1)) (p_76 x)
  exact .trans (.symm hR) (.trans (.symm (p_332 (nd nT (nd nT (nd nT x))))) hL)

private theorem p_387 (x : NandTerm A V) : NPr (pr (pr (nd nT x))) (nd nT x) :=
  .trans (.prime_congr (.symm (p_368 x))) (p_200 x)

private theorem p_402 (x : NandTerm A V) : NPr (nd nT (pr (pr x))) (pr (nd nT (pr x))) :=
  .trans (.symm (p_387 (pr (pr x)))) (p_332 x)

private theorem p_386 (x : NandTerm A V) : NPr (pr (nd nT (pr (nd nT x)))) (pr (nd nT x)) := by
  have hL : NPr (pr (nd (nd nF (nd nT x)) (nd nT (nd nT x)))) (pr (nd nT (pr (nd nT x)))) :=
    .prime_congr (.lnand_congr (p_4 x) (p_368 x))
  exact .trans (.symm hL) (.trans (p_74 (nd nT x)) (p_368 x))

private theorem p_389 (x : NandTerm A V) : NPr (nd nT (pr (nd nT x))) (nd nT x) :=
  .trans (.symm (p_387 (pr (nd nT x)))) (.trans (.prime_congr (p_386 x)) (p_387 x))

private theorem p_418 (x : NandTerm A V) : NPr (pr (nd nT (pr x))) (pr x) := by
  have hL : NPr (nd (nd nT (nd nT (pr (pr x)))) (pr (pr x))) (pr x) :=
    .trans (cL (cR (p_402 x))) (.trans (cL (p_389 (pr x))) (p_5 (pr x)))
  exact .trans (.symm (p_402 x)) (.trans (.symm (p_6 (pr (pr x)))) hL)

private theorem p_425 (x : NandTerm A V) : NPr (nd nT (pr x)) (pr (pr x)) :=
  .trans (.symm (p_387 (pr x))) (.prime_congr (p_418 x))

private theorem p_423 (x : NandTerm A V) : NPr (nd nF (pr x)) nT :=
  .trans (cR (.symm (p_418 x))) (p_198 (pr x))

/-- Equation `(b2)`: $\mathrm{EqMSCL}_{\ell\mathrm{N}} \vdash
\mathsf{F} \uparrow_\ell x = \mathsf{T}$. -/
theorem eqMSCLNand_b2 (x : NandTerm A V) : EqMSCLNandProv (.lnand .fa x) .tr :=
  .trans (.symm (p_69 x)) (p_423 (nd nF x))

private theorem p_378 (x : NandTerm A V) : NPr (nd (pr (nd nT x)) x) (nd nT x) :=
  .trans (cL (.symm (p_368 x))) (p_6 x)

private theorem p_451 (x : NandTerm A V) : NPr (nd (pr x) (pr x)) (pr (pr x)) :=
  .trans (cL (.symm (p_418 x))) (.trans (p_378 (pr x)) (p_425 x))

private theorem p_453 (x : NandTerm A V) : NPr (pr (pr (pr x))) (pr x) :=
  .trans (.symm (p_451 (pr x))) (.trans (cL (.symm (p_425 x))) (p_5 (pr x)))

private theorem p_454 (x y : NandTerm A V) : NPr (nd (pr (pr x)) y) (pr (pr (nd x y))) := by
  have hR : NPr (pr (nd (nd nT (pr (nd x y))) (nd (pr nT) y))) (pr (pr (nd x y))) :=
    .trans (.prime_congr (.lnand_congr (p_425 (nd x y)) (.trans (cL n1') (eqMSCLNand_b2 y))))
      (.prime_congr (p_453 (nd x y)))
  exact .trans (cL (.symm (p_425 x))) (.trans (n3' nT x y) hR)

private theorem p_525 (x y : NandTerm A V) : NPr (pr (pr (nd (nd nT x) y))) (nd (nd nT x) y) :=
  .trans (.symm (p_454 (nd nT x) y)) (cL (p_387 x))

/-- Equation `(15)`: $\mathrm{EqMSCL}_{\ell\mathrm{N}} \vdash x'' = x$. -/
theorem eqMSCLNand_prime_prime (x : NandTerm A V) : EqMSCLNandProv x.prime.prime x :=
  .trans (.prime_congr (.prime_congr (.symm (p_5 x)))) (.trans (p_525 x (pr x)) (p_5 x))

/-- Equation `(16)`: $\mathrm{EqMSCL}_{\ell\mathrm{N}} \vdash
\mathsf{T} \uparrow_\ell x = x'$. -/
theorem eqMSCLNand_tr_lnand (x : NandTerm A V) : EqMSCLNandProv (.lnand .tr x) x.prime :=
  .trans (cR (.symm (eqMSCLNand_prime_prime x))) <|
  .trans (p_425 (pr x)) (eqMSCLNand_prime_prime (pr x))

/-- Equation `(17)`: $\mathrm{EqMSCL}_{\ell\mathrm{N}} \vdash
x \uparrow_\ell (x' \uparrow_\ell y) = x'$. -/
theorem eqMSCLNand_eq17 (x y : NandTerm A V) :
    EqMSCLNandProv (.lnand x (.lnand x.prime y)) x.prime :=
  .trans (cL (.symm (.trans (eqMSCLNand_tr_lnand (pr x)) (eqMSCLNand_prime_prime x))))
    (n2' (pr x) y)

private theorem n2_prime (x y : NandTerm A V) : NPr (nd (pr x) (nd x y)) x :=
  .trans (cL (.symm (eqMSCLNand_tr_lnand x))) (n2' x y)

private theorem eq_xx (x : NandTerm A V) : NPr (nd x x) (pr x) :=
  .trans (cL (.symm (eqMSCLNand_prime_prime x))) <|
  .trans (cR (.symm (n2_prime x nT))) (n2_prime (pr x) (nd x nT))

private theorem eq_xy_x' (x y : NandTerm A V) : NPr (nd (nd x y) x) (nd x (pr y)) := by
  have h1 : NPr (pr (nd x (pr y))) (pr (nd (nd x y) x)) :=
    .trans (n3' x y nT)
      (.prime_congr (.lnand_congr (cR (eqMSCLNand_prime_prime y)) (eqMSCLNand_prime_prime x)))
  exact .trans (.symm (eqMSCLNand_prime_prime _))
    (.trans (.prime_congr (.symm h1)) (eqMSCLNand_prime_prime _))

private theorem eq_xy_x (x y : NandTerm A V) : NPr (nd (nd x (pr y)) x) (nd x y) :=
  .trans (eq_xy_x' x (pr y)) (cR (eqMSCLNand_prime_prime y))

private theorem eq_xp_x (x : NandTerm A V) : NPr (nd (pr x) x) (nd x nF) :=
  .trans (cL (cR (.symm eqMSCLNand_prime_fa))) (eq_xy_x x nF)

private theorem eq_x_xp (x : NandTerm A V) : NPr (nd x (pr x)) (nd x nF) :=
  .trans (.symm (eq_xy_x' x x)) (.trans (cL (eq_xx x)) (eq_xp_x x))

private theorem eq_xp_F (x : NandTerm A V) : NPr (nd (pr x) nF) (nd x nF) :=
  .trans (.symm (eq_xp_x (pr x))) (.trans (cL (eqMSCLNand_prime_prime x)) (eq_x_xp x))

/-- Equation `(b3)`: $\mathrm{EqMSCL}_{\ell\mathrm{N}} \vdash
x' \uparrow_\ell (x' \uparrow_\ell \mathsf{F}) = x$. -/
theorem eqMSCLNand_b3 (x : NandTerm A V) :
    EqMSCLNandProv (.lnand x.prime (.lnand x.prime .fa)) x :=
  .trans (cR (eq_xp_F x)) (n2_prime x nF)

private theorem eq_xF_y (x y : NandTerm A V) :
    NPr (nd (nd x nF) y) (pr (nd (nd x y) (nd (pr x) y))) :=
  .trans (cL (cR (.n1 trivial))) <|
  .trans (n3' x nT y) <|
  .prime_congr (cL (cR (.trans (.prime_congr (eqMSCLNand_tr_lnand y)) (eqMSCLNand_prime_prime y))))

private theorem eq_s2_14 (x y : NandTerm A V) :
    NPr (pr (nd (nd x nF) (nd (pr x) y))) (nd (pr x) y) :=
  .symm <| .trans (cL (cR (.symm eqMSCLNand_prime_fa))) <|
  .trans (n3' x nF y) <|
  .prime_congr (cL (cR (.trans (.prime_congr (eqMSCLNand_b2 _)) n1')))

private theorem eq_s2_40 (x y : NandTerm A V) :
    NPr (nd (nd x nF) (nd x y)) (pr (nd x (pr (nd x y)))) :=
  .trans (eq_xF_y x (nd x y)) (.prime_congr (.trans (cR (n2_prime x y)) (eq_xy_x' x (nd x y))))

private theorem eq_s2_86 (x y : NandTerm A V) : NPr (nd x (pr (nd x y))) (nd x y) := by
  have h2 : NPr (pr (nd (nd x nF) (nd x y))) (nd x y) :=
    .trans (.prime_congr (.lnand_congr (.symm (eq_xp_F x))
      (cL (.symm (eqMSCLNand_prime_prime x))))) <|
    .trans (eq_s2_14 (pr x) y) (cL (eqMSCLNand_prime_prime x))
  exact .trans (.symm (eqMSCLNand_prime_prime _)) (.trans (.prime_congr (.symm (eq_s2_40 x y))) h2)

/-- Right-side self-absorption: $\mathrm{EqMSCL}_{\ell\mathrm{N}} \vdash
x \uparrow_\ell (x \uparrow_\ell y) = x \uparrow_\ell y'$. -/
theorem eqMSCLNand_self_lnand (x y : NandTerm A V) :
    EqMSCLNandProv (.lnand x (.lnand x y)) (.lnand x y.prime) :=
  .trans (cR (.symm (eqMSCLNand_prime_prime (nd x y)))) <|
  .trans (.symm (eq_xy_x' x (pr (nd x y)))) <|
  .trans (cL (eq_s2_86 x y)) (eq_xy_x' x y)

private theorem r_72 (x y : NandTerm A V) : NPr (nd x (pr (nd (pr x) y))) (nd x nF) :=
  .trans (.symm (eq_xy_x' x (nd (pr x) y))) (.trans (cL (eqMSCLNand_eq17 x y)) (eq_xp_x x))

private theorem r_140 (x y : NandTerm A V) : NPr (nd (nd x nF) (nd x y)) (pr (nd x y)) :=
  .trans (eq_s2_40 x y) (.prime_congr (eq_s2_86 x y))

private theorem r_23 (x y z : NandTerm A V) :
    NPr (nd (nd x (pr (nd y z))) (nd (pr x) z)) (pr (nd (nd x (pr y)) z)) :=
  .trans (.symm (eqMSCLNand_prime_prime _)) (.prime_congr (.symm (n3' x y z)))

private theorem r_38 (x y z : NandTerm A V) :
    NPr (nd (nd x (pr y)) (nd x z)) (pr (nd x (nd y (nd x z)))) :=
  .trans (n3' x y (nd x z)) <|
  .prime_congr (.trans (cR (n2_prime x z)) (eq_xy_x x (nd y (nd x z))))

private theorem r_702 (x y z : NandTerm A V) :
    NPr (pr (nd x (nd (nd (pr x) y) (nd x z)))) (pr (nd x z)) :=
  .trans (.symm (r_38 x (nd (pr x) y) z)) (.trans (cL (r_72 x y)) (r_140 x z))

/-- Variant of `(b4)` for the negated guard:
$\mathrm{EqMSCL}_{\ell\mathrm{N}} \vdash
x \uparrow_\ell ((x' \uparrow_\ell y) \uparrow_\ell (x \uparrow_\ell z)) = x \uparrow_\ell z$. -/
theorem eqMSCLNand_b4_alt (x y z : NandTerm A V) :
    EqMSCLNandProv (.lnand x (.lnand (.lnand x.prime y) (.lnand x z))) (.lnand x z) :=
  .trans (.symm (eq_s2_86 x _)) (.trans (cR (r_702 x y z)) (eq_s2_86 x z))

private theorem r_15 (x y z : NandTerm A V) :
    NPr (nd (nd x (pr y)) (pr (nd y z)))
      (pr (nd (nd x (pr (nd y z))) (nd (pr x) (pr (nd y z))))) :=
  .trans (n3' x y (pr (nd y z))) (.prime_congr (cL (cR (.prime_congr (eq_s2_86 y z)))))

private theorem r_86 (x y : NandTerm A V) :
    NPr (nd (nd x y) (pr y)) (pr (nd (nd x (pr y)) (nd (pr x) (pr y)))) := by
  have hy : NPr (pr (nd (pr y) (pr y))) (pr y) :=
    .prime_congr (.trans (eq_xx (pr y)) (eqMSCLNand_prime_prime y))
  have hL : NPr (nd (nd x (pr (pr y))) (pr (nd (pr y) (pr y)))) (nd (nd x y) (pr y)) :=
    .lnand_congr (cR (eqMSCLNand_prime_prime y)) hy
  have hR : NPr (pr (nd (nd x (pr (nd (pr y) (pr y)))) (nd (pr x) (pr (nd (pr y) (pr y))))))
      (pr (nd (nd x (pr y)) (nd (pr x) (pr y)))) :=
    .prime_congr (.lnand_congr (cR hy) (cR hy))
  exact .trans (.symm hL) (.trans (r_15 x (pr y) (pr y)) hR)

private theorem r_99 (x : NandTerm A V) : NPr (nd (nd x nF) nF) (nd x nF) :=
  .trans (p_60 x) (eq_xp_F x)

private theorem r_159 (x y : NandTerm A V) :
    NPr (nd (nd x nF) (pr y)) (pr (nd (nd x nF) y)) :=
  .trans (.symm (eqMSCLNand_self_lnand (nd x nF) y)) <|
  .trans (cL (.symm (r_99 x))) (r_140 (nd x nF) y)

private theorem r_2684 (x y : NandTerm A V) :
    NPr (nd (nd x y) (pr y)) (pr (nd (nd x nF) y)) :=
  .trans (r_86 x y) (.trans (.symm (eq_xF_y x (pr y))) (r_159 x y))

private theorem r_1453 (x y : NandTerm A V) :
    NPr (nd (nd (pr x) y) (nd x y)) (pr (nd (nd x nF) y)) := by
  have h1 : NPr (nd (nd x nF) y) (pr (nd (nd (pr x) y) (nd x y))) :=
    .trans (cL (.symm (eq_xp_F x))) <|
    .trans (eq_xF_y (pr x) y) (.prime_congr (cR (cL (eqMSCLNand_prime_prime x))))
  exact .trans (.symm (eqMSCLNand_prime_prime _)) (.prime_congr (.symm h1))

private theorem r_3733 (x y : NandTerm A V) :
    NPr (nd x (pr (nd (nd x nF) y))) (nd x y) :=
  .trans (cR (.symm (r_1453 x y))) (eqMSCLNand_b4_alt x y y)

private theorem r_3806 (x y : NandTerm A V) : NPr (nd x (nd (nd x y) (pr y))) (nd x y) :=
  .trans (cR (r_2684 x y)) (r_3733 x y)

private theorem r_84 (x y : NandTerm A V) : NPr (nd (pr (nd x y)) x) (nd x y) := by
  have hL : NPr (nd (nd (pr (nd x y)) (pr x)) (pr (nd x y))) (nd (pr (nd x y)) x) :=
    .trans (eq_xy_x' (pr (nd x y)) (pr x)) (cR (eqMSCLNand_prime_prime x))
  have hR : NPr (pr (nd (nd (pr (nd x y)) (pr (nd x y)))
        (nd (pr (pr (nd x y))) (pr (nd x y))))) (nd x y) :=
    .trans (.prime_congr (.lnand_congr (.trans (eq_xx (pr (nd x y))) (eqMSCLNand_prime_prime _))
      (.trans (cL (eqMSCLNand_prime_prime _)) (eq_x_xp (nd x y))))) <|
    .trans (.prime_congr (eqMSCLNand_self_lnand (nd x y) nF)) <|
    .trans (.prime_congr (cR eqMSCLNand_prime_fa)) (eqMSCLNand_prime_prime _)
  exact .trans (.symm hL) (.trans (r_15 (pr (nd x y)) x y) hR)

private theorem r_158 (x y : NandTerm A V) :
    NPr (nd (nd x y) (nd x nF)) (pr (nd x y)) :=
  .trans (cL (.symm (.trans (.prime_congr (r_140 x y)) (eqMSCLNand_prime_prime _)))) <|
  .trans (r_84 (nd x nF) (nd x y)) (r_140 x y)

private theorem r_214 (x y : NandTerm A V) : NPr (nd x (pr (nd y x))) (nd x y) := by
  have hR : NPr (pr (nd (nd x (pr (nd y x))) (nd (pr x) x))) (nd x (pr (nd y x))) :=
    .trans (.prime_congr (cR (eq_xp_x x))) <|
    .trans (.prime_congr (r_158 x (pr (nd y x)))) (eqMSCLNand_prime_prime _)
  exact .trans (.symm hR) (.trans (.symm (n3' x y x)) (eq_xy_x x y))

/-- Equation `(b4)`: $\mathrm{EqMSCL}_{\ell\mathrm{N}} \vdash
x \uparrow_\ell ((x \uparrow_\ell y) \uparrow_\ell (x' \uparrow_\ell z)) = x \uparrow_\ell y$. -/
theorem eqMSCLNand_b4 (x y z : NandTerm A V) :
    EqMSCLNandProv (.lnand x (.lnand (.lnand x y) (.lnand x.prime z))) (.lnand x y) := by
  have hL : NPr (nd x (nd (nd x (nd (nd (pr x) z) (nd x y))) (pr (nd (nd (pr x) z) (nd x y)))))
      (nd x (nd (nd x y) (nd (pr x) z))) :=
    cR (.trans (cL (eqMSCLNand_b4_alt x z y)) (r_214 (nd x y) (nd (pr x) z)))
  exact .trans (.symm hL) (.trans (r_3806 x (nd (nd (pr x) z) (nd x y))) (eqMSCLNand_b4_alt x z y))

private theorem r_4356 (x y z : NandTerm A V) :
    NPr (nd x (pr (nd (nd x (pr y)) z))) (nd x (pr (nd y z))) :=
  .trans (cR (.symm (r_23 x y z))) (eqMSCLNand_b4 x (pr (nd y z)) z)

private theorem r_7425 (x y z : NandTerm A V) :
    NPr (nd x (pr (nd (nd (pr x) y) z))) (nd x z) :=
  .trans (.symm (r_4356 x (nd (pr x) y) z)) <|
  .trans (cR (.prime_congr (cL (r_72 x y)))) (r_3733 x z)

private theorem r_7582 (x y z : NandTerm A V) :
    NPr (nd x (pr (nd y (nd (pr x) z)))) (nd x y) :=
  .trans (.symm (r_7425 x z (pr (nd y (nd (pr x) z))))) <|
  .trans (cR (.prime_congr (r_214 (nd (pr x) z) y))) (r_7425 x z y)

private theorem r_238 (x y : NandTerm A V) : NPr (nd x (nd y x)) (nd x (pr y)) :=
  .trans (cR (.symm (eqMSCLNand_prime_prime (nd y x)))) <|
  .trans (.symm (eqMSCLNand_self_lnand x (pr (nd y x)))) <|
  .trans (cR (r_214 x y)) (eqMSCLNand_self_lnand x y)

/-- Equation `(char)`: $\mathrm{EqMSCL}_{\ell\mathrm{N}} \vdash
((x \uparrow_\ell y) \uparrow_\ell (x' \uparrow_\ell z))' =
(x \uparrow_\ell y') \uparrow_\ell (x' \uparrow_\ell z')$. -/
theorem eqMSCLNand_char (x y z : NandTerm A V) :
    EqMSCLNandProv (NandTerm.lnand (.lnand x y) (.lnand x.prime z)).prime
      (.lnand (.lnand x y.prime) (.lnand x.prime z.prime)) := by
  have hL : NPr (nd (nd x (pr y)) (nd (nd (pr x) z) (pr x)))
      (nd (nd x (pr y)) (nd (pr x) (pr z))) := cR (eq_xy_x' (pr x) z)
  have hR1 : NPr (nd x (pr (nd y (nd (nd (pr x) z) (pr x))))) (nd x y) :=
    .trans (cR (.prime_congr (cR (eq_xy_x' (pr x) z)))) (r_7582 x y (pr z))
  have hR2 : NPr (nd (pr x) (nd (nd (pr x) z) (pr x))) (nd (pr x) z) :=
    .trans (r_238 (pr x) (nd (pr x) z)) (eq_s2_86 (pr x) z)
  exact .symm <| .trans (.symm hL) <|
    .trans (n3' x y (nd (nd (pr x) z) (pr x))) (.prime_congr (.lnand_congr hR1 hR2))

private theorem r_7420 (x y z : NandTerm A V) :
    NPr (nd x (nd (nd x (pr y)) z)) (nd x (nd y z)) :=
  .trans (cR (.symm (eqMSCLNand_prime_prime _))) <|
  .trans (.symm (eqMSCLNand_self_lnand x (pr (nd (nd x (pr y)) z)))) <|
  .trans (cR (r_4356 x y z)) <|
  .trans (eqMSCLNand_self_lnand x (pr (nd y z))) (cR (eqMSCLNand_prime_prime _))

private theorem r_8412 (x y z : NandTerm A V) :
    NPr (nd x (nd (nd x y) z)) (nd x (nd (pr y) z)) :=
  .trans (cR (cL (cR (.symm (eqMSCLNand_prime_prime y))))) (r_7420 x (pr y) z)

private theorem r_8966 (x y z : NandTerm A V) :
    NPr (nd x (nd (pr (nd x y)) z)) (nd x (nd y z)) :=
  .trans (.symm (r_8412 x (nd x y) z)) (.trans (cR (cL (eqMSCLNand_self_lnand x y))) (r_7420 x y z))

private theorem r_9160 (x y z : NandTerm A V) :
    NPr (nd x (pr (nd (pr (nd x y)) z))) (nd x (pr (nd y z))) :=
  .trans (.symm (eqMSCLNand_self_lnand x _)) <|
  .trans (cR (r_8966 x y z)) (eqMSCLNand_self_lnand x _)

private theorem r_8975 (x y z : NandTerm A V) :
    NPr (nd x (nd (pr (nd y x)) z)) (nd x (nd y z)) :=
  .trans (.symm (r_8412 x (nd y x) z)) (.trans (cR (cL (r_238 x y))) (r_7420 x y z))

private theorem r_9403 (x y z : NandTerm A V) :
    NPr (nd x (nd y (nd x z))) (nd x (nd y (pr z))) :=
  .trans (cR (.symm (r_8966 y x z))) <|
  .trans (.symm (r_8975 x y (nd (pr (nd y x)) z))) <|
  .trans (cR (eqMSCLNand_self_lnand (pr (nd y x)) z)) (r_8975 x y (pr z))

private theorem r_9516 (x y z : NandTerm A V) :
    NPr (nd (nd x (pr y)) (nd x z)) (pr (nd x (nd y (pr z)))) :=
  .trans (r_38 x y z) (.prime_congr (r_9403 x y z))

private theorem r_13459 (x y z : NandTerm A V) :
    NPr (nd (nd x y) (nd x z)) (pr (nd x (nd (pr y) (pr z)))) :=
  .trans (cL (cR (.symm (eqMSCLNand_prime_prime y)))) (r_9516 x (pr y) z)

private theorem nand_dist (x y z : NandTerm A V) :
    NPr (nd x (nd y z)) (pr (nd (nd x (pr y)) (nd x (pr z)))) :=
  .trans (cR (.lnand_congr (.symm (eqMSCLNand_prime_prime y))
      (.symm (eqMSCLNand_prime_prime z)))) <|
  .trans (.symm (eqMSCLNand_prime_prime _)) (.prime_congr (.symm (r_13459 x (pr y) (pr z))))

/-- Equation `(b5)`: $\mathrm{EqMSCL}_{\ell\mathrm{N}} \vdash
x \uparrow_\ell ((y \uparrow_\ell z) \uparrow_\ell (y' \uparrow_\ell w)) =
x \uparrow_\ell ((y \uparrow_\ell (x \uparrow_\ell z')) \uparrow_\ell
(y' \uparrow_\ell (x \uparrow_\ell w')))$. -/
theorem eqMSCLNand_b5 (x y z w : NandTerm A V) :
    EqMSCLNandProv (.lnand x (.lnand (.lnand y z) (.lnand y.prime w)))
      (.lnand x (.lnand (.lnand y (.lnand x z.prime)) (.lnand y.prime (.lnand x w.prime)))) := by
  have hsub : ∀ u v : NandTerm A V,
      NPr (nd x (pr (nd u (nd x (pr v))))) (nd x (pr (nd u v))) := fun u v ↦
    .trans (.symm (eqMSCLNand_self_lnand x _)) <|
    .trans (cR (.trans (r_9403 x u (pr v)) (cR (cR (eqMSCLNand_prime_prime v)))))
      (eqMSCLNand_self_lnand x _)
  exact .trans (nand_dist x (nd y z) (nd (pr y) w)) <|
    .trans (.prime_congr (.lnand_congr (.symm (hsub y z)) (.symm (hsub (pr y) w)))) <|
    .symm (nand_dist x (nd y (nd x (pr z))) (nd (pr y) (nd x (pr w))))

private theorem r_12546 (x y z : NandTerm A V) :
    NPr (nd (pr (nd x y)) (pr (nd x z))) (nd (pr (nd x y)) z) :=
  .symm <| .trans (.symm (eq_s2_86 (pr (nd x y)) z)) <|
  .trans (cR (.prime_congr (cL (.prime_congr (.symm (r_84 x y)))))) (r_9160 (pr (nd x y)) x z)

private theorem r_16350 (x y z : NandTerm A V) :
    NPr (nd (pr (nd (pr (nd x y)) z)) x) (nd (pr (nd x y)) z) :=
  .trans (.symm (r_12546 (pr (nd x y)) z x)) <|
  .trans (cR (.prime_congr (r_84 x y))) (r_84 (pr (nd x y)) z)

private theorem r_217 (x y : NandTerm A V) : NPr (nd (nd x (pr y)) nF) (nd x (pr (nd y nF))) :=
  .trans (n3' x y nF) <| .trans (.prime_congr (cR (eq_xp_F x))) <|
  .trans (.prime_congr (r_158 x (pr (nd y nF)))) (eqMSCLNand_prime_prime _)

private theorem r_275 (x y : NandTerm A V) : NPr (nd (nd x y) nF) (nd x (pr (nd y nF))) :=
  .trans (cL (cR (.symm (eqMSCLNand_prime_prime y)))) <|
  .trans (r_217 x (pr y)) (cR (.prime_congr (eq_xp_F y)))

private theorem r_31 (x : NandTerm A V) : NPr (nd (nd x nF) x) (pr x) :=
  .trans (cL (cR (.n1 trivial))) (eq_xy_x x nT)

private theorem r_67 (x : NandTerm A V) : NPr (nd (nd x nF) (pr x)) x :=
  .trans (cL (.symm (eq_xp_F x))) (.trans (r_31 (pr x)) (eqMSCLNand_prime_prime x))

private theorem r_350 (x y : NandTerm A V) :
    NPr (nd (nd x (pr (nd y nF))) (pr (nd x y))) (nd x y) :=
  .trans (cL (.symm (r_275 x y))) (r_67 (nd x y))

private theorem r_19105 (x y z : NandTerm A V) :
    NPr (nd (pr (nd (pr (nd x y)) z)) (nd x nF)) (nd (pr (nd x y)) z) := by
  have hL : NPr (nd (nd (pr (nd (pr (nd x y)) z)) (pr (nd x nF)))
        (pr (nd (pr (nd (pr (nd x y)) z)) x)))
      (nd (pr (nd (pr (nd x y)) z)) (nd x nF)) :=
    .trans (cR (.prime_congr (r_16350 x y z)))
      (eq_xy_x (pr (nd (pr (nd x y)) z)) (nd x nF))
  exact .trans (.symm hL) (.trans (r_350 (pr (nd (pr (nd x y)) z)) x) (r_16350 x y z))

private theorem r_97 (x y z : NandTerm A V) :
    NPr (nd (nd x (nd y z)) (pr (nd y z))) (nd (nd x (pr y)) (pr (nd y z))) := by
  have hL : NPr (nd (nd x (pr (pr (nd y z)))) (pr (nd (pr (nd y z)) y)))
      (nd (nd x (nd y z)) (pr (nd y z))) :=
    .lnand_congr (cR (eqMSCLNand_prime_prime _)) (.prime_congr (r_84 y z))
  have hR : NPr (pr (nd (nd x (pr (nd (pr (nd y z)) y))) (nd (pr x) (pr (nd (pr (nd y z)) y)))))
      (nd (nd x (pr y)) (pr (nd y z))) :=
    .trans (.prime_congr (.lnand_congr (cR (.prime_congr (r_84 y z)))
      (cR (.prime_congr (r_84 y z))))) (.symm (r_15 x y z))
  exact .trans (.symm hL) (.trans (r_15 x (pr (nd y z)) y) hR)

private theorem r_239 (x y : NandTerm A V) :
    NPr (nd (nd x (pr y)) (pr (nd y x))) (pr (nd (nd x y) (nd (pr x) (pr (nd y x))))) :=
  .trans (r_15 x y x) (.prime_congr (cL (r_214 x y)))

private theorem r_7575 (x y z : NandTerm A V) :
    NPr (nd x (nd (pr (nd (pr x) y)) z)) (pr x) :=
  .trans (.symm (r_7425 x y (nd (pr (nd (pr x) y)) z))) <|
  .trans (cR (.prime_congr (eqMSCLNand_eq17 (nd (pr x) y) z))) <|
  .trans (cR (eqMSCLNand_prime_prime _)) (eqMSCLNand_eq17 x y)

private theorem r_7699 (x y z : NandTerm A V) :
    NPr (nd (pr x) (nd (pr (nd x y)) z)) x :=
  .trans (cR (cL (.prime_congr (cL (.symm (eqMSCLNand_prime_prime x)))))) <|
  .trans (r_7575 (pr x) y z) (eqMSCLNand_prime_prime x)

private theorem r_9198 (x y z : NandTerm A V) :
    NPr (pr (nd (nd x nF) (nd (pr (nd x y)) z))) (nd x (pr (nd y z))) :=
  .trans (.symm (r_1453 x (nd (pr (nd x y)) z))) <|
  .trans (.lnand_congr (r_7699 x y z) (r_8966 x y z)) (eqMSCLNand_self_lnand x (nd y z))

private theorem r_490 (x y : NandTerm A V) : NPr (nd (pr (nd x nF)) y) (nd x nF) :=
  .trans (cR (.symm (eqMSCLNand_prime_prime y))) <|
  .trans (.symm (eqMSCLNand_self_lnand (pr (nd x nF)) (pr y))) <|
  .trans (cR (cL (.prime_congr (.symm (r_99 x))))) <|
  .trans (cR (cL (.prime_congr (cL (.symm (eqMSCLNand_prime_prime (nd x nF))))))) <|
  .trans (r_7575 (pr (nd x nF)) nF (pr y)) (eqMSCLNand_prime_prime _)

/-- Associativity in $\mathrm{EqMSCL}_{\ell\mathrm{N}}$:
$(x \uparrow_\ell y)' \uparrow_\ell z = x \uparrow_\ell (y \uparrow_\ell z)'$. -/
theorem eqMSCLNand_assoc (x y z : NandTerm A V) :
    EqMSCLNandProv (.lnand (NandTerm.lnand x y).prime z)
      (.lnand x (NandTerm.lnand y z).prime) := by
  have hba : NPr (pr (nd (pr (nd (pr (nd x y)) z)) (nd x nF))) (pr (nd (pr (nd x y)) z)) :=
    .prime_congr (r_19105 x y z)
  have hL : NPr (nd (nd (nd x nF) (pr (pr (nd (pr (nd x y)) z))))
        (pr (nd (pr (nd (pr (nd x y)) z)) (nd x nF))))
      (nd (pr (nd x y)) z) :=
    .trans (.lnand_congr (cR (eqMSCLNand_prime_prime _)) hba) <|
    .trans (r_97 (nd x nF) (pr (nd x y)) z) <|
    .trans (cL (cR (eqMSCLNand_prime_prime _))) <|
    .trans (cL (r_140 x y)) (eq_s2_86 (pr (nd x y)) z)
  have hR : NPr (pr (nd (nd (nd x nF) (pr (nd (pr (nd x y)) z)))
        (nd (pr (nd x nF)) (pr (nd (pr (nd (pr (nd x y)) z)) (nd x nF))))))
      (nd x (pr (nd y z))) :=
    .trans (.prime_congr (.lnand_congr (r_159 x (nd (pr (nd x y)) z)) (r_490 x _))) <|
    .trans (.prime_congr (r_84 (nd x nF) (nd (pr (nd x y)) z))) (r_9198 x y z)
  exact .trans (.symm hL) (.trans (r_239 (nd x nF) (pr (nd (pr (nd x y)) z))) hR)

private theorem r_7576 (x y z : NandTerm A V) :
    NPr (nd x (nd (nd (pr x) y) z)) (nd x (pr z)) :=
  .trans (cR (.symm (eqMSCLNand_prime_prime _))) <|
  .trans (.symm (eqMSCLNand_self_lnand x _)) <|
  .trans (cR (r_7425 x y z)) (eqMSCLNand_self_lnand x z)

/-- Equation `(b1)`: $\mathrm{EqMSCL}_{\ell\mathrm{N}} \vdash
((x \uparrow_\ell y) \uparrow_\ell (x' \uparrow_\ell z)) \uparrow_\ell v =
(x \uparrow_\ell (y \uparrow_\ell v)) \uparrow_\ell (x' \uparrow_\ell (z \uparrow_\ell v))$. -/
theorem eqMSCLNand_b1 (x y z v : NandTerm A V) :
    EqMSCLNandProv (.lnand (.lnand (.lnand x y) (.lnand x.prime z)) v)
      (.lnand (.lnand x (.lnand y v)) (.lnand x.prime (.lnand z v))) := by
  let w : NandTerm A V := pr (nd (nd (pr x) (pr z)) v)
  have hw1 : NPr (nd (pr x) w) (nd (pr x) (pr (nd z v))) := r_4356 (pr x) z v
  have hw2 : NPr (nd x (pr (nd y w))) (nd x (pr (nd y v))) := by
    have hxw : NPr (nd x (pr w)) (nd x (pr v)) :=
      .trans (cR (eqMSCLNand_prime_prime _)) (r_7576 x (pr z) v)
    have hxyw : NPr (nd x (nd y w)) (nd x (nd y v)) :=
      .trans (nand_dist x y w) <|
      .trans (.prime_congr (cR hxw)) (.symm (nand_dist x y v))
    exact .trans (.symm (eqMSCLNand_self_lnand x _)) <|
      .trans (cR hxyw) (eqMSCLNand_self_lnand x _)
  have hstep1 : NPr (nd (nd (nd x y) (nd (pr x) z)) v) (nd (nd x (pr y)) w) :=
    .trans (cL (.trans (.symm (eqMSCLNand_prime_prime _))
      (.prime_congr (eqMSCLNand_char x y z))))
      (eqMSCLNand_assoc (nd x (pr y)) (nd (pr x) (pr z)) v)
  have hstep2 : NPr (nd (nd x (pr y)) w)
      (pr (nd (nd x (pr (nd y v))) (nd (pr x) (pr (nd z v))))) :=
    .trans (n3' x y w) (.prime_congr (.lnand_congr hw2 hw1))
  exact .trans hstep1 <| .trans hstep2 <|
    .trans (.prime_congr (.symm (eqMSCLNand_char x (nd y v) (nd z v))))
      (eqMSCLNand_prime_prime _)

end NandDerivations

end Papers.arxiv_2203_09321
