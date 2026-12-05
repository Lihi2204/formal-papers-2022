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

public import Papers.arxiv_2203_09321.Nand

/-!
# $\mathrm{EqMSCL}_{\ell\mathrm{I}}$: Signature, Axioms, and Derivation of $\mathrm{EqMSCL}$

This module defines the $\ell\mathrm{IFF}$ signature $\Sigma_{\mathrm{SCL}}^{\ell\mathrm{I}}(A)$
and the six-axiom equational calculus $\mathrm{EqMSCL}_{\ell\mathrm{I}}$ (Table 4 of Papuc and
Ponse, `arXiv:2203.09321`, Section 5) and proves Theorem 5.2(1):
$\mathrm{EqMSCL}_{\ell\mathrm{I}} \vdash \mathrm{EqMSCL}$, together with the defining
characterisation $x \Leftrightarrow_\ell y = (x \land_\ell y) \lor_\ell (\neg x \land_\ell \neg y)$.

## Main definitions

* `Papers.arxiv_2203_09321.IffTerm`: open terms over $\Sigma_{\mathrm{SCL}}^{\ell\mathrm{I}}(A)$.
* `Papers.arxiv_2203_09321.IffAxiom`: enumeration of the six axioms of
  $\mathrm{EqMSCL}_{\ell\mathrm{I}}$ (Table 4: `Or`, `Abs`, `Assoc`, `Tx`, `xF`, `AndIff`).
* `Papers.arxiv_2203_09321.EqMSCLIffProvFrom` and `Papers.arxiv_2203_09321.EqMSCLIffProv`:
  equational derivability from subsets of / all of $\mathrm{EqMSCL}_{\ell\mathrm{I}}$.

## Main results

* `Papers.arxiv_2203_09321.eqMSCLIff_neg`, `Papers.arxiv_2203_09321.eqMSCLIff_dns`,
  `Papers.arxiv_2203_09321.eqMSCLIff_tand`, `Papers.arxiv_2203_09321.eqMSCLIff_mem`:
  syntactic derivations of `(Neg)`, `(DNS)`, `(Tand)`, and `(Mem)` in
  $\mathrm{EqMSCL}_{\ell\mathrm{I}}$.
* `Papers.arxiv_2203_09321.eqMSCLIff_iffDef`:
  $\mathrm{EqMSCL}_{\ell\mathrm{I}} \vdash x \Leftrightarrow_\ell y =
  (x \land_\ell y) \lor_\ell (\neg x \land_\ell \neg y)$.
* `Papers.arxiv_2203_09321.eqMSCL_of_eqMSCLIff`: Theorem 5.2(1),
  $\mathrm{EqMSCL}_{\ell\mathrm{I}} \vdash \mathrm{EqMSCL}$.
-/

public section

namespace Papers.arxiv_2203_09321

universe u v w

/-- Open terms over $\Sigma_{\mathrm{SCL}}^{\ell\mathrm{I}}(A) =
\Sigma_{\mathrm{SCL}}(A) \cup \{\Leftrightarrow_\ell\}$ with schematic variables in `V`. -/
inductive IffTerm (A : Type u) (V : Type v) : Type max u v
  | tr : IffTerm A V
  | fa : IffTerm A V
  | atom : A → IffTerm A V
  | var : V → IffTerm A V
  | neg : IffTerm A V → IffTerm A V
  | land : IffTerm A V → IffTerm A V → IffTerm A V
  | lor : IffTerm A V → IffTerm A V → IffTerm A V
  | liff : IffTerm A V → IffTerm A V → IffTerm A V
  deriving DecidableEq

/-- Closed terms over $\Sigma_{\mathrm{SCL}}^{\ell\mathrm{I}}(A)$. -/
abbrev ClosedIffTerm (A : Type u) : Type u := IffTerm A PEmpty.{1}

/-- Simultaneous variable substitution on `IffTerm`. -/
@[expose] def IffTerm.subst {A : Type u} {V : Type v} {W : Type w}
    (σ : V → IffTerm A W) : IffTerm A V → IffTerm A W
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => σ x
  | .neg p => .neg (p.subst σ)
  | .land p q => .land (p.subst σ) (q.subst σ)
  | .lor p q => .lor (p.subst σ) (q.subst σ)
  | .liff p q => .liff (p.subst σ) (q.subst σ)

/-- Canonical embedding of `SCLTerm` into `IffTerm`. -/
@[expose] def SCLTerm.toIff {A : Type u} {V : Type v} : SCLTerm A V → IffTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.toIff
  | .land p q => .land p.toIff q.toIff
  | .lor p q => .lor p.toIff q.toIff

/-- Translation of `IffTerm` into `SCLTerm` via
$x \Leftrightarrow_\ell y \mapsto (x \land_\ell y) \lor_\ell (\neg x \land_\ell \neg y)$. -/
@[expose] def IffTerm.toSCL {A : Type u} {V : Type v} : IffTerm A V → SCLTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.toSCL
  | .land p q => .land p.toSCL q.toSCL
  | .lor p q => .lor p.toSCL q.toSCL
  | .liff p q => .lor (.land p.toSCL q.toSCL) (.land (.neg p.toSCL) (.neg q.toSCL))

/-- `IffTerm.toSCL` is a left inverse to `SCLTerm.toIff`. -/
@[simp] theorem SCLTerm.toSCL_toIff {A : Type u} {V : Type v} (p : SCLTerm A V) :
    p.toIff.toSCL = p := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | neg _ ih => simp [SCLTerm.toIff, IffTerm.toSCL, ih]
  | land _ _ ih₁ ih₂ => simp [SCLTerm.toIff, IffTerm.toSCL, ih₁, ih₂]
  | lor _ _ ih₁ ih₂ => simp [SCLTerm.toIff, IffTerm.toSCL, ih₁, ih₂]

/-- The six axioms of $\mathrm{EqMSCL}_{\ell\mathrm{I}}$ in Table 4. -/
inductive IffAxiom : Type
  | or : IffAxiom
  | abs : IffAxiom
  | assoc : IffAxiom
  | tx : IffAxiom
  | xf : IffAxiom
  | andIff : IffAxiom
  deriving DecidableEq

/-- Equational derivability from a subset `ax` of the axioms of
$\mathrm{EqMSCL}_{\ell\mathrm{I}}$ (Table 4). -/
inductive EqMSCLIffProvFrom {A : Type u} {V : Type v} (ax : IffAxiom → Prop) :
    IffTerm A V → IffTerm A V → Prop
  | or (h : ax .or) (x y : IffTerm A V) :
      EqMSCLIffProvFrom ax (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | abs (h : ax .abs) (x y : IffTerm A V) :
      EqMSCLIffProvFrom ax (.land x (.lor x y)) x
  | assoc (h : ax .assoc) (x y z : IffTerm A V) :
      EqMSCLIffProvFrom ax (.land (.land x y) z) (.land x (.land y z))
  | tx (h : ax .tx) (x : IffTerm A V) : EqMSCLIffProvFrom ax (.liff .tr x) x
  | xf (h : ax .xf) (x : IffTerm A V) : EqMSCLIffProvFrom ax (.liff x .fa) (.neg x)
  | andIff (h : ax .andIff) (x y z : IffTerm A V) :
      EqMSCLIffProvFrom ax (.liff (.land x y) z)
        (.lor (.land x (.liff y z)) (.land (.neg x) (.neg z)))
  | refl (x : IffTerm A V) : EqMSCLIffProvFrom ax x x
  | symm {x y : IffTerm A V} :
      EqMSCLIffProvFrom ax x y → EqMSCLIffProvFrom ax y x
  | trans {x y z : IffTerm A V} :
      EqMSCLIffProvFrom ax x y → EqMSCLIffProvFrom ax y z → EqMSCLIffProvFrom ax x z
  | neg_congr {x₁ x₂ : IffTerm A V} :
      EqMSCLIffProvFrom ax x₁ x₂ → EqMSCLIffProvFrom ax (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : IffTerm A V} :
      EqMSCLIffProvFrom ax x₁ x₂ → EqMSCLIffProvFrom ax y₁ y₂ →
      EqMSCLIffProvFrom ax (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : IffTerm A V} :
      EqMSCLIffProvFrom ax x₁ x₂ → EqMSCLIffProvFrom ax y₁ y₂ →
      EqMSCLIffProvFrom ax (.lor x₁ y₁) (.lor x₂ y₂)
  | liff_congr {x₁ x₂ y₁ y₂ : IffTerm A V} :
      EqMSCLIffProvFrom ax x₁ x₂ → EqMSCLIffProvFrom ax y₁ y₂ →
      EqMSCLIffProvFrom ax (.liff x₁ y₁) (.liff x₂ y₂)

/-- Equational derivability in $\mathrm{EqMSCL}_{\ell\mathrm{I}}$ (Table 4). -/
abbrev EqMSCLIffProv {A : Type u} {V : Type v} (s t : IffTerm A V) : Prop :=
  EqMSCLIffProvFrom (fun _ ↦ True) s t

/-- Substitution admissibility for `EqMSCLIffProvFrom`. -/
theorem EqMSCLIffProvFrom.subst {A : Type u} {V : Type v} {W : Type w}
    {ax : IffAxiom → Prop} (σ : V → IffTerm A W) {s t : IffTerm A V}
    (h : EqMSCLIffProvFrom ax s t) :
    EqMSCLIffProvFrom ax (s.subst σ) (t.subst σ) := by
  induction h with
  | or h => exact .or h _ _
  | abs h => exact .abs h _ _
  | assoc h => exact .assoc h _ _ _
  | tx h => exact .tx h _
  | xf h => exact .xf h _
  | andIff h => exact .andIff h _ _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | liff_congr _ _ ih₁ ih₂ => exact .liff_congr ih₁ ih₂

/-! ### Syntactic Derivation of $\mathrm{EqMSCL}$ from $\mathrm{EqMSCL}_{\ell\mathrm{I}}$ -/

section IffDerivations

variable {A : Type u} {V : Type v}

private abbrev IPr (s t : IffTerm A V) : Prop := EqMSCLIffProv s t
private abbrev iT : IffTerm A V := .tr
private abbrev iF : IffTerm A V := .fa
private abbrev ng (x : IffTerm A V) : IffTerm A V := .neg x
private abbrev la (x y : IffTerm A V) : IffTerm A V := .land x y
private abbrev lo (x y : IffTerm A V) : IffTerm A V := .lor x y
private abbrev li (x y : IffTerm A V) : IffTerm A V := .liff x y
private abbrev lo' (x y : IffTerm A V) : IffTerm A V := ng (la (ng x) (ng y))

private theorem aL {x₁ x₂ y : IffTerm A V} (h : IPr x₁ x₂) : IPr (la x₁ y) (la x₂ y) :=
  .land_congr h (.refl y)
private theorem aR {x y₁ y₂ : IffTerm A V} (h : IPr y₁ y₂) : IPr (la x y₁) (la x y₂) :=
  .land_congr (.refl x) h
private theorem iL {x₁ x₂ y : IffTerm A V} (h : IPr x₁ x₂) : IPr (li x₁ y) (li x₂ y) :=
  .liff_congr h (.refl y)
private theorem iR {x y₁ y₂ : IffTerm A V} (h : IPr y₁ y₂) : IPr (li x y₁) (li x y₂) :=
  .liff_congr (.refl x) h

private theorem axOr (x y : IffTerm A V) : IPr (lo x y) (lo' x y) := .or trivial x y
private theorem axAbs (x y : IffTerm A V) : IPr (la x (lo' x y)) x :=
  .trans (aR (.symm (axOr x y))) (.abs trivial x y)
private theorem axAssoc (x y z : IffTerm A V) : IPr (la (la x y) z) (la x (la y z)) :=
  .assoc trivial x y z
private theorem axTx (x : IffTerm A V) : IPr (li iT x) x := .tx trivial x
private theorem axXF (x : IffTerm A V) : IPr (li x iF) (ng x) := .xf trivial x
private theorem axAndIff (x y z : IffTerm A V) :
    IPr (li (la x y) z) (lo' (la x (li y z)) (la (ng x) (ng z))) :=
  .trans (.andIff trivial x y z) (axOr _ _)

/-- Axiom `(Neg)` in $\mathrm{EqMSCL}_{\ell\mathrm{I}}$: $\mathsf{F} = \neg \mathsf{T}$. -/
theorem eqMSCLIff_neg : EqMSCLIffProv (A := A) (V := V) .fa (.neg .tr) :=
  .trans (.symm (axTx iF)) (axXF iT)

private theorem ngT : IPr (A := A) (V := V) (ng iT) iF := .symm eqMSCLIff_neg

-- Stage 1 (s1.txt): F & F = F, ~(T & F) = ~F, ~(F & ~F) = ~F, ~(~F & ~F) = F, T & ~(F & x) = T
private theorem s1_22 (x y : IffTerm A V) :
    IPr (ng (la (ng (la x (ng y))) (ng (la (ng x) (ng iF))))) (ng (la x y)) :=
  .trans (.neg_congr (.land_congr (.neg_congr (aR (.symm (axXF y)))) (.refl _))) <|
  .trans (.symm (axAndIff x y iF)) (axXF (la x y))

private theorem s1_8 (x : IffTerm A V) : IPr (la x (ng (ng x))) x :=
  .trans (aR (.neg_congr (.symm (axAbs (ng x) x)))) (axAbs x (la (ng (ng x)) (ng x)))

private theorem s1_13 (x y : IffTerm A V) : IPr (la x (la (ng (ng x)) y)) (la x y) :=
  .trans (.symm (axAssoc x (ng (ng x)) y)) (aL (s1_8 x))

private theorem s1_276 (x y : IffTerm A V) :
    IPr (la x (la (ng y) (ng (la x y)))) (la x (ng y)) :=
  .trans (.symm (axAssoc x (ng y) (ng (la x y)))) <|
  .trans (aR (.symm (s1_22 x y))) (axAbs (la x (ng y)) (la (ng x) (ng iF)))

private theorem s1_1515 (x : IffTerm A V) : IPr (la x (ng (la x (ng x)))) x :=
  .trans (.symm (s1_13 x (ng (la x (ng x))))) <|
  .trans (s1_276 x (ng x)) (s1_8 x)

private theorem s1_11 : IPr (A := A) (V := V) (la iT (ng iF)) iT :=
  .trans (aR (.neg_congr (.symm ngT))) (s1_8 iT)

private theorem s1_279 :
    IPr (A := A) (V := V) (ng (la iF (ng (la iF (ng iF))))) (ng (la iT iF)) := by
  have h := s1_22 (A := A) (V := V) iT iF
  have h1 : IPr (A := A) (V := V) (ng (la (ng (la iT (ng iF))) (ng (la (ng iT) (ng iF)))))
      (ng (la iF (ng (la iF (ng iF))))) :=
    .neg_congr (.land_congr (.trans (.neg_congr s1_11) ngT) (.neg_congr (aL ngT)))
  exact .trans (.symm h1) h

private theorem s1_1562 : IPr (A := A) (V := V) (ng (la iT iF)) (ng iF) :=
  .trans (.symm s1_279) (.neg_congr (s1_1515 iF))

private theorem s1_14 (x : IffTerm A V) : IPr (la iT (la (ng iF) x)) (la iT x) :=
  .trans (.symm (axAssoc iT (ng iF) x)) (aL s1_11)

private theorem s1_30 : IPr (A := A) (V := V) (la iT (ng (ng (ng iF)))) iT :=
  .trans (.symm (s1_14 (ng (ng (ng iF))))) (.trans (aR (s1_8 (ng iF))) s1_11)

private theorem s1_283 : IPr (A := A) (V := V) (ng (la iT (ng (ng iF)))) (ng (la iT iF)) := by
  have h := s1_22 (A := A) (V := V) iT (ng (ng iF))
  have h1 : IPr (A := A) (V := V)
      (ng (la (ng (la iT (ng (ng (ng iF))))) (ng (la (ng iT) (ng iF)))))
      (ng (la iF (ng (la iF (ng iF))))) :=
    .neg_congr (.land_congr (.trans (.neg_congr s1_30) ngT) (.neg_congr (aL ngT)))
  exact .trans (.symm h) (.trans h1 s1_279)

private theorem s1_324 :
    IPr (A := A) (V := V) (ng (la (ng (la iT iF)) (ng (la iF (ng iF))))) iF := by
  have h := s1_22 (A := A) (V := V) iT (ng iF)
  have h1 : IPr (A := A) (V := V)
      (ng (la (ng (la iT (ng (ng iF)))) (ng (la (ng iT) (ng iF)))))
      (ng (la (ng (la iT iF)) (ng (la iF (ng iF))))) :=
    .neg_congr (.land_congr s1_283 (.neg_congr (aL ngT)))
  exact .trans (.symm h1) (.trans h (.trans (.neg_congr s1_11) ngT))

private theorem s1_6 (x : IffTerm A V) : IPr (la iT (ng (la iF (ng x)))) iT :=
  .trans (aR (.neg_congr (aL (.symm ngT)))) (axAbs iT x)

private theorem s1_282 (x : IffTerm A V) : IPr (ng (la iT (la iF (ng x)))) (ng (la iT iF)) := by
  have h := s1_22 iT (la iF (ng x))
  have h1 : IPr (ng (la (ng (la iT (ng (la iF (ng x))))) (ng (la (ng iT) (ng iF)))))
      (ng (la iF (ng (la iF (ng iF))))) :=
    .neg_congr (.land_congr (.trans (.neg_congr (s1_6 x)) ngT) (.neg_congr (aL ngT)))
  exact .trans (.symm h) (.trans h1 s1_279)

private theorem s1_278 (x : IffTerm A V) :
    IPr (ng (la (ng x) (ng (la (ng x) (ng iF))))) (ng (la x (ng x))) :=
  .trans (.neg_congr (aL (.neg_congr (.symm (s1_8 x))))) (s1_22 x (ng x))

private theorem s1_28 (x y z : IffTerm A V) : IPr (la iT (ng (la iF (li (la x y) z)))) iT :=
  .trans (aR (.neg_congr (aR (axAndIff x y z))))
    (s1_6 (la (ng (la x (li y z))) (ng (la (ng x) (ng z)))))

private theorem s1_109 (x : IffTerm A V) : IPr (la iT (ng (la iF x))) iT :=
  .trans (aR (.neg_congr (aR (.symm (axTx x))))) <|
  .trans (aR (.neg_congr (aR (.symm (iL s1_11))))) (s1_28 iT (ng iF) x)

private theorem s1_297 (x : IffTerm A V) : IPr (ng (la iT (la iF x))) (ng (la iT iF)) := by
  have h := s1_22 iT (la iF x)
  have h1 : IPr (ng (la (ng (la iT (ng (la iF x)))) (ng (la (ng iT) (ng iF)))))
      (ng (la iF (ng (la iF (ng iF))))) :=
    .neg_congr (.land_congr (.trans (.neg_congr (s1_109 x)) ngT) (.neg_congr (aL ngT)))
  exact .trans (.symm h) (.trans h1 s1_279)

private theorem s1_1578 : IPr (A := A) (V := V) (ng (la iF (ng iF))) (ng iF) := by
  have h := s1_22 (A := A) (V := V) (la iT iF) (ng iF)
  have hL : IPr (A := A) (V := V)
      (ng (la (ng (la (la iT iF) (ng (ng iF)))) (ng (la (ng (la iT iF)) (ng iF)))))
      (ng (la (ng iF) (ng (la (ng iF) (ng iF))))) :=
    .neg_congr (.land_congr
      (.trans (.neg_congr (axAssoc iT iF (ng (ng iF)))) (.trans (s1_282 (ng iF)) s1_1562))
      (.neg_congr (aL s1_1562)))
  have hR : IPr (A := A) (V := V) (ng (la (la iT iF) (ng iF))) (ng iF) :=
    .trans (.neg_congr (axAssoc iT iF (ng iF))) (.trans (s1_297 (ng iF)) s1_1562)
  exact .trans (.symm (s1_278 iF)) (.trans (.symm hL) (.trans h hR))

private theorem s1_1581 : IPr (A := A) (V := V) (ng (la (ng iF) (ng iF))) iF :=
  .trans (.neg_congr (.land_congr (.symm s1_1562) (.symm s1_1578))) s1_324

private theorem s1_1715 : IPr (A := A) (V := V) (la iF iF) iF :=
  .trans (aR (.symm s1_1581)) (axAbs iF iF)

-- Stage 2 (s2_1.txt): ~F = T, T & x = x, x & T = x, ~~x = x, F & x = F
private theorem s2_32 (x : IffTerm A V) :
    IPr (ng (la (ng (la iF (li iF x))) (ng (la (ng iF) (ng x))))) (li iF x) :=
  .trans (.symm (axAndIff iF iF x)) (iL s1_1715)

private theorem s2_38 (x y : IffTerm A V) :
    IPr (ng (la (ng (la x (li (ng (ng x)) y))) (ng (la (ng x) (ng y))))) (li x y) :=
  .trans (.symm (axAndIff x (ng (ng x)) y)) (iL (s1_8 x))

private theorem s2_42 : IPr (A := A) (V := V) (la iF (ng iF)) iF :=
  .trans (aR (.symm s1_1578)) (s1_1515 iF)

private theorem s2_616 (x : IffTerm A V) : IPr (ng (la iT (la iF x))) (ng iF) :=
  .trans (s1_297 x) s1_1562

private theorem s2_24 (x : IffTerm A V) :
    IPr (la (ng iF) (la (ng iF) (ng (la iF (ng x))))) (la (ng iF) (ng iF)) :=
  .trans (.symm (axAssoc (ng iF) (ng iF) (ng (la iF (ng x))))) <|
  .trans (aR (.neg_congr (aL (.symm s1_1581)))) (axAbs (la (ng iF) (ng iF)) x)

private theorem s2_46 (x : IffTerm A V) : IPr (la iF (la (ng iF) x)) (la iF x) :=
  .trans (.symm (axAssoc iF (ng iF) x)) (aL s2_42)

private theorem s2_195 (x : IffTerm A V) : IPr (la iF (ng (la iF (ng x)))) iF :=
  .trans (.symm (s2_46 (ng (la iF (ng x))))) <|
  .trans (.symm (s2_46 (la (ng iF) (ng (la iF (ng x)))))) <|
  .trans (aR (s2_24 x)) (.trans (s2_46 (ng iF)) s2_42)

private theorem s2_197 (x y z : IffTerm A V) : IPr (la iF (ng (la iF (li (la x y) z)))) iF :=
  .trans (aR (.neg_congr (aR (axAndIff x y z))))
    (s2_195 (la (ng (la x (li y z))) (ng (la (ng x) (ng z)))))

private theorem s2_202 (x : IffTerm A V) : IPr (la iF (ng (la iF x))) iF :=
  .trans (aR (.neg_congr (aR (.symm (axTx x))))) <|
  .trans (aR (.neg_congr (aR (.symm (iL s1_11))))) (s2_197 iT (ng iF) x)

private theorem s2_31 (x y : IffTerm A V) :
    IPr (ng (la (ng (la x y)) (ng (la (ng x) (ng y))))) (li (la x iT) y) :=
  .trans (.neg_congr (aL (.neg_congr (aR (.symm (axTx y)))))) (.symm (axAndIff x iT y))

private theorem s2_441 : IPr (A := A) (V := V) (ng (la (ng iF) iF)) (ng (la iF iT)) :=
  .trans (.neg_congr (.land_congr (.neg_congr (.symm s1_1715)) (.symm s1_1581))) <|
  .trans (s2_31 iF iF) (axXF (la iF iT))

private theorem s2_515 : IPr (A := A) (V := V) (ng (la iF iT)) (ng iF) :=
  .trans (.symm s2_441) <|
  .trans (.neg_congr (.land_congr (.neg_congr (.trans (.symm s2_42) (aR (.symm (axXF iF)))))
    (.symm s1_1581))) <|
  .trans (s2_32 iF) (axXF iF)

private theorem s2_15 (x : IffTerm A V) : IPr (la iF (la iF x)) (la iF x) :=
  .trans (.symm (axAssoc iF iF x)) (aL s1_1715)

private theorem s2_637 (x : IffTerm A V) : IPr (ng (la iF x)) (ng iF) := by
  have h := s1_22 iF (la iF x)
  have hL : IPr (ng (la (ng (la iF (ng (la iF x)))) (ng (la (ng iF) (ng iF))))) (ng iF) :=
    .trans (.neg_congr (.land_congr (.neg_congr (s2_202 x)) s1_1581)) (.trans s2_441 s2_515)
  exact .trans (.neg_congr (.symm (s2_15 x))) (.trans (.symm h) hL)

private theorem s2_674 (x : IffTerm A V) :
    IPr (ng (la (ng iF) (ng (la (ng iF) (ng x))))) (li (la iF iT) x) :=
  .trans (.neg_congr (aL (.symm (s2_637 x)))) (s2_31 iF x)

private theorem s2_676 (x : IffTerm A V) : IPr (li (la iF iT) x) (li iF x) :=
  .trans (.symm (s2_674 x)) <|
  .trans (.neg_congr (aL (.symm (s2_637 (li iF x))))) (s2_32 x)

private theorem s2_760 (x : IffTerm A V) : IPr (li (la iT iF) x) (li iF x) := by
  have h := s2_38 (la iT iF) x
  have hL : IPr (ng (la (ng (la (la iT iF) (li (ng (ng (la iT iF))) x)))
        (ng (la (ng (la iT iF)) (ng x))))) (li iF x) :=
    .trans (.neg_congr (.land_congr
      (.trans (.neg_congr (axAssoc iT iF _)) (s2_616 _))
      (.neg_congr (aL s1_1562)))) <|
    .trans (s2_674 x) (s2_676 x)
  exact .trans (.symm h) hL

private theorem s2_442 : IPr (A := A) (V := V) (li (la iT iT) (ng iF)) (ng iF) := by
  have hL : IPr (A := A) (V := V)
      (ng (la (ng (la iT (ng iF))) (ng (la (ng iT) (ng (ng iF)))))) (ng iF) :=
    .trans (.neg_congr (.land_congr (.trans (.neg_congr s1_11) ngT)
      (.neg_congr (.trans (aL ngT) (s1_8 iF))))) s1_1578
  exact .trans (.symm (s2_31 iT (ng iF))) hL

private theorem s2_29 (x y : IffTerm A V) :
    IPr (ng (la (ng (la iT (li x y))) (ng (la iF (ng y))))) (li (la iT x) y) :=
  .trans (.neg_congr (aR (.neg_congr (aL (.symm ngT))))) (.symm (axAndIff iT x y))

private theorem s2_492 :
    IPr (A := A) (V := V) (li (la iT (la iT iT)) (ng iF)) (ng iF) := by
  have h1 : IPr (A := A) (V := V)
      (ng (la (ng (la iT (li (la iT iT) (ng iF)))) (ng (la iF (ng (ng iF))))))
      (ng (la (ng (la iT (ng iF))) (ng (la iF (ng (ng iF)))))) :=
    .neg_congr (aL (.neg_congr (aR s2_442)))
  exact .trans (.symm (s2_29 (la iT iT) (ng iF))) <|
    .trans h1 <|
    .trans (.neg_congr (.land_congr (.trans (.neg_congr s1_11) ngT) (.neg_congr (s1_8 iF))))
      s1_1578

private theorem s2_36 (x y : IffTerm A V) :
    IPr (ng (la (ng (la iF (li x y))) (ng (la (ng iF) (ng y))))) (li (la iF x) y) :=
  .symm (axAndIff iF x y)

private theorem s2_690 (x y : IffTerm A V) : IPr (li (la iF x) y) (li iF y) :=
  .trans (.symm (s2_36 x y)) <|
  .trans (.neg_congr (aL (s2_637 (li x y)))) (.trans (s2_674 y) (s2_676 y))

private theorem s2_694 :
    IPr (A := A) (V := V) (ng (la (ng iF) (ng (ng iF)))) (li iF (ng (ng iF))) :=
  .trans (.neg_congr (aR (.neg_congr (.symm (s1_8 (ng iF)))))) <|
  .trans (.neg_congr (aL (.symm (s2_637 (li iT (ng (ng iF))))))) <|
  .trans (s2_36 iT (ng (ng iF))) (s2_690 iT (ng (ng iF)))

private theorem s2_675 (x y : IffTerm A V) : IPr (li (la iF (la x iT)) y) (li (la iF iT) y) :=
  .trans (s2_690 (la x iT) y) (.symm (s2_676 y))

private theorem s2_450 : IPr (A := A) (V := V) (li (la iF iT) (ng iF)) (ng (ng iF)) :=
  .trans (.symm (s2_31 iF (ng iF))) <|
  .trans (.neg_congr (aL (.neg_congr s2_42))) (.neg_congr (s1_1515 (ng iF)))

private theorem s2_714 :
    IPr (A := A) (V := V) (ng (la (ng iF) (li iF (ng (ng iF))))) (ng (ng iF)) :=
  .trans (.neg_congr (aR (.symm s2_694))) <|
  .trans (.neg_congr (aL (.symm (s2_637 (li (la iT iT) (ng iF)))))) <|
  .trans (s2_36 (la iT iT) (ng iF)) <|
  .trans (s2_675 iT (ng iF)) s2_450

private theorem s2_717 : IPr (A := A) (V := V) (li iF (ng iF)) (ng (ng iF)) := by
  have h := s2_36 (A := A) (V := V) (la iT (la iT iT)) (ng iF)
  have h1 : IPr (A := A) (V := V)
      (ng (la (ng (la iF (li (la iT (la iT iT)) (ng iF)))) (ng (la (ng iF) (ng (ng iF))))))
      (ng (la (ng iF) (li iF (ng (ng iF))))) :=
    .neg_congr (.land_congr (.neg_congr (.trans (aR s2_492) s2_42)) s2_694)
  exact .trans (.symm (s2_690 (la iT (la iT iT)) (ng iF))) <|
    .trans (.symm h) (.trans h1 s2_714)

private theorem s2_739 : IPr (A := A) (V := V) (li (la iT iF) (ng iF)) iF :=
  .trans (.symm (s2_29 iF (ng iF))) <|
  .trans (.neg_congr (.land_congr (.trans (.neg_congr (aR s2_717)) (.trans s1_283 s1_1562))
    (.neg_congr (s1_8 iF)))) s1_1581

private theorem s2_795 : IPr (A := A) (V := V) (ng (ng iF)) iF :=
  .trans (.symm s2_717) (.trans (.symm (s2_760 (ng iF))) s2_739)

private theorem s2_58 (x : IffTerm A V) : IPr (la iF (ng (la (ng (ng iF)) (ng x)))) iF :=
  .trans (.symm (s2_46 (ng (la (ng (ng iF)) (ng x))))) <|
  .trans (aR (axAbs (ng iF) x)) s2_42

private theorem s2_622 (x : IffTerm A V) : IPr (ng (la iF (ng x))) (ng iF) := s2_637 (ng x)

private theorem s2_801 (x : IffTerm A V) :
    IPr (ng (la (ng (la (ng iF) x)) (ng iF))) (li (la (ng iF) iT) x) :=
  .trans (.neg_congr (aR (.symm (.trans (.neg_congr (aL s2_795)) (s2_622 x))))) (s2_31 (ng iF) x)

private theorem s2_804 (x : IffTerm A V) :
    IPr (li (la (ng iF) iT) (ng x)) (ng (la (ng iF) x)) :=
  .trans (.symm (s2_801 (ng x))) <|
  .trans (.neg_congr (aR (.symm (.trans (.neg_congr (aL s2_795)) s1_1578)))) (s1_22 (ng iF) x)

private theorem s2_370 (x : IffTerm A V) :
    IPr (ng (la (ng (la iT (ng x))) (ng iF))) (ng (la iT x)) :=
  .trans (.neg_congr (.land_congr (.neg_congr (aR (.symm (axXF x))))
    (.neg_congr (.symm s2_42)))) <|
  .trans (s2_29 x iF) (axXF (la iT x))

private theorem s2_1305 (x : IffTerm A V) : IPr (li (la iT iT) (ng x)) (ng (la iT x)) := by
  have h1 : IPr (ng (la (ng (la iT (li (la (ng iF) iT) (ng x)))) (ng (la iF (ng (ng x))))))
      (ng (la (ng (la iT (ng (la (ng iF) x)))) (ng iF))) :=
    .neg_congr (.land_congr (.neg_congr (aR (s2_804 x))) (s2_622 (ng x)))
  exact .trans (iL (.symm (s1_14 iT))) <|
    .trans (.symm (s2_29 (la (ng iF) iT) (ng x))) <|
    .trans h1 <|
    .trans (s2_370 (la (ng iF) x)) (.neg_congr (s1_14 x))

private theorem s2_369 (x y z : IffTerm A V) :
    IPr (la x (ng (la (ng x) (li (la iT y) z)))) x :=
  .trans (aR (.neg_congr (aR (.symm (s2_29 y z)))))
    (axAbs x (la (ng (la iT (li y z))) (ng (la iF (ng z)))))

private theorem s2_393 (x y : IffTerm A V) : IPr (la x (ng (la (ng x) y))) x :=
  .trans (aR (.neg_congr (aR (.symm (axTx y))))) <|
  .trans (aR (.neg_congr (aR (.symm (iL s1_11))))) (s2_369 x (ng iF) y)

private theorem s2_645 (x y : IffTerm A V) :
    IPr (ng (la x (la (ng x) y))) (ng (la x (ng x))) :=
  .trans (.symm (s1_22 x (la (ng x) y))) <|
  .trans (.neg_congr (aL (.neg_congr (s2_393 x y)))) (s1_278 x)

private theorem s2_796 : IPr (A := A) (V := V) (la (ng iF) (ng iF)) (ng iF) :=
  .trans (aR (.symm (.trans (.neg_congr (aL s2_795)) (s2_622 iF)))) (axAbs (ng iF) iF)

private theorem s2_1181 (x : IffTerm A V) : IPr (ng (la (ng iF) (la iF x))) (ng iF) :=
  .trans (.neg_congr (aR (aL (.symm s2_795)))) <|
  .trans (s2_645 (ng iF) x) <|
  .trans (.neg_congr (aR s2_795)) (.trans s2_441 s2_515)

private theorem s2_1193 (x y : IffTerm A V) : IPr (li (la (ng iF) (la iF x)) y) (li iF y) := by
  have h := s2_38 (la (ng iF) (la iF x)) y
  have hL : IPr (ng (la (ng (la (la (ng iF) (la iF x)) (li (ng (ng (la (ng iF) (la iF x)))) y)))
        (ng (la (ng (la (ng iF) (la iF x))) (ng y))))) (li iF y) :=
    .trans (.neg_congr (.land_congr
      (.trans (.neg_congr (axAssoc (ng iF) (la iF x) _))
        (.trans (.neg_congr (aR (axAssoc iF x _))) (s2_1181 _)))
      (.neg_congr (aL (s2_1181 x))))) <|
    .trans (s2_674 y) (s2_676 y)
  exact .trans (.symm h) hL

private theorem s2_1202 (x : IffTerm A V) :
    IPr (li (la (ng iF) iT) (li iF x)) (li iF x) := by
  have h := axAndIff (ng iF) (la iF iT) x
  have h1 : IPr (li (la (ng iF) (la iF iT)) x) (li iF x) := s2_1193 iT x
  have h2 : IPr (ng (la (ng (la (ng iF) (li (la iF iT) x))) (ng (la (ng (ng iF)) (ng x)))))
      (li (la (ng iF) iT) (li iF x)) :=
    .trans (.neg_congr (.land_congr (.neg_congr (aR (s2_676 x)))
      (.trans (.neg_congr (aL s2_795)) (s2_622 x)))) (s2_801 (li iF x))
  exact .trans (.symm h2) (.trans (.symm h) h1)

private theorem s2_669 (x y : IffTerm A V) :
    IPr (ng (la (ng (la iT (li x y))) (ng iF))) (li (la iT x) y) :=
  .trans (.neg_congr (aR (.symm (s2_637 (ng y))))) (s2_29 x y)

private theorem s2_1207 (x : IffTerm A V) : IPr (li (la iT iT) (li iF x)) (li iF x) := by
  have h1 : IPr (ng (la (ng (la iT (li (la (ng iF) iT) (li iF x)))) (ng iF)))
      (li (la iT iF) x) :=
    .trans (.neg_congr (aL (.neg_congr (aR (s2_1202 x))))) (s2_669 iF x)
  exact .trans (iL (.symm (s1_14 iT))) <|
    .trans (.symm (s2_669 (la (ng iF) iT) (li iF x))) <|
    .trans h1 (s2_760 x)

private theorem s2_1352 (x : IffTerm A V) :
    IPr (ng (la iT (ng (la (ng iF) (ng x))))) (li iF x) := by
  have hF : IPr (ng (la (ng iF) (ng (la (ng iF) (ng x))))) (li iF x) :=
    .trans (.neg_congr (aL (.symm (s2_637 (li iF x))))) (s2_32 x)
  exact .trans (.neg_congr (.symm (s1_14 (ng (la (ng iF) (ng x)))))) <|
    .trans (.symm (s2_1305 (la (ng iF) (ng (la (ng iF) (ng x)))))) <|
    .trans (iR hF) (s2_1207 x)

private theorem s2_47 (x : IffTerm A V) :
    IPr (ng (la (ng (la iF (li (ng iF) x))) (ng (la (ng iF) (ng x))))) (li iF x) :=
  .trans (.symm (axAndIff iF (ng iF) x)) (iL s2_42)

private theorem s2_799 (x : IffTerm A V) : IPr (la (ng iF) (la (ng iF) x)) (la (ng iF) x) :=
  .trans (.symm (axAssoc (ng iF) (ng iF) x)) (aL s2_796)

private theorem s2_845 (x : IffTerm A V) :
    IPr (ng (la (li iF x) (ng iF))) (ng (la (ng iF) (ng x))) := by
  have ha : IPr (li (la (ng iF) iT) (ng (la (ng iF) (ng x))))
      (ng (la (ng iF) (la (ng iF) (ng x)))) := s2_804 (la (ng iF) (ng x))
  have hF : IPr (ng (la (ng iF) (ng (la (ng iF) (ng x))))) (li iF x) :=
    .trans (.neg_congr (aL (.symm (s2_637 (li (ng iF) x))))) (s2_47 x)
  have h := s2_31 (ng iF) (ng (la (ng iF) (ng x)))
  have hL : IPr (ng (la (ng (la (ng iF) (ng (la (ng iF) (ng x)))))
        (ng (la (ng (ng iF)) (ng (ng (la (ng iF) (ng x))))))))
      (ng (la (li iF x) (ng iF))) :=
    .neg_congr (.land_congr hF (.trans (.neg_congr (aL s2_795)) (s2_622 _)))
  have hR : IPr (li (la (ng iF) iT) (ng (la (ng iF) (ng x)))) (ng (la (ng iF) (ng x))) :=
    .trans ha (.neg_congr (s2_799 (ng x)))
  exact .trans (.symm hL) (.trans h hR)

private theorem s2_1403 (x : IffTerm A V) : IPr (ng (la (ng iF) (ng x))) (ng (la iT (ng x))) := by
  have h := s2_31 iT (ng (la (ng iF) (ng x)))
  have hL : IPr (ng (la (ng (la iT (ng (la (ng iF) (ng x)))))
        (ng (la (ng iT) (ng (ng (la (ng iF) (ng x))))))))
      (ng (la (ng iF) (ng x))) :=
    .trans (.neg_congr (.land_congr (s2_1352 x) (.trans (.neg_congr (aL ngT)) (s2_622 _))))
      (s2_845 x)
  have hR : IPr (li (la iT iT) (ng (la (ng iF) (ng x)))) (ng (la iT (ng x))) :=
    .trans (s2_1305 (la (ng iF) (ng x))) (.neg_congr (s1_14 (ng x)))
  exact .trans (.symm hL) (.trans h hR)

private theorem s2_1719 (x : IffTerm A V) : IPr (ng (la (ng iF) x)) (ng (la iT x)) := by
  have h := s2_31 (ng iF) (ng x)
  have hL : IPr (ng (la (ng (la (ng iF) (ng x))) (ng (la (ng (ng iF)) (ng (ng x))))))
      (ng (la iT x)) :=
    .trans (.neg_congr (.land_congr (s2_1403 x) (.trans (.neg_congr (aL s2_795)) (s2_622 _))))
      (s2_370 x)
  exact .trans (.symm (s2_804 x)) (.trans (.symm h) hL)

private theorem s2_1805 (x : IffTerm A V) : IPr (li (ng iF) x) x := by
  have h := s2_38 (ng iF) x
  have hL : IPr (ng (la (ng (la (ng iF) (li (ng (ng (ng iF))) x)))
        (ng (la (ng (ng iF)) (ng x))))) x :=
    .trans (.neg_congr (.land_congr
      (.trans (s2_1719 _) (.neg_congr (aR (iL (.neg_congr s2_795)))))
      (.trans (.neg_congr (aL s2_795)) (s2_622 x)))) <|
    .trans (s2_669 (ng iF) x) (.trans (iL s1_11) (axTx x))
  exact .trans (.symm h) hL

private theorem s2_1801 (x : IffTerm A V) :
    IPr (ng (la (ng (la iT x)) (ng iF))) (li (la (ng iF) iT) x) :=
  .trans (.neg_congr (aL (.symm (s2_1719 x)))) (s2_801 x)

private theorem s2_1832 (x : IffTerm A V) : IPr (li (la (ng iF) iT) x) x :=
  .trans (.symm (s2_1801 x)) <|
  .trans (.neg_congr (aL (.neg_congr (aR (.symm (s2_1805 x)))))) <|
  .trans (s2_669 (ng iF) x) (.trans (iL s1_11) (axTx x))

private theorem s2_791 : IPr (A := A) (V := V) (ng (la (ng iF) iT)) (ng (ng iF)) := by
  have h := s2_31 (A := A) (V := V) (ng iF) iF
  have hL : IPr (A := A) (V := V)
      (ng (la (ng (la (ng iF) iF)) (ng (la (ng (ng iF)) (ng iF))))) iF :=
    .trans (.neg_congr (.land_congr (.trans s2_441 s2_515)
      (.trans (.neg_congr (aL s2_795)) s1_1578))) s1_1581
  exact .trans (.symm (axXF (la (ng iF) iT))) <|
    .trans (.symm h) (.trans hL (.symm s2_795))

private theorem s2_816 : IPr (A := A) (V := V) (li (la (ng iF) iT) iT) (ng iF) := by
  have h := s2_31 (A := A) (V := V) (ng iF) iT
  have hL : IPr (A := A) (V := V)
      (ng (la (ng (la (ng iF) iT)) (ng (la (ng (ng iF)) (ng iT))))) (ng iF) :=
    .trans (.neg_congr (.land_congr (.trans s2_791 s2_795)
      (.trans (.neg_congr (.land_congr s2_795 ngT)) (.trans (.neg_congr s1_1715) (.refl _))))) <|
    .neg_congr s2_42
  exact .trans (.symm h) hL

/-- $\mathrm{EqMSCL}_{\ell\mathrm{I}} \vdash \neg \mathsf{F} = \mathsf{T}$. -/
theorem eqMSCLIff_neg_fa : EqMSCLIffProv (A := A) (V := V) (.neg .fa) .tr :=
  .trans (.symm s2_816) (s2_1832 iT)

private theorem s2_1847 (x : IffTerm A V) : IPr (ng (la iT x)) (ng x) :=
  .trans (.symm (s2_1719 x)) <|
  .trans (.symm (s2_804 x)) (s2_1832 (ng x))

private theorem s2_33 (x : IffTerm A V) :
    IPr (ng (la (ng (la iT (li (ng iF) x))) (ng (la iF (ng x))))) x :=
  .trans (s2_29 (ng iF) x) (.trans (iL s1_11) (axTx x))

private theorem s2_1864 (x : IffTerm A V) : IPr (ng (la (ng x) iT)) x := by
  have h := s2_33 x
  have h1 : IPr (ng (la (ng (la iT (li (ng iF) x))) (ng (la iF (ng x)))))
      (ng (la (ng x) iT)) :=
    .neg_congr (.land_congr (.trans (.neg_congr (aR (.trans (iL eqMSCLIff_neg_fa) (axTx x))))
      (s2_1847 x)) (.trans (s2_622 x) eqMSCLIff_neg_fa))
  exact .trans (.symm h1) h

/-- Axiom `(Tand)` in $\mathrm{EqMSCL}_{\ell\mathrm{I}}$:
$\mathsf{T} \land_\ell x = x$. -/
theorem eqMSCLIff_tand (x : IffTerm A V) : EqMSCLIffProv (.land .tr x) x :=
  .trans (.symm (s2_1864 (la iT x))) <|
  .trans (.neg_congr (aL (s2_1847 x))) (s2_1864 x)

private theorem s2_17 (x y z : IffTerm A V) :
    IPr (la x (la y (ng (la (ng (la x y)) (ng z))))) (la x y) :=
  .trans (.symm (axAssoc x y _)) (axAbs (la x y) z)

private theorem s2_88 (x y z : IffTerm A V) :
    IPr (la x (la y (ng (la (ng (la (ng (ng x)) y)) (ng z))))) (la x y) :=
  .trans (.symm (s1_13 x (la y (ng (la (ng (la (ng (ng x)) y)) (ng z)))))) <|
  .trans (aR (s2_17 (ng (ng x)) y z)) (s1_13 x y)

private theorem s2_1861 (x : IffTerm A V) : IPr (ng (la (ng (ng x)) iT)) (ng x) := by
  have h := s2_29 (A := A) (V := V) x iF
  have hL : IPr (ng (la (ng (la iT (li x iF))) (ng (la iF (ng iF)))))
      (ng (la (ng (ng x)) iT)) :=
    .neg_congr (.land_congr (.trans (.neg_congr (aR (axXF x))) (s2_1847 (ng x)))
      (.trans s1_1578 eqMSCLIff_neg_fa))
  have hR : IPr (li (la iT x) iF) (ng x) :=
    .trans (axXF (la iT x)) (s2_1847 x)
  exact .trans (.symm hL) (.trans h hR)

/-- Axiom `(F5)` in $\mathrm{EqMSCL}_{\ell\mathrm{I}}$: $x \land_\ell \mathsf{T} = x$. -/
theorem eqMSCLIff_f5 (x : IffTerm A V) : EqMSCLIffProv (.land x .tr) x :=
  .trans (.symm (s2_88 x iT iF)) <|
  .trans (aR (eqMSCLIff_tand _)) <|
  .trans (aR (.neg_congr (.land_congr (s2_1861 x) eqMSCLIff_neg_fa))) <|
  .trans (aR (.neg_congr (aR (.symm eqMSCLIff_neg_fa)))) (axAbs x iF)

/-- Double negation shift `(DNS)` in $\mathrm{EqMSCL}_{\ell\mathrm{I}}$:
$\neg \neg x = x$. -/
theorem eqMSCLIff_dns (x : IffTerm A V) : EqMSCLIffProv (.neg (.neg x)) x :=
  .trans (.neg_congr (.symm (eqMSCLIff_f5 (ng x)))) (s2_1864 x)

/-- Axiom `(F6)` in $\mathrm{EqMSCL}_{\ell\mathrm{I}}$: $\mathsf{F} \land_\ell x = \mathsf{F}$. -/
theorem eqMSCLIff_f6 (x : IffTerm A V) : EqMSCLIffProv (.land .fa x) .fa :=
  .trans (.symm (eqMSCLIff_dns (la iF x))) <|
  .trans (.neg_congr (s2_637 x)) (eqMSCLIff_dns iF)

/-- Characterization of $\Leftrightarrow_\ell$ in $\mathrm{EqMSCL}_{\ell\mathrm{I}}$:
$x \Leftrightarrow_\ell y = (x \land_\ell y) \lor_\ell (\neg x \land_\ell \neg y)$. -/
theorem eqMSCLIff_iffDef (x y : IffTerm A V) :
    EqMSCLIffProv (.liff x y) (.lor (.land x y) (.land (.neg x) (.neg y))) :=
  .trans (iL (.symm (eqMSCLIff_f5 x))) <|
  .trans (.andIff trivial x iT y) (.lor_congr (aR (axTx y)) (.refl _))

-- Stage 3 (iff2.txt): s3_304, C1, C2, iff_nn, OrIff, iff_tr, and our 10-step hand proof of Mem!
private theorem i_25 (x : IffTerm A V) : IPr (la x x) x :=
  .trans (aR (.symm (eqMSCLIff_dns x))) <|
  .trans (aR (.neg_congr (.symm (eqMSCLIff_f5 (ng x))))) <|
  .trans (aR (.neg_congr (aR (.symm eqMSCLIff_neg_fa)))) (axAbs x iF)

private theorem i_33 (x y : IffTerm A V) : IPr (la x (la x y)) (la x y) :=
  .trans (.symm (axAssoc x x y)) (aL (i_25 x))

private theorem i_61 (x y : IffTerm A V) : IPr (ng (la (ng (la x (ng y))) x)) (ng (la x y)) :=
  .trans (.neg_congr (aR (.symm (.trans (.neg_congr (.trans (aR eqMSCLIff_neg_fa)
    (eqMSCLIff_f5 (ng x)))) (eqMSCLIff_dns x))))) (s1_22 x y)

private theorem i_180 (x y : IffTerm A V) : IPr (la (ng (la x (ng y))) x) (la x y) :=
  .trans (.symm (eqMSCLIff_dns _)) (.trans (.neg_congr (i_61 x y)) (eqMSCLIff_dns _))

private theorem i_788 (x y : IffTerm A V) : IPr (la (ng (la x y)) x) (la x (ng y)) :=
  .trans (aL (.neg_congr (aR (.symm (eqMSCLIff_dns y))))) (i_180 x (ng y))

private theorem i_851 (x y : IffTerm A V) : IPr (la x (ng (la x y))) (la x (ng y)) :=
  .trans (.symm (i_788 x (la x y))) <|
  .trans (aL (.neg_congr (i_33 x y))) (i_788 x y)

private theorem i_176 (x : IffTerm A V) : IPr (ng (la (ng (la x iF)) x)) (ng x) :=
  .trans (.neg_congr (aL (.neg_congr (aR (.symm ngT))))) <|
  .trans (i_61 x iT) (.neg_congr (eqMSCLIff_f5 x))

private theorem i_215 (x : IffTerm A V) : IPr (la (ng (la x iF)) x) x :=
  .trans (.symm (eqMSCLIff_dns _)) (.trans (.neg_congr (i_176 x)) (eqMSCLIff_dns x))

private theorem i_231 (x y : IffTerm A V) : IPr (la (ng (la x iF)) (la x y)) (la x y) :=
  .trans (.symm (axAssoc (ng (la x iF)) x y)) (aL (i_215 x))

private theorem i_24 (x y z : IffTerm A V) :
    IPr (la x (la (li y z) (li (la x y) z))) (la x (li y z)) :=
  .trans (.symm (axAssoc x (li y z) (li (la x y) z))) <|
  .trans (aR (axAndIff x y z)) (axAbs (la x (li y z)) (la (ng x) (ng z)))

private theorem i_334 (x y : IffTerm A V) : IPr (la x (la y (li x y))) (la x y) :=
  .trans (aR (.land_congr (.symm (axTx y)) (iL (.symm (eqMSCLIff_f5 x))))) <|
  .trans (i_24 x iT y) (aR (axTx y))

private theorem i_375 (x : IffTerm A V) : IPr (la x (li x x)) x :=
  .trans (.symm (i_33 x (li x x))) (.trans (i_334 x x) (i_25 x))

private theorem i_382 (x y : IffTerm A V) : IPr (la x (la (li x x) y)) (la x y) :=
  .trans (.symm (axAssoc x (li x x) y)) (aL (i_375 x))

private theorem i_904 (x y : IffTerm A V) : IPr (la x (la y (li (li x x) y))) (la x y) :=
  .trans (.symm (i_382 x (la y (li (li x x) y)))) <|
  .trans (aR (i_334 (li x x) y)) (i_382 x y)

private theorem i_27 (x y : IffTerm A V) : IPr (la x (ng (la (ng x) y))) x :=
  .trans (aR (.neg_congr (aR (.symm (eqMSCLIff_dns y))))) (axAbs x (ng y))

private theorem i_38 (x y z : IffTerm A V) : IPr (la x (la (ng (la (ng x) y)) z)) (la x z) :=
  .trans (.symm (axAssoc x (ng (la (ng x) y)) z)) (aL (i_27 x y))

private theorem i_1975 (x y : IffTerm A V) :
    IPr (la x (li (li x x) (ng (la (ng x) y)))) x :=
  .trans (.symm (i_38 x y (li (li x x) (ng (la (ng x) y))))) <|
  .trans (i_904 x (ng (la (ng x) y))) (i_27 x y)

private theorem i_17 (x y z : IffTerm A V) :
    IPr (ng (la (ng (la x (li y (ng z)))) (ng (la (ng x) z)))) (li (la x y) (ng z)) :=
  .trans (.neg_congr (aR (.neg_congr (aR (.symm (eqMSCLIff_dns z)))))) (.symm (axAndIff x y (ng z)))

private theorem i_2046 (x y : IffTerm A V) :
    IPr (li x (ng (la (ng x) y))) (ng (la (ng x) (ng y))) := by
  have h := i_17 x (li x x) (la (ng x) y)
  have h1 : IPr (ng (la (ng (la x (li (li x x) (ng (la (ng x) y)))))
        (ng (la (ng x) (la (ng x) y)))))
      (ng (la (ng x) (ng (la (ng x) y)))) :=
    .neg_congr (.land_congr (.neg_congr (i_1975 x y)) (.neg_congr (i_33 (ng x) y)))
  exact .trans (iL (.symm (i_375 x))) <|
    .trans (.symm h) <|
    .trans h1 (.neg_congr (i_851 (ng x) y))

private theorem i_377 (x y : IffTerm A V) : IPr (la x (li x (ng (la (ng x) y)))) x :=
  .trans (.symm (i_38 x y (li x (ng (la (ng x) y))))) <|
  .trans (i_334 x (ng (la (ng x) y))) (i_27 x y)

private theorem i_233 (x : IffTerm A V) : IPr (la (ng x) x) (la x iF) :=
  .trans (.symm (eqMSCLIff_dns _)) <|
  .trans (.neg_congr (.trans (.neg_congr (aL (.neg_congr (.trans (.symm (eqMSCLIff_f5 x))
    (aR (.symm eqMSCLIff_neg_fa)))))) (i_61 x iF))) (eqMSCLIff_dns _)

private theorem i_865 (x y : IffTerm A V) :
    IPr (la x (ng (li x (ng (la (ng x) y))))) (la x iF) :=
  .trans (.symm (i_851 x (li x (ng (la (ng x) y))))) <|
  .trans (aR (.neg_congr (i_377 x y))) <|
  .trans (.symm (i_788 x x)) <|
  .trans (aL (.neg_congr (i_25 x))) (i_233 x)

private theorem i_21 (x : IffTerm A V) : IPr (li iF x) (ng x) := by
  have h := axAndIff iF iF x
  have h1 : IPr (ng (la (ng (la iF (li iF x))) (ng (la (ng iF) (ng x))))) (ng x) :=
    .trans (.neg_congr (.land_congr (.trans (.neg_congr (eqMSCLIff_f6 _)) eqMSCLIff_neg_fa)
      (.neg_congr (.trans (aL eqMSCLIff_neg_fa) (eqMSCLIff_tand (ng x)))))) <|
    .trans (.neg_congr (eqMSCLIff_tand (ng (ng x)))) (eqMSCLIff_dns (ng x))
  exact .trans (iL (.symm (eqMSCLIff_f6 iF))) (.trans h h1)

private theorem i_34 (x y : IffTerm A V) :
    IPr (ng (la (ng (la x (ng y))) (ng (la (ng x) (ng y))))) (li (la x iF) y) :=
  .trans (.neg_congr (aL (.neg_congr (aR (.symm (i_21 y)))))) (.symm (axAndIff x iF y))

private theorem i_16 (x y z : IffTerm A V) :
    IPr (ng (la (ng (la (ng x) (li y z))) (ng (la x (ng z))))) (li (la (ng x) y) z) :=
  .trans (.neg_congr (aR (.neg_congr (aL (.symm (eqMSCLIff_dns x)))))) (.symm (axAndIff (ng x) y z))

private theorem i_301 (x y : IffTerm A V) : IPr (la (ng x) (la x y)) (la x iF) :=
  .trans (.symm (axAssoc (ng x) x y)) <|
  .trans (aL (i_233 x)) (.trans (axAssoc x iF y) (aR (eqMSCLIff_f6 y)))

private theorem i_314 (x : IffTerm A V) : IPr (la x (ng x)) (la x iF) :=
  .trans (.symm (i_788 x x)) (.trans (aL (.neg_congr (i_25 x))) (i_233 x))

private theorem i_385 (x : IffTerm A V) : IPr (li (ng x) (ng x)) (ng (la x iF)) := by
  have h := i_16 x (ng x) (ng x)
  have h1 : IPr (ng (la (ng (la (ng x) (li (ng x) (ng x)))) (ng (la x (ng (ng x))))))
      (ng (la x iF)) :=
    .trans (.neg_congr (.land_congr (.neg_congr (i_375 (ng x)))
      (.neg_congr (.trans (aR (eqMSCLIff_dns x)) (i_25 x))))) <|
    .neg_congr (.trans (aL (eqMSCLIff_dns x)) (i_314 x))
  exact .trans (iL (.symm (i_25 (ng x)))) (.trans (.symm h) h1)

private theorem i_36 (x y : IffTerm A V) : IPr (la (ng x) (ng (la x y))) (ng x) :=
  .trans (aR (.neg_congr (aL (.symm (eqMSCLIff_dns x))))) (i_27 (ng x) y)

private theorem i_2045 (x y : IffTerm A V) :
    IPr (li (ng x) (ng (la x y))) (ng (la x (ng y))) := by
  have h := i_16 x (li (ng x) (ng x)) (ng (la x y))
  have h1 : IPr (ng (la (ng (la (ng x) (li (li (ng x) (ng x)) (ng (la x y)))))
        (ng (la x (ng (ng (la x y)))))))
      (ng (la x (ng y))) :=
    .trans (.neg_congr (.land_congr
      (.neg_congr (.trans (aR (iR (.neg_congr (aL (.symm (eqMSCLIff_dns x)))))) (i_1975 (ng x) y)))
      (.neg_congr (.trans (aR (eqMSCLIff_dns _)) (i_33 x y))))) <|
    .trans (.neg_congr (aL (eqMSCLIff_dns x))) (.neg_congr (i_851 x y))
  exact .trans (iL (.symm (i_375 (ng x)))) (.trans (.symm h) h1)

private theorem i_320 (x : IffTerm A V) : IPr (la (ng x) iF) (la x iF) :=
  .trans (.symm (i_301 (ng x) iF)) <|
  .trans (aL (eqMSCLIff_dns x)) <|
  .trans (.symm (axAssoc x (ng x) iF)) <|
  .trans (aL (i_314 x)) <|
  .trans (axAssoc x iF iF) (aR (eqMSCLIff_f6 iF))

private theorem i_iff_tr (x : IffTerm A V) : IPr (li x iT) x := by
  have h45 : ∀ v : IffTerm A V, IPr (ng (la (ng v) (ng (la (ng v) iF)))) (li v iT) := fun v ↦
    .trans (.neg_congr (.land_congr (.neg_congr (.trans (.symm (eqMSCLIff_f5 v))
      (aR (.symm (axTx iT))))) (.neg_congr (aR (.symm ngT))))) <|
    .trans (.symm (axAndIff v iT iT)) (iL (eqMSCLIff_f5 v))
  have hneg : ∀ u : IffTerm A V, IPr (li (ng u) iT) (ng u) := fun u ↦
    .trans (.symm (h45 (ng u))) <|
    .trans (.neg_congr (.land_congr (eqMSCLIff_dns u) (.neg_congr (aL (eqMSCLIff_dns u))))) <|
    .neg_congr (.trans (i_851 u iF) (.trans (aR eqMSCLIff_neg_fa) (eqMSCLIff_f5 u)))
  exact .trans (iL (.symm (eqMSCLIff_dns x))) (.trans (hneg (ng x)) (eqMSCLIff_dns x))

private theorem i_728 (x y : IffTerm A V) :
    IPr (la (ng (la x y)) (ng (la x iF))) (ng (la x y)) := by
  have h42 : IPr (la (ng (la x (li y iT))) (ng (la (ng x) (ng iT)))) (ng (li (la x y) iT)) :=
    .trans (.symm (eqMSCLIff_dns _)) (.neg_congr (.symm (axAndIff x y iT)))
  exact .trans (aR (.neg_congr (.symm (i_320 x)))) <|
    .trans (.land_congr (.neg_congr (aR (.symm (i_iff_tr y)))) (.neg_congr (aR (.symm ngT)))) <|
    .trans h42 (.neg_congr (i_iff_tr (la x y)))

private theorem i_3560 (x y : IffTerm A V) :
    IPr (li (la x iF) (ng (la x (ng y)))) (la x (ng y)) := by
  have h := i_34 x (ng (la x (ng y)))
  have hL : IPr (ng (la (ng (la x (ng (ng (la x (ng y))))))
        (ng (la (ng x) (ng (ng (la x (ng y)))))))) (la x (ng y)) :=
    .trans (.neg_congr (.land_congr (.neg_congr (.trans (aR (eqMSCLIff_dns _)) (i_33 x (ng y))))
      (.neg_congr (.trans (aR (eqMSCLIff_dns _)) (i_301 x (ng y)))))) <|
    .trans (.neg_congr (i_728 x (ng y))) (eqMSCLIff_dns _)
  exact .trans (.symm h) hL

private theorem i_3740 (x y : IffTerm A V) : IPr (li (la x iF) (ng (la x y))) (la x y) :=
  .trans (iR (.neg_congr (aR (.symm (eqMSCLIff_dns y))))) <|
  .trans (i_3560 x (ng y)) (aR (eqMSCLIff_dns y))

private theorem i_4073 (x y : IffTerm A V) :
    IPr (ng (la (ng (la x iF)) (ng (la x y)))) (la x y) := by
  have h := i_2046 (la x iF) (la x y)
  have hL : IPr (li (la x iF) (ng (la (ng (la x iF)) (la x y)))) (la x y) :=
    .trans (iR (.neg_congr (i_231 x y))) (i_3740 x y)
  exact .trans (.symm h) hL

private theorem i_31 (x y : IffTerm A V) :
    IPr (ng (la (ng (la x (li y x))) x)) (li (la x y) x) :=
  .trans (.neg_congr (aR (.symm (.trans (.neg_congr (i_25 (ng x))) (eqMSCLIff_dns x)))))
    (.symm (axAndIff x y x))

private theorem i_846 (x y : IffTerm A V) : IPr (ng (la x (ng (li y x)))) (li (la x y) x) :=
  .trans (.neg_congr (.symm (i_788 x (li y x)))) (i_31 x y)

private theorem i_1217 (x y : IffTerm A V) : IPr (la (li (la x y) x) x) (la x (li y x)) :=
  .trans (aL (.symm (i_846 x y))) <|
  .trans (i_788 x (ng (li y x))) (aR (eqMSCLIff_dns _))

private theorem i_332 (x : IffTerm A V) : IPr (la (ng (la x iF)) (ng x)) (ng x) :=
  .trans (aL (.neg_congr (.symm (i_320 x)))) (i_215 (ng x))

private theorem i_351 (x : IffTerm A V) : IPr (li (la x iF) x) (ng x) :=
  .trans (iL (.symm (i_320 x))) <|
  .trans (.symm (i_16 x iF x)) <|
  .trans (.neg_congr (.land_congr (.neg_congr (.trans (aR (i_21 x)) (i_25 (ng x))))
    (.neg_congr (i_314 x)))) <|
  .trans (.neg_congr (aL (eqMSCLIff_dns x))) <|
  .neg_congr (.trans (i_851 x iF) (.trans (aR eqMSCLIff_neg_fa) (eqMSCLIff_f5 x)))

private theorem i_360 (x : IffTerm A V) : IPr (li (la x iF) (ng x)) x :=
  .trans (iL (.symm (i_320 x))) (.trans (i_351 (ng x)) (eqMSCLIff_dns x))

private theorem i_1287 (x y : IffTerm A V) :
    IPr (la (ng x) (li (la x y) (ng x))) (la x iF) := by
  have h := i_1217 (ng x) (la x y)
  have hL : IPr (la (li (la (ng x) (la x y)) (ng x)) (ng x)) (la x iF) :=
    .trans (aL (iL (i_301 x y))) (.trans (aL (i_360 x)) (i_314 x))
  exact .trans (.symm h) hL

private theorem i_861 (x y : IffTerm A V) : IPr (la x (ng (la y (li x y)))) (la x (ng y)) :=
  .trans (.symm (i_851 x (la y (li x y)))) (.trans (aR (.neg_congr (i_334 x y))) (i_851 x y))

private theorem i_1942 (x y : IffTerm A V) :
    IPr (la x (la y (ng (la x iF)))) (la x (la y x)) :=
  .trans (aR (aR (.neg_congr (.symm (i_1287 x y))))) <|
  .trans (.symm (axAssoc x y _)) <|
  .trans (i_861 (la x y) (ng x)) <|
  .trans (aR (eqMSCLIff_dns x)) (axAssoc x y x)

private theorem i_c1 (x y : IffTerm A V) : IPr (la x (la y x)) (la x y) :=
  .trans (.symm (i_1942 x y)) <|
  .trans (.symm (axAssoc x y (ng (la x iF)))) <|
  .trans (aL (.symm (i_4073 x y))) <|
  .trans (i_788 (ng (la x iF)) (ng (la x y))) <|
  .trans (aR (eqMSCLIff_dns _)) (i_231 x y)

private theorem i_c2 (x y : IffTerm A V) : IPr (la x (la y (ng x))) (la x (la y iF)) :=
  .trans (.symm (axAssoc x y (ng x))) <|
  .trans (aL (.symm (i_c1 x y))) <|
  .trans (axAssoc x (la y x) (ng x)) <|
  .trans (aR (axAssoc y x (ng x))) <|
  .trans (aR (aR (i_314 x))) <|
  .trans (aR (.symm (axAssoc y x iF))) <|
  .trans (.symm (axAssoc x (la y x) iF)) <|
  .trans (aL (i_c1 x y)) (axAssoc x y iF)

-- Short proof of iff_nn (`~x <-> ~y = x <-> y`) & OrIff
private theorem i_4513 (x y : IffTerm A V) : IPr (la x (ng (li (ng x) y))) (la x y) := by
  have h127 : IPr (la (ng (la (ng x) (li iT y))) (ng (la x (ng y)))) (ng (li (la (ng x) iT) y)) :=
    .trans (.symm (eqMSCLIff_dns _)) (.neg_congr (i_16 x iT y))
  exact .trans (aR (.neg_congr (iL (.symm (eqMSCLIff_f5 (ng x)))))) <|
    .trans (aR (.symm h127)) <|
    .trans (i_38 x (li iT y) (ng (la x (ng y)))) <|
    .trans (i_851 x (ng y)) (aR (eqMSCLIff_dns y))

private theorem i_4546 (x y : IffTerm A V) : IPr (la (ng x) (ng (li x y))) (la (ng x) y) :=
  .trans (aR (.neg_congr (iL (.symm (eqMSCLIff_dns x))))) (i_4513 (ng x) y)

private theorem i_12023 (x y : IffTerm A V) : IPr (la x (ng (li x y))) (la x (ng y)) := by
  have h204 : IPr (la (ng (la x y)) (ng (la (ng x) (ng y)))) (ng (li x y)) :=
    .trans (.symm (eqMSCLIff_dns _)) <|
    .neg_congr (.trans (.symm (axOr _ _)) (.symm (eqMSCLIff_iffDef x y)))
  have h4290 : ∀ z : IffTerm A V, IPr (la x (la (ng (la x y)) (ng (la (ng x) z))))
      (la x (ng (la x y))) := fun z ↦
    .trans (.symm (axAssoc x (ng (la x y)) _)) <|
    .trans (aL (.symm (i_c1 x (ng (la x y))))) <|
    .trans (axAssoc x (la (ng (la x y)) x) (ng (la (ng x) z))) <|
    .trans (aR (axAssoc (ng (la x y)) x (ng (la (ng x) z)))) <|
    .trans (aR (aR (i_27 x z))) (i_c1 x (ng (la x y)))
  exact .trans (aR (.symm h204)) <|
    .trans (h4290 (ng y)) (i_851 x y)

private theorem i_12138 (x y : IffTerm A V) : IPr (li (la x iF) (li x y)) (li x (ng y)) :=
  .trans (.symm (i_34 x (li x y))) <|
  .trans (.neg_congr (.land_congr (.neg_congr (i_12023 x y)) (.neg_congr (i_4546 x y)))) <|
  .trans (.neg_congr (aR (.neg_congr (aR (.symm (eqMSCLIff_dns y)))))) <|
  .trans (.symm (axOr _ _)) (.symm (eqMSCLIff_iffDef x (ng y)))

private theorem i_12139 (x y : IffTerm A V) : IPr (li (la x iF) (li (ng x) y)) (li x y) :=
  .trans (.symm (i_34 x (li (ng x) y))) <|
  .trans (.neg_congr (.land_congr (.neg_congr (i_4513 x y)) (.neg_congr (i_12023 (ng x) y)))) <|
  .trans (.symm (axOr _ _)) (.symm (eqMSCLIff_iffDef x y))

private theorem i_iff_nn (x y : IffTerm A V) : IPr (li (ng x) (ng y)) (li x y) :=
  .trans (.symm (i_12138 (ng x) y)) <|
  .trans (iL (i_320 x)) (i_12139 x y)

private theorem i_orIff (x y z : IffTerm A V) :
    IPr (li (lo x y) z) (lo (la (ng x) (li y z)) (la x z)) := by
  have hneg : IPr (li (ng (la (ng x) (ng y))) z) (li (la (ng x) (ng y)) (ng z)) :=
    .trans (iR (.symm (eqMSCLIff_dns z))) (i_iff_nn (la (ng x) (ng y)) (ng z))
  exact .trans (iL (axOr x y)) <|
    .trans hneg <|
    .trans (.andIff trivial (ng x) (ng y) (ng z)) <|
    .lor_congr (aR (i_iff_nn y z)) (.land_congr (eqMSCLIff_dns x) (eqMSCLIff_dns z))

-- Our 10-step algebraic proof of Mem from OrIff, IffDef, C1, C2, s3_304, Assoc!
private theorem i_and_or_neg_fa (a b : IffTerm A V) :
    IPr (lo (la a b) (la (ng a) iF)) (la a b) :=
  .trans (.lor_congr (aR (.symm (i_iff_tr b))) (aR (.symm ngT))) <|
  .trans (.symm (.andIff trivial a b iT)) (i_iff_tr (la a b))

private theorem i_and_neg_congr {p a b : IffTerm A V} (h : IPr (la p a) (la p b)) :
    IPr (la p (ng a)) (la p (ng b)) :=
  .trans (.symm (i_851 p a)) (.trans (aR (.neg_congr h)) (i_851 p b))

private theorem i_and_or_congr_left {p a a' b : IffTerm A V} (h : IPr (la p a) (la p a')) :
    IPr (la p (lo a b)) (la p (lo a' b)) :=
  .trans (aR (axOr a b)) <|
  .trans (.symm (i_851 p (la (ng a) (ng b)))) <|
  .trans (aR (.neg_congr (.trans (.symm (axAssoc p (ng a) (ng b)))
    (.trans (aL (i_and_neg_congr h)) (axAssoc p (ng a') (ng b)))))) <|
  .trans (i_851 p (la (ng a') (ng b))) (aR (.symm (axOr a' b)))

private theorem i_and_or_congr_right {p a b b' : IffTerm A V}
    (h : IPr (la (la p (ng a)) b) (la (la p (ng a)) b')) :
    IPr (la p (lo a b)) (la p (lo a b')) :=
  .trans (aR (axOr a b)) <|
  .trans (.symm (i_851 p (la (ng a) (ng b)))) <|
  .trans (aR (.neg_congr (.trans (.symm (axAssoc p (ng a) (ng b)))
    (.trans (i_and_neg_congr h) (axAssoc p (ng a) (ng b')))))) <|
  .trans (i_851 p (la (ng a) (ng b'))) (aR (.symm (axOr a b')))

private theorem i_and_or_of_and_fa {p a b : IffTerm A V} (h : IPr (la p a) (la p iF)) :
    IPr (la p (lo a b)) (la p b) := by
  have hna : IPr (la p (ng a)) p :=
    .trans (i_and_neg_congr h) (.trans (aR eqMSCLIff_neg_fa) (eqMSCLIff_f5 p))
  exact .trans (aR (axOr a b)) <|
    .trans (.symm (i_851 p (la (ng a) (ng b)))) <|
    .trans (aR (.neg_congr (.trans (.symm (axAssoc p (ng a) (ng b))) (aL hna)))) <|
    .trans (i_851 p (ng b)) (aR (eqMSCLIff_dns b))

private theorem i_and_neg_or_self (q z : IffTerm A V) :
    IPr (la q (ng (lo q z))) (la q iF) :=
  .trans (.symm (i_851 q (lo q z))) <|
  .trans (aR (.neg_congr (.abs trivial q z))) (i_314 q)

private theorem i_iff_neg_or (a z : IffTerm A V) :
    IPr (li a (lo (ng a) z)) (la a z) :=
  .trans (eqMSCLIff_iffDef a (lo (ng a) z)) <|
  .trans (.lor_congr (i_and_or_of_and_fa (i_314 a)) (i_and_neg_or_self (ng a) z))
    (i_and_or_neg_fa a z)

private theorem i_and_iff_or_left_absorb (p w u z : IffTerm A V) :
    IPr (la p (li w (lo (la p u) z))) (la p (li w (lo u z))) := by
  have habs : ∀ r : IffTerm A V,
      IPr (la (la p r) (lo (la p u) z)) (la (la p r) (lo u z)) := fun r ↦
    i_and_or_congr_left <|
      .trans (.symm (axAssoc (la p r) p u)) (aL (.trans (axAssoc p r p) (i_c1 p r)))
  let c := lo (la p u) z
  let c' := lo u z
  have h1 : IPr (la p (la w c)) (la p (la w c')) :=
    .trans (.symm (axAssoc p w c)) (.trans (habs w) (axAssoc p w c'))
  have h2 : IPr (la (la p (ng (la w c'))) (la (ng w) (ng c)))
      (la (la p (ng (la w c'))) (la (ng w) (ng c'))) := by
    have ha := axAssoc p (ng (la w c')) (ng w)
    exact .trans (.symm (axAssoc (la p (ng (la w c'))) (ng w) (ng c))) <|
      .trans (i_and_neg_congr (.trans (aL ha) (.trans (habs (la (ng (la w c')) (ng w)))
        (aL (.symm ha))))) <|
      axAssoc (la p (ng (la w c'))) (ng w) (ng c')
  exact .trans (aR (eqMSCLIff_iffDef w c)) <|
    .trans (i_and_or_congr_left h1) <|
    .trans (i_and_or_congr_right h2) (aR (.symm (eqMSCLIff_iffDef w c')))

/-- Axiom `(Mem)` in $\mathrm{EqMSCL}_{\ell\mathrm{I}}$:
$(x \lor_\ell y) \land_\ell z = (\neg x \land_\ell (y \land_\ell z)) \lor_\ell (x \land_\ell z)$. -/
theorem eqMSCLIff_mem (x y z : IffTerm A V) :
    EqMSCLIffProv (.land (.lor x y) z)
      (.lor (.land (.neg x) (.land y z)) (.land x z)) := by
  have hxfa : IPr (la x (la (ng x) (ng y))) (la x iF) :=
    .trans (.symm (axAssoc x (ng x) (ng y))) <|
    .trans (aL (i_314 x)) (.trans (axAssoc x iF (ng y)) (aR (eqMSCLIff_f6 (ng y))))
  exact .trans (.symm (i_iff_neg_or (lo x y) z)) <|
    .trans (iR (.lor_congr (.trans (.neg_congr (axOr x y)) (eqMSCLIff_dns _)) (.refl z))) <|
    .trans (i_orIff x y (lo (la (ng x) (ng y)) z)) <|
    .trans (.lor_congr (i_and_iff_or_left_absorb (ng x) y (ng y) z) (i_and_or_of_and_fa hxfa)) <|
    .lor_congr (aR (i_iff_neg_or y z)) (.refl _)

end IffDerivations

/-- Theorem 5.2(1): $\mathrm{EqMSCL}_{\ell\mathrm{I}} \vdash
\mathrm{EqMSCL}$. -/
theorem eqMSCL_of_eqMSCLIff {A : Type u} {V : Type v} {s t : SCLTerm A V}
    (h : EqMSCLProv s t) : EqMSCLIffProv s.toIff t.toIff := by
  induction h with
  | neg => exact eqMSCLIff_neg
  | or x y => exact .or trivial x.toIff y.toIff
  | tand x => exact eqMSCLIff_tand x.toIff
  | abs x y => exact .abs trivial x.toIff y.toIff
  | mem x y z => exact eqMSCLIff_mem x.toIff y.toIff z.toIff
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂

end Papers.arxiv_2203_09321
