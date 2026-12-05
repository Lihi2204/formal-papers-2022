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

public import Papers.arxiv_2203_09321.BiconditionalCalculus

/-!
# Left-Sequential Biconditional ($\ell\mathrm{IFF}$), Theorem 5.2, and Duality (Theorem 5.3)

This module completes Section 5 of Papuc and Ponse,
*Non-commutative propositional logic with short-circuited biconditional and NAND*
(`arXiv:2203.09321`).

## Main definitions

* `Papers.arxiv_2203_09321.MixedIffTerm`, `Papers.arxiv_2203_09321.CPMixedIffProv`,
  `Papers.arxiv_2203_09321.CPMemMixedIffProv`: Definition 5.1, adding
  $\Leftrightarrow_\ell$ via $x \Leftrightarrow_\ell y = y \triangleleft x \triangleright
  (\mathsf{F} \triangleleft y \triangleright \mathsf{T})$.
* `Papers.arxiv_2203_09321.EqMSCLPlusIffProv`: $\mathrm{EqMSCL} \cup
  \{x \Leftrightarrow_\ell y = (x \land_\ell y) \lor_\ell (\neg x \land_\ell \neg y)\}$.
* `Papers.arxiv_2203_09321.IffModel`: algebraic semantics for
  $\Sigma_{\mathrm{SCL}}^{\ell\mathrm{I}}$.
* `Papers.arxiv_2203_09321.IffXorTerm`, `Papers.arxiv_2203_09321.EqMSCLIffXorProv`,
  `Papers.arxiv_2203_09321.EqMSCLXorProvFrom`:
  $\Sigma_{\mathrm{SCL}}^{\ell\mathrm{I}\ell\mathrm{X}}$,
  $\mathrm{EqMSCL}_{\ell\mathrm{I}\ell\mathrm{X}}$, and the dual $\ell\mathrm{XOR}$
  axiomatization.

## Main results

* `Papers.arxiv_2203_09321.cpMemMixedIff_iff_eq_scl`:
  $\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell, \Leftrightarrow_\ell) \vdash
  x \Leftrightarrow_\ell y = (x \land_\ell y) \lor_\ell (\neg x \land_\ell \neg y)$.
* `Papers.arxiv_2203_09321.eqMSCLIff_of_eqMSCLPlusIff` and
  `Papers.arxiv_2203_09321.eqMSCLIff_independent`: Theorem 5.2(2) and 5.2(3).
* `Papers.arxiv_2203_09321.eqMSCLIffProv_iff_eqMSCL_toSCL` and
  `Papers.arxiv_2203_09321.eqMSCLIffProv_iff_cpMemMixedIff`: completeness of
  $\mathrm{EqMSCL}_{\ell\mathrm{I}}$, with all seven consequences listed in Section 5
  (including the dual of axiom `(AX4)`).
* `Papers.arxiv_2203_09321.eqMSCLIffXor_duality`: Theorem 5.3 (Duality for
  $\mathrm{EqMSCL}_{\ell\mathrm{I}\ell\mathrm{X}}$).
* `Papers.arxiv_2203_09321.eqMSCLXor_equiv_iffXor` and
  `Papers.arxiv_2203_09321.eqMSCLXor_independent`: equivalence and independence of the dual
  $\ell\mathrm{XOR}$ axiomatization.
-/

public section

namespace Papers.arxiv_2203_09321

universe u v w

/-! ### Definition 5.1: $\ell\mathrm{IFF}$ in $\mathrm{CP}$ and
$\mathrm{CP}_{\mathit{mem}}$ -/

/-- Mixed terms extending `MixedTerm` with the left-sequential biconditional
$\Leftrightarrow_\ell$ (Definition 5.1). -/
inductive MixedIffTerm (A : Type u) (V : Type v) : Type max u v
  | tr : MixedIffTerm A V
  | fa : MixedIffTerm A V
  | atom : A → MixedIffTerm A V
  | var : V → MixedIffTerm A V
  | cond : MixedIffTerm A V → MixedIffTerm A V → MixedIffTerm A V → MixedIffTerm A V
  | neg : MixedIffTerm A V → MixedIffTerm A V
  | land : MixedIffTerm A V → MixedIffTerm A V → MixedIffTerm A V
  | lor : MixedIffTerm A V → MixedIffTerm A V → MixedIffTerm A V
  | liff : MixedIffTerm A V → MixedIffTerm A V → MixedIffTerm A V
  deriving DecidableEq

/-- Embedding `MixedTerm` into `MixedIffTerm`. -/
@[expose] def MixedTerm.toMixedIff {A : Type u} {V : Type v} :
    MixedTerm A V → MixedIffTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .cond p q r => .cond p.toMixedIff q.toMixedIff r.toMixedIff
  | .neg p => .neg p.toMixedIff
  | .land p q => .land p.toMixedIff q.toMixedIff
  | .lor p q => .lor p.toMixedIff q.toMixedIff

/-- Embedding `IffTerm` into `MixedIffTerm`. -/
@[expose] def IffTerm.toMixedIff {A : Type u} {V : Type v} : IffTerm A V → MixedIffTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.toMixedIff
  | .land p q => .land p.toMixedIff q.toMixedIff
  | .lor p q => .lor p.toMixedIff q.toMixedIff
  | .liff p q => .liff p.toMixedIff q.toMixedIff

/-- Translation of `MixedIffTerm` into `MixedTerm` eliminating $\Leftrightarrow_\ell$ via
Definition 5.1: $x \Leftrightarrow_\ell y \mapsto y \triangleleft x \triangleright
(\mathsf{F} \triangleleft y \triangleright \mathsf{T})$. -/
@[expose] def MixedIffTerm.toMixed {A : Type u} {V : Type v} :
    MixedIffTerm A V → MixedTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .cond p q r => .cond p.toMixed q.toMixed r.toMixed
  | .neg p => .neg p.toMixed
  | .land p q => .land p.toMixed q.toMixed
  | .lor p q => .lor p.toMixed q.toMixed
  | .liff p q => .cond q.toMixed p.toMixed (.cond .fa q.toMixed .tr)

/-- `MixedIffTerm.toMixed` on an atom. -/
theorem MixedIffTerm.toMixed_atom {A : Type u} {V : Type v} (a : A) :
    (MixedIffTerm.atom (V := V) a).toMixed = .atom a := rfl

/-- `MixedIffTerm.toMixed` on negation. -/
theorem MixedIffTerm.toMixed_neg {A : Type u} {V : Type v} (p : MixedIffTerm A V) :
    (MixedIffTerm.neg p).toMixed = .neg p.toMixed := rfl

/-- `MixedIffTerm.toMixed` on conjunction. -/
theorem MixedIffTerm.toMixed_land {A : Type u} {V : Type v} (p q : MixedIffTerm A V) :
    (MixedIffTerm.land p q).toMixed = .land p.toMixed q.toMixed := rfl

/-- `MixedIffTerm.toMixed` on $\Leftrightarrow_\ell$. -/
theorem MixedIffTerm.toMixed_liff {A : Type u} {V : Type v} (p q : MixedIffTerm A V) :
    (MixedIffTerm.liff p q).toMixed = .cond q.toMixed p.toMixed (.cond .fa q.toMixed .tr) := rfl

/-- `toMixed` is a left inverse to `MixedTerm.toMixedIff`. -/
@[simp] theorem MixedTerm.toMixed_toMixedIff {A : Type u} {V : Type v} (p : MixedTerm A V) :
    p.toMixedIff.toMixed = p := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | cond _ _ _ ih₁ ih₂ ih₃ => simp [MixedTerm.toMixedIff, MixedIffTerm.toMixed, ih₁, ih₂, ih₃]
  | neg _ ih => simp [MixedTerm.toMixedIff, MixedIffTerm.toMixed, ih]
  | land _ _ ih₁ ih₂ => simp [MixedTerm.toMixedIff, MixedIffTerm.toMixed, ih₁, ih₂]
  | lor _ _ ih₁ ih₂ => simp [MixedTerm.toMixedIff, MixedIffTerm.toMixed, ih₁, ih₂]

/-- Equational derivability in $\mathrm{CP}(\neg, \land_\ell, \lor_\ell, \Leftrightarrow_\ell)$
(Definition 5.1: $x \Leftrightarrow_\ell y = y \triangleleft x \triangleright
(\mathsf{F} \triangleleft y \triangleright \mathsf{T})$). -/
inductive CPMixedIffProv {A : Type u} {V : Type v} :
    MixedIffTerm A V → MixedIffTerm A V → Prop
  | cp1 (x y : MixedIffTerm A V) : CPMixedIffProv (.cond x .tr y) x
  | cp2 (x y : MixedIffTerm A V) : CPMixedIffProv (.cond x .fa y) y
  | cp3 (x : MixedIffTerm A V) : CPMixedIffProv (.cond .tr x .fa) x
  | cp4 (x y z u w : MixedIffTerm A V) :
      CPMixedIffProv (.cond x (.cond y z u) w) (.cond (.cond x y w) z (.cond x u w))
  | negDef (x : MixedIffTerm A V) : CPMixedIffProv (.neg x) (.cond .fa x .tr)
  | andDef (x y : MixedIffTerm A V) : CPMixedIffProv (.land x y) (.cond y x .fa)
  | orDef (x y : MixedIffTerm A V) :
      CPMixedIffProv (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | iffDef (x y : MixedIffTerm A V) :
      CPMixedIffProv (.liff x y) (.cond y x (.cond .fa y .tr))
  | refl (x : MixedIffTerm A V) : CPMixedIffProv x x
  | symm {x y : MixedIffTerm A V} : CPMixedIffProv x y → CPMixedIffProv y x
  | trans {x y z : MixedIffTerm A V} :
      CPMixedIffProv x y → CPMixedIffProv y z → CPMixedIffProv x z
  | cond_congr {x₁ x₂ y₁ y₂ z₁ z₂ : MixedIffTerm A V} :
      CPMixedIffProv x₁ x₂ → CPMixedIffProv y₁ y₂ → CPMixedIffProv z₁ z₂ →
      CPMixedIffProv (.cond x₁ y₁ z₁) (.cond x₂ y₂ z₂)
  | neg_congr {x₁ x₂ : MixedIffTerm A V} :
      CPMixedIffProv x₁ x₂ → CPMixedIffProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : MixedIffTerm A V} :
      CPMixedIffProv x₁ x₂ → CPMixedIffProv y₁ y₂ →
      CPMixedIffProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : MixedIffTerm A V} :
      CPMixedIffProv x₁ x₂ → CPMixedIffProv y₁ y₂ →
      CPMixedIffProv (.lor x₁ y₁) (.lor x₂ y₂)
  | liff_congr {x₁ x₂ y₁ y₂ : MixedIffTerm A V} :
      CPMixedIffProv x₁ x₂ → CPMixedIffProv y₁ y₂ →
      CPMixedIffProv (.liff x₁ y₁) (.liff x₂ y₂)

/-- Equational derivability in
$\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell, \Leftrightarrow_\ell)$. -/
inductive CPMemMixedIffProv {A : Type u} {V : Type v} :
    MixedIffTerm A V → MixedIffTerm A V → Prop
  | cp1 (x y : MixedIffTerm A V) : CPMemMixedIffProv (.cond x .tr y) x
  | cp2 (x y : MixedIffTerm A V) : CPMemMixedIffProv (.cond x .fa y) y
  | cp3 (x : MixedIffTerm A V) : CPMemMixedIffProv (.cond .tr x .fa) x
  | cp4 (x y z u w : MixedIffTerm A V) :
      CPMemMixedIffProv (.cond x (.cond y z u) w) (.cond (.cond x y w) z (.cond x u w))
  | cpmem (x y z u v w : MixedIffTerm A V) :
      CPMemMixedIffProv (.cond x y (.cond z u (.cond v y w)))
        (.cond x y (.cond z u w))
  | negDef (x : MixedIffTerm A V) : CPMemMixedIffProv (.neg x) (.cond .fa x .tr)
  | andDef (x y : MixedIffTerm A V) : CPMemMixedIffProv (.land x y) (.cond y x .fa)
  | orDef (x y : MixedIffTerm A V) :
      CPMemMixedIffProv (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | iffDef (x y : MixedIffTerm A V) :
      CPMemMixedIffProv (.liff x y) (.cond y x (.cond .fa y .tr))
  | refl (x : MixedIffTerm A V) : CPMemMixedIffProv x x
  | symm {x y : MixedIffTerm A V} : CPMemMixedIffProv x y → CPMemMixedIffProv y x
  | trans {x y z : MixedIffTerm A V} :
      CPMemMixedIffProv x y → CPMemMixedIffProv y z → CPMemMixedIffProv x z
  | cond_congr {x₁ x₂ y₁ y₂ z₁ z₂ : MixedIffTerm A V} :
      CPMemMixedIffProv x₁ x₂ → CPMemMixedIffProv y₁ y₂ → CPMemMixedIffProv z₁ z₂ →
      CPMemMixedIffProv (.cond x₁ y₁ z₁) (.cond x₂ y₂ z₂)
  | neg_congr {x₁ x₂ : MixedIffTerm A V} :
      CPMemMixedIffProv x₁ x₂ → CPMemMixedIffProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : MixedIffTerm A V} :
      CPMemMixedIffProv x₁ x₂ → CPMemMixedIffProv y₁ y₂ →
      CPMemMixedIffProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : MixedIffTerm A V} :
      CPMemMixedIffProv x₁ x₂ → CPMemMixedIffProv y₁ y₂ →
      CPMemMixedIffProv (.lor x₁ y₁) (.lor x₂ y₂)
  | liff_congr {x₁ x₂ y₁ y₂ : MixedIffTerm A V} :
      CPMemMixedIffProv x₁ x₂ → CPMemMixedIffProv y₁ y₂ →
      CPMemMixedIffProv (.liff x₁ y₁) (.liff x₂ y₂)

/-- Lifting `CPMixedIffProv` into `CPMemMixedIffProv`. -/
theorem CPMixedIffProv.toCPMem {A : Type u} {V : Type v} {s t : MixedIffTerm A V}
    (h : CPMixedIffProv s t) : CPMemMixedIffProv s t := by
  induction h with
  | cp1 => exact .cp1 _ _
  | cp2 => exact .cp2 _ _
  | cp3 => exact .cp3 _
  | cp4 => exact .cp4 _ _ _ _ _
  | negDef => exact .negDef _
  | andDef => exact .andDef _ _
  | orDef => exact .orDef _ _
  | iffDef => exact .iffDef _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₁ ih₂ ih₃
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | liff_congr _ _ ih₁ ih₂ => exact .liff_congr ih₁ ih₂

/-- Lifting `CPMixedProv` into `CPMixedIffProv`. -/
theorem CPMixedProv.toMixedIff {A : Type u} {V : Type v} {s t : MixedTerm A V}
    (h : CPMixedProv s t) : CPMixedIffProv s.toMixedIff t.toMixedIff := by
  induction h with
  | cp1 => exact .cp1 _ _
  | cp2 => exact .cp2 _ _
  | cp3 => exact .cp3 _
  | cp4 => exact .cp4 _ _ _ _ _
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

/-- Lifting `CPMemMixedProv` into `CPMemMixedIffProv`. -/
theorem CPMemMixedProv.toMixedIff {A : Type u} {V : Type v} {s t : MixedTerm A V}
    (h : CPMemMixedProv s t) : CPMemMixedIffProv s.toMixedIff t.toMixedIff := by
  induction h with
  | cp1 => exact .cp1 _ _
  | cp2 => exact .cp2 _ _
  | cp3 => exact .cp3 _
  | cp4 => exact .cp4 _ _ _ _ _
  | cpmem => exact .cpmem _ _ _ _ _ _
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

private theorem cpMemMixedIff_eq_toMixed {A : Type u} {V : Type v} (p : MixedIffTerm A V) :
    CPMemMixedIffProv p p.toMixed.toMixedIff := by
  induction p with
  | tr | fa | atom _ | var _ => exact .refl _
  | cond _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₁ ih₂ ih₃
  | neg _ ih => exact .neg_congr ih
  | land _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | liff p q ih₁ ih₂ =>
    exact .trans (.iffDef p q)
      (.cond_congr ih₂ ih₁ (.cond_congr (.refl .fa) ih₂ (.refl .tr)))

private theorem cpMemMixed_of_cpMemMixedIff {A : Type u} {V : Type v} {s t : MixedIffTerm A V}
    (h : CPMemMixedIffProv s t) : CPMemMixedProv s.toMixed t.toMixed := by
  induction h with
  | cp1 => exact .cp1 _ _
  | cp2 => exact .cp2 _ _
  | cp3 => exact .cp3 _
  | cp4 => exact .cp4 _ _ _ _ _
  | cpmem => exact .cpmem _ _ _ _ _ _
  | negDef => exact .negDef _
  | andDef => exact .andDef _ _
  | orDef => exact .orDef _ _
  | iffDef => exact .refl _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₁ ih₂ ih₃
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | liff_congr _ _ ih₁ ih₂ =>
    exact .cond_congr ih₂ ih₁ (.cond_congr (.refl .fa) ih₂ (.refl .tr))

/-- Conservative extension: `CPMemMixedIffProv` coincides with `CPMemMixedProv` after
eliminating $\Leftrightarrow_\ell$ via Definition 5.1. -/
theorem cpMemMixedIffProv_iff_toMixed {A : Type u} {V : Type v} (s t : MixedIffTerm A V) :
    CPMemMixedIffProv s t ↔ CPMemMixedProv s.toMixed t.toMixed :=
  ⟨cpMemMixed_of_cpMemMixedIff, fun h ↦
    .trans (cpMemMixedIff_eq_toMixed s) (.trans h.toMixedIff (.symm (cpMemMixedIff_eq_toMixed t)))⟩

/-- Section 5 (following Definition 5.1): in
$\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell, \Leftrightarrow_\ell)$,
$x \Leftrightarrow_\ell y = (x \land_\ell y) \lor_\ell (\neg x \land_\ell \neg y)$. -/
theorem cpMemMixedIff_iff_eq_scl {A : Type u} {V : Type v} (x y : MixedIffTerm A V) :
    CPMemMixedIffProv (.liff x y) (.lor (.land x y) (.land (.neg x) (.neg y))) := by
  rw [cpMemMixedIffProv_iff_toMixed]
  exact .trans (.cond_congr (.refl y.toMixed) (.refl x.toMixed) (.symm (.negDef y.toMixed)))
    (.symm (cpMemMixed_defcorres x.toMixed y.toMixed (.neg y.toMixed)))

/-- Section 5, Footnote 3: full left-sequential conjunction
$x \mathbin{\land_{\mathrm{f}}} y = y \triangleleft x \triangleright
(\mathsf{F} \triangleleft y \triangleright \mathsf{F})$ equals
$(x \lor_\ell (y \land_\ell \mathsf{F})) \land_\ell y$ in
$\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell)$. -/
theorem cpMemMixed_fullAnd_eq {A : Type u} {V : Type v} (x y : MixedTerm A V) :
    CPMemMixedProv (.cond y x (.cond .fa y .fa))
      (.land (.lor x (.land y .fa)) y) := by
  have h1 : CPMemMixedProv (A := PEmpty.{1}) (V := Fin 2)
      (.cond (.var 1) (.var 0) (.cond .fa (.var 1) .fa))
      (.land (.lor (.var 0) (.land (.var 1) .fa)) (.var 1)) := by
    rw [cpMemMixedProv_iff_mbfMixed_asClosed]
    exact mbfMixed_eq_of_mfEval rfl
  let lift : MixedTerm PEmpty.{1} (Fin 2) → MixedTerm A V :=
    fun p ↦ p.rec .tr .fa PEmpty.elim (fun i ↦ match i with | 0 => x | 1 => y)
      (fun _ _ _ ih₁ ih₂ ih₃ ↦ .cond ih₁ ih₂ ih₃)
      (fun _ ih ↦ .neg ih)
      (fun _ _ ih₁ ih₂ ↦ .land ih₁ ih₂)
      (fun _ _ ih₁ ih₂ ↦ .lor ih₁ ih₂)
  have hl : ∀ {p q : MixedTerm PEmpty.{1} (Fin 2)}, CPMemMixedProv p q →
      CPMemMixedProv (lift p) (lift q) := by
    intro p q hpq
    induction hpq with
    | cp1 => exact .cp1 _ _
    | cp2 => exact .cp2 _ _
    | cp3 => exact .cp3 _
    | cp4 => exact .cp4 _ _ _ _ _
    | cpmem => exact .cpmem _ _ _ _ _ _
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
  exact hl h1

/-! ### Theorem 5.2(2): $\mathrm{EqMSCL} \cup \{x \Leftrightarrow_\ell y =
(x \land_\ell y) \lor_\ell (\neg x \land_\ell \neg y)\} \vdash \mathrm{EqMSCL}_{\ell\mathrm{I}}$ -/

/-- Derivability in $\mathrm{EqMSCL} \cup
\{x \Leftrightarrow_\ell y = (x \land_\ell y) \lor_\ell (\neg x \land_\ell \neg y)\}$
(Theorem 5.2(2)). -/
inductive EqMSCLPlusIffProv {A : Type u} {V : Type v} : IffTerm A V → IffTerm A V → Prop
  | neg : EqMSCLPlusIffProv .fa (.neg .tr)
  | or (x y : IffTerm A V) :
      EqMSCLPlusIffProv (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | tand (x : IffTerm A V) : EqMSCLPlusIffProv (.land .tr x) x
  | abs (x y : IffTerm A V) : EqMSCLPlusIffProv (.land x (.lor x y)) x
  | mem (x y z : IffTerm A V) :
      EqMSCLPlusIffProv (.land (.lor x y) z)
        (.lor (.land (.neg x) (.land y z)) (.land x z))
  | defIff (x y : IffTerm A V) :
      EqMSCLPlusIffProv (.liff x y) (.lor (.land x y) (.land (.neg x) (.neg y)))
  | refl (x : IffTerm A V) : EqMSCLPlusIffProv x x
  | symm {x y : IffTerm A V} : EqMSCLPlusIffProv x y → EqMSCLPlusIffProv y x
  | trans {x y z : IffTerm A V} :
      EqMSCLPlusIffProv x y → EqMSCLPlusIffProv y z → EqMSCLPlusIffProv x z
  | neg_congr {x₁ x₂ : IffTerm A V} :
      EqMSCLPlusIffProv x₁ x₂ → EqMSCLPlusIffProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : IffTerm A V} :
      EqMSCLPlusIffProv x₁ x₂ → EqMSCLPlusIffProv y₁ y₂ →
      EqMSCLPlusIffProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : IffTerm A V} :
      EqMSCLPlusIffProv x₁ x₂ → EqMSCLPlusIffProv y₁ y₂ →
      EqMSCLPlusIffProv (.lor x₁ y₁) (.lor x₂ y₂)
  | liff_congr {x₁ x₂ y₁ y₂ : IffTerm A V} :
      EqMSCLPlusIffProv x₁ x₂ → EqMSCLPlusIffProv y₁ y₂ →
      EqMSCLPlusIffProv (.liff x₁ y₁) (.liff x₂ y₂)

private theorem eqMSCL_of_eqMSCLIff_toSCL {A : Type u} {V : Type v} {s t : IffTerm A V}
    (h : EqMSCLIffProv s t) : EqMSCLProv s.toSCL t.toSCL := by
  have hcheck : ∀ {p q : IffTerm PEmpty.{1} (Fin 3)},
      mbfMixed p.toSCL.toMixed.asClosed = mbfMixed q.toSCL.toMixed.asClosed →
      ∀ (x y z : SCLTerm A V), EqMSCLProv
        (p.toSCL.rec .tr .fa PEmpty.elim (fun i ↦ match i with | 0 => x | 1 => y | 2 => z)
          (fun _ ih ↦ .neg ih) (fun _ _ ih₁ ih₂ ↦ .land ih₁ ih₂)
          (fun _ _ ih₁ ih₂ ↦ .lor ih₁ ih₂))
        (q.toSCL.rec .tr .fa PEmpty.elim (fun i ↦ match i with | 0 => x | 1 => y | 2 => z)
          (fun _ ih ↦ .neg ih) (fun _ _ ih₁ ih₂ ↦ .land ih₁ ih₂)
          (fun _ _ ih₁ ih₂ ↦ .lor ih₁ ih₂)) := by
    intro p q hbf x y z
    have hpq : EqMSCLProv p.toSCL q.toSCL :=
      (eqMSCLProv_iff_msclProv _ _).mpr
        (msclProv_iff.mpr ((cpMemMixedProv_iff_mbfMixed_asClosed _ _).mpr hbf))
    have hsubst : ∀ {r₁ r₂ : SCLTerm PEmpty.{1} (Fin 3)}, EqMSCLProv r₁ r₂ →
        EqMSCLProv
          (r₁.rec .tr .fa PEmpty.elim (fun i ↦ match i with | 0 => x | 1 => y | 2 => z)
            (fun _ ih ↦ .neg ih) (fun _ _ ih₁ ih₂ ↦ .land ih₁ ih₂)
            (fun _ _ ih₁ ih₂ ↦ .lor ih₁ ih₂))
          (r₂.rec .tr .fa PEmpty.elim (fun i ↦ match i with | 0 => x | 1 => y | 2 => z)
            (fun _ ih ↦ .neg ih) (fun _ _ ih₁ ih₂ ↦ .land ih₁ ih₂)
            (fun _ _ ih₁ ih₂ ↦ .lor ih₁ ih₂)) := by
      intro r₁ r₂ hr
      induction hr with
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
    exact hsubst hpq
  induction h with
  | or _ x y => exact .or x.toSCL y.toSCL
  | abs _ x y => exact .abs x.toSCL y.toSCL
  | assoc _ x y z => exact eqMSCL_f7 x.toSCL y.toSCL z.toSCL
  | tx _ x =>
    exact hcheck (p := .liff .tr (.var 0)) (q := .var 0) (mbfMixed_eq_of_mfEval rfl) x.toSCL .tr .tr
  | xf _ x =>
    exact hcheck (p := .liff (.var 0) .fa) (q := .neg (.var 0))
      (mbfMixed_eq_of_mfEval rfl) x.toSCL .tr .tr
  | andIff _ x y z =>
    exact hcheck
      (p := .liff (.land (.var 0) (.var 1)) (.var 2))
      (q := .lor (.land (.var 0) (.liff (.var 1) (.var 2)))
        (.land (.neg (.var 0)) (.neg (.var 2)))) (mbfMixed_eq_of_mfEval rfl)
      x.toSCL y.toSCL z.toSCL
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | liff_congr _ _ ih₁ ih₂ =>
    exact .lor_congr (.land_congr ih₁ ih₂) (.land_congr (.neg_congr ih₁) (.neg_congr ih₂))

/-- Theorem 5.2(2):
$\mathrm{EqMSCL} \cup \{x \Leftrightarrow_\ell y =
(x \land_\ell y) \lor_\ell (\neg x \land_\ell \neg y)\} \vdash
\mathrm{EqMSCL}_{\ell\mathrm{I}}$. -/
theorem eqMSCLIff_of_eqMSCLPlusIff {A : Type u} {V : Type v} {s t : IffTerm A V}
    (h : EqMSCLIffProv s t) : EqMSCLPlusIffProv s t := by
  have hconv : ∀ p : IffTerm A V, EqMSCLPlusIffProv p p.toSCL.toIff := by
    intro p
    induction p with
    | tr | fa | atom _ | var _ => exact .refl _
    | neg _ ih => exact .neg_congr ih
    | land _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
    | lor _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
    | liff p q ih₁ ih₂ =>
      exact .trans (.defIff p q)
        (.lor_congr (.land_congr ih₁ ih₂) (.land_congr (.neg_congr ih₁) (.neg_congr ih₂)))
  have hlift : ∀ {p q : SCLTerm A V}, EqMSCLProv p q →
      EqMSCLPlusIffProv p.toIff q.toIff := by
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
  exact .trans (hconv s) (.trans (hlift (eqMSCL_of_eqMSCLIff_toSCL h)) (.symm (hconv t)))

/-! ### Theorem 5.2(3): Independence of $\mathrm{EqMSCL}_{\ell\mathrm{I}}$ (Table 4) -/

/-- An algebra interpreting $\Sigma_{\mathrm{SCL}}^{\ell\mathrm{I}}$ on a carrier `M`. -/
structure IffModel (M : Type u) where
  /-- Interpretation of $\mathsf{T}$. -/
  tr : M
  /-- Interpretation of $\mathsf{F}$. -/
  fa : M
  /-- Interpretation of $\neg$. -/
  neg : M → M
  /-- Interpretation of $\land_\ell$. -/
  land : M → M → M
  /-- Interpretation of $\lor_\ell$. -/
  lor : M → M → M
  /-- Interpretation of $\Leftrightarrow_\ell$. -/
  liff : M → M → M

/-- Evaluation of an `IffTerm` in an `IffModel`. -/
@[expose] def IffModel.eval {M : Type w} {A : Type u} {V : Type v}
    (m : IffModel M) (envA : A → M) (envV : V → M) : IffTerm A V → M
  | .tr => m.tr
  | .fa => m.fa
  | .atom a => envA a
  | .var x => envV x
  | .neg p => m.neg (m.eval envA envV p)
  | .land p q => m.land (m.eval envA envV p) (m.eval envA envV q)
  | .lor p q => m.lor (m.eval envA envV p) (m.eval envA envV q)
  | .liff p q => m.liff (m.eval envA envV p) (m.eval envA envV q)

/-- Validity of an `IffAxiom` in an `IffModel`. -/
@[expose] def IffModel.Satisfies {M : Type w} (m : IffModel M) : IffAxiom → Prop
  | .or => ∀ x y : M, m.lor x y = m.neg (m.land (m.neg x) (m.neg y))
  | .abs => ∀ x y : M, m.land x (m.lor x y) = x
  | .assoc => ∀ x y z : M, m.land (m.land x y) z = m.land x (m.land y z)
  | .tx => ∀ x : M, m.liff m.tr x = x
  | .xf => ∀ x : M, m.liff x m.fa = m.neg x
  | .andIff => ∀ x y z : M,
      m.liff (m.land x y) z = m.lor (m.land x (m.liff y z)) (m.land (m.neg x) (m.neg z))

/-- Soundness of `EqMSCLIffProvFrom` with respect to `IffModel`. -/
theorem IffModel.sound {M : Type w} {A : Type u} {V : Type v}
    (m : IffModel M) {ax : IffAxiom → Prop} (hm : ∀ a, ax a → m.Satisfies a)
    (envA : A → M) (envV : V → M) {s t : IffTerm A V}
    (h : EqMSCLIffProvFrom ax s t) : m.eval envA envV s = m.eval envA envV t := by
  induction h with
  | or ha _ _ => exact hm .or ha _ _
  | abs ha _ _ => exact hm .abs ha _ _
  | assoc ha _ _ _ => exact hm .assoc ha _ _ _
  | tx ha _ => exact hm .tx ha _
  | xf ha _ => exact hm .xf ha _
  | andIff ha _ _ _ => exact hm .andIff ha _ _ _
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | neg_congr _ ih => simp [IffModel.eval, ih]
  | land_congr _ _ ih₁ ih₂ => simp [IffModel.eval, ih₁, ih₂]
  | lor_congr _ _ ih₁ ih₂ => simp [IffModel.eval, ih₁, ih₂]
  | liff_congr _ _ ih₁ ih₂ => simp [IffModel.eval, ih₁, ih₂]

private def iffModelOr : IffModel (Fin 2) where
  tr := 1
  fa := 0
  neg _ := 0
  land x y := if x = 1 ∧ y = 1 then 1 else 0
  lor x _ := if x = 1 then 1 else 0
  liff x y := if x = 1 ∧ y = 1 then 1 else 0

private def iffModelAbs : IffModel (Fin 2) where
  tr := 1
  fa := 0
  neg _ := 0
  land _ _ := 0
  lor _ _ := 0
  liff x y := if x = 1 ∧ y = 1 then 1 else 0

private def iffModelTx : IffModel (Fin 2) where
  tr := 0
  fa := 0
  neg _ := 0
  land x _ := x
  lor _ _ := 0
  liff _ _ := 0

private def iffModelXF : IffModel (Fin 2) where
  tr := 0
  fa := 0
  neg x := if x = 0 then 1 else 0
  land x y := if x = 0 ∧ y = 0 then 0 else 1
  lor x y := if x = 0 ∨ y = 0 then 0 else 1
  liff x y := if x = y then 0 else 1

private def iffModelAndIff : IffModel (Fin 2) where
  tr := 0
  fa := 0
  neg _ := 0
  land x _ := x
  lor _ _ := 0
  liff x y := if x = 0 ∧ y = 1 then 1 else 0

private def assocNeg : Fin 8 → Fin 8
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6

private def assocAnd : Fin 8 → Fin 8 → Fin 8
  | 0, y => y
  | 1, _ => 1
  | 2, y => match y with | 0 => 2 | 2 => 2 | 5 => 2 | 7 => 2 | _ => 1
  | 3, y => match y with | 0 => 3 | 1 => 1 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 4 | 6 => 6 | 7 => 6
  | 4, _ => 4
  | 5, y => match y with | 0 => 5 | 2 => 5 | 5 => 5 | 7 => 5 | _ => 4
  | 6, _ => 6
  | 7, y => match y with | 0 => 7 | 1 => 6 | 2 => 7 | 3 => 6 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7

private def assocIff : Fin 8 → Fin 8 → Fin 8
  | 0, y => y
  | 1, y => assocNeg y
  | 2, y => match y with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7
  | 3, y => match y with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6
  | 4, y => match y with | 0 => 4 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 5 | 5 => 4 | 6 => 5 | 7 => 4
  | 5, y => match y with | 0 => 5 | 1 => 4 | 2 => 5 | 3 => 4 | 4 => 4 | 5 => 5 | 6 => 4 | 7 => 5
  | 6, y => match y with | 0 => 6 | 1 => 7 | 2 => 6 | 3 => 7 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6
  | 7, y => match y with | 0 => 7 | 1 => 6 | 2 => 7 | 3 => 6 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7

private def iffModelAssoc : IffModel (Fin 8) where
  tr := 0
  fa := 1
  neg := assocNeg
  land := assocAnd
  lor x y := assocNeg (assocAnd (assocNeg x) (assocNeg y))
  liff := assocIff

private theorem iffModelAssoc_sat (a : IffAxiom) (ha : a ≠ .assoc) :
    iffModelAssoc.Satisfies a := by
  cases a with
  | or => intro x y; rfl
  | abs => intro x y; revert x y; decide
  | assoc => exact (ha rfl).elim
  | tx => intro x; revert x; decide
  | xf => intro x; revert x; decide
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

/-- Theorem 5.2(3): the six axioms of $\mathrm{EqMSCL}_{\ell\mathrm{I}}$ in
Table 4 (`Or`, `Abs`, `Assoc`, `Tx`, `xF`, `AndIff`) are independent. -/
theorem eqMSCLIff_independent :
    (¬EqMSCLIffProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .or)
      (.lor (.var 0) (.var 1)) (.neg (.land (.neg (.var 0)) (.neg (.var 1))))) ∧
    (¬EqMSCLIffProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .abs)
      (.land (.var 0) (.lor (.var 0) (.var 1))) (.var 0)) ∧
    (¬EqMSCLIffProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .assoc)
      (.land (.land (.var 0) (.var 1)) (.var 2)) (.land (.var 0) (.land (.var 1) (.var 2)))) ∧
    (¬EqMSCLIffProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .tx)
      (.liff .tr (.var 0)) (.var 0)) ∧
    (¬EqMSCLIffProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .xf)
      (.liff (.var 0) .fa) (.neg (.var 0))) ∧
    (¬EqMSCLIffProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .andIff)
      (.liff (.land (.var 0) (.var 1)) (.var 2))
      (.lor (.land (.var 0) (.liff (.var 1) (.var 2)))
        (.land (.neg (.var 0)) (.neg (.var 2))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hm : ∀ a : IffAxiom, a ≠ .or → iffModelOr.Satisfies a := by
      intro a ha; cases a with
      | or => exact (ha rfl).elim
      | abs | assoc | tx | xf | andIff => dsimp [IffModel.Satisfies, iffModelOr]; decide
    have he := iffModelOr.sound hm PEmpty.elim (fun _ ↦ 1) h
    revert he; decide
  · intro h
    have hm : ∀ a : IffAxiom, a ≠ .abs → iffModelAbs.Satisfies a := by
      intro a ha; cases a with
      | abs => exact (ha rfl).elim
      | or | assoc | tx | xf | andIff => dsimp [IffModel.Satisfies, iffModelAbs]; decide
    have he := iffModelAbs.sound hm PEmpty.elim (fun i ↦ if i = 0 then 1 else 0) h
    revert he; decide
  · intro h
    have he := iffModelAssoc.sound iffModelAssoc_sat PEmpty.elim
      (fun i ↦ match i with | 0 => 3 | 1 => 7 | 2 => 4) h
    revert he; decide
  · intro h
    have hm : ∀ a : IffAxiom, a ≠ .tx → iffModelTx.Satisfies a := by
      intro a ha; cases a with
      | tx => exact (ha rfl).elim
      | or | abs | assoc | xf | andIff => dsimp [IffModel.Satisfies, iffModelTx]; decide
    have he := iffModelTx.sound hm PEmpty.elim (fun _ ↦ 1) h
    revert he; decide
  · intro h
    have hm : ∀ a : IffAxiom, a ≠ .xf → iffModelXF.Satisfies a := by
      intro a ha; cases a with
      | xf => exact (ha rfl).elim
      | or | abs | assoc | tx | andIff => dsimp [IffModel.Satisfies, iffModelXF]; decide
    have he := iffModelXF.sound hm PEmpty.elim (fun _ ↦ 0) h
    revert he; decide
  · intro h
    have hm : ∀ a : IffAxiom, a ≠ .andIff → iffModelAndIff.Satisfies a := by
      intro a ha; cases a with
      | andIff => exact (ha rfl).elim
      | or | abs | assoc | tx | xf => dsimp [IffModel.Satisfies, iffModelAndIff]; decide
    have he := iffModelAndIff.sound hm PEmpty.elim
      (fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 1) h
    revert he; decide

/-! ### Completeness and Consequences of $\mathrm{EqMSCL}_{\ell\mathrm{I}}$ (Section 5) -/

private theorem eqMSCLIff_toSCL_toIff {A : Type u} {V : Type v} (p : IffTerm A V) :
    EqMSCLIffProv p p.toSCL.toIff := by
  induction p with
  | tr | fa | atom _ | var _ => exact .refl _
  | neg _ ih => exact .neg_congr ih
  | land _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | liff p q ih₁ ih₂ =>
    exact .trans (eqMSCLIff_iffDef p q)
      (.lor_congr (.land_congr ih₁ ih₂) (.land_congr (.neg_congr ih₁) (.neg_congr ih₂)))

/-- Correspondence between $\mathrm{EqMSCL}_{\ell\mathrm{I}}$ and $\mathrm{EqMSCL}$ via the
$\ell\mathrm{IFF}$-elimination translation `IffTerm.toSCL`. -/
theorem eqMSCLIffProv_iff_eqMSCL_toSCL {A : Type u} {V : Type v} (s t : IffTerm A V) :
    EqMSCLIffProv s t ↔ EqMSCLProv s.toSCL t.toSCL :=
  ⟨eqMSCL_of_eqMSCLIff_toSCL, fun h ↦
    .trans (eqMSCLIff_toSCL_toIff s)
      (.trans (eqMSCL_of_eqMSCLIff h) (.symm (eqMSCLIff_toSCL_toIff t)))⟩

private theorem cpMemMixedIff_iffTerm_toSCL {A : Type u} {V : Type v} (p : IffTerm A V) :
    CPMemMixedIffProv p.toMixedIff p.toSCL.toMixed.toMixedIff := by
  induction p with
  | tr | fa | atom _ | var _ => exact .refl _
  | neg _ ih => exact .neg_congr ih
  | land _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | liff p q ih₁ ih₂ =>
    exact .trans (cpMemMixedIff_iff_eq_scl p.toMixedIff q.toMixedIff)
      (.lor_congr (.land_congr ih₁ ih₂) (.land_congr (.neg_congr ih₁) (.neg_congr ih₂)))

/-- Completeness of $\mathrm{EqMSCL}_{\ell\mathrm{I}}$ with respect to
$\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell, \Leftrightarrow_\ell)$. -/
theorem eqMSCLIffProv_iff_cpMemMixedIff {A : Type u} {V : Type v} (s t : IffTerm A V) :
    EqMSCLIffProv s t ↔ CPMemMixedIffProv s.toMixedIff t.toMixedIff := by
  rw [eqMSCLIffProv_iff_eqMSCL_toSCL, eqMSCLProv_iff_msclProv, msclProv_iff]
  constructor
  · intro h
    exact .trans (cpMemMixedIff_iffTerm_toSCL s)
      (.trans h.toMixedIff (.symm (cpMemMixedIff_iffTerm_toSCL t)))
  · intro h
    have h1 : CPMemMixedIffProv s.toSCL.toMixed.toMixedIff t.toSCL.toMixed.toMixedIff :=
      .trans (.symm (cpMemMixedIff_iffTerm_toSCL s)) (.trans h (cpMemMixedIff_iffTerm_toSCL t))
    simpa [MixedTerm.toMixed_toMixedIff] using (cpMemMixedIffProv_iff_toMixed _ _).mp h1

private def evalIff3 {A : Type u} {V : Type v} (x y z : IffTerm A V) :
    IffTerm PEmpty.{1} (Fin 3) → IffTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom e => PEmpty.elim e
  | .var 0 => x
  | .var 1 => y
  | .var 2 => z
  | .neg p => .neg (evalIff3 x y z p)
  | .land p q => .land (evalIff3 x y z p) (evalIff3 x y z q)
  | .lor p q => .lor (evalIff3 x y z p) (evalIff3 x y z q)
  | .liff p q => .liff (evalIff3 x y z p) (evalIff3 x y z q)

private theorem eqMSCLIff_evalIff3 {A : Type u} {V : Type v} (x y z : IffTerm A V)
    {p q : IffTerm PEmpty.{1} (Fin 3)} (h : EqMSCLIffProv p q) :
    EqMSCLIffProv (evalIff3 x y z p) (evalIff3 x y z q) := by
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

private theorem eqMSCLIff_by_mbf3 {A : Type u} {V : Type v} (x y z : IffTerm A V)
    {p q : IffTerm PEmpty.{1} (Fin 3)}
    (h : mbfMixed p.toSCL.toMixed.asClosed = mbfMixed q.toSCL.toMixed.asClosed) :
    EqMSCLIffProv (evalIff3 x y z p) (evalIff3 x y z q) :=
  eqMSCLIff_evalIff3 x y z <|
    (eqMSCLIffProv_iff_eqMSCL_toSCL p q).mpr <|
      (eqMSCLProv_iff_msclProv _ _).mpr <|
        msclProv_iff.mpr ((cpMemMixedProv_iff_mbfMixed_asClosed _ _).mpr h)

/-- Section 5 consequence 1: $\mathrm{EqMSCL}_{\ell\mathrm{I}} \vdash
\mathsf{T} \Leftrightarrow_\ell x = x \Leftrightarrow_\ell \mathsf{T}$. -/
theorem eqMSCLIff_tr_comm {A : Type u} {V : Type v} (x : IffTerm A V) :
    EqMSCLIffProv (.liff .tr x) (.liff x .tr) :=
  eqMSCLIff_by_mbf3 x .tr .tr (p := .liff .tr (.var 0)) (q := .liff (.var 0) .tr)
    (mbfMixed_eq_of_mfEval rfl)

/-- Section 5 consequence 2: $\mathrm{EqMSCL}_{\ell\mathrm{I}} \vdash
\mathsf{F} \Leftrightarrow_\ell x = x \Leftrightarrow_\ell \mathsf{F}$. -/
theorem eqMSCLIff_fa_comm {A : Type u} {V : Type v} (x : IffTerm A V) :
    EqMSCLIffProv (.liff .fa x) (.liff x .fa) :=
  eqMSCLIff_by_mbf3 x .tr .tr (p := .liff .fa (.var 0)) (q := .liff (.var 0) .fa)
    (mbfMixed_eq_of_mfEval rfl)

/-- Section 5 consequence 3: $\mathrm{EqMSCL}_{\ell\mathrm{I}} \vdash
\neg(x \Leftrightarrow_\ell y) = x \Leftrightarrow_\ell \neg y$. -/
theorem eqMSCLIff_neg_liff {A : Type u} {V : Type v} (x y : IffTerm A V) :
    EqMSCLIffProv (.neg (.liff x y)) (.liff x (.neg y)) :=
  eqMSCLIff_by_mbf3 x y .tr (p := .neg (.liff (.var 0) (.var 1)))
    (q := .liff (.var 0) (.neg (.var 1))) (mbfMixed_eq_of_mfEval rfl)

/-- Section 5 consequence 4: $\mathrm{EqMSCL}_{\ell\mathrm{I}} \vdash
\neg x \Leftrightarrow_\ell \neg y = x \Leftrightarrow_\ell y$. -/
theorem eqMSCLIff_liff_neg_neg {A : Type u} {V : Type v} (x y : IffTerm A V) :
    EqMSCLIffProv (.liff (.neg x) (.neg y)) (.liff x y) :=
  eqMSCLIff_by_mbf3 x y .tr (p := .liff (.neg (.var 0)) (.neg (.var 1)))
    (q := .liff (.var 0) (.var 1)) (mbfMixed_eq_of_mfEval rfl)

/-- Section 5 consequence 5: $\mathrm{EqMSCL}_{\ell\mathrm{I}} \vdash
(x \lor_\ell \mathsf{T}) \Leftrightarrow_\ell y = (x \lor_\ell \mathsf{T}) \land_\ell y$. -/
theorem eqMSCLIff_lor_tr_liff {A : Type u} {V : Type v} (x y : IffTerm A V) :
    EqMSCLIffProv (.liff (.lor x .tr) y) (.land (.lor x .tr) y) :=
  eqMSCLIff_by_mbf3 x y .tr (p := .liff (.lor (.var 0) .tr) (.var 1))
    (q := .land (.lor (.var 0) .tr) (.var 1)) (mbfMixed_eq_of_mfEval rfl)

/-- Section 5 consequence 6 (associativity of $\Leftrightarrow_\ell$):
$\mathrm{EqMSCL}_{\ell\mathrm{I}} \vdash
(x \Leftrightarrow_\ell y) \Leftrightarrow_\ell z =
x \Leftrightarrow_\ell (y \Leftrightarrow_\ell z)$. -/
theorem eqMSCLIff_liff_assoc {A : Type u} {V : Type v} (x y z : IffTerm A V) :
    EqMSCLIffProv (.liff (.liff x y) z) (.liff x (.liff y z)) :=
  eqMSCLIff_by_mbf3 x y z (p := .liff (.liff (.var 0) (.var 1)) (.var 2))
    (q := .liff (.var 0) (.liff (.var 1) (.var 2))) (mbfMixed_eq_of_mfEval rfl)

/-- Section 5 consequence 7 (dual of axiom `(AX4)` from Cornets de Groot):
$\mathrm{EqMSCL}_{\ell\mathrm{I}} \vdash
(x \Leftrightarrow_\ell y) \land_\ell (z \land_\ell \mathsf{F}) =
(x \lor_\ell (\neg y \land_\ell (z \land_\ell \mathsf{F}))) \land_\ell
(y \land_\ell (z \land_\ell \mathsf{F}))$. -/
theorem eqMSCLIff_ax4_dual {A : Type u} {V : Type v} (x y z : IffTerm A V) :
    EqMSCLIffProv (.land (.liff x y) (.land z .fa))
      (.land (.lor x (.land (.neg y) (.land z .fa))) (.land y (.land z .fa))) :=
  eqMSCLIff_by_mbf3 x y z
    (p := .land (.liff (.var 0) (.var 1)) (.land (.var 2) .fa))
    (q := .land (.lor (.var 0) (.land (.neg (.var 1)) (.land (.var 2) .fa)))
      (.land (.var 1) (.land (.var 2) .fa))) (mbfMixed_eq_of_mfEval rfl)

/-- Section 5 remark (following `(AX4)` dual): the dual of `(AX4)` already holds in
$\mathrm{CP}(\neg, \land_\ell, \lor_\ell, \Leftrightarrow_\ell)$ without `(CPmem)`. -/
theorem cpMixedIff_ax4_dual {A : Type u} {V : Type v} (x y z : MixedIffTerm A V) :
    CPMixedIffProv (.land (.liff x y) (.land z .fa))
      (.land (.lor x (.land (.neg y) (.land z .fa))) (.land y (.land z .fa))) := by
  have hcl : CPMixedProv (A := Fin 3) (V := PEmpty.{1})
      (.land (.cond (.atom 1) (.atom 0) (.cond .fa (.atom 1) .tr)) (.land (.atom 2) .fa))
      (.land (.lor (.atom 0) (.land (.neg (.atom 1)) (.land (.atom 2) .fa)))
        (.land (.atom 1) (.land (.atom 2) .fa))) := by
    rw [cpMixedProv_iff_freeValCong, mixedFreeValCong_iff]
    rfl
  let lift : ClosedMixedTerm (Fin 3) → MixedIffTerm A V :=
    fun p ↦ p.rec .tr .fa (fun i ↦ match i with | 0 => x | 1 => y | 2 => z) PEmpty.elim
      (fun _ _ _ ih₁ ih₂ ih₃ ↦ .cond ih₁ ih₂ ih₃)
      (fun _ ih ↦ .neg ih)
      (fun _ _ ih₁ ih₂ ↦ .land ih₁ ih₂)
      (fun _ _ ih₁ ih₂ ↦ .lor ih₁ ih₂)
  have hl : ∀ {p q : ClosedMixedTerm (Fin 3)}, CPMixedProv p q →
      CPMixedIffProv (lift p) (lift q) := by
    intro p q hpq
    induction hpq with
    | cp1 => exact .cp1 _ _
    | cp2 => exact .cp2 _ _
    | cp3 => exact .cp3 _
    | cp4 => exact .cp4 _ _ _ _ _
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
  exact .trans (.land_congr (.iffDef x y) (.refl _)) (hl hcl)

/-! ### Duality for $\ell\mathrm{IFF}$ and $\ell\mathrm{XOR}$ (Theorem 5.3) -/

/-- Open terms over $\Sigma_{\mathrm{SCL}}^{\ell\mathrm{I}\ell\mathrm{X}}(A) =
\Sigma_{\mathrm{SCL}}^{\ell\mathrm{I}}(A) \cup \{\oplus_\ell\}$ (Section 5). -/
inductive IffXorTerm (A : Type u) (V : Type v) : Type max u v
  | tr : IffXorTerm A V
  | fa : IffXorTerm A V
  | atom : A → IffXorTerm A V
  | var : V → IffXorTerm A V
  | neg : IffXorTerm A V → IffXorTerm A V
  | land : IffXorTerm A V → IffXorTerm A V → IffXorTerm A V
  | lor : IffXorTerm A V → IffXorTerm A V → IffXorTerm A V
  | liff : IffXorTerm A V → IffXorTerm A V → IffXorTerm A V
  | lxor : IffXorTerm A V → IffXorTerm A V → IffXorTerm A V
  deriving DecidableEq

/-- Duality involution $P^{\mathit{dl}}$ on `IffXorTerm`, exchanging
$\mathsf{T} \leftrightarrow \mathsf{F}$, $\land_\ell \leftrightarrow \lor_\ell$, and
$\Leftrightarrow_\ell \leftrightarrow \oplus_\ell$. -/
@[expose] def IffXorTerm.dual {A : Type u} {V : Type v} : IffXorTerm A V → IffXorTerm A V
  | .tr => .fa
  | .fa => .tr
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.dual
  | .land p q => .lor p.dual q.dual
  | .lor p q => .land p.dual q.dual
  | .liff p q => .lxor p.dual q.dual
  | .lxor p q => .liff p.dual q.dual

/-- Duality on `IffXorTerm` is an involution. -/
@[simp] theorem IffXorTerm.dual_dual {A : Type u} {V : Type v} (p : IffXorTerm A V) :
    p.dual.dual = p := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | neg _ ih => simp [IffXorTerm.dual, ih]
  | land _ _ ih₁ ih₂ => simp [IffXorTerm.dual, ih₁, ih₂]
  | lor _ _ ih₁ ih₂ => simp [IffXorTerm.dual, ih₁, ih₂]
  | liff _ _ ih₁ ih₂ => simp [IffXorTerm.dual, ih₁, ih₂]
  | lxor _ _ ih₁ ih₂ => simp [IffXorTerm.dual, ih₁, ih₂]

/-- Embedding `IffTerm` into `IffXorTerm`. -/
@[expose] def IffTerm.toIffXor {A : Type u} {V : Type v} : IffTerm A V → IffXorTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.toIffXor
  | .land p q => .land p.toIffXor q.toIffXor
  | .lor p q => .lor p.toIffXor q.toIffXor
  | .liff p q => .liff p.toIffXor q.toIffXor

/-- Elimination of $\oplus_\ell$ via $x \oplus_\ell y \mapsto x \Leftrightarrow_\ell \neg y$. -/
@[expose] def IffXorTerm.toIff {A : Type u} {V : Type v} : IffXorTerm A V → IffTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.toIff
  | .land p q => .land p.toIff q.toIff
  | .lor p q => .lor p.toIff q.toIff
  | .liff p q => .liff p.toIff q.toIff
  | .lxor p q => .liff p.toIff (.neg q.toIff)

/-- `toIff` is a left inverse to `IffTerm.toIffXor`. -/
@[simp] theorem IffTerm.toIff_toIffXor {A : Type u} {V : Type v} (p : IffTerm A V) :
    p.toIffXor.toIff = p := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | neg _ ih => simp [IffTerm.toIffXor, IffXorTerm.toIff, ih]
  | land _ _ ih₁ ih₂ => simp [IffTerm.toIffXor, IffXorTerm.toIff, ih₁, ih₂]
  | lor _ _ ih₁ ih₂ => simp [IffTerm.toIffXor, IffXorTerm.toIff, ih₁, ih₂]
  | liff _ _ ih₁ ih₂ => simp [IffTerm.toIffXor, IffXorTerm.toIff, ih₁, ih₂]

/-- Equational derivability in $\mathrm{EqMSCL}_{\ell\mathrm{I}\ell\mathrm{X}}$:
$\mathrm{EqMSCL}_{\ell\mathrm{I}}$ (Table 4) plus $x \oplus_\ell y =
x \Leftrightarrow_\ell \neg y$ (Section 5). -/
inductive EqMSCLIffXorProv {A : Type u} {V : Type v} : IffXorTerm A V → IffXorTerm A V → Prop
  | or (x y : IffXorTerm A V) :
      EqMSCLIffXorProv (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | abs (x y : IffXorTerm A V) : EqMSCLIffXorProv (.land x (.lor x y)) x
  | assoc (x y z : IffXorTerm A V) :
      EqMSCLIffXorProv (.land (.land x y) z) (.land x (.land y z))
  | tx (x : IffXorTerm A V) : EqMSCLIffXorProv (.liff .tr x) x
  | xf (x : IffXorTerm A V) : EqMSCLIffXorProv (.liff x .fa) (.neg x)
  | andIff (x y z : IffXorTerm A V) :
      EqMSCLIffXorProv (.liff (.land x y) z)
        (.lor (.land x (.liff y z)) (.land (.neg x) (.neg z)))
  | xorDef (x y : IffXorTerm A V) : EqMSCLIffXorProv (.lxor x y) (.liff x (.neg y))
  | refl (x : IffXorTerm A V) : EqMSCLIffXorProv x x
  | symm {x y : IffXorTerm A V} : EqMSCLIffXorProv x y → EqMSCLIffXorProv y x
  | trans {x y z : IffXorTerm A V} :
      EqMSCLIffXorProv x y → EqMSCLIffXorProv y z → EqMSCLIffXorProv x z
  | neg_congr {x₁ x₂ : IffXorTerm A V} :
      EqMSCLIffXorProv x₁ x₂ → EqMSCLIffXorProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : IffXorTerm A V} :
      EqMSCLIffXorProv x₁ x₂ → EqMSCLIffXorProv y₁ y₂ →
      EqMSCLIffXorProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : IffXorTerm A V} :
      EqMSCLIffXorProv x₁ x₂ → EqMSCLIffXorProv y₁ y₂ →
      EqMSCLIffXorProv (.lor x₁ y₁) (.lor x₂ y₂)
  | liff_congr {x₁ x₂ y₁ y₂ : IffXorTerm A V} :
      EqMSCLIffXorProv x₁ x₂ → EqMSCLIffXorProv y₁ y₂ →
      EqMSCLIffXorProv (.liff x₁ y₁) (.liff x₂ y₂)
  | lxor_congr {x₁ x₂ y₁ y₂ : IffXorTerm A V} :
      EqMSCLIffXorProv x₁ x₂ → EqMSCLIffXorProv y₁ y₂ →
      EqMSCLIffXorProv (.lxor x₁ y₁) (.lxor x₂ y₂)

private theorem eqMSCLIffXor_of_eqMSCLIff {A : Type u} {V : Type v} {s t : IffTerm A V}
    (h : EqMSCLIffProv s t) : EqMSCLIffXorProv s.toIffXor t.toIffXor := by
  induction h with
  | or => exact .or _ _
  | abs => exact .abs _ _
  | assoc => exact .assoc _ _ _
  | tx => exact .tx _
  | xf => exact .xf _
  | andIff => exact .andIff _ _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | liff_congr _ _ ih₁ ih₂ => exact .liff_congr ih₁ ih₂

private theorem eqMSCLIffXor_toIff_toIffXor {A : Type u} {V : Type v} (p : IffXorTerm A V) :
    EqMSCLIffXorProv p p.toIff.toIffXor := by
  induction p with
  | tr | fa | atom _ | var _ => exact .refl _
  | neg _ ih => exact .neg_congr ih
  | land _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | liff _ _ ih₁ ih₂ => exact .liff_congr ih₁ ih₂
  | lxor p q ih₁ ih₂ => exact .trans (.xorDef p q) (.liff_congr ih₁ (.neg_congr ih₂))

private theorem eqMSCLIff_of_eqMSCLIffXor {A : Type u} {V : Type v} {s t : IffXorTerm A V}
    (h : EqMSCLIffXorProv s t) : EqMSCLIffProv s.toIff t.toIff := by
  induction h with
  | or => exact .or trivial _ _
  | abs => exact .abs trivial _ _
  | assoc => exact .assoc trivial _ _ _
  | tx => exact .tx trivial _
  | xf => exact .xf trivial _
  | andIff => exact .andIff trivial _ _ _
  | xorDef => exact .refl _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | liff_congr _ _ ih₁ ih₂ => exact .liff_congr ih₁ ih₂
  | lxor_congr _ _ ih₁ ih₂ => exact .liff_congr ih₁ (.neg_congr ih₂)

/-- Conservative extension: $\mathrm{EqMSCL}_{\ell\mathrm{I}\ell\mathrm{X}}$ coincides with
$\mathrm{EqMSCL}_{\ell\mathrm{I}}$ after eliminating $\oplus_\ell$. -/
theorem eqMSCLIffXorProv_iff_toIff {A : Type u} {V : Type v} (s t : IffXorTerm A V) :
    EqMSCLIffXorProv s t ↔ EqMSCLIffProv s.toIff t.toIff :=
  ⟨eqMSCLIff_of_eqMSCLIffXor, fun h ↦
    .trans (eqMSCLIffXor_toIff_toIffXor s)
      (.trans (eqMSCLIffXor_of_eqMSCLIff h) (.symm (eqMSCLIffXor_toIff_toIffXor t)))⟩

/-- Section 5: in $\mathrm{EqMSCL}_{\ell\mathrm{I}\ell\mathrm{X}}$,
$\neg(x \oplus_\ell y) = x \Leftrightarrow_\ell y$. -/
theorem eqMSCLIffXor_neg_lxor {A : Type u} {V : Type v} (x y : IffXorTerm A V) :
    EqMSCLIffXorProv (.neg (.lxor x y)) (.liff x y) := by
  rw [eqMSCLIffXorProv_iff_toIff]
  exact .trans (eqMSCLIff_neg_liff x.toIff (.neg y.toIff))
    (.liff_congr (.refl _) (eqMSCLIff_dns y.toIff))

/-- Section 5: in $\mathrm{EqMSCL}_{\ell\mathrm{I}\ell\mathrm{X}}$,
$x \oplus_\ell y = (x \land_\ell \neg y) \lor_\ell (\neg x \land_\ell y)$. -/
theorem eqMSCLIffXor_lxor_eq {A : Type u} {V : Type v} (x y : IffXorTerm A V) :
    EqMSCLIffXorProv (.lxor x y) (.lor (.land x (.neg y)) (.land (.neg x) y)) := by
  rw [eqMSCLIffXorProv_iff_toIff]
  exact .trans (eqMSCLIff_iffDef x.toIff (.neg y.toIff))
    (.lor_congr (.refl _) (.land_congr (.refl _) (eqMSCLIff_dns y.toIff)))

/-- Theorem 5.3 (Duality, Section 5): for all terms $s, t$ over
$\Sigma_{\mathrm{SCL}}^{\ell\mathrm{I}\ell\mathrm{X}}$,
$\mathrm{EqMSCL}_{\ell\mathrm{I}\ell\mathrm{X}} \vdash s = t \iff
\mathrm{EqMSCL}_{\ell\mathrm{I}\ell\mathrm{X}} \vdash s^{\mathit{dl}} = t^{\mathit{dl}}$. -/
theorem eqMSCLIffXor_duality {A : Type u} {V : Type v} (s t : IffXorTerm A V) :
    EqMSCLIffXorProv s t ↔ EqMSCLIffXorProv s.dual t.dual := by
  have hd : ∀ {p q : IffXorTerm A V}, EqMSCLIffXorProv p q →
      EqMSCLIffXorProv p.dual q.dual := by
    intro p q hpq
    induction hpq with
    | or x y =>
      rw [eqMSCLIffXorProv_iff_toIff]
      exact eqMSCLIff_by_mbf3 x.dual.toIff y.dual.toIff .tr
        (p := .land (.var 0) (.var 1))
        (q := .neg (.lor (.neg (.var 0)) (.neg (.var 1)))) (mbfMixed_eq_of_mfEval rfl)
    | abs x y =>
      rw [eqMSCLIffXorProv_iff_toIff]
      exact eqMSCLIff_by_mbf3 x.dual.toIff y.dual.toIff .tr
        (p := .lor (.var 0) (.land (.var 0) (.var 1))) (q := .var 0) (mbfMixed_eq_of_mfEval rfl)
    | assoc x y z =>
      rw [eqMSCLIffXorProv_iff_toIff]
      exact eqMSCLIff_by_mbf3 x.dual.toIff y.dual.toIff z.dual.toIff
        (p := .lor (.lor (.var 0) (.var 1)) (.var 2))
        (q := .lor (.var 0) (.lor (.var 1) (.var 2))) (mbfMixed_eq_of_mfEval rfl)
    | tx x =>
      rw [eqMSCLIffXorProv_iff_toIff]
      exact eqMSCLIff_by_mbf3 x.dual.toIff .tr .tr
        (p := .liff .fa (.neg (.var 0))) (q := .var 0) (mbfMixed_eq_of_mfEval rfl)
    | xf x =>
      rw [eqMSCLIffXorProv_iff_toIff]
      exact eqMSCLIff_by_mbf3 x.dual.toIff .tr .tr
        (p := .liff (.var 0) (.neg .tr)) (q := .neg (.var 0)) (mbfMixed_eq_of_mfEval rfl)
    | andIff x y z =>
      rw [eqMSCLIffXorProv_iff_toIff]
      exact eqMSCLIff_by_mbf3 x.dual.toIff y.dual.toIff z.dual.toIff
        (p := .liff (.lor (.var 0) (.var 1)) (.neg (.var 2)))
        (q := .land (.lor (.var 0) (.liff (.var 1) (.neg (.var 2))))
          (.lor (.neg (.var 0)) (.neg (.var 2)))) (mbfMixed_eq_of_mfEval rfl)
    | xorDef x y =>
      rw [eqMSCLIffXorProv_iff_toIff]
      exact .symm (eqMSCLIff_by_mbf3 x.dual.toIff y.dual.toIff .tr
        (p := .liff (.var 0) (.neg (.neg (.var 1)))) (q := .liff (.var 0) (.var 1))
        (mbfMixed_eq_of_mfEval rfl))
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | neg_congr _ ih => exact .neg_congr ih
    | land_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
    | lor_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
    | liff_congr _ _ ih₁ ih₂ => exact .lxor_congr ih₁ ih₂
    | lxor_congr _ _ ih₁ ih₂ => exact .liff_congr ih₁ ih₂
  exact ⟨hd, fun h ↦ by simpa [IffXorTerm.dual_dual] using hd h⟩

/-! ### Dual $\ell\mathrm{XOR}$ Axiomatization (Section 5, End) -/

/-- Open terms over the $\ell\mathrm{XOR}$ signature $\Sigma_{\mathrm{SCL}}(A) \cup
\{\oplus_\ell\}$. -/
inductive XorTerm (A : Type u) (V : Type v) : Type max u v
  | tr : XorTerm A V
  | fa : XorTerm A V
  | atom : A → XorTerm A V
  | var : V → XorTerm A V
  | neg : XorTerm A V → XorTerm A V
  | land : XorTerm A V → XorTerm A V → XorTerm A V
  | lor : XorTerm A V → XorTerm A V → XorTerm A V
  | lxor : XorTerm A V → XorTerm A V → XorTerm A V
  deriving DecidableEq

/-- Dual translation from `XorTerm` to `IffTerm`. -/
@[expose] def XorTerm.dualToIff {A : Type u} {V : Type v} : XorTerm A V → IffTerm A V
  | .tr => .fa
  | .fa => .tr
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.dualToIff
  | .land p q => .lor p.dualToIff q.dualToIff
  | .lor p q => .land p.dualToIff q.dualToIff
  | .lxor p q => .liff p.dualToIff q.dualToIff

/-- Dual translation from `IffTerm` to `XorTerm`. -/
@[expose] def IffTerm.dualToXor {A : Type u} {V : Type v} : IffTerm A V → XorTerm A V
  | .tr => .fa
  | .fa => .tr
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.dualToXor
  | .land p q => .lor p.dualToXor q.dualToXor
  | .lor p q => .land p.dualToXor q.dualToXor
  | .liff p q => .lxor p.dualToXor q.dualToXor

/-- Embedding `XorTerm` into `IffXorTerm`. -/
@[expose] def XorTerm.toIffXor {A : Type u} {V : Type v} : XorTerm A V → IffXorTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.toIffXor
  | .land p q => .land p.toIffXor q.toIffXor
  | .lor p q => .lor p.toIffXor q.toIffXor
  | .lxor p q => .lxor p.toIffXor q.toIffXor

@[simp] private theorem XorTerm.dualToIff_dualToXor {A : Type u} {V : Type v} (p : IffTerm A V) :
    p.dualToXor.dualToIff = p := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | neg _ ih => simp [IffTerm.dualToXor, XorTerm.dualToIff, ih]
  | land _ _ ih₁ ih₂ => simp [IffTerm.dualToXor, XorTerm.dualToIff, ih₁, ih₂]
  | lor _ _ ih₁ ih₂ => simp [IffTerm.dualToXor, XorTerm.dualToIff, ih₁, ih₂]
  | liff _ _ ih₁ ih₂ => simp [IffTerm.dualToXor, XorTerm.dualToIff, ih₁, ih₂]

@[simp] private theorem IffTerm.dualToXor_dualToIff {A : Type u} {V : Type v} (p : XorTerm A V) :
    p.dualToIff.dualToXor = p := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | neg _ ih => simp [XorTerm.dualToIff, IffTerm.dualToXor, ih]
  | land _ _ ih₁ ih₂ => simp [XorTerm.dualToIff, IffTerm.dualToXor, ih₁, ih₂]
  | lor _ _ ih₁ ih₂ => simp [XorTerm.dualToIff, IffTerm.dualToXor, ih₁, ih₂]
  | lxor _ _ ih₁ ih₂ => simp [XorTerm.dualToIff, IffTerm.dualToXor, ih₁, ih₂]

private theorem XorTerm.toIffXor_dual {A : Type u} {V : Type v} (p : XorTerm A V) :
    p.toIffXor.dual = p.dualToIff.toIffXor := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | neg _ ih => simp [XorTerm.toIffXor, IffXorTerm.dual, XorTerm.dualToIff, IffTerm.toIffXor, ih]
  | land _ _ ih₁ ih₂ =>
    simp [XorTerm.toIffXor, IffXorTerm.dual, XorTerm.dualToIff, IffTerm.toIffXor, ih₁, ih₂]
  | lor _ _ ih₁ ih₂ =>
    simp [XorTerm.toIffXor, IffXorTerm.dual, XorTerm.dualToIff, IffTerm.toIffXor, ih₁, ih₂]
  | lxor _ _ ih₁ ih₂ =>
    simp [XorTerm.toIffXor, IffXorTerm.dual, XorTerm.dualToIff, IffTerm.toIffXor, ih₁, ih₂]

/-- Equational derivability from a subset `ax` of the dual $\ell\mathrm{XOR}$ axioms
(duals of Table 4: `(Or)^dl`, `(Abs)^dl`, `(Assoc)^dl`, `(Tx)^dl`, `(xF)^dl`,
`(AndIff)^dl`). -/
inductive EqMSCLXorProvFrom {A : Type u} {V : Type v} (ax : IffAxiom → Prop) :
    XorTerm A V → XorTerm A V → Prop
  | orDual (h : ax .or) (x y : XorTerm A V) :
      EqMSCLXorProvFrom ax (.land x y) (.neg (.lor (.neg x) (.neg y)))
  | absDual (h : ax .abs) (x y : XorTerm A V) :
      EqMSCLXorProvFrom ax (.lor x (.land x y)) x
  | assocDual (h : ax .assoc) (x y z : XorTerm A V) :
      EqMSCLXorProvFrom ax (.lor (.lor x y) z) (.lor x (.lor y z))
  | fx (h : ax .tx) (x : XorTerm A V) : EqMSCLXorProvFrom ax (.lxor .fa x) x
  | xT (h : ax .xf) (x : XorTerm A V) : EqMSCLXorProvFrom ax (.lxor x .tr) (.neg x)
  | orXor (h : ax .andIff) (x y z : XorTerm A V) :
      EqMSCLXorProvFrom ax (.lxor (.lor x y) z)
        (.land (.lor x (.lxor y z)) (.lor (.neg x) (.neg z)))
  | refl (x : XorTerm A V) : EqMSCLXorProvFrom ax x x
  | symm {x y : XorTerm A V} :
      EqMSCLXorProvFrom ax x y → EqMSCLXorProvFrom ax y x
  | trans {x y z : XorTerm A V} :
      EqMSCLXorProvFrom ax x y → EqMSCLXorProvFrom ax y z → EqMSCLXorProvFrom ax x z
  | neg_congr {x₁ x₂ : XorTerm A V} :
      EqMSCLXorProvFrom ax x₁ x₂ → EqMSCLXorProvFrom ax (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : XorTerm A V} :
      EqMSCLXorProvFrom ax x₁ x₂ → EqMSCLXorProvFrom ax y₁ y₂ →
      EqMSCLXorProvFrom ax (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : XorTerm A V} :
      EqMSCLXorProvFrom ax x₁ x₂ → EqMSCLXorProvFrom ax y₁ y₂ →
      EqMSCLXorProvFrom ax (.lor x₁ y₁) (.lor x₂ y₂)
  | lxor_congr {x₁ x₂ y₁ y₂ : XorTerm A V} :
      EqMSCLXorProvFrom ax x₁ x₂ → EqMSCLXorProvFrom ax y₁ y₂ →
      EqMSCLXorProvFrom ax (.lxor x₁ y₁) (.lxor x₂ y₂)

/-- Equational derivability in the dual $\ell\mathrm{XOR}$ axiom system (Section 5). -/
abbrev EqMSCLXorProv {A : Type u} {V : Type v} (s t : XorTerm A V) : Prop :=
  EqMSCLXorProvFrom (fun _ ↦ True) s t

/-- Syntactic isomorphism between `EqMSCLXorProvFrom ax` and `EqMSCLIffProvFrom ax` via duality. -/
theorem eqMSCLXorProvFrom_iff_eqMSCLIffProvFrom {A : Type u} {V : Type v}
    (ax : IffAxiom → Prop) (s t : XorTerm A V) :
    EqMSCLXorProvFrom ax s t ↔ EqMSCLIffProvFrom ax s.dualToIff t.dualToIff := by
  constructor
  · intro h
    induction h with
    | orDual h => exact .or h _ _
    | absDual h => exact .abs h _ _
    | assocDual h => exact .assoc h _ _ _
    | fx h => exact .tx h _
    | xT h => exact .xf h _
    | orXor h => exact .andIff h _ _ _
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | neg_congr _ ih => exact .neg_congr ih
    | land_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
    | lor_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
    | lxor_congr _ _ ih₁ ih₂ => exact .liff_congr ih₁ ih₂
  · intro h
    have hb : ∀ {p q : IffTerm A V}, EqMSCLIffProvFrom ax p q →
        EqMSCLXorProvFrom ax p.dualToXor q.dualToXor := by
      intro p q hpq
      induction hpq with
      | or h => exact .orDual h _ _
      | abs h => exact .absDual h _ _
      | assoc h => exact .assocDual h _ _ _
      | tx h => exact .fx h _
      | xf h => exact .xT h _
      | andIff h => exact .orXor h _ _ _
      | refl => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
      | neg_congr _ ih => exact .neg_congr ih
      | land_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
      | lor_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
      | liff_congr _ _ ih₁ ih₂ => exact .lxor_congr ih₁ ih₂
    simpa [IffTerm.dualToXor_dualToIff] using hb h

/-- Section 5 (end): the dual $\ell\mathrm{XOR}$ axiomatization has the same equational theory
as $\mathrm{EqMSCL}_{\ell\mathrm{I}\ell\mathrm{X}}$ on $\Sigma_{\mathrm{SCL}} \cup
\{\oplus_\ell\}$. -/
theorem eqMSCLXor_equiv_iffXor {A : Type u} {V : Type v} (s t : XorTerm A V) :
    EqMSCLXorProv s t ↔ EqMSCLIffXorProv s.toIffXor t.toIffXor := by
  change EqMSCLXorProvFrom (fun _ ↦ True) s t ↔ _
  rw [eqMSCLXorProvFrom_iff_eqMSCLIffProvFrom, eqMSCLIffXor_duality, XorTerm.toIffXor_dual,
    XorTerm.toIffXor_dual, eqMSCLIffXorProv_iff_toIff, IffTerm.toIff_toIffXor,
    IffTerm.toIff_toIffXor]

/-- Section 5 (end): the six dual $\ell\mathrm{XOR}$ axioms are independent. -/
theorem eqMSCLXor_independent :
    (¬EqMSCLXorProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .or)
      (.land (.var 0) (.var 1)) (.neg (.lor (.neg (.var 0)) (.neg (.var 1))))) ∧
    (¬EqMSCLXorProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .abs)
      (.lor (.var 0) (.land (.var 0) (.var 1))) (.var 0)) ∧
    (¬EqMSCLXorProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .assoc)
      (.lor (.lor (.var 0) (.var 1)) (.var 2)) (.lor (.var 0) (.lor (.var 1) (.var 2)))) ∧
    (¬EqMSCLXorProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .tx)
      (.lxor .fa (.var 0)) (.var 0)) ∧
    (¬EqMSCLXorProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .xf)
      (.lxor (.var 0) .tr) (.neg (.var 0))) ∧
    (¬EqMSCLXorProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .andIff)
      (.lxor (.lor (.var 0) (.var 1)) (.var 2))
      (.land (.lor (.var 0) (.lxor (.var 1) (.var 2)))
        (.lor (.neg (.var 0)) (.neg (.var 2))))) := by
  rcases eqMSCLIff_independent with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨fun h ↦ h1 ((eqMSCLXorProvFrom_iff_eqMSCLIffProvFrom _ _ _).mp h),
    fun h ↦ h2 ((eqMSCLXorProvFrom_iff_eqMSCLIffProvFrom _ _ _).mp h),
    fun h ↦ h3 ((eqMSCLXorProvFrom_iff_eqMSCLIffProvFrom _ _ _).mp h),
    fun h ↦ h4 ((eqMSCLXorProvFrom_iff_eqMSCLIffProvFrom _ _ _).mp h),
    fun h ↦ h5 ((eqMSCLXorProvFrom_iff_eqMSCLIffProvFrom _ _ _).mp h),
    fun h ↦ h6 ((eqMSCLXorProvFrom_iff_eqMSCLIffProvFrom _ _ _).mp h)⟩

end Papers.arxiv_2203_09321
