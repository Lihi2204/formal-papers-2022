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

public import Papers.arxiv_2203_09321.MemBasicForms

/-!
# Memorising Short-Circuit Logic ($\mathrm{MSCL}$) and $\mathrm{EqMSCL}$

This module formalizes Section 4 of Papuc and Ponse,
*Non-commutative propositional logic with short-circuited biconditional and NAND*
(`arXiv:2203.09321`).

## Main definitions

* `Papers.arxiv_2203_09321.SCLTerm`: terms over $\Sigma_{\mathrm{SCL}}(A)$.
* `Papers.arxiv_2203_09321.MSCLProv`: semantic/equational $\mathrm{MSCL}$ derivability,
  defined as the $\Sigma_{\mathrm{SCL}}(A)$-fragment of
  $\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell)$.
* `Papers.arxiv_2203_09321.EqMSCLProv`: equational derivability from the five axioms of
  $\mathrm{EqMSCL}$ (Table 2: `Neg`, `Or`, `Tand`, `Abs`, `Mem`).

## Main results

* `Papers.arxiv_2203_09321.cpMemMixed_defcorres`: definability of Hoare's conditional in
  $\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell)$ (equation `(10)`).
* `Papers.arxiv_2203_09321.msclProv_of_eqMSCLProv`: soundness of $\mathrm{EqMSCL}$ in
  $\mathrm{MSCL}$.
* `Papers.arxiv_2203_09321.eqMSCL_f3`, `Papers.arxiv_2203_09321.eqMSCL_f5`,
  `Papers.arxiv_2203_09321.eqMSCL_f6`, `Papers.arxiv_2203_09321.eqMSCL_f8`,
  `Papers.arxiv_2203_09321.eqMSCL_c1`, `Papers.arxiv_2203_09321.eqMSCL_c2`: direct syntactic
  derivations from $\mathrm{EqMSCL}$ (Table 3).
* `Papers.arxiv_2203_09321.mscl_land_noncomm`: non-commutativity of $\land_\ell$.
-/

public section

namespace Papers.arxiv_2203_09321

universe u v w

/-! ### Signature $\Sigma_{\mathrm{SCL}}(A)$, $\mathrm{MSCL}$, and $\mathrm{EqMSCL}$ -/

/-- Open terms over the short-circuit logic signature
$\Sigma_{\mathrm{SCL}}(A) = \{\land_\ell, \lor_\ell, \neg, \mathsf{T}, \mathsf{F}, a
\mid a \in A\}$ with schematic variables in `V`. -/
inductive SCLTerm (A : Type u) (V : Type v) : Type max u v
  | tr : SCLTerm A V
  | fa : SCLTerm A V
  | atom : A → SCLTerm A V
  | var : V → SCLTerm A V
  | neg : SCLTerm A V → SCLTerm A V
  | land : SCLTerm A V → SCLTerm A V → SCLTerm A V
  | lor : SCLTerm A V → SCLTerm A V → SCLTerm A V
  deriving DecidableEq

/-- Closed terms over $\Sigma_{\mathrm{SCL}}(A)$. -/
abbrev ClosedSCLTerm (A : Type u) : Type u := SCLTerm A PEmpty.{1}

/-- Simultaneous variable substitution on `SCLTerm`. -/
@[expose] def SCLTerm.subst {A : Type u} {V : Type v} {W : Type w}
    (σ : V → SCLTerm A W) : SCLTerm A V → SCLTerm A W
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => σ x
  | .neg p => .neg (p.subst σ)
  | .land p q => .land (p.subst σ) (q.subst σ)
  | .lor p q => .lor (p.subst σ) (q.subst σ)

/-- Duality involution $P^{\mathit{dl}}$ on `SCLTerm`. -/
@[expose] def SCLTerm.dual {A : Type u} {V : Type v} : SCLTerm A V → SCLTerm A V
  | .tr => .fa
  | .fa => .tr
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.dual
  | .land p q => .lor p.dual q.dual
  | .lor p q => .land p.dual q.dual

/-- Duality on `SCLTerm` is an involution. -/
@[simp] theorem SCLTerm.dual_dual {A : Type u} {V : Type v} (p : SCLTerm A V) :
    p.dual.dual = p := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | neg _ ih => simp [SCLTerm.dual, ih]
  | land _ _ ih₁ ih₂ => simp [SCLTerm.dual, ih₁, ih₂]
  | lor _ _ ih₁ ih₂ => simp [SCLTerm.dual, ih₁, ih₂]

/-- Canonical embedding of `SCLTerm` into `MixedTerm`. -/
@[expose] def SCLTerm.toMixed {A : Type u} {V : Type v} : SCLTerm A V → MixedTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.toMixed
  | .land p q => .land p.toMixed q.toMixed
  | .lor p q => .lor p.toMixed q.toMixed

/-- `SCLTerm.toMixed` on $\mathsf{T}$. -/
theorem SCLTerm.toMixed_tr {A : Type u} {V : Type v} :
    (SCLTerm.tr (A := A) (V := V)).toMixed = .tr := rfl

/-- `SCLTerm.toMixed` on $\mathsf{F}$. -/
theorem SCLTerm.toMixed_fa {A : Type u} {V : Type v} :
    (SCLTerm.fa (A := A) (V := V)).toMixed = .fa := rfl

/-- `SCLTerm.toMixed` on an atom. -/
theorem SCLTerm.toMixed_atom {A : Type u} {V : Type v} (a : A) :
    (SCLTerm.atom (V := V) a).toMixed = .atom a := rfl

/-- `SCLTerm.toMixed` on negation. -/
theorem SCLTerm.toMixed_neg {A : Type u} {V : Type v} (p : SCLTerm A V) :
    (SCLTerm.neg p).toMixed = .neg p.toMixed := rfl

/-- `SCLTerm.toMixed` on conjunction. -/
theorem SCLTerm.toMixed_land {A : Type u} {V : Type v} (p q : SCLTerm A V) :
    (SCLTerm.land p q).toMixed = .land p.toMixed q.toMixed := rfl

/-- `SCLTerm.toMixed` on disjunction. -/
theorem SCLTerm.toMixed_lor {A : Type u} {V : Type v} (p q : SCLTerm A V) :
    (SCLTerm.lor p q).toMixed = .lor p.toMixed q.toMixed := rfl

/-- Memorising Short-Circuit Logic $\mathrm{MSCL}$ (Section 4): the $\Sigma_{\mathrm{SCL}}(A)$-
fragment of the equational theory of $\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell)$. -/
def MSCLProv {A : Type u} {V : Type v} (s t : SCLTerm A V) : Prop :=
  CPMemMixedProv s.toMixed t.toMixed

/-- Characterization of `MSCLProv`. -/
theorem msclProv_iff {A : Type u} {V : Type v} {s t : SCLTerm A V} :
    MSCLProv s t ↔ CPMemMixedProv s.toMixed t.toMixed := Iff.rfl

/-- Helper: lift any closed `CPMemProv` over `MixedTerm A V` atoms into `CPMemMixedProv`. -/
private def evalCPAtoms {A : Type u} {V : Type v} :
    CPTerm (MixedTerm A V) PEmpty.{1} → MixedTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom t => t
  | .var e => PEmpty.elim e
  | .cond p q r => .cond (evalCPAtoms p) (evalCPAtoms q) (evalCPAtoms r)

private theorem cpMemMixed_of_cpMem_atoms {A : Type u} {V : Type v}
    {s t : CPTerm (MixedTerm A V) PEmpty.{1}} (h : CPMemProv s t) :
    CPMemMixedProv (evalCPAtoms s) (evalCPAtoms t) := by
  induction h with
  | cp1 => exact .cp1 _ _
  | cp2 => exact .cp2 _ _
  | cp3 => exact .cp3 _
  | cp4 => exact .cp4 _ _ _ _ _
  | cpmem => exact .cpmem _ _ _ _ _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₁ ih₂ ih₃

/-- Equation `(10)`: in
$\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell)$, Hoare's conditional is definable by
$(x \land_\ell y) \lor_\ell (\neg x \land_\ell z) = y \triangleleft x \triangleright z$. -/
theorem cpMemMixed_defcorres {A : Type u} {V : Type v} (x y z : MixedTerm A V) :
    CPMemMixedProv (.lor (.land x y) (.land (.neg x) z)) (.cond y x z) := by
  have h1 : CPMemMixedProv (.lor (.land x y) (.land (.neg x) z))
      (.cond .tr (.cond y x .fa) (.cond z (.cond .fa x .tr) .fa)) :=
    .trans (cpMixed_lor_eq_cond _ _).toCPMem <|
    .cond_congr (.refl .tr) (.andDef x y)
      (.trans (.andDef (.neg x) z) (.cond_congr (.refl z) (.negDef x) (.refl .fa)))
  have h2 : CPMemMixedProv (.cond z (.cond .fa x .tr) .fa) (.cond .fa x z) :=
    .trans (.cp4 z .fa x .tr .fa) (.cond_congr (.cp2 z .fa) (.refl x) (.cp1 z .fa))
  have h3 : CPMemMixedProv (.cond .tr (.cond y x .fa) (.cond .fa x z))
      (.cond (.cond .tr y (.cond .fa x z)) x (.cond .fa x z)) :=
    .trans (.cp4 .tr y x .fa (.cond .fa x z))
      (.cond_congr (.refl _) (.refl x) (.cp2 .tr (.cond .fa x z)))
  have h4 : CPMemMixedProv (.cond (.cond .tr y (.cond .fa x z)) x (.cond .fa x z))
      (.cond y x z) := by
    have hmem : CPMemMixedProv (.cond (.cond .tr y (.cond .fa x z)) x (.cond .fa x z))
        (.cond (.cond .tr y .fa) x (.cond .fa x z)) :=
      cpMemMixed_of_cpMem_atoms (cpMem_mem1 .tr (.atom y) .fa (.atom x) (.atom z)
        (.cond .fa (.atom x) (.atom z)))
    have hcon : CPMemMixedProv (.cond y x (.cond .fa x z)) (.cond y x z) :=
      .trans (.cond_congr (.refl y) (.refl x) (.symm (.cp2 .fa (.cond .fa x z)))) <|
      .trans (.cpmem y x .fa .fa .fa z) (.cond_congr (.refl y) (.refl x) (.cp2 .fa z))
    exact .trans hmem (.trans (.cond_congr (.cp3 y) (.refl x) (.refl _)) hcon)
  exact .trans h1 (.trans (.cond_congr (.refl .tr) (.refl _) h2) (.trans h3 h4))

/-- Equational derivability in $\mathrm{EqMSCL}$ (Table 2: `Neg`, `Or`, `Tand`, `Abs`, `Mem`). -/
inductive EqMSCLProv {A : Type u} {V : Type v} : SCLTerm A V → SCLTerm A V → Prop
  | neg : EqMSCLProv .fa (.neg .tr)
  | or (x y : SCLTerm A V) : EqMSCLProv (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | tand (x : SCLTerm A V) : EqMSCLProv (.land .tr x) x
  | abs (x y : SCLTerm A V) : EqMSCLProv (.land x (.lor x y)) x
  | mem (x y z : SCLTerm A V) :
      EqMSCLProv (.land (.lor x y) z) (.lor (.land (.neg x) (.land y z)) (.land x z))
  | refl (x : SCLTerm A V) : EqMSCLProv x x
  | symm {x y : SCLTerm A V} : EqMSCLProv x y → EqMSCLProv y x
  | trans {x y z : SCLTerm A V} : EqMSCLProv x y → EqMSCLProv y z → EqMSCLProv x z
  | neg_congr {x₁ x₂ : SCLTerm A V} :
      EqMSCLProv x₁ x₂ → EqMSCLProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : SCLTerm A V} :
      EqMSCLProv x₁ x₂ → EqMSCLProv y₁ y₂ → EqMSCLProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : SCLTerm A V} :
      EqMSCLProv x₁ x₂ → EqMSCLProv y₁ y₂ → EqMSCLProv (.lor x₁ y₁) (.lor x₂ y₂)

/-- Substitution admissibility for $\mathrm{EqMSCL}$. -/
theorem EqMSCLProv.subst {A : Type u} {V : Type v} {W : Type w}
    (σ : V → SCLTerm A W) {s t : SCLTerm A V} (h : EqMSCLProv s t) :
    EqMSCLProv (s.subst σ) (t.subst σ) := by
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

private def evalMixed3 {A : Type u} {V : Type v} (x y z : MixedTerm A V) :
    MixedTerm PEmpty.{1} (Fin 3) → MixedTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom e => PEmpty.elim e
  | .var 0 => x
  | .var 1 => y
  | .var 2 => z
  | .cond p q r => .cond (evalMixed3 x y z p) (evalMixed3 x y z q) (evalMixed3 x y z r)
  | .neg p => .neg (evalMixed3 x y z p)
  | .land p q => .land (evalMixed3 x y z p) (evalMixed3 x y z q)
  | .lor p q => .lor (evalMixed3 x y z p) (evalMixed3 x y z q)

private theorem cpMemMixed_evalMixed3 {A : Type u} {V : Type v} (x y z : MixedTerm A V)
    {p q : MixedTerm PEmpty.{1} (Fin 3)} (hpq : CPMemMixedProv p q) :
    CPMemMixedProv (evalMixed3 x y z p) (evalMixed3 x y z q) := by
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

/-- Soundness of $\mathrm{EqMSCL}$ in $\mathrm{MSCL}$ (every axiom of Table 2 is derivable in
$\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell)$). -/
theorem msclProv_of_eqMSCLProv {A : Type u} {V : Type v} {s t : SCLTerm A V}
    (h : EqMSCLProv s t) : MSCLProv s t := by
  rw [msclProv_iff]
  induction h with
  | neg => exact .symm cpMixed_neg_tr.toCPMem
  | or x y => exact .orDef _ _
  | tand x => exact .trans (.andDef .tr x.toMixed) (.cp1 _ _)
  | abs x y =>
    exact .trans (.andDef x.toMixed (.lor x.toMixed y.toMixed)) <|
      .trans (.cond_congr (cpMixed_lor_eq_cond x.toMixed y.toMixed).toCPMem
        (.refl x.toMixed) (.refl .fa)) <|
      .trans (cpMemMixed_of_cpMem_atoms (cpMem_con1 .tr (.atom x.toMixed) (.atom y.toMixed) .fa))
        (.cp3 x.toMixed)
  | mem x y z =>
    have h3 : CPMemMixedProv (A := PEmpty.{1}) (V := Fin 3)
        (.land (.lor (.var 0) (.var 1)) (.var 2))
        (.lor (.land (.neg (.var 0)) (.land (.var 1) (.var 2)))
          (.land (.var 0) (.var 2))) := by
      rw [cpMemMixedProv_iff_mbfMixed_asClosed]
      exact mbfMixed_eq_of_mfEval rfl
    exact cpMemMixed_evalMixed3 x.toMixed y.toMixed z.toMixed h3
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂

/-- Non-commutativity of $\land_\ell$ (Section 4): for every atom $a \in A$,
$\mathit{mbf}(a \land_\ell \mathsf{F}) \neq \mathit{mbf}(\mathsf{F} \land_\ell a)$, so
$\mathrm{MSCL} \nvdash a \land_\ell \mathsf{F} = \mathsf{F} \land_\ell a$. -/
theorem mscl_land_noncomm {A : Type u} {V : Type v} (a : A) :
    ¬MSCLProv (V := V) (.land (.atom a) .fa) (.land .fa (.atom a)) := by
  classical
  intro h
  rw [msclProv_iff, cpMemMixedProv_iff_mbfMixed_asClosed] at h
  have hL : mbfMixed (SCLTerm.land (.atom a) .fa : SCLTerm A V).toMixed.asClosed =
      .cond .fa (Sum.inl a) .fa := by
    rw [mbfMixed_eq_mf_bf_toCP]
    change (BasicForm.cond .fa (Sum.inl a) .fa).mf = _
    rw [BasicForm.mf_cond, BasicForm.leftRed_fa, BasicForm.rightRed_fa, BasicForm.mf_fa]
  have hR : mbfMixed (SCLTerm.land .fa (.atom a) : SCLTerm A V).toMixed.asClosed = .fa := by
    rw [mbfMixed_eq_mf_bf_toCP]
    exact BasicForm.mf_fa
  rw [hL, hR] at h
  cases h

/-! ### Direct Syntactic Derivations in $\mathrm{EqMSCL}$ (Table 3) -/

/-- $\mathrm{EqMSCL} \vdash \mathsf{T} \lor_\ell x = \mathsf{T}$. -/
theorem eqMSCL_tor {A : Type u} {V : Type v} (x : SCLTerm A V) :
    EqMSCLProv (.lor .tr x) .tr :=
  .trans (.symm (.tand (.lor .tr x))) (.abs .tr x)

private theorem eqMSCL_mem_tr {A : Type u} {V : Type v} (x y : SCLTerm A V) :
    EqMSCLProv (.lor (.land .fa (.land x y)) y) y :=
  .trans (.lor_congr (.land_congr .neg (.refl _)) (.symm (.tand y))) <|
  .trans (.symm (.mem .tr x y)) <|
  .trans (.land_congr (eqMSCL_tor x) (.refl y)) (.tand y)

private theorem eqMSCL_neg_fa_land_neg {A : Type u} {V : Type v} (x : SCLTerm A V) :
    EqMSCLProv (.neg (.land .fa (.neg x))) .tr :=
  .trans (.neg_congr (.land_congr .neg (.refl _))) <|
  .trans (.symm (.or .tr x)) (eqMSCL_tor x)

private theorem eqMSCL_neg_fa_land_lor {A : Type u} {V : Type v} (x y : SCLTerm A V) :
    EqMSCLProv (.neg (.land .fa (.lor x y))) .tr :=
  .trans (.neg_congr (.land_congr (.refl .fa) (.or x y))) (eqMSCL_neg_fa_land_neg _)

private theorem eqMSCL_neg_fa_land {A : Type u} {V : Type v} (x : SCLTerm A V) :
    EqMSCLProv (.neg (.land .fa x)) .tr :=
  .trans (.neg_congr (.land_congr (.refl .fa) (.symm (eqMSCL_mem_tr .tr x))))
    (eqMSCL_neg_fa_land_lor _ _)

private theorem eqMSCL_lor_fa_land_lor {A : Type u} {V : Type v} (x y z : SCLTerm A V) :
    EqMSCLProv (.lor x (.land .fa (.lor y z))) (.neg (.land (.neg x) .tr)) :=
  .trans (.or _ _) (.neg_congr (.land_congr (.refl _) (eqMSCL_neg_fa_land_lor y z)))

/-- Axiom `(F6)` in Table 3: $\mathrm{EqMSCL} \vdash \mathsf{F} \land_\ell x = \mathsf{F}$. -/
theorem eqMSCL_f6 {A : Type u} {V : Type v} (x : SCLTerm A V) :
    EqMSCLProv (.land .fa x) .fa := by
  have h1 : ∀ y z : SCLTerm A V, EqMSCLProv (.land .fa (.lor y z)) .fa := by
    intro y z
    have ha := eqMSCL_mem_tr .tr (.land .fa (.lor y z))
    have hb := eqMSCL_lor_fa_land_lor (.land .fa (.land .tr (.land .fa (.lor y z)))) y z
    have hc : EqMSCLProv (.neg (.land (.neg (.land .fa (.land .tr (.land .fa (.lor y z))))) .tr))
        .fa :=
      .trans (.neg_congr (.land_congr (eqMSCL_neg_fa_land _) (.refl .tr))) <|
      .trans (.neg_congr (.tand .tr)) (.symm .neg)
    exact .trans (.symm ha) (.trans hb hc)
  exact .trans (.land_congr (.refl .fa) (.symm (eqMSCL_mem_tr .tr x))) (h1 _ _)

/-- $\mathrm{EqMSCL} \vdash \neg \mathsf{F} = \mathsf{T}$. -/
theorem eqMSCL_neg_fa {A : Type u} {V : Type v} :
    EqMSCLProv (A := A) (V := V) (.neg .fa) .tr :=
  .trans (.neg_congr (.symm (.abs .fa .tr))) (eqMSCL_neg_fa_land_lor .fa .tr)

/-- $\mathrm{EqMSCL} \vdash \mathsf{F} \lor_\ell x = \neg \neg x$. -/
theorem eqMSCL_for {A : Type u} {V : Type v} (x : SCLTerm A V) :
    EqMSCLProv (.lor .fa x) (.neg (.neg x)) :=
  .trans (.or .fa x) (.neg_congr (.trans (.land_congr eqMSCL_neg_fa (.refl _)) (.tand _)))

/-- Axiom `(F3)` (double negation shift) in Table 3:
$\mathrm{EqMSCL} \vdash \neg \neg x = x$. -/
theorem eqMSCL_f3 {A : Type u} {V : Type v} (x : SCLTerm A V) :
    EqMSCLProv (.neg (.neg x)) x :=
  .trans (.symm (eqMSCL_for x)) <|
  .trans (.lor_congr (.symm (eqMSCL_f6 (.land .tr x))) (.refl x)) (eqMSCL_mem_tr .tr x)

private theorem eqMSCL_lor_fa {A : Type u} {V : Type v} (x : SCLTerm A V) :
    EqMSCLProv (.lor x .fa) (.neg (.land (.neg x) .tr)) :=
  .trans (.or x .fa) (.neg_congr (.land_congr (.refl _) eqMSCL_neg_fa))

private theorem eqMSCL_neg_land_tr_neg {A : Type u} {V : Type v} (x : SCLTerm A V) :
    EqMSCLProv (.neg (.land (.neg x) .tr)) x := by
  have h1 : ∀ a b : SCLTerm A V,
      EqMSCLProv (.neg (.land (.neg (.land a b)) .tr)) (.land a b) := by
    intro a b
    have hmF : EqMSCLProv (.land (.lor .fa a) b)
        (.lor (.land (.neg .fa) (.land a b)) (.land .fa b)) :=
      .mem .fa a b
    have hL : EqMSCLProv (.land (.lor .fa a) b) (.land a b) :=
      .land_congr (.trans (eqMSCL_for a) (eqMSCL_f3 a)) (.refl b)
    have hR : EqMSCLProv (.lor (.land (.neg .fa) (.land a b)) (.land .fa b))
        (.neg (.land (.neg (.land a b)) .tr)) :=
      .trans (.lor_congr (.trans (.land_congr eqMSCL_neg_fa (.refl _)) (.tand _)) (eqMSCL_f6 b))
        (eqMSCL_lor_fa _)
    exact .trans (.symm hR) (.trans (.symm hmF) hL)
  exact .trans (.neg_congr (.land_congr (.neg_congr (.symm (.tand x))) (.refl .tr))) <|
    .trans (h1 .tr x) (.tand x)

/-- Axiom `(F5)` in Table 3: $\mathrm{EqMSCL} \vdash x \land_\ell \mathsf{T} = x$. -/
theorem eqMSCL_f5 {A : Type u} {V : Type v} (x : SCLTerm A V) :
    EqMSCLProv (.land x .tr) x := by
  have h1 : ∀ y : SCLTerm A V, EqMSCLProv (.land (.neg y) .tr) (.neg y) := fun y ↦
    .trans (.symm (eqMSCL_f3 (.land (.neg y) .tr)))
      (.neg_congr (eqMSCL_neg_land_tr_neg y))
  exact .trans (.land_congr (.symm (eqMSCL_f3 x)) (.refl .tr)) <|
    .trans (h1 (.neg x)) (eqMSCL_f3 x)

end Papers.arxiv_2203_09321
