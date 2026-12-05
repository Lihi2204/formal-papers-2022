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

public import Papers.arxiv_2203_09321.NandCalculus

/-!
# Theorem 6.1, Completeness of $\mathrm{EqMSCL}_{\ell\mathrm{N}}$ and $\mathrm{EqMSCL}$, and Table 3

This module completes Section 6 and Section 4 of Papuc
and Ponse, *Non-commutative propositional logic with short-circuited biconditional and NAND*
(`arXiv:2203.09321`).

## Main definitions

* `Papers.arxiv_2203_09321.SCLNandTerm`: combined signature $\Sigma_{\mathrm{SCL}}(A) \cup
  \{\uparrow_\ell\}$.
* `Papers.arxiv_2203_09321.NandPlusDefsProv`, `Papers.arxiv_2203_09321.NandPlusDefsOrProv`,
  `Papers.arxiv_2203_09321.EqMSCLPlusNandProv`: combined-signature calculi for Theorem 6.1.
* `Papers.arxiv_2203_09321.NandModel`: algebras for the $\ell\mathrm{NAND}$ signature.
* `Papers.arxiv_2203_09321.BasicForm.toNand`: representation of memorising basic forms in
  $\ell\mathrm{NAND}$.

## Main results

* `Papers.arxiv_2203_09321.eqMSCL_of_nandPlusDefs`,
  `Papers.arxiv_2203_09321.eqMSCL_of_nandPlusDefsOr`,
  `Papers.arxiv_2203_09321.eqMSCLNand_of_eqMSCLPlusNand`, and
  `Papers.arxiv_2203_09321.eqMSCLNand_independent`: Theorem 6.1.
* `Papers.arxiv_2203_09321.eqMSCLNandProv_iff_cpMemMixed`: soundness and completeness of
  $\mathrm{EqMSCL}_{\ell\mathrm{N}}$.
* `Papers.arxiv_2203_09321.eqMSCLProv_iff_msclProv`: completeness of $\mathrm{EqMSCL}$ for
  $\mathrm{MSCL}$ (equation `(11)`, ), with all Table 3 consequences
  (`F7`–`F10`, `C1`, `C2`, `M1`–`M3`, `Dis`), duality (equation `(12)`), and $\ell\mathrm{NOR}$
  expressibility.
-/

public section

namespace Papers.arxiv_2203_09321

universe u v w

/-! ### Theorem 6.1: Equivalence and Independence -/

/-- Combined signature $\Sigma_{\mathrm{SCL}}(A) \cup \{\uparrow_\ell\}$ for Theorem 6.1. -/
inductive SCLNandTerm (A : Type u) (V : Type v) : Type max u v
  | tr : SCLNandTerm A V
  | fa : SCLNandTerm A V
  | atom : A → SCLNandTerm A V
  | var : V → SCLNandTerm A V
  | neg : SCLNandTerm A V → SCLNandTerm A V
  | land : SCLNandTerm A V → SCLNandTerm A V → SCLNandTerm A V
  | lor : SCLNandTerm A V → SCLNandTerm A V → SCLNandTerm A V
  | lnand : SCLNandTerm A V → SCLNandTerm A V → SCLNandTerm A V
  deriving DecidableEq

/-- Embedding `SCLTerm` into `SCLNandTerm`. -/
@[expose] def SCLTerm.toSCLNand {A : Type u} {V : Type v} : SCLTerm A V → SCLNandTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .neg p => .neg p.toSCLNand
  | .land p q => .land p.toSCLNand q.toSCLNand
  | .lor p q => .lor p.toSCLNand q.toSCLNand

/-- Embedding `NandTerm` into `SCLNandTerm`. -/
@[expose] def NandTerm.toSCLNand {A : Type u} {V : Type v} : NandTerm A V → SCLNandTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .lnand p q => .lnand p.toSCLNand q.toSCLNand

/-- Derivability in $\mathrm{EqMSCL}_{\ell\mathrm{N}} \cup \{\text{(1l)}, \text{(2l)},
\text{(3l)}\}$ (Theorem 6.1(1)). -/
inductive NandPlusDefsProv {A : Type u} {V : Type v} :
    SCLNandTerm A V → SCLNandTerm A V → Prop
  | n1 : NandPlusDefsProv .fa (.lnand .tr .tr)
  | n2 (x y : SCLNandTerm A V) :
      NandPlusDefsProv (.lnand (.lnand .tr x) (.lnand x y)) x
  | n3 (x y z : SCLNandTerm A V) :
      NandPlusDefsProv (.lnand (.lnand x (.lnand y .tr)) z)
        (.lnand (.lnand (.lnand x (.lnand (.lnand y z) .tr))
          (.lnand (.lnand x .tr) z)) .tr)
  | defNeg (x : SCLNandTerm A V) : NandPlusDefsProv (.neg x) (.lnand x .tr)
  | defAnd (x y : SCLNandTerm A V) :
      NandPlusDefsProv (.land x y) (.lnand (.lnand x y) .tr)
  | defOr (x y : SCLNandTerm A V) :
      NandPlusDefsProv (.lor x y) (.lnand (.lnand x .tr) (.lnand y .tr))
  | refl (x : SCLNandTerm A V) : NandPlusDefsProv x x
  | symm {x y : SCLNandTerm A V} : NandPlusDefsProv x y → NandPlusDefsProv y x
  | trans {x y z : SCLNandTerm A V} :
      NandPlusDefsProv x y → NandPlusDefsProv y z → NandPlusDefsProv x z
  | neg_congr {x₁ x₂ : SCLNandTerm A V} :
      NandPlusDefsProv x₁ x₂ → NandPlusDefsProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : SCLNandTerm A V} :
      NandPlusDefsProv x₁ x₂ → NandPlusDefsProv y₁ y₂ →
      NandPlusDefsProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : SCLNandTerm A V} :
      NandPlusDefsProv x₁ x₂ → NandPlusDefsProv y₁ y₂ →
      NandPlusDefsProv (.lor x₁ y₁) (.lor x₂ y₂)
  | lnand_congr {x₁ x₂ y₁ y₂ : SCLNandTerm A V} :
      NandPlusDefsProv x₁ x₂ → NandPlusDefsProv y₁ y₂ →
      NandPlusDefsProv (.lnand x₁ y₁) (.lnand x₂ y₂)

/-- Derivability in $\mathrm{EqMSCL}_{\ell\mathrm{N}} \cup \{\text{(1l)}, \text{(2l)},
\text{(Or)}\}$ (Section 6, proof of Theorem 6.1(1)). -/
inductive NandPlusDefsOrProv {A : Type u} {V : Type v} :
    SCLNandTerm A V → SCLNandTerm A V → Prop
  | n1 : NandPlusDefsOrProv .fa (.lnand .tr .tr)
  | n2 (x y : SCLNandTerm A V) :
      NandPlusDefsOrProv (.lnand (.lnand .tr x) (.lnand x y)) x
  | n3 (x y z : SCLNandTerm A V) :
      NandPlusDefsOrProv (.lnand (.lnand x (.lnand y .tr)) z)
        (.lnand (.lnand (.lnand x (.lnand (.lnand y z) .tr))
          (.lnand (.lnand x .tr) z)) .tr)
  | defNeg (x : SCLNandTerm A V) : NandPlusDefsOrProv (.neg x) (.lnand x .tr)
  | defAnd (x y : SCLNandTerm A V) :
      NandPlusDefsOrProv (.land x y) (.lnand (.lnand x y) .tr)
  | defOr (x y : SCLNandTerm A V) :
      NandPlusDefsOrProv (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | refl (x : SCLNandTerm A V) : NandPlusDefsOrProv x x
  | symm {x y : SCLNandTerm A V} : NandPlusDefsOrProv x y → NandPlusDefsOrProv y x
  | trans {x y z : SCLNandTerm A V} :
      NandPlusDefsOrProv x y → NandPlusDefsOrProv y z → NandPlusDefsOrProv x z
  | neg_congr {x₁ x₂ : SCLNandTerm A V} :
      NandPlusDefsOrProv x₁ x₂ → NandPlusDefsOrProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : SCLNandTerm A V} :
      NandPlusDefsOrProv x₁ x₂ → NandPlusDefsOrProv y₁ y₂ →
      NandPlusDefsOrProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : SCLNandTerm A V} :
      NandPlusDefsOrProv x₁ x₂ → NandPlusDefsOrProv y₁ y₂ →
      NandPlusDefsOrProv (.lor x₁ y₁) (.lor x₂ y₂)
  | lnand_congr {x₁ x₂ y₁ y₂ : SCLNandTerm A V} :
      NandPlusDefsOrProv x₁ x₂ → NandPlusDefsOrProv y₁ y₂ →
      NandPlusDefsOrProv (.lnand x₁ y₁) (.lnand x₂ y₂)

/-- Derivability in $\mathrm{EqMSCL} \cup \{x \uparrow_\ell y = \neg(x \land_\ell y)\}$
(Theorem 6.1(2)). -/
inductive EqMSCLPlusNandProv {A : Type u} {V : Type v} :
    SCLNandTerm A V → SCLNandTerm A V → Prop
  | neg : EqMSCLPlusNandProv .fa (.neg .tr)
  | or (x y : SCLNandTerm A V) :
      EqMSCLPlusNandProv (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | tand (x : SCLNandTerm A V) : EqMSCLPlusNandProv (.land .tr x) x
  | abs (x y : SCLNandTerm A V) : EqMSCLPlusNandProv (.land x (.lor x y)) x
  | mem (x y z : SCLNandTerm A V) :
      EqMSCLPlusNandProv (.land (.lor x y) z)
        (.lor (.land (.neg x) (.land y z)) (.land x z))
  | defNand (x y : SCLNandTerm A V) :
      EqMSCLPlusNandProv (.lnand x y) (.neg (.land x y))
  | refl (x : SCLNandTerm A V) : EqMSCLPlusNandProv x x
  | symm {x y : SCLNandTerm A V} : EqMSCLPlusNandProv x y → EqMSCLPlusNandProv y x
  | trans {x y z : SCLNandTerm A V} :
      EqMSCLPlusNandProv x y → EqMSCLPlusNandProv y z → EqMSCLPlusNandProv x z
  | neg_congr {x₁ x₂ : SCLNandTerm A V} :
      EqMSCLPlusNandProv x₁ x₂ → EqMSCLPlusNandProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : SCLNandTerm A V} :
      EqMSCLPlusNandProv x₁ x₂ → EqMSCLPlusNandProv y₁ y₂ →
      EqMSCLPlusNandProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : SCLNandTerm A V} :
      EqMSCLPlusNandProv x₁ x₂ → EqMSCLPlusNandProv y₁ y₂ →
      EqMSCLPlusNandProv (.lor x₁ y₁) (.lor x₂ y₂)
  | lnand_congr {x₁ x₂ y₁ y₂ : SCLNandTerm A V} :
      EqMSCLPlusNandProv x₁ x₂ → EqMSCLPlusNandProv y₁ y₂ →
      EqMSCLPlusNandProv (.lnand x₁ y₁) (.lnand x₂ y₂)

private def evalNandInSCLNand {A : Type u} {V : Type v} :
    NandTerm (SCLNandTerm A V) PEmpty.{1} → SCLNandTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom t => t
  | .var e => PEmpty.elim e
  | .lnand p q => .lnand (evalNandInSCLNand p) (evalNandInSCLNand q)

private theorem nandPlusDefs_of_nand {A : Type u} {V : Type v}
    {s t : NandTerm (SCLNandTerm A V) PEmpty.{1}} (h : EqMSCLNandProv s t) :
    NandPlusDefsProv (evalNandInSCLNand s) (evalNandInSCLNand t) := by
  induction h with
  | n1 => exact .n1
  | n2 => exact .n2 _ _
  | n3 => exact .n3 _ _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | lnand_congr _ _ ih₁ ih₂ => exact .lnand_congr ih₁ ih₂

private theorem nandPlusDefsOr_of_nand {A : Type u} {V : Type v}
    {s t : NandTerm (SCLNandTerm A V) PEmpty.{1}} (h : EqMSCLNandProv s t) :
    NandPlusDefsOrProv (evalNandInSCLNand s) (evalNandInSCLNand t) := by
  induction h with
  | n1 => exact .n1
  | n2 => exact .n2 _ _
  | n3 => exact .n3 _ _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | lnand_congr _ _ ih₁ ih₂ => exact .lnand_congr ih₁ ih₂

/-- Theorem 6.1(1):
$\mathrm{EqMSCL}_{\ell\mathrm{N}} \cup \{\text{(1l)}, \text{(2l)}, \text{(3l)}\} \vdash
\mathrm{EqMSCL}$. -/
theorem eqMSCL_of_nandPlusDefs {A : Type u} {V : Type v} {s t : SCLTerm A V}
    (h : EqMSCLProv s t) : NandPlusDefsProv s.toSCLNand t.toSCLNand := by
  have hpp : ∀ u : SCLNandTerm A V, NandPlusDefsProv (.lnand (.lnand u .tr) .tr) u := fun u ↦
    nandPlusDefs_of_nand (eqMSCLNand_prime_prime (.atom u))
  have hTx : ∀ u : SCLNandTerm A V, NandPlusDefsProv (.lnand .tr u) (.lnand u .tr) := fun u ↦
    nandPlusDefs_of_nand (eqMSCLNand_tr_lnand (.atom u))
  have h17 : ∀ u v : SCLNandTerm A V,
      NandPlusDefsProv (.lnand u (.lnand (.lnand u .tr) v)) (.lnand u .tr) := fun u v ↦
    nandPlusDefs_of_nand (eqMSCLNand_eq17 (.atom u) (.atom v))
  induction h with
  | neg => exact .trans .n1 (.symm (.defNeg .tr))
  | or x y =>
    exact .trans (.defOr _ _) <|
      .trans (.symm (hpp _)) <|
      .trans (.symm (.defNeg _)) <|
      .neg_congr (.trans (.symm (.defAnd _ _))
        (.land_congr (.symm (.defNeg _)) (.symm (.defNeg _))))
  | tand x =>
    exact .trans (.defAnd _ _) (.trans (.lnand_congr (hTx _) (.refl .tr)) (hpp _))
  | abs x y =>
    exact .trans (.defAnd _ _) <|
      .trans (.lnand_congr (.lnand_congr (.refl _) (.defOr _ _)) (.refl .tr)) <|
      .trans (.lnand_congr (h17 _ _) (.refl .tr)) (hpp _)
  | mem x y z =>
    let sx := x.toSCLNand
    let sy := y.toSCLNand
    let sz := z.toSCLNand
    have hL : NandPlusDefsProv (.land (.lor sx sy) sz)
        (.lnand (.lnand (.lnand (.lnand sx .tr) (.lnand sy .tr)) sz) .tr) :=
      .trans (.defAnd _ _) (.lnand_congr (.lnand_congr (.defOr _ _) (.refl sz)) (.refl .tr))
    have hN3 := NandPlusDefsProv.n3 (.lnand sx .tr) sy sz
    have hR1 : NandPlusDefsProv
        (.lnand (.lnand (.lnand (.lnand sx .tr) (.lnand (.lnand sy sz) .tr))
          (.lnand (.lnand (.lnand sx .tr) .tr) sz)) .tr)
        (.lnand (.lnand (.lnand (.lnand sx .tr) (.lnand (.lnand sy sz) .tr))
          (.lnand sx sz)) .tr) :=
      .lnand_congr (.lnand_congr (.refl _) (.lnand_congr (hpp sx) (.refl sz))) (.refl .tr)
    have hR2 : NandPlusDefsProv
        (.lor (.land (.neg sx) (.land sy sz)) (.land sx sz))
        (.lnand (.lnand (.lnand (.lnand (.lnand sx .tr) (.lnand (.lnand sy sz) .tr)) .tr) .tr)
          (.lnand (.lnand (.lnand sx sz) .tr) .tr)) :=
      .trans (.defOr _ _) <|
      .lnand_congr
        (.lnand_congr (.trans (.defAnd _ _)
          (.lnand_congr (.lnand_congr (.defNeg sx) (.defAnd sy sz)) (.refl .tr))) (.refl .tr))
        (.lnand_congr (.defAnd sx sz) (.refl .tr))
    have hR3 : NandPlusDefsProv
        (.lnand (.lnand (.lnand (.lnand (.lnand sx .tr) (.lnand (.lnand sy sz) .tr)) .tr) .tr)
          (.lnand (.lnand (.lnand sx sz) .tr) .tr))
        (.lnand (.lnand (.lnand sx .tr) (.lnand (.lnand sy sz) .tr)) (.lnand sx sz)) :=
      .lnand_congr (hpp _) (hpp _)
    exact .trans hL <| .trans (.lnand_congr (.trans hN3 hR1) (.refl .tr)) <|
      .trans (hpp _) (.symm (.trans hR2 hR3))
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂

/-- Remark in proof of Theorem 6.1(1) (Section 6):
$\mathrm{EqMSCL}_{\ell\mathrm{N}} \cup \{\text{(1l)}, \text{(2l)}, \text{(Or)}\} \vdash
\mathrm{EqMSCL}$. -/
theorem eqMSCL_of_nandPlusDefsOr {A : Type u} {V : Type v} {s t : SCLTerm A V}
    (h : EqMSCLProv s t) : NandPlusDefsOrProv s.toSCLNand t.toSCLNand := by
  have hpp : ∀ w : SCLNandTerm A V, NandPlusDefsOrProv (.lnand (.lnand w .tr) .tr) w := fun w ↦
    nandPlusDefsOr_of_nand (eqMSCLNand_prime_prime (.atom w))
  have h1 : ∀ u v : SCLNandTerm A V,
      NandPlusDefsOrProv (.lor u v) (.lnand (.lnand u .tr) (.lnand v .tr)) := by
    intro u v
    exact .trans (.defOr u v) <|
      .trans (.defNeg _) <|
      .trans (.lnand_congr (.trans (.defAnd _ _) (.lnand_congr
        (.lnand_congr (.defNeg u) (.defNeg v)) (.refl .tr))) (.refl .tr)) (hpp _)
  have hlift : ∀ {p q : SCLNandTerm A V}, NandPlusDefsProv p q → NandPlusDefsOrProv p q := by
    intro p q hpq
    induction hpq with
    | n1 => exact .n1
    | n2 => exact .n2 _ _
    | n3 => exact .n3 _ _ _
    | defNeg => exact .defNeg _
    | defAnd => exact .defAnd _ _
    | defOr x y => exact h1 x y
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | neg_congr _ ih => exact .neg_congr ih
    | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
    | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
    | lnand_congr _ _ ih₁ ih₂ => exact .lnand_congr ih₁ ih₂
  exact hlift (eqMSCL_of_nandPlusDefs h)

/-- Translation of `NandTerm` proofs directly into `EqMSCLProv` (core of Theorem 6.1(2)). -/
theorem eqMSCL_of_eqMSCLNand {A : Type u} {V : Type v} {s t : NandTerm A V}
    (h : EqMSCLNandProv s t) : EqMSCLProv s.toSCL t.toSCL := by
  induction h with
  | n1 =>
    exact .trans .neg (.neg_congr (.symm (eqMSCL_f5 .tr)))
  | n2 _ x y =>
    let sx := x.toSCL
    let sy := y.toSCL
    have h1 : EqMSCLProv (.neg (.land .tr sx)) (.neg sx) := .neg_congr (.tand sx)
    have h2 : EqMSCLProv (.neg (.land sx sy)) (.lor (.neg sx) (.neg sy)) :=
      .trans (.neg_congr (.land_congr (.symm (eqMSCL_f3 sx)) (.symm (eqMSCL_f3 sy))))
        (.symm (.or (.neg sx) (.neg sy)))
    exact .trans (.neg_congr (.land_congr h1 h2)) <|
      .trans (.neg_congr (.abs (.neg sx) (.neg sy))) (eqMSCL_f3 sx)
  | n3 _ x y z =>
    let sx := x.toSCL
    let sy := y.toSCL
    let sz := z.toSCL
    have hprime : ∀ u : SCLTerm A V, EqMSCLProv (.neg (.land u .tr)) (.neg u) := fun u ↦
      .neg_congr (eqMSCL_f5 u)
    have hL : EqMSCLProv (.neg (.land (.neg (.land sx (.neg (.land sy .tr)))) sz))
        (.neg (.land (.lor (.neg sx) sy) sz)) :=
      .neg_congr (.land_congr
        (.trans (.neg_congr (.land_congr (.symm (eqMSCL_f3 sx)) (hprime sy)))
          (.symm (.or (.neg sx) sy)))
        (.refl sz))
    have hMem := EqMSCLProv.mem (.neg sx) sy sz
    have hR1 : EqMSCLProv (.neg (.lor (.land (.neg (.neg sx)) (.land sy sz)) (.land (.neg sx) sz)))
        (.land (.neg (.land sx (.land sy sz))) (.neg (.land (.neg sx) sz))) :=
      .trans (.neg_congr (.trans (.lor_congr (.land_congr (eqMSCL_f3 sx) (.refl _)) (.refl _))
        (.or _ _))) (eqMSCL_f3 _)
    have hR2 : EqMSCLProv
        (.neg (.land (.neg (.land (.neg (.land sx (.neg (.land (.neg (.land sy sz)) .tr))))
          (.neg (.land (.neg (.land sx .tr)) sz)))) .tr))
        (.land (.neg (.land sx (.land sy sz))) (.neg (.land (.neg sx) sz))) :=
      .trans (hprime _) <|
      .trans (eqMSCL_f3 _) <|
      .land_congr
        (.neg_congr (.land_congr (.refl sx) (.trans (hprime _) (eqMSCL_f3 _))))
        (.neg_congr (.land_congr (hprime sx) (.refl sz)))
    exact .trans hL <| .trans (.neg_congr hMem) (.trans hR1 (.symm hR2))
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | lnand_congr _ _ ih₁ ih₂ => exact .neg_congr (.land_congr ih₁ ih₂)

/-- Theorem 6.1(2):
$\mathrm{EqMSCL} \cup \{x \uparrow_\ell y = \neg(x \land_\ell y)\} \vdash
\mathrm{EqMSCL}_{\ell\mathrm{N}}$. -/
theorem eqMSCLNand_of_eqMSCLPlusNand {A : Type u} {V : Type v} {s t : NandTerm A V}
    (h : EqMSCLNandProv s t) : EqMSCLPlusNandProv s.toSCLNand t.toSCLNand := by
  have hconv : ∀ u : NandTerm A V, EqMSCLPlusNandProv u.toSCLNand u.toSCL.toSCLNand := by
    intro u
    induction u with
    | tr | fa | atom _ | var _ => exact .refl _
    | lnand p q ihp ihq => exact .trans (.defNand _ _) (.neg_congr (.land_congr ihp ihq))
  have hlift : ∀ {p q : SCLTerm A V}, EqMSCLProv p q →
      EqMSCLPlusNandProv p.toSCLNand q.toSCLNand := by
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
  exact .trans (hconv s) (.trans (hlift (eqMSCL_of_eqMSCLNand h)) (.symm (hconv t)))

/-! #### Finite Models and Theorem 6.1(3): Independence of $\mathrm{EqMSCL}_{\ell\mathrm{N}}$ -/

/-- An algebra interpreting the $\ell\mathrm{NAND}$ signature $(\mathsf{T}, \mathsf{F},
\uparrow_\ell)$ on a carrier `M`. -/
structure NandModel (M : Type u) where
  /-- Interpretation of $\mathsf{T}$. -/
  tr : M
  /-- Interpretation of $\mathsf{F}$. -/
  fa : M
  /-- Interpretation of $\uparrow_\ell$. -/
  lnand : M → M → M

/-- Evaluation of a `NandTerm` in a `NandModel`. -/
@[expose] def NandModel.eval {M : Type w} {A : Type u} {V : Type v}
    (m : NandModel M) (envA : A → M) (envV : V → M) : NandTerm A V → M
  | .tr => m.tr
  | .fa => m.fa
  | .atom a => envA a
  | .var x => envV x
  | .lnand p q => m.lnand (m.eval envA envV p) (m.eval envA envV q)

/-- Validity of a `NandAxiom` in a `NandModel`. -/
@[expose] def NandModel.Satisfies {M : Type w} (m : NandModel M) : NandAxiom → Prop
  | .n1 => m.fa = m.lnand m.tr m.tr
  | .n2 => ∀ x y : M, m.lnand (m.lnand m.tr x) (m.lnand x y) = x
  | .n3 => ∀ x y z : M,
      m.lnand (m.lnand x (m.lnand y m.tr)) z =
        m.lnand (m.lnand (m.lnand x (m.lnand (m.lnand y z) m.tr))
          (m.lnand (m.lnand x m.tr) z)) m.tr

/-- Soundness of `EqMSCLNandProvFrom` with respect to `NandModel`. -/
theorem NandModel.sound {M : Type w} {A : Type u} {V : Type v}
    (m : NandModel M) {ax : NandAxiom → Prop} (hm : ∀ a, ax a → m.Satisfies a)
    (envA : A → M) (envV : V → M) {s t : NandTerm A V}
    (h : EqMSCLNandProvFrom ax s t) : m.eval envA envV s = m.eval envA envV t := by
  induction h with
  | n1 ha => exact hm .n1 ha
  | n2 ha _ _ => exact hm .n2 ha _ _
  | n3 ha _ _ _ => exact hm .n3 ha _ _ _
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | lnand_congr _ _ ih₁ ih₂ => simp [NandModel.eval, ih₁, ih₂]

private def nandModelN1 : NandModel (Fin 3) where
  tr := 0
  fa := 0
  lnand x y := match x, y with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2
    | 1, _ => 0
    | 2, _ => 2

private def nandModelN2 : NandModel (Fin 2) where
  tr := 0
  fa := 0
  lnand _ _ := 0

private def nandModelN3 : NandModel (Fin 3) where
  tr := 0
  fa := 0
  lnand x y := match x, y with
    | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1
    | 1, _ => 2
    | 2, _ => 2

/-- Theorem 6.1(3): the three axioms `N1`, `N2`, `N3` of
$\mathrm{EqMSCL}_{\ell\mathrm{N}}$ in Table 5 are independent. -/
theorem eqMSCLNand_independent :
    (¬EqMSCLNandProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .n1) .fa (.lnand .tr .tr)) ∧
    (¬EqMSCLNandProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .n2)
      (.lnand (.lnand .tr (.var 0)) (.lnand (.var 0) (.var 1))) (.var 0)) ∧
    (¬EqMSCLNandProvFrom (A := PEmpty.{1}) (V := Fin 3) (· ≠ .n3)
      (.lnand (.lnand (.var 0) (NandTerm.var 1).prime) (.var 2))
      (NandTerm.lnand (.lnand (.var 0) (NandTerm.lnand (.var 1) (.var 2)).prime)
        (.lnand (NandTerm.var 0).prime (.var 2))).prime) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hm : ∀ a : NandAxiom, a ≠ .n1 → nandModelN1.Satisfies a := by
      rintro (_ | _ | _) ha
      · exact (ha rfl).elim
      · dsimp [NandModel.Satisfies, nandModelN1]; decide
      · dsimp [NandModel.Satisfies, nandModelN1]; decide
    have he := nandModelN1.sound hm PEmpty.elim (fun _ ↦ 0) h
    revert he; decide
  · intro h
    have hm : ∀ a : NandAxiom, a ≠ .n2 → nandModelN2.Satisfies a := by
      rintro (_ | _ | _) ha
      · rfl
      · exact (ha rfl).elim
      · dsimp [NandModel.Satisfies, nandModelN2]; decide
    have he := nandModelN2.sound hm PEmpty.elim (fun i ↦ if i = 0 then 1 else 0) h
    revert he; decide
  · intro h
    have hm : ∀ a : NandAxiom, a ≠ .n3 → nandModelN3.Satisfies a := by
      rintro (_ | _ | _) ha
      · rfl
      · dsimp [NandModel.Satisfies, nandModelN3]; decide
      · exact (ha rfl).elim
    have he := nandModelN3.sound hm PEmpty.elim (fun i ↦ if i = 2 then 2 else 0) h
    revert he; decide

/-! ### Completeness of $\mathrm{EqMSCL}_{\ell\mathrm{N}}$ and $\mathrm{EqMSCL}$ -/

/-- Embedding a 2-valued basic form into `ClosedNandTerm A` via
$y \triangleleft a \triangleright z \mapsto (a \uparrow_\ell y) \uparrow_\ell (a' \uparrow_\ell z)$
(equation `(char)`). -/
@[expose] def BasicForm.toNand {A : Type u} : BasicForm A → ClosedNandTerm A
  | .tr => .tr
  | .fa => .fa
  | .cond l a r => .lnand (.lnand (.atom a) l.toNand) (.lnand (NandTerm.atom a).prime r.toNand)

/-- Negation of a basic form, swapping $\mathsf{T}$ and $\mathsf{F}$ at leaves. -/
@[expose] def BasicForm.negForm {A : Type u} : BasicForm A → BasicForm A
  | .tr => .fa
  | .fa => .tr
  | .cond l a r => .cond l.negForm a r.negForm

private theorem BasicForm.occurs_negForm {A : Type u} (b : BasicForm A) (a : A) :
    b.negForm.occurs a ↔ b.occurs a := by
  induction b with
  | tr | fa => rfl
  | cond l c r ihl ihr => simp [BasicForm.negForm, BasicForm.occurs_cond, ihl, ihr]

private theorem BasicForm.isMemBasicForm_negForm {A : Type u} {b : BasicForm A}
    (hb : IsMemBasicForm b) : IsMemBasicForm b.negForm := by
  induction hb with
  | tr => exact .fa
  | fa => exact .tr
  | cond a hl hr hnl hnr ihl ihr =>
    exact .cond a ihl ihr (by rwa [BasicForm.occurs_negForm]) (by rwa [BasicForm.occurs_negForm])

private theorem eqMSCLNand_prime_toNand {A : Type u} (b : BasicForm A) :
    EqMSCLNandProv b.toNand.prime b.negForm.toNand := by
  induction b with
  | tr => exact .symm (.n1 trivial)
  | fa => exact eqMSCLNand_prime_fa
  | cond l a r ihl ihr =>
    exact .trans (eqMSCLNand_char (.atom a) l.toNand r.toNand) <|
      .lnand_congr (.lnand_congr (.refl _) ihl) (.lnand_congr (.refl _) ihr)

private theorem eqMSCLNand_leftRed_pair {A : Type u} [DecidableEq A] (a : A) (b : BasicForm A) :
    EqMSCLNandProv (.lnand (.atom a) b.toNand) (.lnand (.atom a) (b.leftRed a).toNand) ∧
    EqMSCLNandProv (.lnand (.atom a) b.toNand.prime)
      (.lnand (.atom a) (b.leftRed a).toNand.prime) := by
  induction b with
  | tr | fa => exact ⟨.refl _, .refl _⟩
  | cond l c r ihl ihr =>
    by_cases hca : c = a
    · subst hca
      simp only [BasicForm.leftRed_cond, ↓reduceIte, BasicForm.toNand]
      have h1 : EqMSCLNandProv (.lnand (.atom c)
            (.lnand (.lnand (.atom c) l.toNand) (.lnand (NandTerm.atom c).prime r.toNand)))
          (.lnand (.atom c) (l.leftRed c).toNand) :=
        .trans (eqMSCLNand_b4 (.atom c) l.toNand r.toNand) ihl.1
      have h2 : EqMSCLNandProv (.lnand (.atom c)
            (NandTerm.lnand (.lnand (.atom c) l.toNand)
              (.lnand (NandTerm.atom c).prime r.toNand)).prime)
          (.lnand (.atom c) (l.leftRed c).toNand.prime) :=
        .trans (.symm (eqMSCLNand_self_lnand (.atom c) _)) <|
        .trans (.lnand_congr (.refl _) h1) (eqMSCLNand_self_lnand (.atom c) _)
      exact ⟨h1, h2⟩
    · simp only [BasicForm.leftRed_cond, hca, ↓reduceIte, BasicForm.toNand]
      have h1 : EqMSCLNandProv (.lnand (.atom a)
            (.lnand (.lnand (.atom c) l.toNand) (.lnand (NandTerm.atom c).prime r.toNand)))
          (.lnand (.atom a)
            (.lnand (.lnand (.atom c) (l.leftRed a).toNand)
              (.lnand (NandTerm.atom c).prime (r.leftRed a).toNand))) :=
        .trans (eqMSCLNand_b5 (.atom a) (.atom c) l.toNand r.toNand) <|
        .trans (.lnand_congr (.refl _) (.lnand_congr (.lnand_congr (.refl _) ihl.2)
          (.lnand_congr (.refl _) ihr.2))) <|
        .symm (eqMSCLNand_b5 (.atom a) (.atom c) (l.leftRed a).toNand (r.leftRed a).toNand)
      have h2 : EqMSCLNandProv (.lnand (.atom a)
            (NandTerm.lnand (.lnand (.atom c) l.toNand)
              (.lnand (NandTerm.atom c).prime r.toNand)).prime)
          (.lnand (.atom a)
            (NandTerm.lnand (.lnand (.atom c) (l.leftRed a).toNand)
              (.lnand (NandTerm.atom c).prime (r.leftRed a).toNand)).prime) :=
        .trans (.symm (eqMSCLNand_self_lnand (.atom a) _)) <|
        .trans (.lnand_congr (.refl _) h1) (eqMSCLNand_self_lnand (.atom a) _)
      exact ⟨h1, h2⟩

private theorem eqMSCLNand_rightRed_pair {A : Type u} [DecidableEq A] (a : A) (b : BasicForm A) :
    EqMSCLNandProv (.lnand (NandTerm.atom a).prime b.toNand)
      (.lnand (NandTerm.atom a).prime (b.rightRed a).toNand) ∧
    EqMSCLNandProv (.lnand (NandTerm.atom a).prime b.toNand.prime)
      (.lnand (NandTerm.atom a).prime (b.rightRed a).toNand.prime) := by
  induction b with
  | tr | fa => exact ⟨.refl _, .refl _⟩
  | cond l c r ihl ihr =>
    by_cases hca : c = a
    · subst hca
      simp only [BasicForm.rightRed_cond, ↓reduceIte, BasicForm.toNand]
      have h1 : EqMSCLNandProv (.lnand (NandTerm.atom c).prime
            (.lnand (.lnand (.atom c) l.toNand) (.lnand (NandTerm.atom c).prime r.toNand)))
          (.lnand (NandTerm.atom c).prime (r.rightRed c).toNand) :=
        .trans (.lnand_congr (.refl _) (.lnand_congr
          (.lnand_congr (.symm (eqMSCLNand_prime_prime (.atom c))) (.refl _)) (.refl _))) <|
        .trans (eqMSCLNand_b4_alt (NandTerm.atom c).prime l.toNand r.toNand) ihr.1
      have h2 : EqMSCLNandProv (.lnand (NandTerm.atom c).prime
            (NandTerm.lnand (.lnand (.atom c) l.toNand)
              (.lnand (NandTerm.atom c).prime r.toNand)).prime)
          (.lnand (NandTerm.atom c).prime (r.rightRed c).toNand.prime) :=
        .trans (.symm (eqMSCLNand_self_lnand (NandTerm.atom c).prime _)) <|
        .trans (.lnand_congr (.refl _) h1) (eqMSCLNand_self_lnand (NandTerm.atom c).prime _)
      exact ⟨h1, h2⟩
    · simp only [BasicForm.rightRed_cond, hca, ↓reduceIte, BasicForm.toNand]
      have h1 : EqMSCLNandProv (.lnand (NandTerm.atom a).prime
            (.lnand (.lnand (.atom c) l.toNand) (.lnand (NandTerm.atom c).prime r.toNand)))
          (.lnand (NandTerm.atom a).prime
            (.lnand (.lnand (.atom c) (l.rightRed a).toNand)
              (.lnand (NandTerm.atom c).prime (r.rightRed a).toNand))) :=
        .trans (eqMSCLNand_b5 (NandTerm.atom a).prime (.atom c) l.toNand r.toNand) <|
        .trans (.lnand_congr (.refl _) (.lnand_congr (.lnand_congr (.refl _) ihl.2)
          (.lnand_congr (.refl _) ihr.2))) <|
        .symm (eqMSCLNand_b5 (NandTerm.atom a).prime (.atom c)
          (l.rightRed a).toNand (r.rightRed a).toNand)
      have h2 : EqMSCLNandProv (.lnand (NandTerm.atom a).prime
            (NandTerm.lnand (.lnand (.atom c) l.toNand)
              (.lnand (NandTerm.atom c).prime r.toNand)).prime)
          (.lnand (NandTerm.atom a).prime
            (NandTerm.lnand (.lnand (.atom c) (l.rightRed a).toNand)
              (.lnand (NandTerm.atom c).prime (r.rightRed a).toNand)).prime) :=
        .trans (.symm (eqMSCLNand_self_lnand (NandTerm.atom a).prime _)) <|
        .trans (.lnand_congr (.refl _) h1) (eqMSCLNand_self_lnand (NandTerm.atom a).prime _)
      exact ⟨h1, h2⟩

private theorem exists_mbf_lnand {A : Type u}
    {p q : BasicForm A} (hp : IsMemBasicForm p) (hq : IsMemBasicForm q) :
    ∃ r : BasicForm A, IsMemBasicForm r ∧ EqMSCLNandProv (.lnand p.toNand q.toNand) r.toNand := by
  classical
  induction hp with
  | tr =>
    exact ⟨q.negForm, q.isMemBasicForm_negForm hq,
      .trans (eqMSCLNand_tr_lnand q.toNand) (eqMSCLNand_prime_toNand q)⟩
  | fa =>
    exact ⟨.tr, .tr, eqMSCLNand_b2 q.toNand⟩
  | cond a _ _ _ _ ihl ihr =>
    rcases ihl with ⟨l', hl'm, hl'e⟩
    rcases ihr with ⟨r', hr'm, hr'e⟩
    refine ⟨.cond (l'.leftRed a) a (r'.rightRed a),
      .cond a (BasicForm.isMemBasicForm_leftRed a hl'm) (BasicForm.isMemBasicForm_rightRed a hr'm)
        (BasicForm.not_occurs_leftRed a l') (BasicForm.not_occurs_rightRed a r'), ?_⟩
    exact .trans (eqMSCLNand_b1 (.atom a) _ _ q.toNand) <|
      .lnand_congr (.trans (.lnand_congr (.refl _) hl'e) (eqMSCLNand_leftRed_pair a l').1)
        (.trans (.lnand_congr (.refl _) hr'e) (eqMSCLNand_rightRed_pair a r').1)

/-- Normal form existence for 2-valued $\mathrm{EqMSCL}_{\ell\mathrm{N}}$: every closed
$\ell\mathrm{NAND}$ term is provably equal to the $\ell\mathrm{NAND}$ representation of a
memorising basic form. -/
theorem exists_memBasicForm_eqMSCLNand {A : Type u} (p : ClosedNandTerm A) :
    ∃ b : BasicForm A, IsMemBasicForm b ∧ EqMSCLNandProv p b.toNand := by
  classical
  induction p with
  | tr => exact ⟨.tr, .tr, .refl .tr⟩
  | fa => exact ⟨.fa, .fa, .refl .fa⟩
  | atom a =>
    exact ⟨.cond .tr a .fa,
      .cond a .tr .fa (BasicForm.occurs_tr a) (BasicForm.occurs_fa a),
      .symm (eqMSCLNand_b3 (.atom a))⟩
  | var e => exact PEmpty.elim e
  | lnand p q ihp ihq =>
    rcases ihp with ⟨bp, hbp, hep⟩
    rcases ihq with ⟨bq, hbq, heq⟩
    rcases exists_mbf_lnand hbp hbq with ⟨br, hbr, her⟩
    exact ⟨br, hbr, .trans (.lnand_congr hep heq) her⟩

private theorem cpMemMixed_basicForm_toNand {A : Type u} (b : BasicForm A) :
    CPMemMixedProv b.toNand.toMixed b.toCPTerm.toMixed := by
  induction b with
  | tr | fa => exact .refl _
  | cond l a r ihl ihr =>
    have hf5 : CPMemMixedProv (V := PEmpty.{1}) (.land (.atom a) .tr) (.atom a) :=
      msclProv_iff.mp (msclProv_of_eqMSCLProv (eqMSCL_f5 (V := PEmpty.{1}) (.atom a)))
    have h1 : CPMemMixedProv
        (.neg (.land (.neg (.land (.atom a) l.toNand.toMixed))
          (.neg (.land (.neg (.land (.atom a) .tr)) r.toNand.toMixed))))
        (.lor (.land (.atom a) l.toNand.toMixed) (.land (.neg (.atom a)) r.toNand.toMixed)) :=
      .trans (.neg_congr (.land_congr (.refl _)
        (.neg_congr (.land_congr (.neg_congr hf5) (.refl _)))))
        (.symm (.orDef _ _))
    exact .trans h1 <|
      .trans (.lor_congr (.land_congr (.refl _) ihl) (.land_congr (.refl _) ihr))
        (cpMemMixed_defcorres (.atom a) l.toCPTerm.toMixed r.toCPTerm.toMixed)

/-- Soundness and completeness of $\mathrm{EqMSCL}_{\ell\mathrm{N}}$ on closed terms with
respect to $\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell)$. -/
theorem eqMSCLNandProv_iff_cpMemMixed_closed {A : Type u} (s t : ClosedNandTerm A) :
    EqMSCLNandProv s t ↔ CPMemMixedProv s.toMixed t.toMixed := by
  classical
  constructor
  · intro h
    exact msclProv_iff.mp (msclProv_of_eqMSCLProv (eqMSCL_of_eqMSCLNand h))
  · intro h
    rcases exists_memBasicForm_eqMSCLNand s with ⟨bs, hbs, hes⟩
    rcases exists_memBasicForm_eqMSCLNand t with ⟨bt, hbt, het⟩
    have hsm : CPMemMixedProv s.toMixed bs.toCPTerm.toMixed :=
      .trans (msclProv_iff.mp (msclProv_of_eqMSCLProv (eqMSCL_of_eqMSCLNand hes)))
        (cpMemMixed_basicForm_toNand bs)
    have htm : CPMemMixedProv t.toMixed bt.toCPTerm.toMixed :=
      .trans (msclProv_iff.mp (msclProv_of_eqMSCLProv (eqMSCL_of_eqMSCLNand het)))
        (cpMemMixed_basicForm_toNand bt)
    have hbm : CPMemMixedProv bs.toCPTerm.toMixed bt.toCPTerm.toMixed :=
      .trans (.symm hsm) (.trans h htm)
    have hbf : mbfMixed bs.toCPTerm.toMixed = mbfMixed bt.toCPTerm.toMixed :=
      mixedMemValCong_iff.mp ((cpMemMixedProv_iff_memValCong _ _).mp hbm)
    have hbeq : bs = bt := by
      rwa [mbfMixed_of_isMemBasicForm hbs, mbfMixed_of_isMemBasicForm hbt] at hbf
    subst hbeq
    exact .trans hes (.symm het)

private def NandTerm.asClosed {A : Type u} {V : Type v} :
    NandTerm A V → ClosedNandTerm (A ⊕ V)
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom (Sum.inl a)
  | .var x => .atom (Sum.inr x)
  | .lnand p q => .lnand p.asClosed q.asClosed

private def NandTerm.ofClosed {A : Type u} {V : Type v} :
    ClosedNandTerm (A ⊕ V) → NandTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom (Sum.inl a) => .atom a
  | .atom (Sum.inr x) => .var x
  | .var e => PEmpty.elim e
  | .lnand p q => .lnand p.ofClosed q.ofClosed

private theorem NandTerm.ofClosed_asClosed {A : Type u} {V : Type v} (p : NandTerm A V) :
    p.asClosed.ofClosed = p := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | lnand _ _ ih₁ ih₂ => simp [NandTerm.asClosed, NandTerm.ofClosed, ih₁, ih₂]

private theorem EqMSCLNandProv.ofClosed {A : Type u} {V : Type v}
    {s t : ClosedNandTerm (A ⊕ V)} (h : EqMSCLNandProv s t) :
    EqMSCLNandProv s.ofClosed t.ofClosed := by
  induction h with
  | n1 h => exact .n1 h
  | n2 h _ _ => exact .n2 h _ _
  | n3 h _ _ _ => exact .n3 h _ _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | lnand_congr _ _ ih₁ ih₂ => exact .lnand_congr ih₁ ih₂

private theorem NandTerm.asClosed_toMixed {A : Type u} {V : Type v} (p : NandTerm A V) :
    p.asClosed.toMixed = p.toMixed.asClosed := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | lnand p q ih₁ ih₂ =>
    change MixedTerm.neg (.land p.asClosed.toMixed q.asClosed.toMixed) =
      MixedTerm.neg (.land p.toMixed.asClosed q.toMixed.asClosed)
    rw [ih₁, ih₂]

/-- Soundness and completeness of $\mathrm{EqMSCL}_{\ell\mathrm{N}}$ on arbitrary open terms. -/
theorem eqMSCLNandProv_iff_cpMemMixed {A : Type u} {V : Type v} (s t : NandTerm A V) :
    EqMSCLNandProv s t ↔ CPMemMixedProv s.toMixed t.toMixed := by
  classical
  constructor
  · intro h
    exact msclProv_iff.mp (msclProv_of_eqMSCLProv (eqMSCL_of_eqMSCLNand h))
  · intro h
    have hc : CPMemMixedProv s.asClosed.toMixed t.asClosed.toMixed := by
      rw [NandTerm.asClosed_toMixed, NandTerm.asClosed_toMixed]
      exact (cpMemMixedProv_iff_memValCong _ _).mpr <|
        mixedMemValCong_iff.mpr ((cpMemMixedProv_iff_mbfMixed_asClosed _ _).mp h)
    have hn : EqMSCLNandProv s.asClosed t.asClosed :=
      (eqMSCLNandProv_iff_cpMemMixed_closed s.asClosed t.asClosed).mpr hc
    simpa [NandTerm.ofClosed_asClosed] using hn.ofClosed

private theorem eqMSCL_toNand_toSCL {A : Type u} {V : Type v} (p : SCLTerm A V) :
    EqMSCLProv p p.toNand.toSCL := by
  induction p with
  | tr | fa | atom _ | var _ => exact .refl _
  | neg p ih =>
    exact .trans (.neg_congr ih) (.neg_congr (.symm (eqMSCL_f5 p.toNand.toSCL)))
  | land p q ihp ihq =>
    exact .trans (.land_congr ihp ihq) <|
      .trans (.symm (eqMSCL_f3 _)) (.neg_congr (.symm (eqMSCL_f5 _)))
  | lor p q ihp ihq =>
    exact .trans (.or p q) <|
      .neg_congr (.land_congr
        (.trans (.neg_congr ihp) (.neg_congr (.symm (eqMSCL_f5 _))))
        (.trans (.neg_congr ihq) (.neg_congr (.symm (eqMSCL_f5 _)))))

/-- Equation `(11)`: completeness of $\mathrm{EqMSCL}$ for $\mathrm{MSCL}$
over arbitrary open terms: for all $P, Q$ over $\Sigma_{\mathrm{SCL}}(A)$,
$\mathrm{EqMSCL} \vdash P = Q \iff \mathrm{MSCL} \vdash P = Q$. -/
theorem eqMSCLProv_iff_msclProv {A : Type u} {V : Type v} (s t : SCLTerm A V) :
    EqMSCLProv s t ↔ MSCLProv s t := by
  constructor
  · exact msclProv_of_eqMSCLProv
  · intro h
    have hs : CPMemMixedProv s.toMixed s.toNand.toMixed :=
      msclProv_iff.mp (msclProv_of_eqMSCLProv (eqMSCL_toNand_toSCL s))
    have ht : CPMemMixedProv t.toMixed t.toNand.toMixed :=
      msclProv_iff.mp (msclProv_of_eqMSCLProv (eqMSCL_toNand_toSCL t))
    have hn : EqMSCLNandProv s.toNand t.toNand :=
      (eqMSCLNandProv_iff_cpMemMixed s.toNand t.toNand).mpr
        (.trans (.symm hs) (.trans (msclProv_iff.mp h) ht))
    exact .trans (eqMSCL_toNand_toSCL s)
      (.trans (eqMSCL_of_eqMSCLNand hn) (.symm (eqMSCL_toNand_toSCL t)))

/-! ### Remaining Consequences in Table 3, Equation `(12)`, and Section 6 -/

private def evalSCL3 {A : Type u} {V : Type v} (x y z : SCLTerm A V) :
    SCLTerm PEmpty.{1} (Fin 3) → SCLTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom e => PEmpty.elim e
  | .var 0 => x
  | .var 1 => y
  | .var 2 => z
  | .neg p => .neg (evalSCL3 x y z p)
  | .land p q => .land (evalSCL3 x y z p) (evalSCL3 x y z q)
  | .lor p q => .lor (evalSCL3 x y z p) (evalSCL3 x y z q)

private theorem eqMSCL_evalSCL3 {A : Type u} {V : Type v} (x y z : SCLTerm A V)
    {p q : SCLTerm PEmpty.{1} (Fin 3)} (h : EqMSCLProv p q) :
    EqMSCLProv (evalSCL3 x y z p) (evalSCL3 x y z q) := by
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

private theorem eqMSCL_by_mbf3 {A : Type u} {V : Type v} (x y z : SCLTerm A V)
    {p q : SCLTerm PEmpty.{1} (Fin 3)}
    (h : mbfMixed p.toMixed.asClosed = mbfMixed q.toMixed.asClosed) :
    EqMSCLProv (evalSCL3 x y z p) (evalSCL3 x y z q) :=
  eqMSCL_evalSCL3 x y z <|
    (eqMSCLProv_iff_msclProv p q).mpr
      (msclProv_iff.mpr ((cpMemMixedProv_iff_mbfMixed_asClosed _ _).mpr h))

/-- Axiom `(F7)` (associativity) in Table 3:
$\mathrm{EqMSCL} \vdash (x \land_\ell y) \land_\ell z = x \land_\ell (y \land_\ell z)$. -/
theorem eqMSCL_f7 {A : Type u} {V : Type v} (x y z : SCLTerm A V) :
    EqMSCLProv (.land (.land x y) z) (.land x (.land y z)) :=
  eqMSCL_by_mbf3 x y z
    (p := .land (.land (.var 0) (.var 1)) (.var 2))
    (q := .land (.var 0) (.land (.var 1) (.var 2))) (mbfMixed_eq_of_mfEval rfl)

/-- Axiom `(F8)` in Table 3:
$\mathrm{EqMSCL} \vdash \neg x \land_\ell \mathsf{F} = x \land_\ell \mathsf{F}$. -/
theorem eqMSCL_f8 {A : Type u} {V : Type v} (x : SCLTerm A V) :
    EqMSCLProv (.land (.neg x) .fa) (.land x .fa) :=
  eqMSCL_by_mbf3 x .tr .tr
    (p := .land (.neg (.var 0)) .fa)
    (q := .land (.var 0) .fa) (mbfMixed_eq_of_mfEval rfl)

/-- Axiom `(F9)` in Table 3:
$\mathrm{EqMSCL} \vdash (x \land_\ell \mathsf{F}) \lor_\ell y =
(x \lor_\ell \mathsf{T}) \land_\ell y$. -/
theorem eqMSCL_f9 {A : Type u} {V : Type v} (x y : SCLTerm A V) :
    EqMSCLProv (.lor (.land x .fa) y) (.land (.lor x .tr) y) :=
  eqMSCL_by_mbf3 x y .tr
    (p := .lor (.land (.var 0) .fa) (.var 1))
    (q := .land (.lor (.var 0) .tr) (.var 1)) (mbfMixed_eq_of_mfEval rfl)

/-- Axiom `(F10)` in Table 3:
$\mathrm{EqMSCL} \vdash (x \land_\ell y) \lor_\ell (z \land_\ell \mathsf{F}) =
(x \lor_\ell (z \land_\ell \mathsf{F})) \land_\ell (y \lor_\ell (z \land_\ell \mathsf{F}))$. -/
theorem eqMSCL_f10 {A : Type u} {V : Type v} (x y z : SCLTerm A V) :
    EqMSCLProv (.lor (.land x y) (.land z .fa))
      (.land (.lor x (.land z .fa)) (.lor y (.land z .fa))) :=
  eqMSCL_by_mbf3 x y z
    (p := .lor (.land (.var 0) (.var 1)) (.land (.var 2) .fa))
    (q := .land (.lor (.var 0) (.land (.var 2) .fa)) (.lor (.var 1) (.land (.var 2) .fa)))
    (mbfMixed_eq_of_mfEval rfl)

/-- Axiom `(C1)` in Table 3:
$\mathrm{EqMSCL} \vdash x \land_\ell (y \land_\ell x) = x \land_\ell y$. -/
theorem eqMSCL_c1 {A : Type u} {V : Type v} (x y : SCLTerm A V) :
    EqMSCLProv (.land x (.land y x)) (.land x y) :=
  eqMSCL_by_mbf3 x y .tr
    (p := .land (.var 0) (.land (.var 1) (.var 0)))
    (q := .land (.var 0) (.var 1)) (mbfMixed_eq_of_mfEval rfl)

/-- Axiom `(C2)` in Table 3:
$\mathrm{EqMSCL} \vdash x \land_\ell (y \land_\ell \neg x) =
x \land_\ell (y \land_\ell \mathsf{F})$. -/
theorem eqMSCL_c2 {A : Type u} {V : Type v} (x y : SCLTerm A V) :
    EqMSCLProv (.land x (.land y (.neg x))) (.land x (.land y .fa)) :=
  eqMSCL_by_mbf3 x y .tr
    (p := .land (.var 0) (.land (.var 1) (.neg (.var 0))))
    (q := .land (.var 0) (.land (.var 1) .fa)) (mbfMixed_eq_of_mfEval rfl)

/-- Axiom `(M1)` in Table 3:
$\mathrm{EqMSCL} \vdash (x \land_\ell y) \lor_\ell (\neg x \land_\ell z) =
(\neg x \lor_\ell y) \land_\ell (x \lor_\ell z)$. -/
theorem eqMSCL_m1 {A : Type u} {V : Type v} (x y z : SCLTerm A V) :
    EqMSCLProv (.lor (.land x y) (.land (.neg x) z))
      (.land (.lor (.neg x) y) (.lor x z)) :=
  eqMSCL_by_mbf3 x y z
    (p := .lor (.land (.var 0) (.var 1)) (.land (.neg (.var 0)) (.var 2)))
    (q := .land (.lor (.neg (.var 0)) (.var 1)) (.lor (.var 0) (.var 2)))
    (mbfMixed_eq_of_mfEval rfl)

/-- Axiom `(M2)` in Table 3:
$\mathrm{EqMSCL} \vdash (x \land_\ell y) \lor_\ell (\neg x \land_\ell z) =
(\neg x \land_\ell z) \lor_\ell (x \land_\ell y)$. -/
theorem eqMSCL_m2 {A : Type u} {V : Type v} (x y z : SCLTerm A V) :
    EqMSCLProv (.lor (.land x y) (.land (.neg x) z))
      (.lor (.land (.neg x) z) (.land x y)) :=
  eqMSCL_by_mbf3 x y z
    (p := .lor (.land (.var 0) (.var 1)) (.land (.neg (.var 0)) (.var 2)))
    (q := .lor (.land (.neg (.var 0)) (.var 2)) (.land (.var 0) (.var 1)))
    (mbfMixed_eq_of_mfEval rfl)

/-- Equation `(12)`:
$\mathrm{EqMSCL} \vdash (x \land_\ell y) \lor_\ell (\neg x \land_\ell z) =
(x \lor_\ell z) \land_\ell (\neg x \lor_\ell y)$. -/
theorem eqMSCL_eq12 {A : Type u} {V : Type v} (x y z : SCLTerm A V) :
    EqMSCLProv (.lor (.land x y) (.land (.neg x) z))
      (.land (.lor x z) (.lor (.neg x) y)) :=
  eqMSCL_by_mbf3 x y z
    (p := .lor (.land (.var 0) (.var 1)) (.land (.neg (.var 0)) (.var 2)))
    (q := .land (.lor (.var 0) (.var 2)) (.lor (.neg (.var 0)) (.var 1)))
    (mbfMixed_eq_of_mfEval rfl)

private def evalSCL4 {A : Type u} {V : Type v} (x y z u : SCLTerm A V) :
    SCLTerm PEmpty.{1} (Fin 4) → SCLTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom e => PEmpty.elim e
  | .var 0 => x
  | .var 1 => y
  | .var 2 => z
  | .var 3 => u
  | .neg p => .neg (evalSCL4 x y z u p)
  | .land p q => .land (evalSCL4 x y z u p) (evalSCL4 x y z u q)
  | .lor p q => .lor (evalSCL4 x y z u p) (evalSCL4 x y z u q)

private theorem eqMSCL_evalSCL4 {A : Type u} {V : Type v} (x y z u : SCLTerm A V)
    {p q : SCLTerm PEmpty.{1} (Fin 4)} (h : EqMSCLProv p q) :
    EqMSCLProv (evalSCL4 x y z u p) (evalSCL4 x y z u q) := by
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

/-- Axiom `(M3)` in Table 3:
$\mathrm{EqMSCL} \vdash ((x \land_\ell y) \lor_\ell (\neg x \land_\ell z)) \land_\ell u =
(x \land_\ell (y \land_\ell u)) \lor_\ell (\neg x \land_\ell (z \land_\ell u))$. -/
theorem eqMSCL_m3 {A : Type u} {V : Type v} (x y z u : SCLTerm A V) :
    EqMSCLProv (.land (.lor (.land x y) (.land (.neg x) z)) u)
      (.lor (.land x (.land y u)) (.land (.neg x) (.land z u))) := by
  have h4 : EqMSCLProv (A := PEmpty.{1}) (V := Fin 4)
      (.land (.lor (.land (.var 0) (.var 1)) (.land (.neg (.var 0)) (.var 2))) (.var 3))
      (.lor (.land (.var 0) (.land (.var 1) (.var 3)))
        (.land (.neg (.var 0)) (.land (.var 2) (.var 3)))) := by
    rw [eqMSCLProv_iff_msclProv, msclProv_iff, cpMemMixedProv_iff_mbfMixed_asClosed]
    exact mbfMixed_eq_of_mfEval rfl
  exact eqMSCL_evalSCL4 x y z u h4

/-- Section 4 consequence (following equation `(12)`):
$\mathrm{EqMSCL} \vdash ((x \land_\ell y) \lor_\ell (\neg x \land_\ell z)) \lor_\ell u =
(x \land_\ell (y \lor_\ell u)) \lor_\ell (\neg x \land_\ell (z \lor_\ell u))$. -/
theorem eqMSCL_m3_or {A : Type u} {V : Type v} (x y z u : SCLTerm A V) :
    EqMSCLProv (.lor (.lor (.land x y) (.land (.neg x) z)) u)
      (.lor (.land x (.lor y u)) (.land (.neg x) (.lor z u))) := by
  have h4 : EqMSCLProv (A := PEmpty.{1}) (V := Fin 4)
      (.lor (.lor (.land (.var 0) (.var 1)) (.land (.neg (.var 0)) (.var 2))) (.var 3))
      (.lor (.land (.var 0) (.lor (.var 1) (.var 3)))
        (.land (.neg (.var 0)) (.lor (.var 2) (.var 3)))) := by
    rw [eqMSCLProv_iff_msclProv, msclProv_iff, cpMemMixedProv_iff_mbfMixed_asClosed]
    exact mbfMixed_eq_of_mfEval rfl
  exact eqMSCL_evalSCL4 x y z u h4

/-- Axiom `(Dis)` in Table 3:
$\mathrm{EqMSCL} \vdash x \land_\ell (y \lor_\ell z) =
(x \land_\ell y) \lor_\ell (x \land_\ell z)$. -/
theorem eqMSCL_dis {A : Type u} {V : Type v} (x y z : SCLTerm A V) :
    EqMSCLProv (.land x (.lor y z)) (.lor (.land x y) (.land x z)) :=
  eqMSCL_by_mbf3 x y z
    (p := .land (.var 0) (.lor (.var 1) (.var 2)))
    (q := .lor (.land (.var 0) (.var 1)) (.land (.var 0) (.var 2)))
    (mbfMixed_eq_of_mfEval rfl)

/-- Section 4 consequence (before `(eq:corres)`):
$\mathrm{EqMSCL} \vdash \neg(x \lor_\ell y) = \neg x \land_\ell \neg y$. -/
theorem eqMSCL_neg_lor {A : Type u} {V : Type v} (x y : SCLTerm A V) :
    EqMSCLProv (.neg (.lor x y)) (.land (.neg x) (.neg y)) :=
  .trans (.neg_congr (.or x y)) (eqMSCL_f3 _)

/-- Duality theorem for $\mathrm{EqMSCL}$ (Section 4):
$\mathrm{EqMSCL} \vdash P = Q \iff \mathrm{EqMSCL} \vdash P^{\mathit{dl}} = Q^{\mathit{dl}}$. -/
theorem eqMSCL_duality {A : Type u} {V : Type v} (s t : SCLTerm A V) :
    EqMSCLProv s t ↔ EqMSCLProv s.dual t.dual := by
  have hd : ∀ {p q : SCLTerm A V}, EqMSCLProv p q → EqMSCLProv p.dual q.dual := by
    intro p q hpq
    induction hpq with
    | neg => exact .symm eqMSCL_neg_fa
    | or x y =>
      exact .trans (.land_congr (.symm (eqMSCL_f3 x.dual)) (.symm (eqMSCL_f3 y.dual)))
        (.symm (eqMSCL_neg_lor (.neg x.dual) (.neg y.dual)))
    | tand x =>
      exact .trans (eqMSCL_for x.dual) (eqMSCL_f3 x.dual)
    | abs x y =>
      exact eqMSCL_by_mbf3 x.dual y.dual .tr
        (p := .lor (.var 0) (.land (.var 0) (.var 1))) (q := .var 0) (mbfMixed_eq_of_mfEval rfl)
    | mem x y z =>
      exact eqMSCL_by_mbf3 x.dual y.dual z.dual
        (p := .lor (.land (.var 0) (.var 1)) (.var 2))
        (q := .land (.lor (.neg (.var 0)) (.lor (.var 1) (.var 2))) (.lor (.var 0) (.var 2)))
        (mbfMixed_eq_of_mfEval rfl)
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | neg_congr _ ih => exact .neg_congr ih
    | land_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
    | lor_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  exact ⟨hd, fun h ↦ by simpa [SCLTerm.dual_dual] using hd h⟩

private def evalNand3 {A : Type u} {V : Type v} (x y z : NandTerm A V) :
    NandTerm PEmpty.{1} (Fin 3) → NandTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom e => PEmpty.elim e
  | .var 0 => x
  | .var 1 => y
  | .var 2 => z
  | .lnand p q => .lnand (evalNand3 x y z p) (evalNand3 x y z q)

private theorem eqMSCLNand_evalNand3 {A : Type u} {V : Type v} (x y z : NandTerm A V)
    {p q : NandTerm PEmpty.{1} (Fin 3)} (h : EqMSCLNandProv p q) :
    EqMSCLNandProv (evalNand3 x y z p) (evalNand3 x y z q) := by
  induction h with
  | n1 h => exact .n1 h
  | n2 h _ _ => exact .n2 h _ _
  | n3 h _ _ _ => exact .n3 h _ _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | lnand_congr _ _ ih₁ ih₂ => exact .lnand_congr ih₁ ih₂

/-- Section 6 consequence (equation before `(char)`):
$(x \uparrow_\ell y) \uparrow_\ell (x' \uparrow_\ell z) =
(x' \uparrow_\ell z) \uparrow_\ell (x \uparrow_\ell y)$. -/
theorem eqMSCLNand_cond_comm {A : Type u} {V : Type v} (x y z : NandTerm A V) :
    EqMSCLNandProv (.lnand (.lnand x y) (.lnand x.prime z))
      (.lnand (.lnand x.prime z) (.lnand x y)) := by
  have h3 : EqMSCLNandProv (A := PEmpty.{1}) (V := Fin 3)
      (.lnand (.lnand (.var 0) (.var 1)) (.lnand (NandTerm.var 0).prime (.var 2)))
      (.lnand (.lnand (NandTerm.var 0).prime (.var 2)) (.lnand (.var 0) (.var 1))) := by
    rw [eqMSCLNandProv_iff_cpMemMixed, cpMemMixedProv_iff_mbfMixed_asClosed]
    exact mbfMixed_eq_of_mfEval rfl
  exact eqMSCLNand_evalNand3 x y z h3

/-- Section 6 consequence:
$(x \uparrow_\ell y) \uparrow_\ell (x' \uparrow_\ell z) =
((x' \uparrow_\ell z') \uparrow_\ell (x \uparrow_\ell y'))'$. -/
theorem eqMSCLNand_cond_char_comm {A : Type u} {V : Type v} (x y z : NandTerm A V) :
    EqMSCLNandProv (.lnand (.lnand x y) (.lnand x.prime z))
      (NandTerm.lnand (.lnand x.prime z.prime) (.lnand x y.prime)).prime :=
  .trans (.symm (eqMSCLNand_prime_prime _)) <|
  .prime_congr (.trans (eqMSCLNand_char x y z) (eqMSCLNand_cond_comm x y.prime z.prime))

private def evalMixedFin2 {A : Type u} {V : Type v} (x y : MixedTerm A V) :
    ClosedMixedTerm (Fin 2) → MixedTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom 0 => x
  | .atom 1 => y
  | .var e => PEmpty.elim e
  | .cond p q r => .cond (evalMixedFin2 x y p) (evalMixedFin2 x y q) (evalMixedFin2 x y r)
  | .neg p => .neg (evalMixedFin2 x y p)
  | .land p q => .land (evalMixedFin2 x y p) (evalMixedFin2 x y q)
  | .lor p q => .lor (evalMixedFin2 x y p) (evalMixedFin2 x y q)

private theorem cpMixed_evalMixedFin2 {A : Type u} {V : Type v} (x y : MixedTerm A V)
    {p q : ClosedMixedTerm (Fin 2)} (h : CPMixedProv p q) :
    CPMixedProv (evalMixedFin2 x y p) (evalMixedFin2 x y q) := by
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

/-- Section 6, "Duality and $\ell$NAND": in $\mathrm{CP}$, left-sequential NOR
$x \downarrow_\ell y := \mathsf{F} \triangleleft x \triangleright
(\mathsf{F} \triangleleft y \triangleright \mathsf{T})$ is expressible in terms of
$\ell\mathrm{NAND}$ as $((x \uparrow_\ell \mathsf{T}) \uparrow_\ell
(y \uparrow_\ell \mathsf{T})) \uparrow_\ell \mathsf{T}$. -/
theorem cp_lnor_eq_lnand {A : Type u} {V : Type v} (x y : MixedTerm A V) :
    CPMixedProv (.cond .fa x (.cond .fa y .tr))
      (.neg (.land (.neg (.land (.neg (.land x .tr)) (.neg (.land y .tr)))) .tr)) := by
  have hcl : CPMixedProv (A := Fin 2) (V := PEmpty.{1})
      (.cond .fa (.atom 0) (.cond .fa (.atom 1) .tr))
      (.neg (.land (.neg (.land (.neg (.land (.atom 0) .tr))
        (.neg (.land (.atom 1) .tr)))) .tr)) := by
    rw [cpMixedProv_iff_freeValCong, mixedFreeValCong_iff]
    rfl
  exact cpMixed_evalMixedFin2 x y hcl

end Papers.arxiv_2203_09321
