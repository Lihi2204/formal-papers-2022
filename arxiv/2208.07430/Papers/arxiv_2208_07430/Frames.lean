module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, Katalin Bimbó,
   "Topological duality for orthomodular lattices", arXiv:2208.07430v2,
   https://arxiv.org/abs/2208.07430. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Order.Ortholattice.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Orthomodular Lattices and Orthomodular Frames

This module formalizes Section 2 of Joseph McDonald and Katalin Bimbó, *"Topological duality for
orthomodular lattices"* (`arXiv:2208.07430v2`), under standard Lean axioms.

Subsection 2.1 develops the equational and reduced-signature presentations of ortholattices,
Boolean algebras, and orthomodular lattices, proves their equivalence with `Ortholattice`,
`BooleanAlgebra`, and `ComplOrthomodularLattice`, verifies the infinite-dimensional separable
complex Hilbert space example $\mathbb{C}(\ell^2(\mathbb{N}, \mathbb{C}))$, proves the cancellation
characterization of orthomodularity ($a \leq b$ and $-a \cdot b = 0$ imply $a = b$), and constructs
the three finite Hasse-diagram ortholattices $\mathrm{O}_{2 \times 2}$, $\mathrm{O}_6$, and
$\mathrm{OML}_6$.

Subsection 2.2 formalizes Hartonas's elementary class of orthomodular frames
$\langle X; \preceq, \perp, \Omega \rangle$, derives the uniqueness and involution properties of
orthogonal principal generators on $\Omega$, instantiates `OrthomodularFrame` canonically on the
order dual of every orthomodular lattice, and develops the Galois orthocomplement operator
$U^\perp$ and $\perp$-stable subsets ($U = U^{\perp\perp}$).

## Main declarations

- `Papers.arxiv_2208_07430.EquationalOrtholattice`,
  `Papers.arxiv_2208_07430.EquationalOrtholattice.toOrtholattice`,
  `Papers.arxiv_2208_07430.EquationalOrtholattice.ofOrtholattice`: the 14-equation presentation
  of ortholattices and its bidirectional equivalence with `Ortholattice`.
- `Papers.arxiv_2208_07430.EquationalBooleanAlgebra`,
  `Papers.arxiv_2208_07430.toBooleanAlgebraOfDistrib`,
  `Papers.arxiv_2208_07430.exists_distribLattice_iff_exists_booleanAlgebra`: equational Boolean
  algebras and the characterization of Boolean algebras as distributive ortholattices.
- `Papers.arxiv_2208_07430.ReducedOrtholattice`,
  `Papers.arxiv_2208_07430.ReducedOrthomodularLattice`: reduced-signature ortholattices and
  orthomodular lattices and their bidirectional equivalences with `Ortholattice` and
  `ComplOrthomodularLattice`.
- `Papers.arxiv_2208_07430.closedSubmodule_compl_coe_eq`,
  `Papers.arxiv_2208_07430.closedSubmodule_bot_coe_eq`,
  `Papers.arxiv_2208_07430.closedSubmodule_coe_ne_empty`,
  `Papers.arxiv_2208_07430.separableSpace_lp_nat_complex`,
  `Papers.arxiv_2208_07430.not_finiteDimensional_lp_nat_complex`,
  `Papers.arxiv_2208_07430.nonempty_complOrthomodularLattice_closedSubmodule_lp_nat_complex`,
  `Papers.arxiv_2208_07430.not_distrib_closedSubmodule_lp_nat_complex`: closed linear subspaces
  of complex Hilbert spaces and the concrete infinite-dimensional separable witness
  $\ell^2(\mathbb{N}, \mathbb{C})$.
- `Papers.arxiv_2208_07430.orthomodular_iff_eq_of_le_of_compl_inf_eq_bot`,
  `Papers.arxiv_2208_07430.complOrthomodularLatticeOfEqOfLeOfComplInfEqBot`: equivalence between
  the orthomodular law and the implication $a \leq b \wedge -a \cdot b = 0 \Rightarrow a = b$.
- `Papers.arxiv_2208_07430.LatticeO2x2`, `Papers.arxiv_2208_07430.LatticeO6`,
  `Papers.arxiv_2208_07430.LatticeO6.ortholatticeEquivBenzeneO6`,
  `Papers.arxiv_2208_07430.LatticeOML6`: the finite ortholattices $\mathrm{O}_{2 \times 2}$,
  $\mathrm{O}_6$, and $\mathrm{OML}_6$.
- `Papers.arxiv_2208_07430.OrthomodularFrame`,
  `Papers.arxiv_2208_07430.OrthomodularFrame.omegaCompl`,
  `Papers.arxiv_2208_07430.orthoCompl`, `Papers.arxiv_2208_07430.IsOrthoStable`,
  `Papers.arxiv_2208_07430.OrthoStableSet`: orthomodular frames, principal orthogonal generators,
  orthogonal complements $U^\perp$, and $\perp$-stable subsets.

## Source correspondence

- Definition 2.1: `EquationalOrtholattice`, `EquationalOrtholattice.compl_compl_eq`,
  `EquationalOrtholattice.toOrtholattice`, `EquationalOrtholattice.ofOrtholattice`,
  `equationalOrtholatticeToOrtholattice`, `ortholatticeToEquationalOrtholattice`.
- Definition 2.2 & Proposition 2.3: `EquationalBooleanAlgebra`,
  `EquationalBooleanAlgebra.toBooleanAlgebra`, `EquationalBooleanAlgebra.ofBooleanAlgebra`,
  `toBooleanAlgebraOfDistrib`, `distrib_laws_iff_exists_equationalBooleanAlgebra`,
  `distrib_laws_iff_exists_booleanAlgebra`, `exists_distribLattice_iff_exists_booleanAlgebra`.
- Proposition 2.4: `EquationalOrtholattice.bot_eq_compl_top`,
  `EquationalOrtholattice.top_eq_compl_bot`, `EquationalOrtholattice.sup_eq_compl_inf_compl`,
  `bot_eq_compl_top_of_ortholattice`, `top_eq_compl_bot_of_ortholattice`,
  `sup_eq_compl_inf_compl_of_ortholattice`.
- Definition 2.5: `ReducedOrtholattice`, `ReducedOrtholattice.reducedSup`,
  `ReducedOrtholattice.reducedTop`, `ReducedOrtholattice.toOrtholattice`,
  `ReducedOrtholattice.ofOrtholattice`.
- Definition 2.6: `ReducedOrthomodularLattice`,
  `ReducedOrthomodularLattice.toComplOrthomodularLattice`,
  `ReducedOrthomodularLattice.ofComplOrthomodularLattice`.
- Example 2.7: `closedSubmodule_compl_coe_eq`, `closedSubmodule_order_and_inf`,
  `closedSubmodule_bot_coe_eq`, `closedSubmodule_coe_ne_empty`, `separableSpace_lp_nat_complex`,
  `not_finiteDimensional_lp_nat_complex`,
  `nonempty_complOrthomodularLattice_closedSubmodule_lp_nat_complex`,
  `not_distrib_closedSubmodule_lp_nat_complex`.
- Proposition 2.8: `orthomodular_iff_eq_of_le_of_compl_inf_eq_bot`,
  `complOrthomodularLatticeOfEqOfLeOfComplInfEqBot`,
  `ReducedOrtholattice.toComplOrthomodularLatticeOfEqOfLeOfComplInfEqBot`,
  `ReducedOrtholattice.toReducedOrthomodularLatticeOfEqOfLeOfComplInfEqBot`.
- Example 2.9 & Figure 1: `LatticeO2x2`,
  `LatticeO2x2.card_eq_four`, `LatticeO2x2.incomparable_a_aCompl`, `LatticeO6`,
  `LatticeO6.card_eq_six`, `LatticeO6.orderIsoBenzeneO6`,
  `LatticeO6.ortholatticeEquivBenzeneO6`, `LatticeO6.not_distrib`,
  `LatticeO6.not_orthomodular`, `LatticeO6.no_complOrthomodularLattice`, `LatticeOML6`,
  `LatticeOML6.card_eq_six`, `LatticeOML6.not_distrib`, `LatticeOML6.no_distribLattice`.
- Definition 2.10: `OrthomodularFrame`, `ortho_principal_set_iff_firstOrder`,
  `OrthomodularFrame.omegaCompl`, `instOrthomodularFrameOrderDual`.
- Definition 2.11: `orthoCompl`, `IsOrthoStable`, `OrthoStableSet`, and the Galois/orthocomplement
  calculus lemmas.
-/

public section

namespace Papers.arxiv_2208_07430

/-! ### Subsection 2.1: Equational ortholattices and Boolean algebras -/

private theorem ortholattice_ext {A : Type*} {o₁ o₂ : Ortholattice A}
    (hlat : o₁.toLattice = o₂.toLattice) (htop : o₁.top = o₂.top) (hbot : o₁.bot = o₂.bot)
    (hcompl : o₁.compl = o₂.compl) : o₁ = o₂ := by
  cases o₁ with | @mk lat₁ bd₁ c₁ _ _ _ _ =>
  cases o₂ with | @mk lat₂ bd₂ c₂ _ _ _ _ =>
  dsimp only at hlat
  subst hlat
  cases bd₁ with | @mk ot₁ ob₁ =>
  cases bd₂ with | @mk ot₂ ob₂ =>
  cases ot₁ with | @mk t₁ _ =>
  cases ot₂ with | @mk t₂ _ =>
  cases ob₁ with | @mk bt₁ _ =>
  cases ob₂ with | @mk bt₂ _ =>
  cases t₁; cases t₂; cases bt₁; cases bt₂; cases c₁; cases c₂
  subst htop hbot hcompl
  rfl

private theorem booleanAlgebra_ext {A : Type*} {b₁ b₂ : BooleanAlgebra A}
    (hlat : b₁.toLattice = b₂.toLattice) (hcompl : b₁.compl = b₂.compl)
    (htop : b₁.top = b₂.top) (hbot : b₁.bot = b₂.bot) : b₁ = b₂ := by
  cases b₁ with | @mk dl₁ c₁ sd₁ hi₁ t₁ bt₁ _ _ _ _ sdeq₁ hieq₁ =>
  cases b₂ with | @mk dl₂ c₂ sd₂ hi₂ t₂ bt₂ _ _ _ _ sdeq₂ hieq₂ =>
  cases dl₁ with | @mk lat₁ _ =>
  cases dl₂ with | @mk lat₂ _ =>
  cases c₁; cases c₂; cases t₁; cases t₂; cases bt₁; cases bt₂
  cases sd₁; cases sd₂; cases hi₁; cases hi₂
  subst hlat hcompl htop hbot
  congr
  · funext x y; exact (sdeq₁ x y).trans (sdeq₂ x y).symm
  · funext x y; exact (hieq₁ x y).trans (hieq₂ x y).symm

/-- Equational presentation of an ortholattice $\langle A; \cdot, +, -, 0, 1 \rangle$ of similarity
type $\langle 2, 2, 1, 0, 0 \rangle$ satisfying the fourteen defining identities. -/
class EquationalOrtholattice (A : Type*) extends Min A, Max A, Compl A, Bot A, Top A where
  /-- Associativity of meet: $a \cdot (b \cdot c) = (a \cdot b) \cdot c$. -/
  inf_assoc_eq (a b c : A) : a ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c
  /-- Associativity of join: $a + (b + c) = (a + b) + c$. -/
  sup_assoc_eq (a b c : A) : a ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c
  /-- Commutativity of meet: $a \cdot b = b \cdot a$. -/
  inf_comm_eq (a b : A) : a ⊓ b = b ⊓ a
  /-- Commutativity of join: $a + b = b + a$. -/
  sup_comm_eq (a b : A) : a ⊔ b = b ⊔ a
  /-- Absorption of join by meet: $a \cdot (b + a) = a$. -/
  inf_sup_self_eq (a b : A) : a ⊓ (b ⊔ a) = a
  /-- Absorption of meet by join: $a + (b \cdot a) = a$. -/
  sup_inf_self_eq (a b : A) : a ⊔ (b ⊓ a) = a
  /-- De Morgan identity for meet: $-(a \cdot b) = -a + -b$. -/
  compl_inf_eq (a b : A) : (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ
  /-- De Morgan identity for join: $-(a + b) = -a \cdot -b$. -/
  compl_sup_eq (a b : A) : (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ
  /-- Double-complement recovery of join: $-(-a \cdot -b) = a + b$. -/
  compl_compl_inf_compl_eq (a b : A) : (aᶜ ⊓ bᶜ)ᶜ = a ⊔ b
  /-- Double-complement recovery of meet: $-(-a + -b) = a \cdot b$. -/
  compl_compl_sup_compl_eq (a b : A) : (aᶜ ⊔ bᶜ)ᶜ = a ⊓ b
  /-- Top meet law: $1 \cdot a = a$. -/
  top_inf_eq_self (a : A) : ⊤ ⊓ a = a
  /-- Bottom join law: $0 + a = a$. -/
  bot_sup_eq_self (a : A) : ⊥ ⊔ a = a
  /-- Meet with orthocomplement: $a \cdot -a = 0$. -/
  inf_compl_self_eq (a : A) : a ⊓ aᶜ = ⊥
  /-- Join with orthocomplement: $a + -a = 1$. -/
  sup_compl_self_eq (a : A) : a ⊔ aᶜ = ⊤

namespace EquationalOrtholattice

section DerivedEquations

variable {A : Type*} [EquationalOrtholattice A]

/-- Idempotence of meet $a \cdot a = a$ derived from absorption and commutativity. -/
theorem inf_idem_eq (a : A) : a ⊓ a = a := by
  calc a ⊓ a
    _ = a ⊓ (a ⊔ (a ⊓ a)) := by rw [sup_inf_self_eq a a]
    _ = a ⊓ ((a ⊓ a) ⊔ a) := by rw [sup_comm_eq]
    _ = a := inf_sup_self_eq a (a ⊓ a)

/-- Idempotence of join $a + a = a$ derived from absorption and commutativity. -/
theorem sup_idem_eq (a : A) : a ⊔ a = a := by
  calc a ⊔ a
    _ = a ⊔ (a ⊓ (a ⊔ a)) := by rw [inf_sup_self_eq a a]
    _ = a ⊔ ((a ⊔ a) ⊓ a) := by rw [inf_comm_eq]
    _ = a := sup_inf_self_eq a (a ⊔ a)

/-- Orthocomplementation is an involution: $--a = a$. -/
theorem compl_compl_eq (a : A) : aᶜᶜ = a := by
  calc aᶜᶜ
    _ = aᶜᶜ ⊔ aᶜᶜ := (sup_idem_eq aᶜᶜ).symm
    _ = (aᶜ ⊓ aᶜ)ᶜ := (compl_inf_eq aᶜ aᶜ).symm
    _ = a ⊔ a := compl_compl_inf_compl_eq a a
    _ = a := sup_idem_eq a

/-- The bottom element $0$ is definable as the orthocomplement $-1$ of the top element $1$. -/
theorem bot_eq_compl_top : (⊥ : A) = (⊤ : A)ᶜ := by
  calc (⊥ : A)
    _ = (⊤ : A) ⊓ (⊤ : A)ᶜ := (inf_compl_self_eq ⊤).symm
    _ = ((⊤ : A)ᶜ ⊔ (⊤ : A)ᶜᶜ)ᶜ := (compl_compl_sup_compl_eq ⊤ ⊤ᶜ).symm
    _ = ((⊤ : A)ᶜ ⊔ ⊤)ᶜ := by rw [compl_compl_eq]
    _ = (⊤ ⊔ (⊤ : A)ᶜ)ᶜ := by rw [sup_comm_eq]
    _ = (⊤ : A)ᶜ := by rw [sup_compl_self_eq]

/-- The top element $1$ is definable as the orthocomplement $-0$ of the bottom element $0$. -/
theorem top_eq_compl_bot : (⊤ : A) = (⊥ : A)ᶜ := by
  calc (⊤ : A)
    _ = (⊤ : A) ⊔ (⊤ : A)ᶜ := (sup_compl_self_eq ⊤).symm
    _ = ((⊤ : A)ᶜ ⊓ (⊤ : A)ᶜᶜ)ᶜ := (compl_compl_inf_compl_eq ⊤ ⊤ᶜ).symm
    _ = ((⊤ : A)ᶜ ⊓ ⊤)ᶜ := by rw [compl_compl_eq]
    _ = (⊤ ⊓ (⊤ : A)ᶜ)ᶜ := by rw [inf_comm_eq]
    _ = (⊥ : A)ᶜ := by rw [inf_compl_self_eq]

/-- Binary join is definable as the De Morgan dual of binary meet: $a + b = -(-a \cdot -b)$. -/
theorem sup_eq_compl_inf_compl (a b : A) : a ⊔ b = (aᶜ ⊓ bᶜ)ᶜ :=
  (compl_compl_inf_compl_eq a b).symm

/-- Binary meet is definable as the De Morgan dual of binary join: $a \cdot b = -(-a + -b)$. -/
theorem inf_eq_compl_sup_compl (a b : A) : a ⊓ b = (aᶜ ⊔ bᶜ)ᶜ :=
  (compl_compl_sup_compl_eq a b).symm

/-- Absorption of `⊤` under join: $a + 1 = 1$. -/
theorem sup_top_eq_top (a : A) : a ⊔ ⊤ = ⊤ := by
  calc a ⊔ ⊤
    _ = ⊤ ⊔ a := sup_comm_eq a ⊤
    _ = ⊤ ⊔ (⊤ ⊓ a) := by rw [top_inf_eq_self a]
    _ = ⊤ ⊔ (a ⊓ ⊤) := by rw [inf_comm_eq]
    _ = ⊤ := sup_inf_self_eq ⊤ a

/-- Convert an `EquationalOrtholattice` to an order-theoretic `Ortholattice` sharing the same
operations `⊓`, `⊔`, `ᶜ`, `⊥`, and `⊤`. -/
@[expose, instance_reducible]
def toOrtholattice : Ortholattice A :=
  let lat : Lattice A :=
    Lattice.mk' sup_comm_eq (fun a b c ↦ (sup_assoc_eq a b c).symm)
      inf_comm_eq (fun a b c ↦ (inf_assoc_eq a b c).symm)
      (fun a b ↦ by rw [inf_comm_eq, sup_inf_self_eq])
      (fun a b ↦ by rw [sup_comm_eq, inf_sup_self_eq])
  { lat with
    top := ⊤
    bot := ⊥
    compl := Compl.compl
    le_top := fun a ↦ sup_top_eq_top a
    bot_le := fun a ↦ bot_sup_eq_self a
    compl_compl := compl_compl_eq
    compl_anti := fun {a b} (hab : a ⊔ b = b) ↦ by
      change bᶜ ⊔ aᶜ = aᶜ
      have hinf : aᶜ ⊓ bᶜ = bᶜ := by rw [← compl_sup_eq, hab]
      calc bᶜ ⊔ aᶜ
        _ = aᶜ ⊔ bᶜ := sup_comm_eq bᶜ aᶜ
        _ = aᶜ ⊔ (aᶜ ⊓ bᶜ) := by rw [hinf]
        _ = aᶜ ⊔ (bᶜ ⊓ aᶜ) := by rw [inf_comm_eq]
        _ = aᶜ := sup_inf_self_eq aᶜ bᶜ
    inf_compl_eq_bot := inf_compl_self_eq
    sup_compl_eq_top := sup_compl_self_eq }

end DerivedEquations

/-- Construct an `EquationalOrtholattice` from any `Ortholattice`. -/
@[expose, instance_reducible]
def ofOrtholattice {A : Type*} [Ortholattice A] : EquationalOrtholattice A where
  inf_assoc_eq a b c := (inf_assoc a b c).symm
  sup_assoc_eq a b c := (sup_assoc a b c).symm
  inf_comm_eq := inf_comm
  sup_comm_eq := sup_comm
  inf_sup_self_eq a b := by rw [sup_comm, inf_sup_self]
  sup_inf_self_eq a b := by rw [inf_comm, sup_inf_self]
  compl_inf_eq := Ortholattice.compl_inf
  compl_sup_eq := Ortholattice.compl_sup
  compl_compl_inf_compl_eq a b := by
    rw [Ortholattice.compl_inf, Ortholattice.compl_compl, Ortholattice.compl_compl]
  compl_compl_sup_compl_eq a b := by
    rw [Ortholattice.compl_sup, Ortholattice.compl_compl, Ortholattice.compl_compl]
  top_inf_eq_self := top_inf_eq
  bot_sup_eq_self := bot_sup_eq
  inf_compl_self_eq := Ortholattice.inf_compl_eq_bot
  sup_compl_self_eq := Ortholattice.sup_compl_eq_top

/-- Roundtrip identity from `EquationalOrtholattice` through `Ortholattice` and back. -/
@[simp]
theorem ofOrtholattice_toOrtholattice {A : Type*} (inst : EquationalOrtholattice A) :
    @ofOrtholattice A (@toOrtholattice A inst) = inst := by
  cases inst
  dsimp [ofOrtholattice, toOrtholattice, Lattice.mk', SemilatticeSup.mk', SemilatticeInf.mk']

/-- Roundtrip identity from `Ortholattice` through `EquationalOrtholattice` and back. -/
@[simp]
theorem toOrtholattice_ofOrtholattice {A : Type*} (inst : Ortholattice A) :
    @toOrtholattice A (@ofOrtholattice A inst) = inst :=
  ortholattice_ext (Lattice.ext fun _ _ ↦ sup_eq_right) rfl rfl rfl

end EquationalOrtholattice

/-- Conversion from `EquationalOrtholattice` to `Ortholattice`. -/
abbrev equationalOrtholatticeToOrtholattice {A : Type*} [EquationalOrtholattice A] :
    Ortholattice A :=
  EquationalOrtholattice.toOrtholattice

/-- Conversion from `Ortholattice` to `EquationalOrtholattice`. -/
abbrev ortholatticeToEquationalOrtholattice {A : Type*} [Ortholattice A] :
    EquationalOrtholattice A :=
  EquationalOrtholattice.ofOrtholattice

/-- In any `Ortholattice`, the bottom element `⊥` equals `⊤ᶜ`. -/
theorem bot_eq_compl_top_of_ortholattice {A : Type*} [Ortholattice A] : (⊥ : A) = (⊤ : A)ᶜ :=
  Ortholattice.compl_top.symm

/-- In any `Ortholattice`, the top element `⊤` equals `⊥ᶜ`. -/
theorem top_eq_compl_bot_of_ortholattice {A : Type*} [Ortholattice A] : (⊤ : A) = (⊥ : A)ᶜ :=
  Ortholattice.compl_bot.symm

/-- In any `Ortholattice`, binary join is recovered from meet and orthocomplementation by
`a ⊔ b = (aᶜ ⊓ bᶜ)ᶜ`. -/
theorem sup_eq_compl_inf_compl_of_ortholattice {A : Type*} [Ortholattice A] (a b : A) :
    a ⊔ b = (aᶜ ⊓ bᶜ)ᶜ := by
  rw [Ortholattice.compl_inf, Ortholattice.compl_compl, Ortholattice.compl_compl]

/-- Equational presentation of a Boolean algebra extending the fourteen ortholattice equations with
the two distributive laws. -/
class EquationalBooleanAlgebra (A : Type*) extends EquationalOrtholattice A where
  /-- Distribution of meet over join: $a \cdot (b + c) = (a \cdot b) + (a \cdot c)$. -/
  inf_sup_distrib (a b c : A) : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)
  /-- Distribution of join over meet: $a + (b \cdot c) = (a + b) \cdot (a + c)$. -/
  sup_inf_distrib (a b c : A) : a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c)

namespace EquationalBooleanAlgebra

/-- Convert an `EquationalBooleanAlgebra` to Mathlib's `BooleanAlgebra` sharing `⊓`, `⊔`, `ᶜ`,
`⊥`, and `⊤`. -/
@[expose, instance_reducible]
def toBooleanAlgebra {A : Type*} [EquationalBooleanAlgebra A] : BooleanAlgebra A :=
  let ol : Ortholattice A := EquationalOrtholattice.toOrtholattice
  { ol.toLattice, ol.toBoundedOrder with
    compl := Compl.compl
    le_sup_inf := fun a b c ↦ by
      let _ : Lattice A := ol.toLattice
      exact (sup_inf_distrib a b c).ge
    inf_compl_le_bot := fun a ↦ by
      let _ : Ortholattice A := ol
      exact (Ortholattice.inf_compl_eq_bot a).le
    top_le_sup_compl := fun a ↦ by
      let _ : Ortholattice A := ol
      exact (Ortholattice.sup_compl_eq_top a).ge }

/-- Construct an `EquationalBooleanAlgebra` from Mathlib's `BooleanAlgebra`. -/
@[expose, instance_reducible]
def ofBooleanAlgebra {A : Type*} [BooleanAlgebra A] : EquationalBooleanAlgebra A where
  __ := EquationalOrtholattice.ofOrtholattice
  inf_sup_distrib := inf_sup_left
  sup_inf_distrib := sup_inf_left

/-- Roundtrip identity from `EquationalBooleanAlgebra` through `BooleanAlgebra` and back. -/
@[simp]
theorem ofBooleanAlgebra_toBooleanAlgebra {A : Type*} (inst : EquationalBooleanAlgebra A) :
    @ofBooleanAlgebra A (@toBooleanAlgebra A inst) = inst := by
  cases inst with | @mk toEO _ _ =>
  cases toEO
  dsimp [ofBooleanAlgebra, toBooleanAlgebra, BooleanAlgebra.toOrtholattice,
    EquationalOrtholattice.ofOrtholattice, EquationalOrtholattice.toOrtholattice,
    Lattice.mk', SemilatticeSup.mk', SemilatticeInf.mk']

/-- Roundtrip identity from `BooleanAlgebra` through `EquationalBooleanAlgebra` and back. -/
@[simp]
theorem toBooleanAlgebra_ofBooleanAlgebra {A : Type*} (inst : BooleanAlgebra A) :
    @toBooleanAlgebra A (@ofBooleanAlgebra A inst) = inst :=
  booleanAlgebra_ext (Lattice.ext fun _ _ ↦ sup_eq_right) rfl rfl rfl

end EquationalBooleanAlgebra

/-- Upgrade an `Ortholattice` satisfying the distributive law `a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)` to
a `BooleanAlgebra` with the exact same lattice operations, bounds, and complement. -/
@[expose, instance_reducible]
def toBooleanAlgebraOfDistrib {A : Type*} [Ortholattice A]
    (hdist : ∀ a b c : A, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) : BooleanAlgebra A :=
  Ortholattice.toBooleanAlgebraOfDistrib hdist

/-- An equational ortholattice satisfies the two distributive laws if and only if it extends to an
`EquationalBooleanAlgebra` on the same underlying operations. -/
theorem distrib_laws_iff_exists_equationalBooleanAlgebra {A : Type*}
    [inst : EquationalOrtholattice A] :
    ((∀ a b c : A, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
      (∀ a b c : A, a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c))) ↔
      ∃ b : EquationalBooleanAlgebra A, b.toEquationalOrtholattice = inst :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨{ __ := inst, inf_sup_distrib := h1, sup_inf_distrib := h2 }, rfl⟩,
   fun ⟨b, hb⟩ ↦ hb ▸ ⟨b.inf_sup_distrib, b.sup_inf_distrib⟩⟩

/-- For any `Ortholattice`, the two distributive laws hold if and only if there is a
`BooleanAlgebra` structure sharing the same `Lattice` and `Compl` operations. -/
theorem distrib_laws_iff_exists_booleanAlgebra {A : Type*} [inst : Ortholattice A] :
    ((∀ a b c : A, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
      (∀ a b c : A, a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c))) ↔
      ∃ b : BooleanAlgebra A, b.toLattice = inst.toLattice ∧ b.compl = inst.compl := by
  constructor
  · rintro ⟨h1, _⟩
    exact ⟨toBooleanAlgebraOfDistrib h1, rfl, rfl⟩
  · rintro ⟨b, hlat, _⟩
    cases inst with | @mk lat _ _ _ _ _ _ =>
    cases b with | @mk dl _ _ _ _ _ _ _ _ _ _ _ =>
    cases dl with | @mk blat ble =>
    dsimp only at hlat
    subst hlat
    let d : DistribLattice A := @DistribLattice.mk A blat ble
    exact ⟨@inf_sup_left A d, @sup_inf_left A d⟩

/-- An `Ortholattice` is a distributive lattice (sharing the same `Lattice` carrier) if and only if
it is a `BooleanAlgebra` (sharing the same `Lattice` and `Compl` operations). -/
theorem exists_distribLattice_iff_exists_booleanAlgebra {A : Type*} [inst : Ortholattice A] :
    (∃ d : DistribLattice A, d.toLattice = inst.toLattice) ↔
      (∃ b : BooleanAlgebra A, b.toLattice = inst.toLattice ∧ b.compl = inst.compl) := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨toBooleanAlgebraOfDistrib fun x y z ↦ ?_, rfl, rfl⟩
    cases inst with | @mk lat _ _ _ _ _ _ =>
    cases d with | @mk dlat dle =>
    dsimp only at hd
    subst hd
    let dl : DistribLattice A := @DistribLattice.mk A dlat dle
    exact @inf_sup_left A dl x y z
  · rintro ⟨b, hlat, _⟩
    exact ⟨b.toDistribLattice, hlat⟩

/-! ### Reduced-signature ortholattices and orthomodular lattices -/

/-- Reduced-signature presentation of an ortholattice $\langle A; \cdot, -, 0 \rangle$ as a bounded
below meet-semilattice equipped with an antitone involutive orthocomplementation satisfying
$a \cdot -a = 0$. -/
class ReducedOrtholattice (A : Type*) extends SemilatticeInf A, OrderBot A, Compl A where
  /-- Meet with orthocomplement equals bottom: $a \cdot -a = 0$. -/
  inf_compl_eq_bot (a : A) : a ⊓ aᶜ = ⊥
  /-- Orthocomplementation reverses the partial order: $a \leq b \Rightarrow -b \leq -a$. -/
  compl_anti {a b : A} : a ≤ b → bᶜ ≤ aᶜ
  /-- Double orthocomplementation recovers the element: $a = --a$. -/
  eq_compl_compl (a : A) : a = aᶜᶜ

namespace ReducedOrtholattice

section Basic

variable {A : Type*} [ReducedOrtholattice A]

/-- Involution law `aᶜᶜ = a` in a `ReducedOrtholattice`. -/
@[simp] theorem compl_compl (a : A) : aᶜᶜ = a := (eq_compl_compl a).symm

/-- De Morgan join operation `a + b := -(-a · -b)` in a `ReducedOrtholattice`. -/
@[expose] def reducedSup (a b : A) : A := (aᶜ ⊓ bᶜ)ᶜ

/-- Definitional unfolding of `ReducedOrtholattice.reducedSup`. -/
lemma reducedSup_def (a b : A) : reducedSup a b = (aᶜ ⊓ bᶜ)ᶜ := rfl
/-- Definitional characterization of `ReducedOrtholattice.reducedSup`. -/
@[simp, grind =] lemma reducedSup_apply (a b : A) : reducedSup a b = (aᶜ ⊓ bᶜ)ᶜ := rfl

/-- Greatest element `1 := -0` in a `ReducedOrtholattice`. -/
@[expose] def reducedTop : A := (⊥ : A)ᶜ

/-- Definitional unfolding of `ReducedOrtholattice.reducedTop`. -/
lemma reducedTop_def : (reducedTop : A) = (⊥ : A)ᶜ := rfl

/-- Every element lies below `reducedTop = ⊥ᶜ`. -/
theorem le_reducedTop (a : A) : a ≤ reducedTop := by
  simpa only [compl_compl, reducedTop_def] using compl_anti (bot_le : (⊥ : A) ≤ aᶜ)

/-- Left upper bound property `a ≤ reducedSup a b`. -/
theorem le_reducedSup_left (a b : A) : a ≤ reducedSup a b := by
  simpa only [compl_compl, reducedSup_def] using compl_anti (inf_le_left : aᶜ ⊓ bᶜ ≤ aᶜ)

/-- Right upper bound property `b ≤ reducedSup a b`. -/
theorem le_reducedSup_right (a b : A) : b ≤ reducedSup a b := by
  simpa only [compl_compl, reducedSup_def] using compl_anti (inf_le_right : aᶜ ⊓ bᶜ ≤ bᶜ)

/-- Least upper bound property of `reducedSup`. -/
theorem reducedSup_le {a b c : A} (hac : a ≤ c) (hbc : b ≤ c) : reducedSup a b ≤ c := by
  simpa only [compl_compl, reducedSup_def] using
    compl_anti (le_inf (compl_anti hac) (compl_anti hbc))

/-- Complement join identity `reducedSup a aᶜ = reducedTop`. -/
theorem reducedSup_compl_eq_reducedTop (a : A) : reducedSup a aᶜ = reducedTop := by
  rw [reducedSup_def, compl_compl, inf_comm, inf_compl_eq_bot, reducedTop_def]

/-- Convert a `ReducedOrtholattice` to a full `Ortholattice` with join `reducedSup` and top
`reducedTop`. -/
@[expose, instance_reducible]
def toOrtholattice : Ortholattice A where
  __ := (inferInstance : SemilatticeInf A)
  __ := (inferInstance : OrderBot A)
  compl := Compl.compl
  sup := reducedSup
  top := reducedTop
  le_sup_left := le_reducedSup_left
  le_sup_right := le_reducedSup_right
  sup_le _ _ _ := reducedSup_le
  le_top := le_reducedTop
  compl_compl := compl_compl
  compl_anti := compl_anti
  inf_compl_eq_bot := inf_compl_eq_bot
  sup_compl_eq_top := reducedSup_compl_eq_reducedTop

end Basic

/-- Construct a `ReducedOrtholattice` from any `Ortholattice` by forgetting `⊔` and `⊤`. -/
@[expose, instance_reducible]
def ofOrtholattice {A : Type*} [Ortholattice A] : ReducedOrtholattice A where
  inf_compl_eq_bot := Ortholattice.inf_compl_eq_bot
  compl_anti := Ortholattice.compl_anti
  eq_compl_compl a := (Ortholattice.compl_compl a).symm

/-- On an `Ortholattice`, the De Morgan join `reducedSup` agrees with `⊔`. -/
theorem reducedSup_ofOrtholattice {A : Type*} [Ortholattice A] (a b : A) :
    @reducedSup A ofOrtholattice a b = a ⊔ b :=
  (sup_eq_compl_inf_compl_of_ortholattice a b).symm

/-- On an `Ortholattice`, the De Morgan top `reducedTop` agrees with `⊤`. -/
@[simp]
theorem reducedTop_ofOrtholattice {A : Type*} [Ortholattice A] :
    @reducedTop A ofOrtholattice = (⊤ : A) :=
  Ortholattice.compl_bot

/-- Roundtrip identity from `ReducedOrtholattice` through `Ortholattice` and back. -/
@[simp]
theorem ofOrtholattice_toOrtholattice {A : Type*} (inst : ReducedOrtholattice A) :
    @ofOrtholattice A (@toOrtholattice A inst) = inst := by
  cases inst
  rfl

/-- Roundtrip identity from `Ortholattice` through `ReducedOrtholattice` and back. -/
@[simp]
theorem toOrtholattice_ofOrtholattice {A : Type*} (inst : Ortholattice A) :
    @toOrtholattice A (@ofOrtholattice A inst) = inst :=
  ortholattice_ext (Lattice.ext fun _ _ ↦ Iff.rfl) reducedTop_ofOrtholattice rfl rfl

end ReducedOrtholattice

/-- Reduced-signature presentation of an orthomodular lattice $\langle A; \cdot, -, 0 \rangle$
satisfying the quasi-inequation $a \leq b \Rightarrow b = a + (-a \cdot b)$. -/
class ReducedOrthomodularLattice (A : Type*) extends ReducedOrtholattice A where
  /-- Husimi's orthomodular law in the reduced signature:
  `a ≤ b → b = reducedSup a (aᶜ ⊓ b)`. -/
  orthomodular {a b : A} : a ≤ b → b = ReducedOrtholattice.reducedSup a (aᶜ ⊓ b)

namespace ReducedOrthomodularLattice

/-- Convert a `ReducedOrthomodularLattice` to a `ComplOrthomodularLattice`. -/
@[expose, instance_reducible]
def toComplOrthomodularLattice {A : Type*} [ReducedOrthomodularLattice A] :
    ComplOrthomodularLattice A where
  __ := ReducedOrtholattice.toOrtholattice
  orthomodular {_ _} hxy := by rw [inf_comm]; exact orthomodular hxy

/-- Construct a `ReducedOrthomodularLattice` from any `ComplOrthomodularLattice`. -/
@[expose, instance_reducible]
def ofComplOrthomodularLattice {A : Type*} [ComplOrthomodularLattice A] :
    ReducedOrthomodularLattice A where
  __ := ReducedOrtholattice.ofOrtholattice
  orthomodular {_ _} hab := by
    rw [ReducedOrtholattice.reducedSup_ofOrtholattice, inf_comm]
    exact ComplOrthomodularLattice.orthomodular hab

/-- Roundtrip identity from `ReducedOrthomodularLattice` through `ComplOrthomodularLattice` and
back. -/
@[simp]
theorem ofComplOrthomodularLattice_toComplOrthomodularLattice {A : Type*}
    (inst : ReducedOrthomodularLattice A) :
    @ofComplOrthomodularLattice A (@toComplOrthomodularLattice A inst) = inst := by
  rcases inst with @⟨toRO, _⟩
  cases toRO
  rfl

/-- Roundtrip identity from `ComplOrthomodularLattice` through `ReducedOrthomodularLattice` and
back. -/
@[simp]
theorem toComplOrthomodularLattice_ofComplOrthomodularLattice {A : Type*}
    (inst : ComplOrthomodularLattice A) :
    @toComplOrthomodularLattice A (@ofComplOrthomodularLattice A inst) = inst := by
  have hol : (@toComplOrthomodularLattice A (@ofComplOrthomodularLattice A inst)).toOrtholattice =
      inst.toOrtholattice :=
    ReducedOrtholattice.toOrtholattice_ofOrtholattice inst.toOrtholattice
  rcases inst with @⟨ol, _⟩
  dsimp only [toComplOrthomodularLattice, ofComplOrthomodularLattice] at hol ⊢
  congr

end ReducedOrthomodularLattice

/-! ### Closed linear subspaces of complex Hilbert spaces and $\ell^2(\mathbb{N}, \mathbb{C})$ -/

/-- For any complex Hilbert space `H` and closed linear subspace `U : ClosedSubmodule ℂ H`, the
orthogonal complement `Uᶜ = Uᗮ` coincides with `{x : H | ∀ y ∈ U, inner ℂ x y = 0}`. -/
theorem closedSubmodule_compl_coe_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : ClosedSubmodule ℂ H) :
    ((Uᶜ : ClosedSubmodule ℂ H) : Set H) = {x : H | ∀ y ∈ U, inner ℂ x y = 0} := by
  ext x
  change x ∈ Uᶜ ↔ ∀ y ∈ U, inner ℂ x y = 0
  rw [ClosedSubmodule.mem_compl_iff]
  exact forall₂_congr fun y _ ↦ inner_eq_zero_symm.symm

/-- For any complex Hilbert space `H`, the order on `ClosedSubmodule ℂ H` is subspace inclusion and
binary meet is set intersection. -/
theorem closedSubmodule_order_and_inf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U V : ClosedSubmodule ℂ H) :
    (U ≤ V ↔ (U : Set H) ⊆ (V : Set H)) ∧
      (((U ⊓ V : ClosedSubmodule ℂ H) : Set H) = (U : Set H) ∩ (V : Set H)) :=
  ⟨Iff.rfl, rfl⟩

/-- For any complex Hilbert space `H`, the bottom element of `ClosedSubmodule ℂ H` is the trivial
zero subspace `{0}`, clarifying the informal `∅` notation for the least closed subspace. -/
theorem closedSubmodule_bot_coe_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ((⊥ : ClosedSubmodule ℂ H) : Set H) = {0} := rfl

/-- Every closed linear subspace of a complex Hilbert space contains `0`, and hence has nonempty
underlying set (`(U : Set H) ≠ ∅`); in particular, `∅` is not a closed linear subspace. -/
theorem closedSubmodule_coe_ne_empty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : ClosedSubmodule ℂ H) : (U : Set H) ≠ ∅ :=
  Set.Nonempty.ne_empty ⟨0, U.zero_mem⟩

/-- The complex sequence space $\ell^2(\mathbb{N}, \mathbb{C})$ is a separable topological space. -/
theorem separableSpace_lp_nat_complex :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := default
  have hsep : TopologicalSpace.IsSeparable
      (closure (Submodule.span ℂ (Set.range b) : Set (lp (fun _ : ℕ ↦ ℂ) 2))) :=
    ((Set.countable_range b).isSeparable.span (R := ℂ)).closure
  have hcl : closure (Submodule.span ℂ (Set.range b) : Set (lp (fun _ : ℕ ↦ ℂ) 2)) = Set.univ :=
    congrArg (fun S : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ↦ (S : Set (lp (fun _ : ℕ ↦ ℂ) 2)))
      b.dense_span
  rw [hcl] at hsep
  exact TopologicalSpace.isSeparable_univ_iff.mp hsep

/-- The complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ is infinite-dimensional over
$\mathbb{C}$. -/
theorem not_finiteDimensional_lp_nat_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  let b : SchauderBasis ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).toSchauderBasis
  let n : ℕ := Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) + 1
  have hle : Module.finrank ℂ (b.proj n).toLinearMap.range ≤
      Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    Submodule.finrank_le _
  rw [b.finrank_range_proj n] at hle
  omega

/-- Existence of the canonical `ComplOrthomodularLattice` structure on the closed linear subspaces
of the infinite-dimensional separable complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem nonempty_complOrthomodularLattice_closedSubmodule_lp_nat_complex :
    Nonempty (ComplOrthomodularLattice (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))) :=
  ⟨inferInstance⟩

/-- Concrete `ReducedOrthomodularLattice` structure on the closed linear subspaces of
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
noncomputable scoped instance instReducedOrthomodularLatticeClosedSubmoduleLpNatComplex :
    ReducedOrthomodularLattice (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  ReducedOrthomodularLattice.ofComplOrthomodularLattice

/-- The orthomodular lattice of closed linear subspaces of $\ell^2(\mathbb{N}, \mathbb{C})$ is not
distributive. -/
theorem not_distrib_closedSubmodule_lp_nat_complex :
    ∃ X Y Z : ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
      X ⊓ (Y ⊔ Z) ≠ (X ⊓ Y) ⊔ (X ⊓ Z) := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := default
  exact ClosedSubmodule.exists_closedSubmodule_inf_sup_ne_of_orthonormal
    (b.orthonormal.comp (fun i : Fin 2 ↦ (i : ℕ)) Fin.val_injective)

/-! ### Cancellation characterization of orthomodular lattices -/

/-- For any `Ortholattice`, the orthomodular law `a ≤ b → b = a ⊔ (aᶜ ⊓ b)` holds if and only if
`a ≤ b` and `aᶜ ⊓ b = ⊥` imply `a = b`. -/
theorem orthomodular_iff_eq_of_le_of_compl_inf_eq_bot {A : Type*} [Ortholattice A] :
    (∀ a b : A, a ≤ b → b = a ⊔ (aᶜ ⊓ b)) ↔
      (∀ a b : A, a ≤ b → aᶜ ⊓ b = ⊥ → a = b) := by
  constructor
  · intro hom a b hab hbot
    have hb := hom a b hab
    rw [hbot, sup_bot_eq] at hb
    exact hb.symm
  · intro heq a b hab
    let c : A := a ⊔ (aᶜ ⊓ b)
    have hcb : c ≤ b := sup_le hab inf_le_right
    have hbot : cᶜ ⊓ b = ⊥ := by
      refine le_bot_iff.mp ?_
      have h1 : cᶜ ⊓ b ≤ aᶜ ⊓ b := inf_le_inf_right b (Ortholattice.compl_anti le_sup_left)
      exact (le_inf inf_le_left (h1.trans le_sup_right)).trans (Ortholattice.compl_inf_eq_bot c).le
    exact (heq c b hcb hbot).symm

/-- Build a `ComplOrthomodularLattice` from an `Ortholattice` satisfying the cancellation condition
`a ≤ b → aᶜ ⊓ b = ⊥ → a = b`. -/
@[expose, instance_reducible]
def complOrthomodularLatticeOfEqOfLeOfComplInfEqBot {A : Type*} [inst : Ortholattice A]
    (hcanc : ∀ a b : A, a ≤ b → aᶜ ⊓ b = ⊥ → a = b) : ComplOrthomodularLattice A where
  __ := inst
  orthomodular {a b} hab := by
    rw [inf_comm]
    exact (orthomodular_iff_eq_of_le_of_compl_inf_eq_bot.mpr hcanc) a b hab

/-- Build a `ComplOrthomodularLattice` directly from a `ReducedOrtholattice` satisfying
`a ≤ b → aᶜ ⊓ b = ⊥ → a = b`. -/
@[expose, instance_reducible]
def ReducedOrtholattice.toComplOrthomodularLatticeOfEqOfLeOfComplInfEqBot {A : Type*}
    [ReducedOrtholattice A] (hcanc : ∀ a b : A, a ≤ b → aᶜ ⊓ b = ⊥ → a = b) :
    ComplOrthomodularLattice A :=
  let _ : Ortholattice A := ReducedOrtholattice.toOrtholattice
  complOrthomodularLatticeOfEqOfLeOfComplInfEqBot hcanc

/-- Build a `ReducedOrthomodularLattice` directly from a `ReducedOrtholattice` satisfying
`a ≤ b → aᶜ ⊓ b = ⊥ → a = b`. -/
@[expose, instance_reducible]
def ReducedOrtholattice.toReducedOrthomodularLatticeOfEqOfLeOfComplInfEqBot {A : Type*}
    [ReducedOrtholattice A] (hcanc : ∀ a b : A, a ≤ b → aᶜ ⊓ b = ⊥ → a = b) :
    ReducedOrthomodularLattice A :=
  let _ : ComplOrthomodularLattice A :=
    ReducedOrtholattice.toComplOrthomodularLatticeOfEqOfLeOfComplInfEqBot hcanc
  ReducedOrthomodularLattice.ofComplOrthomodularLattice

/-! ### Finite Hasse-diagram ortholattices -/

/-- The four-element diamond ortholattice $\mathrm{O}_{2 \times 2}$ with elements `0`, `a`, `-a`,
and `1`. -/
inductive LatticeO2x2 : Type
  /-- Least element `0`. -/ | bot
  /-- Left atom `a`. -/ | a
  /-- Right atom `-a`. -/ | aCompl
  /-- Greatest element `1`. -/ | top
  deriving DecidableEq

namespace LatticeO2x2

/-- Explicit four-element `Fintype` enumeration of `LatticeO2x2`. -/
instance instFintype : Fintype LatticeO2x2 where
  elems := ⟨([bot, a, aCompl, top] : List LatticeO2x2), by decide⟩
  complete x := by cases x <;> decide

/-- `LatticeO2x2` has exactly four elements. -/
@[simp] theorem card_eq_four : Fintype.card LatticeO2x2 = 4 := rfl

/-- Boolean decision procedure for the diamond partial order on `LatticeO2x2`. -/
@[expose] def leBool : LatticeO2x2 → LatticeO2x2 → Bool
  | .bot, _ | _, .top | .a, .a | .aCompl, .aCompl => true
  | _, _ => false

/-- `LatticeO2x2` is a `BooleanAlgebra` (and hence a distributive ortholattice and orthomodular
lattice). -/
instance instBooleanAlgebra : BooleanAlgebra LatticeO2x2 where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  sup x y := if leBool x y then y else if leBool y x then x else .top
  inf x y := if leBool x y then x else if leBool y x then y else .bot
  top := .top
  bot := .bot
  compl | .bot => .top | .a => .aCompl | .aCompl => .a | .top => .bot
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl
  inf_compl_le_bot x := by cases x <;> decide
  top_le_sup_compl x := by cases x <;> decide

/-- Decidability of `≤` on `LatticeO2x2`. -/
instance instDecidableLE : DecidableLE LatticeO2x2 :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- `EquationalBooleanAlgebra` instance on `LatticeO2x2`. -/
instance instEquationalBooleanAlgebra : EquationalBooleanAlgebra LatticeO2x2 :=
  EquationalBooleanAlgebra.ofBooleanAlgebra

/-- The middle elements `a` and `aCompl` of `LatticeO2x2` are incomparable. -/
theorem incomparable_a_aCompl : ¬ (a ≤ aCompl) ∧ ¬ (aCompl ≤ a) := by decide

end LatticeO2x2

/-- The six-element hexagon ortholattice $\mathrm{O}_6$ with chains `zero < b < a < one` and
`zero < negA < negB < one`. -/
inductive LatticeO6 : Type
  /-- Least element `0`. -/ | zero
  /-- Lower-left element `b`. -/ | b
  /-- Upper-left element `a`. -/ | a
  /-- Lower-right element `-a`. -/ | negA
  /-- Upper-right element `-b`. -/ | negB
  /-- Greatest element `1`. -/ | one
  deriving DecidableEq

namespace LatticeO6

/-- Explicit six-element `Fintype` enumeration of `LatticeO6`. -/
instance instFintype : Fintype LatticeO6 where
  elems := ⟨([zero, b, a, negA, negB, one] : List LatticeO6), by decide⟩
  complete x := by cases x <;> decide

/-- `LatticeO6` has exactly six elements. -/
@[simp] theorem card_eq_six : Fintype.card LatticeO6 = 6 := rfl

/-- Boolean decision procedure for the partial order on `LatticeO6`. -/
@[expose] def leBool : LatticeO6 → LatticeO6 → Bool
  | .zero, _ | _, .one => true
  | .b, .b | .b, .a | .a, .a => true
  | .negA, .negA | .negA, .negB | .negB, .negB => true
  | _, _ => false

/-- `LatticeO6` is an `Ortholattice`. -/
instance instOrtholattice : Ortholattice LatticeO6 where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  sup x y := if leBool x y then y else if leBool y x then x else .one
  inf x y := if leBool x y then x else if leBool y x then y else .zero
  top := .one
  bot := .zero
  compl
    | .zero => .one | .b => .negB | .a => .negA
    | .negA => .a | .negB => .b | .one => .zero
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl
  compl_compl x := by cases x <;> rfl
  compl_anti {x y} := by cases x <;> cases y <;> decide
  inf_compl_eq_bot x := by cases x <;> rfl
  sup_compl_eq_top x := by cases x <;> rfl

/-- Decidability of `≤` on `LatticeO6`. -/
instance instDecidableLE : DecidableLE LatticeO6 :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- `EquationalOrtholattice` instance on `LatticeO6`. -/
instance instEquationalOrtholattice : EquationalOrtholattice LatticeO6 :=
  EquationalOrtholattice.ofOrtholattice

/-- `ReducedOrtholattice` instance on `LatticeO6`. -/
instance instReducedOrtholattice : ReducedOrtholattice LatticeO6 :=
  ReducedOrtholattice.ofOrtholattice

/-- Order isomorphism identifying `LatticeO6` with `BenzeneO6` while preserving orthocomplements. -/
@[expose] def orderIsoBenzeneO6 : LatticeO6 ≃o BenzeneO6 where
  toFun
    | .zero => .bot | .b => .a | .a => .bCompl
    | .negA => .b | .negB => .aCompl | .one => .top
  invFun
    | .bot => .zero | .a => .b | .bCompl => .a
    | .b => .negA | .aCompl => .negB | .top => .one
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  map_rel_iff' {x y} := by
    change BenzeneO6.leBool _ _ = true ↔ leBool x y = true
    cases x <;> cases y <;> decide

/-- Pointwise evaluation of `orderIsoBenzeneO6`. -/
lemma orderIsoBenzeneO6_apply (x : LatticeO6) :
    orderIsoBenzeneO6 x = match x with
      | .zero => .bot | .b => .a | .a => .bCompl
      | .negA => .b | .negB => .aCompl | .one => .top := rfl

/-- `orderIsoBenzeneO6` intertwines orthocomplementation on `LatticeO6` and `BenzeneO6`. -/
@[simp]
theorem orderIsoBenzeneO6_compl (x : LatticeO6) :
    orderIsoBenzeneO6 xᶜ = (orderIsoBenzeneO6 x)ᶜ := by
  cases x <;> rfl

/-- Ortholattice isomorphism identifying `LatticeO6` with `BenzeneO6`. -/
@[expose] def ortholatticeEquivBenzeneO6 : OrtholatticeEquiv LatticeO6 BenzeneO6 :=
  ⟨orderIsoBenzeneO6, orderIsoBenzeneO6_compl⟩

/-- The underlying map of `ortholatticeEquivBenzeneO6` agrees with `orderIsoBenzeneO6`. -/
@[simp]
lemma coe_ortholatticeEquivBenzeneO6 (x : LatticeO6) :
    ortholatticeEquivBenzeneO6 x = orderIsoBenzeneO6 x := by rfl

/-- `LatticeO6` is not distributive (`a ⊓ (b ⊔ negA) = a ≠ b = (a ⊓ b) ⊔ (a ⊓ negA)`). -/
theorem not_distrib : ∃ x y z : LatticeO6, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) :=
  ⟨.a, .b, .negA, by decide⟩

/-- `LatticeO6` fails the orthomodular cancellation law on `b ≤ a`: `bᶜ ⊓ a = ⊥` while `b ≠ a`. -/
theorem not_orthomodular : ¬ ∀ x y : LatticeO6, x ≤ y → y = x ⊔ (xᶜ ⊓ y) := by
  intro hom
  have h := hom .b .a rfl
  nomatch h

/-- No `ComplOrthomodularLattice` structure extends `LatticeO6.instOrtholattice`. -/
theorem no_complOrthomodularLattice (inst : ComplOrthomodularLattice LatticeO6) :
    inst.toOrtholattice ≠ instOrtholattice := by
  rcases inst with @⟨ol, hom⟩
  dsimp only
  rintro rfl
  refine not_orthomodular fun x y hxy ↦ ?_
  rw [inf_comm]
  exact hom hxy

end LatticeO6

/-- The six-element Chinese-lantern orthomodular lattice $\mathrm{OML}_6$ ($\mathrm{MO}_2$) with a
four-element middle antichain `a`, `negA`, `b`, `negB`. -/
inductive LatticeOML6 : Type
  /-- Least element `0`. -/ | bot
  /-- First middle atom `a`. -/ | a
  /-- Orthocomplement `-a` of `a`. -/ | negA
  /-- Second middle atom `b`. -/ | b
  /-- Orthocomplement `-b` of `b`. -/ | negB
  /-- Greatest element `1`. -/ | top
  deriving DecidableEq

namespace LatticeOML6

/-- Explicit six-element `Fintype` enumeration of `LatticeOML6`. -/
instance instFintype : Fintype LatticeOML6 where
  elems := ⟨([bot, a, negA, b, negB, top] : List LatticeOML6), by decide⟩
  complete x := by cases x <;> decide

/-- `LatticeOML6` has exactly six elements. -/
@[simp] theorem card_eq_six : Fintype.card LatticeOML6 = 6 := rfl

/-- Boolean decision procedure for the partial order on `LatticeOML6`. -/
@[expose] def leBool : LatticeOML6 → LatticeOML6 → Bool
  | .bot, _ | _, .top => true
  | x, y => decide (x = y)

/-- `LatticeOML6` is an orthomodular lattice (`ComplOrthomodularLattice`). -/
instance instComplOrthomodularLattice : ComplOrthomodularLattice LatticeOML6 where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  sup x y := if leBool x y then y else if leBool y x then x else .top
  inf x y := if leBool x y then x else if leBool y x then y else .bot
  top := .top
  bot := .bot
  compl
    | .bot => .top | .a => .negA | .negA => .a
    | .b => .negB | .negB => .b | .top => .bot
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide
  compl_compl x := by cases x <;> rfl
  compl_anti {x y} := by cases x <;> cases y <;> decide
  inf_compl_eq_bot x := by cases x <;> decide
  sup_compl_eq_top x := by cases x <;> decide
  orthomodular {x y} := by cases x <;> cases y <;> decide

/-- Decidability of `≤` on `LatticeOML6`. -/
instance instDecidableLE : DecidableLE LatticeOML6 :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- `ReducedOrthomodularLattice` instance on `LatticeOML6`. -/
instance instReducedOrthomodularLattice : ReducedOrthomodularLattice LatticeOML6 :=
  ReducedOrthomodularLattice.ofComplOrthomodularLattice

/-- `LatticeOML6` is not distributive (`a ⊓ (b ⊔ negB) = a ≠ bot = (a ⊓ b) ⊔ (a ⊓ negB)`). -/
theorem not_distrib : ∃ x y z : LatticeOML6, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) :=
  ⟨.a, .b, .negB, by decide⟩

/-- No `DistribLattice` structure extends the lattice carrier of `LatticeOML6`. -/
theorem no_distribLattice (d : DistribLattice LatticeOML6) :
    d.toLattice ≠ instComplOrthomodularLattice.toLattice := by
  cases d with | @mk dlat dle =>
  dsimp only
  rintro rfl
  rcases not_distrib with ⟨x, y, z, hne⟩
  let dl : DistribLattice LatticeOML6 :=
    @DistribLattice.mk LatticeOML6 instComplOrthomodularLattice.toLattice dle
  exact hne (@inf_sup_left LatticeOML6 dl x y z)

end LatticeOML6

/-! ### Subsection 2.2: Orthomodular frames -/

/-- Hartonas's elementary class of orthomodular frames $\langle X; \preceq, \perp, \Omega \rangle$:
a bounded-above meet-semilattice equipped with a symmetric upward-persistent orthogonality relation
`ortho` and a meet-closed distinguished subset `omegaSet` containing `⊤` satisfying principal
orthogonal generation and the relational orthomodularity axiom. -/
class OrthomodularFrame (X : Type*) extends SemilatticeInf X, OrderTop X where
  /-- The orthogonality relation `⊥` on information states of `X`, stored as `Set (X × X)`. -/
  orthoSet : Set (X × X)
  /-- The distinguished subset `Ω ⊆ X` of principal-like information states. -/
  omegaSet : Set X
  /-- The inconsistent top state `ω = ⊤` belongs to `Ω`. -/
  top_mem_omegaSet : (⊤ : X) ∈ omegaSet
  /-- For each `x ∈ Ω`, `{y | (x, y) ∈ orthoSet}` is generated as the principal upset of some
  `z ∈ Ω` whose orthogonal set lies in the principal upset of `x`. -/
  exists_ortho_principal :
    ∀ ⦃x : X⦄, x ∈ omegaSet →
      ∃ z ∈ omegaSet, (∀ y : X, (x, y) ∈ orthoSet ↔ z ≤ y) ∧ (∀ u : X, (z, u) ∈ orthoSet → x ≤ u)
  /-- Relational orthomodularity axiom: if `x, y ∈ Ω`, `y ≤ x`, and every `z ≥ y` orthogonal to `x`
  equals `⊤`, then `x = y`. -/
  eq_of_le_of_forall_ortho_eq_top :
    ∀ ⦃x y : X⦄, x ∈ omegaSet → y ∈ omegaSet → y ≤ x →
      (∀ z : X, y ≤ z → (z, x) ∈ orthoSet → z = ⊤) → x = y
  /-- `⊤` is the unique information state orthogonal to itself. -/
  eq_top_of_ortho_self : ∀ ⦃x : X⦄, (x, x) ∈ orthoSet → x = ⊤
  /-- `Ω` is closed under binary meets `x ⊓ y`. -/
  inf_mem_omegaSet : ∀ ⦃x y : X⦄, x ∈ omegaSet → y ∈ omegaSet → x ⊓ y ∈ omegaSet
  /-- Every information state is orthogonal to `⊤`. -/
  ortho_top : ∀ x : X, (x, ⊤) ∈ orthoSet
  /-- Orthogonality is symmetric. -/
  ortho_symm : ∀ ⦃x y : X⦄, (x, y) ∈ orthoSet → (y, x) ∈ orthoSet
  /-- Orthogonality persists upward along `≤` in the first argument. -/
  ortho_mono_left : ∀ ⦃x y z : X⦄, (x, y) ∈ orthoSet → x ≤ z → (z, y) ∈ orthoSet

/-- Equivalence between the set-theoretic principal-upset formulation and the first-order
formulation of principal orthogonal generation on `Ω`. -/
theorem ortho_principal_set_iff_firstOrder {X : Type*} [Preorder X]
    (ortho : X → X → Prop) (omegaSet : Set X) (x : X) :
    (∃ z ∈ omegaSet, {y : X | ortho x y} = Set.Ici z ∧ {v : X | ortho z v} ⊆ Set.Ici x) ↔
      (∃ z ∈ omegaSet, (∀ y : X, ortho x y ↔ z ≤ y) ∧ (∀ u : X, ortho z u → x ≤ u)) := by
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  rw [Set.ext_iff, Set.subset_def]
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]

attribute [scoped simp] OrthomodularFrame.top_mem_omegaSet OrthomodularFrame.ortho_top

namespace OrthomodularFrame

/-- The orthogonality relation `x ⊥ y` on information states of an `OrthomodularFrame`. -/
abbrev ortho {X : Type*} [OrthomodularFrame X] (x y : X) : Prop := (x, y) ∈ orthoSet

/-- Membership in `orthoSet` coincides with `OrthomodularFrame.ortho`. -/
@[simp] lemma mem_orthoSet_iff {X : Type*} [OrthomodularFrame X] {x y : X} :
    (x, y) ∈ orthoSet ↔ ortho x y := Iff.rfl

variable {X : Type*} [OrthomodularFrame X]

/-- Symmetry of orthogonality as an equivalence `ortho x y ↔ ortho y x`. -/
theorem ortho_comm {x y : X} : ortho x y ↔ ortho y x :=
  ⟨fun h ↦ ortho_symm h, fun h ↦ ortho_symm h⟩

/-- `⊤` is orthogonal on the left to every state `x : X`. -/
@[simp] theorem top_ortho (x : X) : ortho ⊤ x := ortho_symm (ortho_top x)

/-- A state is orthogonal to itself if and only if it equals `⊤`. -/
@[simp] theorem ortho_self_iff {x : X} : ortho x x ↔ x = ⊤ :=
  ⟨fun h ↦ eq_top_of_ortho_self h, fun h ↦ h ▸ ortho_top ⊤⟩

/-- Orthogonality persists upward along `≤` in the second argument. -/
theorem ortho_mono_right {x y z : X} (hxy : ortho x y) (hyz : y ≤ z) : ortho x z :=
  ortho_symm (ortho_mono_left (ortho_symm hxy) hyz)

/-- Orthogonality is upward-persistent in both arguments simultaneously. -/
theorem ortho_mono {x₁ x₂ y₁ y₂ : X} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (h : ortho x₁ y₁) :
    ortho x₂ y₂ :=
  ortho_mono_right (ortho_mono_left h hx) hy

/-- Every state distinct from `⊤` fails to be orthogonal to at least one state (namely itself). -/
theorem exists_not_ortho_of_ne_top {x : X} (hx : x ≠ ⊤) : ∃ y : X, ¬ ortho x y :=
  ⟨x, fun h ↦ hx (eq_top_of_ortho_self h)⟩

/-- A state `x` is orthogonal to all states in `X` if and only if `x = ⊤`. -/
@[simp] theorem forall_ortho_iff_eq_top {x : X} : (∀ y : X, ortho x y) ↔ x = ⊤ :=
  ⟨fun h ↦ eq_top_of_ortho_self (h x), fun h y ↦ h ▸ top_ortho y⟩

/-- There exists a state not orthogonal to `x` if and only if `x ≠ ⊤`. -/
@[simp] theorem exists_not_ortho_iff_ne_top {x : X} : (∃ y : X, ¬ ortho x y) ↔ x ≠ ⊤ := by
  rw [← not_iff_not]; push Not; exact forall_ortho_iff_eq_top

/-- Uniqueness of any principal generator `z` of `{y : X | ortho x y}`. -/
theorem ortho_principal_unique {x z₁ z₂ : X}
    (hz₁ : ∀ y : X, ortho x y ↔ z₁ ≤ y) (hz₂ : ∀ y : X, ortho x y ↔ z₂ ≤ y) : z₁ = z₂ :=
  le_antisymm ((hz₁ z₂).mp ((hz₂ z₂).mpr le_rfl)) ((hz₂ z₁).mp ((hz₁ z₁).mpr le_rfl))

/-- Canonical principal orthogonal generator `x* ∈ Ω` of `{y : X | ortho x y}` for `x ∈ Ω`. -/
noncomputable def omegaCompl {x : X} (hx : x ∈ omegaSet) : X :=
  (exists_ortho_principal hx).choose

/-- For `x ∈ Ω`, `omegaCompl hx` belongs to `Ω`. -/
theorem omegaCompl_mem {x : X} (hx : x ∈ omegaSet) : omegaCompl hx ∈ omegaSet :=
  (exists_ortho_principal hx).choose_spec.1

/-- Fundamental Galois characterization of `omegaCompl hx`: `ortho x y ↔ omegaCompl hx ≤ y`. -/
theorem ortho_iff_omegaCompl_le {x : X} (hx : x ∈ omegaSet) {y : X} :
    ortho x y ↔ omegaCompl hx ≤ y :=
  (exists_ortho_principal hx).choose_spec.2.1 y

/-- Symmetric Galois characterization of `omegaCompl hy`: `ortho x y ↔ omegaCompl hy ≤ x`. -/
theorem ortho_iff_le_omegaCompl {x y : X} (hy : y ∈ omegaSet) :
    ortho x y ↔ omegaCompl hy ≤ x := by
  rw [ortho_comm, ortho_iff_omegaCompl_le hy]

/-- Any state `z` generating `{y : X | ortho x y}` as `Set.Ici z` equals `omegaCompl hx`. -/
theorem eq_omegaCompl_of_forall_ortho_iff {x z : X} (hx : x ∈ omegaSet)
    (hz : ∀ y : X, ortho x y ↔ z ≤ y) : z = omegaCompl hx :=
  ortho_principal_unique hz fun _ ↦ ortho_iff_omegaCompl_le hx

/-- Every `x ∈ Ω` is orthogonal to `omegaCompl hx`. -/
theorem ortho_self_omegaCompl {x : X} (hx : x ∈ omegaSet) : ortho x (omegaCompl hx) :=
  (ortho_iff_omegaCompl_le hx).mpr le_rfl

/-- `omegaCompl hx` is orthogonal to `x`. -/
theorem ortho_omegaCompl_self {x : X} (hx : x ∈ omegaSet) : ortho (omegaCompl hx) x :=
  ortho_symm (ortho_self_omegaCompl hx)

/-- Exact bidirectional characterization `{u : X | ortho (omegaCompl hx) u} = Set.Ici x`:
`ortho (omegaCompl hx) u ↔ x ≤ u`. -/
theorem ortho_omegaCompl_iff {x : X} (hx : x ∈ omegaSet) {u : X} :
    ortho (omegaCompl hx) u ↔ x ≤ u :=
  ⟨(exists_ortho_principal hx).choose_spec.2.2 u,
   fun hxu ↦ ortho_mono_right (ortho_omegaCompl_self hx) hxu⟩

/-- Set-level identity `{y : X | ortho x y} = Set.Ici (omegaCompl hx)` for `x ∈ Ω`. -/
theorem setOf_ortho_eq_Ici_omegaCompl {x : X} (hx : x ∈ omegaSet) :
    {y : X | ortho x y} = Set.Ici (omegaCompl hx) :=
  Set.ext fun _ ↦ ortho_iff_omegaCompl_le hx

/-- Set-level identity `{u : X | ortho (omegaCompl hx) u} = Set.Ici x` for `x ∈ Ω`. -/
theorem setOf_ortho_omegaCompl_eq_Ici {x : X} (hx : x ∈ omegaSet) :
    {u : X | ortho (omegaCompl hx) u} = Set.Ici x :=
  Set.ext fun _ ↦ ortho_omegaCompl_iff hx

/-- `omegaCompl` is involutive on `Ω`: `omegaCompl (omegaCompl_mem hx) = x`. -/
@[simp] theorem omegaCompl_omegaCompl {x : X} (hx : x ∈ omegaSet) :
    omegaCompl (omegaCompl_mem hx) = x :=
  (eq_omegaCompl_of_forall_ortho_iff (omegaCompl_mem hx) fun _ ↦ ortho_omegaCompl_iff hx).symm

/-- `omegaCompl` is antitone on `Ω`: `x ≤ y → omegaCompl hy ≤ omegaCompl hx`. -/
theorem omegaCompl_anti {x y : X} (hx : x ∈ omegaSet) (hy : y ∈ omegaSet) (hxy : x ≤ y) :
    omegaCompl hy ≤ omegaCompl hx :=
  (ortho_iff_omegaCompl_le hy).mp (ortho_mono_left (ortho_self_omegaCompl hx) hxy)

/-- `omegaCompl top_mem_omegaSet` is a global least element of any orthomodular frame `X`. -/
theorem omegaCompl_top_le (y : X) : omegaCompl (top_mem_omegaSet (X := X)) ≤ y :=
  (ortho_iff_omegaCompl_le top_mem_omegaSet).mp (top_ortho y)

/-- Any state lying simultaneously above `x ∈ Ω` and `omegaCompl hx` equals `⊤`. -/
theorem eq_top_of_le_of_omegaCompl_le {x w : X} (hx : x ∈ omegaSet)
    (hxw : x ≤ w) (hcw : omegaCompl hx ≤ w) : w = ⊤ :=
  eq_top_of_ortho_self (ortho_mono_left ((ortho_iff_omegaCompl_le hx).mpr hcw) hxw)

end OrthomodularFrame

/-- Canonical instantiation of `OrthomodularFrame` on the order dual `Aᵒᵈ` of any
`ComplOrthomodularLattice A` (identifying principal filters `↑a` with `OrderDual.toDual a` ordered
by reverse lattice order, with `ortho x y ↔ ofDual x ≤ (ofDual y)ᶜ` and `Ω = Set.univ`). -/
instance instOrthomodularFrameOrderDual {A : Type*} [ComplOrthomodularLattice A] :
    OrthomodularFrame Aᵒᵈ where
  orthoSet := {p : Aᵒᵈ × Aᵒᵈ | OrderDual.ofDual p.1 ≤ (OrderDual.ofDual p.2)ᶜ}
  omegaSet := Set.univ
  top_mem_omegaSet := Set.mem_univ _
  exists_ortho_principal {x} _ :=
    ⟨OrderDual.toDual (OrderDual.ofDual x)ᶜ, Set.mem_univ _,
      fun _ ↦ Ortholattice.le_compl_iff_le_compl,
      fun _ hu ↦ Ortholattice.compl_le_compl_iff.mp hu⟩
  eq_of_le_of_forall_ortho_eq_top {x y} _ _ hyx h := by
    let a : A := OrderDual.ofDual x
    let b : A := OrderDual.ofDual y
    have hbot : aᶜ ⊓ b = ⊥ :=
      congrArg OrderDual.ofDual (h (OrderDual.toDual (aᶜ ⊓ b)) inf_le_right inf_le_left)
    have heq : a = b :=
      (orthomodular_iff_eq_of_le_of_compl_inf_eq_bot.mp fun u v huv ↦ by
        rw [inf_comm]; exact ComplOrthomodularLattice.orthomodular huv) a b hyx hbot
    exact congrArg OrderDual.toDual heq
  eq_top_of_ortho_self {x} hxx :=
    congrArg OrderDual.toDual <|
      (inf_eq_left.mpr hxx).symm.trans (Ortholattice.inf_compl_eq_bot (OrderDual.ofDual x))
  inf_mem_omegaSet _ _ _ _ := Set.mem_univ _
  ortho_top x := by
    change OrderDual.ofDual x ≤ (⊥ : A)ᶜ
    rw [Ortholattice.compl_bot]
    exact le_top
  ortho_symm {_ _} hxy := Ortholattice.le_compl_iff_le_compl.mp hxy
  ortho_mono_left {_ _ _} hxy hxz := le_trans hxz hxy

/-! ### Orthogonal complements $U^\perp$ and $\perp$-stable subsets -/

section OrthoComplAndStable

variable {X : Type*} [OrthomodularFrame X]

/-- The orthogonal complement $U^\perp = \{x \in X : \forall y \in U, x \perp y\}$ of a subset
$U \subseteq X$ in an orthomodular frame. -/
@[expose] def orthoCompl (U : Set X) : Set X := {x : X | ∀ y ∈ U, OrthomodularFrame.ortho x y}

/-- Definitional unfolding of `orthoCompl`. -/
lemma orthoCompl_def (U : Set X) :
    orthoCompl U = {x : X | ∀ y ∈ U, OrthomodularFrame.ortho x y} := rfl
/-- Membership in `orthoCompl U`: `x ∈ orthoCompl U ↔ ∀ y ∈ U, OrthomodularFrame.ortho x y`. -/
@[simp, grind =] lemma mem_orthoCompl_iff {U : Set X} {x : X} :
    x ∈ orthoCompl U ↔ ∀ y ∈ U, OrthomodularFrame.ortho x y := Iff.rfl

/-- A subset $U \subseteq X$ of an orthomodular frame is $\perp$-stable if $U = U^{\perp\perp}$. -/
@[expose] def IsOrthoStable (U : Set X) : Prop := U = orthoCompl (orthoCompl U)

/-- Definitional unfolding of `IsOrthoStable`. -/
lemma isOrthoStable_def (U : Set X) : IsOrthoStable U = (U = orthoCompl (orthoCompl U)) := rfl
/-- Characterization of `IsOrthoStable U` as `U = orthoCompl (orthoCompl U)`. -/
@[simp, grind =] lemma isOrthoStable_iff {U : Set X} :
    IsOrthoStable U ↔ U = orthoCompl (orthoCompl U) := Iff.rfl

/-- `orthoCompl` reverses subset inclusion: `U ⊆ V → orthoCompl V ⊆ orthoCompl U`. -/
theorem orthoCompl_antitone {U V : Set X} (h : U ⊆ V) : orthoCompl V ⊆ orthoCompl U :=
  fun _ hx y hy ↦ hx y (h hy)

/-- Self-adjoint Galois connection of `orthoCompl` on `Set X`. -/
theorem subset_orthoCompl_iff_subset_orthoCompl {U V : Set X} :
    U ⊆ orthoCompl V ↔ V ⊆ orthoCompl U :=
  ⟨fun h _ hy _ hx ↦ OrthomodularFrame.ortho_symm (h hx _ hy),
   fun h _ hx _ hy ↦ OrthomodularFrame.ortho_symm (h hy _ hx)⟩

/-- Every subset `U : Set X` is contained in `orthoCompl (orthoCompl U)`. -/
theorem subset_orthoCompl_orthoCompl (U : Set X) : U ⊆ orthoCompl (orthoCompl U) :=
  subset_orthoCompl_iff_subset_orthoCompl.mp Set.Subset.rfl

/-- Triple orthogonal complement reduction: `(U^{\perp\perp})^\perp = U^\perp`. -/
@[simp] theorem orthoCompl_orthoCompl_orthoCompl (U : Set X) :
    orthoCompl (orthoCompl (orthoCompl U)) = orthoCompl U :=
  Set.Subset.antisymm (orthoCompl_antitone (subset_orthoCompl_orthoCompl U))
    (subset_orthoCompl_orthoCompl (orthoCompl U))

/-- Every orthogonal complement `orthoCompl U` is `⊥`-stable. -/
theorem isOrthoStable_orthoCompl (U : Set X) : IsOrthoStable (orthoCompl U) :=
  (orthoCompl_orthoCompl_orthoCompl U).symm

/-- `orthoCompl` converts binary unions into binary intersections. -/
@[simp] theorem orthoCompl_union (U V : Set X) :
    orthoCompl (U ∪ V) = orthoCompl U ∩ orthoCompl V := by
  ext x
  simp only [mem_orthoCompl_iff, Set.mem_union, Set.mem_inter_iff, or_imp, forall_and]

/-- `orthoCompl` converts arbitrary indexed unions into indexed intersections. -/
theorem orthoCompl_iUnion {ι : Sort*} (f : ι → Set X) :
    orthoCompl (⋃ i, f i) = ⋂ i, orthoCompl (f i) := by
  ext x
  simp only [mem_orthoCompl_iff, Set.mem_iUnion, Set.mem_iInter, forall_exists_index]
  exact ⟨fun h i y hy ↦ h y i hy, fun h y i hy ↦ h i y hy⟩

/-- The top state `⊤` belongs to `orthoCompl U` for every `U : Set X`. -/
theorem top_mem_orthoCompl (U : Set X) : (⊤ : X) ∈ orthoCompl U :=
  fun y _ ↦ OrthomodularFrame.top_ortho y

/-- Every `⊥`-stable subset `U : Set X` contains `⊤`. -/
theorem top_mem_of_isOrthoStable {U : Set X} (hU : IsOrthoStable U) : (⊤ : X) ∈ U :=
  hU.symm ▸ top_mem_orthoCompl (orthoCompl U)

/-- Whenever `(⊤ : X) ∈ U`, the intersection `U ∩ orthoCompl U` equals `{⊤}`. -/
theorem inter_orthoCompl_self {U : Set X} (hU : (⊤ : X) ∈ U) : U ∩ orthoCompl U = {⊤} := by
  ext x
  simp only [Set.mem_inter_iff, mem_orthoCompl_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxU, hxO⟩ ↦ OrthomodularFrame.eq_top_of_ortho_self (hxO x hxU),
    fun h ↦ h ▸ ⟨hU, fun y _ ↦ OrthomodularFrame.top_ortho y⟩⟩

/-- For every `⊥`-stable subset `U : Set X`, `U ∩ orthoCompl U = {⊤}`. -/
theorem inter_orthoCompl_self_of_isOrthoStable {U : Set X} (hU : IsOrthoStable U) :
    U ∩ orthoCompl U = {⊤} :=
  inter_orthoCompl_self (top_mem_of_isOrthoStable hU)

/-- Every orthogonal complement `orthoCompl U` is an upper set with respect to `≤`. -/
theorem isUpperSet_orthoCompl (U : Set X) : IsUpperSet (orthoCompl U) :=
  fun _ _ hxy hx z hz ↦ OrthomodularFrame.ortho_mono_left (hx z hz) hxy

/-- Every `⊥`-stable subset `U : Set X` is an upper set with respect to `≤`. -/
theorem isUpperSet_of_isOrthoStable {U : Set X} (hU : IsOrthoStable U) : IsUpperSet U :=
  hU.symm ▸ isUpperSet_orthoCompl (orthoCompl U)

/-- The intersection of two `⊥`-stable subsets is `⊥`-stable. -/
theorem isOrthoStable_inter {U V : Set X} (hU : IsOrthoStable U) (hV : IsOrthoStable V) :
    IsOrthoStable (U ∩ V) := by
  have heq : U ∩ V = orthoCompl (orthoCompl U ∪ orthoCompl V) := by
    rw [orthoCompl_union, ← hU, ← hV]
  exact heq ▸ isOrthoStable_orthoCompl (orthoCompl U ∪ orthoCompl V)

/-- Arbitrary intersections of `⊥`-stable subsets are `⊥`-stable. -/
theorem isOrthoStable_iInter {ι : Sort*} {f : ι → Set X} (hf : ∀ i, IsOrthoStable (f i)) :
    IsOrthoStable (⋂ i, f i) := by
  have heq : (⋂ i, f i) = orthoCompl (⋃ i, orthoCompl (f i)) := by
    rw [orthoCompl_iUnion]; exact Set.iInter_congr fun i ↦ hf i
  exact heq ▸ isOrthoStable_orthoCompl _

/-- The orthogonal complement of a principal upset `Set.Ici x` equals `{z : X | ortho z x}`. -/
theorem orthoCompl_Ici (x : X) :
    orthoCompl (Set.Ici x) = {z : X | OrthomodularFrame.ortho z x} := by
  ext z
  simp only [mem_orthoCompl_iff, Set.mem_Ici, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h x le_rfl, fun h y hxy ↦ OrthomodularFrame.ortho_mono_right h hxy⟩

/-- For `x ∈ Ω`, `orthoCompl (Set.Ici x)` equals the principal upset `Set.Ici (omegaCompl hx)`. -/
theorem orthoCompl_Ici_of_mem_omegaSet {x : X} (hx : x ∈ OrthomodularFrame.omegaSet) :
    orthoCompl (Set.Ici x) = Set.Ici (OrthomodularFrame.omegaCompl hx) := by
  ext z
  rw [orthoCompl_Ici, Set.mem_ofPred_eq, Set.mem_Ici, OrthomodularFrame.ortho_comm]
  exact OrthomodularFrame.ortho_iff_omegaCompl_le hx

/-- For every `x ∈ Ω`, the principal upset `Set.Ici x` is `⊥`-stable. -/
theorem isOrthoStable_Ici_of_mem_omegaSet {x : X} (hx : x ∈ OrthomodularFrame.omegaSet) :
    IsOrthoStable (Set.Ici x) := by
  rw [isOrthoStable_iff, orthoCompl_Ici_of_mem_omegaSet hx,
    orthoCompl_Ici_of_mem_omegaSet (OrthomodularFrame.omegaCompl_mem hx),
    OrthomodularFrame.omegaCompl_omegaCompl]

/-- The orthogonal complement of the empty set is `Set.univ`. -/
@[simp] theorem orthoCompl_empty : orthoCompl (∅ : Set X) = Set.univ := by ext; simp

/-- The orthogonal complement of `Set.univ` is `{⊤}`. -/
@[simp] theorem orthoCompl_univ : orthoCompl (Set.univ : Set X) = {⊤} := by
  ext x
  simp only [mem_orthoCompl_iff, Set.mem_univ, forall_const, Set.mem_singleton_iff,
    OrthomodularFrame.forall_ortho_iff_eq_top]

/-- The orthogonal complement of `{⊤}` is `Set.univ`. -/
@[simp] theorem orthoCompl_singleton_top : orthoCompl ({⊤} : Set X) = Set.univ := by ext; simp

/-- The singleton `{⊤}` is `⊥`-stable in every orthomodular frame. -/
theorem isOrthoStable_singleton_top : IsOrthoStable ({⊤} : Set X) := by
  rw [isOrthoStable_iff, orthoCompl_singleton_top, orthoCompl_univ]

/-- The whole carrier `Set.univ` is `⊥`-stable in every orthomodular frame. -/
theorem isOrthoStable_univ : IsOrthoStable (Set.univ : Set X) := by
  rw [isOrthoStable_iff, orthoCompl_univ, orthoCompl_singleton_top]

end OrthoComplAndStable

/-- The subtype of all `⊥`-stable subsets of an orthomodular frame `X`. -/
abbrev OrthoStableSet (X : Type*) [OrthomodularFrame X] : Type _ :=
  {U : Set X // IsOrthoStable U}

/-- For any orthomodular frame `X`, the collection `OrthoStableSet X` of `⊥`-stable subsets forms
a `ReducedOrtholattice` under `∩`, `orthoCompl`, and `{⊤}`. -/
instance instReducedOrtholatticeOrthoStableSet {X : Type*} [OrthomodularFrame X] :
    ReducedOrtholattice (OrthoStableSet X) where
  __ := (inferInstance : PartialOrder (OrthoStableSet X))
  inf U V := ⟨U.1 ∩ V.1, isOrthoStable_inter U.2 V.2⟩
  bot := ⟨{⊤}, isOrthoStable_singleton_top⟩
  compl U := ⟨orthoCompl U.1, isOrthoStable_orthoCompl U.1⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  bot_le U := Set.singleton_subset_iff.mpr (top_mem_of_isOrthoStable U.2)
  inf_compl_eq_bot U := Subtype.ext (inter_orthoCompl_self_of_isOrthoStable U.2)
  compl_anti h := orthoCompl_antitone h
  eq_compl_compl U := Subtype.ext U.2

end Papers.arxiv_2208_07430
