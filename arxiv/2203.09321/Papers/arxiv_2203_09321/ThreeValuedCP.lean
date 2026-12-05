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
import Mathlib.Logic.Function.Basic

/-!
# Three-Valued Conditional Calculus and Three-Valued Mem-Basic Forms

This module formalizes the conditional-logic foundations of Section 7 and
the Conclusions of Papuc and Ponse,
*Non-commutative propositional logic with short-circuited biconditional and NAND*
(`arXiv:2203.09321`).

## Main definitions

* `Papers.arxiv_2203_09321.CPUTerm` and `Papers.arxiv_2203_09321.ClosedCPUTerm`: conditional
  terms over $\{\mathsf{T}, \mathsf{F}, \mathsf{U}, \triangleleft \cdot \triangleright\}$
  ($C_A^{\mathsf{U}}$).
* `Papers.arxiv_2203_09321.CPMemUProv`: equational derivability in
  $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$, extending $\mathrm{CP}_{\mathit{mem}}$ with the
  `(CP-U)` axiom: $x \triangleleft \mathsf{U} \triangleright y = \mathsf{U}$.
* `Papers.arxiv_2203_09321.BasicFormU` and `Papers.arxiv_2203_09321.IsMemBasicFormU`:
  three-valued basic forms and mem-basic forms $\mathrm{MBF}_A^{\mathsf{U}}$.
* `Papers.arxiv_2203_09321.mbfU` and `Papers.arxiv_2203_09321.MemValCongU`: normalization
  to $\mathrm{MBF}_A^{\mathsf{U}}$ and three-valued memorising valuation congruence.
* `Papers.arxiv_2203_09321.MixedUTerm` and `Papers.arxiv_2203_09321.CPMemMixedUProv`:
  $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}(\neg, \land_\ell, \lor_\ell)$.

## Main results

* `Papers.arxiv_2203_09321.cpMemU_duality`: duality principle for
  $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$ with $\mathsf{U}^{\mathrm{d}} = \mathsf{U}$.
* `Papers.arxiv_2203_09321.exists_memBasicFormU_cpMemU`: every $P \in C_A^{\mathsf{U}}$ is
  provably equal in $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$ to some
  $Q \in \mathrm{MBF}_A^{\mathsf{U}}$ (Section 8 / Conclusions).
* `Papers.arxiv_2203_09321.cpMemUProv_iff_memValCongU`: soundness and completeness of
  $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$ with respect to `MemValCongU`.
* `Papers.arxiv_2203_09321.cpMemMixedUProv_iff_mbfMixedU_asClosed`: open-term completeness of
  $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}(\neg, \land_\ell, \lor_\ell)$.
-/

public section

namespace Papers.arxiv_2203_09321

universe u v w

/-! ### Three-Valued Conditional Terms and $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$ -/

/-- Terms over the three-valued conditional signature
$\{\mathsf{T}, \mathsf{F}, \mathsf{U}, \triangleleft \cdot \triangleright\}$ with atoms `A`
and variables `V`. -/
inductive CPUTerm (A : Type u) (V : Type v) : Type max u v
  | tr : CPUTerm A V
  | fa : CPUTerm A V
  | und : CPUTerm A V
  | atom : A → CPUTerm A V
  | var : V → CPUTerm A V
  | cond : CPUTerm A V → CPUTerm A V → CPUTerm A V → CPUTerm A V
  deriving DecidableEq

/-- Closed three-valued conditional terms $C_A^{\mathsf{U}}$ over atoms `A`. -/
abbrev ClosedCPUTerm (A : Type u) : Type u := CPUTerm A PEmpty.{1}

/-- Simultaneous substitution of variables in a `CPUTerm`. -/
@[expose] def CPUTerm.subst {A : Type u} {V : Type v} {W : Type w}
    (σ : V → CPUTerm A W) : CPUTerm A V → CPUTerm A W
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => .atom a
  | .var x => σ x
  | .cond p q r => .cond (p.subst σ) (q.subst σ) (r.subst σ)

/-- Dual of a `CPUTerm` (Section 7): swaps $\mathsf{T}$ and $\mathsf{F}$, leaves $\mathsf{U}$
fixed ($\mathsf{U}^{\mathrm{d}} = \mathsf{U}$), and reverses the branches of conditionals. -/
@[expose] def CPUTerm.dual {A : Type u} {V : Type v} : CPUTerm A V → CPUTerm A V
  | .tr => .fa
  | .fa => .tr
  | .und => .und
  | .atom a => .atom a
  | .var x => .var x
  | .cond p q r => .cond r.dual q.dual p.dual

/-- `CPUTerm.dual` is an involution. -/
@[simp] theorem CPUTerm.dual_dual {A : Type u} {V : Type v} (t : CPUTerm A V) :
    t.dual.dual = t := by
  induction t with
  | tr | fa | und | atom _ | var _ => rfl
  | cond _ _ _ ih₁ ih₂ ih₃ => simp [CPUTerm.dual, ih₁, ih₂, ih₃]

/-- Equational derivability in $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$, extending
$\mathrm{CP}_{\mathit{mem}}$ with axiom `(CP-U)`:
$x \triangleleft \mathsf{U} \triangleright y = \mathsf{U}$. -/
inductive CPMemUProv {A : Type u} {V : Type v} : CPUTerm A V → CPUTerm A V → Prop
  | cp1 (x y : CPUTerm A V) : CPMemUProv (.cond x .tr y) x
  | cp2 (x y : CPUTerm A V) : CPMemUProv (.cond x .fa y) y
  | cp3 (x : CPUTerm A V) : CPMemUProv (.cond .tr x .fa) x
  | cp4 (x y z u w : CPUTerm A V) :
      CPMemUProv (.cond x (.cond y z u) w) (.cond (.cond x y w) z (.cond x u w))
  | cpmem (x y z u v w : CPUTerm A V) :
      CPMemUProv (.cond x y (.cond z u (.cond v y w))) (.cond x y (.cond z u w))
  | cpU (x y : CPUTerm A V) : CPMemUProv (.cond x .und y) .und
  | refl (x : CPUTerm A V) : CPMemUProv x x
  | symm {x y : CPUTerm A V} : CPMemUProv x y → CPMemUProv y x
  | trans {x y z : CPUTerm A V} : CPMemUProv x y → CPMemUProv y z → CPMemUProv x z
  | cond_congr {x₁ x₂ y₁ y₂ z₁ z₂ : CPUTerm A V} :
      CPMemUProv x₁ x₂ → CPMemUProv y₁ y₂ → CPMemUProv z₁ z₂ →
      CPMemUProv (.cond x₁ y₁ z₁) (.cond x₂ y₂ z₂)

/-- Substitution admissibility for $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$. -/
theorem CPMemUProv.subst {A : Type u} {V : Type v} {W : Type w}
    (σ : V → CPUTerm A W) {s t : CPUTerm A V} (h : CPMemUProv s t) :
    CPMemUProv (s.subst σ) (t.subst σ) := by
  induction h with
  | cp1 => exact .cp1 _ _
  | cp2 => exact .cp2 _ _
  | cp3 => exact .cp3 _
  | cp4 => exact .cp4 _ _ _ _ _
  | cpmem => exact .cpmem _ _ _ _ _ _
  | cpU => exact .cpU _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₁ ih₂ ih₃

private theorem cpMemU_cond_neg {A : Type u} {V : Type v} (a b c : CPUTerm A V) :
    CPMemUProv (.cond a (.cond .fa b .tr) c) (.cond c b a) :=
  .trans (.cp4 a .fa b .tr c) (.cond_congr (.cp2 a c) (.refl b) (.cp1 a c))

private theorem cpMemU_dual_axiom {A : Type u} {V : Type v} (x y z u v w : CPUTerm A V) :
    CPMemUProv (.cond (.cond (.cond w y v) u z) y x) (.cond (.cond w u z) y x) := by
  have h1 : CPMemUProv (.cond (.cond (.cond w y v) u z) y x)
      (.cond x (.cond .fa y .tr)
        (.cond z (.cond .fa u .tr) (.cond v (.cond .fa y .tr) w))) :=
    .trans (.symm (cpMemU_cond_neg x y _)) <|
    .cond_congr (.refl x) (.refl _) <|
    .trans (.symm (cpMemU_cond_neg z u _)) <|
    .cond_congr (.refl z) (.refl _) (.symm (cpMemU_cond_neg v y w))
  have h2 : CPMemUProv
      (.cond x (.cond .fa y .tr)
        (.cond z (.cond .fa u .tr) (.cond v (.cond .fa y .tr) w)))
      (.cond x (.cond .fa y .tr) (.cond z (.cond .fa u .tr) w)) :=
    .cpmem x (.cond .fa y .tr) z (.cond .fa u .tr) v w
  have h3 : CPMemUProv (.cond x (.cond .fa y .tr) (.cond z (.cond .fa u .tr) w))
      (.cond (.cond w u z) y x) :=
    .trans (.cond_congr (.refl x) (.refl _) (cpMemU_cond_neg z u w))
      (cpMemU_cond_neg x y (.cond w u z))
  exact .trans h1 (.trans h2 h3)

private theorem cpMemU_dual_of_cpMemU {A : Type u} {V : Type v} {s t : CPUTerm A V}
    (h : CPMemUProv s t) : CPMemUProv s.dual t.dual := by
  induction h with
  | cp1 x y => exact .cp2 y.dual x.dual
  | cp2 x y => exact .cp1 y.dual x.dual
  | cp3 x => exact .cp3 x.dual
  | cp4 x y z u w => exact .cp4 w.dual u.dual z.dual y.dual x.dual
  | cpmem x y z u v w => exact cpMemU_dual_axiom x.dual y.dual z.dual u.dual v.dual w.dual
  | cpU x y => exact .cpU y.dual x.dual
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₃ ih₂ ih₁

/-- Duality principle for $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$ (Section 7): with
$\mathsf{U}^{\mathrm{d}} = \mathsf{U}$,
$\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}} \vdash s = t \iff
\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}} \vdash s^{\mathrm{d}} = t^{\mathrm{d}}$. -/
theorem cpMemU_duality {A : Type u} {V : Type v} {s t : CPUTerm A V} :
    CPMemUProv s t ↔ CPMemUProv s.dual t.dual :=
  ⟨cpMemU_dual_of_cpMemU, fun h ↦ by
    simpa [CPUTerm.dual_dual] using cpMemU_dual_of_cpMemU h⟩

private theorem cpMemU_con2 {A : Type u} {V : Type v} (x y z u : CPUTerm A V) :
    CPMemUProv (.cond x y (.cond z y u)) (.cond x y u) :=
  .trans (.cond_congr (.refl x) (.refl y) (.symm (.cp2 z (.cond z y u)))) <|
  .trans (.cpmem x y z .fa z u) (.cond_congr (.refl x) (.refl y) (.cp2 z u))

private theorem cpMemU_con1 {A : Type u} {V : Type v} (x y z u : CPUTerm A V) :
    CPMemUProv (.cond (.cond x y z) y u) (.cond x y u) := by
  rw [cpMemU_duality]
  exact cpMemU_con2 u.dual y.dual z.dual x.dual

/-! ### Three-Valued Basic Forms and Mem-Basic Forms $\mathrm{MBF}_A^{\mathsf{U}}$ -/

/-- Three-valued basic forms over atoms `A`: leaves are $\mathsf{T}$, $\mathsf{F}$, $\mathsf{U}$,
and internal nodes branch on atoms $a \in A$. -/
inductive BasicFormU (A : Type u) : Type u
  | tr : BasicFormU A
  | fa : BasicFormU A
  | und : BasicFormU A
  | cond : BasicFormU A → A → BasicFormU A → BasicFormU A
  deriving DecidableEq

/-- Embedding a `BasicFormU` as a closed three-valued conditional term. -/
@[expose] def BasicFormU.toCPUTerm {A : Type u} : BasicFormU A → ClosedCPUTerm A
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .cond p a q => .cond p.toCPUTerm (.atom a) q.toCPUTerm

/-- Atom occurrence predicate on `BasicFormU`. -/
@[expose] def BasicFormU.occurs {A : Type u} (a : A) : BasicFormU A → Prop
  | .tr => False
  | .fa => False
  | .und => False
  | .cond p b q => b = a ∨ p.occurs a ∨ q.occurs a

/-- Atom occurrence in a conditional `BasicFormU`. -/
theorem BasicFormU.occurs_cond {A : Type u} (a b : A) (p q : BasicFormU A) :
    (BasicFormU.cond p b q).occurs a ↔ b = a ∨ p.occurs a ∨ q.occurs a := Iff.rfl

/-- Size of a `BasicFormU` (number of constructors). -/
@[expose] def BasicFormU.size {A : Type u} : BasicFormU A → Nat
  | .tr => 1
  | .fa => 1
  | .und => 1
  | .cond p _ q => p.size + q.size + 1

/-- Three-valued mem-basic forms $\mathrm{MBF}_A^{\mathsf{U}}$ (Section 7): basic forms over
$\{\mathsf{T}, \mathsf{F}, \mathsf{U}\}$ in which no atom occurs more than once along any
root-to-leaf path. -/
inductive IsMemBasicFormU {A : Type u} : BasicFormU A → Prop
  | tr : IsMemBasicFormU .tr
  | fa : IsMemBasicFormU .fa
  | und : IsMemBasicFormU .und
  | cond {p q : BasicFormU A} (a : A) :
      IsMemBasicFormU p → IsMemBasicFormU q → ¬p.occurs a → ¬q.occurs a →
      IsMemBasicFormU (.cond p a q)

/-- Leaf substitution on `BasicFormU`: replaces $\mathsf{T}$ with `p`, $\mathsf{F}$ with `r`,
and preserves $\mathsf{U}$. -/
@[expose] def BasicFormU.leafSubst {A : Type u} :
    BasicFormU A → BasicFormU A → BasicFormU A → BasicFormU A
  | .tr, p, _ => p
  | .fa, _, r => r
  | .und, _, _ => .und
  | .cond q₁ a q₂, p, r => .cond (q₁.leafSubst p r) a (q₂.leafSubst p r)

private theorem BasicFormU.leafSubst_tr_fa {A : Type u} (q : BasicFormU A) :
    q.leafSubst .tr .fa = q := by
  induction q with
  | tr | fa | und => rfl
  | cond _ _ _ ih₁ ih₂ => simp [BasicFormU.leafSubst, ih₁, ih₂]

private theorem BasicFormU.leafSubst_assoc {A : Type u}
    (z y u x w : BasicFormU A) :
    (z.leafSubst y u).leafSubst x w = z.leafSubst (y.leafSubst x w) (u.leafSubst x w) := by
  induction z with
  | tr | fa | und => rfl
  | cond _ _ _ ih₁ ih₂ => simp [BasicFormU.leafSubst, ih₁, ih₂]

/-- Three-valued basic-form normalization $\mathit{bf}^{\mathsf{U}} : C_A^{\mathsf{U}} \to
\mathrm{BF}_A^{\mathsf{U}}$. -/
@[expose] def bfU {A : Type u} : ClosedCPUTerm A → BasicFormU A
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => .cond .tr a .fa
  | .var x => PEmpty.elim x
  | .cond p q r => (bfU q).leafSubst (bfU p) (bfU r)

private theorem cpMemU_leafSubst {A : Type u} (q p r : BasicFormU A) :
    CPMemUProv (.cond p.toCPUTerm q.toCPUTerm r.toCPUTerm) (q.leafSubst p r).toCPUTerm := by
  induction q with
  | tr => exact .cp1 _ _
  | fa => exact .cp2 _ _
  | und => exact .cpU _ _
  | cond q₁ a q₂ ih₁ ih₂ =>
    exact .trans (.cp4 p.toCPUTerm q₁.toCPUTerm (.atom a) q₂.toCPUTerm r.toCPUTerm)
      (.cond_congr ih₁ (.refl _) ih₂)

private theorem cpMemU_bfU {A : Type u} (p : ClosedCPUTerm A) :
    CPMemUProv p (bfU p).toCPUTerm := by
  induction p with
  | tr | fa | und => exact .refl _
  | atom a => exact .symm (.cp3 (.atom a))
  | var x => exact PEmpty.elim x
  | cond p q r ihp ihq ihr =>
    exact .trans (.cond_congr ihp ihq ihr) (cpMemU_leafSubst (bfU q) (bfU p) (bfU r))

/-- Left-$a$-reduction on `BasicFormU`. -/
@[expose] def BasicFormU.leftRed {A : Type u} [DecidableEq A] (a : A) :
    BasicFormU A → BasicFormU A
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .cond p b q => if b = a then p.leftRed a else .cond (p.leftRed a) b (q.leftRed a)

/-- Right-$a$-reduction on `BasicFormU`. -/
@[expose] def BasicFormU.rightRed {A : Type u} [DecidableEq A] (a : A) :
    BasicFormU A → BasicFormU A
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .cond p b q => if b = a then q.rightRed a else .cond (p.rightRed a) b (q.rightRed a)

private theorem BasicFormU.size_leftRed_le {A : Type u} [DecidableEq A] (a : A)
    (b : BasicFormU A) : (b.leftRed a).size ≤ b.size := by
  induction b with
  | tr | fa | und => exact Nat.le_refl _
  | cond p c q ihp ihq =>
    simp only [BasicFormU.leftRed, BasicFormU.size]
    split
    · omega
    · simp only [BasicFormU.size]; omega

private theorem BasicFormU.size_rightRed_le {A : Type u} [DecidableEq A] (a : A)
    (b : BasicFormU A) : (b.rightRed a).size ≤ b.size := by
  induction b with
  | tr | fa | und => exact Nat.le_refl _
  | cond p c q ihp ihq =>
    simp only [BasicFormU.rightRed, BasicFormU.size]
    split
    · omega
    · simp only [BasicFormU.size]; omega

/-- Mem-basic form reduction $\mathit{mf}^{\mathsf{U}} : \mathrm{BF}_A^{\mathsf{U}} \to
\mathrm{BF}_A^{\mathsf{U}}$. -/
@[expose] def BasicFormU.mf {A : Type u} [DecidableEq A] : BasicFormU A → BasicFormU A
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .cond p a q => .cond (p.leftRed a).mf a (q.rightRed a).mf
termination_by b => b.size
decreasing_by
  · have := BasicFormU.size_leftRed_le a p; simp only [BasicFormU.size]; omega
  · have := BasicFormU.size_rightRed_le a q; simp only [BasicFormU.size]; omega

/-- $\mathit{mf}^{\mathsf{U}}(\mathsf{T}) = \mathsf{T}$. -/
@[simp] theorem BasicFormU.mf_tr {A : Type u} [DecidableEq A] :
    (BasicFormU.tr (A := A)).mf = .tr := by rw [BasicFormU.mf]

/-- $\mathit{mf}^{\mathsf{U}}(\mathsf{F}) = \mathsf{F}$. -/
@[simp] theorem BasicFormU.mf_fa {A : Type u} [DecidableEq A] :
    (BasicFormU.fa (A := A)).mf = .fa := by rw [BasicFormU.mf]

/-- $\mathit{mf}^{\mathsf{U}}(\mathsf{U}) = \mathsf{U}$. -/
@[simp] theorem BasicFormU.mf_und {A : Type u} [DecidableEq A] :
    (BasicFormU.und (A := A)).mf = .und := by rw [BasicFormU.mf]

/-- $\mathit{mf}^{\mathsf{U}}(P \triangleleft a \triangleright Q) =
\mathit{mf}^{\mathsf{U}}(\ell_a(P)) \triangleleft a \triangleright
\mathit{mf}^{\mathsf{U}}(r_a(Q))$. -/
@[simp] theorem BasicFormU.mf_cond {A : Type u} [DecidableEq A]
    (p : BasicFormU A) (a : A) (q : BasicFormU A) :
    (BasicFormU.cond p a q).mf = .cond (p.leftRed a).mf a (q.rightRed a).mf := by
  rw [BasicFormU.mf]

/-- Three-valued mem-basic form normalization $\mathit{mbf}^{\mathsf{U}} :
C_A^{\mathsf{U}} \to \mathrm{BF}_A^{\mathsf{U}}$. -/
@[expose] def mbfU {A : Type u} [DecidableEq A] (p : ClosedCPUTerm A) : BasicFormU A :=
  (bfU p).mf

private theorem BasicFormU.not_occurs_leftRed {A : Type u} [DecidableEq A]
    (a : A) (b : BasicFormU A) : ¬(b.leftRed a).occurs a := by
  induction b with
  | tr | fa | und => exact id
  | cond p c q ihp ihq =>
    simp only [BasicFormU.leftRed]
    split
    · exact ihp
    · rename_i hne
      simp only [BasicFormU.occurs, not_or]
      exact ⟨hne, ihp, ihq⟩

private theorem BasicFormU.not_occurs_rightRed {A : Type u} [DecidableEq A]
    (a : A) (b : BasicFormU A) : ¬(b.rightRed a).occurs a := by
  induction b with
  | tr | fa | und => exact id
  | cond p c q ihp ihq =>
    simp only [BasicFormU.rightRed]
    split
    · exact ihq
    · rename_i hne
      simp only [BasicFormU.occurs, not_or]
      exact ⟨hne, ihp, ihq⟩

private theorem BasicFormU.occurs_of_occurs_leftRed {A : Type u} [DecidableEq A]
    {a c : A} {b : BasicFormU A} (h : (b.leftRed a).occurs c) : b.occurs c := by
  induction b with
  | tr | fa | und => exact h
  | cond p d q ihp ihq =>
    simp only [BasicFormU.leftRed] at h
    split at h
    · exact Or.inr (Or.inl (ihp h))
    · rcases h with rfl | hp | hq
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ihp hp))
      · exact Or.inr (Or.inr (ihq hq))

private theorem BasicFormU.occurs_of_occurs_rightRed {A : Type u} [DecidableEq A]
    {a c : A} {b : BasicFormU A} (h : (b.rightRed a).occurs c) : b.occurs c := by
  induction b with
  | tr | fa | und => exact h
  | cond p d q ihp ihq =>
    simp only [BasicFormU.rightRed] at h
    split at h
    · exact Or.inr (Or.inr (ihq h))
    · rcases h with rfl | hp | hq
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ihp hp))
      · exact Or.inr (Or.inr (ihq hq))

private theorem BasicFormU.occurs_of_occurs_mf {A : Type u} [DecidableEq A]
    {c : A} (b : BasicFormU A) (h : b.mf.occurs c) : b.occurs c := by
  match b with
  | .tr => simpa using h
  | .fa => simpa using h
  | .und => simpa using h
  | .cond p a q =>
    rw [BasicFormU.mf_cond] at h
    rcases h with rfl | hp | hq
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (BasicFormU.occurs_of_occurs_leftRed
        (BasicFormU.occurs_of_occurs_mf (p.leftRed a) hp)))
    · exact Or.inr (Or.inr (BasicFormU.occurs_of_occurs_rightRed
        (BasicFormU.occurs_of_occurs_mf (q.rightRed a) hq)))
termination_by b.size
decreasing_by
  · have := BasicFormU.size_leftRed_le a p; simp only [BasicFormU.size]; omega
  · have := BasicFormU.size_rightRed_le a q; simp only [BasicFormU.size]; omega

/-- For every `BasicFormU`, `b.mf` is a three-valued mem-basic form. -/
theorem BasicFormU.isMemBasicFormU_mf {A : Type u} [DecidableEq A] (b : BasicFormU A) :
    IsMemBasicFormU b.mf := by
  match b with
  | .tr => rw [BasicFormU.mf_tr]; exact .tr
  | .fa => rw [BasicFormU.mf_fa]; exact .fa
  | .und => rw [BasicFormU.mf_und]; exact .und
  | .cond p a q =>
    rw [BasicFormU.mf_cond]
    refine .cond a (BasicFormU.isMemBasicFormU_mf (p.leftRed a))
      (BasicFormU.isMemBasicFormU_mf (q.rightRed a)) ?_ ?_
    · intro h
      exact BasicFormU.not_occurs_leftRed a p (BasicFormU.occurs_of_occurs_mf (p.leftRed a) h)
    · intro h
      exact BasicFormU.not_occurs_rightRed a q (BasicFormU.occurs_of_occurs_mf (q.rightRed a) h)
termination_by b.size
decreasing_by
  · have := BasicFormU.size_leftRed_le a p; simp only [BasicFormU.size]; omega
  · have := BasicFormU.size_rightRed_le a q; simp only [BasicFormU.size]; omega

/-- For every $P \in C_A^{\mathsf{U}}$, $\mathit{mbf}^{\mathsf{U}}(P) \in
\mathrm{MBF}_A^{\mathsf{U}}$. -/
theorem isMemBasicFormU_mbfU {A : Type u} [DecidableEq A] (p : ClosedCPUTerm A) :
    IsMemBasicFormU (mbfU p) :=
  (bfU p).isMemBasicFormU_mf

private theorem BasicFormU.leftRed_of_not_occurs {A : Type u} [DecidableEq A]
    {a : A} {b : BasicFormU A} (h : ¬b.occurs a) : b.leftRed a = b := by
  induction b with
  | tr | fa | und => rfl
  | cond p c q ihp ihq =>
    simp only [BasicFormU.occurs, not_or] at h
    simp only [BasicFormU.leftRed, h.1, ↓reduceIte, ihp h.2.1, ihq h.2.2]

private theorem BasicFormU.rightRed_of_not_occurs {A : Type u} [DecidableEq A]
    {a : A} {b : BasicFormU A} (h : ¬b.occurs a) : b.rightRed a = b := by
  induction b with
  | tr | fa | und => rfl
  | cond p c q ihp ihq =>
    simp only [BasicFormU.occurs, not_or] at h
    simp only [BasicFormU.rightRed, h.1, ↓reduceIte, ihp h.2.1, ihq h.2.2]

/-- Every three-valued mem-basic form is a fixed point of $\mathit{mf}^{\mathsf{U}}$. -/
theorem BasicFormU.mf_of_isMemBasicFormU {A : Type u} [DecidableEq A]
    {b : BasicFormU A} (hb : IsMemBasicFormU b) : b.mf = b := by
  induction hb with
  | tr => exact BasicFormU.mf_tr
  | fa => exact BasicFormU.mf_fa
  | und => exact BasicFormU.mf_und
  | cond a _ _ hna_p hna_q ihp ihq =>
    rw [BasicFormU.mf_cond, BasicFormU.leftRed_of_not_occurs hna_p,
      BasicFormU.rightRed_of_not_occurs hna_q, ihp, ihq]

/-- Three-valued memorising valuation congruence on $C_A^{\mathsf{U}}$. -/
def MemValCongU {A : Type u} [DecidableEq A] (p q : ClosedCPUTerm A) : Prop :=
  mbfU p = mbfU q

/-- Characterization of `MemValCongU`. -/
theorem memValCongU_iff {A : Type u} [DecidableEq A] {p q : ClosedCPUTerm A} :
    MemValCongU p q ↔ mbfU p = mbfU q := Iff.rfl

/-! ### Completeness of $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$ -/

private theorem cpMemU_push_right {A : Type u} {V : Type v} (x y z u w : CPUTerm A V) :
    CPMemUProv (.cond x y (.cond (.cond x y z) u (.cond x y w)))
      (.cond x y (.cond z u w)) := by
  have h1 : CPMemUProv (.cond x y (.cond (.cond x y z) u (.cond x y w)))
      (.cond x y (.cond (.cond x y z) u w)) :=
    .cpmem x y (.cond x y z) u x w
  have h2 : CPMemUProv (.cond x y (.cond (.cond x y z) u w))
      (.cond x y (.cond z u w)) :=
    .trans (.cond_congr (.refl x) (.refl y) (.symm (cpMemU_cond_neg w u (.cond x y z)))) <|
    .trans (.cpmem x y w (.cond .fa u .tr) x z) <|
    .cond_congr (.refl x) (.refl y) (cpMemU_cond_neg w u z)
  exact .trans h1 h2

private theorem cpMemU_rightRed {A : Type u} [DecidableEq A]
    (x : ClosedCPUTerm A) (a : A) (q : BasicFormU A) :
    CPMemUProv (.cond x (.atom a) q.toCPUTerm)
      (.cond x (.atom a) (q.rightRed a).toCPUTerm) := by
  induction q with
  | tr | fa | und => exact .refl _
  | cond q₁ b q₂ ih₁ ih₂ =>
    simp only [BasicFormU.rightRed]
    split
    · rename_i hba
      subst hba
      exact .trans (cpMemU_con2 x (.atom b) q₁.toCPUTerm q₂.toCPUTerm) ih₂
    · exact .trans (.symm (cpMemU_push_right x (.atom a) q₁.toCPUTerm (.atom b) q₂.toCPUTerm)) <|
        .trans (.cond_congr (.refl x) (.refl (.atom a))
          (.cond_congr ih₁ (.refl (.atom b)) ih₂))
          (cpMemU_push_right x (.atom a) (q₁.rightRed a).toCPUTerm
            (.atom b) (q₂.rightRed a).toCPUTerm)

private theorem cpMemU_push_left {A : Type u} {V : Type v} (x y z u w : CPUTerm A V) :
    CPMemUProv (.cond (.cond (.cond z y x) u (.cond w y x)) y x)
      (.cond (.cond z u w) y x) := by
  rw [cpMemU_duality]
  exact cpMemU_push_right x.dual y.dual w.dual u.dual z.dual

private theorem cpMemU_leftRed {A : Type u} [DecidableEq A]
    (p : BasicFormU A) (a : A) (x : ClosedCPUTerm A) :
    CPMemUProv (.cond p.toCPUTerm (.atom a) x)
      (.cond (p.leftRed a).toCPUTerm (.atom a) x) := by
  induction p with
  | tr | fa | und => exact .refl _
  | cond p₁ b p₂ ih₁ ih₂ =>
    simp only [BasicFormU.leftRed]
    split
    · rename_i hba
      subst hba
      exact .trans (cpMemU_con1 p₁.toCPUTerm (.atom b) p₂.toCPUTerm x) ih₁
    · exact .trans (.symm (cpMemU_push_left x (.atom a) p₁.toCPUTerm (.atom b) p₂.toCPUTerm)) <|
        .trans (.cond_congr (.cond_congr ih₁ (.refl (.atom b)) ih₂)
          (.refl (.atom a)) (.refl x))
          (cpMemU_push_left x (.atom a) (p₁.leftRed a).toCPUTerm
            (.atom b) (p₂.leftRed a).toCPUTerm)

/-- Every `BasicFormU` is $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$-provably equal to
$\mathit{mf}^{\mathsf{U}}(b)$. -/
theorem cpMemUProv_mf {A : Type u} [DecidableEq A] (b : BasicFormU A) :
    CPMemUProv b.toCPUTerm b.mf.toCPUTerm := by
  match b with
  | .tr => rw [BasicFormU.mf_tr]; exact .refl _
  | .fa => rw [BasicFormU.mf_fa]; exact .refl _
  | .und => rw [BasicFormU.mf_und]; exact .refl _
  | .cond p a q =>
    rw [BasicFormU.mf_cond]
    exact .trans (cpMemU_leftRed p a q.toCPUTerm) <|
      .trans (cpMemU_rightRed (p.leftRed a).toCPUTerm a q) <|
      .cond_congr (cpMemUProv_mf (p.leftRed a)) (.refl _) (cpMemUProv_mf (q.rightRed a))
termination_by b.size
decreasing_by
  · have := BasicFormU.size_leftRed_le a p; simp only [BasicFormU.size]; omega
  · have := BasicFormU.size_rightRed_le a q; simp only [BasicFormU.size]; omega

/-- Every closed three-valued conditional term $P \in C_A^{\mathsf{U}}$ is
$\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$-provably equal to $\mathit{mbf}^{\mathsf{U}}(P)$. -/
theorem cpMemUProv_mbfU {A : Type u} [DecidableEq A] (p : ClosedCPUTerm A) :
    CPMemUProv p (mbfU p).toCPUTerm :=
  .trans (cpMemU_bfU p) (cpMemUProv_mf (bfU p))

/-- Conclusions: for every $P \in C_A^{\mathsf{U}}$, there exists
$Q \in \mathrm{MBF}_A^{\mathsf{U}}$ such that
$\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}} \vdash P = Q$. -/
theorem exists_memBasicFormU_cpMemU {A : Type u} (p : ClosedCPUTerm A) :
    ∃ q : BasicFormU A, IsMemBasicFormU q ∧ CPMemUProv p q.toCPUTerm := by
  classical
  exact ⟨mbfU p, isMemBasicFormU_mbfU p, cpMemUProv_mbfU p⟩

/-! #### Partial-environment semantics for soundness of $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$ -/

private def mfEnvU {A : Type u} [DecidableEq A] (ρ : A → Option Bool) :
    BasicFormU A → BasicFormU A
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .cond p a q =>
    match ρ a with
    | some true => mfEnvU ρ p
    | some false => mfEnvU ρ q
    | none =>
      .cond (mfEnvU (Function.update ρ a (some true)) p) a
        (mfEnvU (Function.update ρ a (some false)) q)

private def substEnvU {A : Type u} [DecidableEq A] (ρ : A → Option Bool)
    (b : BasicFormU A) (fT fF : (A → Option Bool) → BasicFormU A) : BasicFormU A :=
  match b with
  | .tr => fT ρ
  | .fa => fF ρ
  | .und => .und
  | .cond p a q =>
    .cond (substEnvU (Function.update ρ a (some true)) p fT fF) a
      (substEnvU (Function.update ρ a (some false)) q fT fF)

private theorem mfEnvU_leftRed {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (a : A) (ha : ρ a = some true) (b : BasicFormU A) :
    mfEnvU ρ (b.leftRed a) = mfEnvU ρ b := by
  induction b generalizing ρ with
  | tr | fa | und => rfl
  | cond p c q ihp ihq =>
    simp only [BasicFormU.leftRed]
    split
    · rename_i hca
      subst hca
      simp only [mfEnvU, ha]
      exact ihp ρ ha
    · rename_i hne
      simp only [mfEnvU]
      cases hρc : ρ c with
      | none =>
        dsimp only
        congr 1
        · apply ihp; rw [Function.update_of_ne (Ne.symm hne)]; exact ha
        · apply ihq; rw [Function.update_of_ne (Ne.symm hne)]; exact ha
      | some v =>
        cases v with
        | true => exact ihp ρ ha
        | false => exact ihq ρ ha

private theorem mfEnvU_rightRed {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (a : A) (ha : ρ a = some false) (b : BasicFormU A) :
    mfEnvU ρ (b.rightRed a) = mfEnvU ρ b := by
  induction b generalizing ρ with
  | tr | fa | und => rfl
  | cond p c q ihp ihq =>
    simp only [BasicFormU.rightRed]
    split
    · rename_i hca
      subst hca
      simp only [mfEnvU, ha]
      exact ihq ρ ha
    · rename_i hne
      simp only [mfEnvU]
      cases hρc : ρ c with
      | none =>
        dsimp only
        congr 1
        · apply ihp; rw [Function.update_of_ne (Ne.symm hne)]; exact ha
        · apply ihq; rw [Function.update_of_ne (Ne.symm hne)]; exact ha
      | some v =>
        cases v with
        | true => exact ihp ρ ha
        | false => exact ihq ρ ha

private theorem mfEnvU_mf {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (b : BasicFormU A) :
    mfEnvU ρ b.mf = mfEnvU ρ b := by
  match b with
  | .tr => rw [BasicFormU.mf_tr]
  | .fa => rw [BasicFormU.mf_fa]
  | .und => rw [BasicFormU.mf_und]
  | .cond p a q =>
    rw [BasicFormU.mf_cond]
    simp only [mfEnvU]
    cases hρa : ρ a with
    | none =>
      dsimp only
      congr 1
      · rw [mfEnvU_mf _ (p.leftRed a),
          mfEnvU_leftRed _ a (Function.update_self a (some true) ρ)]
      · rw [mfEnvU_mf _ (q.rightRed a),
          mfEnvU_rightRed _ a (Function.update_self a (some false) ρ)]
    | some v =>
      cases v with
      | true =>
        rw [mfEnvU_mf _ (p.leftRed a), mfEnvU_leftRed ρ a hρa]
      | false =>
        rw [mfEnvU_mf _ (q.rightRed a), mfEnvU_rightRed ρ a hρa]
termination_by b.size
decreasing_by
  all_goals first
    | (have := BasicFormU.size_leftRed_le a p; simp only [BasicFormU.size]; omega)
    | (have := BasicFormU.size_rightRed_le a q; simp only [BasicFormU.size]; omega)

private theorem mfEnvU_empty {A : Type u} [DecidableEq A] (b : BasicFormU A) :
    mfEnvU (fun _ ↦ none) b = b.mf := by
  rw [← mfEnvU_mf]
  have h : ∀ (m : BasicFormU A), IsMemBasicFormU m →
      ∀ (ρ : A → Option Bool), (∀ a, m.occurs a → ρ a = none) → mfEnvU ρ m = m := by
    intro m hm
    induction hm with
    | tr | fa | und => intro _ _; rfl
    | cond a _ _ hna_p hna_q ihp ihq =>
      intro ρ hρ
      have hρa : ρ a = none := hρ a (Or.inl rfl)
      simp only [mfEnvU, hρa]
      congr 1
      · apply ihp
        intro c hc
        have hca : c ≠ a := fun h ↦ hna_p (h ▸ hc)
        rw [Function.update_of_ne hca]
        exact hρ c (Or.inr (Or.inl hc))
      · apply ihq
        intro c hc
        have hca : c ≠ a := fun h ↦ hna_q (h ▸ hc)
        rw [Function.update_of_ne hca]
        exact hρ c (Or.inr (Or.inr hc))
  exact h b.mf b.isMemBasicFormU_mf (fun _ ↦ none) (fun _ _ ↦ rfl)

private theorem mfEnvU_leafSubst {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (q p r : BasicFormU A) :
    mfEnvU ρ (q.leafSubst p r) =
      substEnvU ρ (mfEnvU ρ q) (fun ρ' ↦ mfEnvU ρ' p) (fun ρ' ↦ mfEnvU ρ' r) := by
  induction q generalizing ρ with
  | tr | fa | und => rfl
  | cond q₁ a q₂ ih₁ ih₂ =>
    simp only [BasicFormU.leafSubst, mfEnvU]
    cases hρa : ρ a with
    | none =>
      simp only [substEnvU]
      rw [ih₁, ih₂]
    | some v =>
      cases v with
      | true => exact ih₁ ρ
      | false => exact ih₂ ρ

private def EnvExtendsU {A : Type u} (ρ₁ ρ₂ : A → Option Bool) : Prop :=
  ∀ a v, ρ₁ a = some v → ρ₂ a = some v

private theorem envExtendsU_update_none {A : Type u} [DecidableEq A]
    {ρ : A → Option Bool} {a : A} (ha : ρ a = none) (v : Bool) :
    EnvExtendsU ρ (Function.update ρ a (some v)) := by
  intro c w hc
  have hca : c ≠ a := by rintro rfl; simp [ha] at hc
  rw [Function.update_of_ne hca, hc]

private theorem envExtendsU_trans {A : Type u} {ρ₁ ρ₂ ρ₃ : A → Option Bool}
    (h₁ : EnvExtendsU ρ₁ ρ₂) (h₂ : EnvExtendsU ρ₂ ρ₃) : EnvExtendsU ρ₁ ρ₃ :=
  fun a v h ↦ h₂ a v (h₁ a v h)

private theorem mfEnvU_eq_fa_of_extends {A : Type u} [DecidableEq A]
    {ρ₁ ρ₂ : A → Option Bool} (hext : EnvExtendsU ρ₁ ρ₂) {b : BasicFormU A}
    (h : mfEnvU ρ₁ b = .fa) : mfEnvU ρ₂ b = .fa := by
  induction b generalizing ρ₁ ρ₂ with
  | tr => cases h
  | fa => rfl
  | und => cases h
  | cond p a q ihp ihq =>
    simp only [mfEnvU] at h
    cases hρa : ρ₁ a with
    | none => simp [hρa] at h
    | some v =>
      have hρ₂a : ρ₂ a = some v := hext a v hρa
      simp only [mfEnvU, hρ₂a]
      cases v with
      | true => exact ihp hext (by simpa [hρa] using h)
      | false => exact ihq hext (by simpa [hρa] using h)

private theorem mfEnvU_isMemBasicFormU_and_fresh {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (b : BasicFormU A) :
    IsMemBasicFormU (mfEnvU ρ b) ∧ ∀ a, (mfEnvU ρ b).occurs a → ρ a = none := by
  induction b generalizing ρ with
  | tr => exact ⟨.tr, fun _ h ↦ False.elim h⟩
  | fa => exact ⟨.fa, fun _ h ↦ False.elim h⟩
  | und => exact ⟨.und, fun _ h ↦ False.elim h⟩
  | cond p a q ihp ihq =>
    simp only [mfEnvU]
    cases hρa : ρ a with
    | none =>
      have hp := ihp (Function.update ρ a (some true))
      have hq := ihq (Function.update ρ a (some false))
      refine ⟨.cond a hp.1 hq.1 ?_ ?_, ?_⟩
      · intro ha; have := hp.2 a ha; simp at this
      · intro ha; have := hq.2 a ha; simp at this
      · intro c hc
        rcases hc with rfl | hcp | hcq
        · exact hρa
        · have hc' := hp.2 c hcp
          by_cases hca : c = a
          · subst hca; simp at hc'
          · rwa [Function.update_of_ne hca] at hc'
        · have hc' := hq.2 c hcq
          by_cases hca : c = a
          · subst hca; simp at hc'
          · rwa [Function.update_of_ne hca] at hc'
    | some v =>
      cases v with
      | true => exact ihp ρ
      | false => exact ihq ρ

private theorem substEnvU_congr_of_env {A : Type u} [DecidableEq A]
    {ρ : A → Option Bool} {b : BasicFormU A}
    (hmbf : IsMemBasicFormU b) (hb : ∀ a, b.occurs a → ρ a = none)
    {fT₁ fT₂ fF₁ fF₂ : (A → Option Bool) → BasicFormU A}
    (hT : ∀ ρ', EnvExtendsU ρ ρ' → fT₁ ρ' = fT₂ ρ')
    (hF : ∀ ρ', EnvExtendsU ρ ρ' → fF₁ ρ' = fF₂ ρ') :
    substEnvU ρ b fT₁ fF₁ = substEnvU ρ b fT₂ fF₂ := by
  induction hmbf generalizing ρ with
  | tr => exact hT ρ (fun _ _ h ↦ h)
  | fa => exact hF ρ (fun _ _ h ↦ h)
  | und => rfl
  | cond a _ _ hna_p hna_q ihp ihq =>
    have hρa : ρ a = none := hb a (Or.inl rfl)
    simp only [substEnvU]
    congr 1
    · refine ihp ?_ ?_ ?_
      · intro c hc
        have hca : c ≠ a := fun h ↦ hna_p (h ▸ hc)
        rw [Function.update_of_ne hca]
        exact hb c (Or.inr (Or.inl hc))
      · intro ρ' h'; exact hT ρ' (envExtendsU_trans (envExtendsU_update_none hρa true) h')
      · intro ρ' h'; exact hF ρ' (envExtendsU_trans (envExtendsU_update_none hρa true) h')
    · refine ihq ?_ ?_ ?_
      · intro c hc
        have hca : c ≠ a := fun h ↦ hna_q (h ▸ hc)
        rw [Function.update_of_ne hca]
        exact hb c (Or.inr (Or.inr hc))
      · intro ρ' h'; exact hT ρ' (envExtendsU_trans (envExtendsU_update_none hρa false) h')
      · intro ρ' h'; exact hF ρ' (envExtendsU_trans (envExtendsU_update_none hρa false) h')

private theorem substEnvU_mfEnvU_fa_congr {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (by_ : BasicFormU A)
    (fT fF₁ fF₂ : (A → Option Bool) → BasicFormU A)
    (hF : ∀ ρ', EnvExtendsU ρ ρ' → mfEnvU ρ' by_ = .fa → fF₁ ρ' = fF₂ ρ') :
    substEnvU ρ (mfEnvU ρ by_) fT fF₁ = substEnvU ρ (mfEnvU ρ by_) fT fF₂ := by
  induction by_ generalizing ρ with
  | tr => rfl
  | fa => exact hF ρ (fun _ _ h ↦ h) rfl
  | und => rfl
  | cond p a q ihp ihq =>
    simp only [mfEnvU]
    cases hρa : ρ a with
    | none =>
      simp only [substEnvU]
      congr 1
      · refine ihp (Function.update ρ a (some true)) fun ρ' hρ' hp ↦ ?_
        have hρ'a : ρ' a = some true := hρ' a true (Function.update_self a (some true) ρ)
        refine hF ρ' (envExtendsU_trans (envExtendsU_update_none hρa true) hρ') ?_
        simp only [mfEnvU, hρ'a, hp]
      · refine ihq (Function.update ρ a (some false)) fun ρ' hρ' hq ↦ ?_
        have hρ'a : ρ' a = some false := hρ' a false (Function.update_self a (some false) ρ)
        refine hF ρ' (envExtendsU_trans (envExtendsU_update_none hρa false) hρ') ?_
        simp only [mfEnvU, hρ'a, hq]
    | some v =>
      cases v with
      | true =>
        refine ihp ρ fun ρ' hρ' hp ↦ hF ρ' hρ' ?_
        simp only [mfEnvU, hρ' a true hρa, hp]
      | false =>
        refine ihq ρ fun ρ' hρ' hq ↦ hF ρ' hρ' ?_
        simp only [mfEnvU, hρ' a false hρa, hq]

private theorem mfEnvU_cpmem_aux {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (by_ bx bz bu bv bw : BasicFormU A) :
    substEnvU ρ (mfEnvU ρ by_) (fun ρ' ↦ mfEnvU ρ' bx)
      (fun ρ' ↦ substEnvU ρ' (mfEnvU ρ' bu) (fun ρ'' ↦ mfEnvU ρ'' bz)
        (fun ρ'' ↦ substEnvU ρ'' (mfEnvU ρ'' by_) (fun ρ''' ↦ mfEnvU ρ''' bv)
          (fun ρ''' ↦ mfEnvU ρ''' bw))) =
    substEnvU ρ (mfEnvU ρ by_) (fun ρ' ↦ mfEnvU ρ' bx)
      (fun ρ' ↦ substEnvU ρ' (mfEnvU ρ' bu) (fun ρ'' ↦ mfEnvU ρ'' bz)
        (fun ρ'' ↦ mfEnvU ρ'' bw)) := by
  refine substEnvU_mfEnvU_fa_congr ρ by_ _ _ _ fun ρ' _ hfa ↦ ?_
  have hbu := mfEnvU_isMemBasicFormU_and_fresh ρ' bu
  refine substEnvU_congr_of_env hbu.1 hbu.2 (fun _ _ ↦ rfl) fun ρ'' hρ'' ↦ ?_
  rw [mfEnvU_eq_fa_of_extends hρ'' hfa]
  rfl

/-- Soundness of $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$ with respect to `MemValCongU`. -/
theorem memValCongU_of_cpMemUProv {A : Type u} [DecidableEq A]
    {p q : ClosedCPUTerm A} (h : CPMemUProv p q) : MemValCongU p q := by
  rw [memValCongU_iff]
  simp only [mbfU]
  rw [← mfEnvU_empty, ← mfEnvU_empty]
  have hall : ∀ (ρ : A → Option Bool), mfEnvU ρ (bfU p) = mfEnvU ρ (bfU q) := by
    induction h with
    | cp1 _ _ => intro _; rfl
    | cp2 _ _ => intro _; rfl
    | cp3 _ => intro _; simp only [bfU, BasicFormU.leafSubst_tr_fa]
    | cp4 x y z u w =>
      intro ρ
      simp only [bfU, BasicFormU.leafSubst_assoc]
    | cpmem x y z u v w =>
      intro ρ
      simp only [bfU, mfEnvU_leafSubst]
      exact mfEnvU_cpmem_aux ρ (bfU y) (bfU x) (bfU z) (bfU u) (bfU v) (bfU w)
    | cpU _ _ => intro _; rfl
    | refl => intro _; rfl
    | symm _ ih => intro ρ; exact (ih ρ).symm
    | trans _ _ ih₁ ih₂ => intro ρ; exact (ih₁ ρ).trans (ih₂ ρ)
    | cond_congr _ _ _ ih₁ ih₂ ih₃ =>
      intro ρ
      simp only [bfU, mfEnvU_leafSubst]
      rw [ih₂ ρ]
      have h1 : (fun ρ' ↦ mfEnvU ρ' (bfU _)) = (fun ρ' ↦ mfEnvU ρ' (bfU _)) := funext ih₁
      have h3 : (fun ρ' ↦ mfEnvU ρ' (bfU _)) = (fun ρ' ↦ mfEnvU ρ' (bfU _)) := funext ih₃
      rw [h1, h3]
  exact hall (fun _ ↦ none)

/-- Soundness and completeness of $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}$: for all
$P, Q \in C_A^{\mathsf{U}}$, $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}} \vdash P = Q \iff
\mathit{mbf}^{\mathsf{U}}(P) = \mathit{mbf}^{\mathsf{U}}(Q)$. -/
theorem cpMemUProv_iff_memValCongU {A : Type u} [DecidableEq A] (p q : ClosedCPUTerm A) :
    CPMemUProv p q ↔ MemValCongU p q := by
  constructor
  · exact memValCongU_of_cpMemUProv
  · intro h
    have hp := cpMemUProv_mbfU p
    have hq := cpMemUProv_mbfU q
    rw [memValCongU_iff] at h
    rw [h] at hp
    exact .trans hp (.symm hq)

/-! ### $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}(\neg, \land_\ell, \lor_\ell)$ -/

/-- Three-valued mixed terms over
$\{\mathsf{T}, \mathsf{F}, \mathsf{U}, \triangleleft \cdot \triangleright, \neg, \land_\ell,
\lor_\ell\}$. -/
inductive MixedUTerm (A : Type u) (V : Type v) : Type max u v
  | tr : MixedUTerm A V
  | fa : MixedUTerm A V
  | und : MixedUTerm A V
  | atom : A → MixedUTerm A V
  | var : V → MixedUTerm A V
  | cond : MixedUTerm A V → MixedUTerm A V → MixedUTerm A V → MixedUTerm A V
  | neg : MixedUTerm A V → MixedUTerm A V
  | land : MixedUTerm A V → MixedUTerm A V → MixedUTerm A V
  | lor : MixedUTerm A V → MixedUTerm A V → MixedUTerm A V
  deriving DecidableEq

/-- Closed three-valued mixed terms over atoms `A`. -/
abbrev ClosedMixedUTerm (A : Type u) : Type u := MixedUTerm A PEmpty.{1}

/-- Embedding `CPUTerm` into `MixedUTerm`. -/
@[expose] def CPUTerm.toMixedU {A : Type u} {V : Type v} : CPUTerm A V → MixedUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => .atom a
  | .var x => .var x
  | .cond p q r => .cond p.toMixedU q.toMixedU r.toMixedU

/-- Eliminating $\neg, \land_\ell, \lor_\ell$ into `CPUTerm` via `(Neg)`, `(And)`, `(Or)`. -/
@[expose] def MixedUTerm.toCPU {A : Type u} {V : Type v} : MixedUTerm A V → CPUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => .atom a
  | .var x => .var x
  | .cond p q r => .cond p.toCPU q.toCPU r.toCPU
  | .neg p => .cond .fa p.toCPU .tr
  | .land p q => .cond q.toCPU p.toCPU .fa
  | .lor p q => .cond .fa (.cond (.cond .fa q.toCPU .tr) (.cond .fa p.toCPU .tr) .fa) .tr

/-- `toCPU` is a left inverse to `CPUTerm.toMixedU`. -/
@[simp] theorem CPUTerm.toCPU_toMixedU {A : Type u} {V : Type v} (p : CPUTerm A V) :
    p.toMixedU.toCPU = p := by
  induction p with
  | tr | fa | und | atom _ | var _ => rfl
  | cond _ _ _ ih₁ ih₂ ih₃ => simp [CPUTerm.toMixedU, MixedUTerm.toCPU, ih₁, ih₂, ih₃]

/-- Equational derivability in $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}(\neg, \land_\ell,
\lor_\ell)$. -/
inductive CPMemMixedUProv {A : Type u} {V : Type v} :
    MixedUTerm A V → MixedUTerm A V → Prop
  | cp1 (x y : MixedUTerm A V) : CPMemMixedUProv (.cond x .tr y) x
  | cp2 (x y : MixedUTerm A V) : CPMemMixedUProv (.cond x .fa y) y
  | cp3 (x : MixedUTerm A V) : CPMemMixedUProv (.cond .tr x .fa) x
  | cp4 (x y z u w : MixedUTerm A V) :
      CPMemMixedUProv (.cond x (.cond y z u) w) (.cond (.cond x y w) z (.cond x u w))
  | cpmem (x y z u v w : MixedUTerm A V) :
      CPMemMixedUProv (.cond x y (.cond z u (.cond v y w))) (.cond x y (.cond z u w))
  | cpU (x y : MixedUTerm A V) : CPMemMixedUProv (.cond x .und y) .und
  | negDef (x : MixedUTerm A V) : CPMemMixedUProv (.neg x) (.cond .fa x .tr)
  | andDef (x y : MixedUTerm A V) : CPMemMixedUProv (.land x y) (.cond y x .fa)
  | orDef (x y : MixedUTerm A V) :
      CPMemMixedUProv (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | refl (x : MixedUTerm A V) : CPMemMixedUProv x x
  | symm {x y : MixedUTerm A V} : CPMemMixedUProv x y → CPMemMixedUProv y x
  | trans {x y z : MixedUTerm A V} :
      CPMemMixedUProv x y → CPMemMixedUProv y z → CPMemMixedUProv x z
  | cond_congr {x₁ x₂ y₁ y₂ z₁ z₂ : MixedUTerm A V} :
      CPMemMixedUProv x₁ x₂ → CPMemMixedUProv y₁ y₂ → CPMemMixedUProv z₁ z₂ →
      CPMemMixedUProv (.cond x₁ y₁ z₁) (.cond x₂ y₂ z₂)
  | neg_congr {x₁ x₂ : MixedUTerm A V} :
      CPMemMixedUProv x₁ x₂ → CPMemMixedUProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : MixedUTerm A V} :
      CPMemMixedUProv x₁ x₂ → CPMemMixedUProv y₁ y₂ →
      CPMemMixedUProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : MixedUTerm A V} :
      CPMemMixedUProv x₁ x₂ → CPMemMixedUProv y₁ y₂ →
      CPMemMixedUProv (.lor x₁ y₁) (.lor x₂ y₂)

/-- Lifting `CPMemUProv` into `CPMemMixedUProv`. -/
theorem CPMemUProv.toMixedU {A : Type u} {V : Type v} {s t : CPUTerm A V}
    (h : CPMemUProv s t) : CPMemMixedUProv s.toMixedU t.toMixedU := by
  induction h with
  | cp1 => exact .cp1 _ _
  | cp2 => exact .cp2 _ _
  | cp3 => exact .cp3 _
  | cp4 => exact .cp4 _ _ _ _ _
  | cpmem => exact .cpmem _ _ _ _ _ _
  | cpU => exact .cpU _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₁ ih₂ ih₃

private theorem cpMemMixedU_eq_toCPU {A : Type u} {V : Type v} (p : MixedUTerm A V) :
    CPMemMixedUProv p p.toCPU.toMixedU := by
  induction p with
  | tr | fa | und | atom _ | var _ => exact .refl _
  | cond _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₁ ih₂ ih₃
  | neg _ ih => exact .trans (.negDef _) (.cond_congr (.refl _) ih (.refl _))
  | land _ _ ih₁ ih₂ => exact .trans (.andDef _ _) (.cond_congr ih₂ ih₁ (.refl _))
  | lor p q ih₁ ih₂ =>
    exact .trans (.orDef p q) <|
      .trans (.negDef _) <|
      .cond_congr (.refl _)
        (.trans (.andDef _ _)
          (.cond_congr (.trans (.negDef _) (.cond_congr (.refl _) ih₂ (.refl _)))
            (.trans (.negDef _) (.cond_congr (.refl _) ih₁ (.refl _))) (.refl _)))
        (.refl _)

private theorem cpMemU_of_cpMemMixedU {A : Type u} {V : Type v} {s t : MixedUTerm A V}
    (h : CPMemMixedUProv s t) : CPMemUProv s.toCPU t.toCPU := by
  induction h with
  | cp1 => exact .cp1 _ _
  | cp2 => exact .cp2 _ _
  | cp3 => exact .cp3 _
  | cp4 => exact .cp4 _ _ _ _ _
  | cpmem => exact .cpmem _ _ _ _ _ _
  | cpU => exact .cpU _ _
  | negDef => exact .refl _
  | andDef => exact .refl _
  | orDef => exact .refl _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₁ ih₂ ih₃
  | neg_congr _ ih => exact .cond_congr (.refl _) ih (.refl _)
  | land_congr _ _ ih₁ ih₂ => exact .cond_congr ih₂ ih₁ (.refl _)
  | lor_congr _ _ ih₁ ih₂ =>
    exact .cond_congr (.refl _)
      (.cond_congr (.cond_congr (.refl _) ih₂ (.refl _))
        (.cond_congr (.refl _) ih₁ (.refl _)) (.refl _))
      (.refl _)

/-- Conservative extension: `CPMemMixedUProv` coincides with `CPMemUProv` via `toCPU`. -/
theorem cpMemMixedUProv_iff_toCPU {A : Type u} {V : Type v} (s t : MixedUTerm A V) :
    CPMemMixedUProv s t ↔ CPMemUProv s.toCPU t.toCPU :=
  ⟨cpMemU_of_cpMemMixedU, fun h ↦
    .trans (cpMemMixedU_eq_toCPU s) (.trans h.toMixedU (.symm (cpMemMixedU_eq_toCPU t)))⟩

/-- Three-valued mem-basic form normalization on closed mixed terms. -/
@[expose] def mbfMixedU {A : Type u} [DecidableEq A] (p : ClosedMixedUTerm A) : BasicFormU A :=
  mbfU p.toCPU

/-- `bfU` of a `BasicFormU` embedded as a closed `CPUTerm` is itself. -/
theorem bfU_toCPUTerm {A : Type u} (b : BasicFormU A) : bfU b.toCPUTerm = b := by
  induction b with
  | tr | fa | und => rfl
  | cond _ _ _ ih₁ ih₂ => simp [BasicFormU.toCPUTerm, bfU, BasicFormU.leafSubst, ih₁, ih₂]

/-- `mbfMixedU` of a three-valued mem-basic form is itself. -/
theorem mbfMixedU_of_isMemBasicFormU {A : Type u} [DecidableEq A] {b : BasicFormU A}
    (hb : IsMemBasicFormU b) : mbfMixedU b.toCPUTerm.toMixedU = b := by
  simp only [mbfMixedU, mbfU, CPUTerm.toCPU_toMixedU, bfU_toCPUTerm]
  exact BasicFormU.mf_of_isMemBasicFormU hb

/-- Structurally recursive evaluator for `BasicFormU.mf` under a partial assignment. -/
@[expose] def mfEvalU {A : Type u} [DecidableEq A] (ρ : A → Option Bool) :
    BasicFormU A → BasicFormU A
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .cond p a q =>
    match ρ a with
    | some true => mfEvalU ρ p
    | some false => mfEvalU ρ q
    | none =>
      .cond (mfEvalU (fun c ↦ if c = a then some true else ρ c) p) a
        (mfEvalU (fun c ↦ if c = a then some false else ρ c) q)

private theorem mfEvalU_eq_mfEnvU {A : Type u} [DecidableEq A] (ρ : A → Option Bool)
    (b : BasicFormU A) : mfEvalU ρ b = mfEnvU ρ b := by
  induction b generalizing ρ with
  | tr | fa | und => rfl
  | cond p a q ihp ihq =>
    simp only [mfEvalU, mfEnvU]
    cases ρ a with
    | none =>
      dsimp only
      have hT : (fun c ↦ if c = a then some true else ρ c) = Function.update ρ a (some true) := by
        funext c; by_cases h : c = a <;> simp [Function.update, h]
      have hF : (fun c ↦ if c = a then some false else ρ c) = Function.update ρ a (some false) := by
        funext c; by_cases h : c = a <;> simp [Function.update, h]
      rw [hT, hF, ihp, ihq]
    | some v =>
      cases v with
      | true => exact ihp ρ
      | false => exact ihq ρ

/-- Checking equality of `mbfMixedU` via the structurally recursive evaluator `mfEvalU`. -/
theorem mbfMixedU_eq_of_mfEvalU {A : Type u} [DecidableEq A] {p q : ClosedMixedUTerm A}
    (h : mfEvalU (fun _ ↦ none) (bfU p.toCPU) = mfEvalU (fun _ ↦ none) (bfU q.toCPU)) :
    mbfMixedU p = mbfMixedU q := by
  rw [mfEvalU_eq_mfEnvU, mfEvalU_eq_mfEnvU, mfEnvU_empty, mfEnvU_empty] at h
  exact h

/-- Closed completeness of
$\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}(\neg, \land_\ell, \lor_\ell)$. -/
theorem cpMemMixedUProv_iff_mbfMixedU {A : Type u} [DecidableEq A]
    (p q : ClosedMixedUTerm A) :
    CPMemMixedUProv p q ↔ mbfMixedU p = mbfMixedU q := by
  rw [cpMemMixedUProv_iff_toCPU, cpMemUProv_iff_memValCongU, memValCongU_iff]
  rfl

/-- View an open three-valued mixed term over `(A, V)` as a closed term over `A ⊕ V`. -/
@[expose] def MixedUTerm.asClosed {A : Type u} {V : Type v} :
    MixedUTerm A V → ClosedMixedUTerm (A ⊕ V)
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom a => .atom (.inl a)
  | .var x => .atom (.inr x)
  | .cond p q r => .cond p.asClosed q.asClosed r.asClosed
  | .neg p => .neg p.asClosed
  | .land p q => .land p.asClosed q.asClosed
  | .lor p q => .lor p.asClosed q.asClosed

/-- `MixedUTerm.asClosed` on negation. -/
theorem MixedUTerm.asClosed_neg {A : Type u} {V : Type v} (p : MixedUTerm A V) :
    (MixedUTerm.neg p).asClosed = .neg p.asClosed := rfl

/-- `MixedUTerm.asClosed` on conjunction. -/
theorem MixedUTerm.asClosed_land {A : Type u} {V : Type v} (p q : MixedUTerm A V) :
    (MixedUTerm.land p q).asClosed = .land p.asClosed q.asClosed := rfl

/-- Inverse map viewing a closed three-valued mixed term over `A ⊕ V` as an open term. -/
@[expose] def MixedUTerm.ofClosedSum {A : Type u} {V : Type v} :
    ClosedMixedUTerm (A ⊕ V) → MixedUTerm A V
  | .tr => .tr
  | .fa => .fa
  | .und => .und
  | .atom (.inl a) => .atom a
  | .atom (.inr x) => .var x
  | .var x => PEmpty.elim x
  | .cond p q r => .cond p.ofClosedSum q.ofClosedSum r.ofClosedSum
  | .neg p => .neg p.ofClosedSum
  | .land p q => .land p.ofClosedSum q.ofClosedSum
  | .lor p q => .lor p.ofClosedSum q.ofClosedSum

/-- `ofClosedSum` is a left inverse to `asClosed`. -/
@[simp] theorem MixedUTerm.ofClosedSum_asClosed {A : Type u} {V : Type v} (p : MixedUTerm A V) :
    p.asClosed.ofClosedSum = p := by
  induction p with
  | tr | fa | und | atom _ | var _ => rfl
  | cond _ _ _ ih₁ ih₂ ih₃ => simp [MixedUTerm.asClosed, MixedUTerm.ofClosedSum, ih₁, ih₂, ih₃]
  | neg _ ih => simp [MixedUTerm.asClosed, MixedUTerm.ofClosedSum, ih]
  | land _ _ ih₁ ih₂ => simp [MixedUTerm.asClosed, MixedUTerm.ofClosedSum, ih₁, ih₂]
  | lor _ _ ih₁ ih₂ => simp [MixedUTerm.asClosed, MixedUTerm.ofClosedSum, ih₁, ih₂]

private theorem cpMemMixedUProv_asClosed {A : Type u} {V : Type v} {s t : MixedUTerm A V}
    (h : CPMemMixedUProv s t) : CPMemMixedUProv s.asClosed t.asClosed := by
  induction h with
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

private theorem cpMemMixedUProv_ofClosedSum {A : Type u} {V : Type v}
    {s t : ClosedMixedUTerm (A ⊕ V)} (h : CPMemMixedUProv s t) :
    CPMemMixedUProv s.ofClosedSum t.ofClosedSum := by
  induction h with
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

/-- Open-term completeness of $\mathrm{CP}_{\mathit{mem}}^{\mathsf{U}}(\neg, \land_\ell,
\lor_\ell)$: open derivability coincides with equality of three-valued mem-basic forms over
$A \oplus V$. -/
theorem cpMemMixedUProv_iff_mbfMixedU_asClosed {A : Type u} {V : Type v}
    [DecidableEq A] [DecidableEq V] (s t : MixedUTerm A V) :
    CPMemMixedUProv s t ↔ mbfMixedU s.asClosed = mbfMixedU t.asClosed := by
  constructor
  · intro h
    exact (cpMemMixedUProv_iff_mbfMixedU s.asClosed t.asClosed).mp (cpMemMixedUProv_asClosed h)
  · intro h
    have hc : CPMemMixedUProv s.asClosed t.asClosed :=
      (cpMemMixedUProv_iff_mbfMixedU s.asClosed t.asClosed).mpr h
    simpa [MixedUTerm.ofClosedSum_asClosed] using cpMemMixedUProv_ofClosedSum hc

end Papers.arxiv_2203_09321
