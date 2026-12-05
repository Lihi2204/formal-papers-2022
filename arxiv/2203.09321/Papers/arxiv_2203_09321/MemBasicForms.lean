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

public import Papers.arxiv_2203_09321.Conditional
import Mathlib.Logic.Function.Basic

/-!
# Memorising Valuation Congruence and Mem-Basic Forms

This module formalizes Section 3 of Papuc and Ponse,
*Non-commutative propositional logic with short-circuited biconditional and NAND*
(`arXiv:2203.09321`).

## Main definitions

* `Papers.arxiv_2203_09321.CPMemProv`: equational derivability in $\mathrm{CP}_{\mathit{mem}}$,
  extending $\mathrm{CP}$ with axiom `(CPmem)`.
* `Papers.arxiv_2203_09321.IsMemBasicForm`: mem-basic forms $\mathrm{MBF}_A$
  (Definition `def:membf`).
* `Papers.arxiv_2203_09321.BasicForm.leftRed`, `Papers.arxiv_2203_09321.BasicForm.rightRed`,
  `Papers.arxiv_2203_09321.BasicForm.mf`, and `Papers.arxiv_2203_09321.mbf`:
  left- and right-$a$-reduction and the mem-basic form normalization function
  (Definition `def:membfu`).
* `Papers.arxiv_2203_09321.MemValCong`: memorising valuation congruence $=_{\mathit{mbf}}$
  (Definition `def:memvc`).
* `Papers.arxiv_2203_09321.CPMemMixedProv`, `Papers.arxiv_2203_09321.mbfMixed`, and
  `Papers.arxiv_2203_09321.MixedMemValCong`: extension to $\Sigma(A)$ and
  $\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell)$.

## Main results

* `Papers.arxiv_2203_09321.cpMem_duality`: duality principle for $\mathrm{CP}_{\mathit{mem}}$.
* `Papers.arxiv_2203_09321.cpMem_mem1`, `Papers.arxiv_2203_09321.cpMem_con1`,
  `Papers.arxiv_2203_09321.cpMem_con2`: derived memorisation and contraction laws `(7)`–`(9)`.
* `Papers.arxiv_2203_09321.isMemBasicForm_mbf`: $\mathit{mbf}(P) \in \mathrm{MBF}_A$.
* `Papers.arxiv_2203_09321.cpMemProv_iff_memValCong`: Theorem `thm:membf`.
* `Papers.arxiv_2203_09321.cpMemMixedProv_iff_memValCong`: Theorem `thm:membfb`.
* `Papers.arxiv_2203_09321.cpMemMixedProv_iff_mbfMixed_asClosed`: open-term completeness of
  $\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell)$.
-/

public section

namespace Papers.arxiv_2203_09321

universe u v w

/-! ### $\mathrm{CP}_{\mathit{mem}}$, Duality, and Contraction Laws -/

/-- Equational derivability in $\mathrm{CP}_{\mathit{mem}}$, extending $\mathrm{CP}$ with the
`(CPmem)` axiom: $x \triangleleft y \triangleright (z \triangleleft u \triangleright
(v \triangleleft y \triangleright w)) = x \triangleleft y \triangleright
(z \triangleleft u \triangleright w)$. -/
inductive CPMemProv {A : Type u} {V : Type v} : CPTerm A V → CPTerm A V → Prop
  | cp1 (x y : CPTerm A V) : CPMemProv (.cond x .tr y) x
  | cp2 (x y : CPTerm A V) : CPMemProv (.cond x .fa y) y
  | cp3 (x : CPTerm A V) : CPMemProv (.cond .tr x .fa) x
  | cp4 (x y z u w : CPTerm A V) :
      CPMemProv (.cond x (.cond y z u) w) (.cond (.cond x y w) z (.cond x u w))
  | cpmem (x y z u v w : CPTerm A V) :
      CPMemProv (.cond x y (.cond z u (.cond v y w))) (.cond x y (.cond z u w))
  | refl (x : CPTerm A V) : CPMemProv x x
  | symm {x y : CPTerm A V} : CPMemProv x y → CPMemProv y x
  | trans {x y z : CPTerm A V} : CPMemProv x y → CPMemProv y z → CPMemProv x z
  | cond_congr {x₁ x₂ y₁ y₂ z₁ z₂ : CPTerm A V} :
      CPMemProv x₁ x₂ → CPMemProv y₁ y₂ → CPMemProv z₁ z₂ →
      CPMemProv (.cond x₁ y₁ z₁) (.cond x₂ y₂ z₂)

/-- Lifting $\mathrm{CP}$ derivations into $\mathrm{CP}_{\mathit{mem}}$. -/
theorem CPProv.toCPMem {A : Type u} {V : Type v} {s t : CPTerm A V} (h : CPProv s t) :
    CPMemProv s t := by
  induction h with
  | cp1 => exact .cp1 _ _
  | cp2 => exact .cp2 _ _
  | cp3 => exact .cp3 _
  | cp4 => exact .cp4 _ _ _ _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₁ ih₂ ih₃

/-- Substitution admissibility for $\mathrm{CP}_{\mathit{mem}}$. -/
theorem CPMemProv.subst {A : Type u} {V : Type v} {W : Type w}
    (σ : V → CPTerm A W) {s t : CPTerm A V} (h : CPMemProv s t) :
    CPMemProv (s.subst σ) (t.subst σ) := by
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

private theorem cpMem_cond_neg {A : Type u} {V : Type v} (a b c : CPTerm A V) :
    CPMemProv (.cond a (.cond .fa b .tr) c) (.cond c b a) :=
  .trans (.cp4 a .fa b .tr c) (.cond_congr (.cp2 a c) (.refl b) (.cp1 a c))

/-- The dual of `(CPmem)` is derivable in $\mathrm{CP}_{\mathit{mem}}$ (Section 3). -/
theorem cpMem_dual_axiom {A : Type u} {V : Type v} (x y z u v w : CPTerm A V) :
    CPMemProv (.cond (.cond (.cond w y v) u z) y x) (.cond (.cond w u z) y x) := by
  have h1 : CPMemProv (.cond (.cond (.cond w y v) u z) y x)
      (.cond x (.cond .fa y .tr)
        (.cond z (.cond .fa u .tr) (.cond v (.cond .fa y .tr) w))) :=
    .trans (.symm (cpMem_cond_neg x y _)) <|
    .cond_congr (.refl x) (.refl _) <|
    .trans (.symm (cpMem_cond_neg z u _)) <|
    .cond_congr (.refl z) (.refl _) (.symm (cpMem_cond_neg v y w))
  have h2 : CPMemProv
      (.cond x (.cond .fa y .tr)
        (.cond z (.cond .fa u .tr) (.cond v (.cond .fa y .tr) w)))
      (.cond x (.cond .fa y .tr) (.cond z (.cond .fa u .tr) w)) :=
    .cpmem _ _ _ _ _ _
  have h3 : CPMemProv (.cond x (.cond .fa y .tr) (.cond z (.cond .fa u .tr) w))
      (.cond (.cond w u z) y x) :=
    .trans (.cond_congr (.refl x) (.refl _) (cpMem_cond_neg z u w)) (cpMem_cond_neg x y _)
  exact .trans h1 (.trans h2 h3)

private theorem cpMemProv_dual_of_cpMemProv {A : Type u} {V : Type v} {s t : CPTerm A V}
    (h : CPMemProv s t) : CPMemProv s.dual t.dual := by
  induction h with
  | cp1 x y => exact .cp2 y.dual x.dual
  | cp2 x y => exact .cp1 y.dual x.dual
  | cp3 x => exact .cp3 x.dual
  | cp4 x y z u w => exact .cp4 w.dual u.dual z.dual y.dual x.dual
  | cpmem x y z u v w => exact cpMem_dual_axiom x.dual y.dual z.dual u.dual v.dual w.dual
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₃ ih₂ ih₁

/-- Duality principle for $\mathrm{CP}_{\mathit{mem}}$: for all terms $s, t$ over
$\Sigma_{\mathrm{CP}}(A)$, $\mathrm{CP}_{\mathit{mem}} \vdash s = t \iff
\mathrm{CP}_{\mathit{mem}} \vdash s^{\mathit{dl}} = t^{\mathit{dl}}$. -/
theorem cpMem_duality {A : Type u} {V : Type v} {s t : CPTerm A V} :
    CPMemProv s t ↔ CPMemProv s.dual t.dual :=
  ⟨cpMemProv_dual_of_cpMemProv, fun h ↦ by
    simpa [CPTerm.dual_dual] using cpMemProv_dual_of_cpMemProv h⟩

/-- Equation `(9)`: right contraction
$x \triangleleft y \triangleright (z \triangleleft y \triangleright u) =
x \triangleleft y \triangleright u$. -/
theorem cpMem_con2 {A : Type u} {V : Type v} (x y z u : CPTerm A V) :
    CPMemProv (.cond x y (.cond z y u)) (.cond x y u) :=
  .trans (.cond_congr (.refl x) (.refl y) (.symm (.cp2 z (.cond z y u)))) <|
  .trans (.cpmem x y z .fa z u)
    (.cond_congr (.refl x) (.refl y) (.cp2 z u))

/-- Equation `(8)`: left contraction
$(x \triangleleft y \triangleright z) \triangleleft y \triangleright u =
x \triangleleft y \triangleright u$. -/
theorem cpMem_con1 {A : Type u} {V : Type v} (x y z u : CPTerm A V) :
    CPMemProv (.cond (.cond x y z) y u) (.cond x y u) := by
  rw [cpMem_duality]
  exact cpMem_con2 u.dual y.dual z.dual x.dual

/-- Equation `(7)`:
$(x \triangleleft y \triangleright (z \triangleleft u \triangleright v)) \triangleleft u
\triangleright w = (x \triangleleft y \triangleright z) \triangleleft u \triangleright w$. -/
theorem cpMem_mem1 {A : Type u} {V : Type v} (x y z u v w : CPTerm A V) :
    CPMemProv (.cond (.cond x y (.cond z u v)) u w) (.cond (.cond x y z) u w) := by
  rw [cpMem_duality]
  -- Goal: w^d ◁ u^d ▷ ((v^d ◁ u^d ▷ z^d) ◁ y^d ▷ x^d) = w^d ◁ u^d ▷ (z^d ◁ y^d ▷ x^d)
  refine .trans (.cond_congr (.refl _) (.refl _) (.symm (cpMem_cond_neg x.dual y.dual _))) ?_
  refine .trans (.cpmem _ _ _ _ _ _) ?_
  exact .cond_congr (.refl _) (.refl _) (cpMem_cond_neg x.dual y.dual z.dual)

/-! ### Mem-Basic Forms $\mathrm{MBF}_A$ and Normalization $\mathit{mbf}$ -/

/-- Atom occurrence predicate on basic forms. -/
@[expose] def BasicForm.occurs {A : Type u} (a : A) : BasicForm A → Prop
  | .tr => False
  | .fa => False
  | .cond p b q => b = a ∨ p.occurs a ∨ q.occurs a

/-- No atom occurs in $\mathsf{T}$. -/
theorem BasicForm.occurs_tr {A : Type u} (a : A) : ¬(BasicForm.tr (A := A)).occurs a := id

/-- No atom occurs in $\mathsf{F}$. -/
theorem BasicForm.occurs_fa {A : Type u} (a : A) : ¬(BasicForm.fa (A := A)).occurs a := id

/-- Atom occurrence in a conditional basic form. -/
theorem BasicForm.occurs_cond {A : Type u} (a b : A) (p q : BasicForm A) :
    (BasicForm.cond p b q).occurs a ↔ b = a ∨ p.occurs a ∨ q.occurs a := Iff.rfl

/-- Size of a basic form (number of constructors), used for structural recursion. -/
@[expose] def BasicForm.size {A : Type u} : BasicForm A → Nat
  | .tr => 1
  | .fa => 1
  | .cond p _ q => p.size + q.size + 1

/-- Size of a conditional basic form. -/
theorem BasicForm.size_cond {A : Type u} (p : BasicForm A) (a : A) (q : BasicForm A) :
    (BasicForm.cond p a q).size = p.size + q.size + 1 := rfl

/-- Mem-basic forms $\mathrm{MBF}_A$ over $A$: basic forms in which no atom
occurs more than once along any root-to-leaf path. -/
inductive IsMemBasicForm {A : Type u} : BasicForm A → Prop
  | tr : IsMemBasicForm .tr
  | fa : IsMemBasicForm .fa
  | cond {p q : BasicForm A} (a : A) :
      IsMemBasicForm p → IsMemBasicForm q → ¬p.occurs a → ¬q.occurs a →
      IsMemBasicForm (.cond p a q)

/-- Left-$a$-reduction $\ell_a : \mathrm{BF}_A \to \mathrm{BF}_A$,
removing occurrences of $a$ under the assumption that $a$ evaluated to $\mathsf{T}$. -/
@[expose] def BasicForm.leftRed {A : Type u} [DecidableEq A] (a : A) :
    BasicForm A → BasicForm A
  | .tr => .tr
  | .fa => .fa
  | .cond p b q => if b = a then p.leftRed a else .cond (p.leftRed a) b (q.leftRed a)

/-- Left-$a$-reduction on $\mathsf{T}$. -/
theorem BasicForm.leftRed_tr {A : Type u} [DecidableEq A] (a : A) :
    (BasicForm.tr (A := A)).leftRed a = .tr := rfl

/-- Left-$a$-reduction on $\mathsf{F}$. -/
theorem BasicForm.leftRed_fa {A : Type u} [DecidableEq A] (a : A) :
    (BasicForm.fa (A := A)).leftRed a = .fa := rfl

/-- Left-$a$-reduction on a conditional basic form. -/
theorem BasicForm.leftRed_cond {A : Type u} [DecidableEq A] (a b : A) (p q : BasicForm A) :
    (BasicForm.cond p b q).leftRed a =
      if b = a then p.leftRed a else .cond (p.leftRed a) b (q.leftRed a) := rfl

/-- Right-$a$-reduction $r_a : \mathrm{BF}_A \to \mathrm{BF}_A$,
removing occurrences of $a$ under the assumption that $a$ evaluated to $\mathsf{F}$. -/
@[expose] def BasicForm.rightRed {A : Type u} [DecidableEq A] (a : A) :
    BasicForm A → BasicForm A
  | .tr => .tr
  | .fa => .fa
  | .cond p b q => if b = a then q.rightRed a else .cond (p.rightRed a) b (q.rightRed a)

/-- Right-$a$-reduction on $\mathsf{T}$. -/
theorem BasicForm.rightRed_tr {A : Type u} [DecidableEq A] (a : A) :
    (BasicForm.tr (A := A)).rightRed a = .tr := rfl

/-- Right-$a$-reduction on $\mathsf{F}$. -/
theorem BasicForm.rightRed_fa {A : Type u} [DecidableEq A] (a : A) :
    (BasicForm.fa (A := A)).rightRed a = .fa := rfl

/-- Right-$a$-reduction on a conditional basic form. -/
theorem BasicForm.rightRed_cond {A : Type u} [DecidableEq A] (a b : A) (p q : BasicForm A) :
    (BasicForm.cond p b q).rightRed a =
      if b = a then q.rightRed a else .cond (p.rightRed a) b (q.rightRed a) := rfl

/-- `leftRed` does not increase the size of a basic form. -/
theorem BasicForm.size_leftRed_le {A : Type u} [DecidableEq A] (a : A) (b : BasicForm A) :
    (b.leftRed a).size ≤ b.size := by
  induction b with
  | tr | fa => exact Nat.le_refl _
  | cond p c q ihp ihq =>
    simp only [BasicForm.leftRed, BasicForm.size]
    split
    · omega
    · simp only [BasicForm.size]; omega

/-- `rightRed` does not increase the size of a basic form. -/
theorem BasicForm.size_rightRed_le {A : Type u} [DecidableEq A] (a : A) (b : BasicForm A) :
    (b.rightRed a).size ≤ b.size := by
  induction b with
  | tr | fa => exact Nat.le_refl _
  | cond p c q ihp ihq =>
    simp only [BasicForm.rightRed, BasicForm.size]
    split
    · omega
    · simp only [BasicForm.size]; omega

/-- Auxiliary mem-basic form normalization $\mathit{mf} : \mathrm{BF}_A \to \mathrm{BF}_A$. -/
@[expose] def BasicForm.mf {A : Type u} [DecidableEq A] : BasicForm A → BasicForm A
  | .tr => .tr
  | .fa => .fa
  | .cond p a q => .cond (p.leftRed a).mf a (q.rightRed a).mf
termination_by b => b.size
decreasing_by
  · have := BasicForm.size_leftRed_le a p; simp only [BasicForm.size]; omega
  · have := BasicForm.size_rightRed_le a q; simp only [BasicForm.size]; omega

/-- $\mathit{mf}(\mathsf{T}) = \mathsf{T}$. -/
@[simp] theorem BasicForm.mf_tr {A : Type u} [DecidableEq A] :
    (BasicForm.tr (A := A)).mf = .tr := by
  rw [BasicForm.mf]

/-- $\mathit{mf}(\mathsf{F}) = \mathsf{F}$. -/
@[simp] theorem BasicForm.mf_fa {A : Type u} [DecidableEq A] :
    (BasicForm.fa (A := A)).mf = .fa := by
  rw [BasicForm.mf]

/-- $\mathit{mf}(P \triangleleft a \triangleright Q) =
\mathit{mf}(\ell_a(P)) \triangleleft a \triangleright \mathit{mf}(r_a(Q))$. -/
@[simp] theorem BasicForm.mf_cond {A : Type u} [DecidableEq A]
    (p : BasicForm A) (a : A) (q : BasicForm A) :
    (BasicForm.cond p a q).mf = .cond (p.leftRed a).mf a (q.rightRed a).mf := by
  rw [BasicForm.mf]

/-- Mem-basic form normalization function $\mathit{mbf} : C_A \to \mathrm{BF}_A$. -/
@[expose] def mbf {A : Type u} [DecidableEq A] (p : ClosedCPTerm A) : BasicForm A :=
  (bf p).mf

/-- Left-$a$-reduction removes all occurrences of $a$. -/
theorem BasicForm.not_occurs_leftRed {A : Type u} [DecidableEq A]
    (a : A) (b : BasicForm A) : ¬(b.leftRed a).occurs a := by
  induction b with
  | tr | fa => exact id
  | cond p c q ihp ihq =>
    simp only [BasicForm.leftRed]
    split
    · exact ihp
    · rename_i hne
      simp only [BasicForm.occurs, not_or]
      exact ⟨hne, ihp, ihq⟩

/-- Right-$a$-reduction removes all occurrences of $a$. -/
theorem BasicForm.not_occurs_rightRed {A : Type u} [DecidableEq A]
    (a : A) (b : BasicForm A) : ¬(b.rightRed a).occurs a := by
  induction b with
  | tr | fa => exact id
  | cond p c q ihp ihq =>
    simp only [BasicForm.rightRed]
    split
    · exact ihq
    · rename_i hne
      simp only [BasicForm.occurs, not_or]
      exact ⟨hne, ihp, ihq⟩

/-- Left-$a$-reduction introduces no new atom occurrences. -/
theorem BasicForm.occurs_of_occurs_leftRed {A : Type u} [DecidableEq A]
    {a c : A} {b : BasicForm A} (h : (b.leftRed a).occurs c) : b.occurs c := by
  induction b with
  | tr | fa => exact h
  | cond p d q ihp ihq =>
    simp only [BasicForm.leftRed] at h
    split at h
    · exact Or.inr (Or.inl (ihp h))
    · rcases h with rfl | hp | hq
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ihp hp))
      · exact Or.inr (Or.inr (ihq hq))

/-- Right-$a$-reduction introduces no new atom occurrences. -/
theorem BasicForm.occurs_of_occurs_rightRed {A : Type u} [DecidableEq A]
    {a c : A} {b : BasicForm A} (h : (b.rightRed a).occurs c) : b.occurs c := by
  induction b with
  | tr | fa => exact h
  | cond p d q ihp ihq =>
    simp only [BasicForm.rightRed] at h
    split at h
    · exact Or.inr (Or.inr (ihq h))
    · rcases h with rfl | hp | hq
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ihp hp))
      · exact Or.inr (Or.inr (ihq hq))

/-- Left-$a$-reduction preserves `IsMemBasicForm`. -/
theorem BasicForm.isMemBasicForm_leftRed {A : Type u} [DecidableEq A] (a : A) {b : BasicForm A}
    (hb : IsMemBasicForm b) : IsMemBasicForm (b.leftRed a) := by
  induction hb with
  | tr => exact .tr
  | fa => exact .fa
  | cond c _ _ hnc_p hnc_q ihp ihq =>
    simp only [BasicForm.leftRed]
    split
    · exact ihp
    · exact .cond c ihp ihq (fun h ↦ hnc_p (BasicForm.occurs_of_occurs_leftRed h))
        (fun h ↦ hnc_q (BasicForm.occurs_of_occurs_leftRed h))

/-- Right-$a$-reduction preserves `IsMemBasicForm`. -/
theorem BasicForm.isMemBasicForm_rightRed {A : Type u} [DecidableEq A] (a : A) {b : BasicForm A}
    (hb : IsMemBasicForm b) : IsMemBasicForm (b.rightRed a) := by
  induction hb with
  | tr => exact .tr
  | fa => exact .fa
  | cond c _ _ hnc_p hnc_q ihp ihq =>
    simp only [BasicForm.rightRed]
    split
    · exact ihq
    · exact .cond c ihp ihq (fun h ↦ hnc_p (BasicForm.occurs_of_occurs_rightRed h))
        (fun h ↦ hnc_q (BasicForm.occurs_of_occurs_rightRed h))

private theorem BasicForm.occurs_of_occurs_mf {A : Type u} [DecidableEq A]
    {c : A} (b : BasicForm A) (h : b.mf.occurs c) : b.occurs c := by
  match b with
  | .tr => simpa using h
  | .fa => simpa using h
  | .cond p a q =>
    rw [BasicForm.mf_cond] at h
    rcases h with rfl | hp | hq
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (BasicForm.occurs_of_occurs_leftRed
        (BasicForm.occurs_of_occurs_mf (p.leftRed a) hp)))
    · exact Or.inr (Or.inr (BasicForm.occurs_of_occurs_rightRed
        (BasicForm.occurs_of_occurs_mf (q.rightRed a) hq)))
termination_by b.size
decreasing_by
  · have := BasicForm.size_leftRed_le a p; simp only [BasicForm.size]; omega
  · have := BasicForm.size_rightRed_le a q; simp only [BasicForm.size]; omega

/-- For every basic form $B$, $\mathit{mf}(B) \in \mathrm{MBF}_A$. -/
theorem BasicForm.isMemBasicForm_mf {A : Type u} [DecidableEq A] (b : BasicForm A) :
    IsMemBasicForm b.mf := by
  match b with
  | .tr => rw [BasicForm.mf_tr]; exact .tr
  | .fa => rw [BasicForm.mf_fa]; exact .fa
  | .cond p a q =>
    rw [BasicForm.mf_cond]
    refine .cond a (BasicForm.isMemBasicForm_mf (p.leftRed a))
      (BasicForm.isMemBasicForm_mf (q.rightRed a)) ?_ ?_
    · intro h
      exact BasicForm.not_occurs_leftRed a p (BasicForm.occurs_of_occurs_mf (p.leftRed a) h)
    · intro h
      exact BasicForm.not_occurs_rightRed a q (BasicForm.occurs_of_occurs_mf (q.rightRed a) h)
termination_by b.size
decreasing_by
  · have := BasicForm.size_leftRed_le a p; simp only [BasicForm.size]; omega
  · have := BasicForm.size_rightRed_le a q; simp only [BasicForm.size]; omega

/-- For every closed conditional term $P \in C_A$, $\mathit{mbf}(P) \in \mathrm{MBF}_A$. -/
theorem isMemBasicForm_mbf {A : Type u} [DecidableEq A] (p : ClosedCPTerm A) :
    IsMemBasicForm (mbf p) :=
  (bf p).isMemBasicForm_mf

private theorem BasicForm.leftRed_of_not_occurs {A : Type u} [DecidableEq A]
    {a : A} {b : BasicForm A} (h : ¬b.occurs a) : b.leftRed a = b := by
  induction b with
  | tr | fa => rfl
  | cond p c q ihp ihq =>
    simp only [BasicForm.occurs, not_or] at h
    simp only [BasicForm.leftRed, h.1, ↓reduceIte, ihp h.2.1, ihq h.2.2]

private theorem BasicForm.rightRed_of_not_occurs {A : Type u} [DecidableEq A]
    {a : A} {b : BasicForm A} (h : ¬b.occurs a) : b.rightRed a = b := by
  induction b with
  | tr | fa => rfl
  | cond p c q ihp ihq =>
    simp only [BasicForm.occurs, not_or] at h
    simp only [BasicForm.rightRed, h.1, ↓reduceIte, ihp h.2.1, ihq h.2.2]

/-- Every mem-basic form is a fixed point of $\mathit{mf}$. -/
theorem BasicForm.mf_of_isMemBasicForm {A : Type u} [DecidableEq A]
    {b : BasicForm A} (hb : IsMemBasicForm b) : b.mf = b := by
  induction hb with
  | tr => exact BasicForm.mf_tr
  | fa => exact BasicForm.mf_fa
  | cond a _ _ hna_p hna_q ihp ihq =>
    rw [BasicForm.mf_cond, BasicForm.leftRed_of_not_occurs hna_p,
      BasicForm.rightRed_of_not_occurs hna_q, ihp, ihq]

/-- Example from Section 3: for $a \neq b$,
$\mathit{mbf}(((\mathsf{F} \triangleleft a \triangleright \mathsf{T}) \triangleleft b
\triangleright \mathsf{F}) \triangleleft a \triangleright \mathsf{F}) =
(\mathsf{F} \triangleleft b \triangleright \mathsf{F}) \triangleleft a \triangleright
\mathsf{F}$. -/
theorem example_sec3_mbf {A : Type u} [DecidableEq A] {a b : A} (hab : b ≠ a) :
    mbf (.cond (.cond (.cond .fa (.atom a) .tr) (.atom b) .fa) (.atom a) .fa) =
      .cond (.cond .fa b .fa) a .fa := by
  simp [mbf, bf_tr, bf_fa, bf_atom, bf_cond, BasicForm.leafSubst_tr, BasicForm.leafSubst_fa,
    BasicForm.leafSubst_cond, BasicForm.leftRed, BasicForm.rightRed, hab]

/-- Memorising valuation congruence $=_{\mathit{mbf}}$ on $C_A$. -/
def MemValCong {A : Type u} [DecidableEq A] (p q : ClosedCPTerm A) : Prop :=
  mbf p = mbf q

/-- Characterization of `MemValCong`. -/
theorem memValCong_iff {A : Type u} [DecidableEq A] {p q : ClosedCPTerm A} :
    MemValCong p q ↔ mbf p = mbf q := Iff.rfl

/-! ### Completeness of $\mathrm{CP}_{\mathit{mem}}$ (Theorem `thm:membf`) -/

private theorem cpMem_push_right {A : Type u} {V : Type v} (x y z u w : CPTerm A V) :
    CPMemProv (.cond x y (.cond (.cond x y z) u (.cond x y w)))
      (.cond x y (.cond z u w)) := by
  have h1 : CPMemProv (.cond x y (.cond (.cond x y z) u (.cond x y w)))
      (.cond x y (.cond (.cond x y z) u w)) :=
    .cpmem x y (.cond x y z) u x w
  have h2 : CPMemProv (.cond x y (.cond (.cond x y z) u w))
      (.cond x y (.cond z u w)) :=
    .trans (.cond_congr (.refl x) (.refl y) (.symm (cpMem_cond_neg w u (.cond x y z)))) <|
    .trans (.cpmem x y w (.cond .fa u .tr) x z) <|
    .cond_congr (.refl x) (.refl y) (cpMem_cond_neg w u z)
  exact .trans h1 h2

private theorem cpMem_rightRed {A : Type u} [DecidableEq A]
    (x : ClosedCPTerm A) (a : A) (q : BasicForm A) :
    CPMemProv (.cond x (.atom a) q.toCPTerm)
      (.cond x (.atom a) (q.rightRed a).toCPTerm) := by
  induction q with
  | tr | fa => exact .refl _
  | cond q₁ b q₂ ih₁ ih₂ =>
    simp only [BasicForm.rightRed]
    split
    · rename_i hba
      subst hba
      exact .trans (cpMem_con2 x (.atom b) q₁.toCPTerm q₂.toCPTerm) ih₂
    · exact .trans (.symm (cpMem_push_right x (.atom a) q₁.toCPTerm (.atom b) q₂.toCPTerm)) <|
        .trans (.cond_congr (.refl x) (.refl (.atom a))
          (.cond_congr ih₁ (.refl (.atom b)) ih₂))
          (cpMem_push_right x (.atom a) (q₁.rightRed a).toCPTerm
            (.atom b) (q₂.rightRed a).toCPTerm)

private theorem cpMem_push_left {A : Type u} {V : Type v} (x y z u w : CPTerm A V) :
    CPMemProv (.cond (.cond (.cond z y x) u (.cond w y x)) y x)
      (.cond (.cond z u w) y x) := by
  rw [cpMem_duality]
  exact cpMem_push_right x.dual y.dual w.dual u.dual z.dual

private theorem cpMem_leftRed {A : Type u} [DecidableEq A]
    (p : BasicForm A) (a : A) (x : ClosedCPTerm A) :
    CPMemProv (.cond p.toCPTerm (.atom a) x)
      (.cond (p.leftRed a).toCPTerm (.atom a) x) := by
  induction p with
  | tr | fa => exact .refl _
  | cond p₁ b p₂ ih₁ ih₂ =>
    simp only [BasicForm.leftRed]
    split
    · rename_i hba
      subst hba
      exact .trans (cpMem_con1 p₁.toCPTerm (.atom b) p₂.toCPTerm x) ih₁
    · exact .trans (.symm (cpMem_push_left x (.atom a) p₁.toCPTerm (.atom b) p₂.toCPTerm)) <|
        .trans (.cond_congr (.cond_congr ih₁ (.refl (.atom b)) ih₂)
          (.refl (.atom a)) (.refl x))
          (cpMem_push_left x (.atom a) (p₁.leftRed a).toCPTerm
            (.atom b) (p₂.leftRed a).toCPTerm)

/-- Every basic form $B$ is $\mathrm{CP}_{\mathit{mem}}$-provably equal to $\mathit{mf}(B)$. -/
theorem cpMemProv_mf {A : Type u} [DecidableEq A] (b : BasicForm A) :
    CPMemProv b.toCPTerm b.mf.toCPTerm := by
  match b with
  | .tr => rw [BasicForm.mf_tr]; exact .refl _
  | .fa => rw [BasicForm.mf_fa]; exact .refl _
  | .cond p a q =>
    rw [BasicForm.mf_cond]
    exact .trans (cpMem_leftRed p a q.toCPTerm) <|
      .trans (cpMem_rightRed (p.leftRed a).toCPTerm a q) <|
      .cond_congr (cpMemProv_mf (p.leftRed a)) (.refl _) (cpMemProv_mf (q.rightRed a))
termination_by b.size
decreasing_by
  · have := BasicForm.size_leftRed_le a p; simp only [BasicForm.size]; omega
  · have := BasicForm.size_rightRed_le a q; simp only [BasicForm.size]; omega

/-- Every closed conditional term $P \in C_A$ is $\mathrm{CP}_{\mathit{mem}}$-provably equal to
$\mathit{mbf}(P)$. -/
theorem cpMemProv_mbf {A : Type u} [DecidableEq A] (p : ClosedCPTerm A) :
    CPMemProv p (mbf p).toCPTerm :=
  .trans (cpProv_bf p).toCPMem (cpMemProv_mf (bf p))

/-! #### Partial-environment semantics for soundness of $\mathrm{CP}_{\mathit{mem}}$ -/

private def mfEnv {A : Type u} [DecidableEq A] (ρ : A → Option Bool) :
    BasicForm A → BasicForm A
  | .tr => .tr
  | .fa => .fa
  | .cond p a q =>
    match ρ a with
    | some true => mfEnv ρ p
    | some false => mfEnv ρ q
    | none =>
      .cond (mfEnv (Function.update ρ a (some true)) p) a
        (mfEnv (Function.update ρ a (some false)) q)

private def substEnv {A : Type u} [DecidableEq A] (ρ : A → Option Bool)
    (b : BasicForm A) (fT fF : (A → Option Bool) → BasicForm A) : BasicForm A :=
  match b with
  | .tr => fT ρ
  | .fa => fF ρ
  | .cond p a q =>
    .cond (substEnv (Function.update ρ a (some true)) p fT fF) a
      (substEnv (Function.update ρ a (some false)) q fT fF)

private theorem mfEnv_leftRed {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (a : A) (ha : ρ a = some true) (b : BasicForm A) :
    mfEnv ρ (b.leftRed a) = mfEnv ρ b := by
  induction b generalizing ρ with
  | tr | fa => rfl
  | cond p c q ihp ihq =>
    simp only [BasicForm.leftRed]
    split
    · rename_i hca
      subst hca
      simp only [mfEnv, ha]
      exact ihp ρ ha
    · rename_i hne
      simp only [mfEnv]
      cases hρc : ρ c with
      | none =>
        have h1 : Function.update ρ c (some true) a = some true := by
          rw [Function.update_of_ne (Ne.symm hne), ha]
        have h2 : Function.update ρ c (some false) a = some true := by
          rw [Function.update_of_ne (Ne.symm hne), ha]
        rw [ihp _ h1, ihq _ h2]
      | some v =>
        cases v with
        | true => exact ihp ρ ha
        | false => exact ihq ρ ha

private theorem mfEnv_rightRed {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (a : A) (ha : ρ a = some false) (b : BasicForm A) :
    mfEnv ρ (b.rightRed a) = mfEnv ρ b := by
  induction b generalizing ρ with
  | tr | fa => rfl
  | cond p c q ihp ihq =>
    simp only [BasicForm.rightRed]
    split
    · rename_i hca
      subst hca
      simp only [mfEnv, ha]
      exact ihq ρ ha
    · rename_i hne
      simp only [mfEnv]
      cases hρc : ρ c with
      | none =>
        have h1 : Function.update ρ c (some true) a = some false := by
          rw [Function.update_of_ne (Ne.symm hne), ha]
        have h2 : Function.update ρ c (some false) a = some false := by
          rw [Function.update_of_ne (Ne.symm hne), ha]
        rw [ihp _ h1, ihq _ h2]
      | some v =>
        cases v with
        | true => exact ihp ρ ha
        | false => exact ihq ρ ha

private theorem mfEnv_mf {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (b : BasicForm A) :
    mfEnv ρ b.mf = mfEnv ρ b := by
  match b with
  | .tr => rw [BasicForm.mf_tr]
  | .fa => rw [BasicForm.mf_fa]
  | .cond p a q =>
    rw [BasicForm.mf_cond]
    simp only [mfEnv]
    cases hρa : ρ a with
    | none =>
      dsimp only
      rw [mfEnv_mf _ (p.leftRed a), mfEnv_mf _ (q.rightRed a)]
      rw [mfEnv_leftRed _ a (Function.update_self a (some true) ρ),
        mfEnv_rightRed _ a (Function.update_self a (some false) ρ)]
    | some v =>
      cases v with
      | true =>
        dsimp only
        rw [mfEnv_mf _ (p.leftRed a), mfEnv_leftRed ρ a hρa]
      | false =>
        dsimp only
        rw [mfEnv_mf _ (q.rightRed a), mfEnv_rightRed ρ a hρa]
termination_by b.size
decreasing_by
  all_goals
    first
    | (have := BasicForm.size_leftRed_le a p; simp only [BasicForm.size]; omega)
    | (have := BasicForm.size_rightRed_le a q; simp only [BasicForm.size]; omega)

private theorem mfEnv_empty {A : Type u} [DecidableEq A] (b : BasicForm A) :
    mfEnv (fun _ ↦ none) b = b.mf := by
  rw [← mfEnv_mf]
  have h : ∀ (b' : BasicForm A), IsMemBasicForm b' →
      ∀ (ρ : A → Option Bool), (∀ a, b'.occurs a → ρ a = none) → mfEnv ρ b' = b' := by
    intro b' hb'
    induction hb' with
    | tr | fa => intro _ _; rfl
    | cond a _ _ hna_p hna_q ihp ihq =>
      intro ρ hρ
      have hρa : ρ a = none := hρ a (Or.inl rfl)
      simp only [mfEnv, hρa]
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
  exact h b.mf b.isMemBasicForm_mf (fun _ ↦ none) (fun _ _ ↦ rfl)

private theorem mfEnv_leafSubst {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (q p r : BasicForm A) :
    mfEnv ρ (q.leafSubst p r) =
      substEnv ρ (mfEnv ρ q) (fun ρ' ↦ mfEnv ρ' p) (fun ρ' ↦ mfEnv ρ' r) := by
  induction q generalizing ρ with
  | tr | fa => rfl
  | cond q₁ a q₂ ih₁ ih₂ =>
    simp only [BasicForm.leafSubst_cond, mfEnv]
    cases hρa : ρ a with
    | none =>
      simp only [substEnv]
      rw [ih₁, ih₂]
    | some v =>
      cases v with
      | true => exact ih₁ ρ
      | false => exact ih₂ ρ

private def EnvExtends {A : Type u} (ρ₁ ρ₂ : A → Option Bool) : Prop :=
  ∀ a v, ρ₁ a = some v → ρ₂ a = some v

private theorem envExtends_update_none {A : Type u} [DecidableEq A]
    {ρ : A → Option Bool} {a : A} (ha : ρ a = none) (v : Bool) :
    EnvExtends ρ (Function.update ρ a (some v)) := by
  intro c w hc
  have hca : c ≠ a := by rintro rfl; simp [ha] at hc
  rw [Function.update_of_ne hca, hc]

private theorem envExtends_trans {A : Type u} {ρ₁ ρ₂ ρ₃ : A → Option Bool}
    (h₁ : EnvExtends ρ₁ ρ₂) (h₂ : EnvExtends ρ₂ ρ₃) : EnvExtends ρ₁ ρ₃ :=
  fun a v h ↦ h₂ a v (h₁ a v h)

private theorem mfEnv_eq_fa_of_extends {A : Type u} [DecidableEq A]
    {ρ₁ ρ₂ : A → Option Bool} (hext : EnvExtends ρ₁ ρ₂) {b : BasicForm A}
    (h : mfEnv ρ₁ b = .fa) : mfEnv ρ₂ b = .fa := by
  induction b generalizing ρ₁ ρ₂ with
  | tr => cases h
  | fa => rfl
  | cond p a q ihp ihq =>
    simp only [mfEnv] at h
    cases hρa : ρ₁ a with
    | none => simp [hρa] at h
    | some v =>
      have hρ₂a : ρ₂ a = some v := hext a v hρa
      simp only [mfEnv, hρ₂a]
      cases v with
      | true => exact ihp hext (by simpa [hρa] using h)
      | false => exact ihq hext (by simpa [hρa] using h)

private theorem mfEnv_isMemBasicForm_and_fresh {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (b : BasicForm A) :
    IsMemBasicForm (mfEnv ρ b) ∧ ∀ a, (mfEnv ρ b).occurs a → ρ a = none := by
  induction b generalizing ρ with
  | tr => exact ⟨.tr, fun _ h ↦ False.elim h⟩
  | fa => exact ⟨.fa, fun _ h ↦ False.elim h⟩
  | cond p a q ihp ihq =>
    simp only [mfEnv]
    cases hρa : ρ a with
    | none =>
      have hp := ihp (Function.update ρ a (some true))
      have hq := ihq (Function.update ρ a (some false))
      refine ⟨.cond a hp.1 hq.1 ?_ ?_, ?_⟩
      · intro ha
        have := hp.2 a ha
        simp at this
      · intro ha
        have := hq.2 a ha
        simp at this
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

private theorem substEnv_congr_of_env {A : Type u} [DecidableEq A]
    {ρ : A → Option Bool} {b : BasicForm A}
    (hmbf : IsMemBasicForm b) (hb : ∀ a, b.occurs a → ρ a = none)
    {fT₁ fT₂ fF₁ fF₂ : (A → Option Bool) → BasicForm A}
    (hT : ∀ ρ', EnvExtends ρ ρ' → fT₁ ρ' = fT₂ ρ')
    (hF : ∀ ρ', EnvExtends ρ ρ' → fF₁ ρ' = fF₂ ρ') :
    substEnv ρ b fT₁ fF₁ = substEnv ρ b fT₂ fF₂ := by
  induction hmbf generalizing ρ with
  | tr => exact hT ρ (fun _ _ h ↦ h)
  | fa => exact hF ρ (fun _ _ h ↦ h)
  | cond a _ _ hna_p hna_q ihp ihq =>
    have hρa : ρ a = none := hb a (Or.inl rfl)
    simp only [substEnv]
    congr 1
    · refine ihp ?_ ?_ ?_
      · intro c hc
        have hca : c ≠ a := fun h ↦ hna_p (h ▸ hc)
        rw [Function.update_of_ne hca]
        exact hb c (Or.inr (Or.inl hc))
      · intro ρ' h'; exact hT ρ' (envExtends_trans (envExtends_update_none hρa true) h')
      · intro ρ' h'; exact hF ρ' (envExtends_trans (envExtends_update_none hρa true) h')
    · refine ihq ?_ ?_ ?_
      · intro c hc
        have hca : c ≠ a := fun h ↦ hna_q (h ▸ hc)
        rw [Function.update_of_ne hca]
        exact hb c (Or.inr (Or.inr hc))
      · intro ρ' h'; exact hT ρ' (envExtends_trans (envExtends_update_none hρa false) h')
      · intro ρ' h'; exact hF ρ' (envExtends_trans (envExtends_update_none hρa false) h')

private theorem substEnv_mfEnv_fa_congr {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (by_ : BasicForm A)
    (fT fF₁ fF₂ : (A → Option Bool) → BasicForm A)
    (hF : ∀ ρ', EnvExtends ρ ρ' → mfEnv ρ' by_ = .fa → fF₁ ρ' = fF₂ ρ') :
    substEnv ρ (mfEnv ρ by_) fT fF₁ = substEnv ρ (mfEnv ρ by_) fT fF₂ := by
  induction by_ generalizing ρ with
  | tr => rfl
  | fa => exact hF ρ (fun _ _ h ↦ h) rfl
  | cond p a q ihp ihq =>
    simp only [mfEnv]
    cases hρa : ρ a with
    | none =>
      simp only [substEnv]
      congr 1
      · refine ihp (Function.update ρ a (some true)) fun ρ' hρ' hp ↦ ?_
        have hρ'a : ρ' a = some true := hρ' a true (Function.update_self a (some true) ρ)
        refine hF ρ' (envExtends_trans (envExtends_update_none hρa true) hρ') ?_
        simp only [mfEnv, hρ'a, hp]
      · refine ihq (Function.update ρ a (some false)) fun ρ' hρ' hq ↦ ?_
        have hρ'a : ρ' a = some false := hρ' a false (Function.update_self a (some false) ρ)
        refine hF ρ' (envExtends_trans (envExtends_update_none hρa false) hρ') ?_
        simp only [mfEnv, hρ'a, hq]
    | some v =>
      cases v with
      | true =>
        refine ihp ρ fun ρ' hρ' hp ↦ hF ρ' hρ' ?_
        simp only [mfEnv, hρ' a true hρa, hp]
      | false =>
        refine ihq ρ fun ρ' hρ' hq ↦ hF ρ' hρ' ?_
        simp only [mfEnv, hρ' a false hρa, hq]

private theorem mfEnv_cpmem_aux {A : Type u} [DecidableEq A]
    (ρ : A → Option Bool) (by_ bx bz bu bv bw : BasicForm A) :
    substEnv ρ (mfEnv ρ by_) (fun ρ' ↦ mfEnv ρ' bx)
      (fun ρ' ↦ substEnv ρ' (mfEnv ρ' bu) (fun ρ'' ↦ mfEnv ρ'' bz)
        (fun ρ'' ↦ substEnv ρ'' (mfEnv ρ'' by_) (fun ρ''' ↦ mfEnv ρ''' bv)
          (fun ρ''' ↦ mfEnv ρ''' bw))) =
    substEnv ρ (mfEnv ρ by_) (fun ρ' ↦ mfEnv ρ' bx)
      (fun ρ' ↦ substEnv ρ' (mfEnv ρ' bu) (fun ρ'' ↦ mfEnv ρ'' bz)
        (fun ρ'' ↦ mfEnv ρ'' bw)) := by
  refine substEnv_mfEnv_fa_congr ρ by_ _ _ _ fun ρ' _ hfa ↦ ?_
  have hbu := mfEnv_isMemBasicForm_and_fresh ρ' bu
  refine substEnv_congr_of_env hbu.1 hbu.2 (fun _ _ ↦ rfl) fun ρ'' hρ'' ↦ ?_
  rw [mfEnv_eq_fa_of_extends hρ'' hfa]
  rfl

/-- Soundness of $\mathrm{CP}_{\mathit{mem}}$ with respect to $=_{\mathit{mbf}}$. -/
theorem memValCong_of_cpMemProv {A : Type u} [DecidableEq A]
    {p q : ClosedCPTerm A} (h : CPMemProv p q) : MemValCong p q := by
  rw [memValCong_iff]
  simp only [mbf]
  rw [← mfEnv_empty, ← mfEnv_empty]
  have hall : ∀ (ρ : A → Option Bool), mfEnv ρ (bf p) = mfEnv ρ (bf q) := by
    induction h with
    | cp1 x y => intro ρ; rfl
    | cp2 x y => intro ρ; rfl
    | cp3 x => intro ρ; simp only [bf_cond, bf_tr, bf_fa, BasicForm.leafSubst_tr_fa]
    | cp4 x y z u w =>
      intro ρ
      have := bf_cp4 z y u x w
      rw [this]
    | cpmem x y z u v w =>
      intro ρ
      simp only [bf_cond, mfEnv_leafSubst]
      exact mfEnv_cpmem_aux ρ (bf y) (bf x) (bf z) (bf u) (bf v) (bf w)
    | refl => intro _; rfl
    | symm _ ih => intro ρ; exact (ih ρ).symm
    | trans _ _ ih₁ ih₂ => intro ρ; exact (ih₁ ρ).trans (ih₂ ρ)
    | cond_congr _ _ _ ih₁ ih₂ ih₃ =>
      intro ρ
      simp only [bf_cond, mfEnv_leafSubst]
      rw [ih₂ ρ]
      have h1 : (fun ρ' ↦ mfEnv ρ' (bf _)) = (fun ρ' ↦ mfEnv ρ' (bf _)) := funext ih₁
      have h3 : (fun ρ' ↦ mfEnv ρ' (bf _)) = (fun ρ' ↦ mfEnv ρ' (bf _)) := funext ih₃
      rw [h1, h3]
  exact hall (fun _ ↦ none)

/-- Theorem : for all $P, Q \in C_A$,
$\mathrm{CP}_{\mathit{mem}} \vdash P = Q \iff P =_{\mathit{mbf}} Q$. -/
theorem cpMemProv_iff_memValCong {A : Type u} [DecidableEq A] (p q : ClosedCPTerm A) :
    CPMemProv p q ↔ MemValCong p q := by
  constructor
  · exact memValCong_of_cpMemProv
  · intro h
    have hp := cpMemProv_mbf p
    have hq := cpMemProv_mbf q
    rw [memValCong_iff] at h
    rw [h] at hp
    exact .trans hp (.symm hq)

/-! ### $\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell)$ (Theorem `thm:membfb`) -/

/-- Equational derivability in $\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell)$,
extending $\mathrm{CP}(\neg, \land_\ell, \lor_\ell)$ with `(CPmem)`. -/
inductive CPMemMixedProv {A : Type u} {V : Type v} : MixedTerm A V → MixedTerm A V → Prop
  | cp1 (x y : MixedTerm A V) : CPMemMixedProv (.cond x .tr y) x
  | cp2 (x y : MixedTerm A V) : CPMemMixedProv (.cond x .fa y) y
  | cp3 (x : MixedTerm A V) : CPMemMixedProv (.cond .tr x .fa) x
  | cp4 (x y z u w : MixedTerm A V) :
      CPMemMixedProv (.cond x (.cond y z u) w) (.cond (.cond x y w) z (.cond x u w))
  | cpmem (x y z u v w : MixedTerm A V) :
      CPMemMixedProv (.cond x y (.cond z u (.cond v y w))) (.cond x y (.cond z u w))
  | negDef (x : MixedTerm A V) : CPMemMixedProv (.neg x) (.cond .fa x .tr)
  | andDef (x y : MixedTerm A V) : CPMemMixedProv (.land x y) (.cond y x .fa)
  | orDef (x y : MixedTerm A V) : CPMemMixedProv (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | refl (x : MixedTerm A V) : CPMemMixedProv x x
  | symm {x y : MixedTerm A V} : CPMemMixedProv x y → CPMemMixedProv y x
  | trans {x y z : MixedTerm A V} :
      CPMemMixedProv x y → CPMemMixedProv y z → CPMemMixedProv x z
  | cond_congr {x₁ x₂ y₁ y₂ z₁ z₂ : MixedTerm A V} :
      CPMemMixedProv x₁ x₂ → CPMemMixedProv y₁ y₂ → CPMemMixedProv z₁ z₂ →
      CPMemMixedProv (.cond x₁ y₁ z₁) (.cond x₂ y₂ z₂)
  | neg_congr {x₁ x₂ : MixedTerm A V} :
      CPMemMixedProv x₁ x₂ → CPMemMixedProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : MixedTerm A V} :
      CPMemMixedProv x₁ x₂ → CPMemMixedProv y₁ y₂ → CPMemMixedProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : MixedTerm A V} :
      CPMemMixedProv x₁ x₂ → CPMemMixedProv y₁ y₂ → CPMemMixedProv (.lor x₁ y₁) (.lor x₂ y₂)

/-- Lifting `CPMemProv` into `CPMemMixedProv`. -/
theorem CPMemProv.toMixed {A : Type u} {V : Type v} {s t : CPTerm A V} (h : CPMemProv s t) :
    CPMemMixedProv s.toMixed t.toMixed := by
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

/-- Lifting `CPMixedProv` into `CPMemMixedProv`. -/
theorem CPMixedProv.toCPMem {A : Type u} {V : Type v} {s t : MixedTerm A V}
    (h : CPMixedProv s t) : CPMemMixedProv s t := by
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

/-- Extension of $\mathit{mbf}$ to closed mixed terms $T_A$ (Section 3). -/
@[expose] def mbfMixed {A : Type u} [DecidableEq A] (p : ClosedMixedTerm A) : BasicForm A :=
  (bfMixed p).mf

/-- `mbfMixed` agrees with `mbf` after `MixedTerm.toCP`. -/
@[simp] theorem mbfMixed_eq_mbf_toCP {A : Type u} [DecidableEq A] (p : ClosedMixedTerm A) :
    mbfMixed p = mbf p.toCP := by
  simp only [mbfMixed, mbf, bfMixed_eq_bf_toCP]

/-- `mbfMixed` equals `(bf p.toCP).mf`. -/
theorem mbfMixed_eq_mf_bf_toCP {A : Type u} [DecidableEq A] (p : ClosedMixedTerm A) :
    mbfMixed p = (bf p.toCP).mf := by
  simp only [mbfMixed, bfMixed_eq_bf_toCP]

/-- `mbfMixed` of a mem-basic form embedded as a mixed term is itself. -/
theorem mbfMixed_of_isMemBasicForm {A : Type u} [DecidableEq A] {b : BasicForm A}
    (hb : IsMemBasicForm b) : mbfMixed b.toCPTerm.toMixed = b := by
  rw [mbfMixed_eq_mf_bf_toCP, CPTerm.toCP_toMixed, bf_toCPTerm, BasicForm.mf_of_isMemBasicForm hb]

/-- Structurally recursive evaluator for `BasicForm.mf` under a partial assignment. -/
@[expose] def mfEval {A : Type u} [DecidableEq A] (ρ : A → Option Bool) :
    BasicForm A → BasicForm A
  | .tr => .tr
  | .fa => .fa
  | .cond p a q =>
    match ρ a with
    | some true => mfEval ρ p
    | some false => mfEval ρ q
    | none =>
      .cond (mfEval (fun c ↦ if c = a then some true else ρ c) p) a
        (mfEval (fun c ↦ if c = a then some false else ρ c) q)

private theorem mfEval_eq_mfEnv {A : Type u} [DecidableEq A] (ρ : A → Option Bool)
    (b : BasicForm A) : mfEval ρ b = mfEnv ρ b := by
  induction b generalizing ρ with
  | tr | fa => rfl
  | cond p a q ihp ihq =>
    simp only [mfEval, mfEnv]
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

/-- Checking equality of `mbfMixed` via the structurally recursive evaluator `mfEval`. -/
theorem mbfMixed_eq_of_mfEval {A : Type u} [DecidableEq A] {p q : ClosedMixedTerm A}
    (h : mfEval (fun _ ↦ none) (bfMixed p) = mfEval (fun _ ↦ none) (bfMixed q)) :
    mbfMixed p = mbfMixed q := by
  rw [mfEval_eq_mfEnv, mfEval_eq_mfEnv, mfEnv_empty, mfEnv_empty] at h
  exact h

/-- Extended memorising valuation congruence $=_{\mathit{mbf}}$ on $T_A$. -/
def MixedMemValCong {A : Type u} [DecidableEq A] (p q : ClosedMixedTerm A) : Prop :=
  mbfMixed p = mbfMixed q

/-- Characterization of `MixedMemValCong`. -/
theorem mixedMemValCong_iff {A : Type u} [DecidableEq A] {p q : ClosedMixedTerm A} :
    MixedMemValCong p q ↔ mbfMixed p = mbfMixed q := Iff.rfl

/-- Soundness of $\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell)$ with respect to
$=_{\mathit{mbf}}$ on $T_A$. -/
theorem mixedMemValCong_of_cpMemMixedProv {A : Type u} [DecidableEq A]
    {p q : ClosedMixedTerm A} (h : CPMemMixedProv p q) : MixedMemValCong p q := by
  rw [mixedMemValCong_iff]
  simp only [mbfMixed]
  rw [← mfEnv_empty, ← mfEnv_empty]
  have hall : ∀ (ρ : A → Option Bool), mfEnv ρ (bfMixed p) = mfEnv ρ (bfMixed q) := by
    induction h with
    | cp1 => intro _; rfl
    | cp2 => intro _; rfl
    | cp3 x => intro _; simp only [bfMixed_cond, bfMixed_tr, bfMixed_fa, BasicForm.leafSubst_tr_fa]
    | cp4 x y z u w =>
      intro ρ
      simp only [bfMixed_cond, BasicForm.leafSubst_leafSubst]
    | cpmem x y z u v w =>
      intro ρ
      simp only [bfMixed_cond, mfEnv_leafSubst]
      exact mfEnv_cpmem_aux ρ (bfMixed y) (bfMixed x) (bfMixed z)
        (bfMixed u) (bfMixed v) (bfMixed w)
    | negDef => intro _; rfl
    | andDef => intro _; rfl
    | orDef x y =>
      intro ρ
      have hbf := mixedFreeValCong_of_cpMixedProv (CPMixedProv.orDef x y)
      rw [mixedFreeValCong_iff] at hbf
      rw [hbf]
    | refl => intro _; rfl
    | symm _ ih => intro ρ; exact (ih ρ).symm
    | trans _ _ ih₁ ih₂ => intro ρ; exact (ih₁ ρ).trans (ih₂ ρ)
    | cond_congr _ _ _ ih₁ ih₂ ih₃ =>
      intro ρ
      simp only [bfMixed_cond, mfEnv_leafSubst]
      rw [ih₂ ρ]
      have h1 : (fun ρ' ↦ mfEnv ρ' (bfMixed _)) = (fun ρ' ↦ mfEnv ρ' (bfMixed _)) := funext ih₁
      have h3 : (fun ρ' ↦ mfEnv ρ' (bfMixed _)) = (fun ρ' ↦ mfEnv ρ' (bfMixed _)) := funext ih₃
      rw [h1, h3]
    | neg_congr _ ih =>
      intro ρ
      simp only [bfMixed_neg_leaf, mfEnv_leafSubst]
      rw [ih ρ]
    | land_congr _ _ ih₁ ih₂ =>
      intro ρ
      simp only [bfMixed_land_leaf, mfEnv_leafSubst]
      rw [ih₁ ρ]
      have h2 : (fun ρ' ↦ mfEnv ρ' (bfMixed _)) = (fun ρ' ↦ mfEnv ρ' (bfMixed _)) := funext ih₂
      rw [h2]
    | lor_congr _ _ ih₁ ih₂ =>
      intro ρ
      simp only [bfMixed_lor_leaf, mfEnv_leafSubst]
      rw [ih₁ ρ]
      have h2 : (fun ρ' ↦ mfEnv ρ' (bfMixed _)) = (fun ρ' ↦ mfEnv ρ' (bfMixed _)) := funext ih₂
      rw [h2]
  exact hall (fun _ ↦ none)

/-- Theorem : for all $P, Q \in T_A$,
$\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell) \vdash P = Q \iff
P =_{\mathit{mbf}} Q$. -/
theorem cpMemMixedProv_iff_memValCong {A : Type u} [DecidableEq A] (p q : ClosedMixedTerm A) :
    CPMemMixedProv p q ↔ MixedMemValCong p q := by
  constructor
  · exact mixedMemValCong_of_cpMemMixedProv
  · intro h
    rw [mixedMemValCong_iff, mbfMixed_eq_mbf_toCP, mbfMixed_eq_mbf_toCP] at h
    have hcp : CPMemProv p.toCP q.toCP := (cpMemProv_iff_memValCong p.toCP q.toCP).mpr h
    exact .trans (cpMixed_eq_toCP p).toCPMem
      (.trans hcp.toMixed (.symm (cpMixed_eq_toCP q).toCPMem))

/-- View an open mixed term over `(A, V)` as a closed mixed term over `A ⊕ V`. -/
@[expose] def MixedTerm.asClosed {A : Type u} {V : Type v} :
    MixedTerm A V → ClosedMixedTerm (A ⊕ V)
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom (.inl a)
  | .var x => .atom (.inr x)
  | .cond p q r => .cond p.asClosed q.asClosed r.asClosed
  | .neg p => .neg p.asClosed
  | .land p q => .land p.asClosed q.asClosed
  | .lor p q => .lor p.asClosed q.asClosed

/-- Inverse map viewing a closed mixed term over `A ⊕ V` as an open mixed term over `(A, V)`. -/
@[expose] def MixedTerm.ofClosedSum {A : Type u} {V : Type v} :
    ClosedMixedTerm (A ⊕ V) → MixedTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom (.inl a) => .atom a
  | .atom (.inr x) => .var x
  | .var x => PEmpty.elim x
  | .cond p q r => .cond p.ofClosedSum q.ofClosedSum r.ofClosedSum
  | .neg p => .neg p.ofClosedSum
  | .land p q => .land p.ofClosedSum q.ofClosedSum
  | .lor p q => .lor p.ofClosedSum q.ofClosedSum

/-- `ofClosedSum` is a left inverse to `asClosed`. -/
@[simp] theorem MixedTerm.ofClosedSum_asClosed {A : Type u} {V : Type v} (p : MixedTerm A V) :
    p.asClosed.ofClosedSum = p := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | cond _ _ _ ih₁ ih₂ ih₃ => simp [MixedTerm.asClosed, MixedTerm.ofClosedSum, ih₁, ih₂, ih₃]
  | neg _ ih => simp [MixedTerm.asClosed, MixedTerm.ofClosedSum, ih]
  | land _ _ ih₁ ih₂ => simp [MixedTerm.asClosed, MixedTerm.ofClosedSum, ih₁, ih₂]
  | lor _ _ ih₁ ih₂ => simp [MixedTerm.asClosed, MixedTerm.ofClosedSum, ih₁, ih₂]

private theorem cpMemMixedProv_asClosed {A : Type u} {V : Type v} {s t : MixedTerm A V}
    (h : CPMemMixedProv s t) : CPMemMixedProv s.asClosed t.asClosed := by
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

private theorem cpMemMixedProv_ofClosedSum {A : Type u} {V : Type v}
    {s t : ClosedMixedTerm (A ⊕ V)} (h : CPMemMixedProv s t) :
    CPMemMixedProv s.ofClosedSum t.ofClosedSum := by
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

/-- Open-term completeness of $\mathrm{CP}_{\mathit{mem}}(\neg, \land_\ell, \lor_\ell)$:
open derivability coincides with equality of mem-basic forms over $A \oplus V$. -/
theorem cpMemMixedProv_iff_mbfMixed_asClosed {A : Type u} {V : Type v}
    [DecidableEq A] [DecidableEq V] (s t : MixedTerm A V) :
    CPMemMixedProv s t ↔ mbfMixed s.asClosed = mbfMixed t.asClosed := by
  constructor
  · intro h
    exact (cpMemMixedProv_iff_memValCong s.asClosed t.asClosed).mp (cpMemMixedProv_asClosed h)
  · intro h
    have hc : CPMemMixedProv s.asClosed t.asClosed :=
      (cpMemMixedProv_iff_memValCong s.asClosed t.asClosed).mpr h
    simpa [MixedTerm.ofClosedSum_asClosed] using cpMemMixedProv_ofClosedSum hc

end Papers.arxiv_2203_09321
