module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Implication in weakly and dually weakly orthomodular lattices",
arXiv:2208.03759, https://arxiv.org/abs/2208.03759 (DOI: 10.1007/978-3-030-52163-9_4).
Original paper copyright (c) 2022 Ivan Chajda and Helmut Länger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Lattice.ModularHeightTwo
public import PaperLib.Order.Lattice.WeaklyOrthomodular.LeftResiduatedGroupoid
public import Papers.arxiv_2208_03759.WImplication

/-!
# Residuation, Left Residuated l-Groupoids, and Concrete Counterexamples

Formalization of the residuation results and non-orthomodular lattice examples from Ivan Chajda
and Helmut Länger, *Implication in weakly and dually weakly orthomodular lattices*
(`main.tex`), covering:

- The residuation product $x \odot y := (x \sqcup y') \sqcap y$ (`resMul`) and the modus ponens
  inequality $a \le b \to c \implies a \odot b \le c$ on dually weakly orthomodular lattices.
- The non-involutive five-element example on $\mathrm{M}_3$ (`m3NonInvCompl`) satisfying
  $((x')')' = x'$ while failing double negation, and the residuation equivalence
  $a \odot (b')' \le c \iff a \le (b')' \to c$ together with $(x \to y) \odot x = x \sqcap y$.
- The full conversion theorem showing that every bounded or nonempty lattice that is both weakly
  and dually weakly orthomodular and satisfies double negation forms a left residuated l-groupoid
  with $(x \to y) \odot x = x \sqcap y$, $a \odot b = a \iff a \le b$, and
  $a \to b = b \iff a' \le b$.
- The ten-element lattice (`TenElemLattice`) with a non-antitone, involutive, both weakly and
  dually weakly orthomodular complementation, and the converse theorem recovering weak and dual
  weak orthomodularity plus double negation from left residuated l-groupoids.

## Main declarations

- `Papers.arxiv_2208_03759.LeftResiduatedLGroupoid`: transparent recall of left residuated
  l-groupoids.
- `Papers.arxiv_2208_03759.resMul`,
  `Papers.arxiv_2208_03759.resMul_le_of_le_wImplication`: residuation multiplication and
  Lemma `\label{lem1}`.
- `Papers.arxiv_2208_03759.m3NonInvCompl`,
  `Papers.arxiv_2208_03759.resMul_wImplication_eq_inf`,
  `Papers.arxiv_2208_03759.resMul_tripleCompl_le_iff`: five-element non-involutive example
  and Theorem `\label{th5}`.
- `Papers.arxiv_2208_03759.toLeftResiduatedLGroupoidOfBounded`,
  `Papers.arxiv_2208_03759.toLeftResiduatedLGroupoid`,
  `Papers.arxiv_2208_03759.resMul_eq_left_iff`,
  `Papers.arxiv_2208_03759.wImplication_eq_right_iff`: left residuated l-groupoid
  construction and characterizations.
- `Papers.arxiv_2208_03759.TenElemLattice`,
  `Papers.arxiv_2208_03759.TenElemLattice.a_le_f_and_not_compl_f_le_compl_a`: the ten-element
  non-orthomodular involutive weakly and dually weakly orthomodular lattice and explicit
  non-antitonicity witness.
- `Papers.arxiv_2208_03759.isWeaklyAndDuallyWeaklyOfLeftResiduatedLGroupoid`: converse
  characterization of left residuated l-groupoids.

## Source correspondence

References `main.tex`:
- Lemma (`\label{lem1}`, lines 464–471): `resMul`, `resMul_le_of_le_wImplication`.
- Example on $\mathrm{M}_3$ (lines 481–490): `m3NonInvCompl`,
  `isWeaklyOrthomodular_m3NonInvCompl`, `isDuallyWeaklyOrthomodular_m3NonInvCompl`,
  `m3NonInvCompl_triple`, `not_involutive_m3NonInvCompl`.
- Theorem (`\label{th5}`, lines 491–501): `resMul_wImplication_eq_inf`,
  `resMul_tripleCompl_le_iff`.
- Definition (`\label{def2}`, lines 517–519): `LeftResiduatedLGroupoid`.
- Theorem (`\label{th4}`, lines 523–538): `resMul_le_iff_le_wImplication`,
  `toLeftResiduatedLGroupoidOfBounded`, `toLeftResiduatedLGroupoid`, `resMul_eq_left_iff`,
  `wImplication_eq_right_iff`.
- Example (Fig. 2, lines 557–611): `TenElemLattice`, `TenElemLattice.instLattice`,
  `TenElemLattice.instBoundedOrder`, `TenElemLattice.instCompl`,
  `TenElemLattice.instIsWeaklyOrthomodularLattice`,
  `TenElemLattice.instIsDuallyWeaklyOrthomodularLattice`, `TenElemLattice.involutive_compl`,
  `TenElemLattice.a_le_f_and_not_compl_f_le_compl_a`, `TenElemLattice.not_compl_anti`,
  `TenElemLattice.instLeftResiduatedLGroupoid`.
- Converse Theorem (lines 615–623): `isWeaklyAndDuallyWeaklyOfLeftResiduatedLGroupoid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_03759

open PaperLib hiding LeftResiduatedLGroupoid

/-- A *left residuated l-groupoid* is a bounded lattice equipped with a binary multiplication
with unit `⊤` and a binary implication satisfying $x \odot y \le z \iff x \le y \to z$. -/
abbrev LeftResiduatedLGroupoid := PaperLib.LeftResiduatedLGroupoid

section ResMulDefs

variable {L : Type*} [Lattice L]

/-- Residuation product $x \odot y := (x \sqcup c(y)) \sqcap y$ associated with a unary operation
$c : L \to L$. -/
@[expose] def resMul (c : L → L) (x y : L) : L :=
  (x ⊔ c y) ⊓ y

/-- Definitional expansion of `resMul`. -/
lemma resMul_def (c : L → L) (x y : L) :
    resMul c x y = (x ⊔ c y) ⊓ y :=
  rfl

/-- Evaluation lemma for `resMul`. -/
@[simp, grind =]
lemma resMul_apply (c : L → L) (x y : L) :
    resMul c x y = (x ⊔ c y) ⊓ y :=
  rfl

end ResMulDefs

section LemmaAndTripleNegation

variable {L : Type*} [Lattice L]

/-- Modus ponens residuation inequality: in a dually weakly orthomodular lattice
$(L, \sqcup, \sqcap, c)$, $a \le b \to d$ implies $a \odot b \le d$. -/
theorem resMul_le_of_le_wImplication {c : L → L} (hc : IsDuallyWeaklyOrthomodular c)
    {a b d : L} (h : a ≤ wImplication c b d) : resMul c a b ≤ d := by
  have h1 : (a ⊔ c b) ⊓ b ≤ (wImplication c b d ⊔ c b) ⊓ b :=
    inf_le_inf_right b (sup_le_sup_right h (c b))
  have h2 : (wImplication c b d ⊔ c b) ⊓ b = b ⊓ ((b ⊓ d) ⊔ c b) := by
    rw [wImplication_apply, sup_comm (c b) (b ⊓ d), sup_assoc, sup_idem, inf_comm]
  have h3 : b ⊓ ((b ⊓ d) ⊔ c b) = b ⊓ d :=
    ((isDuallyWeaklyOrthomodular_iff_le_imp.mp hc) (inf_le_left : b ⊓ d ≤ b)).symm
  calc
    resMul c a b = (a ⊔ c b) ⊓ b := rfl
    _ ≤ (wImplication c b d ⊔ c b) ⊓ b := h1
    _ = b ⊓ d := h2.trans h3
    _ ≤ d := inf_le_right

/-- Residuation cancellation identity $(x \to y) \odot x = x \sqcap y$ in any dually weakly
orthomodular lattice. -/
theorem resMul_wImplication_eq_inf {c : L → L} (hc : IsDuallyWeaklyOrthomodular c) (x y : L) :
    resMul c (wImplication c x y) x = x ⊓ y := by
  have h1 : resMul c (wImplication c x y) x = x ⊓ ((x ⊓ y) ⊔ c x) := by
    rw [resMul_apply, wImplication_apply, sup_comm (c x) (x ⊓ y), sup_assoc, sup_idem, inf_comm]
  exact h1.trans ((isDuallyWeaklyOrthomodular_iff_le_imp.mp hc) inf_le_left).symm

/-- Triple-negation residuation equivalence: in a weakly and dually weakly orthomodular lattice
satisfying $c(c(c(x))) = c(x)$, one has $a \odot c(c(b)) \le d \iff a \le c(c(b)) \to d$. -/
theorem resMul_tripleCompl_le_iff {c : L → L} (hcw : IsWeaklyOrthomodular c)
    (hcd : IsDuallyWeaklyOrthomodular c) (h3 : ∀ x : L, c (c (c x)) = c x) (a b d : L) :
    resMul c a (c (c b)) ≤ d ↔ a ≤ wImplication c (c (c b)) d := by
  refine ⟨fun h ↦ ?_, fun h ↦ resMul_le_of_le_wImplication hcd h⟩
  have hwm : a ⊔ c b = c b ⊔ ((a ⊔ c b) ⊓ c (c b)) :=
    (isWeaklyOrthomodular_iff_le_imp.mp hcw) le_sup_right
  have hres : (a ⊔ c b) ⊓ c (c b) = resMul c a (c (c b)) := by
    rw [resMul_apply, h3 b]
  have hle : resMul c a (c (c b)) ≤ c (c b) := inf_le_right
  have hmeet : c (c b) ⊓ resMul c a (c (c b)) = resMul c a (c (c b)) :=
    inf_eq_right.mpr hle
  calc
    a ≤ a ⊔ c b := le_sup_left
    _ = c b ⊔ ((a ⊔ c b) ⊓ c (c b)) := hwm
    _ = c (c (c b)) ⊔ (c (c b) ⊓ resMul c a (c (c b))) := by rw [h3 b, hres, hmeet]
    _ ≤ c (c (c b)) ⊔ (c (c b) ⊓ d) := sup_le_sup_left (inf_le_inf_left (c (c b)) h) _
    _ = wImplication c (c (c b)) d := rfl

end LemmaAndTripleNegation

section M3NonInvolutiveExample

/-- Non-involutive unary operation on $\mathrm{M}_3$ (`ModularM (Fin 3)`):
$0' = 1$, $a' = b$, $b' = c$, $c' = b$, $1' = 0$. -/
@[expose] def m3NonInvCompl : ModularM (Fin 3) → ModularM (Fin 3)
  | .bot => .top
  | .atom 0 => .atom 1
  | .atom 1 => .atom 2
  | .atom 2 => .atom 1
  | .top => .bot

/-- Evaluation of `m3NonInvCompl` on `bot`. -/
@[simp, grind =] lemma m3NonInvCompl_bot : m3NonInvCompl .bot = .top := rfl
/-- Evaluation of `m3NonInvCompl` on `atom 0`. -/
@[simp, grind =] lemma m3NonInvCompl_atom0 : m3NonInvCompl (.atom 0) = .atom 1 := rfl
/-- Evaluation of `m3NonInvCompl` on `atom 1`. -/
@[simp, grind =] lemma m3NonInvCompl_atom1 : m3NonInvCompl (.atom 1) = .atom 2 := rfl
/-- Evaluation of `m3NonInvCompl` on `atom 2`. -/
@[simp, grind =] lemma m3NonInvCompl_atom2 : m3NonInvCompl (.atom 2) = .atom 1 := rfl
/-- Evaluation of `m3NonInvCompl` on `top`. -/
@[simp, grind =] lemma m3NonInvCompl_top : m3NonInvCompl .top = .bot := rfl

private lemma m3NonInvCompl_atom_ne (i : Fin 3) :
    ∃ j : Fin 3, m3NonInvCompl (.atom i) = .atom j ∧ i ≠ j := by
  fin_cases i
  · exact ⟨1, rfl, by decide⟩
  · exact ⟨2, rfl, by decide⟩
  · exact ⟨1, rfl, by decide⟩

/-- `m3NonInvCompl` is weakly orthomodular on `ModularM (Fin 3)`. -/
theorem isWeaklyOrthomodular_m3NonInvCompl : IsWeaklyOrthomodular m3NonInvCompl := by
  rw [isWeaklyOrthomodular_iff_le_imp]
  intro x y hxy
  rcases ModularM.le_def.mp hxy with rfl | rfl | rfl
  · simp
  · rcases x with _ | i | _
    · simp
    · obtain ⟨j, hj, hij⟩ := m3NonInvCompl_atom_ne i
      rw [hj, ModularM.top_inf, ModularM.atom_sup_atom_of_ne hij]
    · simp
  · simp

/-- `m3NonInvCompl` is dually weakly orthomodular on `ModularM (Fin 3)`. -/
theorem isDuallyWeaklyOrthomodular_m3NonInvCompl : IsDuallyWeaklyOrthomodular m3NonInvCompl := by
  rw [isDuallyWeaklyOrthomodular_iff_le_imp]
  intro x y hxy
  rcases ModularM.le_def.mp hxy with rfl | rfl | rfl
  · rcases y with _ | j | _
    · simp
    · obtain ⟨k, hk, hjk⟩ := m3NonInvCompl_atom_ne j
      rw [hk, ModularM.bot_sup, ModularM.atom_inf_atom_of_ne hjk]
    · simp
  · simp
  · simp

/-- `m3NonInvCompl` satisfies the intuitionistic triple-negation identity $((x')')' = x'$. -/
theorem m3NonInvCompl_triple (x : ModularM (Fin 3)) :
    m3NonInvCompl (m3NonInvCompl (m3NonInvCompl x)) = m3NonInvCompl x := by
  rcases x with _ | i | _
  · rfl
  · fin_cases i <;> rfl
  · rfl

/-- `m3NonInvCompl` fails the double negation law since `(a')' = c ≠ a`. -/
theorem not_involutive_m3NonInvCompl : ¬ Function.Involutive m3NonInvCompl := by
  intro hinv
  have h : m3NonInvCompl (m3NonInvCompl (.atom 0)) = .atom 0 := hinv (.atom 0)
  simp only [m3NonInvCompl_atom0, m3NonInvCompl_atom1] at h
  exact absurd h (by decide)

/-- Non-vacuity witness for triple-negation residuation on the non-involutive five-element lattice
`(ModularM (Fin 3), m3NonInvCompl)`. -/
theorem m3NonInvCompl_tripleCompl_iff (a b d : ModularM (Fin 3)) :
    resMul m3NonInvCompl a (m3NonInvCompl (m3NonInvCompl b)) ≤ d ↔
      a ≤ wImplication m3NonInvCompl (m3NonInvCompl (m3NonInvCompl b)) d :=
  resMul_tripleCompl_le_iff isWeaklyOrthomodular_m3NonInvCompl
    isDuallyWeaklyOrthomodular_m3NonInvCompl m3NonInvCompl_triple a b d

end M3NonInvolutiveExample

section LeftResiduatedConstruction

/-- Core residuation equivalence $a \odot b \le d \iff a \le b \to d$ in any lattice with a
weakly and dually weakly orthomodular involution $c$. -/
theorem resMul_le_iff_le_wImplication {L : Type*} [Lattice L] {c : L → L}
    (hcw : IsWeaklyOrthomodular c) (hcd : IsDuallyWeaklyOrthomodular c)
    (hinv : Function.Involutive c) (a b d : L) :
    resMul c a b ≤ d ↔ a ≤ wImplication c b d := by
  have heq := resMul_tripleCompl_le_iff hcw hcd (fun x ↦ by rw [hinv]) a b d
  simpa only [hinv b] using heq

/-- Bounded left residuated l-groupoid construction: every bounded weakly and dually weakly
orthomodular lattice satisfying double negation forms a `LeftResiduatedLGroupoid` with
`mul = resMul Compl.compl` and `imp = wImplication Compl.compl`. -/
@[expose, instance_reducible]
def toLeftResiduatedLGroupoidOfBounded {L : Type*} [Lattice L] [BoundedOrder L] [Compl L]
    [IsWeaklyOrthomodularLattice L] [IsDuallyWeaklyOrthomodularLattice L]
    (hinv : Function.Involutive (Compl.compl : L → L)) :
    LeftResiduatedLGroupoid L where
  mul := resMul Compl.compl
  imp := wImplication Compl.compl
  mul_top x := by
    rw [resMul_apply, IsDuallyWeaklyOrthomodularLattice.compl_top, sup_bot_eq, inf_top_eq]
  top_mul x := by
    rw [resMul_apply, top_sup_eq, top_inf_eq]
  mul_le_iff_le_imp := resMul_le_iff_le_wImplication
    IsWeaklyOrthomodularLattice.isWeaklyOrthomodular
    IsDuallyWeaklyOrthomodularLattice.isDuallyWeaklyOrthomodular hinv

/-- Multiplication in `toLeftResiduatedLGroupoidOfBounded` equals `resMul Compl.compl`. -/
@[simp, grind =]
theorem toLeftResiduatedLGroupoidOfBounded_mul {L : Type*} [Lattice L] [BoundedOrder L] [Compl L]
    [IsWeaklyOrthomodularLattice L] [IsDuallyWeaklyOrthomodularLattice L]
    (hinv : Function.Involutive (Compl.compl : L → L)) (x y : L) :
    (toLeftResiduatedLGroupoidOfBounded hinv).mul x y = resMul Compl.compl x y :=
  rfl

/-- Residual implication in `toLeftResiduatedLGroupoidOfBounded` equals
`wImplication Compl.compl`. -/
@[simp, grind =]
theorem toLeftResiduatedLGroupoidOfBounded_imp {L : Type*} [Lattice L] [BoundedOrder L] [Compl L]
    [IsWeaklyOrthomodularLattice L] [IsDuallyWeaklyOrthomodularLattice L]
    (hinv : Function.Involutive (Compl.compl : L → L)) (x y : L) :
    (toLeftResiduatedLGroupoidOfBounded hinv).imp x y = wImplication Compl.compl x y :=
  rfl

/-- Every nonempty lattice that is both weakly and dually weakly orthomodular and satisfies double
negation is bounded (via `IsWeaklyOrthomodularLattice.toBoundedOrder`) and forms a
`LeftResiduatedLGroupoid` under `resMul Compl.compl` and `wImplication Compl.compl`. -/
@[expose, instance_reducible]
noncomputable def toLeftResiduatedLGroupoid {L : Type*} [Lattice L] [Compl L]
    [IsWeaklyOrthomodularLattice L] [IsDuallyWeaklyOrthomodularLattice L] [Nonempty L]
    (hinv : Function.Involutive (Compl.compl : L → L)) :
    LeftResiduatedLGroupoid L where
  toBoundedOrder := IsWeaklyOrthomodularLattice.toBoundedOrder
  mul := resMul Compl.compl
  imp := wImplication Compl.compl
  mul_top x := by
    let _ : BoundedOrder L := IsWeaklyOrthomodularLattice.toBoundedOrder
    rw [resMul_apply, IsDuallyWeaklyOrthomodularLattice.compl_top, sup_bot_eq, inf_top_eq]
  top_mul x := by
    let _ : OrderTop L := IsWeaklyOrthomodularLattice.toOrderTop
    rw [resMul_apply, top_sup_eq, top_inf_eq]
  mul_le_iff_le_imp := resMul_le_iff_le_wImplication
    IsWeaklyOrthomodularLattice.isWeaklyOrthomodular
    IsDuallyWeaklyOrthomodularLattice.isDuallyWeaklyOrthomodular hinv

/-- Multiplication in `toLeftResiduatedLGroupoid` equals `resMul Compl.compl`. -/
@[simp, grind =]
theorem toLeftResiduatedLGroupoid_mul {L : Type*} [Lattice L] [Compl L]
    [IsWeaklyOrthomodularLattice L] [IsDuallyWeaklyOrthomodularLattice L] [Nonempty L]
    (hinv : Function.Involutive (Compl.compl : L → L)) (x y : L) :
    (toLeftResiduatedLGroupoid hinv).mul x y = resMul Compl.compl x y :=
  rfl

/-- Residual implication in `toLeftResiduatedLGroupoid` equals `wImplication Compl.compl`. -/
@[simp, grind =]
theorem toLeftResiduatedLGroupoid_imp {L : Type*} [Lattice L] [Compl L]
    [IsWeaklyOrthomodularLattice L] [IsDuallyWeaklyOrthomodularLattice L] [Nonempty L]
    (hinv : Function.Involutive (Compl.compl : L → L)) (x y : L) :
    (toLeftResiduatedLGroupoid hinv).imp x y = wImplication Compl.compl x y :=
  rfl

/-- Left-fixed characterization of residuation product in any dually weakly orthomodular lattice:
$a \odot b = a \iff a \le b$. -/
theorem resMul_eq_left_iff {L : Type*} [Lattice L] {c : L → L}
    (hcd : IsDuallyWeaklyOrthomodular c) (a b : L) :
    resMul c a b = a ↔ a ≤ b := by
  refine ⟨fun h ↦ h ▸ inf_le_right, fun hab ↦ ?_⟩
  rw [resMul_apply, inf_comm]
  exact ((isDuallyWeaklyOrthomodular_iff_le_imp.mp hcd) hab).symm

/-- Right-fixed characterization of W-implication in any weakly orthomodular lattice with
involution: $a \to b = b \iff a' \le b$. -/
theorem wImplication_eq_right_iff {L : Type*} [Lattice L] {c : L → L}
    (hcw : IsWeaklyOrthomodular c) (hinv : Function.Involutive c) (a b : L) :
    wImplication c a b = b ↔ c a ≤ b := by
  refine ⟨fun h ↦ h ▸ le_sup_left, fun hca ↦ ?_⟩
  have hwm := (isWeaklyOrthomodular_iff_le_imp.mp hcw) hca
  rw [hinv a] at hwm
  rw [wImplication_apply, inf_comm]
  exact hwm.symm

end LeftResiduatedConstruction

section TenElementExample

/-- The ten-element non-orthomodular lattice with bottom `zero`, atoms `a, b, c, d`, coatoms
`e, f, g, h`, and top `one`. -/
inductive TenElemLattice : Type
  /-- Bottom element `0`. -/
  | zero
  /-- Atom `a` covered by `e` and `f`. -/
  | a
  /-- Atom `b` covered by `e` and `g`. -/
  | b
  /-- Atom `c` covered by `e` and `h`. -/
  | c
  /-- Atom `d` covered by `f`, `g`, and `h`. -/
  | d
  /-- Coatom `e` covering `a`, `b`, and `c`. -/
  | e
  /-- Coatom `f` covering `a` and `d`. -/
  | f
  /-- Coatom `g` covering `b` and `d`. -/
  | g
  /-- Coatom `h` covering `c` and `d`. -/
  | h
  /-- Top element `1`. -/
  | one

namespace TenElemLattice

/-- Canonical index in `Fin 10` for `TenElemLattice`. -/
@[expose] def toFin : TenElemLattice → Fin 10
  | .zero => 0
  | .a => 1
  | .b => 2
  | .c => 3
  | .d => 4
  | .e => 5
  | .f => 6
  | .g => 7
  | .h => 8
  | .one => 9

/-- Injectivity of the index encoding `TenElemLattice.toFin`. -/
lemma toFin_injective : Function.Injective toFin := by
  intro x y h
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

/-- Kernel-reducible `DecidableEq` instance on `TenElemLattice`. -/
instance instDecidableEq : DecidableEq TenElemLattice :=
  fun x y ↦ decidable_of_iff (x.toFin = y.toFin)
    ⟨fun h ↦ toFin_injective h, congrArg toFin⟩

/-- `TenElemLattice` is nontrivial (`zero ≠ one`). -/
instance instNontrivial : Nontrivial TenElemLattice :=
  ⟨⟨.zero, .one, fun h ↦ nomatch h⟩⟩

/-- Boolean componentwise comparison on 4-tuples of Booleans. -/
@[expose] def le4 (u v : Bool × Bool × Bool × Bool) : Bool :=
  (!u.1 || v.1) && (!u.2.1 || v.2.1) && (!u.2.2.1 || v.2.2.1) && (!u.2.2.2 || v.2.2.2)

/-- Boolean componentwise meet on 4-tuples of Booleans. -/
@[expose] def inf4 (u v : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  (u.1 && v.1, u.2.1 && v.2.1, u.2.2.1 && v.2.2.1, u.2.2.2 && v.2.2.2)

/-- Down-set of atoms below an element of `TenElemLattice` encoded in
`Bool × Bool × Bool × Bool`. -/
@[expose] def atomsBelow : TenElemLattice → Bool × Bool × Bool × Bool
  | .zero => (false, false, false, false)
  | .a => (true, false, false, false)
  | .b => (false, true, false, false)
  | .c => (false, false, true, false)
  | .d => (false, false, false, true)
  | .e => (true, true, true, false)
  | .f => (true, false, false, true)
  | .g => (false, true, false, true)
  | .h => (false, false, true, true)
  | .one => (true, true, true, true)

/-- Inverse decoding from `atomsBelow` images back to `TenElemLattice` (used for binary meets). -/
@[expose] def ofAtomsBelow : Bool × Bool × Bool × Bool → TenElemLattice
  | (false, false, false, false) => .zero
  | (true, false, false, false) => .a
  | (false, true, false, false) => .b
  | (false, false, true, false) => .c
  | (false, false, false, true) => .d
  | (true, true, true, false) => .e
  | (true, false, false, true) => .f
  | (false, true, false, true) => .g
  | (false, false, true, true) => .h
  | (true, true, true, true) => .one
  | _ => .zero

/-- Up-set of coatoms above an element of `TenElemLattice` encoded in
`Bool × Bool × Bool × Bool`. -/
@[expose] def aboveCoatoms : TenElemLattice → Bool × Bool × Bool × Bool
  | .zero => (true, true, true, true)
  | .a => (true, true, false, false)
  | .b => (true, false, true, false)
  | .c => (true, false, false, true)
  | .d => (false, true, true, true)
  | .e => (true, false, false, false)
  | .f => (false, true, false, false)
  | .g => (false, false, true, false)
  | .h => (false, false, false, true)
  | .one => (false, false, false, false)

/-- Inverse decoding from `aboveCoatoms` images back to `TenElemLattice` (used for binary joins). -/
@[expose] def ofAboveCoatoms : Bool × Bool × Bool × Bool → TenElemLattice
  | (true, true, true, true) => .zero
  | (true, true, false, false) => .a
  | (true, false, true, false) => .b
  | (true, false, false, true) => .c
  | (false, true, true, true) => .d
  | (true, false, false, false) => .e
  | (false, true, false, false) => .f
  | (false, false, true, false) => .g
  | (false, false, false, true) => .h
  | (false, false, false, false) => .one
  | _ => .one

/-- Decidable universal quantification over the ten-element carrier `TenElemLattice`. -/
instance instDecidableForall {P : TenElemLattice → Prop} [DecidablePred P] :
    Decidable (∀ x : TenElemLattice, P x) :=
  decidable_of_iff
    (P .zero ∧ P .a ∧ P .b ∧ P .c ∧ P .d ∧ P .e ∧ P .f ∧ P .g ∧ P .h ∧ P .one)
    ⟨fun ⟨h0, ha, hb, hc, hd, he, hf, hg, hh, h1⟩ x ↦ by cases x <;> assumption,
     fun h ↦ ⟨h _, h _, h _, h _, h _, h _, h _, h _, h _, h _⟩⟩

private lemma impBool_iff {x y : Bool} : (!x || y) = true ↔ (x = true → y = true) := by
  cases x <;> cases y <;> decide

private lemma le4_iff {u v : Bool × Bool × Bool × Bool} :
    le4 u v = true ↔
      ((u.1 = true → v.1 = true) ∧ (u.2.1 = true → v.2.1 = true) ∧
        (u.2.2.1 = true → v.2.2.1 = true) ∧ (u.2.2.2 = true → v.2.2.2 = true)) := by
  simp only [le4, Bool.and_eq_true, impBool_iff, and_assoc]

/-- Reflexivity of componentwise comparison `le4`. -/
lemma le4_refl (u : Bool × Bool × Bool × Bool) : le4 u u = true := by
  rw [le4_iff]
  exact ⟨id, id, id, id⟩

/-- Transitivity of componentwise comparison `le4`. -/
lemma le4_trans {u v w : Bool × Bool × Bool × Bool} (huv : le4 u v = true)
    (hvw : le4 v w = true) : le4 u w = true := by
  rw [le4_iff] at huv hvw ⊢
  exact ⟨fun h ↦ hvw.1 (huv.1 h), fun h ↦ hvw.2.1 (huv.2.1 h),
    fun h ↦ hvw.2.2.1 (huv.2.2.1 h), fun h ↦ hvw.2.2.2 (huv.2.2.2 h)⟩

/-- Antisymmetry of componentwise comparison `le4`. -/
lemma le4_antisymm {u v : Bool × Bool × Bool × Bool} (huv : le4 u v = true)
    (hvu : le4 v u = true) : u = v := by
  rw [le4_iff] at huv hvu
  have h1 : u.1 = v.1 := Bool.eq_iff_iff.mpr ⟨huv.1, hvu.1⟩
  have h2 : u.2.1 = v.2.1 := Bool.eq_iff_iff.mpr ⟨huv.2.1, hvu.2.1⟩
  have h3 : u.2.2.1 = v.2.2.1 := Bool.eq_iff_iff.mpr ⟨huv.2.2.1, hvu.2.2.1⟩
  have h4 : u.2.2.2 = v.2.2.2 := Bool.eq_iff_iff.mpr ⟨huv.2.2.2, hvu.2.2.2⟩
  rcases u with ⟨u1, u2, u3, u4⟩
  rcases v with ⟨v1, v2, v3, v4⟩
  cases h1; cases h2; cases h3; cases h4; rfl

/-- Left meet-bound property for `inf4` under `le4`. -/
lemma le4_inf_left (u v : Bool × Bool × Bool × Bool) : le4 (inf4 u v) u = true := by
  rw [le4_iff]
  simp only [inf4, Bool.and_eq_true]
  exact ⟨And.left, And.left, And.left, And.left⟩

/-- Right meet-bound property for `inf4` under `le4`. -/
lemma le4_inf_right (u v : Bool × Bool × Bool × Bool) : le4 (inf4 u v) v = true := by
  rw [le4_iff]
  simp only [inf4, Bool.and_eq_true]
  exact ⟨And.right, And.right, And.right, And.right⟩

/-- Greatest lower bound property for `inf4` under `le4`. -/
lemma le4_inf {w u v : Bool × Bool × Bool × Bool} (hwu : le4 w u = true)
    (hwv : le4 w v = true) : le4 w (inf4 u v) = true := by
  rw [le4_iff] at hwu hwv ⊢
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    simp [inf4, hwu.1, hwu.2.1, hwu.2.2.1, hwu.2.2.2, hwv.1, hwv.2.1, hwv.2.2.1, hwv.2.2.2, h]

/-- Injectivity of the atom down-set encoding `atomsBelow`. -/
lemma atomsBelow_inj : ∀ x y : TenElemLattice, atomsBelow x = atomsBelow y → x = y := by
  decide

/-- Order duality between the atom down-set encoding and coatom up-set encoding. -/
lemma le4_atomsBelow_iff_aboveCoatoms :
    ∀ x y : TenElemLattice,
      le4 (atomsBelow x) (atomsBelow y) = le4 (aboveCoatoms y) (aboveCoatoms x) := by
  decide

/-- Round-trip identity for binary meets encoded via `atomsBelow` and `ofAtomsBelow`. -/
lemma atomsBelow_inf :
    ∀ x y : TenElemLattice,
      atomsBelow (ofAtomsBelow (inf4 (atomsBelow x) (atomsBelow y))) =
        inf4 (atomsBelow x) (atomsBelow y) := by
  decide

/-- Round-trip identity for binary joins encoded via `aboveCoatoms` and `ofAboveCoatoms`. -/
lemma aboveCoatoms_sup :
    ∀ x y : TenElemLattice,
      aboveCoatoms (ofAboveCoatoms (inf4 (aboveCoatoms x) (aboveCoatoms y))) =
        inf4 (aboveCoatoms x) (aboveCoatoms y) := by
  decide

/-- Lattice structure on the ten-element non-orthomodular lattice `TenElemLattice`. -/
instance instLattice : Lattice TenElemLattice where
  le x y := le4 (atomsBelow x) (atomsBelow y) = true
  le_refl x := le4_refl (atomsBelow x)
  le_trans _ _ _ := le4_trans
  le_antisymm _ _ h₁ h₂ := atomsBelow_inj _ _ (le4_antisymm h₁ h₂)
  sup x y := ofAboveCoatoms (inf4 (aboveCoatoms x) (aboveCoatoms y))
  le_sup_left x y := by
    rw [le4_atomsBelow_iff_aboveCoatoms, aboveCoatoms_sup]
    exact le4_inf_left _ _
  le_sup_right x y := by
    rw [le4_atomsBelow_iff_aboveCoatoms, aboveCoatoms_sup]
    exact le4_inf_right _ _
  sup_le x y z hxz hyz := by
    rw [le4_atomsBelow_iff_aboveCoatoms, aboveCoatoms_sup]
    have hzx : le4 (aboveCoatoms z) (aboveCoatoms x) = true := by
      rw [← le4_atomsBelow_iff_aboveCoatoms]; exact hxz
    have hzy : le4 (aboveCoatoms z) (aboveCoatoms y) = true := by
      rw [← le4_atomsBelow_iff_aboveCoatoms]; exact hyz
    exact le4_inf hzx hzy
  inf x y := ofAtomsBelow (inf4 (atomsBelow x) (atomsBelow y))
  inf_le_left x y := by
    rw [atomsBelow_inf]
    exact le4_inf_left _ _
  inf_le_right x y := by
    rw [atomsBelow_inf]
    exact le4_inf_right _ _
  le_inf x y z hxy hxz := by
    rw [atomsBelow_inf]
    exact le4_inf hxy hxz

/-- Computable decidable order relation on `TenElemLattice`. -/
instance instDecidableLE :
    DecidableRel (· ≤ · : TenElemLattice → TenElemLattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (le4 (atomsBelow x) (atomsBelow y) = true))

/-- Bounded order on `TenElemLattice` with bottom `zero` and top `one`. -/
instance instBoundedOrder : BoundedOrder TenElemLattice where
  top := .one
  le_top x := by
    change le4 (atomsBelow x) (true, true, true, true) = true
    rw [le4_iff]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  bot := .zero
  bot_le x := by
    change le4 (false, false, false, false) (atomsBelow x) = true
    rw [le4_iff]
    exact ⟨fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h,
      fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h⟩

/-- Bottom element `⊥` of `TenElemLattice` is `zero`. -/
@[simp, grind =] lemma bot_eq : (⊥ : TenElemLattice) = .zero := rfl
/-- Top element `⊤` of `TenElemLattice` is `one`. -/
@[simp, grind =] lemma top_eq : (⊤ : TenElemLattice) = .one := rfl

/-- Unary complementation on `TenElemLattice`:
`0↔1`, `a↔g`, `b↔h`, `c↔f`, `d↔e`. -/
instance instCompl : Compl TenElemLattice where
  compl
    | .zero => .one
    | .a => .g
    | .b => .h
    | .c => .f
    | .d => .e
    | .e => .d
    | .f => .c
    | .g => .a
    | .h => .b
    | .one => .zero

/-- Evaluation of `ᶜ` on `zero`. -/
@[simp, grind =] lemma compl_zero : (TenElemLattice.zero)ᶜ = .one := rfl
/-- Evaluation of `ᶜ` on `a`. -/
@[simp, grind =] lemma compl_a : (TenElemLattice.a)ᶜ = .g := rfl
/-- Evaluation of `ᶜ` on `b`. -/
@[simp, grind =] lemma compl_b : (TenElemLattice.b)ᶜ = .h := rfl
/-- Evaluation of `ᶜ` on `c`. -/
@[simp, grind =] lemma compl_c : (TenElemLattice.c)ᶜ = .f := rfl
/-- Evaluation of `ᶜ` on `d`. -/
@[simp, grind =] lemma compl_d : (TenElemLattice.d)ᶜ = .e := rfl
/-- Evaluation of `ᶜ` on `e`. -/
@[simp, grind =] lemma compl_e : (TenElemLattice.e)ᶜ = .d := rfl
/-- Evaluation of `ᶜ` on `f`. -/
@[simp, grind =] lemma compl_f : (TenElemLattice.f)ᶜ = .c := rfl
/-- Evaluation of `ᶜ` on `g`. -/
@[simp, grind =] lemma compl_g : (TenElemLattice.g)ᶜ = .a := rfl
/-- Evaluation of `ᶜ` on `h`. -/
@[simp, grind =] lemma compl_h : (TenElemLattice.h)ᶜ = .b := rfl
/-- Evaluation of `ᶜ` on `one`. -/
@[simp, grind =] lemma compl_one : (TenElemLattice.one)ᶜ = .zero := rfl

/-- Double negation holds on `TenElemLattice`. -/
theorem involutive_compl : Function.Involutive (Compl.compl : TenElemLattice → TenElemLattice) := by
  intro x
  cases x <;> rfl

/-- `TenElemLattice` is a weakly orthomodular lattice. -/
instance instIsWeaklyOrthomodularLattice : IsWeaklyOrthomodularLattice TenElemLattice :=
  IsWeaklyOrthomodularLattice.ofLeImp (by decide)

/-- `TenElemLattice` is a dually weakly orthomodular lattice. -/
instance instIsDuallyWeaklyOrthomodularLattice :
    IsDuallyWeaklyOrthomodularLattice TenElemLattice :=
  IsDuallyWeaklyOrthomodularLattice.ofLeImp (by decide)

/-- Concrete non-antitonicity pair on `TenElemLattice`: `a ≤ f` while `fᶜ = c` and `aᶜ = g`
satisfy `¬ (fᶜ ≤ aᶜ)`. -/
theorem a_le_f_and_not_compl_f_le_compl_a :
    TenElemLattice.a ≤ .f ∧ (TenElemLattice.f)ᶜ = .c ∧ (TenElemLattice.a)ᶜ = .g ∧
      ¬ ((TenElemLattice.f)ᶜ ≤ (TenElemLattice.a)ᶜ) := by
  decide

/-- Non-antitonicity witness on `TenElemLattice`: `a ≤ f`, yet `fᶜ = c ≰ g = aᶜ`, so
`TenElemLattice` is not an ortholattice (hence not orthomodular) under `ᶜ`. -/
theorem not_compl_anti : ¬ (∀ ⦃x y : TenElemLattice⦄, x ≤ y → yᶜ ≤ xᶜ) := by
  intro hanti
  have haf : TenElemLattice.a ≤ .f := by decide
  have hcf : (TenElemLattice.f)ᶜ ≤ (TenElemLattice.a)ᶜ := hanti haf
  exact absurd hcf (by decide)

/-- Left residuated l-groupoid structure on `TenElemLattice` induced by
`toLeftResiduatedLGroupoidOfBounded`. -/
instance instLeftResiduatedLGroupoid : LeftResiduatedLGroupoid TenElemLattice :=
  toLeftResiduatedLGroupoidOfBounded involutive_compl

end TenElemLattice

end TenElementExample

section ConverseTheorem

/-- Converse Theorem: any left residuated l-groupoid satisfying `(x → ⊥) → ⊥ = x`,
`x ⊙ y = (x ⊔ (y → ⊥)) ⊓ y`, and `x → y = (x → ⊥) ⊔ (x ⊓ y)` induces a weakly and dually weakly
orthomodular involutive unary operation `x' := x → ⊥`. -/
theorem isWeaklyAndDuallyWeaklyOfLeftResiduatedLGroupoid {L : Type*} [LeftResiduatedLGroupoid L]
    (hinv : ∀ x : L,
      LeftResiduatedLGroupoidOps.imp (LeftResiduatedLGroupoidOps.imp x ⊥) ⊥ = x)
    (hmul : ∀ x y : L,
      LeftResiduatedLGroupoidOps.mul x y =
        (x ⊔ LeftResiduatedLGroupoidOps.imp y ⊥) ⊓ y)
    (himp : ∀ x y : L,
      LeftResiduatedLGroupoidOps.imp x y =
        LeftResiduatedLGroupoidOps.imp x ⊥ ⊔ (x ⊓ y)) :
    IsWeaklyOrthomodular (negOfImp (LeftResiduatedLGroupoidOps.imp (L := L))) ∧
      IsDuallyWeaklyOrthomodular (negOfImp (LeftResiduatedLGroupoidOps.imp (L := L))) ∧
      Function.Involutive (negOfImp (LeftResiduatedLGroupoidOps.imp (L := L))) := by
  refine ⟨?_, ?_, fun x ↦ hinv x⟩
  · rw [isWeaklyOrthomodular_iff_le_imp]
    intro a b hab
    have hmul_le :
        LeftResiduatedLGroupoidOps.mul b (LeftResiduatedLGroupoidOps.imp a ⊥) ≤ b := by
      rw [hmul, hinv a, sup_eq_left.mpr hab]
      exact inf_le_left
    have hle_imp :
        b ≤ LeftResiduatedLGroupoidOps.imp (LeftResiduatedLGroupoidOps.imp a ⊥) b :=
      (PaperLib.LeftResiduatedLGroupoid.mul_le_iff_le_imp _ _ _).mp hmul_le
    rw [himp, hinv a, inf_comm] at hle_imp
    exact le_antisymm hle_imp (sup_le hab inf_le_left)
  · rw [isDuallyWeaklyOrthomodular_iff_le_imp]
    intro a b hab
    have hle_imp : a ≤ LeftResiduatedLGroupoidOps.imp b a := by
      rw [himp, inf_eq_right.mpr hab]
      exact le_sup_right
    have hmul_le : LeftResiduatedLGroupoidOps.mul a b ≤ a :=
      PaperLib.LeftResiduatedLGroupoid.le_imp_iff.mp hle_imp
    rw [hmul, inf_comm] at hmul_le
    exact le_antisymm (le_inf hab le_sup_left) hmul_le

/-- Concrete joint non-vacuity witness for the Converse Theorem on the non-orthomodular ten-element
left residuated l-groupoid `TenElemLattice`. -/
theorem tenElemLattice_converse_witness :
    IsWeaklyOrthomodular (negOfImp (LeftResiduatedLGroupoidOps.imp (L := TenElemLattice))) ∧
      IsDuallyWeaklyOrthomodular
        (negOfImp (LeftResiduatedLGroupoidOps.imp (L := TenElemLattice))) ∧
      Function.Involutive
        (negOfImp (LeftResiduatedLGroupoidOps.imp (L := TenElemLattice))) := by
  apply isWeaklyAndDuallyWeaklyOfLeftResiduatedLGroupoid (L := TenElemLattice)
  · intro x
    simp only [toLeftResiduatedLGroupoidOfBounded_imp, wImplication_bot]
    exact TenElemLattice.involutive_compl x
  · intro x y
    simp only [toLeftResiduatedLGroupoidOfBounded_mul, toLeftResiduatedLGroupoidOfBounded_imp,
      wImplication_apply, inf_bot_eq, sup_bot_eq, resMul_apply]
  · intro x y
    simp only [toLeftResiduatedLGroupoidOfBounded_imp, wImplication_apply, inf_bot_eq, sup_bot_eq]

end ConverseTheorem

end Papers.arxiv_2208_03759
