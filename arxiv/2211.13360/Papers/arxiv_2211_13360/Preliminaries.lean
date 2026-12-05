module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Lopes, Manpreet Singh, "Constructing
   an infinite family of quandles from a quandle", arXiv:2211.13360,
   https://arxiv.org/abs/2211.13360. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2211_13360.GL2Classes

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Latin / $n$-Connectedness Criteria (Sections 1--2)

Formalization of Sections 1--2 of Pedro Lopes and Manpreet Singh, *Constructing an infinite family
of quandles from a quandle* (`arXiv:2211.13360`, `document.tex`,
lines 164--317), on canonical Mathlib/PaperLib quandle carriers (`Quandle`, `Subquandle`,
`Shelf.Trivial`, `Quandle.Conj`, `Quandle.ConjN`, `Quandle.Core`, `Quandle.Dihedral`,
`Rack.EnvelGroup`, `Rack.innerAut`, `Quandle.IsNQuandle`, `Quandle.type`, `Quandle.IsNConnected`,
`Shelf.IsLatin`, `Rack.IsConnected`, `Rack.IsInvolutory`) and shared definitions from `Defs.lean`.

The paper uses right-distributive quandles $(Q, *)$ with $(x * y) * z = (x * z) * (y * z)$ and
$x *_n y = y^{-n} x y^n$, corresponding on Mathlib's `Quandle` to `y ◃ x = x * y` and
`Quandle.ConjN (-n) G`, with right-conjugation $\eta : Q \to \mathrm{Conj}(\mathrm{As}(Q))$
modeled by `toEnvelGroupNegHom` into `Quandle.ConjN (-1) ((Rack.EnvelGroup Q)ᵐᵒᵖ)`.

## Main declarations

- **Section 1**: `quandle_existsUnique_act`, `quandle_invAct_self`, `exists_quandle_of_axioms`,
  `exists_quandle_of_right_axioms`, `coreMulZModEquivDihedral`, `conjNZeroEquivTrivial`,
  `conjNOneEquivConj`, `isConnected_dihedral_odd`, `not_isConnected_dihedral_even`,
  `isInvolutory_core`, `isLatin_imp_isOneConnected`, `isOneConnected_core_complexUnits`,
  `not_isLatin_core_complexUnits`, `isNConnected_congr`, `isNConnected_iff_not_isNConnected_lt`,
  `asGroupTrivialEquivFinsupp`, `toEnvelGroupNegHom`, `not_injective_toEnvelGroup_threeElement`,
  `exists_not_injective_toEnvelGroup`, `exists_not_injective_toEnvelGroupNeg`,
  `left_assoc_identity`, `foldZAct_zpow_foldZAct`, `exists_canonicalLeftWord_of_expr`,
  `isNQuandle_two_core`, `isNQuandle_mul`, `isFiniteType_of_finite`,
  `isFiniteType_of_isNQuandle`, `isNSubquandle_iff`.
- **Section 2**: `isLatin_iff_exists_bijective_leftMul`,
  `isLatin_of_pairwise_distinct_cycleLengths_of_unique_fix`, `isNConnected_of_point`,
  `isNConnected_iff_exists_point`.

## Source correspondence

`document.tex`:
- Section 1 (, lines 164--265)
- Section 2 (, lines 267--317)

## Formalization notes

None.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2211_13360

/-! ### Section 1: Preliminaries -/

section Section1

/-! #### Axioms and Basic Identities -/

/-- Axiom **Q2** in unique-existence form: for every `x y : Q`, there exists a unique `z : Q`
with `y ◃ z = x` (the paper's `x = z * y`). -/
theorem quandle_existsUnique_act {Q : Type*} [Quandle Q] (x y : Q) :
    ∃! z : Q, x = y ◃ z := by
  refine ⟨y ◃⁻¹ x, (Rack.act_invAct_eq y x).symm, fun z hz ↦ ?_⟩
  rw [hz, Rack.invAct_act_eq]

/-- Idempotency for the dual operation: `x ◃⁻¹ x = x` (the paper's `x *⁻¹ x = x`). -/
theorem quandle_invAct_self {Q : Type*} [Quandle Q] (x : Q) : x ◃⁻¹ x = x :=
  Quandle.fix_inv

/-- Constructing a canonical `Quandle Q` instance from axioms **Q1** (idempotency),
**Q2** (bijectivity of `z ↦ op y z`), and **Q3** (left self-distributivity). -/
theorem exists_quandle_of_axioms {Q : Type*} (op : Q → Q → Q)
    (hq1 : ∀ x : Q, op x x = x)
    (hq2 : ∀ x y : Q, ∃! z : Q, x = op y z)
    (hq3 : ∀ x y z : Q, op z (op y x) = op (op z y) (op z x)) :
    ∃ inst : Quandle Q, inst.act = op := by
  classical
  let invOp : Q → Q → Q := fun y x ↦ (hq2 x y).choose
  have hright : ∀ y x : Q, op y (invOp y x) = x := fun y x ↦ (hq2 x y).choose_spec.1.symm
  have hleft : ∀ y x : Q, invOp y (op y x) = x := fun y x ↦
    ((hq2 (op y x) y).choose_spec.2 x rfl).symm
  refine ⟨{
    act := op
    invAct := invOp
    self_distrib := fun {x y z} ↦ hq3 z y x
    left_inv := hleft
    right_inv := hright
    fix := fun {x} ↦ hq1 x
  }, rfl⟩

/-- Constructing a canonical `Quandle Q` instance from the paper's right-distributive axioms
**Q1** (`mul x x = x`), **Q2** (`∃! z, x = mul z y`), and **Q3**
(`mul (mul x y) z = mul (mul x z) (mul y z)`), with `y ◃ x = mul x y`. -/
theorem exists_quandle_of_right_axioms {Q : Type*} (mul : Q → Q → Q)
    (hq1 : ∀ x : Q, mul x x = x)
    (hq2 : ∀ x y : Q, ∃! z : Q, x = mul z y)
    (hq3 : ∀ x y z : Q, mul (mul x y) z = mul (mul x z) (mul y z)) :
    ∃ (_ : Quandle Q), ∀ x y : Q, y ◃ x = mul x y := by
  obtain ⟨qinst, hact⟩ := exists_quandle_of_axioms (fun y x ↦ mul x y) hq1 hq2 hq3
  exact ⟨qinst, fun x y ↦ congrFun (congrFun hact y) x⟩

/-! #### Core, Conjugation, and Dihedral Quandle Examples -/

/-- Canonical quandle isomorphism between the multiplicative core quandle
`Quandle.Core (Multiplicative (ZMod n))` and the dihedral quandle `Quandle.Dihedral n`. -/
def coreMulZModEquivDihedral (n : ℕ) :
    Quandle.Core (Multiplicative (ZMod n)) ≃◃ Quandle.Dihedral n where
  toFun x := Quandle.Dihedral.ofZMod (Multiplicative.toAdd x.val)
  invFun y := Quandle.Core.ofVal (Multiplicative.ofAdd (Quandle.Dihedral.toZMod y))
  left_inv x := Quandle.Core.ext (by simp)
  right_inv y := Quandle.Dihedral.ext (by simp)
  map_act' {x y} := Quandle.Dihedral.ext <| by
    simp only [Quandle.Core.act_eq, Quandle.Core.val_ofVal, Quandle.Dihedral.toZMod_act,
      Quandle.Dihedral.toZMod_ofZMod, toAdd_mul, toAdd_inv]
    ring

@[simp, grind =]
theorem coreMulZModEquivDihedral_apply (n : ℕ)
    (x : Quandle.Core (Multiplicative (ZMod n))) :
    coreMulZModEquivDihedral n x = Quandle.Dihedral.ofZMod (Multiplicative.toAdd x.val) := by rfl

@[simp, grind =]
theorem coreMulZModEquivDihedral_symm_apply (n : ℕ) (y : Quandle.Dihedral n) :
    (coreMulZModEquivDihedral n).symm y =
      Quandle.Core.ofVal (Multiplicative.ofAdd (Quandle.Dihedral.toZMod y)) := by rfl

/-- At `n = 0`, `Quandle.ConjN 0 G` is canonically isomorphic to the trivial quandle on `G`. -/
def conjNZeroEquivTrivial (G : Type*) [Group G] :
    Quandle.ConjN 0 G ≃◃ Shelf.Trivial G :=
  Quandle.conjNZeroEquivTrivial G

@[simp, grind =]
theorem conjNZeroEquivTrivial_apply {G : Type*} [Group G] (x : Quandle.ConjN 0 G) :
    conjNZeroEquivTrivial G x = Shelf.Trivial.ofVal x.val := by rfl

@[simp, grind =]
theorem conjNZeroEquivTrivial_symm_apply {G : Type*} [Group G] (y : Shelf.Trivial G) :
    (conjNZeroEquivTrivial G).symm y = Quandle.ConjN.ofVal y.val := by rfl

/-- At `n = 1` in the paper's right-conjugation convention `Quandle.ConjN (-1) G`, inversion gives
the canonical isomorphism `Quandle.ConjN (-1) G ≃◃ Quandle.Conj G`. -/
def conjNOneEquivConj (G : Type*) [Group G] :
    Quandle.ConjN (-1) G ≃◃ Quandle.Conj G :=
  (conjNNegEquiv 1 G).trans (Quandle.conjNOneEquivConj G)

@[simp, grind =]
theorem conjNOneEquivConj_apply {G : Type*} [Group G] (x : Quandle.ConjN (-1) G) :
    (conjNOneEquivConj G x : G) = x.val⁻¹ := by
  simp [conjNOneEquivConj]

@[simp, grind =]
theorem conjNOneEquivConj_symm_apply {G : Type*} [Group G] (y : Quandle.Conj G) :
    (conjNOneEquivConj G).symm y = Quandle.ConjN.ofVal ((y : G)⁻¹) := by
  simp [conjNOneEquivConj]

/-! #### Connectedness, Involutoriness, Latin Property, and $n$-Connectedness -/

/-- Every odd dihedral quandle $\mathrm{R}_{2n+1}$ is connected (`Rack.IsConnected`). -/
theorem isConnected_dihedral_odd (n : ℕ) : Rack.IsConnected (Quandle.Dihedral (2 * n + 1)) := by
  rw [Rack.isConnected_iff]
  refine ⟨inferInstance, fun x y ↦ ?_⟩
  let u : (ZMod (2 * n + 1))ˣ := ZMod.unitOfCoprime 2 (Odd.coprime_two_left ⟨n, rfl⟩)
  let a : ZMod (2 * n + 1) := ↑u⁻¹ * (Quandle.Dihedral.toZMod x + Quandle.Dihedral.toZMod y)
  refine ⟨⟨Rack.innerAut (Quandle.Dihedral.ofZMod a), Rack.innerAut_mem_innerAutSubgroup _⟩, ?_⟩
  ext
  change 2 * a - Quandle.Dihedral.toZMod x = Quandle.Dihedral.toZMod y
  have h2u : (2 : ZMod (2 * n + 1)) = (u : ZMod (2 * n + 1)) := by simp [u]
  have h2a : (2 : ZMod (2 * n + 1)) * a =
      Quandle.Dihedral.toZMod x + Quandle.Dihedral.toZMod y := by
    rw [h2u, ← mul_assoc, Units.mul_inv, one_mul]
  rw [h2a, add_sub_cancel_left]

private def dihedralEvenParityHom (n : ℕ) :
    Quandle.Dihedral (2 * n) →◃ Shelf.Trivial (ZMod 2) where
  toFun x := Shelf.Trivial.ofVal
    (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) (Quandle.Dihedral.toZMod x))
  map_act' {x y} := Shelf.Trivial.ext <| by
    simp only [Shelf.Trivial.act_eq, Quandle.Dihedral.toZMod_act, map_sub, map_mul, map_ofNat]
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hneg : ∀ u : ZMod 2, -u = u := by decide
    rw [h2, zero_mul, zero_sub, hneg]

private theorem surjective_dihedralEvenParityHom (n : ℕ) :
    Function.Surjective (dihedralEvenParityHom n) := by
  intro u
  rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) u.val with hu | hu
  · refine ⟨Quandle.Dihedral.ofZMod 0, Shelf.Trivial.ext ?_⟩
    change ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)
      (Quandle.Dihedral.toZMod (Quandle.Dihedral.ofZMod 0)) = u.val
    rw [Quandle.Dihedral.toZMod_ofZMod, map_zero, hu]
  · refine ⟨Quandle.Dihedral.ofZMod 1, Shelf.Trivial.ext ?_⟩
    change ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)
      (Quandle.Dihedral.toZMod (Quandle.Dihedral.ofZMod 1)) = u.val
    rw [Quandle.Dihedral.toZMod_ofZMod, map_one, hu]

/-- Every even dihedral quandle $\mathrm{R}_{2n}$ (including $n = 0$, where $\mathrm{R}_0$ is
indexed by $\mathbb{Z}$) is disconnected, since the parity map onto the 2-element trivial quandle
is surjective. -/
theorem not_isConnected_dihedral_even (n : ℕ) :
    ¬ Rack.IsConnected (Quandle.Dihedral (2 * n)) := by
  intro hconn
  have htriv : Rack.IsConnected (Shelf.Trivial (ZMod 2)) :=
    hconn.of_surjective (dihedralEvenParityHom n) (surjective_dihedralEvenParityHom n)
  exact not_subsingleton (ZMod 2) (Rack.isConnected_trivial_iff.mp htriv).2

/-- Every core quandle `Quandle.Core G` is involutory (`Rack.IsInvolutory`). -/
theorem isInvolutory_core {G : Type*} [Group G] : Rack.IsInvolutory (Quandle.Core G) := by
  rw [Rack.isInvolutory_iff]
  intro x y; ext
  simp only [Quandle.Core.act_eq, Quandle.Core.val_ofVal]
  group

/-- Every Latin quandle is $1$-connected. -/
theorem isLatin_imp_isOneConnected {Q : Type*} [Quandle Q] (h : Shelf.IsLatin Q) :
    Quandle.IsNConnected 1 Q := by
  rw [Quandle.isNConnected_one_iff]
  exact fun x ↦ (h x).surjective

/-- The core quandle $\mathrm{Core}(\mathbb{C}^*)$ is $1$-connected: for any
$x, y \in \mathbb{C}^*$, taking a square root $z$ of $x y$ yields $z \triangleright x = y$. -/
theorem isOneConnected_core_complexUnits : Quandle.IsNConnected 1 (Quandle.Core ℂˣ) := by
  rw [Quandle.isNConnected_one_iff]
  intro x y
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((x.val : ℂ) * (y.val : ℂ)) zero_lt_two
  have hr0 : r ≠ 0 := fun h0 ↦
    mul_ne_zero x.val.ne_zero y.val.ne_zero (by rw [← hr, h0]; norm_num)
  refine ⟨Quandle.Core.ofVal (Units.mk0 r hr0), Quandle.Core.ext (Units.ext ?_)⟩
  simp only [Quandle.Core.act_eq, Quandle.Core.val_ofVal, Units.val_mul, Units.val_mk0]
  have hr' : r * r = (x.val : ℂ) * (y.val : ℂ) := by simpa [sq] using hr
  calc r * ((x.val⁻¹ : ℂˣ) : ℂ) * r = (r * r) * ((x.val⁻¹ : ℂˣ) : ℂ) := by ring
    _ = ((x.val : ℂ) * ((x.val⁻¹ : ℂˣ) : ℂ)) * (y.val : ℂ) := by rw [hr']; ring
    _ = (y.val : ℂ) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- The core quandle $\mathrm{Core}(\mathbb{C}^*)$ is not Latin, since $1$ and $-1$ both satisfy
$z \triangleright 1 = 1$. -/
theorem not_isLatin_core_complexUnits : ¬ Shelf.IsLatin (Quandle.Core ℂˣ) := by
  intro hlat
  have hinj := (hlat (Quandle.Core.ofVal (1 : ℂˣ))).injective
  have heq : Quandle.Core.ofVal (1 : ℂˣ) ◃ Quandle.Core.ofVal (1 : ℂˣ) =
      Quandle.Core.ofVal (-1 : ℂˣ) ◃ Quandle.Core.ofVal (1 : ℂˣ) := by
    ext; simp [Quandle.Core.act_eq]
  have hval : (1 : ℂ) = (-1 : ℂ) :=
    congrArg (fun u : Quandle.Core ℂˣ ↦ (u.val : ℂ)) (hinj heq)
  norm_num at hval

/-- $n$-connectedness is a quandle isomorphism invariant. -/
theorem isNConnected_congr {n : ℕ} {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂) :
    Quandle.IsNConnected n Q₁ ↔ Quandle.IsNConnected n Q₂ :=
  Quandle.isNConnected_congr e

/-- Equivalence between the paper's recursive formulation of $n$-connectedness ("not $k$-connected
for $1 \le k < n$, and every pair is connected in at most $n$ steps") and `Quandle.IsNConnected`. -/
theorem isNConnected_iff_not_isNConnected_lt {n : ℕ} {Q : Type*} [Quandle Q] :
    Quandle.IsNConnected n Q ↔
      1 ≤ n ∧ Quandle.IsWithinConnected n Q ∧
        ∀ k : ℕ, 1 ≤ k → k < n → ¬ Quandle.IsNConnected k Q := by
  constructor
  · rintro ⟨hn, hwn, hnot⟩
    exact ⟨hn, hwn, fun k hk1 hk2 hkc ↦ hnot k hk1 hk2 hkc.2.1⟩
  · rintro ⟨hn, hwn, hnot⟩
    refine ⟨hn, hwn, fun k hk1 hk2 hwk ↦ ?_⟩
    classical
    have hex : ∃ m : ℕ, 1 ≤ m ∧ Quandle.IsWithinConnected m Q := ⟨k, hk1, hwk⟩
    let m₀ : ℕ := Nat.find hex
    have hm₀ : 1 ≤ m₀ ∧ Quandle.IsWithinConnected m₀ Q := Nat.find_spec hex
    exact hnot m₀ hm₀.1 (lt_of_le_of_lt (Nat.find_min' hex ⟨hk1, hwk⟩) hk2)
      ⟨hm₀.1, hm₀.2, fun j hj1 hjm hwj ↦ Nat.find_min hex hjm ⟨hj1, hwj⟩⟩

/-! #### Associated Group $\mathrm{As}(Q)$ and Non-Injectivity of $\eta$ -/

/-- For a trivial quandle on `X`, its associated group $\mathrm{As}(Q)$ is the free abelian group
on `X` (`Multiplicative (X →₀ ℤ)`). -/
noncomputable def asGroupTrivialEquivFinsupp (X : Type*) :
    Rack.EnvelGroup (Shelf.Trivial X) ≃* Multiplicative (X →₀ ℤ) :=
  Rack.EnvelGroup.trivialEquivFinsupp X

@[simp, grind =]
theorem asGroupTrivialEquivFinsupp_toEnvelGroup {X : Type*} (x : Shelf.Trivial X) :
    asGroupTrivialEquivFinsupp X (Rack.toEnvelGroup (Shelf.Trivial X) x) =
      Multiplicative.ofAdd (Finsupp.single x.val (1 : ℤ)) :=
  Rack.EnvelGroup.trivialEquivFinsupp_toEnvelGroup x

/-- The natural quandle homomorphism $\eta : Q \to \mathrm{Conj}(\mathrm{As}(Q))$ into the
paper's right-conjugation quandle `Quandle.ConjN (-1) ((Rack.EnvelGroup Q)ᵐᵒᵖ)`, sending `x` to
`MulOpposite.op (Rack.toEnvelGroup Q x)`. -/
def toEnvelGroupNegHom (Q : Type*) [Rack Q] :
    Q →◃ Quandle.ConjN (-1) ((Rack.EnvelGroup Q)ᵐᵒᵖ) where
  toFun x := Quandle.ConjN.ofVal (MulOpposite.op (Rack.toEnvelGroup Q x))
  map_act' {x y} := Quandle.ConjN.ext <| by
    simp only [Quandle.ConjN.act_eq, Quandle.ConjN.val_ofVal, zpow_neg_one, neg_neg, zpow_one,
      Rack.toEnvelGroup_act, MulOpposite.op_mul, MulOpposite.op_inv, mul_assoc]

@[simp, grind =]
theorem toEnvelGroupNegHom_apply {Q : Type*} [Rack Q] (x : Q) :
    toEnvelGroupNegHom Q x =
      Quandle.ConjN.ofVal (MulOpposite.op (Rack.toEnvelGroup Q x)) := by rfl

/-- On `ThreeElementNonInjectiveAs`, the natural map $\eta : Q \to \mathrm{As}(Q)$ identifies
`1` and `2`, hence is not injective. -/
theorem not_injective_toEnvelGroup_threeElement :
    ¬ Function.Injective (Rack.toEnvelGroup ThreeElementNonInjectiveAs) := by
  intro hinj
  have act_zero_one :
      ThreeElementNonInjectiveAs.ofFin 0 ◃ ThreeElementNonInjectiveAs.ofFin 1 =
        ThreeElementNonInjectiveAs.ofFin 2 := by
    rw [ThreeElementNonInjectiveAs.act_eq]; rfl
  have act_one_zero :
      ThreeElementNonInjectiveAs.ofFin 1 ◃ ThreeElementNonInjectiveAs.ofFin 0 =
        ThreeElementNonInjectiveAs.ofFin 0 := by
    rw [ThreeElementNonInjectiveAs.act_eq]; rfl
  let e0 := Rack.toEnvelGroup ThreeElementNonInjectiveAs (.ofFin 0)
  let e1 := Rack.toEnvelGroup ThreeElementNonInjectiveAs (.ofFin 1)
  let e2 := Rack.toEnvelGroup ThreeElementNonInjectiveAs (.ofFin 2)
  have hcomm : e1 * e0 * e1⁻¹ = e0 := by
    have h := (Rack.toEnvelGroup_act (R := ThreeElementNonInjectiveAs) (.ofFin 1) (.ofFin 0)).symm
    rw [act_one_zero] at h
    exact h
  have he01 : e0 * e1 = e1 * e0 := by
    calc e0 * e1 = (e1 * e0 * e1⁻¹) * e1 := by rw [hcomm]
      _ = e1 * e0 := by group
  have he2 : e2 = e0 * e1 * e0⁻¹ := by
    have h := Rack.toEnvelGroup_act (R := ThreeElementNonInjectiveAs) (.ofFin 0) (.ofFin 1)
    rw [act_zero_one] at h
    exact h
  have h12 : e1 = e2 := by rw [he2, he01]; group
  have hne : (ThreeElementNonInjectiveAs.ofFin 1 : ThreeElementNonInjectiveAs) ≠ .ofFin 2 :=
    fun h ↦ absurd (congrArg ThreeElementNonInjectiveAs.val h) (by decide)
  exact hne (hinj h12)

/-- There exists a finite quandle whose canonical map $\eta : Q \to \mathrm{As}(Q)$ fails to be
injective. -/
theorem exists_not_injective_toEnvelGroup :
    ∃ (Q : Type) (_ : Quandle Q), ¬ Function.Injective (Rack.toEnvelGroup Q) :=
  ⟨ThreeElementNonInjectiveAs, inferInstance, not_injective_toEnvelGroup_threeElement⟩

/-- There exists a finite quandle whose right-conjugation natural map
$\eta : Q \to \mathrm{Conj}(\mathrm{As}(Q))$ fails to be injective. -/
theorem exists_not_injective_toEnvelGroupNeg :
    ∃ (Q : Type) (_ : Quandle Q), ¬ Function.Injective (toEnvelGroupNegHom Q) :=
  ⟨ThreeElementNonInjectiveAs, inferInstance, fun hinj ↦
    not_injective_toEnvelGroup_threeElement fun _ _ hxy ↦ hinj (by simp [hxy])⟩

/-! #### Left Association Identity, Lemma , and Canonical Reduced Form -/

/-- Winker's left association identity for all integer exponents `d e : ℤ`:
`R_{R_z^e(y)}^d(x) = R_z^e(R_y^d(R_z^{-e}(x)))`
(corresponding to the paper's `x *^d (y *^e z) = ((x *^{-e} z) *^d y) *^e z`). -/
theorem left_assoc_identity {Q : Type*} [Quandle Q] (x y z : Q) (d e : ℤ) :
    (Rack.innerAut ((Rack.innerAut z ^ e) y) ^ d) x =
      (Rack.innerAut z ^ e) ((Rack.innerAut y ^ d) ((Rack.innerAut z ^ (-e)) x)) := by
  have h := Rack.zpow_innerAut_foldZAct x y d [(e, z)]
  simpa [Rack.foldZAct_cons, Rack.foldZAct_nil] using h

/-- Acting on a left-associated word `Rack.foldZAct a₀ l₁` by
`(Rack.innerAut (Rack.foldZAct b₀ l₂) ^ e₀)` collapses into a single left-associated word
`l₁ ++ l₂⁻¹ ++ [(e₀, b₀)] ++ l₂`. -/
theorem foldZAct_zpow_foldZAct {Q : Type*} [Quandle Q]
    (a₀ b₀ : Q) (e₀ : ℤ) (l₁ l₂ : List (ℤ × Q)) :
    (Rack.innerAut (Rack.foldZAct b₀ l₂) ^ e₀) (Rack.foldZAct a₀ l₁) =
      Rack.foldZAct a₀
        (l₁ ++ (l₂.reverse.map fun p ↦ (-p.1, p.2)) ++ [(e₀, b₀)] ++ l₂) := by
  rw [Rack.zpow_innerAut_foldZAct, ← Rack.foldZAct_append]
  simp only [List.append_assoc]

private theorem isCanonicalLeftWord_nil {Q : Type*} (a₀ : Q) :
    IsCanonicalLeftWord a₀ [] := by
  rw [isCanonicalLeftWord_def]
  exact ⟨by simp, trivial, List.IsChain.nil⟩

private theorem mem_signed_rev_append {Q : Type*} {l₁ l₂ : List (ℤ × Q)} {e₀ : ℤ} {b₀ : Q}
    (hl₁ : ∀ p ∈ l₁, p.1 = 1 ∨ p.1 = -1) (hl₂ : ∀ p ∈ l₂, p.1 = 1 ∨ p.1 = -1)
    (he₀ : e₀ = 1 ∨ e₀ = -1) :
    ∀ p ∈ l₁ ++ (l₂.reverse.map fun q ↦ (-q.1, q.2)) ++ [(e₀, b₀)] ++ l₂,
      p.1 = 1 ∨ p.1 = -1 := by
  intro p hp
  simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at hp
  rcases hp with ((hp | ⟨q, hq, rfl⟩) | rfl) | hp
  · exact hl₁ p hp
  · rcases hl₂ q hq with h | h <;> simp [h]
  · exact he₀
  · exact hl₂ p hp

private theorem exists_signedWord_of_expr {Q : Type*} [Quandle Q] (e : QuandleExpr Q) :
    ∃ (a₀ : Q) (l : List (ℤ × Q)),
      (∀ p ∈ l, p.1 = 1 ∨ p.1 = -1) ∧ Rack.foldZAct a₀ l = e.eval := by
  induction e with
  | atom q => exact ⟨q, [], by simp, (QuandleExpr.eval_atom q).symm⟩
  | act e₁ e₂ ih₁ ih₂ =>
    obtain ⟨a₀, l₁, hl₁, he₁⟩ := ih₁
    obtain ⟨b₀, l₂, hl₂, he₂⟩ := ih₂
    exact ⟨a₀, _, mem_signed_rev_append hl₁ hl₂ (Or.inl rfl), by
      rw [← foldZAct_zpow_foldZAct, he₁, he₂, zpow_one, Rack.innerAut_apply, QuandleExpr.eval_act]⟩
  | invAct e₁ e₂ ih₁ ih₂ =>
    obtain ⟨a₀, l₁, hl₁, he₁⟩ := ih₁
    obtain ⟨b₀, l₂, hl₂, he₂⟩ := ih₂
    exact ⟨a₀, _, mem_signed_rev_append hl₁ hl₂ (Or.inr rfl), by
      rw [← foldZAct_zpow_foldZAct, he₁, he₂, zpow_neg_one, Rack.innerAut_inv_apply,
        QuandleExpr.eval_invAct]⟩

private theorem signed_cancel_sum {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hne : a ≠ b) : a + b = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

private theorem exists_chainReduced_of_signedWord {Q : Type*} [Quandle Q] :
    ∀ k : ℕ, ∀ r : List (ℤ × Q), r.length ≤ k →
      (∀ q ∈ r, q.1 = 1 ∨ q.1 = -1) →
      ∃ r' : List (ℤ × Q), r'.length ≤ r.length ∧
        (∀ q ∈ r', q.1 = 1 ∨ q.1 = -1) ∧
        r'.IsChain (fun u v ↦ u.2 = v.2 → u.1 = v.1) ∧
        ∀ z : Q, Rack.foldZAct z r' = Rack.foldZAct z r := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    intro r hrlen hrpm
    cases r with
    | nil => exact ⟨[], le_rfl, by simp, List.IsChain.nil, fun _ ↦ rfl⟩
    | cons u t =>
      classical
      have htlen : t.length < k := by simp only [List.length_cons] at hrlen; omega
      obtain ⟨t', ht'_len, ht'_pm, ht'_ch, ht'_eq⟩ :=
        ihk t.length htlen t le_rfl (fun q hq ↦ hrpm q (List.mem_cons_of_mem u hq))
      cases t' with
      | nil =>
        refine ⟨[u], by simp, fun q hq ↦ ?_, List.IsChain.singleton u, fun z ↦ ?_⟩
        · rw [List.mem_singleton.mp hq]; exact hrpm u (List.mem_cons_self ..)
        · rw [Rack.foldZAct_cons, Rack.foldZAct_cons, ht'_eq]
      | cons v t'' =>
        by_cases hcancel : u.2 = v.2 ∧ u.1 ≠ v.1
        · have hsum := signed_cancel_sum (hrpm u (List.mem_cons_self ..))
            (ht'_pm v (List.mem_cons_self ..)) hcancel.2
          refine ⟨t'', by simp only [List.length_cons] at ht'_len ⊢; omega,
            fun q hq ↦ ht'_pm q (List.mem_cons_of_mem v hq), ht'_ch.tail, fun z ↦ ?_⟩
          rw [Rack.foldZAct_cons, ← ht'_eq, Rack.foldZAct_cons, hcancel.1,
            ← ShelfEquiv.mul_apply, ← zpow_add, add_comm, hsum, zpow_zero, ShelfEquiv.one_apply]
        · refine ⟨u :: v :: t'', by simp only [List.length_cons] at ht'_len ⊢; omega,
            fun q hq ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ hrpm u (List.mem_cons_self ..))
              (ht'_pm q),
            List.IsChain.cons_cons (fun huv ↦ by_contra fun hne ↦ hcancel ⟨huv, hne⟩) ht'_ch,
            fun z ↦ ht'_eq _⟩

private theorem exists_canonicalLeftWord_of_signedWord {Q : Type*} [Quandle Q] (a₀ : Q) :
    ∀ n : ℕ, ∀ l : List (ℤ × Q), l.length ≤ n →
      (∀ p ∈ l, p.1 = 1 ∨ p.1 = -1) →
      ∃ l' : List (ℤ × Q),
        IsCanonicalLeftWord a₀ l' ∧ Rack.foldZAct a₀ l' = Rack.foldZAct a₀ l := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hpm
    cases l with
    | nil => exact ⟨[], isCanonicalLeftWord_nil a₀, rfl⟩
    | cons p₁ rest =>
      classical
      by_cases hhead : a₀ = p₁.2
      · have hfix : (Rack.innerAut p₁.2 ^ p₁.1) a₀ = a₀ := by
          rw [← hhead, Quandle.zpow_innerAut_fix]
        obtain ⟨l', hcan, heq⟩ := ih rest.length
          (by simp only [List.length_cons] at hlen; omega) rest le_rfl
          (fun q hq ↦ hpm q (List.mem_cons_of_mem p₁ hq))
        exact ⟨l', hcan, by rw [heq, Rack.foldZAct_cons, hfix]⟩
      · obtain ⟨r', hr'_len, hr'_pm, hr'_ch, hr'_eq⟩ :=
          exists_chainReduced_of_signedWord rest.length rest le_rfl
            (fun q hq ↦ hpm q (List.mem_cons_of_mem p₁ hq))
        cases r' with
        | nil =>
          refine ⟨[p₁], ?_, by rw [Rack.foldZAct_cons, Rack.foldZAct_cons, hr'_eq]⟩
          rw [isCanonicalLeftWord_def]
          exact ⟨fun q hq ↦ (List.mem_singleton.mp hq) ▸ hpm p₁ (List.mem_cons_self ..),
            hhead, List.IsChain.singleton p₁⟩
        | cons p₂ r'' =>
          by_cases hcancel : p₁.2 = p₂.2 ∧ p₁.1 ≠ p₂.1
          · have hsum := signed_cancel_sum (hpm p₁ (List.mem_cons_self ..))
              (hr'_pm p₂ (List.mem_cons_self ..)) hcancel.2
            obtain ⟨l', hcan, heq⟩ := ih r''.length
              (by simp only [List.length_cons] at hr'_len hlen; omega) r'' le_rfl
              (fun q hq ↦ hr'_pm q (List.mem_cons_of_mem p₂ hq))
            refine ⟨l', hcan, ?_⟩
            rw [heq, Rack.foldZAct_cons, ← hr'_eq, Rack.foldZAct_cons, hcancel.1,
              ← ShelfEquiv.mul_apply, ← zpow_add, add_comm, hsum, zpow_zero, ShelfEquiv.one_apply]
          · refine ⟨p₁ :: p₂ :: r'', ?_, hr'_eq _⟩
            rw [isCanonicalLeftWord_def]
            exact ⟨fun q hq ↦ (List.mem_cons.mp hq).elim
              (fun h ↦ h ▸ hpm p₁ (List.mem_cons_self ..)) (hr'_pm q), hhead,
              List.IsChain.cons_cons (fun h12 ↦ by_contra fun hne ↦ hcancel ⟨h12, hne⟩) hr'_ch⟩

/-- Every quandle expression in `Q` evaluates to a canonical left-associated word
`a₀ *^{e₁} a₁ *^{e₂} ⋯ *^{e_n} a_n` with `eᵢ ∈ {1, -1}`, `a₀ ≠ a₁`, and `aᵢ = aᵢ₊₁ → eᵢ = eᵢ₊₁`. -/
theorem exists_canonicalLeftWord_of_expr {Q : Type*} [Quandle Q] (e : QuandleExpr Q) :
    ∃ (a₀ : Q) (l : List (ℤ × Q)),
      IsCanonicalLeftWord a₀ l ∧ Rack.foldZAct a₀ l = e.eval := by
  obtain ⟨a₀, l, hpm, heq⟩ := exists_signedWord_of_expr e
  obtain ⟨l', hcan, hl'⟩ := exists_canonicalLeftWord_of_signedWord a₀ l.length l le_rfl hpm
  exact ⟨a₀, l', hcan, hl'.trans heq⟩

/-! #### $n$-Quandles, Finite Type, and $n$-Subquandles -/

/-- Every core quandle `Quandle.Core G` is a $2$-quandle. -/
theorem isNQuandle_two_core (G : Type*) [Group G] : Quandle.IsNQuandle 2 (Quandle.Core G) :=
  Quandle.isNQuandle_two_core G

/-- If `Q` is an $n$-quandle, then `Q` is also an $(n m)$-quandle for every `m : ℕ`. -/
theorem isNQuandle_mul {n m : ℕ} {Q : Type*} [Quandle Q] (h : Quandle.IsNQuandle n Q) :
    Quandle.IsNQuandle (n * m) Q :=
  h.mul

/-- Every finite quandle has finite type (`Quandle.type Q ≠ ⊤`). -/
theorem isFiniteType_of_finite (Q : Type*) [Quandle Q] [Finite Q] : Quandle.type Q ≠ ⊤ :=
  Quandle.type_ne_top_of_finite Q

/-- Every $n$-quandle with $n > 0$ has finite type (`Quandle.type Q ≠ ⊤`). -/
theorem isFiniteType_of_isNQuandle {n : ℕ} (hn : 0 < n) {Q : Type*} [Quandle Q]
    (h : Quandle.IsNQuandle n Q) : Quandle.type Q ≠ ⊤ :=
  fun htop ↦ Quandle.type_eq_top_iff.mp htop n hn h

/-- Characterization of `IsNSubquandle n P` directly via the ambient quandle action on `Q`:
for all `x, y ∈ P`, `(Rack.innerAut x ^ n) y = y`. -/
@[simp, grind =]
theorem isNSubquandle_iff {n : ℕ} {Q : Type*} [Quandle Q] {P : Subquandle Q} :
    IsNSubquandle n P ↔ ∀ x ∈ P, ∀ y ∈ P, (Rack.innerAut x ^ n) y = y := by
  have hsub : ∀ (x y : P) (k : ℕ),
      (((Rack.innerAut x ^ k) y : P) : Q) = (Rack.innerAut (x : Q) ^ k) (y : Q) := by
    intro x y k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', ShelfEquiv.mul_apply, ShelfEquiv.mul_apply,
        Rack.innerAut_apply, Rack.innerAut_apply, Subrack.coe_act, ih]
  rw [isNSubquandle_def, Quandle.isNQuandle_iff]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x y ↦ Subtype.ext ?_⟩
  · simpa only [hsub ⟨x, hx⟩ ⟨y, hy⟩ n] using congrArg Subtype.val (h ⟨x, hx⟩ ⟨y, hy⟩)
  · rw [hsub x y n]; exact h x.1 x.2 y.1 y.2

end Section1

/-! ### Section 2: Necessary and Sufficient Conditions for Latin and $n$-Connected Quandles -/

section Section2

/-- A nonempty quandle `Q` is Latin if and only if there exists `x : Q` such that left
multiplication $L_x : y \mapsto y \triangleright x$ is bijective. -/
theorem isLatin_iff_exists_bijective_leftMul {Q : Type*} [Quandle Q] [Nonempty Q] :
    Shelf.IsLatin Q ↔ ∃ x : Q, Function.Bijective (fun y : Q ↦ y ◃ x) := by
  refine ⟨fun h ↦ ⟨Classical.arbitrary Q, h (Classical.arbitrary Q)⟩, ?_⟩
  rintro ⟨x, hx_inj, hx_surj⟩ y
  obtain ⟨α, hα⟩ := hx_surj y
  dsimp only at hα
  have hx_eq : x = α ◃⁻¹ y := by rw [← hα, Rack.invAct_act_eq]
  refine ⟨fun b₁ b₂ h₁₂ ↦ ?_, fun a ↦ ?_⟩
  · dsimp only at h₁₂
    have hconj : ∀ b : Q, α ◃⁻¹ (b ◃ y) = (α ◃⁻¹ b) ◃ (α ◃⁻¹ y) := fun b ↦ by
      apply (Rack.left_cancel α).mp
      rw [Rack.act_invAct_eq, Shelf.self_distrib, Rack.act_invAct_eq, Rack.act_invAct_eq]
    have hinv_eq : (α ◃⁻¹ b₁) ◃ x = (α ◃⁻¹ b₂) ◃ x := by
      rw [hx_eq, ← hconj b₁, ← hconj b₂, h₁₂]
    exact (Rack.left_cancel_inv α).mp (hx_inj hinv_eq)
  · obtain ⟨β, hβ⟩ := hx_surj (α ◃⁻¹ a)
    dsimp only at hβ
    refine ⟨α ◃ β, ?_⟩
    calc (α ◃ β) ◃ y = (α ◃ β) ◃ (α ◃ x) := by rw [hα]
      _ = α ◃ (β ◃ x) := Shelf.self_distrib.symm
      _ = α ◃ (α ◃⁻¹ a) := by rw [hβ]
      _ = a := Rack.act_invAct_eq α a

/-- If `Q` is a finite quandle and `x : Q` has pairwise distinct cycle lengths for `Rack.act' x`
while every `Rack.act' y` has a unique fixed point, then `Q` is Latin. -/
theorem isLatin_of_pairwise_distinct_cycleLengths_of_unique_fix
    {Q : Type*} [Quandle Q] [Finite Q] (x : Q)
    (hdist : ∀ y z : Q,
      Function.minimalPeriod (Rack.act' x) y = Function.minimalPeriod (Rack.act' x) z →
        Equiv.Perm.SameCycle (Rack.act' x) y z)
    (hfix : ∀ y z : Q, y ◃ z = z → z = y) : Shelf.IsLatin Q :=
  Shelf.isLatin_of_pairwise_distinct_cycleLengths_of_unique_fix x hdist hfix

/-- If a basepoint `x : Q` reaches every `a : Q` via a nonempty sequence of at most `n` actions
and `Q` is not $m$-connected for any $1 \le m < n$, then `Q` is $n$-connected. -/
theorem isNConnected_of_point {n : ℕ} (hn : 1 ≤ n) {Q : Type*} [Quandle Q] (x : Q)
    (hreach : ∀ a : Q, ∃ l : List Q, 1 ≤ l.length ∧ l.length ≤ n ∧ Rack.foldAct x l = a)
    (hnot : ∀ m : ℕ, 1 ≤ m → m < n → ¬ Quandle.IsNConnected m Q) :
    Quandle.IsNConnected n Q := by
  rw [isNConnected_iff_not_isNConnected_lt]
  refine ⟨hn, fun y z ↦ ?_, hnot⟩
  obtain ⟨l₁, _, _, hl₁_eq⟩ := hreach y
  let φ : Q ≃◃ Q := (l₁.map Rack.innerAut).reverse.prod
  have hfold : ∀ (a : Q) (m : List Q),
      (m.map Rack.innerAut).reverse.prod a = Rack.foldAct a m := by
    intro a m
    induction m generalizing a with
    | nil => rfl
    | cons w m ih =>
      simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, ShelfEquiv.mul_apply, Rack.innerAut_apply, Rack.foldAct_cons]
      exact ih (w ◃ a)
  have hφ_x : φ x = y := (hfold x l₁).trans hl₁_eq
  obtain ⟨l₂, hl₂_pos, hl₂_le, hl₂_eq⟩ := hreach (φ⁻¹ z)
  refine ⟨l₂.map φ, by simpa using hl₂_pos, by simpa using hl₂_le, ?_⟩
  have hmap := Rack.map_foldAct φ.toShelfHom x l₂
  change φ (Rack.foldAct x l₂) = Rack.foldAct (φ x) (l₂.map φ) at hmap
  rw [hl₂_eq, hφ_x, ShelfEquiv.apply_inv_self] at hmap
  exact hmap.symm

/-- A nonempty quandle `Q` is $n$-connected (`1 ≤ n`) if and only if some basepoint `x : Q`
reaches every element in at most `n` actions and `Q` is not $m$-connected for any `1 ≤ m < n`. -/
theorem isNConnected_iff_exists_point {n : ℕ} (hn : 1 ≤ n) {Q : Type*} [Quandle Q] [Nonempty Q] :
    Quandle.IsNConnected n Q ↔
      (∃ x : Q, ∀ a : Q, ∃ l : List Q, 1 ≤ l.length ∧ l.length ≤ n ∧ Rack.foldAct x l = a) ∧
        ∀ m : ℕ, 1 ≤ m → m < n → ¬ Quandle.IsNConnected m Q := by
  constructor
  · intro hconn
    have hiff := isNConnected_iff_not_isNConnected_lt.mp hconn
    exact ⟨⟨Classical.arbitrary Q, hiff.2.1 (Classical.arbitrary Q)⟩, hiff.2.2⟩
  · rintro ⟨⟨x, hreach⟩, hnot⟩
    exact isNConnected_of_point hn x hreach hnot

end Section2

end Papers.arxiv_2211_13360
