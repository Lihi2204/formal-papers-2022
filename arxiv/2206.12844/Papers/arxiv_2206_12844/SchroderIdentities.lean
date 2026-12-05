module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Shcherbacov, "Schroder T-quasigroups",
   arXiv:2206.12844, https://arxiv.org/abs/2206.12844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2206_12844.FinTable

/-!
# Schröder Generalized Associativity and Schröder Quasigroups (Subsections 1.1–1.2)

Formalization of Subsections 1.1 and 1.2 of V. A. Shcherbacov's preprint
*"Schröder T-quasigroups"* (`arXiv:2206.12844v1`, CC0 1.0, lines 171–288), except for the order-5
nonexistence proof (`Papers.arxiv_2206_12844.OrderFiveSchroder`) and `FieldAffineMagma`
(`Papers.arxiv_2206_12844.FinTable`):

- **Subsection 1.1**: 8-element non-loop quasigroup `table1Tbl` satisfying `IsSchroderGenAssoc`,
  Pushkashu left/right-identity and constant diagonal-division characterizations
  (`IsSchroderGenAssoc.*`), exponent-2 group converses, and nontrivial witness
  `exists_nontrivial_isSchroderGenAssoc_leftIdentity`.
- **Subsection 1.2**: square/commutator cancellation (`IsSchroder.eq_of_sq_eq`,
  `IsSchroder.eq_of_comm`), the Lindner--Mendelsohn--Sun divisibility theorem
  `card_mod_four_of_isIdempotent_isSchroder` (Theorem 1), the `GF(2^r)` family
  `gfTwoPowQuasigroup` with sharp counterexamples at `a = 0`, `a = 1`, and `r = 1`, order-5 Stein
  third-law examples (`star5Tbl`, `dot5Tbl`), and order-4 comparison tables (`ast4Tbl`, `circ4Tbl`).

Over `GF(2^r)`, the affine operation `x * y = a * x + (a + 1) * y` requires `a ≠ 0` and `a ≠ 1`
(hence `r ≥ 2`) to form a quasigroup, since `a = 0` fails right cancellation and `a = 1` fails
left cancellation. For the two order-4 comparison tables, `ast4Tbl` satisfies `IsSteinThird` (and
not `IsSchroder`), whereas `circ4Tbl` satisfies `IsSchroder` (and not `IsSteinThird`).
-/

public section

namespace Papers.arxiv_2206_12844

open Quasigroup

/-! ### Subsection 1.1: Schröder Identity of Generalized Associativity -/

/-- Explicit 8-element Cayley table of a non-loop quasigroup satisfying Schröder's identity of
generalized associativity. -/
@[expose]
def table1Tbl (x y : Fin 8) : Fin 8 :=
  match x.val, y.val with
  | 0, 0 => 1 | 0, 1 => 4 | 0, 2 => 7 | 0, 3 => 0 | 0, 4 => 6 | 0, 5 => 5 | 0, 6 => 2 | 0, _ => 3
  | 1, 0 => 5 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 6 | 1, 4 => 0 | 1, 5 => 1 | 1, 6 => 4 | 1, _ => 7
  | 2, 0 => 0 | 2, 1 => 7 | 2, 2 => 4 | 2, 3 => 1 | 2, 4 => 5 | 2, 5 => 6 | 2, 6 => 3 | 2, _ => 2
  | 3, 0 => 6 | 3, 1 => 3 | 3, 2 => 2 | 3, 3 => 5 | 3, 4 => 1 | 3, 5 => 0 | 3, 6 => 7 | 3, _ => 4
  | 4, 0 => 4 | 4, 1 => 1 | 4, 2 => 0 | 4, 3 => 7 | 4, 4 => 3 | 4, 5 => 2 | 4, 6 => 5 | 4, _ => 6
  | 5, 0 => 3 | 5, 1 => 6 | 5, 2 => 5 | 5, 3 => 2 | 5, 4 => 4 | 5, 5 => 7 | 5, 6 => 0 | 5, _ => 1
  | 6, 0 => 7 | 6, 1 => 0 | 6, 2 => 1 | 6, 3 => 4 | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 6 | 6, _ => 5
  | _, 0 => 2 | _, 1 => 5 | _, 2 => 6 | _, 3 => 3 | _, 4 => 7 | _, 5 => 4 | _, 6 => 1 | _, _ => 0

/-- Quasigroup structure on `FinTableQuasigroup table1Tbl`. -/
@[instance_reducible]
def table1Quasigroup : Quasigroup (FinTableQuasigroup table1Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- The 8-element quasigroup `table1Tbl` satisfies Schröder's identity of generalized
associativity. -/
theorem table1_isSchroderGenAssoc : IsSchroderGenAssoc (FinTableQuasigroup table1Tbl) := by
  rw [FinTableQuasigroup.isSchroderGenAssoc_finTableQuasigroup_iff]
  intro x
  fin_cases x <;> decide

/-- `FinTableQuasigroup table1Tbl` has no left identity element (so it is not a loop). -/
theorem table1_not_hasLeftIdentity :
    ¬ ∃ e : FinTableQuasigroup table1Tbl, ∀ x : FinTableQuasigroup table1Tbl, e * x = x := by
  rw [FinTableQuasigroup.hasLeftIdentity_finTableQuasigroup_iff]; decide

/-- `FinTableQuasigroup table1Tbl` has no right identity element. -/
theorem table1_not_hasRightIdentity :
    ¬ ∃ e : FinTableQuasigroup table1Tbl, ∀ x : FinTableQuasigroup table1Tbl, x * e = x := by
  rw [FinTableQuasigroup.hasRightIdentity_finTableQuasigroup_iff]; decide

/-- `FinTableQuasigroup table1Tbl` is not idempotent. -/
theorem table1_not_isIdempotent : ¬ IsIdempotent (FinTableQuasigroup table1Tbl) := by
  rw [FinTableQuasigroup.isIdempotent_finTableQuasigroup_iff]; decide

/-- `FinTableQuasigroup table1Tbl` is not associative. -/
theorem table1_not_mul_assoc :
    ¬ ∀ x y z : FinTableQuasigroup table1Tbl, (x * y) * z = x * (y * z) := fun h ↦ by
  have h0 := congrArg FinTableQuasigroup.val
    (h (FinTableQuasigroup.of 0) (FinTableQuasigroup.of 0) (FinTableQuasigroup.of 0))
  revert h0; decide

namespace IsSchroderGenAssoc

/-- A left-cancellative magma satisfying `IsSchroderGenAssoc` and admitting a left identity `e` is
a commutative group of exponent 2 with identity `e`. -/
theorem comm_group_of_leftIdentity {Q : Type*} [Mul Q] [IsLeftCancelMul Q]
    (hsch : IsSchroderGenAssoc Q) (e : Q) (he : ∀ x : Q, e * x = x) :
    (∀ x : Q, x * e = x) ∧ (∀ x : Q, x * x = e) ∧
      (∀ x y : Q, x * y = y * x) ∧ (∀ x y z : Q, (x * y) * z = x * (y * z)) := by
  rw [isSchroderGenAssoc_iff] at hsch
  have hmul_one : ∀ x : Q, x * e = x := fun x ↦ by
    have h := hsch x e e; rwa [he e, he (x * e), he (x * e)] at h
  have hsq : ∀ x : Q, x * x = e := fun x ↦ by
    have h := hsch x x e; rw [hmul_one x, he (x * x)] at h
    exact _root_.mul_left_cancel (h.trans (hmul_one x).symm)
  have hcomm : ∀ x y : Q, x * y = y * x := fun x y ↦ by
    have h := hsch e x y; rw [he x] at h
    exact (_root_.mul_left_cancel (h.trans (hsq (x * y)).symm)).symm
  have hleft_inv : ∀ u v : Q, u * (u * v) = v := fun u v ↦ by
    have h := hsch v u e; rwa [hmul_one u, he (v * u), hcomm v u] at h
  have hassoc : ∀ x y z : Q, (x * y) * z = x * (y * z) := fun x y z ↦ by
    have h := hsch x y z; rw [hcomm z (x * y)] at h
    have h' := congrArg (fun w ↦ (y * z) * w) h
    rwa [hleft_inv (y * z) ((x * y) * z), hcomm (y * z) x] at h'
  exact ⟨hmul_one, hsq, hcomm, hassoc⟩

/-- Canonical `CommGroup Q` instance (sharing `Mul Q`, with `one := e` and `inv := id`) on a
left-cancellative magma satisfying `IsSchroderGenAssoc` with left identity `e`. -/
@[instance_reducible]
def commGroupOfLeftIdentity {Q : Type*} [Mul Q] [IsLeftCancelMul Q]
    (hsch : IsSchroderGenAssoc Q) (e : Q) (he : ∀ x : Q, e * x = x) : CommGroup Q where
  mul := (· * ·)
  one := e
  inv := id
  mul_assoc := (comm_group_of_leftIdentity hsch e he).2.2.2
  one_mul := he
  mul_one := (comm_group_of_leftIdentity hsch e he).1
  inv_mul_cancel := (comm_group_of_leftIdentity hsch e he).2.1
  mul_comm := (comm_group_of_leftIdentity hsch e he).2.2.1

/-- Identity element of `commGroupOfLeftIdentity` is `e`. -/
theorem commGroupOfLeftIdentity_one {Q : Type*} [Mul Q] [IsLeftCancelMul Q]
    (hsch : IsSchroderGenAssoc Q) (e : Q) (he : ∀ x : Q, e * x = x) :
    @One.one Q (commGroupOfLeftIdentity hsch e he).toOne = e := by rfl

/-- Inverse in `commGroupOfLeftIdentity` is the identity map. -/
theorem commGroupOfLeftIdentity_inv {Q : Type*} [Mul Q] [IsLeftCancelMul Q]
    (hsch : IsSchroderGenAssoc Q) (e : Q) (he : ∀ x : Q, e * x = x) (x : Q) :
    @Inv.inv Q (commGroupOfLeftIdentity hsch e he).toInv x = x := by rfl

/-- A nonempty left-cancellative magma equipped with a right division `rdiv` satisfying
`rdiv y x * x = y`, `IsSchroderGenAssoc`, and constant diagonal `rdiv x x = rdiv y y` is a
commutative group of exponent 2. -/
theorem of_leftCancel_rdiv_diag_const {Q : Type*} [Mul Q] [IsLeftCancelMul Q] [Nonempty Q]
    (rdiv : Q → Q → Q) (hr1 : ∀ x y : Q, rdiv y x * x = y)
    (hsch : IsSchroderGenAssoc Q) (hconst : ∀ x y : Q, rdiv x x = rdiv y y) :
    ∃ e : Q, (∀ x : Q, e * x = x) ∧ (∀ x : Q, x * e = x) ∧ (∀ x : Q, x * x = e) ∧
      (∀ x y : Q, x * y = y * x) ∧ (∀ x y z : Q, (x * y) * z = x * (y * z)) := by
  obtain ⟨y₀⟩ := ‹Nonempty Q›
  have he : ∀ x : Q, rdiv y₀ y₀ * x = x := fun x ↦ by rw [hconst y₀ x, hr1 x x]
  exact ⟨rdiv y₀ y₀, he, comm_group_of_leftIdentity hsch (rdiv y₀ y₀) he⟩

/-- Any nonempty quasigroup satisfying `IsSchroderGenAssoc` and `rdiv x x = rdiv y y` is a
commutative group of exponent 2. -/
theorem of_rdiv_diag_const {Q : Type*} [Quasigroup Q] [Nonempty Q]
    (hsch : IsSchroderGenAssoc Q) (hconst : ∀ x y : Q, Quasigroup.rdiv x x = Quasigroup.rdiv y y) :
    ∃ e : Q, (∀ x : Q, e * x = x) ∧ (∀ x : Q, x * e = x) ∧ (∀ x : Q, x * x = e) ∧
      (∀ x y : Q, x * y = y * x) ∧ (∀ x y z : Q, (x * y) * z = x * (y * z)) := by
  obtain ⟨e, he⟩ := hasLeftIdentity_iff_rdiv_diag_const.mpr hconst
  exact ⟨e, he, comm_group_of_leftIdentity hsch e he⟩

/-- A right-cancellative magma satisfying `IsSchroderGenAssoc` and admitting a right identity `e`
is a commutative group of exponent 2 with identity `e`. -/
theorem comm_group_of_rightIdentity {Q : Type*} [Mul Q] [IsRightCancelMul Q]
    (hsch : IsSchroderGenAssoc Q) (e : Q) (he : ∀ x : Q, x * e = x) :
    (∀ x : Q, e * x = x) ∧ (∀ x : Q, x * x = e) ∧
      (∀ x y : Q, x * y = y * x) ∧ (∀ x y z : Q, (x * y) * z = x * (y * z)) := by
  have hsch_eq := isSchroderGenAssoc_iff.mp hsch
  have hee : ∀ x : Q, e * (e * x) = x := fun x ↦ by have h := hsch_eq x e e; rwa [he e, he x] at h
  have hsq : ∀ x : Q, x * x = e := fun x ↦ by have h := hsch_eq e x e; rwa [he x, hee x] at h
  have hleft : ∀ x : Q, e * x = x := fun x ↦ by
    have h := hsch_eq e e x; rw [he e, he x] at h
    exact _root_.mul_right_cancel (h.trans (hsq x).symm)
  have hleft_inv : ∀ x y : Q, y * (y * x) = x := fun x y ↦ by
    have h := hsch_eq x e y; rwa [hleft y, he x] at h
  let _ : IsLeftCancelMul Q :=
    ⟨fun a b c hab ↦ by dsimp only at hab; rw [← hleft_inv b a, hab, hleft_inv c a]⟩
  obtain ⟨_, hsq', hcomm, hassoc⟩ := comm_group_of_leftIdentity hsch e hleft
  exact ⟨hleft, hsq', hcomm, hassoc⟩

/-- A nonempty right-cancellative magma equipped with a left division `ldiv` satisfying
`x * ldiv x y = y`, `IsSchroderGenAssoc`, and constant diagonal `ldiv x x = ldiv y y` is a
commutative group of exponent 2. -/
theorem of_rightCancel_ldiv_diag_const {Q : Type*} [Mul Q] [IsRightCancelMul Q] [Nonempty Q]
    (ldiv : Q → Q → Q) (hl1 : ∀ x y : Q, x * ldiv x y = y)
    (hsch : IsSchroderGenAssoc Q) (hconst : ∀ x y : Q, ldiv x x = ldiv y y) :
    ∃ e : Q, (∀ x : Q, e * x = x) ∧ (∀ x : Q, x * e = x) ∧ (∀ x : Q, x * x = e) ∧
      (∀ x y : Q, x * y = y * x) ∧ (∀ x y z : Q, (x * y) * z = x * (y * z)) := by
  obtain ⟨y₀⟩ := ‹Nonempty Q›
  have he : ∀ x : Q, x * ldiv y₀ y₀ = x := fun x ↦ by rw [hconst y₀ x, hl1 x x]
  obtain ⟨hl, hsq, hcomm, hassoc⟩ := comm_group_of_rightIdentity hsch (ldiv y₀ y₀) he
  exact ⟨ldiv y₀ y₀, hl, he, hsq, hcomm, hassoc⟩

/-- Any quasigroup satisfying `IsSchroderGenAssoc` and admitting a right identity `e` is a
commutative group of exponent 2 with identity `e`. -/
theorem of_rightIdentity {Q : Type*} [Quasigroup Q]
    (hsch : IsSchroderGenAssoc Q) (e : Q) (he : ∀ x : Q, x * e = x) :
    (∀ x : Q, e * x = x) ∧ (∀ x : Q, x * x = e) ∧
      (∀ x y : Q, x * y = y * x) ∧ (∀ x y z : Q, (x * y) * z = x * (y * z)) :=
  comm_group_of_rightIdentity hsch e he

/-- Canonical `CommGroup Q` instance (sharing `Mul Q`, with `one := e` and `inv := id`) on a
quasigroup satisfying `IsSchroderGenAssoc` with right identity `e`. -/
@[instance_reducible]
def commGroupOfRightIdentity {Q : Type*} [Quasigroup Q]
    (hsch : IsSchroderGenAssoc Q) (e : Q) (he : ∀ x : Q, x * e = x) : CommGroup Q where
  mul := (· * ·)
  one := e
  inv := id
  mul_assoc := (of_rightIdentity hsch e he).2.2.2
  one_mul := (of_rightIdentity hsch e he).1
  mul_one := he
  inv_mul_cancel := (of_rightIdentity hsch e he).2.1
  mul_comm := (of_rightIdentity hsch e he).2.2.1

/-- Identity element of `commGroupOfRightIdentity` is `e`. -/
theorem commGroupOfRightIdentity_one {Q : Type*} [Quasigroup Q]
    (hsch : IsSchroderGenAssoc Q) (e : Q) (he : ∀ x : Q, x * e = x) :
    @One.one Q (commGroupOfRightIdentity hsch e he).toOne = e := by rfl

/-- Inverse in `commGroupOfRightIdentity` is the identity map. -/
theorem commGroupOfRightIdentity_inv {Q : Type*} [Quasigroup Q]
    (hsch : IsSchroderGenAssoc Q) (e : Q) (he : ∀ x : Q, x * e = x) (x : Q) :
    @Inv.inv Q (commGroupOfRightIdentity hsch e he).toInv x = x := by rfl

/-- Any nonempty quasigroup satisfying `IsSchroderGenAssoc` and `ldiv x x = ldiv y y` is a
commutative group of exponent 2. -/
theorem of_ldiv_diag_const {Q : Type*} [Quasigroup Q] [Nonempty Q]
    (hsch : IsSchroderGenAssoc Q) (hconst : ∀ x y : Q, Quasigroup.ldiv x x = Quasigroup.ldiv y y) :
    ∃ e : Q, (∀ x : Q, e * x = x) ∧ (∀ x : Q, x * e = x) ∧ (∀ x : Q, x * x = e) ∧
      (∀ x y : Q, x * y = y * x) ∧ (∀ x y z : Q, (x * y) * z = x * (y * z)) := by
  obtain ⟨e, he⟩ := hasRightIdentity_iff_ldiv_diag_const.mpr hconst
  obtain ⟨hl, hsq, hcomm, hassoc⟩ := of_rightIdentity hsch e he
  exact ⟨e, hl, he, hsq, hcomm, hassoc⟩

end IsSchroderGenAssoc

/-- Every group `(G, *)` of exponent 2 (`∀ x, x * x = 1`) is commutative and satisfies Schröder's
identity of generalized associativity. -/
theorem twoGroup_mul_comm_and_isSchroderGenAssoc {G : Type*} [Group G] (h2 : ∀ x : G, x * x = 1) :
    (∀ x y : G, x * y = y * x) ∧ IsSchroderGenAssoc G := by
  have hinv : ∀ x : G, x⁻¹ = x := fun x ↦ inv_eq_of_mul_eq_one_right (h2 x)
  have hcomm : ∀ x y : G, x * y = y * x := fun x y ↦ by
    rw [← hinv (x * y), mul_inv_rev, hinv, hinv]
  refine ⟨hcomm, isSchroderGenAssoc_iff.mpr fun x y z ↦ ?_⟩
  rw [hcomm x y, mul_assoc, ← mul_assoc z z, h2 z, one_mul, ← mul_assoc, h2 y, one_mul]

/-- Every additive group `(G, +)` of exponent 2 (`∀ x, x + x = 0`) is commutative and satisfies
the additive Schröder identity of generalized associativity `(y + z) + (z + (x + y)) = x`. -/
theorem addTwoGroup_add_comm_and_isSchroderGenAssoc {G : Type*} [AddGroup G]
    (h2 : ∀ x : G, x + x = 0) :
    (∀ x y : G, x + y = y + x) ∧ (∀ x y z : G, (y + z) + (z + (x + y)) = x) := by
  have hinv : ∀ x : G, -x = x := fun x ↦ neg_eq_of_add_eq_zero_right (h2 x)
  have hcomm : ∀ x y : G, x + y = y + x := fun x y ↦ by
    rw [← hinv (x + y), neg_add_rev, hinv, hinv]
  refine ⟨hcomm, fun x y z ↦ ?_⟩
  rw [hcomm x y, add_assoc, ← add_assoc z z, h2 z, zero_add, ← add_assoc, h2 y, zero_add]

/-- Nontrivial witness for the identity and diagonal-division characterizations of
`IsSchroderGenAssoc`: `Multiplicative (ZMod 2)` is a nontrivial quasigroup satisfying
`IsSchroderGenAssoc` with left (and right) identity `1` and constant diagonal divisions
`rdiv x x = rdiv y y` and `ldiv x x = ldiv y y`. -/
theorem exists_nontrivial_isSchroderGenAssoc_leftIdentity :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      IsSchroderGenAssoc (Multiplicative (ZMod 2)) ∧
      (∀ x : Multiplicative (ZMod 2), (1 : Multiplicative (ZMod 2)) * x = x) ∧
      (∀ x : Multiplicative (ZMod 2), x * (1 : Multiplicative (ZMod 2)) = x) ∧
      (∀ x y : Multiplicative (ZMod 2), Quasigroup.rdiv x x = Quasigroup.rdiv y y) ∧
      (∀ x y : Multiplicative (ZMod 2), Quasigroup.ldiv x x = Quasigroup.ldiv y y) := by
  have h2 : ∀ x : Multiplicative (ZMod 2), x * x = 1 := fun x ↦ by
    apply Multiplicative.toAdd.injective
    have hz : ∀ z : ZMod 2, z + z = 0 := by decide
    simpa only [toAdd_mul, toAdd_one] using hz (Multiplicative.toAdd x)
  refine ⟨⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦
      absurd (congrArg Multiplicative.toAdd h) (by decide)⟩⟩,
    (twoGroup_mul_comm_and_isSchroderGenAssoc h2).2,
    one_mul, mul_one,
    hasLeftIdentity_iff_rdiv_diag_const.mp ⟨1, one_mul⟩,
    hasRightIdentity_iff_ldiv_diag_const.mp ⟨1, mul_one⟩⟩

/-! ### Subsection 1.2: Schröder Identity `(x * y) * (y * x) = x` -/

namespace IsSchroder

/-- In any magma satisfying Schröder's identity, `x * x = y * y` implies `x = y`. -/
theorem eq_of_sq_eq {Q : Type*} [Mul Q] (h : IsSchroder Q) {x y : Q} (hxy : x * x = y * y) :
    x = y := by rw [isSchroder_iff] at h; rw [← h x x, hxy, h y y]

/-- In any magma satisfying Schröder's identity, `x * y = y * x` implies `x = y`. -/
theorem eq_of_comm {Q : Type*} [Mul Q] (h : IsSchroder Q) {x y : Q} (hxy : x * y = y * x) :
    x = y := by
  rw [isSchroder_iff] at h
  have h1 := h x y; have h2 := h y x; rw [hxy] at h1 h2; exact h1.symm.trans h2

end IsSchroder

/-- Every finite idempotent Schröder quasigroup has cardinality `v ≡ 0` or `1 (mod 4)`. -/
theorem card_mod_four_of_isIdempotent_isSchroder {Q : Type*} [Quasigroup Q] [Fintype Q]
    (hid : IsIdempotent Q) (hsch : IsSchroder Q) :
    Fintype.card Q % 4 = 0 ∨ Fintype.card Q % 4 = 1 := by
  classical
  let S := {p : Q × Q // p.1 ≠ p.2}
  let f : S → S := fun p ↦
    ⟨(p.1.1 * p.1.2, p.1.2 * p.1.1), fun h ↦ p.2 (IsSchroder.eq_of_comm hsch h)⟩
  let g : S → S := fun p ↦ ⟨(p.1.2, p.1.1), p.2.symm⟩
  have hsch' := isSchroder_iff.mp hsch
  have hff : ∀ p : S, f (f p) = p := fun p ↦ Subtype.ext (Prod.ext (hsch' _ _) (hsch' _ _))
  have hgg : ∀ p : S, g (g p) = p := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
  have hfg : ∀ p : S, f (g p) = g (f p) := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
  let act : ZMod 2 × ZMod 2 → S → S := fun k p ↦
    if k.1 = 0 then (if k.2 = 0 then p else g p) else (if k.2 = 0 then f p else f (g p))
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hact_assoc : ∀ k₁ k₂ : ZMod 2 × ZMod 2, ∀ p : S, act (k₁ + k₂) p = act k₁ (act k₂ p) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ p
    rcases hz2 a₁ with rfl | rfl <;> rcases hz2 b₁ with rfl | rfl <;>
      rcases hz2 a₂ with rfl | rfl <;> rcases hz2 b₂ with rfl | rfl <;>
      simp only [act, Prod.mk_add_mk, add_zero, zero_add, h11, ↓reduceIte, h10, hff, hgg, hfg]
  let instAct : AddAction (ZMod 2 × ZMod 2) S :=
    { vadd := act, zero_vadd := fun p ↦ by change act (0, 0) p = p; simp [act]
      add_vadd := hact_assoc }
  have hfix00 : Fintype.card (AddAction.fixedBy S ((0, 0) : ZMod 2 × ZMod 2)) = Fintype.card S :=
    Fintype.card_congr ⟨fun x ↦ x.1, fun p ↦ ⟨p, zero_vadd (ZMod 2 × ZMod 2) p⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfix01 : Fintype.card (AddAction.fixedBy S ((0, 1) : ZMod 2 × ZMod 2)) = 0 := by
    refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨p, hp⟩ ↦ ?_⟩
    have hp' : g p = p := by change act (0, 1) p = p at hp; simpa [act, h10] using hp
    exact p.2 (congrArg (Prod.fst ∘ Subtype.val) hp').symm
  have hfix10 : Fintype.card (AddAction.fixedBy S ((1, 0) : ZMod 2 × ZMod 2)) = 0 := by
    refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨p, hp⟩ ↦ ?_⟩
    have hp' : f p = p := by change act (1, 0) p = p at hp; simpa [act, h10] using hp
    exact p.2 (Quasigroup.mul_left_cancel
      ((congrArg (Prod.fst ∘ Subtype.val) hp').trans ((isIdempotent_iff.mp hid) p.1.1).symm)).symm
  have hfix11 : Fintype.card (AddAction.fixedBy S ((1, 1) : ZMod 2 × ZMod 2)) = 0 := by
    refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨p, hp⟩ ↦ ?_⟩
    have hp' : f (g p) = p := by change act (1, 1) p = p at hp; simpa [act, h10] using hp
    exact p.2 (Quasigroup.mul_right_cancel
      ((congrArg (Prod.fst ∘ Subtype.val) hp').trans ((isIdempotent_iff.mp hid) p.1.1).symm)).symm
  have hburn := @AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup
    (ZMod 2 × ZMod 2) S _ instAct _ _ _
  have hsum : (∑ k : ZMod 2 × ZMod 2, Fintype.card (AddAction.fixedBy S k)) = Fintype.card S := by
    rw [Fintype.sum_prod_type, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp only [Finset.sum_pair h10.symm, hfix00, hfix01, hfix10, hfix11, add_zero]
  have hcardG : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  rw [hsum, hcardG] at hburn
  have hdiag : Fintype.card {p : Q × Q // p.1 = p.2} = Fintype.card Q :=
    Fintype.card_congr ⟨fun p ↦ p.1.1, fun x ↦ ⟨(x, x), rfl⟩,
      fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h), fun _ ↦ rfl⟩
  have hsplit : Fintype.card {p : Q × Q // p.1 = p.2} + Fintype.card S = Fintype.card (Q × Q) :=
    Fintype.card_sum.symm.trans (Fintype.card_congr (Equiv.sumCompl fun p : Q × Q ↦ p.1 = p.2))
  rw [hdiag, Fintype.card_prod, hburn] at hsplit
  set v := Fintype.card Q; set q := v / 4; set r := v % 4
  have hdiv : v = 4 * q + r := (Nat.div_add_mod v 4).symm
  have hmod : r < 4 := Nat.mod_lt v (by decide)
  have hsq : v * v = 4 * (4 * q * q + 2 * q * r) + r * r := by rw [hdiv]; ring
  rw [hsq, hdiv] at hsplit; interval_cases r <;> omega

/-! #### `GF(2^r)` Example and Sharp Counterexamples -/

section GF2Pow

/-- Left multiplication automorphism `x ↦ a * x` on a field `K` for `a ≠ 0`. -/
@[expose]
def gfTwoPowAutLeft {K : Type*} [Field K] (a : K) (ha0 : a ≠ 0) : K ≃+ K where
  toFun x := a * x
  invFun x := a⁻¹ * x
  left_inv x := inv_mul_cancel_left₀ ha0 x
  right_inv x := mul_inv_cancel_left₀ ha0 x
  map_add' := mul_add a

/-- Definitional unfolding of `gfTwoPowAutLeft`. -/
theorem gfTwoPowAutLeft_def {K : Type*} [Field K] (a : K) (ha0 : a ≠ 0) (x : K) :
    gfTwoPowAutLeft a ha0 x = a * x := rfl

@[simp, grind =]
theorem gfTwoPowAutLeft_apply {K : Type*} [Field K] (a : K) (ha0 : a ≠ 0) (x : K) :
    gfTwoPowAutLeft a ha0 x = a * x := rfl

@[simp, grind =]
theorem gfTwoPowAutLeft_symm_apply {K : Type*} [Field K] (a : K) (ha0 : a ≠ 0) (x : K) :
    (gfTwoPowAutLeft a ha0).symm x = a⁻¹ * x := rfl

/-- Right multiplication automorphism `y ↦ (a + 1) * y` on a characteristic-2 field `K` for
`a ≠ 1`. -/
@[expose]
def gfTwoPowAutRight {K : Type*} [Field K] [CharP K 2] (a : K) (ha1 : a ≠ 1) : K ≃+ K where
  toFun y := (a + 1) * y
  invFun y := (a + 1)⁻¹ * y
  left_inv y := inv_mul_cancel_left₀ (fun h ↦ ha1 <|
    (add_zero a).symm.trans <|
      (congrArg (a + ·) (one_add_one_eq_two.trans (CharP.cast_eq_zero K 2)).symm).trans <|
      (add_assoc a 1 1).symm.trans <| (congrArg (· + 1) h).trans (zero_add 1)) y
  right_inv y := mul_inv_cancel_left₀ (fun h ↦ ha1 <|
    (add_zero a).symm.trans <|
      (congrArg (a + ·) (one_add_one_eq_two.trans (CharP.cast_eq_zero K 2)).symm).trans <|
      (add_assoc a 1 1).symm.trans <| (congrArg (· + 1) h).trans (zero_add 1)) y
  map_add' := mul_add (a + 1)

/-- Definitional unfolding of `gfTwoPowAutRight`. -/
theorem gfTwoPowAutRight_def {K : Type*} [Field K] [CharP K 2] (a : K) (ha1 : a ≠ 1) (y : K) :
    gfTwoPowAutRight a ha1 y = (a + 1) * y := rfl

@[simp, grind =]
theorem gfTwoPowAutRight_apply {K : Type*} [Field K] [CharP K 2] (a : K) (ha1 : a ≠ 1) (y : K) :
    gfTwoPowAutRight a ha1 y = (a + 1) * y := rfl

@[simp, grind =]
theorem gfTwoPowAutRight_symm_apply {K : Type*} [Field K] [CharP K 2] (a : K) (ha1 : a ≠ 1)
    (y : K) : (gfTwoPowAutRight a ha1).symm y = (a + 1)⁻¹ * y := rfl

/-- Affine T-quasigroup `x * y = a * x + (a + 1) * y` over a characteristic-2 field `K` with
`a ≠ 0` and `a ≠ 1`. -/
abbrev gfTwoPowQuasigroup {K : Type*} [Field K] [CharP K 2] (a : K) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :=
  TQuasigroup (gfTwoPowAutLeft a ha0) (gfTwoPowAutRight a ha1) 0

/-- `gfTwoPowQuasigroup a ha0 ha1` is idempotent. -/
theorem gfTwoPowQuasigroup_isIdempotent {K : Type*} [Field K] [CharP K 2]
    (a : K) (ha0 : a ≠ 0) (ha1 : a ≠ 1) : IsIdempotent (gfTwoPowQuasigroup a ha0 ha1) := by
  rw [TQuasigroup.isIdempotent_tQuasigroup_iff]
  refine ⟨rfl, fun x ↦ ?_⟩
  simp only [gfTwoPowAutLeft_apply, gfTwoPowAutRight_apply]
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  linear_combination a * x * h2

/-- `gfTwoPowQuasigroup a ha0 ha1` is medial. -/
theorem gfTwoPowQuasigroup_isMedial {K : Type*} [Field K] [CharP K 2]
    (a : K) (ha0 : a ≠ 0) (ha1 : a ≠ 1) : IsMedial (gfTwoPowQuasigroup a ha0 ha1) := by
  rw [TQuasigroup.isMedial_tQuasigroup_iff]
  intro x; simp only [gfTwoPowAutLeft_apply, gfTwoPowAutRight_apply]; ring

/-- `gfTwoPowQuasigroup a ha0 ha1` satisfies Schröder's identity `(x * y) * (y * x) = x`. -/
theorem gfTwoPowQuasigroup_isSchroder {K : Type*} [Field K] [CharP K 2]
    (a : K) (ha0 : a ≠ 0) (ha1 : a ≠ 1) : IsSchroder (gfTwoPowQuasigroup a ha0 ha1) := by
  rw [isSchroder_iff]; intro x y; apply TQuasigroup.ext
  simp only [TQuasigroup.val_mul, gfTwoPowAutLeft_apply, gfTwoPowAutRight_apply, add_zero]
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  linear_combination ((a ^ 2 + a) * x.val + a * (a + 1) * y.val) * h2

/-- `gfTwoPowQuasigroup a ha0 ha1` is a T-quasigroup. -/
theorem gfTwoPowQuasigroup_isTQuasigroup {K : Type*} [Field K] [CharP K 2]
    (a : K) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    IsTQuasigroup (gfTwoPowQuasigroup a ha0 ha1) :=
  TQuasigroup.isTQuasigroup_tQuasigroup

/-- For every `r ≥ 2`, `GaloisField 2 r` contains an element `a ≠ 0, 1`, yielding an idempotent
medial Schröder T-quasigroup of order `2 ^ r`. -/
theorem exists_gfTwoPow_schroder (r : ℕ) (hr : 2 ≤ r) :
    ∃ (a : GaloisField 2 r) (ha0 : a ≠ 0) (ha1 : a ≠ 1),
      Nat.card (gfTwoPowQuasigroup a ha0 ha1) = 2 ^ r ∧
        IsIdempotent (gfTwoPowQuasigroup a ha0 ha1) ∧
        IsMedial (gfTwoPowQuasigroup a ha0 ha1) ∧
        IsSchroder (gfTwoPowQuasigroup a ha0 ha1) ∧
        IsTQuasigroup (gfTwoPowQuasigroup a ha0 ha1) := by
  classical
  have hcard : Nat.card (GaloisField 2 r) = 2 ^ r := GaloisField.card 2 r (by omega)
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have ha : ∃ a : GaloisField 2 r, a ≠ 0 ∧ a ≠ 1 := by
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset (GaloisField 2 r)) ⊆ {0, 1} := fun x _ ↦ by
      by_cases hx0 : x = 0 <;> simp [hx0, hnone]
    have hle : Fintype.card (GaloisField 2 r) ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    have h4 : 4 ≤ 2 ^ r := (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right (by decide) hr
    rw [Nat.card_eq_fintype_card] at hcard
    omega
  obtain ⟨a, ha0, ha1⟩ := ha
  refine ⟨a, ha0, ha1, ?_, gfTwoPowQuasigroup_isIdempotent a ha0 ha1,
    gfTwoPowQuasigroup_isMedial a ha0 ha1, gfTwoPowQuasigroup_isSchroder a ha0 ha1,
    gfTwoPowQuasigroup_isTQuasigroup a ha0 ha1⟩
  rw [Nat.card_congr (TQuasigroup.equiv _ _ _), hcard]

/-- For `a ≠ 0, 1` in a characteristic-2 field `K`, multiplication on `FieldAffineMagma a` agrees
with `gfTwoPowQuasigroup a ha0 ha1`. -/
theorem fieldAffineMagma_mul_eq_gfTwoPow {K : Type*} [Field K] [CharP K 2]
    {a : K} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (x y : K) :
    (FieldAffineMagma.of x * FieldAffineMagma.of y : FieldAffineMagma a).val =
      (TQuasigroup.of x * TQuasigroup.of y : gfTwoPowQuasigroup a ha0 ha1).val := by
  simp

/-- Sharpness counterexample at `a = 0`: `x * y = y` over a nontrivial ring is never a right
quasigroup (`0 * 0 = 0 = 1 * 0`). -/
theorem not_isRightQuasigroup_fieldAffineMagma_zero {K : Type*} [Ring K] [Nontrivial K] :
    ¬ IsRightQuasigroup (FieldAffineMagma (0 : K)) := fun hR ↦ by
  let z : FieldAffineMagma (0 : K) := FieldAffineMagma.of 0
  let o : FieldAffineMagma (0 : K) := FieldAffineMagma.of 1
  obtain ⟨y, _, hyu⟩ := (isRightQuasigroup_iff.mp hR) z z
  have h0 : z * z = z := FieldAffineMagma.ext (by simp [z])
  have h1 : o * z = z := FieldAffineMagma.ext (by simp [o, z])
  exact zero_ne_one (congrArg FieldAffineMagma.val ((hyu z h0).trans (hyu o h1).symm))

/-- Sharpness counterexample at `a = 1`: in characteristic 2, `x * y = x` over a nontrivial ring is
never a left quasigroup (`0 * 0 = 0 = 0 * 1`). -/
theorem not_isLeftQuasigroup_fieldAffineMagma_one {K : Type*} [Ring K] [CharP K 2]
    [Nontrivial K] : ¬ IsLeftQuasigroup (FieldAffineMagma (1 : K)) := fun hL ↦ by
  let z : FieldAffineMagma (1 : K) := FieldAffineMagma.of 0
  let o : FieldAffineMagma (1 : K) := FieldAffineMagma.of 1
  obtain ⟨x, _, hxu⟩ := (isLeftQuasigroup_iff.mp hL) z z
  have h0 : z * z = z := FieldAffineMagma.ext (by simp [z])
  have h1 : z * o = z := FieldAffineMagma.ext <| by
    simp only [FieldAffineMagma.val_mul, FieldAffineMagma.val_of, mul_zero, zero_add, mul_one, z, o]
    exact one_add_one_eq_two.trans (CharP.cast_eq_zero K 2)
  exact zero_ne_one (congrArg FieldAffineMagma.val ((hxu z h0).trans (hxu o h1).symm))

/-- Over `ZMod 2`, no choice of `a : ZMod 2` makes `FieldAffineMagma a` a quasigroup. -/
theorem zmod2_fieldAffineMagma_not_quasigroup (a : ZMod 2) :
    ¬ (IsLeftQuasigroup (FieldAffineMagma a) ∧ IsRightQuasigroup (FieldAffineMagma a)) := by
  fin_cases a
  · exact fun h ↦ not_isRightQuasigroup_fieldAffineMagma_zero h.2
  · exact fun h ↦ not_isLeftQuasigroup_fieldAffineMagma_one h.1

/-- Over `GaloisField 2 1`, no choice of `a : GaloisField 2 1` makes `FieldAffineMagma a` a
quasigroup. -/
theorem galoisField_two_one_fieldAffineMagma_not_quasigroup (a : GaloisField 2 1) :
    ¬ (IsLeftQuasigroup (FieldAffineMagma a) ∧ IsRightQuasigroup (FieldAffineMagma a)) := by
  let e : GaloisField 2 1 ≃ₐ[ZMod 2] ZMod 2 := GaloisField.equivZmodP 2
  have ha : a = 0 ∨ a = 1 :=
    ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (e a)).imp
      (fun h0 ↦ e.injective (h0.trans (map_zero e).symm))
      (fun h1 ↦ e.injective (h1.trans (map_one e).symm))
  rcases ha with rfl | rfl
  · exact fun h ↦ not_isRightQuasigroup_fieldAffineMagma_zero h.2
  · exact fun h ↦ not_isLeftQuasigroup_fieldAffineMagma_one h.1

/-- Over `GaloisField 2 r` of order `2 ^ r` (`1 ≤ r`), `a = 0` fails to yield a right quasigroup and
`a = 1` fails to yield a left quasigroup. -/
theorem galoisField_two_pow_fieldAffineMagma_counterexample (r : ℕ) (hr : 1 ≤ r) :
    Nat.card (FieldAffineMagma (0 : GaloisField 2 r)) = 2 ^ r ∧
      ¬ IsRightQuasigroup (FieldAffineMagma (0 : GaloisField 2 r)) ∧
      ¬ IsLeftQuasigroup (FieldAffineMagma (1 : GaloisField 2 r)) :=
  ⟨by rw [Nat.card_congr (FieldAffineMagma.equiv 0), GaloisField.card 2 r (by omega)],
    not_isRightQuasigroup_fieldAffineMagma_zero, not_isLeftQuasigroup_fieldAffineMagma_one⟩

end GF2Pow

/-! #### Order-5 Stein Third-Law Examples and Order-4 Comparison Tables -/

/-- Order-5 left-loop Cayley table satisfying Stein's third identity. -/
@[expose]
def star5Tbl (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, _ => 4
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 1 | 1, 3 => 4 | 1, _ => 0
  | 2, 0 => 3 | 2, 1 => 0 | 2, 2 => 4 | 2, 3 => 2 | 2, _ => 1
  | 3, 0 => 4 | 3, 1 => 2 | 3, 2 => 0 | 3, 3 => 1 | 3, _ => 3
  | _, 0 => 1 | _, 1 => 4 | _, 2 => 3 | _, 3 => 0 | _, _ => 2

/-- Quasigroup structure on `FinTableQuasigroup star5Tbl`. -/
@[instance_reducible]
def star5Quasigroup : Quasigroup (FinTableQuasigroup star5Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `FinTableQuasigroup star5Tbl` satisfies Stein's third identity. -/
theorem star5_isSteinThird : IsSteinThird (FinTableQuasigroup star5Tbl) := by
  rw [FinTableQuasigroup.isSteinThird_finTableQuasigroup_iff]; decide

/-- `FinTableQuasigroup.of 0` is a left identity in `FinTableQuasigroup star5Tbl`. -/
theorem star5_leftIdentity (x : FinTableQuasigroup star5Tbl) :
    FinTableQuasigroup.of 0 * x = x :=
  FinTableQuasigroup.ext ((by decide : ∀ y : Fin 5, star5Tbl 0 y = y) x.val)

/-- Order-5 idempotent Cayley table satisfying Stein's third identity. -/
@[expose]
def dot5Tbl (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4 | 0, _ => 1
  | 1, 0 => 3 | 1, 1 => 1 | 1, 2 => 4 | 1, 3 => 2 | 1, _ => 0
  | 2, 0 => 4 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 1 | 2, _ => 3
  | 3, 0 => 1 | 3, 1 => 4 | 3, 2 => 0 | 3, 3 => 3 | 3, _ => 2
  | _, 0 => 2 | _, 1 => 3 | _, 2 => 1 | _, 3 => 0 | _, _ => 4

/-- Quasigroup structure on `FinTableQuasigroup dot5Tbl`. -/
@[instance_reducible]
def dot5Quasigroup : Quasigroup (FinTableQuasigroup dot5Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `FinTableQuasigroup dot5Tbl` satisfies Stein's third identity. -/
theorem dot5_isSteinThird : IsSteinThird (FinTableQuasigroup dot5Tbl) := by
  rw [FinTableQuasigroup.isSteinThird_finTableQuasigroup_iff]; decide

/-- `FinTableQuasigroup dot5Tbl` is idempotent. -/
theorem dot5_isIdempotent : IsIdempotent (FinTableQuasigroup dot5Tbl) := by
  rw [FinTableQuasigroup.isIdempotent_finTableQuasigroup_iff]; decide

/-- First order-4 comparison Cayley table (satisfies Stein's third identity, not Schröder's). -/
@[expose]
def ast4Tbl (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3 | 0, _ => 2
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 1 | 1, _ => 0
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 2 | 2, _ => 3
  | _, 0 => 3 | _, 1 => 2 | _, 2 => 0 | _, _ => 1

/-- Quasigroup structure on `FinTableQuasigroup ast4Tbl`. -/
@[instance_reducible]
def ast4Quasigroup : Quasigroup (FinTableQuasigroup ast4Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `FinTableQuasigroup ast4Tbl` satisfies Stein's third identity. -/
theorem ast4_isSteinThird : IsSteinThird (FinTableQuasigroup ast4Tbl) := by
  rw [FinTableQuasigroup.isSteinThird_finTableQuasigroup_iff]; decide

/-- `FinTableQuasigroup ast4Tbl` does not satisfy Schröder's identity (refuted at `(0, 1)`). -/
theorem ast4_not_isSchroder : ¬ IsSchroder (FinTableQuasigroup ast4Tbl) := fun h ↦ by
  have h01 := congrArg FinTableQuasigroup.val
    (isSchroder_iff.mp h (FinTableQuasigroup.of 0) (FinTableQuasigroup.of 1))
  revert h01; decide

/-- Second order-4 comparison Cayley table (satisfies Schröder's identity, not Stein's third). -/
@[expose]
def circ4Tbl (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 3 | 0, _ => 1
  | 1, 0 => 3 | 1, 1 => 1 | 1, 2 => 0 | 1, _ => 2
  | 2, 0 => 1 | 2, 1 => 3 | 2, 2 => 2 | 2, _ => 0
  | _, 0 => 2 | _, 1 => 0 | _, 2 => 1 | _, _ => 3

/-- Quasigroup structure on `FinTableQuasigroup circ4Tbl`. -/
@[instance_reducible]
def circ4Quasigroup : Quasigroup (FinTableQuasigroup circ4Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `FinTableQuasigroup circ4Tbl` satisfies Schröder's identity. -/
theorem circ4_isSchroder : IsSchroder (FinTableQuasigroup circ4Tbl) := by
  rw [FinTableQuasigroup.isSchroder_finTableQuasigroup_iff]; decide

/-- `FinTableQuasigroup circ4Tbl` does not satisfy Stein's third identity (refuted at `(0, 1)`). -/
theorem circ4_not_isSteinThird : ¬ IsSteinThird (FinTableQuasigroup circ4Tbl) := fun h ↦ by
  have h01 := congrArg FinTableQuasigroup.val
    (isSteinThird_iff.mp h (FinTableQuasigroup.of 0) (FinTableQuasigroup.of 1))
  revert h01; decide

end Papers.arxiv_2206_12844
