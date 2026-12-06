module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Bovdi, V. Shchedryk, "Adequacy of
   nonsingular matrices over commutative principal ideal domains", arXiv:2209.01408,
   https://arxiv.org/abs/2209.01408. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Commutative and Noncommutative Adequacy Foundations

This module formalizes, in Lean with standard axioms, the ring-theoretic foundations of element
and set adequacy for commutative Bézout rings and noncommutative rings, together with left/right
duality, transpose transfer on square matrix rings, coincidence with Helmer's definition over
commutative Bézout rings and principal ideal domains, Gatalevych adequacy, and compiling
counterexamples documenting the boundary repairs to the adequacy definition.

## Main declarations

* `Papers.arxiv_2209_01408.IsStrongAssociate`: strong associates $a = b e$ with $e \in U(R)$,
  identified with `Associated b a` via `isStrongAssociate_iff_associated`.
* `Papers.arxiv_2209_01408.rightIdeal`, `Papers.arxiv_2209_01408.leftIdeal`: principal right
  ideals $aK$ (modeled as ideals of $K^{\mathrm{op}}$) and principal left ideals $Ka$, with full
  membership, inclusion, top, and coprimality characterizations.
* `Papers.arxiv_2209_01408.IsRelativelyPrimePart`,
  `Papers.arxiv_2209_01408.IsHelmerAdequatePart`,
  `Papers.arxiv_2209_01408.IsHelmerAdequateRing`: Helmer's commutative adequacy definitions,
  adequacy of commutative principal ideal domains (`isHelmerAdequateRing_of_isPrincipalIdealRing`),
  and uniqueness up to strong associates in commutative Bézout domains
  (`isHelmerAdequatePart_isStrongAssociate`, `isRelativelyPrimePart_isStrongAssociate`).
* `Papers.arxiv_2209_01408.IsLeftAdequateDecomp`,
  `Papers.arxiv_2209_01408.IsLeftAdequatePart`, `Papers.arxiv_2209_01408.IsLeftAdequateTo`,
  and right/two-sided counterparts `IsRightAdequateDecomp`, `IsRightAdequatePart`,
  `IsRightAdequateTo`, `IsLeftAdequateSet`, `IsRightAdequateSet`, `IsAdequateSet`:
  Bovdi–Shchedryk noncommutative adequacy, opposite-ring duality (`isRightAdequateDecomp_iff_op`),
  unconditional self-adequacy (`isLeftAdequateTo_self`, `isRightAdequateTo_self`), matrix
  transpose transfer (`matrix_isRightAdequateTo_iff_transpose`,
  `isAdequateSet_of_transpose_mem_of_isLeftAdequateSet`), and equivalence with Helmer's
  definition (`isLeftAdequatePart_iff_isHelmerAdequatePart`,
  `isLeftAdequateTo_iff_exists_isRelativelyPrimePart`).
* `Papers.arxiv_2209_01408.IsGatalevychLeftAdequateDecomp`,
  `Papers.arxiv_2209_01408.IsGatalevychLeftAdequateTo`: left adequacy in the sense of
  Gatalevych.
* `Papers.arxiv_2209_01408.not_exists_mul_nonunits_one_matrix_int`,
  `Papers.arxiv_2209_01408.not_exists_mul_nonunits_diag_one_two_int`,
  `Papers.arxiv_2209_01408.erratum_unit_p_counterexample_int`: compiling counterexamples for
  the adequacy definition boundary clauses.

## Source correspondence

* `arXiv:2209.01408v2`, Section 1: strong associates (`IsStrongAssociate`).
* `arXiv:2209.01408v2`, Section 1 and Section 3: Helmer's relatively prime part, adequate part,
  adequate ring, PID adequacy, and uniqueness up to strong associates.
* `arXiv:2209.01408v2`, Section 1: noncommutative left/right element and set adequacy and
  coincidence with Helmer's definition on commutative PIDs (using $\neg\,\mathrm{IsUnit}\ p$ in
  condition (ii) and non-strict inclusion $\subseteq$ for $\subset$).
* `arXiv:2209.01408v2`, Section 4: left adequacy in the sense of Gatalevych.
-/

public section

namespace Papers.arxiv_2209_01408

open scoped Matrix

/-! ### Strong associates -/

/-- Two elements $a, b$ of a monoid $R$ are strong associates if $a = b e$ for some unit
$e \in R^\times$. -/
def IsStrongAssociate {R : Type*} [Monoid R] (a b : R) : Prop :=
  ∃ e : Rˣ, a = b * e

/-- Definitional unfolding of `IsStrongAssociate`. -/
theorem isStrongAssociate_def {R : Type*} [Monoid R] (a b : R) :
    IsStrongAssociate a b ↔ ∃ e : Rˣ, a = b * e := Iff.rfl

/-- Strong association `a = b * e` coincides with `Associated b a`. -/
@[simp, grind =]
theorem isStrongAssociate_iff_associated {R : Type*} [Monoid R] {a b : R} :
    IsStrongAssociate a b ↔ Associated b a :=
  exists_congr fun _ => eq_comm

/-- Strong association is reflexive. -/
@[refl]
theorem IsStrongAssociate.refl {R : Type*} [Monoid R] (a : R) : IsStrongAssociate a a :=
  ⟨1, by simp⟩

/-- Strong association is symmetric. -/
@[symm]
theorem IsStrongAssociate.symm {R : Type*} [Monoid R] {a b : R}
    (h : IsStrongAssociate a b) : IsStrongAssociate b a := by
  rw [isStrongAssociate_iff_associated] at h ⊢
  exact h.symm

/-- Symmetry of `IsStrongAssociate` as an equivalence. -/
theorem isStrongAssociate_comm {R : Type*} [Monoid R] {a b : R} :
    IsStrongAssociate a b ↔ IsStrongAssociate b a :=
  ⟨IsStrongAssociate.symm, IsStrongAssociate.symm⟩

/-- Strong association is transitive. -/
@[trans]
theorem IsStrongAssociate.trans {R : Type*} [Monoid R] {a b c : R}
    (hab : IsStrongAssociate a b) (hbc : IsStrongAssociate b c) :
    IsStrongAssociate a c := by
  rw [isStrongAssociate_iff_associated] at hab hbc ⊢
  exact hbc.trans hab

/-- Strong associates over a commutative monoid divide each other. -/
theorem IsStrongAssociate.dvd {R : Type*} [CommMonoid R] {a b : R}
    (h : IsStrongAssociate a b) : a ∣ b := by
  rcases h.symm with ⟨e, rfl⟩
  exact ⟨e, rfl⟩

/-- Strong associates preserve unit status. -/
theorem IsStrongAssociate.isUnit_iff {R : Type*} [Monoid R] {a b : R}
    (h : IsStrongAssociate a b) : IsUnit a ↔ IsUnit b := by
  rw [isStrongAssociate_iff_associated] at h
  exact h.symm.isUnit_iff

/-! ### Principal right and left ideals in rings -/

/-- The principal right ideal $aK$ of a ring $K$, represented as the ideal generated by
$\mathrm{op}(a)$ in the opposite ring $K^{\mathrm{op}}$. -/
def rightIdeal {K : Type*} [Ring K] (a : K) : Ideal Kᵐᵒᵖ :=
  Ideal.span {MulOpposite.op a}

/-- Definitional unfolding of `rightIdeal`. -/
theorem rightIdeal_def {K : Type*} [Ring K] (a : K) :
    rightIdeal a = Ideal.span {MulOpposite.op a} := by
  unfold rightIdeal; rfl

/-- The principal left ideal $Ka$ of a ring $K$. -/
def leftIdeal {K : Type*} [Ring K] (a : K) : Ideal K :=
  Ideal.span {a}

/-- Definitional unfolding of `leftIdeal`. -/
theorem leftIdeal_def {K : Type*} [Ring K] (a : K) :
    leftIdeal a = Ideal.span {a} := by
  unfold leftIdeal; rfl

/-- Membership of $\mathrm{op}(x)$ in `rightIdeal a` means $x = a r$ for some $r \in K$. -/
@[simp, grind =]
theorem op_mem_rightIdeal_iff {K : Type*} [Ring K] {a x : K} :
    MulOpposite.op x ∈ rightIdeal a ↔ ∃ r : K, x = a * r := by
  rw [rightIdeal_def, Ideal.mem_span_singleton']
  exact ⟨fun ⟨y, hy⟩ => ⟨y.unop, MulOpposite.op_injective (by simpa using hy.symm)⟩,
    fun ⟨r, hr⟩ => ⟨MulOpposite.op r, by simp [hr, MulOpposite.op_mul]⟩⟩

/-- Membership of $x$ in `leftIdeal a` means $x = r a$ for some $r \in K$. -/
@[simp, grind =]
theorem mem_leftIdeal_iff {K : Type*} [Ring K] {a x : K} :
    x ∈ leftIdeal a ↔ ∃ r : K, x = r * a := by
  rw [leftIdeal_def, Ideal.mem_span_singleton']
  exact exists_congr fun _ => eq_comm

/-- Every element belongs to its own principal right ideal. -/
theorem op_self_mem_rightIdeal {K : Type*} [Ring K] (a : K) :
    MulOpposite.op a ∈ rightIdeal a :=
  op_mem_rightIdeal_iff.mpr ⟨1, (mul_one a).symm⟩

/-- Every element belongs to its own principal left ideal. -/
theorem self_mem_leftIdeal {K : Type*} [Ring K] (a : K) : a ∈ leftIdeal a :=
  mem_leftIdeal_iff.mpr ⟨1, (one_mul a).symm⟩

/-- The principal right ideal generated by $1$ is the whole ring. -/
@[simp]
theorem rightIdeal_one {K : Type*} [Ring K] : rightIdeal (1 : K) = ⊤ := by
  rw [rightIdeal_def, MulOpposite.op_one, Ideal.span_singleton_one]

/-- The principal left ideal generated by $1$ is the whole ring. -/
@[simp]
theorem leftIdeal_one {K : Type*} [Ring K] : leftIdeal (1 : K) = ⊤ := by
  rw [leftIdeal_def, Ideal.span_singleton_one]

/-- The principal right ideal generated by $0$ is the zero ideal. -/
@[simp]
theorem rightIdeal_zero {K : Type*} [Ring K] : rightIdeal (0 : K) = ⊥ := by
  rw [rightIdeal_def, MulOpposite.op_zero, Ideal.span_singleton_zero]

/-- The principal left ideal generated by $0$ is the zero ideal. -/
@[simp]
theorem leftIdeal_zero {K : Type*} [Ring K] : leftIdeal (0 : K) = ⊥ := by
  rw [leftIdeal_def, Ideal.span_singleton_zero]

/-- Inclusion of principal right ideals $aK \subseteq bK$ holds iff $a = b r$ for some $r \in K$. -/
theorem rightIdeal_le_rightIdeal_iff {K : Type*} [Ring K] {a b : K} :
    rightIdeal a ≤ rightIdeal b ↔ ∃ r : K, a = b * r := by
  rw [rightIdeal_def, Ideal.span_singleton_le_iff_mem, op_mem_rightIdeal_iff]

/-- Inclusion of principal left ideals $Ka \subseteq Kb$ holds iff $a = r b$ for some $r \in K$. -/
theorem leftIdeal_le_leftIdeal_iff {K : Type*} [Ring K] {a b : K} :
    leftIdeal a ≤ leftIdeal b ↔ ∃ r : K, a = r * b := by
  rw [leftIdeal_def, Ideal.span_singleton_le_iff_mem, mem_leftIdeal_iff]

/-- The principal right ideal $aK$ equals the whole ring iff $a$ has a right inverse. -/
theorem rightIdeal_eq_top_iff {K : Type*} [Ring K] {a : K} :
    rightIdeal a = ⊤ ↔ ∃ r : K, a * r = 1 := by
  rw [Ideal.eq_top_iff_one, ← MulOpposite.op_one, op_mem_rightIdeal_iff]
  exact exists_congr fun _ => eq_comm

/-- The principal left ideal $Ka$ equals the whole ring iff $a$ has a left inverse. -/
theorem leftIdeal_eq_top_iff {K : Type*} [Ring K] {a : K} :
    leftIdeal a = ⊤ ↔ ∃ r : K, r * a = 1 := by
  rw [Ideal.eq_top_iff_one, mem_leftIdeal_iff]
  exact exists_congr fun _ => eq_comm

/-- Coprimality of principal right ideals $aK + bK = K$ holds iff $a x + b y = 1$ for some
$x, y \in K$. -/
theorem rightIdeal_sup_eq_top_iff {K : Type*} [Ring K] {a b : K} :
    rightIdeal a ⊔ rightIdeal b = ⊤ ↔ ∃ x y : K, a * x + b * y = 1 := by
  rw [Ideal.eq_top_iff_one, rightIdeal_def, rightIdeal_def, ← Ideal.span_union,
    Set.singleton_union, Ideal.mem_span_pair]
  exact ⟨fun ⟨x, y, h⟩ => ⟨x.unop, y.unop, by simpa using congr_arg MulOpposite.unop h⟩,
    fun ⟨x, y, h⟩ => ⟨MulOpposite.op x, MulOpposite.op y,
      MulOpposite.unop_injective (by simpa using h)⟩⟩

/-- Coprimality of principal left ideals $Ka + Kb = K$ holds iff $x a + y b = 1$ for some
$x, y \in K$. -/
theorem leftIdeal_sup_eq_top_iff {K : Type*} [Ring K] {a b : K} :
    leftIdeal a ⊔ leftIdeal b = ⊤ ↔ ∃ x y : K, x * a + y * b = 1 := by
  rw [Ideal.eq_top_iff_one, leftIdeal_def, leftIdeal_def, ← Ideal.span_union,
    Set.singleton_union, Ideal.mem_span_pair]

/-- Over a Dedekind-finite ring (in particular any commutative ring or square matrix ring over a
commutative ring), `rightIdeal a = ⊤` holds iff `IsUnit a`. -/
theorem rightIdeal_eq_top_iff_isUnit {K : Type*} [Ring K] [IsDedekindFiniteMonoid K] {a : K} :
    rightIdeal a = ⊤ ↔ IsUnit a := by
  rw [rightIdeal_eq_top_iff]
  exact ⟨fun ⟨r, hr⟩ => IsUnit.of_mul_eq_one r hr, fun h => ⟨↑h.unit⁻¹, h.mul_val_inv⟩⟩

/-- Over a Dedekind-finite ring, `leftIdeal a = ⊤` holds iff `IsUnit a`. -/
theorem leftIdeal_eq_top_iff_isUnit {K : Type*} [Ring K] [IsDedekindFiniteMonoid K] {a : K} :
    leftIdeal a = ⊤ ↔ IsUnit a := by
  rw [leftIdeal_eq_top_iff]
  exact ⟨fun ⟨r, hr⟩ => IsUnit.of_mul_eq_one_right r hr, fun h => ⟨↑h.unit⁻¹, h.val_inv_mul⟩⟩

/-- Over a commutative ring, `rightIdeal a = ⊤` holds iff `IsUnit a`. -/
theorem commRing_rightIdeal_eq_top_iff_isUnit {R : Type*} [CommRing R] {a : R} :
    rightIdeal a = ⊤ ↔ IsUnit a := rightIdeal_eq_top_iff_isUnit

/-- Over a commutative ring, `leftIdeal a = ⊤` holds iff `IsUnit a`. -/
theorem commRing_leftIdeal_eq_top_iff_isUnit {R : Type*} [CommRing R] {a : R} :
    leftIdeal a = ⊤ ↔ IsUnit a := leftIdeal_eq_top_iff_isUnit

/-- Over a square matrix ring with entries in a commutative ring, `rightIdeal A = ⊤` holds iff
`IsUnit A`. -/
theorem matrix_rightIdeal_eq_top_iff_isUnit {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {A : Matrix n n R} :
    rightIdeal A = ⊤ ↔ IsUnit A := rightIdeal_eq_top_iff_isUnit

/-- Over a square matrix ring with entries in a commutative ring, `leftIdeal A = ⊤` holds iff
`IsUnit A`. -/
theorem matrix_leftIdeal_eq_top_iff_isUnit {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {A : Matrix n n R} :
    leftIdeal A = ⊤ ↔ IsUnit A := leftIdeal_eq_top_iff_isUnit

/-- Over a commutative ring, `rightIdeal a ≤ rightIdeal b` holds iff `b ∣ a`. -/
theorem commRing_rightIdeal_le_rightIdeal_iff_dvd {R : Type*} [CommRing R] {a b : R} :
    rightIdeal a ≤ rightIdeal b ↔ b ∣ a := rightIdeal_le_rightIdeal_iff

/-- Over a commutative ring, `leftIdeal a ≤ leftIdeal b` holds iff `b ∣ a`. -/
theorem commRing_leftIdeal_le_leftIdeal_iff_dvd {R : Type*} [CommRing R] {a b : R} :
    leftIdeal a ≤ leftIdeal b ↔ b ∣ a := by
  rw [leftIdeal_le_leftIdeal_iff]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, by rw [mul_comm, hr]⟩, fun ⟨r, hr⟩ => ⟨r, by rw [mul_comm, hr]⟩⟩

/-- Over a commutative ring, `rightIdeal a ⊔ rightIdeal b = ⊤` holds iff `IsCoprime a b`. -/
theorem commRing_rightIdeal_sup_eq_top_iff_isCoprime {R : Type*} [CommRing R] {a b : R} :
    rightIdeal a ⊔ rightIdeal b = ⊤ ↔ IsCoprime a b := by
  rw [rightIdeal_sup_eq_top_iff]
  exact ⟨fun ⟨x, y, h⟩ => ⟨x, y, by rw [mul_comm x a, mul_comm y b, h]⟩,
    fun ⟨x, y, h⟩ => ⟨x, y, by rw [mul_comm a x, mul_comm b y, h]⟩⟩

/-- Over a commutative ring, `leftIdeal a ⊔ leftIdeal b = ⊤` holds iff `IsCoprime a b`. -/
theorem commRing_leftIdeal_sup_eq_top_iff_isCoprime {R : Type*} [CommRing R] {a b : R} :
    leftIdeal a ⊔ leftIdeal b = ⊤ ↔ IsCoprime a b := leftIdeal_sup_eq_top_iff

private theorem rightIdeal_op_le_iff_leftIdeal_le {K : Type*} [Ring K] {a b : K} :
    rightIdeal (MulOpposite.op a) ≤ rightIdeal (MulOpposite.op b) ↔ leftIdeal a ≤ leftIdeal b := by
  rw [rightIdeal_le_rightIdeal_iff, leftIdeal_le_leftIdeal_iff]
  exact ⟨fun ⟨r, hr⟩ => ⟨r.unop, MulOpposite.op_injective (by simpa using hr)⟩,
    fun ⟨r, hr⟩ => ⟨MulOpposite.op r, by simp [hr, MulOpposite.op_mul]⟩⟩

private theorem rightIdeal_op_eq_top_iff_leftIdeal_eq_top {K : Type*} [Ring K] {a : K} :
    rightIdeal (MulOpposite.op a) = ⊤ ↔ leftIdeal a = ⊤ := by
  rw [rightIdeal_eq_top_iff, leftIdeal_eq_top_iff]
  exact ⟨fun ⟨r, hr⟩ => ⟨r.unop, MulOpposite.op_injective (by simpa using hr)⟩,
    fun ⟨r, hr⟩ => ⟨MulOpposite.op r, MulOpposite.unop_injective (by simpa using hr)⟩⟩

private theorem rightIdeal_op_sup_eq_top_iff_leftIdeal_sup_eq_top {K : Type*} [Ring K] {a b : K} :
    rightIdeal (MulOpposite.op a) ⊔ rightIdeal (MulOpposite.op b) = ⊤ ↔
      leftIdeal a ⊔ leftIdeal b = ⊤ := by
  rw [rightIdeal_sup_eq_top_iff, leftIdeal_sup_eq_top_iff]
  exact ⟨fun ⟨x, y, h⟩ => ⟨x.unop, y.unop, by simpa using congr_arg MulOpposite.unop h⟩,
    fun ⟨x, y, h⟩ => ⟨MulOpposite.op x, MulOpposite.op y,
      MulOpposite.unop_injective (by simpa using h)⟩⟩

/-! ### Helmer's commutative adequacy -/

/-- In a commutative ring $R$, $t$ is a relatively prime part of $b$ with respect to $a$
(written $\mathrm{RP}(b, a)$) if $b = s t$, $t$ and $a$ are coprime, and no non-unit divisor of
$s$ is coprime to $a$. -/
def IsRelativelyPrimePart {R : Type*} [CommRing R] (b a t : R) : Prop :=
  ∃ s : R, b = s * t ∧ IsCoprime t a ∧ ∀ s' : R, ¬ IsUnit s' → s' ∣ s → ¬ IsCoprime s' a

/-- Definitional unfolding of `IsRelativelyPrimePart`. -/
theorem isRelativelyPrimePart_def {R : Type*} [CommRing R] (b a t : R) :
    IsRelativelyPrimePart b a t ↔
      ∃ s : R, b = s * t ∧ IsCoprime t a ∧ ∀ s' : R, ¬ IsUnit s' → s' ∣ s → ¬ IsCoprime s' a :=
  Iff.rfl

/-- In a commutative ring $R$, $s$ is a Helmer adequate part of $b$ with respect to $a$ if
$b = s t$ for some $t$ coprime to $a$ such that no non-unit divisor of $s$ is coprime to $a$. -/
def IsHelmerAdequatePart {R : Type*} [CommRing R] (b a s : R) : Prop :=
  ∃ t : R, b = s * t ∧ IsCoprime t a ∧ ∀ s' : R, ¬ IsUnit s' → s' ∣ s → ¬ IsCoprime s' a

/-- Definitional unfolding of `IsHelmerAdequatePart`. -/
theorem isHelmerAdequatePart_def {R : Type*} [CommRing R] (b a s : R) :
    IsHelmerAdequatePart b a s ↔
      ∃ t : R, b = s * t ∧ IsCoprime t a ∧ ∀ s' : R, ¬ IsUnit s' → s' ∣ s → ¬ IsCoprime s' a :=
  Iff.rfl

/-- Existence of a relatively prime part is equivalent to existence of a Helmer adequate part. -/
theorem exists_isRelativelyPrimePart_iff_exists_isHelmerAdequatePart {R : Type*} [CommRing R]
    {b a : R} :
    (∃ t : R, IsRelativelyPrimePart b a t) ↔ ∃ s : R, IsHelmerAdequatePart b a s :=
  exists_comm

/-- A commutative ring $R$ is adequate in the sense of Helmer if $1 \ne 0$, $R$ is a Bézout ring,
and every nonzero $b \in R$ admits a relatively prime part with respect to every $a \in R$. -/
def IsHelmerAdequateRing (R : Type*) [CommRing R] : Prop :=
  Nontrivial R ∧ IsBezout R ∧ ∀ a b : R, b ≠ 0 → ∃ t : R, IsRelativelyPrimePart b a t

/-- Definitional unfolding of `IsHelmerAdequateRing`. -/
theorem isHelmerAdequateRing_def (R : Type*) [CommRing R] :
    IsHelmerAdequateRing R ↔
      Nontrivial R ∧ IsBezout R ∧ ∀ a b : R, b ≠ 0 → ∃ t : R, IsRelativelyPrimePart b a t :=
  Iff.rfl

/-- In a commutative principal ideal domain, every nonzero element $b$ admits a relatively prime
part with respect to every element $a$. -/
theorem exists_isRelativelyPrimePart_of_isPrincipalIdealRing {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (a : R) {b : R} (hb : b ≠ 0) :
    ∃ t : R, IsRelativelyPrimePart b a t := by
  classical
  refine WellFounded.induction
    (C := fun x => x ≠ 0 → ∃ t : R, IsRelativelyPrimePart x a t)
    (wellFounded_dvdNotUnit (α := R)) b (fun b ih hb => ?_) hb
  by_cases hdiv : ∃ d : R, ¬ IsUnit d ∧ d ∣ b ∧ IsCoprime d a
  · rcases hdiv with ⟨d, hd_nu, ⟨b₁, hb₁_eq⟩, hd_cop⟩
    have hb_eq : b = b₁ * d := by rw [mul_comm, hb₁_eq]
    have hb₁_ne : b₁ ≠ 0 := fun h0 => hb (by simp [hb_eq, h0])
    rcases ih b₁ ⟨hb₁_ne, d, hd_nu, hb_eq⟩ hb₁_ne with ⟨t₁, s, hs_eq, ht₁_cop, hs_min⟩
    exact ⟨t₁ * d, s, by rw [hb_eq, hs_eq, mul_assoc], ht₁_cop.mul_left hd_cop, hs_min⟩
  · push Not at hdiv
    exact ⟨1, b, (mul_one b).symm, isCoprime_one_left,
      fun s' hs'_nu hs'_dvd => hdiv s' hs'_nu hs'_dvd⟩

/-- Every commutative principal ideal domain is an adequate ring in the sense of Helmer. -/
theorem isHelmerAdequateRing_of_isPrincipalIdealRing (R : Type*) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] : IsHelmerAdequateRing R :=
  ⟨inferInstance, inferInstance, fun a _ hb =>
    exists_isRelativelyPrimePart_of_isPrincipalIdealRing a hb⟩

private theorem isCoprime_of_isUnit_gcd {R : Type*} [CommRing R] [IsBezout R] {x y : R}
    (hu : IsUnit (IsBezout.gcd x y)) : IsCoprime x y := by
  rcases IsBezout.gcd_eq_sum x y with ⟨a, b, hab⟩
  refine ⟨↑hu.unit⁻¹ * a, ↑hu.unit⁻¹ * b, ?_⟩
  calc
    ↑hu.unit⁻¹ * a * x + ↑hu.unit⁻¹ * b * y = ↑hu.unit⁻¹ * (a * x + b * y) := by ring
    _ = ↑hu.unit⁻¹ * IsBezout.gcd x y := by rw [hab]
    _ = 1 := hu.val_inv_mul

private theorem helmer_dvd_of_decomp {R : Type*} [CommRing R] [IsBezout R]
    {b a s₁ t₁ s₂ t₂ : R} (hb₁ : b = s₁ * t₁)
    (hs₁ : ∀ s' : R, ¬ IsUnit s' → s' ∣ s₁ → ¬ IsCoprime s' a)
    (hb₂ : b = s₂ * t₂) (ht₂ : IsCoprime t₂ a) : s₁ ∣ s₂ := by
  classical
  have hd_unit : IsUnit (IsBezout.gcd s₁ t₂) := by
    by_contra hd_nu
    exact hs₁ (IsBezout.gcd s₁ t₂) hd_nu (IsBezout.gcd_dvd_left s₁ t₂)
      (ht₂.of_isCoprime_of_dvd_left (IsBezout.gcd_dvd_right s₁ t₂))
  exact (isCoprime_of_isUnit_gcd hd_unit).dvd_of_dvd_mul_left
    ⟨t₁, by rw [mul_comm t₂ s₂, ← hb₂, hb₁]⟩

/-- Over a commutative Bézout domain, Helmer adequate parts of $b$ with respect to $a$ are unique
up to strong associates. -/
theorem isHelmerAdequatePart_isStrongAssociate {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    {b a s₁ s₂ : R} (h₁ : IsHelmerAdequatePart b a s₁) (h₂ : IsHelmerAdequatePart b a s₂) :
    IsStrongAssociate s₁ s₂ := by
  rcases h₁ with ⟨t₁, hb₁, ht₁, hs₁⟩
  rcases h₂ with ⟨t₂, hb₂, ht₂, hs₂⟩
  rw [isStrongAssociate_iff_associated, ← dvd_dvd_iff_associated]
  exact ⟨helmer_dvd_of_decomp hb₂ hs₂ hb₁ ht₁, helmer_dvd_of_decomp hb₁ hs₁ hb₂ ht₂⟩

/-- Over a commutative Bézout domain, relatively prime parts of $b$ with respect to $a$ are unique
up to strong associates. -/
theorem isRelativelyPrimePart_isStrongAssociate {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    {b a t₁ t₂ : R} (h₁ : IsRelativelyPrimePart b a t₁) (h₂ : IsRelativelyPrimePart b a t₂) :
    IsStrongAssociate t₁ t₂ := by
  classical
  rcases h₁ with ⟨s₁, hb₁, ht₁, hs₁⟩
  rcases h₂ with ⟨s₂, hb₂, ht₂, hs₂⟩
  rcases isHelmerAdequatePart_isStrongAssociate ⟨t₁, hb₁, ht₁, hs₁⟩ ⟨t₂, hb₂, ht₂, hs₂⟩ with
    ⟨e, hs_eq⟩
  by_cases hs₂0 : s₂ = 0
  · have hs₁0 : s₁ = 0 := by simp [hs_eq, hs₂0]
    have ht₁_u : IsUnit t₁ := by by_contra h; exact hs₁ t₁ h (hs₁0 ▸ dvd_zero t₁) ht₁
    have ht₂_u : IsUnit t₂ := by by_contra h; exact hs₂ t₂ h (hs₂0 ▸ dvd_zero t₂) ht₂
    exact ⟨ht₂_u.unit⁻¹ * ht₁_u.unit, by simp [Units.val_mul, ← mul_assoc, ht₂_u.mul_val_inv]⟩
  · refine IsStrongAssociate.symm ⟨e, mul_left_cancel₀ hs₂0 ?_⟩
    calc s₂ * t₂ = b := hb₂.symm
      _ = (s₂ * e) * t₁ := hs_eq ▸ hb₁
      _ = s₂ * (t₁ * e) := by ring

/-! ### Bovdi–Shchedryk noncommutative adequacy -/

/-- A Bovdi–Shchedryk left-adequate decomposition $b = s t$ of $b$ with respect to $a$ in a ring
$K$:
(i) for every non-unit $s'$ with $s K \subseteq s' K \ne K$, one has $s' K + a K \ne K$; and
(ii) for every non-unit $t'$ with $t K \subseteq t' K \ne K$, there exist $p, q \in K$ with $p$ a
non-unit such that $s t' = p q$ and $p K + a K = K$. -/
def IsLeftAdequateDecomp {K : Type*} [Ring K] (b a s t : K) : Prop :=
  b = s * t ∧
    (∀ s' : K, ¬ IsUnit s' → rightIdeal s ≤ rightIdeal s' → rightIdeal s' ≠ ⊤ →
      rightIdeal s' ⊔ rightIdeal a ≠ ⊤) ∧
    (∀ t' : K, ¬ IsUnit t' → rightIdeal t ≤ rightIdeal t' → rightIdeal t' ≠ ⊤ →
      ∃ p q : K, ¬ IsUnit p ∧ s * t' = p * q ∧ rightIdeal p ⊔ rightIdeal a = ⊤)

/-- Definitional unfolding of `IsLeftAdequateDecomp`. -/
theorem isLeftAdequateDecomp_def {K : Type*} [Ring K] (b a s t : K) :
    IsLeftAdequateDecomp b a s t ↔
      b = s * t ∧
        (∀ s' : K, ¬ IsUnit s' → rightIdeal s ≤ rightIdeal s' → rightIdeal s' ≠ ⊤ →
          rightIdeal s' ⊔ rightIdeal a ≠ ⊤) ∧
        (∀ t' : K, ¬ IsUnit t' → rightIdeal t ≤ rightIdeal t' → rightIdeal t' ≠ ⊤ →
          ∃ p q : K, ¬ IsUnit p ∧ s * t' = p * q ∧ rightIdeal p ⊔ rightIdeal a = ⊤) :=
  Iff.rfl

/-- An element $s \in K$ is a left adequate part of $b$ with respect to $a$ if there exists
$t \in K$ such that `IsLeftAdequateDecomp b a s t` holds. -/
def IsLeftAdequatePart {K : Type*} [Ring K] (b a s : K) : Prop :=
  ∃ t : K, IsLeftAdequateDecomp b a s t

/-- Definitional unfolding of `IsLeftAdequatePart`. -/
theorem isLeftAdequatePart_def {K : Type*} [Ring K] (b a s : K) :
    IsLeftAdequatePart b a s ↔ ∃ t : K, IsLeftAdequateDecomp b a s t := Iff.rfl

/-- An element $b \in K$ is left adequate to $a \in K$ if $b$ admits a left adequate part with
respect to $a$. -/
def IsLeftAdequateTo {K : Type*} [Ring K] (b a : K) : Prop :=
  ∃ s : K, IsLeftAdequatePart b a s

/-- Definitional unfolding of `IsLeftAdequateTo`. -/
theorem isLeftAdequateTo_def {K : Type*} [Ring K] (b a : K) :
    IsLeftAdequateTo b a ↔ ∃ s : K, IsLeftAdequatePart b a s := Iff.rfl

/-- Characterization of `IsLeftAdequateTo` directly in terms of `IsLeftAdequateDecomp`. -/
theorem isLeftAdequateTo_iff_exists_decomp {K : Type*} [Ring K] {b a : K} :
    IsLeftAdequateTo b a ↔ ∃ s t : K, IsLeftAdequateDecomp b a s t := Iff.rfl

/-- A right-adequate decomposition $b = t s$ of $b$ with respect to $a$ in a ring $K$, dual to
`IsLeftAdequateDecomp` via principal left ideals:
(i) for every non-unit $s'$ with $K s \subseteq K s' \ne K$, one has $K s' + K a \ne K$; and
(ii) for every non-unit $t'$ with $K t \subseteq K t' \ne K$, there exist $p, q \in K$ with $p$ a
non-unit such that $t' s = q p$ and $K p + K a = K$. -/
def IsRightAdequateDecomp {K : Type*} [Ring K] (b a s t : K) : Prop :=
  b = t * s ∧
    (∀ s' : K, ¬ IsUnit s' → leftIdeal s ≤ leftIdeal s' → leftIdeal s' ≠ ⊤ →
      leftIdeal s' ⊔ leftIdeal a ≠ ⊤) ∧
    (∀ t' : K, ¬ IsUnit t' → leftIdeal t ≤ leftIdeal t' → leftIdeal t' ≠ ⊤ →
      ∃ p q : K, ¬ IsUnit p ∧ t' * s = q * p ∧ leftIdeal p ⊔ leftIdeal a = ⊤)

/-- Definitional unfolding of `IsRightAdequateDecomp`. -/
theorem isRightAdequateDecomp_def {K : Type*} [Ring K] (b a s t : K) :
    IsRightAdequateDecomp b a s t ↔
      b = t * s ∧
        (∀ s' : K, ¬ IsUnit s' → leftIdeal s ≤ leftIdeal s' → leftIdeal s' ≠ ⊤ →
          leftIdeal s' ⊔ leftIdeal a ≠ ⊤) ∧
        (∀ t' : K, ¬ IsUnit t' → leftIdeal t ≤ leftIdeal t' → leftIdeal t' ≠ ⊤ →
          ∃ p q : K, ¬ IsUnit p ∧ t' * s = q * p ∧ leftIdeal p ⊔ leftIdeal a = ⊤) :=
  Iff.rfl

/-- An element $s \in K$ is a right adequate part of $b$ with respect to $a$ if there exists
$t \in K$ such that `IsRightAdequateDecomp b a s t` holds. -/
def IsRightAdequatePart {K : Type*} [Ring K] (b a s : K) : Prop :=
  ∃ t : K, IsRightAdequateDecomp b a s t

/-- Definitional unfolding of `IsRightAdequatePart`. -/
theorem isRightAdequatePart_def {K : Type*} [Ring K] (b a s : K) :
    IsRightAdequatePart b a s ↔ ∃ t : K, IsRightAdequateDecomp b a s t := Iff.rfl

/-- An element $b \in K$ is right adequate to $a \in K$ if $b$ admits a right adequate part with
respect to $a$. -/
def IsRightAdequateTo {K : Type*} [Ring K] (b a : K) : Prop :=
  ∃ s : K, IsRightAdequatePart b a s

/-- Definitional unfolding of `IsRightAdequateTo`. -/
theorem isRightAdequateTo_def {K : Type*} [Ring K] (b a : K) :
    IsRightAdequateTo b a ↔ ∃ s : K, IsRightAdequatePart b a s := Iff.rfl

/-- Characterization of `IsRightAdequateTo` directly in terms of `IsRightAdequateDecomp`. -/
theorem isRightAdequateTo_iff_exists_decomp {K : Type*} [Ring K] {b a : K} :
    IsRightAdequateTo b a ↔ ∃ s t : K, IsRightAdequateDecomp b a s t := Iff.rfl

/-- A subset $S \subseteq K$ is left adequate if every nonzero element of $S$ is left adequate to
every element of $S$. -/
def IsLeftAdequateSet {K : Type*} [Ring K] (S : Set K) : Prop :=
  ∀ b ∈ S, b ≠ 0 → ∀ a ∈ S, IsLeftAdequateTo b a

/-- Definitional unfolding of `IsLeftAdequateSet`. -/
theorem isLeftAdequateSet_def {K : Type*} [Ring K] (S : Set K) :
    IsLeftAdequateSet S ↔ ∀ b ∈ S, b ≠ 0 → ∀ a ∈ S, IsLeftAdequateTo b a := Iff.rfl

/-- A subset $S \subseteq K$ is right adequate if every nonzero element of $S$ is right adequate
to every element of $S$. -/
def IsRightAdequateSet {K : Type*} [Ring K] (S : Set K) : Prop :=
  ∀ b ∈ S, b ≠ 0 → ∀ a ∈ S, IsRightAdequateTo b a

/-- Definitional unfolding of `IsRightAdequateSet`. -/
theorem isRightAdequateSet_def {K : Type*} [Ring K] (S : Set K) :
    IsRightAdequateSet S ↔ ∀ b ∈ S, b ≠ 0 → ∀ a ∈ S, IsRightAdequateTo b a := Iff.rfl

/-- A subset $S \subseteq K$ is adequate if it is both left adequate and right adequate. -/
def IsAdequateSet {K : Type*} [Ring K] (S : Set K) : Prop :=
  IsLeftAdequateSet S ∧ IsRightAdequateSet S

/-- Definitional unfolding of `IsAdequateSet`. -/
theorem isAdequateSet_def {K : Type*} [Ring K] (S : Set K) :
    IsAdequateSet S ↔ IsLeftAdequateSet S ∧ IsRightAdequateSet S := Iff.rfl

/-! ### Ring-isomorphism invariance, `MulOpposite` duality, and self-adequacy -/

private theorem rightIdeal_map_le_iff {K₁ K₂ : Type*} [Ring K₁] [Ring K₂] (e : K₁ ≃+* K₂)
    {x y : K₁} : rightIdeal (e x) ≤ rightIdeal (e y) ↔ rightIdeal x ≤ rightIdeal y := by
  rw [rightIdeal_le_rightIdeal_iff, rightIdeal_le_rightIdeal_iff]
  exact ⟨fun ⟨r, hr⟩ => ⟨e.symm r, e.injective (by simp [map_mul, hr])⟩,
    fun ⟨r, hr⟩ => ⟨e r, by simp [← map_mul, hr]⟩⟩

private theorem rightIdeal_map_eq_top_iff {K₁ K₂ : Type*} [Ring K₁] [Ring K₂] (e : K₁ ≃+* K₂)
    {x : K₁} : rightIdeal (e x) = ⊤ ↔ rightIdeal x = ⊤ := by
  rw [rightIdeal_eq_top_iff, rightIdeal_eq_top_iff]
  exact ⟨fun ⟨r, hr⟩ => ⟨e.symm r, e.injective (by simp [map_mul, hr])⟩,
    fun ⟨r, hr⟩ => ⟨e r, by simp [← map_mul, hr]⟩⟩

private theorem rightIdeal_map_sup_eq_top_iff {K₁ K₂ : Type*} [Ring K₁] [Ring K₂] (e : K₁ ≃+* K₂)
    {x y : K₁} :
    rightIdeal (e x) ⊔ rightIdeal (e y) = ⊤ ↔ rightIdeal x ⊔ rightIdeal y = ⊤ := by
  rw [rightIdeal_sup_eq_top_iff, rightIdeal_sup_eq_top_iff]
  exact ⟨fun ⟨u, v, h⟩ => ⟨e.symm u, e.symm v, e.injective (by simp [map_add, map_mul, h])⟩,
    fun ⟨u, v, h⟩ => ⟨e u, e v, by simp [← map_mul, ← map_add, h]⟩⟩

private theorem isLeftAdequateDecomp_map_imp {K₁ K₂ : Type*} [Ring K₁] [Ring K₂] (e : K₁ ≃+* K₂)
    {b a s t : K₁} (h : IsLeftAdequateDecomp b a s t) :
    IsLeftAdequateDecomp (e b) (e a) (e s) (e t) := by
  rcases h with ⟨hb, hi, hii⟩
  refine ⟨by simp [hb, map_mul], ?_, ?_⟩
  · intro s' hs' hle hne
    have h₁ : ¬ IsUnit (e.symm s') := mt (fun hu => by simpa using hu.map e) hs'
    have h₂ : rightIdeal s ≤ rightIdeal (e.symm s') :=
      (rightIdeal_map_le_iff e).mp (by simpa using hle)
    have h₃ : rightIdeal (e.symm s') ≠ ⊤ :=
      mt (fun ht => by simpa using (rightIdeal_map_eq_top_iff e).mpr ht) hne
    exact mt (fun hsup => (rightIdeal_map_sup_eq_top_iff e).mp (by simpa using hsup))
      (hi (e.symm s') h₁ h₂ h₃)
  · intro t' ht' hle hne
    have h₁ : ¬ IsUnit (e.symm t') := mt (fun hu => by simpa using hu.map e) ht'
    have h₂ : rightIdeal t ≤ rightIdeal (e.symm t') :=
      (rightIdeal_map_le_iff e).mp (by simpa using hle)
    have h₃ : rightIdeal (e.symm t') ≠ ⊤ :=
      mt (fun ht => by simpa using (rightIdeal_map_eq_top_iff e).mpr ht) hne
    rcases hii (e.symm t') h₁ h₂ h₃ with ⟨p, q, hp, hpq, hsup⟩
    refine ⟨e p, e q, mt (fun hu => by simpa using hu.map e.symm) hp, ?_,
      (rightIdeal_map_sup_eq_top_iff e).mpr hsup⟩
    simpa [map_mul] using congr_arg e hpq

/-- Left-adequate decompositions are preserved and reflected by ring isomorphisms. -/
theorem isLeftAdequateDecomp_ringEquiv {K₁ K₂ : Type*} [Ring K₁] [Ring K₂] (e : K₁ ≃+* K₂)
    {b a s t : K₁} :
    IsLeftAdequateDecomp (e b) (e a) (e s) (e t) ↔ IsLeftAdequateDecomp b a s t :=
  ⟨fun h => by simpa using isLeftAdequateDecomp_map_imp e.symm h, isLeftAdequateDecomp_map_imp e⟩

/-- Right-adequate decompositions in $K$ correspond exactly to left-adequate decompositions in the
opposite ring $K^{\mathrm{op}}$. -/
theorem isRightAdequateDecomp_iff_op {K : Type*} [Ring K] {b a s t : K} :
    IsRightAdequateDecomp b a s t ↔
      IsLeftAdequateDecomp (MulOpposite.op b) (MulOpposite.op a)
        (MulOpposite.op s) (MulOpposite.op t) := by
  rw [isRightAdequateDecomp_def, isLeftAdequateDecomp_def]
  refine and_congr (by rw [← MulOpposite.op_mul, MulOpposite.op_inj]) (and_congr ?_ ?_)
  · constructor
    · intro h s' hs' hle hne
      induction s' using MulOpposite.rec' with | h s' =>
      exact mt rightIdeal_op_sup_eq_top_iff_leftIdeal_sup_eq_top.mp
        (h s' (by simpa using hs') (rightIdeal_op_le_iff_leftIdeal_le.mp hle)
          (mt rightIdeal_op_eq_top_iff_leftIdeal_eq_top.mpr hne))
    · intro h s' hs' hle hne
      exact mt rightIdeal_op_sup_eq_top_iff_leftIdeal_sup_eq_top.mpr
        (h (MulOpposite.op s') (by simpa using hs') (rightIdeal_op_le_iff_leftIdeal_le.mpr hle)
          (mt rightIdeal_op_eq_top_iff_leftIdeal_eq_top.mp hne))
  · constructor
    · intro h t' ht' hle hne
      induction t' using MulOpposite.rec' with | h t' =>
      rcases h t' (by simpa using ht') (rightIdeal_op_le_iff_leftIdeal_le.mp hle)
        (mt rightIdeal_op_eq_top_iff_leftIdeal_eq_top.mpr hne) with ⟨p, q, hp, hpq, hsup⟩
      refine ⟨MulOpposite.op p, MulOpposite.op q, by simpa using hp, ?_,
        rightIdeal_op_sup_eq_top_iff_leftIdeal_sup_eq_top.mpr hsup⟩
      simpa [MulOpposite.op_mul] using congr_arg MulOpposite.op hpq
    · intro h t' ht' hle hne
      rcases h (MulOpposite.op t') (by simpa using ht')
        (rightIdeal_op_le_iff_leftIdeal_le.mpr hle)
        (mt rightIdeal_op_eq_top_iff_leftIdeal_eq_top.mp hne) with ⟨p, q, hp, hpq, hsup⟩
      induction p using MulOpposite.rec' with | h p =>
      induction q using MulOpposite.rec' with | h q =>
      refine ⟨p, q, by simpa using hp, ?_,
        rightIdeal_op_sup_eq_top_iff_leftIdeal_sup_eq_top.mp hsup⟩
      simpa [MulOpposite.unop_mul] using congr_arg MulOpposite.unop hpq

/-- Right adequate parts in $K$ correspond to left adequate parts in $K^{\mathrm{op}}$. -/
theorem isRightAdequatePart_iff_op {K : Type*} [Ring K] {b a s : K} :
    IsRightAdequatePart b a s ↔
      IsLeftAdequatePart (MulOpposite.op b) (MulOpposite.op a) (MulOpposite.op s) := by
  rw [isRightAdequatePart_def, isLeftAdequatePart_def]
  exact ⟨fun ⟨t, ht⟩ => ⟨MulOpposite.op t, isRightAdequateDecomp_iff_op.mp ht⟩,
    fun ⟨t, ht⟩ => ⟨t.unop, isRightAdequateDecomp_iff_op.mpr (by simpa using ht)⟩⟩

/-- Right adequacy in $K$ corresponds to left adequacy in $K^{\mathrm{op}}$. -/
theorem isRightAdequateTo_iff_op {K : Type*} [Ring K] {b a : K} :
    IsRightAdequateTo b a ↔ IsLeftAdequateTo (MulOpposite.op b) (MulOpposite.op a) := by
  rw [isRightAdequateTo_def, isLeftAdequateTo_def]
  exact ⟨fun ⟨s, hs⟩ => ⟨MulOpposite.op s, isRightAdequatePart_iff_op.mp hs⟩,
    fun ⟨s, hs⟩ => ⟨s.unop, isRightAdequatePart_iff_op.mpr (by simpa using hs)⟩⟩

/-- For every element $b$ of a ring $K$, $(s, t) = (b, 1)$ is a left-adequate decomposition of $b$
with respect to $b$ itself. -/
theorem isLeftAdequateDecomp_self {K : Type*} [Ring K] (b : K) :
    IsLeftAdequateDecomp b b b 1 := by
  refine ⟨(mul_one b).symm, fun s' _ hle hne => by rwa [sup_eq_left.mpr hle], ?_⟩
  intro t' _ hle hne
  rw [rightIdeal_one, top_le_iff] at hle
  exact (hne hle).elim

/-- Every element $b$ of a ring $K$ is its own left adequate part with respect to $b$. -/
theorem isLeftAdequatePart_self {K : Type*} [Ring K] (b : K) : IsLeftAdequatePart b b b :=
  ⟨1, isLeftAdequateDecomp_self b⟩

/-- Every element $b$ of a ring $K$ is left adequate to itself. -/
theorem isLeftAdequateTo_self {K : Type*} [Ring K] (b : K) : IsLeftAdequateTo b b :=
  ⟨b, isLeftAdequatePart_self b⟩

/-- For every element $b$ of a ring $K$, $(s, t) = (b, 1)$ is a right-adequate decomposition of
$b$ with respect to $b$ itself. -/
theorem isRightAdequateDecomp_self {K : Type*} [Ring K] (b : K) :
    IsRightAdequateDecomp b b b 1 := by
  rw [isRightAdequateDecomp_iff_op, MulOpposite.op_one]
  exact isLeftAdequateDecomp_self (MulOpposite.op b)

/-- Every element $b$ of a ring $K$ is its own right adequate part with respect to $b$. -/
theorem isRightAdequatePart_self {K : Type*} [Ring K] (b : K) : IsRightAdequatePart b b b :=
  ⟨1, isRightAdequateDecomp_self b⟩

/-- Every element $b$ of a ring $K$ is right adequate to itself. -/
theorem isRightAdequateTo_self {K : Type*} [Ring K] (b : K) : IsRightAdequateTo b b :=
  ⟨b, isRightAdequatePart_self b⟩

/-- Left adequacy of a set $S$ is equivalent to left adequacy between distinct elements of $S$ for
every nonzero $b \in S$. -/
theorem isLeftAdequateSet_iff_ne {K : Type*} [Ring K] {S : Set K} :
    IsLeftAdequateSet S ↔ ∀ b ∈ S, b ≠ 0 → ∀ a ∈ S, a ≠ b → IsLeftAdequateTo b a := by
  classical
  refine ⟨fun h b hb hb0 a ha _ => h b hb hb0 a ha, fun h b hb hb0 a ha => ?_⟩
  by_cases hab : a = b
  · exact hab ▸ isLeftAdequateTo_self a
  · exact h b hb hb0 a ha hab

/-- Right adequacy of a set $S$ is equivalent to right adequacy between distinct elements of $S$
for every nonzero $b \in S$. -/
theorem isRightAdequateSet_iff_ne {K : Type*} [Ring K] {S : Set K} :
    IsRightAdequateSet S ↔ ∀ b ∈ S, b ≠ 0 → ∀ a ∈ S, a ≠ b → IsRightAdequateTo b a := by
  classical
  refine ⟨fun h b hb hb0 a ha _ => h b hb hb0 a ha, fun h b hb hb0 a ha => ?_⟩
  by_cases hab : a = b
  · exact hab ▸ isRightAdequateTo_self a
  · exact h b hb hb0 a ha hab

/-- Two-sided adequacy of a set $S$ is equivalent to left and right adequacy between all distinct
elements of $S$ ("to the rest of elements") for every nonzero $b \in S$. -/
theorem isAdequateSet_iff_ne {K : Type*} [Ring K] {S : Set K} :
    IsAdequateSet S ↔
      ∀ b ∈ S, b ≠ 0 → ∀ a ∈ S, a ≠ b → IsLeftAdequateTo b a ∧ IsRightAdequateTo b a := by
  rw [isAdequateSet_def, isLeftAdequateSet_iff_ne, isRightAdequateSet_iff_ne]
  exact ⟨fun ⟨hl, hr⟩ b hb hb0 a ha hne => ⟨hl b hb hb0 a ha hne, hr b hb hb0 a ha hne⟩,
    fun h => ⟨fun b hb hb0 a ha hne => (h b hb hb0 a ha hne).1,
      fun b hb hb0 a ha hne => (h b hb hb0 a ha hne).2⟩⟩

/-! ### Matrix transpose duality and set transfer -/

/-- For square matrices over a commutative ring, right-adequate decompositions coincide with
left-adequate decompositions of the transposed matrices. -/
theorem matrix_isRightAdequateDecomp_iff_transpose {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {B A S T : Matrix n n R} :
    IsRightAdequateDecomp B A S T ↔ IsLeftAdequateDecomp Bᵀ Aᵀ Sᵀ Tᵀ := by
  rw [isRightAdequateDecomp_iff_op,
    ← isLeftAdequateDecomp_ringEquiv (Matrix.transposeRingEquiv n R).symm]
  rfl

/-- For square matrices over a commutative ring, right adequate parts coincide with left adequate
parts of the transposed matrices. -/
theorem matrix_isRightAdequatePart_iff_transpose {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {B A S : Matrix n n R} :
    IsRightAdequatePart B A S ↔ IsLeftAdequatePart Bᵀ Aᵀ Sᵀ := by
  rw [isRightAdequatePart_def, isLeftAdequatePart_def]
  exact ⟨fun ⟨T, hT⟩ => ⟨Tᵀ, matrix_isRightAdequateDecomp_iff_transpose.mp hT⟩,
    fun ⟨T, hT⟩ => ⟨Tᵀ, matrix_isRightAdequateDecomp_iff_transpose.mpr (by simpa using hT)⟩⟩

/-- For square matrices over a commutative ring, `B` is right adequate to `A` iff `Bᵀ` is left
adequate to `Aᵀ`. -/
theorem matrix_isRightAdequateTo_iff_transpose {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {B A : Matrix n n R} :
    IsRightAdequateTo B A ↔ IsLeftAdequateTo Bᵀ Aᵀ := by
  rw [isRightAdequateTo_def, isLeftAdequateTo_def]
  exact ⟨fun ⟨S, hS⟩ => ⟨Sᵀ, matrix_isRightAdequatePart_iff_transpose.mp hS⟩,
    fun ⟨S, hS⟩ => ⟨Sᵀ, matrix_isRightAdequatePart_iff_transpose.mpr (by simpa using hS)⟩⟩

/-- Any transpose-closed set of square matrices over a commutative ring that is left adequate is
also right adequate. -/
theorem isRightAdequateSet_of_transpose_mem_of_isLeftAdequateSet {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] {S : Set (Matrix n n R)}
    (hT : ∀ M ∈ S, Mᵀ ∈ S) (hL : IsLeftAdequateSet S) :
    IsRightAdequateSet S :=
  fun B hB hB0 A hA => matrix_isRightAdequateTo_iff_transpose.mpr
    (hL Bᵀ (hT B hB) (fun h => hB0 (by simpa using congrArg Matrix.transpose h)) Aᵀ (hT A hA))

/-- Any transpose-closed set of square matrices over a commutative ring that is left adequate is
two-sided adequate. -/
theorem isAdequateSet_of_transpose_mem_of_isLeftAdequateSet {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] {S : Set (Matrix n n R)}
    (hT : ∀ M ∈ S, Mᵀ ∈ S) (hL : IsLeftAdequateSet S) :
    IsAdequateSet S :=
  ⟨hL, isRightAdequateSet_of_transpose_mem_of_isLeftAdequateSet hT hL⟩

/-! ### Coincidence with Helmer's definition over commutative Bézout rings and PIDs -/

/-- Over a commutative ring, right-adequate decompositions coincide with left-adequate
decompositions. -/
theorem commRing_isRightAdequateDecomp_iff_isLeftAdequateDecomp {R : Type*} [CommRing R]
    {b a s t : R} :
    IsRightAdequateDecomp b a s t ↔ IsLeftAdequateDecomp b a s t := by
  let opEquiv : R ≃+* Rᵐᵒᵖ :=
    { MulOpposite.opAddEquiv with
      map_mul' := fun x y => by simp [MulOpposite.op_mul, mul_comm] }
  rw [isRightAdequateDecomp_iff_op]
  exact isLeftAdequateDecomp_ringEquiv opEquiv

/-- Over a commutative Bézout ring, Bovdi–Shchedryk left-adequate decompositions coincide with
Helmer decompositions. -/
theorem isLeftAdequateDecomp_iff_helmer {R : Type*} [CommRing R] [IsBezout R] {b a s t : R} :
    IsLeftAdequateDecomp b a s t ↔
      b = s * t ∧ IsCoprime t a ∧ ∀ s' : R, ¬ IsUnit s' → s' ∣ s → ¬ IsCoprime s' a := by
  classical
  rw [isLeftAdequateDecomp_def]
  simp only [ne_eq, commRing_rightIdeal_le_rightIdeal_iff_dvd,
    commRing_rightIdeal_eq_top_iff_isUnit, commRing_rightIdeal_sup_eq_top_iff_isCoprime]
  constructor
  · rintro ⟨hb, hi, hii⟩
    have hs_min : ∀ s' : R, ¬ IsUnit s' → s' ∣ s → ¬ IsCoprime s' a :=
      fun s' hnu hdvd => hi s' hnu hdvd hnu
    have hd_unit : IsUnit (IsBezout.gcd t a) := by
      by_contra hd_nu
      rcases hii (IsBezout.gcd t a) hd_nu (IsBezout.gcd_dvd_left t a) hd_nu with
        ⟨p, q, hp_nu, hpq, hp_cop⟩
      have hp_gcd : IsCoprime p (IsBezout.gcd t a) :=
        hp_cop.of_isCoprime_of_dvd_right (IsBezout.gcd_dvd_right t a)
      exact hs_min p hp_nu (hp_gcd.dvd_of_dvd_mul_right ⟨q, hpq⟩) hp_cop
    exact ⟨hb, isCoprime_of_isUnit_gcd hd_unit, hs_min⟩
  · rintro ⟨hb, ht_cop, hs_min⟩
    exact ⟨hb, fun s' hnu hdvd _ => hs_min s' hnu hdvd,
      fun t' hnu hdvd _ => ⟨t', s, hnu, mul_comm s t', ht_cop.of_isCoprime_of_dvd_left hdvd⟩⟩

/-- Over a commutative Bézout ring (and in particular over any commutative PID),
`IsLeftAdequatePart` coincides with Helmer's `IsHelmerAdequatePart`. -/
theorem isLeftAdequatePart_iff_isHelmerAdequatePart {R : Type*} [CommRing R] [IsBezout R]
    {b a s : R} :
    IsLeftAdequatePart b a s ↔ IsHelmerAdequatePart b a s :=
  exists_congr fun _ => isLeftAdequateDecomp_iff_helmer

/-- Over a commutative Bézout ring (and in particular over any commutative PID),
`IsLeftAdequateTo` coincides with the existence of a Helmer relatively prime part. -/
theorem isLeftAdequateTo_iff_exists_isRelativelyPrimePart {R : Type*} [CommRing R] [IsBezout R]
    {b a : R} :
    IsLeftAdequateTo b a ↔ ∃ t : R, IsRelativelyPrimePart b a t := by
  rw [isLeftAdequateTo_def, exists_isRelativelyPrimePart_iff_exists_isHelmerAdequatePart]
  exact exists_congr fun _ => isLeftAdequatePart_iff_isHelmerAdequatePart

/-- Over a commutative PID, every nonzero element $b$ is left adequate to every element $a$. -/
theorem isLeftAdequateTo_of_isPrincipalIdealRing {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (a : R) {b : R} (hb : b ≠ 0) :
    IsLeftAdequateTo b a :=
  isLeftAdequateTo_iff_exists_isRelativelyPrimePart.mpr
    (exists_isRelativelyPrimePart_of_isPrincipalIdealRing a hb)

/-- Over a commutative PID, the set of nonzero elements is a two-sided adequate set. -/
theorem isAdequateSet_setOf_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    IsAdequateSet {b : R | b ≠ 0} := by
  refine ⟨fun b hb _ a _ => isLeftAdequateTo_of_isPrincipalIdealRing a hb, fun b hb _ a _ => ?_⟩
  rcases isLeftAdequateTo_of_isPrincipalIdealRing a hb with ⟨s, t, hst⟩
  exact ⟨s, t, commRing_isRightAdequateDecomp_iff_isLeftAdequateDecomp.mpr hst⟩

/-! ### Gatalevych adequacy -/

/-- A Gatalevych left-adequate decomposition $b = s t$ of $b$ with respect to $a$ in a ring $K$:
$b = s t$, $t K + a K = K$, and for every non-unit $s'$ with $s K \subseteq s' K \ne K$ one has
$s' K + a K \ne K$. -/
def IsGatalevychLeftAdequateDecomp {K : Type*} [Ring K] (b a s t : K) : Prop :=
  b = s * t ∧ rightIdeal t ⊔ rightIdeal a = ⊤ ∧
    ∀ s' : K, ¬ IsUnit s' → rightIdeal s ≤ rightIdeal s' → rightIdeal s' ≠ ⊤ →
      rightIdeal s' ⊔ rightIdeal a ≠ ⊤

/-- Definitional unfolding of `IsGatalevychLeftAdequateDecomp`. -/
theorem isGatalevychLeftAdequateDecomp_def {K : Type*} [Ring K] (b a s t : K) :
    IsGatalevychLeftAdequateDecomp b a s t ↔
      b = s * t ∧ rightIdeal t ⊔ rightIdeal a = ⊤ ∧
        ∀ s' : K, ¬ IsUnit s' → rightIdeal s ≤ rightIdeal s' → rightIdeal s' ≠ ⊤ →
          rightIdeal s' ⊔ rightIdeal a ≠ ⊤ :=
  Iff.rfl

/-- An element $b \in K$ is left adequate in the sense of Gatalevych to $a \in K$ if there exist
$s, t \in K$ satisfying `IsGatalevychLeftAdequateDecomp b a s t`. -/
def IsGatalevychLeftAdequateTo {K : Type*} [Ring K] (b a : K) : Prop :=
  ∃ s t : K, IsGatalevychLeftAdequateDecomp b a s t

/-- Definitional unfolding of `IsGatalevychLeftAdequateTo`. -/
theorem isGatalevychLeftAdequateTo_def {K : Type*} [Ring K] (b a : K) :
    IsGatalevychLeftAdequateTo b a ↔ ∃ s t : K, IsGatalevychLeftAdequateDecomp b a s t :=
  Iff.rfl

/-- Every element $b$ of a ring $K$ is Gatalevych left adequate to itself via $(s, t) = (b, 1)$. -/
theorem isGatalevychLeftAdequateDecomp_self {K : Type*} [Ring K] (b : K) :
    IsGatalevychLeftAdequateDecomp b b b 1 :=
  ⟨(mul_one b).symm, by simp, fun _ _ hle hne => by rwa [sup_eq_left.mpr hle]⟩

/-- Self-adequacy in the sense of Gatalevych. -/
theorem isGatalevychLeftAdequateTo_self {K : Type*} [Ring K] (b : K) :
    IsGatalevychLeftAdequateTo b b :=
  ⟨b, 1, isGatalevychLeftAdequateDecomp_self b⟩

/-- Over a commutative Bézout ring, Gatalevych left-adequate decompositions coincide with
Bovdi–Shchedryk left-adequate decompositions (whereas in noncommutative matrix rings they
diverge). -/
theorem commRing_isGatalevychLeftAdequateDecomp_iff {R : Type*} [CommRing R] [IsBezout R]
    {b a s t : R} :
    IsGatalevychLeftAdequateDecomp b a s t ↔ IsLeftAdequateDecomp b a s t := by
  rw [isGatalevychLeftAdequateDecomp_def, isLeftAdequateDecomp_iff_helmer]
  simp only [ne_eq, commRing_rightIdeal_le_rightIdeal_iff_dvd,
    commRing_rightIdeal_eq_top_iff_isUnit, commRing_rightIdeal_sup_eq_top_iff_isCoprime]
  exact ⟨fun ⟨hb, ht, hs⟩ => ⟨hb, ht, fun s' hnu hdvd => hs s' hnu hdvd hnu⟩,
    fun ⟨hb, ht, hs⟩ => ⟨hb, ht, fun s' hnu hdvd _ => hs s' hnu hdvd⟩⟩

/-- Over a commutative Bézout ring, Gatalevych left adequacy coincides with Bovdi–Shchedryk left
adequacy. -/
theorem commRing_isGatalevychLeftAdequateTo_iff {R : Type*} [CommRing R] [IsBezout R] {b a : R} :
    IsGatalevychLeftAdequateTo b a ↔ IsLeftAdequateTo b a :=
  exists_congr fun _ => exists_congr fun _ => commRing_isGatalevychLeftAdequateDecomp_iff

/-! ### Boundary counterexamples for the adequacy definition -/

private theorem det_diag_one_two_int : (Matrix.diagonal ![(1 : ℤ), 2]).det = 2 := by
  simp [Matrix.det_diagonal, Fin.prod_univ_two]

private theorem not_exists_int_mul_two_of_nonunits {x y : ℤ} (hxy : 2 = x * y)
    (hx : ¬ IsUnit x) (hy : ¬ IsUnit y) : False := by
  have hx1 : x.natAbs ≠ 1 := mt Int.isUnit_iff_natAbs_eq.mpr hx
  have hy1 : y.natAbs ≠ 1 := mt Int.isUnit_iff_natAbs_eq.mpr hy
  have hnat : 2 = x.natAbs * y.natAbs := by
    simpa [Int.natAbs_mul] using congr_arg Int.natAbs hxy
  have hx2 : 2 ≤ x.natAbs := by
    rcases Nat.eq_zero_or_pos x.natAbs with h0 | _; · simp [h0] at hnat
    omega
  have hy2 : 2 ≤ y.natAbs := by
    rcases Nat.eq_zero_or_pos y.natAbs with h0 | _; · simp [h0] at hnat
    omega
  have hge : 4 ≤ x.natAbs * y.natAbs := Nat.mul_le_mul hx2 hy2
  omega

/-- The nonsingular matrix $I_2 \in \mathbb{Z}^{2 \times 2}$ ($\det I_2 = 1 \ne 0$) is left
adequate to itself under `IsLeftAdequateTo`, yet admits no factorization $I_2 = S T$ with
$S, T \notin U(\mathbb{Z}^{2 \times 2})$, demonstrating that $s, t$ cannot be restricted to
non-units in the outer existential of adequacy. -/
theorem not_exists_mul_nonunits_one_matrix_int :
    (1 : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0 ∧
    IsLeftAdequateTo (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 ∧
    ¬ ∃ S T : Matrix (Fin 2) (Fin 2) ℤ,
      (1 : Matrix (Fin 2) (Fin 2) ℤ) = S * T ∧ ¬ IsUnit S ∧ ¬ IsUnit T := by
  refine ⟨by simp, isLeftAdequateTo_self 1, ?_⟩
  rintro ⟨S, T, hST, hS, _⟩
  exact hS (IsUnit.of_mul_eq_one T hST.symm)

/-- Even among non-unit nonsingular matrices in $\mathbb{Z}^{2 \times 2}$,
$B = \mathrm{diag}(1, 2)$ ($\det B = 2 \ne 0$, $\neg\,\mathrm{IsUnit}\ B$) is left adequate to
itself under `IsLeftAdequateTo`, yet admits no factorization $B = S T$ into two non-units
$S, T \notin U(\mathbb{Z}^{2 \times 2})$. -/
theorem not_exists_mul_nonunits_diag_one_two_int :
    (Matrix.diagonal ![(1 : ℤ), 2]).det = 2 ∧
    ¬ IsUnit (Matrix.diagonal ![(1 : ℤ), 2]) ∧
    IsLeftAdequateTo (Matrix.diagonal ![(1 : ℤ), 2]) (Matrix.diagonal ![(1 : ℤ), 2]) ∧
    ¬ ∃ S T : Matrix (Fin 2) (Fin 2) ℤ,
      Matrix.diagonal ![(1 : ℤ), 2] = S * T ∧ ¬ IsUnit S ∧ ¬ IsUnit T := by
  have hnu_two : ¬ IsUnit (2 : ℤ) := by rw [Int.isUnit_iff]; omega
  refine ⟨det_diag_one_two_int, ?_, isLeftAdequateTo_self _, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, det_diag_one_two_int]; exact hnu_two
  · rintro ⟨S, T, hST, hS, hT⟩
    have hdet : 2 = S.det * T.det := by rw [← det_diag_one_two_int, hST, Matrix.det_mul]
    exact not_exists_int_mul_two_of_nonunits hdet
      (mt S.isUnit_iff_isUnit_det.mpr hS) (mt T.isUnit_iff_isUnit_det.mpr hT)

/-- In the commutative PID $\mathbb{Z}$ with $b = 4$, $a = 2$, $s = 2$, and $t = 2$, if unit
values of $p$ (such as $p = 1$) were permitted in condition (ii) of `IsLeftAdequateDecomp`, then
$(s, t) = (2, 2)$ would satisfy both literal conditions (i) and (ii) while failing to be a Helmer
adequate part of $4$ with respect to $2$. -/
theorem erratum_unit_p_counterexample_int :
    ¬ IsUnit (2 : ℤ) ∧
    (4 : ℤ) = 2 * 2 ∧
    (∀ s' : ℤ, ¬ IsUnit s' → rightIdeal (2 : ℤ) ≤ rightIdeal s' → rightIdeal s' ≠ ⊤ →
      rightIdeal s' ⊔ rightIdeal (2 : ℤ) ≠ ⊤) ∧
    (∀ t' : ℤ, ¬ IsUnit t' → rightIdeal (2 : ℤ) ≤ rightIdeal t' → rightIdeal t' ≠ ⊤ →
      ∃ p q : ℤ, (2 : ℤ) * t' = p * q ∧ rightIdeal p ⊔ rightIdeal (2 : ℤ) = ⊤) ∧
    ¬ IsHelmerAdequatePart (4 : ℤ) 2 2 := by
  have hnu_two : ¬ IsUnit (2 : ℤ) := by rw [Int.isUnit_iff]; omega
  refine ⟨hnu_two, by norm_num, fun _ _ hle hne => by rwa [sup_eq_left.mpr hle],
    fun t' _ _ _ => ⟨1, 2 * t', (one_mul _).symm, by simp⟩, ?_⟩
  rintro ⟨t, h4, hcop, _⟩
  have ht2 : t = 2 := by omega
  exact hnu_two (isCoprime_self.mp (ht2 ▸ hcop))

end Papers.arxiv_2209_01408
