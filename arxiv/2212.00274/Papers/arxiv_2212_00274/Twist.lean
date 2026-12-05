module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiqiang Zhang, Xiankun Du,
   "Set-theoretical solutions to the Hom-Yang-Baxter equation and Hom-cycle sets",
   arXiv:2212.00274 (v1), https://arxiv.org/abs/2212.00274. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_00274.DualHomCycleSet
public import Papers.arxiv_2212_00274.AffineHomCycleSet

/-!
# Twists of Left Hom-Quasigroups, Im-Cycle Sets, and Non-Degeneracy

This module formalizes the twist construction $x \cdot' y = \alpha(x) \cdot y$ for left
Hom-quasigroups, the twist endofunctor $T : \mathsf{HQG} \to \mathsf{HQG}$, im-cycle sets and their
range characterization, the mutual twist theorems between im-cycle sets, Rump cycle sets, and
Hom-cycle sets, non-degeneracy of twists (with explicit dual operation) and singleton-image twists,
counterexamples from the order-$4$ Hom-cycle set and $3 \times 3$ affine matrix family, and
nontrivial separation witnesses, strictly inside `namespace Papers.«arxiv-2212.00274»`.

All declarations are proved under standard Lean axioms.

## Main declarations

- `isLeftQuasigroupMul_twistOp`, `isHomLeftQuasigroupMul_twistOp`,
  `HomLeftQuasigroup.twistMul`, `HomLeftQuasigroup.twist`, `HomLeftQuasigroupHom.twist`,
  `HomLeftQuasigroupEquiv.twist`, `homLeftQuasigroupTwist`: twisted operations, morphisms,
  equivalences, and the twist endofunctor $T : \mathsf{HQG} \to \mathsf{HQG}$.
- `isImCycleSetMul_id_iff`, `HomLeftQuasigroupEquiv.isImCycleSet_iff`,
  `HomLeftQuasigroup.isImCycleSet_iff_isCycleSetMul_range`: im-cycle sets and range
  characterization.
- `HomLeftQuasigroup.isImCycleSet_iff_isHomCycleSet_twist`,
  `isImCycleSetMul_iff_isHomCycleSetMul_twistOp`,
  `HomLeftQuasigroup.isHomCycleSet_twist_of_isImCycleSet`,
  `isHomCycleSetMul_twistOp_of_isImCycleSetMul`, `isHomCycleSetMul_twistOp_of_isCycleSetMul`,
  `cycleSet_isHomCycleSetMul_twistOp_of_endo`, `HomCycleSet.isImCycleSet_twist`,
  `isImCycleSetMul_twistOp_of_isHomCycleSetMul`: Theorems 5.1--5.4.
- `HomCycleSet.isDeltaBijective_twist`, `HomCycleSet.deltaDualOp_twist_apply`,
  `isDeltaBijectiveMul_twistOp_of_isHomCycleSetMul`,
  `HomLeftQuasigroup.isDeltaBijective_twist_of_const`,
  `HomLeftQuasigroup.isDeltaBijective_twist_of_subsingleton_range`,
  `isDeltaBijectiveMul_twistOp_of_const`, `zmod2_const_homLeftQuasigroup_not_rightZero`,
  `HomCycleSet.bijective_hom_mul_self`: Theorem 5.5, Lemma 5.6, and Corollary 5.9.
- `isImCycleSetMul_ex4order`, `not_exists_equiv_twist_ex4order`,
  `not_exists_homCycleSet_equiv_twist_ex4order`, `not_exists_imCycleSet_equiv_twist_ex4order`,
  `twistOp_ex58Op`, `twistOp_ex58TwistedOp`, `isImCycleSetMul_ex58Op`,
  `not_isImCycleSetMul_ex58TwistedOp`, `exists_homCycleSet_twist_not_isHomCycleSet`,
  `isDeltaBijectiveMul_twistOp_ex4order`, `bijective_ex4orderOp_hom_self`,
  `ex4order_converse_counterexample`: Remarks 5.7, 5.10 and Example 5.8 twist connections.
- Nontrivial positive, negative, and pairwise separation witnesses for `IsImCycleSetMul`,
  `IsHomCycleSetMul`, and `YangBaxter.IsCycleSetMul`.

## Source correspondence

References `20221201.tex`, Section 5 (Twists, lines 905--1073):
- Twist of a left Hom-quasigroup and functor $T : \mathsf{HQG} \to \mathsf{HQG}$ (lines 906--918):
  `isHomLeftQuasigroupMul_twistOp`, `HomLeftQuasigroup.twistMul`, `HomLeftQuasigroup.twist`,
  `HomLeftQuasigroupHom.twist`, `HomLeftQuasigroupEquiv.twist`, `homLeftQuasigroupTwist`.
- Im-cycle sets and range characterization (lines 920--930):
  `HomLeftQuasigroup.isImCycleSet_iff_isCycleSetMul_range`.
- Theorem 5.1 `\label{ThmStableCS}`, Corollaries 5.2--5.3 `\label{CorSCtoHSC}`, Theorem 5.4
  `\label{Thmhcycle}` (lines 933--994):
  `HomLeftQuasigroup.isImCycleSet_iff_isHomCycleSet_twist`,
  `isImCycleSetMul_iff_isHomCycleSetMul_twistOp`,
  `HomLeftQuasigroup.isHomCycleSet_twist_of_isImCycleSet`,
  `isHomCycleSetMul_twistOp_of_isCycleSetMul`,
  `cycleSet_isHomCycleSetMul_twistOp_of_endo`, `HomCycleSet.isImCycleSet_twist`.
- Theorem 5.5 `\label{thndtw}`, Lemma 5.6 `\label{lemsingnon}`, Remark 5.7, Example 5.8
  `\label{examMatrix}`, Corollary 5.9 `\label{corq'}`, Remark 5.10 (lines 996--1073):
  `HomCycleSet.isDeltaBijective_twist`, `HomCycleSet.deltaDualOp_twist_apply`,
  `HomLeftQuasigroup.isDeltaBijective_twist_of_const`,
  `HomLeftQuasigroup.isDeltaBijective_twist_of_subsingleton_range`,
  `zmod2_const_homLeftQuasigroup_not_rightZero`, `isImCycleSetMul_ex4order`,
  `not_exists_equiv_twist_ex4order`, `not_exists_homCycleSet_equiv_twist_ex4order`,
  `not_exists_imCycleSet_equiv_twist_ex4order`, `twistOp_ex58Op`, `twistOp_ex58TwistedOp`,
  `exists_homCycleSet_twist_not_isHomCycleSet`, `HomCycleSet.bijective_hom_mul_self`,
  `ex4order_converse_counterexample`.

## Formalization notes

1. **Section 5, proof of Lemma 5.6 `\label{lemsingnon}` (`20221201.tex`, lines 1024--1028)**:
   Line 1024 asserts that if $\alpha(X) = \{\theta\}$ in a left Hom-quasigroup, then $\theta$ is a
   right zero of $X$, which does not hold in general (`zmod2_const_homLeftQuasigroup_not_rightZero`
   exhibits $(\mathbb{Z}/2\mathbb{Z}, +, 0)$ with $\alpha \equiv 0$, where $1 + 0 = 1 \neq 0$).
   Line 1028 also writes $\Delta = \sigma_\theta \times \sigma_\theta$ omitting the coordinate swap
   $\tau$. Neither affects Lemma 5.6: $\Delta'(x, y) = (\theta \cdot y, \theta \cdot x) =
   ((\sigma_\theta \times \sigma_\theta) \circ \tau)(x, y)$ is bijective directly from
   bijectivity of $\sigma_\theta$ and $\tau$.
-/

public section

namespace Papers.arxiv_2212_00274

open YangBaxter
open scoped Papers.arxiv_2212_00274

universe u

/-! ### Section 1: Twist of a Left Hom-Quasigroup and Twist Endofunctor -/

section TwistOp
variable {X : Type*}

/-- Twisting a left quasigroup operation `op` by any map `α` yields a left quasigroup operation. -/
theorem isLeftQuasigroupMul_twistOp {op : X → X → X} (h : IsLeftQuasigroupMul op) (α : X → X) :
    IsLeftQuasigroupMul (twistOp op α) := fun x ↦ h (α x)

/-- Twisting a left Hom-quasigroup `(op, α)` yields a left Hom-quasigroup `(twistOp op α, α)`. -/
theorem isHomLeftQuasigroupMul_twistOp {op : X → X → X} {α : X → X}
    (h : IsHomLeftQuasigroupMul op α) : IsHomLeftQuasigroupMul (twistOp op α) α :=
  ⟨fun x ↦ h.1 (α x), fun x y ↦ h.2 (α x) y⟩

end TwistOp

namespace HomLeftQuasigroup
variable (Q : Type*) [HomLeftQuasigroup Q]

/-- Twisted multiplication $x \cdot' y = \alpha(x) \cdot y$ on a left Hom-quasigroup `Q`. -/
@[expose] def twistMul (x y : Q) : Q := hom x * y

/-- Definitional expansion of `HomLeftQuasigroup.twistMul`. -/
lemma twistMul_def : twistMul Q = fun x y : Q ↦ hom x * y := rfl

/-- Pointwise evaluation of `HomLeftQuasigroup.twistMul`. -/
@[simp, grind =] lemma twistMul_apply (x y : Q) : twistMul Q x y = hom x * y := rfl

/-- Twisted left Hom-quasigroup $T(Q, \cdot, \alpha) = (Q, \cdot', \alpha)$ with
$x \cdot' y = \alpha(x) \cdot y$ and $\mathrm{ldiv}'(x, y) = \mathrm{ldiv}(\alpha(x), y)$. -/
@[expose, instance_reducible] def twist : HomLeftQuasigroup Q where
  mul x y := hom x * y
  ldiv x y := LeftQuasigroup.ldiv (hom x) y
  mul_ldiv_cancel x y := LeftQuasigroup.mul_ldiv_cancel (hom x) y
  ldiv_mul_cancel x y := LeftQuasigroup.ldiv_mul_cancel (hom x) y
  hom := hom
  hom_mul x y := hom_mul (hom x) y

/-- Multiplication in `HomLeftQuasigroup.twist Q` is $x \cdot' y = \alpha(x) \cdot y$. -/
@[simp] lemma twist_mul (x y : Q) :
    @HMul.hMul Q Q Q (@instHMul Q (twist Q).toLeftQuasigroup.toMul) x y = hom x * y := rfl

/-- Left division in `HomLeftQuasigroup.twist Q` is $\mathrm{ldiv}(\alpha(x), y)$. -/
@[simp] lemma twist_ldiv (x y : Q) :
    @LeftQuasigroup.ldiv Q (twist Q).toLeftQuasigroup x y = LeftQuasigroup.ldiv (hom x) y := rfl

/-- Endomorphism of `HomLeftQuasigroup.twist Q` coincides with `HomLeftQuasigroup.hom`. -/
@[simp] lemma twist_hom (x : Q) : @hom Q (twist Q) x = hom x := rfl

end HomLeftQuasigroup

namespace HomLeftQuasigroupHom
variable {A B : Type*} [HomLeftQuasigroup A] [HomLeftQuasigroup B]

/-- Any morphism `f : A → B` of left Hom-quasigroups induces a morphism between their twists. -/
@[expose] def twist (f : HomLeftQuasigroupHom A B) :
    @HomLeftQuasigroupHom A B (HomLeftQuasigroup.twist A) (HomLeftQuasigroup.twist B) :=
  @HomLeftQuasigroupHom.mk A B (HomLeftQuasigroup.twist A) (HomLeftQuasigroup.twist B)
    (@MulHom.mk A B (HomLeftQuasigroup.twist A).toLeftQuasigroup.toMul
      (HomLeftQuasigroup.twist B).toLeftQuasigroup.toMul f fun x y ↦ by
        change f (HomLeftQuasigroup.hom x * y) = HomLeftQuasigroup.hom (f x) * f y
        rw [map_mul, f.map_hom])
    f.map_hom

/-- Underlying function of `HomLeftQuasigroupHom.twist f` coincides with `f`. -/
@[simp, grind =] lemma twist_apply (f : HomLeftQuasigroupHom A B) (x : A) :
    @DFunLike.coe (@HomLeftQuasigroupHom A B (HomLeftQuasigroup.twist A)
      (HomLeftQuasigroup.twist B)) A (fun _ ↦ B)
      (@HomLeftQuasigroupHom.instFunLike A B (HomLeftQuasigroup.twist A)
        (HomLeftQuasigroup.twist B))
      f.twist x = f x := rfl

end HomLeftQuasigroupHom

namespace HomLeftQuasigroupEquiv
variable {A B : Type*} [HomLeftQuasigroup A] [HomLeftQuasigroup B]

/-- Any equivalence `e : A ≃ B` of left Hom-quasigroups induces an equivalence of twists. -/
@[expose] def twist (e : HomLeftQuasigroupEquiv A B) :
    @HomLeftQuasigroupEquiv A B (HomLeftQuasigroup.twist A) (HomLeftQuasigroup.twist B) :=
  @HomLeftQuasigroupEquiv.mk A B (HomLeftQuasigroup.twist A) (HomLeftQuasigroup.twist B)
    (@MulEquiv.mk A B (HomLeftQuasigroup.twist A).toLeftQuasigroup.toMul
      (HomLeftQuasigroup.twist B).toLeftQuasigroup.toMul e.toEquiv fun x y ↦ by
        change e (HomLeftQuasigroup.hom x * y) = HomLeftQuasigroup.hom (e x) * e y
        rw [map_mul, e.map_hom])
    e.map_hom

/-- Underlying function of `HomLeftQuasigroupEquiv.twist e` coincides with `e`. -/
@[simp, grind =] lemma twist_apply (e : HomLeftQuasigroupEquiv A B) (x : A) :
    @DFunLike.coe (@HomLeftQuasigroupEquiv A B (HomLeftQuasigroup.twist A)
      (HomLeftQuasigroup.twist B)) A (fun _ ↦ B)
      (@EquivLike.toFunLike _ A B (@HomLeftQuasigroupEquiv.instEquivLike A B
        (HomLeftQuasigroup.twist A) (HomLeftQuasigroup.twist B)))
      e.twist x = e x := rfl

end HomLeftQuasigroupEquiv

section TwistFunctor
open CategoryTheory

/-- Twist endofunctor $T : \mathsf{HQG} \to \mathsf{HQG}$ sending $(Q, \cdot, \alpha)$ to
$(Q, \cdot', \alpha)$ with $x \cdot' y = \alpha(x) \cdot y$. -/
@[expose] def homLeftQuasigroupTwist : HomLeftQuasigroupCat.{u} ⥤ HomLeftQuasigroupCat.{u} where
  obj Q := @HomLeftQuasigroupCat.mk Q.carrier (HomLeftQuasigroup.twist Q.carrier)
  map {A B} f := ⟨@HomLeftQuasigroupHom.twist A.carrier B.carrier A.str B.str f.hom⟩
  map_id _ := HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl
  map_comp _ _ := HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl

/-- The carrier of `homLeftQuasigroupTwist.obj Q` is `Q.carrier`. -/
@[simp, grind =] lemma homLeftQuasigroupTwist_obj_carrier (Q : HomLeftQuasigroupCat.{u}) :
    (homLeftQuasigroupTwist.obj Q).carrier = Q.carrier := rfl

/-- The structure of `homLeftQuasigroupTwist.obj Q` is `HomLeftQuasigroup.twist Q.carrier`. -/
lemma homLeftQuasigroupTwist_obj_str (Q : HomLeftQuasigroupCat.{u}) :
    (homLeftQuasigroupTwist.obj Q).str = HomLeftQuasigroup.twist Q.carrier := rfl

/-- On morphisms, `homLeftQuasigroupTwist.map f` has the same underlying function as `f`. -/
lemma homLeftQuasigroupTwist_map_toFun
    {A B : HomLeftQuasigroupCat.{u}} (f : A ⟶ B) :
    (homLeftQuasigroupTwist.map f).hom.toFun = f.hom.toFun := rfl

end TwistFunctor

/-! ### Section 2: Im-Cycle Sets and Mutual Twist Theorems -/

section ImCycleSet

/-- For $\alpha = \mathrm{id}$, `IsImCycleSetMul op id` reduces to `YangBaxter.IsCycleSetMul op`. -/
@[simp high] theorem isImCycleSetMul_id_iff {X : Type*} (op : X → X → X) :
    IsImCycleSetMul op id ↔ YangBaxter.IsCycleSetMul op := by
  simp only [isImCycleSetMul_iff, isHomLeftQuasigroupMul_id_iff, YangBaxter.isCycleSetMul_iff,
    id_eq, implies_true, true_and]; rfl

private lemma isImCycleSet_mp {A B : Type*} [HomLeftQuasigroup A] [HomLeftQuasigroup B]
    (e : HomLeftQuasigroupEquiv A B) (hA : IsImCycleSet A HomLeftQuasigroup.hom) :
    IsImCycleSet B HomLeftQuasigroup.hom := by
  refine ⟨HomLeftQuasigroup.hom_mul, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]
    simp only [← e.map_hom, ← map_mul e, hA.2.1]
  · rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.apply_symm_apply z]
    simp only [← e.map_hom, ← map_mul e, hA.2.2]

/-- Invariance of `IsImCycleSet` across `HomLeftQuasigroupEquiv`. -/
theorem HomLeftQuasigroupEquiv.isImCycleSet_iff {A B : Type*}
    [HomLeftQuasigroup A] [HomLeftQuasigroup B] (e : HomLeftQuasigroupEquiv A B) :
    IsImCycleSet A HomLeftQuasigroup.hom ↔ IsImCycleSet B HomLeftQuasigroup.hom :=
  ⟨isImCycleSet_mp e, isImCycleSet_mp e.symm⟩

/-- A left Hom-quasigroup `(Q, hom)` is an im-cycle set iff `Set.range (homMulHom Q)` is a Rump
cycle set and $\alpha^3(x)\alpha(y) = \alpha(x)\alpha(y)$ holds for all $x, y \in Q$. -/
theorem HomLeftQuasigroup.isImCycleSet_iff_isCycleSetMul_range (Q : Type*) [HomLeftQuasigroup Q] :
    IsImCycleSet Q hom ↔
      YangBaxter.IsCycleSetMul (fun x y : ↥(Set.range (homMulHom Q)) ↦ x * y) ∧
        (∀ x y : Q, hom (hom (hom x)) * hom y = hom x * hom y) := by
  rw [isImCycleSet_iff, YangBaxter.isCycleSetMul_iff]
  constructor
  · rintro ⟨_, h1, h2⟩
    refine ⟨⟨LeftQuasigroup.isLeftQuasigroup _, fun u v w ↦ Subtype.ext ?_⟩, h1⟩
    rcases u with ⟨_, ⟨x, rfl⟩⟩; rcases v with ⟨_, ⟨y, rfl⟩⟩; rcases w with ⟨_, ⟨z, rfl⟩⟩
    exact h2 x y z
  · rintro ⟨⟨_, hcyc⟩, h1⟩
    exact ⟨hom_mul, h1, fun x y z ↦
      congr_arg Subtype.val (hcyc ⟨hom x, ⟨x, rfl⟩⟩ ⟨hom y, ⟨y, rfl⟩⟩ ⟨hom z, ⟨z, rfl⟩⟩)⟩

/-- A left Hom-quasigroup `(Q, hom)` is an im-cycle set iff its twist `HomLeftQuasigroup.twist Q`
is a Hom-cycle set. -/
theorem HomLeftQuasigroup.isImCycleSet_iff_isHomCycleSet_twist (Q : Type*) [HomLeftQuasigroup Q] :
    IsImCycleSet Q hom ↔ @IsHomCycleSet Q (twist Q).toLeftQuasigroup hom := by
  change IsImCycleSet Q hom ↔ @IsHomCycleSet Q (twist Q).toLeftQuasigroup (@hom Q (twist Q))
  rw [isImCycleSet_iff, @isHomCycleSet_iff_sq_comm Q (twist Q)]
  simp only [twist_mul, twist_hom]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, fun x y z ↦ by simpa only [hom_mul] using h2 (hom x) (hom y) z⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hom_mul, h1, fun x y z ↦ ?_⟩
    have h2' := h2 (hom x) (hom y) z
    have hL : hom (hom (hom x) * hom (hom y)) * (hom (hom (hom x)) * hom z) =
        (hom x * hom y) * (hom x * hom z) := by
      rw [h1 x z, ← hom_mul x z, ← hom_mul (hom x) (hom y), ← hom_mul x y,
        h1 (x * y) (x * z), hom_mul x y, hom_mul x z]
    have hR : hom (hom (hom y) * hom (hom x)) * (hom (hom (hom y)) * hom z) =
        (hom y * hom x) * (hom y * hom z) := by
      rw [h1 y z, ← hom_mul y z, ← hom_mul (hom y) (hom x), ← hom_mul y x,
        h1 (y * x) (y * z), hom_mul y x, hom_mul y z]
    rwa [hL, hR] at h2'

/-- For an unbundled left Hom-quasigroup `(op, α)`, `(op, α)` is an im-cycle set iff its twist
`(twistOp op α, α)` is a Hom-cycle set. -/
theorem isImCycleSetMul_iff_isHomCycleSetMul_twistOp {X : Type*} {op : X → X → X} {α : X → X}
    (h : IsHomLeftQuasigroupMul op α) :
    IsImCycleSetMul op α ↔ IsHomCycleSetMul (twistOp op α) α := by
  let inst : HomLeftQuasigroup X := HomLeftQuasigroup.ofIsHomLeftQuasigroupMul h
  have hiff := @HomLeftQuasigroup.isImCycleSet_iff_isHomCycleSet_twist X inst
  rw [isImCycleSet_iff, isHomCycleSet_iff, isHomLeftQuasigroup_iff, isHomLeftQuasigroup_iff] at hiff
  simp only [HomLeftQuasigroup.twist_mul, HomLeftQuasigroup.ofIsHomLeftQuasigroupMul_mul,
    HomLeftQuasigroup.ofIsHomLeftQuasigroupMul_hom] at hiff
  rw [isImCycleSetMul_iff, isHomCycleSetMul_iff]
  have htw : IsHomLeftQuasigroupMul (twistOp op α) α := isHomLeftQuasigroupMul_twistOp h
  exact ⟨fun ⟨_, him⟩ ↦ ⟨htw, (hiff.mp ⟨h.2, him⟩).2⟩,
    fun ⟨_, hcs⟩ ↦ ⟨h, (hiff.mpr ⟨htw.2, hcs⟩).2⟩⟩

/-- The twist of an im-cycle set is a Hom-cycle set. -/
theorem HomLeftQuasigroup.isHomCycleSet_twist_of_isImCycleSet (Q : Type*) [HomLeftQuasigroup Q]
    (h : IsImCycleSet Q hom) : @IsHomCycleSet Q (twist Q).toLeftQuasigroup hom :=
  (isImCycleSet_iff_isHomCycleSet_twist Q).mp h

/-- Unbundled form: the twist of an im-cycle set `(op, α)` is a Hom-cycle set. -/
theorem isHomCycleSetMul_twistOp_of_isImCycleSetMul {X : Type*} {op : X → X → X} {α : X → X}
    (h : IsImCycleSetMul op α) : IsHomCycleSetMul (twistOp op α) α :=
  (isImCycleSetMul_iff_isHomCycleSetMul_twistOp h.1).mp h

/-- If `op` is a Rump cycle set with an endomorphism `α` satisfying
$\mathrm{op}(\alpha^3(x), \alpha(y)) = \mathrm{op}(\alpha(x), \alpha(y))$, then
`(twistOp op α, α)` is a Hom-cycle set. -/
theorem isHomCycleSetMul_twistOp_of_isCycleSetMul {X : Type*} {op : X → X → X} {α : X → X}
    (hcs : YangBaxter.IsCycleSetMul op) (hend : ∀ x y : X, α (op x y) = op (α x) (α y))
    (h3 : ∀ x y : X, op (α (α (α x))) (α y) = op (α x) (α y)) :
    IsHomCycleSetMul (twistOp op α) α :=
  isHomCycleSetMul_twistOp_of_isImCycleSetMul
    ⟨⟨hcs.1, hend⟩, h3, fun x y z ↦ hcs.2 (α x) (α y) (α z)⟩

/-- For a `YangBaxter.CycleSet X` with an endomorphism `α` satisfying
$\alpha^3(x) \cdot \alpha(y) = \alpha(x) \cdot \alpha(y)$, the twist forms a Hom-cycle set. -/
theorem cycleSet_isHomCycleSetMul_twistOp_of_endo (X : Type*) [CycleSet X]
    {α : X → X} (hend : ∀ x y : X, α (CycleSet.sigma x y) = CycleSet.sigma (α x) (α y))
    (h3 : ∀ x y : X, CycleSet.sigma (α (α (α x))) (α y) = CycleSet.sigma (α x) (α y)) :
    IsHomCycleSetMul (twistOp (fun x y : X ↦ CycleSet.sigma x y) α) α :=
  isHomCycleSetMul_twistOp_of_isCycleSetMul (CycleSet.isCycleSetMul_sigma X) hend h3

/-- The twist of a Hom-cycle set is an im-cycle set. -/
theorem HomCycleSet.isImCycleSet_twist (Q : Type*) [HomCycleSet Q] :
    @IsImCycleSet Q (HomLeftQuasigroup.twist Q).toLeftQuasigroup HomLeftQuasigroup.hom := by
  rw [isImCycleSet_iff]
  let α : Q → Q := HomLeftQuasigroup.hom
  have hmul : ∀ x y : Q, α (x * y) = α x * α y := HomLeftQuasigroup.hom_mul
  have hsq : ∀ x y : Q, α (α x) * α y = x * α y := hom_sq_mul_hom
  have hstep : ∀ x y z : Q, (α (α x) * α y) * (α x * α z) = (x * α y) * (α x * α z) := by
    intro x y z
    rw [← hmul x z, ← HomLeftQuasigroup.mul_hom_sq_mul_hom_eq hsq (α (α x)) (α y) (x * z),
      ← hmul (α x) (α (α y)), ← hmul x (α y), hsq (x * α y) (x * z), hmul x z]
  refine ⟨fun x y ↦ hmul (α x) y, fun x y ↦ hsq (α (α x)) y, fun x y z ↦ ?_⟩
  simp only [HomLeftQuasigroup.twist_mul, HomLeftQuasigroup.hom_mul]
  exact (hstep (α x) (α y) z).trans
    ((hom_cycle_comm (α x) (α y) z).trans (hstep (α y) (α x) z).symm)

/-- Unbundled form: the twist `(twistOp op α, α)` of a Hom-cycle set `(op, α)` is an im-cycle
set. -/
theorem isImCycleSetMul_twistOp_of_isHomCycleSetMul {X : Type*} {op : X → X → X} {α : X → X}
    (h : IsHomCycleSetMul op α) : IsImCycleSetMul (twistOp op α) α := by
  let inst : HomCycleSet X := HomCycleSet.ofIsHomCycleSetMul h
  have him := @HomCycleSet.isImCycleSet_twist X inst
  rw [isImCycleSet_iff] at him
  simp only [HomLeftQuasigroup.twist_mul, HomCycleSet.ofIsHomCycleSetMul_mul,
    HomCycleSet.ofIsHomCycleSetMul_hom] at him
  exact ⟨isHomLeftQuasigroupMul_twistOp h.1, him.2.1, him.2.2⟩

end ImCycleSet

/-! ### Section 3: Non-Degeneracy of Twists, Singleton Image, and Counterexamples -/

section NondegenerateTwists

namespace HomCycleSet
variable (Q : Type*) [HomCycleSet Q] [IsDeltaBijective Q]

private lemma twist_dual_cancel_left (x y : Q) :
    deltaDualOp Q (HomLeftQuasigroup.hom (HomLeftQuasigroup.hom x * y))
        (HomLeftQuasigroup.hom y * x) = x := by
  rw [HomLeftQuasigroup.hom_mul, hom_sq_mul_hom x y]
  exact deltaDualOp_mul_cancel x (HomLeftQuasigroup.hom y)

private lemma twist_dual_cancel_right (x y : Q) :
    HomLeftQuasigroup.hom (deltaDualOp Q (HomLeftQuasigroup.hom x) y) *
        deltaDualOp Q (HomLeftQuasigroup.hom y) x = x := by
  have hhom : HomLeftQuasigroup.hom (deltaDualOp Q (HomLeftQuasigroup.hom x) y) =
      deltaDualOp Q (HomLeftQuasigroup.hom (HomLeftQuasigroup.hom x)) (HomLeftQuasigroup.hom y) :=
    @HomLeftQuasigroup.hom_mul Q (dual Q).toHomLeftQuasigroup (HomLeftQuasigroup.hom x) y
  have hsq : deltaDualOp Q (HomLeftQuasigroup.hom (HomLeftQuasigroup.hom x))
        (HomLeftQuasigroup.hom y) =
      deltaDualOp Q x (HomLeftQuasigroup.hom y) := @hom_sq_mul_hom Q (dual Q) x y
  rw [hhom, hsq]; exact mul_deltaDualOp_cancel x (HomLeftQuasigroup.hom y)

/-- If `(Q, *, hom)` is a non-degenerate ($\Delta$-bijective) Hom-cycle set, then its twist
`HomLeftQuasigroup.twist Q` is also non-degenerate. -/
theorem isDeltaBijective_twist :
    @IsDeltaBijective Q (HomLeftQuasigroup.twist Q).toLeftQuasigroup.toMul := by
  rw [@isDeltaBijective_iff_exists_dual Q (HomLeftQuasigroup.twist Q).toLeftQuasigroup.toMul]
  exact ⟨fun x y ↦ deltaDualOp Q (HomLeftQuasigroup.hom x) y,
    twist_dual_cancel_left Q, twist_dual_cancel_right Q⟩

/-- Explicit formula for Bonatto's dual operation of the twist of a non-degenerate Hom-cycle set:
$x \circ' y = \alpha(x) \circ y$. -/
theorem deltaDualOp_twist_apply (x y : Q) :
    @deltaDualOp Q (HomLeftQuasigroup.twist Q).toLeftQuasigroup.toMul
      (isDeltaBijective_twist Q) x y = deltaDualOp Q (HomLeftQuasigroup.hom x) y := by
  have huniq := (@IsDeltaBijective.existsUnique_dual Q
    (HomLeftQuasigroup.twist Q).toLeftQuasigroup.toMul (isDeltaBijective_twist Q)).unique
    (y₁ := @deltaDualOp Q (HomLeftQuasigroup.twist Q).toLeftQuasigroup.toMul
      (isDeltaBijective_twist Q))
    (y₂ := fun u v ↦ deltaDualOp Q (HomLeftQuasigroup.hom u) v)
    ⟨@deltaDualOp_mul_cancel Q (HomLeftQuasigroup.twist Q).toLeftQuasigroup.toMul
      (isDeltaBijective_twist Q),
     @mul_deltaDualOp_cancel Q (HomLeftQuasigroup.twist Q).toLeftQuasigroup.toMul
      (isDeltaBijective_twist Q)⟩
    ⟨twist_dual_cancel_left Q, twist_dual_cancel_right Q⟩
  exact congr_fun (congr_fun huniq x) y

/-- In any non-degenerate Hom-cycle set `(Q, *, hom)`, the twisted squaring map
$x \mapsto \alpha(x) \cdot x$ is bijective. -/
theorem bijective_hom_mul_self :
    Function.Bijective (fun x : Q ↦ HomLeftQuasigroup.hom x * x) :=
  @IsDeltaBijective.bijective_sq Q (HomLeftQuasigroup.twist Q).toLeftQuasigroup.toMul
    (isDeltaBijective_twist Q)

end HomCycleSet

/-- Unbundled form: the twist of a $\Delta$-bijective Hom-cycle set `(op, α)` is
$\Delta$-bijective. -/
theorem isDeltaBijectiveMul_twistOp_of_isHomCycleSetMul {X : Type*} {op : X → X → X} {α : X → X}
    (hcs : IsHomCycleSetMul op α) (hd : IsDeltaBijectiveMul op) :
    IsDeltaBijectiveMul (twistOp op α) := by
  let inst : HomCycleSet X := HomCycleSet.ofIsHomCycleSetMul hcs
  have hD : @IsDeltaBijective X inst.toLeftQuasigroup.toMul := ⟨hd⟩
  exact (@HomCycleSet.isDeltaBijective_twist X inst hD).bijective_magmaDiag

/-- If `(Q, *, hom)` is a left Hom-quasigroup with constant endomorphism $\alpha(x) = \theta$, then
its twist `HomLeftQuasigroup.twist Q` is $\Delta$-bijective. -/
theorem HomLeftQuasigroup.isDeltaBijective_twist_of_const {Q : Type*} [HomLeftQuasigroup Q]
    {θ : Q} (hα : ∀ x : Q, hom x = θ) :
    @IsDeltaBijective Q (twist Q).toLeftQuasigroup.toMul := by
  rw [@isDeltaBijective_iff Q (twist Q).toLeftQuasigroup.toMul]
  have hdiag : @magmaDiag Q (twist Q).toLeftQuasigroup.toMul =
      Prod.map (LeftQuasigroup.leftMulPerm θ) (LeftQuasigroup.leftMulPerm θ) ∘ Prod.swap :=
    funext fun ⟨x, y⟩ ↦ Prod.ext
      (by change hom x * y = θ * y; rw [hα x]) (by change hom y * x = θ * x; rw [hα y])
  rw [hdiag]
  exact ((LeftQuasigroup.leftMulPerm θ).bijective.prodMap
    (LeftQuasigroup.leftMulPerm θ).bijective).comp Prod.swap_bijective

/-- Subsingleton-range form: if `Set.range HomLeftQuasigroup.hom` is subsingleton, then
`HomLeftQuasigroup.twist Q` is $\Delta$-bijective. -/
theorem HomLeftQuasigroup.isDeltaBijective_twist_of_subsingleton_range (Q : Type*)
    [HomLeftQuasigroup Q] (hrange : (Set.range (hom : Q → Q)).Subsingleton) :
    @IsDeltaBijective Q (twist Q).toLeftQuasigroup.toMul := by
  by_cases hne : Nonempty Q
  · obtain ⟨x₀⟩ := hne
    exact isDeltaBijective_twist_of_const (θ := hom x₀) fun x ↦ hrange ⟨x, rfl⟩ ⟨x₀, rfl⟩
  · have hE : IsEmpty Q := not_nonempty_iff.mp hne
    exact @IsDeltaBijective.mk Q (twist Q).toLeftQuasigroup.toMul
      ⟨fun p ↦ isEmptyElim p.1, fun p ↦ isEmptyElim p.1⟩

/-- Unbundled form: if `(op, α)` is a left Hom-quasigroup with constant `α`, then `twistOp op α`
is $\Delta$-bijective. -/
theorem isDeltaBijectiveMul_twistOp_of_const {X : Type*} {op : X → X → X} {α : X → X}
    (h : IsHomLeftQuasigroupMul op α) {θ : X} (hα : ∀ x : X, α x = θ) :
    IsDeltaBijectiveMul (twistOp op α) := by
  let inst : HomLeftQuasigroup X := HomLeftQuasigroup.ofIsHomLeftQuasigroupMul h
  exact (@HomLeftQuasigroup.isDeltaBijective_twist_of_const X inst θ hα).bijective_magmaDiag

/-- Counterexample showing that in a left Hom-quasigroup with constant endomorphism
$\alpha(X) = \{\theta\}$, $\theta$ need not be a right zero (refuting the intermediate proof
assertion on line 1024 of `20221201.tex` while Lemma 5.6 itself holds unconditionally). -/
theorem zmod2_const_homLeftQuasigroup_not_rightZero :
    IsHomLeftQuasigroupMul (fun x y : ZMod 2 ↦ x + y) (fun _ : ZMod 2 ↦ (0 : ZMod 2)) ∧
      ¬ ∀ x : ZMod 2, x + 0 = 0 := by
  refine ⟨⟨fun x ↦ (Equiv.addLeft x).bijective, fun _ _ ↦ rfl⟩, fun h ↦ ?_⟩
  have h1 := h (1 : ZMod 2); revert h1; decide

/-- `(Fin 4, ex4orderOp, ex4orderHom)` is an im-cycle set. -/
theorem isImCycleSetMul_ex4order : IsImCycleSetMul ex4orderOp ex4orderHom := by
  rw [isImCycleSetMul_iff]; exact ⟨isHomCycleSetMul_ex4order.1, by decide, by decide⟩

/-- For any left Hom-quasigroup `P`, its twist `HomLeftQuasigroup.twist P` is never isomorphic to
`(Fin 4, ex4orderOp, ex4orderHom)`. -/
theorem not_exists_equiv_twist_ex4order (P : Type*) [HomLeftQuasigroup P] :
    IsEmpty (@HomLeftQuasigroupEquiv P (Fin 4) (HomLeftQuasigroup.twist P)
      (HomCycleSet.ofIsHomCycleSetMul isHomCycleSetMul_ex4order).toHomLeftQuasigroup) := by
  refine ⟨fun e ↦ ?_⟩
  let inst4 : HomLeftQuasigroup (Fin 4) :=
    (HomCycleSet.ofIsHomCycleSetMul isHomCycleSetMul_ex4order).toHomLeftQuasigroup
  have hconst : ∀ x : P, HomLeftQuasigroup.hom x =
      (@HomLeftQuasigroupEquiv.symm P (Fin 4) (HomLeftQuasigroup.twist P) inst4 e) 0 := fun x ↦
    (@EquivLike.injective _ P (Fin 4)
      (@HomLeftQuasigroupEquiv.instEquivLike P (Fin 4) (HomLeftQuasigroup.twist P) inst4) e) <|
      (@HomLeftQuasigroupEquiv.map_hom P (Fin 4) (HomLeftQuasigroup.twist P) inst4 e x).trans
        ((rfl : @HomLeftQuasigroup.hom (Fin 4) inst4 (e x) = 0).trans
          (@HomLeftQuasigroupEquiv.apply_symm_apply P (Fin 4)
            (HomLeftQuasigroup.twist P) inst4 e 0).symm)
  have hD : @IsDeltaBijective P (HomLeftQuasigroup.twist P).toLeftQuasigroup.toMul :=
    HomLeftQuasigroup.isDeltaBijective_twist_of_const hconst
  exact not_isDeltaBijectiveMul_ex4order
    ((@HomLeftQuasigroupEquiv.isDeltaBijective_iff P (Fin 4)
      (HomLeftQuasigroup.twist P) inst4 e).mp hD).bijective_magmaDiag

/-- `(Fin 4, ex4orderOp, ex4orderHom)` is not isomorphic to the twist of any `HomCycleSet`. -/
theorem not_exists_homCycleSet_equiv_twist_ex4order :
    ¬ ∃ (P : Type u) (inst : HomCycleSet P),
      Nonempty (@HomLeftQuasigroupEquiv P (Fin 4)
        (@HomLeftQuasigroup.twist P inst.toHomLeftQuasigroup)
        (HomCycleSet.ofIsHomCycleSetMul isHomCycleSetMul_ex4order).toHomLeftQuasigroup) := by
  rintro ⟨P, inst, ⟨e⟩⟩; exact (@not_exists_equiv_twist_ex4order P inst.toHomLeftQuasigroup).false e

/-- `(Fin 4, ex4orderOp, ex4orderHom)` is not isomorphic to the twist of any im-cycle set. -/
theorem not_exists_imCycleSet_equiv_twist_ex4order :
    ¬ ∃ (P : Type u) (inst : HomLeftQuasigroup P),
      @IsImCycleSet P inst.toLeftQuasigroup (@HomLeftQuasigroup.hom P inst) ∧
        Nonempty (@HomLeftQuasigroupEquiv P (Fin 4) (@HomLeftQuasigroup.twist P inst)
          (HomCycleSet.ofIsHomCycleSetMul isHomCycleSetMul_ex4order).toHomLeftQuasigroup) := by
  rintro ⟨P, inst, _, ⟨e⟩⟩; exact (@not_exists_equiv_twist_ex4order P inst).false e

/-- Twisting `ex58Op R` by `ex58Alpha R` yields `ex58TwistedOp R`. -/
@[simp, grind =] theorem twistOp_ex58Op (R : Type*) [CommRing R] :
    twistOp (ex58Op R) (ex58Alpha R) = ex58TwistedOp R := rfl

/-- Twisting `ex58TwistedOp R` by `ex58Alpha R` recovers `ex58Op R`. -/
@[simp, grind =] theorem twistOp_ex58TwistedOp (R : Type*) [CommRing R] :
    twistOp (ex58TwistedOp R) (ex58Alpha R) = ex58Op R :=
  funext fun x ↦ funext fun y ↦ ex58TwistedOp_alpha_left R x y

/-- Over any commutative ring $R$, `(ex58Op R, ex58Alpha R)` is an im-cycle set. -/
theorem isImCycleSetMul_ex58Op (R : Type*) [CommRing R] :
    IsImCycleSetMul (ex58Op R) (ex58Alpha R) :=
  (isImCycleSetMul_iff_isHomCycleSetMul_twistOp (isHomLeftQuasigroupMul_ex58Op R)).mpr
    (isHomCycleSetMul_ex58TwistedOp R)

/-- Over any commutative ring $R$ with $2 \neq 0$, `(ex58TwistedOp R, ex58Alpha R)` is not an
im-cycle set. -/
theorem not_isImCycleSetMul_ex58TwistedOp {R : Type*} [CommRing R] (hchar : (2 : R) ≠ 0) :
    ¬ IsImCycleSetMul (ex58TwistedOp R) (ex58Alpha R) := fun him ↦ by
  have htw := isHomCycleSetMul_twistOp_of_isImCycleSetMul him
  rw [twistOp_ex58TwistedOp] at htw; exact not_isHomCycleSetMul_ex58Op hchar htw

/-- There exists a nontrivial Hom-cycle set whose twist is not a Hom-cycle set. -/
theorem exists_homCycleSet_twist_not_isHomCycleSet :
    ∃ (X : Type) (inst : HomCycleSet X),
      Nontrivial X ∧
        ¬ @IsHomCycleSet X (@HomLeftQuasigroup.twist X inst.toHomLeftQuasigroup).toLeftQuasigroup
            (@HomLeftQuasigroup.hom X inst.toHomLeftQuasigroup) := by
  let inst : HomCycleSet (Fin 3 → ℚ) :=
    HomCycleSet.ofIsHomCycleSetMul (isHomCycleSetMul_ex58TwistedOp ℚ)
  refine ⟨Fin 3 → ℚ, inst, inferInstance, fun hcs ↦ ?_⟩
  have htw : IsHomCycleSetMul (twistOp (ex58TwistedOp ℚ) (ex58Alpha ℚ)) (ex58Alpha ℚ) :=
    ⟨isHomLeftQuasigroupMul_twistOp (isHomCycleSetMul_ex58TwistedOp ℚ).1, hcs.2⟩
  rw [twistOp_ex58TwistedOp] at htw; exact not_isHomCycleSetMul_ex58Op (by norm_num) htw

/-- The twist of `(Fin 4, ex4orderOp, ex4orderHom)` is $\Delta$-bijective. -/
theorem isDeltaBijectiveMul_twistOp_ex4order :
    IsDeltaBijectiveMul (twistOp ex4orderOp ex4orderHom) :=
  isDeltaBijectiveMul_twistOp_of_const isHomCycleSetMul_ex4order.1 fun _ ↦ rfl

/-- The twisted squaring map $x \mapsto \alpha(x) \cdot x$ of `(Fin 4, ex4orderOp, ex4orderHom)` is
bijective. -/
theorem bijective_ex4orderOp_hom_self :
    Function.Bijective (fun x : Fin 4 ↦ ex4orderOp (ex4orderHom x) x) := Function.bijective_id

/-- Counterexample on `Fin 4`: a degenerate Hom-cycle set whose twist is $\Delta$-bijective and
whose twisted squaring map $x \mapsto \alpha(x) \cdot x$ is bijective. -/
theorem ex4order_converse_counterexample :
    IsHomCycleSetMul ex4orderOp ex4orderHom ∧
      IsDeltaBijectiveMul (twistOp ex4orderOp ex4orderHom) ∧
      Function.Bijective (fun x : Fin 4 ↦ ex4orderOp (ex4orderHom x) x) ∧
      ¬ IsDeltaBijectiveMul ex4orderOp :=
  ⟨isHomCycleSetMul_ex4order, isDeltaBijectiveMul_twistOp_ex4order,
    bijective_ex4orderOp_hom_self, not_isDeltaBijectiveMul_ex4order⟩

end NondegenerateTwists

/-! ### Section 4: Nontrivial Positive, Negative, and Separation Witnesses -/

section Witnesses

/-- Positive witness for `IsImCycleSetMul` on a nontrivial carrier with $\alpha \neq
\mathrm{id}$. -/
theorem exists_nontrivial_isImCycleSetMul :
    ∃ (X : Type) (op : X → X → X) (α : X → X),
      Nontrivial X ∧ α ≠ id ∧ IsImCycleSetMul op α :=
  ⟨Fin 4, ex4orderOp, ex4orderHom, inferInstance,
    fun h ↦ Fin.ne_of_val_ne (by decide) (congr_fun h (1 : Fin 4)), isImCycleSetMul_ex4order⟩

/-- Negative witness for `IsImCycleSetMul`: addition on `ZMod 3` with $\alpha = \mathrm{id}$ is a
nontrivial left Hom-quasigroup failing `IsImCycleSetMul`. -/
theorem exists_nontrivial_not_isImCycleSetMul :
    ∃ (X : Type) (op : X → X → X) (α : X → X),
      Nontrivial X ∧ IsHomLeftQuasigroupMul op α ∧ ¬ IsImCycleSetMul op α := by
  refine ⟨ZMod 3, (· + ·), id, inferInstance,
    ⟨fun x ↦ (Equiv.addLeft x).bijective, fun _ _ ↦ rfl⟩, fun him ↦ ?_⟩
  have h := him.2.2 0 1 0; revert h; decide

/-- Nontrivial separation witness: an im-cycle set that is not a Hom-cycle set. -/
theorem exists_nontrivial_isImCycleSetMul_and_not_isHomCycleSetMul :
    ∃ (X : Type) (op : X → X → X) (α : X → X),
      Nontrivial X ∧ IsImCycleSetMul op α ∧ ¬ IsHomCycleSetMul op α :=
  ⟨Fin 3 → ℚ, ex58Op ℚ, ex58Alpha ℚ, inferInstance, isImCycleSetMul_ex58Op ℚ,
    not_isHomCycleSetMul_ex58Op (by norm_num : (2 : ℚ) ≠ 0)⟩

/-- Nontrivial separation witness: a Hom-cycle set that is not an im-cycle set. -/
theorem exists_nontrivial_isHomCycleSetMul_and_not_isImCycleSetMul :
    ∃ (X : Type) (op : X → X → X) (α : X → X),
      Nontrivial X ∧ IsHomCycleSetMul op α ∧ ¬ IsImCycleSetMul op α :=
  ⟨Fin 3 → ℚ, ex58TwistedOp ℚ, ex58Alpha ℚ, inferInstance, isHomCycleSetMul_ex58TwistedOp ℚ,
    not_isImCycleSetMul_ex58TwistedOp (by norm_num : (2 : ℚ) ≠ 0)⟩

/-- Nontrivial separation witness: a Rump cycle set with a left Hom-quasigroup endomorphism that
fails `IsImCycleSetMul`. -/
theorem exists_nontrivial_isCycleSetMul_and_not_isImCycleSetMul :
    ∃ (X : Type) (op : X → X → X) (α : X → X),
      Nontrivial X ∧ YangBaxter.IsCycleSetMul op ∧ IsHomLeftQuasigroupMul op α ∧
        ¬ IsImCycleSetMul op α := by
  let α : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) := (2 : ℚ) • LinearMap.id
  have hlq : IsHomLeftQuasigroupMul (ex58Op ℚ) α := by
    rw [ex58Op_def, isHomLeftQuasigroupMul_affineOp_linear_iff]
    exact ⟨bijective_ex58Psi ℚ,
      LinearMap.ext fun x ↦ by simp only [LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_smul, α],
      LinearMap.ext fun x ↦ by simp only [LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_smul, α]⟩
  refine ⟨Fin 3 → ℚ, ex58Op ℚ, α, inferInstance, isCycleSetMul_ex58Op ℚ, hlq, fun him ↦ ?_⟩
  have h := congr_fun (him.2.1 (Pi.single (2 : Fin 3) (1 : ℚ)) 0) (1 : Fin 3)
  simp only [ex58Op_apply, map_zero, add_zero, LinearMap.smul_apply, LinearMap.id_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, ex58Phi_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Fin.isValue, ex58MatrixA_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), α] at h
  norm_num at h

/-- Nontrivial separation witness: a structure that is both an im-cycle set and a Hom-cycle set,
yet not a Rump cycle set. -/
theorem exists_nontrivial_isImCycleSetMul_and_isHomCycleSetMul_and_not_isCycleSetMul :
    ∃ (X : Type) (op : X → X → X) (α : X → X),
      Nontrivial X ∧ IsImCycleSetMul op α ∧ IsHomCycleSetMul op α ∧
        ¬ YangBaxter.IsCycleSetMul op := by
  refine ⟨Fin 4, ex4orderOp, ex4orderHom, inferInstance, isImCycleSetMul_ex4order,
    isHomCycleSetMul_ex4order, fun hcs ↦ ?_⟩
  have h := hcs.2 2 3 2; revert h; decide

end Witnesses

end Papers.arxiv_2212_00274
