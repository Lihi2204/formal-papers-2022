module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Harrathi, S. Mabrouk, O. Ncib, S.
   Silvestrov, "Malcev Yang-Baxter equation, weighted $\mathcal{O}$-operators on Malcev algebras
   and post-Malcev algebras", arXiv:2206.03629v1, https://arxiv.org/abs/2206.03629. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.RotaBaxter.Tridendriform
public import Papers.arxiv_2206_03629.PostAlternative
public import Papers.arxiv_2206_03629.PostMalcev

/-!
# From Post-Alternative to Post-Malcev Algebras and Commutative Diagrams

Formalization under standard Lean axioms of the bridge from post-alternative algebras and
Loday–Ronco tridendriform algebras to post-Malcev algebras, Theorem 4.3, Corollary 4.4, and the
commutative Diagrams (1.7), (1.8), (4.19), and the
pre-alternative diagram from Harrathi, Mabrouk, Ncib, and Silvestrov (`arXiv:2206.03629v1`):

- **Post-alternative to post-Malcev functor and diagrams**: `PostAltToPostMalcev`,
  `PostAltToPostMalcev.postMalcevRingOfInvertibleTwo`,
  `PostAltToPostMalcev.postMalcevAlgebraOfInvertibleTwo`,
  `PostAltToPostMalcev.instPostMalcevRing`, `PostAltToPostMalcev.instPostMalcevAlgebra`,
  `PostAltToPostMalcev.subAdj_eq`, `PostAltToPostMalcev.subAdjacentEquivAltMalcevAssoc`, and
  `PreAltToPreMalcev.subAdjacentEquivAltMalcevTotal`.
- **Weighted $\mathcal{O}$-operators and Rota–Baxter operators (Theorem 4.3 & Corollary 4.4)**:
  `altMalcevMap`, `IsWeightedAltOOp.isWeightedMalcevOOp`, `weightedAltOOp_postMalcev_lie_eq`,
  `weightedAltOOp_postMalcev_tri_eq`, `weightedAltOOpPostMalcevEquiv`,
  `IsAltRotaBaxterOp.isMalcevRotaBaxterOp`, `altRotaBaxterPostMalcevEquiv`, and the non-Lie
  split-octonion witness `exists_nontrivial_postAltToPostMalcev_octonion`.
- **Direct bridge corollaries and Definition 3.2 counterexample**:
  `WeightedOOpPostMalcev.toTargetHom`, `AdmissiblePostMalcev.isMalcevAdmissible`,
  `SatisfiesLiteralAltBimoduleFour`, and `not_literalAltBimoduleFour_octonion`.
- **Tridendriform, post-Lie, and 3D cube compatibility**: `TridendriformAssoc`,
  `TridendriformToPostLie`, `TridendriformToPostLie.subAdjacentLieEquivAssoc`,
  `PostLieToPostMalcev.subAdjacentEquivSubAdjacentLie`, `TridendriformToPostAlt`,
  `TridendriformToPostAlt.postMalcevEquivPostLie`, `TridendriformToPostAlt.assocRingEquiv`, and
  `TridendriformToPostAlt.assocEquiv`.

## Source correspondence

- `main.tex`:
  - Section 1, Diagrams (1.7) (lines 389–410) and (1.8)
    (lines 412–458) — `TridendriformAssoc`, `TridendriformToPostLie`, `TridendriformToPostAlt`,
    `TridendriformToPostLie.subAdjacentLieEquivAssoc`,
    `TridendriformToPostAlt.postMalcevEquivPostLie`, `TridendriformToPostAlt.assocEquiv`
  - Section 3.1, Definition 3.2 (line 832) — `SatisfiesLiteralAltBimoduleFour`,
    `not_literalAltBimoduleFour_octonion`
  - Section 4.2, Corollary 4.2 (Eq. (4.13)) and Theorem 4.2
    (Eq. (4.16)) — `AdmissiblePostMalcev.isMalcevAdmissible`,
    `WeightedOOpPostMalcev.toTargetHom`
  - Section 4.2, Theorem 4.3 (Eq. (4.17), lines 1610–1634), Corollary 4.4
    (Eq. (4.18), lines 1636–1642), Diagram (4.19)
    (lines 1644–1663), and the pre-alternative diagram (lines 1666–1681) —
    `PostAltToPostMalcev`, `IsWeightedAltOOp.isWeightedMalcevOOp`,
    `weightedAltOOpPostMalcevEquiv`, `IsAltRotaBaxterOp.isMalcevRotaBaxterOp`,
    `altRotaBaxterPostMalcevEquiv`, `PostAltToPostMalcev.subAdjacentEquivAltMalcevAssoc`,
    `PreAltToPreMalcev.subAdjacentEquivAltMalcevTotal`
-/

public section

namespace Papers.arxiv_2206_03629

universe u v

/-! ### 1. General `PostAltToPostMalcev` functor and commutative diagrams -/

/-- Type wrapper equipping a post-alternative algebra `(A, ≺, ≻, ·)` with its commutator bracket
`⁅x, y⁆ = x · y - y · x` and post-Malcev product `x ▷ y = x ≻ y - y ≺ x`. -/
@[expose] def PostAltToPostMalcev (A : Type v) : Type v := A

namespace PostAltToPostMalcev

attribute [local simp] PostAltRing.add_prec PostAltRing.prec_add PostAltRing.add_succ
  PostAltRing.succ_add PostAltRing.add_dot PostAltRing.dot_add
  PostAltAlgebra.smul_prec PostAltAlgebra.prec_smul PostAltAlgebra.smul_succ
  PostAltAlgebra.succ_smul PostAltAlgebra.smul_dot PostAltAlgebra.dot_smul

/-- Wraps `x : A` into `PostAltToPostMalcev A`. -/
@[expose] def of {A : Type v} (x : A) : PostAltToPostMalcev A := x
/-- Extracts the underlying element of `A` from `PostAltToPostMalcev A`. -/
@[expose] def toPostAlt {A : Type v} (x : PostAltToPostMalcev A) : A := x

@[simp] theorem toPostAlt_of {A : Type v} (x : A) : toPostAlt (of x) = x := rfl
@[simp] theorem of_toPostAlt {A : Type v} (x : PostAltToPostMalcev A) : of (toPostAlt x) = x := rfl

instance instNonempty {A : Type v} [Nonempty A] : Nonempty (PostAltToPostMalcev A) := ‹_›
instance instNontrivial {A : Type v} [Nontrivial A] : Nontrivial (PostAltToPostMalcev A) := ‹_›
instance instInhabited {A : Type v} [Inhabited A] : Inhabited (PostAltToPostMalcev A) := ‹_›
instance instAddCommGroup {A : Type v} [AddCommGroup A] : AddCommGroup (PostAltToPostMalcev A) :=
  inferInstanceAs (AddCommGroup A)
instance instModule {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (PostAltToPostMalcev A) := inferInstanceAs (Module R A)
instance instIsAddTorsionFree {A : Type v} [AddCommGroup A] [IsAddTorsionFree A] :
    IsAddTorsionFree (PostAltToPostMalcev A) := inferInstanceAs (IsAddTorsionFree A)

section GroupSimp
variable {A : Type v} [AddCommGroup A]
@[simp] theorem of_zero : of (0 : A) = 0 := rfl
@[simp] theorem toPostAlt_zero : toPostAlt (0 : PostAltToPostMalcev A) = 0 := rfl
@[simp] theorem of_add (x y : A) : of (x + y) = of x + of y := rfl
@[simp] theorem toPostAlt_add (x y : PostAltToPostMalcev A) :
    toPostAlt (x + y) = toPostAlt x + toPostAlt y := rfl
@[simp] theorem of_neg (x : A) : of (-x) = -of x := rfl
@[simp] theorem toPostAlt_neg (x : PostAltToPostMalcev A) : toPostAlt (-x) = -toPostAlt x := rfl
@[simp] theorem of_sub (x y : A) : of (x - y) = of x - of y := rfl
@[simp] theorem toPostAlt_sub (x y : PostAltToPostMalcev A) :
    toPostAlt (x - y) = toPostAlt x - toPostAlt y := rfl
end GroupSimp

@[simp] theorem of_smul {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A]
    (r : R) (x : A) : of (r • x) = r • of x := rfl
@[simp] theorem toPostAlt_smul {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A]
    (r : R) (x : PostAltToPostMalcev A) : toPostAlt (r • x) = r • toPostAlt x := rfl

/-- Commutator bracket `⁅x, y⁆ = of (dot x y - dot y x)` on `PostAltToPostMalcev A`. -/
instance instBracket {A : Type v} [PostAltRing A] :
    Bracket (PostAltToPostMalcev A) (PostAltToPostMalcev A) :=
  ⟨fun x y ↦ of (PostAltRing.dot x.toPostAlt y.toPostAlt -
    PostAltRing.dot y.toPostAlt x.toPostAlt)⟩

@[simp, grind =] theorem lie_def {A : Type v} [PostAltRing A] (x y : PostAltToPostMalcev A) :
    ⁅x, y⁆ = of (PostAltRing.dot x.toPostAlt y.toPostAlt -
      PostAltRing.dot y.toPostAlt x.toPostAlt) := rfl

private lemma subAdj_formula {A : Type v} [PostAltRing A] (x y : A) :
    (PostAltRing.succ x y - PostAltRing.prec y x) -
      (PostAltRing.succ y x - PostAltRing.prec x y) +
      (PostAltRing.dot x y - PostAltRing.dot y x) =
    PostAltRing.assocMul x y - PostAltRing.assocMul y x := by
  rw [PostAltRing.assocMul_def, PostAltRing.assocMul_def]; abel

private def PostAltAxioms (A : Type v) [PostAltRing A] : Prop :=
  let br (x y : A) := PostAltRing.dot x y - PostAltRing.dot y x
  let tr (x y : A) := PostAltRing.succ x y - PostAltRing.prec y x
  let s (x y : A) := tr x y - tr y x + br x y
  (∀ x y z : A,
    let J (a b c : A) := br (br a b) c + br (br b c) a + br (br c a) b
    J x y (br x z) = br (J x y z) x) ∧
  (∀ x y z t : A, tr (s x z) (br y t) =
    tr x (br (tr z y) t) - br (tr z (tr x y)) t - br (tr x (tr z t)) y +
      tr z (br (tr x t) y)) ∧
  (∀ x y z t : A, br (tr x z) (tr y t) =
    br (tr (s x y) z) t - tr x (br (tr y z) t) + tr y (tr x (br z t)) +
      br (tr y (tr x t)) z) ∧
  (∀ x y z t : A, br (tr x z) (br y t) =
    br (br (tr x y) z) t - tr x (br (br y z) t) - br (tr x (br z t)) y -
      br (br (tr x t) y) z) ∧
  (∀ x y z t : A, tr (s y z) (tr x t) =
    -tr (s (s x y) z) t - tr y (tr (s x z) t) + tr x (tr y (tr z t)) -
      tr z (tr x (tr y t)))

private lemma postAltToPostMalcev_axioms {R : Type u} {A : Type v} [CommRing R] [PostAltRing A]
    [PostAltAlgebra R A] (hDot : IsAlternative (PostAltDot A))
    (hAssoc : IsAlternative (PostAltAssoc A))
    (hMA : IsMalcevModuleAlgebra R (A := AltMalcev (PostAltAssoc A))
      (V := AltMalcev (PostAltDot A))
      (altSubRep (PostAltRing.leftSuccEnd R A) (PostAltRing.rightPrecEnd R A))) :
    PostAltAxioms A := by
  let _ := hDot; let _ := hAssoc
  let toD (u : A) : AltMalcev (PostAltDot A) := AltMalcev.of (PostAltDot.of u)
  let toA (u : A) : AltMalcev (PostAltAssoc A) := AltMalcev.of (PostAltAssoc.of u)
  let unD (u : AltMalcev (PostAltDot A)) : A := u.toRing.toPostAlt
  let br (x y : A) := PostAltRing.dot x y - PostAltRing.dot y x
  let tr (x y : A) := PostAltRing.succ x y - PostAltRing.prec y x
  let s (x y : A) := tr x y - tr y x + br x y
  have hbr (u v : A) : ⁅toD u, toD v⁆ = toD (br u v) := rfl
  have htr (u v : A) :
      altSubRep (PostAltRing.leftSuccEnd R A) (PostAltRing.rightPrecEnd R A) (toA u) (toD v) =
        toD (tr u v) := rfl
  have hs (u v : A) : ⁅toA u, toA v⁆ = toA (s u v) := congrArg toA (subAdj_formula u v).symm
  have hDadd (u v : A) : toD u + toD v = toD (u + v) := rfl
  have hDsub (u v : A) : toD u - toD v = toD (u - v) := rfl
  have hDneg (u : A) : -toD u = toD (-u) := rfl
  have hunD (u : A) : unD (toD u) = u := rfl
  refine ⟨fun x y z ↦ ?_, fun x y z t ↦ ?_, fun x y z t ↦ ?_, fun x y z t ↦ ?_, fun x y z t ↦ ?_⟩
  · simpa only [malcevJacobian_apply, hbr, hDadd, hunD] using
      congrArg unD (MalcevRing.malcev_jacobi_eq (toD x) (toD y) (toD z))
  · simpa only [hbr, htr, hs, hDadd, hDsub, hunD] using
      congrArg unD (hMA.lie_act_lie (toA x) (toA z) (toD y) (toD t))
  · simpa only [hbr, htr, hs, hDadd, hDsub, hunD] using
      congrArg unD (hMA.act_lie_act (toA x) (toA y) (toD z) (toD t))
  · simpa only [hbr, htr, hDsub, hunD] using
      congrArg unD (hMA.act_lie_inner (toA x) (toD z) (toD y) (toD t))
  · have h := hMA.isMalcevRep.apply_eq (toA x) (toA y) (toA z) (toD t)
    rw [MalcevRing.lie_skew (toA z) (toA x), map_neg, LinearMap.neg_apply, map_neg] at h
    have h' := congrArg unD h
    simp only [htr, hs, hDadd, hDsub, hDneg, hunD] at h'
    exact eq_of_sub_eq_zero (Eq.trans (by abel) (sub_eq_zero.mpr h'))

private lemma postAltToPostMalcev_axioms_of_invertibleTwo (R : Type u) {A : Type v} [CommRing R]
    [Invertible (2 : R)] [PostAltRing A] [PostAltAlgebra R A] : PostAltAxioms A :=
  let _ : IsAlternative (PostAltDot A) := PostAltDot.isAlternativeOfInvertibleTwo R
  let _ : IsAlternative (PostAltAssoc A) := PostAltAssoc.isAlternativeOfInvertibleTwo R
  postAltToPostMalcev_axioms (R := R) (A := A) inferInstance inferInstance
    (PostAltRing.isAltBimoduleAlgebra R A).isMalcevModuleAlgebra_sub

private lemma postAltToPostMalcev_axioms_of_isAddTorsionFree {A : Type v} [PostAltRing A]
    [IsAddTorsionFree A] : PostAltAxioms A :=
  let _ : PostAltAlgebra ℤ A :=
    { smul_prec := fun n x y ↦ (AddMonoidHom.mk' (fun a ↦ PostAltRing.prec a y)
        (fun a b ↦ PostAltRing.add_prec a b y)).map_zsmul n x
      prec_smul := fun n x y ↦
        (AddMonoidHom.mk' (PostAltRing.prec x) (PostAltRing.prec_add x)).map_zsmul n y
      smul_succ := fun n x y ↦ (AddMonoidHom.mk' (fun a ↦ PostAltRing.succ a y)
        (fun a b ↦ PostAltRing.add_succ a b y)).map_zsmul n x
      succ_smul := fun n x y ↦
        (AddMonoidHom.mk' (PostAltRing.succ x) (PostAltRing.succ_add x)).map_zsmul n y
      smul_dot := fun n x y ↦ (AddMonoidHom.mk' (fun a ↦ PostAltRing.dot a y)
        (fun a b ↦ PostAltRing.add_dot a b y)).map_zsmul n x
      dot_smul := fun n x y ↦
        (AddMonoidHom.mk' (PostAltRing.dot x) (PostAltRing.dot_add x)).map_zsmul n y }
  postAltToPostMalcev_axioms (R := ℤ) (A := A) inferInstance inferInstance
    (PostAltRing.isAltBimoduleAlgebra ℤ A).isMalcevModuleAlgebra_sub_of_isAddTorsionFree

/-- When `2` is invertible in `R`, every post-alternative `R`-algebra `A` carries a
`PostMalcevRing` structure on `PostAltToPostMalcev A`. -/
@[expose, instance_reducible]
def postMalcevRingOfInvertibleTwo (R : Type u) {A : Type v} [CommRing R]
    [Invertible (2 : R)] [PostAltRing A] [PostAltAlgebra R A] :
    PostMalcevRing (PostAltToPostMalcev A) where
  toAddCommGroup := instAddCommGroup
  toBracket := instBracket
  add_lie x y z := by
    rw [lie_def, lie_def, lie_def, ← of_add]; apply congrArg of; simp; abel
  lie_add x y z := by
    rw [lie_def, lie_def, lie_def, ← of_add]; apply congrArg of; simp; abel
  lie_self x := by rw [lie_def, sub_self, of_zero]
  malcev_jacobi x y z := by
    exact congrArg of <| (postAltToPostMalcev_axioms_of_invertibleTwo R (A := A)).1 _ _ _
  tri x y := of (PostAltRing.succ x.toPostAlt y.toPostAlt -
    PostAltRing.prec y.toPostAlt x.toPostAlt)
  add_tri x y z := by rw [← of_add]; apply congrArg of; simp; abel
  tri_add x y z := by rw [← of_add]; apply congrArg of; simp; abel
  postMalcev_one x y z t := by
    exact congrArg of <| (postAltToPostMalcev_axioms_of_invertibleTwo R (A := A)).2.1 _ _ _ _
  postMalcev_two x y z t := by
    exact congrArg of <| (postAltToPostMalcev_axioms_of_invertibleTwo R (A := A)).2.2.1 _ _ _ _
  postMalcev_three x y z t := by
    exact congrArg of <| (postAltToPostMalcev_axioms_of_invertibleTwo R (A := A)).2.2.2.1 _ _ _ _
  postMalcev_four x y z t := by
    exact congrArg of <| (postAltToPostMalcev_axioms_of_invertibleTwo R (A := A)).2.2.2.2 _ _ _ _

/-- When `2` is invertible in `R`, every post-alternative `R`-algebra `A` carries a
`PostMalcevAlgebra R` structure on `PostAltToPostMalcev A`. -/
@[expose, instance_reducible]
def postMalcevAlgebraOfInvertibleTwo (R : Type u) {A : Type v} [CommRing R]
    [Invertible (2 : R)] [PostAltRing A] [PostAltAlgebra R A] :
    @PostMalcevAlgebra R (PostAltToPostMalcev A) _ (postMalcevRingOfInvertibleTwo R) :=
  let _ := postMalcevRingOfInvertibleTwo R (A := A)
  { toModule := instModule
    smul_lie := fun r x y ↦ by
      rw [lie_def, lie_def, ← of_smul]; apply congrArg of; simp [smul_sub]
    lie_smul := fun r x y ↦ by
      rw [lie_def, lie_def, ← of_smul]; apply congrArg of; simp [smul_sub]
    smul_tri := fun r x y ↦ by
      change of _ = r • of _; rw [← of_smul]; apply congrArg of; simp [smul_sub]
    tri_smul := fun r x y ↦ by
      change of _ = r • of _; rw [← of_smul]; apply congrArg of; simp [smul_sub] }

theorem tri_def_of_invertibleTwo (R : Type u) {A : Type v} [CommRing R] [Invertible (2 : R)]
    [PostAltRing A] [PostAltAlgebra R A] (x y : PostAltToPostMalcev A) :
    @PostMalcevRing.tri _ (postMalcevRingOfInvertibleTwo R) x y =
      of (PostAltRing.succ x.toPostAlt y.toPostAlt -
        PostAltRing.prec y.toPostAlt x.toPostAlt) := rfl

theorem subAdj_eq_of_invertibleTwo (R : Type u) {A : Type v} [CommRing R] [Invertible (2 : R)]
    [PostAltRing A] [PostAltAlgebra R A] (x y : PostAltToPostMalcev A) :
    @PostMalcevRing.subAdj _ (postMalcevRingOfInvertibleTwo R) x y =
      of (PostAltRing.assocMul x.toPostAlt y.toPostAlt -
        PostAltRing.assocMul y.toPostAlt x.toPostAlt) := by
  let _ := postMalcevRingOfInvertibleTwo R (A := A)
  rw [PostMalcevRing.subAdj_def, tri_def_of_invertibleTwo R, tri_def_of_invertibleTwo R, lie_def,
    ← of_sub, ← of_add, subAdj_formula]

/-- Every additive-torsion-free post-alternative ring `A` induces a `PostMalcevRing` structure on
`PostAltToPostMalcev A`. -/
instance instPostMalcevRing {A : Type v} [PostAltRing A] [IsAddTorsionFree A] :
    PostMalcevRing (PostAltToPostMalcev A) where
  toAddCommGroup := instAddCommGroup
  toBracket := instBracket
  add_lie x y z := by
    rw [lie_def, lie_def, lie_def, ← of_add]; apply congrArg of; simp; abel
  lie_add x y z := by
    rw [lie_def, lie_def, lie_def, ← of_add]; apply congrArg of; simp; abel
  lie_self x := by rw [lie_def, sub_self, of_zero]
  malcev_jacobi x y z := by
    exact congrArg of <| (postAltToPostMalcev_axioms_of_isAddTorsionFree (A := A)).1 _ _ _
  tri x y := of (PostAltRing.succ x.toPostAlt y.toPostAlt -
    PostAltRing.prec y.toPostAlt x.toPostAlt)
  add_tri x y z := by rw [← of_add]; apply congrArg of; simp; abel
  tri_add x y z := by rw [← of_add]; apply congrArg of; simp; abel
  postMalcev_one x y z t := by
    exact congrArg of <| (postAltToPostMalcev_axioms_of_isAddTorsionFree (A := A)).2.1 _ _ _ _
  postMalcev_two x y z t := by
    exact congrArg of <| (postAltToPostMalcev_axioms_of_isAddTorsionFree (A := A)).2.2.1 _ _ _ _
  postMalcev_three x y z t := by
    exact congrArg of <| (postAltToPostMalcev_axioms_of_isAddTorsionFree (A := A)).2.2.2.1 _ _ _ _
  postMalcev_four x y z t := by
    exact congrArg of <| (postAltToPostMalcev_axioms_of_isAddTorsionFree (A := A)).2.2.2.2 _ _ _ _

@[simp, grind =] theorem tri_def {A : Type v} [PostAltRing A] [IsAddTorsionFree A]
    (x y : PostAltToPostMalcev A) :
    PostMalcevRing.tri x y =
      of (PostAltRing.succ x.toPostAlt y.toPostAlt -
        PostAltRing.prec y.toPostAlt x.toPostAlt) := rfl

/-- The sub-adjacent bracket of `PostAltToPostMalcev A` equals the commutator of `assocMul`. -/
theorem subAdj_eq {A : Type v} [PostAltRing A] [IsAddTorsionFree A]
    (x y : PostAltToPostMalcev A) :
    PostMalcevRing.subAdj x y =
      of (PostAltRing.assocMul x.toPostAlt y.toPostAlt -
        PostAltRing.assocMul y.toPostAlt x.toPostAlt) := by
  rw [PostMalcevRing.subAdj_def, tri_def, tri_def, lie_def, ← of_sub, ← of_add, subAdj_formula]

/-- Every additive-torsion-free post-alternative `R`-algebra `A` induces a `PostMalcevAlgebra R`
structure on `PostAltToPostMalcev A`. -/
instance instPostMalcevAlgebra {R : Type u} {A : Type v} [CommRing R] [PostAltRing A]
    [PostAltAlgebra R A] [IsAddTorsionFree A] :
    PostMalcevAlgebra R (PostAltToPostMalcev A) where
  toModule := instModule
  smul_lie r x y := by rw [lie_def, lie_def, ← of_smul]; apply congrArg of; simp [smul_sub]
  lie_smul r x y := by rw [lie_def, lie_def, ← of_smul]; apply congrArg of; simp [smul_sub]
  smul_tri r x y := by rw [tri_def, tri_def, ← of_smul]; apply congrArg of; simp [smul_sub]
  tri_smul r x y := by rw [tri_def, tri_def, ← of_smul]; apply congrArg of; simp [smul_sub]

/-- Commutativity of the post-alternative / post-Malcev square (additive-torsion-free case):
`SubAdjacentMalcev (PostAltToPostMalcev A)` is canonically isomorphic to
`AltMalcev (PostAltAssoc A)`. -/
@[expose] def subAdjacentEquivAltMalcevAssoc (R : Type u) (A : Type v) [CommRing R] [PostAltRing A]
    [PostAltAlgebra R A] [IsAddTorsionFree A] :
    MalcevEquiv R (SubAdjacentMalcev (PostAltToPostMalcev A)) (AltMalcev (PostAltAssoc A)) where
  toFun x := AltMalcev.of (PostAltAssoc.of x.toPost.toPostAlt)
  invFun y := SubAdjacentMalcev.of (of y.toRing.toPostAlt)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' x y := by
    simp only [SubAdjacentMalcev.lie_def, subAdj_eq, SubAdjacentMalcev.toPost_of, toPostAlt_of,
      AltMalcev.lie_def, AltMalcev.toRing_of, PostAltAssoc.mul_def, PostAltAssoc.toPostAlt_of]
    rfl

@[simp, grind =] theorem subAdjacentEquivAltMalcevAssoc_apply {R : Type u} {A : Type v}
    [CommRing R] [PostAltRing A] [PostAltAlgebra R A] [IsAddTorsionFree A]
    (x : SubAdjacentMalcev (PostAltToPostMalcev A)) :
    subAdjacentEquivAltMalcevAssoc R A x = AltMalcev.of (PostAltAssoc.of x.toPost.toPostAlt) :=
  rfl

/-- Commutativity of the post-alternative / post-Malcev square when `2` is invertible in `R`. -/
@[expose] def subAdjacentEquivAltMalcevAssocOfInvertibleTwo (R : Type u) (A : Type v) [CommRing R]
    [Invertible (2 : R)] [PostAltRing A] [PostAltAlgebra R A] :
    let _ := postMalcevRingOfInvertibleTwo R (A := A)
    let _ := postMalcevAlgebraOfInvertibleTwo R (A := A)
    let _ := PostAltAssoc.isAlternativeOfInvertibleTwo R (A := A)
    MalcevEquiv R (SubAdjacentMalcev (PostAltToPostMalcev A)) (AltMalcev (PostAltAssoc A)) :=
  let _ := postMalcevRingOfInvertibleTwo R (A := A)
  let _ := postMalcevAlgebraOfInvertibleTwo R (A := A)
  let _ := PostAltAssoc.isAlternativeOfInvertibleTwo R (A := A)
  { toFun := fun x ↦ AltMalcev.of (PostAltAssoc.of x.toPost.toPostAlt)
    invFun := fun y ↦ SubAdjacentMalcev.of (of y.toRing.toPostAlt)
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    map_lie' := fun x y ↦ by
      simp only [SubAdjacentMalcev.lie_def, subAdj_eq_of_invertibleTwo R,
        SubAdjacentMalcev.toPost_of, toPostAlt_of, AltMalcev.lie_def, AltMalcev.toRing_of,
        PostAltAssoc.mul_def, PostAltAssoc.toPostAlt_of]
      rfl }

end PostAltToPostMalcev

namespace PreAltToPreMalcev

/-- Commutativity of the pre-alternative / pre-Malcev square (additive-torsion-free case):
`SubAdjacentMalcev (PreMalcevAbelianPost (PreAltToPreMalcev A))` is canonically isomorphic to
`AltMalcev (PreAltTotal A)`. -/
@[expose] def subAdjacentEquivAltMalcevTotal (R : Type u) (A : Type v) [CommRing R] [PreAltRing A]
    [PreAltAlgebra R A] [IsAddTorsionFree A] :
    MalcevEquiv R (SubAdjacentMalcev (PreMalcevAbelianPost (PreAltToPreMalcev A)))
      (AltMalcev (PreAltTotal A)) where
  toFun x := AltMalcev.of (PreAltTotal.of x.toPost.toPreMalcev.toPreAlt)
  invFun y := SubAdjacentMalcev.of (PreMalcevAbelianPost.of (of y.toRing.toPreAlt))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' x y := by
    simp only [SubAdjacentMalcev.lie_def, PreMalcevAbelianPost.subAdj_eq_preComm, preComm_eq,
      SubAdjacentMalcev.toPost_of, PreMalcevAbelianPost.toPreMalcev_of, toPreAlt_of,
      AltMalcev.lie_def, AltMalcev.toRing_of, PreAltTotal.mul_def, PreAltTotal.toPreAlt_of]
    rfl

@[simp, grind =] theorem subAdjacentEquivAltMalcevTotal_apply {R : Type u} {A : Type v}
    [CommRing R] [PreAltRing A] [PreAltAlgebra R A] [IsAddTorsionFree A]
    (x : SubAdjacentMalcev (PreMalcevAbelianPost (PreAltToPreMalcev A))) :
    subAdjacentEquivAltMalcevTotal R A x =
      AltMalcev.of (PreAltTotal.of x.toPost.toPreMalcev.toPreAlt) := rfl

/-- Commutativity of the pre-alternative / pre-Malcev square when `2` is invertible in `R`. -/
@[expose] def subAdjacentEquivAltMalcevTotalOfInvertibleTwo (R : Type u) (A : Type v) [CommRing R]
    [Invertible (2 : R)] [PreAltRing A] [PreAltAlgebra R A] :
    let _ := PreAltTotal.isAlternativeOfInvertibleTwo R (A := A)
    MalcevEquiv R (SubAdjacentMalcev (PreMalcevAbelianPost (PreAltToPreMalcev A)))
      (AltMalcev (PreAltTotal A)) :=
  let _ := PreAltTotal.isAlternativeOfInvertibleTwo R (A := A)
  { toFun := fun x ↦ AltMalcev.of (PreAltTotal.of x.toPost.toPreMalcev.toPreAlt)
    invFun := fun y ↦ SubAdjacentMalcev.of (PreMalcevAbelianPost.of (of y.toRing.toPreAlt))
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    map_lie' := fun x y ↦ by
      simp only [SubAdjacentMalcev.lie_def, PreMalcevAbelianPost.subAdj_eq_preComm, preComm_eq,
        SubAdjacentMalcev.toPost_of, PreMalcevAbelianPost.toPreMalcev_of, toPreAlt_of,
        AltMalcev.lie_def, AltMalcev.toRing_of, PreAltTotal.mul_def, PreAltTotal.toPreAlt_of]
      rfl }

end PreAltToPreMalcev

/-! ### 2. Weighted $\mathcal{O}$-operators from alternative to Malcev algebras -/

private lemma altMalcev_of_smul_sub {R V : Type*} [CommRing R] [NonUnitalNonAssocRing V]
    [Module R V] (wt : R) (a b : V) :
    AltMalcev.of (wt • a - wt • b) = wt • AltMalcev.of (a - b) := by
  rw [← AltMalcev.of_smul, smul_sub]

section WeightedAltToMalcev

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
variable [NonUnitalNonAssocRing V] [Module R V]

/-- Transports an `R`-linear map `T : V →ₗ[R] A` to `AltMalcev V →ₗ[R] AltMalcev A`. -/
@[expose] def altMalcevMap (T : V →ₗ[R] A) : AltMalcev V →ₗ[R] AltMalcev A where
  toFun v := AltMalcev.of (T v.toRing)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem altMalcevMap_def (T : V →ₗ[R] A) :
    ⇑(altMalcevMap T) = fun v ↦ AltMalcev.of (T v.toRing) := rfl

@[simp, grind =] theorem altMalcevMap_apply (T : V →ₗ[R] A) (v : AltMalcev V) :
    altMalcevMap T v = AltMalcev.of (T v.toRing) := rfl

@[simp] theorem altMalcevMap_id :
    altMalcevMap (LinearMap.id : A →ₗ[R] A) = LinearMap.id := LinearMap.ext fun _ ↦ rfl

variable [IsScalarTower R A A] [SMulCommClass R A A] [IsAlternative A]
variable [IsScalarTower R V V] [SMulCommClass R V V] [IsAlternative V]
variable {l r : A →ₗ[R] Module.End R V} {wt : R} {T : V →ₗ[R] A}

/-- Every `wt`-weighted alternative $\mathcal{O}$-operator `T : V →ₗ[R] A` with respect to
`(V, l, r)` is a `wt`-weighted Malcev $\mathcal{O}$-operator `altMalcevMap T` on `AltMalcev A`
with respect to `(AltMalcev V, altSubRep l r)` (characteristic-free). -/
theorem IsWeightedAltOOp.isWeightedMalcevOOp (hT : IsWeightedAltOOp l r wt T) :
    IsWeightedMalcevOOp (altSubRep l r) wt (altMalcevMap T) :=
  isWeightedMalcevOOp_iff.mpr fun a b ↦ by
    simp only [AltMalcev.lie_def, altMalcevMap_apply, altSubRep_apply, AltMalcev.toRing_of,
      AltMalcev.toRing_sub, AltMalcev.toRing_add, AltMalcev.toRing_smul]
    apply congrArg AltMalcev.of
    rw [hT a.toRing b.toRing, hT b.toRing a.toRing, ← map_sub]
    congr 1; rw [smul_sub]; abel

/-- Pointwise bracket comparison `{a, b} = a ∘ b - b ∘ a` between the post-Malcev algebra induced
by `altMalcevMap T` and the post-alternative algebra induced by `T`. -/
theorem weightedAltOOp_postMalcev_lie_eq (hV : IsAltBimoduleAlgebra R l r)
    (hT : IsWeightedAltOOp l r wt T) (hρ : IsMalcevModuleAlgebra R (altSubRep l r)) (a b : V) :
    (⁅(WeightedOOpPostMalcev.of (AltMalcev.of a) :
        WeightedOOpPostMalcev wt (altMalcevMap T) hρ hT.isWeightedMalcevOOp),
      (WeightedOOpPostMalcev.of (AltMalcev.of b) :
        WeightedOOpPostMalcev wt (altMalcevMap T) hρ hT.isWeightedMalcevOOp)⁆).toMod.toRing =
      (@PostAltRing.dot _ (WeightedAltOOpCarrier.toPostAltRing hV hT)
          (WeightedAltOOpCarrier.of l r wt T a) (WeightedAltOOpCarrier.of l r wt T b)).toMod -
        (@PostAltRing.dot _ (WeightedAltOOpCarrier.toPostAltRing hV hT)
          (WeightedAltOOpCarrier.of l r wt T b) (WeightedAltOOpCarrier.of l r wt T a)).toMod := by
  have _ := hV.isAltBimodule
  change wt • (a * b - b * a) = wt • (a * b) - wt • (b * a)
  exact smul_sub wt (a * b) (b * a)

/-- Pointwise product comparison `a ▷ b = a ≻ b - b ≺ a` between the post-Malcev algebra induced
by `altMalcevMap T` and the post-alternative algebra induced by `T`. -/
theorem weightedAltOOp_postMalcev_tri_eq (hV : IsAltBimoduleAlgebra R l r)
    (hT : IsWeightedAltOOp l r wt T) (hρ : IsMalcevModuleAlgebra R (altSubRep l r)) (a b : V) :
    (PostMalcevRing.tri
      (WeightedOOpPostMalcev.of (AltMalcev.of a) :
        WeightedOOpPostMalcev wt (altMalcevMap T) hρ hT.isWeightedMalcevOOp)
      (WeightedOOpPostMalcev.of (AltMalcev.of b))).toMod.toRing =
      (@PostAltRing.succ _ (WeightedAltOOpCarrier.toPostAltRing hV hT)
          (WeightedAltOOpCarrier.of l r wt T a) (WeightedAltOOpCarrier.of l r wt T b)).toMod -
        (@PostAltRing.prec _ (WeightedAltOOpCarrier.toPostAltRing hV hT)
          (WeightedAltOOpCarrier.of l r wt T b) (WeightedAltOOpCarrier.of l r wt T a)).toMod :=
  rfl

/-- Bundled post-Malcev equivalence (when `2` is invertible in `R`) identifying
`PostAltToPostMalcev (WeightedAltOOpCarrier l r wt T)` with
`WeightedOOpPostMalcev wt (altMalcevMap T) hV.isMalcevModuleAlgebra_sub hT.isWeightedMalcevOOp`. -/
@[expose] def weightedAltOOpPostMalcevEquiv [Invertible (2 : R)]
    (hV : IsAltBimoduleAlgebra R l r) (hT : IsWeightedAltOOp l r wt T) :
    let _ := WeightedAltOOpCarrier.toPostAltRing hV hT
    let _ := WeightedAltOOpCarrier.toPostAltAlgebra hV hT
    let _ := PostAltToPostMalcev.postMalcevRingOfInvertibleTwo R
      (A := WeightedAltOOpCarrier l r wt T)
    let _ := PostAltToPostMalcev.postMalcevAlgebraOfInvertibleTwo R
      (A := WeightedAltOOpCarrier l r wt T)
    PostMalcevEquiv R (PostAltToPostMalcev (WeightedAltOOpCarrier l r wt T))
      (WeightedOOpPostMalcev wt (altMalcevMap T)
        hV.isMalcevModuleAlgebra_sub hT.isWeightedMalcevOOp) :=
  let _ := WeightedAltOOpCarrier.toPostAltRing hV hT
  let _ := WeightedAltOOpCarrier.toPostAltAlgebra hV hT
  let _ := PostAltToPostMalcev.postMalcevRingOfInvertibleTwo R (A := WeightedAltOOpCarrier l r wt T)
  let _ := PostAltToPostMalcev.postMalcevAlgebraOfInvertibleTwo R
    (A := WeightedAltOOpCarrier l r wt T)
  { toFun := fun x ↦ WeightedOOpPostMalcev.of (AltMalcev.of x.toPostAlt.toMod)
    invFun := fun y ↦ PostAltToPostMalcev.of (WeightedAltOOpCarrier.of l r wt T y.toMod.toRing)
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    map_lie' := fun x y ↦ by
      exact congrArg WeightedOOpPostMalcev.of (altMalcev_of_smul_sub wt _ _)
    map_tri' := fun _ _ ↦ rfl }

/-- Additive-torsion-free counterpart of `weightedAltOOpPostMalcevEquiv`. -/
@[expose]
def weightedAltOOpPostMalcevEquivOfIsAddTorsionFree [IsAddTorsionFree A] [IsAddTorsionFree V]
    (hV : IsAltBimoduleAlgebra R l r) (hT : IsWeightedAltOOp l r wt T) :
    let _ := WeightedAltOOpCarrier.toPostAltRing hV hT
    let _ := WeightedAltOOpCarrier.toPostAltAlgebra hV hT
    PostMalcevEquiv R (PostAltToPostMalcev (WeightedAltOOpCarrier l r wt T))
      (WeightedOOpPostMalcev wt (altMalcevMap T)
        hV.isMalcevModuleAlgebra_sub_of_isAddTorsionFree hT.isWeightedMalcevOOp) :=
  let _ := WeightedAltOOpCarrier.toPostAltRing hV hT
  let _ := WeightedAltOOpCarrier.toPostAltAlgebra hV hT
  { toFun := fun x ↦ WeightedOOpPostMalcev.of (AltMalcev.of x.toPostAlt.toMod)
    invFun := fun y ↦ PostAltToPostMalcev.of (WeightedAltOOpCarrier.of l r wt T y.toMod.toRing)
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    map_lie' := fun x y ↦ by
      exact congrArg WeightedOOpPostMalcev.of (altMalcev_of_smul_sub wt _ _)
    map_tri' := fun _ _ ↦ rfl }

end WeightedAltToMalcev

/-! ### 3. Alternative Rota–Baxter operators and split-octonion witness -/

section AltRotaBaxterToMalcev

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
variable [IsScalarTower R A A] [SMulCommClass R A A] [IsAlternative A]

/-- The regular alternative sub-representation `leftMulEnd - rightMulEnd` coincides with the
adjoint Malcev representation `adRep R (AltMalcev A)`. -/
theorem altSubRep_regular_eq_adRep :
    altSubRep (leftMulEnd R A) (rightMulEnd R A) = adRep R (AltMalcev A) :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

variable {wt : R} {P : A →ₗ[R] A}

/-- Every `wt`-weighted alternative Rota–Baxter operator `P` on `A` induces a `wt`-weighted Malcev
Rota–Baxter operator `altMalcevMap P` on `AltMalcev A` (characteristic-free). -/
theorem IsAltRotaBaxterOp.isMalcevRotaBaxterOp (hP : IsAltRotaBaxterOp wt P) :
    IsMalcevRotaBaxterOp wt (altMalcevMap P) := by
  rw [isMalcevRotaBaxterOp_iff_isWeightedMalcevOOp_adRep, ← altSubRep_regular_eq_adRep]
  exact ((isAltRotaBaxterOp_iff_isWeightedAltOOp wt P).mp hP).isWeightedMalcevOOp

/-- Pointwise bracket comparison `{x, y} = x ∘ y - y ∘ x` for a `wt`-weighted Rota–Baxter operator
`P` on an alternative algebra `A`. -/
theorem altRotaBaxter_postMalcev_lie_eq (hP : IsAltRotaBaxterOp wt P) (x y : A) :
    (⁅(WeightedOOpPostMalcev.of (AltMalcev.of x) :
        RotaBaxterPostMalcev wt (altMalcevMap P)
          (adRep_isMalcevModuleAlgebra_of_sagle AltMalcev.satisfiesSagle)
          hP.isMalcevRotaBaxterOp),
      (WeightedOOpPostMalcev.of (AltMalcev.of y) :
        RotaBaxterPostMalcev wt (altMalcevMap P)
          (adRep_isMalcevModuleAlgebra_of_sagle AltMalcev.satisfiesSagle)
          hP.isMalcevRotaBaxterOp)⁆).toMod.toRing =
      (@PostAltRing.dot _ (AltRotaBaxterPostAlt.toPostAltRing hP)
          (AltRotaBaxterPostAlt.of wt P x) (AltRotaBaxterPostAlt.of wt P y)).toMod -
        (@PostAltRing.dot _ (AltRotaBaxterPostAlt.toPostAltRing hP)
          (AltRotaBaxterPostAlt.of wt P y) (AltRotaBaxterPostAlt.of wt P x)).toMod := by
  change wt • (x * y - y * x) = wt • (x * y) - wt • (y * x)
  exact smul_sub wt (x * y) (y * x)

/-- Pointwise product comparison `x ▷ y = x ≻ y - y ≺ x` for a `wt`-weighted Rota–Baxter operator
`P` on an alternative algebra `A`. -/
theorem altRotaBaxter_postMalcev_tri_eq (hP : IsAltRotaBaxterOp wt P) (x y : A) :
    (PostMalcevRing.tri
      (WeightedOOpPostMalcev.of (AltMalcev.of x) :
        RotaBaxterPostMalcev wt (altMalcevMap P)
          (adRep_isMalcevModuleAlgebra_of_sagle AltMalcev.satisfiesSagle)
          hP.isMalcevRotaBaxterOp)
      (WeightedOOpPostMalcev.of (AltMalcev.of y))).toMod.toRing =
      (@PostAltRing.succ _ (AltRotaBaxterPostAlt.toPostAltRing hP)
          (AltRotaBaxterPostAlt.of wt P x) (AltRotaBaxterPostAlt.of wt P y)).toMod -
        (@PostAltRing.prec _ (AltRotaBaxterPostAlt.toPostAltRing hP)
          (AltRotaBaxterPostAlt.of wt P y) (AltRotaBaxterPostAlt.of wt P x)).toMod :=
  rfl

/-- Bundled post-Malcev equivalence (when `2` is invertible in `R`) identifying
`PostAltToPostMalcev (AltRotaBaxterPostAlt wt P)` with
`RotaBaxterPostMalcev wt (altMalcevMap P) _ hP.isMalcevRotaBaxterOp`. -/
@[expose] def altRotaBaxterPostMalcevEquiv [Invertible (2 : R)] (hP : IsAltRotaBaxterOp wt P) :
    let _ := AltRotaBaxterPostAlt.toPostAltRing hP
    let _ := AltRotaBaxterPostAlt.toPostAltAlgebra hP
    let _ := PostAltToPostMalcev.postMalcevRingOfInvertibleTwo R (A := AltRotaBaxterPostAlt wt P)
    let _ := PostAltToPostMalcev.postMalcevAlgebraOfInvertibleTwo R
      (A := AltRotaBaxterPostAlt wt P)
    PostMalcevEquiv R (PostAltToPostMalcev (AltRotaBaxterPostAlt wt P))
      (RotaBaxterPostMalcev wt (altMalcevMap P)
        (adRep_isMalcevModuleAlgebra_of_sagle AltMalcev.satisfiesSagle)
        hP.isMalcevRotaBaxterOp) :=
  let _ := AltRotaBaxterPostAlt.toPostAltRing hP
  let _ := AltRotaBaxterPostAlt.toPostAltAlgebra hP
  let _ := PostAltToPostMalcev.postMalcevRingOfInvertibleTwo R (A := AltRotaBaxterPostAlt wt P)
  let _ := PostAltToPostMalcev.postMalcevAlgebraOfInvertibleTwo R (A := AltRotaBaxterPostAlt wt P)
  { toFun := fun x ↦ WeightedOOpPostMalcev.of (AltMalcev.of x.toPostAlt.toMod)
    invFun := fun y ↦ PostAltToPostMalcev.of (AltRotaBaxterPostAlt.of wt P y.toMod.toRing)
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    map_lie' := fun x y ↦ by
      exact congrArg WeightedOOpPostMalcev.of (altMalcev_of_smul_sub wt _ _)
    map_tri' := fun _ _ ↦ rfl }

/-- Additive-torsion-free counterpart of `altRotaBaxterPostMalcevEquiv`. -/
@[expose] def altRotaBaxterPostMalcevEquivOfIsAddTorsionFree [IsAddTorsionFree A]
    (hP : IsAltRotaBaxterOp wt P) :
    let _ := AltRotaBaxterPostAlt.toPostAltRing hP
    let _ := AltRotaBaxterPostAlt.toPostAltAlgebra hP
    PostMalcevEquiv R (PostAltToPostMalcev (AltRotaBaxterPostAlt wt P))
      (RotaBaxterPostMalcev wt (altMalcevMap P)
        (adRep_isMalcevModuleAlgebra_of_sagle AltMalcev.satisfiesSagle)
        hP.isMalcevRotaBaxterOp) :=
  let _ := AltRotaBaxterPostAlt.toPostAltRing hP
  let _ := AltRotaBaxterPostAlt.toPostAltAlgebra hP
  { toFun := fun x ↦ WeightedOOpPostMalcev.of (AltMalcev.of x.toPostAlt.toMod)
    invFun := fun y ↦ PostAltToPostMalcev.of (AltRotaBaxterPostAlt.of wt P y.toMod.toRing)
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    map_lie' := fun x y ↦ by
      exact congrArg WeightedOOpPostMalcev.of (altMalcev_of_smul_sub wt _ _)
    map_tri' := fun _ _ ↦ rfl }

end AltRotaBaxterToMalcev

/-- Concrete non-Lie split-octonion witness: on `AltRotaBaxterPostAlt (-1) LinearMap.id` over
`TauCeti.Octonion ℚ`, `PostAltToPostMalcev` yields a nontrivial non-Lie post-Malcev `ℚ`-algebra
whose product `tri` is nonzero and whose initial and sub-adjacent Malcev brackets both have
nonvanishing `malcevJacobian`. -/
theorem exists_nontrivial_postAltToPostMalcev_octonion :
    let C := AltRotaBaxterPostAlt (-1 : ℚ)
      (LinearMap.id : TauCeti.Octonion ℚ →ₗ[ℚ] TauCeti.Octonion ℚ)
    let _ := octonionNegOneRBPostAltRing
    let _ := octonionNegOneRBPostAltAlgebra
    let _ := invTwoRat
    let _ := PostAltToPostMalcev.postMalcevRingOfInvertibleTwo ℚ (A := C)
    let _ := PostAltToPostMalcev.postMalcevAlgebraOfInvertibleTwo ℚ (A := C)
    (∃ x y : PostAltToPostMalcev C, PostMalcevRing.tri x y ≠ 0) ∧
    (∃ x y z : PostAltToPostMalcev C, malcevJacobian x y z ≠ 0) ∧
    (∃ x y z : SubAdjacentMalcev (PostAltToPostMalcev C), malcevJacobian x y z ≠ 0) := by
  let C := AltRotaBaxterPostAlt (-1 : ℚ)
    (LinearMap.id : TauCeti.Octonion ℚ →ₗ[ℚ] TauCeti.Octonion ℚ)
  let _ := octonionNegOneRBPostAltRing; let _ := octonionNegOneRBPostAltAlgebra
  let _ := invTwoRat
  let _ := PostAltToPostMalcev.postMalcevRingOfInvertibleTwo ℚ (A := C)
  let _ := PostAltToPostMalcev.postMalcevAlgebraOfInvertibleTwo ℚ (A := C)
  let mk (u : TauCeti.Octonion ℚ) : PostAltToPostMalcev C :=
    PostAltToPostMalcev.of (AltRotaBaxterPostAlt.of (-1 : ℚ) _ u)
  let x₀ : TauCeti.Octonion ℚ := ⟨0, 0, ![1, 0, 0], 0⟩
  let y₀ : TauCeti.Octonion ℚ := ⟨0, 0, 0, ![1, 0, 0]⟩
  let z₀ : TauCeti.Octonion ℚ := ⟨0, 0, ![0, 1, 0], 0⟩
  have hbr (u v : TauCeti.Octonion ℚ) : ⁅mk u, mk v⁆ = mk (-(u * v - v * u)) := by
    change PostAltToPostMalcev.of (AltRotaBaxterPostAlt.of (-1 : ℚ) _
      ((-1 : ℚ) • (u * v) - (-1 : ℚ) • (v * u))) = _
    congr 2; simp only [neg_one_smul]; abel
  have hbr2 (u v w : TauCeti.Octonion ℚ) :
      ⁅⁅mk u, mk v⁆, mk w⁆ = mk ((u * v - v * u) * w - w * (u * v - v * u)) := by
    rw [hbr, hbr]; congr 1; simp only [neg_mul, mul_neg]; abel
  have hsub (u v : TauCeti.Octonion ℚ) :
      PostMalcevRing.subAdj (mk u) (mk v) = mk (u * v - v * u) := by
    rw [PostAltToPostMalcev.subAdj_eq_of_invertibleTwo ℚ]
    change PostAltToPostMalcev.of (AltRotaBaxterPostAlt.of (-1 : ℚ) _
      ((u * v + u * v + (-1 : ℚ) • (u * v)) - (v * u + v * u + (-1 : ℚ) • (v * u)))) = _
    congr 2; simp only [neg_one_smul]; abel
  have hassoc_v : (associator x₀ y₀ z₀).v 1 = (1 : ℚ) := by
    simp only [x₀, y₀, z₀, associator_apply, TauCeti.Octonion.sub_v, TauCeti.Octonion.mul_v,
      TauCeti.Octonion.mul_a, TauCeti.Octonion.mul_b, TauCeti.Octonion.mul_w, mul_zero,
      Matrix.dotProduct_cons, Matrix.head_cons, Matrix.tail_cons, Matrix.dotProduct_of_isEmpty,
      mul_one, add_zero, zero_add, one_smul, zero_smul, smul_zero, Pi.zero_apply,
      LinearMap.zero_apply, map_zero, sub_zero, Pi.sub_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
  have hjv : (malcevJacobian (AltMalcev.of x₀) (AltMalcev.of y₀) (AltMalcev.of z₀)).toRing.v 1 =
      (6 : ℚ) := by
    rw [AltMalcev.malcevJacobian_eq_six_nsmul_associator, AltMalcev.toRing_nsmul]
    simp only [AltMalcev.toRing_of]
    rw [← Nat.cast_smul_eq_nsmul ℚ 6, TauCeti.Octonion.smul_v, Pi.smul_apply, hassoc_v]
    norm_num
  refine ⟨⟨mk x₀, mk y₀, fun h ↦ ?_⟩, ⟨mk x₀, mk y₀, mk z₀, fun h ↦ ?_⟩,
    ⟨SubAdjacentMalcev.of (mk x₀), SubAdjacentMalcev.of (mk y₀), SubAdjacentMalcev.of (mk z₀),
      fun h ↦ ?_⟩⟩
  · have ha := congrArg (fun p : PostAltToPostMalcev C ↦ p.toPostAlt.toMod.a) h
    have hxy : (x₀ * y₀ - y₀ * x₀).a = 1 := octonion_basis_bracket_a
    change (x₀ * y₀ - y₀ * x₀).a = (0 : TauCeti.Octonion ℚ).a at ha
    rw [hxy, TauCeti.Octonion.zero_a] at ha; exact one_ne_zero ha
  · have hv := congrArg (fun p : PostAltToPostMalcev C ↦ p.toPostAlt.toMod.v 1) h
    simp only [malcevJacobian_apply, hbr2, PostAltToPostMalcev.toPostAlt_zero,
      WeightedAltOOpCarrier.toMod_zero, TauCeti.Octonion.zero_v, Pi.zero_apply] at hv
    change (malcevJacobian (AltMalcev.of x₀) (AltMalcev.of y₀) (AltMalcev.of z₀)).toRing.v 1 = 0
      at hv
    rw [hjv] at hv; norm_num at hv
  · have hv := congrArg (fun p : SubAdjacentMalcev (PostAltToPostMalcev C) ↦
      p.toPost.toPostAlt.toMod.v 1) h
    simp only [malcevJacobian_apply, SubAdjacentMalcev.lie_def, SubAdjacentMalcev.toPost_of, hsub,
      SubAdjacentMalcev.toPost_zero, PostAltToPostMalcev.toPostAlt_zero,
      WeightedAltOOpCarrier.toMod_zero, TauCeti.Octonion.zero_v, Pi.zero_apply] at hv
    change (malcevJacobian (AltMalcev.of x₀) (AltMalcev.of y₀) (AltMalcev.of z₀)).toRing.v 1 = 0
      at hv
    rw [hjv] at hv; norm_num at hv

/-! ### 4. Direct bridge corollaries and alternative-bimodule counterexample -/

/-- Direct Malcev homomorphism `SubAdjacentMalcev (WeightedOOpPostMalcev wt T hρ hT) → A`
obtained by composing the sub-adjacent equivalence with `InducedMalcev.toTargetHom`. -/
@[expose] def WeightedOOpPostMalcev.toTargetHom {R A V : Type*} [CommRing R]
    [MalcevRing A] [MalcevAlgebra R A] [MalcevRing V] [MalcevAlgebra R V]
    {ρ : A →ₗ[R] Module.End R V} {wt : R} {T : V →ₗ[R] A}
    {hρ : IsMalcevModuleAlgebra R ρ} {hT : IsWeightedMalcevOOp ρ wt T} :
    MalcevHom R (SubAdjacentMalcev (WeightedOOpPostMalcev wt T hρ hT)) A :=
  InducedMalcev.toTargetHom.comp
    WeightedOOpPostMalcev.subAdjacentEquivInducedMalcev.toMalcevHom

@[simp, grind =] theorem WeightedOOpPostMalcev.toTargetHom_apply {R A V : Type*} [CommRing R]
    [MalcevRing A] [MalcevAlgebra R A] [MalcevRing V] [MalcevAlgebra R V]
    {ρ : A →ₗ[R] Module.End R V} {wt : R} {T : V →ₗ[R] A}
    {hρ : IsMalcevModuleAlgebra R ρ} {hT : IsWeightedMalcevOOp ρ wt T}
    (a : SubAdjacentMalcev (WeightedOOpPostMalcev wt T hρ hT)) :
    WeightedOOpPostMalcev.toTargetHom a = T a.toPost.toMod := rfl

/-- When `2` is invertible in `R`, `AdmissiblePostMalcev R A` satisfies `IsMalcevAdmissible`. -/
theorem AdmissiblePostMalcev.isMalcevAdmissible {R : Type u} {A : Type v} [CommRing R]
    [Invertible (2 : R)] [PostMalcevRing A] [PostMalcevAlgebra R A] :
    IsMalcevAdmissible (AdmissiblePostMalcev R A) :=
  (AdmissiblePostMalcev.altMalcevMalcevRing (R := R) (A := A)).malcev_jacobi

/-- Predicate recording the literal alternative-bimodule identity with `z` in place of `y`:
`r y ∘ₗ l x + r y ∘ₗ r x - l x ∘ₗ r z - r (x * y) = 0`. -/
@[expose] def SatisfiesLiteralAltBimoduleFour {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [AddCommGroup V] [Module R V] (l r : A →ₗ[R] Module.End R V) : Prop :=
  ∀ x y z : A, r y ∘ₗ l x + r y ∘ₗ r x - l x ∘ₗ r z - r (x * y) = 0

theorem satisfiesLiteralAltBimoduleFour_def {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [AddCommGroup V] [Module R V] (l r : A →ₗ[R] Module.End R V) :
    SatisfiesLiteralAltBimoduleFour l r =
      ∀ x y z : A, r y ∘ₗ l x + r y ∘ₗ r x - l x ∘ₗ r z - r (x * y) = 0 := rfl

@[simp, grind =] theorem satisfiesLiteralAltBimoduleFour_iff {R A V : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [AddCommGroup V] [Module R V]
    {l r : A →ₗ[R] Module.End R V} :
    SatisfiesLiteralAltBimoduleFour l r ↔
      ∀ x y z : A, r y ∘ₗ l x + r y ∘ₗ r x - l x ∘ₗ r z - r (x * y) = 0 := Iff.rfl

/-- Explicit counterexample on the regular bimodule of `TauCeti.Octonion ℚ` witnessing that
`SatisfiesLiteralAltBimoduleFour` fails at `x = 1`, `y = 1`, `z = 0`. -/
theorem not_literalAltBimoduleFour_octonion :
    IsAltBimodule ℚ (leftMulEnd ℚ (TauCeti.Octonion ℚ)) (rightMulEnd ℚ (TauCeti.Octonion ℚ)) ∧
    ¬ SatisfiesLiteralAltBimoduleFour
        (leftMulEnd ℚ (TauCeti.Octonion ℚ)) (rightMulEnd ℚ (TauCeti.Octonion ℚ)) := by
  refine ⟨(isAltBimoduleAlgebra_regular ℚ (TauCeti.Octonion ℚ)).isAltBimodule, fun h ↦ ?_⟩
  have h1 := congrArg (fun f : Module.End ℚ (TauCeti.Octonion ℚ) ↦ (f 1).a) (h 1 1 0)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    leftMulEnd_apply, rightMulEnd_apply, mul_one, mul_zero, sub_zero, add_sub_cancel_right,
    TauCeti.Octonion.one_a, TauCeti.Octonion.zero_a] at h1
  exact one_ne_zero h1

/-! ### 5. Tridendriform algebras, post-Lie diagram, and 3D cube compatibility -/

section TridendriformCube

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Wrapper equipping a Loday–Ronco tridendriform algebra `T` with its associative total
multiplication `T.totalMul` and associated commutator Lie algebra structure. -/
@[expose] def TridendriformAssoc (_T : TridendriformAlgebra R A) : Type _ := A

namespace TridendriformAssoc
variable {T : TridendriformAlgebra R A}

/-- Wraps `x : A` into `TridendriformAssoc T`. -/
@[expose] def of (x : A) : TridendriformAssoc T := x
/-- Extracts the underlying element of `A` from `TridendriformAssoc T`. -/
@[expose] def toTridend (x : TridendriformAssoc T) : A := x

@[simp] theorem toTridend_of (x : A) : toTridend (of x : TridendriformAssoc T) = x := rfl
@[simp] theorem of_toTridend (x : TridendriformAssoc T) : of (toTridend x) = x := rfl
instance instNonempty [Nonempty A] : Nonempty (TridendriformAssoc T) := ‹_›
instance instNontrivial [Nontrivial A] : Nontrivial (TridendriformAssoc T) := ‹_›
instance instInhabited [Inhabited A] : Inhabited (TridendriformAssoc T) := ‹_›
instance instAddCommGroup : AddCommGroup (TridendriformAssoc T) := inferInstanceAs (AddCommGroup A)
instance instModule : Module R (TridendriformAssoc T) := inferInstanceAs (Module R A)
instance instIsAddTorsionFree [IsAddTorsionFree A] : IsAddTorsionFree (TridendriformAssoc T) :=
  inferInstanceAs (IsAddTorsionFree A)
@[simp] theorem of_zero : (of (0 : A) : TridendriformAssoc T) = 0 := rfl
@[simp] theorem toTridend_zero : toTridend (0 : TridendriformAssoc T) = 0 := rfl
@[simp] theorem of_add (x y : A) : (of (x + y) : TridendriformAssoc T) = of x + of y := rfl
@[simp] theorem toTridend_add (x y : TridendriformAssoc T) :
    toTridend (x + y) = toTridend x + toTridend y := rfl
@[simp] theorem of_sub (x y : A) : (of (x - y) : TridendriformAssoc T) = of x - of y := rfl
@[simp] theorem toTridend_sub (x y : TridendriformAssoc T) :
    toTridend (x - y) = toTridend x - toTridend y := rfl
@[simp] theorem of_smul (r : R) (x : A) : (of (r • x) : TridendriformAssoc T) = r • of x := rfl
@[simp] theorem toTridend_smul (r : R) (x : TridendriformAssoc T) :
    toTridend (r • x) = r • toTridend x := rfl

/-- Associative total multiplication `x * y = of (T.totalMul x y)` on `TridendriformAssoc T`. -/
instance instMul : Mul (TridendriformAssoc T) :=
  ⟨fun x y ↦ of (T.totalMul x.toTridend y.toTridend)⟩

@[simp, grind =] theorem mul_def (x y : TridendriformAssoc T) :
    x * y = of (T.totalMul x.toTridend y.toTridend) := rfl

/-- `NonUnitalRing` structure on `TridendriformAssoc T` (hence `IsAlternative` via `Semigroup`). -/
instance instNonUnitalRing : NonUnitalRing (TridendriformAssoc T) where
  zero_mul x := by change of (T.totalMul 0 x.toTridend) = of 0; simp
  mul_zero x := by change of (T.totalMul x.toTridend 0) = of 0; simp
  left_distrib x y z := by
    rw [mul_def, mul_def, mul_def, ← of_add]
    exact congrArg (of (T := T)) (map_add (T.totalMul x.toTridend) _ _)
  right_distrib x y z := by
    rw [mul_def, mul_def, mul_def, ← of_add]; apply congrArg (of (T := T))
    change T.totalMul (x.toTridend + y.toTridend) z.toTridend = _
    rw [map_add, LinearMap.add_apply]
  mul_assoc x y z := congrArg (of (T := T)) (T.totalMul_assoc x.toTridend y.toTridend z.toTridend)

instance instIsScalarTower :
    IsScalarTower R (TridendriformAssoc T) (TridendriformAssoc T) where
  smul_assoc r x y := by
    change (r • x) * y = r • (x * y); rw [mul_def, mul_def, ← of_smul]; apply congrArg (of (T := T))
    change T.totalMul (r • x.toTridend) y.toTridend = _; rw [map_smul, LinearMap.smul_apply]

instance instSMulCommClass :
    SMulCommClass R (TridendriformAssoc T) (TridendriformAssoc T) where
  smul_comm r x y := by
    change r • (x * y) = x * (r • y); rw [mul_def, mul_def, ← of_smul]
    exact (congrArg (of (T := T)) (map_smul (T.totalMul x.toTridend) r _)).symm

/-- Commutator bracket `⁅x, y⁆ = x * y - y * x` on `TridendriformAssoc T`. -/
instance instBracket : Bracket (TridendriformAssoc T) (TridendriformAssoc T) :=
  ⟨fun x y ↦ x * y - y * x⟩

@[simp, grind =] theorem lie_def (x y : TridendriformAssoc T) : ⁅x, y⁆ = x * y - y * x := rfl

/-- Commutator `LieRing` structure on `TridendriformAssoc T`. -/
instance instLieRing : LieRing (TridendriformAssoc T) where
  add_lie x y z := by simp only [lie_def, add_mul, mul_add]; abel
  lie_add x y z := by simp only [lie_def, add_mul, mul_add]; abel
  lie_self x := sub_self (x * x)
  leibniz_lie x y z := by simp only [lie_def, mul_sub, sub_mul, mul_assoc]; abel

/-- Commutator `LieAlgebra R` structure on `TridendriformAssoc T`. -/
instance instLieAlgebra : LieAlgebra R (TridendriformAssoc T) where
  lie_smul r x y := by simp only [lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- Agreement between `AltMalcev (TridendriformAssoc T)` and
`LieRing.toMalcevRing (TridendriformAssoc T)`. -/
@[expose] def altMalcevEquivLie :
    let _ := LieRing.toMalcevRing (TridendriformAssoc T)
    let _ := LieAlgebra.toMalcevAlgebra R (TridendriformAssoc T)
    MalcevEquiv R (AltMalcev (TridendriformAssoc T)) (TridendriformAssoc T) :=
  let _ := LieRing.toMalcevRing (TridendriformAssoc T)
  let _ := LieAlgebra.toMalcevAlgebra R (TridendriformAssoc T)
  { toFun := fun x ↦ x.toRing, invFun := fun y ↦ AltMalcev.of y,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := fun _ _ ↦ rfl }

end TridendriformAssoc

/-- Wrapper equipping a Loday–Ronco tridendriform algebra `T` with its post-Lie structure
`⁅x, y⁆ = x · y - y · x` and `x ▷ y = x ≻ y - y ≺ x`. -/
@[expose] def TridendriformToPostLie (_T : TridendriformAlgebra R A) : Type _ := A

namespace TridendriformToPostLie
variable {T : TridendriformAlgebra R A}

/-- Wraps `x : A` into `TridendriformToPostLie T`. -/
@[expose] def of (x : A) : TridendriformToPostLie T := x
/-- Extracts the underlying element of `A` from `TridendriformToPostLie T`. -/
@[expose] def toTridend (x : TridendriformToPostLie T) : A := x

@[simp] theorem toTridend_of (x : A) : toTridend (of x : TridendriformToPostLie T) = x := rfl
@[simp] theorem of_toTridend (x : TridendriformToPostLie T) : of (toTridend x) = x := rfl
instance instNonempty [Nonempty A] : Nonempty (TridendriformToPostLie T) := ‹_›
instance instNontrivial [Nontrivial A] : Nontrivial (TridendriformToPostLie T) := ‹_›
instance instInhabited [Inhabited A] : Inhabited (TridendriformToPostLie T) := ‹_›
instance instAddCommGroup : AddCommGroup (TridendriformToPostLie T) :=
  inferInstanceAs (AddCommGroup A)
instance instModule : Module R (TridendriformToPostLie T) := inferInstanceAs (Module R A)
instance instIsAddTorsionFree [IsAddTorsionFree A] :
    IsAddTorsionFree (TridendriformToPostLie T) := inferInstanceAs (IsAddTorsionFree A)
@[simp] theorem of_zero : (of (0 : A) : TridendriformToPostLie T) = 0 := rfl
@[simp] theorem toTridend_zero : toTridend (0 : TridendriformToPostLie T) = 0 := rfl
@[simp] theorem of_add (x y : A) : (of (x + y) : TridendriformToPostLie T) = of x + of y := rfl
@[simp] theorem toTridend_add (x y : TridendriformToPostLie T) :
    toTridend (x + y) = toTridend x + toTridend y := rfl
@[simp] theorem of_sub (x y : A) : (of (x - y) : TridendriformToPostLie T) = of x - of y := rfl
@[simp] theorem toTridend_sub (x y : TridendriformToPostLie T) :
    toTridend (x - y) = toTridend x - toTridend y := rfl
@[simp] theorem of_smul (r : R) (x : A) :
    (of (r • x) : TridendriformToPostLie T) = r • of x := rfl
@[simp] theorem toTridend_smul (r : R) (x : TridendriformToPostLie T) :
    toTridend (r • x) = r • toTridend x := rfl

/-- Commutator Lie bracket `⁅x, y⁆ = of (T.dot x y - T.dot y x)` on `TridendriformToPostLie T`. -/
instance instBracket : Bracket (TridendriformToPostLie T) (TridendriformToPostLie T) :=
  ⟨fun x y ↦ of (T.dot x.toTridend y.toTridend - T.dot y.toTridend x.toTridend)⟩

@[simp, grind =] theorem lie_def (x y : TridendriformToPostLie T) :
    ⁅x, y⁆ = of (T.dot x.toTridend y.toTridend - T.dot y.toTridend x.toTridend) := rfl

instance instLieRing : LieRing (TridendriformToPostLie T) where
  add_lie x y z := by
    rw [lie_def, lie_def, lie_def, ← of_add]; apply congrArg (of (T := T))
    simp only [toTridend_add, map_add, LinearMap.add_apply]; abel
  lie_add x y z := by
    rw [lie_def, lie_def, lie_def, ← of_add]; apply congrArg (of (T := T))
    simp only [toTridend_add, map_add, LinearMap.add_apply]; abel
  lie_self x := by rw [lie_def, sub_self, of_zero]
  leibniz_lie x y z := by
    simp only [lie_def, ← of_add, toTridend_of]; apply congrArg (of (T := T))
    simp only [map_sub, LinearMap.sub_apply, T.dot_dot]; abel

instance instLieAlgebra : LieAlgebra R (TridendriformToPostLie T) where
  lie_smul r x y := by
    rw [lie_def, lie_def, ← of_smul]; apply congrArg (of (T := T))
    simp only [toTridend_smul, map_smul, LinearMap.smul_apply, smul_sub]

/-- Loday–Ronco to post-Lie functor: every tridendriform algebra `T` yields a `PostLieRing` with
`⁅x, y⁆ = x · y - y · x` and `x ▷ y = x ≻ y - y ≺ x`. -/
instance instPostLieRing : PostLieRing (TridendriformToPostLie T) where
  tri x y := of (T.succ x.toTridend y.toTridend - T.prec y.toTridend x.toTridend)
  add_tri x y z := by
    rw [← of_add]; apply congrArg (of (T := T))
    simp only [toTridend_add, map_add, LinearMap.add_apply]; abel
  tri_add x y z := by
    rw [← of_add]; apply congrArg (of (T := T))
    simp only [toTridend_add, map_add, LinearMap.add_apply]; abel
  tri_lie x y z := by
    simp only [lie_def, ← of_add, toTridend_of]; apply congrArg (of (T := T))
    simp only [map_sub, LinearMap.sub_apply, T.dot_succ, T.dot_prec, T.prec_dot]; abel
  lie_tri x y z := by
    simp only [lie_def, ← of_sub, toTridend_of]; apply congrArg (of (T := T))
    simp only [map_sub, LinearMap.sub_apply, T.succ_succ, T.prec_prec, T.prec_succ,
      map_add, LinearMap.add_apply]; abel

@[simp, grind =] theorem tri_def (x y : TridendriformToPostLie T) :
    PostLieRing.tri x y = of (T.succ x.toTridend y.toTridend - T.prec y.toTridend x.toTridend) :=
  rfl

/-- `PostLieAlgebra R` structure on `TridendriformToPostLie T`. -/
instance instPostLieAlgebra : PostLieAlgebra R (TridendriformToPostLie T) where
  smul_tri r x y := by
    rw [tri_def, tri_def, ← of_smul]; apply congrArg (of (T := T))
    simp only [toTridend_smul, map_smul, LinearMap.smul_apply, smul_sub]
  tri_smul r x y := by
    rw [tri_def, tri_def, ← of_smul]; apply congrArg (of (T := T))
    simp only [toTridend_smul, map_smul, LinearMap.smul_apply, smul_sub]

/-- Commutativity of the tridendriform / post-Lie square: the sub-adjacent Lie algebra of
`TridendriformToPostLie T` is canonically isomorphic as a Lie `R`-algebra to the commutator Lie
algebra of `TridendriformAssoc T`. -/
@[expose] def subAdjacentLieEquivAssoc (T : TridendriformAlgebra R A) :
    SubAdjacentLie (TridendriformToPostLie T) ≃ₗ⁅R⁆ TridendriformAssoc T where
  toFun x := TridendriformAssoc.of (SubAdjacentLie.ofSubAdjacent.symm x).toTridend
  invFun y := SubAdjacentLie.ofSubAdjacent (of y.toTridend)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := by
    let a := (SubAdjacentLie.ofSubAdjacent.symm x).toTridend
    let b := (SubAdjacentLie.ofSubAdjacent.symm y).toTridend
    change TridendriformAssoc.of ((T.dot a b - T.dot b a) + (T.succ a b - T.prec b a) -
      (T.succ b a - T.prec a b)) =
      TridendriformAssoc.of (T.totalMul a b) - TridendriformAssoc.of (T.totalMul b a)
    rw [← TridendriformAssoc.of_sub, TridendriformAlgebra.totalMul_apply,
      TridendriformAlgebra.totalMul_apply]
    congr 1; abel

@[simp, grind =] theorem subAdjacentLieEquivAssoc_apply (T : TridendriformAlgebra R A)
    (x : SubAdjacentLie (TridendriformToPostLie T)) :
    subAdjacentLieEquivAssoc T x =
      TridendriformAssoc.of (SubAdjacentLie.ofSubAdjacent.symm x).toTridend := rfl

end TridendriformToPostLie

/-- Commutativity of the post-Lie / post-Malcev square: for any post-Lie `R`-algebra `L`,
`SubAdjacentMalcev (PostLieToPostMalcev L)` agrees with `SubAdjacentLie L` viewed as a Malcev
algebra. -/
@[expose] def PostLieToPostMalcev.subAdjacentEquivSubAdjacentLie {L : Type*} [PostLieRing L]
    [PostLieAlgebra R L] :
    let _ := LieRing.toMalcevRing (SubAdjacentLie L)
    let _ := LieAlgebra.toMalcevAlgebra R (SubAdjacentLie L)
    MalcevEquiv R (SubAdjacentMalcev (PostLieToPostMalcev L)) (SubAdjacentLie L) :=
  let _ := LieRing.toMalcevRing (SubAdjacentLie L)
  let _ := LieAlgebra.toMalcevAlgebra R (SubAdjacentLie L)
  { toFun := fun x ↦ SubAdjacentLie.ofSubAdjacent x.toPost.toPostLie
    invFun := fun y ↦ SubAdjacentMalcev.of (PostLieToPostMalcev.of
      (SubAdjacentLie.ofSubAdjacent.symm y))
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    map_lie' := fun x y ↦ SubAdjacentLie.ofSubAdjacent.symm.injective <| by
      change PostLieRing.tri x.toPost.toPostLie y.toPost.toPostLie -
          PostLieRing.tri y.toPost.toPostLie x.toPost.toPostLie +
          ⁅x.toPost.toPostLie, y.toPost.toPostLie⁆ =
        ⁅x.toPost.toPostLie, y.toPost.toPostLie⁆ +
          PostLieRing.tri x.toPost.toPostLie y.toPost.toPostLie -
          PostLieRing.tri y.toPost.toPostLie x.toPost.toPostLie
      abel }

/-- Wrapper equipping a Loday–Ronco tridendriform algebra `T` with its canonical post-alternative
structure `(T.prec, T.succ, T.dot)`. -/
@[expose] def TridendriformToPostAlt (_T : TridendriformAlgebra R A) : Type _ := A

namespace TridendriformToPostAlt
variable {T : TridendriformAlgebra R A}

/-- Wraps `x : A` into `TridendriformToPostAlt T`. -/
@[expose] def of (x : A) : TridendriformToPostAlt T := x
/-- Extracts the underlying element of `A` from `TridendriformToPostAlt T`. -/
@[expose] def toTridend (x : TridendriformToPostAlt T) : A := x

@[simp] theorem toTridend_of (x : A) : toTridend (of x : TridendriformToPostAlt T) = x := rfl
@[simp] theorem of_toTridend (x : TridendriformToPostAlt T) : of (toTridend x) = x := rfl
instance instNonempty [Nonempty A] : Nonempty (TridendriformToPostAlt T) := ‹_›
instance instNontrivial [Nontrivial A] : Nontrivial (TridendriformToPostAlt T) := ‹_›
instance instInhabited [Inhabited A] : Inhabited (TridendriformToPostAlt T) := ‹_›
instance instAddCommGroup : AddCommGroup (TridendriformToPostAlt T) :=
  inferInstanceAs (AddCommGroup A)
instance instModule : Module R (TridendriformToPostAlt T) := inferInstanceAs (Module R A)
instance instIsAddTorsionFree [IsAddTorsionFree A] :
    IsAddTorsionFree (TridendriformToPostAlt T) := inferInstanceAs (IsAddTorsionFree A)
@[simp] theorem of_zero : (of (0 : A) : TridendriformToPostAlt T) = 0 := rfl
@[simp] theorem toTridend_zero : toTridend (0 : TridendriformToPostAlt T) = 0 := rfl
@[simp] theorem of_add (x y : A) : (of (x + y) : TridendriformToPostAlt T) = of x + of y := rfl
@[simp] theorem toTridend_add (x y : TridendriformToPostAlt T) :
    toTridend (x + y) = toTridend x + toTridend y := rfl
@[simp] theorem of_sub (x y : A) : (of (x - y) : TridendriformToPostAlt T) = of x - of y := rfl
@[simp] theorem toTridend_sub (x y : TridendriformToPostAlt T) :
    toTridend (x - y) = toTridend x - toTridend y := rfl
@[simp] theorem of_smul (r : R) (x : A) :
    (of (r • x) : TridendriformToPostAlt T) = r • of x := rfl
@[simp] theorem toTridend_smul (r : R) (x : TridendriformToPostAlt T) :
    toTridend (r • x) = r • toTridend x := rfl

/-- Every Loday–Ronco tridendriform algebra `T` is a post-alternative ring with the same three
operations `(T.prec, T.succ, T.dot)`. -/
instance instPostAltRing : PostAltRing (TridendriformToPostAlt T) where
  prec x y := of (T.prec x.toTridend y.toTridend)
  succ x y := of (T.succ x.toTridend y.toTridend)
  dot x y := of (T.dot x.toTridend y.toTridend)
  add_prec x y z := by
    rw [← of_add]; apply congrArg (of (T := T))
    change T.prec (x.toTridend + y.toTridend) z.toTridend = _; rw [map_add, LinearMap.add_apply]
  prec_add x y z := by
    rw [← of_add]; exact congrArg (of (T := T)) (map_add (T.prec x.toTridend) _ _)
  add_succ x y z := by
    rw [← of_add]; apply congrArg (of (T := T))
    change T.succ (x.toTridend + y.toTridend) z.toTridend = _; rw [map_add, LinearMap.add_apply]
  succ_add x y z := by
    rw [← of_add]; exact congrArg (of (T := T)) (map_add (T.succ x.toTridend) _ _)
  add_dot x y z := by
    rw [← of_add]; apply congrArg (of (T := T))
    change T.dot (x.toTridend + y.toTridend) z.toTridend = _; rw [map_add, LinearMap.add_apply]
  dot_add x y z := by
    rw [← of_add]; exact congrArg (of (T := T)) (map_add (T.dot x.toTridend) _ _)
  postAlt_one x y z := by
    change of (T := T) _ = of 0; apply congrArg (of (T := T))
    simp only [toTridend_of, T.dot_dot]; abel
  postAlt_two x y z := by
    change of (T := T) _ = of 0; apply congrArg (of (T := T))
    simp only [toTridend_of, T.dot_dot]; abel
  postAlt_three x y z := by
    change of (T := T) _ = of 0; apply congrArg (of (T := T))
    simp only [toTridend_of, T.prec_dot]; abel
  postAlt_four x y z := by
    change of (T := T) _ = of 0; apply congrArg (of (T := T))
    simp only [toTridend_of, T.dot_succ]; abel
  postAlt_five x y z := by
    change of (T := T) _ = of 0; apply congrArg (of (T := T))
    simp only [toTridend_of, T.dot_succ, T.dot_prec]; abel
  postAlt_six x y z := by
    change of (T := T) _ = of 0; apply congrArg (of (T := T))
    simp only [toTridend_of, T.dot_prec, T.prec_dot]; abel
  postAlt_seven x y z := by
    change of (T := T) _ = of 0; apply congrArg (of (T := T))
    simp only [toTridend_add, toTridend_of, T.prec_succ, T.prec_prec]; abel
  postAlt_eight x y z := by
    change of (T := T) _ = of 0; apply congrArg (of (T := T))
    simp only [toTridend_add, toTridend_of, T.prec_succ, T.succ_succ]; abel
  postAlt_nine x y z := by
    change of (T := T) _ = of 0; apply congrArg (of (T := T))
    simp only [toTridend_add, toTridend_of, T.succ_succ]; abel
  postAlt_ten x y z := by
    change of (T := T) _ = of 0; apply congrArg (of (T := T))
    simp only [toTridend_add, toTridend_of, T.prec_prec]; abel

@[simp, grind =] theorem prec_def (x y : TridendriformToPostAlt T) :
    PostAltRing.prec x y = of (T.prec x.toTridend y.toTridend) := rfl
@[simp, grind =] theorem succ_def (x y : TridendriformToPostAlt T) :
    PostAltRing.succ x y = of (T.succ x.toTridend y.toTridend) := rfl
@[simp, grind =] theorem dot_def (x y : TridendriformToPostAlt T) :
    PostAltRing.dot x y = of (T.dot x.toTridend y.toTridend) := rfl

/-- `PostAltAlgebra R` structure on `TridendriformToPostAlt T`. -/
instance instPostAltAlgebra : PostAltAlgebra R (TridendriformToPostAlt T) where
  smul_prec r x y := by
    rw [prec_def, prec_def, ← of_smul]; apply congrArg (of (T := T))
    change T.prec (r • x.toTridend) y.toTridend = _; rw [map_smul, LinearMap.smul_apply]
  prec_smul r x y := by
    rw [prec_def, prec_def, ← of_smul]
    exact congrArg (of (T := T)) (map_smul (T.prec x.toTridend) r _)
  smul_succ r x y := by
    rw [succ_def, succ_def, ← of_smul]; apply congrArg (of (T := T))
    change T.succ (r • x.toTridend) y.toTridend = _; rw [map_smul, LinearMap.smul_apply]
  succ_smul r x y := by
    rw [succ_def, succ_def, ← of_smul]
    exact congrArg (of (T := T)) (map_smul (T.succ x.toTridend) r _)
  smul_dot r x y := by
    rw [dot_def, dot_def, ← of_smul]; apply congrArg (of (T := T))
    change T.dot (r • x.toTridend) y.toTridend = _; rw [map_smul, LinearMap.smul_apply]
  dot_smul r x y := by
    rw [dot_def, dot_def, ← of_smul]
    exact congrArg (of (T := T)) (map_smul (T.dot x.toTridend) r _)

/-- `PostAltAssoc (TridendriformToPostAlt T)` is associative and hence alternative in arbitrary
characteristic. -/
instance instIsAlternativePostAltAssoc :
    IsAlternative (PostAltAssoc (TridendriformToPostAlt T)) where
  left_alt x y := congrArg (fun a ↦ PostAltAssoc.of (of (T := T) a))
    (T.totalMul_assoc x.toPostAlt.toTridend x.toPostAlt.toTridend y.toPostAlt.toTridend)
  right_alt x y := congrArg (fun a ↦ PostAltAssoc.of (of (T := T) a))
    (T.totalMul_assoc x.toPostAlt.toTridend y.toPostAlt.toTridend y.toPostAlt.toTridend)

/-- Canonical ring isomorphism between `PostAltAssoc (TridendriformToPostAlt T)` and
`TridendriformAssoc T` (right face of the tridendriform / post-Malcev cube). -/
@[expose] def assocRingEquiv (T : TridendriformAlgebra R A) :
    PostAltAssoc (TridendriformToPostAlt T) ≃+* TridendriformAssoc T where
  toFun x := TridendriformAssoc.of x.toPostAlt.toTridend
  invFun y := PostAltAssoc.of (of y.toTridend)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem assocRingEquiv_apply (T : TridendriformAlgebra R A)
    (x : PostAltAssoc (TridendriformToPostAlt T)) :
    assocRingEquiv T x = TridendriformAssoc.of x.toPostAlt.toTridend := rfl

/-- Canonical Malcev equivalence between `AltMalcev (PostAltAssoc (TridendriformToPostAlt T))` and
`AltMalcev (TridendriformAssoc T)` (bottom-right commutator path of the cube). -/
@[expose] def assocEquiv (T : TridendriformAlgebra R A) :
    MalcevEquiv R (AltMalcev (PostAltAssoc (TridendriformToPostAlt T)))
      (AltMalcev (TridendriformAssoc T)) where
  toFun x := AltMalcev.of (TridendriformAssoc.of x.toRing.toPostAlt.toTridend)
  invFun y := AltMalcev.of (PostAltAssoc.of (of y.toRing.toTridend))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' _ _ := rfl

@[simp, grind =] theorem assocEquiv_apply (T : TridendriformAlgebra R A)
    (x : AltMalcev (PostAltAssoc (TridendriformToPostAlt T))) :
    assocEquiv T x = AltMalcev.of (TridendriformAssoc.of x.toRing.toPostAlt.toTridend) := rfl

/-- Top face of the tridendriform / post-Malcev cube (when `2` is invertible in `R`): the
post-Malcev algebra obtained via `Tridendriform → PostAlt → PostMalcev` coincides with the one
obtained via `Tridendriform → PostLie → PostMalcev`. -/
@[expose] def postMalcevEquivPostLie [Invertible (2 : R)] (T : TridendriformAlgebra R A) :
    let _ := PostAltToPostMalcev.postMalcevRingOfInvertibleTwo R (A := TridendriformToPostAlt T)
    let _ := PostAltToPostMalcev.postMalcevAlgebraOfInvertibleTwo R
      (A := TridendriformToPostAlt T)
    PostMalcevEquiv R (PostAltToPostMalcev (TridendriformToPostAlt T))
      (PostLieToPostMalcev (TridendriformToPostLie T)) :=
  let _ := PostAltToPostMalcev.postMalcevRingOfInvertibleTwo R (A := TridendriformToPostAlt T)
  let _ := PostAltToPostMalcev.postMalcevAlgebraOfInvertibleTwo R (A := TridendriformToPostAlt T)
  { toFun := fun x ↦ PostLieToPostMalcev.of (TridendriformToPostLie.of x.toPostAlt.toTridend)
    invFun := fun y ↦ PostAltToPostMalcev.of (of y.toPostLie.toTridend)
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    map_lie' := fun _ _ ↦ rfl, map_tri' := fun _ _ ↦ rfl }

/-- Additive-torsion-free counterpart of `TridendriformToPostAlt.postMalcevEquivPostLie`. -/
@[expose]
def postMalcevEquivPostLieOfIsAddTorsionFree [IsAddTorsionFree A] (T : TridendriformAlgebra R A) :
    PostMalcevEquiv R (PostAltToPostMalcev (TridendriformToPostAlt T))
      (PostLieToPostMalcev (TridendriformToPostLie T)) where
  toFun x := PostLieToPostMalcev.of (TridendriformToPostLie.of x.toPostAlt.toTridend)
  invFun y := PostAltToPostMalcev.of (of y.toPostLie.toTridend)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' _ _ := rfl
  map_tri' _ _ := rfl

@[simp, grind =] theorem postMalcevEquivPostLie_of_isAddTorsionFree_apply [IsAddTorsionFree A]
    (T : TridendriformAlgebra R A) (x : PostAltToPostMalcev (TridendriformToPostAlt T)) :
    postMalcevEquivPostLieOfIsAddTorsionFree T x =
      PostLieToPostMalcev.of (TridendriformToPostLie.of x.toPostAlt.toTridend) := rfl

end TridendriformToPostAlt

end TridendriformCube

section DendriformBridge

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Carrier wrapper viewing a Loday dendriform algebra `D : DendriformAlgebra R A` as a
pre-alternative algebra with the same two operations `(D.prec, D.succ)`. -/
@[expose] def DendriformToPreAlt (_D : DendriformAlgebra R A) : Type v := A

namespace DendriformToPreAlt

variable {D : DendriformAlgebra R A}

/-- Wraps `x : A` into `DendriformToPreAlt D`. -/
@[expose] def of (x : A) : DendriformToPreAlt D := x
/-- Extracts the underlying element of `A` from `DendriformToPreAlt D`. -/
@[expose] def toDend (x : DendriformToPreAlt D) : A := x

@[simp] theorem toDend_of (x : A) : toDend (of x : DendriformToPreAlt D) = x := rfl
@[simp] theorem of_toDend (x : DendriformToPreAlt D) : of (toDend x) = x := rfl

instance instNonempty [Nonempty A] : Nonempty (DendriformToPreAlt D) := ‹Nonempty A›
instance instNontrivial [Nontrivial A] : Nontrivial (DendriformToPreAlt D) := ‹Nontrivial A›
instance instInhabited [Inhabited A] : Inhabited (DendriformToPreAlt D) := ‹Inhabited A›
instance instAddCommGroup : AddCommGroup (DendriformToPreAlt D) :=
  inferInstanceAs (AddCommGroup A)
instance instModule : Module R (DendriformToPreAlt D) := inferInstanceAs (Module R A)
instance instIsAddTorsionFree [IsAddTorsionFree A] :
    IsAddTorsionFree (DendriformToPreAlt D) := inferInstanceAs (IsAddTorsionFree A)

@[simp] theorem of_add (x y : A) :
    (of (x + y) : DendriformToPreAlt D) = of x + of y := rfl
@[simp] theorem toDend_add (x y : DendriformToPreAlt D) :
    toDend (x + y) = toDend x + toDend y := rfl
@[simp] theorem of_smul (r : R) (x : A) :
    (of (r • x) : DendriformToPreAlt D) = r • of x := rfl
@[simp] theorem toDend_smul (r : R) (x : DendriformToPreAlt D) :
    toDend (r • x) = r • toDend x := rfl

/-- Every dendriform algebra `D` is a pre-alternative ring with operations `(D.prec, D.succ)`. -/
instance instPreAltRing : PreAltRing (DendriformToPreAlt D) where
  prec x y := of (D.prec x.toDend y.toDend)
  succ x y := of (D.succ x.toDend y.toDend)
  add_prec x y z := by
    rw [← of_add]; apply congrArg (of (D := D))
    change D.prec (x.toDend + y.toDend) z.toDend = _; rw [map_add, LinearMap.add_apply]
  prec_add x y z := by
    rw [← of_add]; exact congrArg (of (D := D)) (map_add (D.prec x.toDend) _ _)
  add_succ x y z := by
    rw [← of_add]; apply congrArg (of (D := D))
    change D.succ (x.toDend + y.toDend) z.toDend = _; rw [map_add, LinearMap.add_apply]
  succ_add x y z := by
    rw [← of_add]; exact congrArg (of (D := D)) (map_add (D.succ x.toDend) _ _)
  preAlt_one x y z := by
    change of (D := D) _ = of 0; apply congrArg (of (D := D))
    simp only [toDend_add, toDend_of, D.prec_succ, D.prec_prec]; abel
  preAlt_two x y z := by
    change of (D := D) _ = of 0; apply congrArg (of (D := D))
    simp only [toDend_add, toDend_of, D.prec_succ, D.succ_succ]; abel
  preAlt_three x y z := by
    change of (D := D) _ = of 0; apply congrArg (of (D := D))
    simp only [toDend_add, toDend_of, D.succ_succ]; abel
  preAlt_four x y z := by
    change of (D := D) _ = of 0; apply congrArg (of (D := D))
    simp only [toDend_add, toDend_of, D.prec_prec]; abel

@[simp, grind =] theorem prec_def (x y : DendriformToPreAlt D) :
    PreAltRing.prec x y = of (D.prec x.toDend y.toDend) := rfl
@[simp, grind =] theorem succ_def (x y : DendriformToPreAlt D) :
    PreAltRing.succ x y = of (D.succ x.toDend y.toDend) := rfl

/-- `PreAltAlgebra R` structure on `DendriformToPreAlt D`. -/
instance instPreAltAlgebra : PreAltAlgebra R (DendriformToPreAlt D) where
  smul_prec r x y := by
    rw [prec_def, prec_def, ← of_smul]; apply congrArg (of (D := D))
    change D.prec (r • x.toDend) y.toDend = _; rw [map_smul, LinearMap.smul_apply]
  prec_smul r x y := by
    rw [prec_def, prec_def, ← of_smul]
    exact congrArg (of (D := D)) (map_smul (D.prec x.toDend) r _)
  smul_succ r x y := by
    rw [succ_def, succ_def, ← of_smul]; apply congrArg (of (D := D))
    change D.succ (r • x.toDend) y.toDend = _; rw [map_smul, LinearMap.smul_apply]
  succ_smul r x y := by
    rw [succ_def, succ_def, ← of_smul]
    exact congrArg (of (D := D)) (map_smul (D.succ x.toDend) r _)

end DendriformToPreAlt

end DendriformBridge

end Papers.arxiv_2206_03629
