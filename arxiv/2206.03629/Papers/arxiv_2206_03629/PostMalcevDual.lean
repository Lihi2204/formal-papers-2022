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

public import Papers.arxiv_2206_03629.PostMalcevSemidirect

/-!
# Sub-Adjacent Malcev Algebras, Double Brackets, and Dual Post-Malcev Algebras

Formalization under standard Lean axioms of the sub-adjacent Malcev algebra,
left-multiplication module Malcev algebra, double-bracket Malcev algebra, and dual post-Malcev
algebra constructions from Section 4.2 of Harrathi, Mabrouk, Ncib, and Silvestrov
(`arXiv:2206.03629v1`):

- **Sub-adjacent Malcev algebra**: `SubAdjacentMalcev.instMalcevRing`,
  `SubAdjacentMalcev.satisfiesSagle`, `SubAdjacentMalcev.instMalcevAlgebra`,
  `SubAdjacentMalcev.postMalcevHom`, `SubAdjacentMalcev.postMalcevEquiv`,
  `PostMalcevRing.commSubAdj_eq`.
- **Left-multiplication module Malcev algebra**: `subAdjacentLeftTriRep` and
  `subAdjacent_isMalcevModuleAlgebra`.
- **Double-bracket Malcev algebra**: `DoubleBracketMalcev`, `DoubleBracketMalcev.instMalcevRing`,
  `DoubleBracketMalcev.satisfiesSagle`, and `DoubleBracketMalcev.instMalcevAlgebra`.
- **Dual post-Malcev algebra**: `DualPostMalcev`, `DualPostMalcev.postMalcevRingOfSagle`,
  `DualPostMalcev.postMalcevRing`, `DualPostMalcev.postMalcevRingOfIsAddTorsionFree`,
  `DualPostMalcev.postMalcevAlgebraOfSagle`, and `DualPostMalcev.subAdj_eq`.

## Source correspondence

- `main.tex`:
  - Section 4.2, Proposition 4.6 (Eq. (4.12)), Remark 4.1 —
    `SubAdjacentMalcev.instMalcevRing`, `PostMalcevRing.commSubAdj_eq`
  - Section 4.2, Proposition 4.7 — `subAdjacentLeftTriRep`, `subAdjacent_isMalcevModuleAlgebra`
  - Section 4.2, Theorem 4.1 (Eq. (4.15)) — `DoubleBracketMalcev`
  - Section 4.2, Proposition 4.8 — `DualPostMalcev`, `DualPostMalcev.subAdj_eq`
-/

public section

namespace Papers.arxiv_2206_03629

attribute [local simp] PostMalcevRing.add_tri PostMalcevRing.tri_add
  PostMalcevAlgebra.smul_tri PostMalcevAlgebra.tri_smul

universe u v

/-! ### 1. Sub-adjacent Malcev algebra -/

section SubAdjacentMalcevTheory

variable {A : Type v} [PostMalcevRing A]

private def pm1 (x y z t : A) : A :=
  PostMalcevRing.tri (PostMalcevRing.subAdj x z) ⁅y, t⁆ -
    (PostMalcevRing.tri x ⁅PostMalcevRing.tri z y, t⁆ -
      ⁅PostMalcevRing.tri z (PostMalcevRing.tri x y), t⁆ -
      ⁅PostMalcevRing.tri x (PostMalcevRing.tri z t), y⁆ +
      PostMalcevRing.tri z ⁅PostMalcevRing.tri x t, y⁆)

private def pm2 (x y z t : A) : A :=
  ⁅PostMalcevRing.tri x z, PostMalcevRing.tri y t⁆ -
    (⁅PostMalcevRing.tri (PostMalcevRing.subAdj x y) z, t⁆ -
      PostMalcevRing.tri x ⁅PostMalcevRing.tri y z, t⁆ +
      PostMalcevRing.tri y (PostMalcevRing.tri x ⁅z, t⁆) +
      ⁅PostMalcevRing.tri y (PostMalcevRing.tri x t), z⁆)

private def pm3 (x y z t : A) : A :=
  ⁅PostMalcevRing.tri x z, ⁅y, t⁆⁆ -
    (⁅⁅PostMalcevRing.tri x y, z⁆, t⁆ - PostMalcevRing.tri x ⁅⁅y, z⁆, t⁆ -
      ⁅PostMalcevRing.tri x ⁅z, t⁆, y⁆ - ⁅⁅PostMalcevRing.tri x t, y⁆, z⁆)

private def pm4 (x y z t : A) : A :=
  PostMalcevRing.tri (PostMalcevRing.subAdj y z) (PostMalcevRing.tri x t) -
    (-PostMalcevRing.tri (PostMalcevRing.subAdj (PostMalcevRing.subAdj x y) z) t -
      PostMalcevRing.tri y (PostMalcevRing.tri (PostMalcevRing.subAdj x z) t) +
      PostMalcevRing.tri x (PostMalcevRing.tri y (PostMalcevRing.tri z t)) -
      PostMalcevRing.tri z (PostMalcevRing.tri x (PostMalcevRing.tri y t)))

private def triFourTerm (a b c d : A) : A :=
  PostMalcevRing.tri (PostMalcevRing.subAdj (PostMalcevRing.subAdj a b) c) d -
    PostMalcevRing.tri d (PostMalcevRing.tri (PostMalcevRing.subAdj a b) c -
      PostMalcevRing.tri c (PostMalcevRing.subAdj a b))

private def triFourSagle (x y z t : A) : A :=
  PostMalcevRing.tri (PostMalcevRing.subAdj x z) (PostMalcevRing.tri y t - PostMalcevRing.tri t y) -
    PostMalcevRing.tri (PostMalcevRing.subAdj y t)
      (PostMalcevRing.tri x z - PostMalcevRing.tri z x) -
    (triFourTerm x y z t + triFourTerm y z t x + triFourTerm z t x y + triFourTerm t x y z) +
    (PostMalcevRing.tri t (PostMalcevRing.tri z ⁅x, y⁆) +
      PostMalcevRing.tri x (PostMalcevRing.tri t ⁅y, z⁆) +
      PostMalcevRing.tri y (PostMalcevRing.tri x ⁅z, t⁆) +
      PostMalcevRing.tri z (PostMalcevRing.tri y ⁅t, x⁆))

private def cycRemTerm (a b c d : A) : A :=
  PostMalcevRing.tri a ⁅⁅b, c⁆, d⁆ + PostMalcevRing.tri a ⁅PostMalcevRing.tri b c, d⁆ -
    ⁅PostMalcevRing.tri c (PostMalcevRing.tri a b), d⁆ -
    PostMalcevRing.tri a (PostMalcevRing.tri d ⁅b, c⁆)

private def brSaglePart (x y z t : A) : A :=
  ⁅PostMalcevRing.subAdj x z, PostMalcevRing.subAdj y t⁆ -
    (⁅PostMalcevRing.subAdj (PostMalcevRing.subAdj x y) z, t⁆ +
      ⁅PostMalcevRing.subAdj (PostMalcevRing.subAdj y z) t, x⁆ +
      ⁅PostMalcevRing.subAdj (PostMalcevRing.subAdj z t) x, y⁆ +
      ⁅PostMalcevRing.subAdj (PostMalcevRing.subAdj t x) y, z⁆)

private lemma subAdj_sagle_tri_part (x y z t : A) :
    -pm4 x z t y + pm4 x t y z - pm4 x t z y + pm4 y x z t -
        pm4 z x t y + pm4 z y t x - pm4 z t x y - pm4 t x z y =
      triFourSagle x y z t := by
  simp only [pm4, triFourSagle, triFourTerm, PostMalcevRing.subAdj_def,
    PostMalcevRing.tri_add, PostMalcevRing.tri_sub, PostMalcevRing.add_tri,
    PostMalcevRing.sub_tri, MalcevRing.add_lie, MalcevRing.sub_lie]
  rw [MalcevRing.lie_skew y x, MalcevRing.lie_skew z x, MalcevRing.lie_skew z y,
    MalcevRing.lie_skew t x, MalcevRing.lie_skew t y, MalcevRing.lie_skew t z]
  simp only [PostMalcevRing.neg_tri, PostMalcevRing.tri_neg, MalcevRing.neg_lie]
  abel

private lemma subAdj_sagle_br_half (x y z t : A) :
    sagleDefect x y z t +
        pm2 x y z t + pm2 y z t x + pm2 z t x y + pm2 t x y z +
        pm3 x y z t + pm3 y z t x + pm3 z t x y + pm3 t x y z =
      brSaglePart x y z t +
        (cycRemTerm x y z t + cycRemTerm y z t x + cycRemTerm z t x y + cycRemTerm t x y z) := by
  simp only [sagleDefect_apply, pm2, pm3, brSaglePart, cycRemTerm,
    PostMalcevRing.subAdj_def, PostMalcevRing.tri_add, PostMalcevRing.tri_sub,
    MalcevRing.add_lie, MalcevRing.sub_lie, MalcevRing.lie_add, MalcevRing.lie_sub]
  rw [MalcevRing.lie_skew z x, MalcevRing.lie_skew t x, MalcevRing.lie_skew t y,
    MalcevRing.lie_skew (PostMalcevRing.tri x z) (PostMalcevRing.tri t y),
    MalcevRing.lie_skew (PostMalcevRing.tri z x) (PostMalcevRing.tri y t),
    MalcevRing.lie_skew ⁅x, z⁆ (PostMalcevRing.tri t y),
    MalcevRing.lie_skew ⁅x, z⁆ (PostMalcevRing.tri y t)]
  simp only [PostMalcevRing.tri_neg, MalcevRing.neg_lie, MalcevRing.lie_neg]
  rw [MalcevRing.lie_skew (PostMalcevRing.tri z x) ⁅y, t⁆]
  abel

private lemma triFourTerm_eq (a b c d : A) :
    triFourTerm a b c d =
      PostMalcevRing.tri (PostMalcevRing.subAdj (PostMalcevRing.subAdj a b) c) d -
        PostMalcevRing.tri d (PostMalcevRing.subAdj (PostMalcevRing.subAdj a b) c) +
        PostMalcevRing.tri d ⁅PostMalcevRing.subAdj a b, c⁆ := by
  simp only [triFourTerm, PostMalcevRing.subAdj_def (PostMalcevRing.subAdj a b) c,
    PostMalcevRing.tri_add, PostMalcevRing.tri_sub]; abel

private lemma tri_subAdj_expand (u a b : A) :
    PostMalcevRing.tri u (PostMalcevRing.subAdj a b) =
      PostMalcevRing.tri u (PostMalcevRing.tri a b) -
        PostMalcevRing.tri u (PostMalcevRing.tri b a) + PostMalcevRing.tri u ⁅a, b⁆ := by
  simp only [PostMalcevRing.subAdj_def a b, PostMalcevRing.tri_add, PostMalcevRing.tri_sub]

private lemma tri_subAdj_br_eq (a b c d : A) :
    PostMalcevRing.tri d ⁅PostMalcevRing.subAdj a b, c⁆ =
      PostMalcevRing.tri d ⁅PostMalcevRing.tri a b, c⁆ -
        PostMalcevRing.tri d ⁅PostMalcevRing.tri b a, c⁆ +
        PostMalcevRing.tri d ⁅⁅a, b⁆, c⁆ := by
  simp only [PostMalcevRing.subAdj_def a b, MalcevRing.add_lie, MalcevRing.sub_lie,
    PostMalcevRing.tri_add, PostMalcevRing.tri_sub]

private lemma subAdj_sagle_mix_half (x y z t : A) :
    pm1 x y z t + pm1 y z t x + triFourSagle x y z t + brSaglePart x y z t +
        (cycRemTerm x y z t + cycRemTerm y z t x + cycRemTerm z t x y + cycRemTerm t x y z) =
      PostMalcevRing.subAdj (PostMalcevRing.subAdj x z) (PostMalcevRing.subAdj y t) -
        (PostMalcevRing.subAdj (PostMalcevRing.subAdj (PostMalcevRing.subAdj x y) z) t +
          PostMalcevRing.subAdj (PostMalcevRing.subAdj (PostMalcevRing.subAdj y z) t) x +
          PostMalcevRing.subAdj (PostMalcevRing.subAdj (PostMalcevRing.subAdj z t) x) y +
          PostMalcevRing.subAdj (PostMalcevRing.subAdj (PostMalcevRing.subAdj t x) y) z) := by
  simp only [pm1, triFourSagle, brSaglePart, cycRemTerm, triFourTerm_eq, tri_subAdj_br_eq,
    PostMalcevRing.subAdj_def (PostMalcevRing.subAdj x z) (PostMalcevRing.subAdj y t),
    PostMalcevRing.subAdj_def (PostMalcevRing.subAdj (PostMalcevRing.subAdj x y) z) t,
    PostMalcevRing.subAdj_def (PostMalcevRing.subAdj (PostMalcevRing.subAdj y z) t) x,
    PostMalcevRing.subAdj_def (PostMalcevRing.subAdj (PostMalcevRing.subAdj z t) x) y,
    PostMalcevRing.subAdj_def (PostMalcevRing.subAdj (PostMalcevRing.subAdj t x) y) z]
  rw [tri_subAdj_expand (PostMalcevRing.subAdj x z) y t,
    tri_subAdj_expand (PostMalcevRing.subAdj y t) x z, MalcevRing.lie_skew z x]
  simp only [PostMalcevRing.tri_sub, PostMalcevRing.tri_neg]
  abel

private lemma sagleDefect_subAdj_eq (x y z t : A) :
    sagleDefect (SubAdjacentMalcev.of x) (SubAdjacentMalcev.of y)
        (SubAdjacentMalcev.of z) (SubAdjacentMalcev.of t) =
      SubAdjacentMalcev.of (sagleDefect x y z t) := by
  have hpm1 (a b c d : A) : pm1 a b c d = 0 :=
    sub_eq_zero.mpr (PostMalcevRing.postMalcev_one_eq a b c d)
  have hpm2 (a b c d : A) : pm2 a b c d = 0 :=
    sub_eq_zero.mpr (PostMalcevRing.postMalcev_two_eq a b c d)
  have hpm3 (a b c d : A) : pm3 a b c d = 0 :=
    sub_eq_zero.mpr (PostMalcevRing.postMalcev_three_eq a b c d)
  have hpm4 (a b c d : A) : pm4 a b c d = 0 :=
    sub_eq_zero.mpr (PostMalcevRing.postMalcev_four_eq a b c d)
  have htri : triFourSagle x y z t = 0 := by
    rw [← subAdj_sagle_tri_part]; simp only [hpm4, neg_zero, add_zero, sub_zero]
  have hbr := subAdj_sagle_br_half x y z t
  simp only [hpm2, hpm3, add_zero] at hbr
  have hmix := subAdj_sagle_mix_half x y z t
  simp only [hpm1, htri, add_zero, zero_add] at hmix
  rw [← hbr] at hmix
  apply congrArg (SubAdjacentMalcev.of : A → SubAdjacentMalcev A)
  rw [sagleDefect_apply]; exact hmix.symm

namespace SubAdjacentMalcev

/-- Left additivity of the sub-adjacent Malcev bracket. -/
theorem add_lie (x y z : SubAdjacentMalcev A) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  simp [lie_def]

/-- Right additivity of the sub-adjacent Malcev bracket. -/
theorem lie_add (x y z : SubAdjacentMalcev A) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  simp [lie_def]

/-- Diagonal vanishing of the sub-adjacent Malcev bracket. -/
theorem lie_self (x : SubAdjacentMalcev A) : ⁅x, x⁆ = 0 := by
  simp [lie_def]

/-- Characteristic-free `MalcevRing` structure on `SubAdjacentMalcev A`. -/
instance instMalcevRing : MalcevRing (SubAdjacentMalcev A) where
  toAddCommGroup := instAddCommGroup
  add_lie := add_lie
  lie_add := lie_add
  lie_self := lie_self
  malcev_jacobi x y z := by
    apply sub_eq_zero.mp
    rw [malcevJacobian_sub_eq_sagleDefect add_lie lie_add lie_self x y z]
    have h := sagleDefect_subAdj_eq x.toPost y.toPost z.toPost x.toPost
    simp only [of_toPost] at h
    rw [h, ← malcevJacobian_sub_eq_sagleDefect MalcevRing.add_lie MalcevRing.lie_add
        MalcevRing.lie_self x.toPost y.toPost z.toPost, MalcevRing.malcev_jacobi_eq, sub_self,
      of_zero]

/-- Sagle's identity transfers from `A` to `SubAdjacentMalcev A` in arbitrary characteristic. -/
theorem satisfiesSagle (hA : SatisfiesSagle A) :
    SatisfiesSagle (SubAdjacentMalcev A) := fun x y z t ↦ by
  have h := sagleDefect_subAdj_eq x.toPost y.toPost z.toPost t.toPost
  simp only [of_toPost] at h
  rw [h, hA x.toPost y.toPost z.toPost t.toPost, of_zero]

/-- Characteristic-free `MalcevAlgebra R` structure on `SubAdjacentMalcev A`. -/
instance instMalcevAlgebra {R : Type u} [CommRing R] [PostMalcevAlgebra R A] :
    MalcevAlgebra R (SubAdjacentMalcev A) where
  toModule := instModule
  smul_lie r x y := by simp [lie_def]
  lie_smul r x y := by simp [lie_def]

/-- Every `PostMalcevHom R A B` induces a Malcev homomorphism between sub-adjacent Malcev
algebras `SubAdjacentMalcev A →ₗ⁅R⁆ SubAdjacentMalcev B`. -/
@[expose] def postMalcevHom {R : Type u} {B : Type*} [CommRing R] [PostMalcevRing B]
    [PostMalcevAlgebra R A] [PostMalcevAlgebra R B] (f : PostMalcevHom R A B) :
    MalcevHom R (SubAdjacentMalcev A) (SubAdjacentMalcev B) where
  toFun x := of (f x.toPost)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_lie' _ _ := by simp [lie_def]

@[simp, grind =] theorem postMalcevHom_apply {R : Type u} {B : Type*} [CommRing R]
    [PostMalcevRing B] [PostMalcevAlgebra R A] [PostMalcevAlgebra R B]
    (f : PostMalcevHom R A B) (x : SubAdjacentMalcev A) :
    (postMalcevHom f : SubAdjacentMalcev A → SubAdjacentMalcev B) x = of (f x.toPost) := rfl

/-- Every `PostMalcevEquiv R A B` induces a Malcev equivalence between sub-adjacent Malcev
algebras. -/
@[expose] def postMalcevEquiv {R : Type u} {B : Type*} [CommRing R] [PostMalcevRing B]
    [PostMalcevAlgebra R A] [PostMalcevAlgebra R B] (e : PostMalcevEquiv R A B) :
    MalcevEquiv R (SubAdjacentMalcev A) (SubAdjacentMalcev B) where
  toFun x := of (e x.toPost)
  invFun y := of (e.symm y.toPost)
  left_inv x := by simp
  right_inv y := by simp
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_lie' _ _ := by simp [lie_def]

@[simp, grind =] theorem postMalcevEquiv_apply {R : Type u} {B : Type*} [CommRing R]
    [PostMalcevRing B] [PostMalcevAlgebra R A] [PostMalcevAlgebra R B]
    (e : PostMalcevEquiv R A B) (x : SubAdjacentMalcev A) :
    (postMalcevEquiv e : SubAdjacentMalcev A → SubAdjacentMalcev B) x = of (e x.toPost) := rfl

end SubAdjacentMalcev

/-- Commutation relation between the initial bracket, `tri`, and `subAdj`:
`⁅x, y⁆ + tri x y = tri y x + subAdj x y` and `subAdj x y - ⁅x, y⁆ = tri x y - tri y x`. -/
theorem PostMalcevRing.commSubAdj_eq (x y : A) :
    ⁅x, y⁆ + PostMalcevRing.tri x y = PostMalcevRing.tri y x + PostMalcevRing.subAdj x y ∧
      PostMalcevRing.subAdj x y - ⁅x, y⁆ =
        PostMalcevRing.tri x y - PostMalcevRing.tri y x := by
  simp only [PostMalcevRing.subAdj_def]; constructor <;> abel

/-- If the post-Malcev product `tri` is commutative, the sub-adjacent bracket coincides with the
initial Malcev bracket. -/
theorem PostMalcevRing.subAdj_eq_lie_of_tri_comm (hcomm : ∀ x y : A,
    PostMalcevRing.tri x y = PostMalcevRing.tri y x) (x y : A) :
    PostMalcevRing.subAdj x y = ⁅x, y⁆ := by
  rw [PostMalcevRing.subAdj_def, hcomm x y, sub_self, zero_add]

end SubAdjacentMalcevTheory

/-! ### 2. $A^C$-module Malcev algebra -/

section LeftTriRep

/-- Left post-Malcev multiplication `x ↦ (y ↦ PostMalcevRing.tri x y)` viewed as an action of the
sub-adjacent Malcev algebra `SubAdjacentMalcev A` on `A`. -/
@[expose] def subAdjacentLeftTriRep (R : Type u) (A : Type v) [CommRing R] [PostMalcevRing A]
    [PostMalcevAlgebra R A] : SubAdjacentMalcev A →ₗ[R] Module.End R A where
  toFun x := leftTriRep R A x.toPost
  map_add' x y := LinearMap.ext fun z ↦ PostMalcevRing.add_tri x.toPost y.toPost z
  map_smul' r x := LinearMap.ext fun z ↦ PostMalcevAlgebra.smul_tri r x.toPost z

theorem subAdjacentLeftTriRep_def (R : Type u) (A : Type v) [CommRing R] [PostMalcevRing A]
    [PostMalcevAlgebra R A] (x : SubAdjacentMalcev A) (y : A) :
    subAdjacentLeftTriRep R A x y = PostMalcevRing.tri x.toPost y := rfl

@[simp, grind =] theorem subAdjacentLeftTriRep_apply (R : Type u) (A : Type v) [CommRing R]
    [PostMalcevRing A] [PostMalcevAlgebra R A] (x : SubAdjacentMalcev A) (y : A) :
    subAdjacentLeftTriRep R A x y = PostMalcevRing.tri x.toPost y := rfl

/-- `(A, subAdjacentLeftTriRep R A)` is a `SubAdjacentMalcev A`-module Malcev algebra in arbitrary
characteristic. -/
theorem subAdjacent_isMalcevModuleAlgebra (R : Type u) (A : Type v) [CommRing R] [PostMalcevRing A]
    [PostMalcevAlgebra R A] : IsMalcevModuleAlgebra R (subAdjacentLeftTriRep R A) where
  isMalcevRep := isMalcevRep_iff_apply.mpr fun x y z t ↦ by
    have h := PostMalcevRing.postMalcev_four_eq x.toPost y.toPost z.toPost t
    have hsk : ⁅z, x⁆ = -⁅x, z⁆ := MalcevRing.lie_skew z x
    rw [hsk]
    simp only [subAdjacentLeftTriRep_apply, SubAdjacentMalcev.lie_def, SubAdjacentMalcev.toPost_neg,
      SubAdjacentMalcev.toPost_of, PostMalcevRing.neg_tri, PostMalcevRing.tri_neg] at h ⊢
    exact eq_of_sub_eq_zero (Eq.trans (by abel) (sub_eq_zero.mpr h))
  lie_act_lie x y a b := PostMalcevRing.postMalcev_one_eq x.toPost a y.toPost b
  act_lie_act x y a b := PostMalcevRing.postMalcev_two_eq x.toPost y.toPost a b
  act_lie_inner x a b c := PostMalcevRing.postMalcev_three_eq x.toPost b a c

end LeftTriRep

/-! ### 3. Double-bracket Malcev algebra -/

section DoubleBracket

@[instance_reducible] private def postMalcevAlgebraInt (A : Type v) [PostMalcevRing A] :
    PostMalcevAlgebra ℤ A where
  toModule := inferInstance
  smul_lie a x y := map_zsmul
    (AddMonoidHom.mk ⟨fun u ↦ ⁅u, y⁆, MalcevRing.zero_lie y⟩ fun u v ↦ MalcevRing.add_lie u v y)
    a x
  lie_smul a x y := map_zsmul
    (AddMonoidHom.mk ⟨fun v ↦ ⁅x, v⁆, MalcevRing.lie_zero x⟩ (MalcevRing.lie_add x)) a y
  smul_tri a x y := map_zsmul
    (AddMonoidHom.mk ⟨fun u ↦ PostMalcevRing.tri u y, PostMalcevRing.zero_tri y⟩
      fun u v ↦ PostMalcevRing.add_tri u v y) a x
  tri_smul a x y := map_zsmul
    (AddMonoidHom.mk ⟨PostMalcevRing.tri x, PostMalcevRing.tri_zero x⟩
      (PostMalcevRing.tri_add x)) a y

/-- Double-bracket Malcev algebra `A ⋈ A` with bracket
`⁅(a, x), (b, y)⁆ = ({a, b}, a ▷ y - b ▷ x + ⁅x, y⁆)`. -/
@[expose] def DoubleBracketMalcev (A : Type v) : Type v := A × A

namespace DoubleBracketMalcev

/-- Pairs `(fst, snd)` into `DoubleBracketMalcev A`. -/
@[expose] def mk {A : Type v} (fst snd : A) : DoubleBracketMalcev A := (fst, snd)
/-- First component of `DoubleBracketMalcev A`. -/
@[expose] def fst {A : Type v} (p : DoubleBracketMalcev A) : A := p.1
/-- Second component of `DoubleBracketMalcev A`. -/
@[expose] def snd {A : Type v} (p : DoubleBracketMalcev A) : A := p.2

@[ext] theorem ext {A : Type v} {p q : DoubleBracketMalcev A}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := Prod.ext h1 h2

@[simp] theorem fst_mk {A : Type v} (a b : A) : (mk a b).fst = a := rfl
@[simp] theorem snd_mk {A : Type v} (a b : A) : (mk a b).snd = b := rfl

section Basic

variable {A : Type v} [PostMalcevRing A]

instance instAddCommGroup : AddCommGroup (DoubleBracketMalcev A) :=
  inferInstanceAs (AddCommGroup (A × A))

@[simp] theorem zero_fst : (0 : DoubleBracketMalcev A).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : DoubleBracketMalcev A).snd = 0 := rfl
@[simp] theorem add_fst (p q : DoubleBracketMalcev A) : (p + q).fst = p.fst + q.fst := rfl
@[simp] theorem add_snd (p q : DoubleBracketMalcev A) : (p + q).snd = p.snd + q.snd := rfl
@[simp] theorem neg_fst (p : DoubleBracketMalcev A) : (-p).fst = -p.fst := rfl
@[simp] theorem neg_snd (p : DoubleBracketMalcev A) : (-p).snd = -p.snd := rfl
@[simp] theorem sub_fst (p q : DoubleBracketMalcev A) : (p - q).fst = p.fst - q.fst := rfl
@[simp] theorem sub_snd (p q : DoubleBracketMalcev A) : (p - q).snd = p.snd - q.snd := rfl

/-- Double-bracket product on `DoubleBracketMalcev A`. -/
instance instBracket : Bracket (DoubleBracketMalcev A) (DoubleBracketMalcev A) where
  bracket p q := mk (PostMalcevRing.subAdj p.fst q.fst)
    (PostMalcevRing.tri p.fst q.snd - PostMalcevRing.tri q.fst p.snd + ⁅p.snd, q.snd⁆)

@[simp, grind =] theorem lie_fst (p q : DoubleBracketMalcev A) :
    ⁅p, q⁆.fst = PostMalcevRing.subAdj p.fst q.fst := rfl
@[simp, grind =] theorem lie_snd (p q : DoubleBracketMalcev A) :
    ⁅p, q⁆.snd = PostMalcevRing.tri p.fst q.snd - PostMalcevRing.tri q.fst p.snd +
      ⁅p.snd, q.snd⁆ := rfl

private def toSemidirectEquiv :
    (let _ := postMalcevAlgebraInt A;
      DoubleBracketMalcev A ≃ₗ[ℤ] MalcevSemidirect (subAdjacentLeftTriRep ℤ A) (1 : ℤ)) :=
  let _ := postMalcevAlgebraInt A
  { toFun := fun p ↦ ⟨SubAdjacentMalcev.of p.fst, p.snd⟩
    invFun := fun q ↦ mk q.fst.toPost q.snd
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private lemma toSemidirectEquiv_map_lie (p q : DoubleBracketMalcev A) :
    toSemidirectEquiv ⁅p, q⁆ = ⁅toSemidirectEquiv p, toSemidirectEquiv q⁆ := by
  let _ := postMalcevAlgebraInt A
  ext
  · rfl
  · change PostMalcevRing.tri p.fst q.snd - PostMalcevRing.tri q.fst p.snd + ⁅p.snd, q.snd⁆ =
      PostMalcevRing.tri p.fst q.snd - PostMalcevRing.tri q.fst p.snd + (1 : ℤ) • ⁅p.snd, q.snd⁆
    rw [one_smul]

private lemma doubleBracket_add_lie (p q r : DoubleBracketMalcev A) :
    ⁅p + q, r⁆ = ⁅p, r⁆ + ⁅q, r⁆ := toSemidirectEquiv.injective <| by
  let _ := postMalcevAlgebraInt A
  let _ := MalcevSemidirect.semidirectMalcevRing (subAdjacent_isMalcevModuleAlgebra ℤ A)
  simp only [map_add, toSemidirectEquiv_map_lie]
  exact MalcevSemidirect.add_lie _ _ _

private lemma doubleBracket_lie_add (p q r : DoubleBracketMalcev A) :
    ⁅p, q + r⁆ = ⁅p, q⁆ + ⁅p, r⁆ := toSemidirectEquiv.injective <| by
  let _ := postMalcevAlgebraInt A
  let _ := MalcevSemidirect.semidirectMalcevRing (subAdjacent_isMalcevModuleAlgebra ℤ A)
  simp only [map_add, toSemidirectEquiv_map_lie]
  exact MalcevSemidirect.lie_add _ _ _

private lemma doubleBracket_lie_self (p : DoubleBracketMalcev A) :
    ⁅p, p⁆ = 0 := toSemidirectEquiv.injective <| by
  let _ := postMalcevAlgebraInt A
  let _ := MalcevSemidirect.semidirectMalcevRing (subAdjacent_isMalcevModuleAlgebra ℤ A)
  simp only [map_zero, toSemidirectEquiv_map_lie]
  exact MalcevSemidirect.lie_self _

private lemma doubleBracket_malcev_jacobi (p q r : DoubleBracketMalcev A) :
    ⁅⁅p, q⁆, ⁅p, r⁆⁆ + ⁅⁅q, ⁅p, r⁆⁆, p⁆ + ⁅⁅⁅p, r⁆, p⁆, q⁆ =
      ⁅⁅⁅p, q⁆, r⁆ + ⁅⁅q, r⁆, p⁆ + ⁅⁅r, p⁆, q⁆, p⁆ := toSemidirectEquiv.injective <| by
  let _ := postMalcevAlgebraInt A
  let _ := MalcevSemidirect.semidirectMalcevRing (subAdjacent_isMalcevModuleAlgebra ℤ A)
  have hj := MalcevRing.malcev_jacobi_eq
    (toSemidirectEquiv p) (toSemidirectEquiv q) (toSemidirectEquiv r)
  simpa only [malcevJacobian_apply, map_add, toSemidirectEquiv_map_lie] using hj

/-- Characteristic-free `MalcevRing` structure on `DoubleBracketMalcev A`. -/
instance instMalcevRing : MalcevRing (DoubleBracketMalcev A) where
  toAddCommGroup := instAddCommGroup
  add_lie p q r := by exact doubleBracket_add_lie p q r
  lie_add p q r := by exact doubleBracket_lie_add p q r
  lie_self p := by exact doubleBracket_lie_self p
  malcev_jacobi p q r := by exact doubleBracket_malcev_jacobi p q r

/-- Sagle's identity on `DoubleBracketMalcev A` whenever `SatisfiesSagle A`. -/
theorem satisfiesSagle (hA : SatisfiesSagle A) : SatisfiesSagle (DoubleBracketMalcev A) := by
  intro p₁ p₂ p₃ p₄
  let _ := postMalcevAlgebraInt A
  have hs := MalcevSemidirect.satisfiesSagle_weighted_of_sagle (1 : ℤ)
    (SubAdjacentMalcev.satisfiesSagle hA) hA (subAdjacent_isMalcevModuleAlgebra ℤ A)
    (toSemidirectEquiv p₁) (toSemidirectEquiv p₂)
    (toSemidirectEquiv p₃) (toSemidirectEquiv p₄)
  exact toSemidirectEquiv.injective (by
    simpa only [sagleDefect_apply, map_sub, map_add, map_zero, toSemidirectEquiv_map_lie] using hs)

end Basic

section Algebra

variable {R : Type u} {A : Type v} [CommRing R] [PostMalcevRing A] [PostMalcevAlgebra R A]

instance instModule : Module R (DoubleBracketMalcev A) := inferInstanceAs (Module R (A × A))

@[simp] theorem smul_fst (r : R) (p : DoubleBracketMalcev A) : (r • p).fst = r • p.fst := rfl
@[simp] theorem smul_snd (r : R) (p : DoubleBracketMalcev A) : (r • p).snd = r • p.snd := rfl

/-- Characteristic-free `MalcevAlgebra R` structure on `DoubleBracketMalcev A`. -/
instance instMalcevAlgebra : MalcevAlgebra R (DoubleBracketMalcev A) where
  toModule := instModule
  smul_lie r p q := by ext <;> simp [smul_add, smul_sub]
  lie_smul r p q := by ext <;> simp [smul_add, smul_sub]

end Algebra

end DoubleBracketMalcev

end DoubleBracket

/-! ### 4. Dual post-Malcev algebra -/

section DualPost

/-- Dual post-Malcev algebra wrapper on `A` with bracket `-⁅x, y⁆` and product
`x ▷' y = x ▷ y + ⁅x, y⁆`. -/
@[expose] def DualPostMalcev (A : Type v) : Type v := A

namespace DualPostMalcev

/-- Wraps `x : A` into `DualPostMalcev A`. -/
@[expose] def of {A : Type v} (x : A) : DualPostMalcev A := x
/-- Extracts the underlying element of `A` from `DualPostMalcev A`. -/
@[expose] def toPost {A : Type v} (x : DualPostMalcev A) : A := x

@[simp] theorem toPost_of {A : Type v} (x : A) : toPost (of x) = x := rfl
@[simp] theorem of_toPost {A : Type v} (x : DualPostMalcev A) : of (toPost x) = x := rfl

instance instNonempty {A : Type v} [Nonempty A] : Nonempty (DualPostMalcev A) := ‹Nonempty A›
instance instNontrivial {A : Type v} [Nontrivial A] : Nontrivial (DualPostMalcev A) :=
  ‹Nontrivial A›
instance instAddCommGroup {A : Type v} [AddCommGroup A] : AddCommGroup (DualPostMalcev A) :=
  inferInstanceAs (AddCommGroup A)
instance instModule {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (DualPostMalcev A) := inferInstanceAs (Module R A)

@[simp] theorem of_add {A : Type v} [AddCommGroup A] (x y : A) : of (x + y) = of x + of y := rfl
@[simp] theorem of_sub {A : Type v} [AddCommGroup A] (x y : A) : of (x - y) = of x - of y := rfl
@[simp] theorem of_smul {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A]
    (r : R) (x : A) : of (r • x) = r • of x := rfl
@[simp] theorem toPost_add {A : Type v} [AddCommGroup A] (x y : DualPostMalcev A) :
    toPost (x + y) = toPost x + toPost y := rfl
@[simp] theorem toPost_smul {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A]
    (r : R) (x : DualPostMalcev A) : toPost (r • x) = r • toPost x := rfl

/-- Opposite bracket `-⁅x, y⁆` on `DualPostMalcev A`. -/
instance instBracket {A : Type v} [AddCommGroup A] [Bracket A A] :
    Bracket (DualPostMalcev A) (DualPostMalcev A) := ⟨fun x y ↦ of (-⁅x.toPost, y.toPost⁆)⟩

@[simp, grind =] theorem lie_def {A : Type v} [AddCommGroup A] [Bracket A A]
    (x y : DualPostMalcev A) : ⁅x, y⁆ = of (-⁅x.toPost, y.toPost⁆) := rfl

private def dualTriRep (A : Type v) [PostMalcevRing A] :
    (let _ := postMalcevAlgebraInt A;
      SubAdjacentMalcev A →ₗ[ℤ] Module.End ℤ (ScaledMalcev (-1 : ℤ) A)) :=
  let _ := postMalcevAlgebraInt A
  { toFun := fun a ↦
      ⟨⟨fun x ↦ ScaledMalcev.of (-1)
          (PostMalcevRing.tri a.toPost x.toMalcev + ⁅a.toPost, x.toMalcev⁆),
        fun x y ↦ by simp only [ScaledMalcev.toMalcev_add, PostMalcevRing.tri_add,
          MalcevRing.lie_add, ScaledMalcev.of_add]; abel⟩,
       fun r x ↦ by
        have h1 : PostMalcevRing.tri a.toPost (r • x).toMalcev =
            r • PostMalcevRing.tri a.toPost x.toMalcev :=
          map_zsmul (AddMonoidHom.mk ⟨PostMalcevRing.tri a.toPost, PostMalcevRing.tri_zero _⟩
            (PostMalcevRing.tri_add a.toPost)) r x.toMalcev
        have h2 : ⁅a.toPost, (r • x).toMalcev⁆ = r • ⁅a.toPost, x.toMalcev⁆ :=
          map_zsmul (AddMonoidHom.mk ⟨fun v ↦ ⁅a.toPost, v⁆, MalcevRing.lie_zero _⟩
            (MalcevRing.lie_add a.toPost)) r x.toMalcev
        change ScaledMalcev.of (-1) (PostMalcevRing.tri a.toPost (r • x).toMalcev +
            ⁅a.toPost, (r • x).toMalcev⁆) =
          r • ScaledMalcev.of (-1) (PostMalcevRing.tri a.toPost x.toMalcev + ⁅a.toPost, x.toMalcev⁆)
        rw [h1, h2, ← smul_add]; rfl⟩
    map_add' := fun a b ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, SubAdjacentMalcev.toPost_add,
        PostMalcevRing.add_tri, MalcevRing.add_lie, ScaledMalcev.of_add, LinearMap.add_apply]; abel
    map_smul' := fun r a ↦ LinearMap.ext fun x ↦ by
      have h1 : PostMalcevRing.tri (r • a).toPost x.toMalcev =
          r • PostMalcevRing.tri a.toPost x.toMalcev :=
        map_zsmul (AddMonoidHom.mk ⟨fun u ↦ PostMalcevRing.tri u x.toMalcev,
          PostMalcevRing.zero_tri _⟩ fun u v ↦ PostMalcevRing.add_tri u v x.toMalcev) r a.toPost
      have h2 : ⁅(r • a).toPost, x.toMalcev⁆ = r • ⁅a.toPost, x.toMalcev⁆ :=
        map_zsmul (AddMonoidHom.mk ⟨fun u ↦ ⁅u, x.toMalcev⁆, MalcevRing.zero_lie _⟩
          fun u v ↦ MalcevRing.add_lie u v x.toMalcev) r a.toPost
      change ScaledMalcev.of (-1) (PostMalcevRing.tri (r • a).toPost x.toMalcev +
          ⁅(r • a).toPost, x.toMalcev⁆) =
        r • ScaledMalcev.of (-1) (PostMalcevRing.tri a.toPost x.toMalcev + ⁅a.toPost, x.toMalcev⁆)
      rw [h1, h2, ← smul_add]; rfl }

private lemma dualTriRep_apply (A : Type v) [PostMalcevRing A] (a : SubAdjacentMalcev A)
    (x : ScaledMalcev (-1 : ℤ) A) :
    dualTriRep A a x =
      ScaledMalcev.of (-1) (PostMalcevRing.tri a.toPost x.toMalcev + ⁅a.toPost, x.toMalcev⁆) :=
  rfl

private lemma dual_isMalcevModuleAlgebra {A : Type v} [PostMalcevRing A] (hA : SatisfiesSagle A) :
    let _ := postMalcevAlgebraInt A
    IsMalcevModuleAlgebra ℤ (dualTriRep A) := by
  let _ := postMalcevAlgebraInt A
  let ψ : DoubleBracketMalcev A ≃ₗ[ℤ] MalcevSemidirect (dualTriRep A) (1 : ℤ) :=
    { toFun := fun p ↦ ⟨SubAdjacentMalcev.of p.fst, ScaledMalcev.of (-1) (p.fst - p.snd)⟩
      invFun := fun q ↦ DoubleBracketMalcev.mk q.fst.toPost (q.fst.toPost - q.snd.toMalcev)
      left_inv := fun x ↦ DoubleBracketMalcev.ext rfl (sub_sub_cancel _ _)
      right_inv := fun q ↦ by
        ext
        · rfl
        · change ScaledMalcev.of (-1) (q.fst.toPost - (q.fst.toPost - q.snd.toMalcev)) = q.snd
          simp
      map_add' := fun _ _ ↦ by ext <;> simp [sub_add_sub_comm]
      map_smul' := fun r p ↦ by
        ext
        · rfl
        · change ScaledMalcev.of (-1) ((r • p).fst - (r • p).snd) =
            r • ScaledMalcev.of (-1) (p.fst - p.snd)
          have hf : (r • p).fst = r • p.fst := rfl
          have hs : (r • p).snd = r • p.snd := rfl
          rw [hf, hs, ← smul_sub]; rfl }
  have hml : ∀ p q : DoubleBracketMalcev A, ψ ⁅p, q⁆ = ⁅ψ p, ψ q⁆ := fun p q ↦ by
    ext
    · rfl
    · change ScaledMalcev.of (-1) (PostMalcevRing.subAdj p.fst q.fst -
          (PostMalcevRing.tri p.fst q.snd - PostMalcevRing.tri q.fst p.snd + ⁅p.snd, q.snd⁆)) =
        ScaledMalcev.of (-1) (PostMalcevRing.tri p.fst (q.fst - q.snd) +
            ⁅p.fst, q.fst - q.snd⁆) -
          ScaledMalcev.of (-1) (PostMalcevRing.tri q.fst (p.fst - p.snd) +
            ⁅q.fst, p.fst - p.snd⁆) +
          (1 : ℤ) • ScaledMalcev.of (-1) ((-1 : ℤ) • ⁅p.fst - p.snd, q.fst - q.snd⁆)
      simp only [one_smul, neg_one_smul, ← ScaledMalcev.of_sub, ← ScaledMalcev.of_add]
      apply congrArg (ScaledMalcev.of (-1 : ℤ))
      simp only [PostMalcevRing.subAdj_def, PostMalcevRing.tri_sub, MalcevRing.lie_sub,
        MalcevRing.sub_lie]
      rw [MalcevRing.lie_skew q.fst p.fst, MalcevRing.lie_skew p.snd q.fst]; abel
  have hms : SatisfiesSagle (MalcevSemidirect (dualTriRep A) (1 : ℤ)) := fun p₁ p₂ p₃ p₄ ↦ by
    have hs := congrArg ψ
      (DoubleBracketMalcev.satisfiesSagle hA (ψ.symm p₁) (ψ.symm p₂) (ψ.symm p₃) (ψ.symm p₄))
    simpa only [sagleDefect_apply, map_sub, map_add, map_zero, hml,
      LinearEquiv.apply_symm_apply] using hs
  exact (MalcevSemidirect.satisfiesSagle_iff_and.mp hms).2.2

private lemma dual_subAdj_eq {A : Type v} [PostMalcevRing A] (u v : A) :
    PostMalcevRing.tri u v + ⁅u, v⁆ - (PostMalcevRing.tri v u + ⁅v, u⁆) + -⁅u, v⁆ =
      PostMalcevRing.subAdj u v := by
  rw [PostMalcevRing.subAdj_def, MalcevRing.lie_skew v u]; abel

private lemma dual_postMalcev_axioms {A : Type v} [PostMalcevRing A] (hA : SatisfiesSagle A) :
    (∀ x y z t : A,
      let tr (u v : A) : A := PostMalcevRing.tri u v + ⁅u, v⁆
      let br (u v : A) : A := -⁅u, v⁆
      tr (tr x z - tr z x + br x z) (br y t) =
        tr x (br (tr z y) t) - br (tr z (tr x y)) t - br (tr x (tr z t)) y +
          tr z (br (tr x t) y)) ∧
    (∀ x y z t : A,
      let tr (u v : A) : A := PostMalcevRing.tri u v + ⁅u, v⁆
      let br (u v : A) : A := -⁅u, v⁆
      br (tr x z) (tr y t) =
        br (tr (tr x y - tr y x + br x y) z) t - tr x (br (tr y z) t) + tr y (tr x (br z t)) +
          br (tr y (tr x t)) z) ∧
    (∀ x y z t : A,
      let tr (u v : A) : A := PostMalcevRing.tri u v + ⁅u, v⁆
      let br (u v : A) : A := -⁅u, v⁆
      br (tr x z) (br y t) =
        br (br (tr x y) z) t - tr x (br (br y z) t) - br (tr x (br z t)) y -
          br (br (tr x t) y) z) ∧
    (∀ x y z t : A,
      let tr (u v : A) : A := PostMalcevRing.tri u v + ⁅u, v⁆
      let br (u v : A) : A := -⁅u, v⁆
      tr (tr y z - tr z y + br y z) (tr x t) =
        -tr (tr (tr x y - tr y x + br x y) z - tr z (tr x y - tr y x + br x y) +
          br (tr x y - tr y x + br x y) z) t -
          tr y (tr (tr x z - tr z x + br x z) t) +
          tr x (tr y (tr z t)) - tr z (tr x (tr y t))) := by
  let _ := postMalcevAlgebraInt A
  let hρ := dual_isMalcevModuleAlgebra hA
  refine ⟨fun x y z t ↦ ?_, fun x y z t ↦ ?_, fun x y z t ↦ ?_, fun x y z t ↦ ?_⟩
  · have h := congrArg ScaledMalcev.toMalcev
      (hρ.lie_act_lie (SubAdjacentMalcev.of x) (SubAdjacentMalcev.of z)
        (ScaledMalcev.of (-1 : ℤ) y) (ScaledMalcev.of (-1 : ℤ) t))
    simp only [dualTriRep_apply, ScaledMalcev.lie_def, SubAdjacentMalcev.lie_def,
      SubAdjacentMalcev.toPost_of, ScaledMalcev.toMalcev_of, neg_one_smul,
      ScaledMalcev.toMalcev_add, ScaledMalcev.toMalcev_sub,
      PostMalcevRing.tri_neg, MalcevRing.lie_neg] at h
    simpa only [dual_subAdj_eq, PostMalcevRing.tri_neg, MalcevRing.lie_neg,
      MalcevRing.neg_lie, PostMalcevRing.neg_tri, neg_neg] using h
  · have h := congrArg ScaledMalcev.toMalcev
      (hρ.act_lie_act (SubAdjacentMalcev.of x) (SubAdjacentMalcev.of y)
        (ScaledMalcev.of (-1 : ℤ) z) (ScaledMalcev.of (-1 : ℤ) t))
    simp only [dualTriRep_apply, ScaledMalcev.lie_def, SubAdjacentMalcev.lie_def,
      SubAdjacentMalcev.toPost_of, ScaledMalcev.toMalcev_of, neg_one_smul,
      ScaledMalcev.toMalcev_add, ScaledMalcev.toMalcev_sub,
      PostMalcevRing.tri_neg, MalcevRing.lie_neg] at h
    simpa only [dual_subAdj_eq, PostMalcevRing.tri_neg, MalcevRing.lie_neg,
      MalcevRing.neg_lie, PostMalcevRing.neg_tri, neg_neg] using h
  · have h := congrArg ScaledMalcev.toMalcev
      (hρ.act_lie_inner (SubAdjacentMalcev.of x) (ScaledMalcev.of (-1 : ℤ) z)
        (ScaledMalcev.of (-1 : ℤ) y) (ScaledMalcev.of (-1 : ℤ) t))
    simp only [dualTriRep_apply, ScaledMalcev.lie_def, SubAdjacentMalcev.toPost_of,
      ScaledMalcev.toMalcev_of, neg_one_smul, ScaledMalcev.toMalcev_sub, PostMalcevRing.tri_neg,
      MalcevRing.lie_neg, MalcevRing.neg_lie, neg_neg] at h
    simpa only [PostMalcevRing.tri_neg, MalcevRing.lie_neg, MalcevRing.neg_lie, neg_neg] using h
  · have h := hρ.isMalcevRep.apply_eq (SubAdjacentMalcev.of x)
      (SubAdjacentMalcev.of y) (SubAdjacentMalcev.of z) (ScaledMalcev.of (-1 : ℤ) t)
    rw [MalcevRing.lie_skew (SubAdjacentMalcev.of z) (SubAdjacentMalcev.of x)] at h
    have h' := congrArg ScaledMalcev.toMalcev h
    simp only [dualTriRep_apply, SubAdjacentMalcev.lie_def, SubAdjacentMalcev.toPost_neg,
      SubAdjacentMalcev.toPost_of, ScaledMalcev.toMalcev_of,
      ScaledMalcev.toMalcev_add, ScaledMalcev.toMalcev_sub,
      PostMalcevRing.neg_tri, MalcevRing.neg_lie] at h'
    simp only [dual_subAdj_eq]
    simp only [PostMalcevRing.tri_add, MalcevRing.lie_add, PostMalcevRing.tri_neg,
      MalcevRing.lie_neg] at h' ⊢
    exact eq_of_sub_eq_zero (Eq.trans (by abel) (sub_eq_zero.mpr h'))

/-- Given `SatisfiesSagle A`, `(DualPostMalcev A, -⁅·, ·⁆, tri + ⁅·, ·⁆)` is a post-Malcev ring. -/
@[expose, instance_reducible] def postMalcevRingOfSagle {A : Type v} [PostMalcevRing A]
    (hA : SatisfiesSagle A) : PostMalcevRing (DualPostMalcev A) where
  toAddCommGroup := instAddCommGroup
  add_lie x y z := by
    change of (-⁅(x + y).toPost, z.toPost⁆) =
      of (-⁅x.toPost, z.toPost⁆) + of (-⁅y.toPost, z.toPost⁆)
    rw [← of_add]; apply congrArg of; simp only [toPost_add, MalcevRing.add_lie]; abel
  lie_add x y z := by
    change of (-⁅x.toPost, (y + z).toPost⁆) =
      of (-⁅x.toPost, y.toPost⁆) + of (-⁅x.toPost, z.toPost⁆)
    rw [← of_add]; apply congrArg of; simp only [toPost_add, MalcevRing.lie_add]; abel
  lie_self x := by
    change of (-⁅x.toPost, x.toPost⁆) = 0; rw [MalcevRing.lie_self, neg_zero]; rfl
  malcev_jacobi x y z := by
    have hj := congrArg (fun u ↦ (of (ScaledMalcev.toMalcev u) : DualPostMalcev A))
      (MalcevRing.malcev_jacobi_eq (ScaledMalcev.of (-1 : ℤ) x.toPost)
        (ScaledMalcev.of (-1 : ℤ) y.toPost) (ScaledMalcev.of (-1 : ℤ) z.toPost))
    simpa only [malcevJacobian_apply, lie_def, toPost_of, ScaledMalcev.lie_def,
      ScaledMalcev.toMalcev_add, ScaledMalcev.toMalcev_of, neg_one_smul, ← of_add] using hj
  tri x y := of (PostMalcevRing.tri x.toPost y.toPost + ⁅x.toPost, y.toPost⁆)
  add_tri x y z := by
    change of (PostMalcevRing.tri (x + y).toPost z.toPost + ⁅(x + y).toPost, z.toPost⁆) =
      of (PostMalcevRing.tri x.toPost z.toPost + ⁅x.toPost, z.toPost⁆) +
        of (PostMalcevRing.tri y.toPost z.toPost + ⁅y.toPost, z.toPost⁆)
    rw [← of_add]; apply congrArg of
    simp only [toPost_add, PostMalcevRing.add_tri, MalcevRing.add_lie]; abel
  tri_add x y z := by
    change of (PostMalcevRing.tri x.toPost (y + z).toPost + ⁅x.toPost, (y + z).toPost⁆) =
      of (PostMalcevRing.tri x.toPost y.toPost + ⁅x.toPost, y.toPost⁆) +
        of (PostMalcevRing.tri x.toPost z.toPost + ⁅x.toPost, z.toPost⁆)
    rw [← of_add]; apply congrArg of
    simp only [toPost_add, PostMalcevRing.tri_add, MalcevRing.lie_add]; abel
  postMalcev_one x y z t := by
    exact congrArg of ((dual_postMalcev_axioms hA).1 x.toPost y.toPost z.toPost t.toPost)
  postMalcev_two x y z t := by
    exact congrArg of ((dual_postMalcev_axioms hA).2.1 x.toPost y.toPost z.toPost t.toPost)
  postMalcev_three x y z t := by
    exact congrArg of ((dual_postMalcev_axioms hA).2.2.1 x.toPost y.toPost z.toPost t.toPost)
  postMalcev_four x y z t := by
    exact congrArg of ((dual_postMalcev_axioms hA).2.2.2 x.toPost y.toPost z.toPost t.toPost)

@[simp, grind =] theorem tri_def {A : Type v} [PostMalcevRing A] (hA : SatisfiesSagle A)
    (x y : DualPostMalcev A) :
    @PostMalcevRing.tri (DualPostMalcev A) (postMalcevRingOfSagle hA) x y =
      of (PostMalcevRing.tri x.toPost y.toPost + ⁅x.toPost, y.toPost⁆) := rfl

/-- Dual post-Malcev ring instance when `2` is invertible in `R`. -/
@[expose, instance_reducible]
def postMalcevRing {R : Type u} {A : Type v} [CommRing R] [Invertible (2 : R)]
    [PostMalcevRing A] [PostMalcevAlgebra R A] : PostMalcevRing (DualPostMalcev A) :=
  postMalcevRingOfSagle (MalcevAlgebra.satisfiesSagle_of_invertible_two R)

/-- Dual post-Malcev ring instance when `A` has no additive torsion. -/
@[expose, instance_reducible] def postMalcevRingOfIsAddTorsionFree {A : Type v} [PostMalcevRing A]
    [IsAddTorsionFree A] : PostMalcevRing (DualPostMalcev A) :=
  postMalcevRingOfSagle MalcevRing.satisfiesSagle_of_isAddTorsionFree

/-- Dual post-Malcev `R`-algebra instance given `SatisfiesSagle A`. -/
@[expose, instance_reducible] def postMalcevAlgebraOfSagle {R : Type u} {A : Type v} [CommRing R]
    [PostMalcevRing A] [PostMalcevAlgebra R A] (hA : SatisfiesSagle A) :
    @PostMalcevAlgebra R (DualPostMalcev A) _ (postMalcevRingOfSagle hA) :=
  let _ := postMalcevRingOfSagle hA
  { toModule := inferInstance
    smul_lie := fun r x y ↦ by
      rw [lie_def, lie_def, ← of_smul]; apply congrArg of
      simp only [toPost_smul, MalcevAlgebra.smul_lie, smul_neg]
    lie_smul := fun r x y ↦ by
      rw [lie_def, lie_def, ← of_smul]; apply congrArg of
      simp only [toPost_smul, MalcevAlgebra.lie_smul, smul_neg]
    smul_tri := fun r x y ↦ by
      change of (PostMalcevRing.tri (r • x).toPost y.toPost + ⁅(r • x).toPost, y.toPost⁆) =
        r • of (PostMalcevRing.tri x.toPost y.toPost + ⁅x.toPost, y.toPost⁆)
      rw [← of_smul]; apply congrArg of
      simp [PostMalcevAlgebra.smul_tri, MalcevAlgebra.smul_lie, smul_add]
    tri_smul := fun r x y ↦ by
      change of (PostMalcevRing.tri x.toPost (r • y).toPost + ⁅x.toPost, (r • y).toPost⁆) =
        r • of (PostMalcevRing.tri x.toPost y.toPost + ⁅x.toPost, y.toPost⁆)
      rw [← of_smul]; apply congrArg of
      simp [PostMalcevAlgebra.tri_smul, MalcevAlgebra.lie_smul, smul_add] }

/-- `DualPostMalcev A` shares the same sub-adjacent bracket as `A`:
`subAdj_dual x y = subAdj x y`. -/
theorem subAdj_eq {A : Type v} [PostMalcevRing A] (hA : SatisfiesSagle A)
    (x y : DualPostMalcev A) :
    @PostMalcevRing.subAdj (DualPostMalcev A) (postMalcevRingOfSagle hA) x y =
      of (PostMalcevRing.subAdj x.toPost y.toPost) := by
  let _ := postMalcevRingOfSagle hA
  rw [PostMalcevRing.subAdj_def]
  change of (PostMalcevRing.tri x.toPost y.toPost + ⁅x.toPost, y.toPost⁆) -
      of (PostMalcevRing.tri y.toPost x.toPost + ⁅y.toPost, x.toPost⁆) +
      of (-⁅x.toPost, y.toPost⁆) =
    of (PostMalcevRing.subAdj x.toPost y.toPost)
  rw [← of_sub, ← of_add]
  exact congrArg of (dual_subAdj_eq x.toPost y.toPost)

end DualPostMalcev

end DualPost

end Papers.arxiv_2206_03629
