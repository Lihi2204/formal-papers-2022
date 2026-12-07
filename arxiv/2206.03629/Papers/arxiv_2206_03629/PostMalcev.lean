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

public import PaperLib.Algebra.NonAssociative.RotaBaxter.PostLie
public import Papers.arxiv_2206_03629.PostMalcevDual

/-!
# Post-Malcev Algebras and Constructions from Weighted $\mathcal{O}$-Operators

Formalization under standard Lean axioms of Section 4.2 (post-Malcev algebras, canonical
examples, Malcev-admissible algebras, and constructions from weighted $\mathcal{O}$-operators and
Rota–Baxter operators) of Harrathi, Mabrouk, Ncib, and Silvestrov (`arXiv:2206.03629v1`),
re-exporting Sections 4.1–4.2 from `Papers.arxiv_2206_03629.PostMalcevSemidirect` and
`Papers.arxiv_2206_03629.PostMalcevDual`:

- **Canonical post-Malcev examples**: `PreMalcevAbelianPost`, `PostLieToPostMalcev`,
  `OppTriPostMalcev`.
- **Malcev-admissible algebra**: `AdmissiblePostMalcev`.
- **Post-Malcev algebras from weighted $\mathcal{O}$-operators and Rota–Baxter operators**:
  `WeightedOOpPostMalcev`, `WeightedMalcevOOpHom.postMalcevHom`,
  `WeightedMalcevOOpEquiv.postMalcevEquiv`, `compatiblePostMalcev_iff_exists_invertible_oOp`,
  `RotaBaxterPostMalcev`, `compatiblePostMalcevOfInvertibleRotaBaxter`, and concrete split-octonion
  counterexamples witnessing the corrected morphism orientation and weight factor.

## Source correspondence

- `main.tex`:
  - Section 4.1 (Propositions 4.1–4.5, Corollary 4.1): re-exported via
    `Papers.arxiv_2206_03629.PostMalcevSemidirect`
  - Section 4.2, Example 4.3 — `PreMalcevAbelianPost`, `PostLieToPostMalcev`, `OppTriPostMalcev`
  - Section 4.2, Proposition 4.6, Remark 4.1, Propositions 4.7–4.8, Theorem 4.1: re-exported via
    `Papers.arxiv_2206_03629.PostMalcevDual`
  - Section 4.2, Corollary 4.2 — `AdmissiblePostMalcev`
  - Section 4.2, Theorem 4.2 (Eq. (4.16)), Propositions 4.9–4.10, Corollary 4.3 —
    `WeightedOOpPostMalcev`, `WeightedMalcevOOpHom.postMalcevHom`,
    `compatiblePostMalcev_iff_exists_invertible_oOp`, `RotaBaxterPostMalcev`,
    `compatiblePostMalcevOfInvertibleRotaBaxter`
-/

public section

namespace Papers.arxiv_2206_03629

universe u v

/-! ### 1. Canonical examples of post-Malcev algebras -/

section PostMalcevExamples

/-- Canonical post-Malcev wrapper on a pre-Malcev algebra `A` with zero initial Malcev bracket
and `tri x y = PreMalcevRing.tri x y`. -/
@[expose] def PreMalcevAbelianPost (A : Type v) : Type v := A

namespace PreMalcevAbelianPost

/-- Wraps `x : A` into `PreMalcevAbelianPost A`. -/
@[expose] def of {A : Type v} (x : A) : PreMalcevAbelianPost A := x
/-- Extracts the underlying element of `A` from `PreMalcevAbelianPost A`. -/
@[expose] def toPreMalcev {A : Type v} (x : PreMalcevAbelianPost A) : A := x

@[simp] theorem toPreMalcev_of {A : Type v} (x : A) : toPreMalcev (of x) = x := rfl
@[simp] theorem of_toPreMalcev {A : Type v} (x : PreMalcevAbelianPost A) :
    of (toPreMalcev x) = x := rfl

instance instNonempty {A : Type v} [Nonempty A] : Nonempty (PreMalcevAbelianPost A) := ‹Nonempty A›
instance instNontrivial {A : Type v} [Nontrivial A] : Nontrivial (PreMalcevAbelianPost A) :=
  ‹Nontrivial A›
instance instAddCommGroup {A : Type v} [AddCommGroup A] : AddCommGroup (PreMalcevAbelianPost A) :=
  inferInstanceAs (AddCommGroup A)
instance instModule {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (PreMalcevAbelianPost A) := inferInstanceAs (Module R A)

@[simp] theorem of_zero {A : Type v} [AddCommGroup A] : of (0 : A) = 0 := rfl
@[simp] theorem toPreMalcev_zero {A : Type v} [AddCommGroup A] :
    toPreMalcev (0 : PreMalcevAbelianPost A) = 0 := rfl
@[simp] theorem of_add {A : Type v} [AddCommGroup A] (x y : A) : of (x + y) = of x + of y := rfl
@[simp] theorem of_sub {A : Type v} [AddCommGroup A] (x y : A) : of (x - y) = of x - of y := rfl
@[simp] theorem of_neg {A : Type v} [AddCommGroup A] (x : A) : of (-x) = -of x := rfl
@[simp] theorem toPreMalcev_add {A : Type v} [AddCommGroup A] (x y : PreMalcevAbelianPost A) :
    toPreMalcev (x + y) = toPreMalcev x + toPreMalcev y := rfl
@[simp] theorem toPreMalcev_smul {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A]
    [Module R A] (r : R) (x : PreMalcevAbelianPost A) :
    toPreMalcev (r • x) = r • toPreMalcev x := rfl

/-- Zero Malcev bracket on `PreMalcevAbelianPost A`. -/
instance instBracket {A : Type v} [AddCommGroup A] :
    Bracket (PreMalcevAbelianPost A) (PreMalcevAbelianPost A) := ⟨fun _ _ ↦ 0⟩

@[simp, grind =] theorem lie_eq_zero {A : Type v} [AddCommGroup A]
    (x y : PreMalcevAbelianPost A) : ⁅x, y⁆ = 0 := rfl

/-- Any pre-Malcev ring with abelian bracket forms a post-Malcev ring. -/
instance instPostMalcevRing {A : Type v} [PreMalcevRing A] :
    PostMalcevRing (PreMalcevAbelianPost A) where
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  malcev_jacobi _ _ _ := by simp [malcevJacobian_apply]
  tri x y := of (PreMalcevRing.tri x.toPreMalcev y.toPreMalcev)
  add_tri x y z := congrArg of (PreMalcevRing.add_tri x.toPreMalcev y.toPreMalcev z.toPreMalcev)
  tri_add x y z := congrArg of (PreMalcevRing.tri_add x.toPreMalcev y.toPreMalcev z.toPreMalcev)
  postMalcev_one _ _ _ _ := by simp
  postMalcev_two _ _ _ _ := by simp
  postMalcev_three _ _ _ _ := by simp
  postMalcev_four x y z t := by
    simp only [lie_eq_zero, add_zero, ← of_sub, ← of_add, ← of_neg]
    apply congrArg (of : A → PreMalcevAbelianPost A)
    have h := PreMalcevRing.preMalcev_eq x.toPreMalcev y.toPreMalcev z.toPreMalcev t.toPreMalcev
    simp only [PreMalcevRing.preComm_def] at h
    exact eq_of_sub_eq_zero (Eq.trans (by abel) h)

@[simp, grind =] theorem tri_def {A : Type v} [PreMalcevRing A] (x y : PreMalcevAbelianPost A) :
    PostMalcevRing.tri x y = of (PreMalcevRing.tri x.toPreMalcev y.toPreMalcev) := rfl

@[simp, grind =] theorem subAdj_eq_preComm {A : Type v} [PreMalcevRing A]
    (x y : PreMalcevAbelianPost A) :
    PostMalcevRing.subAdj x y = of (PreMalcevRing.preComm x.toPreMalcev y.toPreMalcev) := by
  simp [PostMalcevRing.subAdj_def, PreMalcevRing.preComm_def]

/-- Any pre-Malcev `R`-algebra with zero bracket is a post-Malcev `R`-algebra. -/
instance instPostMalcevAlgebra {R : Type u} {A : Type v} [CommRing R] [PreMalcevRing A]
    [PreMalcevAlgebra R A] : PostMalcevAlgebra R (PreMalcevAbelianPost A) where
  toModule := instModule
  smul_lie _ _ _ := by simp
  lie_smul _ _ _ := by simp
  smul_tri r x y := congrArg of (PreMalcevAlgebra.smul_tri r x.toPreMalcev y.toPreMalcev)
  tri_smul r x y := congrArg of (PreMalcevAlgebra.tri_smul r x.toPreMalcev y.toPreMalcev)

end PreMalcevAbelianPost

/-- Canonical post-Malcev wrapper on a post-Lie algebra `L` with its Lie bracket and product
`tri x y = PostLieRing.tri x y`. -/
@[expose] def PostLieToPostMalcev (L : Type v) : Type v := L

namespace PostLieToPostMalcev

/-- Wraps `x : L` into `PostLieToPostMalcev L`. -/
@[expose] def of {L : Type v} (x : L) : PostLieToPostMalcev L := x
/-- Extracts the underlying element of `L` from `PostLieToPostMalcev L`. -/
@[expose] def toPostLie {L : Type v} (x : PostLieToPostMalcev L) : L := x

@[simp] theorem toPostLie_of {L : Type v} (x : L) : toPostLie (of x) = x := rfl
@[simp] theorem of_toPostLie {L : Type v} (x : PostLieToPostMalcev L) :
    of (toPostLie x) = x := rfl

instance instNonempty {L : Type v} [Nonempty L] : Nonempty (PostLieToPostMalcev L) := ‹Nonempty L›
instance instNontrivial {L : Type v} [Nontrivial L] : Nontrivial (PostLieToPostMalcev L) :=
  ‹Nontrivial L›
instance instAddCommGroup {L : Type v} [AddCommGroup L] : AddCommGroup (PostLieToPostMalcev L) :=
  inferInstanceAs (AddCommGroup L)
instance instModule {R : Type u} {L : Type v} [Semiring R] [AddCommGroup L] [Module R L] :
    Module R (PostLieToPostMalcev L) := inferInstanceAs (Module R L)
instance instBracket {L : Type v} [Bracket L L] :
    Bracket (PostLieToPostMalcev L) (PostLieToPostMalcev L) :=
  ⟨fun x y ↦ of ⁅x.toPostLie, y.toPostLie⁆⟩

@[simp, grind =] theorem toPostLie_lie {L : Type v} [Bracket L L] (x y : PostLieToPostMalcev L) :
    toPostLie ⁅x, y⁆ = ⁅x.toPostLie, y.toPostLie⁆ := rfl
@[simp] theorem toPostLie_add {L : Type v} [AddCommGroup L] (x y : PostLieToPostMalcev L) :
    toPostLie (x + y) = toPostLie x + toPostLie y := rfl
@[simp] theorem toPostLie_smul {R : Type u} {L : Type v} [Semiring R] [AddCommGroup L] [Module R L]
    (r : R) (x : PostLieToPostMalcev L) : toPostLie (r • x) = r • toPostLie x := rfl

private lemma postLie_sub_tri_eq {L : Type v} [PostLieRing L] (x y z : L) :
    PostLieRing.tri (PostLieRing.tri x y - PostLieRing.tri y x + ⁅x, y⁆) z =
      PostLieRing.tri x (PostLieRing.tri y z) - PostLieRing.tri y (PostLieRing.tri x z) := by
  rw [PostLieRing.add_tri, PostLieRing.sub_tri, PostLieRing.lie_tri]; abel

private lemma lie_jacobi_cyc {L : Type v} [LieRing L] (x y z : L) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  have h := leibniz_lie x y z
  rw [← lie_skew x ⁅y, z⁆, ← lie_skew x z, lie_neg, ← lie_skew y ⁅z, x⁆] at h
  exact eq_of_sub_eq_zero (Eq.trans (by abel) (sub_eq_zero.mpr h.symm))

/-- Every post-Lie ring is a post-Malcev ring (characteristic-free). -/
instance instPostMalcevRing {L : Type v} [PostLieRing L] :
    PostMalcevRing (PostLieToPostMalcev L) :=
  let m := LieRing.toMalcevRing L
  { add_lie := fun x y z ↦ congrArg of (m.add_lie x.toPostLie y.toPostLie z.toPostLie)
    lie_add := fun x y z ↦ congrArg of (m.lie_add x.toPostLie y.toPostLie z.toPostLie)
    lie_self := fun x ↦ congrArg of (m.lie_self x.toPostLie)
    malcev_jacobi := fun x y z ↦
      congrArg of (m.malcev_jacobi x.toPostLie y.toPostLie z.toPostLie)
    tri := fun x y ↦ of (PostLieRing.tri x.toPostLie y.toPostLie)
    add_tri := fun x y z ↦ congrArg of (PostLieRing.add_tri x.toPostLie y.toPostLie z.toPostLie)
    tri_add := fun x y z ↦ congrArg of (PostLieRing.tri_add x.toPostLie y.toPostLie z.toPostLie)
    postMalcev_one := fun x y z t ↦ congrArg of <| by
      let a := x.toPostLie; let b := y.toPostLie; let c := z.toPostLie; let d := t.toPostLie
      change PostLieRing.tri (PostLieRing.tri a c - PostLieRing.tri c a + ⁅a, c⁆) ⁅b, d⁆ =
        PostLieRing.tri a ⁅PostLieRing.tri c b, d⁆ -
          ⁅PostLieRing.tri c (PostLieRing.tri a b), d⁆ -
          ⁅PostLieRing.tri a (PostLieRing.tri c d), b⁆ +
          PostLieRing.tri c ⁅PostLieRing.tri a d, b⁆
      rw [postLie_sub_tri_eq]; simp only [PostLieRing.tri_lie, PostLieRing.tri_add]
      rw [← lie_skew b (PostLieRing.tri a (PostLieRing.tri c d)),
        ← lie_skew b (PostLieRing.tri c (PostLieRing.tri a d)),
        ← lie_skew (PostLieRing.tri a d) (PostLieRing.tri c b)]; abel
    postMalcev_two := fun x y z t ↦ congrArg of <| by
      let a := x.toPostLie; let b := y.toPostLie; let c := z.toPostLie; let d := t.toPostLie
      change ⁅PostLieRing.tri a c, PostLieRing.tri b d⁆ =
        ⁅PostLieRing.tri (PostLieRing.tri a b - PostLieRing.tri b a + ⁅a, b⁆) c, d⁆ -
          PostLieRing.tri a ⁅PostLieRing.tri b c, d⁆ +
          PostLieRing.tri b (PostLieRing.tri a ⁅c, d⁆) +
          ⁅PostLieRing.tri b (PostLieRing.tri a d), c⁆
      rw [postLie_sub_tri_eq, sub_lie]; simp only [PostLieRing.tri_lie, PostLieRing.tri_add]
      rw [← lie_skew c (PostLieRing.tri b (PostLieRing.tri a d))]; abel
    postMalcev_three := fun x y z t ↦ congrArg of <| by
      let a := x.toPostLie; let b := y.toPostLie; let c := z.toPostLie; let d := t.toPostLie
      change ⁅PostLieRing.tri a c, ⁅b, d⁆⁆ =
        ⁅⁅PostLieRing.tri a b, c⁆, d⁆ - PostLieRing.tri a ⁅⁅b, c⁆, d⁆ -
          ⁅PostLieRing.tri a ⁅c, d⁆, b⁆ - ⁅⁅PostLieRing.tri a d, b⁆, c⁆
      simp only [PostLieRing.tri_lie, add_lie]
      have h1 := lie_jacobi_cyc (PostLieRing.tri a c) b d
      have h2 := lie_jacobi_cyc b c (PostLieRing.tri a d)
      rw [← lie_skew (PostLieRing.tri a c) ⁅b, d⁆, ← lie_skew b (PostLieRing.tri a c)]
      rw [← lie_skew d (PostLieRing.tri a c)] at h1
      simp only [neg_lie] at h1 ⊢
      have h0 := congrArg₂ (· - ·) h2 h1
      rw [sub_zero] at h0
      exact eq_of_sub_eq_zero (Eq.trans (by abel) h0)
    postMalcev_four := fun x y z t ↦ congrArg of <| by
      let a := x.toPostLie; let b := y.toPostLie; let c := z.toPostLie; let d := t.toPostLie
      change PostLieRing.tri (PostLieRing.tri b c - PostLieRing.tri c b + ⁅b, c⁆)
          (PostLieRing.tri a d) =
        -PostLieRing.tri (PostLieRing.tri (PostLieRing.tri a b - PostLieRing.tri b a + ⁅a, b⁆) c -
            PostLieRing.tri c (PostLieRing.tri a b - PostLieRing.tri b a + ⁅a, b⁆) +
            ⁅PostLieRing.tri a b - PostLieRing.tri b a + ⁅a, b⁆, c⁆) d -
          PostLieRing.tri b (PostLieRing.tri
            (PostLieRing.tri a c - PostLieRing.tri c a + ⁅a, c⁆) d) +
          PostLieRing.tri a (PostLieRing.tri b (PostLieRing.tri c d)) -
          PostLieRing.tri c (PostLieRing.tri a (PostLieRing.tri b d))
      simp only [PostLieRing.add_tri, PostLieRing.sub_tri, PostLieRing.lie_tri,
        PostLieRing.tri_add, PostLieRing.tri_sub]; abel }

@[simp, grind =] theorem tri_def {L : Type v} [PostLieRing L] (x y : PostLieToPostMalcev L) :
    PostMalcevRing.tri x y = of (PostLieRing.tri x.toPostLie y.toPostLie) := rfl

/-- Every post-Lie `R`-algebra is a post-Malcev `R`-algebra. -/
instance instPostMalcevAlgebra {R : Type u} {L : Type v} [CommRing R] [PostLieRing L]
    [PostLieAlgebra R L] : PostMalcevAlgebra R (PostLieToPostMalcev L) where
  toModule := instModule
  smul_lie r x y := congrArg of <| by
    let _ := LieRing.toMalcevRing L; let _ := LieAlgebra.toMalcevAlgebra R L
    exact MalcevAlgebra.smul_lie r x.toPostLie y.toPostLie
  lie_smul r x y := congrArg of <| by
    let _ := LieRing.toMalcevRing L; let _ := LieAlgebra.toMalcevAlgebra R L
    exact MalcevAlgebra.lie_smul r x.toPostLie y.toPostLie
  smul_tri r x y := congrArg of (PostLieAlgebra.smul_tri r x.toPostLie y.toPostLie)
  tri_smul r x y := congrArg of (PostLieAlgebra.tri_smul r x.toPostLie y.toPostLie)

end PostLieToPostMalcev

/-- Canonical post-Malcev wrapper on any Malcev algebra `A` satisfying Sagle's identity, with
initial bracket `⁅x, y⁆` and opposite product `x ▷ y = ⁅y, x⁆`. -/
@[expose] def OppTriPostMalcev (A : Type v) : Type v := A

namespace OppTriPostMalcev

/-- Wraps `x : A` into `OppTriPostMalcev A`. -/
@[expose] def of {A : Type v} (x : A) : OppTriPostMalcev A := x
/-- Extracts the underlying element of `A` from `OppTriPostMalcev A`. -/
@[expose] def toMalcev {A : Type v} (x : OppTriPostMalcev A) : A := x

@[simp] theorem toMalcev_of {A : Type v} (x : A) : toMalcev (of x) = x := rfl
@[simp] theorem of_toMalcev {A : Type v} (x : OppTriPostMalcev A) : of (toMalcev x) = x := rfl

instance instNonempty {A : Type v} [Nonempty A] : Nonempty (OppTriPostMalcev A) := ‹Nonempty A›
instance instNontrivial {A : Type v} [Nontrivial A] : Nontrivial (OppTriPostMalcev A) :=
  ‹Nontrivial A›
instance instAddCommGroup {A : Type v} [AddCommGroup A] : AddCommGroup (OppTriPostMalcev A) :=
  inferInstanceAs (AddCommGroup A)
instance instModule {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (OppTriPostMalcev A) := inferInstanceAs (Module R A)
instance instBracket {A : Type v} [Bracket A A] :
    Bracket (OppTriPostMalcev A) (OppTriPostMalcev A) := ⟨fun x y ↦ of ⁅x.toMalcev, y.toMalcev⁆⟩

@[simp, grind =] theorem toMalcev_lie {A : Type v} [Bracket A A] (x y : OppTriPostMalcev A) :
    toMalcev ⁅x, y⁆ = ⁅x.toMalcev, y.toMalcev⁆ := rfl
@[simp] theorem toMalcev_add {A : Type v} [AddCommGroup A] (x y : OppTriPostMalcev A) :
    toMalcev (x + y) = toMalcev x + toMalcev y := rfl
@[simp] theorem toMalcev_smul {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A]
    (r : R) (x : OppTriPostMalcev A) : toMalcev (r • x) = r • toMalcev x := rfl

private lemma oppTri_postMalcev_axioms {A : Type v} [MalcevRing A] (hA : SatisfiesSagle A) :
    (∀ a b c d : A, ⁅⁅b, d⁆, ⁅c, a⁆ - ⁅a, c⁆ + ⁅a, c⁆⁆ =
      ⁅⁅⁅b, c⁆, d⁆, a⁆ - ⁅⁅⁅b, a⁆, c⁆, d⁆ - ⁅⁅⁅d, c⁆, a⁆, b⁆ + ⁅⁅⁅d, a⁆, b⁆, c⁆) ∧
    (∀ a b c d : A, ⁅⁅c, a⁆, ⁅d, b⁆⁆ =
      ⁅⁅c, ⁅b, a⁆ - ⁅a, b⁆ + ⁅a, b⁆⁆, d⁆ - ⁅⁅⁅c, b⁆, d⁆, a⁆ + ⁅⁅⁅c, d⁆, a⁆, b⁆ +
        ⁅⁅⁅d, a⁆, b⁆, c⁆) ∧
    (∀ a b c d : A, ⁅⁅c, a⁆, ⁅b, d⁆⁆ =
      ⁅⁅⁅b, a⁆, c⁆, d⁆ - ⁅⁅⁅b, c⁆, d⁆, a⁆ - ⁅⁅⁅c, d⁆, a⁆, b⁆ - ⁅⁅⁅d, a⁆, b⁆, c⁆) ∧
    (∀ a b c d : A, ⁅⁅d, a⁆, ⁅c, b⁆ - ⁅b, c⁆ + ⁅b, c⁆⁆ =
      -⁅d, ⁅c, ⁅b, a⁆ - ⁅a, b⁆ + ⁅a, b⁆⁆ - ⁅⁅b, a⁆ - ⁅a, b⁆ + ⁅a, b⁆, c⁆ +
          ⁅⁅b, a⁆ - ⁅a, b⁆ + ⁅a, b⁆, c⁆⁆ -
        ⁅⁅d, ⁅c, a⁆ - ⁅a, c⁆ + ⁅a, c⁆⁆, b⁆ + ⁅⁅⁅d, c⁆, b⁆, a⁆ - ⁅⁅⁅d, b⁆, a⁆, c⁆) := by
  let hρ : IsMalcevModuleAlgebra ℤ (adRep ℤ A) := adRep_isMalcevModuleAlgebra_of_sagle hA
  refine ⟨fun a b c d ↦ ?_, fun a b c d ↦ ?_, fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩
  · have h := hρ.lie_act_lie a c b d; simp only [adRep_apply] at h
    have hs₁ : ⁅c, a⁆ - ⁅a, c⁆ + ⁅a, c⁆ = ⁅c, a⁆ := by abel
    rw [hs₁, MalcevRing.lie_skew ⁅b, d⁆ ⁅c, a⁆, MalcevRing.lie_skew c a,
      MalcevRing.lie_skew ⁅⁅b, c⁆, d⁆ a, MalcevRing.lie_skew b c, MalcevRing.lie_skew b a,
      MalcevRing.lie_skew d c, MalcevRing.lie_skew ⁅⁅d, a⁆, b⁆ c, MalcevRing.lie_skew d a]
    simp only [MalcevRing.neg_lie, MalcevRing.lie_neg, neg_neg]
    rw [MalcevRing.lie_skew ⁅a, b⁆ c, MalcevRing.lie_skew ⁅c, d⁆ a]
    simp only [MalcevRing.neg_lie, neg_neg, h]
  · have h := hρ.act_lie_act a b c d; simp only [adRep_apply] at h
    have hs₁ : ⁅b, a⁆ - ⁅a, b⁆ + ⁅a, b⁆ = ⁅b, a⁆ := by abel
    rw [hs₁, MalcevRing.lie_skew c a, MalcevRing.lie_skew d b, MalcevRing.lie_skew b a,
      MalcevRing.lie_skew ⁅⁅c, b⁆, d⁆ a, MalcevRing.lie_skew c b,
      MalcevRing.lie_skew ⁅⁅c, d⁆, a⁆ b, MalcevRing.lie_skew d a]
    simp only [MalcevRing.neg_lie, MalcevRing.lie_neg, neg_neg]
    rw [MalcevRing.lie_skew c ⁅a, b⁆, MalcevRing.lie_skew ⁅c, d⁆ a, MalcevRing.lie_skew ⁅a, d⁆ b]
    simp only [MalcevRing.neg_lie, MalcevRing.lie_neg, neg_neg, h]
  · have h := congrArg Neg.neg (hρ.act_lie_inner a c b d); simp only [adRep_apply] at h
    rw [MalcevRing.lie_skew c a, MalcevRing.lie_skew b a, MalcevRing.lie_skew ⁅⁅b, c⁆, d⁆ a,
      MalcevRing.lie_skew ⁅c, d⁆ a, MalcevRing.lie_skew d a]
    simp only [MalcevRing.neg_lie, h]; abel
  · have h := hρ.isMalcevRep.apply_eq a b c d; simp only [adRep_apply] at h
    have hs₁ : ⁅c, b⁆ - ⁅b, c⁆ + ⁅b, c⁆ = ⁅c, b⁆ := by abel
    have hs₂ : ⁅b, a⁆ - ⁅a, b⁆ + ⁅a, b⁆ = ⁅b, a⁆ := by abel
    have hs₃ : ⁅c, a⁆ - ⁅a, c⁆ + ⁅a, c⁆ = ⁅c, a⁆ := by abel
    rw [hs₁, hs₂, hs₃]
    have hs₄ : ⁅c, ⁅b, a⁆⁆ - ⁅⁅b, a⁆, c⁆ + ⁅⁅b, a⁆, c⁆ = ⁅c, ⁅b, a⁆⁆ := by abel
    rw [hs₄, MalcevRing.lie_skew d a, MalcevRing.lie_skew c b, MalcevRing.lie_skew b a,
      MalcevRing.lie_skew d c, MalcevRing.lie_skew d b]
    simp only [MalcevRing.neg_lie, MalcevRing.lie_neg, neg_neg]
    rw [MalcevRing.lie_skew d ⁅c, ⁅a, b⁆⁆, MalcevRing.lie_skew c ⁅a, b⁆,
      MalcevRing.lie_skew d ⁅c, a⁆, MalcevRing.lie_skew ⁅c, d⁆ b, MalcevRing.lie_skew ⁅b, d⁆ a]
    simp only [MalcevRing.neg_lie, neg_neg]
    rw [MalcevRing.lie_skew ⁅a, d⁆ ⁅b, c⁆, MalcevRing.lie_skew ⁅b, ⁅c, d⁆⁆ a,
      MalcevRing.lie_skew ⁅a, ⁅b, d⁆⁆ c, MalcevRing.lie_skew ⁅⁅c, a⁆, d⁆ b, neg_neg, h]; abel

/-- Given `SatisfiesSagle A`, `(A, ⁅·, ·⁆, (x, y) ↦ ⁅y, x⁆)` is a post-Malcev ring. -/
@[expose, instance_reducible] def postMalcevRingOfSagle {A : Type v} [MalcevRing A]
    (hA : SatisfiesSagle A) : PostMalcevRing (OppTriPostMalcev A) where
  add_lie x y z := congrArg of (MalcevRing.add_lie x.toMalcev y.toMalcev z.toMalcev)
  lie_add x y z := congrArg of (MalcevRing.lie_add x.toMalcev y.toMalcev z.toMalcev)
  lie_self x := congrArg of (MalcevRing.lie_self x.toMalcev)
  malcev_jacobi x y z := congrArg of (MalcevRing.malcev_jacobi x.toMalcev y.toMalcev z.toMalcev)
  tri x y := of ⁅y.toMalcev, x.toMalcev⁆
  add_tri x y z := congrArg of (MalcevRing.lie_add z.toMalcev x.toMalcev y.toMalcev)
  tri_add x y z := congrArg of (MalcevRing.add_lie y.toMalcev z.toMalcev x.toMalcev)
  postMalcev_one x y z t := by
    exact congrArg of ((oppTri_postMalcev_axioms hA).1 x.toMalcev y.toMalcev z.toMalcev t.toMalcev)
  postMalcev_two x y z t := by
    exact congrArg of
      ((oppTri_postMalcev_axioms hA).2.1 x.toMalcev y.toMalcev z.toMalcev t.toMalcev)
  postMalcev_three x y z t := by
    exact congrArg of
      ((oppTri_postMalcev_axioms hA).2.2.1 x.toMalcev y.toMalcev z.toMalcev t.toMalcev)
  postMalcev_four x y z t := by
    exact congrArg of
      ((oppTri_postMalcev_axioms hA).2.2.2 x.toMalcev y.toMalcev z.toMalcev t.toMalcev)

@[simp, grind =] theorem tri_def {A : Type v} [MalcevRing A] (hA : SatisfiesSagle A)
    (x y : OppTriPostMalcev A) :
    @PostMalcevRing.tri (OppTriPostMalcev A) (postMalcevRingOfSagle hA) x y =
      of ⁅y.toMalcev, x.toMalcev⁆ := rfl

/-- Given `SatisfiesSagle A`, `(A, ⁅·, ·⁆, (x, y) ↦ ⁅y, x⁆)` is a post-Malcev `R`-algebra. -/
@[expose, instance_reducible] def postMalcevAlgebraOfSagle {R : Type u} {A : Type v} [CommRing R]
    [MalcevRing A] [MalcevAlgebra R A] (hA : SatisfiesSagle A) :
    @PostMalcevAlgebra R (OppTriPostMalcev A) _ (postMalcevRingOfSagle hA) :=
  let _ := postMalcevRingOfSagle hA
  { toModule := inferInstance
    smul_lie := fun r x y ↦ congrArg of (MalcevAlgebra.smul_lie r x.toMalcev y.toMalcev)
    lie_smul := fun r x y ↦ congrArg of (MalcevAlgebra.lie_smul r x.toMalcev y.toMalcev)
    smul_tri := fun r x y ↦ congrArg of (MalcevAlgebra.lie_smul r y.toMalcev x.toMalcev)
    tri_smul := fun r x y ↦ congrArg of (MalcevAlgebra.smul_lie r y.toMalcev x.toMalcev) }

end OppTriPostMalcev

end PostMalcevExamples

/-! ### 2. Malcev-admissible algebra -/

section AdmissibleSection

/-- Malcev-admissible product wrapper on a post-Malcev `R`-algebra `A` when `2` is invertible in
`R`, equipped with `x * y = x ▷ y + ⅟2 • ⁅x, y⁆`. -/
@[expose] def AdmissiblePostMalcev (_R : Type u) (A : Type v) : Type v := A

namespace AdmissiblePostMalcev

variable {R : Type u} {A : Type v}

/-- Wraps `x : A` into `AdmissiblePostMalcev R A`. -/
@[expose] def of (x : A) : AdmissiblePostMalcev R A := x
/-- Extracts the underlying element of `A` from `AdmissiblePostMalcev R A`. -/
@[expose] def toPost (x : AdmissiblePostMalcev R A) : A := x

@[simp] theorem toPost_of (x : A) : toPost (of x : AdmissiblePostMalcev R A) = x := rfl
@[simp] theorem of_toPost (x : AdmissiblePostMalcev R A) : of (toPost x) = x := rfl

instance instNonempty [Nonempty A] : Nonempty (AdmissiblePostMalcev R A) := ‹Nonempty A›
instance instNontrivial [Nontrivial A] : Nontrivial (AdmissiblePostMalcev R A) := ‹Nontrivial A›
instance instAddCommGroup [AddCommGroup A] : AddCommGroup (AdmissiblePostMalcev R A) :=
  inferInstanceAs (AddCommGroup A)
instance instModule [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (AdmissiblePostMalcev R A) := inferInstanceAs (Module R A)

@[simp] theorem of_add [AddCommGroup A] (x y : A) :
    (of (x + y) : AdmissiblePostMalcev R A) = of x + of y := rfl
@[simp] theorem toPost_add [AddCommGroup A] (x y : AdmissiblePostMalcev R A) :
    toPost (x + y) = toPost x + toPost y := rfl
@[simp] theorem toPost_sub [AddCommGroup A] (x y : AdmissiblePostMalcev R A) :
    toPost (x - y) = toPost x - toPost y := rfl
@[simp] theorem of_smul [Semiring R] [AddCommGroup A] [Module R A] (r : R) (x : A) :
    (of (r • x) : AdmissiblePostMalcev R A) = r • of x := rfl
@[simp] theorem toPost_smul [Semiring R] [AddCommGroup A] [Module R A]
    (r : R) (x : AdmissiblePostMalcev R A) : toPost (r • x) = r • toPost x := rfl

variable [CommRing R] [Invertible (2 : R)] [PostMalcevRing A] [PostMalcevAlgebra R A]

/-- Non-unital nonassociative ring structure on `AdmissiblePostMalcev R A` with multiplication
`x * y = x ▷ y + ⅟2 • ⁅x, y⁆`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (AdmissiblePostMalcev R A) where
  mul x y := of (PostMalcevRing.tri x.toPost y.toPost + ⅟(2 : R) • ⁅x.toPost, y.toPost⁆)
  left_distrib x y z := by
    change of (PostMalcevRing.tri x.toPost (y + z).toPost + ⅟(2 : R) • ⁅x.toPost, (y + z).toPost⁆) =
      of (PostMalcevRing.tri x.toPost y.toPost + ⅟(2 : R) • ⁅x.toPost, y.toPost⁆) +
        of (PostMalcevRing.tri x.toPost z.toPost + ⅟(2 : R) • ⁅x.toPost, z.toPost⁆)
    rw [← of_add]; apply congrArg of
    simp only [toPost_add, PostMalcevRing.tri_add, MalcevRing.lie_add, smul_add]; abel
  right_distrib x y z := by
    change of (PostMalcevRing.tri (x + y).toPost z.toPost + ⅟(2 : R) • ⁅(x + y).toPost, z.toPost⁆) =
      of (PostMalcevRing.tri x.toPost z.toPost + ⅟(2 : R) • ⁅x.toPost, z.toPost⁆) +
        of (PostMalcevRing.tri y.toPost z.toPost + ⅟(2 : R) • ⁅y.toPost, z.toPost⁆)
    rw [← of_add]; apply congrArg of
    simp only [toPost_add, PostMalcevRing.add_tri, MalcevRing.add_lie, smul_add]; abel
  zero_mul x := by
    change of (PostMalcevRing.tri (0 : AdmissiblePostMalcev R A).toPost x.toPost +
      ⅟(2 : R) • ⁅(0 : AdmissiblePostMalcev R A).toPost, x.toPost⁆) = 0
    have hz : (0 : AdmissiblePostMalcev R A).toPost = 0 := rfl
    rw [hz, PostMalcevRing.zero_tri, MalcevRing.zero_lie, smul_zero, add_zero]; rfl
  mul_zero x := by
    change of (PostMalcevRing.tri x.toPost (0 : AdmissiblePostMalcev R A).toPost +
      ⅟(2 : R) • ⁅x.toPost, (0 : AdmissiblePostMalcev R A).toPost⁆) = 0
    have hz : (0 : AdmissiblePostMalcev R A).toPost = 0 := rfl
    rw [hz, PostMalcevRing.tri_zero, MalcevRing.lie_zero, smul_zero, add_zero]; rfl

@[simp, grind =] theorem mul_def (x y : AdmissiblePostMalcev R A) :
    x * y = of (PostMalcevRing.tri x.toPost y.toPost + ⅟(2 : R) • ⁅x.toPost, y.toPost⁆) := rfl

instance instIsScalarTower :
    IsScalarTower R (AdmissiblePostMalcev R A) (AdmissiblePostMalcev R A) where
  smul_assoc r x y := by
    change of (PostMalcevRing.tri (r • x).toPost y.toPost + ⅟(2 : R) • ⁅(r • x).toPost, y.toPost⁆) =
      r • of (PostMalcevRing.tri x.toPost y.toPost + ⅟(2 : R) • ⁅x.toPost, y.toPost⁆)
    rw [← of_smul (R := R)]; apply congrArg of
    simp only [toPost_smul, PostMalcevAlgebra.smul_tri, MalcevAlgebra.smul_lie, smul_add,
      smul_comm r (⅟(2 : R))]

instance instSMulCommClass :
    SMulCommClass R (AdmissiblePostMalcev R A) (AdmissiblePostMalcev R A) where
  smul_comm r x y := by
    change (of (r • (PostMalcevRing.tri x.toPost y.toPost +
        ⅟(2 : R) • ⁅x.toPost, y.toPost⁆)) : AdmissiblePostMalcev R A) =
      (of (PostMalcevRing.tri x.toPost (r • y).toPost +
        ⅟(2 : R) • ⁅x.toPost, (r • y).toPost⁆) : AdmissiblePostMalcev R A)
    apply congrArg (of : A → AdmissiblePostMalcev R A)
    simp only [toPost_smul, PostMalcevAlgebra.tri_smul, MalcevAlgebra.lie_smul, smul_add,
      smul_comm r (⅟(2 : R))]

/-- Equivalence identifying `AltMalcev (AdmissiblePostMalcev R A)` with `SubAdjacentMalcev A`. -/
@[expose] def altMalcevLinearEquivSubAdjacent :
    AltMalcev (AdmissiblePostMalcev R A) ≃ₗ[R] SubAdjacentMalcev A where
  toFun x := SubAdjacentMalcev.of x.toRing.toPost
  invFun y := AltMalcev.of (of y.toPost)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma altMalcevLinearEquivSubAdjacent_map_lie
    (x y : AltMalcev (AdmissiblePostMalcev R A)) :
    altMalcevLinearEquivSubAdjacent ⁅x, y⁆ =
      ⁅altMalcevLinearEquivSubAdjacent x, altMalcevLinearEquivSubAdjacent y⁆ := by
  rw [AltMalcev.lie_def, SubAdjacentMalcev.lie_def]
  change SubAdjacentMalcev.of (x.toRing * y.toRing - y.toRing * x.toRing).toPost =
    SubAdjacentMalcev.of (PostMalcevRing.subAdj x.toRing.toPost y.toRing.toPost)
  apply congrArg (SubAdjacentMalcev.of : A → SubAdjacentMalcev A)
  rw [toPost_sub, mul_def, mul_def, toPost_of, toPost_of]
  have htwo : ⅟(2 : R) • ⁅x.toRing.toPost, y.toRing.toPost⁆ -
      ⅟(2 : R) • ⁅y.toRing.toPost, x.toRing.toPost⁆ = ⁅x.toRing.toPost, y.toRing.toPost⁆ := by
    rw [MalcevRing.lie_skew y.toRing.toPost x.toRing.toPost, smul_neg, sub_neg_eq_add, ← add_smul,
      ← two_smul R (⅟(2 : R)), smul_eq_mul, mul_invOf_self, one_smul]
  rw [PostMalcevRing.subAdj_def]; conv_rhs => rw [← htwo]
  abel

/-- `AdmissiblePostMalcev R A` is Malcev-admissible: its commutator algebra
`AltMalcev (AdmissiblePostMalcev R A)` is a Malcev `R`-algebra. -/
@[expose, instance_reducible] def altMalcevMalcevRing :
    MalcevRing (AltMalcev (AdmissiblePostMalcev R A)) where
  add_lie x y z := by
    exact altMalcevLinearEquivSubAdjacent.injective <| by
      simp only [map_add, altMalcevLinearEquivSubAdjacent_map_lie, MalcevRing.add_lie]
  lie_add x y z := by
    exact altMalcevLinearEquivSubAdjacent.injective <| by
      simp only [map_add, altMalcevLinearEquivSubAdjacent_map_lie, MalcevRing.lie_add]
  lie_self x := by
    exact altMalcevLinearEquivSubAdjacent.injective <| by
      simp only [map_zero, altMalcevLinearEquivSubAdjacent_map_lie, MalcevRing.lie_self]
  malcev_jacobi x y z := by
    exact altMalcevLinearEquivSubAdjacent.injective <| by
      simp only [malcevJacobian_apply, map_add, altMalcevLinearEquivSubAdjacent_map_lie]
      exact MalcevRing.malcev_jacobi_eq _ _ _

/-- `MalcevAlgebra R` instance on `AltMalcev (AdmissiblePostMalcev R A)` via
`altMalcevMalcevRing`. -/
@[expose, instance_reducible] def altMalcevMalcevAlgebra :
    @MalcevAlgebra R (AltMalcev (AdmissiblePostMalcev R A)) _ altMalcevMalcevRing :=
  let _ := altMalcevMalcevRing (R := R) (A := A)
  { toModule := inferInstance,
    smul_lie := fun r x y ↦ by
      exact altMalcevLinearEquivSubAdjacent.injective <| by
        simp only [map_smul, altMalcevLinearEquivSubAdjacent_map_lie, MalcevAlgebra.smul_lie],
    lie_smul := fun r x y ↦ by
      exact altMalcevLinearEquivSubAdjacent.injective <| by
        simp only [map_smul, altMalcevLinearEquivSubAdjacent_map_lie, MalcevAlgebra.lie_smul] }

end AdmissiblePostMalcev

end AdmissibleSection

/-! ### 3. Induced post-Malcev algebras from weighted $\mathcal{O}$-operators and Rota–Baxter -/

section WeightedOOpPostMalcevSection

variable {R A V : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]
variable [MalcevRing V] [MalcevAlgebra R V]

/-- Induced post-Malcev algebra carrier on `V` associated to a `wt`-weighted $\mathcal{O}$-operator
`T : V →ₗ[R] A` with respect to `(V, ρ)`. -/
@[expose] def WeightedOOpPostMalcev {ρ : A →ₗ[R] Module.End R V} (wt : R)
    (T : V →ₗ[R] A) (_hρ : IsMalcevModuleAlgebra R ρ)
    (_hT : IsWeightedMalcevOOp ρ wt T) : Type _ := V

namespace WeightedOOpPostMalcev

section Basic

variable {ρ : A →ₗ[R] Module.End R V} {wt : R} {T : V →ₗ[R] A}
variable {hρ : IsMalcevModuleAlgebra R ρ} {hT : IsWeightedMalcevOOp ρ wt T}

/-- Wraps `a : V` into `WeightedOOpPostMalcev wt T hρ hT`. -/
@[expose] def of (a : V) : WeightedOOpPostMalcev wt T hρ hT := a

/-- Extracts the underlying element of `V` from `WeightedOOpPostMalcev wt T hρ hT`. -/
@[expose] def toMod (a : WeightedOOpPostMalcev wt T hρ hT) : V := a

@[simp] theorem toMod_of (a : V) : toMod (of a : WeightedOOpPostMalcev wt T hρ hT) = a := rfl
@[simp] theorem of_toMod (a : WeightedOOpPostMalcev wt T hρ hT) : of (toMod a) = a := rfl

instance instNonempty [Nonempty V] : Nonempty (WeightedOOpPostMalcev wt T hρ hT) := ‹Nonempty V›
instance instNontrivial [Nontrivial V] :
    Nontrivial (WeightedOOpPostMalcev wt T hρ hT) := ‹Nontrivial V›
instance instAddCommGroup : AddCommGroup (WeightedOOpPostMalcev wt T hρ hT) :=
  inferInstanceAs (AddCommGroup V)
instance instModule : Module R (WeightedOOpPostMalcev wt T hρ hT) :=
  inferInstanceAs (Module R V)

@[simp] theorem of_add (a b : V) :
    (of (a + b) : WeightedOOpPostMalcev wt T hρ hT) = of a + of b := rfl
@[simp] theorem of_sub (a b : V) :
    (of (a - b) : WeightedOOpPostMalcev wt T hρ hT) = of a - of b := rfl
@[simp] theorem of_smul (r : R) (a : V) :
    (of (r • a) : WeightedOOpPostMalcev wt T hρ hT) = r • of a := rfl
@[simp] theorem toMod_add (a b : WeightedOOpPostMalcev wt T hρ hT) :
    toMod (a + b) = toMod a + toMod b := rfl
@[simp] theorem toMod_smul (r : R) (a : WeightedOOpPostMalcev wt T hρ hT) :
    toMod (r • a) = r • toMod a := rfl

/-- Scaled Malcev bracket `⁅a, b⁆ = of (wt • ⁅a.toMod, b.toMod⁆)` on
`WeightedOOpPostMalcev wt T hρ hT`. -/
instance instBracket : Bracket (WeightedOOpPostMalcev wt T hρ hT)
    (WeightedOOpPostMalcev wt T hρ hT) :=
  ⟨fun a b ↦ of (wt • ⁅a.toMod, b.toMod⁆)⟩

@[simp, grind =] theorem lie_def (a b : WeightedOOpPostMalcev wt T hρ hT) :
    ⁅a, b⁆ = of (wt • ⁅a.toMod, b.toMod⁆) := rfl

/-- Characteristic-free `PostMalcevRing` structure on `WeightedOOpPostMalcev wt T hρ hT` with
`tri a b = of (ρ (T a) b)`. -/
instance instPostMalcevRing : PostMalcevRing (WeightedOOpPostMalcev wt T hρ hT) where
  toAddCommGroup := instAddCommGroup
  add_lie a b c := by
    change of (wt • ⁅(a + b).toMod, c.toMod⁆) =
      of (wt • ⁅a.toMod, c.toMod⁆) + of (wt • ⁅b.toMod, c.toMod⁆)
    rw [← of_add]; apply congrArg of; simp [MalcevRing.add_lie, smul_add]
  lie_add a b c := by
    change of (wt • ⁅a.toMod, (b + c).toMod⁆) =
      of (wt • ⁅a.toMod, b.toMod⁆) + of (wt • ⁅a.toMod, c.toMod⁆)
    rw [← of_add]; apply congrArg of; simp [MalcevRing.lie_add, smul_add]
  lie_self a := by change of (wt • ⁅a.toMod, a.toMod⁆) = 0; simp; rfl
  malcev_jacobi a b c := by
    have hm := congrArg (fun u ↦ (of (ScaledMalcev.toMalcev u) : WeightedOOpPostMalcev wt T hρ hT))
      (MalcevRing.malcev_jacobi_eq (ScaledMalcev.of wt a.toMod) (ScaledMalcev.of wt b.toMod)
        (ScaledMalcev.of wt c.toMod))
    simp only [malcevJacobian_apply, ScaledMalcev.lie_def, ScaledMalcev.toMalcev_add,
      ScaledMalcev.toMalcev_of] at hm
    simp only [malcevJacobian_apply, lie_def, toMod_of, ← of_add]
    exact hm
  tri a b := of (ρ (T a.toMod) b.toMod)
  add_tri a b c := by
    change of (ρ (T (a + b).toMod) c.toMod) =
      of (ρ (T a.toMod) c.toMod) + of (ρ (T b.toMod) c.toMod)
    rw [← of_add]; apply congrArg of; simp
  tri_add a b c := by
    change of (ρ (T a.toMod) (b + c).toMod) =
      of (ρ (T a.toMod) b.toMod) + of (ρ (T a.toMod) c.toMod)
    rw [← of_add]; apply congrArg of; simp
  postMalcev_one a b c d := congrArg (of : V → WeightedOOpPostMalcev wt T hρ hT) <| by
    change ρ (T (ρ (T a.toMod) c.toMod - ρ (T c.toMod) a.toMod + wt • ⁅a.toMod, c.toMod⁆))
        (wt • ⁅b.toMod, d.toMod⁆) =
      ρ (T a.toMod) (wt • ⁅ρ (T c.toMod) b.toMod, d.toMod⁆) -
        wt • ⁅ρ (T c.toMod) (ρ (T a.toMod) b.toMod), d.toMod⁆ -
        wt • ⁅ρ (T a.toMod) (ρ (T c.toMod) d.toMod), b.toMod⁆ +
        ρ (T c.toMod) (wt • ⁅ρ (T a.toMod) d.toMod, b.toMod⁆)
    rw [← hT a.toMod c.toMod, map_smul, hρ.lie_act_lie (T a.toMod) (T c.toMod) b.toMod d.toMod,
      map_smul, map_smul, smul_add, smul_sub, smul_sub]
  postMalcev_two a b c d := congrArg (of : V → WeightedOOpPostMalcev wt T hρ hT) <| by
    change wt • ⁅ρ (T a.toMod) c.toMod, ρ (T b.toMod) d.toMod⁆ =
      wt • ⁅ρ (T (ρ (T a.toMod) b.toMod - ρ (T b.toMod) a.toMod + wt • ⁅a.toMod, b.toMod⁆))
          c.toMod, d.toMod⁆ -
        ρ (T a.toMod) (wt • ⁅ρ (T b.toMod) c.toMod, d.toMod⁆) +
        ρ (T b.toMod) (ρ (T a.toMod) (wt • ⁅c.toMod, d.toMod⁆)) +
        wt • ⁅ρ (T b.toMod) (ρ (T a.toMod) d.toMod), c.toMod⁆
    rw [← hT a.toMod b.toMod, hρ.act_lie_act (T a.toMod) (T b.toMod) c.toMod d.toMod, map_smul,
      map_smul, map_smul]
    simp only [smul_add, smul_sub]
  postMalcev_three a b c d := congrArg (of : V → WeightedOOpPostMalcev wt T hρ hT) <| by
    change wt • ⁅ρ (T a.toMod) c.toMod, wt • ⁅b.toMod, d.toMod⁆⁆ =
      wt • ⁅wt • ⁅ρ (T a.toMod) b.toMod, c.toMod⁆, d.toMod⁆ -
        ρ (T a.toMod) (wt • ⁅wt • ⁅b.toMod, c.toMod⁆, d.toMod⁆) -
        wt • ⁅ρ (T a.toMod) (wt • ⁅c.toMod, d.toMod⁆), b.toMod⁆ -
        wt • ⁅wt • ⁅ρ (T a.toMod) d.toMod, b.toMod⁆, c.toMod⁆
    simp only [MalcevAlgebra.lie_smul, MalcevAlgebra.smul_lie, map_smul,
      hρ.act_lie_inner (T a.toMod) c.toMod b.toMod d.toMod, smul_sub]
  postMalcev_four a b c d := congrArg (of : V → WeightedOOpPostMalcev wt T hρ hT) <| by
    change ρ (T (ρ (T b.toMod) c.toMod - ρ (T c.toMod) b.toMod + wt • ⁅b.toMod, c.toMod⁆))
        (ρ (T a.toMod) d.toMod) =
      -ρ (T (ρ (T (ρ (T a.toMod) b.toMod - ρ (T b.toMod) a.toMod + wt • ⁅a.toMod, b.toMod⁆))
          c.toMod -
          ρ (T c.toMod) (ρ (T a.toMod) b.toMod - ρ (T b.toMod) a.toMod + wt • ⁅a.toMod, b.toMod⁆) +
          wt • ⁅ρ (T a.toMod) b.toMod - ρ (T b.toMod) a.toMod + wt • ⁅a.toMod, b.toMod⁆,
            c.toMod⁆)) d.toMod -
        ρ (T b.toMod) (ρ (T (ρ (T a.toMod) c.toMod - ρ (T c.toMod) a.toMod +
          wt • ⁅a.toMod, c.toMod⁆)) d.toMod) +
        ρ (T a.toMod) (ρ (T b.toMod) (ρ (T c.toMod) d.toMod)) -
        ρ (T c.toMod) (ρ (T a.toMod) (ρ (T b.toMod) d.toMod))
    have hs₁ := hT b.toMod c.toMod; have hs₂ := hT a.toMod c.toMod; have hs₃ := hT a.toMod b.toMod
    have hs₄ := hT (ρ (T a.toMod) b.toMod - ρ (T b.toMod) a.toMod + wt • ⁅a.toMod, b.toMod⁆) c.toMod
    rw [← hs₁, ← hs₂, ← hs₄, ← hs₃]
    have h := hρ.isMalcevRep.apply_eq (T a.toMod) (T b.toMod) (T c.toMod) d.toMod
    have hsk : ⁅T c.toMod, T a.toMod⁆ = -⁅T a.toMod, T c.toMod⁆ := MalcevRing.lie_skew _ _
    rw [hsk, map_neg, LinearMap.neg_apply, map_neg] at h
    exact eq_of_sub_eq_zero (Eq.trans (by abel) (sub_eq_zero.mpr h))

@[simp, grind =] theorem tri_def (a b : WeightedOOpPostMalcev wt T hρ hT) :
    PostMalcevRing.tri a b = of (ρ (T a.toMod) b.toMod) := rfl

/-- Characteristic-free `PostMalcevAlgebra R` structure on `WeightedOOpPostMalcev wt T hρ hT`. -/
instance instPostMalcevAlgebra : PostMalcevAlgebra R (WeightedOOpPostMalcev wt T hρ hT) where
  toModule := instModule
  smul_lie r a b := by
    change of (wt • ⁅(r • a).toMod, b.toMod⁆) = r • of (wt • ⁅a.toMod, b.toMod⁆)
    rw [← of_smul]; apply congrArg of; simp [MalcevAlgebra.smul_lie, smul_comm r wt]
  lie_smul r a b := by
    change of (wt • ⁅a.toMod, (r • b).toMod⁆) = r • of (wt • ⁅a.toMod, b.toMod⁆)
    rw [← of_smul]; apply congrArg of; simp [MalcevAlgebra.lie_smul, smul_comm r wt]
  smul_tri r a b := by
    change of (ρ (T (r • a).toMod) b.toMod) = r • of (ρ (T a.toMod) b.toMod)
    rw [← of_smul]; apply congrArg of; simp
  tri_smul r a b := by
    change of (ρ (T a.toMod) (r • b).toMod) = r • of (ρ (T a.toMod) b.toMod)
    rw [← of_smul]; apply congrArg of; simp

/-- The sub-adjacent Malcev algebra of `WeightedOOpPostMalcev wt T hρ hT` coincides with
`InducedMalcev wt T hρ hT`. -/
@[expose] def subAdjacentEquivInducedMalcev :
    MalcevEquiv R (SubAdjacentMalcev (WeightedOOpPostMalcev wt T hρ hT))
      (InducedMalcev wt T hρ hT) where
  toFun a := InducedMalcev.of a.toPost.toMod
  invFun b := SubAdjacentMalcev.of (of b.toMod)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' a b := by
    simp only [SubAdjacentMalcev.lie_def, PostMalcevRing.subAdj_def, tri_def, lie_def,
      SubAdjacentMalcev.toPost_of, ← of_sub, ← of_add, toMod_of, InducedMalcev.lie_def,
      InducedMalcev.toMod_of]

@[simp, grind =] theorem subAdjacentEquivInducedMalcev_apply
    (a : SubAdjacentMalcev (WeightedOOpPostMalcev wt T hρ hT)) :
    subAdjacentEquivInducedMalcev a = InducedMalcev.of a.toPost.toMod := rfl

end Basic

end WeightedOOpPostMalcev

section PostMalcevMorphisms

variable {A' V' : Type*} [MalcevRing A'] [MalcevAlgebra R A'] [MalcevRing V'] [MalcevAlgebra R V']
variable {ρ : A →ₗ[R] Module.End R V} {ρ' : A' →ₗ[R] Module.End R V'}
variable {wt : R} {T : V →ₗ[R] A} {T' : V' →ₗ[R] A'}
variable {hρ : IsMalcevModuleAlgebra R ρ} {hρ' : IsMalcevModuleAlgebra R ρ'}
variable {hT : IsWeightedMalcevOOp ρ wt T} {hT' : IsWeightedMalcevOOp ρ' wt T'}

/-- Corrected morphism lift: a homomorphism `f : WeightedMalcevOOpHom ρ T ρ' T'` (from `T` to
`T'`) induces a `PostMalcevHom` from `WeightedOOpPostMalcev wt T hρ hT` to
`WeightedOOpPostMalcev wt T' hρ' hT'`. -/
@[expose] def WeightedMalcevOOpHom.postMalcevHom (f : WeightedMalcevOOpHom ρ T ρ' T') :
    PostMalcevHom R (WeightedOOpPostMalcev wt T hρ hT) (WeightedOOpPostMalcev wt T' hρ' hT') where
  toFun a := WeightedOOpPostMalcev.of (f.modHom a.toMod)
  map_add' _ _ := by simp only [WeightedOOpPostMalcev.toMod_add, map_add,
    WeightedOOpPostMalcev.of_add]
  map_smul' _ _ := by simp only [WeightedOOpPostMalcev.toMod_smul, map_smul,
    WeightedOOpPostMalcev.of_smul, RingHom.id_apply]
  map_lie' a b := by
    simp only [WeightedOOpPostMalcev.lie_def, WeightedOOpPostMalcev.toMod_of, map_smul,
      MalcevHom.map_lie]
  map_tri' a b := by
    simp only [WeightedOOpPostMalcev.tri_def, WeightedOOpPostMalcev.toMod_of, f.equivar, f.comm]

@[simp, grind =] theorem WeightedMalcevOOpHom.postMalcevHom_apply
    (f : WeightedMalcevOOpHom ρ T ρ' T') (a : WeightedOOpPostMalcev wt T hρ hT) :
    (f.postMalcevHom : WeightedOOpPostMalcev wt T hρ hT → WeightedOOpPostMalcev wt T' hρ' hT') a =
      WeightedOOpPostMalcev.of (f.modHom a.toMod) := rfl

/-- An isomorphism `e : WeightedMalcevOOpEquiv ρ T ρ' T'` induces a `PostMalcevEquiv` between the
corresponding induced post-Malcev algebras. -/
@[expose] def WeightedMalcevOOpEquiv.postMalcevEquiv (e : WeightedMalcevOOpEquiv ρ T ρ' T') :
    PostMalcevEquiv R (WeightedOOpPostMalcev wt T hρ hT) (WeightedOOpPostMalcev wt T' hρ' hT') where
  toFun a := WeightedOOpPostMalcev.of (e.modEquiv a.toMod)
  invFun b := WeightedOOpPostMalcev.of (e.modEquiv.symm b.toMod)
  left_inv a := by simp
  right_inv b := by simp
  map_add' _ _ := by simp only [WeightedOOpPostMalcev.toMod_add, map_add,
    WeightedOOpPostMalcev.of_add]
  map_smul' _ _ := by simp only [WeightedOOpPostMalcev.toMod_smul, map_smul,
    WeightedOOpPostMalcev.of_smul, RingHom.id_apply]
  map_lie' a b := by
    simp only [WeightedOOpPostMalcev.lie_def, WeightedOOpPostMalcev.toMod_of, map_smul,
      MalcevEquiv.map_lie]
  map_tri' a b := by
    simp only [WeightedOOpPostMalcev.tri_def, WeightedOOpPostMalcev.toMod_of, e.equivar, e.comm]

@[simp, grind =] theorem WeightedMalcevOOpEquiv.postMalcevEquiv_apply
    (e : WeightedMalcevOOpEquiv ρ T ρ' T') (a : WeightedOOpPostMalcev wt T hρ hT) :
    (e.postMalcevEquiv : WeightedOOpPostMalcev wt T hρ hT →
        WeightedOOpPostMalcev wt T' hρ' hT') a =
      WeightedOOpPostMalcev.of (e.modEquiv a.toMod) := rfl

end PostMalcevMorphisms

section CompatibilityAndRotaBaxter

/-- Explicit construction of a `CompatiblePostMalcev R A` structure from any bijective `1`-weighted
$\mathcal{O}$-operator `T : V →ₗ[R] A`. -/
@[expose] noncomputable def compatiblePostMalcevOfBijectiveOOp
    {ρ : A →ₗ[R] Module.End R V} (hρ : IsMalcevModuleAlgebra R ρ) {T : V →ₗ[R] A}
    (hT : IsWeightedMalcevOOp ρ (1 : R) T) (hbij : Function.Bijective T) :
    CompatiblePostMalcev R A :=
  let e : WeightedOOpPostMalcev (1 : R) T hρ hT ≃ₗ[R] A :=
    { (Equiv.ofBijective T hbij) with map_add' := T.map_add, map_smul' := T.map_smul }
  CompatiblePostMalcev.ofPostMalcevEquiv e fun p q ↦ by
    change T (PostMalcevRing.subAdj p q).toMod = ⁅T p.toMod, T q.toMod⁆
    rw [PostMalcevRing.subAdj_def]
    simp only [WeightedOOpPostMalcev.tri_def, WeightedOOpPostMalcev.lie_def,
      ← WeightedOOpPostMalcev.of_sub, ← WeightedOOpPostMalcev.of_add,
      WeightedOOpPostMalcev.toMod_of]
    simpa only [one_smul] using (hT p.toMod q.toMod).symm

/-- Rota–Baxter induced post-Malcev algebra on `A` for a `wt`-weighted Rota–Baxter operator
`P : A →ₗ[R] A` whenever `(A, adRep R A)` is an `A`-module Malcev algebra. -/
abbrev RotaBaxterPostMalcev (wt : R) (P : A →ₗ[R] A) (hA : IsMalcevModuleAlgebra R (adRep R A))
    (hP : IsMalcevRotaBaxterOp wt P) : Type _ :=
  WeightedOOpPostMalcev wt P hA
    ((isMalcevRotaBaxterOp_iff_isWeightedMalcevOOp_adRep wt P).mp hP)

/-- Corrected invertible Rota–Baxter construction: an invertible `wt`-weighted Rota–Baxter operator
`P` on `(A, ⁅·, ·⁆)` induces a `CompatiblePostMalcev R A` structure with bracket
`{x, y} = wt • P ⁅P⁻¹ x, P⁻¹ y⁆` and product `x ▷ y = P ⁅x, P⁻¹ y⁆`. -/
@[expose] def compatiblePostMalcevOfInvertibleRotaBaxter (wt : R) (P : A ≃ₗ[R] A)
    (hA : IsMalcevModuleAlgebra R (adRep R A))
    (hP : IsMalcevRotaBaxterOp wt (P : A →ₗ[R] A)) :
    CompatiblePostMalcev R A :=
  let hO := (isMalcevRotaBaxterOp_iff_isWeightedMalcevOOp_adRep wt (P : A →ₗ[R] A)).mp hP
  let e : RotaBaxterPostMalcev wt (P : A →ₗ[R] A) hA hP ≃ₗ[R] A :=
    { toFun := fun x ↦ P x.toMod,
      invFun := fun a ↦ WeightedOOpPostMalcev.of (P.symm a),
      left_inv := fun x ↦ P.symm_apply_apply x.toMod,
      right_inv := fun a ↦ P.apply_symm_apply a,
      map_add' := fun x y ↦ P.map_add x.toMod y.toMod,
      map_smul' := fun r x ↦ P.map_smul r x.toMod }
  CompatiblePostMalcev.ofPostMalcevEquiv e fun x y ↦ by
    change P (PostMalcevRing.subAdj x y).toMod = ⁅P x.toMod, P y.toMod⁆
    rw [PostMalcevRing.subAdj_def]
    simp only [WeightedOOpPostMalcev.tri_def, WeightedOOpPostMalcev.lie_def,
      ← WeightedOOpPostMalcev.of_sub, ← WeightedOOpPostMalcev.of_add,
      WeightedOOpPostMalcev.toMod_of, adRep_apply]
    exact (hO x.toMod y.toMod).symm

end CompatibilityAndRotaBaxter

end WeightedOOpPostMalcevSection

section GlobalPostMalcevResults

/-- Existence of a compatible post-Malcev algebra structure on `A` is equivalent to the existence of
an $A$-module Malcev algebra `(V, ρ)` and a bijective `1`-weighted $\mathcal{O}$-operator
`T : V →ₗ[R] A`. -/
theorem compatiblePostMalcev_iff_exists_invertible_oOp {R : Type u} {A : Type v} [CommRing R]
    [MalcevRing A] [MalcevAlgebra R A] :
    Nonempty (CompatiblePostMalcev R A) ↔
      ∃ (V : Type v) (_ : MalcevRing V) (_ : MalcevAlgebra R V)
        (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A),
        IsMalcevModuleAlgebra R ρ ∧ IsWeightedMalcevOOp ρ (1 : R) T ∧ Function.Bijective T := by
  refine ⟨fun ⟨C⟩ ↦ ?_, fun ⟨V, _, _, ρ, T, hρ, hT, hbij⟩ ↦
    ⟨compatiblePostMalcevOfBijectiveOOp hρ hT hbij⟩⟩
  let e : C.Carrier ≃ₗ[R] A :=
    { toFun := CompatiblePostMalcev.ofCarrier, invFun := C.toCarrier,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eSub : MalcevEquiv R (SubAdjacentMalcev C.Carrier) A :=
    { toFun := fun x ↦ CompatiblePostMalcev.ofCarrier x.toPost,
      invFun := fun a ↦ SubAdjacentMalcev.of (C.toCarrier a),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      map_lie' := fun x y ↦ by
        simp only [SubAdjacentMalcev.lie_def, SubAdjacentMalcev.toPost_of,
          CompatiblePostMalcev.carrier_subAdj_eq, CompatiblePostMalcev.ofCarrier_toCarrier] }
  let ρ : A →ₗ[R] Module.End R C.Carrier :=
    (subAdjacentLeftTriRep R C.Carrier).comp eSub.symm.toMalcevHom.toLinearMap
  have hρ : IsMalcevModuleAlgebra R ρ :=
    have hs := subAdjacent_isMalcevModuleAlgebra R C.Carrier
    { isMalcevRep := isMalcevRep_iff_apply.mpr fun x y z t ↦ by
        simpa [ρ, MalcevEquiv.map_lie] using
          hs.isMalcevRep.apply_eq (eSub.symm x) (eSub.symm y) (eSub.symm z) t
      lie_act_lie := fun x y a b ↦ by
        simpa [ρ, MalcevEquiv.map_lie] using hs.lie_act_lie (eSub.symm x) (eSub.symm y) a b
      act_lie_act := fun x y a b ↦ by
        simpa [ρ, MalcevEquiv.map_lie] using hs.act_lie_act (eSub.symm x) (eSub.symm y) a b
      act_lie_inner := fun x a b c ↦ by
        simpa [ρ, MalcevEquiv.map_lie] using hs.act_lie_inner (eSub.symm x) a b c }
  have hT : IsWeightedMalcevOOp ρ (1 : R) e.toLinearMap :=
    isWeightedMalcevOOp_iff.mpr fun a b ↦ by
      have hsym : ∀ x : A, eSub.symm x = SubAdjacentMalcev.of (C.toCarrier x) := fun _ ↦ rfl
      simp only [ρ, LinearMap.coe_comp, Function.comp_apply, MalcevHom.coe_toLinearMap,
        MalcevEquiv.coe_toMalcevHom, subAdjacentLeftTriRep_apply, e, hsym,
        SubAdjacentMalcev.toPost_of, one_smul]
      exact (C.subAdj_eq_lie a b).symm
  exact ⟨C.Carrier, inferInstance, inferInstance, ρ, e.toLinearMap, hρ, hT, e.bijective⟩

/-- Componentwise Malcev bracket on a direct product `A₁ × A₂`. -/
@[expose, instance_reducible] def prodBracket (A₁ A₂ : Type*) [Bracket A₁ A₁] [Bracket A₂ A₂] :
    Bracket (A₁ × A₂) (A₁ × A₂) :=
  ⟨fun p q ↦ (⁅p.1, q.1⁆, ⁅p.2, q.2⁆)⟩

/-- Direct product `MalcevRing` structure on `A₁ × A₂`. -/
@[expose, instance_reducible] def prodMalcevRing (A₁ A₂ : Type*) [MalcevRing A₁] [MalcevRing A₂] :
    MalcevRing (A₁ × A₂) :=
  let _ := prodBracket A₁ A₂
  { add_lie := fun p q r ↦ by ext <;> exact MalcevRing.add_lie _ _ _
    lie_add := fun p q r ↦ by ext <;> exact MalcevRing.lie_add _ _ _
    lie_self := fun p ↦ by ext <;> exact MalcevRing.lie_self _
    malcev_jacobi := fun p q r ↦ by
      ext
      · exact MalcevRing.malcev_jacobi p.1 q.1 r.1
      · exact MalcevRing.malcev_jacobi p.2 q.2 r.2 }

/-- Direct product `MalcevAlgebra R` structure on `A₁ × A₂`. -/
@[expose, instance_reducible] def prodMalcevAlgebra (R A₁ A₂ : Type*) [CommRing R]
    [MalcevRing A₁] [MalcevRing A₂] [MalcevAlgebra R A₁] [MalcevAlgebra R A₂] :
    @MalcevAlgebra R (A₁ × A₂) _ (prodMalcevRing A₁ A₂) :=
  let _ := prodMalcevRing A₁ A₂
  { toModule := inferInstance,
    smul_lie := fun r p q ↦ by ext <;> exact MalcevAlgebra.smul_lie r _ _,
    lie_smul := fun r p q ↦ by ext <;> exact MalcevAlgebra.lie_smul r _ _ }

/-- Counterexample to the reversed morphism direction: there exist `1`-weighted
$\mathcal{O}$-operators `T, T'` on `A₀ × A₀` (`A₀ = AltMalcev (TauCeti.Octonion ℚ)`) and a
homomorphism `(φ, ψ) : T' → T` such that `ψ` fails to preserve the post-Malcev product from `T` to
`T'`. -/
theorem not_postMalcevHom_of_reversed_oOpHom :
    let A₀ := AltMalcev (TauCeti.Octonion ℚ)
    let _ := prodBracket A₀ A₀; let _ := prodMalcevRing A₀ A₀; let _ := prodMalcevAlgebra ℚ A₀ A₀
    let hρ : IsMalcevModuleAlgebra ℚ (adRep ℚ (A₀ × A₀)) :=
      adRep_isMalcevModuleAlgebra_of_sagle (R := ℚ) fun p₁ p₂ p₃ p₄ ↦ by
        ext
        · exact AltMalcev.satisfiesSagle p₁.1 p₂.1 p₃.1 p₄.1
        · exact AltMalcev.satisfiesSagle p₁.2 p₂.2 p₃.2 p₄.2
    let T : (A₀ × A₀) →ₗ[ℚ] (A₀ × A₀) := -LinearMap.id
    let T' : (A₀ × A₀) →ₗ[ℚ] (A₀ × A₀) :=
      { toFun := fun v ↦ (0, -v.2), map_add' := fun _ _ ↦ by ext <;> simp [add_comm],
        map_smul' := fun _ _ ↦ by ext <;> simp }
    ∃ (hT : IsWeightedMalcevOOp (adRep ℚ (A₀ × A₀)) 1 T)
      (hT' : IsWeightedMalcevOOp (adRep ℚ (A₀ × A₀)) 1 T')
      (f : WeightedMalcevOOpHom (adRep ℚ (A₀ × A₀)) T' (adRep ℚ (A₀ × A₀)) T),
      ∃ a b : WeightedOOpPostMalcev (1 : ℚ) T hρ hT,
        (WeightedOOpPostMalcev.of (f.modHom a.toMod) :
          WeightedOOpPostMalcev (1 : ℚ) T' hρ hT') ≠ 0 ∧
          (f.modHom (PostMalcevRing.tri a b).toMod ≠
            (PostMalcevRing.tri
              (WeightedOOpPostMalcev.of (f.modHom a.toMod) :
                WeightedOOpPostMalcev (1 : ℚ) T' hρ hT')
              (WeightedOOpPostMalcev.of (f.modHom b.toMod))).toMod) := by
  let A₀ := AltMalcev (TauCeti.Octonion ℚ)
  let _ := prodBracket A₀ A₀; let _ := prodMalcevRing A₀ A₀; let _ := prodMalcevAlgebra ℚ A₀ A₀
  let hA₀ : SatisfiesSagle (A₀ × A₀) := fun p₁ p₂ p₃ p₄ ↦ by
    ext
    · exact AltMalcev.satisfiesSagle p₁.1 p₂.1 p₃.1 p₄.1
    · exact AltMalcev.satisfiesSagle p₁.2 p₂.2 p₃.2 p₄.2
  let hρ : IsMalcevModuleAlgebra ℚ (adRep ℚ (A₀ × A₀)) :=
    adRep_isMalcevModuleAlgebra_of_sagle hA₀
  let T : (A₀ × A₀) →ₗ[ℚ] (A₀ × A₀) := -LinearMap.id
  let T' : (A₀ × A₀) →ₗ[ℚ] (A₀ × A₀) :=
    { toFun := fun v ↦ (0, -v.2), map_add' := fun _ _ ↦ by ext <;> simp [add_comm],
      map_smul' := fun _ _ ↦ by ext <;> simp }
  have hT : IsWeightedMalcevOOp (adRep ℚ (A₀ × A₀)) 1 T := by
    have h := (isWeightedMalcevOOp_neg_one_adRep_id (R := ℚ) (A := A₀ × A₀)).smul (-1 : ℚ)
    rwa [neg_mul, one_mul, neg_neg, neg_one_smul] at h
  have hT' : IsWeightedMalcevOOp (adRep ℚ (A₀ × A₀)) 1 T' :=
    isWeightedMalcevOOp_iff.mpr fun v w ↦ by
      ext
      · change ⁅(0 : A₀), (0 : A₀)⁆ = 0; exact MalcevRing.lie_self 0
      · dsimp [T', adRep_apply]; rw [one_smul]
        change ⁅-v.2, -w.2⁆ = -(⁅-v.2, w.2⁆ - ⁅-w.2, v.2⁆ + ⁅v.2, w.2⁆)
        simp only [MalcevRing.neg_lie, MalcevRing.lie_neg, neg_neg]
        rw [MalcevRing.lie_skew w.2 v.2]; abel
  let shift : MalcevHom ℚ (A₀ × A₀) (A₀ × A₀) :=
    { toFun := fun p ↦ (p.2, 0), map_add' := fun _ _ ↦ by ext <;> simp,
      map_smul' := fun _ _ ↦ by ext <;> simp,
      map_lie' := fun x y ↦ by
        ext
        · rfl
        · change (0 : A₀) = ⁅(0 : A₀), (0 : A₀)⁆; exact (MalcevRing.lie_self 0).symm }
  let f : WeightedMalcevOOpHom (adRep ℚ (A₀ × A₀)) T' (adRep ℚ (A₀ × A₀)) T :=
    { algHom := shift, modHom := shift,
      equivar := fun x v ↦ by
        ext
        · rfl
        · change (0 : A₀) = ⁅(0 : A₀), (0 : A₀)⁆; exact (MalcevRing.lie_self 0).symm,
      comm := fun v ↦ by ext <;> simp [shift, T, T'] }
  let u : A₀ := AltMalcev.of ⟨0, 0, ![1, 0, 0], 0⟩
  let w : A₀ := AltMalcev.of ⟨0, 0, 0, ![1, 0, 0]⟩
  refine ⟨hT, hT', f, WeightedOOpPostMalcev.of (0, u), WeightedOOpPostMalcev.of (0, w), ?_, ?_⟩
  · intro hz
    have hu := congrArg
      (fun p : WeightedOOpPostMalcev (1 : ℚ) T' hρ hT' ↦ p.toMod.1.toRing.v 0) hz
    change (1 : ℚ) = 0 at hu
    norm_num at hu
  · intro heq
    have ha := congrArg (fun p : A₀ × A₀ ↦ p.1.toRing.a) heq
    rw [WeightedOOpPostMalcev.tri_def, WeightedOOpPostMalcev.tri_def] at ha
    dsimp [adRep_apply, T, T', f, shift, WeightedOOpPostMalcev.toMod,
      WeightedOOpPostMalcev.of] at ha
    change (AltMalcev.toRing (⁅-u, w⁆ : A₀)).a = (AltMalcev.toRing (⁅(0 : A₀), w⁆)).a at ha
    have huw : ⁅u, w⁆.toRing.a = 1 := octonion_basis_bracket_a
    rw [MalcevRing.zero_lie, AltMalcev.toRing_zero, TauCeti.Octonion.zero_a,
      MalcevRing.neg_lie, AltMalcev.toRing_neg, TauCeti.Octonion.neg_a, huw] at ha
    norm_num at ha

/-- Explicit counterexample showing that omitting the weight factor `wt` breaks compatibility on
`AltMalcev (TauCeti.Octonion ℚ)`: for `wt = -1` and `P = LinearMap.id`,
`x ▷ y - y ▷ x + P ⁅x, y⁆ = 3 • ⁅x, y⁆ ≠ ⁅x, y⁆`. -/
theorem not_compatible_without_weight_invertibleRotaBaxter_octonion :
    IsMalcevRotaBaxterOp (-1 : ℚ) (LinearMap.id : AltMalcev (TauCeti.Octonion ℚ) →ₗ[ℚ] _) ∧
      ∃ x y : AltMalcev (TauCeti.Octonion ℚ),
        (⁅x, y⁆ - ⁅y, x⁆ + ⁅x, y⁆) ≠ ⁅x, y⁆ := by
  let a : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨0, 0, ![1, 0, 0], 0⟩
  let b : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨0, 0, 0, ![1, 0, 0]⟩
  refine ⟨isMalcevRotaBaxterOp_neg_one_id, a, b, fun heq ↦ ?_⟩
  have hab : ⁅a, b⁆.toRing.a = 1 := octonion_basis_bracket_a
  have ha := congrArg (fun z : AltMalcev (TauCeti.Octonion ℚ) ↦ z.toRing.a) heq
  rw [MalcevRing.lie_skew b a] at ha
  simp only [AltMalcev.toRing_add, AltMalcev.toRing_sub, AltMalcev.toRing_neg,
    TauCeti.Octonion.add_a, TauCeti.Octonion.sub_a, TauCeti.Octonion.neg_a, hab] at ha
  norm_num at ha

end GlobalPostMalcevResults

end Papers.arxiv_2206_03629
