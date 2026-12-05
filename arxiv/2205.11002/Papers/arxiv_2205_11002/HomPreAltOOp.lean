module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Harrathi, S. Mabrouk, O. Ncib, S.
   Silvestrov, "Dendrification of Hom-Malcev algebras", arXiv:2205.11002,
   https://arxiv.org/abs/2205.11002. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11002.HomAltQuadri

/-!
# $\mathcal{O}$-Operators and Rota-Baxter Operators on Hom-Pre-Alternative Algebras

Formalization of $\mathcal{O}$-operators and weight-zero Rota-Baxter operators on
Hom-pre-alternative algebras, induced total Hom-alternative $\mathcal{O}$-operators,
induced Hom-alternative quadri-algebras (including commuting Rota-Baxter pairs on Hom-alternative
algebras), and characteristic-zero counterexamples over `ℚ` for printed representation and
semidirect formulas from Section 5 (Definition 5.1, Proposition 5.1, Definition 5.4, Propositions
5.4–5.6, and Corollary 5.2) of Harrathi, Mabrouk, Ncib, and Silvestrov, *Dendrification of
Hom-Malcev algebras* (`arXiv:2205.11002v1`), under standard Lean axioms.

## Main declarations

- `IsHomPreAlternativeOOperator`, `HomPreAlternativeOOperator`,
  `HomAlternativeQuadriAlgebra.idOOperator`: $\mathcal{O}$-operators of Hom-pre-alternative
  algebras and the canonical identity $\mathcal{O}$-operator associated to
  `Q.toHorizontalPreAltRep`.
- `HomPreAlternativeRep.toTotalHomAlternativeRep`,
  `HomPreAlternativeOOperator.toTotalHomAlternativeOOperator`: passage from Hom-pre-alternative
  representations and $\mathcal{O}$-operators to the total Hom-alternative algebra
  `P.toHomAlgebra`.
- `HomPreAlternativeOOperator.toHomAlternativeQuadriAlgebra`,
  `HomPreAlternativeOOperator.toHomAlternativeQuadriAlgebra_verticalPreAlt_eq`: Hom-alternative
  quadri-algebras induced by Hom-pre-alternative $\mathcal{O}$-operators and agreement of their
  vertical Hom-pre-alternative structure with `T.toTotalHomAlternativeOOperator`.
- `IsHomPreAlternativeRotaBaxter`, `isHomPreAlternativeRotaBaxter_iff_oOperator_regular`,
  `HomPreAlternativeRotaBaxter`, `HomPreAlternativeRotaBaxter.toHomAlternativeQuadriAlgebra`:
  weight-zero Rota-Baxter operators on Hom-pre-alternative algebras, equivalence with regular
  $\mathcal{O}$-operators, and induced Hom-alternative quadri-algebras.
- `HomAlternativeRotaBaxter.commutingToHomPreAlternativeRotaBaxter`,
  `HomAlternativeRotaBaxter.commutingToQuadri`: Hom-alternative quadri-algebras induced by
  commuting pairs of weight-zero Rota-Baxter operators on Hom-alternative algebras.
- `ratSuccOnlyPreAlt`, `truncPoly3Mul`, `truncPoly3HomAlg`, `instIsHomAlternativeTruncPoly3`,
  `truncPoly3IntOp`, `truncPoly3IntPreAlt`, `printedPreAltRepEq4_false_on_regular`,
  `printedPreAltRepEq5_false_on_regular`, `printedPreAltRepEq6_false_on_regular`,
  `printedPreAltRepEq8_false_on_regular`, `printedSemidirectSucc_not_right_zero`:
  characteristic-zero counterexamples over `ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2205.11002v1`, Section 5, lines 1087–1114
  and 1277–1376):
  - Definition 5.4 and `\label{baxter1}`, `\label{baxter2}` —
    `IsHomPreAlternativeOOperator`, `HomPreAlternativeOOperator`, `IsHomPreAlternativeRotaBaxter`,
    `HomPreAlternativeRotaBaxter`, `isHomPreAlternativeRotaBaxter_iff_oOperator_regular`
  - Proposition 5.4 — `HomPreAlternativeRep.toTotalHomAlternativeRep`,
    `HomPreAlternativeOOperator.toTotalHomAlternativeOOperator`
  - Proposition 5.5 —
    `HomPreAlternativeOOperator.toHomAlternativeQuadriAlgebra`
  - Corollary 5.2 —
    `HomPreAlternativeRotaBaxter.toHomAlternativeQuadriAlgebra`
  - Proposition 5.6 —
    `HomAlternativeRotaBaxter.commutingToHomPreAlternativeRotaBaxter`,
    `HomAlternativeRotaBaxter.commutingToQuadri`

## Formalization Notes

- In Definition 5.1 (`\label{def:bimodhomprealt}`, `arXiv:2205.11002v1`, lines 1090–1102), the
  printed equations on lines 1095, 1096, 1097, and 1099 contain subscript/argument typos, and in
  Proposition 5.1 (line 1110) the semidirect formula writes `R_≻(x) a` for `R_≻(y) a`.
  Counterexamples over `ℚ` are proved in `printedPreAltRepEq4_false_on_regular`,
  `printedPreAltRepEq5_false_on_regular`, `printedPreAltRepEq6_false_on_regular`,
  `printedPreAltRepEq8_false_on_regular`, and `printedSemidirectSucc_not_right_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2205_11002

universe u v w

section PreAlternativeOOperatorsAndRotaBaxter

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {V : Type w} [AddCommGroup V] [Module R V]

/-- Predicate asserting that `T : V →ₗ[R] A` is an $\mathcal{O}$-operator of a
`HomPreAlternativeAlgebra` `P` associated to `rep : HomPreAlternativeRep P V`. -/
def IsHomPreAlternativeOOperator {P : HomPreAlternativeAlgebra R A}
    (rep : HomPreAlternativeRep P V) (T : V →ₗ[R] A) : Prop :=
  T.comp rep.β = P.twist.comp T ∧
    (∀ a b : V, P.succ (T a) (T b) = T (rep.L_succ (T a) b + rep.R_succ (T b) a)) ∧
    ∀ a b : V, P.prec (T a) (T b) = T (rep.L_prec (T a) b + rep.R_prec (T b) a)

/-- Characterization of `IsHomPreAlternativeOOperator`. -/
@[simp, grind =]
theorem isHomPreAlternativeOOperator_iff {P : HomPreAlternativeAlgebra R A}
    (rep : HomPreAlternativeRep P V) (T : V →ₗ[R] A) :
    IsHomPreAlternativeOOperator rep T ↔
      T.comp rep.β = P.twist.comp T ∧
        (∀ a b : V, P.succ (T a) (T b) = T (rep.L_succ (T a) b + rep.R_succ (T b) a)) ∧
        ∀ a b : V, P.prec (T a) (T b) = T (rep.L_prec (T a) b + rep.R_prec (T b) a) := Iff.rfl

/-- Bundled $\mathcal{O}$-operator `T : V →ₗ[R] A` of `P` associated to `rep`. -/
@[ext]
structure HomPreAlternativeOOperator {P : HomPreAlternativeAlgebra R A}
    (rep : HomPreAlternativeRep P V) where
  /-- Underlying `R`-linear map `V →ₗ[R] A`. -/
  toLinearMap : V →ₗ[R] A
  /-- Twist intertwining `T ∘ β = α ∘ T`. -/
  comm_twist : toLinearMap.comp rep.β = P.twist.comp toLinearMap
  /-- $\mathcal{O}$-operator identity for `≻`. -/
  map_succ_eq :
    ∀ a b : V, P.succ (toLinearMap a) (toLinearMap b) =
      toLinearMap (rep.L_succ (toLinearMap a) b + rep.R_succ (toLinearMap b) a)
  /-- $\mathcal{O}$-operator identity for `≺`. -/
  map_prec_eq :
    ∀ a b : V, P.prec (toLinearMap a) (toLinearMap b) =
      toLinearMap (rep.L_prec (toLinearMap a) b + rep.R_prec (toLinearMap b) a)

/-- **Total Hom-alternative representation** `(V, L_≺ + L_≻, R_≺ + R_≻, β)` of `P.toHomAlgebra`
induced by `rep : HomPreAlternativeRep P V` (characteristic-free). -/
def HomPreAlternativeRep.toTotalHomAlternativeRep {P : HomPreAlternativeAlgebra R A}
    (rep : HomPreAlternativeRep P V) : HomAlternativeRep P.toHomAlgebra V where
  𝔩 := rep.L
  𝔯 := rep.R_act
  β := rep.β
  comm_twist_left x := LinearMap.ext fun v ↦ by
    change rep.β (rep.L_prec x v + rep.L_succ x v) =
      rep.L_prec (P.twist x) (rep.β v) + rep.L_succ (P.twist x) (rep.β v)
    rw [map_add, rep.comm_L_prec_apply, rep.comm_L_succ_apply]
  comm_twist_right x := LinearMap.ext fun v ↦ by
    change rep.β (rep.R_prec x v + rep.R_succ x v) =
      rep.R_prec (P.twist x) (rep.β v) + rep.R_succ (P.twist x) (rep.β v)
    rw [map_add, rep.comm_R_prec_apply, rep.comm_R_succ_apply]
  left_alt x y := eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
    have e1 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq1 x y) v)
    have e5a := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq5 x y) v)
    have e5b := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq5 y x) v)
    have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) e1 e5a) e5b
    rw [add_zero, add_zero] at hsum
    change (rep.L_prec (P.totalMul x y + P.totalMul y x) +
        rep.L_succ (P.totalMul x y + P.totalMul y x)) (rep.β v) -
      ((rep.L_prec (P.twist x) + rep.L_succ (P.twist x)) (rep.L_prec y v + rep.L_succ y v) +
        (rep.L_prec (P.twist y) + rep.L_succ (P.twist y)) (rep.L_prec x v + rep.L_succ x v)) = 0
    simp only [HomPreAlternativeAlgebra.totalMul_apply, map_add, LinearMap.add_apply,
      LinearMap.comp_apply] at hsum ⊢; rw [← hsum]; abel
  left_mid_alt x y := eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
    have e10 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq10 x y) v)
    have e8 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq8 y x) v)
    have e6 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq6 y x) v)
    have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) e10 e8) e6
    rw [add_zero, add_zero] at hsum
    change (rep.L_prec (P.totalMul x y) + rep.L_succ (P.totalMul x y)) (rep.β v) +
        (rep.R_prec (P.twist y) + rep.R_succ (P.twist y)) (rep.L_prec x v + rep.L_succ x v) -
      (rep.L_prec (P.twist x) + rep.L_succ (P.twist x))
        ((rep.L_prec y v + rep.L_succ y v) + (rep.R_prec y v + rep.R_succ y v)) = 0
    simp only [HomPreAlternativeAlgebra.totalMul_apply, map_add, LinearMap.add_apply,
      LinearMap.comp_apply] at hsum ⊢; rw [← hsum]; abel
  mid_right_alt x y := eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
    have e2 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq2 x y) v)
    have e3 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq3 x y) v)
    have e4 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq4 x y) v)
    have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) e2 e3) e4
    rw [add_zero, add_zero] at hsum
    change (rep.R_prec (P.twist y) + rep.R_succ (P.twist y))
        ((rep.L_prec x v + rep.L_succ x v) + (rep.R_prec x v + rep.R_succ x v)) -
      ((rep.L_prec (P.twist x) + rep.L_succ (P.twist x)) (rep.R_prec y v + rep.R_succ y v) +
        (rep.R_prec (P.totalMul x y) + rep.R_succ (P.totalMul x y)) (rep.β v)) = 0
    simp only [HomPreAlternativeAlgebra.totalMul_apply, map_add, LinearMap.add_apply,
      LinearMap.comp_apply] at hsum ⊢; rw [← hsum]; abel
  right_alt x y := eq_of_sub_eq_zero <| LinearMap.ext fun v ↦ by
    have e9 := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq9 x y) v)
    have e7a := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq7 x y) v)
    have e7b := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq7 y x) v)
    have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) e9 e7a) e7b
    rw [add_zero, add_zero] at hsum
    change (rep.R_prec (P.twist y) + rep.R_succ (P.twist y)) (rep.R_prec x v + rep.R_succ x v) +
        (rep.R_prec (P.twist x) + rep.R_succ (P.twist x)) (rep.R_prec y v + rep.R_succ y v) -
      (rep.R_prec (P.totalMul x y + P.totalMul y x) +
        rep.R_succ (P.totalMul x y + P.totalMul y x)) (rep.β v) = 0
    simp only [HomPreAlternativeAlgebra.totalMul_apply, map_add, LinearMap.add_apply,
      LinearMap.comp_apply] at hsum ⊢; rw [← hsum]; abel

/-- Evaluation of `𝔩` on `rep.toTotalHomAlternativeRep`. -/
@[simp, grind =]
theorem HomPreAlternativeRep.toTotalHomAlternativeRep_𝔩_apply {P : HomPreAlternativeAlgebra R A}
    (rep : HomPreAlternativeRep P V) (x : A) (v : V) :
    rep.toTotalHomAlternativeRep.𝔩 x v = rep.L_prec x v + rep.L_succ x v := rfl

/-- Evaluation of `𝔯` on `rep.toTotalHomAlternativeRep`. -/
@[simp, grind =]
theorem HomPreAlternativeRep.toTotalHomAlternativeRep_𝔯_apply {P : HomPreAlternativeAlgebra R A}
    (rep : HomPreAlternativeRep P V) (x : A) (v : V) :
    rep.toTotalHomAlternativeRep.𝔯 x v = rep.R_prec x v + rep.R_succ x v := rfl

/-- Structure endomorphism `β` of `rep.toTotalHomAlternativeRep`. -/
@[simp, grind =]
theorem HomPreAlternativeRep.toTotalHomAlternativeRep_β {P : HomPreAlternativeAlgebra R A}
    (rep : HomPreAlternativeRep P V) : rep.toTotalHomAlternativeRep.β = rep.β := rfl

namespace HomPreAlternativeOOperator

variable {P : HomPreAlternativeAlgebra R A} {rep : HomPreAlternativeRep P V}

/-- `FunLike` instance on `HomPreAlternativeOOperator`. -/
instance instFunLike : FunLike (HomPreAlternativeOOperator rep) V A where
  coe T := T.toLinearMap; coe_injective T₁ T₂ h := by ext v; exact congrFun h v

/-- `LinearMapClass` instance on `HomPreAlternativeOOperator`. -/
instance instLinearMapClass : LinearMapClass (HomPreAlternativeOOperator rep) R V A where
  map_add T := T.toLinearMap.map_add; map_smulₛₗ T := T.toLinearMap.map_smul

/-- Evaluation of `T.toLinearMap` coerces to `T`. -/
@[simp, grind =]
theorem toLinearMap_apply (T : HomPreAlternativeOOperator rep) (v : V) :
    T.toLinearMap v = T v := rfl

/-- Pointwise twist intertwining `T(β(v)) = α(T(v))`. -/
@[simp, grind =]
theorem twist_apply (T : HomPreAlternativeOOperator rep) (v : V) :
    T (rep.β v) = P.twist (T v) := LinearMap.congr_fun T.comm_twist v

/-- Pointwise $\mathcal{O}$-operator identity for `≻`. -/
theorem succ_eq (T : HomPreAlternativeOOperator rep) (a b : V) :
    P.succ (T a) (T b) = T (rep.L_succ (T a) b + rep.R_succ (T b) a) := T.map_succ_eq a b

/-- Pointwise $\mathcal{O}$-operator identity for `≺`. -/
theorem prec_eq (T : HomPreAlternativeOOperator rep) (a b : V) :
    P.prec (T a) (T b) = T (rep.L_prec (T a) b + rep.R_prec (T b) a) := T.map_prec_eq a b

/-- Every bundled `HomPreAlternativeOOperator` satisfies `IsHomPreAlternativeOOperator`. -/
theorem isHomPreAlternativeOOperator (T : HomPreAlternativeOOperator rep) :
    IsHomPreAlternativeOOperator rep T.toLinearMap :=
  ⟨T.comm_twist, T.map_succ_eq, T.map_prec_eq⟩

/-- **Passage from Hom-pre-alternative $\mathcal{O}$-operators to Hom-alternative
$\mathcal{O}$-operators**. -/
def toTotalHomAlternativeOOperator (T : HomPreAlternativeOOperator rep) :
    HomAlternativeOOperator rep.toTotalHomAlternativeRep where
  toLinearMap := T.toLinearMap
  comm_twist := T.comm_twist.symm
  map_mul_eq a b := by
    change P.prec (T a) (T b) + P.succ (T a) (T b) =
      T ((rep.L_prec (T a) b + rep.L_succ (T a) b) + (rep.R_prec (T b) a + rep.R_succ (T b) a))
    rw [T.prec_eq a b, T.succ_eq a b, ← map_add]; congr 1; abel

/-- Evaluation of `T.toTotalHomAlternativeOOperator`. -/
@[simp, grind =]
theorem toTotalHomAlternativeOOperator_apply (T : HomPreAlternativeOOperator rep) (v : V) :
    T.toTotalHomAlternativeOOperator v = T v := rfl

/-- Unapplied `toLinearMap` of `T.toTotalHomAlternativeOOperator`. -/
theorem toTotalHomAlternativeOOperator_toLinearMap (T : HomPreAlternativeOOperator rep) :
    T.toTotalHomAlternativeOOperator.toLinearMap = T.toLinearMap := rfl

private lemma oop_total_eq (T : HomPreAlternativeOOperator rep) (x y : V) :
    T (rep.L_succ (T x) y + rep.R_succ (T y) x + rep.R_prec (T y) x + rep.L_prec (T x) y) =
      P.prec (T x) (T y) + P.succ (T x) (T y) := by
  have hsum :
      rep.L_succ (T x) y + rep.R_succ (T y) x + rep.R_prec (T y) x + rep.L_prec (T x) y =
        (rep.L_prec (T x) y + rep.R_prec (T y) x) +
          (rep.L_succ (T x) y + rep.R_succ (T y) x) := by abel
  rw [hsum, map_add, ← T.prec_eq x y, ← T.succ_eq x y]

private lemma oop_prec_eq (T : HomPreAlternativeOOperator rep) (x y : V) :
    T (rep.R_prec (T y) x + rep.L_prec (T x) y) = P.prec (T x) (T y) := by
  rw [add_comm]; exact (T.prec_eq x y).symm

private lemma oop_succ_eq (T : HomPreAlternativeOOperator rep) (x y : V) :
    T (rep.R_succ (T y) x + rep.L_succ (T x) y) = P.succ (T x) (T y) := by
  rw [add_comm]; exact (T.succ_eq x y).symm

/-- **Hom-alternative quadri-algebra induced by a Hom-pre-alternative $\mathcal{O}$-operator**:
`a ↘ b = L_≻(T a) b`, `a ↗ b = R_≻(T b) a`, `a ↙ b = L_≺(T a) b`, `a ↖ b = R_≺(T b) a`. -/
def toHomAlternativeQuadriAlgebra (T : HomPreAlternativeOOperator rep) :
    HomAlternativeQuadriAlgebra R V where
  nw := (rep.R_prec.comp T.toLinearMap).flip
  sw := rep.L_prec.comp T.toLinearMap
  ne := (rep.R_succ.comp T.toLinearMap).flip
  se := rep.L_succ.comp T.toLinearMap
  twist := rep.β
  map_nw' a b := by
    change rep.β (rep.R_prec (T b) a) = rep.R_prec (T (rep.β b)) (rep.β a)
    rw [rep.comm_R_prec_apply, T.twist_apply]
  map_sw' a b := by
    change rep.β (rep.L_prec (T a) b) = rep.L_prec (T (rep.β a)) (rep.β b)
    rw [rep.comm_L_prec_apply, T.twist_apply]
  map_ne' a b := by
    change rep.β (rep.R_succ (T b) a) = rep.R_succ (T (rep.β b)) (rep.β a)
    rw [rep.comm_R_succ_apply, T.twist_apply]
  map_se' a b := by
    change rep.β (rep.L_succ (T a) b) = rep.L_succ (T (rep.β a)) (rep.β b)
    rw [rep.comm_L_succ_apply, T.twist_apply]
  ax_rm a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq3 (T b) (T c)) a)
    simp only [HomPreAlternativeAlgebra.totalMul_apply, LinearMap.comp_apply, LinearMap.add_apply,
      map_add] at h
    change rep.R_prec (T (rep.β c)) (rep.R_prec (T b) a) -
        rep.R_prec (T (rep.L_succ (T b) c + rep.R_succ (T c) b +
          rep.R_prec (T c) b + rep.L_prec (T b) c)) (rep.β a) +
      (rep.R_prec (T (rep.β c)) (rep.L_succ (T b) a) -
        rep.L_succ (T (rep.β b)) (rep.R_prec (T c) a)) = 0
    rw [T.twist_apply b, T.twist_apply c, T.oop_total_eq b c, map_add, LinearMap.add_apply, ← h]
    abel
  ax_rr a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq9 (T c) (T b)) a)
    simp only [HomPreAlternativeAlgebra.totalMul_apply, LinearMap.comp_apply, LinearMap.add_apply,
      map_add] at h
    change rep.R_prec (T (rep.β c)) (rep.R_prec (T b) a) -
        rep.R_prec (T (rep.L_succ (T b) c + rep.R_succ (T c) b +
          rep.R_prec (T c) b + rep.L_prec (T b) c)) (rep.β a) +
      (rep.R_prec (T (rep.β b)) (rep.R_prec (T c) a) -
        rep.R_prec (T (rep.L_succ (T c) b + rep.R_succ (T b) c +
          rep.R_prec (T b) c + rep.L_prec (T c) b)) (rep.β a)) = 0
    rw [T.twist_apply b, T.twist_apply c, T.oop_total_eq b c, T.oop_total_eq c b, map_add,
      map_add, LinearMap.add_apply, LinearMap.add_apply, ← h]; abel
  ax_nw a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq4 (T b) (T c)) a)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at h
    change rep.R_prec (T (rep.β c)) (rep.R_succ (T b) a) -
        rep.R_succ (T (rep.R_prec (T c) b + rep.L_prec (T b) c)) (rep.β a) +
      (rep.R_prec (T (rep.β c)) (rep.L_prec (T b) a) -
        rep.L_prec (T (rep.β b)) (rep.R_succ (T c) a + rep.R_prec (T c) a)) = 0
    rw [T.twist_apply b, T.twist_apply c, T.oop_prec_eq b c, map_add, ← h]; abel
  ax_nne a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq7 (T c) (T b)) a)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at h
    change rep.R_prec (T (rep.β c)) (rep.R_succ (T b) a) -
        rep.R_succ (T (rep.R_prec (T c) b + rep.L_prec (T b) c)) (rep.β a) +
      (rep.R_succ (T (rep.β b)) (rep.R_succ (T c) a + rep.R_prec (T c) a) -
        rep.R_succ (T (rep.R_succ (T b) c + rep.L_succ (T c) b)) (rep.β a)) = 0
    rw [T.twist_apply b, T.twist_apply c, T.oop_prec_eq b c, T.oop_succ_eq c b, map_add, ← h]
    abel
  ax_nee a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq2 (T b) (T c)) a)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at h
    change rep.R_succ (T (rep.β c)) (rep.R_succ (T b) a + rep.R_prec (T b) a) -
        rep.R_succ (T (rep.R_succ (T c) b + rep.L_succ (T b) c)) (rep.β a) +
      (rep.R_succ (T (rep.β c)) (rep.L_succ (T b) a + rep.L_prec (T b) a) -
        rep.L_succ (T (rep.β b)) (rep.R_succ (T c) a)) = 0
    rw [T.twist_apply b, T.twist_apply c, T.oop_succ_eq b c, map_add, map_add, ← h]; abel
  ax_wsw a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq10 (T a) (T c)) b)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at h
    change rep.R_prec (T (rep.β c)) (rep.L_prec (T a) b) -
        rep.L_prec (T (rep.β a)) (rep.R_succ (T c) b + rep.R_prec (T c) b) +
      (rep.L_prec (T (rep.R_prec (T c) a + rep.L_prec (T a) c)) (rep.β b) -
        rep.L_prec (T (rep.β a)) (rep.L_succ (T c) b + rep.L_prec (T c) b)) = 0
    rw [T.twist_apply a, T.twist_apply c, T.oop_prec_eq a c, map_add, map_add, ← h]; abel
  ax_sws a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq5 (T b) (T a)) c)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at h
    change rep.L_prec (T (rep.R_prec (T b) a + rep.L_prec (T a) b)) (rep.β c) -
        rep.L_prec (T (rep.β a)) (rep.L_succ (T b) c + rep.L_prec (T b) c) +
      (rep.L_prec (T (rep.R_succ (T a) b + rep.L_succ (T b) a)) (rep.β c) -
        rep.L_succ (T (rep.β b)) (rep.L_prec (T a) c)) = 0
    rw [T.twist_apply a, T.twist_apply b, T.oop_prec_eq a b, T.oop_succ_eq b a, map_add, ← h]
    abel
  ax_ml a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq6 (T c) (T a)) b)
    simp only [HomPreAlternativeAlgebra.totalMul_apply, LinearMap.comp_apply, LinearMap.add_apply,
      map_add] at h
    change rep.R_prec (T (rep.β c)) (rep.L_succ (T a) b) -
        rep.L_succ (T (rep.β a)) (rep.R_prec (T c) b) +
      (rep.L_succ (T (rep.L_succ (T a) c + rep.R_succ (T c) a +
          rep.R_prec (T c) a + rep.L_prec (T a) c)) (rep.β b) -
        rep.L_succ (T (rep.β a)) (rep.L_succ (T c) b)) = 0
    rw [T.twist_apply a, T.twist_apply c, T.oop_total_eq a c, map_add, LinearMap.add_apply, ← h]
    abel
  ax_ll a b c := by
    have h := sub_eq_zero.mpr (LinearMap.congr_fun (rep.eq1 (T a) (T b)) c)
    simp only [HomPreAlternativeAlgebra.totalMul_apply, LinearMap.comp_apply, LinearMap.add_apply,
      map_add] at h
    change rep.L_succ (T (rep.L_succ (T a) b + rep.R_succ (T b) a +
        rep.R_prec (T b) a + rep.L_prec (T a) b)) (rep.β c) -
        rep.L_succ (T (rep.β a)) (rep.L_succ (T b) c) +
      (rep.L_succ (T (rep.L_succ (T b) a + rep.R_succ (T a) b +
          rep.R_prec (T a) b + rep.L_prec (T b) a)) (rep.β c) -
        rep.L_succ (T (rep.β b)) (rep.L_succ (T a) c)) = 0
    rw [T.twist_apply a, T.twist_apply b, T.oop_total_eq a b, T.oop_total_eq b a, map_add,
      map_add, LinearMap.add_apply, LinearMap.add_apply, ← h]; abel

/-- Evaluation of `se` (`↘`) on `T.toHomAlternativeQuadriAlgebra`: `a ↘ b = L_≻(T a) b`. -/
@[simp, grind =]
theorem toHomAlternativeQuadriAlgebra_se_apply (T : HomPreAlternativeOOperator rep) (a b : V) :
    T.toHomAlternativeQuadriAlgebra.se a b = rep.L_succ (T a) b := rfl

/-- Evaluation of `ne` (`↗`) on `T.toHomAlternativeQuadriAlgebra`: `a ↗ b = R_≻(T b) a`. -/
@[simp, grind =]
theorem toHomAlternativeQuadriAlgebra_ne_apply (T : HomPreAlternativeOOperator rep) (a b : V) :
    T.toHomAlternativeQuadriAlgebra.ne a b = rep.R_succ (T b) a := rfl

/-- Evaluation of `sw` (`↙`) on `T.toHomAlternativeQuadriAlgebra`: `a ↙ b = L_≺(T a) b`. -/
@[simp, grind =]
theorem toHomAlternativeQuadriAlgebra_sw_apply (T : HomPreAlternativeOOperator rep) (a b : V) :
    T.toHomAlternativeQuadriAlgebra.sw a b = rep.L_prec (T a) b := rfl

/-- Evaluation of `nw` (`↖`) on `T.toHomAlternativeQuadriAlgebra`: `a ↖ b = R_≺(T b) a`. -/
@[simp, grind =]
theorem toHomAlternativeQuadriAlgebra_nw_apply (T : HomPreAlternativeOOperator rep) (a b : V) :
    T.toHomAlternativeQuadriAlgebra.nw a b = rep.R_prec (T b) a := rfl

/-- Twisting map of `T.toHomAlternativeQuadriAlgebra` is `rep.β`. -/
@[simp, grind =]
theorem toHomAlternativeQuadriAlgebra_twist (T : HomPreAlternativeOOperator rep) :
    T.toHomAlternativeQuadriAlgebra.twist = rep.β := rfl

/-- Vertical Hom-pre-alternative compatibility: `T.toHomAlternativeQuadriAlgebra.verticalPreAlt`
coincides with `T.toTotalHomAlternativeOOperator.toHomPreAlternativeAlgebra`. -/
theorem toHomAlternativeQuadriAlgebra_verticalPreAlt_eq (T : HomPreAlternativeOOperator rep) :
    T.toHomAlternativeQuadriAlgebra.verticalPreAlt =
      T.toTotalHomAlternativeOOperator.toHomPreAlternativeAlgebra := by
  ext a b
  · simp only [HomAlternativeQuadriAlgebra.verticalPreAlt_prec_apply,
      toHomAlternativeQuadriAlgebra_ne_apply, toHomAlternativeQuadriAlgebra_nw_apply,
      HomAlternativeOOperator.toHomPreAlternativeAlgebra_prec_apply,
      HomPreAlternativeRep.toTotalHomAlternativeRep_𝔯_apply, toTotalHomAlternativeOOperator_apply]
    abel
  · simp only [HomAlternativeQuadriAlgebra.verticalPreAlt_succ_apply,
      toHomAlternativeQuadriAlgebra_se_apply, toHomAlternativeQuadriAlgebra_sw_apply,
      HomAlternativeOOperator.toHomPreAlternativeAlgebra_succ_apply,
      HomPreAlternativeRep.toTotalHomAlternativeRep_𝔩_apply, toTotalHomAlternativeOOperator_apply]
    abel
  · rfl

end HomPreAlternativeOOperator

/-- **Identity $\mathcal{O}$-operator** `LinearMap.id` on `Q.horizontalPreAlt` associated to
`Q.toHorizontalPreAltRep`. -/
def HomAlternativeQuadriAlgebra.idOOperator (Q : HomAlternativeQuadriAlgebra R A) :
    HomPreAlternativeOOperator Q.toHorizontalPreAltRep where
  toLinearMap := LinearMap.id
  comm_twist := rfl
  map_succ_eq a b := by
    simp only [LinearMap.id_apply, HomAlternativeQuadriAlgebra.horizontalPreAlt_succ_apply,
      HomAlternativeQuadriAlgebra.toHorizontalPreAltRep_L_succ_apply,
      HomAlternativeQuadriAlgebra.toHorizontalPreAltRep_R_succ_apply, add_comm]
  map_prec_eq a b := by
    simp only [LinearMap.id_apply, HomAlternativeQuadriAlgebra.horizontalPreAlt_prec_apply,
      HomAlternativeQuadriAlgebra.toHorizontalPreAltRep_L_prec_apply,
      HomAlternativeQuadriAlgebra.toHorizontalPreAltRep_R_prec_apply, add_comm]

/-- Evaluation of `Q.idOOperator`. -/
@[simp, grind =]
theorem HomAlternativeQuadriAlgebra.idOOperator_apply (Q : HomAlternativeQuadriAlgebra R A)
    (x : A) : Q.idOOperator x = x := rfl

/-- Unapplied `toLinearMap` of `Q.idOOperator`. -/
theorem HomAlternativeQuadriAlgebra.idOOperator_toLinearMap
    (Q : HomAlternativeQuadriAlgebra R A) :
    Q.idOOperator.toLinearMap = LinearMap.id := rfl

/-- Applying `toHomAlternativeQuadriAlgebra` to `Q.idOOperator` recovers `Q` identically. -/
@[simp, grind =]
theorem HomAlternativeQuadriAlgebra.idOOperator_toHomAlternativeQuadriAlgebra
    (Q : HomAlternativeQuadriAlgebra R A) : Q.idOOperator.toHomAlternativeQuadriAlgebra = Q := by
  ext x y <;> rfl

/-- Predicate asserting that `R_op : A →ₗ[R] A` is a Rota-Baxter operator of weight `0` on `P`. -/
def IsHomPreAlternativeRotaBaxter (P : HomPreAlternativeAlgebra R A) (R_op : A →ₗ[R] A) : Prop :=
  R_op.comp P.twist = P.twist.comp R_op ∧
    (∀ x y : A, P.succ (R_op x) (R_op y) = R_op (P.succ x (R_op y) + P.succ (R_op x) y)) ∧
    ∀ x y : A, P.prec (R_op x) (R_op y) = R_op (P.prec x (R_op y) + P.prec (R_op x) y)

/-- Characterization of `IsHomPreAlternativeRotaBaxter`. -/
@[simp, grind =]
theorem isHomPreAlternativeRotaBaxter_iff (P : HomPreAlternativeAlgebra R A) (R_op : A →ₗ[R] A) :
    IsHomPreAlternativeRotaBaxter P R_op ↔
      R_op.comp P.twist = P.twist.comp R_op ∧
        (∀ x y : A, P.succ (R_op x) (R_op y) = R_op (P.succ x (R_op y) + P.succ (R_op x) y)) ∧
        ∀ x y : A, P.prec (R_op x) (R_op y) = R_op (P.prec x (R_op y) + P.prec (R_op x) y) :=
  Iff.rfl

/-- **Characterization of Rota-Baxter operators on Hom-pre-alternative algebras**. -/
theorem isHomPreAlternativeRotaBaxter_iff_oOperator_regular (P : HomPreAlternativeAlgebra R A)
    (R_op : A →ₗ[R] A) :
    IsHomPreAlternativeRotaBaxter P R_op ↔ IsHomPreAlternativeOOperator P.regularRep R_op := by
  refine ⟨fun ⟨hc, hs, hp⟩ ↦ ⟨hc, fun x y ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨hc, hs, hp⟩ ↦ ⟨hc, fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · change P.succ (R_op x) (R_op y) = R_op (P.succ (R_op x) y + P.succ x (R_op y))
    rw [add_comm]; exact hs x y
  · change P.prec (R_op x) (R_op y) = R_op (P.prec (R_op x) y + P.prec x (R_op y))
    rw [add_comm]; exact hp x y
  · rw [add_comm]; exact hs x y
  · rw [add_comm]; exact hp x y

/-- Bundled Rota-Baxter operator of weight `0` on a `HomPreAlternativeAlgebra` `P`. -/
@[ext]
structure HomPreAlternativeRotaBaxter (P : HomPreAlternativeAlgebra R A) where
  /-- Underlying `R`-linear operator `A →ₗ[R] A`. -/
  toLinearMap : A →ₗ[R] A
  /-- Twist commutation `R_op ∘ α = α ∘ R_op`. -/
  comm_twist : toLinearMap.comp P.twist = P.twist.comp toLinearMap
  /-- Weight-zero Rota-Baxter identity for `≻`. -/
  rota_baxter_succ :
    ∀ x y : A, P.succ (toLinearMap x) (toLinearMap y) =
      toLinearMap (P.succ x (toLinearMap y) + P.succ (toLinearMap x) y)
  /-- Weight-zero Rota-Baxter identity for `≺`. -/
  rota_baxter_prec :
    ∀ x y : A, P.prec (toLinearMap x) (toLinearMap y) =
      toLinearMap (P.prec x (toLinearMap y) + P.prec (toLinearMap x) y)

namespace HomPreAlternativeRotaBaxter

variable {P : HomPreAlternativeAlgebra R A}

/-- `FunLike` instance on `HomPreAlternativeRotaBaxter`. -/
instance instFunLike : FunLike (HomPreAlternativeRotaBaxter P) A A where
  coe R_op := R_op.toLinearMap; coe_injective R₁ R₂ h := by ext x; exact congrFun h x

/-- `LinearMapClass` instance on `HomPreAlternativeRotaBaxter`. -/
instance instLinearMapClass : LinearMapClass (HomPreAlternativeRotaBaxter P) R A A where
  map_add R_op := R_op.toLinearMap.map_add; map_smulₛₗ R_op := R_op.toLinearMap.map_smul

/-- Evaluation of `R_op.toLinearMap` coerces to `R_op`. -/
@[simp, grind =]
theorem toLinearMap_apply (R_op : HomPreAlternativeRotaBaxter P) (x : A) :
    R_op.toLinearMap x = R_op x := rfl

/-- Pointwise twist commutation `R_op(α(x)) = α(R_op(x))`. -/
@[simp, grind =]
theorem twist_apply (R_op : HomPreAlternativeRotaBaxter P) (x : A) :
    R_op (P.twist x) = P.twist (R_op x) := LinearMap.congr_fun R_op.comm_twist x

/-- Pointwise Rota-Baxter identity for `≻`. -/
theorem succ_eq (R_op : HomPreAlternativeRotaBaxter P) (x y : A) :
    P.succ (R_op x) (R_op y) = R_op (P.succ x (R_op y) + P.succ (R_op x) y) :=
  R_op.rota_baxter_succ x y

/-- Pointwise Rota-Baxter identity for `≺`. -/
theorem prec_eq (R_op : HomPreAlternativeRotaBaxter P) (x y : A) :
    P.prec (R_op x) (R_op y) = R_op (P.prec x (R_op y) + P.prec (R_op x) y) :=
  R_op.rota_baxter_prec x y

/-- Every bundled `HomPreAlternativeRotaBaxter` satisfies `IsHomPreAlternativeRotaBaxter`. -/
theorem isHomPreAlternativeRotaBaxter (R_op : HomPreAlternativeRotaBaxter P) :
    IsHomPreAlternativeRotaBaxter P R_op.toLinearMap :=
  ⟨R_op.comm_twist, R_op.rota_baxter_succ, R_op.rota_baxter_prec⟩

/-- Viewing `R_op` as an $\mathcal{O}$-operator associated to `P.regularRep`. -/
def toHomPreAlternativeOOperator (R_op : HomPreAlternativeRotaBaxter P) :
    HomPreAlternativeOOperator P.regularRep where
  toLinearMap := R_op.toLinearMap
  comm_twist := R_op.comm_twist
  map_succ_eq x y := by
    change P.succ (R_op x) (R_op y) = R_op (P.succ (R_op x) y + P.succ x (R_op y))
    rw [add_comm]; exact R_op.succ_eq x y
  map_prec_eq x y := by
    change P.prec (R_op x) (R_op y) = R_op (P.prec (R_op x) y + P.prec x (R_op y))
    rw [add_comm]; exact R_op.prec_eq x y

/-- Evaluation of `R_op.toHomPreAlternativeOOperator`. -/
@[simp, grind =]
theorem toHomPreAlternativeOOperator_apply (R_op : HomPreAlternativeRotaBaxter P) (x : A) :
    R_op.toHomPreAlternativeOOperator x = R_op x := rfl

/-- Unapplied `toLinearMap` of `R_op.toHomPreAlternativeOOperator`. -/
theorem toHomPreAlternativeOOperator_toLinearMap (R_op : HomPreAlternativeRotaBaxter P) :
    R_op.toHomPreAlternativeOOperator.toLinearMap = R_op.toLinearMap := rfl

/-- **Hom-alternative quadri-algebra induced by a weight-zero Rota-Baxter operator** on `P`:
`x ↗ y = x ≻ R_op(y)`, `x ↘ y = R_op(x) ≻ y`, `x ↙ y = R_op(x) ≺ y`,
`x ↖ y = x ≺ R_op(y)`. -/
def toHomAlternativeQuadriAlgebra (R_op : HomPreAlternativeRotaBaxter P) :
    HomAlternativeQuadriAlgebra R A :=
  R_op.toHomPreAlternativeOOperator.toHomAlternativeQuadriAlgebra

/-- Evaluation of `ne` (`↗`) on `R_op.toHomAlternativeQuadriAlgebra`. -/
@[simp, grind =]
theorem toHomAlternativeQuadriAlgebra_ne_apply (R_op : HomPreAlternativeRotaBaxter P) (x y : A) :
    R_op.toHomAlternativeQuadriAlgebra.ne x y = P.succ x (R_op y) := rfl

/-- Evaluation of `se` (`↘`) on `R_op.toHomAlternativeQuadriAlgebra`. -/
@[simp, grind =]
theorem toHomAlternativeQuadriAlgebra_se_apply (R_op : HomPreAlternativeRotaBaxter P) (x y : A) :
    R_op.toHomAlternativeQuadriAlgebra.se x y = P.succ (R_op x) y := rfl

/-- Evaluation of `sw` (`↙`) on `R_op.toHomAlternativeQuadriAlgebra`. -/
@[simp, grind =]
theorem toHomAlternativeQuadriAlgebra_sw_apply (R_op : HomPreAlternativeRotaBaxter P) (x y : A) :
    R_op.toHomAlternativeQuadriAlgebra.sw x y = P.prec (R_op x) y := rfl

/-- Evaluation of `nw` (`↖`) on `R_op.toHomAlternativeQuadriAlgebra`. -/
@[simp, grind =]
theorem toHomAlternativeQuadriAlgebra_nw_apply (R_op : HomPreAlternativeRotaBaxter P) (x y : A) :
    R_op.toHomAlternativeQuadriAlgebra.nw x y = P.prec x (R_op y) := rfl

/-- Twisting map of `R_op.toHomAlternativeQuadriAlgebra` is `P.twist`. -/
@[simp, grind =]
theorem toHomAlternativeQuadriAlgebra_twist (R_op : HomPreAlternativeRotaBaxter P) :
    R_op.toHomAlternativeQuadriAlgebra.twist = P.twist := rfl

end HomPreAlternativeRotaBaxter

namespace HomAlternativeRotaBaxter

variable {H : HomAlgebra R A} [H.IsHomAlternative]

/-- **Commuting Rota-Baxter pair induces a Hom-pre-alternative Rota-Baxter operator**: `R₂` is a
weight-zero Rota-Baxter operator on `R₁.toHomPreAlternativeAlgebra` whenever `R₁` and `R₂`
commute. -/
def commutingToHomPreAlternativeRotaBaxter (R₁ R₂ : HomAlternativeRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) :
    HomPreAlternativeRotaBaxter R₁.toHomPreAlternativeAlgebra where
  toLinearMap := R₂.toLinearMap
  comm_twist := R₂.comm_twist
  rota_baxter_succ x y := by
    have hc : ∀ u : A, R₁ (R₂ u) = R₂ (R₁ u) := LinearMap.congr_fun hcomm
    change H.mul (R₁ (R₂ x)) (R₂ y) = R₂ (H.mul (R₁ x) (R₂ y) + H.mul (R₁ (R₂ x)) y)
    have hrb : H.mul (R₂ (R₁ x)) (R₂ y) = R₂ (H.mul (R₂ (R₁ x)) y + H.mul (R₁ x) (R₂ y)) :=
      R₂.rota_baxter (R₁ x) y
    rw [hc x, hrb, add_comm]
  rota_baxter_prec x y := by
    have hc : ∀ u : A, R₁ (R₂ u) = R₂ (R₁ u) := LinearMap.congr_fun hcomm
    change H.mul (R₂ x) (R₁ (R₂ y)) = R₂ (H.mul x (R₁ (R₂ y)) + H.mul (R₂ x) (R₁ y))
    have hrb : H.mul (R₂ x) (R₂ (R₁ y)) = R₂ (H.mul (R₂ x) (R₁ y) + H.mul x (R₂ (R₁ y))) :=
      R₂.rota_baxter x (R₁ y)
    rw [hc y, hrb, add_comm]

/-- Evaluation of `commutingToHomPreAlternativeRotaBaxter`. -/
@[simp, grind =]
theorem commutingToHomPreAlternativeRotaBaxter_apply (R₁ R₂ : HomAlternativeRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) (x : A) :
    commutingToHomPreAlternativeRotaBaxter R₁ R₂ hcomm x = R₂ x := rfl

/-- Unapplied `toLinearMap` of `commutingToHomPreAlternativeRotaBaxter`. -/
theorem commutingToHomPreAlternativeRotaBaxter_toLinearMap (R₁ R₂ : HomAlternativeRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) :
    (commutingToHomPreAlternativeRotaBaxter R₁ R₂ hcomm).toLinearMap = R₂.toLinearMap := rfl

/-- **Hom-alternative quadri-algebra induced by two commuting Rota-Baxter operators** `R₁, R₂`:
`x ↘ y = R₁(R₂(x)) * y`, `x ↗ y = R₁(x) * R₂(y)`, `x ↙ y = R₂(x) * R₁(y)`,
`x ↖ y = x * R₁(R₂(y))`. -/
def commutingToQuadri (R₁ R₂ : HomAlternativeRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) :
    HomAlternativeQuadriAlgebra R A :=
  (commutingToHomPreAlternativeRotaBaxter R₁ R₂ hcomm).toHomAlternativeQuadriAlgebra

/-- Evaluation of `se` (`↘`) on `commutingToQuadri`: `x ↘ y = R₁(R₂(x)) * y`. -/
@[simp, grind =]
theorem commutingToQuadri_se_apply (R₁ R₂ : HomAlternativeRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) (x y : A) :
    (commutingToQuadri R₁ R₂ hcomm).se x y = H.mul (R₁ (R₂ x)) y := rfl

/-- Evaluation of `ne` (`↗`) on `commutingToQuadri`: `x ↗ y = R₁(x) * R₂(y)`. -/
@[simp, grind =]
theorem commutingToQuadri_ne_apply (R₁ R₂ : HomAlternativeRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) (x y : A) :
    (commutingToQuadri R₁ R₂ hcomm).ne x y = H.mul (R₁ x) (R₂ y) := rfl

/-- Evaluation of `sw` (`↙`) on `commutingToQuadri`: `x ↙ y = R₂(x) * R₁(y)`. -/
@[simp, grind =]
theorem commutingToQuadri_sw_apply (R₁ R₂ : HomAlternativeRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) (x y : A) :
    (commutingToQuadri R₁ R₂ hcomm).sw x y = H.mul (R₂ x) (R₁ y) := rfl

/-- Evaluation of `nw` (`↖`) on `commutingToQuadri`: `x ↖ y = x * R₁(R₂(y))`. -/
@[simp, grind =]
theorem commutingToQuadri_nw_apply (R₁ R₂ : HomAlternativeRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) (x y : A) :
    (commutingToQuadri R₁ R₂ hcomm).nw x y = H.mul x (R₁ (R₂ y)) := rfl

/-- Twisting map of `commutingToQuadri` is `H.twist`. -/
@[simp, grind =]
theorem commutingToQuadri_twist (R₁ R₂ : HomAlternativeRotaBaxter H)
    (hcomm : R₁.toLinearMap.comp R₂.toLinearMap = R₂.toLinearMap.comp R₁.toLinearMap) :
    (commutingToQuadri R₁ R₂ hcomm).twist = H.twist := rfl

end HomAlternativeRotaBaxter

end PreAlternativeOOperatorsAndRotaBaxter

section ErrataCounterexamples

/-- Genuine characteristic-zero `HomPreAlternativeAlgebra ℚ ℚ` with `x ≺ y = 0`, `x ≻ y = x * y`,
and `twist = id`. -/
def ratSuccOnlyPreAlt : HomPreAlternativeAlgebra ℚ ℚ where
  prec := 0
  succ := LinearMap.mul ℚ ℚ
  twist := LinearMap.id
  map_prec' _ _ := rfl
  map_succ' _ _ := rfl
  ax1 _ y _ := by change (0 - 0 : ℚ) + (0 - y * 0) = 0; ring
  ax2 _ _ _ := by change (0 - 0 : ℚ) + (0 - 0) = 0; ring
  ax3 x y z := by change (0 + x * y) * z - x * (y * z) + (0 - x * 0) = 0; ring
  ax4 x y z := by change (0 + x * y) * z - x * (y * z) + ((0 + y * x) * z - y * (x * z)) = 0; ring

/-- Multiplication on the truncated polynomial algebra `ℚ[ε] / (ε³)`. -/
def truncPoly3Mul : (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ) where
  toFun p :=
    { toFun q := (p.1 * q.1, p.1 * q.2.1 + p.2.1 * q.1,
        p.1 * q.2.2 + p.2.1 * q.2.1 + p.2.2 * q.1)
      map_add' _ _ := by ext <;> dsimp <;> ring
      map_smul' _ _ := by ext <;> dsimp <;> ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext <;> dsimp <;> ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext <;> dsimp <;> ring

/-- Untwisted `HomAlgebra ℚ (ℚ × ℚ × ℚ)` structure on `ℚ[ε] / (ε³)`. -/
def truncPoly3HomAlg : HomAlgebra ℚ (ℚ × ℚ × ℚ) where
  twist := LinearMap.id; mul := truncPoly3Mul; map_mul' _ _ := rfl

/-- `truncPoly3HomAlg` is associative and hence Hom-alternative. -/
instance instIsHomAlternativeTruncPoly3 : truncPoly3HomAlg.IsHomAlternative where
  left_hom_alt x y := by
    ext <;> simp [HomAlgebra.homAssociator_def, truncPoly3HomAlg, truncPoly3Mul] <;> ring
  right_hom_alt x y := by
    ext <;> simp [HomAlgebra.homAssociator_def, truncPoly3HomAlg, truncPoly3Mul] <;> ring

/-- Weight-zero Rota-Baxter integration operator `(a, b, c) ↦ (0, a, b / 2)` on `ℚ[ε] / (ε³)`. -/
def truncPoly3IntOp : HomAlternativeRotaBaxter truncPoly3HomAlg where
  toLinearMap :=
    { toFun p := (0, p.1, (1 / 2 : ℚ) * p.2.1)
      map_add' _ _ := by ext <;> dsimp <;> ring
      map_smul' _ _ := by ext <;> dsimp <;> ring }
  comm_twist := rfl
  rota_baxter x y := by ext <;> simp [truncPoly3HomAlg, truncPoly3Mul]; ring

/-- Genuine characteristic-zero `HomPreAlternativeAlgebra ℚ (ℚ × ℚ × ℚ)` induced by
`truncPoly3IntOp`. -/
def truncPoly3IntPreAlt : HomPreAlternativeAlgebra ℚ (ℚ × ℚ × ℚ) :=
  truncPoly3IntOp.toHomPreAlternativeAlgebra

/-- Counterexample over `ℚ` showing the printed fourth representation identity fails at `1, 1, 1`
(`0 ≠ 1`). -/
theorem printedPreAltRepEq4_false_on_regular :
    let P := ratSuccOnlyPreAlt
    let rep := P.regularRep
    let x : ℚ := 1; let y : ℚ := 1; let v : ℚ := 1
    rep.R_prec (P.twist y) (rep.R_succ x v) + rep.R_succ (P.twist y) (rep.L_prec x v) ≠
      rep.L_prec (P.twist x) (rep.R_act y v) + rep.R_succ (P.totalMul x y) (rep.β v) := by
  dsimp only
  change (0 : ℚ) + 0 * 1 ≠ 0 + 1 * (0 + 1 * 1)
  norm_num

/-- Counterexample over `ℚ` showing the printed fifth representation identity fails at `1, 1, 1`
(`0 ≠ 1`). -/
theorem printedPreAltRepEq5_false_on_regular :
    let P := ratSuccOnlyPreAlt
    let rep := P.regularRep
    let x : ℚ := 1; let y : ℚ := 1; let v : ℚ := 1
    rep.L_prec (P.prec y x) (rep.β v) + rep.L_prec (P.succ x y) (rep.β v) ≠
      rep.L_prec (P.twist y) (rep.L x v) + rep.L_succ (P.twist y) (rep.L_succ x v) := by
  dsimp only
  change (0 : ℚ) + 0 ≠ 0 + 1 * (1 * 1)
  norm_num

/-- Counterexample over `ℚ` showing the printed sixth representation identity fails at
`((1, 0, 0), (1, 0, 0), (1, 0, 0))` (`(0, 0, 3 / 2) ≠ (0, 0, 2)`). -/
theorem printedPreAltRepEq6_false_on_regular :
    let P := truncPoly3IntPreAlt
    let rep := P.regularRep
    let x : ℚ × ℚ × ℚ := (1, 0, 0); let y : ℚ × ℚ × ℚ := (1, 0, 0); let v : ℚ × ℚ × ℚ := (1, 0, 0)
    rep.R_prec (P.twist x) (rep.L_succ y v) + rep.L_succ (P.succ y x) (rep.β v) ≠
      rep.L_succ y (rep.R_prec x v) + rep.L_succ (P.twist y) (rep.L_succ x v) := by
  dsimp only
  have hop1 : truncPoly3IntOp.toLinearMap (1, 0, 0) = (0, 1, 0) := by
    change ((0 : ℚ), (1 : ℚ), (1 / 2 : ℚ) * 0) = (0, 1, 0); norm_num
  have hmul1 : truncPoly3Mul (0, 1, 0) (1, 0, 0) = (0, 1, 0) := by
    change ((0 : ℚ) * 1, 0 * 0 + 1 * 1, 0 * 0 + 1 * 0 + 0 * 1) = (0, 1, 0); norm_num
  have hmul2 : truncPoly3Mul (1, 0, 0) (0, 1, 0) = (0, 1, 0) := by
    change ((1 : ℚ) * 0, 1 * 1 + 0 * 0, 1 * 0 + 0 * 1 + 0 * 0) = (0, 1, 0); norm_num
  have hop2 : truncPoly3IntOp.toLinearMap (0, 1, 0) = (0, 0, 1 / 2) := by
    change ((0 : ℚ), (0 : ℚ), (1 / 2 : ℚ) * 1) = (0, 0, 1 / 2); norm_num
  intro h
  have h3 := congrArg (fun p : ℚ × ℚ × ℚ ↦ p.2.2) h
  change (truncPoly3Mul (truncPoly3Mul (truncPoly3IntOp.toLinearMap (1, 0, 0)) (1, 0, 0))
        (truncPoly3IntOp.toLinearMap (1, 0, 0)) +
      truncPoly3Mul
        (truncPoly3IntOp.toLinearMap (truncPoly3Mul (truncPoly3IntOp.toLinearMap (1, 0, 0))
          (1, 0, 0))) (1, 0, 0)).2.2 =
    (truncPoly3Mul (truncPoly3IntOp.toLinearMap (1, 0, 0))
        (truncPoly3Mul (1, 0, 0) (truncPoly3IntOp.toLinearMap (1, 0, 0))) +
      truncPoly3Mul (truncPoly3IntOp.toLinearMap (1, 0, 0))
        (truncPoly3Mul (truncPoly3IntOp.toLinearMap (1, 0, 0)) (1, 0, 0))).2.2 at h3
  rw [hop1, hmul1, hmul2, hop2] at h3
  change (truncPoly3Mul (0, 1, 0) (0, 1, 0) + truncPoly3Mul (0, 0, 1 / 2) (1, 0, 0)).2.2 =
    (truncPoly3Mul (0, 1, 0) (0, 1, 0) + truncPoly3Mul (0, 1, 0) (0, 1, 0)).2.2 at h3
  have ha : (truncPoly3Mul (0, 1, 0) (0, 1, 0)).2.2 = (1 : ℚ) := by
    change (0 : ℚ) * 0 + 1 * 1 + 0 * 0 = 1; norm_num
  have hb : (truncPoly3Mul (0, 0, 1 / 2) (1, 0, 0)).2.2 = (1 / 2 : ℚ) := by
    change (0 : ℚ) * 0 + 0 * 0 + (1 / 2 : ℚ) * 1 = 1 / 2; norm_num
  rw [Prod.snd_add, Prod.snd_add, Prod.snd_add, Prod.snd_add, ha, hb] at h3
  norm_num at h3

/-- Counterexample over `ℚ` showing the printed eighth representation identity fails at `0, 1, 1`
(`0 ≠ 1`). -/
theorem printedPreAltRepEq8_false_on_regular :
    let P := ratSuccOnlyPreAlt
    let rep := P.regularRep
    let x : ℚ := 0; let y : ℚ := 1; let v : ℚ := 1
    rep.L_prec (P.succ y x) (rep.β v) + rep.R_succ (P.twist x) (rep.L y v) ≠
      rep.L_succ (P.twist y) (rep.L_prec x v) + rep.L_succ (P.twist y) (rep.R_succ y v) := by
  dsimp only
  change (0 : ℚ) + (0 + 1 * 1) * 0 ≠ 1 * 0 + 1 * (1 * 1)
  norm_num

/-- Counterexample over `ℚ` showing the printed semidirect formula fails right zero
preservation. -/
theorem printedSemidirectSucc_not_right_zero :
    let P := ratSuccOnlyPreAlt
    let rep := P.regularRep
    let p : ℚ × ℚ := (1, 1); let q : ℚ × ℚ := (0, 0)
    (P.succ p.1 q.1, rep.L_succ p.1 q.2 + rep.R_succ p.1 p.2) ≠ (0, 0) := by
  dsimp only
  change ((1 : ℚ) * 0, (1 : ℚ) * 0 + 1 * 1) ≠ (0, 0)
  norm_num

/-- Embedding of `truncPoly3IntPreAlt` into a `HomAlternativeQuadriAlgebra` via
`nw := prec`, `se := succ`, `sw := 0`, `ne := 0`, `twist := id` (so `Q.wedge = prec` and
`Q.vee = succ`). -/
def truncPoly3Quadri : HomAlternativeQuadriAlgebra ℚ (ℚ × ℚ × ℚ) where
  nw := truncPoly3IntPreAlt.prec
  sw := 0
  ne := 0
  se := truncPoly3IntPreAlt.succ
  twist := truncPoly3IntPreAlt.twist
  map_nw' := truncPoly3IntPreAlt.map_prec
  map_sw' _ _ := map_zero _
  map_ne' _ _ := map_zero _
  map_se' := truncPoly3IntPreAlt.map_succ
  ax_rm x y z := by
    have h := truncPoly3IntPreAlt.ax1 x y z
    have htot : ∀ u v, quadriTotalMul truncPoly3IntPreAlt.prec 0 0 truncPoly3IntPreAlt.succ u v =
        truncPoly3IntPreAlt.prec u v + truncPoly3IntPreAlt.succ u v := fun u v ↦ by
      simp only [quadriTotalMul_apply, LinearMap.zero_apply, add_zero]; abel
    change (truncPoly3IntPreAlt.prec (truncPoly3IntPreAlt.prec x y) (truncPoly3IntPreAlt.twist z) -
        truncPoly3IntPreAlt.prec (truncPoly3IntPreAlt.twist x)
          (quadriTotalMul truncPoly3IntPreAlt.prec 0 0 truncPoly3IntPreAlt.succ y z)) +
      (truncPoly3IntPreAlt.prec (truncPoly3IntPreAlt.succ y x) (truncPoly3IntPreAlt.twist z) -
        truncPoly3IntPreAlt.succ (truncPoly3IntPreAlt.twist y)
          (truncPoly3IntPreAlt.prec x z)) = 0
    rw [htot]; exact h
  ax_rr x y z := by
    have h := truncPoly3IntPreAlt.ax2 x y z
    have htot : ∀ u v, quadriTotalMul truncPoly3IntPreAlt.prec 0 0 truncPoly3IntPreAlt.succ u v =
        truncPoly3IntPreAlt.prec u v + truncPoly3IntPreAlt.succ u v := fun u v ↦ by
      simp only [quadriTotalMul_apply, LinearMap.zero_apply, add_zero]; abel
    change (truncPoly3IntPreAlt.prec (truncPoly3IntPreAlt.prec x y) (truncPoly3IntPreAlt.twist z) -
        truncPoly3IntPreAlt.prec (truncPoly3IntPreAlt.twist x)
          (quadriTotalMul truncPoly3IntPreAlt.prec 0 0 truncPoly3IntPreAlt.succ y z)) +
      (truncPoly3IntPreAlt.prec (truncPoly3IntPreAlt.prec x z) (truncPoly3IntPreAlt.twist y) -
        truncPoly3IntPreAlt.prec (truncPoly3IntPreAlt.twist x)
          (quadriTotalMul truncPoly3IntPreAlt.prec 0 0 truncPoly3IntPreAlt.succ z y)) = 0
    rw [htot, htot]; exact h
  ax_nw x y z := by
    change (truncPoly3IntPreAlt.prec (0 : ℚ × ℚ × ℚ) (truncPoly3IntPreAlt.twist z) - 0) +
      (truncPoly3IntPreAlt.prec (0 : ℚ × ℚ × ℚ) (truncPoly3IntPreAlt.twist z) - 0) = 0
    simp
  ax_nne x y z := by
    change (truncPoly3IntPreAlt.prec (0 : ℚ × ℚ × ℚ) (truncPoly3IntPreAlt.twist z) - 0) +
      ((0 : ℚ × ℚ × ℚ) - 0) = 0
    simp
  ax_nee x y z := by
    change ((0 : ℚ × ℚ × ℚ) - 0) +
      ((0 : ℚ × ℚ × ℚ) - truncPoly3IntPreAlt.succ (truncPoly3IntPreAlt.twist y) 0) = 0
    simp
  ax_wsw x y z := by
    change (truncPoly3IntPreAlt.prec (0 : ℚ × ℚ × ℚ) (truncPoly3IntPreAlt.twist z) - 0) +
      ((0 : ℚ × ℚ × ℚ) - 0) = 0
    simp
  ax_sws x y z := by
    change ((0 : ℚ × ℚ × ℚ) - 0) +
      ((0 : ℚ × ℚ × ℚ) - truncPoly3IntPreAlt.succ (truncPoly3IntPreAlt.twist y) 0) = 0
    simp
  ax_ml x y z := by
    have h := truncPoly3IntPreAlt.ax3 x z y
    have htot : ∀ u v, quadriTotalMul truncPoly3IntPreAlt.prec 0 0 truncPoly3IntPreAlt.succ u v =
        truncPoly3IntPreAlt.prec u v + truncPoly3IntPreAlt.succ u v := fun u v ↦ by
      simp only [quadriTotalMul_apply, LinearMap.zero_apply, add_zero]; abel
    change (truncPoly3IntPreAlt.prec (truncPoly3IntPreAlt.succ x y) (truncPoly3IntPreAlt.twist z) -
        truncPoly3IntPreAlt.succ (truncPoly3IntPreAlt.twist x) (truncPoly3IntPreAlt.prec y z)) +
      (truncPoly3IntPreAlt.succ
          (quadriTotalMul truncPoly3IntPreAlt.prec 0 0 truncPoly3IntPreAlt.succ x z)
          (truncPoly3IntPreAlt.twist y) -
        truncPoly3IntPreAlt.succ (truncPoly3IntPreAlt.twist x)
          (truncPoly3IntPreAlt.succ z y)) = 0
    rw [htot, add_comm]; exact h
  ax_ll x y z := by
    have h := truncPoly3IntPreAlt.ax4 x y z
    have htot : ∀ u v, quadriTotalMul truncPoly3IntPreAlt.prec 0 0 truncPoly3IntPreAlt.succ u v =
        truncPoly3IntPreAlt.prec u v + truncPoly3IntPreAlt.succ u v := fun u v ↦ by
      simp only [quadriTotalMul_apply, LinearMap.zero_apply, add_zero]; abel
    change (truncPoly3IntPreAlt.succ
          (quadriTotalMul truncPoly3IntPreAlt.prec 0 0 truncPoly3IntPreAlt.succ x y)
          (truncPoly3IntPreAlt.twist z) -
        truncPoly3IntPreAlt.succ (truncPoly3IntPreAlt.twist x) (truncPoly3IntPreAlt.succ y z)) +
      (truncPoly3IntPreAlt.succ
          (quadriTotalMul truncPoly3IntPreAlt.prec 0 0 truncPoly3IntPreAlt.succ y x)
          (truncPoly3IntPreAlt.twist z) -
        truncPoly3IntPreAlt.succ (truncPoly3IntPreAlt.twist y)
          (truncPoly3IntPreAlt.succ x z)) = 0
    rw [htot, htot]; exact h

/-- Counterexample over `ℚ` showing that the printed vertical tuple `(A, prec := ∨, succ := ∧, α)`
in Lemma 5.1 (`main.tex:1198`) violates the first Hom-pre-alternative axiom (`ax1`) on
`truncPoly3Quadri` at `x = y = z = (1, 0, 0)` (`(0, 0, -3/2) ≠ 0`), confirming that the vertical
structure is `(A, prec := ∧, succ := ∨, α)`. -/
theorem printedVerticalPreAlt_swapped_not_homPreAlt :
    let Q := truncPoly3Quadri
    ¬ (∀ x y z : ℚ × ℚ × ℚ,
      preAltAssocRight Q.vee Q.wedge Q.twist x y z +
        preAltAssocMid Q.vee Q.wedge Q.twist y x z = 0) := by
  intro Q h
  have h3 := congrArg (fun p : ℚ × ℚ × ℚ ↦ p.2.2) (h (1, 0, 0) (1, 0, 0) (1, 0, 0))
  have hvee : ∀ u v, Q.vee u v = truncPoly3IntPreAlt.succ u v := fun u v ↦ by
    simp [Q, truncPoly3Quadri, HomAlternativeQuadriAlgebra.vee_apply]
  have hwedge : ∀ u v, Q.wedge u v = truncPoly3IntPreAlt.prec u v := fun u v ↦ by
    simp [Q, truncPoly3Quadri, HomAlternativeQuadriAlgebra.wedge_apply]
  have htw : ∀ u, Q.twist u = u := fun _ ↦ rfl
  change ((Q.vee (Q.vee (1, 0, 0) (1, 0, 0)) (Q.twist (1, 0, 0)) -
      Q.vee (Q.twist (1, 0, 0)) (Q.vee (1, 0, 0) (1, 0, 0) + Q.wedge (1, 0, 0) (1, 0, 0))) +
    (Q.vee (Q.wedge (1, 0, 0) (1, 0, 0)) (Q.twist (1, 0, 0)) -
      Q.wedge (Q.twist (1, 0, 0)) (Q.vee (1, 0, 0) (1, 0, 0)))).2.2 = 0 at h3
  simp only [hvee, hwedge, htw] at h3
  have hop1 : truncPoly3IntOp.toLinearMap (1, 0, 0) = (0, 1, 0) := by
    change ((0 : ℚ), (1 : ℚ), (1 / 2 : ℚ) * 0) = (0, 1, 0); norm_num
  have hmul1 : truncPoly3Mul (0, 1, 0) (1, 0, 0) = (0, 1, 0) := by
    change ((0 : ℚ) * 1, 0 * 0 + 1 * 1, 0 * 0 + 1 * 0 + 0 * 1) = (0, 1, 0); norm_num
  have hmul2 : truncPoly3Mul (1, 0, 0) (0, 1, 0) = (0, 1, 0) := by
    change ((1 : ℚ) * 0, 1 * 1 + 0 * 0, 1 * 0 + 0 * 1 + 0 * 0) = (0, 1, 0); norm_num
  have hop2 : truncPoly3IntOp.toLinearMap (0, 1, 0) = (0, 0, 1 / 2) := by
    change ((0 : ℚ), (0 : ℚ), (1 / 2 : ℚ) * 1) = (0, 0, 1 / 2); norm_num
  have hadd : ((0, 1, 0) : ℚ × ℚ × ℚ) + (0, 1, 0) = (0, 2, 0) := by
    ext <;> norm_num
  have hmul3 : truncPoly3Mul (0, 0, 1 / 2) (1, 0, 0) = (0, 0, 1 / 2) := by
    change ((0 : ℚ) * 1, 0 * 0 + 0 * 1, 0 * 0 + 0 * 0 + (1 / 2) * 1) = (0, 0, 1 / 2); norm_num
  have hmul4 : truncPoly3Mul (0, 1, 0) (0, 2, 0) = (0, 0, 2) := by
    change ((0 : ℚ) * 0, 0 * 2 + 1 * 0, 0 * 0 + 1 * 2 + 0 * 0) = (0, 0, 2); norm_num
  have hmul5 : truncPoly3Mul (1, 0, 0) (0, 0, 1 / 2) = (0, 0, 1 / 2) := by
    change ((1 : ℚ) * 0, 1 * 0 + 0 * 0, 1 * (1 / 2) + 0 * 0 + 0 * 0) = (0, 0, 1 / 2); norm_num
  change ((truncPoly3Mul (truncPoly3IntOp.toLinearMap
        (truncPoly3Mul (truncPoly3IntOp.toLinearMap (1, 0, 0)) (1, 0, 0))) (1, 0, 0) -
      truncPoly3Mul (truncPoly3IntOp.toLinearMap (1, 0, 0))
        (truncPoly3Mul (truncPoly3IntOp.toLinearMap (1, 0, 0)) (1, 0, 0) +
          truncPoly3Mul (1, 0, 0) (truncPoly3IntOp.toLinearMap (1, 0, 0)))) +
      (truncPoly3Mul (truncPoly3IntOp.toLinearMap
        (truncPoly3Mul (1, 0, 0) (truncPoly3IntOp.toLinearMap (1, 0, 0)))) (1, 0, 0) -
      truncPoly3Mul (1, 0, 0) (truncPoly3IntOp.toLinearMap
        (truncPoly3Mul (truncPoly3IntOp.toLinearMap (1, 0, 0)) (1, 0, 0))))).2.2 = 0 at h3
  rw [hop1, hmul1, hmul2, hop2, hadd, hmul3, hmul4, hmul5] at h3
  norm_num at h3

end ErrataCounterexamples

end Papers.arxiv_2205_11002
