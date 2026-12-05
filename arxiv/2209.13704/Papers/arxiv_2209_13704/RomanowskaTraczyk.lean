module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Satisfiability degrees
   for BCK-algebras", arXiv:2209.13704, https://arxiv.org/abs/2209.13704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13704.Terms
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Romanowska–Traczyk Decomposition and Sufficient Condition for Finite Gap

This module formalizes the structural decomposition and sufficient-condition theorem from Sections
2 and 3 of C. Matthew Evans, *Satisfiability degrees for BCK-algebras* (`arXiv:2209.13704`), using
standard Lean axioms:

- Repaired Theorem 2.2 (`romanowska_traczyk_bounded`): every finite *bounded* commutative
  BCK-algebra is isomorphic to a finite direct product of finite BCK-chains $\mathbf{C}_{j_i}$
  with $j_i \ge 2$, together with the unbounded counterexample
  `romanowska_traczyk_unbounded_counterexample` ($\mathbf{2} \sqcup \mathbf{2}$).
- Repaired Theorem 3.2 (`sufficient_condition_bounded_comm`,
  `hasFiniteSatGap_of_sufficient_condition_bounded_comm`,
  `sufficient_condition_bounded_comm_bckEq`): sufficient condition for a finite satisfiability gap
  among finite *bounded* commutative BCK-algebras, together with the unbounded counterexample
  `sufficient_condition_unbounded_counterexample` ($\mathbf{3}^{\mathrm{c}} \sqcup \mathbf{2}$ for
  positive implicativity, achieving $15/16 \in (8/9, 1)$).

## Main declarations

- `Papers.arxiv_2209_13704.bckAdd`, `Papers.arxiv_2209_13704.IsBooleanElem`: MV-addition and
  Boolean elements in bounded commutative BCK-algebras.
- `Papers.arxiv_2209_13704.romanowska_traczyk_bounded`: repaired Theorem 2.2 for finite bounded
  commutative BCK-algebras.
- `Papers.arxiv_2209_13704.romanowska_traczyk_unbounded_counterexample`: counterexample to
  unbounded literal Theorem 2.2.
- `Papers.arxiv_2209_13704.sufficient_condition_bounded_comm`: repaired Theorem 3.2 for finite
  bounded commutative BCK-algebras.
- `Papers.arxiv_2209_13704.sufficient_condition_unbounded_counterexample`: counterexample to
  unbounded literal Theorem 3.2.

## Source correspondence

- `Sat_deg_for_BCK_algs.tex:219-221` (Theorem `\label{RT80}`): `romanowska_traczyk_bounded`,
  `romanowska_traczyk_unbounded_counterexample`.
- `Sat_deg_for_BCK_algs.tex:244-252` (Theorem `\label{sufficient condition}`):
  `sufficient_condition_bounded_comm`, `hasFiniteSatGap_of_sufficient_condition_bounded_comm`,
  `sufficient_condition_bounded_comm_bckEq`, `sufficient_condition_unbounded_counterexample`.

## Formalization Notes

- `Sat_deg_for_BCK_algs.tex:219-221` (Theorem 2.2) and `Sat_deg_for_BCK_algs.tex:244-252`
  (Theorem 3.2) omit the boundedness hypothesis; both fail for unbounded finite commutative
  BCK-algebras (`romanowska_traczyk_unbounded_counterexample` and
  `sufficient_condition_unbounded_counterexample`) and hold with the boundedness hypothesis
  restored (`romanowska_traczyk_bounded` and `sufficient_condition_bounded_comm`).
-/

public section

namespace Papers.arxiv_2209_13704

open SubtractiveBCKAlgebra

/-! ### Section 3: Theorem 2.2 — Romanowska–Traczyk Decomposition and Unbounded Counterexample -/

/-- MV-addition $x \oplus y := \neg(\neg x \cdot y)$ on a bounded subtractive BCK-algebra. -/
def bckAdd {A : Type*} [BoundedSubtractiveBCKAlgebra A] (x y : A) : A :=
  bckNeg (bckSub (bckNeg x) y)

/-- Unfolding lemma for `bckAdd`. -/
theorem bckAdd_def {A : Type*} [BoundedSubtractiveBCKAlgebra A] (x y : A) :
    bckAdd x y = bckNeg (bckSub (bckNeg x) y) := by rfl

/-- An element $e$ of a bounded BCK-algebra is *Boolean* (idempotent for $\oplus$) if
$e \oplus e = e$. -/
def IsBooleanElem {A : Type*} [BoundedSubtractiveBCKAlgebra A] (e : A) : Prop :=
  bckAdd e e = e

@[simp]
theorem isBooleanElem_iff {A : Type*} [BoundedSubtractiveBCKAlgebra A] (e : A) :
    IsBooleanElem e ↔ bckAdd e e = e := by rfl

section RomanowskaTraczykProof

variable {A : Type*} [BoundedSubtractiveBCKAlgebra A]

private lemma bckNeg_le_bckNeg_iff (hcomm : IsCommutative A) {x y : A} :
    bckNeg y ≤ bckNeg x ↔ x ≤ y :=
  ⟨fun h ↦ by
    have h2 := bckNeg_anti h
    rwa [bckNeg_bckNeg_of_isCommutative hcomm, bckNeg_bckNeg_of_isCommutative hcomm] at h2,
   bckNeg_anti⟩

private lemma bckSub_le_iff_le_bckAdd (hcomm : IsCommutative A) (x y z : A) :
    bckSub x y ≤ z ↔ x ≤ bckAdd y z := by
  rw [bckAdd_def, ← bckNeg_bckSub_bckNeg_of_isCommutative hcomm y x, bckSub_le_iff_bckSub_le,
    ← bckNeg_le_bckNeg_iff hcomm, bckNeg_bckNeg_of_isCommutative hcomm]

private lemma bckAdd_comm (hcomm : IsCommutative A) (x y : A) : bckAdd x y = bckAdd y x := by
  rw [bckAdd_def, bckAdd_def]
  congr 1
  calc bckSub (bckNeg x) y
      = bckSub (bckNeg x) (bckNeg (bckNeg y)) := by rw [bckNeg_bckNeg_of_isCommutative hcomm]
    _ = bckSub (bckNeg y) x := bckNeg_bckSub_bckNeg_of_isCommutative hcomm x (bckNeg y)

private lemma bckAdd_zero (hcomm : IsCommutative A) (x : A) : bckAdd x 0 = x := by
  rw [bckAdd_def, bckSub_zero, bckNeg_bckNeg_of_isCommutative hcomm]

private lemma zero_bckAdd (hcomm : IsCommutative A) (x : A) : bckAdd 0 x = x := by
  rw [bckAdd_comm hcomm, bckAdd_zero hcomm]

private lemma le_bckAdd_left (hcomm : IsCommutative A) (x y : A) : x ≤ bckAdd x y := by
  rw [bckAdd_comm hcomm, ← bckSub_le_iff_le_bckAdd hcomm]
  exact bckSub_le_self x y

private lemma bckSub_bckAdd (hcomm : IsCommutative A) (x y z : A) :
    bckSub x (bckAdd y z) = bckSub (bckSub x y) z := by
  calc bckSub x (bckAdd y z)
      = bckSub (bckNeg (bckAdd y z)) (bckNeg x) :=
        (bckNeg_bckSub_bckNeg_of_isCommutative hcomm (bckAdd y z) x).symm
    _ = bckSub (bckSub (bckNeg y) z) (bckNeg x) := by
        rw [bckAdd_def, bckNeg_bckNeg_of_isCommutative hcomm]
    _ = bckSub (bckSub (bckNeg y) (bckNeg x)) z := bckSub_left_comm _ _ _
    _ = bckSub (bckSub x y) z := by rw [bckNeg_bckSub_bckNeg_of_isCommutative hcomm]

private lemma bckAdd_assoc (hcomm : IsCommutative A) (x y z : A) :
    bckAdd (bckAdd x y) z = bckAdd x (bckAdd y z) := by
  rw [bckAdd_def x (bckAdd y z), bckSub_bckAdd hcomm, bckAdd_def (bckAdd x y) z,
    bckAdd_def x y, bckNeg_bckNeg_of_isCommutative hcomm]

private lemma bckNeg_bckSub (hcomm : IsCommutative A) (x y : A) :
    bckNeg (bckSub x y) = bckAdd (bckNeg x) y := by
  rw [bckAdd_def, bckNeg_bckNeg_of_isCommutative hcomm]

private lemma bckJoin_eq_bckAdd_bckSub (hcomm : IsCommutative A) (x y : A) :
    bckJoin x y = bckAdd y (bckSub x y) := by
  rw [bckJoin_def, bckMeet_def, bckNeg_bckSub_bckNeg_of_isCommutative hcomm, bckAdd_def]

private lemma bckAdd_bckSub_of_le (hcomm : IsCommutative A) {x y : A} (h : y ≤ x) :
    bckAdd y (bckSub x y) = x := by
  rw [← bckJoin_eq_bckAdd_bckSub hcomm]
  exact SubtractiveBCKAlgebra.le_antisymm
    (bckJoin_le_of_isCommutative hcomm (SubtractiveBCKAlgebra.le_refl x) h)
    (le_bckJoin_left_of_isCommutative hcomm x y)

private lemma bckSub_bckJoin (hcomm : IsCommutative A) (x y z : A) :
    bckSub (bckJoin x y) z = bckJoin (bckSub x z) (bckSub y z) := by
  have hiff : ∀ w : A, bckSub (bckJoin x y) z ≤ w ↔ bckJoin (bckSub x z) (bckSub y z) ≤ w := by
    intro w
    rw [bckSub_le_iff_le_bckAdd hcomm]
    refine ⟨fun h ↦ bckJoin_le_of_isCommutative hcomm ?_ ?_,
            fun h ↦ bckJoin_le_of_isCommutative hcomm ?_ ?_⟩
    · exact (bckSub_le_iff_le_bckAdd hcomm _ _ _).mpr
        (SubtractiveBCKAlgebra.le_trans (le_bckJoin_left_of_isCommutative hcomm x y) h)
    · exact (bckSub_le_iff_le_bckAdd hcomm _ _ _).mpr
        (SubtractiveBCKAlgebra.le_trans (le_bckJoin_right_of_isCommutative hcomm x y) h)
    · exact (bckSub_le_iff_le_bckAdd hcomm _ _ _).mp
        (SubtractiveBCKAlgebra.le_trans (le_bckJoin_left_of_isCommutative hcomm _ _) h)
    · exact (bckSub_le_iff_le_bckAdd hcomm _ _ _).mp
        (SubtractiveBCKAlgebra.le_trans (le_bckJoin_right_of_isCommutative hcomm _ _) h)
  exact SubtractiveBCKAlgebra.le_antisymm
    ((hiff _).mpr (SubtractiveBCKAlgebra.le_refl _))
    ((hiff _).mp (SubtractiveBCKAlgebra.le_refl _))

private lemma bckSub_bckSub_bckSub_symm (hcomm : IsCommutative A) (x y : A) :
    bckSub (bckSub x y) (bckSub y x) = bckSub x y := by
  have hjoin_r : bckSub (bckJoin x y) y = bckSub x y := by
    rw [bckSub_bckJoin hcomm, bckSub_self, bckJoin_zero_of_isCommutative hcomm]
  have hjoin_sub : bckSub (bckJoin x y) (bckSub y x) = x := by
    have hneg : bckNeg (bckSub (bckJoin x y) (bckSub y x)) = bckNeg x := by
      rw [bckNeg_bckSub hcomm, bckJoin_def, bckNeg_bckNeg_of_isCommutative hcomm,
        ← bckNeg_bckSub_bckNeg_of_isCommutative hcomm x y, hcomm (bckNeg x) (bckNeg y),
        bckMeet_def, bckAdd_comm hcomm]
      exact bckAdd_bckSub_of_le hcomm (bckSub_le_self (bckNeg x) (bckNeg y))
    have h2 := congrArg bckNeg hneg
    rwa [bckNeg_bckNeg_of_isCommutative hcomm, bckNeg_bckNeg_of_isCommutative hcomm] at h2
  calc bckSub (bckSub x y) (bckSub y x)
      = bckSub (bckSub (bckJoin x y) y) (bckSub y x) := by rw [hjoin_r]
    _ = bckSub (bckSub (bckJoin x y) (bckSub y x)) y := bckSub_left_comm _ _ _
    _ = bckSub x y := by rw [hjoin_sub]

private lemma bckMeet_eq_zero_of_isBooleanElem (hcomm : IsCommutative A) {e : A}
    (he : IsBooleanElem e) : bckMeet e (bckNeg e) = 0 := by
  rw [isBooleanElem_iff, bckAdd_def] at he
  have hsub : bckSub (bckNeg e) e = bckNeg e := by
    have h := congrArg bckNeg he
    rwa [bckNeg_bckNeg_of_isCommutative hcomm] at h
  rw [bckMeet_def, hsub, bckSub_self]

private lemma isBooleanElem_bckNeg (hcomm : IsCommutative A) {e : A} (he : IsBooleanElem e) :
    IsBooleanElem (bckNeg e) := by
  have hm : bckMeet (bckNeg e) e = 0 := by
    rw [hcomm, bckMeet_eq_zero_of_isBooleanElem hcomm he]
  rw [bckMeet_def] at hm
  have hsub : bckSub e (bckNeg e) = e :=
    SubtractiveBCKAlgebra.le_antisymm (bckSub_le_self _ _) ((le_iff_bckSub_eq_zero _ _).mpr hm)
  rw [isBooleanElem_iff, bckAdd_def, bckNeg_bckNeg_of_isCommutative hcomm, hsub]

private lemma bckSub_bckNeg_eq_self_of_le (hcomm : IsCommutative A) {e u : A}
    (he : IsBooleanElem e) (hu : u ≤ e) : bckSub u (bckNeg e) = u := by
  apply SubtractiveBCKAlgebra.le_antisymm (bckSub_le_self _ _)
  rw [le_iff_bckSub_eq_zero]
  change bckMeet (bckNeg e) u = 0
  have hglb := (isCommutative_iff_forall_isGLB A).mp hcomm e (bckNeg e)
  have hle0 : bckMeet (bckNeg e) u ≤ bckMeet e (bckNeg e) := by
    apply hglb.2
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hw | hw
    · rw [hw]; exact SubtractiveBCKAlgebra.le_trans (bckMeet_le_right _ _) hu
    · rw [hw]; exact bckMeet_le_left _ _
  rw [bckMeet_eq_zero_of_isBooleanElem hcomm he] at hle0
  exact eq_zero_of_le_zero hle0

private lemma bckMeet_eq_bckSub_bckNeg (hcomm : IsCommutative A) {e : A} (he : IsBooleanElem e)
    (x : A) : bckMeet x e = bckSub x (bckNeg e) := by
  apply SubtractiveBCKAlgebra.le_antisymm
  · rw [← bckSub_bckNeg_eq_self_of_le hcomm he (bckMeet_le_right x e)]
    exact bckSub_mono_right (bckMeet_le_left x e) (bckNeg e)
  · have hglb := (isCommutative_iff_forall_isGLB A).mp hcomm x e
    apply hglb.2
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hw | hw
    · rw [hw]; exact bckSub_le_self _ _
    · rw [hw]
      have hle : bckSub x (bckNeg e) ≤ bckSub 1 (bckNeg e) := bckSub_mono_right (le_one x) _
      rwa [← bckNeg_def, bckNeg_bckNeg_of_isCommutative hcomm] at hle

private lemma bckMeet_bckSub_of_isBooleanElem (hcomm : IsCommutative A) {e : A}
    (he : IsBooleanElem e) (x y : A) :
    bckMeet (bckSub x y) e = bckSub (bckMeet x e) (bckMeet y e) := by
  rw [bckMeet_eq_bckSub_bckNeg hcomm he, bckMeet_eq_bckSub_bckNeg hcomm he,
    bckMeet_eq_bckSub_bckNeg hcomm he, bckSub_left_comm]
  apply SubtractiveBCKAlgebra.le_antisymm (bckSub_anti_left (bckSub_le_self y (bckNeg e)) _)
  rw [bckSub_le_iff_bckSub_le]
  set u := bckSub x (bckNeg e)
  change bckMeet y u ≤ bckSub y (bckNeg e)
  have hu_le : u ≤ e := by
    change bckSub x (bckNeg e) ≤ e
    rw [← bckMeet_eq_bckSub_bckNeg hcomm he]
    exact bckMeet_le_right x e
  have hmu : bckMeet y u ≤ e := SubtractiveBCKAlgebra.le_trans (bckMeet_le_right y u) hu_le
  rw [← bckSub_bckNeg_eq_self_of_le hcomm he hmu]
  exact bckSub_mono_right (bckMeet_le_left y u) (bckNeg e)

private lemma bckJoin_bckMeet_bckNeg_eq (hcomm : IsCommutative A) {e : A} (he : IsBooleanElem e)
    (x : A) : bckJoin (bckMeet x e) (bckMeet x (bckNeg e)) = x := by
  set u := bckMeet x e
  set v := bckMeet x (bckNeg e)
  apply SubtractiveBCKAlgebra.le_antisymm
    (bckJoin_le_of_isCommutative hcomm (bckMeet_le_left x e) (bckMeet_le_left x (bckNeg e)))
  have hsub_uv : bckSub u v = u := by
    apply SubtractiveBCKAlgebra.le_antisymm (bckSub_le_self _ _)
    have h1 : bckSub u (bckNeg e) ≤ bckSub u v :=
      bckSub_anti_left (bckMeet_le_right x (bckNeg e)) u
    rwa [bckSub_bckNeg_eq_self_of_le hcomm he (bckMeet_le_right x e)] at h1
  have hj : bckJoin u v = bckAdd u v := by
    rw [bckJoin_eq_bckAdd_bckSub hcomm, hsub_uv, bckAdd_comm hcomm]
  rw [hj, ← bckSub_le_iff_le_bckAdd hcomm]
  have hxu : bckSub x u = v := by
    change bckSub x (bckMeet x e) = bckMeet x (bckNeg e)
    rw [bckMeet_eq_bckSub_bckNeg hcomm he]
    exact hcomm (bckNeg e) x
  rw [hxu]
  exact SubtractiveBCKAlgebra.le_refl v

/-- Principal down-set $\{x \in A \mid x \le e\}$ used for direct-product splitting. -/
@[ext]
private structure BCKPrincipal {X : Type*} [SubtractiveBCKAlgebra X] (e : X) : Type _ where
  val : X
  le_top : val ≤ e

private def BCKPrincipal.equivSubtype {X : Type*} [SubtractiveBCKAlgebra X] (e : X) :
    BCKPrincipal e ≃ {x : X // x ≤ e} where
  toFun x := ⟨x.val, x.le_top⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

private instance instBCKPrincipalBounded {X : Type*} [SubtractiveBCKAlgebra X] (e : X) :
    BoundedSubtractiveBCKAlgebra (BCKPrincipal e) where
  zero := ⟨0, SubtractiveBCKAlgebra.zero_le e⟩
  one := ⟨e, SubtractiveBCKAlgebra.le_refl e⟩
  le x y := x.val ≤ y.val
  bckSub x y := ⟨bckSub x.val y.val, SubtractiveBCKAlgebra.le_trans (bckSub_le_self _ _) x.le_top⟩
  bckSub_trans x y z := BCKPrincipal.ext (bckSub_trans x.val y.val z.val)
  bckSub_bckSub_self x y := BCKPrincipal.ext (bckSub_bckSub_self x.val y.val)
  bckSub_self x := BCKPrincipal.ext (bckSub_self x.val)
  zero_bckSub x := BCKPrincipal.ext (zero_bckSub x.val)
  bckSub_antisymm hxy hyx := BCKPrincipal.ext (bckSub_antisymm
    (congrArg BCKPrincipal.val hxy) (congrArg BCKPrincipal.val hyx))
  le_iff_bckSub_eq_zero x y := by
    change x.val ≤ y.val ↔ (⟨bckSub x.val y.val, _⟩ : BCKPrincipal e) = ⟨0, _⟩
    rw [BCKPrincipal.ext_iff]
    exact le_iff_bckSub_eq_zero x.val y.val
  bckSub_one x := BCKPrincipal.ext ((le_iff_bckSub_eq_zero x.val e).mp x.le_top)

private lemma bckPrincipal_isCommutative {X : Type*} [SubtractiveBCKAlgebra X]
    (hcomm : IsCommutative X) (e : X) : IsCommutative (BCKPrincipal e) :=
  fun x y ↦ BCKPrincipal.ext (hcomm x.val y.val)

private def splitByBoolean (hcomm : IsCommutative A) {e : A} (he : IsBooleanElem e) :
    BoundedBCKEquiv A (BCKPrincipal e × BCKPrincipal (bckNeg e)) where
  toFun x := (⟨bckMeet x e, bckMeet_le_right x e⟩,
    ⟨bckMeet x (bckNeg e), bckMeet_le_right x (bckNeg e)⟩)
  invFun p := bckJoin p.1.val p.2.val
  left_inv x := bckJoin_bckMeet_bckNeg_eq hcomm he x
  right_inv p := by
    have hne : IsBooleanElem (bckNeg e) := isBooleanElem_bckNeg hcomm he
    apply Prod.ext <;> ext
    · change bckMeet (bckJoin p.1.val p.2.val) e = p.1.val
      rw [bckMeet_eq_bckSub_bckNeg hcomm he, bckSub_bckJoin hcomm,
        bckSub_bckNeg_eq_self_of_le hcomm he p.1.le_top,
        (le_iff_bckSub_eq_zero p.2.val (bckNeg e)).mp p.2.le_top,
        bckJoin_zero_of_isCommutative hcomm]
    · change bckMeet (bckJoin p.1.val p.2.val) (bckNeg e) = p.2.val
      rw [bckMeet_eq_bckSub_bckNeg hcomm hne, bckNeg_bckNeg_of_isCommutative hcomm,
        bckSub_bckJoin hcomm, (le_iff_bckSub_eq_zero p.1.val e).mp p.1.le_top,
        zero_bckJoin_of_isCommutative hcomm]
      have h2 := bckSub_bckNeg_eq_self_of_le hcomm hne p.2.le_top
      rwa [bckNeg_bckNeg_of_isCommutative hcomm] at h2
  map_zero' := Prod.ext (BCKPrincipal.ext (zero_bckMeet e))
    (BCKPrincipal.ext (zero_bckMeet (bckNeg e)))
  map_bckSub' x y := Prod.ext
    (BCKPrincipal.ext (bckMeet_bckSub_of_isBooleanElem hcomm he x y))
    (BCKPrincipal.ext (bckMeet_bckSub_of_isBooleanElem hcomm (isBooleanElem_bckNeg hcomm he) x y))
  map_one' := Prod.ext (BCKPrincipal.ext (bckMeet_one e))
    (BCKPrincipal.ext (bckMeet_one (bckNeg e)))

private def iterAdd (a : A) : ℕ → A
  | 0 => 0
  | n + 1 => bckAdd (iterAdd a n) a

private lemma iterAdd_add (hcomm : IsCommutative A) (a : A) (m n : ℕ) :
    iterAdd a (m + n) = bckAdd (iterAdd a m) (iterAdd a n) := by
  induction n with
  | zero => simp [iterAdd, bckAdd_zero hcomm]
  | succ n ih => rw [Nat.add_succ, iterAdd, ih, iterAdd, bckAdd_assoc hcomm]

private lemma iterAdd_mono (hcomm : IsCommutative A) (a : A) {m n : ℕ} (h : m ≤ n) :
    iterAdd a m ≤ iterAdd a n := by
  induction h with
  | refl => exact SubtractiveBCKAlgebra.le_refl _
  | step _ ih => exact SubtractiveBCKAlgebra.le_trans ih (le_bckAdd_left hcomm _ a)

private lemma bckSub_iterAdd_eq_self (hcomm : IsCommutative A) {a b : A} (hba : bckSub b a = b)
    (n : ℕ) : bckSub b (iterAdd a n) = b := by
  induction n with
  | zero => exact bckSub_zero b
  | succ n ih => rw [iterAdd, bckSub_bckAdd hcomm, ih, hba]

private lemma isLinearBCK_of_no_nontrivial_boolean [Finite A] (hcomm : IsCommutative A)
    (hbool : ∀ e : A, IsBooleanElem e → e = 0 ∨ e = 1) : IsLinearBCK A := by
  rw [isLinearBCK_iff_bckSub_eq_zero]
  intro x y
  set a := bckSub x y
  set b := bckSub y x
  have hba : bckSub b a = b := bckSub_bckSub_bckSub_symm hcomm y x
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (iterAdd a)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  have hstep : iterAdd a (i + 1) = iterAdd a i :=
    SubtractiveBCKAlgebra.le_antisymm (heq ▸ iterAdd_mono hcomm a (by omega))
      (le_bckAdd_left hcomm _ a)
  have hstab : ∀ k : ℕ, iterAdd a (i + k) = iterAdd a i := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Nat.add_succ, iterAdd, ih]; exact hstep
  have he_bool : IsBooleanElem (iterAdd a i) := by
    rw [isBooleanElem_iff, ← iterAdd_add hcomm, hstab i]
  rcases hbool (iterAdd a i) he_bool with h0 | h1
  · left
    have ha_le : a ≤ iterAdd a (i + 1) := by
      have h1_le : iterAdd a 1 ≤ iterAdd a (i + 1) := iterAdd_mono hcomm a (by omega)
      rwa [iterAdd, iterAdd, zero_bckAdd hcomm] at h1_le
    rw [hstep, h0] at ha_le
    exact eq_zero_of_le_zero ha_le
  · right
    have hb := bckSub_iterAdd_eq_self hcomm hba i
    rw [h1, BoundedSubtractiveBCKAlgebra.bckSub_one] at hb
    exact hb.symm

private lemma nonempty_boundedBCKEquiv_bckChain_of_isLinearBCK [Fintype A]
    (hcomm : IsCommutative A) (hlin : IsLinearBCK A) :
    have : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
    Nonempty (BoundedBCKEquiv A (BCKChain (Fintype.card A))) := by
  classical
  set n := Fintype.card A with hn_def
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let _ : PartialOrder A := SubtractiveBCKAlgebra.toPartialOrder A
  let _ : LinearOrder A :=
    { ‹PartialOrder A› with
      le_total := (isLinearBCK_iff A).mp hlin
      toDecidableLE := Classical.decRel _ }
  let f : Fin n ≃o A := Fintype.orderIsoFinOfCardEq A hn_def.symm
  have hf0 : f 0 = 0 := by
    apply SubtractiveBCKAlgebra.le_antisymm _ (SubtractiveBCKAlgebra.zero_le _)
    have h2 := f.monotone (Fin.zero_le (f.symm 0))
    simpa using h2
  have hmap_sub : ∀ (i j : Fin n),
      bckSub (f i) (f j) = f ⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
    by_cases hn1 : n = 1
    · intro i j
      have hi : i = 0 := Fin.ext (by omega)
      have hj : j = 0 := Fin.ext (by omega)
      subst hi; subst hj
      have h00 : (⟨(0 : Fin n).1 - (0 : Fin n).1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (0 : Fin n).2⟩ : Fin n) = 0 := Fin.ext rfl
      rw [h00, hf0, bckSub_self]
    · have h1lt : 1 < n := by have := Nat.pos_of_neZero n; omega
      set a : A := f ⟨1, h1lt⟩
      have ha_ne : a ≠ 0 := by
        intro h; rw [← hf0] at h
        have hfin := congrArg Fin.val (f.injective h)
        change 1 = 0 at hfin; omega
      have ha_le : ∀ z : A, z ≠ 0 → a ≤ z := by
        intro z hz
        have hpos : 0 < (f.symm z).1 := by
          by_contra h0
          have hfz : f.symm z = 0 := Fin.ext (by change (f.symm z).1 = 0; omega)
          apply hz
          have := congrArg f hfz
          simpa [hf0] using this
        have hle : (⟨1, h1lt⟩ : Fin n) ≤ f.symm z := hpos
        simpa [a] using f.monotone hle
      have hstep : ∀ (k : ℕ) (hk : k + 1 < n),
          bckSub (f ⟨k + 1, hk⟩) a = f ⟨k, by omega⟩ := by
        intro k hk
        set x := f ⟨k + 1, hk⟩
        set y := f ⟨k, by omega⟩
        have hyx : y ≤ x := f.monotone (by change k ≤ k + 1; omega)
        have hax : a ≤ x := f.monotone (by change 1 ≤ k + 1; omega)
        have hxy_ne : bckSub x y ≠ 0 := by
          intro h0
          have hfin : (⟨k + 1, hk⟩ : Fin n) ≤ ⟨k, by omega⟩ :=
            f.le_iff_le.mp ((le_iff_bckSub_eq_zero x y).mpr h0)
          exact absurd hfin (by change ¬ k + 1 ≤ k; omega)
        have hyle : y ≤ bckSub x a := by
          have h1 : bckSub x (bckSub x y) ≤ bckSub x a := bckSub_anti_left (ha_le _ hxy_ne) x
          have h2 : bckSub x (bckSub x y) = y := by
            change bckMeet y x = y; rw [hcomm, bckMeet_eq_right_of_le hyx]
          rwa [h2] at h1
        have hlt_x : bckSub x a < x := by
          refine lt_of_le_of_ne (bckSub_le_self x a) fun heq ↦ ?_
          have hmeet : bckMeet a x = a := by rw [hcomm, bckMeet_eq_right_of_le hax]
          rw [bckMeet_def, heq, bckSub_self] at hmeet
          exact ha_ne hmeet.symm
        have hfin_lt : (f.symm (bckSub x a)).1 < k + 1 :=
          Fin.lt_def.mp (by simpa [x] using f.symm.strictMono hlt_x)
        have hle_y : bckSub x a ≤ y := by
          have hfin_le : f.symm (bckSub x a) ≤ ⟨k, by omega⟩ := by
            change (f.symm (bckSub x a)).1 ≤ k; omega
          simpa [y] using f.monotone hfin_le
        exact SubtractiveBCKAlgebra.le_antisymm hle_y hyle
      have hsucc_eq : ∀ (j : ℕ) (hj : j + 1 < n),
          f ⟨j + 1, hj⟩ = bckAdd (f ⟨j, by omega⟩) a := by
        intro j hj
        have haj : a ≤ f ⟨j + 1, hj⟩ := f.monotone (by change 1 ≤ j + 1; omega)
        have h := bckAdd_bckSub_of_le hcomm haj
        rw [hstep j hj, bckAdd_comm hcomm] at h
        exact h.symm
      intro i ⟨j, hj⟩
      induction j generalizing i with
      | zero =>
        have h0 : (⟨0, hj⟩ : Fin n) = 0 := Fin.ext rfl
        rw [h0, hf0, bckSub_zero]; congr 1
      | succ j ih =>
        rw [hsucc_eq j hj, bckSub_bckAdd hcomm, ih i (by omega)]
        by_cases hij : i.1 ≤ j
        · have h1 : (⟨i.1 - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin n) = 0 :=
            Fin.ext (by change i.1 - j = 0; omega)
          have h2 : (⟨i.1 - (j + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin n) = 0 :=
            Fin.ext (by change i.1 - (j + 1) = 0; omega)
          rw [h1, h2, hf0, zero_bckSub]
        · have hk : (i.1 - (j + 1)) + 1 < n := by omega
          have h1 : (⟨i.1 - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin n) =
              ⟨(i.1 - (j + 1)) + 1, hk⟩ := Fin.ext (by change i.1 - j = i.1 - (j + 1) + 1; omega)
          rw [h1, hstep (i.1 - (j + 1)) hk]
  refine ⟨BCKEquiv.toBoundedBCKEquiv
    { toFun := fun x ↦ ⟨f.symm x⟩
      invFun := fun y ↦ f y.toFin
      left_inv := fun x ↦ f.apply_symm_apply x
      right_inv := fun y ↦ BCKChain.ext (f.symm_apply_apply y.toFin)
      map_zero' := by
        ext; change (f.symm 0).1 = 0; rw [← hf0, f.symm_apply_apply]; rfl
      map_bckSub' := fun x y ↦ by
        ext
        change (f.symm (bckSub x y)).1 = (f.symm x).1 - (f.symm y).1
        have h := hmap_sub (f.symm x) (f.symm y)
        simp only [OrderIso.apply_symm_apply] at h
        rw [h, f.symm_apply_apply] }⟩

end RomanowskaTraczykProof

/-- **Repaired Theorem 2.2 (Romanowska–Traczyk, 1980)**: every finite *bounded* commutative
BCK-algebra is isomorphic to a finite direct product of finite commutative BCK-chains
$\mathbf{C}_{j_i}$ with $j_i \ge 2$. -/
theorem romanowska_traczyk_bounded (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Finite A]
    (hcomm : IsCommutative A) :
    ∃ (m : ℕ) (j : Fin m → ℕ) (_ : ∀ i, NeZero (j i)),
      (∀ i, 2 ≤ j i) ∧ Nonempty (BoundedBCKEquiv A (∀ i : Fin m, BCKChain (j i))) := by
  classical
  suffices h : ∀ (n : ℕ) (X : Type _) [BoundedSubtractiveBCKAlgebra X] [Fintype X],
      IsCommutative X → Fintype.card X = n →
      ∃ (m : ℕ) (j : Fin m → ℕ) (_ : ∀ i, NeZero (j i)),
        (∀ i, 2 ≤ j i) ∧ Nonempty (BoundedBCKEquiv X (∀ i : Fin m, BCKChain (j i))) by
    let _ : Fintype A := Fintype.ofFinite A
    exact h (Fintype.card A) A hcomm rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ hcomm hn
    have hpos : 0 < n := hn ▸ Fintype.card_pos
    by_cases hn1 : n = 1
    · let j0 : Fin 0 → ℕ := Fin.elim0
      have hne0 : ∀ i : Fin 0, NeZero (j0 i) := fun i ↦ Fin.elim0 i
      refine ⟨0, j0, hne0, fun i ↦ Fin.elim0 i, ?_⟩
      have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨BCKEquiv.toBoundedBCKEquiv
        { toFun := fun _ i ↦ Fin.elim0 i
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
          map_zero' := funext fun i ↦ Fin.elim0 i
          map_bckSub' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i }⟩
    · have hn2 : 2 ≤ n := by omega
      by_cases hex : ∃ e : A, IsBooleanElem e ∧ e ≠ 0 ∧ e ≠ 1
      · rcases hex with ⟨e, he, he0, he1⟩
        let eqv := splitByBoolean hcomm he
        let _ : Fintype (BCKPrincipal e) :=
          Fintype.ofEquiv {x : A // x ≤ e} (BCKPrincipal.equivSubtype e).symm
        let _ : Fintype (BCKPrincipal (bckNeg e)) :=
          Fintype.ofEquiv {x : A // x ≤ bckNeg e} (BCKPrincipal.equivSubtype (bckNeg e)).symm
        have hmul : n = Fintype.card (BCKPrincipal e) * Fintype.card (BCKPrincipal (bckNeg e)) := by
          rw [← hn, Fintype.card_congr eqv.toEquiv, Fintype.card_prod]
        have hcard1 : 2 ≤ Fintype.card (BCKPrincipal e) := by
          have : Nontrivial (BCKPrincipal e) := ⟨⟨0, 1, fun h ↦
            he0 (congrArg BCKPrincipal.val h).symm⟩⟩
          exact Fintype.one_lt_card
        have hcard2 : 2 ≤ Fintype.card (BCKPrincipal (bckNeg e)) := by
          have hne0 : bckNeg e ≠ 0 := fun h ↦ he1 (bckNeg_eq_zero_iff.mp h)
          have : Nontrivial (BCKPrincipal (bckNeg e)) := ⟨⟨0, 1, fun h ↦
            hne0 (congrArg BCKPrincipal.val h).symm⟩⟩
          exact Fintype.one_lt_card
        obtain ⟨m₁, j₁, hne₁, hj₁, ⟨eqv₁⟩⟩ :=
          ih _ (by nlinarith) (BCKPrincipal e) (bckPrincipal_isCommutative hcomm e) rfl
        obtain ⟨m₂, j₂, hne₂, hj₂, ⟨eqv₂⟩⟩ :=
          ih _ (by nlinarith) (BCKPrincipal (bckNeg e))
            (bckPrincipal_isCommutative hcomm (bckNeg e)) rfl
        let j : Fin (m₁ + m₂) → ℕ :=
          fun k ↦ if h : k.1 < m₁ then j₁ ⟨k.1, h⟩ else j₂ ⟨k.1 - m₁, by omega⟩
        have hne : ∀ k, NeZero (j k) := fun k ↦ by
          dsimp only [j]; split_ifs with h
          · exact hne₁ ⟨k.1, h⟩
          · exact hne₂ ⟨k.1 - m₁, by omega⟩
        have hj : ∀ k, 2 ≤ j k := fun k ↦ by
          dsimp only [j]; split_ifs with h
          · exact hj₁ ⟨k.1, h⟩
          · exact hj₂ ⟨k.1 - m₁, by omega⟩
        refine ⟨m₁ + m₂, j, hne, hj, ?_⟩
        let eqvPi : BoundedBCKEquiv
            ((∀ i : Fin m₁, BCKChain (j₁ i)) × (∀ i : Fin m₂, BCKChain (j₂ i)))
            (∀ k : Fin (m₁ + m₂), BCKChain (j k)) :=
          BCKEquiv.toBoundedBCKEquiv
            { toFun := fun p k ↦
                if h : k.1 < m₁ then ⟨⟨(p.1 ⟨k.1, h⟩).toFin.1, by simp [j, h]⟩⟩
                else ⟨⟨(p.2 ⟨k.1 - m₁, by omega⟩).toFin.1, by simp [j, h]⟩⟩
              invFun := fun q ↦
                (fun i ↦ ⟨⟨(q ⟨i.1, by omega⟩).toFin.1, by
                    have hq := (q ⟨i.1, by omega⟩).toFin.2; simpa [j, i.2] using hq⟩⟩,
                 fun i ↦ ⟨⟨(q ⟨m₁ + i.1, by omega⟩).toFin.1, by
                    have hlt : ¬ (m₁ + i.1 < m₁) := by omega
                    have hq := (q ⟨m₁ + i.1, by omega⟩).toFin.2; simpa [j, hlt] using hq⟩⟩)
              left_inv := fun p ↦ Prod.ext (funext fun i ↦ by ext; dsimp only; simp [i.2])
                (funext fun i ↦ by
                  ext; dsimp only
                  have hlt : ¬ (m₁ + i.1 < m₁) := by omega
                  split_ifs
                  exact congrArg (fun x : Fin m₂ ↦ (p.2 x).toFin.1)
                    (Fin.ext (Nat.add_sub_cancel_left m₁ i.1)))
              right_inv := fun q ↦ funext fun k ↦ by
                ext; dsimp only; split_ifs with h
                · rfl
                · have hk : (⟨m₁ + (k.1 - m₁), by omega⟩ : Fin (m₁ + m₂)) = k :=
                    Fin.ext (by dsimp only; omega)
                  exact congrArg (fun x : Fin (m₁ + m₂) ↦ (q x).toFin.1) hk
              map_zero' := funext fun k ↦ by ext; split_ifs <;> simp
              map_bckSub' := fun p q ↦ funext fun k ↦ by
                ext
                rw [SubtractiveBCKAlgebra.pi_bckSub_apply, BCKChain.val_bckSub]
                split_ifs with h
                · simp [Prod.bckSub_fst, SubtractiveBCKAlgebra.pi_bckSub_apply, BCKChain.val_bckSub]
                · simp [Prod.bckSub_snd, SubtractiveBCKAlgebra.pi_bckSub_apply,
                    BCKChain.val_bckSub] }
        exact ⟨(eqv.trans (eqv₁.prodCongr eqv₂)).trans eqvPi⟩
      · push Not at hex
        have hbool : ∀ e : A, IsBooleanElem e → e = 0 ∨ e = 1 := fun e he ↦
          if h0 : e = 0 then Or.inl h0 else Or.inr (hex e he h0)
        have hlin : IsLinearBCK A := isLinearBCK_of_no_nontrivial_boolean hcomm hbool
        have : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
        obtain ⟨eqvC⟩ := nonempty_boundedBCKEquiv_bckChain_of_isLinearBCK hcomm hlin
        refine ⟨1, fun _ ↦ Fintype.card A, fun _ ↦ inferInstance, fun _ ↦ hn.symm ▸ hn2, ?_⟩
        let eqv1 : BoundedBCKEquiv (BCKChain (Fintype.card A))
            (∀ _ : Fin 1, BCKChain (Fintype.card A)) :=
          BCKEquiv.toBoundedBCKEquiv
            { toFun := fun x _ ↦ x
              invFun := fun f ↦ f 0
              left_inv := fun _ ↦ rfl
              right_inv := fun f ↦ funext fun i ↦ by
                have hi : i = 0 := Fin.ext (by omega)
                rw [hi]
              map_zero' := rfl
              map_bckSub' := fun _ _ ↦ rfl }
        exact ⟨eqvC.trans eqv1⟩

/-- The binary BCK-union $\mathbf{2} \sqcup \mathbf{2}$ has no greatest element (is not bounded). -/
theorem bckUnion_bckTwo_not_bounded :
    ¬ ∃ t : BCKUnion BCKTwo BCKTwo, ∀ x : BCKUnion BCKTwo BCKTwo, x ≤ t := by
  rintro ⟨t, ht⟩
  have h10 : (1 : BCKTwo) ≠ 0 := fun h ↦ by
    have hv := congrArg (fun x : BCKTwo ↦ x.toFin.1) h
    simp at hv
  cases t with
  | zero =>
    have ha := (le_iff_bckSub_eq_zero (BCKUnion.inl ⟨1, h10⟩) 0).mp (ht (.inl ⟨1, h10⟩))
    rw [bckSub_zero] at ha; cases ha
  | inl u =>
    have hb := (le_iff_bckSub_eq_zero (BCKUnion.inr ⟨1, h10⟩) (.inl u)).mp (ht (.inr ⟨1, h10⟩))
    rw [BCKUnion.bckSub_inr_inl] at hb; cases hb
  | inr v =>
    have ha := (le_iff_bckSub_eq_zero (BCKUnion.inl ⟨1, h10⟩) (.inr v)).mp (ht (.inl ⟨1, h10⟩))
    rw [BCKUnion.bckSub_inl_inr] at ha; cases ha

/-- **Counterexample to literal Theorem 2.2**: $\mathbf{2} \sqcup \mathbf{2}$ is a 3-element
commutative BCK-algebra that is not isomorphic to any finite direct product of BCK-chains
$\mathbf{C}_{j_i}$ (since every such product is bounded, whereas $\mathbf{2} \sqcup \mathbf{2}$
has no top element). -/
theorem romanowska_traczyk_unbounded_counterexample :
    IsCommutative (BCKUnion BCKTwo BCKTwo) ∧
    Fintype.card (BCKUnion BCKTwo BCKTwo) = 3 ∧
    ∀ (m : ℕ) (j : Fin m → ℕ) [∀ i, NeZero (j i)],
      IsEmpty (BCKEquiv (BCKUnion BCKTwo BCKTwo) (∀ i : Fin m, BCKChain (j i))) := by
  refine ⟨BCKUnion.isCommutative_of_isCommutative bckTwo_isCommutative bckTwo_isCommutative,
    ?_, ?_⟩
  · rw [BCKUnion.card_bckUnion, BCKChain.card_bckChain]
  · intro m j _
    refine ⟨fun f ↦ bckUnion_bckTwo_not_bounded ⟨f.symm 1, fun x ↦ ?_⟩⟩
    rw [le_iff_bckSub_eq_zero]
    apply f.injective
    rw [f.map_bckSub, f.apply_symm_apply, BoundedSubtractiveBCKAlgebra.bckSub_one, f.map_zero]

/-! ### Section 4: Theorem 3.2 — Sufficient Condition for Gap and Unbounded Counterexample -/

/-- **Repaired Theorem 3.2**: if $\mathcal{D}_\phi = \{\mathrm{ds}(\phi, \mathbf{C}_m) < 1 \mid
m \ge 2\}$ attains a maximum $d_{m_0} < 1$, then every finite *bounded* commutative BCK-algebra
$A$ satisfies either $\mathrm{ds}(\phi, A) = 1$ or $\mathrm{ds}(\phi, A) \le d_{m_0}$. -/
theorem sufficient_condition_bounded_comm {k : ℕ} (e : BoundedBCKEq k) {m₀ : ℕ} [NeZero m₀]
    (hmax : ∀ (m : ℕ) [NeZero m], 2 ≤ m →
      satDeg (BCKChain m) (fun v ↦ e.holds v) < 1 →
      satDeg (BCKChain m) (fun v ↦ e.holds v) ≤ satDeg (BCKChain m₀) (fun v ↦ e.holds v)) :
    ∀ (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A],
      IsCommutative A →
      satDeg A (fun v ↦ e.holds v) = 1 ∨
      satDeg A (fun v ↦ e.holds v) ≤ satDeg (BCKChain m₀) (fun v ↦ e.holds v) := by
  intro A _ _ _ hcomm
  obtain ⟨m, j, hne, hj, ⟨eqv⟩⟩ := romanowska_traczyk_bounded A hcomm
  have hprod : satDeg A (fun v ↦ e.holds v) =
      ∏ i : Fin m, satDeg (BCKChain (j i)) (fun v ↦ e.holds v) := by
    rw [eqv.satDeg_eq e, satDeg_boundedBCKEq_pi]
  rw [hprod]
  by_cases hall : ∀ i : Fin m, satDeg (BCKChain (j i)) (fun v ↦ e.holds v) = 1
  · exact Or.inl (Finset.prod_eq_one fun i _ ↦ hall i)
  · right
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hle1 : ∀ i : Fin m, satDeg (BCKChain (j i)) (fun v ↦ e.holds v) ≤ 1 := fun i ↦ by
      have : Nonempty (BCKChain (j i)) := ⟨0⟩
      exact satDeg_le_one _ _
    have h0 : ∀ i : Fin m, 0 ≤ satDeg (BCKChain (j i)) (fun v ↦ e.holds v) := fun i ↦
      satDeg_nonneg _ _
    have hi₀_lt : satDeg (BCKChain (j i₀)) (fun v ↦ e.holds v) < 1 :=
      lt_of_le_of_ne (hle1 i₀) hi₀
    have hprod_le : ∏ i : Fin m, satDeg (BCKChain (j i)) (fun v ↦ e.holds v) ≤
        satDeg (BCKChain (j i₀)) (fun v ↦ e.holds v) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, satDeg (BCKChain (j i)) (fun v ↦ e.holds v) ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ ↦ h0 i) (fun i _ ↦ hle1 i)
      exact mul_le_of_le_one_right (h0 i₀) hrest
    exact le_trans hprod_le (hmax (j i₀) (hj i₀) hi₀_lt)

/-- `HasFiniteSatGap` wrapper for Theorem 3.2 over any indexed family of finite bounded
commutative BCK-algebras. -/
theorem hasFiniteSatGap_of_sufficient_condition_bounded_comm {k : ℕ} {ι : Type*}
    (F : ι → Type*) [∀ i, BoundedSubtractiveBCKAlgebra (F i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (F i)] (hcomm : ∀ i, IsCommutative (F i))
    (e : BoundedBCKEq k) {m₀ : ℕ} [NeZero m₀]
    (hmax : ∀ (m : ℕ) [NeZero m], 2 ≤ m →
      satDeg (BCKChain m) (fun v ↦ e.holds v) < 1 →
      satDeg (BCKChain m) (fun v ↦ e.holds v) ≤ satDeg (BCKChain m₀) (fun v ↦ e.holds v))
    (hlt : satDeg (BCKChain m₀) (fun v ↦ e.holds v) < 1) :
    HasFiniteSatGap (fun i ↦ satDeg (F i) (fun v ↦ e.holds v))
      (1 - satDeg (BCKChain m₀) (fun v ↦ e.holds v)) := by
  rw [hasFiniteSatGap_iff]
  refine ⟨by linarith, fun i ↦ ?_⟩
  rcases sufficient_condition_bounded_comm e hmax (F i) (hcomm i) with h1 | hle
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- Corollary of Theorem 3.2 for unbounded BCK equations evaluated in finite bounded commutative
BCK-algebras. -/
theorem sufficient_condition_bounded_comm_bckEq {k : ℕ} (e : BCKEq k) {m₀ : ℕ} [NeZero m₀]
    (hmax : ∀ (m : ℕ) [NeZero m], 2 ≤ m →
      satDeg (BCKChain m) (fun v ↦ e.holds v) < 1 →
      satDeg (BCKChain m) (fun v ↦ e.holds v) ≤ satDeg (BCKChain m₀) (fun v ↦ e.holds v)) :
    ∀ (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A],
      IsCommutative A →
      satDeg A (fun v ↦ e.holds v) = 1 ∨
      satDeg A (fun v ↦ e.holds v) ≤ satDeg (BCKChain m₀) (fun v ↦ e.holds v) := by
  intro A _ _ _ hcomm
  have hcA : satDeg A (fun v ↦ (BoundedBCKEq.ofBCKEq e).holds v) = satDeg A (fun v ↦ e.holds v) :=
    satDeg_congr fun v ↦ BoundedBCKEq.holds_ofBCKEq e v
  have hc0 : satDeg (BCKChain m₀) (fun v ↦ (BoundedBCKEq.ofBCKEq e).holds v) =
      satDeg (BCKChain m₀) (fun v ↦ e.holds v) :=
    satDeg_congr fun v ↦ BoundedBCKEq.holds_ofBCKEq e v
  have h := sufficient_condition_bounded_comm (BoundedBCKEq.ofBCKEq e)
    (fun m _ hm hltm ↦ by
      have hcm : satDeg (BCKChain m) (fun v ↦ (BoundedBCKEq.ofBCKEq e).holds v) =
          satDeg (BCKChain m) (fun v ↦ e.holds v) :=
        satDeg_congr fun v ↦ BoundedBCKEq.holds_ofBCKEq e v
      rw [hcm] at hltm
      rw [hcm, hc0]
      exact hmax m hm hltm)
    A hcomm
  rwa [hcA, hc0] at h

/-- The positive implicative equation $(\mathrm{E}_1)$: $(x_0 \cdot x_1) \cdot x_1 = x_0 \cdot x_1$.
-/
def pidEq : BCKEq 2 :=
  ⟨.sub (.sub (.var 0) (.var 1)) (.var 1), .sub (.var 0) (.var 1)⟩

/-- Satisfaction of `pidEq` coincides with the positive implicative degree `pid`. -/
theorem satDeg_pidEq_eq_pid (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    satDeg A (fun v ↦ pidEq.holds v) = pid A := by
  rw [satDeg_def, pid_def]
  congr 1; norm_cast
  refine Finset.card_bij (fun v _ ↦ (v 0, v 1)) ?_ ?_ ?_
  · intro v hv
    rw [mem_pidSet]
    rw [mem_satSet, BCKEq.holds_iff, pidEq] at hv
    simpa [BCKTerm.eval_sub, BCKTerm.eval_var] using hv
  · intro v₁ _ v₂ _ h
    rw [Prod.mk.injEq] at h
    funext i
    match i with
    | ⟨0, _⟩ => exact h.1
    | ⟨1, _⟩ => exact h.2
  · rintro ⟨a, b⟩ h
    rw [mem_pidSet] at h
    refine ⟨fun i ↦ if i.1 = 0 then a else b, ?_, rfl⟩
    rw [mem_satSet, BCKEq.holds_iff, pidEq]
    simpa [BCKTerm.eval_sub, BCKTerm.eval_var] using h

private lemma card_strict_pairs_two_mul (m : ℕ) :
    2 * ((Finset.range m ×ˢ Finset.range m).filter fun p : ℕ × ℕ ↦ 0 < p.2 ∧ p.2 < p.1).card =
      (m - 1) * (m - 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let S : ℕ → Finset (ℕ × ℕ) :=
      fun n ↦ (Finset.range n ×ˢ Finset.range n).filter fun p : ℕ × ℕ ↦ 0 < p.2 ∧ p.2 < p.1
    let T : Finset (ℕ × ℕ) := ((Finset.range m).filter (fun y ↦ 0 < y)).image (fun y ↦ (m, y))
    have hsplit : S (m + 1) = S m ∪ T := by
      ext ⟨x, y⟩
      simp only [S, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hx, hy⟩, hy0, hyx⟩
        by_cases hxm : x < m
        · exact Or.inl ⟨⟨hxm, by omega⟩, hy0, hyx⟩
        · exact Or.inr ⟨y, ⟨by omega, hy0⟩, Prod.ext (by omega) rfl⟩
      · rintro (⟨⟨hx, hy⟩, hy0, hyx⟩ | ⟨z, ⟨hzm, hz0⟩, hEq⟩)
        · exact ⟨⟨by omega, by omega⟩, hy0, hyx⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨⟨by omega, by omega⟩, hz0, hzm⟩
    have hdisj : Disjoint (S m) T := by
      rw [Finset.disjoint_left]
      intro p hpS hpT
      simp only [S, T, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_image] at hpS hpT
      rcases hpT with ⟨_, _, rfl⟩
      exact absurd hpS.1.1 (by omega)
    have hcardT : T.card = m - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      have hfilt : (Finset.range m).filter (fun y ↦ 0 < y) = (Finset.range m).erase 0 := by
        ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]; omega
      rw [hfilt]
      rcases m with _ | m
      · simp
      · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos m)), Finset.card_range]
    change 2 * (S (m + 1)).card = (m + 1 - 1) * (m + 1 - 2)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hcardT, mul_add, ih]
    rcases m with _ | _ | m
    · simp
    · simp
    · have hsub1 : m + 1 + 1 - 2 = m := by omega
      have hsub2 : m + 1 + 1 + 1 - 2 = m + 1 := by omega
      simp only [Nat.add_sub_cancel, hsub1, hsub2]
      ring

/-- Exact formula for `satDeg (BCKChain m) pidEq` for $m \ge 1$. -/
theorem satDeg_pidEq_bckChain (m : ℕ) [NeZero m] :
    satDeg (BCKChain m) (fun v ↦ pidEq.holds v) =
      (2 * (m : ℚ) ^ 2 - (((m - 1) * (m - 2) : ℕ) : ℚ)) / (2 * (m : ℚ) ^ 2) := by
  set failFin : Finset (Fin 2 → BCKChain m) := Finset.univ.filter fun v ↦ ¬ pidEq.holds v
  have hsatEq : satSet (BCKChain m) (fun v ↦ pidEq.holds v) =
      Finset.univ.filter fun v ↦ pidEq.holds v := by
    ext v; simp [mem_satSet]
  have hsum : (satSet (BCKChain m) (fun v ↦ pidEq.holds v)).card + failFin.card = m ^ 2 := by
    rw [hsatEq]
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ :
      Finset (Fin 2 → BCKChain m))) (p := fun v ↦ pidEq.holds v)
    simpa [failFin, BCKChain.card_bckChain] using h1
  have hfail : failFin.card =
      ((Finset.range m ×ˢ Finset.range m).filter fun p : ℕ × ℕ ↦ 0 < p.2 ∧ p.2 < p.1).card := by
    refine Finset.card_bij (fun v _ ↦ ((v 0).toFin.1, (v 1).toFin.1)) ?_ ?_ ?_
    · intro v hv
      simp only [failFin, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨(v 0).toFin.2, (v 1).toFin.2⟩, ?_⟩
      have hne : (v 0).toFin.1 - (v 1).toFin.1 - (v 1).toFin.1 ≠ (v 0).toFin.1 - (v 1).toFin.1 :=
        fun heq ↦ hv (by
          rw [BCKEq.holds_iff, pidEq]
          simp only [BCKTerm.eval_sub, BCKTerm.eval_var]
          ext; simpa [BCKChain.val_bckSub] using heq)
      omega
    · intro v₁ _ v₂ _ h
      rw [Prod.mk.injEq] at h
      funext i
      match i with
      | ⟨0, _⟩ => exact BCKChain.ext (Fin.ext h.1)
      | ⟨1, _⟩ => exact BCKChain.ext (Fin.ext h.2)
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxy
      refine ⟨fun i ↦ if i.1 = 0 then ⟨⟨x, hxy.1.1⟩⟩ else ⟨⟨y, hxy.1.2⟩⟩, ?_, rfl⟩
      simp only [failFin, Finset.mem_filter, Finset.mem_univ, true_and, BCKEq.holds_iff, pidEq,
        BCKTerm.eval_sub, BCKTerm.eval_var]
      intro heq
      have hval := congrArg (fun z : BCKChain m ↦ z.toFin.1) heq
      simp only [BCKChain.val_bckSub, Fin.val_zero, ↓reduceIte, Fin.val_one,
        one_ne_zero] at hval
      omega
  have h2fail : 2 * failFin.card = (m - 1) * (m - 2) := hfail ▸ card_strict_pairs_two_mul m
  rw [satDeg_def, BCKChain.card_bckChain]
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hsumQ : ((satSet (BCKChain m) (fun v ↦ pidEq.holds v)).card : ℚ) + (failFin.card : ℚ) =
      (m : ℚ) ^ 2 := by exact_mod_cast hsum
  have h2failQ : 2 * (failFin.card : ℚ) = (((m - 1) * (m - 2) : ℕ) : ℚ) := by
    exact_mod_cast h2fail
  rw [div_eq_div_iff (pow_ne_zero 2 hm0) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hm0))]
  nlinarith

/-- On $\mathbf{C}_3$, the positive implicative equation has satisfiability degree $8/9$. -/
theorem satDeg_pidEq_bckChain_three :
    satDeg (BCKChain 3) (fun v ↦ pidEq.holds v) = 8 / 9 := by
  rw [satDeg_pidEq_bckChain 3]; norm_num

/-- Among all finite BCK-chains $\mathbf{C}_m$ ($m \ge 2$) not satisfying positive implicativity,
the maximum satisfiability degree is $8/9$, attained at $m_0 = 3$. -/
theorem satDeg_pidEq_bckChain_le (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (hlt : satDeg (BCKChain m) (fun v ↦ pidEq.holds v) < 1) :
    satDeg (BCKChain m) (fun v ↦ pidEq.holds v) ≤ 8 / 9 := by
  rw [satDeg_pidEq_bckChain m] at hlt ⊢
  by_cases hm2 : m = 2
  · subst hm2; norm_num at hlt
  · have hm3 : 3 ≤ m := by omega
    have hprod_nat : 2 * m ^ 2 ≤ 9 * ((m - 1) * (m - 2)) := by
      have h1 : m = (m - 3) + 3 := by omega
      have h2 : m - 1 = (m - 3) + 2 := by omega
      have h3 : m - 2 = (m - 3) + 1 := by omega
      nlinarith
    have hprodQ : 2 * (m : ℚ) ^ 2 ≤ 9 * (((m - 1) * (m - 2) : ℕ) : ℚ) := by
      exact_mod_cast hprod_nat
    have hpos : (0 : ℚ) < 2 * (m : ℚ) ^ 2 := by positivity
    rw [div_le_iff₀ hpos]; linarith

/-- On the unbounded commutative BCK-algebra $\mathbf{3}^{\mathrm{c}} \sqcup \mathbf{2}$, the
positive implicative equation has satisfiability degree $15/16$. -/
theorem satDeg_pidEq_bckUnion_threeC_bckTwo :
    satDeg (BCKUnion ThreeC BCKTwo) (fun v ↦ pidEq.holds v) = 15 / 16 := by
  rw [satDeg_def, BCKUnion.card_bckUnion, BCKChain.card_bckChain, BCKChain.card_bckChain]
  have h2ne : (⟨⟨2, by omega⟩⟩ : ThreeC) ≠ 0 := fun h ↦ by
    have hv := congrArg (fun x : ThreeC ↦ x.toFin.1) h; simp at hv
  have h1ne : (⟨⟨1, by omega⟩⟩ : ThreeC) ≠ 0 := fun h ↦ by
    have hv := congrArg (fun x : ThreeC ↦ x.toFin.1) h; simp at hv
  let a2 : {x : ThreeC // x ≠ 0} := ⟨⟨⟨2, by omega⟩⟩, h2ne⟩
  let a1 : {x : ThreeC // x ≠ 0} := ⟨⟨⟨1, by omega⟩⟩, h1ne⟩
  let v₀ : Fin 2 → BCKUnion ThreeC BCKTwo := fun i ↦
    if i.1 = 0 then BCKUnion.inl a2 else BCKUnion.inl a1
  have hset : satSet (BCKUnion ThreeC BCKTwo) (fun v ↦ pidEq.holds v) = Finset.univ.erase v₀ := by
    ext v
    simp only [mem_satSet, Finset.mem_erase, Finset.mem_univ, and_true, BCKEq.holds_iff, pidEq,
      BCKTerm.eval_sub, BCKTerm.eval_var]
    constructor
    · intro h heq
      subst heq
      have hsub : bckSub (bckSub (v₀ 0) (v₀ 1)) (v₀ 1) =
          BCKUnion.embedLeft (B := BCKTwo) (bckSub (bckSub a2.1 a1.1) a1.1) := by
        change bckSub (bckSub (BCKUnion.inl a2) (BCKUnion.inl a1)) (BCKUnion.inl a1) = _
        rw [BCKUnion.bckSub_inl_inl, ← BCKUnion.embedLeft_ne_zero a1.2, BCKUnion.embedLeft_bckSub]
      have hrhs : bckSub (v₀ 0) (v₀ 1) =
          BCKUnion.embedLeft (B := BCKTwo) (bckSub a2.1 a1.1) := by
        change bckSub (BCKUnion.inl a2) (BCKUnion.inl a1) = _
        rw [BCKUnion.bckSub_inl_inl]
      rw [hsub, hrhs] at h
      have hv := congrArg (fun x : ThreeC ↦ x.toFin.1) (BCKUnion.embedLeft_injective h)
      simp [a1, a2] at hv
    · intro hne
      rcases hv0 : v 0 with _ | a | b <;> rcases hv1 : v 1 with _ | a' | b'
      · simp [BCKUnion.zero_def]
      · simp [BCKUnion.zero_def]
      · simp [BCKUnion.zero_def]
      · simp [BCKUnion.zero_def]
      · rw [BCKUnion.bckSub_inl_inl, ← BCKUnion.embedLeft_ne_zero a'.2, BCKUnion.embedLeft_bckSub]
        congr 1; ext
        have ha : a.1.toFin.1 ≠ 0 := fun h0 ↦ a.2 (BCKChain.ext (Fin.ext h0))
        have ha' : a'.1.toFin.1 ≠ 0 := fun h0 ↦ a'.2 (BCKChain.ext (Fin.ext h0))
        have hlt1 := a.1.toFin.2; have hlt2 := a'.1.toFin.2
        have hnot21 : ¬ (a.1.toFin.1 = 2 ∧ a'.1.toFin.1 = 1) := by
          rintro ⟨h2, h1⟩
          apply hne; funext i
          match i with
          | ⟨0, _⟩ =>
            change v 0 = v₀ 0; rw [hv0]
            exact congrArg BCKUnion.inl (Subtype.ext (BCKChain.ext (Fin.ext h2)))
          | ⟨1, _⟩ =>
            change v 1 = v₀ 1; rw [hv1]
            exact congrArg BCKUnion.inl (Subtype.ext (BCKChain.ext (Fin.ext h1)))
        simp only [BCKChain.val_bckSub]; omega
      · simp
      · simp [BCKUnion.zero_def]
      · simp
      · rw [BCKUnion.bckSub_inr_inr, ← BCKUnion.embedRight_ne_zero b'.2,
          BCKUnion.embedRight_bckSub]
        congr 1; exact (isPositiveImplicative_iff BCKTwo).mp bckTwo_isPositiveImplicative b.1 b'.1
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, BCKUnion.card_bckUnion, BCKChain.card_bckChain, BCKChain.card_bckChain]
  norm_num

/-- **Counterexample to literal Theorem 3.2**: for the positive implicative equation
$(x \cdot y) \cdot y = x \cdot y$, the sequence $d_m = \mathrm{ds}(\mathrm{E}_1, \mathbf{C}_m)$
has maximum $< 1$ equal to $d_3 = 8/9$, yet the finite (unbounded) commutative BCK-algebra
$\mathbf{3}^{\mathrm{c}} \sqcup \mathbf{2}$ has satisfiability degree $15/16 \in (8/9, 1)$. -/
theorem sufficient_condition_unbounded_counterexample :
    satDeg (BCKChain 3) (fun v ↦ pidEq.holds v) = 8 / 9 ∧
    (∀ (m : ℕ) [NeZero m], 2 ≤ m →
      satDeg (BCKChain m) (fun v ↦ pidEq.holds v) < 1 →
      satDeg (BCKChain m) (fun v ↦ pidEq.holds v) ≤
        satDeg (BCKChain 3) (fun v ↦ pidEq.holds v)) ∧
    IsCommutative (BCKUnion ThreeC BCKTwo) ∧
    satDeg (BCKUnion ThreeC BCKTwo) (fun v ↦ pidEq.holds v) = 15 / 16 ∧
    satDeg (BCKChain 3) (fun v ↦ pidEq.holds v) <
      satDeg (BCKUnion ThreeC BCKTwo) (fun v ↦ pidEq.holds v) ∧
    satDeg (BCKUnion ThreeC BCKTwo) (fun v ↦ pidEq.holds v) < 1 := by
  refine ⟨satDeg_pidEq_bckChain_three, ?_,
    BCKUnion.isCommutative_of_isCommutative threeC_isCommutative bckTwo_isCommutative,
    satDeg_pidEq_bckUnion_threeC_bckTwo, ?_, ?_⟩
  · intro m _ hm hlt
    rw [satDeg_pidEq_bckChain_three]
    exact satDeg_pidEq_bckChain_le m hm hlt
  · rw [satDeg_pidEq_bckChain_three, satDeg_pidEq_bckUnion_threeC_bckTwo]; norm_num
  · rw [satDeg_pidEq_bckUnion_threeC_bckTwo]; norm_num

end Papers.arxiv_2209_13704
