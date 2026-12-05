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

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Papers.arxiv_2211_13360.InfFamilyGL2

import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo

/-!
# Iterated Conjugation Quandles on $\mathrm{PGL}(2, \mathbb{C})$

Formalization of the $\mathrm{PGL}(2, \mathbb{C})$ half of Section 5 of Pedro Lopes and Manpreet
Singh,
*Constructing an infinite family of quandles from a quandle*, `arXiv:2211.13360`
(`document.tex`, lines 1191–1256), proved under standard Lean axioms.

We transfer $n$-th roots and the conjugacy-class decomposition from $\mathrm{GL}(2, \mathbb{C})$
to $\mathrm{PGL}(2, \mathbb{C})$, establish infinite type (`⊤`) of projective Jordan components and
of `Quandle.ConjN (-n) PGL(2, ℂ)`, classify $k$-quandle connected components of
`Quandle.ConjN (-n) PGL(2, ℂ)` with exact cardinality $1 + \lfloor k n / 2 \rfloor$, repair the
trivial-component count ($1 + \lfloor n / 2 \rfloor$, with counterexample $2 \ne 3$ at $n = 3$),
and use the $2$-quandle component count $n + 1$ to prove that the quandles
`Quandle.ConjN (-n) PGL(2, ℂ)` (equivalently `Quandle.Iter n (Quandle.Conj PGL(2, ℂ))`) are
pairwise non-isomorphic for all positive integers $n$.

## Main declarations

- `exists_pow_eq_pgl2_complex`, `isConj_mk_pgl_iff`: $n$-th roots and conjugacy in
  $\mathrm{PGL}(2, \mathbb{C})$.
- `pglDiagSubquandle`, `pglJordanSubquandle`, `pglOneSubquandle`, `pglDiagSubquandle_eq_iff`,
  `pglDiagSubquandle_one_eq_iff`, `pglDiagSubquandle_eq_one_div`,
  `orbitSubquandle_conjN_pgl2_eq`, `mem_range_orbitSubquandle_pgl2_iff`: connected components of
  `Quandle.ConjN (-n) PGL(2, ℂ)`.
- `type_pglJordanSubquandle`, `type_conjN_pgl2`, `type_conj_pgl2`: infinite type (`⊤`) of
  $M_{[a]}$, `Quandle.ConjN (-n) PGL(2, ℂ)`, and `Quandle.Conj PGL(2, ℂ)`.
- `isNQuandle_pglDiagSubquandle_conjN_iff`, `isNQuandle_pglDiagSubquandle_iff`,
  `not_isTrivial_of_nontrivial_orbit_pgl2`: $n$-subquandle criteria in
  $\mathrm{PGL}(2, \mathbb{C})$.
- `pglNQuandleComponentOfFin`, `bijective_pglNQuandleComponentOfFin`,
  `finEquivNQuandleComponentsPGL2`, `finite_nQuandleComponents_conjN_pgl2`,
  `natCard_nQuandleComponents_conjN_pgl2`: exact $k$-quandle component count
  $1 + \lfloor k n / 2 \rfloor$.
- `finite_trivialComponents_conjN_pgl2`, `natCard_trivialComponents_conjN_pgl2`,
  `pglDiagSubquandle_cubeRoot_eq_sq`, `natCard_trivialComponents_conjN_three_pgl2`,
  `not_forall_natCard_trivialComponents_conjN_pgl2_eq`,
  `natCard_trivialComponents_conjN_ne_self_of_three_le`: repaired trivial-component count
  $1 + \lfloor n / 2 \rfloor$ and counterexample at $n = 3$ (and all $n \ge 3$).
- `natCard_nQuandleComponents_two_conjN_pgl2`, `isEmpty_conjN_neg_pgl2_equiv`,
  `isEmpty_conjN_pgl2_equiv`, `isEmpty_iter_conj_pgl2_equiv`,
  `exists_quandle_type_eq_top_pairwise_nonIso_iter`,
  `isEmpty_conjN_neg_gl2_equiv_of_conjecture`: pairwise non-isomorphism of
  $\mathrm{Conj}_n(\mathrm{PGL}(2, \mathbb{C}))$ and conditional consequence for
  $\mathrm{GL}(2, \mathbb{C})$.

## Source correspondence

`document.tex`, Section 5 (lines 1191–1256):
- Remark & Proposition on $\mathrm{PGL}(2, \mathbb{C})$ (`L1193–1206`):
  `exists_pow_eq_pgl2_complex`, `isConj_mk_pgl_iff`, `pglDiagSubquandle_eq_iff`,
  `mem_range_orbitSubquandle_pgl2_iff`.
-  (`L1208–1210`) & Corollary (`L1212–1214`):
  `type_pglJordanSubquandle`, `type_conjN_pgl2`, `type_conj_pgl2`.
-  (`L1215–1217`) &  (`L1223–1225`):
  `not_isTrivial_of_nontrivial_orbit_pgl2`, `isNQuandle_pglDiagSubquandle_conjN_iff`,
  `isNQuandle_pglDiagSubquandle_iff`.
-  (`L1239–1244`):
  `natCard_trivialComponents_conjN_pgl2`, `pglDiagSubquandle_cubeRoot_eq_sq`,
  `natCard_trivialComponents_conjN_three_pgl2`,
  `not_forall_natCard_trivialComponents_conjN_pgl2_eq`,
  `natCard_trivialComponents_conjN_ne_self_of_three_le`.
-  (`L1025–1027`, `L1246–1251`) & Question
  (`L1253–1255`): `natCard_nQuandleComponents_two_conjN_pgl2`, `isEmpty_conjN_neg_pgl2_equiv`,
  `isEmpty_conjN_pgl2_equiv`, `isEmpty_iter_conj_pgl2_equiv`,
  `exists_quandle_type_eq_top_pairwise_nonIso_iter`, `isEmpty_conjN_neg_gl2_equiv_of_conjecture`.

## Formalization notes

-  (`document.tex`, lines 1239–1244) states that
  $\mathrm{Conj}_n(\mathrm{PGL}(2, \mathbb{C}))$ has $n$ trivial connected components, overlooking
  $M_{[1, \omega]} = M_{[1, \omega^{-1}]}$; the exact count is $1 + \lfloor n / 2 \rfloor$
  (`2 ≠ 3` at `n = 3`). Counting $2$-quandle connected components gives $n + 1$, recovering
   for all $m \ne n$. See
  `Papers/arxiv_2211_13360/README.md` (`## Formalization Notes`).
-/

public section

open scoped Quandles MatrixGroups

namespace Papers.arxiv_2211_13360

/-! ### Conjugacy Classes and Connected Components in $\mathrm{PGL}(2, \mathbb{C})$ -/

section ComponentsPGL2

private lemma mul_scalar_eq_iff {g h : GL (Fin 2) ℂ} {u : ℂˣ} :
    g * Matrix.GeneralLinearGroup.scalar (Fin 2) u = h ↔
      g = Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ * h := by
  refine ⟨fun hgh ↦ ?_, fun hgh ↦ ?_⟩
  · calc g = g * Matrix.GeneralLinearGroup.scalar (Fin 2) u *
          Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ := by
          rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = h * Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ := by rw [hgh]
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ * h :=
          (Matrix.GeneralLinearGroup.scalar_commute u⁻¹ h).symm
  · rw [hgh, mul_assoc, (Matrix.GeneralLinearGroup.scalar_commute u h).symm, ← mul_assoc,
      ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- Every element of `PGL(2, ℂ)` admits an $n$-th root for every positive integer `n`. -/
theorem exists_pow_eq_pgl2_complex {n : ℕ} (hn : 0 < n) (x : PGL(2, ℂ)) :
    ∃ y : PGL(2, ℂ), y ^ n = x := by
  obtain ⟨P, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective x
  obtain ⟨Q, rfl⟩ := exists_pow_eq_gl2_complex hn P
  exact ⟨Matrix.ProjGenLinGroup.mk Q, (Matrix.ProjGenLinGroup.mk.map_pow Q n).symm⟩

/-- Two elements `mk A` and `mk B` of `PGL(2, ℂ)` are conjugate if and only if `A` is conjugate in
`GL (Fin 2) ℂ` to `scalar (Fin 2) k * B` for some nonzero scalar `k : ℂˣ`. -/
theorem isConj_mk_pgl_iff {A B : GL (Fin 2) ℂ} :
    IsConj (Matrix.ProjGenLinGroup.mk A) (Matrix.ProjGenLinGroup.mk B) ↔
      ∃ k : ℂˣ, IsConj A (Matrix.GeneralLinearGroup.scalar (Fin 2) k * B) := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := isConj_iff.mp h
    obtain ⟨P, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective x
    have hmk : Matrix.ProjGenLinGroup.mk (P * A * P⁻¹) = Matrix.ProjGenLinGroup.mk B := by
      rw [map_mul, map_mul, map_inv, hx]
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk
    exact ⟨u⁻¹, isConj_iff.mpr ⟨P, mul_scalar_eq_iff.mp hu⟩⟩
  · obtain ⟨P, hP⟩ := isConj_iff.mp hk
    refine isConj_iff.mpr ⟨Matrix.ProjGenLinGroup.mk P, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, hP, map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul]

/-- The projective diagonal conjugacy-class subquandle $M_{[a, b]}$ in
`Quandle.ConjN m PGL(2, ℂ)`. -/
def pglDiagSubquandle (m : ℤ) (a b : ℂˣ) : Subquandle (Quandle.ConjN m PGL(2, ℂ)) :=
  conjClassSubquandle m (Matrix.ProjGenLinGroup.mk (TauCeti.diagGL ![a, b]))

/-- Definitional unfolding of `pglDiagSubquandle`. -/
theorem pglDiagSubquandle_def (m : ℤ) (a b : ℂˣ) :
    pglDiagSubquandle m a b =
      conjClassSubquandle m (Matrix.ProjGenLinGroup.mk (TauCeti.diagGL ![a, b])) := by rfl

@[simp, grind =]
theorem mem_pglDiagSubquandle {m : ℤ} {a b : ℂˣ} {x : Quandle.ConjN m PGL(2, ℂ)} :
    x ∈ pglDiagSubquandle m a b ↔
      IsConj x.val (Matrix.ProjGenLinGroup.mk (TauCeti.diagGL ![a, b])) :=
  mem_conjClassSubquandle

private lemma scalar_mul_diagGL_pair (k a b : ℂˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) k * TauCeti.diagGL ![a, b] =
      TauCeti.diagGL ![k * a, k * b] := by
  rw [← TauCeti.diagGL_const, ← map_mul]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Characterization of $M_{[a, b]}$ as $\{[A] \mid A \in M_{k a, k b} \text{ for some }
k \in \mathbb{C}^*\}$. -/
theorem mem_pglDiagSubquandle_iff_exists_scalar {m : ℤ} {a b : ℂˣ}
    {x : Quandle.ConjN m PGL(2, ℂ)} :
    x ∈ pglDiagSubquandle m a b ↔
      ∃ (k : ℂˣ) (A : GL (Fin 2) ℂ),
        IsConj A (TauCeti.diagGL ![k * a, k * b]) ∧ Matrix.ProjGenLinGroup.mk A = x.val := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, A, hA, hmk⟩ ↦ ?_⟩
  · obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective x.val
    rw [mem_pglDiagSubquandle, ← hA, isConj_mk_pgl_iff] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, A, scalar_mul_diagGL_pair k a b ▸ hk, hA⟩
  · rw [mem_pglDiagSubquandle, ← hmk, isConj_mk_pgl_iff]
    exact ⟨k, scalar_mul_diagGL_pair k a b ▸ hA⟩

/-- The projective Jordan conjugacy-class subquandle $M_{[a]}$ in `Quandle.ConjN m PGL(2, ℂ)`. -/
def pglJordanSubquandle (m : ℤ) (a : ℂˣ) : Subquandle (Quandle.ConjN m PGL(2, ℂ)) :=
  conjClassSubquandle m (Matrix.ProjGenLinGroup.mk (TauCeti.jordanGL a (1 : ℂ)))

/-- Definitional unfolding of `pglJordanSubquandle`. -/
theorem pglJordanSubquandle_def (m : ℤ) (a : ℂˣ) :
    pglJordanSubquandle m a =
      conjClassSubquandle m (Matrix.ProjGenLinGroup.mk (TauCeti.jordanGL a (1 : ℂ))) := by rfl

@[simp, grind =]
theorem mem_pglJordanSubquandle {m : ℤ} {a : ℂˣ} {x : Quandle.ConjN m PGL(2, ℂ)} :
    x ∈ pglJordanSubquandle m a ↔
      IsConj x.val (Matrix.ProjGenLinGroup.mk (TauCeti.jordanGL a (1 : ℂ))) :=
  mem_conjClassSubquandle

private lemma isConj_scalar_mul_jordanGL_one (k a : ℂˣ) :
    IsConj (Matrix.GeneralLinearGroup.scalar (Fin 2) k * TauCeti.jordanGL a (1 : ℂ))
      (TauCeti.jordanGL (k * a) (1 : ℂ)) := by
  have hmul : Matrix.GeneralLinearGroup.scalar (Fin 2) k * TauCeti.jordanGL a (1 : ℂ) =
      TauCeti.jordanGL (k * a) (k : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, TauCeti.coe_jordanGL]
  rw [hmul]
  exact TauCeti.isConj_jordanGL (k * a) k

/-- Characterization of $M_{[a]}$ as $\{[A] \mid A \in M_{k a} \text{ for some }
k \in \mathbb{C}^*\}$. -/
theorem mem_pglJordanSubquandle_iff_exists_scalar {m : ℤ} {a : ℂˣ}
    {x : Quandle.ConjN m PGL(2, ℂ)} :
    x ∈ pglJordanSubquandle m a ↔
      ∃ (k : ℂˣ) (A : GL (Fin 2) ℂ),
        IsConj A (TauCeti.jordanGL (k * a) (1 : ℂ)) ∧ Matrix.ProjGenLinGroup.mk A = x.val := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, A, hA, hmk⟩ ↦ ?_⟩
  · obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective x.val
    rw [mem_pglJordanSubquandle, ← hA, isConj_mk_pgl_iff] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, A, hk.trans (isConj_scalar_mul_jordanGL_one k a), hA⟩
  · rw [mem_pglJordanSubquandle, ← hmk, isConj_mk_pgl_iff]
    exact ⟨k, hA.trans (isConj_scalar_mul_jordanGL_one k a).symm⟩

/-- All projective Jordan subquandles $M_{[a]}$ in `Quandle.ConjN m PGL(2, ℂ)` coincide with
$M_{[1]}$. -/
theorem pglJordanSubquandle_eq (m : ℤ) (a b : ℂˣ) :
    pglJordanSubquandle m a = pglJordanSubquandle m b := by
  rw [pglJordanSubquandle_def, pglJordanSubquandle_def, conjClassSubquandle_eq_iff,
    isConj_mk_pgl_iff]
  exact ⟨a * b⁻¹, by simpa [mul_assoc] using (isConj_scalar_mul_jordanGL_one (a * b⁻¹) b).symm⟩

/-- The singleton identity subquandle $\{1\}$ in `Quandle.ConjN m PGL(2, ℂ)`. -/
def pglOneSubquandle (m : ℤ) : Subquandle (Quandle.ConjN m PGL(2, ℂ)) :=
  conjClassSubquandle m (1 : PGL(2, ℂ))

/-- Definitional unfolding of `pglOneSubquandle`. -/
theorem pglOneSubquandle_def (m : ℤ) :
    pglOneSubquandle m = conjClassSubquandle m (1 : PGL(2, ℂ)) := by rfl

@[simp, grind =]
theorem mem_pglOneSubquandle {m : ℤ} {x : Quandle.ConjN m PGL(2, ℂ)} :
    x ∈ pglOneSubquandle m ↔ x.val = 1 := by
  rw [pglOneSubquandle_def, mem_conjClassSubquandle]
  simp

@[simp]
theorem coe_pglOneSubquandle (m : ℤ) :
    (pglOneSubquandle m : Set (Quandle.ConjN m PGL(2, ℂ))) = {Quandle.ConjN.ofVal 1} := by
  ext x
  simp [Quandle.ConjN.ext_iff]

/-- Exact equality criterion for projective diagonal classes $M_{[a, b]} = M_{[c, d]}$. -/
theorem pglDiagSubquandle_eq_iff (m : ℤ) (a b c d : ℂˣ) :
    pglDiagSubquandle m a b = pglDiagSubquandle m c d ↔
      ∃ k : ℂˣ, (a = k * c ∧ b = k * d) ∨ (a = k * d ∧ b = k * c) := by
  rw [pglDiagSubquandle_def, pglDiagSubquandle_def, conjClassSubquandle_eq_iff, isConj_mk_pgl_iff]
  simp only [scalar_mul_diagGL_pair, TauCeti.isConj_diagGL_iff]

/-- Normalized equality criterion: $M_{[1, a]} = M_{[1, b]}$ iff `b = a` or `b = a⁻¹`. -/
theorem pglDiagSubquandle_one_eq_iff (m : ℤ) (a b : ℂˣ) :
    pglDiagSubquandle m 1 a = pglDiagSubquandle m 1 b ↔ b = a ∨ b = a⁻¹ := by
  rw [pglDiagSubquandle_eq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, ⟨hk1, hka⟩ | ⟨hkb, hk1⟩⟩
    · have hk : k = 1 := by simpa using hk1.symm
      rw [hk, one_mul] at hka
      exact Or.inl hka.symm
    · have hk : k = a := by simpa using hk1.symm
      rw [hk] at hkb
      exact Or.inr (eq_inv_of_mul_eq_one_right hkb.symm)
  · rintro (h | h)
    · exact ⟨1, Or.inl ⟨(one_mul 1).symm, by rw [one_mul, h]⟩⟩
    · exact ⟨a, Or.inr ⟨by rw [h, mul_inv_cancel], (mul_one a).symm⟩⟩

/-- Scaling invariance $M_{[a, b]} = M_{[1, b / a]}$ in `PGL(2, ℂ)`. -/
theorem pglDiagSubquandle_eq_one_div (m : ℤ) (a b : ℂˣ) :
    pglDiagSubquandle m a b = pglDiagSubquandle m 1 (b / a) :=
  (pglDiagSubquandle_eq_iff m a b 1 (b / a)).mpr
    ⟨a, Or.inl ⟨(mul_one a).symm, by rw [mul_comm a, div_mul_cancel]⟩⟩

/-- A projective diagonal class $M_{[a, b]}$ is never equal to $M_{[c]}$. -/
theorem pglDiagSubquandle_ne_pglJordanSubquandle (m : ℤ) (a b c : ℂˣ) :
    pglDiagSubquandle m a b ≠ pglJordanSubquandle m c := fun h ↦
  let ⟨k, hk⟩ := isConj_mk_pgl_iff.mp (conjClassSubquandle_eq_iff.mp h)
  TauCeti.not_isConj_diagGL_jordanGL_one a b (k * c) (hk.trans (isConj_scalar_mul_jordanGL_one k c))

/-- For `a ≠ b`, $M_{[a, b]}$ is never equal to the identity singleton $\{1\}$. -/
theorem pglDiagSubquandle_ne_pglOneSubquandle (m : ℤ) {a b : ℂˣ} (hab : a ≠ b) :
    pglDiagSubquandle m a b ≠ pglOneSubquandle m := by
  intro h
  have hmem : Quandle.ConjN.ofVal (Matrix.ProjGenLinGroup.mk (TauCeti.diagGL ![a, b])) ∈
      pglDiagSubquandle m a b := mem_pglDiagSubquandle.mpr (IsConj.refl _)
  rw [h] at hmem
  have h1 := Matrix.ProjGenLinGroup.mk_eq_one.mp (mem_pglOneSubquandle.mp hmem)
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h1
  obtain ⟨c, hc⟩ := h1
  rw [← TauCeti.diagGL_const] at hc
  have hfun := TauCeti.diagGL_injective hc
  exact hab ((congrFun hfun 0).symm.trans (congrFun hfun 1))

/-- The projective Jordan class $M_{[a]}$ is never equal to the identity singleton $\{1\}$. -/
theorem pglJordanSubquandle_ne_pglOneSubquandle (m : ℤ) (a : ℂˣ) :
    pglJordanSubquandle m a ≠ pglOneSubquandle m := by
  intro h
  have hmem : Quandle.ConjN.ofVal (Matrix.ProjGenLinGroup.mk (TauCeti.jordanGL a (1 : ℂ))) ∈
      pglJordanSubquandle m a := mem_pglJordanSubquandle.mpr (IsConj.refl _)
  rw [h] at hmem
  exact TauCeti.notMem_range_scalar_jordanGL one_ne_zero
    (Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp
      (Matrix.ProjGenLinGroup.mk_eq_one.mp (mem_pglOneSubquandle.mp hmem)))

/-- For `m ≠ 0`, the `Inn`-orbit of `x` in `Quandle.ConjN m PGL(2, ℂ)` is its conjugacy class. -/
theorem orbitSubquandle_conjN_pgl2_eq {m : ℤ} (hm : m ≠ 0) (x : PGL(2, ℂ)) :
    orbitSubquandle (Quandle.ConjN.ofVal x : Quandle.ConjN m PGL(2, ℂ)) =
      conjClassSubquandle m x :=
  orbitSubquandle_conjN_eq_conjClassSubquandle
    (exists_pow_eq_pgl2_complex (Int.natAbs_pos.mpr hm)) x

/-- For every positive integer `n`, the connected components of `Quandle.ConjN (-n) PGL(2, ℂ)` are
precisely $M_{[a, b]}$ (`a ≠ b`), $M_{[a]}$, and the identity singleton `{1}`. -/
theorem mem_range_orbitSubquandle_pgl2_iff {n : ℕ} (hn : 0 < n)
    {C : Subquandle (Quandle.ConjN (-(n : ℤ)) PGL(2, ℂ))} :
    C ∈ Set.range orbitSubquandle ↔
      (∃ a b : ℂˣ, a ≠ b ∧ C = pglDiagSubquandle (-(n : ℤ)) a b) ∨
        (∃ a : ℂˣ, C = pglJordanSubquandle (-(n : ℤ)) a) ∨
        C = pglOneSubquandle (-(n : ℤ)) := by
  have hm : (-(n : ℤ)) ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    rw [← Quandle.ConjN.ofVal_val x, orbitSubquandle_conjN_pgl2_eq hm]
    obtain ⟨g, hg⟩ := Matrix.ProjGenLinGroup.mk_surjective x.val
    rw [← hg]
    rcases gl2_complex_conjugacy_classification g with ⟨a, b, hab, h⟩ | ⟨a, h⟩ | ⟨a, rfl⟩
    · exact Or.inl ⟨a, b, hab, by
        rw [pglDiagSubquandle_def, conjClassSubquandle_eq_iff]
        exact Matrix.ProjGenLinGroup.mk.map_isConj h⟩
    · exact Or.inr (Or.inl ⟨a, by
        rw [pglJordanSubquandle_def, conjClassSubquandle_eq_iff]
        exact Matrix.ProjGenLinGroup.mk.map_isConj h⟩)
    · exact Or.inr (Or.inr (by rw [Matrix.ProjGenLinGroup.mk_scalar, pglOneSubquandle_def]))
  · rintro (⟨a, b, _, rfl⟩ | ⟨a, rfl⟩ | rfl)
    · rw [pglDiagSubquandle_def]
      exact ⟨Quandle.ConjN.ofVal _, orbitSubquandle_conjN_pgl2_eq hm _⟩
    · rw [pglJordanSubquandle_def]
      exact ⟨Quandle.ConjN.ofVal _, orbitSubquandle_conjN_pgl2_eq hm _⟩
    · rw [pglOneSubquandle_def]
      exact ⟨Quandle.ConjN.ofVal _, orbitSubquandle_conjN_pgl2_eq hm _⟩

/-- For every `a : ℂˣ` and positive integer `n`, $M_{[a]}$ inside `Quandle.ConjN (-n) PGL(2, ℂ)`
has infinite type (`⊤`). -/
theorem type_pglJordanSubquandle {n : ℕ} (hn : 0 < n) (a : ℂˣ) :
    Quandle.type (pglJordanSubquandle (-(n : ℤ)) a) = ⊤ := by
  rw [Quandle.type_eq_top_iff]
  intro k hk hnq
  let p : pglJordanSubquandle (-(n : ℤ)) a :=
    ⟨Quandle.ConjN.ofVal (Matrix.ProjGenLinGroup.mk (TauCeti.jordanGL a 1)),
      mem_pglJordanSubquandle.mpr (IsConj.refl _)⟩
  let x : pglJordanSubquandle (-(n : ℤ)) a :=
    ⟨Quandle.ConjN.ofVal (Matrix.ProjGenLinGroup.mk (lowerTriGL a a 1)),
      mem_pglJordanSubquandle.mpr
        (Matrix.ProjGenLinGroup.mk.map_isConj
          (mem_jordanClass_iff.mp (lowerJordan_mem_jordanClass a)))⟩
  have hpx := congrArg (fun u : pglJordanSubquandle (-(n : ℤ)) a ↦ u.1.val)
    (Quandle.isNQuandle_iff.mp hnq p x)
  rw [val_pow_innerAut_subquandle_conjN] at hpx
  change Matrix.ProjGenLinGroup.mk (TauCeti.jordanGL a 1) ^ ((k : ℤ) * -(n : ℤ)) *
      Matrix.ProjGenLinGroup.mk (lowerTriGL a a 1) *
      Matrix.ProjGenLinGroup.mk (TauCeti.jordanGL a 1) ^ (-((k : ℤ) * -(n : ℤ))) =
    Matrix.ProjGenLinGroup.mk (lowerTriGL a a 1) at hpx
  rw [← map_zpow, ← map_zpow, ← map_mul, ← map_mul, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hpx
  obtain ⟨u, hu⟩ := hpx
  have hs : (k : ℤ) * (-(n : ℤ)) ≠ 0 := mul_ne_zero (by omega) (by omega)
  exact not_exists_scalar_zpow_jordanGL_conj_lowerTriGL a hs ⟨u⁻¹, mul_scalar_eq_iff.mp hu⟩

/-- For every positive integer `n`, `Quandle.ConjN (-n) PGL(2, ℂ)` has infinite type (`⊤`). -/
theorem type_conjN_pgl2 {n : ℕ} (hn : 0 < n) :
    Quandle.type (Quandle.ConjN (-(n : ℤ)) PGL(2, ℂ)) = ⊤ :=
  type_eq_top_of_subquandle (pglJordanSubquandle (-(n : ℤ)) 1) (type_pglJordanSubquandle hn 1)

/-- The conjugation quandle `Quandle.Conj PGL(2, ℂ)` has infinite type (`⊤`). -/
theorem type_conj_pgl2 : Quandle.type (Quandle.Conj PGL(2, ℂ)) = ⊤ :=
  (Quandle.type_congr ((conjNNegEquiv 1 PGL(2, ℂ)).trans (Quandle.conjNOneEquivConj _))).symm
    |>.trans (type_conjN_pgl2 Nat.one_pos)

/-- For `a b : ℂˣ` and `r m : ℕ`, $M_{[a, b]}$ inside `Quandle.ConjN (-m) PGL(2, ℂ)` is an
`r`-quandle if and only if `(a / b) ^ (r * m) = 1`. -/
theorem isNQuandle_pglDiagSubquandle_conjN_iff {r m : ℕ} (a b : ℂˣ) :
    Quandle.IsNQuandle r (pglDiagSubquandle (-(m : ℤ)) a b) ↔ (a / b) ^ (r * m) = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab; simp
    · let p : pglDiagSubquandle (-(m : ℤ)) a b :=
        ⟨Quandle.ConjN.ofVal (Matrix.ProjGenLinGroup.mk (TauCeti.diagGL ![a, b])),
          mem_pglDiagSubquandle.mpr (IsConj.refl _)⟩
      let x : pglDiagSubquandle (-(m : ℤ)) a b :=
        ⟨Quandle.ConjN.ofVal (Matrix.ProjGenLinGroup.mk (TauCeti.GL2Borel.mk a b 1)),
          mem_pglDiagSubquandle.mpr
            (Matrix.ProjGenLinGroup.mk.map_isConj
              (mem_diagClass_iff.mp (borel_mem_diagClass hab 1)))⟩
      have hpx := congrArg (fun u : pglDiagSubquandle (-(m : ℤ)) a b ↦ u.1.val)
        (Quandle.isNQuandle_iff.mp h p x)
      rw [val_pow_innerAut_subquandle_conjN] at hpx
      have hexp : (r : ℤ) * (-(m : ℤ)) = -((r * m : ℕ) : ℤ) := by push_cast; ring
      change Matrix.ProjGenLinGroup.mk (TauCeti.diagGL ![a, b]) ^ ((r : ℤ) * -(m : ℤ)) *
          Matrix.ProjGenLinGroup.mk (TauCeti.GL2Borel.mk a b 1) *
          Matrix.ProjGenLinGroup.mk (TauCeti.diagGL ![a, b]) ^ (-((r : ℤ) * -(m : ℤ))) =
        Matrix.ProjGenLinGroup.mk (TauCeti.GL2Borel.mk a b 1) at hpx
      rw [hexp, neg_neg, zpow_neg, zpow_natCast, ← map_pow, ← map_inv, ← map_mul, ← map_mul,
        diagGL_pair_pow, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hpx
      obtain ⟨u, hu⟩ := hpx
      exact pow_eq_one_of_borel_diagGL_scalar hu
  · rw [Quandle.isNQuandle_iff]
    intro x y
    obtain ⟨k, A, hA, hmk⟩ := mem_pglDiagSubquandle_iff_exists_scalar.mp x.2
    have hka : (k * b) * (a / b) = k * a := by rw [mul_assoc, mul_comm b, div_mul_cancel]
    have hA_mem : Quandle.ConjN.ofVal A ∈
        glDiagSubquandle (-1) ((k * b) * (a / b)) ((k * b) * 1) := by
      simpa only [mem_glDiagSubquandle, hka, mul_one] using hA
    have hx_pow : x.1.val ^ (r * m) = 1 := by
      rw [← hmk, ← map_pow, pow_eq_scalar_of_mem_glDiagSubquandle h (one_pow (r * m)) (k * b)
        hA_mem, Matrix.ProjGenLinGroup.mk_scalar]
    apply Subtype.ext
    apply Quandle.ConjN.ext
    rw [val_pow_innerAut_subquandle_conjN,
      show (r : ℤ) * (-(m : ℤ)) = -((r * m : ℕ) : ℤ) by push_cast; ring, neg_neg, zpow_neg,
      zpow_natCast, hx_pow, inv_one, one_mul, mul_one]

/-- For `a b : ℂˣ` and `n : ℕ`, $M_{[a, b]}$ is an `n`-subquandle of `Quandle.ConjN (-1) PGL(2, ℂ)`
if and only if `(a / b) ^ n = 1`. -/
theorem isNQuandle_pglDiagSubquandle_iff {n : ℕ} (a b : ℂˣ) :
    Quandle.IsNQuandle n (pglDiagSubquandle (-1) a b) ↔ (a / b) ^ n = 1 := by
  simpa using isNQuandle_pglDiagSubquandle_conjN_iff (r := n) (m := 1) a b

/-- Every connected component of `Quandle.ConjN (-1) PGL(2, ℂ)` having more than one element is a
non-trivial subquandle. -/
theorem not_isTrivial_of_nontrivial_orbit_pgl2
    {C : Subquandle (Quandle.ConjN (-1) PGL(2, ℂ))}
    (hC : C ∈ Set.range orbitSubquandle) [Nontrivial C] : ¬ Shelf.IsTrivial C := by
  have hC' : C ∈ Set.range
      (orbitSubquandle (Q := Quandle.ConjN (-((1 : ℕ) : ℤ)) PGL(2, ℂ))) := hC
  rcases (mem_range_orbitSubquandle_pgl2_iff Nat.one_pos).mp hC' with
    ⟨a, b, hab, rfl⟩ | ⟨a, rfl⟩ | rfl
  · intro htriv
    have hpow := (isNQuandle_pglDiagSubquandle_conjN_iff (r := 1) (m := 1) a b).mp
      (isNQuandle_one_iff_isTrivial.mpr htriv)
    rw [mul_one, pow_one, div_eq_one] at hpow
    exact hab hpow
  · rw [← isNQuandle_one_iff_isTrivial]
    exact Quandle.type_eq_top_iff.mp (type_pglJordanSubquandle Nat.one_pos a) 1 Nat.one_pos
  · exfalso
    obtain ⟨u, v, huv⟩ := exists_pair_ne (pglOneSubquandle (-((1 : ℕ) : ℤ)))
    exact huv (Subtype.ext (Quandle.ConjN.ext
      ((mem_pglOneSubquandle.mp u.2).trans (mem_pglOneSubquandle.mp v.2).symm)))

end ComponentsPGL2

/-! ### Counting $k$-Quandle Components in $\mathrm{PGL}(2, \mathbb{C})$ and Main Theorem -/

section CountingAndMainTheorem

/-- The invertible complex root of unity $\exp(2 \pi i \cdot j / N) \in \mathbb{C}^*$. -/
noncomputable def expRootUnit (N j : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / N)) (Complex.exp_ne_zero _)

/-- Definitional unfolding of `expRootUnit`. -/
theorem expRootUnit_def (N j : ℕ) :
    expRootUnit N j =
      Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / N))
        (Complex.exp_ne_zero _) := by rfl

@[simp, grind =]
theorem expRootUnit_val (N j : ℕ) :
    (expRootUnit N j : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / N) := by rfl

private lemma expRootUnit_pow {N : ℕ} (hN : N ≠ 0) (j : ℕ) : expRootUnit N j ^ N = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, expRootUnit_val, Units.val_one, ← Complex.exp_nat_mul,
    show (N : ℂ) * (2 * Real.pi * Complex.I * (j : ℕ) / N) =
      2 * Real.pi * Complex.I * (j * N : ℕ) / N by push_cast; ring]
  exact (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN).mpr (dvd_mul_left N j)

private lemma expRootUnit_eq_one_iff {N : ℕ} (hN : N ≠ 0) {j : ℕ} :
    expRootUnit N j = 1 ↔ N ∣ j :=
  Units.ext_iff.trans (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN)

private lemma expRootUnit_mul (N i j : ℕ) :
    expRootUnit N i * expRootUnit N j = expRootUnit N (i + j) := by
  apply Units.ext
  simp only [Units.val_mul, expRootUnit_val, ← Complex.exp_add, Nat.cast_add]
  congr 1
  ring

/-- Explicit indexing map from `Fin (1 + k * n / 2)` to the `k`-quandle connected components of
`Quandle.ConjN (-n) PGL(2, ℂ)`, sending `0` to `{1}` and `j ≥ 1` to
$M_{[1, \exp(2 \pi i j / (k n))]}$. -/
noncomputable def pglNQuandleComponentOfFin {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (i : Fin (1 + k * n / 2)) : nQuandleComponents k (Quandle.ConjN (-(n : ℤ)) PGL(2, ℂ)) :=
  if hi : i.1 = 0 then
    ⟨pglOneSubquandle (-(n : ℤ)),
      mem_nQuandleComponents.mpr
        ⟨(mem_range_orbitSubquandle_pgl2_iff hn).mpr (Or.inr (Or.inr rfl)),
          Quandle.isNQuandle_iff.mpr fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
            have hx1 : x = Quandle.ConjN.ofVal 1 :=
              Quandle.ConjN.ext (mem_pglOneSubquandle.mp hx)
            have hy1 : y = Quandle.ConjN.ofVal 1 :=
              Quandle.ConjN.ext (mem_pglOneSubquandle.mp hy)
            subst hx1 hy1
            apply Subtype.ext
            apply Quandle.ConjN.ext
            rw [val_pow_innerAut_subquandle_conjN]
            simp⟩⟩
  else
    ⟨pglDiagSubquandle (-(n : ℤ)) 1 (expRootUnit (k * n) i.1), by
      have hN : k * n ≠ 0 := (Nat.mul_pos hk hn).ne'
      have hne1 : expRootUnit (k * n) i.1 ≠ 1 := by
        rw [ne_eq, expRootUnit_eq_one_iff hN]
        exact fun hdvd ↦ by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hdvd; omega
      refine mem_nQuandleComponents.mpr
        ⟨(mem_range_orbitSubquandle_pgl2_iff hn).mpr (Or.inl ⟨1, _, hne1.symm, rfl⟩), ?_⟩
      rw [isNQuandle_pglDiagSubquandle_conjN_iff, one_div, inv_pow, expRootUnit_pow hN, inv_one]⟩

/-- The indexing map `pglNQuandleComponentOfFin` is bijective for all `0 < k` and `0 < n`. -/
theorem bijective_pglNQuandleComponentOfFin {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Function.Bijective (pglNQuandleComponentOfFin hk hn) := by
  have hN : k * n ≠ 0 := (Nat.mul_pos hk hn).ne'
  refine ⟨fun i j hij ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · have hval := congrArg Subtype.val hij
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact Fin.ext (hi.trans hj.symm)
    · exfalso
      simp only [pglNQuandleComponentOfFin, hi, hj, ↓reduceDIte] at hval
      have hne1 : expRootUnit (k * n) j.1 ≠ 1 := by
        rw [ne_eq, expRootUnit_eq_one_iff hN]
        exact fun hdvd ↦ by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hdvd; omega
      exact pglDiagSubquandle_ne_pglOneSubquandle (-(n : ℤ)) hne1.symm hval.symm
    · exfalso
      simp only [pglNQuandleComponentOfFin, hi, hj, ↓reduceDIte] at hval
      have hne1 : expRootUnit (k * n) i.1 ≠ 1 := by
        rw [ne_eq, expRootUnit_eq_one_iff hN]
        exact fun hdvd ↦ by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hdvd; omega
      exact pglDiagSubquandle_ne_pglOneSubquandle (-(n : ℤ)) hne1.symm hval
    · simp only [pglNQuandleComponentOfFin, hi, hj, ↓reduceDIte,
        pglDiagSubquandle_one_eq_iff] at hval
      rcases hval with heq | hinv
      · have hle_eq : ∀ {u v : ℕ}, u < 1 + k * n / 2 → v < 1 + k * n / 2 → u ≤ v →
            expRootUnit (k * n) u = expRootUnit (k * n) v → u = v := by
          intro u v _ hv huv h_eq
          have hmul : expRootUnit (k * n) u * expRootUnit (k * n) (v - u) =
              expRootUnit (k * n) u * 1 := by
            rw [mul_one, expRootUnit_mul, Nat.add_sub_of_le huv, h_eq]
          have hdvd := (expRootUnit_eq_one_iff hN).mp (mul_left_cancel hmul)
          by_cases hsub : v - u = 0
          · omega
          · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hsub) hdvd
            omega
        rcases Nat.le_total i.1 j.1 with hle | hle
        · exact Fin.ext (hle_eq i.2 j.2 hle heq.symm)
        · exact Fin.ext (hle_eq j.2 i.2 hle heq).symm
      · have hprod : expRootUnit (k * n) (i.1 + j.1) = 1 := by
          rw [← expRootUnit_mul, hinv, mul_inv_cancel]
        have hdvd := (expRootUnit_eq_one_iff hN).mp hprod
        have := Nat.le_of_dvd (by omega : 0 < i.1 + j.1) hdvd
        exact Fin.ext (by omega)
  · obtain ⟨hC_orb, hC_nq⟩ := mem_nQuandleComponents.mp hC
    have hnez : NeZero (k * n) := ⟨hN⟩
    rcases (mem_range_orbitSubquandle_pgl2_iff hn).mp hC_orb with
      ⟨a, b, hab, rfl⟩ | ⟨a, rfl⟩ | rfl
    · have heq_div := pglDiagSubquandle_eq_one_div (-(n : ℤ)) a b
      have hu_ne : b / a ≠ 1 := div_ne_one.mpr hab.symm
      have hC_nq' : Quandle.IsNQuandle k (pglDiagSubquandle (-(n : ℤ)) 1 (b / a)) :=
        heq_div ▸ hC_nq
      have hu_pow : (b / a) ^ (k * n) = 1 := by
        have h1 := (isNQuandle_pglDiagSubquandle_conjN_iff 1 (b / a)).mp hC_nq'
        rwa [one_div, inv_pow, inv_eq_one] at h1
      obtain ⟨r, hr_lt, hr_eq⟩ := (Complex.mem_rootsOfUnity (k * n) (b / a)).mp
        ((_root_.mem_rootsOfUnity (k * n) (b / a)).mpr hu_pow)
      have hur : expRootUnit (k * n) r = b / a :=
        Units.ext (by simpa [expRootUnit_val, mul_div_assoc] using hr_eq)
      have hr0 : r ≠ 0 := fun hr0 ↦ hu_ne <| by
        rw [← hur, hr0]
        exact (expRootUnit_eq_one_iff hN).mpr (dvd_zero _)
      by_cases hr_le : r ≤ k * n / 2
      · refine ⟨⟨r, by omega⟩, Subtype.ext ?_⟩
        simp only [pglNQuandleComponentOfFin, hr0, ↓reduceDIte, hur, heq_div]
      · let r' : ℕ := k * n - r
        have hr'0 : r' ≠ 0 := by omega
        refine ⟨⟨r', by omega⟩, Subtype.ext ?_⟩
        simp only [pglNQuandleComponentOfFin, hr'0, ↓reduceDIte, heq_div,
          pglDiagSubquandle_one_eq_iff]
        refine Or.inr (eq_inv_of_mul_eq_one_right ?_)
        rw [← hur, expRootUnit_mul, Nat.sub_add_cancel (le_of_lt hr_lt)]
        exact (expRootUnit_eq_one_iff hN).mpr (dvd_refl _)
    · exfalso
      exact Quandle.type_eq_top_iff.mp (type_pglJordanSubquandle hn a) k hk hC_nq
    · exact ⟨⟨0, by omega⟩, Subtype.ext (by simp [pglNQuandleComponentOfFin])⟩

/-- Explicit bijection between `Fin (1 + k * n / 2)` and the set of `k`-quandle connected
components of `Quandle.ConjN (-n) PGL(2, ℂ)` for positive integers `k` and `n`. -/
noncomputable def finEquivNQuandleComponentsPGL2 {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Fin (1 + k * n / 2) ≃ nQuandleComponents k (Quandle.ConjN (-(n : ℤ)) PGL(2, ℂ)) :=
  Equiv.ofBijective (pglNQuandleComponentOfFin hk hn) (bijective_pglNQuandleComponentOfFin hk hn)

/-- For positive integers `k` and `n`, the set of `k`-quandle connected components of
`Quandle.ConjN (-n) PGL(2, ℂ)` is finite. -/
theorem finite_nQuandleComponents_conjN_pgl2 {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Finite (nQuandleComponents k (Quandle.ConjN (-(n : ℤ)) PGL(2, ℂ))) :=
  Finite.of_equiv _ (finEquivNQuandleComponentsPGL2 hk hn)

/-- For positive integers `k` and `n`, `Quandle.ConjN (-n) PGL(2, ℂ)` has `1 + k * n / 2` connected
components that are `k`-quandles. -/
theorem natCard_nQuandleComponents_conjN_pgl2 {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Nat.card (nQuandleComponents k (Quandle.ConjN (-(n : ℤ)) PGL(2, ℂ))) = 1 + k * n / 2 := by
  rw [← Nat.card_congr (finEquivNQuandleComponentsPGL2 hk hn), Nat.card_fin]

/-- For every positive integer `n`, the set of trivial connected components of
`Quandle.ConjN (-n) PGL(2, ℂ)` is finite. -/
theorem finite_trivialComponents_conjN_pgl2 {n : ℕ} (hn : 0 < n) :
    Finite (trivialComponents (Quandle.ConjN (-(n : ℤ)) PGL(2, ℂ))) := by
  rw [trivialComponents_eq_nQuandleComponents_one]
  exact finite_nQuandleComponents_conjN_pgl2 Nat.one_pos hn

/-- Repaired count of trivial connected components in `PGL(2, ℂ)`: for every positive integer `n`,
`Quandle.ConjN (-n) PGL(2, ℂ)` has `1 + n / 2` connected components that are trivial
subquandles. -/
theorem natCard_trivialComponents_conjN_pgl2 {n : ℕ} (hn : 0 < n) :
    Nat.card (trivialComponents (Quandle.ConjN (-(n : ℤ)) PGL(2, ℂ))) = 1 + n / 2 := by
  rw [trivialComponents_eq_nQuandleComponents_one,
    natCard_nQuandleComponents_conjN_pgl2 Nat.one_pos hn, one_mul]

/-- Any cube root of unity `ζ : ℂˣ` (`ζ ^ 3 = 1`) satisfies $M_{[1, \zeta]} = M_{[1, \zeta^2]}$ in
`Quandle.ConjN m PGL(2, ℂ)` because `ζ ^ 2 = ζ⁻¹`. -/
theorem pglDiagSubquandle_cubeRoot_eq_sq (m : ℤ) {ζ : ℂˣ} (hζ : ζ ^ 3 = 1) :
    pglDiagSubquandle m 1 ζ = pglDiagSubquandle m 1 (ζ ^ 2) :=
  (pglDiagSubquandle_one_eq_iff m ζ (ζ ^ 2)).mpr <|
    Or.inr (eq_inv_of_mul_eq_one_right ((by group : ζ * ζ ^ 2 = ζ ^ 3).trans hζ))

/-- At `n = 3`, `Quandle.ConjN (-3) PGL(2, ℂ)` has finitely many trivial connected components, and
their exact cardinality is `2 ≠ 3` (namely `{1}` and $M_{[1, \zeta_3]} = M_{[1, \zeta_3^2]}$). -/
theorem natCard_trivialComponents_conjN_three_pgl2 :
    Finite (trivialComponents (Quandle.ConjN (-3) PGL(2, ℂ))) ∧
      Nat.card (trivialComponents (Quandle.ConjN (-3) PGL(2, ℂ))) = 2 ∧
      Nat.card (trivialComponents (Quandle.ConjN (-3) PGL(2, ℂ))) ≠ 3 := by
  have hcard : Nat.card (trivialComponents (Quandle.ConjN (-3) PGL(2, ℂ))) = 1 + 3 / 2 :=
    natCard_trivialComponents_conjN_pgl2 (n := 3) (by decide)
  exact ⟨finite_trivialComponents_conjN_pgl2 (n := 3) (by decide), by omega, by omega⟩

/-- Refutation of the claimed trivial-component count $n$ in `PGL(2, ℂ)`: it is false that
`Quandle.ConjN (-n) PGL(2, ℂ)` has `n` trivial connected components for all `n > 0`. -/
theorem not_forall_natCard_trivialComponents_conjN_pgl2_eq :
    ¬ ∀ n : ℕ, 0 < n →
      Nat.card (trivialComponents (Quandle.ConjN (-(n : ℤ)) PGL(2, ℂ))) = n := by
  intro h
  exact natCard_trivialComponents_conjN_three_pgl2.2.2 (h 3 (by decide))

/-- For every integer `n ≥ 3`, the number of trivial connected components of
`Quandle.ConjN (-n) PGL(2, ℂ)` is strictly less than `n` (in particular, not equal to `n`). -/
theorem natCard_trivialComponents_conjN_ne_self_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (trivialComponents (Quandle.ConjN (-(n : ℤ)) PGL(2, ℂ))) ≠ n := by
  rw [natCard_trivialComponents_conjN_pgl2 (by omega)]
  omega

/-- For every positive integer `n`, `Quandle.ConjN (-n) PGL(2, ℂ)` has `n + 1` connected components
that are `2`-quandles (involutory subquandles). -/
theorem natCard_nQuandleComponents_two_conjN_pgl2 {n : ℕ} (hn : 0 < n) :
    Nat.card (nQuandleComponents 2 (Quandle.ConjN (-(n : ℤ)) PGL(2, ℂ))) = n + 1 := by
  rw [natCard_nQuandleComponents_conjN_pgl2 zero_lt_two hn]
  omega

/-- For any distinct positive integers `m ≠ n`, `Quandle.ConjN (-m) PGL(2, ℂ)` is not isomorphic to
`Quandle.ConjN (-n) PGL(2, ℂ)`. -/
theorem isEmpty_conjN_neg_pgl2_equiv {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    IsEmpty (Quandle.ConjN (-(m : ℤ)) PGL(2, ℂ) ≃◃ Quandle.ConjN (-(n : ℤ)) PGL(2, ℂ)) := by
  refine ⟨fun e ↦ hmn ?_⟩
  have hcard := Nat.card_congr (nQuandleComponentsEquiv 2 e)
  rw [natCard_nQuandleComponents_two_conjN_pgl2 hm,
    natCard_nQuandleComponents_two_conjN_pgl2 hn] at hcard
  omega

/-- For any distinct positive integers `m ≠ n`, `Quandle.ConjN m PGL(2, ℂ)` is not isomorphic to
`Quandle.ConjN n PGL(2, ℂ)`. -/
theorem isEmpty_conjN_pgl2_equiv {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    IsEmpty (Quandle.ConjN (m : ℤ) PGL(2, ℂ) ≃◃ Quandle.ConjN (n : ℤ) PGL(2, ℂ)) :=
  ⟨fun e ↦ (isEmpty_conjN_neg_pgl2_equiv hm hn hmn).false
    ((conjNNegEquiv (m : ℤ) PGL(2, ℂ)).trans (e.trans (conjNNegEquiv (n : ℤ) PGL(2, ℂ)).symm))⟩

/-- For any distinct positive integers `m ≠ n`, the iterated conjugation quandles
`Quandle.Iter m (Quandle.Conj PGL(2, ℂ))` and `Quandle.Iter n (Quandle.Conj PGL(2, ℂ))` are
non-isomorphic. -/
theorem isEmpty_iter_conj_pgl2_equiv {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    IsEmpty (Quandle.Iter (m : ℤ) (Quandle.Conj PGL(2, ℂ)) ≃◃
      Quandle.Iter (n : ℤ) (Quandle.Conj PGL(2, ℂ))) :=
  ⟨fun e ↦ (isEmpty_conjN_pgl2_equiv hm hn hmn).false
    ((Quandle.Iter.conjEquivConjN (m : ℤ) PGL(2, ℂ)).symm.trans
      (e.trans (Quandle.Iter.conjEquivConjN (n : ℤ) PGL(2, ℂ))))⟩

/-- Solution to the infinite-family problem: `Quandle.Conj PGL(2, ℂ)` is a quandle of infinite type
whose positive integer iterations `Quandle.Iter n (Quandle.Conj PGL(2, ℂ))` (`0 < n`) are pairwise
non-isomorphic. -/
theorem exists_quandle_type_eq_top_pairwise_nonIso_iter :
    ∃ (Q : Type) (inst : Quandle Q),
      @Quandle.type Q inst = ⊤ ∧
        ∀ m n : ℕ, 0 < m → 0 < n → m ≠ n →
          IsEmpty (@Quandle.Iter (m : ℤ) Q ≃◃ @Quandle.Iter (n : ℤ) Q) :=
  ⟨Quandle.Conj PGL(2, ℂ), inferInstance, type_conj_pgl2, fun _ _ hm hn hmn ↦
    isEmpty_iter_conj_pgl2_equiv hm hn hmn⟩

/-- Conditional answer to the open question on `GL (Fin 2) ℂ`: assuming
`Quandle.InfiniteTypeIterNonIsoConjecture`, `Quandle.ConjN (-m) (GL (Fin 2) ℂ)` and
`Quandle.ConjN (-n) (GL (Fin 2) ℂ)` are non-isomorphic for all distinct positive integers
`m ≠ n`. -/
theorem isEmpty_conjN_neg_gl2_equiv_of_conjecture
    (h : Quandle.InfiniteTypeIterNonIsoConjecture.{0}) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) :
    IsEmpty (Quandle.ConjN (-(m : ℤ)) (GL (Fin 2) ℂ) ≃◃
      Quandle.ConjN (-(n : ℤ)) (GL (Fin 2) ℂ)) := by
  have hiter := Quandle.infiniteTypeIterNonIsoConjecture_iff.mp h
    (Quandle.Conj (GL (Fin 2) ℂ)) type_conj_gl2 m n hm hn hmn
  exact ⟨fun e ↦ hiter.false <| (Quandle.Iter.conjEquivConjN (m : ℤ) _).trans
    ((conjNNegEquiv (m : ℤ) _).symm.trans
      (e.trans ((conjNNegEquiv (n : ℤ) _).trans
        (Quandle.Iter.conjEquivConjN (n : ℤ) _).symm)))⟩

end CountingAndMainTheorem

end Papers.arxiv_2211_13360
