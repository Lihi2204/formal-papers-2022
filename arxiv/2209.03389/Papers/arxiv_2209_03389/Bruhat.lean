module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuantong Qu, "On explicit computation of
   Curtis homomorphisms for $GL(n,\mathbb{F}_q)$", arXiv:2209.03389 (v1),
   https://arxiv.org/abs/2209.03389. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularGroup
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Group

/-!
# Bruhat Decompositions, Weyl Elements, and Double-Coset Indices for `GL_n(F)`

This module sets up the structural group theory and Bruhat decompositions of $\mathrm{GL}_n(F)$
used throughout the explicit computation of Curtis homomorphisms for $\mathrm{GL}_n(\mathbb{F}_q)$
(`arXiv:2209.03389v1`):

1. **Triangular subgroups**: the lower-triangular Borel subgroup $B_n^-$
   (`Matrix.lowerTriangularGroup`) and lower-unitriangular subgroup $U_n^-$
   (`Matrix.lowerUnitriangularGroup`) from `PaperLib.LinearAlgebra.Matrix.TriangularGroup`, the
   diagonal projection `lowerTriangularDiag` and splitting `lowerTriangularDiagonalHom`, and
   intersections with $B_n$ and $U_n$.
2. **Weyl and block anti-diagonal elements**: the longest Weyl element $w_0$ (`w0GL`), the cyclic
   shift $w_1$ (`w1GL`), general block anti-diagonal elements $g_{n_1,\dots,n_s}(c_1,\dots,c_s)$
   (`blockAntiDiagGL`), and the maximal/minimal parabolic representatives `gMaxI`, `gMaxII`, and
   `gAntiDiag`.
3. **Bruhat decompositions and exact normal form**: $G_n = U_n T_n W_n U_n$, the disjoint
   opposite Bruhat decomposition $G_n = \bigsqcup_{w \in W_n} B_n^- w U_n$, and the exact normal
   form $g = b w u$ with $b \in B_n^-$ and $u$ in the inversion slice `lowerBruhatSlice n F w`
   (the stabilizer subgroup of $U_n$ with entries vanishing at $(i, j)$ where $i < j$ and
   $w(j) < w(i)$, which forms an exact cross-section for $B_n^- \backslash G_n$).
4. **Finite-field orders and indices**: $|U_n| = q^{n(n-1)/2}$, $|B_n^-| = (q-1)^n q^{n(n-1)/2}$,
   and the $q$-factorial / length-polynomial formulas for $[G_n : B_n^-]$.
5. **Double-coset indices**: `doubleCosetIndex g` $= |U_n g U_n| / |U_n|$ and the explicit
   evaluations for `gMaxI`, `gMaxII` ($q^{n-1}$ in $\mathrm{GL}_n$), and `gAntiDiag` ($|U_n|$).

## Source correspondence

* Section 1 (`arXiv:2209.03389v1`): $U_n$, $B_n^-$, $T_n$, $W_n$, Bruhat decompositions (1.1) and
  (1.2), and the exact slice `lowerBruhatSlice` correcting the overcounted raw sum in (1.4).
* Section 2 (`arXiv:2209.03389v1`): $g_{n_1,\dots,n_s}(c_1,\dots,c_s)$, $\mathrm{ind}(g)$, and
  Remarks 2.1 and 2.2.
* Sections 3–4 (`arXiv:2209.03389v1`): $w_1$, $w_0$, $g_{n-1,1}(1, a_n)$, $g_{1,n-1}(a_1, 1)$, and
  $a w_0 = g_{1,\dots,1}(a_1,\dots,a_n)$.
-/

@[expose] public section

open Matrix TauCeti
open scoped Pointwise

namespace Papers.arxiv_2209_03389

/-! ### 1. Lower-Triangular Borel Diagonal Projections and Intersections -/

section TriangularSubgroups

variable (n : ℕ) (F : Type*) [CommRing F]
variable {n F}

/-- The diagonal entries of a lower-triangular invertible matrix form a group homomorphism
`lowerTriangularGroup (Fin n) F →* (Fin n → Fˣ)`. -/
def lowerTriangularDiag : lowerTriangularGroup (Fin n) F →* (Fin n → Fˣ) :=
  MulEquiv.piUnits.toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun := fun g i ↦ ((g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i
      map_one' := by funext i; simp
      map_mul' := fun g h ↦ funext fun i ↦
        Matrix.mul_apply_diag_of_isLowerTriangular (LowerTriangularGroup.isLowerTriangular g)
          (LowerTriangularGroup.isLowerTriangular h) i }

/-- The `i`-th diagonal unit of `b ∈ lowerTriangularGroup (Fin n) F` coerces to `(i, i)`. -/
@[simp] theorem lowerTriangularDiag_apply_val (g : lowerTriangularGroup (Fin n) F) (i : Fin n) :
    ((lowerTriangularDiag g i : Fˣ) : F) =
      ((g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i := rfl

/-- The diagonal torus embeds into `lowerTriangularGroup (Fin n) F`. -/
def lowerTriangularDiagonalHom : (Fin n → Fˣ) →* lowerTriangularGroup (Fin n) F :=
  (TauCeti.diagGL (ι := Fin n) (k := F)).codRestrict (lowerTriangularGroup (Fin n) F) fun t ↦
    LowerTriangularGroup.mem_iff.mpr <| by
      rw [TauCeti.diagGL_coe]; exact Matrix.blockTriangular_diagonal _

/-- Coercing `lowerTriangularDiagonalHom t` to `GL (Fin n) F` recovers `TauCeti.diagGL t`. -/
@[simp] theorem coe_lowerTriangularDiagonalHom (t : Fin n → Fˣ) :
    ((lowerTriangularDiagonalHom t : lowerTriangularGroup (Fin n) F) : GL (Fin n) F) =
      TauCeti.diagGL t := rfl

/-- `lowerTriangularDiag` is left inverse to `lowerTriangularDiagonalHom`. -/
@[simp] theorem lowerTriangularDiag_diagonalHom (t : Fin n → Fˣ) :
    lowerTriangularDiag (lowerTriangularDiagonalHom t) = t := by
  ext i; simp [lowerTriangularDiag_apply_val, coe_lowerTriangularDiagonalHom]

/-- The diagonal projection `lowerTriangularDiag` is surjective. -/
theorem lowerTriangularDiag_surjective :
    Function.Surjective (lowerTriangularDiag (n := n) (F := F)) :=
  fun t ↦ ⟨lowerTriangularDiagonalHom t, lowerTriangularDiag_diagonalHom t⟩

variable (n F) in
/-- The diagonal torus sits inside `lowerTriangularGroup (Fin n) F`. -/
theorem diagonalTorus_le_lowerTriangularGroup :
    TauCeti.diagonalTorus F n ≤ lowerTriangularGroup (Fin n) F := fun _ hg ↦ by
  obtain ⟨t, rfl⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp hg
  exact (lowerTriangularDiagonalHom t).2

/-- An element of `lowerTriangularGroup (Fin n) F` has trivial diagonal iff it is lower
unitriangular. -/
theorem lowerTriangularDiag_eq_one_iff (g : lowerTriangularGroup (Fin n) F) :
    lowerTriangularDiag g = 1 ↔ (g : GL (Fin n) F) ∈ lowerUnitriangularGroup (Fin n) F :=
  ⟨fun h ↦ LowerUnitriangularGroup.mem_iff.mpr <|
      (isLowerUnitriangular_def _).mpr ⟨LowerTriangularGroup.isLowerTriangular g, fun i ↦ by
        simpa [lowerTriangularDiag_apply_val] using
          congrArg (fun t : Fin n → Fˣ ↦ ((t i : Fˣ) : F)) h⟩,
   fun h ↦ by
     ext i; have h' := LowerUnitriangularGroup.mem_iff.mp h
     simpa [lowerTriangularDiag_apply_val] using h'.apply_diag i⟩

/-- Dividing `g ∈ B_n^-` on the right by `diagGL d` puts it in `U_n^-` iff
`d = lowerTriangularDiag g`. -/
theorem mul_inv_diagGL_mem_lowerUnitriangularGroup_iff
    (g : lowerTriangularGroup (Fin n) F) (d : Fin n → Fˣ) :
    (g : GL (Fin n) F) * (TauCeti.diagGL d)⁻¹ ∈ lowerUnitriangularGroup (Fin n) F ↔
      lowerTriangularDiag g = d := by
  change ((g * (lowerTriangularDiagonalHom d)⁻¹ : lowerTriangularGroup (Fin n) F) :
      GL (Fin n) F) ∈ lowerUnitriangularGroup (Fin n) F ↔ _
  rw [← lowerTriangularDiag_eq_one_iff, map_mul, map_inv,
    lowerTriangularDiag_diagonalHom, mul_inv_eq_one]

/-- Dividing `g ∈ B_n^-` on the left by `diagGL d` puts it in `U_n^-` iff
`d = lowerTriangularDiag g`. -/
theorem inv_diagGL_mul_mem_lowerUnitriangularGroup_iff
    (g : lowerTriangularGroup (Fin n) F) (d : Fin n → Fˣ) :
    (TauCeti.diagGL d)⁻¹ * (g : GL (Fin n) F) ∈ lowerUnitriangularGroup (Fin n) F ↔
      lowerTriangularDiag g = d := by
  change (((lowerTriangularDiagonalHom d)⁻¹ * g : lowerTriangularGroup (Fin n) F) :
      GL (Fin n) F) ∈ lowerUnitriangularGroup (Fin n) F ↔ _
  rw [← lowerTriangularDiag_eq_one_iff, map_mul, map_inv,
    lowerTriangularDiag_diagonalHom, inv_mul_eq_one, eq_comm]

variable (n F) in
/-- Every element of `B_n^-` factors as `u * t` with `u ∈ U_n^-` and `t ∈ T_n`. -/
theorem lowerTriangularGroup_eq_mul_diagonal :
    (lowerTriangularGroup (Fin n) F : Set (GL (Fin n) F)) =
      (lowerUnitriangularGroup (Fin n) F : Set (GL (Fin n) F)) *
        (TauCeti.diagonalTorus F n : Set (GL (Fin n) F)) := by
  ext g; refine ⟨fun hg ↦ ?_, ?_⟩
  · let b : lowerTriangularGroup (Fin n) F := ⟨g, hg⟩; let d := lowerTriangularDiag b
    exact ⟨g * (TauCeti.diagGL d)⁻¹,
      (mul_inv_diagGL_mem_lowerUnitriangularGroup_iff b d).mpr rfl,
      TauCeti.diagGL d, TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩, by simp⟩
  · rintro ⟨_, hu, _, ht, rfl⟩; exact (lowerTriangularGroup (Fin n) F).mul_mem
      (lowerUnitriangularGroup_le_lowerTriangularGroup hu)
      (diagonalTorus_le_lowerTriangularGroup n F ht)

variable (n F) in
/-- Every element of `B_n^-` factors as `t * u` with `t ∈ T_n` and `u ∈ U_n^-`. -/
theorem lowerTriangularGroup_eq_diagonal_mul :
    (lowerTriangularGroup (Fin n) F : Set (GL (Fin n) F)) =
      (TauCeti.diagonalTorus F n : Set (GL (Fin n) F)) *
        (lowerUnitriangularGroup (Fin n) F : Set (GL (Fin n) F)) := by
  ext g; refine ⟨fun hg ↦ ?_, ?_⟩
  · let b : lowerTriangularGroup (Fin n) F := ⟨g, hg⟩; let d := lowerTriangularDiag b
    exact ⟨TauCeti.diagGL d, TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩,
      (TauCeti.diagGL d)⁻¹ * g,
      (inv_diagGL_mul_mem_lowerUnitriangularGroup_iff b d).mpr rfl, by simp⟩
  · rintro ⟨_, ht, _, hu, rfl⟩; exact (lowerTriangularGroup (Fin n) F).mul_mem
      (diagonalTorus_le_lowerTriangularGroup n F ht)
      (lowerUnitriangularGroup_le_lowerTriangularGroup hu)

variable (n F) in
/-- The intersection of the lower- and upper-triangular Borel subgroups is the diagonal torus. -/
theorem lowerTriangularGroup_inf_upperTriangularGroup_eq_diagonalTorus :
    lowerTriangularGroup (Fin n) F ⊓ TauCeti.upperTriangularGroup (Fin n) F =
      TauCeti.diagonalTorus F n := by
  ext g; simp only [Subgroup.mem_inf, LowerTriangularGroup.mem_iff,
    TauCeti.UpperTriangularGroup.mem_iff, TauCeti.mem_diagonalTorus_iff, Matrix.IsDiag]
  exact ⟨fun ⟨hL, hU⟩ i j hij ↦ (lt_or_gt_of_ne hij).elim (fun h ↦ hL h) (fun h ↦ hU h),
    fun hdiag ↦ ⟨fun _ _ hlt ↦ hdiag (OrderDual.toDual_lt_toDual.mp hlt).ne,
      fun _ _ hgt ↦ hdiag hgt.ne'⟩⟩

variable (n F) in
/-- The lower-triangular Borel and upper-unitriangular subgroups intersect trivially. -/
theorem lowerTriangularGroup_inf_upperUnitriangularGroup_eq_bot :
    lowerTriangularGroup (Fin n) F ⊓ TauCeti.upperUnitriangularGroup (Fin n) F = ⊥ := by
  rw [eq_bot_iff]; intro g ⟨hL, hU⟩
  have hL' := LowerTriangularGroup.mem_iff.mp hL
  have hU' := TauCeti.UpperUnitriangularGroup.mem_iff.mp hU
  rw [Subgroup.mem_bot]; apply Units.ext; ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hL' (OrderDual.toDual_lt_toDual.mp hij), hij.ne]
  · simp [hU'.apply_diag i]
  · simp [hU'.isUpperTriangular hji, hji.ne']

variable (n F) in
/-- The lower-unitriangular and upper-triangular subgroups intersect trivially. -/
theorem lowerUnitriangularGroup_inf_upperTriangularGroup_eq_bot :
    lowerUnitriangularGroup (Fin n) F ⊓ TauCeti.upperTriangularGroup (Fin n) F = ⊥ := by
  rw [eq_bot_iff]; intro g ⟨hL, hU⟩
  have hL' := LowerUnitriangularGroup.mem_iff.mp hL
  rw [Subgroup.mem_bot]; apply Units.ext; ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hL'.isLowerTriangular (OrderDual.toDual_lt_toDual.mp hij), hij.ne]
  · simp [hL'.apply_diag i]
  · simp [TauCeti.UpperTriangularGroup.mem_iff.mp hU hji, hji.ne']

end TriangularSubgroups

/-! ### 2. Weyl Elements and Block Anti-Diagonal Representatives -/

section WeylElements

section Semiring

variable (n : ℕ) (F : Type*) [Semiring F]

private theorem coe_permutationGL_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (i j : ι) :
    (TauCeti.permutationGL (k := F) σ : Matrix ι ι F) i j = if j = σ⁻¹ i then 1 else 0 := by
  have h := TauCeti.coe_mul_permutationGL_apply (k := F) 1 σ i j
  simp only [one_mul, Units.val_one, Matrix.one_apply] at h
  have hiff : i = σ j ↔ j = σ⁻¹ i := by rw [Equiv.Perm.inv_def, eq_comm, ← Equiv.eq_symm_apply]
  rw [h, if_congr hiff rfl rfl]

/-- The longest Weyl element $w_0 \in \mathrm{GL}_n(F)$, with `1`s on the anti-diagonal. -/
def w0GL : GL (Fin n) F := TauCeti.permutationGL (k := F) Fin.revPerm

/-- Unfolding lemma for `w0GL`. -/
theorem w0GL_def : w0GL n F = TauCeti.permutationGL (k := F) Fin.revPerm := rfl

/-- The `(i, j)` matrix entry of `w0GL n F` is `1` iff `j = Fin.rev i`. -/
@[simp] theorem coe_w0GL_apply (i j : Fin n) :
    (w0GL n F : Matrix (Fin n) (Fin n) F) i j = if j = Fin.rev i then 1 else 0 := by
  rw [w0GL_def, coe_permutationGL_apply]
  simp [show (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm from Equiv.ext fun _ ↦ rfl]

/-- `w0GL n F` is an involution. -/
@[simp] theorem w0GL_mul_self : w0GL n F * w0GL n F = 1 := by
  rw [w0GL_def, ← map_mul, show (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 by
    ext i; simp, map_one]

/-- The inverse of `w0GL n F` is itself. -/
@[simp] theorem w0GL_inv : (w0GL n F)⁻¹ = w0GL n F := inv_eq_of_mul_eq_one_right (w0GL_mul_self n F)

/-- Right multiplication by `w0GL n F` reverses columns. -/
theorem coe_mul_w0GL_apply (g : GL (Fin n) F) (i j : Fin n) :
    ((g * w0GL n F : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      (g : Matrix (Fin n) (Fin n) F) i (Fin.rev j) := by
  rw [w0GL_def, TauCeti.coe_mul_permutationGL_apply, Fin.revPerm_apply]

/-- Left multiplication by `w0GL n F` reverses rows. -/
theorem coe_w0GL_mul_apply (g : GL (Fin n) F) (i j : Fin n) :
    ((w0GL n F * g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      (g : Matrix (Fin n) (Fin n) F) (Fin.rev i) j := by
  have h := TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply (k := F) Fin.revPerm
    (g * w0GL n F) i j
  rw [← w0GL_def, w0GL_inv, show w0GL n F * (g * w0GL n F) * w0GL n F = w0GL n F * g by
    rw [mul_assoc, mul_assoc, w0GL_mul_self, mul_one], coe_mul_w0GL_apply] at h; simpa using h

/-- The cyclic shift Weyl element $w_1 \in \mathrm{GL}_n(F)$, having `1`s at
`(0, 1), (1, 2), ..., (n - 2, n - 1), (n - 1, 0)`. -/
def w1GL : GL (Fin n) F := TauCeti.permutationGL (k := F) (finRotate n).symm

/-- Unfolding lemma for `w1GL`. -/
theorem w1GL_def : w1GL n F = TauCeti.permutationGL (k := F) (finRotate n).symm := rfl

/-- The `(i, j)` matrix entry of `w1GL n F` is `1` iff `j = finRotate n i`. -/
@[simp] theorem coe_w1GL_apply (i j : Fin n) :
    (w1GL n F : Matrix (Fin n) (Fin n) F) i j = if j = finRotate n i then 1 else 0 := by
  rw [w1GL_def, coe_permutationGL_apply, Equiv.Perm.inv_def, Equiv.symm_symm]

/-- The `(i, j)` matrix entry of `(w1GL n F)⁻¹` is `1` iff `i = finRotate n j`. -/
theorem coe_w1GL_inv_apply (i j : Fin n) :
    (((w1GL n F)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      if i = finRotate n j then 1 else 0 := by
  rw [w1GL_def, ← map_inv, coe_permutationGL_apply, inv_inv,
    if_congr (by rw [Equiv.eq_symm_apply, eq_comm]) rfl rfl]

/-- Right multiplication by `w1GL n F` rotates columns by `(finRotate n).symm`. -/
theorem coe_mul_w1GL_apply (g : GL (Fin n) F) (i j : Fin n) :
    ((g * w1GL n F : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      (g : Matrix (Fin n) (Fin n) F) i ((finRotate n).symm j) := by
  rw [w1GL_def, TauCeti.coe_mul_permutationGL_apply]

/-- Right multiplication by `(w1GL n F)⁻¹` rotates columns by `finRotate n`. -/
theorem coe_mul_w1GL_inv_apply (g : GL (Fin n) F) (i j : Fin n) :
    ((g * (w1GL n F)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      (g : Matrix (Fin n) (Fin n) F) i (finRotate n j) := by
  rw [w1GL_def, ← map_inv, TauCeti.coe_mul_permutationGL_apply]; rfl

end Semiring

section ConjugationByW0

variable (n : ℕ) (F : Type*) [CommRing F]

/-- Conjugating `b` by `w0GL n F` carries `lowerTriangularGroup (Fin n) F` onto
`TauCeti.upperTriangularGroup (Fin n) F`. -/
theorem w0GL_conj_mem_upperTriangularGroup_iff {b : GL (Fin n) F} :
    (w0GL n F)⁻¹ * b * w0GL n F ∈ TauCeti.upperTriangularGroup (Fin n) F ↔
      b ∈ lowerTriangularGroup (Fin n) F := by
  rw [w0GL_def, TauCeti.UpperTriangularGroup.permutationGL_inv_mul_mul_permutationGL_mem_iff,
    LowerTriangularGroup.mem_iff]
  exact ⟨fun h _ _ hij ↦ by
      simpa [Fin.revPerm_apply] using h (Fin.rev_lt_rev.mpr (OrderDual.toDual_lt_toDual.mp hij)),
    fun h _ _ hij ↦ by
      simpa [Fin.revPerm_apply] using h (OrderDual.toDual_lt_toDual.mpr (Fin.rev_lt_rev.mpr hij))⟩

/-- Conjugating `u` by `w0GL n F` carries `lowerUnitriangularGroup (Fin n) F` onto
`TauCeti.upperUnitriangularGroup (Fin n) F`. -/
theorem w0GL_conj_mem_upperUnitriangularGroup_iff {u : GL (Fin n) F} :
    (w0GL n F)⁻¹ * u * w0GL n F ∈ TauCeti.upperUnitriangularGroup (Fin n) F ↔
      u ∈ lowerUnitriangularGroup (Fin n) F := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def,
    LowerUnitriangularGroup.mem_iff, Matrix.isLowerUnitriangular_def]
  have htri : (((w0GL n F)⁻¹ * u * w0GL n F : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F).IsUpperTriangular ↔
      (u : Matrix (Fin n) (Fin n) F).IsLowerTriangular := by
    simpa [TauCeti.UpperTriangularGroup.mem_iff, LowerTriangularGroup.mem_iff] using
      w0GL_conj_mem_upperTriangularGroup_iff n F (b := u)
  rw [htri]; refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have h1 := h (Fin.rev i)
    rw [w0GL_def, TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply] at h1
    simpa [Fin.revPerm_apply] using h1
  · rw [w0GL_def, TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply]
    simpa [Fin.revPerm_apply] using h (Fin.rev i)

end ConjugationByW0

section BlockAntiDiag

/-- Block anti-diagonal permutation on `Fin blocks.sum`: sends column coordinates in block `k`
(counted from the right) to row coordinates in block `k` (counted from the top). -/
def blockAntiDiagPerm : (blocks : List ℕ) → Equiv.Perm (Fin blocks.sum)
  | [] => 1
  | b :: rest =>
    ((finCongr (Nat.add_comm b rest.sum)).trans finSumFinEquiv.symm).trans
      (((Equiv.sumCongr (blockAntiDiagPerm rest) (Equiv.refl (Fin b))).trans
        (Equiv.sumComm (Fin rest.sum) (Fin b))).trans finSumFinEquiv)

@[simp] theorem blockAntiDiagPerm_nil : blockAntiDiagPerm [] = 1 := rfl

/-- Evaluation of `blockAntiDiagPerm (b :: rest)` on a column in the first `rest.sum` columns. -/
theorem blockAntiDiagPerm_cons_of_lt {b : ℕ} {rest : List ℕ}
    {x : Fin (b :: rest).sum} (hx : (x : ℕ) < rest.sum) :
    blockAntiDiagPerm (b :: rest) x = Fin.natAdd b (blockAntiDiagPerm rest ⟨x.1, hx⟩) := by
  change finSumFinEquiv (Equiv.sumComm (Fin rest.sum) (Fin b)
    (Equiv.sumCongr (blockAntiDiagPerm rest) (Equiv.refl (Fin b))
      (finSumFinEquiv.symm (finCongr (Nat.add_comm b rest.sum) x)))) = _
  rw [show finCongr (Nat.add_comm b rest.sum) x = Fin.castAdd b ⟨x.1, hx⟩ from Fin.ext rfl,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right]

/-- Evaluation of `blockAntiDiagPerm (b :: rest)` on a column in the last `b` columns. -/
theorem blockAntiDiagPerm_cons_of_le {b : ℕ} {rest : List ℕ}
    {x : Fin (b :: rest).sum} (hx : rest.sum ≤ (x : ℕ)) :
    blockAntiDiagPerm (b :: rest) x = Fin.castAdd rest.sum ⟨x.1 - rest.sum, by
      have hx' := x.isLt; simp only [List.sum_cons] at hx'; omega⟩ := by
  change finSumFinEquiv (Equiv.sumComm (Fin rest.sum) (Fin b)
    (Equiv.sumCongr (blockAntiDiagPerm rest) (Equiv.refl (Fin b))
      (finSumFinEquiv.symm (finCongr (Nat.add_comm b rest.sum) x)))) = _
  let t : Fin b := ⟨x.1 - rest.sum, by have hx' := x.isLt; simp only [List.sum_cons] at hx'; omega⟩
  rw [show finCongr (Nat.add_comm b rest.sum) x = Fin.natAdd rest.sum t from
      Fin.ext (by change x.1 = rest.sum + t.1; dsimp [t]; omega),
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.refl_apply, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left]

/-- Evaluation of `(blockAntiDiagPerm [n, 1])` as `(finRotate (n + 1)).symm`. -/
theorem blockAntiDiagPerm_pair_one (n : ℕ) :
    blockAntiDiagPerm [n, 1] = (finRotate (n + 1)).symm := by
  ext x; rcases eq_or_ne x.1 0 with hx0 | hx0
  · have hlt : (0 : ℕ) < ([1] : List ℕ).sum := by simp
    rw [show x = ⟨0, by simp⟩ from Fin.ext hx0, blockAntiDiagPerm_cons_of_lt hlt, Fin.val_natAdd]
    have h0 : (blockAntiDiagPerm [1] ⟨0, hlt⟩ : ℕ) = 0 := by
      have := (blockAntiDiagPerm [1] ⟨0, hlt⟩).isLt; change _ < 1 at this; omega
    have hrot : ((finRotate (n + 1)).symm ⟨0, by simp⟩ : ℕ) = n := by
      change ((finRotate (n + 1)).symm 0 : ℕ) = n
      rw [(Equiv.symm_apply_eq (finRotate (n + 1))).mpr finRotate_last.symm, Fin.val_last]
    rw [h0, add_zero]; exact hrot.symm
  · rw [blockAntiDiagPerm_cons_of_le (by simp; omega : ([1] : List ℕ).sum ≤ (x : ℕ)),
      Fin.val_castAdd]
    exact (coe_finRotate_symm_of_ne_zero (by
      intro h; exact hx0 (congrArg Fin.val h) : (⟨x.1, by
        have := x.isLt; simp at this; omega⟩ : Fin (n + 1)) ≠ 0)).symm

/-- Evaluation of `(blockAntiDiagPerm [1, n])` as `finRotate (n + 1)`. -/
theorem blockAntiDiagPerm_one_pair (n : ℕ) (x : Fin ([1, n] : List ℕ).sum) :
    (blockAntiDiagPerm [1, n] x : ℕ) =
      (finRotate (n + 1) ⟨x.1, by simpa [Nat.add_comm] using x.isLt⟩ : ℕ) := by
  rcases lt_or_ge (x : ℕ) ([n] : List ℕ).sum with hx | hx
  · rw [blockAntiDiagPerm_cons_of_lt hx]
    have hsub : blockAntiDiagPerm [n] ⟨x.1, hx⟩ = ⟨x.1, by simpa using hx⟩ := by
      rw [blockAntiDiagPerm_cons_of_le (by simp)]; ext; simp
    have hne : (⟨x.1, by simpa [Nat.add_comm] using x.isLt⟩ : Fin (n + 1)) ≠ Fin.last n := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_last, List.sum_cons, List.sum_nil, add_zero] at hx ⊢
      omega
    rw [hsub, coe_finRotate_of_ne_last hne]; simp [Fin.val_natAdd, Nat.add_comm]
  · rw [blockAntiDiagPerm_cons_of_le hx]
    have hlast : (⟨x.1, by simpa [Nat.add_comm] using x.isLt⟩ : Fin (n + 1)) = Fin.last n := by
      have hx' := x.isLt; simp only [List.sum_cons, List.sum_nil, add_zero] at hx hx'
      ext; simp only [Fin.val_last]; omega
    rw [hlast, finRotate_last, Fin.val_castAdd, Fin.val_zero]
    have hx' := x.isLt; simp only [List.sum_cons, List.sum_nil, add_zero] at hx hx' ⊢; omega

/-- `blockAntiDiagPerm` on `[1, ..., 1]` (`n` ones) coincides with `Fin.revPerm`. -/
theorem blockAntiDiagPerm_replicate_one :
    ∀ (n : ℕ) (x : Fin (List.replicate n 1).sum),
      (blockAntiDiagPerm (List.replicate n 1) x : ℕ) = n - 1 - x.1
  | 0, x => absurd (by simpa using x.isLt : x.1 < 0) (Nat.not_lt_zero _)
  | n + 1, x => by
    have hsum : (List.replicate n 1).sum = n := by simp
    have hx' := x.isLt
    simp only [List.replicate_succ, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one] at hx'
    rcases lt_or_ge (x : ℕ) (List.replicate n 1).sum with hx | hx
    · change (blockAntiDiagPerm (1 :: List.replicate n 1) x : ℕ) = _
      rw [blockAntiDiagPerm_cons_of_lt (b := 1) (rest := List.replicate n 1) hx]
      change 1 + (blockAntiDiagPerm (List.replicate n 1) ⟨x.1, hx⟩ : ℕ) = _
      rw [blockAntiDiagPerm_replicate_one n ⟨x.1, hx⟩]; dsimp only; rw [hsum] at hx; omega
    · change (blockAntiDiagPerm (1 :: List.replicate n 1) x : ℕ) = _
      rw [blockAntiDiagPerm_cons_of_le (b := 1) (rest := List.replicate n 1) hx, Fin.val_castAdd]
      rw [hsum] at hx; omega

/-- Row-wise unit scalars attached to `g_{n_1,...,n_s}(c_1,...,c_s)`. -/
def blockAntiDiagScalars (F : Type*) [Semiring F] :
    (blocks : List ℕ) → (Fin blocks.length → Fˣ) → (Fin blocks.sum → Fˣ)
  | [], _ => Fin.elim0
  | b :: rest, c =>
    Fin.append (fun _ : Fin b ↦ c 0) (blockAntiDiagScalars F rest (fun i ↦ c i.succ))

/-- The block anti-diagonal matrix $g_{n_1,\dots,n_s}(c_1,\dots,c_s) \in \mathrm{GL}_N(F)$, where
`blocks = [n₁, ..., nₛ]` with positive block sizes and `c i` is the scalar on the `i`-th
anti-diagonal identity block. -/
def blockAntiDiagGL {F : Type*} [Semiring F] (blocks : List ℕ) (_hb : ∀ b ∈ blocks, 0 < b)
    (c : Fin blocks.length → Fˣ) : GL (Fin blocks.sum) F :=
  TauCeti.diagGL (blockAntiDiagScalars F blocks c) *
    TauCeti.permutationGL (k := F) (blockAntiDiagPerm blocks)

/-- Unfolding lemma for `blockAntiDiagGL`. -/
theorem blockAntiDiagGL_def {F : Type*} [Semiring F] (blocks : List ℕ)
    (hb : ∀ b ∈ blocks, 0 < b) (c : Fin blocks.length → Fˣ) :
    blockAntiDiagGL blocks hb c = TauCeti.diagGL (blockAntiDiagScalars F blocks c) *
      TauCeti.permutationGL (k := F) (blockAntiDiagPerm blocks) := rfl

/-- Maximal parabolic representative $g_{n,1}(1, a) \in \mathrm{GL}_{n+1}(F)$. -/
def gMaxI {F : Type*} [Semiring F] (n : ℕ) (a : Fˣ) : GL (Fin (n + 1)) F :=
  TauCeti.diagGL (Fin.snoc (α := fun _ ↦ Fˣ) 1 a) * w1GL (n + 1) F

/-- Unfolding lemma for `gMaxI`. -/
theorem gMaxI_def {F : Type*} [Semiring F] (n : ℕ) (a : Fˣ) :
    gMaxI n a = TauCeti.diagGL (Fin.snoc (α := fun _ ↦ Fˣ) 1 a) * w1GL (n + 1) F := rfl

/-- Entry formula for `gMaxI n a`. -/
@[simp] theorem coe_gMaxI_apply {F : Type*} [Semiring F] (n : ℕ) (a : Fˣ) (i j : Fin (n + 1)) :
    (gMaxI n a : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j =
      if j = finRotate (n + 1) i then ((Fin.snoc (α := fun _ ↦ Fˣ) 1 a i : Fˣ) : F) else 0 := by
  rw [gMaxI_def, Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul, coe_w1GL_apply]
  simp [mul_ite]

/-- For `n > 0`, `gMaxI n a` coincides with `blockAntiDiagGL [n, 1] _ ![1, a]`. -/
theorem gMaxI_eq_blockAntiDiagGL {F : Type*} [Semiring F] {n : ℕ} (hn : 0 < n) (a : Fˣ) :
    gMaxI n a = blockAntiDiagGL [n, 1] (fun b hb ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> omega) ![1, a] := by
  rw [gMaxI_def, blockAntiDiagGL_def, w1GL_def, blockAntiDiagPerm_pair_one]
  congr 1; apply Units.ext; ext i j; rw [TauCeti.diagGL_coe, TauCeti.diagGL_coe]; congr 1; funext k
  induction k using Fin.lastCases with
  | last =>
    change _ = (blockAntiDiagScalars F [n, 1] ![1, a] (Fin.natAdd n ⟨0, by simp⟩) : F)
    simp [blockAntiDiagScalars, Fin.snoc_last]
  | cast k =>
    change _ = (blockAntiDiagScalars F [n, 1] ![1, a] (Fin.castAdd ([1] : List ℕ).sum k) : F)
    simp [blockAntiDiagScalars, Fin.snoc_castSucc]

/-- Dual maximal parabolic representative $g_{1,n}(a, 1) \in \mathrm{GL}_{n+1}(F)$. -/
def gMaxII {F : Type*} [Semiring F] (n : ℕ) (a : Fˣ) : GL (Fin (n + 1)) F :=
  TauCeti.diagGL (Fin.cons (α := fun _ ↦ Fˣ) a 1) * (w1GL (n + 1) F)⁻¹

/-- Unfolding lemma for `gMaxII`. -/
theorem gMaxII_def {F : Type*} [Semiring F] (n : ℕ) (a : Fˣ) :
    gMaxII n a = TauCeti.diagGL (Fin.cons (α := fun _ ↦ Fˣ) a 1) * (w1GL (n + 1) F)⁻¹ := rfl

/-- Entry formula for `gMaxII n a`. -/
@[simp] theorem coe_gMaxII_apply {F : Type*} [Semiring F] (n : ℕ) (a : Fˣ) (i j : Fin (n + 1)) :
    (gMaxII n a : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j =
      if i = finRotate (n + 1) j then ((Fin.cons (α := fun _ ↦ Fˣ) a 1 i : Fˣ) : F) else 0 := by
  rw [gMaxII_def, Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul, coe_w1GL_inv_apply]
  simp [mul_ite]

/-- For `n > 0`, `gMaxII n a` is the reindexed `blockAntiDiagGL [1, n] _ ![a, 1]`. -/
theorem gMaxII_eq_blockAntiDiagGL {F : Type*} [Semiring F] {n : ℕ} (hn : 0 < n) (a : Fˣ) :
    gMaxII n a = (finCongr (show ([1, n] : List ℕ).sum = n + 1 by simp [Nat.add_comm])).reindexGL F
        (blockAntiDiagGL [1, n] (fun b hb ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> omega) ![a, 1]) := by
  let hsum : ([1, n] : List ℕ).sum = n + 1 := by simp [Nat.add_comm]
  apply Units.ext; ext i j
  rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, blockAntiDiagGL_def, Units.val_mul,
    TauCeti.diagGL_coe, Matrix.diagonal_mul, coe_permutationGL_apply, coe_gMaxII_apply]
  have hperm : ((finCongr hsum).symm j = (blockAntiDiagPerm [1, n])⁻¹ ((finCongr hsum).symm i)) ↔
      i = finRotate (n + 1) j := by
    rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, Fin.ext_iff, Fin.ext_iff,
      show (finCongr hsum).symm j = ⟨j.1, by simpa [Nat.add_comm] using j.isLt⟩ from Fin.ext rfl,
      show ((finCongr hsum).symm i : ℕ) = i.1 from rfl, blockAntiDiagPerm_one_pair]; exact eq_comm
  rw [if_congr hperm rfl rfl]; split_ifs with h
  · simp only [mul_one]; induction i using Fin.cases with
    | zero => rw [show (finCongr hsum).symm 0 = Fin.castAdd ([n] : List ℕ).sum ⟨0, by simp⟩ from
        Fin.ext rfl, Fin.cons_zero]; simp [blockAntiDiagScalars]
    | succ i =>
      rw [show (finCongr hsum).symm i.succ = Fin.natAdd 1 ⟨i.1, by simp⟩ from
        Fin.ext (by change i.1 + 1 = 1 + i.1; omega), Fin.cons_succ, Pi.one_apply, Units.val_one]
      change 1 = (blockAntiDiagScalars F [1, n] ![a, 1] (Fin.natAdd 1 ⟨i.1, by simp⟩) : F)
      simp [blockAntiDiagScalars]
  · simp

/-- The inverse of `gMaxI n a` is `gMaxII n a⁻¹`. -/
@[simp] theorem gMaxI_inv {F : Type*} [CommRing F] (n : ℕ) (a : Fˣ) :
    (gMaxI n a)⁻¹ = gMaxII n a⁻¹ := by
  rw [gMaxI_def, _root_.mul_inv_rev, ← map_inv (TauCeti.diagGL (ι := Fin (n + 1)) (k := F)),
    gMaxII_def, w1GL_def, ← map_inv, Equiv.Perm.inv_def, Equiv.symm_symm]
  have hmove := TauCeti.permutationGL_mul_diagGL_mul_inv (k := F) (finRotate (n + 1))
    (Fin.snoc (α := fun _ ↦ Fˣ) 1 a)⁻¹
  have heq : (fun i : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ Fˣ) 1 a)⁻¹
      ((finRotate (n + 1))⁻¹ i)) = Fin.cons (α := fun _ ↦ Fˣ) a⁻¹ 1 := by
    funext i; induction i using Fin.cases with
    | zero => simp [show (finRotate (n + 1))⁻¹ 0 = Fin.last n from by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, finRotate_last]]
    | succ k => simp [show (finRotate (n + 1))⁻¹ k.succ = k.castSucc from by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact Fin.ext (by simp)]
  rw [heq] at hmove
  have hmove' : TauCeti.permutationGL (k := F) (finRotate (n + 1)) *
      TauCeti.diagGL (Fin.snoc (α := fun _ ↦ Fˣ) 1 a)⁻¹ =
      TauCeti.diagGL (Fin.cons (α := fun _ ↦ Fˣ) a⁻¹ 1) *
        TauCeti.permutationGL (k := F) (finRotate (n + 1)) := by
    rw [← hmove, mul_assoc, inv_mul_cancel, mul_one]
  simpa [Equiv.Perm.inv_def] using hmove'

/-- Minimal parabolic anti-diagonal representative $g_{1,\dots,1}(a_1,\dots,a_n) =
\mathrm{diag}(a_1,\dots,a_n) w_0 \in \mathrm{GL}_n(F)$. -/
def gAntiDiag {n : ℕ} {F : Type*} [Semiring F] (a : Fin n → Fˣ) : GL (Fin n) F :=
  TauCeti.diagGL a * w0GL n F

/-- Unfolding lemma for `gAntiDiag`. -/
theorem gAntiDiag_def {n : ℕ} {F : Type*} [Semiring F] (a : Fin n → Fˣ) :
    gAntiDiag a = TauCeti.diagGL a * w0GL n F := rfl

/-- Entry formula for `gAntiDiag a`. -/
@[simp] theorem coe_gAntiDiag_apply {n : ℕ} {F : Type*} [Semiring F]
    (a : Fin n → Fˣ) (i j : Fin n) :
    (gAntiDiag a : Matrix (Fin n) (Fin n) F) i j = if j = Fin.rev i then (a i : F) else 0 := by
  rw [gAntiDiag_def, Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul, coe_w0GL_apply]
  simp [mul_ite]

private theorem blockAntiDiagScalars_replicate_one {F : Type*} [Semiring F] :
    ∀ (n : ℕ) (c : Fin (List.replicate n 1).length → Fˣ) (i : Fin (List.replicate n 1).sum),
      blockAntiDiagScalars F (List.replicate n 1) c i =
        c ⟨i.1, by have hi := i.isLt; simp at hi; simpa using hi⟩
  | 0, _, i => absurd (by simpa using i.isLt : i.1 < 0) (Nat.not_lt_zero _)
  | n + 1, c, i => by
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · change blockAntiDiagScalars F (1 :: List.replicate n 1) c i = _
      rw [show i = Fin.castAdd (List.replicate n 1).sum ⟨0, by simp⟩ from Fin.ext hi0,
        blockAntiDiagScalars]
      erw [Fin.append_left (fun _ : Fin 1 ↦ c ⟨0, by simp⟩)
        (blockAntiDiagScalars F (List.replicate n 1) fun k ↦ c k.succ) ⟨0, by simp⟩]; congr 1
    · have hi_lt := i.isLt
      simp only [List.replicate_succ, List.sum_cons, List.sum_replicate, smul_eq_mul,
        mul_one] at hi_lt
      let j : Fin (List.replicate n 1).sum := ⟨i.1 - 1, by simp; omega⟩
      change blockAntiDiagScalars F (1 :: List.replicate n 1) c i = _
      rw [show i = Fin.natAdd 1 j from Fin.ext (by simp [j]; omega), blockAntiDiagScalars]
      erw [Fin.append_right (fun _ : Fin 1 ↦ c ⟨0, by simp⟩)
        (blockAntiDiagScalars F (List.replicate n 1) fun k ↦ c k.succ) j]
      rw [blockAntiDiagScalars_replicate_one n (fun k ↦ c k.succ) j]; congr 1; ext; simp [j]; omega

/-- `gAntiDiag a` is the reindexed `blockAntiDiagGL (List.replicate n 1) _ a`. -/
theorem gAntiDiag_eq_blockAntiDiagGL {n : ℕ} {F : Type*} [Semiring F] (a : Fin n → Fˣ) :
    gAntiDiag a = (finCongr (show (List.replicate n 1).sum = n by simp)).reindexGL F
        (blockAntiDiagGL (List.replicate n 1)
          (fun b hb ↦ by obtain ⟨-, rfl⟩ := List.mem_replicate.mp hb; exact one_pos)
          (a ∘ finCongr (by simp))) := by
  let hsum : (List.replicate n 1).sum = n := by simp
  apply Units.ext; ext i j
  rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, blockAntiDiagGL_def, Units.val_mul,
    TauCeti.diagGL_coe, Matrix.diagonal_mul, coe_permutationGL_apply, coe_gAntiDiag_apply]
  have hperm : ((finCongr hsum).symm j =
      (blockAntiDiagPerm (List.replicate n 1))⁻¹ ((finCongr hsum).symm i)) ↔ j = Fin.rev i := by
    rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, Fin.ext_iff, Fin.ext_iff,
      show (finCongr hsum).symm j = ⟨j.1, by simp⟩ from Fin.ext rfl,
      show ((finCongr hsum).symm i : ℕ) = i.1 from rfl, blockAntiDiagPerm_replicate_one,
      Fin.val_rev]
    dsimp only; have hi := i.isLt; have hj := j.isLt; omega
  rw [if_congr hperm rfl rfl]; split_ifs with h
  · simp only [mul_one]; rw [blockAntiDiagScalars_replicate_one]; rfl
  · simp

end BlockAntiDiag

end WeylElements

/-! ### 3. Bruhat Decompositions and Exact Normal Form -/

section BruhatDecompositions

variable {n : ℕ} {F : Type*}

private lemma inv_diagGL_mul_mem_upperUnitriangularGroup [CommRing F]
    {b : GL (Fin n) F} (hb : b ∈ TauCeti.upperTriangularGroup (Fin n) F) :
    (TauCeti.diagGL (TauCeti.UpperTriangularGroup.diag ⟨b, hb⟩))⁻¹ * b ∈
      TauCeti.upperUnitriangularGroup (Fin n) F := by
  let d := TauCeti.UpperTriangularGroup.diag ⟨b, hb⟩
  have hmem := (TauCeti.UpperTriangularGroup.diag_eq_one_iff
    (g := (TauCeti.UpperTriangularGroup.diagonalHom d)⁻¹ * ⟨b, hb⟩)).mp (by simp [d])
  rwa [show (((TauCeti.UpperTriangularGroup.diagonalHom d)⁻¹ * ⟨b, hb⟩ :
      TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F) = (TauCeti.diagGL d)⁻¹ * b by
    simp [TauCeti.UpperTriangularGroup.coe_diagonalHom]] at hmem

private lemma permutationGL_mul_diagGL [CommRing F] (w : Equiv.Perm (Fin n)) (d : Fin n → Fˣ) :
    TauCeti.permutationGL (k := F) w * TauCeti.diagGL d =
      TauCeti.diagGL (fun i ↦ d (w⁻¹ i)) * TauCeti.permutationGL (k := F) w := by
  rw [TauCeti.diagGL_mul_permutationGL]; congr 2; ext i; simp

/-- **Bruhat decomposition**: $G_n = U_n T_n W_n U_n$. Every element of `GL (Fin n) F` over a
field `F` factors as `u₁ * diagGL d * permutationGL w * u₂` with
`u₁, u₂ ∈ upperUnitriangularGroup (Fin n) F`. -/
theorem exists_mem_upperUnitriangular_diagonal_perm_upperUnitriangular
    [Field F] (g : GL (Fin n) F) :
    ∃ u₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) F, ∃ d : Fin n → Fˣ, ∃ w : Equiv.Perm (Fin n),
      ∃ u₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) F,
        g = u₁ * TauCeti.diagGL d * TauCeti.permutationGL (k := F) w * u₂ := by
  obtain ⟨w, hw⟩ := TauCeti.exists_mem_doubleCoset_permutationGL g
  obtain ⟨j, hj, b, hb, rfl⟩ := (TauCeti.mem_doubleCoset_permutationGL_iff w).mp hw
  let d := TauCeti.UpperTriangularGroup.diag ⟨b, hb⟩; let u₂ := (TauCeti.diagGL d)⁻¹ * b
  refine ⟨j, TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup w hj,
    fun i ↦ d (w⁻¹ i), w, u₂, inv_diagGL_mul_mem_upperUnitriangularGroup hb, ?_⟩
  rw [show b = TauCeti.diagGL d * u₂ by simp [u₂], ← mul_assoc, mul_assoc j _ (TauCeti.diagGL d),
    permutationGL_mul_diagGL]; group

/-- **Opposite Bruhat decomposition, existence**: every element of `GL (Fin n) F` over a field `F`
lies in `B_n⁻ * permutationGL w * U_n` for some `w : Equiv.Perm (Fin n)`. -/
theorem exists_lowerTriangular_mul_perm_mul_upperUnitriangular [Field F] (g : GL (Fin n) F) :
    ∃ (w : Equiv.Perm (Fin n)) (b : lowerTriangularGroup (Fin n) F)
      (u : TauCeti.upperUnitriangularGroup (Fin n) F),
      g = (b : GL (Fin n) F) * TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F) := by
  obtain ⟨τ, hτ⟩ := TauCeti.exists_mem_doubleCoset_permutationGL (w0GL n F * g)
  obtain ⟨j, hj, b₂, hb₂, hmul⟩ := (TauCeti.mem_doubleCoset_permutationGL_iff τ).mp hτ
  let d := TauCeti.UpperTriangularGroup.diag ⟨b₂, hb₂⟩
  let u₂ : TauCeti.upperUnitriangularGroup (Fin n) F :=
    ⟨(TauCeti.diagGL d)⁻¹ * b₂, inv_diagGL_mul_mem_upperUnitriangularGroup hb₂⟩
  let w : Equiv.Perm (Fin n) := Fin.revPerm * τ
  let j' : GL (Fin n) F := (w0GL n F)⁻¹ * j * w0GL n F
  have hj' : j' ∈ lowerUnitriangularGroup (Fin n) F := by
    rw [← w0GL_conj_mem_upperUnitriangularGroup_iff n F, show (w0GL n F)⁻¹ * j' * w0GL n F = j by
      simp only [j', w0GL_inv]; rw [← mul_assoc, ← mul_assoc, w0GL_mul_self, one_mul,
        mul_assoc, w0GL_mul_self, mul_one]]
    exact TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup τ hj
  let d' : Fin n → Fˣ := fun i ↦ d (w⁻¹ i)
  let b : lowerTriangularGroup (Fin n) F := ⟨j' * TauCeti.diagGL d',
    (lowerTriangularGroup (Fin n) F).mul_mem (lowerUnitriangularGroup_le_lowerTriangularGroup hj')
      (diagonalTorus_le_lowerTriangularGroup n F
        (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d', rfl⟩))⟩
  have hw : (w0GL n F)⁻¹ * TauCeti.permutationGL (k := F) τ =
      TauCeti.permutationGL (k := F) w := by rw [w0GL_inv, w0GL_def, ← map_mul]
  have hconj : (w0GL n F)⁻¹ * (j * TauCeti.permutationGL (k := F) τ) =
      j' * ((w0GL n F)⁻¹ * TauCeti.permutationGL (k := F) τ) := by
    simp only [j', w0GL_inv, mul_assoc]; rw [← mul_assoc (w0GL n F) (w0GL n F), w0GL_mul_self,
      one_mul]
  refine ⟨w, b, u₂, ?_⟩
  rw [show g = (w0GL n F)⁻¹ * (j * TauCeti.permutationGL (k := F) τ) * b₂ by
      rw [mul_assoc _ _ b₂, ← hmul]; group,
    hconj, mul_assoc j', hw, show b₂ = TauCeti.diagGL d * (u₂ : GL (Fin n) F) by simp [u₂],
    ← mul_assoc (TauCeti.permutationGL (k := F) w), permutationGL_mul_diagGL]
  simp [b, d', mul_assoc]

private theorem coe_perm_inv_mul_mul_perm_apply [CommRing F]
    (w₂ w₁ : Equiv.Perm (Fin n)) (b : GL (Fin n) F) (i j : Fin n) :
    (((TauCeti.permutationGL (k := F) w₂)⁻¹ * b * TauCeti.permutationGL (k := F) w₁ :
        GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      (b : Matrix (Fin n) (Fin n) F) (w₂ i) (w₁ j) := by
  rw [show (TauCeti.permutationGL (k := F) w₂)⁻¹ * b * TauCeti.permutationGL (k := F) w₁ =
      ((TauCeti.permutationGL (k := F) w₂)⁻¹ * b * TauCeti.permutationGL (k := F) w₂) *
        TauCeti.permutationGL (k := F) (w₂⁻¹ * w₁) by rw [map_mul, map_inv]; group,
    TauCeti.coe_mul_permutationGL_apply,
    TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply]; simp

private theorem perm_le_of_lowerTriangular_mul_perm_eq_perm_mul_upperUnitriangular
    [CommRing F] [Nontrivial F] {w₁ w₂ : Equiv.Perm (Fin n)}
    {b : lowerTriangularGroup (Fin n) F} {u : TauCeti.upperUnitriangularGroup (Fin n) F}
    (h : (b : GL (Fin n) F) * TauCeti.permutationGL (k := F) w₁ =
      TauCeti.permutationGL (k := F) w₂ * (u : GL (Fin n) F)) (i : Fin n) : w₁ i ≤ w₂ i := by
  have hrew : (TauCeti.permutationGL (k := F) w₂)⁻¹ * (b : GL (Fin n) F) *
      TauCeti.permutationGL (k := F) w₁ = (u : GL (Fin n) F) := by rw [mul_assoc, h]; group
  have hentry : ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i = 1 :=
    TauCeti.UpperUnitriangularGroup.apply_diag u i
  rw [← hrew, coe_perm_inv_mul_mul_perm_apply] at hentry
  by_contra hlt; exact one_ne_zero (hentry.symm.trans
    (LowerTriangularGroup.isLowerTriangular b (OrderDual.toDual_lt_toDual.mpr (not_le.mp hlt))))

/-- **Opposite Bruhat decomposition, uniqueness of the Weyl element**: if
`b₁ * permutationGL w₁ * u₁ = b₂ * permutationGL w₂ * u₂` with `b₁, b₂ ∈ B_n⁻` and `u₁, u₂ ∈ U_n`,
then `w₁ = w₂`. Holds over any nontrivial commutative ring (including `𝔽₂`). -/
theorem eq_of_lowerTriangular_mul_perm_mul_upperUnitriangular_eq
    [CommRing F] [Nontrivial F] {w₁ w₂ : Equiv.Perm (Fin n)}
    {b₁ b₂ : lowerTriangularGroup (Fin n) F}
    {u₁ u₂ : TauCeti.upperUnitriangularGroup (Fin n) F}
    (h : (b₁ : GL (Fin n) F) * TauCeti.permutationGL (k := F) w₁ * (u₁ : GL (Fin n) F) =
      (b₂ : GL (Fin n) F) * TauCeti.permutationGL (k := F) w₂ * (u₂ : GL (Fin n) F)) : w₁ = w₂ := by
  have h1 : ((b₂⁻¹ * b₁ : lowerTriangularGroup (Fin n) F) : GL (Fin n) F) *
      TauCeti.permutationGL (k := F) w₁ = TauCeti.permutationGL (k := F) w₂ *
      ((u₂ * u₁⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [show (b₂ : GL (Fin n) F)⁻¹ * (b₁ : GL (Fin n) F) * TauCeti.permutationGL (k := F) w₁ =
      (b₂ : GL (Fin n) F)⁻¹ * ((b₁ : GL (Fin n) F) * TauCeti.permutationGL (k := F) w₁ *
        (u₁ : GL (Fin n) F)) * (u₁ : GL (Fin n) F)⁻¹ by group, h]; group
  have h2 : ((b₁⁻¹ * b₂ : lowerTriangularGroup (Fin n) F) : GL (Fin n) F) *
      TauCeti.permutationGL (k := F) w₂ = TauCeti.permutationGL (k := F) w₁ *
      ((u₁ * u₂⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [show (b₁ : GL (Fin n) F)⁻¹ * (b₂ : GL (Fin n) F) * TauCeti.permutationGL (k := F) w₂ =
      (b₁ : GL (Fin n) F)⁻¹ * ((b₂ : GL (Fin n) F) * TauCeti.permutationGL (k := F) w₂ *
        (u₂ : GL (Fin n) F)) * (u₂ : GL (Fin n) F)⁻¹ by group, ← h]; group
  ext i; exact le_antisymm (perm_le_of_lowerTriangular_mul_perm_eq_perm_mul_upperUnitriangular h1 i)
    (perm_le_of_lowerTriangular_mul_perm_eq_perm_mul_upperUnitriangular h2 i)

/-- **Opposite Bruhat decomposition**: every element of `GL (Fin n) F` over a field `F` belongs
to the double coset `B_n⁻ w U_n` for a unique permutation `w : Equiv.Perm (Fin n)`. -/
theorem existsUnique_mem_doubleCoset_lowerTriangular_upperUnitriangular
    [Field F] (g : GL (Fin n) F) :
    ∃! w : Equiv.Perm (Fin n), g ∈ DoubleCoset.doubleCoset (TauCeti.permutationGL (k := F) w)
      (lowerTriangularGroup (Fin n) F : Set (GL (Fin n) F))
      (TauCeti.upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F)) := by
  obtain ⟨w, b, u, rfl⟩ := exists_lowerTriangular_mul_perm_mul_upperUnitriangular g
  refine ⟨w, DoubleCoset.mem_doubleCoset.mpr ⟨b, b.2, u, u.2, rfl⟩, fun w' hw' ↦ ?_⟩
  obtain ⟨b', hb', u', hu', heq⟩ := DoubleCoset.mem_doubleCoset.mp hw'
  exact (eq_of_lowerTriangular_mul_perm_mul_upperUnitriangular_eq
    (b₁ := b) (b₂ := ⟨b', hb'⟩) (u₁ := u) (u₂ := ⟨u', hu'⟩) heq).symm

variable (n F) in
/-- The **exact Bruhat slice** $U_n^-w = U_n \cap w^{-1} B_n w$ (for $w \in \mathfrak{S}_n$),
consisting of upper-unitriangular matrices `u ∈ U_n` whose `(i, j)` entry vanishes whenever `i < j`
and `w j < w i`. In `G_n = ⨆ w, B_n⁻ w U_n`, each element has a unique factorization `b w u` with
`b ∈ B_n⁻` and `u ∈ lowerBruhatSlice n F w`. -/
def lowerBruhatSlice [CommRing F] (w : Equiv.Perm (Fin n)) : Subgroup (GL (Fin n) F) :=
  TauCeti.unitriangularStabilizerGroup F w⁻¹

/-- Membership in `lowerBruhatSlice n F w`. -/
@[simp] theorem mem_lowerBruhatSlice_iff [CommRing F] (w : Equiv.Perm (Fin n)) {u : GL (Fin n) F} :
    u ∈ lowerBruhatSlice n F w ↔ (u : Matrix (Fin n) (Fin n) F).IsUpperUnitriangular ∧
      ∀ ⦃i j : Fin n⦄, i < j → w j < w i → (u : Matrix (Fin n) (Fin n) F) i j = 0 := by
  rw [lowerBruhatSlice, TauCeti.mem_unitriangularStabilizerGroup_iff]; rfl

/-- `lowerBruhatSlice n F w` is a subgroup of `upperUnitriangularGroup (Fin n) F`. -/
theorem lowerBruhatSlice_le_upperUnitriangularGroup [CommRing F] (w : Equiv.Perm (Fin n)) :
    lowerBruhatSlice n F w ≤ TauCeti.upperUnitriangularGroup (Fin n) F :=
  TauCeti.unitriangularStabilizerGroup_le_upperUnitriangularGroup w⁻¹

/-- `lowerBruhatSlice n F w` equals `TauCeti.unitriangularInversionGroup F (w⁻¹ * Fin.revPerm)`. -/
theorem lowerBruhatSlice_eq_unitriangularInversionGroup [CommRing F] (w : Equiv.Perm (Fin n)) :
    lowerBruhatSlice n F w = TauCeti.unitriangularInversionGroup F (w⁻¹ * Fin.revPerm) := by
  ext u; rw [mem_lowerBruhatSlice_iff, TauCeti.mem_unitriangularInversionGroup_iff]
  have hsymm : (w⁻¹ * Fin.revPerm).symm = Fin.revPerm * w := by
    rw [← Equiv.Perm.inv_def, _root_.mul_inv_rev, inv_inv,
      show (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm from Equiv.ext fun _ ↦ rfl]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij hinv ↦ ?_, fun h i j hij hw ↦ ?_⟩
  · rw [hsymm] at hinv; exact h hij (Fin.rev_lt_rev.mp hinv)
  · refine h i j hij ?_; rw [hsymm]; exact Fin.rev_lt_rev.mpr hw

/-- At `w = 1`, `lowerBruhatSlice n F 1` is all of `U_n`. -/
@[simp] theorem lowerBruhatSlice_one [CommRing F] :
    lowerBruhatSlice n F 1 = TauCeti.upperUnitriangularGroup (Fin n) F := by
  ext u; rw [mem_lowerBruhatSlice_iff, TauCeti.UpperUnitriangularGroup.mem_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ hij hlt ↦ absurd (hij.trans hlt) (lt_irrefl _)⟩⟩

/-- At `w = Fin.revPerm`, `lowerBruhatSlice n F Fin.revPerm` is trivial. -/
@[simp] theorem lowerBruhatSlice_revPerm [CommRing F] :
    lowerBruhatSlice n F Fin.revPerm = ⊥ := by
  rw [eq_bot_iff]; intro u hu; rw [mem_lowerBruhatSlice_iff] at hu
  rw [Subgroup.mem_bot]; apply Units.ext; ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hu.2 hij (Fin.rev_lt_rev.mpr hij), hij.ne]
  · simp [hu.1.apply_diag i]
  · simp [hu.1.isUpperTriangular hji, hji.ne']

/-- Conjugating an element of `unitriangularInversionGroup F w⁻¹` by `permutationGL w` lands in
`lowerTriangularGroup (Fin n) F`. -/
theorem permutationGL_mul_inv_mem_lowerTriangularGroup_of_mem_unitriangularInversionGroup
    [CommRing F] (w : Equiv.Perm (Fin n)) {j : GL (Fin n) F}
    (hj : j ∈ TauCeti.unitriangularInversionGroup F w⁻¹) :
    TauCeti.permutationGL (k := F) w * j * (TauCeti.permutationGL (k := F) w)⁻¹ ∈
      lowerTriangularGroup (Fin n) F := by
  rw [TauCeti.mem_unitriangularInversionGroup_iff] at hj; rw [LowerTriangularGroup.mem_iff]
  intro a b hab
  have hconj := TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply (k := F) w⁻¹ j a b
  simp only [map_inv, inv_inv] at hconj; rw [hconj]
  have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
  rcases lt_trichotomy (w⁻¹ a) (w⁻¹ b) with hlt | heq | hgt
  · exact hj.2 _ _ hlt (by simpa [Equiv.Perm.inv_def] using hab')
  · exact absurd (w⁻¹.injective heq) hab'.ne
  · exact hj.1.isUpperTriangular hgt

private theorem mem_unitriangularInversionGroup_of_perm_conj_mem_lowerTriangular
    [CommRing F] (w : Equiv.Perm (Fin n)) {v : GL (Fin n) F}
    (hvU : v ∈ TauCeti.upperUnitriangularGroup (Fin n) F)
    (hconj : TauCeti.permutationGL (k := F) w * v * (TauCeti.permutationGL (k := F) w)⁻¹ ∈
      lowerTriangularGroup (Fin n) F) : v ∈ TauCeti.unitriangularInversionGroup F w⁻¹ := by
  rw [TauCeti.mem_unitriangularInversionGroup_iff]
  refine ⟨TauCeti.UpperUnitriangularGroup.mem_iff.mp hvU, fun a b _ hwa ↦ ?_⟩
  have hzero := LowerTriangularGroup.isLowerTriangular ⟨_, hconj⟩
    (OrderDual.toDual_lt_toDual.mpr (by simpa [Equiv.Perm.inv_def] using hwa))
  have hentry : ((TauCeti.permutationGL (k := F) w * v *
      (TauCeti.permutationGL (k := F) w)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)
      (w a) (w b) = (v : Matrix (Fin n) (Fin n) F) a b := by
    have h := TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply (k := F) w⁻¹ v (w a) (w b)
    simpa [map_inv] using h
  exact hentry.symm.trans hzero

/-- **Exact Bruhat normal form, existence**: every `g : GL (Fin n) F` over a field `F` factors
as `b * permutationGL w * u` with `b ∈ B_n⁻` and `u ∈ lowerBruhatSlice n F w`. -/
theorem exists_mem_lowerTriangular_mul_perm_mul_lowerBruhatSlice [Field F] (g : GL (Fin n) F) :
    ∃ (w : Equiv.Perm (Fin n)) (b : lowerTriangularGroup (Fin n) F) (u : lowerBruhatSlice n F w),
      g = (b : GL (Fin n) F) * TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F) := by
  obtain ⟨w, b₀, u₀, rfl⟩ := exists_lowerTriangular_mul_perm_mul_upperUnitriangular g
  have hu₀ : (u₀ : GL (Fin n) F) ∈ (TauCeti.upperUnitriangularGroup (Fin n) F : Set _) := u₀.2
  rw [← TauCeti.coe_unitriangularInversionGroup_mul_coe_unitriangularStabilizerGroup w⁻¹] at hu₀
  obtain ⟨j, hj, u, hu, hju⟩ := hu₀
  refine ⟨w, ⟨(b₀ : GL (Fin n) F) * (TauCeti.permutationGL (k := F) w * j *
      (TauCeti.permutationGL (k := F) w)⁻¹), (lowerTriangularGroup (Fin n) F).mul_mem b₀.2
        (permutationGL_mul_inv_mem_lowerTriangularGroup_of_mem_unitriangularInversionGroup w hj)⟩,
    ⟨u, hu⟩, ?_⟩
  change (b₀ : GL (Fin n) F) * TauCeti.permutationGL (k := F) w * (u₀ : GL (Fin n) F) = _
  rw [← hju]; group

/-- **Exact Bruhat normal form, uniqueness**: over any nontrivial commutative ring, if
`b₁ * permutationGL w₁ * u₁ = b₂ * permutationGL w₂ * u₂` with `bᵢ ∈ B_n⁻` and
`uᵢ ∈ lowerBruhatSlice n F wᵢ`, then `w₁ = w₂`, `b₁ = b₂`, and `u₁ = u₂`. -/
theorem eq_and_eq_of_lowerTriangular_mul_perm_mul_lowerBruhatSlice_eq
    [CommRing F] [Nontrivial F] {w₁ w₂ : Equiv.Perm (Fin n)}
    {b₁ : lowerTriangularGroup (Fin n) F} {u₁ : lowerBruhatSlice n F w₁}
    {b₂ : lowerTriangularGroup (Fin n) F} {u₂ : lowerBruhatSlice n F w₂}
    (h : (b₁ : GL (Fin n) F) * TauCeti.permutationGL (k := F) w₁ * (u₁ : GL (Fin n) F) =
      (b₂ : GL (Fin n) F) * TauCeti.permutationGL (k := F) w₂ * (u₂ : GL (Fin n) F)) :
    w₁ = w₂ ∧ (b₁ : GL (Fin n) F) = b₂ ∧ (u₁ : GL (Fin n) F) = u₂ := by
  let u₁' : TauCeti.upperUnitriangularGroup (Fin n) F :=
    ⟨u₁, lowerBruhatSlice_le_upperUnitriangularGroup w₁ u₁.2⟩
  let u₂' : TauCeti.upperUnitriangularGroup (Fin n) F :=
    ⟨u₂, lowerBruhatSlice_le_upperUnitriangularGroup w₂ u₂.2⟩
  have hw : w₁ = w₂ :=
    eq_of_lowerTriangular_mul_perm_mul_upperUnitriangular_eq (u₁ := u₁') (u₂ := u₂') h
  subst hw
  have hv_inv : ((u₂ * u₁⁻¹ : lowerBruhatSlice n F w₁) : GL (Fin n) F) ∈
      TauCeti.unitriangularInversionGroup F w₁⁻¹ := by
    apply mem_unitriangularInversionGroup_of_perm_conj_mem_lowerTriangular w₁
      (lowerBruhatSlice_le_upperUnitriangularGroup w₁ (u₂ * u₁⁻¹).2)
    rw [show TauCeti.permutationGL (k := F) w₁ *
        ((u₂ * u₁⁻¹ : lowerBruhatSlice n F w₁) : GL (Fin n) F) *
        (TauCeti.permutationGL (k := F) w₁)⁻¹ = (b₂ : GL (Fin n) F)⁻¹ * (b₁ : GL (Fin n) F) by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [show TauCeti.permutationGL (k := F) w₁ * ((u₂ : GL (Fin n) F) * (u₁ : GL (Fin n) F)⁻¹) *
        (TauCeti.permutationGL (k := F) w₁)⁻¹ = (b₂ : GL (Fin n) F)⁻¹ * ((b₂ : GL (Fin n) F) *
          TauCeti.permutationGL (k := F) w₁ * (u₂ : GL (Fin n) F)) * (u₁ : GL (Fin n) F)⁻¹ *
          (TauCeti.permutationGL (k := F) w₁)⁻¹ by group, ← h]; group]
    exact (lowerTriangularGroup (Fin n) F).mul_mem
      ((lowerTriangularGroup (Fin n) F).inv_mem b₂.2) b₁.2
  have hv_bot : ((u₂ * u₁⁻¹ : lowerBruhatSlice n F w₁) : GL (Fin n) F) = 1 := by
    have hmem : ((u₂ * u₁⁻¹ : lowerBruhatSlice n F w₁) : GL (Fin n) F) ∈
        TauCeti.unitriangularInversionGroup F w₁⁻¹ ⊓
          TauCeti.unitriangularStabilizerGroup F w₁⁻¹ := ⟨hv_inv, (u₂ * u₁⁻¹).2⟩
    rwa [TauCeti.unitriangularInversionGroup_inf_unitriangularStabilizerGroup] at hmem
  have hu_eq : (u₁ : GL (Fin n) F) = u₂ := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hv_bot
    exact (eq_of_mul_inv_eq_one hv_bot).symm
  exact ⟨rfl, mul_right_cancel (mul_right_cancel (hu_eq ▸ h)), hu_eq⟩

variable (n F) in
/-- **Exact Bruhat normal form equivalence**: over a field `F`, `GL (Fin n) F` is in bijection
with `Σ w : Equiv.Perm (Fin n), lowerTriangularGroup (Fin n) F × lowerBruhatSlice n F w`. -/
noncomputable def lowerBruhatNormalFormEquiv [Field F] :
    (Σ w : Equiv.Perm (Fin n), lowerTriangularGroup (Fin n) F × lowerBruhatSlice n F w) ≃
      GL (Fin n) F :=
  Equiv.ofBijective
    (fun p ↦ (p.2.1 : GL (Fin n) F) * TauCeti.permutationGL (k := F) p.1 * (p.2.2 : GL (Fin n) F))
    ⟨fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
      obtain ⟨rfl, hb, hu⟩ := eq_and_eq_of_lowerTriangular_mul_perm_mul_lowerBruhatSlice_eq h
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hb) (Subtype.ext hu))),
     fun g ↦ by obtain ⟨w, b, u, rfl⟩ := exists_mem_lowerTriangular_mul_perm_mul_lowerBruhatSlice g
                exact ⟨⟨w, b, u⟩, rfl⟩⟩

/-- Unfolding of `lowerBruhatNormalFormEquiv`. -/
@[simp] theorem lowerBruhatNormalFormEquiv_apply [Field F] (w : Equiv.Perm (Fin n))
    (b : lowerTriangularGroup (Fin n) F) (u : lowerBruhatSlice n F w) :
    lowerBruhatNormalFormEquiv n F ⟨w, b, u⟩ =
      (b : GL (Fin n) F) * TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F) := rfl

variable (n F) in
/-- **Right-coset parametrization of `B_n⁻ \ G_n`**: the elements `permutationGL w * u` with
`w : Equiv.Perm (Fin n)` and `u : lowerBruhatSlice n F w` form a bijective system of
representatives for the right cosets
`Quotient (QuotientGroup.rightRel (lowerTriangularGroup (Fin n) F))`. -/
noncomputable def lowerBruhatRightCosetEquiv [Field F] :
    (Σ w : Equiv.Perm (Fin n), lowerBruhatSlice n F w) ≃
      Quotient (QuotientGroup.rightRel (lowerTriangularGroup (Fin n) F)) :=
  Equiv.ofBijective
    (fun p ↦ Quotient.mk'' (TauCeti.permutationGL (k := F) p.1 * (p.2 : GL (Fin n) F)))
    ⟨fun ⟨w₁, u₁⟩ ⟨w₂, u₂⟩ h ↦ by
      dsimp only at h; rw [Quotient.eq'', QuotientGroup.rightRel_apply] at h
      let b : lowerTriangularGroup (Fin n) F :=
        ⟨(TauCeti.permutationGL (k := F) w₂ * (u₂ : GL (Fin n) F)) *
          (TauCeti.permutationGL (k := F) w₁ * (u₁ : GL (Fin n) F))⁻¹, h⟩
      have heq : (b : GL (Fin n) F) * TauCeti.permutationGL (k := F) w₁ * (u₁ : GL (Fin n) F) =
          ((1 : lowerTriangularGroup (Fin n) F) : GL (Fin n) F) *
            TauCeti.permutationGL (k := F) w₂ * (u₂ : GL (Fin n) F) := by
        simp only [OneMemClass.coe_one, one_mul, b]; group
      obtain ⟨rfl, -, hu⟩ := eq_and_eq_of_lowerTriangular_mul_perm_mul_lowerBruhatSlice_eq heq
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hu)),
     fun q ↦ Quotient.inductionOn' q fun g ↦ by
      obtain ⟨w, b, u, rfl⟩ := exists_mem_lowerTriangular_mul_perm_mul_lowerBruhatSlice g
      refine ⟨⟨w, u⟩, Quotient.sound' ?_⟩; rw [QuotientGroup.rightRel_apply]; dsimp only
      rw [show ((b : GL (Fin n) F) * TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) *
        (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F))⁻¹ = (b : GL (Fin n) F) by group]
      exact b.2⟩

/-- Evaluation of `lowerBruhatRightCosetEquiv`. -/
@[simp] theorem lowerBruhatRightCosetEquiv_apply [Field F] (w : Equiv.Perm (Fin n))
    (u : lowerBruhatSlice n F w) :
    lowerBruhatRightCosetEquiv n F ⟨w, u⟩ =
      Quotient.mk'' (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) := rfl

end BruhatDecompositions

/-! ### 4. Finite-Field Cardinalities and Borel Index -/

section Cardinalities

private theorem card_inversions_revPerm (n : ℕ) :
    (Finset.univ.inversions (Fin.revPerm : Equiv.Perm (Fin n))).card = n * (n - 1) / 2 := by
  rw [show Finset.univ.inversions (Fin.revPerm : Equiv.Perm (Fin n)) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 by
    ext p; simp [Finset.inversions_univ, Fin.rev_lt_rev],
    Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right]

private theorem unitriangularInversionGroup_revPerm (n : ℕ) (F : Type*) [CommRing F] :
    TauCeti.unitriangularInversionGroup F (Fin.revPerm : Equiv.Perm (Fin n)) =
      TauCeti.upperUnitriangularGroup (Fin n) F := by
  ext u; rw [TauCeti.mem_unitriangularInversionGroup_iff, TauCeti.UpperUnitriangularGroup.mem_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ hij hrev ↦
    absurd ((Fin.rev_lt_rev.mpr hij).trans hrev) (lt_irrefl _)⟩⟩

variable (n : ℕ) (F : Type*)

/-- **Cardinality of `U_n(F)`**: `Nat.card (upperUnitriangularGroup (Fin n) F) =
(Nat.card F) ^ (n * (n - 1) / 2)` over any commutative ring `F`. -/
theorem natCard_upperUnitriangularGroup [CommRing F] :
    Nat.card (TauCeti.upperUnitriangularGroup (Fin n) F) = Nat.card F ^ (n * (n - 1) / 2) := by
  have hsymm : (Fin.revPerm : Equiv.Perm (Fin n)).symm = Fin.revPerm := rfl
  rw [← unitriangularInversionGroup_revPerm n F, Nat.card_congr
      (TauCeti.unitriangularInversionGroupEquivFun F (Fin.revPerm : Equiv.Perm (Fin n))),
    Nat.card_fun, Nat.card_eq_finsetCard, hsymm, card_inversions_revPerm]

/-- **Cardinality of `U_n^-(F)`**: `Nat.card (lowerUnitriangularGroup (Fin n) F) =
(Nat.card F) ^ (n * (n - 1) / 2)` over any commutative ring `F`. -/
theorem natCard_lowerUnitriangularGroup [CommRing F] :
    Nat.card (lowerUnitriangularGroup (Fin n) F) = Nat.card F ^ (n * (n - 1) / 2) := by
  rw [Nat.card_congr (lowerUnitriangularGroupEquivUpper (m := Fin n) (R := F)).toEquiv,
    natCard_upperUnitriangularGroup]

/-- **Cardinality of `B_n^-(F)`**: `Nat.card (lowerTriangularGroup (Fin n) F) =
(Nat.card F - 1) ^ n * Nat.card F ^ (n * (n - 1) / 2)` over any field `F`. -/
theorem natCard_lowerTriangularGroup [Field F] :
    Nat.card (lowerTriangularGroup (Fin n) F) =
      (Nat.card F - 1) ^ n * Nat.card F ^ (n * (n - 1) / 2) := by
  let e : lowerTriangularGroup (Fin n) F ≃ (Fin n → Fˣ) × lowerUnitriangularGroup (Fin n) F :=
    { toFun := fun b ↦ (lowerTriangularDiag b,
        ⟨(TauCeti.diagGL (lowerTriangularDiag b))⁻¹ * (b : GL (Fin n) F),
          (inv_diagGL_mul_mem_lowerUnitriangularGroup_iff b _).mpr rfl⟩)
      invFun := fun p ↦ ⟨TauCeti.diagGL p.1 * (p.2 : GL (Fin n) F),
        (lowerTriangularGroup (Fin n) F).mul_mem (diagonalTorus_le_lowerTriangularGroup n F
          (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨p.1, rfl⟩))
          (lowerUnitriangularGroup_le_lowerTriangularGroup p.2.2)⟩
      left_inv := fun b ↦ Subtype.ext (by simp)
      right_inv := fun ⟨d, u⟩ ↦ by
        have hmem : TauCeti.diagGL d * (u : GL (Fin n) F) ∈ lowerTriangularGroup (Fin n) F :=
          (lowerTriangularGroup (Fin n) F).mul_mem (diagonalTorus_le_lowerTriangularGroup n F
            (TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩))
            (lowerUnitriangularGroup_le_lowerTriangularGroup u.2)
        have hd : lowerTriangularDiag ⟨TauCeti.diagGL d * (u : GL (Fin n) F), hmem⟩ = d := by
          ext i; simp only [lowerTriangularDiag_apply_val, Units.val_mul, TauCeti.diagGL_coe,
            Matrix.diagonal_mul]; rw [LowerUnitriangularGroup.apply_diag u i, mul_one]
        have h2 : (TauCeti.diagGL (lowerTriangularDiag
            ⟨TauCeti.diagGL d * (u : GL (Fin n) F), hmem⟩))⁻¹ *
            (TauCeti.diagGL d * (u : GL (Fin n) F)) = (u : GL (Fin n) F) := by rw [hd]; simp
        exact Prod.ext hd (Subtype.ext h2) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_units,
    natCard_lowerUnitriangularGroup]

/-- **Cardinality of the exact Bruhat slice `lowerBruhatSlice n F w`**:
`(Nat.card F) ^ (length (Fin.revPerm * w))`. -/
theorem natCard_lowerBruhatSlice [CommRing F] (w : Equiv.Perm (Fin n)) :
    Nat.card (lowerBruhatSlice n F w) =
      Nat.card F ^ (TauCeti.permCoxeterSystem n).length (Fin.revPerm * w) := by
  have hperm : (w⁻¹ * Fin.revPerm).symm = Fin.revPerm * w := by
    rw [← Equiv.Perm.inv_def, _root_.mul_inv_rev, inv_inv,
      show (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm from Equiv.ext fun _ ↦ rfl]
  rw [lowerBruhatSlice_eq_unitriangularInversionGroup,
    Nat.card_congr (TauCeti.unitriangularInversionGroupEquivFun F (w⁻¹ * Fin.revPerm)),
    Nat.card_fun, Nat.card_eq_finsetCard,
    TauCeti.permCoxeterSystem_length_eq_card_inversion, Finset.inversions_univ, hperm]

/-- Over a finite field `F`, the index of `lowerTriangularGroup (Fin n) F` is positive. -/
theorem index_lowerTriangularGroup_pos [Field F] [Finite F] :
    0 < (lowerTriangularGroup (Fin n) F).index := Subgroup.index_pos

/-- Over a finite field `F`, `[G_n : B_n⁻] = ∑ w : S_n, q^{ℓ(w)}`. -/
theorem index_lowerTriangularGroup_eq_sum_length [Field F] [Finite F] :
    (lowerTriangularGroup (Fin n) F).index =
      ∑ w : Equiv.Perm (Fin n), Nat.card F ^ (TauCeti.permCoxeterSystem n).length w := by
  rw [Subgroup.index_eq_card, Nat.card_congr
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel (lowerTriangularGroup (Fin n) F)).symm,
    ← Nat.card_congr (lowerBruhatRightCosetEquiv n F), Nat.card_sigma]
  simp_rw [natCard_lowerBruhatSlice n F]
  exact Fintype.sum_equiv (Equiv.mulLeft Fin.revPerm) _ _ fun _ ↦ rfl

/-- Over a finite field `F`, `[G_n : B_n⁻] = ∏_{i=0}^{n-1} (1 + q + ... + q^i)`. -/
theorem index_lowerTriangularGroup_eq_prod_geom [Field F] [Fintype F] :
    (lowerTriangularGroup (Fin n) F).index =
      ∏ i : Fin n, ∑ j ∈ Finset.range (i.1 + 1), Fintype.card F ^ j := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hBpos : 0 < Nat.card (lowerTriangularGroup (Fin n) F) := by
    rw [natCard_lowerTriangularGroup, Nat.card_eq_fintype_card]
    exact mul_pos (pow_pos (by omega) n) (pow_pos (by omega) _)
  refine Nat.eq_of_mul_eq_mul_left hBpos ?_
  rw [Subgroup.card_mul_index, Matrix.card_GL_field, natCard_lowerTriangularGroup,
    Nat.card_eq_fintype_card]
  set q := Fintype.card F
  have hfactor : ∀ i : Fin n, q ^ n - q ^ i.1 = q ^ i.1 * (q ^ (n - i.1) - 1) := fun i ↦ by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' i.isLt.le]
  have hpow : ∏ i : Fin n, q ^ i.1 = q ^ (n * (n - 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id]
  have hrev : ∏ i : Fin n, (q ^ (n - i.1) - 1) = ∏ i : Fin n, (q ^ (i.1 + 1) - 1) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; congr 2; omega
  have hgeom : ∀ i : Fin n, q ^ (i.1 + 1) - 1 =
      (q - 1) * ∑ j ∈ Finset.range (i.1 + 1), q ^ j := fun i ↦ by
    rw [← geom_sum_mul_of_one_le (by omega : 1 ≤ q) (i.1 + 1), mul_comm]
  simp_rw [hfactor]; rw [Finset.prod_mul_distrib, hpow, hrev]; simp_rw [hgeom]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Inductive step for the Borel index:
`[G_{n+1} : B_{n+1}⁻] = [G_n : B_n⁻] * ∑_{j=0}^n q^j`. -/
theorem index_lowerTriangularGroup_succ [Field F] [Fintype F] :
    (lowerTriangularGroup (Fin (n + 1)) F).index =
      (lowerTriangularGroup (Fin n) F).index * ∑ j ∈ Finset.range (n + 1), Fintype.card F ^ j := by
  rw [index_lowerTriangularGroup_eq_prod_geom, index_lowerTriangularGroup_eq_prod_geom,
    Fin.prod_univ_castSucc]; simp

end Cardinalities

/-! ### 5. Double-Coset Indices -/

section DoubleCosetIndex

variable {n : ℕ} {F : Type*}

/-- The **double-coset index** $\mathrm{ind}(g) = [U_n : U_n \cap g U_n g^{-1}]$, which over a
finite field equals $|U_n g U_n| / |U_n|$. -/
noncomputable def doubleCosetIndex [CommRing F] (g : GL (Fin n) F) : ℕ :=
  Nat.card (TauCeti.upperUnitriangularGroup (Fin n) F ⧸
    ((TauCeti.upperUnitriangularGroup (Fin n) F).map
      (MulAut.conj g).toMonoidHom).subgroupOf
      (TauCeti.upperUnitriangularGroup (Fin n) F))

/-- Unfolding lemma for `doubleCosetIndex`. -/
theorem doubleCosetIndex_def [CommRing F] (g : GL (Fin n) F) :
    doubleCosetIndex g =
      Nat.card (TauCeti.upperUnitriangularGroup (Fin n) F ⧸
        ((TauCeti.upperUnitriangularGroup (Fin n) F).map
          (MulAut.conj g).toMonoidHom).subgroupOf
          (TauCeti.upperUnitriangularGroup (Fin n) F)) := rfl

/-- Bijection between the double coset `U_n g U_n` and `(U_n ⧸ K) × U_n`, where
`K = (U_n ∩ g U_n g⁻¹)` inside `U_n`. -/
noncomputable def doubleCosetEquivQuotProd [CommRing F] (g : GL (Fin n) F) :
    DoubleCoset.doubleCoset g
        (TauCeti.upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F))
        (TauCeti.upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F)) ≃
      (TauCeti.upperUnitriangularGroup (Fin n) F ⧸
        ((TauCeti.upperUnitriangularGroup (Fin n) F).map
          (MulAut.conj g).toMonoidHom).subgroupOf
          (TauCeti.upperUnitriangularGroup (Fin n) F)) ×
        TauCeti.upperUnitriangularGroup (Fin n) F := by
  let U := TauCeti.upperUnitriangularGroup (Fin n) F
  let K := (U.map (MulAut.conj g).toMonoidHom).subgroupOf U
  refine (Equiv.ofBijective (fun p : (U ⧸ K) × U ↦
      ⟨(p.1.out : GL (Fin n) F) * g * (p.2 : GL (Fin n) F),
        DoubleCoset.mem_doubleCoset.mpr ⟨p.1.out, p.1.out.2, p.2, p.2.2, rfl⟩⟩)
    ⟨fun ⟨q₁, v₁⟩ ⟨q₂, v₂⟩ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩).symm
  · have hval : (q₁.out : GL (Fin n) F) * g * (v₁ : GL (Fin n) F) =
        (q₂.out : GL (Fin n) F) * g * (v₂ : GL (Fin n) F) := congrArg Subtype.val h
    have hk : q₁.out⁻¹ * q₂.out ∈ K := by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
      refine ⟨v₁ * v₂⁻¹, (v₁ * v₂⁻¹).2, Units.ext ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      rw [show (g * ((v₁ : GL (Fin n) F) * (v₂ : GL (Fin n) F)⁻¹) * g⁻¹ : GL (Fin n) F) =
          (q₁.out : GL (Fin n) F)⁻¹ * ((q₁.out : GL (Fin n) F) * g * (v₁ : GL (Fin n) F)) *
            (v₂ : GL (Fin n) F)⁻¹ * g⁻¹ by group, hval]; group
    have hq : q₁ = q₂ := by
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]; exact hk
    subst hq; have hval' : ((q₁.out : GL (Fin n) F) * g) * (v₁ : GL (Fin n) F) =
        ((q₁.out : GL (Fin n) F) * g) * (v₂ : GL (Fin n) F) := by simpa only [mul_assoc] using hval
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hval'))
  · obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    let u₁' : U := ⟨u₁, hu₁⟩; let q : U ⧸ K := QuotientGroup.mk u₁'
    have hk : q.out⁻¹ * u₁' ∈ K := by rw [← QuotientGroup.eq]; exact QuotientGroup.out_eq' q
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_map] at hk; obtain ⟨w, hw, hw_eq⟩ := hk
    have hw' : g⁻¹ * ((q.out⁻¹ * u₁' : U) : GL (Fin n) F) * g = w := by
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hw_eq; rw [← hw_eq]; group
    refine ⟨(q, ⟨w, hw⟩ * ⟨u₂, hu₂⟩), Subtype.ext ?_⟩
    simp only [Subgroup.coe_mul, ← hw', Subgroup.coe_inv]
    change (q.out : GL (Fin n) F) * g * (g⁻¹ * ((q.out : GL (Fin n) F)⁻¹ * u₁) * g * u₂) =
      u₁ * g * u₂; group

/-- `doubleCosetIndex g * |U_n| = |U_n g U_n|` over any commutative ring `F`. -/
theorem doubleCosetIndex_mul_natCard_upperUnitriangularGroup [CommRing F] (g : GL (Fin n) F) :
    doubleCosetIndex g * Nat.card (upperUnitriangularGroup (Fin n) F) =
      Nat.card (DoubleCoset.doubleCoset g
        (upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F))
        (upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F))) := by
  rw [doubleCosetIndex_def, ← Nat.card_prod, ← Nat.card_congr (doubleCosetEquivQuotProd g)]

/-- Over a finite commutative ring `F`, `doubleCosetIndex g = |U_n g U_n| / |U_n|`. -/
theorem doubleCosetIndex_eq_natCard_doubleCoset_div [CommRing F] [Finite F] (g : GL (Fin n) F) :
    doubleCosetIndex g = Nat.card (DoubleCoset.doubleCoset g
        (upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F))
        (upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F))) /
        Nat.card (upperUnitriangularGroup (Fin n) F) := by
  rw [← doubleCosetIndex_mul_natCard_upperUnitriangularGroup g]
  exact (Nat.mul_div_cancel _ Nat.card_pos).symm

/-- Over a finite commutative ring `F`, `doubleCosetIndex g = |U_n| / |U_n ∩ g U_n g⁻¹|`. -/
theorem doubleCosetIndex_eq_natCard_div [CommRing F] [Finite F] (g : GL (Fin n) F) :
    doubleCosetIndex g = Nat.card (upperUnitriangularGroup (Fin n) F) /
      Nat.card ((upperUnitriangularGroup (Fin n) F ⊓
        (upperUnitriangularGroup (Fin n) F).map
          (MulAut.conj g).toMonoidHom : Subgroup (GL (Fin n) F))) := by
  let U := upperUnitriangularGroup (Fin n) F
  let K := (U.map (MulAut.conj g).toMonoidHom).subgroupOf U
  have hcard : Nat.card K * doubleCosetIndex g = Nat.card U := by
    rw [doubleCosetIndex_def, ← Subgroup.index_eq_card]; exact Subgroup.card_mul_index K
  have hK_eq : Nat.card K = Nat.card (U ⊓ U.map (MulAut.conj g).toMonoidHom : Subgroup _) :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hpos : 0 < Nat.card K := @Nat.card_pos K _ (Subtype.finite)
  rw [← hK_eq, ← hcard]; exact (Nat.mul_div_cancel_left (doubleCosetIndex g) hpos).symm

private theorem mem_map_conj_iff_inv_conj_mem [CommRing F] (g : GL (Fin n) F)
    {U : Subgroup (GL (Fin n) F)} {u : GL (Fin n) F} :
    u ∈ U.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * u * g ∈ U := by
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨v, hv, hvu⟩ ↦ (show g⁻¹ * u * g = v by rw [← hvu]; group) ▸ hv,
    fun h ↦ ⟨g⁻¹ * u * g, h, by group⟩⟩

private theorem coe_diagGL_mul_perm_conj_apply [CommRing F] (σ : Equiv.Perm (Fin n))
    (d : Fin n → Fˣ) (u : GL (Fin n) F) (r s : Fin n) :
    (((diagGL d * permutationGL (k := F) σ)⁻¹ * u *
        (diagGL d * permutationGL (k := F) σ) : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) r s =
      ((d⁻¹ (σ r) : Fˣ) : F) * (u : Matrix (Fin n) (Fin n) F) (σ r) (σ s) *
        ((d (σ s) : Fˣ) : F) := by
  have hassoc : (diagGL d * permutationGL (k := F) σ)⁻¹ * u *
      (diagGL d * permutationGL (k := F) σ) = (permutationGL (k := F) σ)⁻¹ *
        (diagGL d⁻¹ * u * diagGL d) * permutationGL (k := F) σ := by
    rw [_root_.mul_inv_rev, ← map_inv (diagGL (ι := Fin n) (k := F))]; group
  rw [hassoc, coe_permutationGL_inv_mul_mul_permutationGL_apply]
  simp only [Units.val_mul, diagGL_coe, Matrix.diagonal_mul, Matrix.mul_diagonal]

private theorem mem_conj_upperUnitriangular_gMaxI_iff [CommRing F] (n : ℕ) (a : Fˣ)
    {u : upperUnitriangularGroup (Fin (n + 1)) F} :
    (u : GL (Fin (n + 1)) F) ∈ (upperUnitriangularGroup (Fin (n + 1)) F).map
        (MulAut.conj (gMaxI n a)).toMonoidHom ↔
      ∀ k : Fin n, ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
        k.castSucc (Fin.last n) = 0 := by
  rw [mem_map_conj_iff_inv_conj_mem]
  let d : Fin (n + 1) → Fˣ := Fin.snoc (α := fun _ ↦ Fˣ) 1 a
  have hconj := fun r s ↦ coe_diagGL_mul_perm_conj_apply (finRotate (n + 1)).symm d
    (u : GL (Fin (n + 1)) F) r s
  have hI : gMaxI n a = diagGL d * permutationGL (k := F) (finRotate (n + 1)).symm := by
    rw [gMaxI_def, w1GL_def]
  simp_rw [← hI] at hconj; rw [UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  have hu := UpperUnitriangularGroup.mem_iff.mp u.2
  have hrot_succ : ∀ k : Fin n, (finRotate (n + 1)).symm k.succ = k.castSucc := fun k ↦ by
    rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp)
  have hrot_zero : (finRotate (n + 1)).symm 0 = Fin.last n := by
    rw [Equiv.symm_apply_eq, finRotate_last]
  refine ⟨fun ⟨htri, _⟩ k ↦ ?_, fun hcol ↦ ⟨fun r s hsr ↦ ?_, fun r ↦ ?_⟩⟩
  · have hzero := htri (Fin.lt_def.mpr (Nat.succ_pos k.1) : id 0 < id k.succ)
    rw [hconj k.succ 0, hrot_succ k, hrot_zero] at hzero
    simp only [d, Pi.inv_apply, Fin.snoc_castSucc, Fin.snoc_last, Pi.one_apply, inv_one,
      Units.val_one, one_mul] at hzero; exact (Units.mul_left_eq_zero a).mp hzero
  · rw [hconj r s]; induction s using Fin.cases with
    | zero => obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (by intro h; subst h; simp at hsr : r ≠ 0)
              rw [hrot_succ k, hrot_zero, hcol k, mul_zero, zero_mul]
    | succ s' =>
      obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr
        (by have hlt : (s'.succ : ℕ) < r.1 := hsr; intro h; subst h; simp at hlt : r ≠ 0)
      have h0 : ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
          r'.castSucc s'.castSucc = 0 :=
        hu.isUpperTriangular (Fin.castSucc_lt_castSucc_iff.mpr (by simpa using hsr))
      rw [hrot_succ r', hrot_succ s', h0, mul_zero, zero_mul]
  · rw [hconj r r, hu.apply_diag, mul_one, ← Units.val_mul, Pi.inv_apply, inv_mul_cancel,
      Units.val_one]

private theorem mem_conj_upperUnitriangular_gMaxII_iff [CommRing F] (n : ℕ) (a : Fˣ)
    {u : upperUnitriangularGroup (Fin (n + 1)) F} :
    (u : GL (Fin (n + 1)) F) ∈ (upperUnitriangularGroup (Fin (n + 1)) F).map
        (MulAut.conj (gMaxII n a)).toMonoidHom ↔
      ∀ k : Fin n, ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
        0 k.succ = 0 := by
  rw [mem_map_conj_iff_inv_conj_mem]
  let d : Fin (n + 1) → Fˣ := Fin.cons (α := fun _ ↦ Fˣ) a 1
  have hconj := fun r s ↦ coe_diagGL_mul_perm_conj_apply (finRotate (n + 1)) d
    (u : GL (Fin (n + 1)) F) r s
  have hII : gMaxII n a = diagGL d * permutationGL (k := F) (finRotate (n + 1)) := by
    rw [gMaxII_def, w1GL_def, ← map_inv, Equiv.Perm.inv_def, Equiv.symm_symm]
  simp_rw [← hII] at hconj; rw [UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  have hu := UpperUnitriangularGroup.mem_iff.mp u.2
  have hrot_cast : ∀ k : Fin n, finRotate (n + 1) k.castSucc = k.succ := fun k ↦ Fin.ext (by simp)
  refine ⟨fun ⟨htri, _⟩ k ↦ ?_, fun hrow ↦ ⟨fun r s hsr ↦ ?_, fun r ↦ ?_⟩⟩
  · have hzero : (((gMaxII n a)⁻¹ * (u : GL (Fin (n + 1)) F) * gMaxII n a : GL (Fin (n + 1)) F) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) k.castSucc = 0 :=
      htri (Fin.castSucc_lt_last k)
    rw [hconj (Fin.last n) k.castSucc, finRotate_last, hrot_cast k] at hzero
    simp only [d, Pi.inv_apply, Fin.cons_zero, Fin.cons_succ, Pi.one_apply, Units.val_one,
      mul_one] at hzero; exact (Units.mul_right_eq_zero a⁻¹).mp hzero
  · rw [hconj r s]; induction r using Fin.lastCases with
    | last => obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hsr.ne
              rw [finRotate_last, hrot_cast k, hrow k, mul_zero, zero_mul]
    | cast r' =>
      obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.mpr (lt_trans hsr (Fin.castSucc_lt_last r')).ne
      have h0 : ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
          r'.succ s'.succ = 0 :=
        hu.isUpperTriangular (Fin.succ_lt_succ_iff.mpr (by simpa using hsr))
      rw [hrot_cast r', hrot_cast s', h0, mul_zero, zero_mul]
  · rw [hconj r r, hu.apply_diag, mul_one, ← Units.val_mul, Pi.inv_apply, inv_mul_cancel,
      Units.val_one]

private noncomputable def lastColShear [CommRing F] (n : ℕ) (v : Fin n → F) :
    upperUnitriangularGroup (Fin (n + 1)) F :=
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Matrix.of fun i j ↦
    if i = j then 1 else if j = Fin.last n then
      if h : i ≠ Fin.last n then v (i.castLT (Fin.val_lt_last h)) else 0 else 0
  have hM : M.IsUpperUnitriangular := (Matrix.isUpperUnitriangular_def M).mpr
    ⟨fun i j hij ↦ by have hlt : j < i := Fin.lt_def.mpr hij
                      simp [M, hlt.ne', (hlt.trans_le (Fin.le_last _)).ne], fun i ↦ by simp [M]⟩
  ⟨hM.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM⟩

private noncomputable def firstRowShear [CommRing F] (n : ℕ) (v : Fin n → F) :
    upperUnitriangularGroup (Fin (n + 1)) F :=
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 then
      if h : j ≠ 0 then v ⟨j.1 - 1, by have := j.isLt; have := Fin.val_ne_of_ne h; omega⟩ else 0
    else 0
  have hM : M.IsUpperUnitriangular := (Matrix.isUpperUnitriangular_def M).mpr
    ⟨fun i j hij ↦ by have hlt : j < i := Fin.lt_def.mpr hij
                      simp [M, hlt.ne', (Fin.zero_le j |>.trans_lt hlt).ne'], fun i ↦ by simp [M]⟩
  ⟨hM.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM⟩

/-- The double-coset index `doubleCosetIndex (gMaxI n a)` equals `(Nat.card F) ^ n`. -/
theorem doubleCosetIndex_gMaxI [CommRing F] (n : ℕ) (a : Fˣ) :
    doubleCosetIndex (gMaxI n a) = Nat.card F ^ n := by
  let U := upperUnitriangularGroup (Fin (n + 1)) F
  let K := (U.map (MulAut.conj (gMaxI n a)).toMonoidHom).subgroupOf U
  have hbij : (U ⧸ K) ≃ (Fin n → F) := by
    refine Equiv.ofBijective (Quotient.lift (fun u : U ↦ fun k : Fin n ↦
        ((u : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
          k.castSucc (Fin.last n)) fun u₁ u₂ h ↦ ?_) ⟨fun q₁ q₂ h ↦ ?_, fun v ↦ ?_⟩
    · have hmem : u₁⁻¹ * u₂ ∈ K := QuotientGroup.leftRel_apply.mp h
      rw [Subgroup.mem_subgroupOf, mem_conj_upperUnitriangular_gMaxI_iff] at hmem; funext k
      rw [show (u₂ : GL (Fin (n + 1)) F) = (u₁ : GL (Fin (n + 1)) F) *
          ((u₁⁻¹ * u₂ : U) : GL (Fin (n + 1)) F) by simp [Subgroup.coe_mul],
        Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
      · rw [(UpperUnitriangularGroup.mem_iff.mp (u₁⁻¹ * u₂).2).apply_diag, mul_one]
      · intro l _ hl; obtain ⟨l', rfl⟩ := Fin.exists_castSucc_eq.mpr hl; rw [hmem l', mul_zero]
      · exact fun hl ↦ absurd (Finset.mem_univ _) hl
    · induction q₁ using QuotientGroup.induction_on with | H u₁ =>
      induction q₂ using QuotientGroup.induction_on with | H u₂ =>
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_conj_upperUnitriangular_gMaxI_iff]; intro k
      have hcol : ∀ l : Fin (n + 1),
          ((u₂ : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) l (Fin.last n) =
          ((u₁ : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) l (Fin.last n) :=
        Fin.lastCases (by rw [(UpperUnitriangularGroup.mem_iff.mp u₂.2).apply_diag,
          (UpperUnitriangularGroup.mem_iff.mp u₁.2).apply_diag]) fun k' ↦ (congrFun h k').symm
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Matrix.mul_apply,
        Finset.sum_congr rfl fun l _ ↦ by rw [hcol l], ← Matrix.mul_apply, ← Units.val_mul]
      simp [Fin.castSucc_ne_last]
    · refine ⟨QuotientGroup.mk (lastColShear n v), funext fun k ↦ ?_⟩
      dsimp only [Quotient.lift_mk, lastColShear]
      rw [Matrix.IsUpperUnitriangular.coe_toGL]; simp [Fin.castSucc_ne_last]
  rw [doubleCosetIndex_def, Nat.card_congr hbij, Nat.card_fun, Nat.card_fin]

/-- The double-coset index `doubleCosetIndex (gMaxII n a)` equals `(Nat.card F) ^ n`. -/
theorem doubleCosetIndex_gMaxII [CommRing F] (n : ℕ) (a : Fˣ) :
    doubleCosetIndex (gMaxII n a) = Nat.card F ^ n := by
  let U := upperUnitriangularGroup (Fin (n + 1)) F
  let K := (U.map (MulAut.conj (gMaxII n a)).toMonoidHom).subgroupOf U
  have hbij : (U ⧸ K) ≃ (Fin n → F) := by
    refine Equiv.ofBijective (Quotient.lift (fun u : U ↦ fun k : Fin n ↦
        (((u : GL (Fin (n + 1)) F)⁻¹ : GL (Fin (n + 1)) F) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F) 0 k.succ) fun u₁ u₂ h ↦ ?_)
      ⟨fun q₁ q₂ h ↦ ?_, fun v ↦ ?_⟩
    · have hmem : u₁⁻¹ * u₂ ∈ K := QuotientGroup.leftRel_apply.mp h
      rw [Subgroup.mem_subgroupOf, mem_conj_upperUnitriangular_gMaxII_iff] at hmem; funext k
      rw [show (u₁ : GL (Fin (n + 1)) F)⁻¹ = ((u₁⁻¹ * u₂ : U) : GL (Fin (n + 1)) F) *
          (u₂ : GL (Fin (n + 1)) F)⁻¹ by simp [Subgroup.coe_mul, mul_assoc],
        Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (n + 1))]
      · rw [(UpperUnitriangularGroup.mem_iff.mp (u₁⁻¹ * u₂).2).apply_diag, one_mul]
      · intro l _ hl; obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr hl; rw [hmem l', zero_mul]
      · exact fun hl ↦ absurd (Finset.mem_univ _) hl
    · induction q₁ using QuotientGroup.induction_on with | H u₁ =>
      induction q₂ using QuotientGroup.induction_on with | H u₂ =>
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_conj_upperUnitriangular_gMaxII_iff]
      intro k
      have hrow : ∀ l : Fin (n + 1),
          (((u₁ : GL (Fin (n + 1)) F)⁻¹ : GL (Fin (n + 1)) F) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) F) 0 l =
          (((u₂ : GL (Fin (n + 1)) F)⁻¹ : GL (Fin (n + 1)) F) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) F) 0 l :=
        Fin.cases (((UpperUnitriangularGroup.mem_iff.mp u₁⁻¹.2).apply_diag 0).trans
          ((UpperUnitriangularGroup.mem_iff.mp u₂⁻¹.2).apply_diag 0).symm) fun k' ↦ congrFun h k'
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Matrix.mul_apply,
        Finset.sum_congr rfl fun l _ ↦ by rw [hrow l], ← Matrix.mul_apply, ← Units.val_mul,
        inv_mul_cancel, Units.val_one]
      exact Matrix.one_apply_ne (Fin.succ_ne_zero k).symm
    · refine ⟨QuotientGroup.mk (firstRowShear n v)⁻¹, funext fun k ↦ ?_⟩
      simp only [Quotient.lift_mk, Subgroup.coe_inv, inv_inv]; dsimp only [firstRowShear]
      rw [Matrix.IsUpperUnitriangular.coe_toGL]; simp [(Fin.succ_ne_zero k).symm]
  rw [doubleCosetIndex_def, Nat.card_congr hbij, Nat.card_fun, Nat.card_fin]

/-- The double-coset index `doubleCosetIndex (gAntiDiag a)` equals `|U_n|`. -/
theorem doubleCosetIndex_gAntiDiag [CommRing F] (a : Fin n → Fˣ) :
    doubleCosetIndex (gAntiDiag a) = Nat.card (upperUnitriangularGroup (Fin n) F) := by
  let U := upperUnitriangularGroup (Fin n) F
  let K := (U.map (MulAut.conj (gAntiDiag a)).toMonoidHom).subgroupOf U
  have hK : K = ⊥ := by
    rw [eq_bot_iff]; rintro u hu; rw [Subgroup.mem_subgroupOf, mem_map_conj_iff_inv_conj_mem] at hu
    have hdiag_conj : ∀ i j, (((diagGL a)⁻¹ * (u : GL (Fin n) F) * diagGL a : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) i j = ((a⁻¹ i : Fˣ) : F) *
        ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j * ((a j : Fˣ) : F) := fun i j ↦ by
      rw [← map_inv (diagGL (ι := Fin n) (k := F)) a, Units.val_mul, Units.val_mul, diagGL_coe,
        diagGL_coe, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hconj_u : ((diagGL a)⁻¹ * (u : GL (Fin n) F) * diagGL a) ∈ U := by
      rw [UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
      have hu' := UpperUnitriangularGroup.mem_iff.mp u.2
      exact ⟨fun i j hij ↦ by rw [hdiag_conj, hu'.isUpperTriangular hij, mul_zero, zero_mul],
        fun i ↦ by rw [hdiag_conj, hu'.apply_diag i, mul_one, ← Units.val_mul, Pi.inv_apply,
          inv_mul_cancel, Units.val_one]⟩
    have hlow :
        (diagGL a)⁻¹ * (u : GL (Fin n) F) * diagGL a ∈ lowerUnitriangularGroup (Fin n) F := by
      rw [← w0GL_conj_mem_upperUnitriangularGroup_iff n F, show (w0GL n F)⁻¹ * ((diagGL a)⁻¹ *
        (u : GL (Fin n) F) * diagGL a) * w0GL n F = (gAntiDiag a)⁻¹ * (u : GL (Fin n) F) *
        gAntiDiag a by rw [gAntiDiag_def]; group]; exact hu
    have hbot : (diagGL a)⁻¹ * (u : GL (Fin n) F) * diagGL a ∈
        lowerUnitriangularGroup (Fin n) F ⊓ upperTriangularGroup (Fin n) F :=
      ⟨hlow, UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hconj_u⟩
    rw [lowerUnitriangularGroup_inf_upperTriangularGroup_eq_bot, Subgroup.mem_bot] at hbot
    rw [Subgroup.mem_bot]; apply Subtype.ext
    rw [show (u : GL (Fin n) F) = diagGL a * ((diagGL a)⁻¹ * (u : GL (Fin n) F) * diagGL a) *
      (diagGL a)⁻¹ by group, hbot]; group; rfl
  rw [doubleCosetIndex_def, show ((U.map (MulAut.conj (gAntiDiag a)).toMonoidHom).subgroupOf U) =
    ⊥ from hK]
  exact Nat.card_congr (QuotientGroup.quotientEquivSelf U)

/-- Explicit power form: `doubleCosetIndex (gAntiDiag a) = (Nat.card F) ^ (n * (n - 1) / 2)`. -/
theorem doubleCosetIndex_gAntiDiag_eq_pow [CommRing F] (a : Fin n → Fˣ) :
    doubleCosetIndex (gAntiDiag a) = Nat.card F ^ (n * (n - 1) / 2) := by
  rw [doubleCosetIndex_gAntiDiag, natCard_upperUnitriangularGroup]

end DoubleCosetIndex

/-! ### 6. Concrete Finite-Field Witnesses -/

section Witnesses

private theorem fact_prime_three : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Over $\mathbb{F}_3$, $[GL_2(\mathbb{F}_3) : B_2^-(\mathbb{F}_3)] = 4$. -/
theorem index_lowerTriangularGroup_finTwo_zmodThree :
    (lowerTriangularGroup (Fin 2) (ZMod 3)).index = 4 := by
  have := fact_prime_three; rw [index_lowerTriangularGroup_eq_prod_geom]; decide

/-- Over $\mathbb{F}_3$, $[GL_3(\mathbb{F}_3) : B_3^-(\mathbb{F}_3)] = 52$. -/
theorem index_lowerTriangularGroup_finThree_zmodThree :
    (lowerTriangularGroup (Fin 3) (ZMod 3)).index = 52 := by
  have := fact_prime_three; rw [index_lowerTriangularGroup_eq_prod_geom]; decide

/-- Concrete maximal-parabolic double-coset index witness in $\mathrm{GL}_3(\mathbb{F}_3)$:
$\mathrm{ind}(g_{2,1}(1, 2)) = 9$ and $\mathrm{ind}(g_{1,2}(2, 1)) = 9$. -/
theorem doubleCosetIndex_gMax_finThree_zmodThree :
    doubleCosetIndex (gMaxI 2 ⟨(2 : ZMod 3), (2 : ZMod 3), by decide, by decide⟩) = 9 ∧
      doubleCosetIndex (gMaxII 2 ⟨(2 : ZMod 3), (2 : ZMod 3), by decide, by decide⟩) = 9 := by
  rw [doubleCosetIndex_gMaxI, doubleCosetIndex_gMaxII, Nat.card_zmod]; norm_num

/-- Concrete minimal-parabolic double-coset index witness in $\mathrm{GL}_3(\mathbb{F}_3)$:
$\mathrm{ind}(g_{1,1,1}(1, 2, 1)) = |U_3(\mathbb{F}_3)| = 27$. -/
theorem doubleCosetIndex_gAntiDiag_finThree_zmodThree :
    doubleCosetIndex
      (gAntiDiag ![1, ⟨(2 : ZMod 3), (2 : ZMod 3), by decide, by decide⟩, 1]) = 27 := by
  rw [doubleCosetIndex_gAntiDiag_eq_pow, Nat.card_zmod]; norm_num

end Witnesses

end Papers.arxiv_2209_03389
