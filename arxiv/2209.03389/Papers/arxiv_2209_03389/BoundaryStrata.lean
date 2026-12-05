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

public import Papers.arxiv_2209_03389.MinimalParabolics
public import Papers.arxiv_2209_03389.Minors
public import Papers.arxiv_2209_03389.PrincipalSeries

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.FinCases

/-!
# Bruhat-Fiber Curtis Formula, Minimal-Parabolic Refutations, and Counterexamples

This module establishes the universal Bruhat-fiber coefficient formula and determinant support law
for the split-torus Curtis homomorphism `curtisHomSplitTorus` on corner algebra generators
`heckeCornerBasisGen n ψ g`, proves the exact `n = 2` minimal-parabolic Curtis formula and
non-vanishing criterion (`arXiv:2209.03389v1`, Theorem 2.3 for `n = 2`), proves direct
refutations (`theorem4_1_refuted`, `theorem2_3_refuted`) with a standing-hypothesis witness
(`standing_hypotheses_nonvacuous`) for the `n ≥ 3` statements of Theorems 4.1 and 2.3, and
provides explicit finite-field counterexamples over `ZMod 3` (`q = 3`,
`ψ = zmod3NontrivialAddChar ≠ 1`) for the four discrepancies recorded in
`README.md#formalization-notes`:

1. **Opposite Bruhat inner-product sum** (`arXiv:2209.03389v1`, eq. (1.4)): summing over all of
   $U_n \times W_n$ rather than the inversion slice `lowerBruhatSlice n F w` overcounts cells with
   $w \neq 1$; for the constant-`1` function in $\mathcal{V}_1$ on $\mathrm{GL}_3(\mathbb{F}_3)$,
   the inner product is `1` while the unsliced sum evaluates to `81 / 26`.
2. **Double-coset scalar in the corner-to-Hecke isomorphism** (`arXiv:2209.03389v1`, eq. (2.1)):
   for $e_{\psi_n} = |U_n|^{-1} \sum_{u \in U_n} \overline{\psi(u)} u$, the image of
   $e_{\psi_n} g e_{\psi_n}$ in $\mathcal{H}_\psi(G_n, U_n)$ is
   $(|U_n| \cdot \mathrm{ind}(g))^{-1} C_{g^{-1}}$ rather than $|U_n|^2 C_{g^{-1}}$; in
   $\mathrm{GL}_2(\mathbb{F}_3)$, comparing $g = I_2$ and $g = w_0$ rules out any $g$-independent
   scalar.
3. **Minimal-parabolic Whittaker recursion for $n \ge 3$** (`arXiv:2209.03389v1`, Theorem 4.1):
   restricting Gelfand–Tsetlin parameters to $(\mathbb{F}_q^\times)^{n(n-1)/2}$ omits big-cell
   matrices $u \in U_n(\mathbb{F}_q)$ where individual coordinates vanish while all leading
   principal minors of $u a w_0$ remain nonzero; for $n = 3$ over $\mathbb{F}_3$ at trivial
   characters and $a = (1, 1, 1)$, the Whittaker value is `5 / 52` whereas the recursive sum is
   `1 / 26`, refuting Theorem 4.1 (`theorem4_1_refuted`).
4. **Minimal-parabolic Curtis formula for $n \ge 3$** (`arXiv:2209.03389v1`, Theorem 2.3):
   in addition to big-cell boundary strata, the map from Gelfand–Tsetlin parameters to diagonal
   torus elements of fixed determinant has positive-dimensional fibers for $n \ge 3$; over
   $\mathbb{F}_3$ for $n = 3$ and $a = (1, 1, 1)$, the split-torus Curtis coefficients at
   $\mathrm{diag}(1, 1, 2)$ and $\mathrm{diag}(1, 2, 1)$ both equal `2 / 27`, which neither
   matches a single-diagram phase expression $|U_3|^{-1} \psi(x)$ (of norm `1 / 27`) nor the
   two-element Gelfand–Tsetlin fiber sum (`-1 / 27` at $\mathrm{diag}(1, 1, 2)$), refuting the
   universal Gelfand–Tsetlin formula of Theorem 2.3 (`theorem2_3_refuted`).
-/

public section

open Matrix TauCeti
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2209_03389

/-! ### 1. Universal Bruhat-Fiber Formula and Determinant Support for `curtisHomSplitTorus` -/

section BruhatFiberCurtis

/-- Diagonal-torus component of the lower-triangular factor in the opposite Bruhat normal form of
`u * g`, for `g : GL (Fin n) F` and `u : upperUnitriangularGroup (Fin n) F`. -/
noncomputable def bruhatDiagTorus (n : ℕ) {F : Type*} [Field F] (g : GL (Fin n) F)
    (u : upperUnitriangularGroup (Fin n) F) : TauCeti.diagonalTorus F n :=
  TauCeti.diagonalTorusEquiv F n
    (lowerTriangularDiag
      ((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).2.1)

/-- Unfolding identity for `bruhatDiagTorus`. -/
theorem bruhatDiagTorus_def (n : ℕ) {F : Type*} [Field F] (g : GL (Fin n) F)
    (u : upperUnitriangularGroup (Fin n) F) :
    bruhatDiagTorus n g u =
      TauCeti.diagonalTorusEquiv F n
        (lowerTriangularDiag
          ((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).2.1) := by rfl

/-- Coordinate tuple of `bruhatDiagTorus n g u` under `diagonalTorusEquiv`. -/
@[simp] theorem diagonalTorusEquiv_symm_bruhatDiagTorus (n : ℕ) {F : Type*} [Field F]
    (g : GL (Fin n) F) (u : upperUnitriangularGroup (Fin n) F) :
    (TauCeti.diagonalTorusEquiv F n).symm (bruhatDiagTorus n g u) =
      lowerTriangularDiag
        ((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).2.1 :=
  (TauCeti.diagonalTorusEquiv F n).symm_apply_apply _

/-- Right upper-unitriangular factor in the opposite Bruhat normal form of `u * g`, for
`g : GL (Fin n) F` and `u : upperUnitriangularGroup (Fin n) F`. -/
noncomputable def bruhatRightUnitriangular (n : ℕ) {F : Type*} [Field F] (g : GL (Fin n) F)
    (u : upperUnitriangularGroup (Fin n) F) : upperUnitriangularGroup (Fin n) F :=
  let p := (lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)
  ⟨(p.2.2 : GL (Fin n) F), lowerBruhatSlice_le_upperUnitriangularGroup p.1 p.2.2.2⟩

/-- Unfolding identity for `bruhatRightUnitriangular`. -/
theorem bruhatRightUnitriangular_def (n : ℕ) {F : Type*} [Field F] (g : GL (Fin n) F)
    (u : upperUnitriangularGroup (Fin n) F) :
    bruhatRightUnitriangular n g u =
      let p := (lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)
      ⟨(p.2.2 : GL (Fin n) F), lowerBruhatSlice_le_upperUnitriangularGroup p.1 p.2.2.2⟩ := by rfl

/-- Coercing `bruhatRightUnitriangular n g u` to `GL (Fin n) F` recovers the Bruhat slice factor. -/
@[simp] theorem coe_bruhatRightUnitriangular (n : ℕ) {F : Type*} [Field F] (g : GL (Fin n) F)
    (u : upperUnitriangularGroup (Fin n) F) :
    ((bruhatRightUnitriangular n g u : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) =
      (((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).2.2 : GL (Fin n) F) := by
  rfl

private lemma det_coe_diagonalTorus {n : ℕ} {F : Type*} [CommRing F]
    (t : TauCeti.diagonalTorus F n) :
    ((t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
      ∏ i : Fin n, (((TauCeti.diagonalTorusEquiv F n).symm t i : Fˣ) : F) := by
  have ht : (t : GL (Fin n) F) = TauCeti.diagGL ((TauCeti.diagonalTorusEquiv F n).symm t) := by
    rw [← TauCeti.coe_diagonalTorusEquiv_apply]
    exact (congrArg Subtype.val ((TauCeti.diagonalTorusEquiv F n).apply_symm_apply t)).symm
  rw [ht, TauCeti.diagGL_coe, Matrix.det_diagonal]

private lemma bruhatNormalForm_of_eq_mul {n : ℕ} {F : Type*} [Field F] {g : GL (Fin n) F}
    {u : upperUnitriangularGroup (Fin n) F} {b : lowerTriangularGroup (Fin n) F}
    {v : upperUnitriangularGroup (Fin n) F}
    (h : (u : GL (Fin n) F) * g = (b : GL (Fin n) F) * (v : GL (Fin n) F)) :
    ((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).1 = 1 ∧
      bruhatDiagTorus n g u = TauCeti.diagonalTorusEquiv F n (lowerTriangularDiag b) ∧
      bruhatRightUnitriangular n g u = v := by
  let v' : lowerBruhatSlice n F 1 :=
    ⟨(v : GL (Fin n) F), (lowerBruhatSlice_one (n := n) (F := F)).symm ▸ v.2⟩
  have hq : (lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g) = ⟨1, b, v'⟩ := by
    rw [(lowerBruhatNormalFormEquiv n F).symm_apply_eq, lowerBruhatNormalFormEquiv_apply,
      map_one, mul_one, h]
  have hb : ((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).2.1 = b :=
    congrArg (fun q : (Σ w, lowerTriangularGroup (Fin n) F × lowerBruhatSlice n F w) ↦ q.2.1) hq
  have hv : (((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).2.2 :
      GL (Fin n) F) = (v : GL (Fin n) F) :=
    congrArg (fun q : (Σ w, lowerTriangularGroup (Fin n) F × lowerBruhatSlice n F w) ↦
      (q.2.2 : GL (Fin n) F)) hq
  exact ⟨congrArg Sigma.fst hq, by rw [bruhatDiagTorus_def, hb], Subtype.ext hv⟩

private lemma eq_mul_of_bruhatNormalForm_fst_eq_one {n : ℕ} {F : Type*} [Field F]
    {g : GL (Fin n) F} {u : upperUnitriangularGroup (Fin n) F}
    (hp : ((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).1 = 1) :
    (u : GL (Fin n) F) * g =
      (((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).2.1 : GL (Fin n) F) *
        (bruhatRightUnitriangular n g u : GL (Fin n) F) := by
  let p := (lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)
  have happ : (p.2.1 : GL (Fin n) F) * TauCeti.permutationGL (k := F) p.1 *
      (p.2.2 : GL (Fin n) F) = (u : GL (Fin n) F) * g :=
    (lowerBruhatNormalFormEquiv n F).apply_symm_apply _
  have hperm : TauCeti.permutationGL (k := F) p.1 = 1 := by
    rw [show p.1 = 1 from hp, map_one]
  change (u : GL (Fin n) F) * g = (p.2.1 : GL (Fin n) F) * (p.2.2 : GL (Fin n) F)
  rw [← happ, hperm, mul_one]

private lemma bruhatNormalForm_of_matrix_lu {n : ℕ} {F : Type*} [Field F] {g : GL (Fin n) F}
    {u : upperUnitriangularGroup (Fin n) F} {L U : Matrix (Fin n) (Fin n) F}
    (hL : L.IsLowerTriangular) (hLd : ∀ i, L i i ≠ 0) (hU : U.IsUpperUnitriangular)
    (hM : (((u : GL (Fin n) F) * g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = L * U) :
    ((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).1 = 1 ∧
      (∀ i : Fin n, (((TauCeti.diagonalTorusEquiv F n).symm (bruhatDiagTorus n g u) i : Fˣ) : F) =
        L i i) ∧
      ((bruhatRightUnitriangular n g u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = U := by
  have hLunit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular L hL]
    exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hLd i)
  let b : lowerTriangularGroup (Fin n) F :=
    ⟨hLunit.unit, by rw [LowerTriangularGroup.mem_iff]; simpa [IsUnit.unit_spec] using hL⟩
  let v : upperUnitriangularGroup (Fin n) F :=
    ⟨hU.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU⟩
  have hbv : (u : GL (Fin n) F) * g = (b : GL (Fin n) F) * (v : GL (Fin n) F) := by
    apply Units.ext
    rw [hM, Units.val_mul]
    exact (congrArg₂ (· * ·) hLunit.unit_spec (Matrix.IsUpperUnitriangular.coe_toGL hU)).symm
  obtain ⟨hp1, hdiag, hv_eq⟩ := bruhatNormalForm_of_eq_mul hbv
  refine ⟨hp1, fun i ↦ ?_, hv_eq ▸ Matrix.IsUpperUnitriangular.coe_toGL hU⟩
  rw [hdiag, (TauCeti.diagonalTorusEquiv F n).symm_apply_apply,
    lowerTriangularDiag_apply_val]
  exact congrFun (congrFun hLunit.unit_spec i) i

/-- Bruhat-fiber coefficient formula for the split-torus Curtis homomorphism: for a finite field
`F`, nontrivial additive character `ψ ≠ 1`, `g : GL (Fin n) F`, and split-torus element `t`, the
`t`-coefficient of `curtisHomSplitTorus n ψ hψ (heckeCornerBasisGen n ψ g)` equals `|U_n|⁻¹` times
the sum over `u ∈ U_n(F)` in the opposite big cell `u * g ∈ B_n^-(F) U_n(F)` with
`bruhatDiagTorus n g u = t` of
`unipotentChar n ψ (bruhatRightUnitriangular n g u) * star (unipotentChar n ψ u)`. -/
theorem curtisHomSplitTorus_heckeCornerBasisGen_coeff (n : ℕ) {F : Type*} [Field F] [Finite F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (g : GL (Fin n) F) (t : TauCeti.diagonalTorus F n) :
    let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
    let _ : DecidableEq (TauCeti.diagonalTorus F n) := Classical.decEq _
    (curtisHomSplitTorus n ψ hψ (heckeCornerBasisGen n ψ g)).coeff t =
      (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ *
        ∑ u : upperUnitriangularGroup (Fin n) F,
          if ((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).1 = 1 ∧
              bruhatDiagTorus n g u = t then
            unipotentChar n ψ (bruhatRightUnitriangular n g u) * star (unipotentChar n ψ u)
          else 0 := by
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  let _ : DecidableEq (TauCeti.diagonalTorus F n) := Classical.decEq _
  let _ : Fintype (TauCeti.diagonalTorus F n) := Fintype.ofFinite _
  dsimp only
  refine curtisHomSplitTorus_coeff_eq_of_whittakerFunction_sum n ψ hψ g
    (fun s ↦ (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ *
      ∑ u : upperUnitriangularGroup (Fin n) F,
        if ((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).1 = 1 ∧
            bruhatDiagTorus n g u = s then
          unipotentChar n ψ (bruhatRightUnitriangular n g u) * star (unipotentChar n ψ u)
        else 0) (fun χ ↦ ?_) t
  have hidx_ne : ((lowerTriangularGroup (Fin n) F).index : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (index_lowerTriangularGroup_pos n F).ne'
  have hw := whittakerFunction_apply n ψ χ g
  dsimp only at hw
  have hcancel : ((lowerTriangularGroup (Fin n) F).index : ℂ) /
        (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) *
        (whittakerFunction n ψ χ : GL (Fin n) F → ℂ) g =
      (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ *
        ∑ u : upperUnitriangularGroup (Fin n) F,
          (whittakerVector n ψ χ : GL (Fin n) F → ℂ) ((u : GL (Fin n) F) * g) *
            star (unipotentChar n ψ u) := by
    rw [hw]; field_simp [hidx_ne]
  rw [hcancel]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let p := (lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)
  have hp_eq : (p.2.1 : GL (Fin n) F) * TauCeti.permutationGL (k := F) p.1 *
      (p.2.2 : GL (Fin n) F) = (u : GL (Fin n) F) * g :=
    (lowerBruhatNormalFormEquiv n F).apply_symm_apply _
  have hwv : (whittakerVector n ψ χ : GL (Fin n) F → ℂ) ((u : GL (Fin n) F) * g) =
      if p.1 = 1 then
        borelChar n χ p.2.1 * unipotentChar n ψ (bruhatRightUnitriangular n g u)
      else 0 := by
    simpa only [hp_eq, bruhatRightUnitriangular_def] using
      whittakerVector_apply_normalForm n ψ χ p.1 p.2.1 p.2.2
  rw [hwv, Finset.sum_eq_single (bruhatDiagTorus n g u)]
  · by_cases hp1 : p.1 = 1
    · have hp1' : ((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).1 = 1 := hp1
      have hborel : borelChar n χ p.2.1 =
          ((torusCharOfTuple n χ (bruhatDiagTorus n g u) : ℂˣ) : ℂ) := by
        rw [borelChar_apply, bruhatDiagTorus_def, torusCharOfTuple_apply, Units.coe_prod]
      simp only [hp1, hp1', and_self, ↓reduceIte, hborel]; ring
    · have hp1' : ((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)).1 ≠ 1 := hp1
      simp [hp1, hp1']
  · exact fun s _ hs ↦ by simp [hs.symm]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Determinant support law for `curtisHomSplitTorus`: if `det t ≠ det g`, then the `t`-coefficient
of `curtisHomSplitTorus n ψ hψ (heckeCornerBasisGen n ψ g)` vanishes. -/
theorem curtisHomSplitTorus_heckeCornerBasisGen_coeff_eq_zero_of_det_ne (n : ℕ) {F : Type*}
    [Field F] [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (g : GL (Fin n) F)
    (t : TauCeti.diagonalTorus F n)
    (hdet : ((t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det ≠
      (g : Matrix (Fin n) (Fin n) F).det) :
    (curtisHomSplitTorus n ψ hψ (heckeCornerBasisGen n ψ g)).coeff t = 0 := by
  let _ : DecidableEq (TauCeti.diagonalTorus F n) := Classical.decEq _
  have hc := curtisHomSplitTorus_heckeCornerBasisGen_coeff n ψ hψ g t
  dsimp only at hc
  rw [hc, Finset.sum_eq_zero, mul_zero]
  intro u _
  refine ite_eq_right_iff.mpr fun ⟨hp1, ht⟩ ↦ False.elim ?_
  have hmul := eq_mul_of_bruhatNormalForm_fst_eq_one hp1
  let p := (lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * g)
  have hdet_eq := congrArg (fun x : GL (Fin n) F ↦ (x : Matrix (Fin n) (Fin n) F).det) hmul
  simp only [Units.val_mul, Matrix.det_mul] at hdet_eq
  rw [(UpperUnitriangularGroup.isUpperUnitriangular u).det_eq_one, one_mul,
    (UpperUnitriangularGroup.isUpperUnitriangular _).det_eq_one, mul_one] at hdet_eq
  have hb_det : ((p.2.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
      ((t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det := by
    rw [Matrix.det_of_isLowerTriangular _ (LowerTriangularGroup.isLowerTriangular p.2.1),
      ← ht, det_coe_diagonalTorus, diagonalTorusEquiv_symm_bruhatDiagTorus]
    exact Finset.prod_congr rfl fun i _ ↦ (lowerTriangularDiag_apply_val p.2.1 i).symm
  exact hdet (hb_det.symm.trans hdet_eq.symm)

/-- Determinant of the minimal-parabolic anti-diagonal representative `gAntiDiag a`. -/
theorem det_gAntiDiag {n : ℕ} {F : Type*} [CommRing F] (a : Fin n → Fˣ) :
    ((gAntiDiag a : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
      (-1 : F) ^ (n * (n - 1) / 2) * ∏ i : Fin n, (a i : F) := by
  have hw0 : (w0GL n F : Matrix (Fin n) (Fin n) F) = antiDiagMatrix n F := by
    ext i j
    rw [coe_w0GL_apply, antiDiagMatrix_apply]
    have hi := i.isLt; have hj := j.isLt
    exact if_congr (by rw [Fin.ext_iff, Fin.val_rev]; omega) rfl rfl
  rw [gAntiDiag_def, Units.val_mul, Matrix.det_mul, TauCeti.diagGL_coe, Matrix.det_diagonal,
    hw0, det_antiDiagMatrix, mul_comm]

/-- Bruhat-fiber formula for the split-torus Curtis homomorphism on the minimal-parabolic
generator `heckeCornerBasisGen n ψ (gAntiDiag a)`. -/
theorem curtisHomSplitTorus_gAntiDiag_coeff {n : ℕ} {F : Type*} [Field F] [Finite F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : Fin n → Fˣ) (t : TauCeti.diagonalTorus F n) :
    let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
    let _ : DecidableEq (TauCeti.diagonalTorus F n) := Classical.decEq _
    (curtisHomSplitTorus n ψ hψ (heckeCornerBasisGen n ψ (gAntiDiag a))).coeff t =
      (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ *
        ∑ u : upperUnitriangularGroup (Fin n) F,
          if ((lowerBruhatNormalFormEquiv n F).symm ((u : GL (Fin n) F) * gAntiDiag a)).1 = 1 ∧
              bruhatDiagTorus n (gAntiDiag a) u = t then
            unipotentChar n ψ (bruhatRightUnitriangular n (gAntiDiag a) u) *
              star (unipotentChar n ψ u)
          else 0 :=
  curtisHomSplitTorus_heckeCornerBasisGen_coeff n ψ hψ (gAntiDiag a) t

/-- Determinant support condition for `curtisHomSplitTorus` on `gAntiDiag a`: the `t`-coefficient
vanishes whenever `det t` differs from `(-1) ^ (n * (n - 1) / 2) * ∏ i, a i`. -/
theorem curtisHomSplitTorus_gAntiDiag_coeff_eq_zero_of_det_ne {n : ℕ} {F : Type*} [Field F]
    [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : Fin n → Fˣ) (t : TauCeti.diagonalTorus F n)
    (hdet : ((t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det ≠
      (-1 : F) ^ (n * (n - 1) / 2) * ∏ i : Fin n, (a i : F)) :
    (curtisHomSplitTorus n ψ hψ (heckeCornerBasisGen n ψ (gAntiDiag a))).coeff t = 0 :=
  curtisHomSplitTorus_heckeCornerBasisGen_coeff_eq_zero_of_det_ne n ψ hψ (gAntiDiag a) t
    (by rwa [det_gAntiDiag])

private def upperUnitriangularFinTwoEquiv (F : Type*) [CommRing F] :
    F ≃ upperUnitriangularGroup (Fin 2) F where
  toFun x := ⟨TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) x,
    transvectionUnit_mem_upperUnitriangularGroup (by decide : (0 : Fin 2) < 1) x⟩
  invFun u := ((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1
  left_inv x := by simp [TauCeti.coe_transvectionUnit, Matrix.transvection]
  right_inv u := by
    apply Subtype.ext; apply Units.ext; ext i j
    have hu := UpperUnitriangularGroup.isUpperUnitriangular u
    fin_cases i <;> fin_cases j
    · simp [TauCeti.coe_transvectionUnit, Matrix.transvection]
    · simp [TauCeti.coe_transvectionUnit, Matrix.transvection]
    · simpa [TauCeti.coe_transvectionUnit, Matrix.transvection] using
        (hu.isUpperTriangular (by decide : (0 : Fin 2) < 1)).symm
    · simp [TauCeti.coe_transvectionUnit, Matrix.transvection]

/-- Explicit `n = 2` minimal-parabolic Curtis formula: for `a : Fin 2 → Fˣ` and
`t : TauCeti.diagonalTorus F 2` with diagonal entries `d = (diagonalTorusEquiv F 2).symm t`, the
`t`-coefficient of `curtisHomSplitTorus 2 ψ hψ (heckeCornerBasisGen 2 ψ (gAntiDiag a))` equals
`(|F| : ℂ)⁻¹ * ψ (a₀ / d₀ - d₀ / a₁)` if `det t = -(a₀ * a₁)`, and `0` otherwise. -/
theorem curtisHomSplitTorus_gAntiDiag_finTwo {F : Type*} [Field F] [Finite F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : Fin 2 → Fˣ) (t : TauCeti.diagonalTorus F 2) :
    let _ : DecidableEq F := Classical.decEq F
    let d := (TauCeti.diagonalTorusEquiv F 2).symm t
    (curtisHomSplitTorus 2 ψ hψ (heckeCornerBasisGen 2 ψ (gAntiDiag a))).coeff t =
      if ((t : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = -((a 0 : F) * (a 1 : F)) then
        (Nat.card F : ℂ)⁻¹ * ψ ((a 0 : F) / (d 0 : F) - (d 0 : F) / (a 1 : F))
      else 0 := by
  let _ : DecidableEq F := Classical.decEq F
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype (upperUnitriangularGroup (Fin 2) F) := Fintype.ofFinite _
  let _ : DecidableEq (TauCeti.diagonalTorus F 2) := Classical.decEq _
  let d := (TauCeti.diagonalTorusEquiv F 2).symm t
  dsimp only
  by_cases hdet : ((t : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = -((a 0 : F) * (a 1 : F))
  · simp only [hdet, ↓reduceIte]
    have hdet' : (d 0 : F) * (d 1 : F) = -((a 0 : F) * (a 1 : F)) := by
      simpa [det_coe_diagonalTorus, Fin.prod_univ_two, d] using hdet
    have hc := curtisHomSplitTorus_gAntiDiag_coeff ψ hψ a t
    dsimp only at hc
    rw [hc, natCard_upperUnitriangularGroup, show 2 * (2 - 1) / 2 = 1 by decide, pow_one,
      ← Fintype.sum_equiv (upperUnitriangularFinTwoEquiv F) _ _ (fun _ ↦ rfl)]
    let x₀ : F := (d 0 : F) / (a 1 : F)
    have ha0 : (a 0 : F) ≠ 0 := Units.ne_zero (a 0)
    have ha1 : (a 1 : F) ≠ 0 := Units.ne_zero (a 1)
    have hd0 : (d 0 : F) ≠ 0 := Units.ne_zero (d 0)
    have hlu : ∀ {x : F}, x ≠ 0 →
        ((lowerBruhatNormalFormEquiv 2 F).symm
            (((upperUnitriangularFinTwoEquiv F x : upperUnitriangularGroup (Fin 2) F) :
              GL (Fin 2) F) * gAntiDiag a)).1 = 1 ∧
          (∀ i : Fin 2,
            (((TauCeti.diagonalTorusEquiv F 2).symm
              (bruhatDiagTorus 2 (gAntiDiag a) (upperUnitriangularFinTwoEquiv F x)) i : Fˣ) : F) =
              !![x * (a 1 : F), 0; (a 1 : F), -(a 0 : F) / x] i i) ∧
          ((bruhatRightUnitriangular 2 (gAntiDiag a) (upperUnitriangularFinTwoEquiv F x) :
              GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
            !![1, (a 0 : F) / (x * (a 1 : F)); 0, 1] := fun {x} hx ↦ by
      refine bruhatNormalForm_of_matrix_lu (fun i j hij ↦ ?_) (fun i ↦ ?_) ?_ ?_
      · have hij' : (i : ℕ) < (j : ℕ) := OrderDual.toDual_lt_toDual.mp hij
        fin_cases i <;> fin_cases j <;> simp_all
      · fin_cases i
        · exact mul_ne_zero hx ha1
        · exact div_ne_zero (neg_ne_zero.mpr ha0) hx
      · rw [Matrix.isUpperUnitriangular_def]
        refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> simp⟩
        have hij' : (j : ℕ) < (i : ℕ) := hij
        fin_cases i <;> fin_cases j <;> simp_all
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [upperUnitriangularFinTwoEquiv, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
            TauCeti.coe_transvectionUnit, Matrix.transvection, coe_gAntiDiag_apply] <;>
          field_simp [hx, ha1]; ring
    rw [Finset.sum_eq_single x₀]
    · obtain ⟨hp1, hdiag, hU⟩ := hlu (x := x₀) (div_ne_zero hd0 ha1)
      have ht_eq : bruhatDiagTorus 2 (gAntiDiag a) (upperUnitriangularFinTwoEquiv F x₀) = t := by
        apply (TauCeti.diagonalTorusEquiv F 2).symm.injective
        funext i; apply Units.ext; fin_cases i
        · simpa [d, x₀, ha1] using hdiag 0
        · have hd1 : -(a 0 : F) / x₀ = (d 1 : F) := by
            have h1 : -(a 0 : F) / ((d 0 : F) / (a 1 : F)) =
                (-((a 0 : F) * (a 1 : F))) / (d 0 : F) := by field_simp [hd0, ha1]
            rw [show x₀ = (d 0 : F) / (a 1 : F) from rfl, h1, ← hdet', mul_div_cancel_left₀ _ hd0]
          simpa [d, hd1] using hdiag 1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp1, ht_eq⟩ h]
      congr 1
      have hcharR : unipotentChar 2 ψ
          (bruhatRightUnitriangular 2 (gAntiDiag a) (upperUnitriangularFinTwoEquiv F x₀)) =
          ψ ((a 0 : F) / (d 0 : F)) := by
        rw [unipotentChar_apply, Fin.sum_univ_one]
        change ψ (((bruhatRightUnitriangular 2 (gAntiDiag a)
          (upperUnitriangularFinTwoEquiv F x₀) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
          0 1) = _
        rw [hU]; dsimp only [x₀]; simp [div_mul_cancel₀ (d 0 : F) ha1]
      have hcharL : star (unipotentChar 2 ψ (upperUnitriangularFinTwoEquiv F x₀)) =
          ψ (-((d 0 : F) / (a 1 : F))) := by
        rw [star_unipotentChar, unipotentChar_apply, Fin.sum_univ_one]
        change (ψ (((upperUnitriangularFinTwoEquiv F x₀ : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) 0 1))⁻¹ = _
        rw [← AddChar.map_neg_eq_inv]
        simp [upperUnitriangularFinTwoEquiv, TauCeti.coe_transvectionUnit, Matrix.transvection, x₀]
      rw [hcharR, hcharL, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
    · intro x _ hx_ne
      refine ite_eq_right_iff.mpr fun ⟨hp1, ht_eq⟩ ↦ False.elim ?_
      by_cases hx0 : x = 0
      · subst hx0
        have hmul := eq_mul_of_bruhatNormalForm_fst_eq_one hp1
        let p := (lowerBruhatNormalFormEquiv 2 F).symm
          (((upperUnitriangularFinTwoEquiv F 0 : upperUnitriangularGroup (Fin 2) F) :
            GL (Fin 2) F) * gAntiDiag a)
        have h00 := congrFun (congrFun (congrArg (fun m : GL (Fin 2) F ↦
          (m : Matrix (Fin 2) (Fin 2) F)) hmul) 0) 0
        have hlhs : ((((upperUnitriangularFinTwoEquiv F 0 : upperUnitriangularGroup (Fin 2) F) :
            GL (Fin 2) F) * gAntiDiag a : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := by
          simp [upperUnitriangularFinTwoEquiv, coe_gAntiDiag_apply]
        have hrhs : (((p.2.1 : GL (Fin 2) F) *
            (bruhatRightUnitriangular 2 (gAntiDiag a) (upperUnitriangularFinTwoEquiv F 0) :
              GL (Fin 2) F) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 =
            ((lowerTriangularDiag p.2.1 0 : Fˣ) : F) := by
          rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
            (UpperUnitriangularGroup.isUpperUnitriangular _).apply_diag 0, mul_one,
            LowerTriangularGroup.isLowerTriangular p.2.1
              (OrderDual.toDual_lt_toDual.mpr (by decide : (0 : Fin 2) < 1)),
            zero_mul, add_zero, lowerTriangularDiag_apply_val]
        exact Units.ne_zero (lowerTriangularDiag p.2.1 0)
          (hrhs.symm.trans (h00.symm.trans hlhs))
      · have h0 := (hlu hx0).2.1 0
        rw [ht_eq] at h0
        have hd0_eq : x * (a 1 : F) = (d 0 : F) := by simpa [d] using h0.symm
        exact hx_ne (by rw [show x₀ = (d 0 : F) / (a 1 : F) from rfl, ← hd0_eq,
          mul_div_cancel_right₀ _ ha1])
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · simp only [hdet, ↓reduceIte]
    exact curtisHomSplitTorus_gAntiDiag_coeff_eq_zero_of_det_ne ψ hψ a t
      (by simpa [show 2 * (2 - 1) / 2 = 1 by decide, Fin.prod_univ_two] using hdet)

/-- Non-vanishing criterion for `n = 2` minimal-parabolic Curtis coefficients: the `t`-coefficient
of `curtisHomSplitTorus 2 ψ hψ (heckeCornerBasisGen 2 ψ (gAntiDiag a))` is nonzero if and only if
`det t = -(a₀ * a₁)`. -/
theorem curtisHomSplitTorus_gAntiDiag_finTwo_ne_zero_iff {F : Type*} [Field F] [Finite F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : Fin 2 → Fˣ) (t : TauCeti.diagonalTorus F 2) :
    (curtisHomSplitTorus 2 ψ hψ (heckeCornerBasisGen 2 ψ (gAntiDiag a))).coeff t ≠ 0 ↔
      ((t : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = -((a 0 : F) * (a 1 : F)) := by
  have hf := curtisHomSplitTorus_gAntiDiag_finTwo ψ hψ a t
  dsimp only at hf; rw [hf]
  split_ifs with hdet
  · simp only [iff_true, hdet]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
      (ψ.val_isUnit _).ne_zero
  · simp [hdet]

end BruhatFiberCurtis

/-! ### 2. Finite-Field Counterexamples over `ZMod 3` -/

section ZMod3Counterexamples

private lemma ite_pos_any {α : Type*} {c : Prop} {inst : Decidable c} (hc : c) (a b : α) :
    @ite α c inst a b = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hc h

private lemma ite_neg_any {α : Type*} {c : Prop} {inst : Decidable c} (hc : ¬ c) (a b : α) :
    @ite α c inst a b = b := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

private lemma zmodThree_cases (P : ZMod 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (x : ZMod 3) : P x := by
  fin_cases x
  · exact h0
  · exact h1
  · exact h2

private lemma zmodThree_inv_eq_self (x : ZMod 3) : x⁻¹ = x := by
  have h22 : (2 : ZMod 3) * 2 = 1 := by decide
  exact zmodThree_cases (fun y ↦ y⁻¹ = y) inv_zero inv_one (inv_eq_of_mul_eq_one_right h22) x

private lemma zmodThree_div_eq_mul (x y : ZMod 3) : x / y = x * y := by
  rw [div_eq_mul_inv, zmodThree_inv_eq_self]

private lemma addChar_zmodThree_identities (ψ : AddChar (ZMod 3) ℂ) (hψ : ψ ≠ 1) :
    ψ 0 = 1 ∧ ψ 1 + ψ 2 = -1 ∧ ψ 1 ≠ ψ 2 := by
  have h0 : ψ 0 = 1 := AddChar.map_zero_eq_one ψ
  have h2 : ψ 2 = ψ 1 * ψ 1 := by
    rw [show (2 : ZMod 3) = 1 + 1 by decide, AddChar.map_add_eq_mul]
  have h3 : ψ 1 * ψ 2 = 1 := by
    rw [← AddChar.map_add_eq_mul, show (1 : ZMod 3) + 2 = 0 by decide, h0]
  have h1_ne : ψ 1 ≠ 1 := fun h1 ↦ hψ <| by
    ext x
    exact zmodThree_cases (fun y ↦ ψ y = (1 : AddChar (ZMod 3) ℂ) y) h0 h1
      (by rw [h2, h1, mul_one]; rfl) x
  have hsum0 : (ψ 1 - 1) * (1 + ψ 1 + ψ 2) = 0 := by
    calc (ψ 1 - 1) * (1 + ψ 1 + ψ 2)
        = ψ 1 + ψ 1 * ψ 1 + ψ 1 * ψ 2 - 1 - ψ 1 - ψ 2 := by ring
      _ = 0 := by rw [← h2, h3]; ring
  have h12 : ψ 1 + ψ 2 = -1 := by
    linear_combination (mul_eq_zero.mp hsum0).resolve_left (sub_ne_zero.mpr h1_ne)
  refine ⟨h0, h12, fun heq ↦ ?_⟩
  have hval : ψ 1 = -1 / 2 := by linear_combination (heq ▸ h12 : ψ 1 + ψ 1 = -1) / 2
  have hsq : (-1 / 2 : ℂ) = (-1 / 2 : ℂ) * (-1 / 2 : ℂ) := by
    calc (-1 / 2 : ℂ) = ψ 2 := by rw [← heq, hval]
      _ = (-1 / 2) * (-1 / 2) := by rw [h2, hval]
  norm_num at hsq

private lemma eval_sum_ite_addChar_zmodThree {α : Type*} [Fintype α] {ψ : AddChar (ZMod 3) ℂ}
    (hψ : ψ ≠ 1) (b : α → Bool) (φ : α → ZMod 3) {c₀ c₁ : ℕ}
    (h0 : (Finset.univ.filter fun a ↦ (b a && decide (φ a = 0)) = true).card = c₀)
    (h1 : (Finset.univ.filter fun a ↦ (b a && decide (φ a = 1)) = true).card = c₁)
    (h2 : (Finset.univ.filter fun a ↦ (b a && decide (φ a = 2)) = true).card = c₁) :
    (∑ a : α, if b a = true then ψ (φ a) else 0) = (c₀ : ℂ) - (c₁ : ℂ) := by
  obtain ⟨hψ0, hψ12, _⟩ := addChar_zmodThree_identities ψ hψ
  have hne : (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 ∧
      (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by decide
  have hexp : ∀ a : α, (if b a = true then ψ (φ a) else 0) =
      (if (b a && decide (φ a = 0)) = true then (1 : ℂ) else 0) * ψ 0 +
      (if (b a && decide (φ a = 1)) = true then (1 : ℂ) else 0) * ψ 1 +
      (if (b a && decide (φ a = 2)) = true then (1 : ℂ) else 0) * ψ 2 := fun a ↦ by
    cases hb : b a <;>
      exact zmodThree_cases (fun x ↦ (if _ = true then ψ x else 0) =
        (if (_ && decide (x = 0)) = true then (1 : ℂ) else 0) * ψ 0 +
        (if (_ && decide (x = 1)) = true then (1 : ℂ) else 0) * ψ 1 +
        (if (_ && decide (x = 2)) = true then (1 : ℂ) else 0) * ψ 2)
        (by simp [hne]) (by simp [hne]) (by simp [hne]) (φ a)
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole, h0, h1, h2, hψ0]
  linear_combination (c₁ : ℂ) * hψ12

/-- Over `ZMod 3`, for the constant-`1` function `f₀` in `principalSeriesSpace 3 1`, the normalized
Hermitian inner product `gelfandGraevInner 3 f₀ f₀` equals `1`, whereas the unsliced sum over all
`(u, w) ∈ U_3(ZMod 3) × S_3` divided by `[GL_3(ZMod 3) : B_3^-(ZMod 3)]` equals `81 / 26`. -/
theorem counterexample_bruhat_inner_sum_finThree_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fintype (upperUnitriangularGroup (Fin 3) (ZMod 3)) := Fintype.ofFinite _
    let f₀ : principalSeriesSpace 3 (1 : Fin 3 → (ZMod 3)ˣ →* ℂˣ) :=
      ⟨fun _ ↦ 1, fun b _ ↦ by simp [borelChar_apply]⟩
    let unslicedSum : ℂ := ((lowerTriangularGroup (Fin 3) (ZMod 3)).index : ℂ)⁻¹ *
      (∑ u : upperUnitriangularGroup (Fin 3) (ZMod 3), ∑ w : Equiv.Perm (Fin 3),
        (f₀ : GL (Fin 3) (ZMod 3) → ℂ)
          (TauCeti.permutationGL (k := ZMod 3) w * (u : GL (Fin 3) (ZMod 3))) *
          star ((f₀ : GL (Fin 3) (ZMod 3) → ℂ)
            (TauCeti.permutationGL (k := ZMod 3) w * (u : GL (Fin 3) (ZMod 3)))))
    gelfandGraevInner 3 (f₀ : GL (Fin 3) (ZMod 3) → ℂ) (f₀ : GL (Fin 3) (ZMod 3) → ℂ) = 1 ∧
      unslicedSum = 81 / 26 ∧
      gelfandGraevInner 3 (f₀ : GL (Fin 3) (ZMod 3) → ℂ) (f₀ : GL (Fin 3) (ZMod 3) → ℂ) ≠
        unslicedSum := by
  let _ : Fintype (upperUnitriangularGroup (Fin 3) (ZMod 3)) := Fintype.ofFinite _
  let f₀ : principalSeriesSpace 3 (1 : Fin 3 → (ZMod 3)ˣ →* ℂˣ) :=
    ⟨fun _ ↦ 1, fun b _ ↦ by simp [borelChar_apply]⟩
  have hlhs : gelfandGraevInner 3 (f₀ : GL (Fin 3) (ZMod 3) → ℂ)
      (f₀ : GL (Fin 3) (ZMod 3) → ℂ) = 1 := by
    rw [gelfandGraevInner_def]
    simp only [f₀, star_one, mul_one, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hrhs : ((lowerTriangularGroup (Fin 3) (ZMod 3)).index : ℂ)⁻¹ *
      (∑ u : upperUnitriangularGroup (Fin 3) (ZMod 3), ∑ w : Equiv.Perm (Fin 3),
        (f₀ : GL (Fin 3) (ZMod 3) → ℂ)
          (TauCeti.permutationGL (k := ZMod 3) w * (u : GL (Fin 3) (ZMod 3))) *
          star ((f₀ : GL (Fin 3) (ZMod 3) → ℂ)
            (TauCeti.permutationGL (k := ZMod 3) w * (u : GL (Fin 3) (ZMod 3))))) =
      81 / 26 := by
    have hperm : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    simp only [f₀, star_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hperm]
    rw [← Nat.card_eq_fintype_card, index_lowerTriangularGroup_finThree_zmodThree,
      natCard_upperUnitriangularGroup, Nat.card_zmod]; norm_num
  exact ⟨hlhs, hrhs, by dsimp only; rw [hlhs, hrhs]; norm_num⟩

/-- The identity element of `GL (Fin n) F` lies in the support of the unipotent Hecke algebra. -/
theorem isUnipotentHeckeSupported_one (n : ℕ) {F : Type*} [Field F] (ψ : AddChar F ℂ) :
    IsUnipotentHeckeSupported n ψ 1 :=
  fun k _ ↦ congrArg (unipotentChar n ψ) (Subtype.ext (by simp))

/-- Every minimal-parabolic anti-diagonal representative `gAntiDiag a` lies in the support of the
unipotent Hecke algebra. -/
theorem isUnipotentHeckeSupported_gAntiDiag {n : ℕ} {F : Type*} [Field F] (ψ : AddChar F ℂ)
    (a : Fin n → Fˣ) : IsUnipotentHeckeSupported n ψ (gAntiDiag a) := by
  intro k hk
  have hdiag_conj : ∀ i j,
      (((TauCeti.diagGL a)⁻¹ * (k : GL (Fin n) F) * TauCeti.diagGL a : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) i j =
        ((a⁻¹ i : Fˣ) : F) * ((k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j *
          ((a j : Fˣ) : F) := fun i j ↦ by
    rw [← map_inv (TauCeti.diagGL (ι := Fin n) (k := F)) a, Units.val_mul, Units.val_mul,
      TauCeti.diagGL_coe, TauCeti.diagGL_coe, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hup : (TauCeti.diagGL a)⁻¹ * (k : GL (Fin n) F) * TauCeti.diagGL a ∈
      TauCeti.upperTriangularGroup (Fin n) F := by
    rw [TauCeti.UpperTriangularGroup.mem_iff]; intro i j hij
    rw [hdiag_conj, (UpperUnitriangularGroup.isUpperUnitriangular k).isUpperTriangular hij,
      mul_zero, zero_mul]
  have hlow : (TauCeti.diagGL a)⁻¹ * (k : GL (Fin n) F) * TauCeti.diagGL a ∈
      lowerUnitriangularGroup (Fin n) F := by
    rw [← w0GL_conj_mem_upperUnitriangularGroup_iff n F,
      show (w0GL n F)⁻¹ * ((TauCeti.diagGL a)⁻¹ * (k : GL (Fin n) F) * TauCeti.diagGL a) *
        w0GL n F = (gAntiDiag a)⁻¹ * (k : GL (Fin n) F) * gAntiDiag a by
        rw [gAntiDiag_def]; group]
    exact hk
  have hbot : (TauCeti.diagGL a)⁻¹ * (k : GL (Fin n) F) * TauCeti.diagGL a ∈
      lowerUnitriangularGroup (Fin n) F ⊓ TauCeti.upperTriangularGroup (Fin n) F := ⟨hlow, hup⟩
  rw [lowerUnitriangularGroup_inf_upperTriangularGroup_eq_bot, Subgroup.mem_bot] at hbot
  have hk1 : (k : GL (Fin n) F) = 1 := by
    calc (k : GL (Fin n) F) = TauCeti.diagGL a *
          ((TauCeti.diagGL a)⁻¹ * (k : GL (Fin n) F) * TauCeti.diagGL a) *
          (TauCeti.diagGL a)⁻¹ := by group
      _ = 1 := by rw [hbot]; group
  exact congrArg (unipotentChar n ψ) (Subtype.ext (by simp [hk1]))

private lemma doubleCosetIndex_one (n : ℕ) {F : Type*} [CommRing F] :
    doubleCosetIndex (1 : GL (Fin n) F) = 1 := by
  let U := TauCeti.upperUnitriangularGroup (Fin n) F
  have htop : (U.map (MulAut.conj (1 : GL (Fin n) F)).toMonoidHom).subgroupOf U = ⊤ := by
    rw [eq_top_iff]; intro u _; rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact ⟨u.1, u.2, by simp⟩
  have _ : Subsingleton (U ⧸ (⊤ : Subgroup U)) :=
    ⟨Quotient.ind₂ fun _ _ ↦ QuotientGroup.eq.mpr trivial⟩
  rw [doubleCosetIndex_def, show ((U.map (MulAut.conj (1 : GL (Fin n) F)).toMonoidHom).subgroupOf
    U) = ⊤ from htop]
  exact Nat.card_of_subsingleton (QuotientGroup.mk 1)

/-- Over `ZMod 3` with `n = 2` and `ψ = zmod3NontrivialAddChar`, evaluating
`heckeCornerAlgEquivUnipotentHecke` on `heckeCornerBasisGen 2 ψ 1` at `1` gives `1 / 3` rather than
`|U_2|^2 • C_1(1) = 9`, and comparing `g = 1` (coefficient `1 / 3`) with `g = w0GL 2 (ZMod 3)`
(coefficient `1 / 9`) rules out any `g`-independent double-coset scaling factor. -/
theorem counterexample_hecke_corner_scale_finTwo_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let ψ := zmod3NontrivialAddChar
    let hψ := zmod3NontrivialAddChar_ne_one
    let h1 := isUnipotentHeckeSupported_one 2 (F := ZMod 3) ψ
    let hw0 : IsUnipotentHeckeSupported 2 ψ (w0GL 2 (ZMod 3)) := by
      simpa [gAntiDiag_def] using
        isUnipotentHeckeSupported_gAntiDiag (n := 2) ψ (1 : Fin 2 → (ZMod 3)ˣ)
    (heckeCornerAlgEquivUnipotentHecke 2 ψ hψ (heckeCornerBasisGen 2 ψ 1)) 1 = 1 / 3 ∧
      (Nat.card (upperUnitriangularGroup (Fin 2) (ZMod 3)) : ℂ) ^ 2 *
          doubleCosetIndicator 2 ψ 1 h1 1 = 9 ∧
      heckeCornerAlgEquivUnipotentHecke 2 ψ hψ (heckeCornerBasisGen 2 ψ 1) ≠
        (Nat.card (upperUnitriangularGroup (Fin 2) (ZMod 3)) : ℂ) ^ 2 •
          doubleCosetIndicator 2 ψ 1 h1 ∧
      (heckeCornerBasisGen 2 ψ (1 : GL (Fin 2) (ZMod 3))).1.coeff 1 = 1 / 3 ∧
      (heckeCornerBasisGen 2 ψ (w0GL 2 (ZMod 3))).1.coeff (w0GL 2 (ZMod 3)) = 1 / 9 ∧
      ¬ ∃ c : ℂ,
        heckeCornerOpAlgEquivUnipotentHecke 2 ψ
            (MulOpposite.op (heckeCornerBasisGen 2 ψ (1 : GL (Fin 2) (ZMod 3)))) =
          c • doubleCosetIndicator 2 ψ (1 : GL (Fin 2) (ZMod 3))⁻¹
            ((isUnipotentHeckeSupported_inv_iff 2 ψ 1).mpr h1) ∧
        heckeCornerOpAlgEquivUnipotentHecke 2 ψ
            (MulOpposite.op (heckeCornerBasisGen 2 ψ (w0GL 2 (ZMod 3)))) =
          c • doubleCosetIndicator 2 ψ (w0GL 2 (ZMod 3))⁻¹
            ((isUnipotentHeckeSupported_inv_iff 2 ψ (w0GL 2 (ZMod 3))).mpr hw0) := by
  let ψ := zmod3NontrivialAddChar
  let hψ := zmod3NontrivialAddChar_ne_one
  let h1 := isUnipotentHeckeSupported_one 2 (F := ZMod 3) ψ
  let hw0 : IsUnipotentHeckeSupported 2 ψ (w0GL 2 (ZMod 3)) := by
    simpa [gAntiDiag_def] using
      isUnipotentHeckeSupported_gAntiDiag (n := 2) ψ (1 : Fin 2 → (ZMod 3)ˣ)
  have hcardU : Nat.card (upperUnitriangularGroup (Fin 2) (ZMod 3)) = 3 := by
    rw [natCard_upperUnitriangularGroup, Nat.card_zmod]; decide
  have hc1 : (heckeCornerBasisGen 2 ψ (1 : GL (Fin 2) (ZMod 3))).1.coeff 1 = 1 / 3 := by
    rw [heckeCornerBasisGen_val, coeff_ePsi_mul_single_mul_ePsi_self_of_supported 2 ψ h1,
      hcardU, doubleCosetIndex_one]; norm_num
  have hcw0 : (heckeCornerBasisGen 2 ψ (w0GL 2 (ZMod 3))).1.coeff (w0GL 2 (ZMod 3)) = 1 / 9 := by
    have hind : doubleCosetIndex (w0GL 2 (ZMod 3)) = 3 := by
      rw [show w0GL 2 (ZMod 3) = gAntiDiag (1 : Fin 2 → (ZMod 3)ˣ) by simp [gAntiDiag_def],
        doubleCosetIndex_gAntiDiag_eq_pow, Nat.card_zmod]; decide
    rw [heckeCornerBasisGen_val, coeff_ePsi_mul_single_mul_ePsi_self_of_supported 2 ψ hw0,
      hcardU, hind]; norm_num
  have hev1 : (heckeCornerAlgEquivUnipotentHecke 2 ψ hψ (heckeCornerBasisGen 2 ψ 1)) 1 =
      1 / 3 := by rw [heckeCornerAlgEquivUnipotentHecke_apply, inv_one, hc1]
  have hrhs1 : (Nat.card (upperUnitriangularGroup (Fin 2) (ZMod 3)) : ℂ) ^ 2 *
      doubleCosetIndicator 2 ψ 1 h1 1 = 9 := by
    rw [hcardU, doubleCosetIndicator_apply_self]; norm_num
  refine ⟨hev1, hrhs1, fun heq ↦ ?_, hc1, hcw0, ?_⟩
  · have hval := congrArg (fun f : UnipotentHecke 2 ψ ↦ f 1) heq
    rw [hev1, UnipotentHecke.smul_apply, hrhs1] at hval; norm_num at hval
  · rintro ⟨c, h_one, h_w0⟩
    have hv1 := congrArg (fun f : UnipotentHecke 2 ψ ↦ f (1 : GL (Fin 2) (ZMod 3))⁻¹) h_one
    have hvw0 := congrArg (fun f : UnipotentHecke 2 ψ ↦ f (w0GL 2 (ZMod 3))⁻¹) h_w0
    rw [heckeCornerOpAlgEquivUnipotentHecke_apply, MulOpposite.unop_op, inv_inv,
      UnipotentHecke.smul_apply, doubleCosetIndicator_apply_self, mul_one, hc1] at hv1
    rw [heckeCornerOpAlgEquivUnipotentHecke_apply, MulOpposite.unop_op, inv_inv,
      UnipotentHecke.smul_apply, doubleCosetIndicator_apply_self, mul_one, hcw0, ← hv1] at hvw0
    norm_num at hvw0

private def zmodThreeUnitTwo : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩

private def zmodThreeUnitsEquiv : Bool ≃ (ZMod 3)ˣ where
  toFun b := if b then zmodThreeUnitTwo else 1
  invFun u := decide ((u : ZMod 3) = 2)
  left_inv b := by cases b <;> decide
  right_inv u := by
    apply Units.ext
    exact zmodThree_cases (fun x ↦ (u : ZMod 3) = x →
        (((if decide (x = 2) then zmodThreeUnitTwo else 1 : (ZMod 3)ˣ) : ZMod 3) = x))
      (fun h0 ↦ absurd h0 u.ne_zero) (fun _ ↦ by decide) (fun _ ↦ by decide) (u : ZMod 3) rfl

private lemma whittakerFunction_one_eq_sum_curtis (n : ℕ) {F : Type*} [Field F] [Finite F]
    [Fintype (TauCeti.diagonalTorus F n)] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (g : GL (Fin n) F) :
    (whittakerFunction n ψ 1 : GL (Fin n) F → ℂ) g =
      (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) /
        ((lowerTriangularGroup (Fin n) F).index : ℂ) *
        ∑ s : TauCeti.diagonalTorus F n,
          (curtisHomSplitTorus n ψ hψ (heckeCornerBasisGen n ψ g)).coeff s := by
  have h1 := curtisTorusCharAlgHom_heckeCornerBasisGen n ψ hψ (torusCharOfTuple n 1) g
  rw [← torusAlgChar_curtisHomSplitTorus, torusAlgChar_apply,
    tupleOfTorusChar_torusCharOfTuple] at h1
  have htriv : ∀ s : TauCeti.diagonalTorus F n, ((torusCharOfTuple n 1 s : ℂˣ) : ℂ) = 1 :=
    fun s ↦ by
      rw [← (TauCeti.diagonalTorusEquiv F n).apply_symm_apply s, torusCharOfTuple_apply]; simp
  simp_rw [htriv, mul_one] at h1
  have hidx_ne : ((lowerTriangularGroup (Fin n) F).index : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (index_lowerTriangularGroup_pos n F).ne'
  have hcard_ne : (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp [hidx_ne, hcard_ne] at h1 ⊢
  linear_combination -h1

private def upperUnitriangularFinThreeMatrix {F : Type*} [CommRing F] (p : F × F × F) :
    Matrix (Fin 3) (Fin 3) F := !![1, p.1, p.2.2; 0, 1, p.2.1; 0, 0, 1]

private lemma isUpperUnitriangular_finThreeMatrix {F : Type*} [CommRing F] (p : F × F × F) :
    (upperUnitriangularFinThreeMatrix p).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> simp [upperUnitriangularFinThreeMatrix]⟩
  have hij' : (j : ℕ) < (i : ℕ) := hij
  fin_cases i <;> fin_cases j <;> simp_all [upperUnitriangularFinThreeMatrix]

private noncomputable def upperUnitriangularFinThreeEquiv (F : Type*) [CommRing F] :
    (F × F × F) ≃ upperUnitriangularGroup (Fin 3) F where
  toFun p := ⟨(isUpperUnitriangular_finThreeMatrix p).toGL,
    TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _⟩
  invFun u := (((u : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 1,
    ((u : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 2,
    ((u : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 0 2)
  left_inv p := by
    ext <;> simp [Matrix.IsUpperUnitriangular.coe_toGL, upperUnitriangularFinThreeMatrix]
  right_inv u := by
    apply Subtype.ext; apply Units.ext; rw [Matrix.IsUpperUnitriangular.coe_toGL]; ext i j
    have hu := UpperUnitriangularGroup.isUpperUnitriangular u
    fin_cases i <;> fin_cases j
    · simp [upperUnitriangularFinThreeMatrix]
    · simp [upperUnitriangularFinThreeMatrix]
    · simp [upperUnitriangularFinThreeMatrix]
    · simpa [upperUnitriangularFinThreeMatrix] using
        (hu.isUpperTriangular (by decide : (0 : Fin 3) < 1)).symm
    · simp [upperUnitriangularFinThreeMatrix]
    · simp [upperUnitriangularFinThreeMatrix]
    · simpa [upperUnitriangularFinThreeMatrix] using
        (hu.isUpperTriangular (by decide : (0 : Fin 3) < 2)).symm
    · simpa [upperUnitriangularFinThreeMatrix] using
        (hu.isUpperTriangular (by decide : (1 : Fin 3) < 2)).symm
    · simp [upperUnitriangularFinThreeMatrix]

private def isBigCellFinThree (p : ZMod 3 × ZMod 3 × ZMod 3) : Bool :=
  decide (p.2.2 ≠ 0) && decide (p.2.2 - p.1 * p.2.1 ≠ 0)

private def isDiagFiberFinThree (d₀ d₁ d₂ : ZMod 3) (p : ZMod 3 × ZMod 3 × ZMod 3) : Bool :=
  isBigCellFinThree p && decide (p.2.2 = d₀) &&
    decide ((p.2.2 - p.1 * p.2.1) * p.2.2 = d₁) && decide (-(p.2.2 - p.1 * p.2.1) = d₂)

private def bigCellPhaseFinThree (p : ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 :=
  p.1 * p.2.2 - p.2.1 * (p.2.2 - p.1 * p.2.1) - (p.1 + p.2.1)

private lemma curtisCoeff_gAntiDiag_one_finThree_zmodThree (ψ : AddChar (ZMod 3) ℂ) (hψ : ψ ≠ 1)
    (d : Fin 3 → (ZMod 3)ˣ) :
    (curtisHomSplitTorus 3 ψ hψ (heckeCornerBasisGen 3 ψ
        (gAntiDiag (1 : Fin 3 → (ZMod 3)ˣ)))).coeff
        (TauCeti.diagonalTorusEquiv (ZMod 3) 3 d) =
      (27 : ℂ)⁻¹ * ∑ p : ZMod 3 × ZMod 3 × ZMod 3,
        if isDiagFiberFinThree (d 0 : ZMod 3) (d 1 : ZMod 3) (d 2 : ZMod 3) p = true then
          ψ (bigCellPhaseFinThree p)
        else 0 := by
  have hc := curtisHomSplitTorus_gAntiDiag_coeff ψ hψ (1 : Fin 3 → (ZMod 3)ˣ)
    (TauCeti.diagonalTorusEquiv (ZMod 3) 3 d)
  dsimp only at hc
  set g := gAntiDiag (1 : Fin 3 → (ZMod 3)ˣ)
  have hcardU : Nat.card (upperUnitriangularGroup (Fin 3) (ZMod 3)) = 27 := by
    rw [natCard_upperUnitriangularGroup, Nat.card_zmod]; decide
  rw [hc, hcardU, Nat.cast_ofNat]
  congr 1
  rw [← @Fintype.sum_equiv (ZMod 3 × ZMod 3 × ZMod 3) (upperUnitriangularGroup (Fin 3) (ZMod 3))
    ℂ _ (Fintype.ofFinite _) _ (upperUnitriangularFinThreeEquiv (ZMod 3)) _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun ⟨x, y, z⟩ _ ↦ ?_
  set u := upperUnitriangularFinThreeEquiv (ZMod 3) (x, y, z)
  have hM : (((u : GL (Fin 3) (ZMod 3)) * g : GL (Fin 3) (ZMod 3)) :
      Matrix (Fin 3) (Fin 3) (ZMod 3)) = !![z, x, 1; y, 1, 0; 1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [u, g, upperUnitriangularFinThreeEquiv, Matrix.IsUpperUnitriangular.coe_toGL,
        upperUnitriangularFinThreeMatrix, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three,
        coe_gAntiDiag_apply]
  by_cases hb : isBigCellFinThree (x, y, z) = true
  · have hb' : z ≠ 0 ∧ z - x * y ≠ 0 := by simpa [isBigCellFinThree] using hb
    rcases hb' with ⟨hz, hw⟩
    have hw' : z - y * x ≠ 0 := by rwa [mul_comm]
    obtain ⟨hp1, hdiag, hU⟩ :
        ((lowerBruhatNormalFormEquiv 3 (ZMod 3)).symm ((u : GL (Fin 3) (ZMod 3)) * g)).1 = 1 ∧
        (∀ i : Fin 3,
          (((TauCeti.diagonalTorusEquiv (ZMod 3) 3).symm (bruhatDiagTorus 3 g u) i :
            (ZMod 3)ˣ) : ZMod 3) =
            !![z, 0, 0; y, (z - x * y) / z, 0; 1, -x / z, -1 / (z - x * y)] i i) ∧
        ((bruhatRightUnitriangular 3 g u : GL (Fin 3) (ZMod 3)) :
          Matrix (Fin 3) (Fin 3) (ZMod 3)) =
          !![1, x / z, 1 / z; 0, 1, -y / (z - x * y); 0, 0, 1] := by
      refine bruhatNormalForm_of_matrix_lu (fun i j hij ↦ ?_) (fun i ↦ ?_) ?_ ?_
      · have hij' : (i : ℕ) < (j : ℕ) := OrderDual.toDual_lt_toDual.mp hij
        fin_cases i <;> fin_cases j <;> simp_all
      · fin_cases i
        · exact hz
        · exact div_ne_zero hw hz
        · exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) hw
      · rw [Matrix.isUpperUnitriangular_def]
        refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> simp⟩
        have hij' : (j : ℕ) < (i : ℕ) := hij
        fin_cases i <;> fin_cases j <;> simp_all
      · rw [hM]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hz, hw, hw'] <;> ring
    have hd0 : (((TauCeti.diagonalTorusEquiv (ZMod 3) 3).symm (bruhatDiagTorus 3 g u) 0 :
        (ZMod 3)ˣ) : ZMod 3) = z := by simpa using hdiag 0
    have hd1 : (((TauCeti.diagonalTorusEquiv (ZMod 3) 3).symm (bruhatDiagTorus 3 g u) 1 :
        (ZMod 3)ˣ) : ZMod 3) = (z - x * y) * z := by simpa [zmodThree_div_eq_mul] using hdiag 1
    have hd2 : (((TauCeti.diagonalTorusEquiv (ZMod 3) 3).symm (bruhatDiagTorus 3 g u) 2 :
        (ZMod 3)ˣ) : ZMod 3) = -(z - x * y) := by simpa [zmodThree_div_eq_mul] using hdiag 2
    have hdiag_iff : (bruhatDiagTorus 3 g u = TauCeti.diagonalTorusEquiv (ZMod 3) 3 d) ↔
        isDiagFiberFinThree (d 0 : ZMod 3) (d 1 : ZMod 3) (d 2 : ZMod 3) (x, y, z) = true := by
      rw [← (TauCeti.diagonalTorusEquiv (ZMod 3) 3).symm.injective.eq_iff,
        (TauCeti.diagonalTorusEquiv (ZMod 3) 3).symm_apply_apply]
      have hf : isDiagFiberFinThree (d 0 : ZMod 3) (d 1 : ZMod 3) (d 2 : ZMod 3) (x, y, z) =
          true ↔ z = (d 0 : ZMod 3) ∧ (z - x * y) * z = (d 1 : ZMod 3) ∧
            -(z - x * y) = (d 2 : ZMod 3) := by simp [isDiagFiberFinThree, hb, and_assoc]
      rw [hf]
      refine ⟨fun h ↦ ⟨hd0.symm.trans (congrArg Units.val (congrFun h 0)),
          hd1.symm.trans (congrArg Units.val (congrFun h 1)),
          hd2.symm.trans (congrArg Units.val (congrFun h 2))⟩,
        fun ⟨h0, h1, h2⟩ ↦ ?_⟩
      funext i; apply Units.ext; fin_cases i
      · exact hd0.trans h0
      · exact hd1.trans h1
      · exact hd2.trans h2
    by_cases hfib : isDiagFiberFinThree (d 0 : ZMod 3) (d 1 : ZMod 3) (d 2 : ZMod 3)
        (x, y, z) = true
    · have ht_eq : bruhatDiagTorus 3 g u = TauCeti.diagonalTorusEquiv (ZMod 3) 3 d :=
        hdiag_iff.mpr hfib
      rw [ite_pos_any ⟨hp1, ht_eq⟩, ite_pos_any hfib]
      have hsupR : unipotentSuperdiagSum 3 (bruhatRightUnitriangular 3 g u) =
          x * z - y * (z - x * y) := by
        rw [unipotentSuperdiagSum_def, Fin.sum_univ_two]
        change ((bruhatRightUnitriangular 3 g u : GL (Fin 3) (ZMod 3)) :
            Matrix (Fin 3) (Fin 3) (ZMod 3)) 0 1 +
          ((bruhatRightUnitriangular 3 g u : GL (Fin 3) (ZMod 3)) :
            Matrix (Fin 3) (Fin 3) (ZMod 3)) 1 2 = _
        rw [hU]; simp [zmodThree_div_eq_mul]; ring
      have hsupL : unipotentSuperdiagSum 3 u = x + y := by
        rw [unipotentSuperdiagSum_def, Fin.sum_univ_two]
        simp [u, upperUnitriangularFinThreeEquiv, Matrix.IsUpperUnitriangular.coe_toGL,
          upperUnitriangularFinThreeMatrix]
      change ψ (unipotentSuperdiagSum 3 (bruhatRightUnitriangular 3 g u)) *
        star (ψ (unipotentSuperdiagSum 3 u)) = ψ (bigCellPhaseFinThree (x, y, z))
      rw [hsupR, hsupL, star_addChar_eq_inv, ← AddChar.map_neg_eq_inv,
        ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]; rfl
    · have ht_ne : bruhatDiagTorus 3 g u ≠ TauCeti.diagonalTorusEquiv (ZMod 3) 3 d :=
        fun h ↦ hfib (hdiag_iff.mp h)
      rw [ite_neg_any (fun ⟨_, ht⟩ ↦ ht_ne ht), ite_neg_any hfib]
  · have hfib : isDiagFiberFinThree (d 0 : ZMod 3) (d 1 : ZMod 3) (d 2 : ZMod 3)
        (x, y, z) ≠ true := by simp [isDiagFiberFinThree, hb]
    have hp1 : ((lowerBruhatNormalFormEquiv 3 (ZMod 3)).symm
        ((u : GL (Fin 3) (ZMod 3)) * g)).1 ≠ 1 := fun h1 ↦ hb <| by
      have hmul := eq_mul_of_bruhatNormalForm_fst_eq_one h1
      let q := (lowerBruhatNormalFormEquiv 3 (ZMod 3)).symm ((u : GL (Fin 3) (ZMod 3)) * g)
      let v := bruhatRightUnitriangular 3 g u
      let B : Matrix (Fin 3) (Fin 3) (ZMod 3) := (q.2.1 : GL (Fin 3) (ZMod 3))
      let V : Matrix (Fin 3) (Fin 3) (ZMod 3) := (v : GL (Fin 3) (ZMod 3))
      have hBV : !![z, x, 1; y, 1, 0; 1, 0, 0] = B * V := by rw [← hM, hmul, Units.val_mul]
      have hB : ∀ i j : Fin 3, i < j → B i j = 0 := fun i j h ↦
        LowerTriangularGroup.isLowerTriangular q.2.1 (OrderDual.toDual_lt_toDual.mpr h)
      have hVtri := UpperUnitriangularGroup.isUpperUnitriangular v
      have hVd : ∀ i : Fin 3, V i i = 1 := fun i ↦ hVtri.apply_diag i
      have hV10 : V 1 0 = 0 := hVtri.isUpperTriangular (by decide : (0 : Fin 3) < 1)
      have hB00_ne : B 0 0 ≠ 0 := by
        change ((q.2.1 : GL (Fin 3) (ZMod 3)) : Matrix (Fin 3) (Fin 3) (ZMod 3)) 0 0 ≠ 0
        rw [← lowerTriangularDiag_apply_val]; exact Units.ne_zero _
      have hB11_ne : B 1 1 ≠ 0 := by
        change ((q.2.1 : GL (Fin 3) (ZMod 3)) : Matrix (Fin 3) (Fin 3) (ZMod 3)) 1 1 ≠ 0
        rw [← lowerTriangularDiag_apply_val]; exact Units.ne_zero _
      have he00 : z = B 0 0 := by
        simpa only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
          hVd 0, hB 0 1 (by decide), hB 0 2 (by decide), mul_one, zero_mul,
          add_zero] using congrFun (congrFun hBV 0) 0
      have he01 : x = B 0 0 * V 0 1 := by
        simpa only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, hB 0 1 (by decide), hB 0 2 (by decide), zero_mul,
          add_zero] using congrFun (congrFun hBV 0) 1
      have he10 : y = B 1 0 := by
        simpa only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, hVd 0, hV10, hB 1 2 (by decide), mul_one,
          mul_zero, zero_mul, add_zero] using congrFun (congrFun hBV 1) 0
      have he11 : (1 : ZMod 3) = B 1 0 * V 0 1 + B 1 1 := by
        simpa only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, hVd 1, hB 1 2 (by decide), mul_one, zero_mul,
          add_zero] using congrFun (congrFun hBV 1) 1
      have hw_eq : z - x * y = B 0 0 * B 1 1 := by
        calc z - x * y = B 0 0 * 1 - x * y := by rw [he00, mul_one]
          _ = B 0 0 * B 1 1 := by rw [he11, he01, he10]; ring
      simp [isBigCellFinThree, he00 ▸ hB00_ne, hw_eq ▸ mul_ne_zero hB00_ne hB11_ne]
    rw [ite_neg_any (fun ⟨h1, _⟩ ↦ hp1 h1), ite_neg_any hfib]

/-- Over `ZMod 3` with `ψ = zmod3NontrivialAddChar`, trivial Borel characters `χ₃ = 1` and `χ₂ = 1`,
and `a = 1`, `(whittakerFunction 3 ψ χ₃) (gAntiDiag a)` equals `5 / 52`, whereas the
Gelfand–Tsetlin sum over `t : Fin 2 → (ZMod 3)ˣ` equals `1 / 26`. -/
theorem counterexample_whittaker_gAntiDiag_recursion_finThree_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let ψ := zmod3NontrivialAddChar
    let χ₃ : Fin 3 → (ZMod 3)ˣ →* ℂˣ := 1
    let χ₂ : Fin 2 → (ZMod 3)ˣ →* ℂˣ := 1
    let a : Fin 3 → (ZMod 3)ˣ := 1
    let recSum : ℂ := (((3 : ℂ) - 1) / ((3 : ℂ) ^ 3 - 1)) *
      ∑ t : Fin 2 → (ZMod 3)ˣ,
        ((χ₃ 2 ((-1 : (ZMod 3)ˣ) ^ 2 * (∏ i, a i) / (∏ k, t k)) : ℂˣ) : ℂ) *
          ψ (∑ k : Fin 2,
            ((a k.castSucc : ZMod 3) / (t k : ZMod 3) -
              (t k : ZMod 3) / (a k.succ : ZMod 3))) *
          (whittakerFunction 2 ψ χ₂ : GL (Fin 2) (ZMod 3) → ℂ) (gAntiDiag t)
    (whittakerFunction 3 ψ χ₃ : GL (Fin 3) (ZMod 3) → ℂ) (gAntiDiag a) = 5 / 52 ∧
      recSum = 1 / 26 ∧
      (whittakerFunction 3 ψ χ₃ : GL (Fin 3) (ZMod 3) → ℂ) (gAntiDiag a) ≠ recSum := by
  let _ : Fintype (TauCeti.diagonalTorus (ZMod 3) 3) := Fintype.ofFinite _
  let _ : Fintype (TauCeti.diagonalTorus (ZMod 3) 2) := Fintype.ofFinite _
  let ψ := zmod3NontrivialAddChar
  let hψ := zmod3NontrivialAddChar_ne_one
  let χ₃ : Fin 3 → (ZMod 3)ˣ →* ℂˣ := 1
  let χ₂ : Fin 2 → (ZMod 3)ˣ →* ℂˣ := 1
  let a : Fin 3 → (ZMod 3)ˣ := 1
  let tripleEquiv : (Bool × Bool × Bool) ≃ (Fin 3 → (ZMod 3)ˣ) :=
    { toFun := fun b ↦ ![zmodThreeUnitsEquiv b.1, zmodThreeUnitsEquiv b.2.1,
        zmodThreeUnitsEquiv b.2.2]
      invFun := fun f ↦ (zmodThreeUnitsEquiv.symm (f 0), zmodThreeUnitsEquiv.symm (f 1),
        zmodThreeUnitsEquiv.symm (f 2))
      left_inv := fun ⟨_, _, _⟩ ↦ by simp
      right_inv := fun f ↦ by ext i; fin_cases i <;> simp }
  have hcoe : ∀ (n : ℕ) (x : Fin n → (ZMod 3)ˣ),
      (TauCeti.diagonalTorusEquiv (ZMod 3) n).toEquiv x = TauCeti.diagonalTorusEquiv (ZMod 3) n x :=
    fun _ _ ↦ rfl
  have hlhs : (whittakerFunction 3 ψ χ₃ : GL (Fin 3) (ZMod 3) → ℂ) (gAntiDiag a) = 5 / 52 := by
    rw [show χ₃ = 1 from rfl, show a = 1 from rfl,
      whittakerFunction_one_eq_sum_curtis 3 ψ hψ (gAntiDiag 1),
      natCard_upperUnitriangularGroup, Nat.card_zmod, index_lowerTriangularGroup_finThree_zmodThree,
      ← Fintype.sum_equiv (tripleEquiv.trans (TauCeti.diagonalTorusEquiv (ZMod 3) 3).toEquiv)
        _ _ (fun _ ↦ rfl)]
    simp_rw [Equiv.trans_apply, hcoe, curtisCoeff_gAntiDiag_one_finThree_zmodThree,
      ← Finset.mul_sum, ← Fintype.sum_prod_type']
    rw [eval_sum_ite_addChar_zmodThree hψ
      (fun bp : (Bool × Bool × Bool) × (ZMod 3 × ZMod 3 × ZMod 3) ↦
        isDiagFiberFinThree (tripleEquiv bp.1 0 : ZMod 3) (tripleEquiv bp.1 1 : ZMod 3)
          (tripleEquiv bp.1 2 : ZMod 3) bp.2)
      (fun bp ↦ bigCellPhaseFinThree bp.2) (c₀ := 8) (c₁ := 3) (by decide) (by decide) (by decide)]
    norm_num
  let pairEquiv : (Bool × Bool) ≃ (Fin 2 → (ZMod 3)ˣ) :=
    { toFun := fun b ↦ ![zmodThreeUnitsEquiv b.1, zmodThreeUnitsEquiv b.2]
      invFun := fun f ↦ (zmodThreeUnitsEquiv.symm (f 0), zmodThreeUnitsEquiv.symm (f 1))
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun f ↦ by ext i; fin_cases i <;> simp }
  have hrhs : (((3 : ℂ) - 1) / ((3 : ℂ) ^ 3 - 1)) *
      ∑ t : Fin 2 → (ZMod 3)ˣ,
        ((χ₃ 2 ((-1 : (ZMod 3)ˣ) ^ 2 * (∏ i, a i) / (∏ k, t k)) : ℂˣ) : ℂ) *
          ψ (∑ k : Fin 2,
            ((a k.castSucc : ZMod 3) / (t k : ZMod 3) -
              (t k : ZMod 3) / (a k.succ : ZMod 3))) *
          (whittakerFunction 2 ψ χ₂ : GL (Fin 2) (ZMod 3) → ℂ) (gAntiDiag t) = 1 / 26 := by
    have hker : ∀ t : Fin 2 → (ZMod 3)ˣ,
        ψ (∑ k : Fin 2, ((a k.castSucc : ZMod 3) / (t k : ZMod 3) -
          (t k : ZMod 3) / (a k.succ : ZMod 3))) = 1 := fun t ↦ by
      simp_rw [a, Pi.one_apply, Units.val_one, zmodThree_div_eq_mul, one_mul, mul_one, sub_self,
        Finset.sum_const_zero, AddChar.map_zero_eq_one]
    simp_rw [show ∀ t : Fin 2 → (ZMod 3)ˣ,
      ((χ₃ 2 ((-1 : (ZMod 3)ˣ) ^ 2 * (∏ i, a i) / (∏ k, t k)) : ℂˣ) : ℂ) = 1 from fun _ ↦ rfl,
      one_mul, hker, one_mul, show χ₂ = 1 from rfl,
      whittakerFunction_one_eq_sum_curtis 2 ψ hψ, natCard_upperUnitriangularGroup,
      Nat.card_zmod, index_lowerTriangularGroup_finTwo_zmodThree]
    rw [← Fintype.sum_equiv pairEquiv _ _ (fun _ ↦ rfl)]
    have hinner : ∀ q : Bool × Bool,
        (∑ s : TauCeti.diagonalTorus (ZMod 3) 2,
          (curtisHomSplitTorus 2 ψ hψ (heckeCornerBasisGen 2 ψ (gAntiDiag (pairEquiv q)))).coeff
            s) =
        (3 : ℂ)⁻¹ * ∑ p : Bool × Bool,
          if decide ((pairEquiv p 0 : ZMod 3) * (pairEquiv p 1 : ZMod 3) =
              -((pairEquiv q 0 : ZMod 3) * (pairEquiv q 1 : ZMod 3))) = true then
            ψ ((pairEquiv q 0 : ZMod 3) * (pairEquiv p 0 : ZMod 3) -
              (pairEquiv p 0 : ZMod 3) * (pairEquiv q 1 : ZMod 3))
          else 0 := fun q ↦ by
      rw [← Fintype.sum_equiv (pairEquiv.trans (TauCeti.diagonalTorusEquiv (ZMod 3) 2).toEquiv)
        _ _ (fun _ ↦ rfl), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hc := curtisHomSplitTorus_gAntiDiag_finTwo ψ hψ (pairEquiv q)
        (TauCeti.diagonalTorusEquiv (ZMod 3) 2 (pairEquiv p))
      dsimp only at hc
      rw [Equiv.trans_apply, hcoe, hc,
        (TauCeti.diagonalTorusEquiv (ZMod 3) 2).symm_apply_apply, det_coe_diagonalTorus,
        (TauCeti.diagonalTorusEquiv (ZMod 3) 2).symm_apply_apply, Fin.prod_univ_two,
        Nat.card_zmod, Nat.cast_ofNat, zmodThree_div_eq_mul, zmodThree_div_eq_mul]
      by_cases hd : (pairEquiv p 0 : ZMod 3) * (pairEquiv p 1 : ZMod 3) =
          -((pairEquiv q 0 : ZMod 3) * (pairEquiv q 1 : ZMod 3))
      · rw [ite_pos_any hd, ite_pos_any (decide_eq_true hd)]
      · rw [ite_neg_any hd, ite_neg_any (fun h ↦ hd (of_decide_eq_true h)), mul_zero]
    simp_rw [hinner, ← mul_assoc, ← Finset.mul_sum, ← Fintype.sum_prod_type']
    rw [eval_sum_ite_addChar_zmodThree hψ
      (fun qp : (Bool × Bool) × (Bool × Bool) ↦
        decide ((pairEquiv qp.2 0 : ZMod 3) * (pairEquiv qp.2 1 : ZMod 3) =
          -((pairEquiv qp.1 0 : ZMod 3) * (pairEquiv qp.1 1 : ZMod 3))))
      (fun qp ↦ (pairEquiv qp.1 0 : ZMod 3) * (pairEquiv qp.2 0 : ZMod 3) -
        (pairEquiv qp.2 0 : ZMod 3) * (pairEquiv qp.1 1 : ZMod 3))
      (c₀ := 4) (c₁ := 2) (by decide) (by decide) (by decide)]
    norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-- Over `ZMod 3` with `ψ = zmod3NontrivialAddChar`, `a = 1`, and `u₂ = 2 ∈ (ZMod 3)ˣ`, the
split-torus Curtis coefficients of `heckeCornerBasisGen 3 ψ (gAntiDiag a)` at
`t₁ = diag(1, 1, u₂)` and `t₂ = diag(1, u₂, 1)` both equal `2 / 27`, differing from the
two-element Gelfand–Tsetlin fiber sum `-1 / 27` at `t₁` and exceeding the modulus `1 / 27` of any
single phase term `|U_3|⁻¹ * ψ x` at `t₂`. -/
theorem counterexample_curtis_gAntiDiag_finThree_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let ψ := zmod3NontrivialAddChar
    let hψ := zmod3NontrivialAddChar_ne_one
    let a : Fin 3 → (ZMod 3)ˣ := 1
    let u₂ : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩
    let t₁ := TauCeti.diagonalTorusEquiv (ZMod 3) 3 ![1, 1, u₂]
    let t₂ := TauCeti.diagonalTorusEquiv (ZMod 3) 3 ![1, u₂, 1]
    (curtisHomSplitTorus 3 ψ hψ (heckeCornerBasisGen 3 ψ (gAntiDiag a))).coeff t₁ = 2 / 27 ∧
      (27 : ℂ)⁻¹ * ψ 2 ≠ (27 : ℂ)⁻¹ * ψ 1 ∧
      (27 : ℂ)⁻¹ * ψ 2 + (27 : ℂ)⁻¹ * ψ 1 = -1 / 27 ∧
      (curtisHomSplitTorus 3 ψ hψ (heckeCornerBasisGen 3 ψ (gAntiDiag a))).coeff t₁ ≠
        (27 : ℂ)⁻¹ * ψ 2 + (27 : ℂ)⁻¹ * ψ 1 ∧
      (curtisHomSplitTorus 3 ψ hψ (heckeCornerBasisGen 3 ψ (gAntiDiag a))).coeff t₂ = 2 / 27 ∧
      (Nat.card (upperUnitriangularGroup (Fin 3) (ZMod 3)) : ℂ)⁻¹.re <
        ‖(curtisHomSplitTorus 3 ψ hψ (heckeCornerBasisGen 3 ψ (gAntiDiag a))).coeff t₂‖ ∧
      ∀ x : ZMod 3,
        (curtisHomSplitTorus 3 ψ hψ (heckeCornerBasisGen 3 ψ (gAntiDiag a))).coeff t₂ ≠
          (Nat.card (upperUnitriangularGroup (Fin 3) (ZMod 3)) : ℂ)⁻¹ * ψ x := by
  let ψ := zmod3NontrivialAddChar
  let hψ := zmod3NontrivialAddChar_ne_one
  obtain ⟨_, hψ12, hne12⟩ := addChar_zmodThree_identities ψ hψ
  let a : Fin 3 → (ZMod 3)ˣ := 1
  let u₂ : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩
  let t₁ := TauCeti.diagonalTorusEquiv (ZMod 3) 3 ![1, 1, u₂]
  let t₂ := TauCeti.diagonalTorusEquiv (ZMod 3) 3 ![1, u₂, 1]
  have hcardU : Nat.card (upperUnitriangularGroup (Fin 3) (ZMod 3)) = 27 := by
    rw [natCard_upperUnitriangularGroup, Nat.card_zmod]; decide
  have ht₁_val : (curtisHomSplitTorus 3 ψ hψ (heckeCornerBasisGen 3 ψ (gAntiDiag a))).coeff t₁ =
      2 / 27 := by
    rw [show t₁ = TauCeti.diagonalTorusEquiv (ZMod 3) 3 ![1, 1, u₂] from rfl,
      curtisCoeff_gAntiDiag_one_finThree_zmodThree]
    change (27 : ℂ)⁻¹ * (∑ p : ZMod 3 × ZMod 3 × ZMod 3,
      if isDiagFiberFinThree 1 1 2 p = true then ψ (bigCellPhaseFinThree p) else 0) = 2 / 27
    rw [eval_sum_ite_addChar_zmodThree hψ (isDiagFiberFinThree 1 1 2) bigCellPhaseFinThree
      (c₀ := 3) (c₁ := 1) (by decide) (by decide) (by decide)]; norm_num
  have ht₂_val : (curtisHomSplitTorus 3 ψ hψ (heckeCornerBasisGen 3 ψ (gAntiDiag a))).coeff t₂ =
      2 / 27 := by
    rw [show t₂ = TauCeti.diagonalTorusEquiv (ZMod 3) 3 ![1, u₂, 1] from rfl,
      curtisCoeff_gAntiDiag_one_finThree_zmodThree]
    change (27 : ℂ)⁻¹ * (∑ p : ZMod 3 × ZMod 3 × ZMod 3,
      if isDiagFiberFinThree 1 2 1 p = true then ψ (bigCellPhaseFinThree p) else 0) = 2 / 27
    rw [eval_sum_ite_addChar_zmodThree hψ (isDiagFiberFinThree 1 2 1) bigCellPhaseFinThree
      (c₀ := 2) (c₁ := 0) (by decide) (by decide) (by decide)]; norm_num
  have hgt_ne : (27 : ℂ)⁻¹ * ψ 2 ≠ (27 : ℂ)⁻¹ * ψ 1 := fun h ↦
    hne12 (mul_left_cancel₀ (by norm_num : (27 : ℂ)⁻¹ ≠ 0) h).symm
  have hgt_sum : (27 : ℂ)⁻¹ * ψ 2 + (27 : ℂ)⁻¹ * ψ 1 = -1 / 27 := by
    linear_combination (27 : ℂ)⁻¹ * hψ12
  refine ⟨ht₁_val, hgt_ne, hgt_sum, by rw [ht₁_val, hgt_sum]; norm_num, ht₂_val, ?_, ?_⟩
  · rw [hcardU, ht₂_val]; norm_num
  · intro x hx
    have hnorm := congrArg norm hx
    rw [ht₂_val, hcardU, norm_mul, norm_addChar_eq_one ψ x] at hnorm
    norm_num at hnorm

/-- Non-vacuity witness for the standing assumptions of `arXiv:2209.03389v1`: `ZMod 3` is a
finite field of odd prime-power cardinality `3 ^ 1` supporting a nontrivial additive character
`zmod3NontrivialAddChar : AddChar (ZMod 3) ℂ` (`ψ ≠ 1`). -/
theorem standing_hypotheses_nonvacuous :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (p k : ℕ),
      Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ Fintype.card F = p ^ k ∧
      ∃ ψ : AddChar F ℂ, ψ ≠ 1 :=
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  ⟨ZMod 3, inferInstance, inferInstance, 3, 1, by decide, by decide, by decide, by simp,
    zmod3NontrivialAddChar, zmod3NontrivialAddChar_ne_one⟩

/-- Direct refutation of Theorem 4.1 (`arXiv:2209.03389v1`, Section 4, `main.tex:861-879`):
even under all standing hypotheses (finite field of odd prime-power order `q` and nontrivial
additive character `ψ ≠ 1`), the minimal-parabolic Whittaker recursion fails for `n ≥ 3`. -/
theorem theorem4_1_refuted :
    ¬ ∀ (m : ℕ) {F : Type} [Field F] [Fintype F],
        (∃ p k : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ Fintype.card F = p ^ k) →
        ∀ (ψ : AddChar F ℂ), ψ ≠ 1 →
        ∀ (χ : Fin (m + 3) → Fˣ →* ℂˣ) (a : Fin (m + 3) → Fˣ),
          let _ : Fintype Fˣ := Fintype.ofFinite _
          (whittakerFunction (m + 3) ψ χ : GL (Fin (m + 3)) F → ℂ) (gAntiDiag a) =
            (((Fintype.card F : ℂ) - 1) / ((Fintype.card F : ℂ) ^ (m + 3) - 1)) *
              ∑ t : Fin (m + 2) → Fˣ,
                gtRecursionKernel ψ (χ (Fin.last (m + 2))) a t *
                  (whittakerFunction (m + 2) ψ (fun i ↦ χ i.castSucc) :
                    GL (Fin (m + 2)) F → ℂ) (gAntiDiag t) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro h
  have h3 := h 0 (F := ZMod 3) ⟨3, 1, by decide, by decide, by decide, by simp⟩
    zmod3NontrivialAddChar zmod3NontrivialAddChar_ne_one 1 1
  dsimp only at h3
  have hc := counterexample_whittaker_gAntiDiag_recursion_finThree_zmodThree
  dsimp only at hc
  refine hc.2.2 (h3.trans ?_)
  rw [ZMod.card 3]
  congr 1
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun t _ ↦ ?_
  rw [gtRecursionKernel_def, gtRecursionPhase_def]
  simp only [MonoidHom.one_apply, Pi.one_apply, Units.val_one, one_mul]
  rfl

/-- Direct refutation of the universal closed-form Gelfand–Tsetlin diagram formula of Theorem 2.3
(`arXiv:2209.03389v1`, Section 2.2, `main.tex:668-690`): under all standing hypotheses (finite
field of odd prime-power order `q` and nontrivial additive character `ψ ≠ 1`), the `n ≥ 3`
split-torus Curtis coefficient at `gtTorusDiag n a y` does not equal `|U_n|⁻¹ * ψ (arrowSum)`. -/
theorem theorem2_3_refuted :
    ¬ ∀ (m : ℕ) {F : Type} [Field F] [Fintype F],
        (∃ p k : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ Fintype.card F = p ^ k) →
        ∀ (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : Fin (m + 2) → Fˣ) (y : GTDiagram (m + 2) F),
          (curtisHomSplitTorus (m + 2) ψ hψ
              (heckeCornerBasisGen (m + 2) ψ (gAntiDiag a))).coeff
              (gtTorusDiag (m + 2) a y) =
            (Nat.card (upperUnitriangularGroup (Fin (m + 2)) F) : ℂ)⁻¹ *
              ψ (gtDiagramArrowSum (m + 2) a y) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro h
  let u₂ : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩
  let y : GTDiagram 3 (ZMod 3) := fun j ↦ match j with
    | ⟨0, _⟩ => fun _ ↦ 1
    | ⟨1, _⟩ => ![u₂, u₂]
  have hy_diag : gtTorusDiag 3 1 y = TauCeti.diagonalTorusEquiv (ZMod 3) 3 ![1, u₂, 1] := by
    rw [gtTorusDiag_def]
    congr 1
    funext i
    apply Units.ext
    fin_cases i
    · simp only [gtTorusDiagTuple_def, gtDiagramEntry_def, pow_zero, zero_add, one_ne_zero,
        ↓reduceDIte, Nat.one_lt_ofNat, zero_lt_one, Finset.univ_eq_empty, Finset.prod_empty]
      rfl
    · simp only [gtTorusDiagTuple_def, gtDiagramEntry_def, pow_one, ↓reduceDIte, Nat.lt_add_one,
        neg_mul, one_mul, Finset.univ_unique, Fin.default_eq_zero, Fin.val_eq_zero, one_ne_zero,
        Nat.one_lt_ofNat, zero_lt_one, Finset.prod_const, Finset.card_singleton, Units.val_neg,
        Units.val_mul, y, u₂]
      decide
    · simp only [gtTorusDiagTuple_def, gtDiagramEntry_def, even_two, Even.neg_pow, one_pow,
        ↓reduceDIte, lt_self_iff_false, Nat.lt_add_one, Pi.one_apply, Order.lt_two_iff, Fin.eta,
        Fin.prod_univ_two, one_mul, Units.val_mul, y, u₂]
      decide
  have h3 := h 1 (F := ZMod 3) ⟨3, 1, by decide, by decide, by decide, by simp⟩
    zmod3NontrivialAddChar zmod3NontrivialAddChar_ne_one 1 y
  rw [hy_diag] at h3
  exact counterexample_curtis_gAntiDiag_finThree_zmodThree.2.2.2.2.2.2
    (gtDiagramArrowSum 3 1 y) h3

end ZMod3Counterexamples

end Papers.arxiv_2209_03389
