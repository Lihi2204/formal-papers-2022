module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tohru Koma, "$\pi$ Flux Phase and
   Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields", arXiv:2205.00835
   (v1), https://arxiv.org/abs/2205.00835. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00835.FermionReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Space Reflection Positivity and Boundary-Gauge Inequality

This module formalizes the first part of Section 5 of Tohru Koma, *$\pi$ Flux Phase and
Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields* (`arXiv:2205.00835v1`):
real-space reflection $\vartheta$, the Majorana-pair rewrite of
$\bar{H}_{\mathrm{int}}^{(\Lambda)}(0)$, the unitary transformation $\tilde{U}_1^{(\Lambda)} =
U_1^{(\Lambda)} U_{\mathrm{odd}}^{(\Lambda)}$, the conjugation identity
$\grave{H}^{(\Lambda)}(\tilde{A}) = (\tilde{U}_1^{(\Lambda)})^\dagger
\acute{H}^{(\Lambda)}(\tilde{A}) \tilde{U}_1^{(\Lambda)}$, and the spatial decomposition
$\grave{H}^{(\Lambda)}(\tilde{A}) = \grave{H}_-^{(\Lambda)}(\tilde{A}) +
\grave{H}_+^{(\Lambda)}(\tilde{A}) + \grave{H}_0^{(\Lambda)}(\tilde{A})$ together with
left/right mode-algebra membership and parity properties. The reflected gauge fields
$\tilde{A}^\pm$, reflection positivity bound Eq. (5.57), and Eq. (5.52) orientation counterexample
follow in `Papers/arxiv_2205_00835/RealReflectionBound.lean`.

## Main declarations

* `Papers.arxiv_2205_00835.reflectAxisZeroSite`,
  `Papers.arxiv_2205_00835.IsLeftHalfSite`,
  `Papers.arxiv_2205_00835.realReflection`: spatial reflection across the hyperplane normal to
  axis $0$ and its anti-linear Fock-space lifting.
* `Papers.arxiv_2205_00835.intDirMajoranaStep`,
  `Papers.arxiv_2205_00835.barIntHamiltonian_eq_sum_intDirMajoranaStep`: Majorana-pair
  reformulation of $\bar{H}_{\mathrm{int}}^{(\Lambda)}(0)$.
* `Papers.arxiv_2205_00835.realEvenPiHalfUnitary`,
  `Papers.arxiv_2205_00835.particleHoleSiteUnitary`,
  `Papers.arxiv_2205_00835.oddSublatticeUnitary`,
  `Papers.arxiv_2205_00835.tildeU1Unitary`: Section 5 unitary transformations.
* `Papers.arxiv_2205_00835.graveHamiltonian`,
  `Papers.arxiv_2205_00835.conj_tildeU1Unitary_acuteHamiltonian`,
  `Papers.arxiv_2205_00835.graveLeftHamiltonian`,
  `Papers.arxiv_2205_00835.graveRightHamiltonian`,
  `Papers.arxiv_2205_00835.graveCrossHamiltonian`,
  `Papers.arxiv_2205_00835.graveHamiltonian_decomp`: $\grave{H}^{(\Lambda)}(\tilde{A})$ and
  its spatial half-lattice decomposition.

## Source correspondence

* `main.tex` (`arXiv:2205.00835v1`), Section 5, lines 469–775.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_00835

open scoped Matrix
open Complex

/-! ### Real-space reflection across the hyperplane normal to axis `0` -/

/-- Reflection $\vartheta(x)$ across the hyperplane between $x^{(0)} = 0$ and $x^{(0)} = 1$,
sending $x^{(0)} \mapsto 1 - x^{(0)}$ and fixing all coordinates $j > 0$. -/
def reflectAxisZeroSite (L d : ℕ) [NeZero d] (x : Site L d) : Site L d :=
  Function.update x 0 (1 - x 0)
theorem reflectAxisZeroSite_def (L d : ℕ) [NeZero d] (x : Site L d) :
    reflectAxisZeroSite L d x = Function.update x 0 (1 - x 0) := by rfl
@[simp] theorem reflectAxisZeroSite_zero (L d : ℕ) [NeZero d] (x : Site L d) :
    reflectAxisZeroSite L d x 0 = 1 - x 0 := by rw [reflectAxisZeroSite_def, Function.update_self]
@[simp] theorem reflectAxisZeroSite_of_ne (L d : ℕ) [NeZero d] (x : Site L d) {j : Fin d}
    (hj : j ≠ 0) : reflectAxisZeroSite L d x j = x j := by
  rw [reflectAxisZeroSite_def, Function.update_of_ne hj]
@[simp] theorem reflectAxisZeroSite_involutive (L d : ℕ) [NeZero d] (x : Site L d) :
    reflectAxisZeroSite L d (reflectAxisZeroSite L d x) = x := by
  ext j; by_cases hj : j = 0 <;> simp [hj]
theorem reflectAxisZeroSite_injective (L d : ℕ) [NeZero d] :
    Function.Injective (reflectAxisZeroSite L d) :=
  fun _ _ h ↦ by simpa using congrArg (reflectAxisZeroSite L d) h
theorem zmodCoord_reflectAxisZeroSite_zero (L d : ℕ) [NeZero L] [NeZero d] (x : Site L d) :
    zmodCoord L (reflectAxisZeroSite L d x 0) = 1 - zmodCoord L (x 0) := by
  rw [reflectAxisZeroSite_zero]; have hx := zmodCoord_mem_Icc L (x 0)
  rw [← show ((1 - zmodCoord L (x 0) : ℤ) : ZMod (2 * L)) = 1 - x 0 by
    push_cast; rw [intCast_zmodCoord]]
  exact zmodCoord_intCast_of_mem_Icc L ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Left half-lattice $\Lambda_- = \{ x \in \Lambda \mid x^{(0)} \le 0 \}$ (`main.tex` (5.11)). -/
def IsLeftHalfSite (L d : ℕ) [NeZero d] (x : Site L d) : Prop := zmodCoord L (x 0) ≤ 0
@[simp] theorem isLeftHalfSite_iff (L d : ℕ) [NeZero d] (x : Site L d) :
    IsLeftHalfSite L d x ↔ zmodCoord L (x 0) ≤ 0 := Iff.rfl
instance instDecidablePredIsLeftHalfSite (L d : ℕ) [NeZero d] :
    DecidablePred (IsLeftHalfSite L d) :=
  fun x ↦ decidable_of_iff _ (isLeftHalfSite_iff L d x).symm
theorem mem_leftHalf_iff_not_reflect (L d : ℕ) [NeZero L] [NeZero d] (x : Site L d) :
    IsLeftHalfSite L d x ↔ ¬ IsLeftHalfSite L d (reflectAxisZeroSite L d x) := by
  rw [isLeftHalfSite_iff, isLeftHalfSite_iff, zmodCoord_reflectAxisZeroSite_zero]; omega

/-- Single-particle mode reflection $\pi_\vartheta(x, \sigma) = (\vartheta(x), \sigma)$. -/
def realReflectMode (L d : ℕ) [NeZero d] : Mode L d ≃ Mode L d where
  toFun m := (reflectAxisZeroSite L d m.1, m.2); invFun m := (reflectAxisZeroSite L d m.1, m.2)
  left_inv _ := by simp
  right_inv _ := by simp
@[simp] theorem realReflectMode_apply (L d : ℕ) [NeZero d] (x : Site L d) (σ : Spin) :
    realReflectMode L d (x, σ) = (reflectAxisZeroSite L d x, σ) := by rfl
@[simp] theorem realReflectMode_involutive (L d : ℕ) [NeZero d] (m : Mode L d) :
    realReflectMode L d (realReflectMode L d m) = m := by simp [realReflectMode]

/-- Set of modes supported on the left half-lattice $\Lambda_-$. -/
def leftHalfModes (L d : ℕ) [NeZero d] : Set (Mode L d) := { m : Mode L d | IsLeftHalfSite L d m.1 }
@[simp] theorem mem_leftHalfModes_iff (L d : ℕ) [NeZero d] (m : Mode L d) :
    m ∈ leftHalfModes L d ↔ IsLeftHalfSite L d m.1 := Iff.rfl

/-- Real-space anti-linear reflection automorphism $\vartheta$ on $\mathrm{End}(\mathcal{F})$
(`main.tex` Equation (5.1)). -/
noncomputable def realReflection (L d : ℕ) [NeZero L] [NeZero d] (X : FockOp L d) : FockOp L d :=
  fockReflection L d (realReflectMode L d) X
theorem realReflection_def (L d : ℕ) [NeZero L] [NeZero d] (X : FockOp L d) :
    realReflection L d X = fockReflection L d (realReflectMode L d) X := by rfl
@[simp] theorem realReflection_zero (L d : ℕ) [NeZero L] [NeZero d] :
    realReflection L d 0 = 0 := fockReflection_zero L d (realReflectMode L d)
@[simp] theorem realReflection_one (L d : ℕ) [NeZero L] [NeZero d] :
    realReflection L d 1 = 1 := fockReflection_one L d (realReflectMode L d)
theorem realReflection_add (L d : ℕ) [NeZero L] [NeZero d] (X Y : FockOp L d) :
    realReflection L d (X + Y) = realReflection L d X + realReflection L d Y :=
  fockReflection_add L d (realReflectMode L d) X Y
theorem realReflection_neg (L d : ℕ) [NeZero L] [NeZero d] (X : FockOp L d) :
    realReflection L d (-X) = -realReflection L d X :=
  fockReflection_neg L d (realReflectMode L d) X
theorem realReflection_sub (L d : ℕ) [NeZero L] [NeZero d] (X Y : FockOp L d) :
    realReflection L d (X - Y) = realReflection L d X - realReflection L d Y :=
  fockReflection_sub L d (realReflectMode L d) X Y
theorem realReflection_sum {L d : ℕ} [NeZero L] [NeZero d] {ι : Type*} (s : Finset ι)
    (f : ι → FockOp L d) :
    realReflection L d (∑ i ∈ s, f i) = ∑ i ∈ s, realReflection L d (f i) :=
  fockReflection_sum L d (realReflectMode L d) s f
@[simp] theorem realReflection_smul (L d : ℕ) [NeZero L] [NeZero d] (c : ℂ) (X : FockOp L d) :
    realReflection L d (c • X) = star c • realReflection L d X :=
  fockReflection_smul L d (realReflectMode L d) c X
theorem realReflection_real_smul (L d : ℕ) [NeZero L] [NeZero d] (r : ℝ) (X : FockOp L d) :
    realReflection L d (r • X) = r • realReflection L d X :=
  fockReflection_real_smul L d (realReflectMode L d) r X
@[simp] theorem realReflection_mul (L d : ℕ) [NeZero L] [NeZero d] (X Y : FockOp L d) :
    realReflection L d (X * Y) = realReflection L d X * realReflection L d Y :=
  fockReflection_mul L d (realReflectMode L d) X Y
theorem realReflection_pow (L d : ℕ) [NeZero L] [NeZero d] (X : FockOp L d) (k : ℕ) :
    realReflection L d (X ^ k) = (realReflection L d X) ^ k :=
  fockReflection_pow L d (realReflectMode L d) X k
@[simp] theorem realReflection_conjTranspose (L d : ℕ) [NeZero L] [NeZero d] (X : FockOp L d) :
    (realReflection L d X)ᴴ = realReflection L d Xᴴ :=
  fockReflection_conjTranspose L d (realReflectMode L d) X
@[simp] theorem realReflection_createOp (L d : ℕ) [NeZero L] [NeZero d] (x : Site L d)
    (σ : Spin) :
    realReflection L d (createOp L d x σ) = createOp L d (reflectAxisZeroSite L d x) σ := by
  rw [realReflection_def, fockReflection_createOp, realReflectMode_apply]
@[simp] theorem realReflection_annihilateOp (L d : ℕ) [NeZero L] [NeZero d] (x : Site L d)
    (σ : Spin) :
    realReflection L d (annihilateOp L d x σ) = annihilateOp L d (reflectAxisZeroSite L d x) σ := by
  rw [realReflection_def, fockReflection_annihilateOp, realReflectMode_apply]
@[simp] theorem realReflection_involutive (L d : ℕ) [NeZero L] [NeZero d] (X : FockOp L d) :
    realReflection L d (realReflection L d X) = X :=
  fockReflection_involutive L d (realReflectMode_involutive L d) X

private theorem neg_one_zpow_add_one_sub_two {R : Type*} [DivisionRing R] (a b : ℤ) :
    (-1 : R) ^ (a + 1 - 2 * b) = -((-1 : R) ^ a) := by
  have hev : (-1 : R) ^ (2 * (-b)) = 1 := by rw [zpow_mul]; norm_num
  rw [show a + 1 - 2 * b = a + 1 + 2 * (-b) by ring, zpow_add₀ (by norm_num),
    zpow_add₀ (by norm_num), hev]; simp
theorem sublatticeSign_reflectAxisZeroSite (L d : ℕ) [NeZero L] [NeZero d] (x : Site L d) :
    sublatticeSign L d (reflectAxisZeroSite L d x) = -sublatticeSign L d x := by
  have hsum : siteCoordSum L d (reflectAxisZeroSite L d x) =
      siteCoordSum L d x + 1 - 2 * zmodCoord L (x 0) := by
    rw [siteCoordSum_def, siteCoordSum_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), Finset.sum_congr rfl fun j hj ↦
        congrArg (zmodCoord L) (reflectAxisZeroSite_of_ne L d x (Finset.ne_of_mem_erase hj)),
      zmodCoord_reflectAxisZeroSite_zero]; ring
  rw [sublatticeSign_def, sublatticeSign_def, hsum, neg_one_zpow_add_one_sub_two]
theorem reflectAxisZeroSite_add_unitVec_zero (L d : ℕ) [NeZero d] (x : Site L d) :
    reflectAxisZeroSite L d (x + unitVec L d 0) + unitVec L d 0 = reflectAxisZeroSite L d x := by
  ext j; by_cases hj : j = 0
  · subst hj; simp [unitVec_apply]; ring
  · simp [hj, unitVec_apply]
theorem reflectAxisZeroSite_add_unitVec_of_pos (L d : ℕ) [NeZero d] (x : Site L d)
    {i : Fin d} (hi : 0 < i) :
    reflectAxisZeroSite L d (x + unitVec L d i) = reflectAxisZeroSite L d x + unitVec L d i := by
  ext j; by_cases hj : j = 0 <;> simp [hj, unitVec_apply, (ne_of_gt hi).symm]
theorem thetaPhase_reflectAxisZeroSite_of_pos (L d : ℕ) [NeZero L] [NeZero d]
    (x : Site L d) {i : Fin d} (hi : 0 < i) :
    thetaPhase L d i (reflectAxisZeroSite L d x) =
      thetaPhase L d i x + 1 - 2 * zmodCoord L (x 0) := by
  have h0 : (0 : Fin d) ∈ Finset.univ.filter (· < i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hi⟩
  rw [thetaPhase_def, thetaPhase_def, ← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0,
    Finset.sum_congr rfl fun k hk ↦ congrArg (zmodCoord L)
      (reflectAxisZeroSite_of_ne L d x (Finset.ne_of_mem_erase hk)),
    zmodCoord_reflectAxisZeroSite_zero, reflectAxisZeroSite_of_ne L d x (ne_of_gt hi)]; ring

/-! ### Majorana-pair rewrite of $\bar{H}_{\mathrm{int}}^{(\Lambda)}(0)$ -/

/-- Directional Majorana-pair contribution $\bar{H}_{\mathrm{int},j}^{(\Lambda)}$ to
$\bar{H}_{\mathrm{int}}^{(\Lambda)}(0)$ (`main.tex` Equation (5.4)). -/
noncomputable def intDirMajoranaStep (L d : ℕ) [NeZero L] (g : ℝ) (j : Fin d) : FockOp L d :=
  ((g / 4 : ℝ) : ℂ) • ∑ x : Site L d,
    ((majoranaPairOp1 L d x + majoranaPairOp1 L d (x + unitVec L d j)) ^ 2 -
      (majoranaPairOp2 L d x - majoranaPairOp2 L d (x + unitVec L d j)) ^ 2)
theorem intDirMajoranaStep_def (L d : ℕ) [NeZero L] (g : ℝ) (j : Fin d) :
    intDirMajoranaStep L d g j = ((g / 4 : ℝ) : ℂ) • ∑ x : Site L d,
      ((majoranaPairOp1 L d x + majoranaPairOp1 L d (x + unitVec L d j)) ^ 2 -
        (majoranaPairOp2 L d x - majoranaPairOp2 L d (x + unitVec L d j)) ^ 2) := by rfl

private theorem cooperPairOp_mul_self (L d : ℕ) [NeZero L] (x : Site L d) :
    cooperPairOp L d x * cooperPairOp L d x = 0 := by
  rw [cooperPairOp_def, Matrix.mul_assoc, ← Matrix.mul_assoc (annihilateOp L d x .up),
    annihilateOp_comm_neg L d x x .up .down, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, annihilateOp_mul_self]; simp
private theorem isEvenFockOp_cooperPairOp (L d : ℕ) [NeZero L] (x : Site L d) :
    IsEvenFockOp (cooperPairOp L d x) := by
  rw [cooperPairOp_def]
  exact (isOddFockOp_annihilateOp L d x .down).mul_odd (isOddFockOp_annihilateOp L d x .up)
private theorem inModeAlg_majoranaPairOp1 {L d : ℕ} [NeZero L] {S : Set (Mode L d)}
    {x : Site L d} (hup : (x, Spin.up) ∈ S) (hdn : (x, Spin.down) ∈ S) :
    InModeAlg L d S (majoranaPairOp1 L d x) := by
  rw [majoranaPairOp1_def, cooperPairOp_def, Matrix.conjTranspose_mul, conjTranspose_annihilateOp,
    conjTranspose_annihilateOp]
  exact ((inModeAlg_createOp hup).mul (inModeAlg_createOp hdn)).add
    ((inModeAlg_annihilateOp hdn).mul (inModeAlg_annihilateOp hup))
private theorem inModeAlg_majoranaPairOp2 {L d : ℕ} [NeZero L] {S : Set (Mode L d)}
    {x : Site L d} (hup : (x, Spin.up) ∈ S) (hdn : (x, Spin.down) ∈ S) :
    InModeAlg L d S (majoranaPairOp2 L d x) := by
  rw [majoranaPairOp2_def, cooperPairOp_def, Matrix.conjTranspose_mul, conjTranspose_annihilateOp,
    conjTranspose_annihilateOp]
  exact (((inModeAlg_createOp hup).mul (inModeAlg_createOp hdn)).sub
    ((inModeAlg_annihilateOp hdn).mul (inModeAlg_annihilateOp hup))).smul I
private theorem isEvenFockOp_majoranaPairOp1 (L d : ℕ) [NeZero L] (x : Site L d) :
    IsEvenFockOp (majoranaPairOp1 L d x) := by
  rw [majoranaPairOp1_def]
  exact (isEvenFockOp_cooperPairOp L d x).conjTranspose.add (isEvenFockOp_cooperPairOp L d x)
private theorem isEvenFockOp_majoranaPairOp2 (L d : ℕ) [NeZero L] (x : Site L d) :
    IsEvenFockOp (majoranaPairOp2 L d x) := by
  rw [majoranaPairOp2_def]
  exact ((isEvenFockOp_cooperPairOp L d x).conjTranspose.sub
    (isEvenFockOp_cooperPairOp L d x)).smul I
private theorem site_mode_disjoint {L d : ℕ} {x y : Site L d} (hne : x ≠ y) :
    Disjoint { m : Mode L d | m.1 = x } { m : Mode L d | m.1 = y } :=
  Set.disjoint_left.mpr fun _ (hx : _ = x) (hy : _ = y) ↦ hne (hx.symm.trans hy)
private theorem commute_majoranaPairOp1_of_ne (L d : ℕ) [NeZero L] {x y : Site L d}
    (hne : x ≠ y) : Commute (majoranaPairOp1 L d x) (majoranaPairOp1 L d y) :=
  (inModeAlg_majoranaPairOp1 (S := { m : Mode L d | m.1 = x }) rfl rfl).commute_of_isEven_left
    (site_mode_disjoint hne) (inModeAlg_majoranaPairOp1 rfl rfl)
    (isEvenFockOp_majoranaPairOp1 L d x)
private theorem commute_majoranaPairOp2_of_ne (L d : ℕ) [NeZero L] {x y : Site L d}
    (hne : x ≠ y) : Commute (majoranaPairOp2 L d x) (majoranaPairOp2 L d y) :=
  (inModeAlg_majoranaPairOp2 (S := { m : Mode L d | m.1 = x }) rfl rfl).commute_of_isEven_left
    (site_mode_disjoint hne) (inModeAlg_majoranaPairOp2 rfl rfl)
    (isEvenFockOp_majoranaPairOp2 L d x)

/-- On-site Majorana-pair square cancellation $(\Gamma_x^{(1)})^2 = (\Gamma_x^{(2)})^2$. -/
theorem majoranaPairOp1_sq_eq_majoranaPairOp2_sq (L d : ℕ) [NeZero L] (x : Site L d) :
    majoranaPairOp1 L d x ^ 2 = majoranaPairOp2 L d x ^ 2 := by
  have hcc : (cooperPairOp L d x)ᴴ * (cooperPairOp L d x)ᴴ = 0 := by
    simpa [Matrix.conjTranspose_mul] using
      congrArg Matrix.conjTranspose (cooperPairOp_mul_self L d x)
  rw [majoranaPairOp1_def, majoranaPairOp2_def, sq, sq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, I_mul_I, neg_one_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hcc,
    cooperPairOp_mul_self L d x, zero_add, add_zero, sub_zero, zero_sub, neg_sub]; abel

/-- Cross-term Majorana identity on distinct sites $x \ne y$ (`main.tex` Equations (5.3)–(5.4)). -/
theorem majoranaPair_cross_identity (L d : ℕ) [NeZero L] {x y : Site L d} (hne : x ≠ y) :
    (majoranaPairOp1 L d x + majoranaPairOp1 L d y) ^ 2 -
        (majoranaPairOp2 L d x - majoranaPairOp2 L d y) ^ 2 -
        (majoranaPairOp1 L d x ^ 2 - majoranaPairOp2 L d x ^ 2) -
        (majoranaPairOp1 L d y ^ 2 - majoranaPairOp2 L d y ^ 2) =
      (4 : ℂ) • intBondOp (0 : GaugeField L d) s(x, y) := by
  have hc : Commute (cooperPairOp L d y)ᴴ (cooperPairOp L d x) := by
    rw [cooperPairOp_def, cooperPairOp_def, Matrix.conjTranspose_mul, conjTranspose_annihilateOp,
      conjTranspose_annihilateOp]
    exact (((inModeAlg_createOp (S := { m : Mode L d | m.1 = y }) rfl).mul
      (inModeAlg_createOp rfl)).commute_of_isEven_left (site_mode_disjoint hne.symm)
      ((inModeAlg_annihilateOp rfl).mul (inModeAlg_annihilateOp rfl))
      ((isOddFockOp_createOp L d y .up).mul_odd (isOddFockOp_createOp L d y .down)))
  have hlhs : (majoranaPairOp1 L d x + majoranaPairOp1 L d y) ^ 2 -
        (majoranaPairOp2 L d x - majoranaPairOp2 L d y) ^ 2 -
        (majoranaPairOp1 L d x ^ 2 - majoranaPairOp2 L d x ^ 2) -
        (majoranaPairOp1 L d y ^ 2 - majoranaPairOp2 L d y ^ 2) =
      (2 : ℂ) • (majoranaPairOp1 L d x * majoranaPairOp1 L d y +
        majoranaPairOp2 L d x * majoranaPairOp2 L d y) := by
    ext s t; simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      (commute_majoranaPairOp1_of_ne L d hne).eq, (commute_majoranaPairOp2_of_ne L d hne).eq,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hlhs, majoranaPairOp1_def, majoranaPairOp1_def, majoranaPairOp2_def, majoranaPairOp2_def,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, I_mul_I, neg_one_smul, intBondOp_mk]
  simp only [GaugeField.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, neg_sub, ← hc.eq]
  ext s t; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private theorem one_ne_zero_zmod {L : ℕ} [NeZero L] : (1 : ZMod (2 * L)) ≠ 0 := fun h0 ↦ by
  have _ : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_one'' (by have := Nat.pos_of_ne_zero (NeZero.ne L); omega), ZMod.val_zero] at hv
  omega
private theorem add_unitVec_inj {L d : ℕ} [NeZero L] {x : Site L d} {i j : Fin d}
    (h : x + unitVec L d i = x + unitVec L d j) : i = j := by
  have hi := congrFun (add_left_cancel h) i; simp only [unitVec_apply, ↓reduceIte] at hi
  by_contra hne; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hne] at hi
  exact one_ne_zero_zmod hi
private theorem unitVec_add_unitVec_ne_zero {L d : ℕ} (hL : 2 ≤ L) (i j : Fin d) :
    unitVec L d i + unitVec L d j ≠ 0 := fun h ↦ by
  have _ : NeZero (2 * L) := ⟨by omega⟩; have _ : NeZero L := ⟨by omega⟩
  have hi := congrFun h i; simp only [Pi.add_apply, Pi.zero_apply, unitVec_apply, ↓reduceIte] at hi
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte] at hi
    have hv := congrArg ZMod.val (show ((2 : ℕ) : ZMod (2 * L)) = 0 by
      simpa [one_add_one_eq_two] using hi)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hij, add_zero] at hi; exact one_ne_zero_zmod hi
private theorem mem_bonds_unitVec {L d : ℕ} [NeZero L] (x : Site L d) (i : Fin d) :
    s(x, x + unitVec L d i) ∈ nearestNeighborBonds L d := by
  rw [mem_nearestNeighborBonds_iff, isNearestNeighborBond_mk, isNearestNeighbor_iff]
  exact ⟨i, Or.inl rfl⟩

private theorem directed_bond_sum_ge_two {L d : ℕ} [NeZero L] (hL : 2 ≤ L) {M : Type*}
    [AddCommMonoid M] (f : Sym2 (Site L d) → M) :
    ∑ b ∈ nearestNeighborBonds L d, f b =
      ∑ x : Site L d, ∑ i : Fin d, f s(x, x + unitVec L d i) := by
  have _ : NeZero (2 * L) := ⟨by omega⟩
  let φ : Site L d × Fin d → { b // b ∈ nearestNeighborBonds L d } :=
    fun p ↦ ⟨s(p.1, p.1 + unitVec L d p.2), mem_bonds_unitVec p.1 p.2⟩
  have hbij : Function.Bijective φ := ⟨fun ⟨x, i⟩ ⟨y, j⟩ h ↦ by
    rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp h) with ⟨rfl, hij⟩ | ⟨hxy, hyx⟩
    · exact Prod.ext rfl (add_unitVec_inj hij)
    · exact False.elim (unitVec_add_unitVec_ne_zero hL i j
        (add_left_cancel (by rw [← add_assoc, hyx, ← hxy, add_zero]))),
    fun ⟨b, hb⟩ ↦ by
      rw [mem_nearestNeighborBonds_iff] at hb; obtain ⟨p, hp⟩ :
          ∃ p : Site L d × Fin d, s(p.1, p.1 + unitVec L d p.2) = b :=
        Sym2.ind (fun x y hxy ↦ by
          rw [isNearestNeighborBond_mk, isNearestNeighbor_iff] at hxy
          rcases hxy with ⟨i, rfl | rfl⟩ <;> [exact ⟨(x, i), rfl⟩; exact ⟨(y, i), Sym2.eq_swap⟩])
          b hb
      exact ⟨p, Subtype.ext hp⟩⟩
  rw [← Finset.sum_coe_sort (nearestNeighborBonds L d),
    ← (Equiv.ofBijective φ hbij).sum_comp (fun b ↦ f b.1)]
  exact Fintype.sum_prod_type (fun p ↦ f s(p.1, p.1 + unitVec L d p.2))

private theorem two_nsmul_bond_sum_one (d : ℕ) {M : Type*} [AddCommMonoid M]
    (f : Sym2 (Site 1 d) → M) :
    2 • ∑ b ∈ nearestNeighborBonds 1 d, f b =
      ∑ x : Site 1 d, ∑ i : Fin d, f s(x, x + unitVec 1 d i) := by
  have htwice : ∀ (u : Site 1 d) (i : Fin d), u + unitVec 1 d i + unitVec 1 d i = u := fun u i ↦ by
    ext j; simp only [Pi.add_apply, unitVec_apply]; split_ifs
    · rw [add_assoc, show (1 : ZMod (2 * 1)) + 1 = 0 by decide, add_zero]
    · simp
  let φ : Site 1 d × Fin d → Sym2 (Site 1 d) := fun p ↦ s(p.1, p.1 + unitVec 1 d p.2)
  rw [← Fintype.sum_prod_type (fun p : Site 1 d × Fin d ↦ f (φ p)),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := nearestNeighborBonds 1 d)
      (fun p _ ↦ mem_bonds_unitVec p.1 p.2) (fun p ↦ f (φ p)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [Finset.sum_congr rfl (fun p hp ↦ show f (φ p) = f b from
    congrArg f (Finset.mem_filter.mp hp).2), Finset.sum_const]
  rw [mem_nearestNeighborBonds_iff] at hb; refine Sym2.ind (fun x y hxy ↦ ?_) b hb
  rw [isNearestNeighborBond_mk, isNearestNeighbor_iff] at hxy
  have hcard : ∀ (u : Site 1 d) (i : Fin d),
      (Finset.univ.filter (fun p : Site 1 d × Fin d ↦ φ p = s(u, u + unitVec 1 d i))).card = 2 :=
    fun u i ↦ by
      rw [show Finset.univ.filter (fun p : Site 1 d × Fin d ↦ φ p = s(u, u + unitVec 1 d i)) =
          {(u, i), (u + unitVec 1 d i, i)} by
        ext ⟨z, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, φ, Sym2.eq_iff, Prod.mk.injEq]; refine ⟨?_, ?_⟩
        · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
          · exact Or.inl ⟨rfl, add_unitVec_inj (L := 1) hj⟩
          · exact Or.inr ⟨rfl, add_unitVec_inj (L := 1) (x := u + unitVec 1 d i)
              (by rw [hj, htwice])⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, htwice u j⟩]
      exact Finset.card_pair fun heq ↦ ((isNearestNeighbor_iff u (u + unitVec 1 d i)).mpr
        ⟨i, Or.inl rfl⟩).ne (congrArg Prod.fst heq)
  rcases hxy with ⟨i, hxy | hxy⟩ <;> subst hxy <;> [rw [hcard x i]; rw [Sym2.eq_swap, hcard y i]]

private theorem sum_intDirMajoranaStep_eq_directed (L d : ℕ) [NeZero L] (g : ℝ) :
    ∑ j : Fin d, intDirMajoranaStep L d g j =
      (g : ℂ) • ∑ x : Site L d, ∑ j : Fin d,
        intBondOp (0 : GaugeField L d) s(x, x + unitVec L d j) := by
  have hterm : ∀ (x : Site L d) (j : Fin d),
      (majoranaPairOp1 L d x + majoranaPairOp1 L d (x + unitVec L d j)) ^ 2 -
          (majoranaPairOp2 L d x - majoranaPairOp2 L d (x + unitVec L d j)) ^ 2 =
        (4 : ℂ) • intBondOp (0 : GaugeField L d) s(x, x + unitVec L d j) := fun x j ↦ by
    simpa [majoranaPairOp1_sq_eq_majoranaPairOp2_sq] using majoranaPair_cross_identity L d
      (((isNearestNeighbor_iff x (x + unitVec L d j)).mpr ⟨j, Or.inl rfl⟩).ne)
  simp_rw [intDirMajoranaStep_def, hterm, ← Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; congr 1; push_cast; ring

/-- Exact Majorana-pair identity for $\bar{H}_{\mathrm{int}}^{(\Lambda)}(0)$ when $L \ge 2$
(`main.tex` Equation (5.3)), noting that the on-site difference sum vanishes identically. -/
theorem barIntHamiltonian_eq_sum_intDirMajoranaStep (L d : ℕ) [NeZero L] (hL : 2 ≤ L) (g : ℝ) :
    barIntHamiltonian L d g 0 = ∑ j : Fin d, intDirMajoranaStep L d g j -
      (((d : ℝ) * g / 2 : ℝ) : ℂ) • ∑ x : Site L d,
        (majoranaPairOp1 L d x ^ 2 - majoranaPairOp2 L d x ^ 2) := by
  have hzero : ∑ x : Site L d, (majoranaPairOp1 L d x ^ 2 - majoranaPairOp2 L d x ^ 2) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [majoranaPairOp1_sq_eq_majoranaPairOp2_sq, sub_self]
  rw [hzero, smul_zero, sub_zero, barIntHamiltonian_def, directed_bond_sum_ge_two hL,
    sum_intDirMajoranaStep_eq_directed]

/-- At $L = 1$, each bond is traversed twice in the directed sum, yielding a factor $1/2$. -/
theorem barIntHamiltonian_one_eq_half_sum_intDirMajoranaStep (d : ℕ) (g : ℝ) :
    barIntHamiltonian 1 d g 0 = ((1 / 2 : ℝ) : ℂ) • ∑ j : Fin d, intDirMajoranaStep 1 d g j := by
  rw [barIntHamiltonian_def, sum_intDirMajoranaStep_eq_directed, ← two_nsmul_bond_sum_one,
    ← Nat.cast_smul_eq_nsmul ℂ 2, smul_smul, smul_smul]; congr 1; push_cast; ring

/-! ### Section 5 unitaries $U_1^{(\Lambda)}$, $u_{x,\sigma}$, $U_{\mathrm{odd}}^{(\Lambda)}$, and
$\tilde{U}_1^{(\Lambda)}$ -/

private theorem annihilateOp_entry_ne_zero_implies {L d : ℕ} [NeZero L] (x : Site L d)
    (σ : Spin) {s t : FockState L d} (h : annihilateOp L d x σ s t ≠ 0) :
    (x, σ) ∉ s ∧ t = insert (x, σ) s := by
  classical
  have hns : (numberOp L d x σ * annihilateOp L d x σ) s t = 0 := by
    rw [numberOp_mul_annihilateOp_self, Matrix.zero_apply]
  have hnt : (annihilateOp L d x σ * numberOp L d x σ) s t = annihilateOp L d x σ s t := by
    rw [annihilateOp_mul_numberOp_self]
  rw [numberOp_eq_diagonal, Matrix.diagonal_mul] at hns
  rw [numberOp_eq_diagonal, Matrix.mul_diagonal] at hnt
  have hxs : (x, σ) ∉ s := fun hm ↦ by rw [ite_eq_left hm, one_mul] at hns; exact h hns
  have hxt : (x, σ) ∈ t := by by_contra hn; rw [ite_eq_right hn, mul_zero] at hnt; exact h hnt.symm
  refine ⟨hxs, ?_⟩; ext m; rw [Finset.mem_insert]
  by_cases hm : m = (x, σ)
  · subst hm; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hxt⟩
  · have hc := congrFun (congrFun (commute_numberOp_annihilateOp_of_ne L d hm).eq s) t
    rw [numberOp_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at hc
    by_cases hms : m ∈ s <;> by_cases hmt : m ∈ t <;> simp_all

private theorem diagonal_conjTranspose_fun {n : Type*} [DecidableEq n] (f : n → ℂ) :
    (Matrix.diagonal f)ᴴ = Matrix.diagonal (fun s ↦ star (f s)) := by
  rw [Matrix.diagonal_conjTranspose]; rfl
private theorem smul_diagonal {n R : Type*} [DecidableEq n] [CommRing R] (c : R) (f : n → R) :
    c • Matrix.diagonal f = Matrix.diagonal (fun s ↦ c * f s) := by
  ext s t; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> simp
private theorem exp_diagonal_complex {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun s ↦ Complex.exp (v s)) := by
  rw [Matrix.exp_diagonal, Pi.exp_def, Complex.exp_eq_exp_ℂ]
private theorem commute_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (f g : n → R) : Commute (Matrix.diagonal f) (Matrix.diagonal g) := by
  change Matrix.diagonal f * Matrix.diagonal g = Matrix.diagonal g * Matrix.diagonal f
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext s; exact mul_comm _ _
private theorem noncommProd_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {ι : Type*} (t : Finset ι) (f : ι → n → R)
    (hcomm : (↑t : Set ι).Pairwise (Function.onFun Commute fun i ↦ Matrix.diagonal (f i))) :
    t.noncommProd (fun i ↦ Matrix.diagonal (f i)) hcomm =
      Matrix.diagonal (fun s ↦ ∏ i ∈ t, f i s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Matrix.diagonal_one]
  | @insert a t ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih, Matrix.diagonal_mul_diagonal]
    congr 1; ext s; rw [Finset.prod_insert ha]

/-- Number of axes $j > 0$ along which $x^{(j)}$ is even (`main.tex` Equations (5.14)–(5.15)). -/
noncomputable def evenAxisCount (L d : ℕ) (x : Site L d) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin d ↦ 0 < (j : ℕ) ∧ Even (zmodCoord L (x j))).card
theorem evenAxisCount_def (L d : ℕ) (x : Site L d) :
    evenAxisCount L d x = by
      classical
      exact (Finset.univ.filter fun j : Fin d ↦ 0 < (j : ℕ) ∧ Even (zmodCoord L (x j))).card := by
  classical rfl

/-- Unitary $U_1^{(\Lambda)} = \prod_{j=1}^{d-1} \prod_{x^{(j)}\text{ even},\,\sigma}
e^{(i\pi/2) n_{x,\sigma}}$ (`main.tex` Equation (5.15)). -/
noncomputable def realEvenPiHalfUnitary (L d : ℕ) : FockOp L d :=
  Matrix.diagonal (fun s : FockState L d ↦ ∏ m ∈ s, I ^ evenAxisCount L d m.1)
theorem realEvenPiHalfUnitary_def (L d : ℕ) :
    realEvenPiHalfUnitary L d =
      Matrix.diagonal (fun s : FockState L d ↦ ∏ m ∈ s, I ^ evenAxisCount L d m.1) := by rfl
@[simp] theorem realEvenPiHalfUnitary_apply (L d : ℕ) (s t : FockState L d) :
    realEvenPiHalfUnitary L d s t =
      if s = t then ∏ m ∈ s, I ^ evenAxisCount L d m.1 else 0 := Matrix.diagonal_apply _ s t
private theorem star_pow_I_mul_self (k : ℕ) : star (I ^ k) * (I ^ k) = 1 := by
  rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow]
@[simp] theorem realEvenPiHalfUnitary_mul_conjTranspose (L d : ℕ) [NeZero L] :
    realEvenPiHalfUnitary L d * (realEvenPiHalfUnitary L d)ᴴ = 1 := by
  rw [realEvenPiHalfUnitary_def, diagonal_conjTranspose_fun, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext s; rw [star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ ↦ by rw [mul_comm]; exact star_pow_I_mul_self _
@[simp] theorem conjTranspose_mul_realEvenPiHalfUnitary (L d : ℕ) [NeZero L] :
    (realEvenPiHalfUnitary L d)ᴴ * realEvenPiHalfUnitary L d = 1 := by
  rw [realEvenPiHalfUnitary_def, diagonal_conjTranspose_fun, (commute_diagonal _ _).eq,
    ← diagonal_conjTranspose_fun, ← realEvenPiHalfUnitary_def]
  exact realEvenPiHalfUnitary_mul_conjTranspose L d
theorem commute_exp_piHalf_numberOp (L d : ℕ) [NeZero L] (m₁ m₂ : Mode L d) :
    Commute
      (NormedSpace.exp ((((Real.pi / 2 : ℝ) : ℂ) * I) • numberOp L d m₁.1 m₁.2))
      (NormedSpace.exp ((((Real.pi / 2 : ℝ) : ℂ) * I) • numberOp L d m₂.1 m₂.2)) :=
  (((commute_numberOp L d m₁.1 m₂.1 m₁.2 m₂.2).smul_left _).smul_right _).exp_right.exp_left

/-- Product-of-exponentials formula matching Equations (5.14)–(5.15) of `main.tex`. -/
theorem realEvenPiHalfUnitary_eq_prod_exp (L d : ℕ) [NeZero L] :
    realEvenPiHalfUnitary L d =
      by classical
      exact (Finset.univ.filter (fun j : Fin d ↦ 0 < (j : ℕ))).noncommProd
        (fun j ↦ (Finset.univ.filter (fun m : Mode L d ↦ Even (zmodCoord L (m.1 j)))).noncommProd
          (fun m ↦ NormedSpace.exp ((((Real.pi / 2 : ℝ) : ℂ) * I) • numberOp L d m.1 m.2))
          (fun _ _ _ _ _ ↦ commute_exp_piHalf_numberOp L d _ _))
        (fun _ _ _ _ _ ↦ Finset.noncommProd_commute _ _ _ _ fun _ _ ↦
          (Finset.noncommProd_commute _ _ _ _ fun _ _ ↦
            (commute_exp_piHalf_numberOp L d _ _).symm).symm) := by
  classical
  have hexp : ∀ m : Mode L d,
      NormedSpace.exp ((((Real.pi / 2 : ℝ) : ℂ) * I) • numberOp L d m.1 m.2) =
        Matrix.diagonal (fun s : FockState L d ↦ if m ∈ s then I else 1) := fun m ↦ by
    rw [numberOp_eq_diagonal, smul_diagonal, exp_diagonal_complex]
    congr 1; ext s; split_ifs <;> simp [Complex.exp_pi_div_two_mul_I]
  let diagFn : Fin d → FockState L d → ℂ := fun j s ↦
    ∏ m ∈ Finset.univ.filter (fun m : Mode L d ↦ Even (zmodCoord L (m.1 j))),
      if m ∈ s then I else 1
  have hcomm : (↑(Finset.univ.filter (fun j : Fin d ↦ 0 < (j : ℕ))) : Set (Fin d)).Pairwise
      (Function.onFun Commute fun j ↦ Matrix.diagonal (diagFn j)) := fun _ _ _ _ _ ↦
    commute_diagonal _ _
  have houter : realEvenPiHalfUnitary L d =
      (Finset.univ.filter (fun j : Fin d ↦ 0 < (j : ℕ))).noncommProd
        (fun j ↦ Matrix.diagonal (diagFn j)) hcomm := by
    rw [noncommProd_diagonal _ diagFn hcomm, realEvenPiHalfUnitary_def]; congr 1; ext s
    have hswap : ∀ j : Fin d, diagFn j s =
        ∏ m ∈ s, if Even (zmodCoord L (m.1 j)) then (I : ℂ) else 1 := fun j ↦ by
      dsimp only [diagFn]; rw [← Finset.prod_filter (p := fun m : Mode L d ↦ m ∈ s),
        ← Finset.prod_filter (p := fun m : Mode L d ↦ Even (zmodCoord L (m.1 j)))]
      congr 1; ext m; simp [and_comm]
    simp_rw [hswap]; rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [← Finset.prod_filter (p := fun j : Fin d ↦ Even (zmodCoord L (m.1 j))), Finset.prod_const,
      Finset.filter_filter, evenAxisCount_def]
  rw [houter]; refine Finset.noncommProd_congr rfl (fun j _ ↦ ?_) _
  have hcomm' : (↑(Finset.univ.filter (fun m : Mode L d ↦ Even (zmodCoord L (m.1 j)))) :
      Set (Mode L d)).Pairwise (Function.onFun Commute
        fun m ↦ Matrix.diagonal (fun s : FockState L d ↦ if m ∈ s then I else 1)) :=
    fun _ _ _ _ _ ↦ commute_diagonal _ _
  dsimp only [diagFn]; rw [← noncommProd_diagonal _ _ hcomm']
  exact Finset.noncommProd_congr (by ext m; simp) (fun m _ ↦ (hexp m).symm) _

theorem conj_realEvenPiHalfUnitary_annihilateOp (L d : ℕ) [NeZero L] (x : Site L d) (σ : Spin) :
    (realEvenPiHalfUnitary L d)ᴴ * annihilateOp L d x σ * realEvenPiHalfUnitary L d =
      (I ^ evenAxisCount L d x) • annihilateOp L d x σ := by
  ext s t; rw [realEvenPiHalfUnitary_def, diagonal_conjTranspose_fun, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases ha : annihilateOp L d x σ s t = 0
  · simp [ha]
  · obtain ⟨hxs, rfl⟩ := annihilateOp_entry_ne_zero_implies x σ ha
    rw [Finset.prod_insert hxs, star_prod]; dsimp only
    have hunit : (∏ m ∈ s, star (I ^ evenAxisCount L d m.1)) *
        (∏ m ∈ s, I ^ evenAxisCount L d m.1) = 1 := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun _ _ ↦ star_pow_I_mul_self _
    linear_combination (I ^ evenAxisCount L d x * annihilateOp L d x σ s (insert (x, σ) s)) * hunit

theorem conj_realEvenPiHalfUnitary_createOp (L d : ℕ) [NeZero L] (x : Site L d) (σ : Spin) :
    (realEvenPiHalfUnitary L d)ᴴ * createOp L d x σ * realEvenPiHalfUnitary L d =
      ((-I) ^ evenAxisCount L d x) • createOp L d x σ := by
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_annihilateOp, Matrix.conjTranspose_smul, star_pow, Complex.star_def,
    Complex.conj_I, Matrix.mul_assoc] using
    congrArg Matrix.conjTranspose (conj_realEvenPiHalfUnitary_annihilateOp L d x σ)

/-- Particle-hole site operator $u_{x,\sigma}$ (`main.tex` Equation (5.18)). -/
noncomputable def particleHoleSiteUnitary (L d : ℕ) [NeZero L] (m : Mode L d) : FockOp L d :=
  Matrix.diagonal (fun s : FockState L d ↦ (-1 : ℂ) ^ (s.erase m).card) *
    (createOp L d m.1 m.2 + annihilateOp L d m.1 m.2)
theorem particleHoleSiteUnitary_def (L d : ℕ) [NeZero L] (m : Mode L d) :
    particleHoleSiteUnitary L d m =
      Matrix.diagonal (fun s : FockState L d ↦ (-1 : ℂ) ^ (s.erase m).card) *
        (createOp L d m.1 m.2 + annihilateOp L d m.1 m.2) := by rfl
theorem commute_one_sub_two_numberOp (L d : ℕ) [NeZero L] (m₁ m₂ : Mode L d) :
    Commute (1 - (2 : ℂ) • numberOp L d m₁.1 m₁.2) (1 - (2 : ℂ) • numberOp L d m₂.1 m₂.2) := by
  change _ = _; simp only [mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul,
    (commute_numberOp L d m₁.1 m₂.1 m₁.2 m₂.2).eq]; abel

/-- Product formula for $u_{x,\sigma}$ matching Equation (5.18) of `main.tex`. -/
theorem particleHoleSiteUnitary_eq_prod (L d : ℕ) [NeZero L] (m : Mode L d) :
    particleHoleSiteUnitary L d m =
      (Finset.univ.erase m).noncommProd (fun m' ↦ 1 - (2 : ℂ) • numberOp L d m'.1 m'.2)
        (fun _ _ _ _ _ ↦ commute_one_sub_two_numberOp L d _ _) *
        (createOp L d m.1 m.2 + annihilateOp L d m.1 m.2) := by
  rw [particleHoleSiteUnitary_def]; congr 1
  let diagF : Mode L d → FockState L d → ℂ := fun m' s ↦ if m' ∈ s then (-1 : ℂ) else 1
  have hfactor : ∀ m' : Mode L d, 1 - (2 : ℂ) • numberOp L d m'.1 m'.2 =
      Matrix.diagonal (diagF m') := fun m' ↦ by
    ext s t; rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, numberOp_eq_diagonal,
      Matrix.diagonal_apply, Matrix.diagonal_apply, smul_eq_mul]; dsimp only [diagF]
    split_ifs <;> norm_num
  have hcomm : (↑(Finset.univ.erase m) : Set (Mode L d)).Pairwise
      (Function.onFun Commute fun m' ↦ Matrix.diagonal (diagF m')) := fun _ _ _ _ _ ↦
    commute_diagonal _ _
  have hprod : (Finset.univ.erase m).noncommProd (fun m' ↦ 1 - (2 : ℂ) • numberOp L d m'.1 m'.2)
        (fun _ _ _ _ _ ↦ commute_one_sub_two_numberOp L d _ _) =
      (Finset.univ.erase m).noncommProd (fun m' ↦ Matrix.diagonal (diagF m')) hcomm :=
    Finset.noncommProd_congr rfl (fun m' _ ↦ hfactor m') _
  rw [hprod, noncommProd_diagonal _ diagF hcomm]; congr 1; ext s
  simp only [diagF, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 2; ext m'; simp [and_comm]

private noncomputable def particleHoleSign (L d : ℕ) (m : Mode L d) : FockOp L d :=
  Matrix.diagonal (fun s : FockState L d ↦ (-1 : ℂ) ^ (s.erase m).card)
private theorem particleHoleSign_conjTranspose (L d : ℕ) (m : Mode L d) :
    (particleHoleSign L d m)ᴴ = particleHoleSign L d m := by
  rw [particleHoleSign, diagonal_conjTranspose_fun]; congr 1; ext s; simp
private theorem particleHoleSign_mul_self (L d : ℕ) [NeZero L] (m : Mode L d) :
    particleHoleSign L d m * particleHoleSign L d m = 1 := by
  rw [particleHoleSign, Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2
  ext s; rw [← pow_add, ← two_mul, pow_mul]; norm_num
private theorem particleHoleSwap_mul_self (L d : ℕ) [NeZero L] (m : Mode L d) :
    (createOp L d m.1 m.2 + annihilateOp L d m.1 m.2) *
      (createOp L d m.1 m.2 + annihilateOp L d m.1 m.2) = 1 := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, createOp_mul_self, annihilateOp_mul_self,
    zero_add, add_zero, add_comm, annihilateOp_mul_createOp_add_swap]; simp
private theorem particleHoleSign_commute_annihilate (L d : ℕ) [NeZero L] (m : Mode L d) :
    Commute (particleHoleSign L d m) (annihilateOp L d m.1 m.2) := by
  classical
  change _ = _; ext s t; rw [particleHoleSign, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases ha : annihilateOp L d m.1 m.2 s t = 0
  · simp [ha]
  · obtain ⟨hms, rfl⟩ := annihilateOp_entry_ne_zero_implies m.1 m.2 ha
    rw [show (m.1, m.2) = m from rfl, Finset.erase_insert hms, Finset.erase_eq_of_notMem hms,
      mul_comm]
private theorem particleHoleSiteUnitary_eq (L d : ℕ) [NeZero L] (m : Mode L d) :
    particleHoleSiteUnitary L d m =
      particleHoleSign L d m * (createOp L d m.1 m.2 + annihilateOp L d m.1 m.2) := rfl
private theorem particleHoleSign_commute_swap (L d : ℕ) [NeZero L] (m : Mode L d) :
    Commute (particleHoleSign L d m) (createOp L d m.1 m.2 + annihilateOp L d m.1 m.2) := by
  have hc : Commute (particleHoleSign L d m) (createOp L d m.1 m.2) := by
    change _ = _
    simpa only [Matrix.conjTranspose_mul, particleHoleSign_conjTranspose,
      conjTranspose_annihilateOp] using
      (congrArg Matrix.conjTranspose (particleHoleSign_commute_annihilate L d m).eq).symm
  exact hc.add_right (particleHoleSign_commute_annihilate L d m)
@[simp] theorem conjTranspose_particleHoleSiteUnitary (L d : ℕ) [NeZero L] (m : Mode L d) :
    (particleHoleSiteUnitary L d m)ᴴ = particleHoleSiteUnitary L d m := by
  rw [particleHoleSiteUnitary_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
    conjTranspose_createOp, conjTranspose_annihilateOp, particleHoleSign_conjTranspose, add_comm,
    (particleHoleSign_commute_swap L d m).eq]
@[simp] theorem particleHoleSiteUnitary_mul_self (L d : ℕ) [NeZero L] (m : Mode L d) :
    particleHoleSiteUnitary L d m * particleHoleSiteUnitary L d m = 1 := by
  rw [particleHoleSiteUnitary_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (_ + _),
    ← (particleHoleSign_commute_swap L d m).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (particleHoleSign L d m), particleHoleSign_mul_self, Matrix.one_mul,
    particleHoleSwap_mul_self]

/-- Single-mode particle-hole conjugation identity (`main.tex` Equation (5.19)). -/
theorem conj_particleHoleSiteUnitary_annihilateOp (L d : ℕ) [NeZero L] (m : Mode L d)
    (y : Site L d) (σ' : Spin) :
    (particleHoleSiteUnitary L d m)ᴴ * annihilateOp L d y σ' * particleHoleSiteUnitary L d m =
      if (y, σ') = m then createOp L d y σ' else annihilateOp L d y σ' := by
  classical
  rw [conjTranspose_particleHoleSiteUnitary, particleHoleSiteUnitary_eq]
  set S := particleHoleSign L d m; set U := createOp L d m.1 m.2 + annihilateOp L d m.1 m.2
  have hassoc : ∀ X : FockOp L d, S * U * X * (S * U) = U * (S * X * S) * U := fun X ↦ by
    simp only [Matrix.mul_assoc]
    nth_rw 1 [← Matrix.mul_assoc S U, (particleHoleSign_commute_swap L d m).eq]
    simp only [Matrix.mul_assoc]; rfl
  by_cases hmeq : (y, σ') = m
  · rw [ite_eq_left hmeq, show y = m.1 from congrArg Prod.fst hmeq,
      show σ' = m.2 from congrArg Prod.snd hmeq]
    have h := annihilateOp_mul_createOp_add_swap L d m.1 m.1 m.2 m.2
    simp only [and_self, ↓reduceIte] at h
    have hSXS : S * annihilateOp L d m.1 m.2 * S = annihilateOp L d m.1 m.2 := by
      rw [(particleHoleSign_commute_annihilate L d m).eq, Matrix.mul_assoc,
        particleHoleSign_mul_self, Matrix.mul_one]
    rw [hassoc, hSXS]; simp only [U, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      annihilateOp_mul_self, Matrix.mul_zero, add_zero, eq_sub_of_add_eq h, Matrix.mul_sub,
      Matrix.mul_one]
    rw [← Matrix.mul_assoc (createOp L d m.1 m.2), createOp_mul_self, Matrix.zero_mul, sub_zero]
  · have hSXS : S * annihilateOp L d y σ' * S = -annihilateOp L d y σ' := by
      ext s t; dsimp only [S]
      rw [particleHoleSign, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
      by_cases ha : annihilateOp L d y σ' s t = 0
      · simp [ha]
      · obtain ⟨hms, rfl⟩ := annihilateOp_entry_ne_zero_implies y σ' ha
        have hnot : (y, σ') ∉ s.erase m := fun hm ↦ hms (Finset.mem_of_mem_erase hm)
        rw [Finset.erase_insert_of_ne hmeq, Finset.card_insert_of_notMem hnot, pow_succ]
        have hsq : (-1 : ℂ) ^ (s.erase m).card * (-1 : ℂ) ^ (s.erase m).card = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        linear_combination -annihilateOp L d y σ' s (insert (y, σ') s) * hsq
    have hca : createOp L d m.1 m.2 * annihilateOp L d y σ' =
        -(annihilateOp L d y σ' * createOp L d m.1 m.2) := by
      simpa using (congrArg Neg.neg (annihilateOp_mul_createOp_of_ne L d hmeq)).symm
    have hanti : U * annihilateOp L d y σ' = -(annihilateOp L d y σ' * U) := by
      rw [Matrix.add_mul, hca, annihilateOp_comm_neg L d m.1 y m.2 σ', Matrix.mul_add, neg_add]
    rw [ite_eq_right hmeq, hassoc, hSXS, Matrix.mul_neg, Matrix.neg_mul, hanti, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc, particleHoleSwap_mul_self, Matrix.mul_one]

/-- Odd-sublattice particle-hole transformation $U_{\mathrm{odd}}^{(\Lambda)}$
(`main.tex` Equation (5.20)). -/
noncomputable def oddSublatticeUnitary (L d : ℕ) [NeZero L] : FockOp L d :=
  ((Finset.univ.filter fun m : Mode L d ↦ IsOddSite L d m.1).toList.map
    (particleHoleSiteUnitary L d)).prod
theorem oddSublatticeUnitary_def (L d : ℕ) [NeZero L] :
    oddSublatticeUnitary L d =
      ((Finset.univ.filter fun m : Mode L d ↦ IsOddSite L d m.1).toList.map
        (particleHoleSiteUnitary L d)).prod := by rfl
private theorem list_prod_particleHole_unitary (L d : ℕ) [NeZero L] (l : List (Mode L d)) :
    let U := (l.map (particleHoleSiteUnitary L d)).prod; U * Uᴴ = 1 ∧ Uᴴ * U = 1 := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rcases ih with ⟨ih₁, ih₂⟩; dsimp only at ih₁ ih₂ ⊢
    rw [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul,
      conjTranspose_particleHoleSiteUnitary]
    refine ⟨?_, ?_⟩ <;> simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc _ _ (particleHoleSiteUnitary L d m), ih₁, Matrix.one_mul,
        particleHoleSiteUnitary_mul_self]
    · rw [← Matrix.mul_assoc (particleHoleSiteUnitary L d m), particleHoleSiteUnitary_mul_self,
        Matrix.one_mul, ih₂]
private theorem conj_list_prod_particleHole_annihilateOp (L d : ℕ) [NeZero L] :
    ∀ (l : List (Mode L d)), l.Nodup → ∀ (x : Site L d) (σ : Spin),
      ((l.map (particleHoleSiteUnitary L d)).prod)ᴴ * annihilateOp L d x σ *
          (l.map (particleHoleSiteUnitary L d)).prod =
        if (x, σ) ∈ l then createOp L d x σ else annihilateOp L d x σ
  | [], _, _, _ => by simp
  | m :: l, hnd, x, σ => by
    classical
    obtain ⟨hm_not, hl_nd⟩ := List.nodup_cons.mp hnd
    have ih := conj_list_prod_particleHole_annihilateOp L d l hl_nd
    rw [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
    rw [show (l.map (particleHoleSiteUnitary L d)).prodᴴ * (particleHoleSiteUnitary L d m)ᴴ *
        annihilateOp L d x σ *
        (particleHoleSiteUnitary L d m * (l.map (particleHoleSiteUnitary L d)).prod) =
        (l.map (particleHoleSiteUnitary L d)).prodᴴ *
          ((particleHoleSiteUnitary L d m)ᴴ * annihilateOp L d x σ *
            particleHoleSiteUnitary L d m) *
          (l.map (particleHoleSiteUnitary L d)).prod by simp only [Matrix.mul_assoc],
      conj_particleHoleSiteUnitary_annihilateOp]
    by_cases hxm : (x, σ) = m
    · rw [ite_eq_left hxm, ite_eq_left (by simp [hxm])]
      have hadj := congrArg Matrix.conjTranspose (ih x σ); rw [ite_eq_right (hxm ▸ hm_not)] at hadj
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        conjTranspose_annihilateOp, Matrix.mul_assoc] using hadj
    · rw [ite_eq_right hxm, ih x σ]; simp [List.mem_cons, hxm]
@[simp] theorem oddSublatticeUnitary_mul_conjTranspose (L d : ℕ) [NeZero L] :
    oddSublatticeUnitary L d * (oddSublatticeUnitary L d)ᴴ = 1 := by
  rw [oddSublatticeUnitary_def]; exact (list_prod_particleHole_unitary L d _).1
@[simp] theorem conjTranspose_mul_oddSublatticeUnitary (L d : ℕ) [NeZero L] :
    (oddSublatticeUnitary L d)ᴴ * oddSublatticeUnitary L d = 1 := by
  rw [oddSublatticeUnitary_def]; exact (list_prod_particleHole_unitary L d _).2

/-- Particle-hole transformation of $a_{x,\sigma}$ under $U_{\mathrm{odd}}^{(\Lambda)}$
(`main.tex` Equation (5.21)). -/
theorem conj_oddSublatticeUnitary_annihilateOp (L d : ℕ) [NeZero L] (x : Site L d) (σ : Spin) :
    (oddSublatticeUnitary L d)ᴴ * annihilateOp L d x σ * oddSublatticeUnitary L d =
      if IsOddSite L d x then createOp L d x σ else annihilateOp L d x σ := by
  rw [oddSublatticeUnitary_def,
    conj_list_prod_particleHole_annihilateOp L d _ (Finset.nodup_toList _) x σ]
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
theorem conj_oddSublatticeUnitary_createOp (L d : ℕ) [NeZero L] (x : Site L d) (σ : Spin) :
    (oddSublatticeUnitary L d)ᴴ * createOp L d x σ * oddSublatticeUnitary L d =
      if IsOddSite L d x then annihilateOp L d x σ else createOp L d x σ := by
  have h := congrArg Matrix.conjTranspose (conj_oddSublatticeUnitary_annihilateOp L d x σ)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_annihilateOp, ← Matrix.mul_assoc] at h; rw [h]; split_ifs <;> simp

/-- Combined unitary $\tilde{U}_1^{(\Lambda)} := U_1^{(\Lambda)} U_{\mathrm{odd}}^{(\Lambda)}$
(`main.tex` Equation (5.22)). -/
noncomputable def tildeU1Unitary (L d : ℕ) [NeZero L] : FockOp L d :=
  realEvenPiHalfUnitary L d * oddSublatticeUnitary L d
theorem tildeU1Unitary_def (L d : ℕ) [NeZero L] :
    tildeU1Unitary L d = realEvenPiHalfUnitary L d * oddSublatticeUnitary L d := by rfl
@[simp] theorem tildeU1Unitary_mul_conjTranspose (L d : ℕ) [NeZero L] :
    tildeU1Unitary L d * (tildeU1Unitary L d)ᴴ = 1 := by
  rw [tildeU1Unitary_def, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (oddSublatticeUnitary L d), oddSublatticeUnitary_mul_conjTranspose,
    Matrix.one_mul, realEvenPiHalfUnitary_mul_conjTranspose]
@[simp] theorem conjTranspose_mul_tildeU1Unitary (L d : ℕ) [NeZero L] :
    (tildeU1Unitary L d)ᴴ * tildeU1Unitary L d = 1 := by
  rw [tildeU1Unitary_def, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (realEvenPiHalfUnitary L d)ᴴ, conjTranspose_mul_realEvenPiHalfUnitary,
    Matrix.one_mul, conjTranspose_mul_oddSublatticeUnitary]
theorem conj_tildeU1Unitary_annihilateOp (L d : ℕ) [NeZero L] (x : Site L d) (σ : Spin) :
    (tildeU1Unitary L d)ᴴ * annihilateOp L d x σ * tildeU1Unitary L d =
      (I ^ evenAxisCount L d x) •
        (if IsOddSite L d x then createOp L d x σ else annihilateOp L d x σ) := by
  rw [tildeU1Unitary_def, Matrix.conjTranspose_mul]
  rw [show (oddSublatticeUnitary L d)ᴴ * (realEvenPiHalfUnitary L d)ᴴ * annihilateOp L d x σ *
      (realEvenPiHalfUnitary L d * oddSublatticeUnitary L d) =
      (oddSublatticeUnitary L d)ᴴ * ((realEvenPiHalfUnitary L d)ᴴ * annihilateOp L d x σ *
        realEvenPiHalfUnitary L d) * oddSublatticeUnitary L d by simp only [Matrix.mul_assoc],
    conj_realEvenPiHalfUnitary_annihilateOp, Matrix.mul_smul, Matrix.smul_mul,
    conj_oddSublatticeUnitary_annihilateOp]
theorem conj_tildeU1Unitary_createOp (L d : ℕ) [NeZero L] (x : Site L d) (σ : Spin) :
    (tildeU1Unitary L d)ᴴ * createOp L d x σ * tildeU1Unitary L d =
      ((-I) ^ evenAxisCount L d x) •
        (if IsOddSite L d x then annihilateOp L d x σ else createOp L d x σ) := by
  have h := congrArg Matrix.conjTranspose (conj_tildeU1Unitary_annihilateOp L d x σ)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_annihilateOp, Matrix.conjTranspose_smul, star_pow, Complex.star_def,
    Complex.conj_I, ← Matrix.mul_assoc] at h; rw [h]; split_ifs <;> simp
private theorem conj_tildeU1Unitary_mul {L d : ℕ} [NeZero L] (A B : FockOp L d) :
    (tildeU1Unitary L d)ᴴ * (A * B) * tildeU1Unitary L d =
      ((tildeU1Unitary L d)ᴴ * A * tildeU1Unitary L d) *
        ((tildeU1Unitary L d)ᴴ * B * tildeU1Unitary L d) := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (tildeU1Unitary L d) (tildeU1Unitary L d)ᴴ,
    tildeU1Unitary_mul_conjTranspose, Matrix.one_mul]
private theorem smul_mul_smul_fock {L d : ℕ} [NeZero L] (c₁ c₂ : ℂ) (A B : FockOp L d) :
    (c₁ • A) * (c₂ • B) = (c₁ * c₂) • (A * B) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
private theorem conj_tildeU1Unitary_cooperPairOp (L d : ℕ) [NeZero L] (x : Site L d) :
    (tildeU1Unitary L d)ᴴ * cooperPairOp L d x * tildeU1Unitary L d =
      ((-1 : ℂ) ^ evenAxisCount L d x) •
        (if IsOddSite L d x then -(cooperPairOp L d x)ᴴ else cooperPairOp L d x) := by
  conv_lhs => rw [cooperPairOp_def]
  rw [conj_tildeU1Unitary_mul, conj_tildeU1Unitary_annihilateOp,
    conj_tildeU1Unitary_annihilateOp, smul_mul_smul_fock, ← mul_pow, I_mul_I]
  congr 1; split_ifs
  · rw [createOp_comm_neg L d x x .down .up, ← conjTranspose_cooperPairOp]
  · rw [← cooperPairOp_def]
private theorem conj_tildeU1Unitary_cooperPairOp_conj (L d : ℕ) [NeZero L] (x : Site L d) :
    (tildeU1Unitary L d)ᴴ * (cooperPairOp L d x)ᴴ * tildeU1Unitary L d =
      ((-1 : ℂ) ^ evenAxisCount L d x) •
        (if IsOddSite L d x then -cooperPairOp L d x else (cooperPairOp L d x)ᴴ) := by
  have h := congrArg Matrix.conjTranspose (conj_tildeU1Unitary_cooperPairOp L d x)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, star_pow, star_neg, star_one, ← Matrix.mul_assoc] at h
  rw [h]; split_ifs <;> simp [cooperPairOp_def]
theorem conj_tildeU1Unitary_majoranaPairOp1 (L d : ℕ) [NeZero L] (x : Site L d) :
    (tildeU1Unitary L d)ᴴ * majoranaPairOp1 L d x * tildeU1Unitary L d =
      ((sublatticeSign L d x : ℂ) * (-1 : ℂ) ^ evenAxisCount L d x) • majoranaPairOp1 L d x := by
  rw [majoranaPairOp1_def, Matrix.mul_add, Matrix.add_mul,
    conj_tildeU1Unitary_cooperPairOp_conj, conj_tildeU1Unitary_cooperPairOp, sublatticeSign_eq_ite]
  by_cases hx : IsOddSite L d x <;> simp only [hx, ↓reduceIte, ← smul_add] <;> ext s t <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul] <;>
    push_cast <;> ring
theorem conj_tildeU1Unitary_majoranaPairOp2 (L d : ℕ) [NeZero L] (x : Site L d) :
    (tildeU1Unitary L d)ᴴ * majoranaPairOp2 L d x * tildeU1Unitary L d =
      ((-1 : ℂ) ^ evenAxisCount L d x) • majoranaPairOp2 L d x := by
  rw [majoranaPairOp2_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    conj_tildeU1Unitary_cooperPairOp_conj, conj_tildeU1Unitary_cooperPairOp]
  split_ifs <;> [rw [← smul_sub, smul_comm]; rw [← smul_sub, smul_comm]]; congr 2; abel

private theorem evenAxisCount_add_unitVec_zero (L d : ℕ) [NeZero d] (x : Site L d) :
    evenAxisCount L d (x + unitVec L d 0) = evenAxisCount L d x := by
  classical
  rw [evenAxisCount_def, evenAxisCount_def]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hj ↦ by
    simp [unitVec_apply, show j ≠ 0 from fun h0 ↦ by simp [h0] at hj]
private theorem I_pow_evenAxisCount_add_unitVec_of_pos (L d : ℕ) [NeZero L] [NeZero d]
    (x : Site L d) {i : Fin d} (hi : 0 < i) :
    I ^ evenAxisCount L d (x + unitVec L d i) =
      (if Even (zmodCoord L (x i)) then -I else I) * I ^ evenAxisCount L d x := by
  classical
  have hxi : (x + unitVec L d i) i = x i + 1 := by simp [unitVec_apply]
  have hev_step : Even (zmodCoord L (x i + 1)) ↔ ¬ Even (zmodCoord L (x i)) := by
    rw [Int.even_iff, Int.even_iff]; obtain ⟨k, hk⟩ := dvd_zmodCoord_add_sub L (x i) 1
    have hL : 1 ≤ (L : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    rw [show zmodCoord L (1 : ZMod (2 * L)) = 1 by
      simpa using zmodCoord_intCast_of_mem_Icc L (m := 1) ⟨by linarith, hL⟩] at hk; omega
  have hprod : ∀ y : Site L d, I ^ evenAxisCount L d y =
      ∏ j : Fin d, if 0 < (j : ℕ) ∧ Even (zmodCoord L (y j)) then I else 1 := fun y ↦ by
    rw [evenAxisCount_def, ← Finset.prod_const,
      ← Finset.prod_filter (p := fun j : Fin d ↦ 0 < (j : ℕ) ∧ Even (zmodCoord L (y j)))]
  have hprod_rest : ∏ j ∈ Finset.univ.erase i,
        (if 0 < (j : ℕ) ∧ Even (zmodCoord L ((x + unitVec L d i) j)) then (I : ℂ) else 1) =
      ∏ j ∈ Finset.univ.erase i,
        (if 0 < (j : ℕ) ∧ Even (zmodCoord L (x j)) then (I : ℂ) else 1) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [unitVec_apply, Finset.ne_of_mem_erase hj]
  rw [hprod, hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hprod_rest, hxi]
  have hi_pos : 0 < (i : ℕ) := Fin.pos_iff_ne_zero.mpr (ne_of_gt hi)
  by_cases hev : Even (zmodCoord L (x i))
  · rw [ite_eq_left hev, ite_eq_right fun h : 0 < (i : ℕ) ∧ Even _ ↦ hev_step.mp h.2 hev,
      one_mul, ite_eq_left ⟨hi_pos, hev⟩, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  · rw [ite_eq_right hev, ite_eq_left ⟨hi_pos, hev_step.mpr hev⟩,
      ite_eq_right fun h : 0 < (i : ℕ) ∧ Even _ ↦ hev h.2, one_mul]
private theorem evenAxisCount_add_unitVec_pos_parity (L d : ℕ) [NeZero L] [NeZero d]
    (x : Site L d) {j : Fin d} (hj : 0 < j) :
    (-1 : ℂ) ^ evenAxisCount L d (x + unitVec L d j) = -((-1 : ℂ) ^ evenAxisCount L d x) := by
  have h := congrArg (· ^ 2) (I_pow_evenAxisCount_add_unitVec_of_pos L d x hj)
  have hpow : ∀ n : ℕ, (I ^ n) ^ 2 = (-1 : ℂ) ^ n := fun n ↦ by
    rw [← pow_mul, mul_comm n 2, pow_mul, I_sq]
  rw [hpow, mul_pow, hpow] at h; rw [h]; split_ifs <;> simp [I_sq]

/-- Spin-dependent sublattice sign $\upsilon_\sigma(x) := \upsilon(x)\eta_\sigma$
(`main.tex` line 677). -/
noncomputable def spinSublatticeSign (L d : ℕ) (x : Site L d) (σ : Spin) : ℝ :=
  sublatticeSign L d x * spinSign σ
theorem spinSublatticeSign_def (L d : ℕ) (x : Site L d) (σ : Spin) :
    spinSublatticeSign L d x σ = sublatticeSign L d x * spinSign σ := by rfl

/-- Transverse hopping sign $\tilde{\varrho}_i(x) := (-1)^{\theta_i(x) + x^{(i)}} \upsilon(x)$
for $i > 0$ (`main.tex` lines 719, 797). -/
noncomputable def transverseHopSign (L d : ℕ) (i : Fin d) (x : Site L d) : ℝ :=
  (-1 : ℝ) ^ (thetaPhase L d i x + zmodCoord L (x i)) * sublatticeSign L d x
theorem transverseHopSign_def (L d : ℕ) (i : Fin d) (x : Site L d) :
    transverseHopSign L d i x =
      (-1 : ℝ) ^ (thetaPhase L d i x + zmodCoord L (x i)) * sublatticeSign L d x := by rfl
theorem transverseHopSign_reflectAxisZeroSite (L d : ℕ) [NeZero L] [NeZero d]
    (x : Site L d) {i : Fin d} (hi : 0 < i) :
    transverseHopSign L d i (reflectAxisZeroSite L d x) = transverseHopSign L d i x := by
  rw [transverseHopSign_def, transverseHopSign_def, thetaPhase_reflectAxisZeroSite_of_pos L d x hi,
    reflectAxisZeroSite_of_ne L d x (ne_of_gt hi), sublatticeSign_reflectAxisZeroSite,
    show thetaPhase L d i x + 1 - 2 * zmodCoord L (x 0) + zmodCoord L (x i) =
      (thetaPhase L d i x + zmodCoord L (x i)) + 1 - 2 * zmodCoord L (x 0) by ring,
    neg_one_zpow_add_one_sub_two]; ring

private theorem conj_tildeU1Unitary_intDir_aux (L d : ℕ) [NeZero L] (g : ℝ) (j : Fin d)
    (s : ℂ) (hs : ∀ x : Site L d,
      (-1 : ℂ) ^ evenAxisCount L d (x + unitVec L d j) = s * (-1 : ℂ) ^ evenAxisCount L d x) :
    (tildeU1Unitary L d)ᴴ * intDirMajoranaStep L d g j * tildeU1Unitary L d =
      ((g / 4 : ℝ) : ℂ) • ∑ x : Site L d,
        ((majoranaPairOp1 L d x - s • majoranaPairOp1 L d (x + unitVec L d j)) ^ 2 -
          (majoranaPairOp2 L d x - s • majoranaPairOp2 L d (x + unitVec L d j)) ^ 2) := by
  rw [intDirMajoranaStep_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, sq, sq, sq, sq, conj_tildeU1Unitary_mul,
    conj_tildeU1Unitary_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    conj_tildeU1Unitary_majoranaPairOp1, conj_tildeU1Unitary_majoranaPairOp1,
    conj_tildeU1Unitary_majoranaPairOp2, conj_tildeU1Unitary_majoranaPairOp2, hs x,
    sublatticeSign_add_unitVec]
  have hsq2 : (-1 : ℂ) ^ evenAxisCount L d x * (-1 : ℂ) ^ evenAxisCount L d x = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hsq1 : ((sublatticeSign L d x : ℂ) * (-1 : ℂ) ^ evenAxisCount L d x) ^ 2 = 1 := by
    have hsc : (sublatticeSign L d x : ℂ) ^ 2 = 1 := by exact_mod_cast sublatticeSign_sq L d x
    rw [mul_pow, hsc, one_mul, sq, hsq2]
  rw [show ((sublatticeSign L d x : ℂ) * (-1 : ℂ) ^ evenAxisCount L d x) • majoranaPairOp1 L d x +
      (((-sublatticeSign L d x : ℝ) : ℂ) * (s * (-1 : ℂ) ^ evenAxisCount L d x)) •
        majoranaPairOp1 L d (x + unitVec L d j) =
      ((sublatticeSign L d x : ℂ) * (-1 : ℂ) ^ evenAxisCount L d x) •
        (majoranaPairOp1 L d x - s • majoranaPairOp1 L d (x + unitVec L d j)) by
      push_cast; rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]; congr 2; ring,
    show ((-1 : ℂ) ^ evenAxisCount L d x) • majoranaPairOp2 L d x -
      (s * (-1 : ℂ) ^ evenAxisCount L d x) • majoranaPairOp2 L d (x + unitVec L d j) =
      ((-1 : ℂ) ^ evenAxisCount L d x) •
        (majoranaPairOp2 L d x - s • majoranaPairOp2 L d (x + unitVec L d j)) by
      rw [smul_sub, smul_smul, mul_comm],
    smul_mul_smul_fock, ← sq, hsq1, one_smul, smul_mul_smul_fock, hsq2, one_smul]
theorem conj_tildeU1Unitary_intDir_zero (L d : ℕ) [NeZero L] [NeZero d] (g : ℝ) :
    (tildeU1Unitary L d)ᴴ * intDirMajoranaStep L d g 0 * tildeU1Unitary L d =
      ((g / 4 : ℝ) : ℂ) • ∑ x : Site L d,
        ((majoranaPairOp1 L d x - majoranaPairOp1 L d (x + unitVec L d 0)) ^ 2 -
          (majoranaPairOp2 L d x - majoranaPairOp2 L d (x + unitVec L d 0)) ^ 2) := by
  simpa using conj_tildeU1Unitary_intDir_aux L d g 0 1
    (fun x ↦ by rw [evenAxisCount_add_unitVec_zero, one_mul])
theorem conj_tildeU1Unitary_intDir_pos (L d : ℕ) [NeZero L] [NeZero d] (g : ℝ)
    {j : Fin d} (hj : 0 < j) :
    (tildeU1Unitary L d)ᴴ * intDirMajoranaStep L d g j * tildeU1Unitary L d =
      ((g / 4 : ℝ) : ℂ) • ∑ x : Site L d,
        ((majoranaPairOp1 L d x + majoranaPairOp1 L d (x + unitVec L d j)) ^ 2 -
          (majoranaPairOp2 L d x + majoranaPairOp2 L d (x + unitVec L d j)) ^ 2) := by
  simpa [sub_neg_eq_add] using conj_tildeU1Unitary_intDir_aux L d g j (-1)
    (fun x ↦ by rw [evenAxisCount_add_unitVec_pos_parity L d x hj, neg_one_mul])

private theorem sign_piHalf_step (L d : ℕ) [NeZero L] [NeZero d] (x : Site L d) {i : Fin d}
    (hi : 0 < i) :
    ((-I) ^ evenAxisCount L d x * I ^ evenAxisCount L d (x + unitVec L d i)) =
      -I * (-1 : ℂ) ^ zmodCoord L (x i) := by
  have hsq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  have hid : (-I : ℂ) ^ evenAxisCount L d x * I ^ evenAxisCount L d x = 1 := by
    rw [← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow]
  rw [I_pow_evenAxisCount_add_unitVec_of_pos L d x hi, mul_left_comm, hid, mul_one]
  by_cases hev : Even (zmodCoord L (x i))
  · have ⟨k, hk⟩ := hev; rw [ite_eq_left hev, hk, ← two_mul, zpow_mul, hsq, one_zpow, mul_one]
  · have ⟨k, hk⟩ := Int.not_even_iff_odd.mp hev
    rw [ite_eq_right hev, hk, zpow_add₀ (by norm_num), zpow_mul, hsq, one_zpow, one_mul, zpow_one]
    ring

private theorem conj_tildeU1_ca {L d : ℕ} [NeZero L] {x y : Site L d}
    (hodd : IsOddSite L d y ↔ ¬ IsOddSite L d x) (σ : Spin) :
    (tildeU1Unitary L d)ᴴ * (createOp L d x σ * annihilateOp L d y σ) * tildeU1Unitary L d =
      ((-I) ^ evenAxisCount L d x * I ^ evenAxisCount L d y) •
        if IsOddSite L d x then annihilateOp L d x σ * annihilateOp L d y σ
        else createOp L d x σ * createOp L d y σ := by
  rw [conj_tildeU1Unitary_mul, conj_tildeU1Unitary_createOp, conj_tildeU1Unitary_annihilateOp,
    smul_mul_smul_fock]; congr 1
  by_cases hx : IsOddSite L d x
  · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_right (mt hodd.mp (not_not.mpr hx))]
  · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_left (hodd.mpr hx)]

theorem conj_tildeU1Unitary_barHopSpinStep_zero (L d : ℕ) [NeZero L] [NeZero d]
    (κ : ℝ) (σ : Spin) (A : GaugeField L d) :
    (tildeU1Unitary L d)ᴴ * barHopSpinStep L d κ σ 0 A * tildeU1Unitary L d =
      (I * (κ : ℂ)) • ∑ x : Site L d, ((-1 : ℂ) ^ thetaPhase L d 0 x) •
        (Complex.exp (I * (sublatticeSign L d x * A x (x + unitVec L d 0) : ℂ)) •
            (createOp L d x σ * createOp L d (x + unitVec L d 0) σ) +
          Complex.exp (-I * (sublatticeSign L d x * A x (x + unitVec L d 0) : ℂ)) •
            (annihilateOp L d x σ * annihilateOp L d (x + unitVec L d 0) σ)) := by
  rw [barHopSpinStep_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hodd := isOddSite_add_unitVec_iff L d x 0
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, conj_tildeU1_ca hodd,
    conj_tildeU1_ca (iff_not_comm.mp hodd), evenAxisCount_add_unitVec_zero]
  have hid : (-I : ℂ) ^ evenAxisCount L d x * I ^ evenAxisCount L d x = 1 := by
    rw [← mul_pow, neg_mul, I_mul_I, neg_neg, one_pow]
  rw [hid, one_smul, one_smul, sublatticeSign_eq_ite]; congr 1
  by_cases hx : IsOddSite L d x
  · rw [ite_eq_left hx, ite_eq_right (mt hodd.mp (not_not.mpr hx)), ite_eq_left hx,
      createOp_comm_neg L d (x + unitVec L d 0) x σ σ, smul_neg, sub_neg_eq_add, add_comm]
    congr 1 <;> congr 1 <;> congr 1 <;> push_cast <;> ring
  · rw [ite_eq_right hx, ite_eq_left (hodd.mpr hx), ite_eq_right hx,
      annihilateOp_comm_neg L d (x + unitVec L d 0) x σ σ, smul_neg, sub_neg_eq_add]
    congr 1 <;> congr 1 <;> congr 1 <;> push_cast <;> ring

theorem conj_tildeU1Unitary_barHopSpinStep_pos (L d : ℕ) [NeZero L] [NeZero d]
    (κ : ℝ) (σ : Spin) {i : Fin d} (hi : 0 < i) (A : GaugeField L d) :
    (tildeU1Unitary L d)ᴴ * barHopSpinStep L d κ σ i A * tildeU1Unitary L d =
      (κ : ℂ) • ∑ x : Site L d, (transverseHopSign L d i x : ℂ) •
        (Complex.exp (I * (sublatticeSign L d x * A x (x + unitVec L d i) : ℂ)) •
            (createOp L d x σ * createOp L d (x + unitVec L d i) σ) +
          Complex.exp (-I * (sublatticeSign L d x * A x (x + unitVec L d i) : ℂ)) •
            (annihilateOp L d (x + unitVec L d i) σ * annihilateOp L d x σ)) := by
  rw [barHopSpinStep_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hodd := isOddSite_add_unitVec_iff L d x i
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, conj_tildeU1_ca hodd,
    conj_tildeU1_ca (iff_not_comm.mp hodd), transverseHopSign_def, sublatticeSign_eq_ite]
  have hs1 := sign_piHalf_step L d x hi
  have hs2 : (-I) ^ evenAxisCount L d (x + unitVec L d i) * I ^ evenAxisCount L d x =
      I * (-1 : ℂ) ^ zmodCoord L (x i) := by
    have hc := congrArg star hs1
    simp only [star_mul, star_pow, Complex.star_def, Complex.conj_I, neg_neg, star_zpow₀,
      star_neg, star_one] at hc; rw [hc, mul_comm]
  have hpow : ((((-1 : ℝ) ^ (thetaPhase L d i x + zmodCoord L (x i)) : ℝ) : ℂ)) =
      (-1 : ℂ) ^ thetaPhase L d i x * (-1 : ℂ) ^ zmodCoord L (x i) := by
    push_cast; exact zpow_add₀ (by norm_num) _ _
  rw [hs1, hs2]; by_cases hx : IsOddSite L d x
  · rw [ite_eq_left hx, ite_eq_right (mt hodd.mp (not_not.mpr hx)), ite_eq_left hx,
      annihilateOp_comm_neg L d x (x + unitVec L d i) σ σ,
      createOp_comm_neg L d (x + unitVec L d i) x σ σ]
    simp only [smul_neg, smul_add, smul_smul, sub_neg_eq_add, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_one, hpow]; rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_ <;> [rw [show I * (-1 * (A x _ : ℂ)) = -I * (A x _ : ℂ) by ring];
      rw [show -I * (-1 * (A x _ : ℂ)) = I * (A x _ : ℂ) by ring, ← neg_smul]] <;>
      congr 1 <;> ring_nf <;> simp [I_sq]
  · rw [ite_eq_right hx, ite_eq_left (hodd.mpr hx), ite_eq_right hx]
    simp only [smul_add, smul_neg, smul_smul, sub_eq_add_neg, Complex.ofReal_mul,
      Complex.ofReal_one, one_mul, hpow]
    refine congrArg₂ (· + ·) ?_ ?_ <;> [skip; rw [← neg_smul]] <;>
      congr 1 <;> ring_nf <;> simp [I_sq]

/-! ### Transformed Hamiltonian $\grave{H}^{(\Lambda)}(\tilde{A})$ and spatial decomposition -/

private theorem conj_tildeU1Unitary_add {L d : ℕ} [NeZero L] (A B : FockOp L d) :
    (tildeU1Unitary L d)ᴴ * (A + B) * tildeU1Unitary L d =
      (tildeU1Unitary L d)ᴴ * A * tildeU1Unitary L d +
        (tildeU1Unitary L d)ᴴ * B * tildeU1Unitary L d := by rw [Matrix.mul_add, Matrix.add_mul]
private theorem conj_tildeU1Unitary_sum {L d : ℕ} [NeZero L] {ι : Type*} (s : Finset ι)
    (f : ι → FockOp L d) :
    (tildeU1Unitary L d)ᴴ * (∑ i ∈ s, f i) * tildeU1Unitary L d =
      ∑ i ∈ s, (tildeU1Unitary L d)ᴴ * f i * tildeU1Unitary L d := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

/-- Site-$x$ hopping summand along axis $0$ in $\grave{H}^{(\Lambda)}(\tilde{A})$. -/
noncomputable def graveHopTerm0 (L d : ℕ) [NeZero L] [NeZero d] (κ : ℝ) (σ : Spin)
    (tildeA : GaugeField L d) (x : Site L d) : FockOp L d :=
  (I * (κ : ℂ)) • (((-1 : ℂ) ^ thetaPhase L d 0 x) •
    (Complex.exp (I * (spinSublatticeSign L d x σ * tildeA x (x + unitVec L d 0) : ℂ)) •
        (createOp L d x σ * createOp L d (x + unitVec L d 0) σ) +
      Complex.exp (-I * (spinSublatticeSign L d x σ * tildeA x (x + unitVec L d 0) : ℂ)) •
        (annihilateOp L d x σ * annihilateOp L d (x + unitVec L d 0) σ)))
theorem graveHopTerm0_def (L d : ℕ) [NeZero L] [NeZero d] (κ : ℝ) (σ : Spin)
    (tildeA : GaugeField L d) (x : Site L d) :
    graveHopTerm0 L d κ σ tildeA x = (I * (κ : ℂ)) • (((-1 : ℂ) ^ thetaPhase L d 0 x) •
      (Complex.exp (I * (spinSublatticeSign L d x σ * tildeA x (x + unitVec L d 0) : ℂ)) •
          (createOp L d x σ * createOp L d (x + unitVec L d 0) σ) +
        Complex.exp (-I * (spinSublatticeSign L d x σ * tildeA x (x + unitVec L d 0) : ℂ)) •
          (annihilateOp L d x σ * annihilateOp L d (x + unitVec L d 0) σ))) := by rfl

/-- Site-$x$ hopping summand along axis $i > 0$ in $\grave{H}^{(\Lambda)}(\tilde{A})$. -/
noncomputable def graveHopTermPos (L d : ℕ) [NeZero L] (κ : ℝ) (σ : Spin) (i : Fin d)
    (tildeA : GaugeField L d) (x : Site L d) : FockOp L d :=
  (κ : ℂ) • ((transverseHopSign L d i x : ℂ) •
    (Complex.exp (I * (spinSublatticeSign L d x σ * tildeA x (x + unitVec L d i) : ℂ)) •
        (createOp L d x σ * createOp L d (x + unitVec L d i) σ) +
      Complex.exp (-I * (spinSublatticeSign L d x σ * tildeA x (x + unitVec L d i) : ℂ)) •
        (annihilateOp L d (x + unitVec L d i) σ * annihilateOp L d x σ)))
theorem graveHopTermPos_def (L d : ℕ) [NeZero L] (κ : ℝ) (σ : Spin) (i : Fin d)
    (tildeA : GaugeField L d) (x : Site L d) :
    graveHopTermPos L d κ σ i tildeA x = (κ : ℂ) • ((transverseHopSign L d i x : ℂ) •
      (Complex.exp (I * (spinSublatticeSign L d x σ * tildeA x (x + unitVec L d i) : ℂ)) •
          (createOp L d x σ * createOp L d (x + unitVec L d i) σ) +
        Complex.exp (-I * (spinSublatticeSign L d x σ * tildeA x (x + unitVec L d i) : ℂ)) •
          (annihilateOp L d (x + unitVec L d i) σ * annihilateOp L d x σ))) := by rfl

/-- Site-$x$ interaction summand along axis $j$ in $\grave{H}^{(\Lambda)}(\tilde{A})$. -/
noncomputable def graveIntTerm (L d : ℕ) [NeZero L] (g : ℝ) (j : Fin d) (x : Site L d) :
    FockOp L d :=
  let s : ℂ := if (j : ℕ) = 0 then -1 else 1
  ((g / 4 : ℝ) : ℂ) • ((majoranaPairOp1 L d x + s • majoranaPairOp1 L d (x + unitVec L d j)) ^ 2 -
    (majoranaPairOp2 L d x + s • majoranaPairOp2 L d (x + unitVec L d j)) ^ 2)
theorem graveIntTerm_def (L d : ℕ) [NeZero L] (g : ℝ) (j : Fin d) (x : Site L d) :
    graveIntTerm L d g j x = let s : ℂ := if (j : ℕ) = 0 then -1 else 1
      ((g / 4 : ℝ) : ℂ) •
        ((majoranaPairOp1 L d x + s • majoranaPairOp1 L d (x + unitVec L d j)) ^ 2 -
          (majoranaPairOp2 L d x + s • majoranaPairOp2 L d (x + unitVec L d j)) ^ 2) := by rfl

/-- Transformed directional interaction term $\tilde{\bar{H}}_{\mathrm{int},j}^{(\Lambda)}$
(`main.tex` Equations (5.23)–(5.24)). -/
noncomputable def graveIntDirStep (L d : ℕ) [NeZero L] (g : ℝ) (j : Fin d) : FockOp L d :=
  ∑ x : Site L d, graveIntTerm L d g j x
theorem graveIntDirStep_def (L d : ℕ) [NeZero L] (g : ℝ) (j : Fin d) :
    graveIntDirStep L d g j = ∑ x : Site L d, graveIntTerm L d g j x := by rfl

/-- Transformed directional hopping term $\tilde{\bar{H}}_{\mathrm{hop},\sigma,i}^{(\Lambda)}$
(`main.tex` Equations (5.29), (5.33)). -/
noncomputable def graveHopSpinStep (L d : ℕ) [NeZero L] [NeZero d] (κ : ℝ) (σ : Spin)
    (i : Fin d) (tildeA : GaugeField L d) : FockOp L d :=
  if (i : ℕ) = 0 then ∑ x : Site L d, graveHopTerm0 L d κ σ tildeA x
  else ∑ x : Site L d, graveHopTermPos L d κ σ i tildeA x
theorem graveHopSpinStep_def (L d : ℕ) [NeZero L] [NeZero d] (κ : ℝ) (σ : Spin)
    (i : Fin d) (tildeA : GaugeField L d) :
    graveHopSpinStep L d κ σ i tildeA =
      if (i : ℕ) = 0 then ∑ x : Site L d, graveHopTerm0 L d κ σ tildeA x
      else ∑ x : Site L d, graveHopTermPos L d κ σ i tildeA x := by rfl

/-- Transformed Hamiltonian $\grave{H}^{(\Lambda)}(\tilde{A}) :=
(\tilde{U}_1^{(\Lambda)})^\dagger \acute{H}^{(\Lambda)}(\tilde{A}) \tilde{U}_1^{(\Lambda)}$
(`main.tex` Equation (5.38)). -/
noncomputable def graveHamiltonian (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) : FockOp L d :=
  let g' := if L = 1 then g / 2 else g
  (∑ σ : Spin, ∑ i : Fin d, graveHopSpinStep L d κ σ i tildeA) +
    ∑ j : Fin d, graveIntDirStep L d g' j
theorem graveHamiltonian_def (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ) (tildeA : GaugeField L d) :
    graveHamiltonian L d κ g tildeA =
      let g' := if L = 1 then g / 2 else g
      (∑ σ : Spin, ∑ i : Fin d, graveHopSpinStep L d κ σ i tildeA) +
        ∑ j : Fin d, graveIntDirStep L d g' j := by rfl

private theorem conj_tildeU1Unitary_barHopSpinStep_grave (L d : ℕ) [NeZero L] [NeZero d]
    (κ : ℝ) (σ : Spin) (i : Fin d) (tildeA : GaugeField L d) :
    (tildeU1Unitary L d)ᴴ *
        barHopSpinStep L d κ σ i (if σ = .up then tildeA else -tildeA) *
        tildeU1Unitary L d = graveHopSpinStep L d κ σ i tildeA := by
  have hsign : ∀ x y : Site L d,
      (sublatticeSign L d x * (if σ = .up then tildeA else -tildeA) x y : ℂ) =
        (spinSublatticeSign L d x σ * tildeA x y : ℂ) := fun x y ↦ by
    cases σ <;> simp [spinSublatticeSign_def, mul_comm]
  rw [graveHopSpinStep_def]; by_cases hi : (i : ℕ) = 0
  · obtain rfl : i = 0 := Fin.ext hi
    rw [ite_eq_left hi, conj_tildeU1Unitary_barHopSpinStep_zero, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [graveHopTerm0_def]; simp_rw [hsign]
  · have hip : 0 < i := Fin.pos_iff_ne_zero.mpr (Fin.ext_iff.not.mpr hi)
    rw [ite_eq_right hi, conj_tildeU1Unitary_barHopSpinStep_pos L d κ σ hip, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [graveHopTermPos_def]; simp_rw [hsign]

private theorem conj_tildeU1Unitary_intDirStep_grave (L d : ℕ) [NeZero L] [NeZero d]
    (g : ℝ) (j : Fin d) :
    (tildeU1Unitary L d)ᴴ * intDirMajoranaStep L d g j * tildeU1Unitary L d =
      graveIntDirStep L d g j := by
  rw [graveIntDirStep_def]; by_cases hj : (j : ℕ) = 0
  · obtain rfl : j = 0 := Fin.ext hj
    rw [conj_tildeU1Unitary_intDir_zero, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [graveIntTerm_def]; simp [sub_eq_add_neg]
  · have hjp : 0 < j := Fin.pos_iff_ne_zero.mpr (Fin.ext_iff.not.mpr hj)
    rw [conj_tildeU1Unitary_intDir_pos L d g hjp, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [graveIntTerm_def]; simp [hj]

/-- Conjugation identity $(\tilde{U}_1^{(\Lambda)})^\dagger \acute{H}^{(\Lambda)}(\tilde{A})
\tilde{U}_1^{(\Lambda)} = \grave{H}^{(\Lambda)}(\tilde{A})$ (`main.tex` Equation (5.38)). -/
theorem conj_tildeU1Unitary_acuteHamiltonian (L d : ℕ) [NeZero L] [NeZero d]
    (κ g : ℝ) (tildeA : GaugeField L d) :
    (tildeU1Unitary L d)ᴴ * acuteHamiltonian L d κ g tildeA * tildeU1Unitary L d =
      graveHamiltonian L d κ g tildeA := by
  rw [acuteHamiltonian_def, graveHamiltonian_def, conj_tildeU1Unitary_add,
    conj_tildeU1Unitary_add, barHopSpinHamiltonian_def, barHopSpinHamiltonian_def,
    conj_tildeU1Unitary_sum, conj_tildeU1Unitary_sum]
  have hup := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ by
    simpa using conj_tildeU1Unitary_barHopSpinStep_grave L d κ .up i tildeA
  have hdn := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ by
    simpa using conj_tildeU1Unitary_barHopSpinStep_grave L d κ .down i tildeA
  rw [hup, hdn, sum_spin]; dsimp only; congr 1
  by_cases hL : L = 1
  · subst hL; rw [ite_eq_left rfl, barIntHamiltonian_one_eq_half_sum_intDirMajoranaStep,
      Matrix.mul_smul, Matrix.smul_mul, conj_tildeU1Unitary_sum]
    simp_rw [conj_tildeU1Unitary_intDirStep_grave, graveIntDirStep_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [graveIntTerm_def, smul_smul]; congr 1; push_cast; ring
  · have hL2 : 2 ≤ L := by have := Nat.pos_of_ne_zero (NeZero.ne L); omega
    rw [ite_eq_right hL, barIntHamiltonian_eq_sum_intDirMajoranaStep L d hL2 g]
    have hzero : ∑ x : Site L d, (majoranaPairOp1 L d x ^ 2 - majoranaPairOp2 L d x ^ 2) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [majoranaPairOp1_sq_eq_majoranaPairOp2_sq, sub_self]
    rw [hzero, smul_zero, sub_zero, conj_tildeU1Unitary_sum]
    exact Finset.sum_congr rfl fun j _ ↦ conj_tildeU1Unitary_intDirStep_grave L d g j

private noncomputable def graveHalfBody (L d : ℕ) [NeZero L] [NeZero d] (P : Site L d → Prop)
    [DecidablePred P] (κ g : ℝ) (tildeA : GaugeField L d) : FockOp L d :=
  let g' := if L = 1 then g / 2 else g
  (∑ σ : Spin,
      ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦ P x ∧ P (x + unitVec L d 0)),
          graveHopTerm0 L d κ σ tildeA x) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 0 < i),
          ∑ x ∈ Finset.univ.filter P, graveHopTermPos L d κ σ i tildeA x)) +
    ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦ P x ∧ P (x + unitVec L d 0)),
        graveIntTerm L d g' 0 x) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ 0 < j),
        ∑ x ∈ Finset.univ.filter P, graveIntTerm L d g' j x)

/-- Left half-lattice Hamiltonian $\grave{H}_-^{(\Lambda)}(\tilde{A}) \in \mathfrak{A}_-$
(`main.tex` Equation (5.48)). -/
noncomputable def graveLeftHamiltonian (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) : FockOp L d := graveHalfBody L d (IsLeftHalfSite L d) κ g tildeA
theorem graveLeftHamiltonian_def (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) :
    graveLeftHamiltonian L d κ g tildeA =
      let g' := if L = 1 then g / 2 else g
      (∑ σ : Spin,
          ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
                IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d 0)),
              graveHopTerm0 L d κ σ tildeA x) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 0 < i),
              ∑ x ∈ Finset.univ.filter (IsLeftHalfSite L d),
                graveHopTermPos L d κ σ i tildeA x)) +
        ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
              IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d 0)),
            graveIntTerm L d g' 0 x) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ 0 < j),
            ∑ x ∈ Finset.univ.filter (IsLeftHalfSite L d), graveIntTerm L d g' j x) := by rfl

/-- Right half-lattice Hamiltonian $\grave{H}_+^{(\Lambda)}(\tilde{A}) \in \mathfrak{A}_+$
(`main.tex` Equation (5.43)). -/
noncomputable def graveRightHamiltonian (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) : FockOp L d :=
  graveHalfBody L d (fun x ↦ ¬ IsLeftHalfSite L d x) κ g tildeA
theorem graveRightHamiltonian_def (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) :
    graveRightHamiltonian L d κ g tildeA =
      let g' := if L = 1 then g / 2 else g
      (∑ σ : Spin,
          ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
                ¬ IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d 0)),
              graveHopTerm0 L d κ σ tildeA x) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 0 < i),
              ∑ x ∈ Finset.univ.filter (fun x : Site L d ↦ ¬ IsLeftHalfSite L d x),
                graveHopTermPos L d κ σ i tildeA x)) +
        ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
              ¬ IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d 0)),
            graveIntTerm L d g' 0 x) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ 0 < j),
            ∑ x ∈ Finset.univ.filter (fun x : Site L d ↦ ¬ IsLeftHalfSite L d x),
              graveIntTerm L d g' j x) := by rfl

/-- Plane-crossing hopping Hamiltonian $\grave{H}_{0,\mathrm{hop}}^{(\Lambda)}(\tilde{A})$
(`main.tex` Equation (5.46)). -/
noncomputable def graveCrossHop (L d : ℕ) [NeZero L] [NeZero d] (κ : ℝ)
    (tildeA : GaugeField L d) : FockOp L d :=
  ∑ σ : Spin,
    ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
          IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d 0)),
        graveHopTerm0 L d κ σ tildeA x) +
      ∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
          ¬ IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d 0)),
        graveHopTerm0 L d κ σ tildeA x)
theorem graveCrossHop_def (L d : ℕ) [NeZero L] [NeZero d] (κ : ℝ) (tildeA : GaugeField L d) :
    graveCrossHop L d κ tildeA =
      ∑ σ : Spin,
        ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
              IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d 0)),
            graveHopTerm0 L d κ σ tildeA x) +
          ∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
              ¬ IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d 0)),
            graveHopTerm0 L d κ σ tildeA x) := by rfl

/-- Plane-crossing interaction Hamiltonian $\grave{H}_{0,\mathrm{int}}^{(\Lambda)}$
(`main.tex` Equation (5.47)). -/
noncomputable def graveCrossInt (L d : ℕ) [NeZero L] [NeZero d] (g : ℝ) : FockOp L d :=
  let g' := if L = 1 then g / 2 else g
  (∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
        IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d 0)),
      graveIntTerm L d g' 0 x) +
    ∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
        ¬ IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d 0)),
      graveIntTerm L d g' 0 x
theorem graveCrossInt_def (L d : ℕ) [NeZero L] [NeZero d] (g : ℝ) :
    graveCrossInt L d g =
      let g' := if L = 1 then g / 2 else g
      (∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
            IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d 0)),
          graveIntTerm L d g' 0 x) +
        ∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
            ¬ IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d 0)),
          graveIntTerm L d g' 0 x := by rfl

/-- Total plane-crossing Hamiltonian $\grave{H}_0^{(\Lambda)}(\tilde{A}) :=
\grave{H}_{0,\mathrm{hop}}^{(\Lambda)}(\tilde{A}) + \grave{H}_{0,\mathrm{int}}^{(\Lambda)}$
(`main.tex` Equation (5.45)). -/
noncomputable def graveCrossHamiltonian (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) : FockOp L d := graveCrossHop L d κ tildeA + graveCrossInt L d g
theorem graveCrossHamiltonian_def (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) :
    graveCrossHamiltonian L d κ g tildeA =
      graveCrossHop L d κ tildeA + graveCrossInt L d g := by rfl

private theorem sum_dir_half_split (L d : ℕ) [NeZero L] [NeZero d]
    (f₀ : Site L d → FockOp L d) (fpos : Fin d → Site L d → FockOp L d) :
    (∑ x : Site L d, f₀ x) + ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 0 < i), ∑ x : Site L d,
        fpos i x =
      ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
            IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d 0)), f₀ x) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 0 < i),
            ∑ x ∈ Finset.univ.filter (IsLeftHalfSite L d), fpos i x) +
        ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
            ¬ IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d 0)), f₀ x) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 0 < i),
            ∑ x ∈ Finset.univ.filter (fun x : Site L d ↦ ¬ IsLeftHalfSite L d x), fpos i x) +
        ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
            IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d 0)), f₀ x) +
          ∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
            ¬ IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d 0)), f₀ x) := by
  have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (IsLeftHalfSite L d) f₀).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (IsLeftHalfSite L d))
    (fun x ↦ IsLeftHalfSite L d (x + unitVec L d 0)) f₀).symm
  have h3 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun x : Site L d ↦ ¬ IsLeftHalfSite L d x))
    (fun x ↦ ¬ IsLeftHalfSite L d (x + unitVec L d 0)) f₀).symm
  simp only [Finset.filter_filter, not_not] at h2 h3
  have hp : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 0 < i), ∑ x : Site L d, fpos i x =
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 0 < i),
          ∑ x ∈ Finset.univ.filter (IsLeftHalfSite L d), fpos i x) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 0 < i),
          ∑ x ∈ Finset.univ.filter (fun x : Site L d ↦ ¬ IsLeftHalfSite L d x), fpos i x := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (IsLeftHalfSite L d) (fpos i)).symm
  rw [h1, h2, h3, hp]; abel

private theorem sum_fin_split {d : ℕ} [NeZero d] {M : Type*} [AddCommMonoid M] (f : Fin d → M) :
    ∑ i : Fin d, f i = f 0 + ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 0 < i), f i := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin d))]
  congr 1; refine Finset.sum_congr (by ext i; simp [Fin.pos_iff_ne_zero]) fun _ _ ↦ rfl

/-- Spatial half-lattice decomposition $\grave{H}^{(\Lambda)}(\tilde{A}) =
\grave{H}_-^{(\Lambda)}(\tilde{A}) + \grave{H}_+^{(\Lambda)}(\tilde{A}) +
\grave{H}_0^{(\Lambda)}(\tilde{A})$ (`main.tex` Equation (5.43)). -/
theorem graveHamiltonian_decomp (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) :
    graveHamiltonian L d κ g tildeA =
      graveLeftHamiltonian L d κ g tildeA + graveRightHamiltonian L d κ g tildeA +
        graveCrossHamiltonian L d κ g tildeA := by
  rw [graveHamiltonian_def, show graveLeftHamiltonian L d κ g tildeA =
      graveHalfBody L d (IsLeftHalfSite L d) κ g tildeA from rfl,
    show graveRightHamiltonian L d κ g tildeA =
      graveHalfBody L d (fun x ↦ ¬ IsLeftHalfSite L d x) κ g tildeA from rfl,
    graveHalfBody, graveHalfBody, graveCrossHamiltonian_def, graveCrossHop, graveCrossInt]
  have hhop : ∀ σ : Spin, ∑ i : Fin d, graveHopSpinStep L d κ σ i tildeA =
      (∑ x : Site L d, graveHopTerm0 L d κ σ tildeA x) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 0 < i),
          ∑ x : Site L d, graveHopTermPos L d κ σ i tildeA x := fun σ ↦ by
    rw [sum_fin_split, graveHopSpinStep_def, ite_eq_left (Fin.val_zero d)]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [graveHopSpinStep_def, ite_eq_right
      (show (i : ℕ) ≠ 0 from Fin.val_ne_of_ne (ne_of_gt (Finset.mem_filter.mp hi).2))]
  set g' := if L = 1 then g / 2 else g
  have hint : ∑ j : Fin d, graveIntDirStep L d g' j = (∑ x : Site L d, graveIntTerm L d g' 0 x) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ 0 < j),
        ∑ x : Site L d, graveIntTerm L d g' j x := by
    rw [sum_fin_split]; simp_rw [graveIntDirStep_def]
  dsimp only; simp_rw [hhop, sum_dir_half_split, Finset.sum_add_distrib]
  rw [hint, sum_dir_half_split]; abel

private theorem isLeftHalfSite_add_unitVec_of_pos (L d : ℕ) [NeZero d] (x : Site L d)
    {i : Fin d} (hi : 0 < i) :
    IsLeftHalfSite L d (x + unitVec L d i) ↔ IsLeftHalfSite L d x := by
  simp only [isLeftHalfSite_iff, Pi.add_apply, unitVec_apply, ite_eq_right (ne_of_gt hi).symm,
    add_zero]

private theorem inModeAlg_graveIntTerm {L d : ℕ} [NeZero L] {S : Set (Mode L d)} {g : ℝ}
    {j : Fin d} {x : Site L d} (hx : ∀ σ, (x, σ) ∈ S) (hy : ∀ σ, (x + unitVec L d j, σ) ∈ S) :
    InModeAlg L d S (graveIntTerm L d g j x) := by
  rw [graveIntTerm_def]
  exact (((((inModeAlg_majoranaPairOp1 (hx .up) (hx .down)).add
    ((inModeAlg_majoranaPairOp1 (hy .up) (hy .down)).smul _)).pow 2).sub
    (((inModeAlg_majoranaPairOp2 (hx .up) (hx .down)).add
    ((inModeAlg_majoranaPairOp2 (hy .up) (hy .down)).smul _)).pow 2))).smul _
private theorem isEvenFockOp_graveIntTerm (L d : ℕ) [NeZero L] (g : ℝ) (j : Fin d)
    (x : Site L d) : IsEvenFockOp (graveIntTerm L d g j x) := by
  rw [graveIntTerm_def]
  exact ((((isEvenFockOp_majoranaPairOp1 L d x).add
    ((isEvenFockOp_majoranaPairOp1 L d _).smul _)).pow 2).sub
    (((isEvenFockOp_majoranaPairOp2 L d x).add
    ((isEvenFockOp_majoranaPairOp2 L d _).smul _)).pow 2)).smul _

private theorem inModeAlg_graveHalfBody {L d : ℕ} [NeZero L] [NeZero d] (P : Site L d → Prop)
    [DecidablePred P] (S : Set (Mode L d)) (hS : ∀ x, P x → ∀ σ, (x, σ) ∈ S)
    (hpos : ∀ (x : Site L d) {i : Fin d}, 0 < i → P x → P (x + unitVec L d i))
    (κ g : ℝ) (tildeA : GaugeField L d) :
    InModeAlg L d S (graveHalfBody L d P κ g tildeA) := by
  rw [graveHalfBody]
  refine (InModeAlg.sum _ _ fun σ _ ↦ InModeAlg.add
    (InModeAlg.sum _ _ fun x hx ↦ ?_)
    (InModeAlg.sum _ _ fun i hi ↦ InModeAlg.sum _ _ fun x hx ↦ ?_)).add
    (InModeAlg.add
      (InModeAlg.sum _ _ fun x hx ↦ inModeAlg_graveIntTerm (hS x (Finset.mem_filter.mp hx).2.1)
        (hS _ (Finset.mem_filter.mp hx).2.2))
      (InModeAlg.sum _ _ fun j hj ↦ InModeAlg.sum _ _ fun x hx ↦ inModeAlg_graveIntTerm
        (hS x (Finset.mem_filter.mp hx).2)
        (hS _ (hpos x (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hx).2))))
  · have hxm := (Finset.mem_filter.mp hx).2; rw [graveHopTerm0_def]
    exact (((((inModeAlg_createOp (hS x hxm.1 σ)).mul (inModeAlg_createOp (hS _ hxm.2 σ))).smul
      _).add (((inModeAlg_annihilateOp (hS x hxm.1 σ)).mul
      (inModeAlg_annihilateOp (hS _ hxm.2 σ))).smul _)).smul _).smul _
  · have hxm : P x := (Finset.mem_filter.mp hx).2; rw [graveHopTermPos_def]
    exact (((((inModeAlg_createOp (hS x hxm σ)).mul
      (inModeAlg_createOp (hS _ (hpos x (Finset.mem_filter.mp hi).2 hxm) σ))).smul _).add
      (((inModeAlg_annihilateOp (hS _ (hpos x (Finset.mem_filter.mp hi).2 hxm) σ)).mul
      (inModeAlg_annihilateOp (hS x hxm σ))).smul _)).smul _).smul _

private theorem isEvenFockOp_graveHalfBody {L d : ℕ} [NeZero L] [NeZero d] (P : Site L d → Prop)
    [DecidablePred P] (κ g : ℝ) (tildeA : GaugeField L d) :
    IsEvenFockOp (graveHalfBody L d P κ g tildeA) := by
  rw [graveHalfBody]
  refine (IsEvenFockOp.sum _ _ fun σ _ ↦ IsEvenFockOp.add
    (IsEvenFockOp.sum _ _ fun x _ ↦ ?_)
    (IsEvenFockOp.sum _ _ fun i _ ↦ IsEvenFockOp.sum _ _ fun x _ ↦ ?_)).add
    (IsEvenFockOp.add (IsEvenFockOp.sum _ _ fun x _ ↦ isEvenFockOp_graveIntTerm L d _ 0 x)
      (IsEvenFockOp.sum _ _ fun j _ ↦ IsEvenFockOp.sum _ _ fun x _ ↦
        isEvenFockOp_graveIntTerm L d _ j x))
  · rw [graveHopTerm0_def]
    exact (((((isOddFockOp_createOp L d x σ).mul_odd (isOddFockOp_createOp L d _ σ)).smul _).add
      (((isOddFockOp_annihilateOp L d x σ).mul_odd
        (isOddFockOp_annihilateOp L d _ σ)).smul _)).smul _).smul _
  · rw [graveHopTermPos_def]
    exact (((((isOddFockOp_createOp L d x σ).mul_odd (isOddFockOp_createOp L d _ σ)).smul _).add
      (((isOddFockOp_annihilateOp L d _ σ).mul_odd
        (isOddFockOp_annihilateOp L d x σ)).smul _)).smul _).smul _

theorem inModeAlg_graveLeftHamiltonian (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) :
    InModeAlg L d (leftHalfModes L d) (graveLeftHamiltonian L d κ g tildeA) :=
  inModeAlg_graveHalfBody (IsLeftHalfSite L d) (leftHalfModes L d)
    (fun _ hx _ ↦ hx) (fun x _ hi hx ↦ (isLeftHalfSite_add_unitVec_of_pos L d x hi).mpr hx)
    κ g tildeA
theorem isEvenFockOp_graveLeftHamiltonian (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) : IsEvenFockOp (graveLeftHamiltonian L d κ g tildeA) :=
  isEvenFockOp_graveHalfBody (IsLeftHalfSite L d) κ g tildeA
theorem inModeAlg_graveRightHamiltonian (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) :
    InModeAlg L d (leftHalfModes L d)ᶜ (graveRightHamiltonian L d κ g tildeA) :=
  inModeAlg_graveHalfBody (fun x ↦ ¬ IsLeftHalfSite L d x) (leftHalfModes L d)ᶜ
    (fun _ hx _ ↦ hx) (fun x _ hi hx ↦ mt (isLeftHalfSite_add_unitVec_of_pos L d x hi).mp hx)
    κ g tildeA
theorem isEvenFockOp_graveRightHamiltonian (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) : IsEvenFockOp (graveRightHamiltonian L d κ g tildeA) :=
  isEvenFockOp_graveHalfBody (fun x ↦ ¬ IsLeftHalfSite L d x) κ g tildeA

end Papers.arxiv_2205_00835
