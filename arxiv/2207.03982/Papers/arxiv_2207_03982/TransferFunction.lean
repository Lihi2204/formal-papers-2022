module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Fisher, Gabriela Hug, Florian
   Dörfler, "Approximation by Simple Poles -- Part I: Density and Geometric Convergence Rate in
   Hardy Space", arXiv:2207.03982 (v1), https://arxiv.org/abs/2207.03982. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.Complex.UnitDiskStability
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Real Rational Stable Transfer Functions and Matrix Norms

Formalizes proper ($\mathcal{R}\mathcal{H}_\infty$) and strictly proper
($\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$) discrete-time stable real rational transfer function
matrices, complex pole sets, unit-circle distance formula, and matrix spectral and Frobenius norms
(`arXiv:2207.03982v1`), proved under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter Metric Polynomial Set Topology
open scoped BigOperators ComplexConjugate Matrix Real

namespace Papers.arxiv_2207_03982

/-! ### 1. Real Rational Stable Transfer Function Spaces -/

section ScalarHelpers

private lemma eval_map_ofReal (p : ℝ[X]) (z : ℂ) :
    (p.map Complex.ofRealHom).eval z = Polynomial.aeval z p := by rw [Polynomial.eval_map]; congr 1

private lemma aeval_star_ofReal (p : ℝ[X]) (z : ℂ) :
    Polynomial.aeval (star z) p = star (Polynomial.aeval z p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, star_add, hp, hq]
  | monomial n a => simp [star_pow]

private lemma hasRootsInUnitDisk_of_dvd {p q : ℝ[X]} (hpq : p ∣ q)
    (hq : q.HasRootsInUnitDisk) : p.HasRootsInUnitDisk := by
  rw [Polynomial.hasRootsInUnitDisk_iff] at hq ⊢
  rintro z hz; rcases hpq with ⟨k, rfl⟩; exact hq z (by simp [hz])

private lemma strictlyProper_iff_intDegree_lt {x : RatFunc ℝ} (hx : x ≠ 0) :
    x.num.degree < x.denom.degree ↔ x.intDegree < 0 := by
  rw [RatFunc.intDegree, Polynomial.degree_eq_natDegree (RatFunc.num_ne_zero hx),
    Polynomial.degree_eq_natDegree (RatFunc.denom_ne_zero x), Nat.cast_lt]; omega

private lemma strictlyProper_add {x y : RatFunc ℝ}
    (hx : x.num.degree < x.denom.degree) (hy : y.num.degree < y.denom.degree) :
    (x + y).num.degree < (x + y).denom.degree := by
  by_cases hxy : x + y = 0; · simp [hxy]
  by_cases hx0 : x = 0; · simpa [hx0] using hy
  by_cases hy0 : y = 0; · simpa [hy0] using hx
  exact (strictlyProper_iff_intDegree_lt hxy).mpr ((RatFunc.intDegree_add_le hxy).trans_lt
    (max_lt ((strictlyProper_iff_intDegree_lt hx0).mp hx)
      ((strictlyProper_iff_intDegree_lt hy0).mp hy)))

private lemma denom_neg_dvd (x : RatFunc ℝ) : (-x).denom ∣ x.denom :=
  (RatFunc.denom_dvd (RatFunc.denom_ne_zero x)).mpr
    ⟨-x.num, by conv_lhs => rw [← RatFunc.num_div_denom x]; rw [← neg_div, ← map_neg]⟩

private lemma strictlyProper_neg {x : RatFunc ℝ} (hx : x.num.degree < x.denom.degree) :
    (-x).num.degree < (-x).denom.degree := by
  by_cases hx0 : x = 0; · simp [hx0]
  rw [strictlyProper_iff_intDegree_lt (neg_ne_zero.mpr hx0), RatFunc.intDegree_neg]
  exact (strictlyProper_iff_intDegree_lt hx0).mp hx

private lemma denom_smul_dvd (c : ℝ) (x : RatFunc ℝ) : (c • x).denom ∣ x.denom := by
  rw [RatFunc.smul_eq_C_mul]; simpa using RatFunc.denom_mul_dvd (RatFunc.C c) x

private lemma strictlyProper_smul (c : ℝ) {x : RatFunc ℝ}
    (hx : x.num.degree < x.denom.degree) : (c • x).num.degree < (c • x).denom.degree := by
  by_cases hc : c = 0; · simp [hc]
  by_cases hx0 : x = 0; · simp [hx0]
  rw [strictlyProper_iff_intDegree_lt (smul_ne_zero hc hx0), RatFunc.smul_eq_C_mul,
    RatFunc.intDegree_mul (by simpa using RatFunc.C_injective.ne hc) hx0, RatFunc.intDegree_C,
    zero_add]
  exact (strictlyProper_iff_intDegree_lt hx0).mp hx

private lemma ratFunc_eval_neg (x : RatFunc ℝ) (z : ℂ) :
    RatFunc.eval Complex.ofRealHom z (-x) = -RatFunc.eval Complex.ofRealHom z x := by
  have hden : (-x).denom.eval₂ Complex.ofRealHom z = 0 ↔ x.denom.eval₂ Complex.ofRealHom z = 0 :=
    ⟨Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (denom_neg_dvd x),
     Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (by simpa using denom_neg_dvd (-x))⟩
  simp only [RatFunc.eval]
  by_cases hx : x.denom.eval₂ Complex.ofRealHom z = 0; · simp [hx, hden.mpr hx]
  have hev := congrArg (Polynomial.eval₂ Complex.ofRealHom z) (RatFunc.num_denom_neg x)
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_neg] at hev
  rwa [← neg_div, div_eq_div_iff (mt hden.mp hx) hx]

private lemma ratFunc_eval_smul (c : ℝ) (x : RatFunc ℝ) (z : ℂ) :
    RatFunc.eval Complex.ofRealHom z (c • x) = (c : ℂ) * RatFunc.eval Complex.ofRealHom z x := by
  by_cases hc : c = 0; · simp [hc]
  have hden : (c • x).denom.eval₂ Complex.ofRealHom z = 0 ↔
      x.denom.eval₂ Complex.ofRealHom z = 0 :=
    ⟨Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (denom_smul_dvd c x), fun h ↦ by
      have hd := denom_smul_dvd c⁻¹ (c • x); rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hd
      exact Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hd h⟩
  simp only [RatFunc.eval]
  by_cases hx : x.denom.eval₂ Complex.ofRealHom z = 0; · simp [hx, hden.mpr hx]
  have hm := RatFunc.num_denom_mul (RatFunc.C c) x
  rw [RatFunc.num_C, RatFunc.denom_C, one_mul, ← RatFunc.smul_eq_C_mul] at hm
  have hev := congrArg (Polynomial.eval₂ Complex.ofRealHom z) hm
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C] at hev
  rwa [← mul_div_assoc, div_eq_div_iff (mt hden.mp hx) hx]

private lemma ratFunc_eval_star (x : RatFunc ℝ) (z : ℂ) :
    RatFunc.eval Complex.ofRealHom (star z) x = star (RatFunc.eval Complex.ofRealHom z x) := by
  simp only [RatFunc.eval, ← Polynomial.eval_map, eval_map_ofReal, aeval_star_ofReal, star_div₀]

/-- The Euclidean distance from any point `w : ℂ` in the closed unit disk to `Complex.unitCircleSet`
equals `1 - ‖w‖`. -/
theorem infDist_unitCircleSet_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Metric.infDist w Complex.unitCircleSet = 1 - ‖w‖ := by
  refine le_antisymm ?_ ((Metric.le_infDist ⟨1, by simp⟩).mpr fun z hz ↦ ?_)
  · rcases eq_or_ne w 0 with rfl | hw0
    · exact (Metric.infDist_le_dist_of_mem (by simp : (1 : ℂ) ∈ Complex.unitCircleSet)).trans_eq
        (by simp)
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let z : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w
      have hz : z ∈ Complex.unitCircleSet := by
        simp [z, Complex.mem_unitCircleSet_iff, inv_mul_cancel₀ hwn.ne']
      have hmul : (‖w‖ : ℂ) * z = w := by
        simp only [z, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hwn.ne',
          Complex.ofReal_one, one_mul]
      have hzw : z - w = ((1 - ‖w‖ : ℝ) : ℂ) * z := by
        calc z - w = 1 * z - (‖w‖ : ℂ) * z := by rw [one_mul, hmul]
          _ = ((1 - ‖w‖ : ℝ) : ℂ) * z := by push_cast; ring
      exact (Metric.infDist_le_dist_of_mem hz).trans_eq (by
        rw [dist_comm, dist_eq_norm, hzw, norm_mul, Complex.mem_unitCircleSet_iff.mp hz, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hw)])
  · rw [dist_comm, dist_eq_norm, ← Complex.mem_unitCircleSet_iff.mp hz]; exact norm_sub_norm_le z w

end ScalarHelpers

section TransferFunctions

/-- Real rational proper discrete-time stable transfer function matrices
($\mathcal{R}\mathcal{H}_\infty$). -/
@[ext]
structure ProperTransferFun (mHat nHat : Type*) [Fintype mHat] [Fintype nHat] where
  /-- Entrywise real rational transfer function matrix. -/
  entry : Matrix mHat nHat (RatFunc ℝ)
  /-- Every denominator has all complex roots strictly inside the open unit disk. -/
  stable : ∀ i j, (entry i j).denom.HasRootsInUnitDisk
  /-- Every entry is proper: numerator degree is at most denominator degree. -/
  proper : ∀ i j, (entry i j).num.degree ≤ (entry i j).denom.degree

/-- Real rational strictly proper discrete-time stable transfer function matrices
($\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$). -/
@[ext]
structure StrictlyProperTransferFun (mHat nHat : Type*) [Fintype mHat] [Fintype nHat] where
  /-- Entrywise real rational transfer function matrix. -/
  entry : Matrix mHat nHat (RatFunc ℝ)
  /-- Every denominator has all complex roots strictly inside the open unit disk. -/
  stable : ∀ i j, (entry i j).denom.HasRootsInUnitDisk
  /-- Every entry is strictly proper: numerator degree is strictly less than denominator degree. -/
  strictlyProper : ∀ i j, (entry i j).num.degree < (entry i j).denom.degree

variable {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]

/-- Complex evaluation of a proper transfer function matrix at `z : ℂ`. -/
def ProperTransferFun.eval (S : ProperTransferFun mHat nHat) (z : ℂ) : Matrix mHat nHat ℂ :=
  Matrix.of fun i j ↦ RatFunc.eval Complex.ofRealHom z (S.entry i j)
/-- Definitional expansion of `ProperTransferFun.eval`. -/
theorem ProperTransferFun.eval_def (S : ProperTransferFun mHat nHat) (z : ℂ) :
    S.eval z = Matrix.of fun i j ↦ RatFunc.eval Complex.ofRealHom z (S.entry i j) := by rfl
/-- Entrywise evaluation formula for `ProperTransferFun.eval`. -/
@[simp] theorem ProperTransferFun.eval_apply (S : ProperTransferFun mHat nHat) (z : ℂ)
    (i : mHat) (j : nHat) : S.eval z i j = RatFunc.eval Complex.ofRealHom z (S.entry i j) := by rfl
/-- Conjugation symmetry of evaluation for proper real transfer functions. -/
theorem ProperTransferFun.eval_star (S : ProperTransferFun mHat nHat) (z : ℂ) :
    S.eval (star z) = (S.eval z).map star := by
  ext i j; rw [eval_apply, Matrix.map_apply, eval_apply, ratFunc_eval_star]

/-- Zero strictly proper transfer function matrix. -/
instance : Zero (StrictlyProperTransferFun mHat nHat) :=
  ⟨⟨0, by intro _ _ z hz; simp at hz, by intro _ _; simp⟩⟩
/-- Entrywise sum of strictly proper transfer function matrices. -/
instance : Add (StrictlyProperTransferFun mHat nHat) :=
  ⟨fun S₁ S₂ ↦ ⟨S₁.entry + S₂.entry,
    by intro i j; exact hasRootsInUnitDisk_of_dvd (RatFunc.denom_add_dvd _ _)
        (Polynomial.hasRootsInUnitDisk_mul_iff.mpr ⟨S₁.stable i j, S₂.stable i j⟩),
    by intro i j; exact strictlyProper_add (S₁.strictlyProper i j) (S₂.strictlyProper i j)⟩⟩
/-- Entrywise negation of a strictly proper transfer function matrix. -/
instance : Neg (StrictlyProperTransferFun mHat nHat) :=
  ⟨fun S ↦ ⟨-S.entry,
    by intro i j; exact hasRootsInUnitDisk_of_dvd (denom_neg_dvd _) (S.stable i j),
    by intro i j; exact strictlyProper_neg (S.strictlyProper i j)⟩⟩
/-- Entrywise difference of strictly proper transfer function matrices. -/
instance : Sub (StrictlyProperTransferFun mHat nHat) := ⟨fun S₁ S₂ ↦ S₁ + -S₂⟩
/-- Entrywise real scalar multiplication on strictly proper transfer function matrices. -/
instance : SMul ℝ (StrictlyProperTransferFun mHat nHat) :=
  ⟨fun c S ↦ ⟨c • S.entry,
    by intro i j; exact hasRootsInUnitDisk_of_dvd (denom_smul_dvd c _) (S.stable i j),
    by intro i j; exact strictlyProper_smul c (S.strictlyProper i j)⟩⟩

namespace StrictlyProperTransferFun

/-- Coercion of a strictly proper stable transfer function into $\mathcal{R}\mathcal{H}_\infty$. -/
def toProperTransferFun (S : StrictlyProperTransferFun mHat nHat) : ProperTransferFun mHat nHat :=
  ⟨S.entry, S.stable, fun i j ↦ (S.strictlyProper i j).le⟩
/-- Underlying matrix of `S.toProperTransferFun`. -/
@[simp] theorem toProperTransferFun_entry (S : StrictlyProperTransferFun mHat nHat) :
    S.toProperTransferFun.entry = S.entry := by rfl
/-- Complex evaluation of a strictly proper transfer function matrix at `z : ℂ`. -/
def eval (S : StrictlyProperTransferFun mHat nHat) (z : ℂ) : Matrix mHat nHat ℂ :=
  Matrix.of fun i j ↦ RatFunc.eval Complex.ofRealHom z (S.entry i j)
/-- Definitional expansion of `StrictlyProperTransferFun.eval`. -/
theorem eval_def (S : StrictlyProperTransferFun mHat nHat) (z : ℂ) :
    S.eval z = Matrix.of fun i j ↦ RatFunc.eval Complex.ofRealHom z (S.entry i j) := by rfl
/-- Entrywise evaluation formula for `StrictlyProperTransferFun.eval`. -/
@[simp] theorem eval_apply (S : StrictlyProperTransferFun mHat nHat) (z : ℂ) (i : mHat) (j : nHat) :
    S.eval z i j = RatFunc.eval Complex.ofRealHom z (S.entry i j) := by rfl
/-- Evaluation of `S.toProperTransferFun` agrees with `S.eval`. -/
@[simp] theorem eval_toProperTransferFun (S : StrictlyProperTransferFun mHat nHat) (z : ℂ) :
    S.toProperTransferFun.eval z = S.eval z := by rfl
/-- Entry matrix of the zero strictly proper transfer function. -/
@[simp] theorem zero_entry : (0 : StrictlyProperTransferFun mHat nHat).entry = 0 := by rfl
/-- Entry matrix of a sum of strictly proper transfer functions. -/
@[simp] theorem add_entry (S₁ S₂ : StrictlyProperTransferFun mHat nHat) :
    (S₁ + S₂).entry = S₁.entry + S₂.entry := by rfl
/-- Entry matrix of a negated strictly proper transfer function. -/
@[simp] theorem neg_entry (S : StrictlyProperTransferFun mHat nHat) : (-S).entry = -S.entry := by
  rfl
/-- Entry matrix of a difference of strictly proper transfer functions. -/
@[simp] theorem sub_entry (S₁ S₂ : StrictlyProperTransferFun mHat nHat) :
    (S₁ - S₂).entry = S₁.entry - S₂.entry := by
  change (S₁ + -S₂).entry = _; rw [add_entry, neg_entry, ← sub_eq_add_neg]
/-- Entry matrix of a real scalar multiple of a strictly proper transfer function. -/
@[simp] theorem smul_entry (c : ℝ) (S : StrictlyProperTransferFun mHat nHat) :
    (c • S).entry = c • S.entry := by rfl

end StrictlyProperTransferFun

/-- Canonical `CoeOut` from `StrictlyProperTransferFun` to `ProperTransferFun`. -/
instance : CoeOut (StrictlyProperTransferFun mHat nHat) (ProperTransferFun mHat nHat) :=
  ⟨StrictlyProperTransferFun.toProperTransferFun⟩
/-- Entrywise additive group structure on `StrictlyProperTransferFun mHat nHat`. -/
instance : AddCommGroup (StrictlyProperTransferFun mHat nHat) :=
  { nsmul := nsmulRec, zsmul := zsmulRec, sub_eq_add_neg := fun _ _ ↦ rfl
    add_assoc := fun _ _ _ ↦ by ext i j; simp [add_assoc]
    zero_add := fun _ ↦ by ext i j; simp
    add_zero := fun _ ↦ by ext i j; simp
    neg_add_cancel := fun _ ↦ by ext i j; simp
    add_comm := fun _ _ ↦ by ext i j; simp [add_comm] }
/-- Entrywise real vector space structure on `StrictlyProperTransferFun mHat nHat`. -/
instance : Module ℝ (StrictlyProperTransferFun mHat nHat) :=
  { one_smul := fun _ ↦ by ext i j; simp
    mul_smul := fun _ _ _ ↦ by ext i j; simp [mul_smul]
    smul_zero := fun _ ↦ by ext i j; simp
    smul_add := fun _ _ _ ↦ by ext i j; simp [smul_add]
    add_smul := fun _ _ _ ↦ by ext i j; simp [add_smul]
    zero_smul := fun _ ↦ by ext i j; simp }

namespace StrictlyProperTransferFun

/-- The finite set of complex poles of a strictly proper transfer function `S`. -/
def poles (S : StrictlyProperTransferFun mHat nHat) : Finset ℂ :=
  Finset.univ.biUnion fun p : mHat × nHat ↦
    ((S.entry p.1 p.2).denom.map Complex.ofRealHom).roots.toFinset
/-- Definitional expansion of `StrictlyProperTransferFun.poles`. -/
theorem poles_def (S : StrictlyProperTransferFun mHat nHat) :
    S.poles = Finset.univ.biUnion fun p : mHat × nHat ↦
      ((S.entry p.1 p.2).denom.map Complex.ofRealHom).roots.toFinset := by rfl

/-- Characterization of membership in `S.poles` via entry denominator roots. -/
@[simp] theorem mem_poles_iff (S : StrictlyProperTransferFun mHat nHat) (q : ℂ) :
    q ∈ S.poles ↔ ∃ i j, Polynomial.aeval q (S.entry i j).denom = 0 := by
  simp only [poles_def, Finset.mem_biUnion, Finset.mem_univ, Multiset.mem_toFinset, true_and,
    Prod.exists]
  exact exists₂_congr fun i j ↦ by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (RatFunc.denom_ne_zero _)),
      Polynomial.IsRoot.def, eval_map_ofReal]

/-- Every pole of `S : StrictlyProperTransferFun mHat nHat` lies in the open unit disk. -/
theorem poles_subset_openUnitDisk (S : StrictlyProperTransferFun mHat nHat) :
    (S.poles : Set ℂ) ⊆ Complex.openUnitDisk := by
  intro q hq; obtain ⟨i, j, hij⟩ := (S.mem_poles_iff q).mp hq
  exact Complex.mem_openUnitDisk_iff.mpr (S.stable i j q hij)

/-- Complex conjugation invariance of `S.poles`. -/
theorem star_mem_poles_iff (S : StrictlyProperTransferFun mHat nHat) (q : ℂ) :
    star q ∈ S.poles ↔ q ∈ S.poles := by
  simp only [S.mem_poles_iff, aeval_star_ofReal, star_eq_zero]

/-- A strictly proper transfer function has no poles if and only if it is identically zero. -/
@[simp] theorem poles_eq_empty_iff (S : StrictlyProperTransferFun mHat nHat) :
    S.poles = ∅ ↔ S = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rw [Finset.eq_empty_iff_forall_notMem]; simp⟩
  ext i j; simp only [zero_entry, Matrix.zero_apply]; by_contra hx
  let D : ℂ[X] := (S.entry i j).denom.map Complex.ofRealHom
  have hDm : D.Monic := (RatFunc.monic_denom _).map Complex.ofRealHom
  have hroots : D.roots = 0 := Multiset.eq_zero_of_forall_notMem fun q hq ↦ by
    have hmem := (S.mem_poles_iff q).mpr ⟨i, j,
      (eval_map_ofReal _ _).symm.trans ((Polynomial.mem_roots hDm.ne_zero).mp hq)⟩
    simp [h] at hmem
  have hD1 : D = 1 := by simpa [hroots] using (IsAlgClosed.splits D).eq_prod_roots_of_monic hDm
  have hdeg0 : (S.entry i j).denom.degree = 0 := by
    rw [← Polynomial.degree_map_eq_of_injective (f := Complex.ofRealHom)
      Complex.ofReal_injective (S.entry i j).denom]; change D.degree = 0; simp [hD1]
  have hlt := S.strictlyProper i j
  rw [Polynomial.degree_eq_natDegree (RatFunc.num_ne_zero hx), hdeg0] at hlt
  exact not_lt_of_ge (Nat.cast_nonneg _) hlt

/-- A strictly proper transfer function has at least one pole if and only if it is nonzero. -/
theorem poles_nonempty_iff (S : StrictlyProperTransferFun mHat nHat) :
    S.poles.Nonempty ↔ S ≠ 0 := by rw [Finset.nonempty_iff_ne_empty, ne_eq, S.poles_eq_empty_iff]

private lemma eval₂_denom_ne_zero_of_not_mem_poles (S : StrictlyProperTransferFun mHat nHat)
    {z : ℂ} (hz : z ∉ S.poles) (i : mHat) (j : nHat) :
    (S.entry i j).denom.eval₂ Complex.ofRealHom z ≠ 0 :=
  fun h ↦ hz ((S.mem_poles_iff z).mpr ⟨i, j, h⟩)

private lemma not_mem_poles_of_one_le_norm (S : StrictlyProperTransferFun mHat nHat)
    {z : ℂ} (hz : 1 ≤ ‖z‖) : z ∉ S.poles := fun hmem ↦
  by linarith [Complex.mem_openUnitDisk_iff.mp (S.poles_subset_openUnitDisk hmem)]

/-- Evaluation of the zero strictly proper transfer function. -/
@[simp] theorem eval_zero (z : ℂ) : (0 : StrictlyProperTransferFun mHat nHat).eval z = 0 := by
  ext i j; simp
/-- Evaluation of a sum of strictly proper transfer functions away from their poles. -/
theorem eval_add {S₁ S₂ : StrictlyProperTransferFun mHat nHat}
    {z : ℂ} (hz₁ : z ∉ S₁.poles) (hz₂ : z ∉ S₂.poles) :
    (S₁ + S₂).eval z = S₁.eval z + S₂.eval z := by
  ext i j; simp only [eval_apply, add_entry, Matrix.add_apply]
  exact RatFunc.eval_add Complex.ofRealHom z
    (eval₂_denom_ne_zero_of_not_mem_poles S₁ hz₁ i j)
    (eval₂_denom_ne_zero_of_not_mem_poles S₂ hz₂ i j)
/-- Evaluation of a sum of strictly proper transfer functions for `1 ≤ ‖z‖`. -/
theorem eval_add_of_one_le_norm (S₁ S₂ : StrictlyProperTransferFun mHat nHat) {z : ℂ}
    (hz : 1 ≤ ‖z‖) : (S₁ + S₂).eval z = S₁.eval z + S₂.eval z :=
  eval_add (not_mem_poles_of_one_le_norm S₁ hz) (not_mem_poles_of_one_le_norm S₂ hz)
/-- Evaluation of a negated strictly proper transfer function. -/
@[simp] theorem eval_neg (S : StrictlyProperTransferFun mHat nHat) (z : ℂ) :
    (-S).eval z = -S.eval z := by ext i j; simp [ratFunc_eval_neg]
/-- Evaluation of a difference of strictly proper transfer functions away from their poles. -/
theorem eval_sub {S₁ S₂ : StrictlyProperTransferFun mHat nHat}
    {z : ℂ} (hz₁ : z ∉ S₁.poles) (hz₂ : z ∉ S₂.poles) :
    (S₁ - S₂).eval z = S₁.eval z - S₂.eval z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← eval_neg]
  refine eval_add hz₁ fun h ↦ ?_
  obtain ⟨i, j, hij⟩ := ((-S₂).mem_poles_iff z).mp h
  rw [neg_entry, Matrix.neg_apply, ← eval_map_ofReal, Polynomial.eval_map] at hij
  exact hz₂ ((S₂.mem_poles_iff z).mpr ⟨i, j, Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero
    Complex.ofRealHom z (denom_neg_dvd (S₂.entry i j)) hij⟩)
/-- Evaluation of a difference of strictly proper transfer functions for `1 ≤ ‖z‖`. -/
theorem eval_sub_of_one_le_norm (S₁ S₂ : StrictlyProperTransferFun mHat nHat) {z : ℂ}
    (hz : 1 ≤ ‖z‖) : (S₁ - S₂).eval z = S₁.eval z - S₂.eval z :=
  eval_sub (not_mem_poles_of_one_le_norm S₁ hz) (not_mem_poles_of_one_le_norm S₂ hz)
/-- Evaluation of a real scalar multiple of a strictly proper transfer function. -/
@[simp] theorem eval_smul (c : ℝ) (S : StrictlyProperTransferFun mHat nHat) (z : ℂ) :
    (c • S).eval z = c • S.eval z := by ext i j; simp [ratFunc_eval_smul, Complex.real_smul]
/-- Conjugation symmetry of evaluation for strictly proper real transfer functions. -/
theorem eval_star (S : StrictlyProperTransferFun mHat nHat) (z : ℂ) :
    S.eval (star z) = (S.eval z).map star := by
  ext i j; rw [eval_apply, Matrix.map_apply, eval_apply, ratFunc_eval_star]

end StrictlyProperTransferFun
end TransferFunctions

/-! ### 2. Matrix Spectral and Frobenius Norms -/

section MatrixNorms

private lemma matrix_real_smul_eq {mHat nHat : Type*} (c : ℝ) (A : Matrix mHat nHat ℂ) :
    (c • A : Matrix mHat nHat ℂ) = (c : ℂ) • A := by ext i j; simp [Complex.real_smul]

variable {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]

/-- Spectral ($\ell^2$ operator) norm of a complex matrix. -/
def matrixOpNorm (A : Matrix mHat nHat ℂ) : ℝ := by
  classical exact @Norm.norm (Matrix mHat nHat ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm A
/-- Definitional bridge from `matrixOpNorm` to the $\ell^2$ operator norm. -/
theorem matrixOpNorm_def [DecidableEq nHat] (A : Matrix mHat nHat ℂ) :
    matrixOpNorm A =
      @Norm.norm (Matrix mHat nHat ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm A := by
  unfold matrixOpNorm; congr! 1
/-- Frobenius norm of a complex matrix. -/
def matrixFrobNorm (A : Matrix mHat nHat ℂ) : ℝ :=
  @Norm.norm (Matrix mHat nHat ℂ) Matrix.frobeniusNormedAddCommGroup.toNorm A
/-- Definitional bridge from `matrixFrobNorm` to the Frobenius norm. -/
theorem matrixFrobNorm_def (A : Matrix mHat nHat ℂ) :
    matrixFrobNorm A =
      @Norm.norm (Matrix mHat nHat ℂ) Matrix.frobeniusNormedAddCommGroup.toNorm A := by rfl

section L2OpNormAPI
open scoped Matrix.Norms.L2Operator

/-- Nonnegativity of `matrixOpNorm`. -/
theorem matrixOpNorm_nonneg (A : Matrix mHat nHat ℂ) : 0 ≤ matrixOpNorm A := by
  classical rw [matrixOpNorm_def]; exact norm_nonneg A
/-- Spectral norm of the zero matrix. -/
@[simp] theorem matrixOpNorm_zero : matrixOpNorm (0 : Matrix mHat nHat ℂ) = 0 := by
  classical rw [matrixOpNorm_def]; exact norm_zero
/-- Negation invariance of `matrixOpNorm`. -/
@[simp] theorem matrixOpNorm_neg (A : Matrix mHat nHat ℂ) : matrixOpNorm (-A) = matrixOpNorm A := by
  classical rw [matrixOpNorm_def, matrixOpNorm_def]; exact norm_neg A
/-- Complex scalar homogeneity of `matrixOpNorm`. -/
theorem matrixOpNorm_smul (c : ℂ) (A : Matrix mHat nHat ℂ) :
    matrixOpNorm (c • A) = ‖c‖ * matrixOpNorm A := by
  classical rw [matrixOpNorm_def, matrixOpNorm_def]; exact norm_smul c A
/-- Real scalar homogeneity of `matrixOpNorm`. -/
theorem matrixOpNorm_real_smul (c : ℝ) (A : Matrix mHat nHat ℂ) :
    matrixOpNorm (c • A) = |c| * matrixOpNorm A := by
  rw [matrix_real_smul_eq, matrixOpNorm_smul, Complex.norm_real, Real.norm_eq_abs]
/-- Triangle inequality for `matrixOpNorm`. -/
theorem matrixOpNorm_add_le (A B : Matrix mHat nHat ℂ) :
    matrixOpNorm (A + B) ≤ matrixOpNorm A + matrixOpNorm B := by
  classical rw [matrixOpNorm_def, matrixOpNorm_def, matrixOpNorm_def]; exact norm_add_le A B
/-- Difference triangle inequality for `matrixOpNorm`. -/
theorem matrixOpNorm_sub_le (A B : Matrix mHat nHat ℂ) :
    matrixOpNorm (A - B) ≤ matrixOpNorm A + matrixOpNorm B := by
  rw [sub_eq_add_neg, ← matrixOpNorm_neg B]; exact matrixOpNorm_add_le A (-B)
/-- Submultiplicativity of `matrixOpNorm` under matrix multiplication. -/
theorem matrixOpNorm_mul_le {lHat : Type*} [Fintype lHat]
    (A : Matrix lHat mHat ℂ) (B : Matrix mHat nHat ℂ) :
    matrixOpNorm (A * B) ≤ matrixOpNorm A * matrixOpNorm B := by
  classical
  rw [matrixOpNorm_def, matrixOpNorm_def, matrixOpNorm_def]
  exact Matrix.l2_opNorm_mul A B
/-- Definiteness of `matrixOpNorm`. -/
@[simp] theorem matrixOpNorm_eq_zero_iff (A : Matrix mHat nHat ℂ) :
    matrixOpNorm A = 0 ↔ A = 0 := by classical rw [matrixOpNorm_def]; exact norm_eq_zero
/-- Continuity of `matrixOpNorm`. -/
theorem continuous_matrixOpNorm : Continuous (matrixOpNorm : Matrix mHat nHat ℂ → ℝ) := by
  classical
  rw [show (matrixOpNorm : Matrix mHat nHat ℂ → ℝ) = norm from funext matrixOpNorm_def]
  exact continuous_norm

end L2OpNormAPI

section FrobNormAPI
open scoped Matrix.Norms.Frobenius

/-- Nonnegativity of `matrixFrobNorm`. -/
theorem matrixFrobNorm_nonneg (A : Matrix mHat nHat ℂ) : 0 ≤ matrixFrobNorm A := norm_nonneg A
/-- Frobenius norm of the zero matrix. -/
@[simp] theorem matrixFrobNorm_zero : matrixFrobNorm (0 : Matrix mHat nHat ℂ) = 0 := norm_zero
/-- Negation invariance of `matrixFrobNorm`. -/
@[simp] theorem matrixFrobNorm_neg (A : Matrix mHat nHat ℂ) :
    matrixFrobNorm (-A) = matrixFrobNorm A := norm_neg A
/-- Complex scalar homogeneity of `matrixFrobNorm`. -/
theorem matrixFrobNorm_smul (c : ℂ) (A : Matrix mHat nHat ℂ) :
    matrixFrobNorm (c • A) = ‖c‖ * matrixFrobNorm A := norm_smul c A
/-- Real scalar homogeneity of `matrixFrobNorm`. -/
theorem matrixFrobNorm_real_smul (c : ℝ) (A : Matrix mHat nHat ℂ) :
    matrixFrobNorm (c • A) = |c| * matrixFrobNorm A := by
  rw [matrix_real_smul_eq, matrixFrobNorm_smul, Complex.norm_real, Real.norm_eq_abs]
/-- Triangle inequality for `matrixFrobNorm`. -/
theorem matrixFrobNorm_add_le (A B : Matrix mHat nHat ℂ) :
    matrixFrobNorm (A + B) ≤ matrixFrobNorm A + matrixFrobNorm B := norm_add_le A B
/-- Difference triangle inequality for `matrixFrobNorm`. -/
theorem matrixFrobNorm_sub_le (A B : Matrix mHat nHat ℂ) :
    matrixFrobNorm (A - B) ≤ matrixFrobNorm A + matrixFrobNorm B := by
  rw [sub_eq_add_neg, ← matrixFrobNorm_neg B]; exact matrixFrobNorm_add_le A (-B)
/-- Squared Frobenius norm as the sum of squared entry moduli. -/
theorem matrixFrobNorm_sq_eq_sum (A : Matrix mHat nHat ℂ) :
    matrixFrobNorm A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [matrixFrobNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (by positivity)]; simp only [Real.rpow_two]
/-- Every matrix entry is bounded in modulus by `matrixFrobNorm`. -/
theorem norm_entry_le_matrixFrobNorm (A : Matrix mHat nHat ℂ) (i : mHat) (j : nHat) :
    ‖A i j‖ ≤ matrixFrobNorm A := Matrix.norm_apply_le_frobenius_norm A i j
/-- Definiteness of `matrixFrobNorm`. -/
@[simp] theorem matrixFrobNorm_eq_zero_iff (A : Matrix mHat nHat ℂ) :
    matrixFrobNorm A = 0 ↔ A = 0 := norm_eq_zero
/-- Continuity of `matrixFrobNorm`. -/
theorem continuous_matrixFrobNorm : Continuous (matrixFrobNorm : Matrix mHat nHat ℂ → ℝ) :=
  continuous_norm
/-- Sharp dimension bound: `matrixFrobNorm A ≤ √(min mHat nHat) * matrixOpNorm A`. -/
theorem matrixFrobNorm_le_sqrt_min_mul_matrixOpNorm (A : Matrix mHat nHat ℂ) :
    matrixFrobNorm A ≤
      Real.sqrt (min (Fintype.card mHat) (Fintype.card nHat) : ℝ) * matrixOpNorm A := by
  classical
  have hn : matrixFrobNorm A ≤ Real.sqrt (Fintype.card nHat : ℝ) * matrixOpNorm A := by
    rw [matrixFrobNorm_def, matrixOpNorm_def]
    exact Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm A
  have hm : matrixFrobNorm A ≤ Real.sqrt (Fintype.card mHat : ℝ) * matrixOpNorm A := by
    have h1 := Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm Aᴴ
    rwa [Matrix.frobenius_norm_conjTranspose, Matrix.l2_opNorm_conjTranspose,
      ← matrixFrobNorm_def, ← matrixOpNorm_def] at h1
  rcases le_total (Fintype.card mHat) (Fintype.card nHat) with hmn | hnm
  · rwa [min_eq_left (Nat.cast_le.mpr hmn)]
  · rwa [min_eq_right (Nat.cast_le.mpr hnm)]

end FrobNormAPI
end MatrixNorms

section FinOneMatrixNorms

/-- Spectral norm of a `1 × 1` complex matrix equals the modulus of its entry. -/
@[simp] theorem matrixOpNorm_fin_one (w : ℂ) :
    matrixOpNorm (Matrix.of fun (_ _ : Fin 1) ↦ w) = ‖w‖ := by
  rw [show (Matrix.of fun (_ _ : Fin 1) ↦ w) = w • (1 : Matrix (Fin 1) (Fin 1) ℂ) by
    ext i j; fin_cases i; fin_cases j; simp, matrixOpNorm_def]
  exact Matrix.l2_opNorm_smul_one w
/-- Frobenius norm of a `1 × 1` complex matrix equals the modulus of its entry. -/
@[simp] theorem matrixFrobNorm_fin_one (w : ℂ) :
    matrixFrobNorm (Matrix.of fun (_ _ : Fin 1) ↦ w) = ‖w‖ := by
  have hsq : matrixFrobNorm (Matrix.of fun (_ _ : Fin 1) ↦ w) ^ 2 = ‖w‖ ^ 2 := by
    rw [matrixFrobNorm_sq_eq_sum]; simp
  nlinarith [matrixFrobNorm_nonneg (Matrix.of fun (_ _ : Fin 1) ↦ w), norm_nonneg w]

end FinOneMatrixNorms

end Papers.arxiv_2207_03982
