module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Analysis.Complex.Germ.Algebra
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded
public import TauCeti.Analysis.Complex.Laurent.Expansion
public import TauCeti.Analysis.LocallyConvex.FinalTopology
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Topology.MetricSpace.EBall

/-!
# Holomorphic Germs on the Unit Circle and Laurent Projections

Complex-analytic function-germ and Laurent-projection foundations for the 2D Toda
Dubrovin-Frobenius manifold under standard Lean axioms (`arXiv:2203.13142v1`, §2.1, §2.3).
-/

public noncomputable section
namespace Papers.arxiv_2203_13142
open Complex Filter Metric Set TauCeti Topology TopologicalSpace
open scoped Real ENNReal

/-! ### Domains `S¹` and `D₀`, holomorphic germs on `S¹`, and extensionality -/

/-- The unit circle `S¹ = {z ∈ ℂ | ‖z‖ = 1}`. -/
def unitCircle : Set ℂ := sphere (0 : ℂ) 1
theorem unitCircle_def : unitCircle = sphere (0 : ℂ) 1 := (rfl)
@[simp] theorem mem_unitCircle_iff {z : ℂ} : z ∈ unitCircle ↔ ‖z‖ = 1 := by simp [unitCircle]
theorem ne_zero_of_mem_unitCircle {z : ℂ} (hz : z ∈ unitCircle) : z ≠ 0 := by
  rintro rfl; norm_num [unitCircle] at hz
theorem inv_mem_unitCircle_iff {z : ℂ} : z⁻¹ ∈ unitCircle ↔ z ∈ unitCircle := by simp [unitCircle]
theorem circleMap_mem_unitCircle (θ : ℝ) : circleMap 0 1 θ ∈ unitCircle := by simp [unitCircle]
theorem isCompact_unitCircle : IsCompact unitCircle := isCompact_sphere 0 1
/-- The closed unit disc `D₀ = {z ∈ ℂ | ‖z‖ ≤ 1}`. -/
def closedUnitDisc : Set ℂ := closedBall (0 : ℂ) 1
theorem closedUnitDisc_def : closedUnitDisc = closedBall (0 : ℂ) 1 := (rfl)
@[simp] theorem mem_closedUnitDisc_iff {z} : z ∈ closedUnitDisc ↔ ‖z‖ ≤ 1 := by
  simp [closedUnitDisc]
theorem unitCircle_subset_closedUnitDisc : unitCircle ⊆ closedUnitDisc :=
  sphere_subset_closedBall
theorem isCompact_closedUnitDisc : IsCompact closedUnitDisc := isCompact_closedBall 0 1
/-- The `ℂ`-algebra `ℋ(S¹)` of holomorphic function germs along the unit circle. -/
abbrev HolomorphicCircle : Type := holomorphicGerms unitCircle
/-- Construct a holomorphic germ on `unitCircle` from an analytic representative. -/
def ofFunCircle (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f unitCircle) : HolomorphicCircle :=
  holomorphicGerms.ofFun f hf
theorem ofFunCircle_def (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f unitCircle) : ofFunCircle f hf =
  holomorphicGerms.ofFun f hf := (rfl)
/-- Pointwise evaluation on `unitCircle` as a `ℂ`-algebra homomorphism. -/
def evalCircleAlgHom (z : ℂ) (hz : z ∈ unitCircle) : HolomorphicCircle →ₐ[ℂ] ℂ :=
  holomorphicGerms.eval z hz
theorem evalCircleAlgHom_def (z : ℂ) (hz : z ∈ unitCircle) : evalCircleAlgHom z hz =
  holomorphicGerms.eval z hz := (rfl)
/-- Pointwise evaluation of `f : HolomorphicCircle` at `z : ℂ` (supported on `unitCircle`). -/
def evalCircle (f : HolomorphicCircle) (z : ℂ) : ℂ := @dite ℂ (z ∈ unitCircle) (Classical.dec _)
  (fun hz ↦ evalCircleAlgHom z hz f) fun _ ↦ 0
theorem evalCircleAlgHom_apply (z : ℂ) (hz : z ∈ unitCircle) (f : HolomorphicCircle) :
    evalCircleAlgHom z hz f = evalCircle f z := by classical simp [evalCircle, hz]
@[simp] theorem evalCircle_ofFunCircle (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f unitCircle) {z} (hz :
    z ∈ unitCircle) : evalCircle (ofFunCircle f hf) z = f z := by
  classical simp [evalCircle, hz, evalCircleAlgHom, ofFunCircle]
section EvalOps
variable (c : ℂ) (f g : HolomorphicCircle) (n : ℕ)
@[simp] theorem evalCircle_zero (z : ℂ) : evalCircle 0 z = 0 := by classical simp [evalCircle]
@[simp] theorem evalCircle_one {z} (hz : z ∈ unitCircle) : evalCircle 1 z = 1 := by
  classical simp [evalCircle, hz]
@[simp] theorem evalCircle_algebraMap {z} (hz : z ∈ unitCircle) :
    evalCircle (algebraMap ℂ HolomorphicCircle c) z = c := by classical simp [evalCircle, hz]
@[simp] theorem evalCircle_add (z : ℂ) : evalCircle (f + g) z = evalCircle f z + evalCircle g z :=
  by classical by_cases hz : z ∈ unitCircle <;> simp [evalCircle, hz]
@[simp] theorem evalCircle_neg (z : ℂ) : evalCircle (-f) z = -evalCircle f z := by
  classical by_cases hz : z ∈ unitCircle <;> simp [evalCircle, hz]
@[simp] theorem evalCircle_sub (z : ℂ) : evalCircle (f - g) z = evalCircle f z - evalCircle g z :=
  by classical by_cases hz : z ∈ unitCircle <;> simp [evalCircle, hz]
@[simp] theorem evalCircle_mul (z : ℂ) : evalCircle (f * g) z = evalCircle f z * evalCircle g z :=
  by classical by_cases hz : z ∈ unitCircle <;> simp [evalCircle, hz]
@[simp] theorem evalCircle_smul (z : ℂ) : evalCircle (c • f) z = c * evalCircle f z := by
  classical by_cases hz : z ∈ unitCircle <;> simp [evalCircle, hz]
@[simp] theorem evalCircle_pow {z} (hz : z ∈ unitCircle) :
    evalCircle (f ^ n) z = evalCircle f z ^ n := by classical simp [evalCircle, hz]
end EvalOps
private lemma frequently_mem_unitCircle_nhdsWithin_ne {z₀ : ℂ} (hz₀ : z₀ ∈ unitCircle) : ∃ᶠ z in
    𝓝[≠] z₀, z ∈ unitCircle := by
  rw [Filter.frequently_iff]; intro U hU; obtain ⟨V, hVo, hz₀V, hVU⟩ := mem_nhdsWithin.mp hU
  have hc : ContinuousAt (fun t : ℝ ↦ z₀ * Complex.exp (t * Complex.I)) 0 := by fun_prop
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds
    ((show z₀ * Complex.exp ((0 : ℝ) * Complex.I) = z₀ by simp) ▸ hVo.mem_nhds hz₀V))
  let t : ℝ := min (δ / 2) (Real.pi / 2)
  have ht0 : 0 < t := lt_min (half_pos hδ) (half_pos Real.pi_pos)
  have htb : t ∈ ball (0 : ℝ) δ := mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact (min_le_left _ _).trans_lt
      (half_lt_self hδ))
  refine ⟨z₀ * Complex.exp (t * Complex.I), hVU ⟨hb htb, fun heq ↦ ?_⟩, ?_⟩
  · have him := congrArg Complex.im (mul_left_cancel₀ (ne_zero_of_mem_unitCircle hz₀)
      (heq.trans (mul_one z₀).symm))
    rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_I_im,
      Complex.sin_ofReal_re, zero_add, Complex.one_im] at him
    exact (Real.sin_pos_of_pos_of_lt_pi ht0 ((min_le_right _ _).trans_lt
      (half_lt_self Real.pi_pos))).ne' him
  · rw [mem_unitCircle_iff, norm_mul, mem_unitCircle_iff.mp hz₀, one_mul,
      Complex.norm_exp_ofReal_mul_I]
/-- Two holomorphic germs on `unitCircle` are equal iff they agree pointwise on `unitCircle`. -/
theorem evalCircle_ext {f g : HolomorphicCircle} (h : ∀ z ∈ unitCircle, evalCircle f z =
    evalCircle g z) : f = g := by
  obtain ⟨φ, hφ, rfl⟩ := holomorphicGerms.exists_ofFun_eq f
  obtain ⟨ψ, hψ, rfl⟩ := holomorphicGerms.exists_ofFun_eq g
  rw [holomorphicGerms.ofFun_eq_iff, Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
  refine fun z₀ hz₀ ↦ ((hφ z₀ hz₀).frequently_eq_iff_eventually_eq (hψ z₀ hz₀)).mp
    ((frequently_mem_unitCircle_nhdsWithin_ne hz₀).mono fun z hz ↦ ?_)
  have h1 := h z hz; rwa [← ofFunCircle_def, ← ofFunCircle_def, evalCircle_ofFunCircle _ _ hz,
    evalCircle_ofFunCircle _ _ hz] at h1

/-! ### Coordinate powers, guarded inversion, and complex derivative -/

private lemma analyticOnNhd_zpow_unitCircle (k : ℤ) : AnalyticOnNhd ℂ (fun w : ℂ ↦ w ^ k)
  unitCircle := ((DifferentiableOn.analyticOnNhd (fun _ hw ↦ (differentiableAt_id.zpow (Or.inl
  hw)).differentiableWithinAt) isOpen_ne)).mono fun _ hw ↦ ne_zero_of_mem_unitCircle hw
/-- The coordinate germ `z` on `unitCircle`. -/
def coordZ : HolomorphicCircle := ofFunCircle id analyticOnNhd_id
/-- The inverse coordinate germ `z⁻¹` on `unitCircle`. -/
def coordZInv : HolomorphicCircle :=
  ofFunCircle (fun z ↦ z⁻¹) (by simpa [zpow_neg_one] using analyticOnNhd_zpow_unitCircle (-1))
@[simp] theorem evalCircle_coordZ {z} (hz : z ∈ unitCircle) : evalCircle coordZ z = z := by
  simp [coordZ, hz]
@[simp] theorem evalCircle_coordZInv {z} (hz : z ∈ unitCircle) : evalCircle coordZInv z = z⁻¹ :=
  by simp [coordZInv, evalCircle_ofFunCircle _ _ hz]
@[simp] theorem coordZ_mul_coordZInv : coordZ * coordZInv = 1 :=
  evalCircle_ext fun _ hz ↦ by simp [hz, mul_inv_cancel₀ (ne_zero_of_mem_unitCircle hz)]
@[simp] theorem coordZInv_mul_coordZ : coordZInv * coordZ = 1 := by
  rw [mul_comm, coordZ_mul_coordZInv]
/-- The coordinate germ `z` bundled as a unit of `HolomorphicCircle`. -/
def coordZUnit : HolomorphicCircleˣ := ⟨coordZ, coordZInv, coordZ_mul_coordZInv,
  coordZInv_mul_coordZ⟩
/-- Integer powers `z ^ k` of the coordinate germ in `HolomorphicCircle`. -/
def coordZPow (k : ℤ) : HolomorphicCircle := ((coordZUnit ^ k : HolomorphicCircleˣ) : _)
@[simp] theorem coordZPow_zero : coordZPow 0 = 1 := by simp [coordZPow]
@[simp] theorem coordZPow_one : coordZPow 1 = coordZ := by simp [coordZPow, coordZUnit]
@[simp] theorem coordZPow_neg_one : coordZPow (-1) = coordZInv := by simp [coordZPow, coordZUnit]
theorem coordZPow_add (m n) : coordZPow (m + n) = coordZPow m * coordZPow n := by
  simp [coordZPow, zpow_add]
theorem coordZPow_neg_mul (k) : coordZPow (-k) * coordZPow k = 1 := by
  rw [← coordZPow_add, neg_add_cancel, coordZPow_zero]
@[simp] theorem coordZPow_natCast (n : ℕ) : coordZPow (n : ℤ) = coordZ ^ n := by
  simp [coordZPow, coordZUnit]
@[simp] theorem evalCircle_coordZPow (k) {z} (hz : z ∈ unitCircle) : evalCircle (coordZPow k) z =
    z ^ k := by
  let uz : ℂˣ := Units.mk0 z (ne_zero_of_mem_unitCircle hz)
  have hu : Units.map (evalCircleAlgHom z hz).toMonoidHom coordZUnit = uz :=
    Units.ext (by simp [uz, coordZUnit, evalCircleAlgHom_apply, hz])
  have h := congrArg Units.val ((Units.map (evalCircleAlgHom z hz).toMonoidHom).map_zpow
    coordZUnit k)
  rw [hu, Units.coe_map, Units.val_zpow_eq_zpow_val] at h
  exact (evalCircleAlgHom_apply z hz _).symm.trans h
/-- Predicate asserting that `f : HolomorphicCircle` is nonvanishing on `unitCircle`. -/
def IsNonvanishingOnCircle (f : HolomorphicCircle) : Prop := ∀ z ∈ unitCircle, evalCircle f z ≠ 0
@[simp] theorem isNonvanishingOnCircle_iff {f} : IsNonvanishingOnCircle f ↔ ∀ z ∈ unitCircle,
  evalCircle f z ≠ 0 := Iff.rfl
theorem isUnit_iff_isNonvanishingOnCircle {f} : IsUnit f ↔ IsNonvanishingOnCircle f := by
  rw [holomorphicGerms.isUnit_iff, isNonvanishingOnCircle_iff]
  exact forall₂_congr fun z hz ↦ by rw [← evalCircleAlgHom_def, evalCircleAlgHom_apply]
/-- Multiplicative inverse on `HolomorphicCircle` (returning `0` when `f` is not a unit). -/
def invCircle (f : HolomorphicCircle) : HolomorphicCircle := @dite _ (IsUnit f) (Classical.dec _)
  (fun hf ↦ ((hf.unit⁻¹ : HolomorphicCircleˣ) : _)) fun _ ↦ 0
/-- Division of holomorphic germs on `unitCircle` via `invCircle`. -/
def divCircle (f g : HolomorphicCircle) : HolomorphicCircle := f * invCircle g
theorem divCircle_def (f g) : divCircle f g = f * invCircle g := (rfl)
theorem mul_invCircle_cancel {f} (hf : IsNonvanishingOnCircle f) : f * invCircle f = 1 := by
  classical simp [invCircle, isUnit_iff_isNonvanishingOnCircle.mpr hf]
theorem invCircle_mul_cancel {f} (hf : IsNonvanishingOnCircle f) : invCircle f * f = 1 := by
  rw [mul_comm, mul_invCircle_cancel hf]
theorem evalCircle_invCircle {f} (hf : IsNonvanishingOnCircle f) {z} (hz : z ∈ unitCircle) :
    evalCircle (invCircle f) z = (evalCircle f z)⁻¹ := mul_left_cancel₀ (hf z hz) (by
  rw [← evalCircle_mul, mul_invCircle_cancel hf, evalCircle_one hz, mul_inv_cancel₀ (hf z hz)])
theorem evalCircle_divCircle (f) {g} (hg : IsNonvanishingOnCircle g) {z} (hz : z ∈ unitCircle) :
    evalCircle (divCircle f g) z = evalCircle f z / evalCircle g z := by
  rw [divCircle_def, evalCircle_mul, evalCircle_invCircle hg hz, div_eq_mul_inv]
@[simp] theorem invCircle_coordZ : invCircle coordZ = coordZInv := evalCircle_ext fun _ hz ↦ by
  rw [evalCircle_invCircle (fun _ hw ↦ by simpa [hw] using ne_zero_of_mem_unitCircle hw) hz,
    evalCircle_coordZ hz, evalCircle_coordZInv hz]
@[simp] theorem divCircle_one (f) : divCircle f 1 = f := evalCircle_ext fun _ hz ↦ by
  rw [evalCircle_divCircle _ (fun _ hw ↦ by simp [hw]) hz, evalCircle_one hz, div_one]
@[simp] theorem zero_divCircle (g) : divCircle 0 g = 0 := by simp [divCircle]
@[simp] theorem add_divCircle (f₁ f₂ g) :
    divCircle (f₁ + f₂) g = divCircle f₁ g + divCircle f₂ g := by simp [divCircle, add_mul]
@[simp] theorem smul_divCircle (c : ℂ) (f g) : divCircle (c • f) g = c • divCircle f g := by
  simp [divCircle]
theorem mul_divCircle_cancel (f) {g} (hg : IsNonvanishingOnCircle g) : g * divCircle f g = f :=
    by rw [divCircle_def, ← mul_assoc, mul_comm g f, mul_assoc, mul_invCircle_cancel hg, mul_one]
private lemma analyticOnNhd_deriv_of_analyticOnNhd {s : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ
    f s) : AnalyticOnNhd ℂ (deriv f) s := by
  have ho : IsOpen {z : ℂ | AnalyticAt ℂ f z} := isOpen_analyticAt ℂ f
  have hd : DifferentiableOn ℂ f {z : ℂ | AnalyticAt ℂ f z} :=
    fun _ hz ↦ hz.differentiableAt.differentiableWithinAt
  exact ((hd.deriv ho).analyticOnNhd ho).mono hf
private def derivCircleAux (g : HolomorphicCircle) : HolomorphicCircle :=
  let h := holomorphicGerms.exists_ofFun_eq g
  ofFunCircle (deriv h.choose) (analyticOnNhd_deriv_of_analyticOnNhd h.choose_spec.choose)
private lemma derivCircleAux_ofFun (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f unitCircle) :
    derivCircleAux (holomorphicGerms.ofFun f hf) =
      ofFunCircle (deriv f) (analyticOnNhd_deriv_of_analyticOnNhd hf) :=
  evalCircle_ext fun z hz ↦ by
    dsimp [derivCircleAux]; rw [evalCircle_ofFunCircle _ _ hz, evalCircle_ofFunCircle _ _ hz]
    have heq := (holomorphicGerms.ofFun_eq_iff _ _).mp
      (holomorphicGerms.exists_ofFun_eq (holomorphicGerms.ofFun f hf)).choose_spec.choose_spec
    exact (Filter.EventuallyEq.deriv (eventually_nhdsSet_iff_forall.mp heq z hz)).self_of_nhds
/-- Complex differentiation `∂_z` as a `ℂ`-derivation on `HolomorphicCircle`. -/
def derivCircle : Derivation ℂ HolomorphicCircle HolomorphicCircle where
  toFun := derivCircleAux
  map_add' g₁ g₂ := by
    obtain ⟨f₁, hf₁, rfl⟩ := holomorphicGerms.exists_ofFun_eq g₁
    obtain ⟨f₂, hf₂, rfl⟩ := holomorphicGerms.exists_ofFun_eq g₂
    rw [← holomorphicGerms.ofFun_add, derivCircleAux_ofFun, derivCircleAux_ofFun,
      derivCircleAux_ofFun]
    exact evalCircle_ext fun z hz ↦ by
      simp [hz, deriv_add (hf₁ z hz).differentiableAt (hf₂ z hz).differentiableAt]
  map_smul' c g := by
    obtain ⟨f, hf, rfl⟩ := holomorphicGerms.exists_ofFun_eq g
    rw [RingHom.id_apply, Algebra.smul_def, ← holomorphicGerms.ofFun_const,
      ← holomorphicGerms.ofFun_mul, derivCircleAux_ofFun, derivCircleAux_ofFun]
    exact evalCircle_ext fun z hz ↦ by simp [hz, Pi.mul_def]
  map_one_eq_zero' := by
    dsimp; rw [← map_one (algebraMap ℂ _), ← holomorphicGerms.ofFun_const, derivCircleAux_ofFun]
    exact evalCircle_ext fun _ hz ↦ by simp [hz]
  leibniz' g₁ g₂ := by
    obtain ⟨f₁, hf₁, rfl⟩ := holomorphicGerms.exists_ofFun_eq g₁
    obtain ⟨f₂, hf₂, rfl⟩ := holomorphicGerms.exists_ofFun_eq g₂
    dsimp; rw [← holomorphicGerms.ofFun_mul, derivCircleAux_ofFun, derivCircleAux_ofFun,
      derivCircleAux_ofFun]
    exact evalCircle_ext fun z hz ↦ by
      simp only [evalCircle_add, evalCircle_mul, ← ofFunCircle_def, evalCircle_ofFunCircle _ _ hz,
        deriv_mul (hf₁ z hz).differentiableAt (hf₂ z hz).differentiableAt]; ring
theorem derivCircle_ofFunCircle (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f unitCircle) (hdf :
  AnalyticOnNhd ℂ (deriv f) unitCircle) : derivCircle (ofFunCircle f hf) = ofFunCircle (deriv f)
  hdf := derivCircleAux_ofFun f hf
@[simp] theorem evalCircle_derivCircle_ofFunCircle (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f
    unitCircle) {z} (hz : z ∈ unitCircle) : evalCircle (derivCircle (ofFunCircle f hf)) z = deriv
    f z := by
  rw [derivCircle_ofFunCircle f hf (analyticOnNhd_deriv_of_analyticOnNhd hf),
    evalCircle_ofFunCircle _ _ hz]
theorem derivCircle_mul (f g) : derivCircle (f * g) = f * derivCircle g + g * derivCircle f := by
  simp [smul_eq_mul]
theorem derivCircle_algebraMap (c : ℂ) : derivCircle (algebraMap ℂ HolomorphicCircle c) = 0 :=
  derivCircle.map_algebraMap c
@[simp] theorem derivCircle_coordZ : derivCircle coordZ = 1 :=
  evalCircle_ext fun _ hz ↦ by simp [coordZ, hz]
private lemma nonvanishing_sq {f : HolomorphicCircle} (hf : IsNonvanishingOnCircle f) :
    IsNonvanishingOnCircle (f ^ 2) := fun z hz ↦ by
  rw [evalCircle_pow _ _ hz]; exact pow_ne_zero 2 (hf z hz)
theorem derivCircle_invCircle {f} (hf : IsNonvanishingOnCircle f) : derivCircle (invCircle f) =
    -divCircle (derivCircle f) (f ^ 2) := by
  have h1 : f * derivCircle (invCircle f) + invCircle f * derivCircle f = 0 := by
    rw [← derivCircle_mul, mul_invCircle_cancel hf, derivCircle.map_one_eq_zero]
  have hinv : invCircle f * invCircle f = invCircle (f ^ 2) := evalCircle_ext fun z hz ↦ by
    rw [evalCircle_mul, evalCircle_invCircle hf hz, evalCircle_invCircle (nonvanishing_sq hf) hz,
      evalCircle_pow _ _ hz, sq, mul_inv]
  calc derivCircle (invCircle f) = invCircle f * (f * derivCircle (invCircle f)) := by
        rw [← mul_assoc, invCircle_mul_cancel hf, one_mul]
    _ = -(derivCircle f * (invCircle f * invCircle f)) := by
        rw [eq_neg_of_add_eq_zero_left h1]; ring
    _ = -divCircle (derivCircle f) (f ^ 2) := by rw [hinv, divCircle_def]
theorem derivCircle_divCircle (f) {g} (hg : IsNonvanishingOnCircle g) : derivCircle (divCircle f
    g) = divCircle (derivCircle f * g - f * derivCircle g) (g ^ 2) := by
  have hinv : invCircle g = divCircle g (g ^ 2) := evalCircle_ext fun z hz ↦ by
    rw [evalCircle_invCircle hg hz, evalCircle_divCircle _ (nonvanishing_sq hg) hz,
      evalCircle_pow _ _ hz, sq, div_mul_eq_div_div, div_self (hg z hz), one_div]
  rw [divCircle_def, derivCircle_mul, derivCircle_invCircle hg, hinv]; simp only [divCircle_def]
  ring
@[simp] theorem derivCircle_coordZPow (k : ℤ) :
    derivCircle (coordZPow k) = (k : ℂ) • coordZPow (k - 1) := evalCircle_ext fun z hz ↦ by
  rw [show coordZPow k = ofFunCircle (fun w ↦ w ^ k) (analyticOnNhd_zpow_unitCircle k) from
    evalCircle_ext fun w hw ↦ by rw [evalCircle_coordZPow _ hw, evalCircle_ofFunCircle _ _ hw],
    evalCircle_derivCircle_ofFunCircle _ _ hz, deriv_zpow, evalCircle_smul,
    evalCircle_coordZPow _ hz]
@[simp] theorem derivCircle_coordZInv : derivCircle coordZInv = -coordZInv ^ 2 := by
  rw [← coordZPow_neg_one, derivCircle_coordZPow]; refine evalCircle_ext fun z hz ↦ ?_
  rw [evalCircle_smul, evalCircle_coordZPow _ hz, evalCircle_neg, evalCircle_pow _ _ hz,
    evalCircle_coordZPow _ hz, show (-1 - 1 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
    zpow_neg_one, inv_pow]; push_cast; ring
/-- Iterated complex derivative `∂_z^n` as a `ℂ`-linear endomorphism of `HolomorphicCircle`. -/
def iteratedDerivCircle : ℕ → HolomorphicCircle →ₗ[ℂ] HolomorphicCircle
  | 0 => .id
  | n + 1 => derivCircle.toLinearMap.comp (iteratedDerivCircle n)
@[simp] theorem iteratedDerivCircle_zero (f) : iteratedDerivCircle 0 f = f := (rfl)
@[simp] theorem iteratedDerivCircle_succ (n) (f) : iteratedDerivCircle (n + 1) f = derivCircle
  (iteratedDerivCircle n f) := (rfl)

/-! ### Annulus Laurent series, `laurentCoeff`, `circleInt`, and projections -/

private lemma eball_one_lt {R : ℝ} (hR : 1 < R) : ENNReal.ofReal 1 < ENNReal.ofReal R :=
  (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR)).mpr hR
private lemma radialProj_mem_and_dist {z : ℂ} (hz : 0 < ‖z‖) : ((‖z‖ : ℂ)⁻¹) * z ∈ unitCircle ∧
    dist z (((‖z‖ : ℂ)⁻¹) * z) = |‖z‖ - 1| := by
  refine ⟨by rw [mem_unitCircle_iff, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hz.le, inv_mul_cancel₀ hz.ne'], ?_⟩
  have hdiff : z - ((‖z‖ : ℂ)⁻¹) * z = (((‖z‖ - 1 : ℝ) / ‖z‖ : ℝ) : ℂ) * z := by
    push_cast; rw [sub_div, div_self (Complex.ofReal_ne_zero.mpr hz.ne'), one_div, sub_mul,
      one_mul]
  rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hz,
    div_mul_cancel₀ _ hz.ne']
private lemma exists_annulus_subset_open {U : Set ℂ} (hU : IsOpen U) (hs : unitCircle ⊆ U) : ∃ r
    R : ℝ, 0 < r ∧ r < 1 ∧ 1 < R ∧ eball (0 : ℂ) (ENNReal.ofReal R) \ closedBall 0 r ⊆ U := by
  obtain ⟨δ, hδ, hthick⟩ := isCompact_unitCircle.exists_thickening_subset_open hU hs
  let ε : ℝ := min (δ / 2) (1 / 2); have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _; have hεδ : ε < δ := (min_le_left _ _).trans_lt
    (half_lt_self hδ)
  refine ⟨1 - ε, 1 + ε, by linarith, by linarith, by linarith, fun z hz ↦ hthick ?_⟩
  have hz_lt : ‖z‖ < 1 + ε := by
    have hed := hz.1; rw [mem_eball, edist_dist] at hed
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hed
  have hz_gt : 1 - ε < ‖z‖ := lt_of_not_ge fun h ↦ hz.2 (by simpa using h)
  obtain ⟨hm, hd⟩ := radialProj_mem_and_dist (z := z) (by linarith)
  refine mem_thickening_iff.mpr ⟨_, hm, ?_⟩; rw [hd, abs_lt]; exact ⟨by linarith, by linarith⟩
private lemma exists_ball_subset_open_closedUnitDisc {U : Set ℂ} (hU : IsOpen U) (hs :
    closedUnitDisc ⊆ U) : ∃ R : ℝ, 1 < R ∧ ball (0 : ℂ) R ⊆ U := by
  obtain ⟨δ, hδ, hball⟩ := isCompact_closedUnitDisc.exists_thickening_subset_open hU hs
  refine ⟨1 + δ / 2, by linarith, fun z hz ↦ hball ?_⟩; have hlt : ‖z‖ < 1 + δ / 2 := by
    simpa using hz
  if hz1 : ‖z‖ ≤ 1 then
    exact mem_thickening_iff.mpr ⟨z, by simpa [closedUnitDisc] using hz1, by simp [hδ]⟩
  else
    push Not at hz1; obtain ⟨hm, hd⟩ := radialProj_mem_and_dist (zero_lt_one.trans hz1)
    exact mem_thickening_iff.mpr ⟨_, unitCircle_subset_closedUnitDisc hm,
      by rw [hd, abs_of_pos (sub_pos.mpr hz1)]; linarith⟩
private lemma circleIntegrable_evalCircle (f : HolomorphicCircle) : CircleIntegrable (evalCircle
    f) 0 1 := by
  obtain ⟨φ, hφ, rfl⟩ := holomorphicGerms.exists_ofFun_eq f
  have hc : ContinuousOn φ (sphere 0 1) := fun z hz ↦ (hφ z hz).continuousAt.continuousWithinAt
  have hi := hc.circleIntegrable zero_le_one; rw [CircleIntegrable] at hi ⊢
  exact hi.congr fun θ _ ↦
    (ofFunCircle_def φ hφ ▸ evalCircle_ofFunCircle φ hφ (circleMap_mem_unitCircle θ)).symm
/-- The `p`-th Laurent coefficient `(f)_p = (2πi)⁻¹ ∮_{|z|=1} f(z) z^{-p-1} dz` on `ℋ(S¹)`. -/
def laurentCoeff (p : ℤ) : HolomorphicCircle →ₗ[ℂ] ℂ where
  toFun f := circleLaurentCoeff (evalCircle f) 0 1 p
  map_add' f g := by
    change circleLaurentCoeff (evalCircle (f + g)) 0 1 p = _
    rw [show evalCircle (f + g) = fun z ↦ evalCircle f z + evalCircle g z from
      funext (evalCircle_add f g)]
    exact circleLaurentCoeff_add (circleIntegrable_evalCircle f) (circleIntegrable_evalCircle g) p
  map_smul' c f := by
    change circleLaurentCoeff (evalCircle (c • f)) 0 1 p = _
    rw [show evalCircle (c • f) = fun z ↦ c • evalCircle f z from funext (evalCircle_smul c f),
      RingHom.id_apply]; exact circleLaurentCoeff_smul c (evalCircle f) 0 1 p
theorem laurentCoeff_def (p : ℤ) (f : HolomorphicCircle) : laurentCoeff p f = (2 * Real.pi *
    Complex.I : ℂ)⁻¹ * ∮ z in C(0, 1), z ^ (-p - 1) * evalCircle f z := by
  simp [laurentCoeff, circleLaurentCoeff_def]
theorem laurentCoeff_ofFunCircle (p : ℤ) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f unitCircle) :
  laurentCoeff p (ofFunCircle f hf) = circleLaurentCoeff f 0 1 p := circleLaurentCoeff_congr
  zero_le_one (fun _ hz ↦ evalCircle_ofFunCircle f hf hz) p
/-- Every germ in `HolomorphicCircle` admits a Laurent series on a concentric annulus. -/
theorem exists_annulus_hasLaurentSeries (f : HolomorphicCircle) : ∃ (r R : ℝ) (φ : ℂ → ℂ) (hφ :
    AnalyticOnNhd ℂ φ unitCircle), 0 < r ∧ r < 1 ∧ 1 < R ∧ ofFunCircle φ hφ = f ∧
    HasLaurentSeriesOnAnnulus φ (fun n ↦ laurentCoeff n f) 0 r (ENNReal.ofReal R) := by
  obtain ⟨φ, hφ, rfl⟩ := holomorphicGerms.exists_ofFun_eq f
  obtain ⟨r, R, hr0, hr1, hR1, hsub⟩ := exists_annulus_subset_open (isOpen_analyticAt ℂ φ) hφ
  have hser := DifferentiableOn.hasLaurentSeriesOnAnnulus
    (fun z hz ↦ (hsub hz).differentiableAt.differentiableWithinAt) hr0.le hr1 (eball_one_lt hR1)
  rw [show circleLaurentCoeff φ 0 1 = fun n ↦ laurentCoeff n (ofFunCircle φ hφ) from
    funext fun n ↦ (laurentCoeff_ofFunCircle n φ hφ).symm] at hser
  exact ⟨r, R, φ, hφ, hr0, hr1, hR1, rfl, hser⟩
/-- Normalized contour integral `(2πi)⁻¹ ∮_{|z|=1} f(z) dz` on `HolomorphicCircle`. -/
def circleInt : HolomorphicCircle →ₗ[ℂ] ℂ := laurentCoeff (-1)
@[simp] theorem circleInt_eq_laurentCoeff_neg_one (f) : circleInt f = laurentCoeff (-1) f :=
  (rfl)
/-- Two germs in `HolomorphicCircle` are equal iff all of their Laurent coefficients agree. -/
theorem laurentCoeff_ext {f g : HolomorphicCircle} (h : ∀ p : ℤ, laurentCoeff p f = laurentCoeff
    p g) : f = g := by
  rw [← sub_eq_zero]
  obtain ⟨_, R, φ, hφ, _, hr1, hR1, hφeq, hser⟩ := exists_annulus_hasLaurentSeries (f - g)
  rw [show (fun n ↦ laurentCoeff n (f - g)) = fun _ ↦ 0 from funext fun n ↦ by simp [h n]] at hser
  rw [← hφeq]; refine evalCircle_ext fun z hz ↦ ?_
  have hs := hser.hasSum (sphere_subset_eball_sdiff_closedBall hr1 (eball_one_lt hR1) hz)
  simp only [smul_zero] at hs; rw [evalCircle_ofFunCircle _ _ hz, evalCircle_zero,
    hs.unique hasSum_zero]
section LaurentBasic
variable (p m : ℤ) (f : HolomorphicCircle)
@[simp] theorem laurentCoeff_coordZPow :
    laurentCoeff p (coordZPow m) = if p = m then 1 else 0 := by
  have h := circleLaurentCoeff_sub_zpow_smul (1 : ℂ) 0 zero_lt_one m p
  simp only [sub_zero, smul_eq_mul, mul_one] at h
  exact (circleLaurentCoeff_congr zero_le_one (fun _ hz ↦ evalCircle_coordZPow m hz) p).trans h
@[simp] theorem laurentCoeff_one : laurentCoeff p 1 = if p = 0 then 1 else 0 := by
  rw [← coordZPow_zero, laurentCoeff_coordZPow]
@[simp] theorem laurentCoeff_algebraMap (c : ℂ) :
    laurentCoeff p (algebraMap ℂ HolomorphicCircle c) = if p = 0 then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, laurentCoeff_one, smul_eq_mul]; split_ifs <;> simp
@[simp] theorem laurentCoeff_coordZ : laurentCoeff p coordZ = if p = 1 then 1 else 0 := by
  rw [← coordZPow_one, laurentCoeff_coordZPow]
@[simp] theorem laurentCoeff_coordZInv : laurentCoeff p coordZInv = if p = -1 then 1 else 0 := by
  rw [← coordZPow_neg_one, laurentCoeff_coordZPow]
@[simp] theorem laurentCoeff_coordZPow_mul : laurentCoeff p (coordZPow m * f) = laurentCoeff (p -
    m) f := by
  have h := circleLaurentCoeff_sub_zpow_smul_apply (evalCircle f) 0 1 m p
  simp only [sub_zero, smul_eq_mul] at h; exact (circleLaurentCoeff_congr zero_le_one
    (fun z hz ↦ by rw [evalCircle_mul, evalCircle_coordZPow m hz]) p).trans h
@[simp] theorem laurentCoeff_coordZ_mul : laurentCoeff p (coordZ * f) = laurentCoeff (p - 1) f :=
  by rw [← coordZPow_one, laurentCoeff_coordZPow_mul]
@[simp] theorem laurentCoeff_coordZInv_mul : laurentCoeff p (coordZInv * f) = laurentCoeff (p +
    1) f := by rw [← coordZPow_neg_one, laurentCoeff_coordZPow_mul, sub_neg_eq_add]
@[simp] theorem laurentCoeff_derivCircle : laurentCoeff p (derivCircle f) = ((p + 1 : ℤ) : ℂ) *
    laurentCoeff (p + 1) f := by
  obtain ⟨r, R, φ, hφ, hr0, hr1, hR1, rfl, hser⟩ := exists_annulus_hasLaurentSeries f
  rw [derivCircle_ofFunCircle φ hφ (analyticOnNhd_deriv_of_analyticOnNhd hφ),
    laurentCoeff_ofFunCircle, circleLaurentCoeff_deriv hser.differentiableOn hr0.le hr1
      (eball_one_lt hR1) p, laurentCoeff_ofFunCircle, smul_eq_mul]
theorem laurentCoeff_coordZ_mul_derivCircle : laurentCoeff p (coordZ * derivCircle f) = (p : ℂ) *
    laurentCoeff p f := by rw [laurentCoeff_coordZ_mul, laurentCoeff_derivCircle, sub_add_cancel]
/-- Integration of a complex derivative around `unitCircle` vanishes. -/
theorem circleInt_derivCircle : circleInt (derivCircle f) = 0 := by simp [circleInt]
end LaurentBasic
private lemma analyticOnNhd_comp_inv_of {s t : Set ℂ} {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ t) (hst
    : ∀ z ∈ s, z ≠ 0 ∧ z⁻¹ ∈ t) : AnalyticOnNhd ℂ (fun z ↦ φ z⁻¹) s := by
  let U : Set ℂ := {z : ℂ | z ≠ 0 ∧ AnalyticAt ℂ φ z⁻¹}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun z ⟨hz0, hza⟩ ↦ Filter.inter_mem
    (isOpen_ne.mem_nhds hz0) ((continuousAt_inv₀ hz0).preimage_mem_nhds
      ((isOpen_analyticAt ℂ φ).mem_nhds hza))
  exact ((DifferentiableOn.analyticOnNhd (fun z hz ↦ (hz.2.differentiableAt.comp z
    (differentiableAt_id.inv hz.1)).differentiableWithinAt) hU)).mono fun z hz ↦
    ⟨(hst z hz).1, hφ z⁻¹ (hst z hz).2⟩
private def invCompCircleAux (f : HolomorphicCircle) : HolomorphicCircle :=
  let h := holomorphicGerms.exists_ofFun_eq f
  ofFunCircle (fun z ↦ h.choose z⁻¹) (analyticOnNhd_comp_inv_of h.choose_spec.choose
    fun _ hz ↦ ⟨ne_zero_of_mem_unitCircle hz, inv_mem_unitCircle_iff.mpr hz⟩)
private lemma evalCircle_invCompCircleAux (f : HolomorphicCircle) {z} (hz : z ∈ unitCircle) :
    evalCircle (invCompCircleAux f) z = evalCircle f z⁻¹ := by
  dsimp [invCompCircleAux]; rw [evalCircle_ofFunCircle _ _ hz]
  conv_rhs =>
    rw [← (holomorphicGerms.exists_ofFun_eq f).choose_spec.choose_spec, ← ofFunCircle_def]
  exact (evalCircle_ofFunCircle _ _ (inv_mem_unitCircle_iff.mpr hz)).symm
private lemma invCompCircleAux_invol (f : HolomorphicCircle) :
    invCompCircleAux (invCompCircleAux f) = f := evalCircle_ext fun _ hz ↦ by
  rw [evalCircle_invCompCircleAux _ hz,
    evalCircle_invCompCircleAux f (inv_mem_unitCircle_iff.mpr hz), inv_inv]
/-- Involution `f(z) ↦ f(z⁻¹)` on `HolomorphicCircle` as a `ℂ`-algebra equivalence. -/
def invCompCircle : HolomorphicCircle ≃ₐ[ℂ] HolomorphicCircle where
  toFun := invCompCircleAux; invFun := invCompCircleAux
  left_inv := invCompCircleAux_invol; right_inv := invCompCircleAux_invol
  map_mul' _ _ := evalCircle_ext fun _ hz ↦ by simp [evalCircle_invCompCircleAux, hz]
  map_add' _ _ := evalCircle_ext fun _ hz ↦ by simp [evalCircle_invCompCircleAux, hz]
  commutes' _ := evalCircle_ext fun _ hz ↦ by
    simp [evalCircle_invCompCircleAux, hz, inv_mem_unitCircle_iff.mpr hz]
@[simp] theorem evalCircle_invCompCircle (f) {z} (hz : z ∈ unitCircle) : evalCircle
  (invCompCircle f) z = evalCircle f z⁻¹ := evalCircle_invCompCircleAux f hz
@[simp] theorem invCompCircle_invCompCircle (f) : invCompCircle (invCompCircle f) = f :=
  invCompCircle.left_inv f
@[simp] theorem laurentCoeff_invCompCircle (p) (f) : laurentCoeff p (invCompCircle f) =
    laurentCoeff (-p) f := by
  obtain ⟨_, R, φ, hφ, _, hr1, hR1, rfl, hser⟩ := exists_annulus_hasLaurentSeries f
  have hsum_s : ∀ z ∈ sphere (0 : ℂ) 1,
      HasSum (fun k : ℤ ↦ (z - 0) ^ k • laurentCoeff (-k) (ofFunCircle φ hφ))
        (evalCircle (invCompCircle (ofFunCircle φ hφ)) z) := fun z hz ↦ by
    rw [evalCircle_invCompCircle _ hz, evalCircle_ofFunCircle _ _ (inv_mem_unitCircle_iff.mpr hz)]
    exact ((Equiv.neg ℤ).hasSum_iff.mpr (hser.hasSum (sphere_subset_eball_sdiff_closedBall hr1
      (eball_one_lt hR1) (inv_mem_unitCircle_iff.mpr hz)))).congr_fun fun _ ↦ by simp [zpow_neg]
  exact circleLaurentCoeff_eq_of_hasSum_sphere zero_lt_one hsum_s
    (((Equiv.neg ℤ).summable_iff.mpr (hser.summable_norm_mul_zpow hr1
      (eball_one_lt hR1))).congr fun _ ↦ by simp) p
private lemma analyticOnNhd_laurentPosPart_closedUnitDisc (f : HolomorphicCircle) : AnalyticOnNhd
    ℂ (laurentPosPart (fun n ↦ laurentCoeff n f) 0) closedUnitDisc := by
  obtain ⟨_, R, φ, hφ, _, _, hR1, rfl, hser⟩ := exists_annulus_hasLaurentSeries f
  exact hser.analyticOnNhd_laurentPosPart.mono (closedBall_subset_eball (eball_one_lt hR1))
private def projGeZeroFun (f : HolomorphicCircle) : HolomorphicCircle := ofFunCircle
  (laurentPosPart (fun n ↦ laurentCoeff n f) 0) ((analyticOnNhd_laurentPosPart_closedUnitDisc
  f).mono unitCircle_subset_closedUnitDisc)
private lemma laurentCoeff_projGeZeroFun (k : ℤ) (f : HolomorphicCircle) :
    laurentCoeff k (projGeZeroFun f) = if 0 ≤ k then laurentCoeff k f else 0 := by
  obtain ⟨_, R, φ, hφ, _, _, hR1, rfl, hser⟩ := exists_annulus_hasLaurentSeries f
  rw [projGeZeroFun, laurentCoeff_ofFunCircle,
    hser.hasFPowerSeriesOnBall_laurentPosPart.hasLaurentSeriesOnAnnulus.circleLaurentCoeff_eq
      zero_lt_one (eball_one_lt hR1) k]
  if hk : 0 ≤ k then simp [hk, coeff_laurentPosPowerSeries, Int.toNat_of_nonneg hk] else simp [hk]
/-- Upper Laurent / Cauchy projection `(f)_{≥ p} = ∑_{k ≥ p} f_k z^k` on `HolomorphicCircle`. -/
def projGe (p : ℤ) : HolomorphicCircle →ₗ[ℂ] HolomorphicCircle where
  toFun f := coordZPow p * projGeZeroFun (coordZPow (-p) * f)
  map_add' f g := laurentCoeff_ext fun k ↦ by
    simp only [map_add, laurentCoeff_coordZPow_mul, laurentCoeff_projGeZeroFun, mul_add]
    split_ifs <;> simp
  map_smul' c f := laurentCoeff_ext fun k ↦ by
    simp only [map_smul, RingHom.id_apply, laurentCoeff_coordZPow_mul, laurentCoeff_projGeZeroFun,
      mul_smul_comm, smul_eq_mul]; split_ifs <;> simp
/-- Lower Laurent / Cauchy projection `(f)_{≤ p} = ∑_{k ≤ p} f_k z^k` on `HolomorphicCircle`. -/
def projLe (p : ℤ) : HolomorphicCircle →ₗ[ℂ] HolomorphicCircle where
  toFun f := f - projGe (p + 1) f
  map_add' _ _ := by simp [sub_add_sub_comm]
  map_smul' _ _ := by simp [smul_sub]
theorem projLe_def (p) (f) : projLe p f = f - projGe (p + 1) f := (rfl)
section ProjProps
variable (p q : ℤ) (f : HolomorphicCircle)
@[simp] theorem projGe_add_projLe_sub_one : projGe p f + projLe (p - 1) f = f := by
  rw [projLe_def, show p - 1 + 1 = p by omega]; abel
@[simp] theorem laurentCoeff_projGe :
    laurentCoeff p (projGe q f) = if q ≤ p then laurentCoeff p f else 0 := by
  change laurentCoeff p (coordZPow q * projGeZeroFun (coordZPow (-q) * f)) = _
  rw [laurentCoeff_coordZPow_mul, laurentCoeff_projGeZeroFun, laurentCoeff_coordZPow_mul,
    show p - q - -q = p by omega]; split_ifs <;> first | omega | rfl
@[simp] theorem laurentCoeff_projLe :
    laurentCoeff p (projLe q f) = if p ≤ q then laurentCoeff p f else 0 := by
  rw [projLe_def, map_sub, laurentCoeff_projGe]; split_ifs <;> first | omega | ring
@[simp] theorem projGe_projGe : projGe p (projGe q f) = projGe (max p q) f :=
  laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projGe, max_le_iff]
    by_cases hp : p ≤ k <;> by_cases hq : q ≤ k <;> simp [hp, hq]
@[simp] theorem projLe_projLe : projLe p (projLe q f) = projLe (min p q) f :=
  laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_projLe, le_min_iff]
    by_cases hp : k ≤ p <;> by_cases hq : k ≤ q <;> simp [hp, hq]
theorem projGe_idem : projGe p (projGe p f) = projGe p f := by simp
theorem projLe_idem : projLe p (projLe p f) = projLe p f := by simp
theorem projGe_sub_projGe_add_one :
    projGe p f - projGe (p + 1) f = laurentCoeff p f • coordZPow p := laurentCoeff_ext fun k ↦ by
  simp only [map_sub, map_smul, laurentCoeff_projGe, laurentCoeff_coordZPow, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  if hkp : k = p then subst hkp; simp else split_ifs <;> first | omega | ring
@[simp] theorem invCompCircle_projLe :
    invCompCircle (projLe p f) = projGe (-p) (invCompCircle f) := laurentCoeff_ext fun k ↦ by
  simp only [laurentCoeff_invCompCircle, laurentCoeff_projLe, laurentCoeff_projGe]
  split_ifs <;> first | omega | rfl
/-- Commutation of `z ∂_z` with upper Laurent projections. -/
theorem coordZ_mul_derivCircle_projGe :
    coordZ * derivCircle (projGe p f) = projGe p (coordZ * derivCircle f) :=
  laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_coordZ_mul_derivCircle, laurentCoeff_projGe]; split_ifs <;> ring
/-- Commutation of `z ∂_z` with lower Laurent projections. -/
theorem coordZ_mul_derivCircle_projLe :
    coordZ * derivCircle (projLe p f) = projLe p (coordZ * derivCircle f) :=
  laurentCoeff_ext fun k ↦ by
    simp only [laurentCoeff_coordZ_mul_derivCircle, laurentCoeff_projLe]; split_ifs <;> ring
end ProjProps
private lemma laurentCoeff_neg_eq_zero_of_analyticOnNhd_closedUnitDisc {φ : ℂ → ℂ} (hφ :
    AnalyticOnNhd ℂ φ closedUnitDisc) {k : ℤ} (hk : k < 0) : laurentCoeff k (ofFunCircle φ
    (hφ.mono unitCircle_subset_closedUnitDisc)) = 0 := by
  obtain ⟨R, hR1, hsub⟩ := exists_ball_subset_open_closedUnitDisc (isOpen_analyticAt ℂ φ) hφ
  have hdiff : DifferentiableOn ℂ φ (eball (0 : ℂ) (ENNReal.ofReal R) \ closedBall 0 0) :=
    fun z hz ↦ by
      have hed := hz.1; rw [mem_eball, edist_dist] at hed
      exact (hsub (mem_ball.mpr ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hR1)).mp
        hed))).differentiableAt.differentiableWithinAt
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -((m : ℤ) + 1) := ⟨(-1 - k).toNat, by omega⟩
  rw [laurentCoeff_ofFunCircle]; exact (hdiff.hasLaurentSeriesOnAnnulus le_rfl zero_lt_one
    (eball_one_lt hR1)).coeff_neg_add_one_eq_zero_of_analyticAt (hφ 0 (by simp [closedUnitDisc]))
    Filter.EventuallyEq.rfl m
/-- Vanishing of lower Laurent coefficients of products of upper projections. -/
theorem laurentCoeff_projGe_mul_projGe_eq_zero {p q k : ℤ} (hk : k < p + q) (f g) : laurentCoeff
    k (projGe p f * projGe q g) = 0 := by
  have hmul : projGe p f * projGe q g = coordZPow (p + q) *
      (projGeZeroFun (coordZPow (-p) * f) * projGeZeroFun (coordZPow (-q) * g)) := by
    change (coordZPow p * _) * (coordZPow q * _) = _; rw [coordZPow_add]; ring
  have ha := analyticOnNhd_laurentPosPart_closedUnitDisc (coordZPow (-p) * f)
  have hb := analyticOnNhd_laurentPosPart_closedUnitDisc (coordZPow (-q) * g)
  rw [hmul, laurentCoeff_coordZPow_mul, show projGeZeroFun (coordZPow (-p) * f) *
      projGeZeroFun (coordZPow (-q) * g) =
      ofFunCircle _ ((ha.mul hb).mono unitCircle_subset_closedUnitDisc) from
    evalCircle_ext fun _ hz ↦ by simp [projGeZeroFun, hz]]
  exact laurentCoeff_neg_eq_zero_of_analyticOnNhd_closedUnitDisc (ha.mul hb) (by omega)
/-- Vanishing of upper Laurent coefficients of products of lower projections. -/
theorem laurentCoeff_projLe_mul_projLe_eq_zero {p q k : ℤ} (hk : p + q < k) (f g) : laurentCoeff
    k (projLe p f * projLe q g) = 0 := by
  have h := laurentCoeff_projGe_mul_projGe_eq_zero (p := -p) (q := -q) (k := -k) (by omega)
    (invCompCircle f) (invCompCircle g)
  rwa [← invCompCircle_projLe, ← invCompCircle_projLe, ← map_mul, laurentCoeff_invCompCircle,
    neg_neg] at h
private lemma circleIntegrable_zpow_mul_evalCircle (m : ℤ) (f : HolomorphicCircle) :
    CircleIntegrable (fun w ↦ w ^ m * evalCircle f w) 0 1 := by
  have hi := circleIntegrable_evalCircle (coordZPow m * f); rw [CircleIntegrable] at hi ⊢
  exact hi.congr fun θ _ ↦ by
    rw [evalCircle_mul, evalCircle_coordZPow m (circleMap_mem_unitCircle θ)]
/-- Cauchy integral formula for the canonical series of `projGe p f` on `ball 0 1`. -/
theorem projGe_series_eq_cauchyIntegral (p : ℤ) (f : HolomorphicCircle) {z : ℂ} (hz : z ∈ ball (0
    : ℂ) 1) : z ^ p * (∑' k : ℕ, laurentCoeff (p + k) f * z ^ k) = z ^ p * ((2 * Real.pi *
    Complex.I : ℂ)⁻¹ * ∮ w in C(0, 1), (w - z)⁻¹ * (w ^ (-p) * evalCircle f w)) := by
  congr 1; refine ((hasSum_circleLaurentCoeff_natCast (circleIntegrable_zpow_mul_evalCircle (-p)
    f) hz).congr_fun fun k ↦ ?_).tsum_eq
  have h1 := laurentCoeff_coordZPow_mul k (-p) f; rw [sub_neg_eq_add, add_comm] at h1
  rw [(circleLaurentCoeff_congr zero_le_one
    (fun w hw ↦ by rw [evalCircle_mul, evalCircle_coordZPow (-p) hw]) k).symm.trans h1]
  simp [mul_comm]
/-- Cauchy integral formula for the canonical series of `projLe p f` on `1 < ‖z‖`. -/
theorem projLe_series_eq_cauchyIntegral (p : ℤ) (f : HolomorphicCircle) {z : ℂ} (hz : 1 < ‖z‖) :
    (∑' k : ℕ, laurentCoeff (p - k) f * z ^ (p - (k : ℤ))) = -(z ^ (p + 1) * ((2 * Real.pi *
    Complex.I : ℂ)⁻¹ * ∮ w in C(0, 1), (w - z)⁻¹ * (w ^ (-(p + 1)) * evalCircle f w))) := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hsum := (hasSum_circleLaurentCoeff_neg_add_one zero_lt_one
    (circleIntegrable_zpow_mul_evalCircle (-(p + 1)) f) (by simpa using hz)).mul_left
    (z ^ (p + 1))
  rw [mul_neg] at hsum; refine (hsum.congr_fun fun k ↦ ?_).tsum_eq
  have h1 := laurentCoeff_coordZPow_mul (-((k : ℤ) + 1)) (-(p + 1)) f
  rw [show -((k : ℤ) + 1) - -(p + 1) = p - k by omega] at h1
  rw [(circleLaurentCoeff_congr zero_le_one
    (fun w hw ↦ by rw [evalCircle_mul, evalCircle_coordZPow (-(p + 1)) hw]) _).symm.trans h1,
    sub_zero, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hz0,
    show p + 1 + -((k : ℤ) + 1) = p - k by omega, mul_comm]

/-! ### Submodules `ℋ(D₀)`, `z⁻¹ ℋ(D₀)`, `ℋ(D_∞)`, `z ℋ(D_∞)`, evaluations, and Banach stages -/

private lemma eq_projGe_of_forall_lt {p : ℤ} {f} (hf : ∀ k < p, laurentCoeff k f = 0) :
    projGe p f = f :=
  laurentCoeff_ext fun k ↦ by if hk : p ≤ k then simp [hk] else simp [hk, hf k (by omega)]
private lemma eq_projLe_of_forall_gt {p : ℤ} {f} (hf : ∀ k > p, laurentCoeff k f = 0) :
    projLe p f = f :=
  laurentCoeff_ext fun k ↦ by if hk : k ≤ p then simp [hk] else simp [hk, hf k (by omega)]
/-- The `ℂ`-subalgebra `ℋ(D₀) ↪ ℋ(S¹)` of germs whose negative Laurent coefficients vanish. -/
def holomorphicD0Subalgebra : Subalgebra ℂ HolomorphicCircle where
  carrier := {f | ∀ k : ℤ, k < 0 → laurentCoeff k f = 0}
  algebraMap_mem' _ _ hk := (by simp [hk.ne]); add_mem' hf hg k hk := (by simp [hf k hk, hg k hk])
  mul_mem' {f g} hf hg _ hk := by
    rw [← eq_projGe_of_forall_lt hf, ← eq_projGe_of_forall_lt hg]
    exact laurentCoeff_projGe_mul_projGe_eq_zero (by omega) f g
/-- The `ℂ`-submodule `ℋ(D₀) ⊆ ℋ(S¹)`. -/
abbrev holomorphicD0Submodule : Submodule ℂ HolomorphicCircle :=
  holomorphicD0Subalgebra.toSubmodule
@[simp] theorem mem_holomorphicD0Subalgebra_iff {f} :
    f ∈ holomorphicD0Subalgebra ↔ ∀ k < 0, laurentCoeff k f = 0 := Iff.rfl
theorem mem_holomorphicD0Submodule_iff {f} :
    f ∈ holomorphicD0Submodule ↔ ∀ k < 0, laurentCoeff k f = 0 := Iff.rfl
theorem mem_holomorphicD0Submodule_iff_projGe_eq {f} : f ∈ holomorphicD0Submodule ↔
    projGe 0 f = f := ⟨eq_projGe_of_forall_lt, fun h k hk ↦ by
  rw [← h, laurentCoeff_projGe]; split_ifs <;> first | omega | rfl⟩
private lemma restrict_ofFun_posPart (g : holomorphicD0Subalgebra) : holomorphicGerms.restrict
    unitCircle_subset_closedUnitDisc (holomorphicGerms.ofFun (laurentPosPart (fun n ↦
    laurentCoeff n g.1) 0) (analyticOnNhd_laurentPosPart_closedUnitDisc g.1)) = g.1 := by
  rw [holomorphicGerms.restrict_ofFun]; exact (show projGe 0 g.1 = projGeZeroFun g.1 by
    change coordZPow 0 * projGeZeroFun (coordZPow (-0) * g.1) = _; simp).symm.trans
    (mem_holomorphicD0Submodule_iff_projGe_eq.mp g.2)
/-- Equivalence of `ℂ`-algebras between `holomorphicGerms closedUnitDisc` and `ℋ(D₀)`. -/
def holomorphicD0AlgEquiv : holomorphicGerms closedUnitDisc ≃ₐ[ℂ] holomorphicD0Subalgebra := by
  refine AlgEquiv.ofBijective ((holomorphicGerms.restrict
    unitCircle_subset_closedUnitDisc).codRestrict holomorphicD0Subalgebra fun g ↦ ?_)
    ⟨?_, fun g ↦ ⟨_, Subtype.ext (restrict_ofFun_posPart g)⟩⟩
  · obtain ⟨φ, hφ, rfl⟩ := holomorphicGerms.exists_ofFun_eq g; intro k hk
    rw [holomorphicGerms.restrict_ofFun]
    exact laurentCoeff_neg_eq_zero_of_analyticOnNhd_closedUnitDisc hφ hk
  · intro g₁ g₂ h12; obtain ⟨φ₁, hφ₁, rfl⟩ := holomorphicGerms.exists_ofFun_eq g₁
    obtain ⟨φ₂, hφ₂, rfl⟩ := holomorphicGerms.exists_ofFun_eq g₂
    have heq := congrArg Subtype.val h12; dsimp at heq
    rw [holomorphicGerms.restrict_ofFun, holomorphicGerms.restrict_ofFun,
      holomorphicGerms.ofFun_eq_iff] at heq
    obtain ⟨R, hR1, hsub⟩ := exists_ball_subset_open_closedUnitDisc
      ((isOpen_analyticAt ℂ φ₁).inter (isOpen_analyticAt ℂ φ₂)) (subset_inter hφ₁ hφ₂)
    exact (holomorphicGerms.ofFun_eq_iff _ _).mpr (Filter.eventuallyEq_of_mem
      (isOpen_ball.mem_nhdsSet.mpr (closedBall_subset_ball hR1))
      (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz ↦ (hsub hz).1)
        (fun z hz ↦ (hsub hz).2) (convex_ball (0 : ℂ) R).isPreconnected
        (by simp [mem_ball]; linarith) (eventually_nhdsSet_iff_forall.mp heq 1
          (by simp [unitCircle]))))
@[simp] theorem holomorphicD0AlgEquiv_apply_coe (g : holomorphicGerms closedUnitDisc) :
  (holomorphicD0AlgEquiv g : HolomorphicCircle) = holomorphicGerms.restrict
  unitCircle_subset_closedUnitDisc g := (rfl)
/-- The `ℂ`-submodule `z⁻¹ ℋ(D₀) ⊆ ℋ(S¹)` of germs with at most a simple pole at `0`. -/
def poleD0Submodule : Submodule ℂ HolomorphicCircle where
  carrier := {f | ∀ k < -1, laurentCoeff k f = 0}
  zero_mem' _ _ := (by simp); add_mem' hf hg k hk := (by simp [hf k hk, hg k hk])
  smul_mem' _ {_} hf k hk := by simp [hf k hk]
@[simp] theorem mem_poleD0Submodule_iff {f} :
    f ∈ poleD0Submodule ↔ ∀ k < -1, laurentCoeff k f = 0 := Iff.rfl
theorem mem_poleD0Submodule_iff_coordZ_mul {f} : f ∈ poleD0Submodule ↔ coordZ * f ∈
    holomorphicD0Submodule := by
  simp only [mem_poleD0Submodule_iff, mem_holomorphicD0Submodule_iff, laurentCoeff_coordZ_mul]
  exact ⟨fun h k hk ↦ h (k - 1) (by omega), fun h k hk ↦ by simpa using h (k + 1) (by omega)⟩
/-- The `ℂ`-subalgebra `ℋ(D_∞) ↪ ℋ(S¹)` of germs holomorphic on `D_∞` (including `∞`). -/
def holomorphicDInftySubalgebra : Subalgebra ℂ HolomorphicCircle where
  carrier := {f | ∀ k > 0, laurentCoeff k f = 0}
  algebraMap_mem' _ _ hk := by simp [hk.ne']
  add_mem' hf hg k hk := by simp [hf k hk, hg k hk]
  mul_mem' {f g} hf hg _ hk := by
    rw [← eq_projLe_of_forall_gt hf, ← eq_projLe_of_forall_gt hg]
    exact laurentCoeff_projLe_mul_projLe_eq_zero (by omega) f g
/-- The `ℂ`-submodule `ℋ(D_∞) ⊆ ℋ(S¹)`. -/
abbrev holomorphicDInftySubmodule : Submodule ℂ HolomorphicCircle :=
  holomorphicDInftySubalgebra.toSubmodule
theorem mem_holomorphicDInftySubmodule_iff {f} :
    f ∈ holomorphicDInftySubmodule ↔ ∀ k > 0, laurentCoeff k f = 0 := Iff.rfl
/-- Equivalence of `ℂ`-algebras `ℋ(D_∞) ≃ₐ[ℂ] holomorphicGerms closedUnitDisc`. -/
def holomorphicDInftyAlgEquiv :
    holomorphicDInftySubalgebra ≃ₐ[ℂ] holomorphicGerms closedUnitDisc :=
  (AlgEquiv.ofBijective ((invCompCircle.toAlgHom.comp
    (Subalgebra.val holomorphicDInftySubalgebra)).codRestrict holomorphicD0Subalgebra
    fun f k hk ↦ by
      rw [AlgHom.comp_apply, Subalgebra.coe_val, AlgEquiv.coe_toAlgHom,
        laurentCoeff_invCompCircle]; exact f.2 (-k) (by omega))
    ⟨fun _ _ h ↦ Subtype.ext (invCompCircle.injective (congrArg Subtype.val h)),
     fun ⟨g, hg⟩ ↦ ⟨⟨invCompCircle g, fun k hk ↦ by
        rw [laurentCoeff_invCompCircle]; exact hg (-k) (by omega)⟩,
      Subtype.ext (invCompCircle_invCompCircle g)⟩⟩).trans holomorphicD0AlgEquiv.symm
/-- The `ℂ`-submodule `z ℋ(D_∞) ⊆ ℋ(S¹)` of germs with at most a simple pole at `∞`. -/
def simplePoleDInftySubmodule : Submodule ℂ HolomorphicCircle where
  carrier := {f | ∀ k > 1, laurentCoeff k f = 0}
  zero_mem' _ _ := (by simp); add_mem' hf hg k hk := (by simp [hf k hk, hg k hk])
  smul_mem' _ {_} hf k hk := by simp [hf k hk]
@[simp] theorem mem_simplePoleDInftySubmodule_iff {f} :
    f ∈ simplePoleDInftySubmodule ↔ ∀ k > 1, laurentCoeff k f = 0 := Iff.rfl
theorem holomorphicDInftySubmodule_le_simplePoleDInftySubmodule : holomorphicDInftySubmodule ≤
  simplePoleDInftySubmodule := fun _ hf k hk ↦ hf k (zero_lt_one.trans hk)
theorem invCompCircle_mem_poleD0_of_simplePoleDInfty (f : simplePoleDInftySubmodule) :
    invCompCircle f.1 ∈ poleD0Submodule := fun k hk ↦ by
  rw [laurentCoeff_invCompCircle]; exact f.2 (-k) (by omega)
/-- Unit element `1` in `poleD0Submodule`. -/
scoped instance instOnePoleD0Submodule : One poleD0Submodule :=
  ⟨⟨1, by rw [mem_poleD0Submodule_iff]; intro k hk; simp [show k ≠ 0 by omega]⟩⟩
/-- Unit element `1` in `holomorphicDInftySubmodule`. -/
scoped instance instOneHolomorphicDInftySubmodule : One holomorphicDInftySubmodule :=
  ⟨⟨1, by rw [mem_holomorphicDInftySubmodule_iff]; intro _ hk; simp [hk.ne']⟩⟩
@[simp] theorem coe_one_poleD0Submodule : ((1 : poleD0Submodule) : HolomorphicCircle) = 1 := (rfl)
@[simp] theorem coe_one_holomorphicDInftySubmodule :
  ((1 : holomorphicDInftySubmodule) : HolomorphicCircle) = 1 := (rfl)
private lemma deriv_eq_evalCircle_derivCircle {φ : ℂ → ℂ} {g : HolomorphicCircle} (hφ :
    AnalyticOnNhd ℂ φ unitCircle) (heq : ∀ w ∈ unitCircle, φ w = evalCircle g w) {z} (hz : z ∈
    unitCircle) : deriv φ z = evalCircle (derivCircle g) z := by
  rw [show g = ofFunCircle φ hφ from evalCircle_ext fun w hw ↦ by simp [hw, heq w hw],
    evalCircle_derivCircle_ofFunCircle _ _ hz]
/-- Canonical analytic continuation of `f ∈ z⁻¹ ℋ(D₀)` to `closedUnitDisc \ {0}`. -/
def evalPoleD0Fun (f : poleD0Submodule) (z : ℂ) : ℂ := z⁻¹ * laurentPosPart (fun n ↦ laurentCoeff
  n (coordZ * f.1)) 0 z
theorem evalPoleD0Fun_def (f : poleD0Submodule) (z : ℂ) : evalPoleD0Fun f z = z⁻¹ *
  laurentPosPart (fun n ↦ laurentCoeff n (coordZ * f.1)) 0 z := (rfl)
theorem analyticOnNhd_evalPoleD0Fun (f : poleD0Submodule) : AnalyticOnNhd ℂ (evalPoleD0Fun f)
  (closedUnitDisc \ {0}) := fun z ⟨hzD, hz0⟩ ↦ (((DifferentiableOn.inv differentiableOn_id fun _
  hw ↦ hw).analyticOnNhd isOpen_ne) z hz0).mul (analyticOnNhd_laurentPosPart_closedUnitDisc
  (coordZ * f.1) z hzD)
@[simp] theorem evalPoleD0Fun_eq_evalCircle (f : poleD0Submodule) {z} (hz : z ∈ unitCircle) :
    evalPoleD0Fun f z = evalCircle f.1 z := by
  have hev := congrArg (fun g ↦ evalCircle g z) (restrict_ofFun_posPart
    ⟨coordZ * f.1, mem_poleD0Submodule_iff_coordZ_mul.mp f.2⟩)
  rw [holomorphicGerms.restrict_ofFun, ← ofFunCircle_def, evalCircle_ofFunCircle _ _ hz,
    evalCircle_mul, evalCircle_coordZ hz] at hev
  rw [evalPoleD0Fun_def, hev, inv_mul_cancel_left₀ (ne_zero_of_mem_unitCircle hz)]
theorem deriv_evalPoleD0Fun_eq_evalCircle (f : poleD0Submodule) {z} (hz : z ∈ unitCircle) : deriv
  (evalPoleD0Fun f) z = evalCircle (derivCircle f.1) z := deriv_eq_evalCircle_derivCircle
  ((analyticOnNhd_evalPoleD0Fun f).mono fun _ hw ↦ ⟨unitCircle_subset_closedUnitDisc hw,
  ne_zero_of_mem_unitCircle hw⟩) (fun _ hw ↦ evalPoleD0Fun_eq_evalCircle f hw) hz
private def mulCoordZToD0 : poleD0Submodule →ₗ[ℂ] holomorphicD0Subalgebra where
  toFun f := ⟨coordZ * f.1, mem_poleD0Submodule_iff_coordZ_mul.mp f.2⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _); map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)
/-- Linear evaluation of `z⁻¹ ℋ(D₀)` at `z ∈ closedUnitDisc \ {0}`. -/
def evalPoleD0 (z : ℂ) (hz : z ≠ 0 ∧ ‖z‖ ≤ 1) : poleD0Submodule →ₗ[ℂ] ℂ := LinearMap.lsmul ℂ ℂ
  z⁻¹ ∘ₗ (holomorphicGerms.eval z (mem_closedUnitDisc_iff.mpr hz.2)).toLinearMap ∘ₗ
  holomorphicD0AlgEquiv.symm.toLinearMap ∘ₗ mulCoordZToD0
@[simp] theorem evalPoleD0_apply (z : ℂ) (hz : z ≠ 0 ∧ ‖z‖ ≤ 1) (f : poleD0Submodule) :
    evalPoleD0 z hz f = evalPoleD0Fun f z := by
  have heq : holomorphicD0AlgEquiv.symm (mulCoordZToD0 f) =
      holomorphicGerms.ofFun (laurentPosPart (fun n ↦ laurentCoeff n (coordZ * f.1)) 0)
        (analyticOnNhd_laurentPosPart_closedUnitDisc (coordZ * f.1)) :=
    holomorphicD0AlgEquiv.injective (by
      rw [AlgEquiv.apply_symm_apply]; exact Subtype.ext (restrict_ofFun_posPart _).symm)
  simp [evalPoleD0, heq, evalPoleD0Fun_def]
private def invCompSimplePoleLinear : simplePoleDInftySubmodule →ₗ[ℂ] poleD0Submodule where
  toFun f := ⟨invCompCircle f.1, invCompCircle_mem_poleD0_of_simplePoleDInfty f⟩
  map_add' f g := Subtype.ext (map_add invCompCircle f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul invCompCircle c f.1)
/-- Canonical analytic continuation of `f ∈ z ℋ(D_∞)` to `{z ∈ ℂ | 1 ≤ ‖z‖}`. -/
def evalSimplePoleDInftyFun (f : simplePoleDInftySubmodule) (z : ℂ) : ℂ := evalPoleD0Fun
  (invCompSimplePoleLinear f) z⁻¹
theorem evalSimplePoleDInftyFun_def (f : simplePoleDInftySubmodule) (z : ℂ) :
  evalSimplePoleDInftyFun f z = evalPoleD0Fun ⟨invCompCircle f.1,
  invCompCircle_mem_poleD0_of_simplePoleDInfty f⟩ z⁻¹ := (rfl)
theorem analyticOnNhd_evalSimplePoleDInftyFun (f : simplePoleDInftySubmodule) :
    AnalyticOnNhd ℂ (evalSimplePoleDInftyFun f) {z : ℂ | 1 ≤ ‖z‖} :=
  analyticOnNhd_comp_inv_of (analyticOnNhd_evalPoleD0Fun _) fun z hz ↦ by
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
    exact ⟨hz0, mem_closedUnitDisc_iff.mpr (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz),
      inv_ne_zero hz0⟩
@[simp] theorem evalSimplePoleDInftyFun_eq_evalCircle (f : simplePoleDInftySubmodule) {z} (hz : z
    ∈ unitCircle) : evalSimplePoleDInftyFun f z = evalCircle f.1 z := by
  rw [evalSimplePoleDInftyFun_def, evalPoleD0Fun_eq_evalCircle _ (inv_mem_unitCircle_iff.mpr hz),
    evalCircle_invCompCircle _ (inv_mem_unitCircle_iff.mpr hz), inv_inv]
theorem deriv_evalSimplePoleDInftyFun_eq_evalCircle (f : simplePoleDInftySubmodule) {z}
    (hz : z ∈ unitCircle) :
    deriv (evalSimplePoleDInftyFun f) z = evalCircle (derivCircle f.1) z :=
  deriv_eq_evalCircle_derivCircle ((analyticOnNhd_evalSimplePoleDInftyFun f).mono fun _ hw ↦ by
    simp [mem_unitCircle_iff.mp hw]) (fun _ hw ↦ evalSimplePoleDInftyFun_eq_evalCircle f hw) hz
/-- Linear evaluation of `z ℋ(D_∞)` at `z : ℂ` with `1 ≤ ‖z‖`. -/
def evalSimplePoleDInfty (z : ℂ) (hz : 1 ≤ ‖z‖) : simplePoleDInftySubmodule →ₗ[ℂ] ℂ :=
  (evalPoleD0 z⁻¹ ⟨inv_ne_zero (by rintro rfl; norm_num at hz),
    by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz⟩).comp invCompSimplePoleLinear
@[simp] theorem evalSimplePoleDInfty_apply (z : ℂ) (hz : 1 ≤ ‖z‖) (f : simplePoleDInftySubmodule)
    : evalSimplePoleDInfty z hz f = evalSimplePoleDInftyFun f z := by
  simp [evalSimplePoleDInfty, evalSimplePoleDInftyFun_def, invCompSimplePoleLinear]
/-- Linear evaluation of `ℋ(D_∞)` at `z : ℂ` with `1 ≤ ‖z‖`. -/
def evalHolomorphicDInfty (z : ℂ) (hz : 1 ≤ ‖z‖) : holomorphicDInftySubmodule →ₗ[ℂ] ℂ :=
  (evalSimplePoleDInfty z hz).comp (Submodule.inclusion
  holomorphicDInftySubmodule_le_simplePoleDInftySubmodule)
@[simp] theorem evalHolomorphicDInfty_apply (z : ℂ) (hz : 1 ≤ ‖z‖) (f :
    holomorphicDInftySubmodule) : evalHolomorphicDInfty z hz f = evalSimplePoleDInftyFun ⟨f.1,
    holomorphicDInftySubmodule_le_simplePoleDInftySubmodule f.2⟩ z := by
  simp [evalHolomorphicDInfty]; rfl
private lemma ofFun_eq_of_eqOn_open {K : Set ℂ} (U : {U : Opens ℂ // K ⊆ U}) {φ ψ : ℂ → ℂ} {hφ :
    AnalyticOnNhd ℂ φ K} {hψ : AnalyticOnNhd ℂ ψ K} (heq : ∀ w ∈ U.1, φ w = ψ w) :
    holomorphicGerms.ofFun φ hφ = holomorphicGerms.ofFun ψ hψ := by
  rw [holomorphicGerms.ofFun_eq_iff, Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
  intro z hz; filter_upwards [U.1.isOpen.mem_nhds (U.2 hz)] with w hw using heq w hw
/-- Canonical `ℂ`-linear stage map from `H^∞(U)` to `holomorphicGerms K`. -/
def boundedToHolomorphicGerms (K : Set ℂ) (U : {U : Opens ℂ // K ⊆ U}) :
    boundedHolomorphicFunctions ℂ U.1 →ₗ[ℂ] holomorphicGerms K where
  toFun f := holomorphicGerms.ofFun (BoundedHolomorphicFunctions.extend f)
    (((BoundedHolomorphicFunctions.differentiableOn_extend f).analyticOnNhd U.1.isOpen).mono U.2)
  map_add' f g := by
    rw [← holomorphicGerms.ofFun_add]; exact ofFun_eq_of_eqOn_open U fun w hw ↦ by
      simp [BoundedHolomorphicFunctions.extend_apply _ ⟨w, hw⟩]
  map_smul' c f := by
    rw [RingHom.id_apply, Algebra.smul_def, ← holomorphicGerms.ofFun_const,
      ← holomorphicGerms.ofFun_mul]
    exact ofFun_eq_of_eqOn_open U fun w hw ↦ by
      simp [BoundedHolomorphicFunctions.extend_apply _ ⟨w, hw⟩]
/-- Every germ on `closedUnitDisc` arises from a Banach stage `H^∞(U)`. -/
theorem exists_boundedStage_holomorphicGerms (g : holomorphicGerms closedUnitDisc) : ∃ (U : {U :
    Opens ℂ // closedUnitDisc ⊆ U}) (f : boundedHolomorphicFunctions ℂ U.1),
    boundedToHolomorphicGerms closedUnitDisc U f = g := by
  obtain ⟨φ, hφ, rfl⟩ := holomorphicGerms.exists_ofFun_eq g
  obtain ⟨R, hR, hsub⟩ := exists_ball_subset_open_closedUnitDisc (isOpen_analyticAt ℂ φ) hφ
  let r : ℝ := (1 + R) / 2; let W : Opens ℂ := ⟨ball 0 r, isOpen_ball⟩
  have hKW : closedUnitDisc ⊆ W := closedBall_subset_ball (by dsimp [r]; linarith)
  have hcl : closedBall (0 : ℂ) r ⊆ {z : ℂ | AnalyticAt ℂ φ z} :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hsub
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (fun z hz ↦ (hcl hz).continuousAt.norm.continuousWithinAt :
      ContinuousOn (fun z ↦ ‖φ z‖) (closedBall 0 r))
  refine ⟨⟨W, hKW⟩, BoundedHolomorphicFunctions.of W φ
    (fun z hz ↦ (hcl (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt) C
    (fun z hz ↦ by simpa using hC z (ball_subset_closedBall hz)),
    ofFun_eq_of_eqOn_open ⟨W, hKW⟩ fun w hw ↦ ?_⟩
  rw [BoundedHolomorphicFunctions.extend_apply _ ⟨w, hw⟩]
  exact BoundedHolomorphicFunctions.of_apply φ _ C _ ⟨w, hw⟩

end Papers.arxiv_2203_13142
