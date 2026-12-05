module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, "Optimal Structures for
   Failure Resistance Under Impact", arXiv:2207.09678 (arXiv:2207.09678v1),
   https://arxiv.org/abs/2207.09678, DOI: https://doi.org/10.1016/j.jmps.2022.105172. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2207_09678.Constitutive
public import Papers.arxiv_2207_09678.Defs
public import Papers.arxiv_2207_09678.ForwardVariational
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.L2Space

/-! # Forward Finite Element Discretization, Return Mapping, and Damage ADMM

Finite element expansions, Störmer–Verlet dynamics, mass/force assembly, backward-Euler $J_2$
return mapping, and four-step phase-field damage ADMM in `arXiv:2207.09678v1` (`main.tex`,
Sec. 3.1.2, lines 228–319, Eqs. (19)–(33)), formalized under standard Lean axioms.

## Main declarations
- **FEM & dynamics**: `femDispExpand`, `femDamageExpand`, `explicitAccel`, `explicitHalfVel`,
  `explicitDispNext`, `dispMassMatrix`, `posDef_dispMassMatrix`, `dispForce`,
  `unitBall3D_dispMassAndTraction_counterexample`.
- **Return mapping**: `IsBackwardEulerPlasticStep`, `radialReturnResidual`,
  `existsUnique_isBackwardEulerPlasticStep`.
- **Damage ADMM**: `forwardAdmmLocalObj`, `strongConvexOn_forwardAdmmLocalObj`,
  `forwardAdmmStep1`, `damageMassMatrix`, `damageGlobalMatrix`, `posDef_damageGlobalMatrix`,
  `admmWeightedVec`, `isAdmmFixedPoint_iff_kkt`, `updateAdmmPenalty`.

## Source correspondence & errata
- `main.tex` (`arXiv:2207.09678v1`, Sec. 3.1.2, Eqs. (19)–(33)).
- Errata in Eq. (23) (line 253): $M_{ij}$ prints $N^u_i \cdot N^u_i$ (`dispMassMatrixLiteral`,
  singular for $n_u \ge 2$) instead of $N^u_i \cdot N^u_j$ (`dispMassMatrix`, SPD), and $F_j^n$
  subtracts traction (`dispForceLiteral`) instead of adding it (`dispForce`, Eq. (10a)). -/

public section
namespace Papers.arxiv_2207_09678
open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology
local notation:max "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation:max "Mat(" d ")" => Matrix (Fin d) (Fin d) ℝ
local notation:max "H1V(" Ω ")" => SobolevH1Vec Ω
local notation:max "W12(" Ω ")" => W1p volume Ω 2

private lemma integrable_fin_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    ∀ {n : ℕ} {f : Fin n → α → ℝ}, (∀ i, Integrable (f i) μ) → Integrable (fun x ↦ ∑ i, f i x) μ
  | 0, _, _ => by simp
  | _ + 1, _, hf => ((hf 0).add (integrable_fin_sum fun i ↦ hf i.succ)).congr
      (Eventually.of_forall fun _ ↦ by simp [Fin.sum_univ_succ])
private lemma integral_fin_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    ∀ {n : ℕ} {f : Fin n → α → ℝ}, (∀ i, Integrable (f i) μ) →
      ∫ x, (∑ i, f i x) ∂μ = ∑ i, ∫ x, f i x ∂μ
  | 0, _, _ => by simp
  | _ + 1, _, hf => by simp_rw [Fin.sum_univ_succ]; rw [integral_add (hf 0) (integrable_fin_sum
      fun i ↦ hf i.succ), integral_fin_sum fun i ↦ hf i.succ]
private lemma quad_integral_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    {f : Fin n → Fin n → α → ℝ} (hf : ∀ i j, Integrable (f i j) μ) (v : Fin n → ℝ) :
    (∑ i, ∑ j, v i * ((∫ x, f i j x ∂μ) * v j)) = ∫ x, (∑ i, ∑ j, v i * v j * f i j x) ∂μ := by
  have h1 (i) : ∑ j, v i * ((∫ x, f i j x ∂μ) * v j) = ∫ x, (∑ j, v i * v j * f i j x) ∂μ := by
    rw [integral_fin_sum fun j ↦ (hf i j).const_mul (v i * v j)]; exact Finset.sum_congr rfl
      fun j _ ↦ by rw [show v i * ((∫ x, f i j x ∂μ) * v j) = (v i * v j) * ∫ x, f i j x ∂μ by
        ring, ← integral_const_mul]
  simp_rw [h1]; exact (integral_fin_sum fun i ↦ integrable_fin_sum fun j ↦
    (hf i j).const_mul (v i * v j)).symm
/-! ### 1. Finite Element Expansions, Störmer–Verlet Update, and Mass/Force Assembly -/
/-- Finite element displacement expansion in a vector-valued $H^1(\Omega; \mathbb{R}^d)$ basis. -/
noncomputable def femDispExpand {d nu : ℕ} {Ω : Opens (Euc(d))} (Nu : Fin nu → H1V(Ω))
    (u : Fin nu → ℝ) : H1V(Ω) := ∑ i, u i • Nu i
theorem femDispExpand_def {d nu : ℕ} {Ω : Opens (Euc(d))} (Nu : Fin nu → H1V(Ω)) (u) :
    femDispExpand Nu u = ∑ i, u i • Nu i := by rfl
/-- Finite element scalar expansion in $W^{1,2}(\Omega)$ for damage and multiplier fields. -/
noncomputable def femDamageExpand {d na : ℕ} {Ω : Opens (Euc(d))} (Na : Fin na → W12(Ω))
    (a : Fin na → ℝ) : W12(Ω) := ∑ i, a i • Na i
theorem femDamageExpand_def {d na : ℕ} {Ω : Opens (Euc(d))} (Na : Fin na → W12(Ω)) (a) :
    femDamageExpand Na a = ∑ i, a i • Na i := by rfl
/-- Explicit nodal acceleration vector $M^{-1} F$ from the mass matrix and nodal force. -/
noncomputable def explicitAccel {nu : ℕ} (M : Mat(nu)) (F : Fin nu → ℝ) : Fin nu → ℝ := M⁻¹ *ᵥ F
theorem explicitAccel_def {nu : ℕ} (M : Mat(nu)) (F) :
    explicitAccel M F = M⁻¹ *ᵥ F := by rfl
/-- Staggered half-step velocity update from previous velocity and nodal acceleration. -/
def explicitHalfVel {nu : ℕ} (v a : Fin nu → ℝ) (dtN : ℝ) : Fin nu → ℝ := v + dtN • a
@[simp, grind =] theorem explicitHalfVel_apply {nu : ℕ} (v a : Fin nu → ℝ) (dt : ℝ) (i : Fin nu) :
    explicitHalfVel v a dt i = v i + dt * a i := by rfl
/-- Explicit central-difference nodal displacement update. -/
def explicitDispNext {nu : ℕ} (u v : Fin nu → ℝ) (dtHalf : ℝ) : Fin nu → ℝ := u + dtHalf • v
@[simp, grind =] theorem explicitDispNext_apply {nu : ℕ} (u v : Fin nu → ℝ) (dt : ℝ)
    (i : Fin nu) : explicitDispNext u v dt i = u i + dt * v i := by rfl
/-- For invertible $M$, `explicitAccel M F` solves the linear mass system $M \ddot{u} = F$. -/
theorem mulVec_explicitAccel {nu : ℕ} {M : Mat(nu)} (hM : IsUnit M) (F) :
    M *ᵥ explicitAccel M F = F := by rw [explicitAccel_def, Matrix.mulVec_mulVec,
  Matrix.mul_nonsing_inv M (by rwa [← Matrix.isUnit_iff_isUnit_det]), Matrix.one_mulVec]
/-- Störmer–Verlet central second-difference relation under constant time step $\Delta t$. -/
theorem explicitDispNext_second_diff {nu : ℕ} (uPrev uCurr vPrev acc : Fin nu → ℝ) (dt : ℝ)
    (hu : uCurr = explicitDispNext uPrev vPrev dt) : explicitDispNext uCurr
      (explicitHalfVel vPrev acc dt) dt - (2 : ℝ) • uCurr + uPrev = (dt ^ 2) • acc := by
  subst hu; ext i; simp; ring
/-- Störmer–Verlet second-difference relation on `uniformTimeGrid N T` with step $T / N$. -/
theorem explicitDispNext_uniformTimeGrid_second_diff {N nu : ℕ} (T : ℝ) (n m : Fin N)
    (u0 u1 v0 acc : Fin nu → ℝ) (hu : u1 = explicitDispNext u0 v0 ((uniformTimeGrid N T).dt m)) :
    explicitDispNext u1 (explicitHalfVel v0 acc ((uniformTimeGrid N T).avgDt n m))
        ((uniformTimeGrid N T).dt n) - (2 : ℝ) • u1 + u0 = ((T / (N : ℝ)) ^ 2) • acc := by
  simp only [TimeGrid.avgDt_def, uniformTimeGrid_dt] at hu ⊢
  rw [show (T / (N : ℝ) + T / (N : ℝ)) / 2 = T / (N : ℝ) by ring]
  exact explicitDispNext_second_diff u0 u1 v0 acc (T / (N : ℝ)) hu
/-- Literal printed mass matrix with repeated row index $N^u_i \cdot N^u_i$ independent of $j$. -/
noncomputable def dispMassMatrixLiteral {d nu : ℕ} (Ω : Opens (Euc(d))) (rho : Euc(d) → ℝ)
    (Nu : Fin nu → H1V(Ω)) : Mat(nu) := Matrix.of fun i _ ↦
  ∫ x in ↑Ω, rho x * ∑ k, W1p.value (Nu i k) x * W1p.value (Nu i k) x
@[simp, grind =] theorem dispMassMatrixLiteral_apply {d nu : ℕ} (Ω : Opens (Euc(d))) (rho)
    (Nu : Fin nu → H1V(Ω)) (i j : Fin nu) : dispMassMatrixLiteral Ω rho Nu i j =
      ∫ x in ↑Ω, rho x * ∑ k, W1p.value (Nu i k) x * W1p.value (Nu i k) x := by rfl
/-- Whenever $n_u \ge 2$, `dispMassMatrixLiteral` has identical columns and zero determinant. -/
theorem det_dispMassMatrixLiteral_eq_zero {d nu : ℕ} (hnu : 2 ≤ nu) (Ω : Opens (Euc(d)))
    (rho : Euc(d) → ℝ) (Nu : Fin nu → H1V(Ω)) : (dispMassMatrixLiteral Ω rho Nu).det = 0 :=
  Matrix.det_zero_of_column_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (ne_of_apply_ne Fin.val zero_ne_one) fun _ ↦ by simp
/-- Whenever $n_u \ge 2$, `dispMassMatrixLiteral` is singular (`¬ IsUnit`). -/
theorem not_isUnit_dispMassMatrixLiteral {d nu : ℕ} (hnu : 2 ≤ nu) (Ω : Opens (Euc(d)))
    (rho : Euc(d) → ℝ) (Nu : Fin nu → H1V(Ω)) : ¬ IsUnit (dispMassMatrixLiteral Ω rho Nu) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_dispMassMatrixLiteral_eq_zero hnu]; exact not_isUnit_zero
/-- Consistent Galerkin displacement mass matrix on a vector Sobolev basis. -/
noncomputable def dispMassMatrix {d nu : ℕ} (Ω : Opens (Euc(d))) (rho : Euc(d) → ℝ)
    (Nu : Fin nu → H1V(Ω)) : Mat(nu) := Matrix.of fun i j ↦
  ∫ x in ↑Ω, rho x * ∑ k, W1p.value (Nu i k) x * W1p.value (Nu j k) x
theorem dispMassMatrix_def {d nu : ℕ} (Ω : Opens (Euc(d))) (rho) (Nu : Fin nu → H1V(Ω)) :
    dispMassMatrix Ω rho Nu = Matrix.of fun i j ↦
      ∫ x in ↑Ω, rho x * ∑ k, W1p.value (Nu i k) x * W1p.value (Nu j k) x := by rfl
@[simp, grind =] theorem dispMassMatrix_apply {d nu : ℕ} (Ω : Opens (Euc(d))) (rho)
    (Nu : Fin nu → H1V(Ω)) (i j : Fin nu) : dispMassMatrix Ω rho Nu i j =
      ∫ x in ↑Ω, rho x * ∑ k, W1p.value (Nu i k) x * W1p.value (Nu j k) x := by rfl
private lemma integrable_weighted_l2_inner {E F : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {w : E → ℝ} {f g : E → F}
    (hw : MemLp w ⊤ μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ w x * ⟪f x, g x⟫_ℝ) μ :=
  hw.integrable_mul (memLp_one_iff_integrable.mpr (hf.integrable_inner hg))
private lemma integrable_rho_basis_pair {d : ℕ} {Ω : Opens (Euc(d))} {rho : Euc(d) → ℝ}
    (hrho : MemLp rho ⊤ (volume.restrict ↑Ω)) (u v : H1V(Ω)) : Integrable
      (fun x ↦ rho x * ∑ k, W1p.value (u k) x * W1p.value (v k) x) (volume.restrict ↑Ω) :=
  hrho.integrable_mul (memLp_one_iff_integrable.mpr <| integrable_fin_sum fun k ↦
    (Lp.memLp (W1p.value (u k))).integrable_mul (Lp.memLp (W1p.value (v k))))
private lemma femDispExpand_value_ae {d nu : ℕ} {Ω : Opens (Euc(d))} (Nu : Fin nu → H1V(Ω))
    (v : Fin nu → ℝ) (k : Fin d) : ∀ᵐ x ∂volume.restrict ↑Ω,
      W1p.value (femDispExpand Nu v k) x = ∑ i, v i * W1p.value (Nu i k) x := by
  have hk {n : ℕ} (B : Fin n → H1V(Ω)) (c : Fin n → ℝ) :
      (∑ i, c i • B i) k = ∑ i, c i • B i k := by induction n with
    | zero => simp
    | succ _ ih => rw [Fin.sum_univ_succ, PiLp.add_apply, ih, Fin.sum_univ_succ]; rfl
  rw [femDispExpand_def, hk]; filter_upwards [W1p.value_finsetSum_ae Finset.univ (fun i ↦
    v i • Nu i k), eventually_all.mpr fun i : Fin nu ↦ W1p.value_smul_ae (v i) (Nu i k)]
    with x hs hsm
  rw [hs]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hsm i, Pi.smul_apply, smul_eq_mul]
/-- Symmetry and positive definiteness of `dispMassMatrix` under bounded positive density. -/
theorem posDef_dispMassMatrix {d nu : ℕ} {Ω : Opens (Euc(d))} {rho : Euc(d) → ℝ} {rhoMin : ℝ}
    (hrho_bdd : MemLp rho ⊤ (volume.restrict ↑Ω)) (hrho_pos : 0 < rhoMin)
    (hrho_le : ∀ᵐ x ∂volume.restrict ↑Ω, rhoMin ≤ rho x) {Nu : Fin nu → H1V(Ω)}
    (hli : LinearIndependent ℝ (fun i ↦ sobolevH1VecValueL (Nu i))) :
    (dispMassMatrix Ω rho Nu).PosDef := by
  set μ := volume.restrict (Ω : Set (Euc(d)))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, dispMassMatrix_apply]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ congrArg (rho x * ·)
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))) fun v hv ↦ ?_
  let wVec := femDispExpand Nu v
  have hquad : star v ⬝ᵥ (dispMassMatrix Ω rho Nu *ᵥ v) =
      ∫ x, rho x * ∑ k, W1p.value (wVec k) x ^ 2 ∂μ := by
    simp only [dotProduct, Pi.star_apply, star_trivial, Matrix.mulVec, Finset.mul_sum]
    simp_rw [dispMassMatrix_apply]
    rw [quad_integral_sum (fun i j ↦ integrable_rho_basis_pair hrho_bdd (Nu i) (Nu j)) v]
    refine integral_congr_ae ((eventually_all.mpr (femDispExpand_value_ae Nu v)).mono fun x hx ↦
      ?_); dsimp only [wVec]; simp_rw [hx]; simp only [sq, Finset.mul_sum, Finset.sum_mul]
    rw [eq_comm, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_w (k) : Integrable (fun x ↦ W1p.value (wVec k) x ^ 2) μ :=
    ((Lp.memLp (W1p.value (wVec k))).integrable_mul (Lp.memLp (W1p.value (wVec k)))).congr
      (Eventually.of_forall fun _ ↦ by simp [sq])
  have hlower : rhoMin * ‖sobolevH1VecValueL wVec‖ ^ 2 ≤
      star v ⬝ᵥ (dispMassMatrix Ω rho Nu *ᵥ v) := by
    rw [hquad, norm_sobolevH1VecValueL_sq_eq]
    simp_rw [← W1p.integral_value_sq_eq_norm_value_sq]
    change rhoMin * ∑ k, ∫ x, W1p.value (wVec k) x ^ 2 ∂μ ≤ _
    rw [← integral_fin_sum hint_w, ← integral_const_mul]
    exact integral_mono_ae ((integrable_fin_sum hint_w).const_mul rhoMin)
      ((integrable_rho_basis_pair hrho_bdd wVec wVec).congr (Eventually.of_forall fun _ ↦ by
        simp [sq])) (hrho_le.mono fun _ hrx ↦ mul_le_mul_of_nonneg_right hrx
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hne : sobolevH1VecValueL wVec ≠ 0 := fun h0 ↦ hv (funext (Fintype.linearIndependent_iff.mp
    hli v (by simpa [wVec, femDispExpand_def, map_sum, map_smul] using h0)))
  exact lt_of_lt_of_le (mul_pos hrho_pos (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hne))) hlower
/-- Pointwise weak Jacobian matrix of a vector Sobolev field $v \in H^1(\Omega; \mathbb{R}^d)$. -/
noncomputable def weakGradMatrixAt {d : ℕ} {Ω : Opens (Euc(d))} (v : H1V(Ω)) (x : Euc(d)) :
    Mat(d) := Matrix.of fun k l ↦ sobolevGradL v k l x
/-- Literal printed nodal force vector subtracting boundary traction (`- traction j`). -/
noncomputable def dispForceLiteral {d nu : ℕ} (Ω : Opens (Euc(d)))
    (mat : Euc(d) → ElastoplasticMaterial) (ε εp : Euc(d) → Mat(d)) (α : Euc(d) → ℝ)
    (fb : Euc(d) → Euc(d)) (Nu : Fin nu → H1V(Ω)) (tr : Fin nu → ℝ) : Fin nu → ℝ := fun j ↦
  (∫ x in ↑Ω, (-⟪cauchyStress (mat x) (ε x) (εp x) (α x), weakGradMatrixAt (Nu j) x⟫_ℝ +
    ∑ k, fb x k * W1p.value (Nu j k) x)) - tr j
theorem dispForceLiteral_def {d nu : ℕ} (Ω : Opens (Euc(d))) (mat ε εp α fb)
    (Nu : Fin nu → H1V(Ω)) (tr) : dispForceLiteral Ω mat ε εp α fb Nu tr = fun j ↦
      (∫ x in ↑Ω, (-⟪cauchyStress (mat x) (ε x) (εp x) (α x), weakGradMatrixAt (Nu j) x⟫_ℝ +
        ∑ k, fb x k * W1p.value (Nu j k) x)) - tr j := by rfl
/-- Consistent Galerkin nodal force vector adding boundary traction (`+ traction j`). -/
noncomputable def dispForce {d nu : ℕ} (Ω : Opens (Euc(d))) (mat : Euc(d) → ElastoplasticMaterial)
    (ε εp : Euc(d) → Mat(d)) (α : Euc(d) → ℝ) (fb : Euc(d) → Euc(d)) (Nu : Fin nu → H1V(Ω))
    (tr : Fin nu → ℝ) : Fin nu → ℝ := fun j ↦
  (∫ x in ↑Ω, (-⟪cauchyStress (mat x) (ε x) (εp x) (α x), weakGradMatrixAt (Nu j) x⟫_ℝ +
    ∑ k, fb x k * W1p.value (Nu j k) x)) + tr j
theorem dispForce_def {d nu : ℕ} (Ω : Opens (Euc(d))) (mat ε εp α fb)
    (Nu : Fin nu → H1V(Ω)) (tr) : dispForce Ω mat ε εp α fb Nu tr = fun j ↦
      (∫ x in ↑Ω, (-⟪cauchyStress (mat x) (ε x) (εp x) (α x), weakGradMatrixAt (Nu j) x⟫_ℝ +
        ∑ k, fb x k * W1p.value (Nu j k) x)) + tr j := by rfl
/-- Galerkin equivalence between `dispMassMatrix Ω rho Nu *ᵥ udd = dispForce ...` and weak
momentum balance of `femDispExpand Nu udd` tested against every basis function `Nu j`. -/
theorem dispMassMatrix_mulVec_eq_dispForce_iff {d nu : ℕ} {Ω : Opens (Euc(d))} {rho : Euc(d) → ℝ}
    (hrho : MemLp rho ⊤ (volume.restrict ↑Ω)) (mat : Euc(d) → ElastoplasticMaterial)
    (ε εp : Euc(d) → Mat(d)) (α : Euc(d) → ℝ) (fb : Euc(d) → Euc(d)) (Nu : Fin nu → H1V(Ω))
    (tr udd : Fin nu → ℝ) (hσ : ∀ j, Integrable (fun x ↦ ⟪cauchyStress (mat x) (ε x) (εp x) (α x),
      weakGradMatrixAt (Nu j) x⟫_ℝ) (volume.restrict ↑Ω))
    (hfb : ∀ j, Integrable (fun x ↦ ∑ k, fb x k * W1p.value (Nu j k) x) (volume.restrict ↑Ω)) :
    dispMassMatrix Ω rho Nu *ᵥ udd = dispForce Ω mat ε εp α fb Nu tr ↔ ∀ j,
      (∫ x in ↑Ω, (rho x * ∑ k, W1p.value (femDispExpand Nu udd k) x * W1p.value (Nu j k) x +
        ⟪cauchyStress (mat x) (ε x) (εp x) (α x), weakGradMatrixAt (Nu j) x⟫_ℝ)) -
      (∫ x in ↑Ω, ∑ k, fb x k * W1p.value (Nu j k) x) - tr j = 0 := by
  have hrow (j) : (dispMassMatrix Ω rho Nu *ᵥ udd) j = ∫ x in ↑Ω,
      rho x * ∑ k, W1p.value (femDispExpand Nu udd k) x * W1p.value (Nu j k) x := by
    change ∑ i, dispMassMatrix Ω rho Nu j i * udd i = _
    rw [show ∑ i, dispMassMatrix Ω rho Nu j i * udd i = ∫ x in ↑Ω, (∑ i, udd i *
        (rho x * ∑ k, W1p.value (Nu j k) x * W1p.value (Nu i k) x)) by
      rw [integral_fin_sum fun i ↦ (integrable_rho_basis_pair hrho (Nu j) (Nu i)).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [dispMassMatrix_apply, mul_comm _ (udd i), ← integral_const_mul]]
    refine integral_congr_ae ((eventually_all.mpr (femDispExpand_value_ae Nu udd)).mono fun _ hx
      ↦ ?_); dsimp only; simp_rw [hx, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [funext_iff]; refine forall_congr' fun j ↦ ?_; rw [hrow j, dispForce_def]; dsimp only
  rw [integral_add (integrable_rho_basis_pair hrho (femDispExpand Nu udd) (Nu j)) (hσ j),
    integral_add (by simpa using (hσ j).neg) (hfb j), integral_neg]
  constructor <;> intro h <;> linarith
/-- Concrete 3D Sobolev witness on `unitBall3D` refuting invertibility of `dispMassMatrixLiteral`
and showing `dispForceLiteral` reverses positive boundary-traction work. -/
theorem unitBall3D_dispMassAndTraction_counterexample :
    ∃ (Nu : Fin 2 → H1V(unitBall3D)) (tr : Fin 2 → ℝ),
      LinearIndependent ℝ (fun i ↦ sobolevH1VecValueL (Nu i)) ∧ (∀ j, 0 < tr j) ∧
      ¬ IsUnit (dispMassMatrixLiteral unitBall3D (fun _ ↦ table1Material.rho) Nu) ∧
      (dispMassMatrix unitBall3D (fun _ ↦ table1Material.rho) Nu).PosDef ∧
      IsUnit (dispMassMatrix unitBall3D (fun _ ↦ table1Material.rho) Nu) ∧
      let M := dispMassMatrix unitBall3D (fun _ ↦ table1Material.rho) Nu
      let F := dispForce unitBall3D (fun _ ↦ table1Material) 0 0 0 0 Nu tr
      let FLit := dispForceLiteral unitBall3D (fun _ ↦ table1Material) 0 0 0 0 Nu tr
      0 < explicitAccel M F ⬝ᵥ tr ∧ explicitAccel M FLit ⬝ᵥ tr < 0 ∧
      M *ᵥ explicitAccel M FLit ≠ F := by
  have hfin : volume (unitBall3D : Set (Euc(3))) < ⊤ := by
    rw [unitBall3D_def]; exact Metric.isBounded_ball.measure_lt_top
  have hvol : 0 < (volume (unitBall3D : Set (Euc(3)))).toReal :=
    ENNReal.toReal_pos (by
      rw [unitBall3D_def]; exact (Metric.measure_ball_pos volume (0 : Euc(3)) zero_lt_one).ne')
      hfin.ne
  let eIdx : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 1
  let Nu (i : Fin 2) : H1V(unitBall3D) := constW1pVec hfin (EuclideanSpace.single (eIdx i) 1)
  let tr : Fin 2 → ℝ := fun _ ↦ 1; let oneL := W1p.value (constW1p hfin (1 : ℝ))
  have hc (c : ℝ) : ⟪W1p.value (constW1p hfin c), oneL⟫_ℝ =
      c * (volume (unitBall3D : Set (Euc(3)))).toReal := by
    rw [W1p.inner_value_eq_setIntegral, integral_congr_ae (((value_constW1p_ae hfin c).and
      (value_constW1p_ae hfin 1)).mono fun _ ⟨h1, h2⟩ ↦ by rw [h1, h2, mul_one]),
      integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
  have hli : LinearIndependent ℝ (fun i ↦ sobolevH1VecValueL (Nu i)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 := congrArg (fun z ↦ ⟪z (eIdx i), oneL⟫_ℝ) hg; simp only [PiLp.zero_apply,
      inner_zero_left, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, Nu, constW1pVec_apply,
      sobolevH1VecValueL_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real, hc] at h0
    fin_cases i <;> simp [eIdx] at h0 <;> exact h0.resolve_right hvol.ne'
  have hM_pd : (dispMassMatrix unitBall3D (fun _ ↦ table1Material.rho) Nu).PosDef :=
    posDef_dispMassMatrix (memLp_top_const table1Material.rho)
      (table1Material.isPhysical_iff.mp table1Material_isPhysical).1
      (Eventually.of_forall fun _ ↦ le_rfl) hli
  refine ⟨Nu, tr, hli, fun _ ↦ zero_lt_one,
    not_isUnit_dispMassMatrixLiteral (by decide) _ _ _, hM_pd, hM_pd.isUnit, ?_⟩
  dsimp only; set M := dispMassMatrix unitBall3D (fun _ ↦ table1Material.rho) Nu
  have h0 : cauchyStress table1Material (0 : Mat(3)) 0 0 = 0 := by simp [cauchyStress_zero_damage]
  rw [show dispForce unitBall3D (fun _ ↦ table1Material) 0 0 0 0 Nu tr = tr by
      ext; simp [dispForce_def, h0],
    show dispForceLiteral unitBall3D (fun _ ↦ table1Material) 0 0 0 0 Nu tr = -tr by
      ext; simp [dispForceLiteral_def, h0]]
  let u := explicitAccel M tr; have hMu : M *ᵥ u = tr := mulVec_explicitAccel hM_pd.isUnit tr
  have hu_ne : u ≠ 0 := fun hu0 ↦ one_ne_zero (congrFun (show tr = 0 by rw [← hMu, hu0,
    Matrix.mulVec_zero]) 0)
  have hw : 0 < u ⬝ᵥ tr := by rw [← hMu]; simpa using hM_pd.dotProduct_mulVec_pos hu_ne
  have huL : explicitAccel M (-tr) = -u := by simp [u, explicitAccel_def, Matrix.mulVec_neg]
  refine ⟨hw, by rw [huL, neg_dotProduct]; linarith, fun heq ↦ ?_⟩
  rw [mulVec_explicitAccel hM_pd.isUnit (-tr)] at heq; have h1 := congrFun heq 0; simp [tr] at h1
  norm_num at h1
/-! ### 2. Implicit Backward-Euler $J_2$ Predictor–Corrector Return Mapping -/
/-- Pointwise implicit backward-Euler $J_2$ plasticity system at a quadrature point. -/
def IsBackwardEulerPlasticStep {d : ℕ} (p : ElastoplasticMaterial) (dt : ℝ)
    (ε1 εp0 : Mat(d)) (q0 q1 : ℝ) (εp1 : Mat(d)) : Prop :=
  normalizedMisesStress p ε1 εp1 - hardeningStress p q1 ∈
    subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot p) ((q1 - q0) / dt) ∧
  εp1 = εp0 + (q1 - q0) • plasticFlowDir p ε1 εp1
theorem isBackwardEulerPlasticStep_iff {d : ℕ} (p : ElastoplasticMaterial) (dt : ℝ)
    (ε1 εp0 : Mat(d)) (q0 q1 : ℝ) (εp1 : Mat(d)) :
    IsBackwardEulerPlasticStep p dt ε1 εp0 q0 q1 εp1 ↔
      normalizedMisesStress p ε1 εp1 - hardeningStress p q1 ∈
        subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot p) ((q1 - q0) / dt) ∧
      εp1 = εp0 + (q1 - q0) • plasticFlowDir p ε1 εp1 := by rfl
/-- Elastic trial normalized Mises predictor stress. -/
noncomputable def trialMisesStress {d : ℕ} (p : ElastoplasticMaterial) (ε1 εp0 : Mat(d)) : ℝ :=
  normalizedMisesStress p ε1 εp0
theorem trialMisesStress_def {d : ℕ} (p : ElastoplasticMaterial) (ε1 εp0 : Mat(d)) :
    trialMisesStress p ε1 εp0 = normalizedMisesStress p ε1 εp0 := by rfl
/-- Scalar radial-return residual for the plastic multiplier increment $\Delta q$. -/
noncomputable def radialReturnResidual (p : ElastoplasticMaterial) (dt qOld σTr dq : ℝ) : ℝ :=
  σTr - 3 * p.shearModulus * dq - hardeningStress p (qOld + dq) - plasticRateDeriv p (dq / dt)
theorem radialReturnResidual_def (p : ElastoplasticMaterial) (dt q0 s dq : ℝ) :
    radialReturnResidual p dt q0 s dq = s - 3 * p.shearModulus * dq -
      hardeningStress p (q0 + dq) - plasticRateDeriv p (dq / dt) := by rfl
private lemma hardeningStress_mono {p : ElastoplasticMaterial} (hp : p.IsPhysical) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : hardeningStress p x ≤ hardeningStress p y := by
  rcases p.isPhysical_iff.mp hp with ⟨_, _, _, hy, hep0, hn, _⟩; rw [hardeningStress_def,
    hardeningStress_def]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.rpow_le_rpow
    (div_nonneg hx hep0.le) (div_le_div_of_nonneg_right hxy hep0.le) (by positivity))) hy.le
private lemma hardeningStress_pos {p : ElastoplasticMaterial} (hp : p.IsPhysical) {x : ℝ}
    (hx : 0 ≤ x) : 0 < hardeningStress p x := by
  rcases p.isPhysical_iff.mp hp with ⟨_, _, _, hy, _, hn, _⟩
  linarith [hardeningStress_zero p hn ▸ hardeningStress_mono hp le_rfl hx]
/-- Elastic step solution when `trialMisesStress p εNext εpOld ≤ hardeningStress p qOld`. -/
theorem isBackwardEulerPlasticStep_elastic {d : ℕ} {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    {dt qOld : ℝ} {εNext εpOld : Mat(d)}
    (htrial : trialMisesStress p εNext εpOld ≤ hardeningStress p qOld) :
    IsBackwardEulerPlasticStep p dt εNext εpOld qOld qOld εpOld := by
  rcases p.isPhysical_iff.mp hp with ⟨_, _, _, hy, _, _, hr, hm, _⟩
  rw [isBackwardEulerPlasticStep_iff, sub_self, zero_div, zero_smul, add_zero]
  exact ⟨(mem_subdifferential_plasticRatePot_iff hy hr hm).mpr (Or.inl ⟨rfl, by
    rw [trialMisesStress_def] at htrial; linarith⟩), rfl⟩
private lemma normalizedDevStress_radial_step {d : ℕ} (hd : 0 < d) (p : ElastoplasticMaterial)
    (ε A : Mat(d)) (c : ℝ) (hσ : normalizedMisesStress p ε A ≠ 0) :
    normalizedDevStress p ε (A + c • plasticFlowDir p ε A) =
      (1 - 3 * p.shearModulus * c / normalizedMisesStress p ε A) • normalizedDevStress p ε A := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hdevM := Elasticity.deviatoric_eq_self_iff.mpr (trace_plasticFlowDir p ε A)
  rw [normalizedDevStress_def, show ε - (A + c • plasticFlowDir p ε A) = (ε - A) -
      c • plasticFlowDir p ε A by abel, Elasticity.deviatoric_sub, Elasticity.deviatoric_smul,
    hdevM, plasticFlowDir_def, normalizedDevStress_def, smul_smul, smul_smul, smul_comm]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hσ]
/-- Radial-return Mises stress reduction along the trial plastic flow direction. -/
theorem normalizedMisesStress_radialReturn {d : ℕ} (hd : 0 < d) {p : ElastoplasticMaterial}
    {εNext εpOld : Mat(d)} {dq : ℝ} (hσ : 0 < trialMisesStress p εNext εpOld)
    (hdq_le : 3 * p.shearModulus * dq ≤ trialMisesStress p εNext εpOld) :
    normalizedMisesStress p εNext (εpOld + dq • plasticFlowDir p εNext εpOld) =
      trialMisesStress p εNext εpOld - 3 * p.shearModulus * dq := by
  rw [trialMisesStress_def] at hσ hdq_le ⊢
  have hfac := sub_nonneg.mpr ((div_le_one hσ).mpr hdq_le)
  rw [normalizedMisesStress_def, normalizedDevStress_radial_step hd p εNext εpOld dq hσ.ne',
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hfac, mul_pow, show (3 / 2 : ℝ) *
      ((1 - 3 * p.shearModulus * dq / normalizedMisesStress p εNext εpOld) ^ 2 *
        ‖normalizedDevStress p εNext εpOld‖ ^ 2) =
      (1 - 3 * p.shearModulus * dq / normalizedMisesStress p εNext εpOld) ^ 2 *
        ((3 / 2 : ℝ) * ‖normalizedDevStress p εNext εpOld‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac, ← normalizedMisesStress_def]; field_simp
/-- Collinearity of implicit and trial flow directions when `3 * μ * dq < trialMisesStress`. -/
theorem plasticFlowDir_radialReturn {d : ℕ} (hd : 0 < d) {p : ElastoplasticMaterial}
    {εNext εpOld : Mat(d)} {dq : ℝ} (hσ : 0 < trialMisesStress p εNext εpOld)
    (hdq_lt : 3 * p.shearModulus * dq < trialMisesStress p εNext εpOld) :
    plasticFlowDir p εNext (εpOld + dq • plasticFlowDir p εNext εpOld) =
      plasticFlowDir p εNext εpOld := by
  have hm := normalizedMisesStress_radialReturn hd hσ hdq_lt.le
  rw [trialMisesStress_def] at hσ hdq_lt hm; rw [plasticFlowDir_def, hm,
    normalizedDevStress_radial_step hd p εNext εpOld dq hσ.ne', smul_smul, plasticFlowDir_def]
  congr 1; field_simp [hσ.ne', sub_ne_zero.mpr hdq_lt.ne']
private lemma a_priori_plastic_step {d : ℕ} (hd : 0 < d) {p : ElastoplasticMaterial}
    (hp : p.IsPhysical) {dt qOld qNext : ℝ} (hdt : 0 < dt) {εNext εpOld εpNext : Mat(d)}
    (hqOld : 0 ≤ qOld) (hstep : IsBackwardEulerPlasticStep p dt εNext εpOld qOld qNext εpNext)
    (hdq : 0 < qNext - qOld) : 3 * p.shearModulus * (qNext - qOld) <
      trialMisesStress p εNext εpOld ∧ radialReturnResidual p dt qOld
      (trialMisesStress p εNext εpOld) (qNext - qOld) = 0 ∧
      εpNext = εpOld + (qNext - qOld) • plasticFlowDir p εNext εpOld := by
  rcases p.isPhysical_iff.mp hp with ⟨_, _, hμ, hy, _, _, hr, hm, _⟩
  rcases hstep with ⟨hsub, hflow⟩; set dq := qNext - qOld
  rcases (mem_subdifferential_plasticRatePot_iff hy hr hm).mp hsub with ⟨h0, _⟩ | ⟨_, hover⟩
  · linarith [div_pos hdq hdt]
  · have hσN : 0 < trialMisesStress p εNext εpNext := by
      rw [trialMisesStress_def]; linarith [hardeningStress_pos hp (by linarith : 0 ≤ qNext),
        plasticRateDeriv_pos hy hr (div_pos hdq hdt)]
    have hεp0 : εpOld = εpNext + (-dq) • plasticFlowDir p εNext εpNext := by
      ext i j; have hij := congrFun (congrFun hflow i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢; linarith
    have hlt := lt_trans (show 3 * p.shearModulus * (-dq) < 0 by nlinarith) hσN
    have hσTr := normalizedMisesStress_radialReturn hd hσN hlt.le
    have hM := plasticFlowDir_radialReturn hd hσN hlt
    rw [← hεp0, ← trialMisesStress_def, trialMisesStress_def p εNext εpNext] at hσTr
    rw [← hεp0] at hM; rw [trialMisesStress_def] at hσN
    refine ⟨by linarith, ?_, by rw [hflow, hM]⟩
    rw [radialReturnResidual_def, show qOld + dq = qNext by ring, hσTr]; linarith
/-- In the elastic regime `trialMisesStress ≤ hardeningStress`, no solution has `qOld < qNext`. -/
theorem not_isBackwardEulerPlasticStep_of_elastic_gt {d : ℕ} (hd : 0 < d)
    {p : ElastoplasticMaterial} (hp : p.IsPhysical) {dt qOld qNext : ℝ} (hdt : 0 < dt)
    {εNext εpOld : Mat(d)} (hqOld : 0 ≤ qOld)
    (htrial : trialMisesStress p εNext εpOld ≤ hardeningStress p qOld) (hgt : qOld < qNext)
    (εpNext : Mat(d)) : ¬ IsBackwardEulerPlasticStep p dt εNext εpOld qOld qNext εpNext :=
  fun hs ↦ by
    obtain ⟨_, hr, _⟩ := a_priori_plastic_step hd hp hdt hqOld hs (sub_pos.mpr hgt)
    rw [radialReturnResidual_def, show qOld + (qNext - qOld) = qNext by ring] at hr
    rcases p.isPhysical_iff.mp hp with ⟨_, _, hμ, hy, _, _, hrr, _⟩
    linarith [hardeningStress_mono hp hqOld hgt.le,
      plasticRateDeriv_pos hy hrr (div_pos (sub_pos.mpr hgt) hdt), mul_pos hμ (sub_pos.mpr hgt)]
/-- Strict antitonicity of `radialReturnResidual` on `[0, +∞)`. -/
theorem strictAntiOn_radialReturnResidual {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    {dt qOld : ℝ} (hdt : 0 < dt) (hqOld : 0 ≤ qOld) (σTr : ℝ) :
    StrictAntiOn (radialReturnResidual p dt qOld σTr) (Ici 0) := fun x hx y _ hxy ↦ by
  rcases p.isPhysical_iff.mp hp with ⟨_, _, hμ, hy_s, _, _, hr, _, _⟩
  rw [radialReturnResidual_def, radialReturnResidual_def]
  have hh := hardeningStress_mono hp (by linarith [mem_Ici.mp hx])
    (by linarith : qOld + x ≤ qOld + y)
  have hrp : plasticRateDeriv p (x / dt) ≤ plasticRateDeriv p (y / dt) := by
    rw [plasticRateDeriv_def, plasticRateDeriv_def]; exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (div_nonneg (mem_Ici.mp hx) hdt.le) hr.le)
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hxy.le hdt.le) hr.le)
        (by positivity)) hy_s.le
  linarith [hh, show 3 * p.shearModulus * x < 3 * p.shearModulus * y by nlinarith]
/-- Continuity of `radialReturnResidual` on `[0, +∞)`. -/
theorem continuousOn_radialReturnResidual {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    (dt qOld σTr : ℝ) : ContinuousOn (radialReturnResidual p dt qOld σTr) (Ici 0) := by
  rcases p.isPhysical_iff.mp hp with ⟨_, _, _, _, _, hn, _, hm, _⟩; apply Continuous.continuousOn
  rw [show radialReturnResidual p dt qOld σTr = fun dq ↦ σTr - 3 * p.shearModulus * dq -
      p.yieldStress * (1 + ((qOld + dq) / p.refPlasticStrain) ^ (1 / p.hardeningPower)) -
      p.yieldStress * ((dq / dt) / p.refPlasticRate) ^ (1 / p.ratePower) from
    funext fun _ ↦ by rw [radialReturnResidual_def, hardeningStress_def, plasticRateDeriv_def]]
  exact (((continuous_const.sub (continuous_const.mul continuous_id)).sub (continuous_const.mul
    (continuous_const.add (((continuous_const.add continuous_id).div_const _).rpow_const fun _ ↦
      Or.inr (by positivity))))).sub (continuous_const.mul (((continuous_id.div_const
      _).div_const _).rpow_const fun _ ↦ Or.inr (by positivity))))
/-- Unique root of `radialReturnResidual` in `(0, σTr / (3 * μ))` when `hardeningStress < σTr`. -/
theorem existsUnique_radialReturnResidual_root {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    {dt qOld σTr : ℝ} (hdt : 0 < dt) (hqOld : 0 ≤ qOld) (hplast : hardeningStress p qOld < σTr) :
    ∃! dq : ℝ, dq ∈ Ioo 0 (σTr / (3 * p.shearModulus)) ∧
      radialReturnResidual p dt qOld σTr dq = 0 := by
  rcases p.isPhysical_iff.mp hp with ⟨_, _, hμ, hy, _, _, hr, hm, _⟩
  set b := σTr / (3 * p.shearModulus)
  have hb : 0 < b := div_pos (lt_trans (hardeningStress_pos hp hqOld) hplast) (by positivity)
  have hf0 : 0 < radialReturnResidual p dt qOld σTr 0 := by
    rw [radialReturnResidual_def, mul_zero, sub_zero, add_zero, zero_div,
      plasticRateDeriv_zero p hm, sub_zero]; linarith
  have hfb : radialReturnResidual p dt qOld σTr b < 0 := by
    rw [radialReturnResidual_def, show 3 * p.shearModulus * b = σTr by dsimp [b]; field_simp,
      sub_self]; linarith [hardeningStress_pos hp (by linarith : 0 ≤ qOld + b),
      plasticRateDeriv_pos hy hr (div_pos hb hdt)]
  obtain ⟨dq, hdq_m, hdq_z⟩ := intermediate_value_Icc' hb.le
    ((continuousOn_radialReturnResidual hp dt qOld σTr).mono Icc_subset_Ici_self) ⟨hfb.le, hf0.le⟩
  have hdq_ioo : dq ∈ Ioo 0 b := ⟨lt_of_le_of_ne hdq_m.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hdq_m.2 (by rintro rfl; linarith)⟩
  exact ⟨dq, ⟨hdq_ioo, hdq_z⟩, fun y ⟨hy_ioo, hy_z⟩ ↦ (strictAntiOn_radialReturnResidual hp hdt
    hqOld σTr).injOn hy_ioo.1.le hdq_ioo.1.le (hy_z.trans hdq_z.symm)⟩
/-- Irreversibility, trace preservation, and symmetry preservation of plastic updates. -/
theorem isBackwardEulerPlasticStep_properties {d : ℕ} (hd : 0 < d) {p : ElastoplasticMaterial}
    (hp : p.IsPhysical) {dt q0 q1 : ℝ} (hdt : 0 < dt) {ε1 εp0 εp1 : Mat(d)} (hq0 : 0 ≤ q0)
    (hstep : IsBackwardEulerPlasticStep p dt ε1 εp0 q0 q1 εp1) :
    q0 ≤ q1 ∧ εp1.trace = εp0.trace ∧ (ε1.IsSymm → εp0.IsSymm → εp1.IsSymm) := by
  rcases p.isPhysical_iff.mp hp with ⟨_, _, _, hy, _, _, hr, hm, _⟩; have hq : q0 ≤ q1 := by
    rcases (mem_subdifferential_plasticRatePot_iff hy hr hm).mp hstep.1 with ⟨h0, _⟩ | ⟨hpos, _⟩
    · linarith [(div_eq_zero_iff.mp h0).resolve_right hdt.ne']
    · linarith [(div_pos_iff_of_pos_right hdt).mp hpos]
  refine ⟨hq, by rw [hstep.2, Matrix.trace_add, Matrix.trace_smul, trace_plasticFlowDir,
    smul_zero, add_zero], fun hε hεp ↦ ?_⟩
  rcases eq_or_lt_of_le (sub_nonneg.mpr hq) with hdq0 | hdq_pos
  · rw [hstep.2, ← hdq0, zero_smul, add_zero]; exact hεp
  · obtain ⟨_, _, hflow⟩ := a_priori_plastic_step hd hp hdt hq0 hstep hdq_pos
    rw [hflow]; exact hεp.add ((isSymm_plasticFlowDir p hε hεp).smul _)
/-- Unique solvability of `IsBackwardEulerPlasticStep` for physical materials. -/
theorem existsUnique_isBackwardEulerPlasticStep {d : ℕ} (hd : 0 < d) {p : ElastoplasticMaterial}
    (hp : p.IsPhysical) {dt qOld : ℝ} (hdt : 0 < dt) (εNext εpOld : Mat(d)) (hqOld : 0 ≤ qOld) :
    ∃! sol : ℝ × Mat(d), IsBackwardEulerPlasticStep p dt εNext εpOld qOld sol.1 sol.2 := by
  rcases p.isPhysical_iff.mp hp with ⟨_, _, hμ, hy, _, _, hr, hm, _⟩
  rcases le_or_gt (trialMisesStress p εNext εpOld) (hardeningStress p qOld) with htrial | hplast
  · refine ⟨(qOld, εpOld), isBackwardEulerPlasticStep_elastic hp htrial, fun ⟨qN, εpN⟩ hs ↦ ?_⟩
    dsimp only at hs; rcases eq_or_lt_of_le
      (isBackwardEulerPlasticStep_properties hd hp hdt hqOld hs).1 with rfl | hgt
    · exact Prod.ext rfl (by rw [hs.2, sub_self, zero_smul, add_zero])
    · exact (not_isBackwardEulerPlasticStep_of_elastic_gt hd hp hdt hqOld htrial hgt εpN hs).elim
  · obtain ⟨dq, ⟨hdq_ioo, hdq_root⟩, hdq_uniq⟩ :=
      existsUnique_radialReturnResidual_root hp hdt hqOld hplast
    have hσTr_pos := lt_trans (hardeningStress_pos hp hqOld) hplast
    have h3μ_lt : 3 * p.shearModulus * dq < trialMisesStress p εNext εpOld := by
      have hlt := hdq_ioo.2; rw [lt_div_iff₀ (by positivity)] at hlt; linarith
    let qNext := qOld + dq; let εpNext := εpOld + dq • plasticFlowDir p εNext εpOld
    have hsol : IsBackwardEulerPlasticStep p dt εNext εpOld qOld qNext εpNext := by
      rw [isBackwardEulerPlasticStep_iff, show qNext - qOld = dq by dsimp [qNext]; ring]
      refine ⟨(mem_subdifferential_plasticRatePot_iff hy hr hm).mpr
        (Or.inr ⟨div_pos hdq_ioo.1 hdt, ?_⟩), ?_⟩
      · dsimp [εpNext, qNext]; rw [normalizedMisesStress_radialReturn hd hσTr_pos h3μ_lt.le]
        rw [radialReturnResidual_def] at hdq_root; linarith
      · dsimp [εpNext]; rw [plasticFlowDir_radialReturn hd hσTr_pos h3μ_lt]
    refine ⟨(qNext, εpNext), hsol, fun ⟨q', εp'⟩ hs ↦ ?_⟩; dsimp only at hs
    rcases eq_or_lt_of_le (isBackwardEulerPlasticStep_properties hd hp hdt hqOld hs).1 with
      rfl | hgt
    · have hεp' : εp' = εpOld := by rw [hs.2, sub_self, zero_smul, add_zero]
      rcases (mem_subdifferential_plasticRatePot_iff hy hr hm).mp hs.1 with ⟨_, hle⟩ | ⟨hp', _⟩
      · rw [hεp', ← trialMisesStress_def] at hle; linarith
      · simp at hp'
    · obtain ⟨_, hres', hflow'⟩ := a_priori_plastic_step hd hp hdt hqOld hs (sub_pos.mpr hgt)
      have hdq_eq := hdq_uniq (q' - qOld)
        ⟨⟨sub_pos.mpr hgt, (lt_div_iff₀ (by positivity)).mpr (by linarith)⟩, hres'⟩
      exact Prod.ext (by dsimp [qNext]; linarith) (by rw [hflow', hdq_eq])
/-! ### 3. Four-Step Forward Damage ADMM Solver and Adaptive Penalty Rule -/
/-- Pointwise tensile-elastic plus plastic history energy driving damage evolution. -/
noncomputable def localDamageHistoryEnergy {d : ℕ} (p : ElastoplasticMaterial) (ε εp : Mat(d))
    (q g : ℝ) : ℝ := (p.bulkModulus / 2) * tracePos (ε - εp) ^ 2 +
  p.shearModulus * ‖Elasticity.deviatoric (ε - εp)‖ ^ 2 + plasticPotential p q + g
theorem localDamageHistoryEnergy_def {d : ℕ} (p : ElastoplasticMaterial) (ε εp : Mat(d)) (q g) :
    localDamageHistoryEnergy p ε εp q g = (p.bulkModulus / 2) * tracePos (ε - εp) ^ 2 +
      p.shearModulus * ‖Elasticity.deviatoric (ε - εp)‖ ^ 2 + plasticPotential p q + g := by rfl
/-- Local augmented quadratic damage objective minimized at each quadrature point. -/
noncomputable def forwardAdmmLocalObj (p : ElastoplasticMaterial) (H r a l α : ℝ) : ℝ :=
  degradation p.residualStiffness α * H +
    (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardening p.damageLinearWeight α +
    (r / 2) * (a - α) ^ 2 + l * (a - α)
theorem forwardAdmmLocalObj_def (p : ElastoplasticMaterial) (H r a l α : ℝ) :
    forwardAdmmLocalObj p H r a l α = degradation p.residualStiffness α * H + (p.toughness /
      (4 * p.cw * p.lengthScale)) * damageHardening p.damageLinearWeight α + (r / 2) *
      (a - α) ^ 2 + l * (a - α) := by rfl
/-- Second-derivative curvature coefficient of `forwardAdmmLocalObj`. -/
noncomputable def forwardAdmmCurvature (p : ElastoplasticMaterial) (H r : ℝ) : ℝ := 2 * (1 +
  p.residualStiffness) * H + p.toughness * (1 - p.damageLinearWeight) / (2 * p.cw * p.lengthScale)
  + r
theorem forwardAdmmCurvature_def (p : ElastoplasticMaterial) (H r : ℝ) :
    forwardAdmmCurvature p H r = 2 * (1 + p.residualStiffness) * H + p.toughness * (1 -
      p.damageLinearWeight) / (2 * p.cw * p.lengthScale) + r := by rfl
/-- Linear right-hand side coefficient of the local ADMM stationarity equation. -/
noncomputable def forwardAdmmLinearRhs (p : ElastoplasticMaterial) (H r a l : ℝ) : ℝ :=
  2 * H - p.toughness * p.damageLinearWeight / (4 * p.cw * p.lengthScale) + r * a + l
theorem forwardAdmmLinearRhs_def (p : ElastoplasticMaterial) (H r a l : ℝ) :
    forwardAdmmLinearRhs p H r a l = 2 * H - p.toughness * p.damageLinearWeight /
      (4 * p.cw * p.lengthScale) + r * a + l := by rfl
/-- Under `p.IsPhysical` and `0 ≤ H`, `forwardAdmmCurvature p H r ≥ r`. -/
theorem forwardAdmmCurvature_ge_penalty {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    {H r : ℝ} (hH : 0 ≤ H) : r ≤ forwardAdmmCurvature p H r := by
  rcases p.isPhysical_iff.mp hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hw1⟩
  have := sub_nonneg.mpr hw1; rw [forwardAdmmCurvature_def]
  exact le_add_of_nonneg_left (by positivity)
/-- Strong convexity of `forwardAdmmLocalObj` on `ℝ` with modulus `forwardAdmmCurvature`. -/
theorem strongConvexOn_forwardAdmmLocalObj (p : ElastoplasticMaterial) (H r a l : ℝ) :
    StrongConvexOn univ (forwardAdmmCurvature p H r) (forwardAdmmLocalObj p H r a l) := by
  rw [strongConvexOn_iff_convex]; have haff : (fun α : ℝ ↦ forwardAdmmLocalObj p H r a l α -
      forwardAdmmCurvature p H r / 2 * ‖α‖ ^ 2) = fun α ↦
      -(forwardAdmmLinearRhs p H r a l) * α + (H + (r / 2) * a ^ 2 + l * a) := funext fun α ↦ by
    rw [Real.norm_eq_abs, sq_abs, forwardAdmmLocalObj_def, degradation_def, damageHardening_def,
      forwardAdmmCurvature_def, forwardAdmmLinearRhs_def]; simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [haff]; refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ le_of_eq ?_⟩
  simp only [smul_eq_mul]; nth_rw 1 [← one_mul (H + (r / 2) * a ^ 2 + l * a), ← huv]; ring
/-- Closed-form clamped local ADMM update $\alpha^{i+1} = \max(\alpha^n, B / A)$. -/
noncomputable def forwardAdmmStep1 (p : ElastoplasticMaterial) (H r a l α0 : ℝ) : ℝ :=
  max α0 (forwardAdmmLinearRhs p H r a l / forwardAdmmCurvature p H r)
theorem forwardAdmmStep1_def (p : ElastoplasticMaterial) (H r a l α0 : ℝ) :
    forwardAdmmStep1 p H r a l α0 =
      max α0 (forwardAdmmLinearRhs p H r a l / forwardAdmmCurvature p H r) := by rfl
/-- Exact KKT equivalence between local ADMM subdifferential inclusion and `forwardAdmmStep1`. -/
theorem mem_subdifferential_forwardAdmmStep1_iff {d : ℕ} {p : ElastoplasticMaterial}
    (hp : p.IsPhysical) {ε εp : Mat(d)} {q g r a l α0 dt : ℝ}
    (hH : 0 ≤ localDamageHistoryEnergy p ε εp q g) (hr : 0 < r) (hdt : 0 < dt) (α1 : ℝ) :
    (-elasticEnergyDerivDamage p ε εp α1 -
      degradationDeriv p.residualStiffness α1 * (plasticPotential p q + g) -
      (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardeningDeriv p.damageLinearWeight α1 +
      l + r * (a - α1) ∈
      subdifferential (LinearMap.mul ℝ ℝ) rateIndepDamageRatePot ((α1 - α0) / dt)) ↔
      α1 = forwardAdmmStep1 p (localDamageHistoryEnergy p ε εp q g) r a l α0 := by
  set H := localDamageHistoryEnergy p ε εp q g; set A := forwardAdmmCurvature p H r
  set B := forwardAdmmLinearRhs p H r a l
  have hA : 0 < A := lt_of_lt_of_le hr (forwardAdmmCurvature_ge_penalty hp hH)
  have hlhs : -elasticEnergyDerivDamage p ε εp α1 - degradationDeriv p.residualStiffness α1 *
      (plasticPotential p q + g) - (p.toughness / (4 * p.cw * p.lengthScale)) *
      damageHardeningDeriv p.damageLinearWeight α1 + l + r * (a - α1) = B - A * α1 := by
    dsimp only [A, B, H]; rw [elasticEnergyDerivDamage_def, localDamageHistoryEnergy_def,
      degradationDeriv_def, damageHardeningDeriv_def, forwardAdmmCurvature_def,
      forwardAdmmLinearRhs_def]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hlhs, mem_subdifferential_rateIndepDamageRatePot_iff, forwardAdmmStep1_def]
  change (0 ≤ (α1 - α0) / dt ∧ B - A * α1 ≤ 0 ∧ (α1 - α0) / dt * (B - A * α1) = 0) ↔
    α1 = max α0 (B / A)
  refine ⟨fun ⟨hrate, hdual, hcomp⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hge1 : α0 ≤ α1 := by
      have hm := mul_nonneg hrate hdt.le; rw [div_mul_cancel₀ _ hdt.ne'] at hm; linarith
    have hge2 : B / A ≤ α1 := (div_le_iff₀ hA).mpr (by linarith)
    rcases mul_eq_zero.mp hcomp with h0 | h0
    · have heq : α1 = α0 := by linarith [(div_eq_zero_iff.mp h0).resolve_right hdt.ne']
      exact heq.trans (max_eq_left (heq ▸ hge2)).symm
    · have heq : α1 = B / A := eq_div_of_mul_eq hA.ne' (by linarith)
      exact heq.trans (max_eq_right (heq ▸ hge1)).symm
  · subst h; have hge2 : B ≤ max α0 (B / A) * A := (div_le_iff₀ hA).mp (le_max_right _ _)
    refine ⟨div_nonneg (sub_nonneg.mpr (le_max_left _ _)) hdt.le, by linarith, ?_⟩
    rcases max_choice α0 (B / A) with hm | hm <;> rw [hm]
    · simp
    · rw [show B - A * (B / A) = 0 by field_simp [hA.ne']; ring, mul_zero]
/-- Unique solvability and irreversibility of the local ADMM damage update. -/
theorem existsUnique_forwardAdmmStep1 {d : ℕ} {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    {ε εp : Mat(d)} {q g r a l α0 dt : ℝ} (hH : 0 ≤ localDamageHistoryEnergy p ε εp q g)
    (hr : 0 < r) (hdt : 0 < dt) :
    α0 ≤ forwardAdmmStep1 p (localDamageHistoryEnergy p ε εp q g) r a l α0 ∧ ∃! α1 : ℝ,
      -elasticEnergyDerivDamage p ε εp α1 -
        degradationDeriv p.residualStiffness α1 * (plasticPotential p q + g) - (p.toughness /
          (4 * p.cw * p.lengthScale)) * damageHardeningDeriv p.damageLinearWeight α1 + l +
        r * (a - α1) ∈ subdifferential (LinearMap.mul ℝ ℝ) rateIndepDamageRatePot
          ((α1 - α0) / dt) :=
  ⟨le_max_left _ _, forwardAdmmStep1 p _ r a l α0, (mem_subdifferential_forwardAdmmStep1_iff hp
    hH hr hdt _).mpr rfl, fun y hy ↦ (mem_subdifferential_forwardAdmmStep1_iff hp hH hr hdt y).mp
    hy⟩
/-- Scalar $L^2(\Omega)$ damage mass matrix on a finite element basis. -/
noncomputable def damageMassMatrix {d na : ℕ} {Ω : Opens (Euc(d))} (Na : Fin na → W12(Ω)) :
    Mat(na) := Matrix.of fun j k ↦ ⟪W1p.value (Na j), W1p.value (Na k)⟫_ℝ
theorem damageMassMatrix_def {d na : ℕ} {Ω : Opens (Euc(d))} (Na : Fin na → W12(Ω)) :
    damageMassMatrix Na = Matrix.of fun j k ↦ ⟪W1p.value (Na j), W1p.value (Na k)⟫_ℝ := by rfl
@[simp, grind =] theorem damageMassMatrix_apply {d na : ℕ} {Ω : Opens (Euc(d))}
    (Na : Fin na → W12(Ω)) (j k) :
    damageMassMatrix Na j k = ⟪W1p.value (Na j), W1p.value (Na k)⟫_ℝ := by rfl
/-- Integral representation $S_{jk} = \int_\Omega N^a_j N^a_k \, \mathrm{d}\Omega$. -/
theorem damageMassMatrix_apply_eq_setIntegral {d na : ℕ} {Ω : Opens (Euc(d))}
    (Na : Fin na → W12(Ω)) (j k) :
    damageMassMatrix Na j k = ∫ x in ↑Ω, W1p.value (Na j) x * W1p.value (Na k) x :=
  W1p.inner_value_eq_setIntegral (Na j) (Na k)
/-- Nonlocal fracture gradient stiffness weight $G_c \ell / (2 c_w)$ of a material. -/
noncomputable def damageStiffWeight (p : ElastoplasticMaterial) : ℝ :=
  p.toughness * p.lengthScale / (2 * p.cw)
theorem damageStiffWeight_def (p : ElastoplasticMaterial) :
    damageStiffWeight p = p.toughness * p.lengthScale / (2 * p.cw) := by rfl
/-- Global linear damage ADMM matrix independent of time-step and ADMM iteration indices. -/
noncomputable def damageGlobalMatrix {d na : ℕ} {Ω : Opens (Euc(d))} (w : Euc(d) → ℝ) (r : ℝ)
    (Na : Fin na → W12(Ω)) : Mat(na) := Matrix.of fun p q ↦ (∫ x in ↑Ω,
  w x * ⟪W1p.gradient (Na p) x, W1p.gradient (Na q) x⟫_ℝ) + r * damageMassMatrix Na p q
theorem damageGlobalMatrix_def {d na : ℕ} {Ω : Opens (Euc(d))} (w r) (Na : Fin na → W12(Ω)) :
    damageGlobalMatrix w r Na = Matrix.of fun p q ↦ (∫ x in ↑Ω,
      w x * ⟪W1p.gradient (Na p) x, W1p.gradient (Na q) x⟫_ℝ) + r * damageMassMatrix Na p q :=
  by rfl
@[simp, grind =] theorem damageGlobalMatrix_apply {d na : ℕ} {Ω : Opens (Euc(d))} (w r)
    (Na : Fin na → W12(Ω)) (p q) : damageGlobalMatrix w r Na p q = (∫ x in ↑Ω,
      w x * ⟪W1p.gradient (Na p) x, W1p.gradient (Na q) x⟫_ℝ) + r * damageMassMatrix Na p q :=
  by rfl
/-- Global damage right-hand side vector $V_p(\alpha, \lambda)$. -/
noncomputable def damageGlobalRhs {d na : ℕ} {Ω : Opens (Euc(d))} (r : ℝ) (α l : Euc(d) → ℝ)
    (Na : Fin na → W12(Ω)) : Fin na → ℝ := fun p ↦ ∫ x in ↑Ω, (r * α x - l x) * W1p.value (Na p) x
theorem damageGlobalRhs_def {d na : ℕ} {Ω : Opens (Euc(d))} (r α l) (Na : Fin na → W12(Ω)) :
    damageGlobalRhs r α l Na = fun p ↦ ∫ x in ↑Ω, (r * α x - l x) * W1p.value (Na p) x := by rfl
/-- Projected local damage vector with entries $\int_\Omega \alpha N^a_k \, \mathrm{d}\Omega$. -/
noncomputable def damageProjectedAlpha {d na : ℕ} {Ω : Opens (Euc(d))} (α : Euc(d) → ℝ)
    (Na : Fin na → W12(Ω)) : Fin na → ℝ := fun k ↦ ∫ x in ↑Ω, α x * W1p.value (Na k) x
theorem damageProjectedAlpha_def {d na : ℕ} {Ω : Opens (Euc(d))} (α) (Na : Fin na → W12(Ω)) :
    damageProjectedAlpha α Na = fun k ↦ ∫ x in ↑Ω, α x * W1p.value (Na k) x := by rfl
/-- Symmetry and positive definiteness of `damageMassMatrix` for an $L^2$-independent basis. -/
theorem posDef_damageMassMatrix {d na : ℕ} {Ω : Opens (Euc(d))} {Na : Fin na → W12(Ω)}
    (hli : LinearIndependent ℝ (fun j ↦ W1p.value (Na j))) : (damageMassMatrix Na).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext; simp [Matrix.conjTranspose_apply,
    real_inner_comm]) fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ (damageMassMatrix Na *ᵥ v) = ‖∑ j, v j • W1p.value (Na j)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; simp only [dotProduct, Pi.star_apply,
      star_trivial, Matrix.mulVec, damageMassMatrix_apply, inner_sum, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hquad ▸ sq_pos_iff.mpr (norm_ne_zero_iff.mpr fun h0 ↦ hv (funext
    (Fintype.linearIndependent_iff.mp hli v h0)))
/-- Symmetry and positive definiteness of `damageGlobalMatrix` for $r > 0$ and bounded weight. -/
theorem posDef_damageGlobalMatrix {d na : ℕ} {Ω : Opens (Euc(d))} {stiffWeight : Euc(d) → ℝ}
    {r : ℝ} {Na : Fin na → W12(Ω)} (hli : LinearIndependent ℝ (fun j ↦ W1p.value (Na j)))
    (hr : 0 < r) (hw_nonneg : ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ stiffWeight x)
    (hw_bdd : MemLp stiffWeight ⊤ (volume.restrict ↑Ω)) :
    (damageGlobalMatrix stiffWeight r Na).PosDef := by
  set μ := volume.restrict (Ω : Set (Euc(d))); let Kgrad : Mat(na) := Matrix.of fun p q ↦
    ∫ x, stiffWeight x * ⟪W1p.gradient (Na p) x, W1p.gradient (Na q) x⟫_ℝ ∂μ
  have hsplit : damageGlobalMatrix stiffWeight r Na = Kgrad + r • damageMassMatrix Na := by
    ext p q; simp [Kgrad, smul_eq_mul]; rfl
  have hrS : (r • damageMassMatrix Na).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos (by
    ext; simp [Matrix.conjTranspose_apply, real_inner_comm]) fun v hv ↦ by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos hr ((posDef_damageMassMatrix hli).dotProduct_mulVec_pos hv)
  rw [hsplit]; refine Matrix.PosDef.posSemidef_add (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext p q; simp only [Kgrad, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [real_inner_comm])) ?_) hrS
  intro v; have hquad : star v ⬝ᵥ (Kgrad *ᵥ v) = ∫ x,
      stiffWeight x * ‖∑ p, v p • W1p.gradient (Na p) x‖ ^ 2 ∂μ := by
    simp only [Kgrad, dotProduct, Pi.star_apply, star_trivial, Matrix.mulVec, Matrix.of_apply,
      Finset.mul_sum]; rw [quad_integral_sum (fun p q ↦ integrable_weighted_l2_inner hw_bdd
      (Lp.memLp (W1p.gradient (Na p))) (Lp.memLp (W1p.gradient (Na q)))) v]
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_); dsimp only; rw
      [← real_inner_self_eq_norm_sq, sum_inner]; simp only [inner_sum, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hquad ▸ integral_nonneg_of_ae (hw_nonneg.mono fun _ hx ↦ mul_nonneg hx (sq_nonneg _))
/-- Global linear damage ADMM step $\tilde{a}^{i+1} = K^{-1} V$. -/
noncomputable def forwardAdmmStep2 {na : ℕ} (K : Mat(na)) (V : Fin na → ℝ) : Fin na → ℝ :=
  K⁻¹ *ᵥ V
theorem forwardAdmmStep2_def {na : ℕ} (K : Mat(na)) (V) :
    forwardAdmmStep2 K V = K⁻¹ *ᵥ V := by rfl
/-- Unique solvability of $K \tilde{a}^{i+1} = V$ when `IsUnit K`. -/
theorem mulVec_eq_iff_eq_forwardAdmmStep2 {na : ℕ} {K : Mat(na)} (hK : IsUnit K)
    (aNext V : Fin na → ℝ) : K *ᵥ aNext = V ↔ aNext = forwardAdmmStep2 K V := by
  have hdet : IsUnit K.det := by rwa [← Matrix.isUnit_iff_isUnit_det]
  rw [forwardAdmmStep2_def]; exact ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul K hdet, Matrix.one_mulVec], fun h ↦ by rw [h, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv K hdet, Matrix.one_mulVec]⟩
/-- Nodal Lagrange multiplier ADMM update. -/
noncomputable def forwardAdmmStep3 {na : ℕ} (S : Mat(na)) (r : ℝ)
    (lamCurr aNext alphaHat : Fin na → ℝ) : Fin na → ℝ := lamCurr + r • (aNext - S⁻¹ *ᵥ alphaHat)
theorem forwardAdmmStep3_def {na : ℕ} (S : Mat(na)) (r l a ah) :
    forwardAdmmStep3 S r l a ah = l + r • (a - S⁻¹ *ᵥ ah) := by rfl
/-- Weak multiplier update identity for invertible mass matrix $S$. -/
theorem damageMassMatrix_mulVec_forwardAdmmStep3_sub {na : ℕ} {S : Mat(na)} (hS : IsUnit S)
    (r : ℝ) (l a ah : Fin na → ℝ) :
    S *ᵥ (forwardAdmmStep3 S r l a ah - l) = r • (S *ᵥ a - ah) := by
  rw [forwardAdmmStep3_def, add_sub_cancel_left, Matrix.mulVec_smul, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S (by rwa [← Matrix.isUnit_iff_isUnit_det]),
    Matrix.one_mulVec]
/-- Mass-weighted Euclidean vector $\bar{v} = S v$ with discrete $\ell^2$ norm. -/
noncomputable def admmWeightedVec {na : ℕ} (S : Mat(na)) (v : Fin na → ℝ) : Euc(na) :=
  WithLp.toLp 2 (S *ᵥ v)
theorem admmWeightedVec_def {na : ℕ} (S : Mat(na)) (v) :
    admmWeightedVec S v = WithLp.toLp 2 (S *ᵥ v) := by rfl
@[simp, grind =] theorem admmWeightedVec_apply {na : ℕ} (S : Mat(na)) (v) (j : Fin na) :
    admmWeightedVec S v j = (S *ᵥ v) j := by rfl
/-- Squared Euclidean $\ell^2$ norm identity $\|\bar{v}\|_{\ell^2}^2 = \sum_j \bar{v}_j^2$. -/
theorem admmWeightedVec_norm_sq {na : ℕ} (S : Mat(na)) (v : Fin na → ℝ) :
    ‖admmWeightedVec S v‖ ^ 2 = ∑ j, (S *ᵥ v) j ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
/-- Discrete ADMM primal residual $r_p = \|S \tilde{a}^{i+1} - \hat{\alpha}^{i+1}\|_{\ell^2}$. -/
noncomputable def admmPrimalResidual {na : ℕ} (S : Mat(na)) (aNext alphaHat : Fin na → ℝ) : ℝ :=
  ‖admmWeightedVec S aNext - WithLp.toLp 2 alphaHat‖
theorem admmPrimalResidual_def {na : ℕ} (S : Mat(na)) (a ah) :
    admmPrimalResidual S a ah = ‖admmWeightedVec S a - WithLp.toLp 2 ah‖ := by rfl
/-- Discrete ADMM dual residual $r_d = r \|S \tilde{a}^{i+1} - S \tilde{a}^i\|_{\ell^2}$. -/
noncomputable def admmDualResidual {na : ℕ} (S : Mat(na)) (r : ℝ)
    (aNext aCurr : Fin na → ℝ) : ℝ := r * ‖admmWeightedVec S aNext - admmWeightedVec S aCurr‖
theorem admmDualResidual_def {na : ℕ} (S : Mat(na)) (r a1 a0) :
    admmDualResidual S r a1 a0 = r * ‖admmWeightedVec S a1 - admmWeightedVec S a0‖ := by rfl
/-- Combined primal and dual ADMM stopping criterion with absolute and relative tolerances. -/
def IsAdmmConverged (rule : AdmmPenaltyRule) {na : ℕ} (S : Mat(na)) (r : ℝ)
    (aCurr aNext lamNext alphaHat : Fin na → ℝ) : Prop :=
  admmPrimalResidual S aNext alphaHat ≤ (1 / Real.sqrt (na : ℝ)) * rule.tolAbs +
      rule.tolRel * max ‖WithLp.toLp 2 alphaHat‖ ‖admmWeightedVec S aNext‖ ∧
  admmDualResidual S r aNext aCurr ≤
    (1 / Real.sqrt (na : ℝ)) * rule.tolAbs + rule.tolRel * ‖admmWeightedVec S lamNext‖
theorem isAdmmConverged_iff (rule : AdmmPenaltyRule) {na : ℕ} (S : Mat(na)) (r a0 a1 l1 ah) :
    IsAdmmConverged rule S r a0 a1 l1 ah ↔ admmPrimalResidual S a1 ah ≤
        (1 / Real.sqrt (na : ℝ)) * rule.tolAbs + rule.tolRel *
          max ‖WithLp.toLp 2 ah‖ ‖admmWeightedVec S a1‖ ∧ admmDualResidual S r a1 a0 ≤
        (1 / Real.sqrt (na : ℝ)) * rule.tolAbs + rule.tolRel * ‖admmWeightedVec S l1‖ := by rfl
/-- Fixed-point optimality equivalence between stationary ADMM iterates and discrete KKT. -/
theorem isAdmmFixedPoint_iff_kkt {ι : Type*} {na : ℕ} {K S : Mat(na)} (hK : IsUnit K)
    (hS : IsUnit S) {r : ℝ} (hr : 0 < r) (p : ι → ElastoplasticMaterial)
    (H aFn lFn α0 α : ι → ℝ) (V ah a l : Fin na → ℝ) :
    ((∀ g, α g = forwardAdmmStep1 (p g) (H g) r (aFn g) (lFn g) (α0 g)) ∧
      a = forwardAdmmStep2 K V ∧ l = forwardAdmmStep3 S r l a ah) ↔
    ((∀ g, α g = forwardAdmmStep1 (p g) (H g) r (aFn g) (lFn g) (α0 g)) ∧ K *ᵥ a = V ∧
      S *ᵥ a = ah ∧ admmPrimalResidual S a ah = 0 ∧ admmDualResidual S r a a = 0) := by
  have hSdet : IsUnit S.det := by rwa [← Matrix.isUnit_iff_isUnit_det]
  rw [← mulVec_eq_iff_eq_forwardAdmmStep2 hK a V]; refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, ?_⟩
  · have hsmul : r • (a - S⁻¹ *ᵥ ah) = 0 := by
      ext j; have hj := congrFun h3 j; rw [forwardAdmmStep3_def] at hj
      change (r • (a - S⁻¹ *ᵥ ah)) j = 0; change l j = l j + (r • (a - S⁻¹ *ᵥ ah)) j at hj
      linarith
    have ha : a = S⁻¹ *ᵥ ah := sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hr.ne')
    have hSa : S *ᵥ a = ah := by rw [ha, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hSdet,
      Matrix.one_mulVec]
    exact ⟨h1, h2, hSa, by rw [admmPrimalResidual_def, admmWeightedVec_def, hSa, sub_self,
      norm_zero], by rw [admmDualResidual_def, sub_self, norm_zero, mul_zero]⟩
  · rintro ⟨h1, h2, hSa, _, _⟩; have ha : a = S⁻¹ *ᵥ ah := by rw [← hSa, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul S hSdet, Matrix.one_mulVec]
    exact ⟨h1, h2, by rw [forwardAdmmStep3_def, ← ha, sub_self, smul_zero, add_zero]⟩
/-- Adaptive ADMM penalty update rule using multiplication guards $\tau r_d < r_p$ and
$\tau r_p < r_d$ to avoid division-by-zero degeneracy when a residual vanishes. -/
noncomputable def updateAdmmPenalty (rule : AdmmPenaltyRule) (r rp rd : ℝ) : ℝ :=
  if rule.tau * rd < rp then min (rule.gammaR * r) rule.rMax
  else if rule.tau * rp < rd then max (r / rule.gammaR) rule.rMin else r
theorem updateAdmmPenalty_def (rule : AdmmPenaltyRule) (r rp rd : ℝ) :
    updateAdmmPenalty rule r rp rd = if rule.tau * rd < rp then min (rule.gammaR * r) rule.rMax
      else if rule.tau * rp < rd then max (r / rule.gammaR) rule.rMin else r := by rfl
/-- Mutual exclusivity of primal-dominant and dual-dominant penalty branches for $\tau > 1$. -/
theorem not_and_admmPenalty_branches {rule : AdmmPenaltyRule} (htau : 1 < rule.tau) {rp rd : ℝ}
    (hrp : 0 ≤ rp) (hrd : 0 ≤ rd) : ¬ (rule.tau * rd < rp ∧ rule.tau * rp < rd) :=
  fun ⟨h1, h2⟩ ↦ by nlinarith
/-- Exact agreement of `updateAdmmPenalty` with the literal ratio test when $r_p, r_d > 0$. -/
theorem updateAdmmPenalty_eq_ratio_ite (rule : AdmmPenaltyRule) (r : ℝ) {rp rd : ℝ}
    (hrp : 0 < rp) (hrd : 0 < rd) : updateAdmmPenalty rule r rp rd = if rule.tau < rp / rd then
      min (rule.gammaR * r) rule.rMax else if rule.tau < rd / rp then
      max (r / rule.gammaR) rule.rMin else r := by simp only [updateAdmmPenalty_def,
  lt_div_iff₀ hrd, lt_div_iff₀ hrp]
/-- Interval invariance of `[rule.rMin, rule.rMax]` under `updateAdmmPenalty`. -/
theorem updateAdmmPenalty_mem_Icc {rule : AdmmPenaltyRule} (hrule : rule.IsAdmissible) {r : ℝ}
    (hr : r ∈ Icc rule.rMin rule.rMax) (rp rd : ℝ) :
    updateAdmmPenalty rule r rp rd ∈ Icc rule.rMin rule.rMax := by
  rcases rule.isAdmissible_iff.mp hrule with ⟨hrMin_pos, hr0_ge, hr0_le, _, hgamma, _⟩
  have hle := hr0_ge.trans hr0_le; have hr_pos := lt_of_lt_of_le hrMin_pos hr.1
  rw [updateAdmmPenalty_def]; split_ifs
  · exact ⟨le_min (by nlinarith [hr.1]) hle, min_le_right _ _⟩
  · exact ⟨le_max_right _ _, max_le ((div_le_self hr_pos.le hgamma.le).trans hr.2) hle⟩
  · exact hr
end Papers.arxiv_2207_09678
