module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Maciel, Inocencio Ortiz, Christian E.
   Schaerer, "A Herglotz-based integrator for nonholonomic mechanical systems",
   arXiv:2210.07388 (arXiv:2210.07388v1), https://arxiv.org/abs/2210.07388. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous Variational Principles for Nonholonomic and Contact Systems

Continuous variational foundations for Maciel–Ortiz–Schaerer (`arXiv:2210.07388v1`, Section 2 and
Section 3.1) under standard Lean axioms: rolling sphere without slipping on
$\mathbb{R}^2 \times \mathrm{SO}(3)$ (Example 2.1), constrained and unconstrained Fundamental
Lemmas of Calculus of Variations, Hamilton's Principle (`\label{Hamilton-Principle}`, Def 2.2,
bridged to `TauCeti.lagrangianAction` and `TauCeti.IsActionStationary`), Lagrange–d'Alembert
Principle (`\eqref{LA-principle}`, `\eqref{nonholonomic-principle}`, Def 2.3, Remark 2.4, over
general $C^2$ two-parameter fixed-endpoint variations `TauCeti.Manifold.IsFixedEndpointVariation`),
and unconstrained and nonholonomic continuous Herglotz principles (`\label{Herglotz-Principle}`,
`\eqref{Herglotz-principle}`, Def 2.6, Table 1, and Section 3.1 Eq. (3.1)) including Banach-space
Implicit Function Theorem existence via the Volterra inverse.
-/

@[expose] public section

namespace Papers.arxiv_2210_07388

open Filter Set intervalIntegral
open MeasureTheory (volume)
open scoped Manifold Matrix Matrix.Norms.Elementwise Topology

/-! ### Rolling Sphere Without Slipping on $\mathbb{R}^2 \times \mathrm{SO}(3)$ -/

/-- Configuration space $\mathbb{R}^2 \times \mathrm{SO}(3)$ of a rolling sphere. -/
abbrev RollingSphereConfig : Type := (Fin 2 → ℝ) × Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Admissible velocity subspace of $\mathbb{R}^2 \times \mathbb{R}^3$ for rolling without slip. -/
def rollingSphereVelocitySubspace (r : ℝ) : Submodule ℝ ((Fin 2 → ℝ) × (Fin 3 → ℝ)) where
  carrier := {p | p.1 0 - r * p.2 1 = 0 ∧ p.1 1 + r * p.2 0 = 0}
  add_mem' {a b} ha hb := ⟨by simp; linarith [ha.1, hb.1], by simp; linarith [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c {a} ha := ⟨by simp; linear_combination c * ha.1, by simp; linear_combination c * ha.2⟩

@[simp] lemma mem_rollingSphereVelocitySubspace_iff {r : ℝ} {p : (Fin 2 → ℝ) × (Fin 3 → ℝ)} :
    p ∈ rollingSphereVelocitySubspace r ↔ p.1 0 - r * p.2 1 = 0 ∧ p.1 1 + r * p.2 0 = 0 := Iff.rfl

/-- Zero contact velocity $(v_0, v_1, 0) + \hat{\omega}(0, 0, -r) = 0$ holds iff `(v, ω)` belongs
to `rollingSphereVelocitySubspace r`. -/
theorem rollingSphereNoSlip_iff (r : ℝ) (v : Fin 2 → ℝ) (ω : Fin 3 → ℝ) :
    (![v 0, v 1, 0] + (TauCeti.crossProductMatrix ℝ ω).mulVec ![0, 0, -r] = 0) ↔
      (v, ω) ∈ rollingSphereVelocitySubspace r := by
  rw [TauCeti.crossProductMatrix_mulVec, mem_rollingSphereVelocitySubspace_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have h0 := congr_fun h 0; have h1 := congr_fun h 1
    simp only [Pi.add_apply, Pi.zero_apply, cross_apply] at h0 h1
    dsimp at h0 h1
    exact ⟨by linarith, by linarith⟩
  · ext i; fin_cases i <;>
      (simp only [Pi.add_apply, Pi.zero_apply, cross_apply]; dsimp; linarith)

private def velEquiv (r : ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] rollingSphereVelocitySubspace r where
  toFun ω := ⟨(![r * ω 1, -r * ω 0], ω), ⟨by simp, by simp⟩⟩
  map_add' _ _ := Subtype.ext <| Prod.ext (by ext i; fin_cases i <;> simp <;> ring) rfl
  map_smul' _ _ := Subtype.ext <| Prod.ext (by ext i; fin_cases i <;> simp <;> ring) rfl
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Prod.ext
    (by ext i; fin_cases i <;> simp <;> linarith [p.2.1, p.2.2]) rfl

/-- The rolling-sphere admissible velocity subspace has dimension $3$. -/
theorem finrank_rollingSphereVelocitySubspace {r : ℝ} :
    Module.finrank ℝ (rollingSphereVelocitySubspace r) = 3 := by
  simpa [Module.finrank_fin_fun] using (velEquiv r).symm.finrank_eq

/-- The rolling-sphere admissible velocity subspace has dimension $3 < 5$. -/
theorem finrank_rollingSphereVelocitySubspace_lt {r : ℝ} :
    Module.finrank ℝ (rollingSphereVelocitySubspace r) <
      Module.finrank ℝ ((Fin 2 → ℝ) × (Fin 3 → ℝ)) := by
  simp [finrank_rollingSphereVelocitySubspace, Module.finrank_prod]

/-- For $r \neq 0$, `rollingSphereVelocitySubspace r` is a proper subspace. -/
theorem rollingSphereVelocitySubspace_ne_top {r : ℝ} (hr : r ≠ 0) :
    rollingSphereVelocitySubspace r ≠ ⊤ := fun htop ↦ by
  have h : ((0 : Fin 2 → ℝ), (![1, 0, 0] : Fin 3 → ℝ)) ∈ rollingSphereVelocitySubspace r := by
    rw [htop]; trivial
  simp [hr] at h

/-- Right-trivialized spatial no-slip condition along `γ : ℝ → RollingSphereConfig` on
$\mathbb{R}^2 \times \mathrm{SO}(3)$: when $\dot{R}(t) = \hat{\omega}\,R(t)$, zero contact-point
velocity is equivalent to `(v, ω) ∈ rollingSphereVelocitySubspace r`. -/
theorem rollingSphereConfig_noSlip_iff {r : ℝ} (γ : ℝ → RollingSphereConfig) {t : ℝ}
    (v : Fin 2 → ℝ) (ω : Fin 3 → ℝ) (hv : deriv (fun τ ↦ (γ τ).1) t = v)
    (hR : deriv (fun τ ↦ ((γ τ).2 : Matrix (Fin 3) (Fin 3) ℝ)) t =
      TauCeti.crossProductMatrix ℝ ω * ((γ t).2 : Matrix (Fin 3) (Fin 3) ℝ)) :
    (![deriv (fun τ ↦ (γ τ).1) t 0, deriv (fun τ ↦ (γ τ).1) t 1, 0] +
        (deriv (fun τ ↦ ((γ τ).2 : Matrix (Fin 3) (Fin 3) ℝ)) t *
          ((γ t).2 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ).mulVec ![0, 0, -r] = 0) ↔
      (v, ω) ∈ rollingSphereVelocitySubspace r := by
  have horth : ((γ t).2 : Matrix (Fin 3) (Fin 3) ℝ) *
      ((γ t).2 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (γ t).2.2.1
  rw [hv, hR, Matrix.mul_assoc, horth, Matrix.mul_one, rollingSphereNoSlip_iff]

/-! ### Constrained and Unconstrained Fundamental Lemmas of Calculus of Variations -/

/-- A $C^1$ path variation $\eta : \mathbb{R} \to \mathbb{R}^n$ vanishing at $t_0$ and $t_f$. -/
def IsFixedEndpointPathVariation {n : ℕ} (t₀ tf : ℝ) (η : ℝ → Fin n → ℝ) : Prop :=
  ContDiff ℝ 1 η ∧ η t₀ = 0 ∧ η tf = 0

/-- An admissible fixed-endpoint $C^1$ path variation $\eta$ along $q$ in $\ker A(q(t))$. -/
def IsAdmissiblePathVariation {m n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (t₀ tf : ℝ) (q η : ℝ → Fin n → ℝ) : Prop :=
  IsFixedEndpointPathVariation t₀ tf η ∧ ∀ t ∈ Icc t₀ tf, (A (q t)).mulVec (η t) = 0

/-- Orthogonal projector $I_n - A(q)^T (A(q) A(q)^T)^{-1} A(q)$ onto $\ker A(q)$. -/
noncomputable def constraintProjector {m n : ℕ}
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (A q)ᵀ * (A q * (A q)ᵀ)⁻¹ * A q

/-- When $A(q) A(q)^T$ is invertible, `constraintProjector A q` maps into $\ker A(q)$. -/
theorem mul_constraintProjector {m n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (q : Fin n → ℝ) (hA : IsUnit (A q * (A q)ᵀ).det) : A q * constraintProjector A q = 0 := by
  unfold constraintProjector; rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul, sub_self]

/-- The constraint projector $I_n - A(q)^T (A(q) A(q)^T)^{-1} A(q)$ is symmetric. -/
theorem constraintProjector_transpose {m n : ℕ} (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (q : Fin n → ℝ) : (constraintProjector A q)ᵀ = constraintProjector A q := by
  unfold constraintProjector; rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- `constraintProjector A q` annihilates $v$ iff $v$ lies in the row space of $A(q)$. -/
theorem constraintProjector_mulVec_eq_zero_iff {m n : ℕ}
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (q : Fin n → ℝ)
    (hA : IsUnit (A q * (A q)ᵀ).det) (v : Fin n → ℝ) :
    (constraintProjector A q).mulVec v = 0 ↔
      ∃ lam : Fin m → ℝ, ∀ i : Fin n, v i = ∑ j : Fin m, lam j * A q j i := by
  refine ⟨fun hv ↦ ⟨((A q * (A q)ᵀ)⁻¹ * A q).mulVec v, fun i ↦ ?_⟩, fun ⟨lam, hlam⟩ ↦ ?_⟩
  · have hi := congr_fun hv i; unfold constraintProjector at hi
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
    rw [hi, show ((A q)ᵀ * (A q * (A q)ᵀ)⁻¹ * A q).mulVec v =
      (A q)ᵀ.mulVec (((A q * (A q)ᵀ)⁻¹ * A q).mulVec v) by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]]; simp [Matrix.mulVec, dotProduct, mul_comm]
  · have hv : v = (A q)ᵀ.mulVec lam := by
      ext i; rw [hlam i]; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hv, Matrix.mulVec_mulVec, ← constraintProjector_transpose A q, ← Matrix.transpose_mul,
      mul_constraintProjector A q hA, Matrix.transpose_zero, Matrix.zero_mulVec]

private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Jet (n : ℕ) := (Vec n × Vec n) × ℝ
private lemma c0_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContDiff ℝ 1 f) : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
private lemma cd1_fd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fderiv ℝ f) :=
  (contDiff_succ_iff_fderiv.mp (hf : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f)).2.2
private lemma hd_prim {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun u ↦ ∫ x in a..u, f x) (f t) t :=
  integral_hasDerivAt_right (hf.intervalIntegrable a t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
private lemma cont_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
  contDiff_zero.mp (ContDiff.sum (𝕜 := ℝ) fun i hi ↦ contDiff_zero.mpr (hf i hi))
private lemma contOn_sum {ι : Type*} {u : Set ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) u) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) u :=
  contDiffOn_zero.mp (ContDiffOn.sum (𝕜 := ℝ) fun i hi ↦ contDiffOn_zero.mpr (hf i hi))
private def matEquivPi (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ ≃ₗᵢ[ℝ] (Fin m → Fin n → ℝ) :=
  { toFun := fun M i j ↦ M i j, invFun := Matrix.of, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    norm_map' := fun _ ↦ rfl }
private lemma cd_mat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    {k : WithTop ℕ∞} {M : E → Matrix (Fin m) (Fin n) ℝ} :
    ContDiff ℝ k M ↔ ∀ i j, ContDiff ℝ k (fun x ↦ M x i j) :=
  (matEquivPi m n).toContinuousLinearEquiv.comp_contDiff_iff.symm.trans
    (contDiff_pi.trans (forall_congr' fun _ ↦ contDiff_pi))
private lemma cd_mmul {l m n : ℕ} {M : ℝ → Matrix (Fin l) (Fin m) ℝ}
    {N : ℝ → Matrix (Fin m) (Fin n) ℝ} (hM : ContDiff ℝ 1 M) (hN : ContDiff ℝ 1 N) :
    ContDiff ℝ 1 (fun t ↦ M t * N t) := cd_mat.mpr fun r c ↦ by
  simp only [Matrix.mul_apply]; exact ContDiff.sum (s := Finset.univ) fun k _ ↦
    (cd_mat.mp hM r k).mul (cd_mat.mp hN k c)
private lemma cd_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) : ContDiff ℝ 1 (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih => simp only [Finset.prod_insert ha]; exact
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma cd_det {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ} (hM : ContDiff ℝ 1 M) :
    ContDiff ℝ 1 (fun t ↦ (M t).det) := by
  simp only [Matrix.det_apply']; exact ContDiff.sum fun σ _ ↦
    contDiff_const.mul (cd_prod Finset.univ fun i _ ↦ cd_mat.mp hM (σ i) i)
private lemma cd_adj {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ} (hM : ContDiff ℝ 1 M) :
    ContDiff ℝ 1 (fun t ↦ (M t).adjugate) := cd_mat.mpr fun i j ↦ by
  simp only [Matrix.adjugate_apply]; refine cd_det (cd_mat.mpr fun r c ↦ ?_)
  by_cases hr : r = j <;> simp [hr, contDiff_const, cd_mat.mp hM r c]
private lemma isUnit_zero_det {n : ℕ} :
    IsUnit ((0 : Matrix (Fin 0) (Fin n) ℝ) * (0 : Matrix (Fin 0) (Fin n) ℝ)ᵀ).det := by
  rw [Subsingleton.elim ((0 : Matrix (Fin 0) (Fin n) ℝ) * (0 : Matrix (Fin 0) (Fin n) ℝ)ᵀ) 1,
    Matrix.det_one]; exact isUnit_one
private noncomputable def bump (a b t : ℝ) : ℝ := expNegInvGlue (t - a) * expNegInvGlue (b - t)

private lemma fundamental_lemma_constrained_cutoff {m n : ℕ} {t₀ tf : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {q E : ℝ → Fin n → ℝ} {μ : ℝ → ℝ}
    (ht : t₀ < tf) (hA : ContDiff ℝ 1 A) (hq : ContDiff ℝ 1 q)
    (hrank : ∀ t ∈ Icc t₀ tf, IsUnit (A (q t) * (A (q t))ᵀ).det)
    (hμ_cont : ContinuousOn μ (Icc t₀ tf)) (hμ_pos : ∀ t ∈ Icc t₀ tf, 0 < μ t)
    (hE : ContinuousOn E (Icc t₀ tf))
    (hstat : ∀ (a b : ℝ) (η : ℝ → Fin n → ℝ), t₀ < a → b < tf → ContDiff ℝ 1 η →
      (∀ u ≤ a, η u = 0) → (∀ u, b ≤ u → η u = 0) →
      (∀ t ∈ Icc t₀ tf, (A (q t)).mulVec (η t) = 0) →
      ∫ t in t₀..tf, μ t * ∑ i : Fin n, E t i * η t i = 0) :
    ∀ t ∈ Icc t₀ tf, ∃ lam : Fin m → ℝ, ∀ i : Fin n, E t i = ∑ j : Fin m, lam j * A (q t) j i := by
  intro t₁ ht₁; by_contra hn; let M := fun t ↦ A (q t) * (A (q t))ᵀ
  let Q := fun t ↦ (M t).det • (1 : Matrix (Fin n) (Fin n) ℝ) -
    (A (q t))ᵀ * (M t).adjugate * A (q t)
  have hQp : ∀ t ∈ Icc t₀ tf, Q t = (M t).det • constraintProjector A (q t) := fun t hm ↦ by
    have hu := hrank t hm; dsimp [Q, constraintProjector, M]
    rw [Matrix.nonsing_inv_apply _ hu, smul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      IsUnit.mul_val_inv hu, one_smul]
  have hQE1 : (Q t₁).mulVec (E t₁) ≠ 0 := fun hz0 ↦ hn <|
    (constraintProjector_mulVec_eq_zero_iff A (q t₁) (hrank t₁ ht₁) (E t₁)).mp <|
      (smul_eq_zero.mp (by rwa [hQp t₁ ht₁, Matrix.smul_mulVec] at hz0)).resolve_left
        (hrank t₁ ht₁).ne_zero
  have hAq : ContDiff ℝ 1 (fun t ↦ A (q t)) := hA.comp hq
  have hAqT : ContDiff ℝ 1 (fun t ↦ (A (q t))ᵀ) := cd_mat.mpr fun r c ↦ cd_mat.mp hAq c r
  have hQ_cd : ContDiff ℝ 1 Q := ((cd_det (cd_mmul hAq hAqT)).smul contDiff_const).sub
    (cd_mmul (cd_mmul hAqT (cd_adj (cd_mmul hAq hAqT))) hAq)
  have hQE_c : ContinuousOn (fun t ↦ (Q t).mulVec (E t)) (Icc t₀ tf) := continuousOn_pi.mpr
    fun i ↦ contOn_sum Finset.univ fun k _ ↦
      (cd_mat.mp hQ_cd i k).continuous.continuousOn.mul (continuousOn_pi.mp hE k)
  have ⟨ts, hts, hQEs⟩ : ∃ ts ∈ Ioo t₀ tf, (Q ts).mulVec (E ts) ≠ 0 := by
    by_contra! hall0
    have hcl : (𝓝[Ioo t₀ tf] t₁).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo ht.ne]; exact ht₁)
    exact hQE1 (tendsto_nhds_unique ((hQE_c t₁ ht₁).mono Ioo_subset_Icc_self)
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t hm ↦ (hall0 t hm).symm)))
  have htS : ts ∈ Icc t₀ tf := Ioo_subset_Icc_self hts
  let w := (Q ts).mulVec (E ts); let v : ℝ → Vec n := fun t ↦ (Q t).mulVec w
  have hv_cd : ContDiff ℝ 1 v := contDiff_pi.mpr fun i ↦
    ContDiff.sum (s := Finset.univ) fun k _ ↦ (cd_mat.mp hQ_cd i k).mul contDiff_const
  let g : ℝ → ℝ := fun t ↦ μ t * ∑ i : Fin n, E t i * v t i
  have hg_cont : ContinuousOn g (Icc t₀ tf) := hμ_cont.mul <| contOn_sum Finset.univ fun i _ ↦
    (continuousOn_pi.mp hE i).mul (contDiff_pi.mp hv_cd i).continuous.continuousOn
  have hg_pos : 0 < g ts := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hQEs
    have hQT : (Q ts)ᵀ = Q ts := by
      rw [hQp ts htS, Matrix.transpose_smul, constraintProjector_transpose]
    have hdot : ∑ i : Fin n, E ts i * v ts i = ∑ i : Fin n, (w i) ^ 2 := by
      change dotProduct (E ts) ((Q ts).mulVec w) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQT]; simp [w, dotProduct, sq]
    exact mul_pos (hμ_pos ts htS) (hdot ▸ Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩)
  rcases Metric.eventually_nhds_iff.mp ((hg_cont.continuousAt
    (Icc_mem_nhds hts.1 hts.2)).eventually (Ioi_mem_nhds hg_pos)) with ⟨δ₀, hδ₀_pos, hδ₀⟩
  let δ : ℝ := min (δ₀ / 2) (min ((ts - t₀) / 2) ((tf - ts) / 2))
  let a := ts - δ; let b := ts + δ
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos)
    (lt_min (half_pos (sub_pos.mpr hts.1)) (half_pos (sub_pos.mpr hts.2)))
  have hbmp_cd : ContDiff ℝ 1 (bump a b) := by unfold bump; fun_prop
  let η : ℝ → Vec n := fun t ↦ bump a b t • v t
  have hδ_l : δ ≤ (ts - t₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_r : δ ≤ (tf - ts) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hzero_int := hstat a b η (by dsimp [a]; linarith [hts.1]) (by dsimp [b]; linarith [hts.2])
    (hbmp_cd.smul hv_cd)
    (fun u hu ↦ by simp [η, bump, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hu)])
    (fun u hu ↦ by simp [η, bump, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hu)])
    fun t hm ↦ by dsimp [η, v]; rw [hQp t hm, Matrix.mulVec_smul, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_constraintProjector A (q t) (hrank t hm),
      Matrix.zero_mulVec, smul_zero, smul_zero]
  have hcongr : ∫ t in t₀..tf, μ t * ∑ i, E t i * η t i = ∫ t in t₀..tf, bump a b t * g t :=
    integral_congr fun t _ ↦ by
      dsimp [η, g]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpos_int : 0 < ∫ t in t₀..tf, bump a b t * g t :=
    integral_pos ht (hbmp_cd.continuous.continuousOn.mul hg_cont)
      (fun t _ ↦ by
        rcases le_or_gt t a with hta | hat
        · simp [bump, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hta)]
        rcases le_or_gt b t with hbt | htb
        · simp [bump, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hbt)]
        exact mul_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
          (hδ₀ (by rw [Real.dist_eq, abs_lt]; have : δ ≤ δ₀ / 2 := min_le_left _ _
                   dsimp [a, b] at hat htb; constructor <;> linarith)).le)
      ⟨ts, htS, mul_pos (mul_pos (expNegInvGlue.pos_of_pos (by dsimp [a]; linarith))
        (expNegInvGlue.pos_of_pos (by dsimp [b]; linarith))) hg_pos⟩
  linarith

private lemma exists_fixedEndpointVariation_of_cutoff {n : ℕ} {t₀ tf a b : ℝ}
    {q η : ℝ → Fin n → ℝ} (hq : ContDiff ℝ 2 q) (ht₀a : t₀ < a) (hbtf : b < tf)
    (hη : ContDiff ℝ 1 η) (ha : ∀ u ≤ a, η u = 0) (hb : ∀ u, b ≤ u → η u = 0) :
    ∃ Q : ℝ → ℝ → Fin n → ℝ, Q 0 = q ∧
      TauCeti.Manifold.IsFixedEndpointVariation 𝓘(ℝ, Fin n → ℝ) 2 Q t₀ tf ∧
      ∀ t, (TauCeti.Manifold.variationField 𝓘(ℝ, Fin n → ℝ) Q t : Fin n → ℝ) = η t := by
  let P : Fin n → ℝ → ℝ := fun i x ↦ ∫ u in t₀..x, η u i
  have hP_hd : ∀ i x, HasDerivAt (P i) (η x i) x :=
    fun i x ↦ hd_prim (contDiff_pi.mp hη i).continuous t₀ x
  have hP_cd : ∀ i, ContDiff ℝ 2 (P i) := fun i ↦ (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun x ↦ (hP_hd i x).differentiableAt, by simp,
      (funext fun x ↦ (hP_hd i x).deriv) ▸ contDiff_pi.mp hη i⟩
  let Q : ℝ → ℝ → Fin n → ℝ := fun s t i ↦ q t i + P i (t + s) - P i t
  have hQ_cd : ContDiff ℝ 2 (Function.uncurry Q) := contDiff_pi.mpr fun i ↦
    (((contDiff_pi.mp hq i).comp contDiff_snd).add
      ((hP_cd i).comp (contDiff_snd.add contDiff_fst))).sub ((hP_cd i).comp contDiff_snd)
  refine ⟨Q, by funext t; ext i; simp [Q], ⟨fun t _ ↦
    contMDiffAt_iff_contDiffAt.mpr hQ_cd.contDiffAt, ?_, ?_⟩, fun t ↦ ?_⟩
  · filter_upwards [Iio_mem_nhds (sub_pos.mpr ht₀a)] with s hs
    ext i; dsimp [Q, P]; rw [add_zero, integral_same]
    have h0 : ∫ u in t₀..(t₀ + s), η u i = 0 := by
      rw [integral_congr (g := fun _ ↦ 0) fun u hu ↦ ?_, integral_zero]
      have hub : u ≤ a := hu.2.trans (max_le ht₀a.le (by rw [mem_Iio] at hs; linarith))
      exact congr_fun (ha u hub) i
    rw [h0]
  · filter_upwards [Ioi_mem_nhds (sub_neg.mpr hbtf)] with s hs
    ext i; dsimp [Q]; rw [add_zero]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((contDiff_pi.mp hη i).continuous.intervalIntegrable t₀ tf)
      ((contDiff_pi.mp hη i).continuous.intervalIntegrable tf (tf + s))
    have h0 : ∫ u in tf..(tf + s), η u i = 0 := by
      rw [integral_congr (g := fun _ ↦ 0) fun u hu ↦ ?_, integral_zero]
      have hlb : b ≤ u := (le_min hbtf.le (by rw [mem_Ioi] at hs; linarith)).trans hu.1
      exact congr_fun (hb u hlb) i
    dsimp [P]; linarith
  · rw [TauCeti.Manifold.variationField_apply, TauCeti.Manifold.curveVelocity_eq_deriv]
    change deriv (fun s ↦ Q s t) 0 = η t
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    have hp : HasDerivAt (fun s : ℝ ↦ P i (t + s)) (η t i) 0 := by
      have hc := (hP_hd i (t + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t)
      rwa [add_zero, mul_one] at hc
    simpa [Q] using ((hasDerivAt_const (0 : ℝ) (q t i)).add hp).sub_const (P i t)

/-- Constrained Fundamental Lemma of the Calculus of Variations on $[t_0, t_f]$. -/
theorem fundamental_lemma_constrained_calc_var_iff {m n : ℕ} {t₀ tf : ℝ}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {q E : ℝ → Fin n → ℝ} {μ : ℝ → ℝ}
    (ht : t₀ < tf) (hA : ContDiff ℝ 1 A) (hq : ContDiff ℝ 1 q)
    (hrank : ∀ t ∈ Icc t₀ tf, IsUnit (A (q t) * (A (q t))ᵀ).det)
    (hμ_cont : ContinuousOn μ (Icc t₀ tf)) (hμ_pos : ∀ t ∈ Icc t₀ tf, 0 < μ t)
    (hE : ContinuousOn E (Icc t₀ tf)) :
    (∀ η : ℝ → Fin n → ℝ, IsFixedEndpointPathVariation t₀ tf η →
      (∀ t ∈ Icc t₀ tf, (A (q t)).mulVec (η t) = 0) →
      ∫ t in t₀..tf, μ t * ∑ i : Fin n, E t i * η t i = 0) ↔
    ∀ t ∈ Icc t₀ tf, ∃ lam : Fin m → ℝ, ∀ i : Fin n, E t i = ∑ j : Fin m, lam j * A (q t) j i := by
  refine ⟨fun hstat ↦ fundamental_lemma_constrained_cutoff ht hA hq hrank hμ_cont hμ_pos hE
    fun a b η ht₀a hbtf hη ha hb hker ↦
      hstat η ⟨hη, ha t₀ ht₀a.le, hb tf hbtf.le⟩ hker, fun hlam η _ hη_ker ↦ ?_⟩
  rw [integral_congr (g := fun _ ↦ 0) fun t ht_mem ↦ ?_, integral_zero]
  rw [uIcc_of_le ht.le] at ht_mem; rcases hlam t ht_mem with ⟨lam, hEt⟩
  have hsum0 : ∑ i : Fin n, E t i * η t i = ∑ j : Fin m, lam j * ((A (q t)).mulVec (η t) j) := by
    simp only [hEt, Finset.sum_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp [hsum0, hη_ker t ht_mem]

/-- Unconstrained Fundamental Lemma of the Calculus of Variations on $[t_0, t_f]$ ($t_0 < t_f$). -/
theorem fundamental_lemma_calc_var_iff {n : ℕ} {t₀ tf : ℝ} {E : ℝ → Fin n → ℝ} {μ : ℝ → ℝ}
    (ht : t₀ < tf) (hμ_cont : ContinuousOn μ (Icc t₀ tf))
    (hμ_pos : ∀ t ∈ Icc t₀ tf, 0 < μ t) (hE : ContinuousOn E (Icc t₀ tf)) :
    (∀ η : ℝ → Fin n → ℝ, IsFixedEndpointPathVariation t₀ tf η →
      ∫ t in t₀..tf, μ t * ∑ i : Fin n, E t i * η t i = 0) ↔
    ∀ t ∈ Icc t₀ tf, ∀ i : Fin n, E t i = 0 := by
  have hiff := fundamental_lemma_constrained_calc_var_iff
    (A := fun _ : Fin n → ℝ ↦ (0 : Matrix (Fin 0) (Fin n) ℝ)) (q := fun _ ↦ 0) ht
    contDiff_const contDiff_const (fun _ _ ↦ isUnit_zero_det) hμ_cont hμ_pos hE
  refine ⟨fun h t hm i ↦ ?_, fun h η hη ↦ hiff.mpr
    (fun t hm ↦ ⟨Fin.elim0, fun i ↦ by simp [h t hm i]⟩) η hη fun _ _ ↦ Subsingleton.elim _ _⟩
  rcases hiff.mp (fun η hη _ ↦ h η hη) t hm with ⟨_, hlam⟩; simpa using hlam i

/-! ### Continuous Herglotz IVP, Banach-Space IFT, and Integrating-Factor First Variation -/

private lemma fderiv_single_eq_deriv_update {n : ℕ} {f : (Fin n → ℝ) → ℝ} {q : Fin n → ℝ}
    (i : Fin n) (hf : DifferentiableAt ℝ f q) :
    fderiv ℝ f q (Pi.single i 1) = deriv (fun x ↦ f (Function.update q i x)) (q i) := by
  have hupd : HasDerivAt (fun x : ℝ ↦ Function.update q i x) (Pi.single i 1) (q i) := by
    rw [show (fun x : ℝ ↦ Function.update q i x) =
        fun x : ℝ ↦ q + (x - q i) • (Pi.single i (1 : ℝ) : Fin n → ℝ) by
      funext x; ext k; by_cases hk : k = i <;> simp [Function.update, hk]]
    simpa using (((hasDerivAt_id (q i)).sub_const (q i)).smul_const
      (Pi.single i (1 : ℝ) : Fin n → ℝ)).const_add q
  have hf' : HasFDerivAt f (fderiv ℝ f q) (Function.update q i (q i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (q i) hupd).deriv.symm

/-- Partial derivative $\partial L_c / \partial q_i$ of a contact-type Lagrangian. -/
noncomputable def contactDq {n : ℕ} (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ)
    (q v : Fin n → ℝ) (z : ℝ) (i : Fin n) : ℝ := fderiv ℝ (fun x ↦ Lc ((x, v), z)) q (Pi.single i 1)

/-- Partial derivative $\partial L_c / \partial \dot{q}_i$ of a contact-type Lagrangian. -/
noncomputable def contactDv {n : ℕ} (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ)
    (q v : Fin n → ℝ) (z : ℝ) (i : Fin n) : ℝ := fderiv ℝ (fun y ↦ Lc ((q, y), z)) v (Pi.single i 1)

/-- Action partial derivative $\partial L_c / \partial z$ of a contact-type Lagrangian. -/
noncomputable def contactDz {n : ℕ} (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ)
    (q v : Fin n → ℝ) (z : ℝ) : ℝ := deriv (fun w ↦ Lc ((q, v), w)) z

lemma contactDz_def {n : ℕ} (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ)
    (q v : Fin n → ℝ) (z : ℝ) :
    contactDz Lc q v z = deriv (fun w ↦ Lc ((q, v), w)) z := rfl

/-- Coordinate `Function.update` evaluation of `contactDq` at any differentiable jet. -/
theorem contactDq_eq_deriv_update {n : ℕ} {Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ}
    {q v : Fin n → ℝ} {z : ℝ} (i : Fin n) (hLc : DifferentiableAt ℝ Lc ((q, v), z)) :
    contactDq Lc q v z i = deriv (fun x ↦ Lc ((Function.update q i x, v), z)) (q i) :=
  fderiv_single_eq_deriv_update i (hLc.comp q
    ((differentiableAt_id.prodMk (differentiableAt_const v)).prodMk (differentiableAt_const z)))

/-- Coordinate `Function.update` evaluation of `contactDv` at any differentiable jet. -/
theorem contactDv_eq_deriv_update {n : ℕ} {Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ}
    {q v : Fin n → ℝ} {z : ℝ} (i : Fin n) (hLc : DifferentiableAt ℝ Lc ((q, v), z)) :
    contactDv Lc q v z i = deriv (fun y ↦ Lc ((q, Function.update v i y), z)) (v i) :=
  fderiv_single_eq_deriv_update i (hLc.comp v
    (((differentiableAt_const q).prodMk differentiableAt_id).prodMk (differentiableAt_const z)))

/-- Integral form $z(t) = z_0 + \int_{t_0}^t L_c(\xi(\tau), \dot{\xi}(\tau), z(\tau))\,d\tau$. -/
def IsContinuousHerglotzAction {n : ℕ} (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ)
    (t₀ tf z₀ : ℝ) (ξ : ℝ → Fin n → ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc t₀ tf) ∧ ∀ t ∈ Icc t₀ tf, z t = z₀ + ∫ τ in t₀..t, Lc ((ξ τ, deriv ξ τ), z τ)

/-- Differential IVP form $\dot{z}(t) = L_c(\xi(t), \dot{\xi}(t), z(t))$, $z(t_0) = z_0$. -/
def IsContinuousHerglotzIVP {n : ℕ} (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ)
    (t₀ tf z₀ : ℝ) (ξ : ℝ → Fin n → ℝ) (z : ℝ → ℝ) : Prop :=
  z t₀ = z₀ ∧ ∀ t ∈ Icc t₀ tf, HasDerivWithinAt z (Lc ((ξ t, deriv ξ t), z t)) (Icc t₀ tf) t

/-- Equivalence between integral and differential IVP forms of the continuous Herglotz action. -/
theorem isContinuousHerglotzAction_iff_ivp {n : ℕ} {Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ}
    {t₀ tf z₀ : ℝ} {ξ : ℝ → Fin n → ℝ} {z : ℝ → ℝ}
    (ht : t₀ ≤ tf) (hLc : Continuous Lc) (hξ : ContDiff ℝ 1 ξ) :
    IsContinuousHerglotzAction Lc t₀ tf z₀ ξ z ↔ IsContinuousHerglotzIVP Lc t₀ tf z₀ ξ z := by
  have hξ_c := hξ.continuous.prodMk (c0_deriv hξ)
  constructor
  · rintro ⟨hz_c, hz_eq⟩; refine ⟨by simpa using hz_eq t₀ ⟨le_rfl, ht⟩, fun t ht_m ↦ ?_⟩
    let zC : C(Icc t₀ tf, ℝ) := ⟨(Icc t₀ tf).domRestrict z, hz_c.domRestrict⟩
    let g : ℝ → ℝ := fun τ ↦ Lc ((ξ τ, deriv ξ τ), zC (projIcc t₀ tf ht τ))
    have hd : HasDerivWithinAt (fun u ↦ z₀ + ∫ τ in t₀..u, g τ) (g t) (Icc t₀ tf) t :=
      ((hd_prim (hLc.comp (hξ_c.prodMk (zC.continuous.comp continuous_projIcc))) t₀ t).const_add
        z₀).hasDerivWithinAt
    have hcu : ∀ u ∈ Icc t₀ tf, z u = z₀ + ∫ τ in t₀..u, g τ := fun u hu ↦ by
      rw [hz_eq u hu]; congr 1; refine integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hu.1] at hτ; dsimp [g, zC]; rw [projIcc_of_mem ht ⟨hτ.1, hτ.2.trans hu.2⟩]
    have hgt : g t = Lc ((ξ t, deriv ξ t), z t) := by dsimp [g, zC]; rw [projIcc_of_mem ht ht_m]
    exact (hgt ▸ hd).congr hcu (hcu t ht_m)
  · rintro ⟨hz0, hderiv⟩; have hz_c : ContinuousOn z (Icc t₀ tf) := fun t hm ↦
      (hderiv t hm).continuousWithinAt
    refine ⟨hz_c, fun t hm ↦ ?_⟩; have hsub : Icc t₀ t ⊆ Icc t₀ tf := Icc_subset_Icc_right hm.2
    have hftc := integral_eq_sub_of_hasDerivAt_of_le hm.1 (hz_c.mono hsub)
      (fun x hx ↦ (hderiv x ⟨hx.1.le, hx.2.le.trans hm.2⟩).hasDerivAt
        (Icc_mem_nhds hx.1 (lt_of_lt_of_le hx.2 hm.2)))
      (((hLc.comp_continuousOn (hξ_c.continuousOn.prodMk hz_c)).mono hsub
        ).intervalIntegrable_of_Icc hm.1)
    rw [hz0] at hftc; linarith

/-- Uniqueness of solutions to the continuous Herglotz action equation on $[t_0, t_f]$. -/
theorem eqOn_of_isContinuousHerglotzAction {n : ℕ} {Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ}
    {t₀ tf z₀ : ℝ} {ξ : ℝ → Fin n → ℝ} {z₁ z₂ : ℝ → ℝ} (ht : t₀ ≤ tf) (hLc : ContDiff ℝ 1 Lc)
    (hξ : ContDiff ℝ 1 ξ) (hz₁ : IsContinuousHerglotzAction Lc t₀ tf z₀ ξ z₁)
    (hz₂ : IsContinuousHerglotzAction Lc t₀ tf z₀ ξ z₂) : EqOn z₁ z₂ (Icc t₀ tf) := by
  have hξ_c : Continuous (fun τ ↦ (ξ τ, deriv ξ τ)) := hξ.continuous.prodMk (c0_deriv hξ)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₀ tf) hξ_c.continuousOn
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hz₁.1
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hz₂.1
  let R : ℝ := max M₀ 0 + max M₁ 0 + max M₂ 0
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : Jet n) R).exists_bound_of_continuousOn
    (contDiff_one_iff_fderiv.mp hLc).2.continuousOn
  have hball : ∀ {w : ℝ → ℝ}, (∀ τ ∈ Icc t₀ tf, ‖w τ‖ ≤ max M₁ 0 + max M₂ 0) →
      ∀ τ ∈ Icc t₀ tf, ((ξ τ, deriv ξ τ), w τ) ∈ Metric.closedBall 0 R := fun hw τ hτ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ((hM₀ τ hτ).trans ?_) ((hw τ hτ).trans ?_) <;> dsimp [R]
    · linarith [le_max_left M₀ 0, le_max_right M₁ 0, le_max_right M₂ 0]
    · linarith [le_max_right M₀ 0]
  have hivp₁ := (isContinuousHerglotzAction_iff_ivp ht hLc.continuous hξ).mp hz₁
  have hivp₂ := (isContinuousHerglotzAction_iff_ivp ht hLc.continuous hξ).mp hz₂
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := t₀) (b := tf)
    (K := max K₀ 0) (f := fun t ↦ z₁ t - z₂ t)
    (f' := fun t ↦ Lc ((ξ t, deriv ξ t), z₁ t) - Lc ((ξ t, deriv ξ t), z₂ t)) (hz₁.1.sub hz₂.1)
    (fun t ht_m ↦ ((hivp₁.2 t ⟨ht_m.1, ht_m.2.le⟩).sub
      (hivp₂.2 t ⟨ht_m.1, ht_m.2.le⟩)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht_m.2) (Icc_subset_Icc_left ht_m.1)))
    (by simp [hivp₁.1, hivp₂.1]) fun τ hτ ↦ by
      have hτm : τ ∈ Icc t₀ tf := ⟨hτ.1, hτ.2.le⟩
      have hb2 := hball (fun s hs ↦ (hM₂ s hs).trans
        (by linarith [le_max_left M₂ 0, le_max_right M₁ 0])) τ hτm
      have hb1 := hball (fun s hs ↦ (hM₁ s hs).trans
        (by linarith [le_max_left M₁ 0, le_max_right M₂ 0])) τ hτm
      simpa [Prod.norm_def, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) (C := max K₀ 0) (s := Metric.closedBall 0 R)
        (fun w _ ↦ hLc.differentiable one_ne_zero w)
        (fun w hw ↦ (hK₀ w hw).trans (le_max_left K₀ 0)) (convex_closedBall 0 R) hb2 hb1
  exact fun t hm ↦ sub_eq_zero.mp (hzero t hm)

private lemma cd2_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (R : ℝ) :
    ∃ K ≥ 0, ∀ x₀ ∈ Metric.closedBall (0 : E) R, ∀ x ∈ Metric.closedBall (0 : E) R,
      ∀ y ∈ Metric.closedBall (0 : E) R,
        ‖f y - f x - fderiv ℝ f x₀ (y - x)‖ ≤ K * (‖x - x₀‖ + ‖y - x₀‖) * ‖y - x‖ := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := cd1_fd hf
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (contDiff_one_iff_fderiv.mp hf1).2.continuousOn
  refine ⟨max K₀ 0, le_max_right _ _, fun x₀ hx₀ x hx y hy ↦ ?_⟩
  have hseg := (convex_closedBall (0 : E) R).segment_subset hx hy
  have hseg0 : segment ℝ x y ⊆ Metric.closedBall x₀ (‖x - x₀‖ + ‖y - x₀‖) :=
    (convex_closedBall x₀ _).segment_subset
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_add_of_nonneg_right (norm_nonneg _))
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_add_of_nonneg_left (norm_nonneg _))
  simpa [mul_assoc] using Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (s := segment ℝ x y)
    (fun z _ ↦ hf.differentiable two_ne_zero z) (fun z hz ↦
      (Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := max K₀ 0)
        (s := Metric.closedBall (0 : E) R) (fun w _ ↦ hf1.differentiable one_ne_zero w)
        (fun w hw ↦ (hK₀ w hw).trans (le_max_left K₀ 0)) (convex_closedBall (0 : E) R) hx₀
        (hseg hz)).trans (mul_le_mul_of_nonneg_left
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hseg0 hz) (le_max_right K₀ 0)))
    (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
private lemma cDq_fd {n : ℕ} {Lc : Jet n → ℝ} {q v : Vec n} {z : ℝ}
    (hLc : DifferentiableAt ℝ Lc ((q, v), z)) (i : Fin n) :
    contactDq Lc q v z i = fderiv ℝ Lc ((q, v), z) ((Pi.single i 1, 0), 0) := by
  have hin : HasFDerivAt (fun x ↦ ((x, v), z)) (((ContinuousLinearMap.id ℝ _).prod 0).prod 0) q :=
    ((hasFDerivAt_id q).prodMk (hasFDerivAt_const v q)).prodMk (hasFDerivAt_const z q)
  exact congrArg (fun T : Vec n →L[ℝ] ℝ ↦ T (Pi.single i 1)) (hLc.hasFDerivAt.comp q hin).fderiv
private lemma cDv_fd {n : ℕ} {Lc : Jet n → ℝ} {q v : Vec n} {z : ℝ}
    (hLc : DifferentiableAt ℝ Lc ((q, v), z)) (i : Fin n) :
    contactDv Lc q v z i = fderiv ℝ Lc ((q, v), z) ((0, Pi.single i 1), 0) := by
  have hin : HasFDerivAt (fun y ↦ ((q, y), z)) (((0 : _ →L[ℝ] _).prod (.id ℝ _)).prod 0) v :=
    ((hasFDerivAt_const q v).prodMk (hasFDerivAt_id v)).prodMk (hasFDerivAt_const z v)
  exact congrArg (fun T : Vec n →L[ℝ] ℝ ↦ T (Pi.single i 1)) (hLc.hasFDerivAt.comp v hin).fderiv
private lemma cDz_fd {n : ℕ} {Lc : Jet n → ℝ} {q v : Vec n} {z : ℝ}
    (hLc : DifferentiableAt ℝ Lc ((q, v), z)) :
    contactDz Lc q v z = fderiv ℝ Lc ((q, v), z) ((0, 0), 1) :=
  (hLc.hasFDerivAt.comp z ((hasFDerivAt_const (q, v) z).prodMk (hasFDerivAt_id z))).hasDerivAt.deriv
private lemma fd_contact {n : ℕ} {Lc : Jet n → ℝ} {q v : Vec n} {z : ℝ}
    (hLc : DifferentiableAt ℝ Lc ((q, v), z)) (dq dv : Vec n) (dz : ℝ) :
    fderiv ℝ Lc ((q, v), z) ((dq, dv), dz) = (∑ i : Fin n, contactDq Lc q v z i * dq i +
      ∑ i : Fin n, contactDv Lc q v z i * dv i) + contactDz Lc q v z * dz := by
  have hdec : ((dq, dv), dz) = ((∑ i, dq i • ((Pi.single i (1 : ℝ), (0 : Vec n)), (0 : ℝ))) +
      (∑ i, dv i • (((0 : Vec n), Pi.single i (1 : ℝ)), (0 : ℝ)))) +
      dz • (((0 : Vec n), (0 : Vec n)), (1 : ℝ)) :=
    Prod.ext (Prod.ext (by ext i; simp [Prod.fst_sum, Pi.single_apply])
      (by ext i; simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply])) (by simp [Prod.snd_sum])
  conv_lhs => rw [hdec]
  rw [map_add, map_add, map_sum, map_sum, map_smul, smul_eq_mul, ← cDz_fd hLc, mul_comm dz]
  congr 2 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [map_smul, smul_eq_mul, ← cDq_fd hLc i, mul_comm]
  · rw [map_smul, smul_eq_mul, ← cDv_fd hLc i, mul_comm]
private lemma cd_cDv {n : ℕ} {Lc : Jet n → ℝ} {q : ℝ → Vec n} {z : ℝ → ℝ}
    (hLc : ContDiff ℝ 2 Lc) (hq : ContDiff ℝ 2 q) (hz : ContDiff ℝ 1 z) (i : Fin n) :
    ContDiff ℝ 1 (fun t ↦ contactDv Lc (q t) (deriv q t) (z t) i) := by
  rw [funext fun t ↦ cDv_fd (hLc.differentiable two_ne_zero _) i]
  exact (ContinuousLinearMap.apply ℝ ℝ (((0 : Vec n), Pi.single i (1 : ℝ)), (0 : ℝ))).contDiff.comp
    ((cd1_fd hLc).comp (((hq.of_le one_le_two).prodMk
      ((contDiff_succ_iff_deriv.mp (hq : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) q)).2.2)).prodMk hz))
private lemma cont_cfd {n : ℕ} {Lc : Jet n → ℝ} {q : ℝ → Vec n} {z : ℝ → ℝ}
    (hLc : ContDiff ℝ 2 Lc) (hq : ContDiff ℝ 1 q) (hz : Continuous z) (v₀ : Jet n) :
    Continuous (fun t ↦ fderiv ℝ Lc ((q t, deriv q t), z t) v₀) :=
  (ContinuousLinearMap.apply ℝ ℝ v₀).continuous.comp
    ((cd1_fd hLc).continuous.comp ((hq.continuous.prodMk (c0_deriv hq)).prodMk hz))
private lemma cont_cDq {n : ℕ} {Lc : Jet n → ℝ} {q : ℝ → Vec n} {z : ℝ → ℝ}
    (hLc : ContDiff ℝ 2 Lc) (hq : ContDiff ℝ 1 q) (hz : Continuous z) (i : Fin n) :
    Continuous (fun t ↦ contactDq Lc (q t) (deriv q t) (z t) i) := by
  rw [funext fun t ↦ cDq_fd (hLc.differentiable two_ne_zero _) i]
  exact cont_cfd hLc hq hz ((Pi.single i 1, 0), 0)
private lemma cont_cDv {n : ℕ} {Lc : Jet n → ℝ} {q : ℝ → Vec n} {z : ℝ → ℝ}
    (hLc : ContDiff ℝ 2 Lc) (hq : ContDiff ℝ 1 q) (hz : Continuous z) (i : Fin n) :
    Continuous (fun t ↦ contactDv Lc (q t) (deriv q t) (z t) i) := by
  rw [funext fun t ↦ cDv_fd (hLc.differentiable two_ne_zero _) i]
  exact cont_cfd hLc hq hz ((0, Pi.single i 1), 0)
private lemma cont_cDz {n : ℕ} {Lc : Jet n → ℝ} {q : ℝ → Vec n} {z : ℝ → ℝ}
    (hLc : ContDiff ℝ 2 Lc) (hq : ContDiff ℝ 1 q) (hz : Continuous z) :
    Continuous (fun t ↦ contactDz Lc (q t) (deriv q t) (z t)) := by
  rw [funext fun t ↦ cDz_fd (hLc.differentiable two_ne_zero _)]
  exact cont_cfd hLc hq hz ((0, 0), 1)

/-- Differentiable one-parameter family of Herglotz action curves $z_s$ along $q + s \eta$. -/
def IsPerturbedHerglotzFamily {n : ℕ} (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ)
    (t₀ tf z₀ : ℝ) (q : ℝ → Fin n → ℝ) (z : ℝ → ℝ) (η : ℝ → Fin n → ℝ) (zFam : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc t₀ tf, zFam 0 t = z t) ∧
    (∀ᶠ s in 𝓝 0, IsContinuousHerglotzAction Lc t₀ tf z₀ (fun τ ↦ q τ + s • η τ) (zFam s)) ∧
    ∀ t ∈ Icc t₀ tf, DifferentiableAt ℝ (fun s ↦ zFam s t) 0

private noncomputable def primC (t₀ tf : ℝ) {g : ℝ → ℝ} (hg : Continuous g) : C(Icc t₀ tf, ℝ) :=
  ⟨fun t ↦ ∫ τ in t₀..(t : ℝ), g τ,
    (continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) t₀).comp continuous_subtype_val⟩
private noncomputable def pMul {t₀ tf : ℝ} (hle : t₀ ≤ tf) {k : ℝ → ℝ} (hk : Continuous k) :
    C(Icc t₀ tf, ℝ) →L[ℝ] C(Icc t₀ tf, ℝ) :=
  let π := projIcc t₀ tf hle
  let kC : C(Icc t₀ tf, ℝ) := ⟨(Icc t₀ tf).domRestrict k, hk.continuousOn.domRestrict⟩
  LinearMap.mkContinuous
    { toFun := fun u ↦ primC t₀ tf (g := fun τ ↦ k τ * u (π τ))
        (hk.mul (u.continuous.comp (continuous_projIcc (h := hle))))
      map_add' := fun u v ↦ by
        ext t; simp only [ContinuousMap.add_apply, primC, ContinuousMap.coe_mk]
        rw [show (fun τ ↦ k τ * (u (π τ) + v (π τ))) = fun τ ↦ k τ * u (π τ) + k τ * v (π τ) by
            ext; ring,
          integral_add (f := fun τ ↦ k τ * u (π τ)) (g := fun τ ↦ k τ * v (π τ))
            ((hk.mul (u.continuous.comp (continuous_projIcc (h := hle)))).intervalIntegrable t₀ t)
            ((hk.mul (v.continuous.comp (continuous_projIcc (h := hle)))).intervalIntegrable t₀ t)]
      map_smul' := fun c u ↦ by
        ext t; simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, primC,
          ContinuousMap.coe_mk]
        rw [show (fun τ ↦ k τ * (c * u (π τ))) = fun τ ↦ c * (k τ * u (π τ)) by ext; ring,
          integral_const_mul] }
    (‖kC‖ * (tf - t₀)) fun u ↦ by
      have hC : 0 ≤ ‖kC‖ * (tf - t₀) * ‖u‖ := by have := sub_nonneg.mpr hle; positivity
      refine (ContinuousMap.norm_le _ hC).mpr fun t ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, primC, ContinuousMap.coe_mk]
      refine (norm_integral_le_of_norm_le_const (C := ‖kC‖ * ‖u‖) fun τ hτ ↦ ?_).trans ?_
      · rw [uIoc_of_le t.2.1] at hτ; rw [norm_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm kC ⟨τ, hτ.1.le, hτ.2.trans t.2.2⟩)
          (ContinuousMap.norm_coe_le_norm u _) (norm_nonneg _) (norm_nonneg kC)
      · rw [abs_of_nonneg (sub_nonneg.mpr t.2.1),
          show ‖kC‖ * (tf - t₀) * ‖u‖ = ‖kC‖ * ‖u‖ * (tf - t₀) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith [t.2.2]) (by positivity)
private noncomputable def mLeft {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (φ : C(X, ℝ)) : C(X, ℝ) →L[ℝ] C(X, ℝ) := LinearMap.mkContinuous
  { toFun := fun u ↦ φ * u, map_add' := mul_add φ, map_smul' := fun _ _ ↦ by ext; simp }
  ‖φ‖ (fun u ↦ norm_mul_le φ u)
private noncomputable def vOp {t₀ tf : ℝ} (hle : t₀ ≤ tf) {a : ℝ → ℝ} (ha : Continuous a) :
    C(Icc t₀ tf, ℝ) →L[ℝ] C(Icc t₀ tf, ℝ) := .id ℝ _ - pMul hle ha
private noncomputable def vInv {t₀ tf : ℝ} (hle : t₀ ≤ tf) {a : ℝ → ℝ} (ha : Continuous a) :
    C(Icc t₀ tf, ℝ) →L[ℝ] C(Icc t₀ tf, ℝ) :=
  let hA_c : Continuous (fun τ ↦ ∫ r in t₀..τ, a r) :=
    continuous_primitive (fun x y ↦ ha.intervalIntegrable x y) t₀
  let Eplus : C(Icc t₀ tf, ℝ) :=
    ⟨fun t ↦ Real.exp (∫ r in t₀..(t : ℝ), a r),
      (Real.continuous_exp.comp hA_c).comp continuous_subtype_val⟩
  .id ℝ _ + mLeft Eplus ∘L pMul hle ((Real.continuous_exp.comp hA_c.neg).mul ha)
private lemma vOp_app {t₀ tf : ℝ} (hle : t₀ ≤ tf) {a : ℝ → ℝ} (ha : Continuous a)
    (u : C(Icc t₀ tf, ℝ)) (t : Icc t₀ tf) :
    vOp hle ha u t = u t - ∫ τ in t₀..(t : ℝ), a τ * u (projIcc t₀ tf hle τ) := rfl
private lemma vInv_app {t₀ tf : ℝ} (hle : t₀ ≤ tf) {a : ℝ → ℝ} (ha : Continuous a)
    (g : C(Icc t₀ tf, ℝ)) (t : Icc t₀ tf) : vInv hle ha g t = g t +
      Real.exp (∫ r in t₀..(t : ℝ), a r) * ∫ σ in t₀..(t : ℝ),
        (Real.exp (-(∫ r in t₀..σ, a r)) * a σ) * g (projIcc t₀ tf hle σ) := rfl
private lemma vOp_vInv {t₀ tf : ℝ} (hle : t₀ ≤ tf) {a : ℝ → ℝ} (ha : Continuous a) :
    (vOp hle ha).comp (vInv hle ha) = .id ℝ C(Icc t₀ tf, ℝ) := by
  ext g t; let A : ℝ → ℝ := fun τ ↦ ∫ r in t₀..τ, a r; have hA_d : ∀ τ, HasDerivAt A (a τ) τ :=
    hd_prim ha t₀
  have hA_c : Continuous A := continuous_iff_continuousAt.mpr fun τ ↦ (hA_d τ).continuousAt
  let gext : ℝ → ℝ := fun σ ↦ g (projIcc t₀ tf hle σ)
  have hgext_c : Continuous gext := g.continuous.comp continuous_projIcc
  let J : ℝ → ℝ := fun τ ↦ ∫ σ in t₀..τ, Real.exp (-A σ) * a σ * gext σ
  have hJ_d : ∀ τ, HasDerivAt J (Real.exp (-A τ) * a τ * gext τ) τ :=
    hd_prim (((Real.continuous_exp.comp hA_c.neg).mul ha).mul hgext_c) t₀
  let W := fun τ ↦ Real.exp (A τ) * J τ
  have hW_d : ∀ τ, HasDerivAt W (a τ * (gext τ + W τ)) τ := fun τ ↦ by
    convert (hA_d τ).exp.fun_mul (hJ_d τ) using 1; dsimp [W]
    have hcan : Real.exp (A τ) * Real.exp (-A τ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination a τ * gext τ * hcan.symm
  have hW_ftc : W t = ∫ τ in t₀..(t : ℝ), a τ * (gext τ + W τ) := by
    have h := integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hW_d τ) ((ha.mul (hgext_c.add
      ((Real.continuous_exp.comp hA_c).mul (continuous_iff_continuousAt.mpr fun τ ↦
        (hJ_d τ).continuousAt)))).intervalIntegrable t₀ t)
    have hW0 : W t₀ = 0 := by simp [W, J]
    linarith
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, vOp_app,
    show ∫ τ in t₀..(t : ℝ), a τ * vInv hle ha g (projIcc t₀ tf hle τ) = W t from
      hW_ftc ▸ integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le t.2.1] at hτ; rw [vInv_app]; dsimp [gext, W, J, A]
        rw [projIcc_of_mem hle ⟨hτ.1, hτ.2.trans t.2.2⟩], vInv_app]; dsimp [W, J, A, gext]; ring
private lemma vInv_vOp {t₀ tf : ℝ} (hle : t₀ ≤ tf) {a : ℝ → ℝ} (ha : Continuous a) :
    (vInv hle ha).comp (vOp hle ha) = .id ℝ C(Icc t₀ tf, ℝ) := by
  ext u t; let w : C(Icc t₀ tf, ℝ) := vInv hle ha (vOp hle ha u) - u
  suffices hw : w = 0 by simpa [w, sub_eq_zero] using congr_arg (fun f : C(Icc t₀ tf, ℝ) ↦ f t) hw
  have hTw : vOp hle ha w = 0 := by simpa [w, map_sub] using sub_eq_zero.mpr (congr_arg
    (fun L : _ →L[ℝ] _ ↦ L (vOp hle ha u)) (vOp_vInv hle ha))
  let A : ℝ → ℝ := fun τ ↦ ∫ r in t₀..τ, a r
  let f : ℝ → ℝ := fun τ ↦ ∫ r in t₀..τ, a r * w (projIcc t₀ tf hle r)
  have hf_eq : ∀ (τ : ℝ) (hτ : τ ∈ Icc t₀ tf), w ⟨τ, hτ⟩ = f τ := fun τ hτ ↦ by
    have h0 := congr_arg (fun h : C(Icc t₀ tf, ℝ) ↦ h ⟨τ, hτ⟩) hTw
    rw [vOp_app, ContinuousMap.zero_apply] at h0; dsimp [f]; linarith
  have hA_d : ∀ τ, HasDerivAt A (a τ) τ := hd_prim ha t₀
  have hf_d : ∀ τ, HasDerivAt f (a τ * w (projIcc t₀ tf hle τ)) τ :=
    hd_prim (ha.mul (w.continuous.comp (continuous_projIcc (h := hle)))) t₀
  ext s; have hftc := integral_eq_sub_of_hasDerivAt (a := t₀) (b := (s : ℝ))
    (f := fun τ ↦ Real.exp (-A τ) * f τ) (f' := fun _ ↦ 0) (fun τ hτ ↦ by
      rw [uIcc_of_le s.2.1] at hτ; have hτm : τ ∈ Icc t₀ tf := ⟨hτ.1, hτ.2.trans s.2.2⟩
      convert (hA_d τ).neg.exp.fun_mul (hf_d τ) using 1
      rw [projIcc_of_mem hle hτm, hf_eq τ hτm]; ring) (continuous_const.intervalIntegrable t₀ s)
  simp only [f, integral_same, mul_zero, sub_zero, integral_zero] at hftc
  exact (hf_eq s.1 s.2).trans ((mul_eq_zero.mp hftc.symm).resolve_left (Real.exp_ne_zero _))

private lemma ift_core {n : ℕ} {Lc : Jet n → ℝ} {t₀ tf z₀ : ℝ} {q η : ℝ → Vec n} {z : ℝ → ℝ}
    (ht : t₀ < tf) (hLc : ContDiff ℝ 2 Lc) (hq : ContDiff ℝ 1 q)
    (hz : IsContinuousHerglotzAction Lc t₀ tf z₀ q z) (hη : ContDiff ℝ 1 η) :
    ∃ (zFam : ℝ → ℝ → ℝ) (D : ℝ → ℝ), IsPerturbedHerglotzFamily Lc t₀ tf z₀ q z η zFam ∧
      HasDerivAt (fun s : ℝ ↦ zFam s tf) (D tf) 0 ∧ D t₀ = 0 ∧
      ∀ τ ∈ Icc t₀ tf, HasDerivAt D (contactDz Lc (q τ) (deriv q τ) (z τ) * D τ +
        (∑ i : Fin n, contactDq Lc (q τ) (deriv q τ) (z τ) i * η τ i +
          ∑ i : Fin n, contactDv Lc (q τ) (deriv q τ) (z τ) i * deriv (fun r ↦ η r i) τ)) τ := by
  let hle := ht.le; let I := Icc t₀ tf; let π := projIcc t₀ tf hle
  let zC : C(I, ℝ) := ⟨I.domRestrict z, hz.1.domRestrict⟩; let p₀ : ℝ × C(I, ℝ) := (0, zC)
  let zext := fun τ ↦ zC (π τ)
  have hzext_c : Continuous zext := zC.continuous.comp continuous_projIcc
  have hzext_eq : ∀ τ ∈ I, zext τ = z τ := fun τ hτ ↦ by
    dsimp [zext, zC, π]; rw [projIcc_of_mem hle hτ]
  have hpert_d : ∀ s τ : ℝ, deriv (fun r ↦ q r + s • η r) τ = deriv q τ + s • deriv η τ :=
    fun s τ ↦ (((hq.differentiable one_ne_zero) τ).hasDerivAt.add
      (((hη.differentiable one_ne_zero) τ).hasDerivAt.const_smul s)).deriv
  have hηv_c := hη.continuous.prodMk (c0_deriv hη)
  let Φ : ℝ × C(I, ℝ) → ℝ → Jet n :=
    fun p τ ↦ ((q τ + p.1 • η τ, deriv q τ + p.1 • deriv η τ), p.2 (π τ))
  have hΦ_c : ∀ p, Continuous (Φ p) := fun p ↦
    ((hq.continuous.add (hη.continuous.const_smul p.1)).prodMk ((c0_deriv hq).add
      ((c0_deriv hη).const_smul p.1))).prodMk (p.2.continuous.comp continuous_projIcc)
  let G : ℝ × C(I, ℝ) → C(I, ℝ) :=
    fun p ↦ primC t₀ tf (g := fun τ ↦ Lc (Φ p τ)) (hLc.continuous.comp (hΦ_c p))
  let F : ℝ × C(I, ℝ) → C(I, ℝ) := fun p ↦ p.2 - ContinuousMap.const I z₀ - G p
  have hF0 : F p₀ = 0 := by
    ext t; simp only [F, G, ContinuousMap.sub_apply, ContinuousMap.const_apply,
      ContinuousMap.zero_apply, primC, ContinuousMap.coe_mk]
    have hint : ∫ τ in t₀..(t : ℝ), Lc (Φ p₀ τ) = ∫ τ in t₀..(t : ℝ), Lc ((q τ, deriv q τ), z τ) :=
      integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le t.2.1] at hτ; dsimp [Φ, p₀, zC, π]; simp only [zero_smul, add_zero]
        rw [projIcc_of_mem hle ⟨hτ.1, hτ.2.trans t.2.2⟩]
    rw [hint]; have hzt := hz.2 t t.2
    change z t - z₀ - ∫ τ in t₀..(t : ℝ), Lc ((q τ, deriv q τ), z τ) = 0; linarith
  let a := fun τ ↦ contactDz Lc (q τ) (deriv q τ) (zext τ); have ha_c := cont_cDz hLc hq hzext_c
  let b := fun τ ↦ ∑ i : Fin n, contactDq Lc (q τ) (deriv q τ) (zext τ) i * η τ i +
    ∑ i : Fin n, contactDv Lc (q τ) (deriv q τ) (zext τ) i * deriv (fun r ↦ η r i) τ
  have hb_c : Continuous b := (cont_sum Finset.univ fun i _ ↦
      (cont_cDq hLc hq hzext_c i).mul (contDiff_pi.mp hη i).continuous).add
    (cont_sum Finset.univ fun i _ ↦
      (cont_cDv hLc hq hzext_c i).mul (c0_deriv (contDiff_pi.mp hη i)))
  let g₀ : C(I, ℝ) := -primC t₀ tf (g := b) hb_c
  let G' : (ℝ × C(I, ℝ)) →L[ℝ] C(I, ℝ) :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (primC t₀ tf (g := b) hb_c)).coprod
      (pMul hle ha_c)
  let Ls : ℝ →L[ℝ] C(I, ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g₀
  let T : C(I, ℝ) →L[ℝ] C(I, ℝ) := vOp hle ha_c; let S : C(I, ℝ) →L[ℝ] C(I, ℝ) := vInv hle ha_c
  let F' : (ℝ × C(I, ℝ)) →L[ℝ] C(I, ℝ) := Ls.coprod T
  have hG : HasStrictFDerivAt G G' p₀ := by
    rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΦ_c p₀).continuousOn
    obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := I) hηv_c.continuousOn
    let MΔ : ℝ := max Mη 0 + 1; let R : ℝ := max M₀ 0 + MΔ
    obtain ⟨K, hK_nn, hK⟩ := cd2_taylor hLc R; intro c hc
    let C : ℝ := 2 * (tf - t₀) * K * MΔ ^ 2 + 1
    have hC_pos : 0 < C := by have := sub_nonneg.mpr hle; positivity
    have hδ : 0 < min 1 (c / C) := lt_min zero_lt_one (div_pos hc hC_pos)
    filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds p₀ hδ)
      (Metric.ball_mem_nhds p₀ hδ)] with ⟨p₁, p₂⟩ ⟨hp₁, hp₂⟩
    rw [Metric.mem_ball, dist_eq_norm] at hp₁ hp₂
    change ‖G p₁ - G p₂ - G' (p₁ - p₂)‖ ≤ c * ‖p₁ - p₂‖
    have hΦ_lip : ∀ p r : ℝ × C(I, ℝ), ∀ τ ∈ I, ‖Φ p τ - Φ r τ‖ ≤ MΔ * ‖p - r‖ := fun p r τ hτ ↦ by
      have hd : Φ p τ - Φ r τ = (((p - r).1 • η τ, (p - r).1 • deriv η τ), (p - r).2 (π τ)) := by
        dsimp [Φ]; ext <;> simp [sub_mul]
      rw [hd, Prod.norm_def]
      have h1 : ‖(p - r).1 • (η τ, deriv η τ)‖ ≤ max Mη 0 * ‖p - r‖ := by
        rw [norm_smul, mul_comm]; exact mul_le_mul ((hMη τ hτ).trans (le_max_left Mη 0))
          (norm_fst_le (p - r)) (norm_nonneg _) (le_max_right Mη 0)
      exact max_le (h1.trans (by dsimp [MΔ]; nlinarith [norm_nonneg (p - r)]))
        (((ContinuousMap.norm_coe_le_norm (p - r).2 _).trans (norm_snd_le (p - r))).trans
          (by dsimp [MΔ]; nlinarith [le_max_right Mη 0, norm_nonneg (p - r)]))
    have hΦ_ball : ∀ p : ℝ × C(I, ℝ), ‖p - p₀‖ ≤ 1 → ∀ τ ∈ I, Φ p τ ∈ Metric.closedBall 0 R :=
      fun p hp_le τ hτ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, show Φ p τ = Φ p₀ τ + (Φ p τ - Φ p₀ τ) by abel]
        exact (norm_add_le _ _).trans ((add_le_add ((hM₀ τ hτ).trans (le_max_left M₀ 0))
          ((hΦ_lip p p₀ τ hτ).trans (mul_le_mul_of_nonneg_left hp_le
            (by dsimp [MΔ]; positivity)))).trans_eq (by simp [R]))
    refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).mpr fun t ↦ ?_
    have hfd_pt : ∀ τ, fderiv ℝ Lc (Φ p₀ τ) (Φ p₁ τ - Φ p₂ τ) =
        (p₁.1 - p₂.1) * b τ + a τ * (p₁.2 - p₂.2) (π τ) := fun τ ↦ by
      have hΦ_sub : Φ p₁ τ - Φ p₂ τ =
          (((p₁.1 - p₂.1) • η τ, (p₁.1 - p₂.1) • deriv η τ), (p₁.2 - p₂.2) (π τ)) := by
        dsimp [Φ]; ext <;> simp [sub_mul]
      have hηi : ∀ i : Fin n, deriv η τ i = deriv (fun r ↦ η r i) τ :=
        fun i ↦ (hasDerivAt_pi.mp ((hη.differentiable one_ne_zero) τ).hasDerivAt i).deriv.symm
      rw [hΦ_sub, show Φ p₀ τ = ((q τ, deriv q τ), zext τ) by dsimp [Φ, p₀, zext]; simp,
        fd_contact (hLc.differentiable two_ne_zero _)]
      dsimp [a, b]; simp only [hηi, mul_add, Finset.mul_sum]
      congr 1; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpt_eq : (G p₁ - G p₂ - G' (p₁ - p₂)) t = ∫ τ in t₀..(t : ℝ),
        (Lc (Φ p₁ τ) - Lc (Φ p₂ τ) - fderiv ℝ Lc (Φ p₀ τ) (Φ p₁ τ - Φ p₂ τ)) := by
      have hi1 : IntervalIntegrable (fun τ ↦ Lc (Φ p₁ τ)) volume t₀ t :=
        (hLc.continuous.comp (hΦ_c p₁)).intervalIntegrable t₀ t
      have hi2 : IntervalIntegrable (fun τ ↦ Lc (Φ p₂ τ)) volume t₀ t :=
        (hLc.continuous.comp (hΦ_c p₂)).intervalIntegrable t₀ t
      have hib : IntervalIntegrable (fun τ ↦ (p₁.1 - p₂.1) * b τ) volume t₀ t :=
        (hb_c.const_mul (p₁.1 - p₂.1)).intervalIntegrable t₀ t
      have hia : IntervalIntegrable (fun τ ↦ a τ * (p₁.2 - p₂.2) (π τ)) volume t₀ t :=
        (ha_c.mul ((p₁.2 - p₂.2).continuous.comp
          (continuous_projIcc (h := hle)))).intervalIntegrable t₀ t
      rw [integral_sub (hi1.sub hi2) ((funext hfd_pt) ▸ hib.add hia), integral_sub hi1 hi2,
        integral_congr (fun τ _ ↦ hfd_pt τ), integral_add hib hia, integral_const_mul]; rfl
    rw [hpt_eq]; set r := ‖p₁ - p₀‖ + ‖p₂ - p₀‖; set d := ‖p₁ - p₂‖
    have hint_le := norm_integral_le_of_norm_le_const (a := t₀) (b := (t : ℝ))
      (C := K * MΔ ^ 2 * r * d) fun τ hτ ↦ by
      rw [uIoc_of_le t.2.1] at hτ; have hτm : τ ∈ I := ⟨hτ.1.le, hτ.2.trans t.2.2⟩
      refine (hK (Φ p₀ τ) (hΦ_ball p₀ (by simp) τ hτm)
        (Φ p₂ τ) (hΦ_ball p₂ (hp₂.trans_le (min_le_left _ _)).le τ hτm)
        (Φ p₁ τ) (hΦ_ball p₁ (hp₁.trans_le (min_le_left _ _)).le τ hτm)).trans ?_
      calc K * (‖Φ p₂ τ - Φ p₀ τ‖ + ‖Φ p₁ τ - Φ p₀ τ‖) * ‖Φ p₁ τ - Φ p₂ τ‖
          ≤ K * (MΔ * ‖p₂ - p₀‖ + MΔ * ‖p₁ - p₀‖) * (MΔ * d) := by
            have : 0 ≤ K * (‖Φ p₂ τ - Φ p₀ τ‖ + ‖Φ p₁ τ - Φ p₀ τ‖) := by positivity
            have : 0 ≤ MΔ := by dsimp [MΔ]; positivity
            gcongr; exacts [hΦ_lip p₂ p₀ τ hτm, hΦ_lip p₁ p₀ τ hτm, hΦ_lip p₁ p₂ τ hτm]
        _ = K * MΔ ^ 2 * r * d := by dsimp [r, d]; ring
    have htsub : |(t : ℝ) - t₀| ≤ tf - t₀ := by
      rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]; linarith [t.2.2]
    have hr_le : r ≤ 2 * (c / C) := by
      dsimp [r]
      linarith [(hp₁.trans_le (min_le_right _ _)).le, (hp₂.trans_le (min_le_right _ _)).le]
    calc _ ≤ K * MΔ ^ 2 * r * d * (tf - t₀) :=
            hint_le.trans (mul_le_mul_of_nonneg_left htsub (by dsimp [r, d]; positivity))
      _ ≤ K * MΔ ^ 2 * (2 * (c / C)) * d * (tf - t₀) := by dsimp [d]; gcongr
      _ = 2 * (tf - t₀) * K * MΔ ^ 2 / C * (c * d) := by ring
      _ ≤ 1 * (c * d) := by dsimp [d]; gcongr; rw [div_le_one hC_pos]; dsimp [C]; linarith
      _ = c * d := one_mul _
  have hstrict : HasStrictFDerivAt F F' p₀ := by
    rw [show F' = .snd ℝ ℝ C(I, ℝ) - G' from ContinuousLinearMap.ext fun ⟨s, u⟩ ↦
      ContinuousMap.ext fun t ↦ by
        change (Ls s + T u) t = u t - (s • primC t₀ tf (g := b) hb_c + pMul hle ha_c u) t
        simp [Ls, g₀, T, vOp, I]; ring]
    exact (((ContinuousLinearMap.snd ℝ ℝ C(I, ℝ)).hasStrictFDerivAt (x := p₀)).sub_const
      (ContinuousMap.const I z₀)).sub hG
  have hF'_inr : F' ∘L .inr ℝ ℝ C(I, ℝ) = T := by ext u t; simp [F']
  have hF'_inl : F' ∘L .inl ℝ ℝ C(I, ℝ) = Ls := by ext t; simp [F']
  have hT_S := vOp_vInv hle ha_c; have hS_T := vInv_vOp hle ha_c
  have hInv : (F' ∘L .inr ℝ ℝ C(I, ℝ)).IsInvertible := by rw [hF'_inr]; exact .of_inverse hT_S hS_T
  have hInv_eq : (F' ∘L .inr ℝ ℝ C(I, ℝ)).inverse = S := by
    rw [hF'_inr]; exact ContinuousLinearMap.inverse_eq hT_S hS_T
  let wFam : ℝ → C(I, ℝ) := hstrict.implicitFunctionOfProdDomain hInv
  let zFam : ℝ → ℝ → ℝ := fun s τ ↦ wFam s (π τ)
  have hw0 : wFam 0 = zC :=
    (hstrict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hInv).self_of_nhds.mp rfl
  let δz : C(I, ℝ) := S (-g₀)
  have hw_deriv : HasDerivAt wFam δz 0 := by
    simpa only [hInv_eq, hF'_inl, ContinuousLinearMap.comp_apply, neg_apply, Ls,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, ← map_neg] using
      (hstrict.hasStrictFDerivAt_implicitFunctionOfProdDomain hInv).hasFDerivAt.hasDerivAt
  have heval_d : ∀ (t : ℝ) (hm : t ∈ I), HasDerivAt (fun s ↦ zFam s t) (δz ⟨t, hm⟩) 0 :=
    fun t hm ↦ by
      rw [show (fun s ↦ zFam s t) = fun s ↦ (ContinuousMap.evalCLM ℝ (⟨t, hm⟩ : I)) (wFam s) by
        ext s; dsimp [zFam, π]; rw [projIcc_of_mem hle hm]; rfl]
      exact (ContinuousMap.evalCLM ℝ (⟨t, hm⟩ : I)).hasFDerivAt.comp_hasDerivAt 0 hw_deriv
  let D : ℝ → ℝ := fun τ ↦ ∫ r in t₀..τ, (a r * δz (π r) + b r)
  have hD_eq : ∀ (τ : ℝ) (hτ : τ ∈ I), δz ⟨τ, hτ⟩ = D τ := fun τ hτ ↦ by
    have h0 := congr_arg (fun f : C(I, ℝ) ↦ f ⟨τ, hτ⟩)
      (congr_arg (fun L : C(I, ℝ) →L[ℝ] C(I, ℝ) ↦ L (-g₀)) hT_S)
    change δz ⟨τ, hτ⟩ - ∫ r in t₀..τ, a r * δz (π r) = -(-(∫ r in t₀..τ, b r)) at h0
    have hadd := integral_add (f := fun r ↦ a r * δz (π r)) (g := b)
      ((ha_c.mul (δz.continuous.comp (continuous_projIcc (h := hle)))).intervalIntegrable
        (μ := volume) t₀ τ) (hb_c.intervalIntegrable (μ := volume) t₀ τ)
    dsimp [D]; linarith [hadd]
  refine ⟨zFam, D, ⟨fun t hm ↦ by dsimp [zFam]; rw [hw0]; exact hzext_eq t hm, ?_,
    fun t hm ↦ (heval_d t hm).differentiableAt⟩,
    (hD_eq tf ⟨hle, le_rfl⟩) ▸ heval_d tf ⟨hle, le_rfl⟩, by simp [D], fun τ hτ ↦ ?_⟩
  · filter_upwards [hstrict.eventually_apply_implicitFunctionOfProdDomain hInv] with s hs
    rw [hF0] at hs
    refine ⟨((wFam s).continuous.comp continuous_projIcc).continuousOn, fun t hm ↦ ?_⟩
    have hst := congr_arg (fun f : C(I, ℝ) ↦ f ⟨t, hm⟩) hs
    simp only [F, G, ContinuousMap.sub_apply, ContinuousMap.const_apply, ContinuousMap.zero_apply,
      primC, ContinuousMap.coe_mk] at hst
    have hint_eq : ∫ τ in t₀..t, Lc (Φ (s, wFam s) τ) =
        ∫ τ in t₀..t, Lc ((q τ + s • η τ, deriv (fun r ↦ q r + s • η r) τ), zFam s τ) :=
      integral_congr fun τ _ ↦ by dsimp [Φ, zFam]; rw [hpert_d]
    have hst' : zFam s t - z₀ - ∫ τ in t₀..t, Lc (Φ (s, wFam s) τ) = 0 := by
      dsimp [zFam, π]; rw [projIcc_of_mem hle hm]; exact hst
    linarith
  · convert hd_prim (f := fun r ↦ a r * δz (π r) + b r) ((ha_c.mul (δz.continuous.comp
      (continuous_projIcc (h := hle)))).add hb_c) t₀ τ using 1
    dsimp [a, b, π]; rw [projIcc_of_mem hle hτ, hD_eq τ hτ, hzext_eq τ hτ]

/-- Banach-space IFT existence of a differentiable perturbed Herglotz action family. -/
theorem exists_continuousHerglotzAction_family {n : ℕ}
    {Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ} {t₀ tf z₀ : ℝ} {q η : ℝ → Fin n → ℝ} {z : ℝ → ℝ}
    (ht : t₀ < tf) (hLc : ContDiff ℝ 2 Lc) (hq : ContDiff ℝ 1 q)
    (hz : IsContinuousHerglotzAction Lc t₀ tf z₀ q z) (hη : ContDiff ℝ 1 η) :
    ∃ zFam : ℝ → ℝ → ℝ, IsPerturbedHerglotzFamily Lc t₀ tf z₀ q z η zFam :=
  let ⟨zFam, _, hFam, _⟩ := ift_core ht hLc hq hz hη; ⟨zFam, hFam⟩

/-- Integrating-factor first variation of the terminal Herglotz action $s \mapsto z_s(t_f)$. -/
theorem hasDerivAt_perturbedHerglotzAction_tf {n : ℕ} {Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ}
    {t₀ tf z₀ : ℝ} {q η : ℝ → Fin n → ℝ} {z : ℝ → ℝ} {zFam : ℝ → ℝ → ℝ}
    (ht : t₀ < tf) (hLc : ContDiff ℝ 2 Lc) (hq : ContDiff ℝ 2 q) (hz_cd : ContDiff ℝ 1 z)
    (hz : IsContinuousHerglotzAction Lc t₀ tf z₀ q z) (hη : IsFixedEndpointPathVariation t₀ tf η)
    (hFam : IsPerturbedHerglotzFamily Lc t₀ tf z₀ q z η zFam) :
    HasDerivAt (fun s : ℝ ↦ zFam s tf)
      (-(∫ t in t₀..tf, Real.exp (∫ r in t..tf, contactDz Lc (q r) (deriv q r) (z r)) *
        ∑ i : Fin n, (deriv (fun τ ↦ contactDv Lc (q τ) (deriv q τ) (z τ) i) t -
          contactDq Lc (q t) (deriv q t) (z t) i -
          contactDv Lc (q t) (deriv q t) (z t) i *
            contactDz Lc (q t) (deriv q t) (z t)) * η t i)) 0 := by
  obtain ⟨zIFT, D, hIFT_fam, hd_IFT, hD0, hD_d⟩ := ift_core ht hLc (hq.of_le one_le_two) hz hη.1
  have hev_eq : (fun s : ℝ ↦ zFam s tf) =ᶠ[𝓝 0] fun s : ℝ ↦ zIFT s tf := by
    filter_upwards [hFam.2.1, hIFT_fam.2.1] with s hs1 hs2
    exact eqOn_of_isContinuousHerglotzAction ht.le (hLc.of_le one_le_two)
      ((hq.of_le one_le_two).add (hη.1.const_smul s)) hs1 hs2 ⟨ht.le, le_rfl⟩
  let a := fun r ↦ contactDz Lc (q r) (deriv q r) (z r)
  have ha_c : Continuous a := cont_cDz hLc (hq.of_le one_le_two) hz_cd.continuous
  let μ := fun t ↦ Real.exp ((∫ r in t₀..tf, a r) - ∫ r in t₀..t, a r)
  have hμ_eq : ∀ t : ℝ, μ t = Real.exp (∫ r in t..tf, a r) := fun t ↦ by
    dsimp [μ]; rw [← integral_add_adjacent_intervals (ha_c.intervalIntegrable t₀ t)
      (ha_c.intervalIntegrable t tf)]; ring_nf
  have hμ_d : ∀ t, HasDerivAt μ (-(μ t * a t)) t := fun t ↦ by
    have hsub : HasDerivAt (fun τ ↦ (∫ r in t₀..tf, a r) - ∫ r in t₀..τ, a r) (-a t) t := by
      simpa using (hasDerivAt_const t (∫ r in t₀..tf, a r)).fun_sub (hd_prim ha_c t₀ t)
    convert hsub.exp using 1; dsimp [μ]; ring
  have hμ_c : Continuous μ := continuous_iff_continuousAt.mpr fun t ↦ (hμ_d t).continuousAt
  let p : Fin n → ℝ → ℝ := fun i τ ↦ contactDv Lc (q τ) (deriv q τ) (z τ) i
  have hp_cd : ∀ i, ContDiff ℝ 1 (p i) := cd_cDv hLc hq hz_cd
  let f := fun t ↦ -(μ t * ∑ i : Fin n,
    (deriv (p i) t - contactDq Lc (q t) (deriv q t) (z t) i - p i t * a t) * η t i)
  have hf_c : Continuous f := (hμ_c.mul <| cont_sum Finset.univ fun i _ ↦
    (((c0_deriv (hp_cd i)).sub (cont_cDq hLc (hq.of_le one_le_two) hz_cd.continuous i)).sub
      ((hp_cd i).continuous.mul ha_c)).mul (contDiff_pi.mp hη.1 i).continuous).neg
  have hftc := integral_eq_sub_of_hasDerivAt (a := t₀) (b := tf)
    (f := fun t ↦ μ t * (D t - ∑ i : Fin n, p i t * η t i)) (f' := f) (fun t ht_m ↦ by
      rw [uIcc_of_le ht.le] at ht_m
      convert (hμ_d t).fun_mul ((hD_d t ht_m).fun_sub
        (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
          ((hp_cd i).differentiable one_ne_zero t).hasDerivAt.fun_mul
            ((contDiff_pi.mp hη.1 i).differentiable one_ne_zero t).hasDerivAt)) using 1
      dsimp [f, a, p]; set dz := contactDz Lc (q t) (deriv q t) (z t)
      set S0 := ∑ i, (deriv (p i) t - contactDq Lc (q t) (deriv q t) (z t) i - p i t * dz) * η t i
      set S1 := ∑ i, p i t * η t i; set S2 := ∑ i, contactDq Lc (q t) (deriv q t) (z t) i * η t i
      set S3 := ∑ i, p i t * deriv (fun r ↦ η r i) t
      set S4 := ∑ i, (deriv (p i) t * η t i + p i t * deriv (fun r ↦ η r i) t)
      rw [← sub_eq_zero, show -(μ t * S0) - (-(μ t * dz) * (D t - S1) + μ t * (dz * D t +
        (S2 + S3) - S4)) = -(μ t * S0) - μ t * dz * S1 - μ t * S2 - μ t * S3 + μ t * S4 by ring]
      simp only [S0, S1, S2, S3, S4, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun _ _ ↦ by ring) (hf_c.intervalIntegrable t₀ tf)
  have hH_tf : μ tf * (D tf - ∑ i : Fin n, p i tf * η tf i) = D tf := by simp [μ, hη.2.2]
  have hH_t0 : μ t₀ * (D t₀ - ∑ i : Fin n, p i t₀ * η t₀ i) = 0 := by simp [hD0, hη.2.1]
  rw [hH_tf, hH_t0, sub_zero] at hftc
  have hD_tf : D tf = -(∫ t in t₀..tf, Real.exp (∫ r in t..tf, a r) *
      ∑ i : Fin n, (deriv (p i) t - contactDq Lc (q t) (deriv q t) (z t) i - p i t * a t) *
        η t i) := by
    rw [← hftc]; dsimp [f]; rw [integral_neg]; congr 1; exact integral_congr fun t _ ↦ by rw [hμ_eq]
  exact hD_tf ▸ hd_IFT.congr_of_eventuallyEq hev_eq

/-! ### Hamilton, Lagrange–d'Alembert, and Nonholonomic Herglotz Principles -/

/-- Coordinate continuous Herglotz Euler–Lagrange residual
$\frac{d}{dt}(\partial L_c / \partial \dot{q}_i) - \partial L_c / \partial q_i -
(\partial L_c / \partial \dot{q}_i)(\partial L_c / \partial z)$. -/
noncomputable def continuousHerglotzELResidual {n : ℕ}
    (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ) (q : ℝ → Fin n → ℝ) (z : ℝ → ℝ)
    (t : ℝ) (i : Fin n) : ℝ :=
  deriv (fun τ ↦ contactDv Lc (q τ) (deriv q τ) (z τ) i) t -
    contactDq Lc (q t) (deriv q t) (z t) i -
    contactDv Lc (q t) (deriv q t) (z t) i * contactDz Lc (q t) (deriv q t) (z t)

@[simp, grind =] lemma continuousHerglotzELResidual_def {n : ℕ}
    (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ) (q : ℝ → Fin n → ℝ) (z : ℝ → ℝ)
    (t : ℝ) (i : Fin n) :
    continuousHerglotzELResidual Lc q z t i =
      deriv (fun τ ↦ contactDv Lc (q τ) (deriv q τ) (z τ) i) t -
        contactDq Lc (q t) (deriv q t) (z t) i -
        contactDv Lc (q t) (deriv q t) (z t) i * contactDz Lc (q t) (deriv q t) (z t) := rfl

/-- Constrained continuous Herglotz Euler–Lagrange equations with affine velocity constraint
$A(q)\dot{q} + b(q) = 0$ and multipliers $\lambda_j$. -/
def IsNonholonomicHerglotzEL {m n : ℕ} (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ)
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (b : (Fin n → ℝ) → Fin m → ℝ)
    (t₀ tf : ℝ) (q : ℝ → Fin n → ℝ) (z : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc t₀ tf, (A (q t)).mulVec (deriv q t) + b (q t) = 0) ∧
    ∀ t ∈ Icc t₀ tf, ∃ lam : Fin m → ℝ, ∀ i : Fin n,
      continuousHerglotzELResidual Lc q z t i = ∑ j : Fin m, lam j * A (q t) j i

lemma isNonholonomicHerglotzEL_iff {m n : ℕ} (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ)
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (b : (Fin n → ℝ) → Fin m → ℝ)
    (t₀ tf : ℝ) (q : ℝ → Fin n → ℝ) (z : ℝ → ℝ) :
    IsNonholonomicHerglotzEL Lc A b t₀ tf q z ↔
      (∀ t ∈ Icc t₀ tf, (A (q t)).mulVec (deriv q t) + b (q t) = 0) ∧
        ∀ t ∈ Icc t₀ tf, ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          continuousHerglotzELResidual Lc q z t i = ∑ j : Fin m, lam j * A (q t) j i := Iff.rfl

/-- Variational stationarity for the nonholonomic continuous Herglotz principle with affine
velocity constraint $A(q)\dot{q} + b(q) = 0$. -/
def IsNonholonomicHerglotzStationary {m n : ℕ} (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ)
    (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) (b : (Fin n → ℝ) → Fin m → ℝ)
    (t₀ tf z₀ : ℝ) (q : ℝ → Fin n → ℝ) (z : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc t₀ tf, (A (q t)).mulVec (deriv q t) + b (q t) = 0) ∧
    ∀ (η : ℝ → Fin n → ℝ) (zFam : ℝ → ℝ → ℝ), IsAdmissiblePathVariation A t₀ tf q η →
      IsPerturbedHerglotzFamily Lc t₀ tf z₀ q z η zFam → HasDerivAt (fun s : ℝ ↦ zFam s tf) 0 0

/-- Nonholonomic Continuous Herglotz Principle equivalence on $[t_0, t_f]$ ($t_0 < t_f$). -/
theorem isStationary_nonholonomicHerglotz_iff {m n : ℕ}
    {Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ} {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ}
    {b : (Fin n → ℝ) → Fin m → ℝ} {t₀ tf z₀ : ℝ} {q : ℝ → Fin n → ℝ} {z : ℝ → ℝ}
    (ht : t₀ < tf) (hLc : ContDiff ℝ 2 Lc) (hq : ContDiff ℝ 2 q) (hz_cd : ContDiff ℝ 1 z)
    (hz : IsContinuousHerglotzAction Lc t₀ tf z₀ q z) (hA : ContDiff ℝ 1 A)
    (hrank : ∀ t ∈ Icc t₀ tf, IsUnit (A (q t) * (A (q t))ᵀ).det) :
    IsNonholonomicHerglotzStationary Lc A b t₀ tf z₀ q z ↔
      IsNonholonomicHerglotzEL Lc A b t₀ tf q z := by
  let a := fun r ↦ contactDz Lc (q r) (deriv q r) (z r)
  have ha_c : Continuous a := cont_cDz hLc (hq.of_le one_le_two) hz_cd.continuous
  let μ := fun t ↦ Real.exp (∫ r in t..tf, a r)
  have hμ_c : Continuous μ := Real.continuous_exp.comp <| by
    rw [funext fun t ↦ integral_symm tf t]
    exact (continuous_primitive (fun x y ↦ ha_c.intervalIntegrable x y) tf).neg
  let E : ℝ → Vec n := fun t i ↦ continuousHerglotzELResidual Lc q z t i
  have hE_c : ContinuousOn E (Icc t₀ tf) := continuousOn_pi.mpr fun i ↦ by
    have hp := cd_cDv hLc hq hz_cd i
    exact (((c0_deriv hp).sub (cont_cDq hLc (hq.of_le one_le_two) hz_cd.continuous i)).sub
      (hp.continuous.mul ha_c)).continuousOn
  have hfl := fundamental_lemma_constrained_calc_var_iff (μ := μ) (E := E) ht hA
    (hq.of_le one_le_two) hrank hμ_c.continuousOn (fun _ _ ↦ Real.exp_pos _) hE_c
  refine ⟨fun ⟨hfeas, hstat⟩ ↦ ⟨hfeas, hfl.mp fun η hη hker ↦ ?_⟩,
    fun ⟨hfeas, hel⟩ ↦ ⟨hfeas, fun η zFam hadm hFam ↦ ?_⟩⟩
  · obtain ⟨zFam, hFam⟩ :=
      exists_continuousHerglotzAction_family ht hLc (hq.of_le one_le_two) hz hη.1
    exact neg_eq_zero.mp ((hasDerivAt_perturbedHerglotzAction_tf ht hLc hq hz_cd hz hη hFam).unique
      (hstat η zFam ⟨hη, hker⟩ hFam))
  · have hd1 := hasDerivAt_perturbedHerglotzAction_tf ht hLc hq hz_cd hz hadm.1 hFam
    have hint0 := hfl.mpr hel η hadm.1 hadm.2; dsimp [μ, a, E] at hint0
    rwa [hint0, neg_zero] at hd1

/-- Unconstrained continuous Herglotz Euler–Lagrange equations on $[t_0, t_f]$. -/
def IsContinuousHerglotzEL {n : ℕ} (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ)
    (t₀ tf : ℝ) (q : ℝ → Fin n → ℝ) (z : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc t₀ tf, ∀ i : Fin n, continuousHerglotzELResidual Lc q z t i = 0

/-- Unconstrained continuous Herglotz variational stationarity $\delta z(t_f) = 0$. -/
def IsContinuousHerglotzStationary {n : ℕ} (Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ)
    (t₀ tf z₀ : ℝ) (q : ℝ → Fin n → ℝ) (z : ℝ → ℝ) : Prop :=
  ∀ (η : ℝ → Fin n → ℝ) (zFam : ℝ → ℝ → ℝ), IsFixedEndpointPathVariation t₀ tf η →
    IsPerturbedHerglotzFamily Lc t₀ tf z₀ q z η zFam → HasDerivAt (fun s : ℝ ↦ zFam s tf) 0 0

/-- Unconstrained Continuous Herglotz Principle equivalence on $[t_0, t_f]$ ($t_0 < t_f$). -/
theorem isStationary_continuousHerglotz_iff {n : ℕ} {Lc : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → ℝ}
    {t₀ tf z₀ : ℝ} {q : ℝ → Fin n → ℝ} {z : ℝ → ℝ} (ht : t₀ < tf) (hLc : ContDiff ℝ 2 Lc)
    (hq : ContDiff ℝ 2 q) (hz_cd : ContDiff ℝ 1 z)
    (hz : IsContinuousHerglotzAction Lc t₀ tf z₀ q z) :
    IsContinuousHerglotzStationary Lc t₀ tf z₀ q z ↔ IsContinuousHerglotzEL Lc t₀ tf q z := by
  have hiff := isStationary_nonholonomicHerglotz_iff
    (A := fun _ : Fin n → ℝ ↦ (0 : Matrix (Fin 0) (Fin n) ℝ)) (b := fun _ ↦ 0)
    ht hLc hq hz_cd hz contDiff_const fun _ _ ↦ isUnit_zero_det
  refine ⟨fun hstat t hm i ↦ ?_, fun hel η zFam hη hFam ↦
    (hiff.mpr ⟨fun _ _ ↦ Subsingleton.elim _ _,
      fun t hm ↦ ⟨Fin.elim0, fun i ↦ by simpa using hel t hm i⟩⟩).2 η zFam
        ⟨hη, fun _ _ ↦ Subsingleton.elim _ _⟩ hFam⟩
  rcases (hiff.mp ⟨fun _ _ ↦ Subsingleton.elim _ _,
    fun η zFam hadm hFam ↦ hstat η zFam hadm.1 hFam⟩).2 t hm with ⟨_, hlam⟩; simpa using hlam i

/-- Partial derivative $\partial L / \partial q_i$. -/
noncomputable def lagrangianDq {n : ℕ} (L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ)
    (i : Fin n) : ℝ := fderiv ℝ (fun x ↦ L (x, v)) q (Pi.single i 1)

/-- Partial derivative $\partial L / \partial \dot{q}_i$. -/
noncomputable def lagrangianDv {n : ℕ} (L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ)
    (i : Fin n) : ℝ := fderiv ℝ (fun y ↦ L (q, y)) v (Pi.single i 1)

/-- Coordinate `Function.update` evaluation of `lagrangianDq` at any differentiable state. -/
theorem lagrangianDq_eq_deriv_update {n : ℕ} {L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {q v : Fin n → ℝ} (i : Fin n) (hL : DifferentiableAt ℝ L (q, v)) :
    lagrangianDq L q v i = deriv (fun x ↦ L (Function.update q i x, v)) (q i) :=
  fderiv_single_eq_deriv_update i
    (hL.comp q (differentiableAt_id.prodMk (differentiableAt_const v)))

/-- Coordinate `Function.update` evaluation of `lagrangianDv` at any differentiable state. -/
theorem lagrangianDv_eq_deriv_update {n : ℕ} {L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {q v : Fin n → ℝ} (i : Fin n) (hL : DifferentiableAt ℝ L (q, v)) :
    lagrangianDv L q v i = deriv (fun y ↦ L (q, Function.update v i y)) (v i) :=
  fderiv_single_eq_deriv_update i
    (hL.comp v ((differentiableAt_const q).prodMk differentiableAt_id))

/-- Coordinate forced Euler–Lagrange residual
$\frac{d}{dt}(\partial L / \partial \dot{q}_i) - \partial L / \partial q_i - F^e_i(q, \dot{q})$. -/
noncomputable def continuousForcedELResidual {n : ℕ} (L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (Fe : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ)
    (i : Fin n) : ℝ :=
  deriv (fun τ ↦ lagrangianDv L (q τ) (deriv q τ) i) t -
    lagrangianDq L (q t) (deriv q t) i - Fe (q t, deriv q t) i

@[simp, grind =] lemma continuousForcedELResidual_def {n : ℕ}
    (L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (Fe : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) :
    continuousForcedELResidual L Fe q t i =
      deriv (fun τ ↦ lagrangianDv L (q τ) (deriv q τ) i) t -
        lagrangianDq L (q t) (deriv q t) i - Fe (q t, deriv q t) i := rfl

/-- Continuous Euler–Lagrange equations on $[t_0, t_f]$. -/
def IsContinuousEulerLagrange {n : ℕ} (L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (t₀ tf : ℝ)
    (q : ℝ → Fin n → ℝ) : Prop := ∀ t ∈ Icc t₀ tf, ∀ i : Fin n,
  deriv (fun τ ↦ lagrangianDv L (q τ) (deriv q τ) i) t - lagrangianDq L (q t) (deriv q t) i = 0

/-- Coordinate first-variation formula for `TauCeti.lagrangianAction (fun _ ↦ L)` along any $C^2$
two-parameter fixed-endpoint variation `TauCeti.Manifold.IsFixedEndpointVariation`. -/
theorem hasDerivAt_lagrangianAction_coord {n : ℕ} {L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {t₀ tf : ℝ} {q : ℝ → Fin n → ℝ} {Q : ℝ → ℝ → Fin n → ℝ}
    (hL : ContDiff ℝ 2 L) (hQ0 : Q 0 = q)
    (hQ : TauCeti.Manifold.IsFixedEndpointVariation 𝓘(ℝ, Fin n → ℝ) 2 Q t₀ tf) :
    HasDerivAt (fun s : ℝ ↦ TauCeti.lagrangianAction (fun _ ↦ L) (Q s) t₀ tf)
      (∫ t in t₀..tf, ∑ i : Fin n, (lagrangianDq L (q t) (deriv q t) i -
        deriv (fun τ ↦ lagrangianDv L (q τ) (deriv q τ) i) t) *
          (TauCeti.Manifold.variationField 𝓘(ℝ, Fin n → ℝ) Q t : Fin n → ℝ) i) 0 := by
  have hLat : ∀ t ∈ uIcc t₀ tf, ContDiffAt ℝ 2
      (Function.uncurry (fun _ : ℝ ↦ L)) (t, (Q 0 t, deriv (Q 0) t)) :=
    fun _ _ ↦ (hL.comp contDiff_snd).contDiffAt
  refine (hQ.hasDerivAt_lagrangianAction hLat).congr_deriv (integral_congr fun t ht ↦ ?_)
  have hvf : (TauCeti.Manifold.variationField 𝓘(ℝ, Fin n → ℝ) Q t : Fin n → ℝ) =
      deriv (fun s ↦ Q s t) 0 := by
    rw [TauCeti.Manifold.variationField_apply, TauCeti.Manifold.curveVelocity_eq_deriv]
  rw [hQ0, hvf]
  have hqat : ContDiffAt ℝ 2 q t :=
    contMDiffAt_iff_contDiffAt.mp (hQ0 ▸ hQ.contMDiffAt_apply_zero ht)
  have hpat : ContDiffAt ℝ 1 (fun r ↦ fderiv ℝ (fun u ↦ L (q r, u)) (deriv q r)) t :=
    TauCeti.contDiffAt_momentum hqat (hL.comp contDiff_snd).contDiffAt
  have hdv : ∀ i : Fin n, deriv (fun r ↦ lagrangianDv L (q r) (deriv q r) i) t =
      (deriv (fun r ↦ fderiv ℝ (fun u ↦ L (q r, u)) (deriv q r)) t) (Pi.single i 1) := fun i ↦ by
    let ev : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
    exact (ev.hasFDerivAt.comp_hasDerivAt t (hpat.differentiableAt one_ne_zero).hasDerivAt).deriv
  let φ : (Fin n → ℝ) →L[ℝ] ℝ := fderiv ℝ (fun y ↦ L (y, deriv q t)) (q t) -
    deriv (fun r ↦ fderiv ℝ (fun u ↦ L (q r, u)) (deriv q r)) t
  let w : Fin n → ℝ := deriv (fun s ↦ Q s t) 0
  have hlin : φ w = ∑ i : Fin n, φ (Pi.single i 1) * w i := by
    conv_lhs => rw [show w = ∑ i : Fin n, w i • (Pi.single i (1 : ℝ) : Fin n → ℝ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  change φ w = _; rw [hlin]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [φ, w, lagrangianDq, hdv i]

/-- Continuous Lagrange–d'Alembert principle (`\eqref{LA-principle}`,
`\eqref{nonholonomic-principle}`, Def. 2.3) on `TauCeti.lagrangianAction` over general $C^2$
two-parameter fixed-endpoint variations `TauCeti.Manifold.IsFixedEndpointVariation` whose variation
field lies in $\ker A(q(t))$. -/
def IsContinuousLagrangeDAlembertStationary {m n : ℕ} (L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (Fe : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ) (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → Fin m → ℝ) (t₀ tf : ℝ) (q : ℝ → Fin n → ℝ) : Prop :=
  (∀ t ∈ Icc t₀ tf, (A (q t)).mulVec (deriv q t) + b (q t) = 0) ∧
    ∀ Q : ℝ → ℝ → Fin n → ℝ, Q 0 = q →
      TauCeti.Manifold.IsFixedEndpointVariation 𝓘(ℝ, Fin n → ℝ) 2 Q t₀ tf →
      (∀ t ∈ Icc t₀ tf,
        (A (q t)).mulVec (TauCeti.Manifold.variationField 𝓘(ℝ, Fin n → ℝ) Q t) = 0) →
      ∃ δS : ℝ,
        HasDerivAt (fun s : ℝ ↦ TauCeti.lagrangianAction (fun _ ↦ L) (Q s) t₀ tf) δS 0 ∧
          δS + ∫ t in t₀..tf, ∑ i : Fin n, Fe (q t, deriv q t) i *
            (TauCeti.Manifold.variationField 𝓘(ℝ, Fin n → ℝ) Q t : Fin n → ℝ) i = 0

/-- Forced nonholonomic continuous Euler–Lagrange equations with Lagrange multipliers. -/
def IsContinuousNonholonomicEL {m n : ℕ} (L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (Fe : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ) (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → Fin m → ℝ) (t₀ tf : ℝ) (q : ℝ → Fin n → ℝ) : Prop :=
  (∀ t ∈ Icc t₀ tf, (A (q t)).mulVec (deriv q t) + b (q t) = 0) ∧
    ∀ t ∈ Icc t₀ tf, ∃ lam : Fin m → ℝ, ∀ i : Fin n,
      continuousForcedELResidual L Fe q t i = ∑ j : Fin m, lam j * A (q t) j i

lemma isContinuousNonholonomicEL_iff {m n : ℕ} (L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (Fe : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ) (A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin n → ℝ) → Fin m → ℝ) (t₀ tf : ℝ) (q : ℝ → Fin n → ℝ) :
    IsContinuousNonholonomicEL L Fe A b t₀ tf q ↔
      (∀ t ∈ Icc t₀ tf, (A (q t)).mulVec (deriv q t) + b (q t) = 0) ∧
        ∀ t ∈ Icc t₀ tf, ∃ lam : Fin m → ℝ, ∀ i : Fin n,
          continuousForcedELResidual L Fe q t i = ∑ j : Fin m, lam j * A (q t) j i := Iff.rfl

/-- Continuous Lagrange–d'Alembert Principle equivalence on $[t_0, t_f]$ ($t_0 < t_f$). -/
theorem isStationary_lagrangeDAlembert_iff {m n : ℕ} {L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {Fe : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ} {A : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ}
    {b : (Fin n → ℝ) → Fin m → ℝ} {t₀ tf : ℝ} {q : ℝ → Fin n → ℝ} (ht : t₀ < tf)
    (hL : ContDiff ℝ 2 L) (hFe : Continuous Fe) (hA : ContDiff ℝ 1 A) (hq : ContDiff ℝ 2 q)
    (hrank : ∀ t ∈ Icc t₀ tf, IsUnit (A (q t) * (A (q t))ᵀ).det) :
    IsContinuousLagrangeDAlembertStationary L Fe A b t₀ tf q ↔
      IsContinuousNonholonomicEL L Fe A b t₀ tf q := by
  let Lc : Jet n → ℝ := fun p ↦ L p.1; have hLc : ContDiff ℝ 2 Lc := hL.comp contDiff_fst
  let E : ℝ → Vec n := fun t i ↦ continuousForcedELResidual L Fe q t i
  have hFe_c := hFe.comp (hq.continuous.prodMk (c0_deriv (hq.of_le one_le_two)))
  have hdv_cd : ∀ i, ContDiff ℝ 1 (fun t ↦ lagrangianDv L (q t) (deriv q t) i) :=
    fun i ↦ cd_cDv hLc hq (z := fun _ ↦ 0) contDiff_const i
  have hdq_c : ∀ i, Continuous (fun t ↦ lagrangianDq L (q t) (deriv q t) i) :=
    fun i ↦ cont_cDq hLc (hq.of_le one_le_two) (z := fun _ ↦ 0) continuous_const i
  have hE_c : ContinuousOn E (Icc t₀ tf) := continuousOn_pi.mpr fun i ↦
    (((c0_deriv (hdv_cd i)).sub (hdq_c i)).sub (continuous_pi_iff.mp hFe_c i)).continuousOn
  refine ⟨fun ⟨hfeas, hstat⟩ ↦ ⟨hfeas, fundamental_lemma_constrained_cutoff (μ := fun _ ↦ 1)
      (E := E) ht hA (hq.of_le one_le_two) hrank continuousOn_const (fun _ _ ↦ zero_lt_one) hE_c
      fun a b η ht₀a hbtf hη ha hb hker ↦ ?_⟩,
    fun ⟨hfeas, hel⟩ ↦ ⟨hfeas, fun Q hQ0 hQ hker ↦
      ⟨_, hasDerivAt_lagrangianAction_coord hL hQ0 hQ, ?_⟩⟩⟩
  · obtain ⟨Q, hQ0, hQ, hvf⟩ := exists_fixedEndpointVariation_of_cutoff hq ht₀a hbtf hη ha hb
    rcases hstat Q hQ0 hQ (fun t hm ↦ by rw [hvf t]; exact hker t hm) with ⟨δS, hdS, hsum0⟩
    have hdS' := (hasDerivAt_lagrangianAction_coord hL hQ0 hQ).unique hdS
    simp only [hvf] at hdS' hsum0; rw [← hdS'] at hsum0
    have hi1 : IntervalIntegrable (fun t ↦ ∑ i, (lagrangianDq L (q t) (deriv q t) i -
        deriv (fun τ ↦ lagrangianDv L (q τ) (deriv q τ) i) t) * η t i) volume t₀ tf :=
      (cont_sum Finset.univ fun i _ ↦ ((hdq_c i).sub (c0_deriv (hdv_cd i))).mul
        (contDiff_pi.mp hη i).continuous).intervalIntegrable t₀ tf
    have hi2 : IntervalIntegrable (fun t ↦ ∑ i, Fe (q t, deriv q t) i * η t i) volume t₀ tf :=
      (cont_sum Finset.univ fun i _ ↦ (continuous_pi_iff.mp hFe_c i).mul
        (contDiff_pi.mp hη i).continuous).intervalIntegrable t₀ tf
    have hid : (∫ t in t₀..tf, ∑ i : Fin n, (lagrangianDq L (q t) (deriv q t) i -
          deriv (fun τ ↦ lagrangianDv L (q τ) (deriv q τ) i) t) * η t i) +
        (∫ t in t₀..tf, ∑ i : Fin n, Fe (q t, deriv q t) i * η t i) =
        -(∫ t in t₀..tf, (1 : ℝ) * ∑ i : Fin n, E t i * η t i) := by
      rw [← integral_add hi1 hi2, ← integral_neg]; refine integral_congr fun t _ ↦ ?_
      simp only [one_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [E]; ring
    linarith
  · have hcongr : (∫ t in t₀..tf, ∑ i : Fin n, (lagrangianDq L (q t) (deriv q t) i -
          deriv (fun τ ↦ lagrangianDv L (q τ) (deriv q τ) i) t) *
            (TauCeti.Manifold.variationField 𝓘(ℝ, Fin n → ℝ) Q t : Fin n → ℝ) i) =
        -(∫ t in t₀..tf, ∑ i : Fin n, Fe (q t, deriv q t) i *
          (TauCeti.Manifold.variationField 𝓘(ℝ, Fin n → ℝ) Q t : Fin n → ℝ) i) := by
      rw [← integral_neg]; refine integral_congr fun t ht_mem ↦ ?_
      rw [uIcc_of_le ht.le] at ht_mem; rcases hel t ht_mem with ⟨lam, hEt⟩
      let w : Fin n → ℝ := TauCeti.Manifold.variationField 𝓘(ℝ, Fin n → ℝ) Q t
      have h0 : ∑ i : Fin n, E t i * w i = ∑ j : Fin m, lam j * ((A (q t)).mulVec w j) := by
        dsimp only [E]
        simp only [hEt, Finset.sum_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hw0 : ∑ i : Fin n, E t i * w i = 0 := by simp [h0, w, hker t ht_mem]
      have hsplit : (∑ i : Fin n, (lagrangianDq L (q t) (deriv q t) i -
            deriv (fun τ ↦ lagrangianDv L (q τ) (deriv q τ) i) t) * w i) +
          ∑ i : Fin n, Fe (q t, deriv q t) i * w i = -(∑ i : Fin n, E t i * w i) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [E]; ring
      linarith
    linarith

/-- Continuous Hamilton's Principle (`\label{Hamilton-Principle}`, Def. 2.2) on $[t_0, t_f]$
($t_0 < t_f$), bridging `TauCeti.IsActionStationary` directly to `IsContinuousEulerLagrange`. -/
theorem isStationary_continuousAction_iff_eulerLagrange {n : ℕ}
    {L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} {t₀ tf : ℝ} {q : ℝ → Fin n → ℝ}
    (ht : t₀ < tf) (hL : ContDiff ℝ 2 L) (hq : ContDiff ℝ 2 q) :
    TauCeti.IsActionStationary 2 (fun _ ↦ L) q t₀ tf ↔ IsContinuousEulerLagrange L t₀ tf q := by
  have hiff := isStationary_lagrangeDAlembert_iff (Fe := fun _ ↦ 0)
    (A := fun _ : Fin n → ℝ ↦ (0 : Matrix (Fin 0) (Fin n) ℝ)) (b := fun _ ↦ 0)
    ht hL continuous_const contDiff_const hq fun _ _ ↦ isUnit_zero_det
  refine ⟨fun hstat t hm i ↦ ?_, fun hel ↦ ⟨fun _ _ ↦ hq.contDiffAt, fun {Q} hQ0 hQ ↦ ?_⟩⟩
  · rcases (hiff.mp ⟨fun _ _ ↦ Subsingleton.elim _ _,
      fun Q hQ0 hQ _ ↦ ⟨0, hstat.hasDerivAt hQ0 hQ, by simp⟩⟩).2 t hm with ⟨_, hlam⟩
    simpa using hlam i
  · rcases (hiff.mpr ⟨fun _ _ ↦ Subsingleton.elim _ _,
      fun t hm ↦ ⟨Fin.elim0, fun i ↦ by simpa using hel t hm i⟩⟩).2 Q hQ0 hQ
      (fun _ _ ↦ Subsingleton.elim _ _) with ⟨δS, hdS, h0⟩
    rwa [show δS = 0 by simpa using h0] at hdS

/-- Nonholonomic contact constraint matrix $A(q) = \begin{pmatrix} 0 & -q_0 & 1 \end{pmatrix}$. -/
def remarkConstraintMatrix (q : Fin 3 → ℝ) : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ i ↦ ![0, -(q 0), 1] i

/-- Admissible variation $\eta$ whose perturbed curves $q + s\eta$ violate $A(q)\dot{q}=0$. -/
theorem exists_perturbedCurve_violating_nonholonomic_constraint :
    ∃ q η : ℝ → Fin 3 → ℝ, ContDiff ℝ 2 q ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (remarkConstraintMatrix (q t)).mulVec (deriv q t) = 0) ∧
      IsAdmissiblePathVariation remarkConstraintMatrix 0 1 q η ∧
      ∀ s : ℝ, s ≠ 0 → ∃ t ∈ Icc (0 : ℝ) 1,
        (remarkConstraintMatrix (q t + s • η t)).mulVec (deriv (fun τ ↦ q τ + s • η τ) t) ≠ 0 := by
  let q : ℝ → Fin 3 → ℝ := fun _ ↦ 0; let η : ℝ → Fin 3 → ℝ := fun t ↦ ![t - t ^ 2, t - t ^ 2, 0]
  have hη_cd : ContDiff ℝ 1 η := contDiff_pi.mpr fun i ↦ by fin_cases i <;> (dsimp [η]; fun_prop)
  refine ⟨q, η, contDiff_const, fun t _ ↦ by simp [show deriv q t = 0 by dsimp [q]; simp],
    ⟨⟨hη_cd, by ext i; fin_cases i <;> simp [η], by ext i; fin_cases i <;> simp [η]⟩,
      fun _ _ ↦ by ext j; fin_cases j; simp [remarkConstraintMatrix, q, η, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]⟩, fun s hs ↦ ⟨1 / 4, ⟨by norm_num, by norm_num⟩,
      fun hzero ↦ ?_⟩⟩
  have hp : HasDerivAt (fun τ : ℝ ↦ τ - τ ^ 2) (1 / 2) (1 / 4) := by
    have h0 := (hasDerivAt_id (1 / 4 : ℝ)).fun_sub ((hasDerivAt_id (1 / 4 : ℝ)).fun_pow 2)
    dsimp only [id] at h0; convert h0 using 1; norm_num
  have hdη : HasDerivAt η ![1 / 2, 1 / 2, 0] (1 / 4) := hasDerivAt_pi.mpr fun i ↦ by
    fin_cases i <;> dsimp [η]
    · exact hp
    · exact hp
    · exact hasDerivAt_const (1 / 4 : ℝ) (0 : ℝ)
  have hd : deriv (fun τ ↦ q τ + s • η τ) (1 / 4) = 0 + s • ![1 / 2, 1 / 2, 0] :=
    ((hasDerivAt_const (1 / 4 : ℝ) (0 : Fin 3 → ℝ)).add (hdη.const_smul s) :
      HasDerivAt (fun τ ↦ q τ + s • η τ) _ (1 / 4)).deriv
  have h0 := congr_fun hzero 0; rw [hd] at h0
  simp only [remarkConstraintMatrix, q, η, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.zero_apply,
    Pi.smul_apply, smul_eq_mul, zero_add] at h0
  change 0 * _ + -(s * (1 / 4 - (1 / 4) ^ 2)) * (s * (1 / 2)) + 1 * (s * 0) = 0 at h0
  norm_num at h0; exact hs h0

end Papers.arxiv_2210_07388
