module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Antonio García, R. Abraham
   Sánchez-Isidro, "$\sqrt{T\bar{T}}$-deformed oscillator inspired by ModMax", arXiv:2209.06296
   (v1), https://arxiv.org/abs/2209.06296. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2209_06296.Basic
public import Papers.arxiv_2209_06296.PerturbativeFlow
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Canonical Cotangent Symmetries, Homogeneity, and Frequency Gradients

This module formalizes the canonical cotangent symplectic formulation, coordinate and momentum
Poisson brackets, deformed Noether symmetry generators at finite and all orders, bivariate
degree-$1$ homogeneity of the Hamiltonian, and Riesz partial-derivative cancellations for the
oscillator frequencies $(A, B)$ (`arXiv:2209.06296v2`) on
`TauCeti.strongDualCotangentSymplecticForm` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_06296.toCotangent`, `fromCotangentP`, `cotangentEquiv`, `cotangentObs`:
  identification of Euclidean phase space with the canonical cotangent bundle and lifting of
  scalar observables, with bridge theorems `hamiltonianVectorField_cotangentObs_of_phaseGrad` and
  `poissonBracket_cotangentObs_of_phaseGrad`.
* `Papers.arxiv_2209_06296.coordObs`, `momObs`: canonical coordinate and momentum observables,
  their Poisson brackets with `dualityCharge` and `rotCharge`, and Hamiltonian vector fields of
  `dualityOrder`, `rotOrder`, `deformedDualityCharge`, and `deformedRotCharge`.
* `Papers.arxiv_2209_06296.homogHamiltonian`, `gradQFreqA`, `gradPFreqA`, `gradQFreqB`,
  `gradPFreqB`: degree-$1$ homogeneous bivariate Hamiltonian, Euler identity, Riesz gradients of
  `(freqA, freqB)`, and partial-derivative cancellations $s \nabla A + j \nabla B = 0$.

## Source correspondence

* Section 2.2 (`2209.06296v2.tex:219-225, 250-256, 275-281, 308-314`): Poisson brackets of
  canonical coordinates with $(s_0, j_0)$ and deformed symmetry generators at finite and all
  orders.
* Appendix B (`2209.06296v2.tex:922-946`): degree-$1$ homogeneity
  in $(s, j)$ and gradient cancellations $s \nabla_p A + j \nabla_p B = 0$,
  $s \nabla_q A + j \nabla_q B = 0$.

## Formalization notes

* In `2209.06296v2.tex:224`, the second Poisson bracket $[p^i, j_0]$ is printed as
  $-\epsilon^{ij} p^j$; since $j_0 = \epsilon^{kl} p^k q^l = \langle p, \mathrm{rot90}\, q
  \rangle$, its momentum bracket has sign $+\epsilon^{ij} p^j = (\mathrm{rot90}\, p)_i$
  (`poissonBracket_momObs_rotCharge`; see `Papers/arxiv_2209_06296/README.md`).
-/

public section

namespace Papers.arxiv_2209_06296

open scoped RealInnerProductSpace

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Cotangent2" => EuclideanSpace ℝ (Fin 2) × StrongDual ℝ (EuclideanSpace ℝ (Fin 2))

/-! ### Cotangent phase-space identification and symplectic bridge lemmas -/

/-- Embedding of configuration-momentum pairs $(q, p)$ into the canonical cotangent bundle via
`InnerProductSpace.toDual`. -/
noncomputable def toCotangent (q p : Vec2) : Cotangent2 :=
  (q, InnerProductSpace.toDual ℝ Vec2 p)

theorem toCotangent_def : toCotangent = fun q p ↦ (q, InnerProductSpace.toDual ℝ Vec2 p) := (rfl)

@[simp]
theorem toCotangent_apply (q p : Vec2) :
    toCotangent q p = (q, InnerProductSpace.toDual ℝ Vec2 p) := (rfl)

/-- Extraction of the Euclidean momentum vector from a cotangent phase-space point. -/
noncomputable def fromCotangentP (z : Cotangent2) : Vec2 :=
  (InnerProductSpace.toDual ℝ Vec2).symm z.2

theorem fromCotangentP_def :
    fromCotangentP = fun z ↦ (InnerProductSpace.toDual ℝ Vec2).symm z.2 := (rfl)

@[simp]
theorem fromCotangentP_apply (z : Cotangent2) :
    fromCotangentP z = (InnerProductSpace.toDual ℝ Vec2).symm z.2 := (rfl)

theorem fromCotangentP_toCotangent (q p : Vec2) : fromCotangentP (toCotangent q p) = p := by simp

/-- Continuous linear equivalence between Euclidean phase space and the cotangent bundle. -/
noncomputable def cotangentEquiv : (Vec2 × Vec2) ≃L[ℝ] Cotangent2 :=
  (ContinuousLinearEquiv.refl ℝ Vec2).prodCongr
    (InnerProductSpace.toDual ℝ Vec2).toContinuousLinearEquiv

@[simp]
theorem cotangentEquiv_apply (x : Vec2 × Vec2) : cotangentEquiv x = toCotangent x.1 x.2 := (rfl)

@[simp]
theorem cotangentEquiv_symm_apply (z : Cotangent2) :
    cotangentEquiv.symm z = (z.1, fromCotangentP z) := (rfl)

/-- Lift of a Euclidean phase-space function $F(q, p)$ to an observable on the cotangent bundle. -/
noncomputable def cotangentObs (F : Vec2 → Vec2 → ℝ) : Cotangent2 → ℝ :=
  fun z ↦ F z.1 (fromCotangentP z)

theorem cotangentObs_def (F : Vec2 → Vec2 → ℝ) :
    cotangentObs F = fun z ↦ F z.1 (fromCotangentP z) := (rfl)

@[simp]
theorem cotangentObs_apply (F : Vec2 → Vec2 → ℝ) (z : Cotangent2) :
    cotangentObs F z = F z.1 (fromCotangentP z) := (rfl)

theorem cotangentObs_toCotangent (F : Vec2 → Vec2 → ℝ) (q p : Vec2) :
    cotangentObs F (toCotangent q p) = F q p := by simp

/-- Continuous linear functional on Euclidean phase space with Riesz gradients `(gq, gp)`. -/
noncomputable def phaseGradCLM (gq gp : Vec2) : Vec2 × Vec2 →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ Vec2 gq).coprod (InnerProductSpace.toDual ℝ Vec2 gp)

@[simp]
theorem phaseGradCLM_apply (gq gp : Vec2) (w : Vec2 × Vec2) :
    phaseGradCLM gq gp w = ⟪gq, w.1⟫ + ⟪gp, w.2⟫ := by
  simp [phaseGradCLM, ContinuousLinearMap.coprod_apply, InnerProductSpace.toDual_apply_apply]

theorem hasFDerivAt_cotangentObs_of_phaseGrad {F : Vec2 → Vec2 → ℝ} {q p gq gp : Vec2}
    (hF : HasFDerivAt (fun x : Vec2 × Vec2 ↦ F x.1 x.2) (phaseGradCLM gq gp) (q, p)) :
    HasFDerivAt (cotangentObs F)
      ((phaseGradCLM gq gp).comp cotangentEquiv.symm.toContinuousLinearMap) (toCotangent q p) := by
  have heq : cotangentObs F = (fun x : Vec2 × Vec2 ↦ F x.1 x.2) ∘ cotangentEquiv.symm := by
    ext z; simp
  have hpt : cotangentEquiv.symm (toCotangent q p) = (q, p) := by simp
  exact heq ▸ (hpt ▸ hF).comp (toCotangent q p) cotangentEquiv.symm.hasFDerivAt

theorem hasFDerivAt_slice_q_of_phaseGrad {F : Vec2 → Vec2 → ℝ} {q p gq gp : Vec2}
    (hF : HasFDerivAt (fun x : Vec2 × Vec2 ↦ F x.1 x.2) (phaseGradCLM gq gp) (q, p)) :
    HasFDerivAt (fun y ↦ F y p) (InnerProductSpace.toDual ℝ Vec2 gq) q := by
  have hin : HasFDerivAt (fun y : Vec2 ↦ (y, p)) (ContinuousLinearMap.inl ℝ Vec2 Vec2) q :=
    hasFDerivAt_prodMk_left q p
  refine (hF.comp q hin).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

theorem hasFDerivAt_slice_p_of_phaseGrad {F : Vec2 → Vec2 → ℝ} {q p gq gp : Vec2}
    (hF : HasFDerivAt (fun x : Vec2 × Vec2 ↦ F x.1 x.2) (phaseGradCLM gq gp) (q, p)) :
    HasFDerivAt (fun u ↦ F q u) (InnerProductSpace.toDual ℝ Vec2 gp) p := by
  have hin : HasFDerivAt (fun u : Vec2 ↦ (q, u)) (ContinuousLinearMap.inr ℝ Vec2 Vec2) p :=
    hasFDerivAt_prodMk_right q p
  refine (hF.comp p hin).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-- Bridge theorem computing the canonical cotangent Hamiltonian vector field of `cotangentObs F`
from its Riesz partial gradients `(gq, gp)`. -/
theorem hamiltonianVectorField_cotangentObs_of_phaseGrad {F : Vec2 → Vec2 → ℝ} {q p gq gp : Vec2}
    (hF : HasFDerivAt (fun x : Vec2 × Vec2 ↦ F x.1 x.2) (phaseGradCLM gq gp) (q, p)) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (cotangentObs F) (toCotangent q p) = toCotangent gp (-gq) := by
  symm
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff,
    (hasFDerivAt_cotangentObs_of_phaseGrad hF).fderiv]
  intro v
  rw [TauCeti.strongDualCotangentSymplecticForm_apply]
  have hv : v.2 gp = ⟪gp, fromCotangentP v⟫ := by
    have h2 : v.2 = InnerProductSpace.toDual ℝ Vec2 (fromCotangentP v) := by simp
    conv_lhs => rw [h2]
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  simp [hv, InnerProductSpace.toDual_apply_apply, sub_eq_add_neg, add_comm]

/-- Partial-derivative representation $(\partial_p F, -\partial_q F)$ of the canonical cotangent
Hamiltonian vector field. -/
theorem hamiltonianVectorField_cotangentObs_eq_fderiv {F : Vec2 → Vec2 → ℝ} {q p gq gp : Vec2}
    (hF : HasFDerivAt (fun x : Vec2 × Vec2 ↦ F x.1 x.2) (phaseGradCLM gq gp) (q, p)) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (cotangentObs F) (toCotangent q p) =
      toCotangent ((InnerProductSpace.toDual ℝ Vec2).symm (fderiv ℝ (fun u ↦ F q u) p))
        (-(InnerProductSpace.toDual ℝ Vec2).symm (fderiv ℝ (fun y ↦ F y p) q)) := by
  rw [(hasFDerivAt_slice_p_of_phaseGrad hF).fderiv, (hasFDerivAt_slice_q_of_phaseGrad hF).fderiv,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  exact hamiltonianVectorField_cotangentObs_of_phaseGrad hF

/-- Bridge theorem computing the canonical cotangent Poisson bracket of two lifted observables from
their Riesz partial gradients. -/
theorem poissonBracket_cotangentObs_of_phaseGrad {F G : Vec2 → Vec2 → ℝ}
    {q p gqF gpF gqG gpG : Vec2}
    (hF : HasFDerivAt (fun x : Vec2 × Vec2 ↦ F x.1 x.2) (phaseGradCLM gqF gpF) (q, p))
    (hG : HasFDerivAt (fun x : Vec2 × Vec2 ↦ G x.1 x.2) (phaseGradCLM gqG gpG) (q, p)) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (cotangentObs F) (cotangentObs G) (toCotangent q p) = ⟪gqF, gpG⟫ - ⟪gpF, gqG⟫ := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    (hasFDerivAt_cotangentObs_of_phaseGrad hF).fderiv,
    hamiltonianVectorField_cotangentObs_of_phaseGrad hG]
  simp [sub_eq_add_neg]

theorem hasDerivAt_toCotangent {q p : ℝ → Vec2} {q' p' : Vec2} {t : ℝ}
    (hq : HasDerivAt q q' t) (hp : HasDerivAt p p' t) :
    HasDerivAt (fun s ↦ toCotangent (q s) (p s)) (toCotangent q' p') t := by
  have heq : (fun s ↦ toCotangent (q s) (p s)) = cotangentEquiv ∘ fun s ↦ (q s, p s) := by
    ext s <;> simp
  exact heq ▸ cotangentEquiv.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk hq hp)

/-! ### Phase-space gradient and bivariate $(s, j)$ chain-rule helpers -/

theorem phaseGrad_dualityCharge (q p : Vec2) :
    HasFDerivAt (fun x : Vec2 × Vec2 ↦ dualityCharge x.1 x.2) (phaseGradCLM q p) (q, p) := by
  simp only [dualityCharge_def]
  exact (((hasFDerivAt_snd.norm_sq).add (hasFDerivAt_fst.norm_sq)).const_mul
    (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp; ring)

theorem phaseGrad_rotCharge (q p : Vec2) :
    HasFDerivAt (fun x : Vec2 × Vec2 ↦ rotCharge x.1 x.2)
      (phaseGradCLM (-rot90 p) (rot90 q)) (q, p) := by
  simp only [rotCharge_def]
  have hp : HasFDerivAt (fun x : Vec2 × Vec2 ↦ x.2) (ContinuousLinearMap.snd ℝ Vec2 Vec2) (q, p) :=
    hasFDerivAt_snd
  have hrot : HasFDerivAt (fun x : Vec2 × Vec2 ↦ rot90 x.1)
      (rot90.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ Vec2 Vec2)) (q, p) :=
    rot90.toContinuousLinearMap.hasFDerivAt.comp (q, p) hasFDerivAt_fst
  refine (hp.inner ℝ hrot).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  change ⟪p, rot90 w.1⟫ + ⟪w.2, rot90 q⟫ = ⟪-rot90 p, w.1⟫ + ⟪rot90 q, w.2⟫
  rw [inner_neg_left, inner_rot90_left p w.1, real_inner_comm (rot90 q) w.2]
  ring

/-- Continuous linear functional $(u, v) \mapsto a u + b v$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def sjCLM (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp]
theorem sjCLM_apply (a b : ℝ) (z : ℝ × ℝ) : sjCLM a b z = a * z.1 + b * z.2 := by
  simp [sjCLM]

theorem phaseGrad_of_sj {Ψ : ℝ × ℝ → ℝ} {a b : ℝ} {q p : Vec2}
    (hΨ : HasFDerivAt Ψ (sjCLM a b) (dualityCharge q p, rotCharge q p)) :
    HasFDerivAt (fun x : Vec2 × Vec2 ↦ Ψ (dualityCharge x.1 x.2, rotCharge x.1 x.2))
      (phaseGradCLM (a • q - b • rot90 p) (a • p + b • rot90 q)) (q, p) := by
  have hsj := (phaseGrad_dualityCharge q p).prodMk (phaseGrad_rotCharge q p)
  refine (hΨ.comp (q, p) hsj).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp [inner_add_left, inner_sub_left, inner_smul_left, inner_neg_left]
  ring

theorem hasFDerivAt_sj_sqrt {s j : ℝ} (hpos : 0 < s ^ 2 - j ^ 2) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 - z.2 ^ 2))
      (sjCLM (s / Real.sqrt (s ^ 2 - j ^ 2)) (-j / Real.sqrt (s ^ 2 - j ^ 2))) (s, j) := by
  have hd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2 - z.2 ^ 2) (sjCLM (2 * s) (-2 * j)) (s, j) :=
    (((hasFDerivAt_fst (𝕜 := ℝ)).pow 2).sub ((hasFDerivAt_snd (𝕜 := ℝ)).pow 2)).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp; ring)
  exact ((Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp_hasFDerivAt (s, j) hd).congr_fderiv
    (ContinuousLinearMap.ext fun z ↦ by simp [div_eq_mul_inv]; ring)

private theorem hasFDerivAt_sj_fst_div_sqrt {s j : ℝ} (hpos : 0 < s ^ 2 - j ^ 2) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2))
      (sjCLM (-j ^ 2 / Real.sqrt (s ^ 2 - j ^ 2) ^ 3)
        (s * j / Real.sqrt (s ^ 2 - j ^ 2) ^ 3)) (s, j) := by
  have hΔ_ne : Real.sqrt (s ^ 2 - j ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hΔ_sq : Real.sqrt (s ^ 2 - j ^ 2) ^ 2 = s ^ 2 - j ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hinv := (hasDerivAt_inv hΔ_ne).comp_hasFDerivAt (s, j) (hasFDerivAt_sj_sqrt hpos)
  have hmul : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 * (Real.sqrt (z.1 ^ 2 - z.2 ^ 2))⁻¹) _ (s, j) :=
    (hasFDerivAt_fst (𝕜 := ℝ)).mul hinv
  simpa only [div_eq_mul_inv] using hmul.congr_fderiv (ContinuousLinearMap.ext fun z ↦ by
    simp
    field_simp [hΔ_ne]
    linear_combination z.1 * hΔ_sq)

private theorem hasFDerivAt_sj_snd_div_sqrt {s j : ℝ} (hpos : 0 < s ^ 2 - j ^ 2) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2))
      (sjCLM (-s * j / Real.sqrt (s ^ 2 - j ^ 2) ^ 3)
        (s ^ 2 / Real.sqrt (s ^ 2 - j ^ 2) ^ 3)) (s, j) := by
  have hΔ_ne : Real.sqrt (s ^ 2 - j ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hΔ_sq : Real.sqrt (s ^ 2 - j ^ 2) ^ 2 = s ^ 2 - j ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hinv := (hasDerivAt_inv hΔ_ne).comp_hasFDerivAt (s, j) (hasFDerivAt_sj_sqrt hpos)
  have hmul : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 * (Real.sqrt (z.1 ^ 2 - z.2 ^ 2))⁻¹) _ (s, j) :=
    (hasFDerivAt_snd (𝕜 := ℝ)).mul hinv
  simpa only [div_eq_mul_inv] using hmul.congr_fderiv (ContinuousLinearMap.ext fun z ↦ by
    simp
    field_simp [hΔ_ne]
    linear_combination z.2 * hΔ_sq)

theorem inner_span_duality_rot_eq_zero (q p : Vec2) (a b c d : ℝ) :
    ⟪a • q - b • rot90 p, c • p + d • rot90 q⟫ -
      ⟪a • p + b • rot90 q, c • q - d • rot90 p⟫ = 0 := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, inner_rot90_self, inner_self_rot90, mul_zero, add_zero,
    zero_add, sub_zero, inner_rot90_rot90]
  rw [real_inner_comm p q]
  ring

/-! ### Coordinate observables, Poisson brackets, and deformed symmetry generators -/

/-- The $i$-th canonical position observable $z \mapsto q^i$ on the cotangent bundle. -/
noncomputable def coordObs (i : Fin 2) : Cotangent2 → ℝ := cotangentObs fun q _ ↦ q i

theorem coordObs_def (i : Fin 2) : coordObs i = cotangentObs fun q _ ↦ q i := (rfl)

@[simp]
theorem coordObs_apply (i : Fin 2) (z : Cotangent2) : coordObs i z = z.1 i := (rfl)

/-- The $i$-th canonical momentum observable $z \mapsto p^i$ on the cotangent bundle. -/
noncomputable def momObs (i : Fin 2) : Cotangent2 → ℝ := cotangentObs fun _ p ↦ p i

theorem momObs_def (i : Fin 2) : momObs i = cotangentObs fun _ p ↦ p i := (rfl)

@[simp]
theorem momObs_apply (i : Fin 2) (z : Cotangent2) : momObs i z = fromCotangentP z i := (rfl)

private theorem inner_single_one (i : Fin 2) (v : Vec2) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i := by
  rw [inner_eq_two]; fin_cases i <;> simp

private theorem phaseGrad_coord (i : Fin 2) (q p : Vec2) :
    HasFDerivAt (fun x : Vec2 × Vec2 ↦ x.1 i) (phaseGradCLM (EuclideanSpace.single i 1) 0) (q, p) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.fst ℝ Vec2 Vec2)).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ by simp [inner_single_one])

private theorem phaseGrad_mom (i : Fin 2) (q p : Vec2) :
    HasFDerivAt (fun x : Vec2 × Vec2 ↦ x.2 i) (phaseGradCLM 0 (EuclideanSpace.single i 1)) (q, p) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.snd ℝ Vec2 Vec2)).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ by simp [inner_single_one])

/-- Duality symmetry generator on position: $\{q^i, s_0\} = p^i$. -/
theorem poissonBracket_coordObs_dualityCharge (i : Fin 2) (q p : Vec2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (coordObs i) (cotangentObs dualityCharge) (toCotangent q p) = p i := by
  rw [coordObs_def,
    poissonBracket_cotangentObs_of_phaseGrad (phaseGrad_coord i q p) (phaseGrad_dualityCharge q p)]
  simp [inner_single_one]

/-- Duality symmetry generator on momentum: $\{p^i, s_0\} = -q^i$. -/
theorem poissonBracket_momObs_dualityCharge (i : Fin 2) (q p : Vec2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (momObs i) (cotangentObs dualityCharge) (toCotangent q p) = -q i := by
  rw [momObs_def,
    poissonBracket_cotangentObs_of_phaseGrad (phaseGrad_mom i q p) (phaseGrad_dualityCharge q p)]
  simp [inner_single_one]

/-- Rotational symmetry generator on position: $\{q^i, j_0\} = \epsilon^{ij} q^j$. -/
theorem poissonBracket_coordObs_rotCharge (i : Fin 2) (q p : Vec2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (coordObs i) (cotangentObs rotCharge) (toCotangent q p) = rot90 q i := by
  rw [coordObs_def,
    poissonBracket_cotangentObs_of_phaseGrad (phaseGrad_coord i q p) (phaseGrad_rotCharge q p)]
  simp [inner_single_one]

/-- Rotational symmetry generator on momentum: $\{p^i, j_0\} = +\epsilon^{ij} p^j$. -/
theorem poissonBracket_momObs_rotCharge (i : Fin 2) (q p : Vec2) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
      (momObs i) (cotangentObs rotCharge) (toCotangent q p) = rot90 p i := by
  rw [momObs_def,
    poissonBracket_cotangentObs_of_phaseGrad (phaseGrad_mom i q p) (phaseGrad_rotCharge q p)]
  simp [inner_single_one]

private theorem phaseGrad_scaled_duality (c₁ c₂ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    HasFDerivAt (fun x : Vec2 × Vec2 ↦ dualityCharge x.1 x.2 *
        (c₁ - c₂ * dualityCharge x.1 x.2 /
          Real.sqrt (dualityCharge x.1 x.2 ^ 2 - rotCharge x.1 x.2 ^ 2)))
      (phaseGradCLM
        ((c₁ - c₂ * dualityCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) • q +
          (c₂ * dualityCharge q p * rotCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
            (rotCharge q p • q + dualityCharge q p • rot90 p))
        ((c₁ - c₂ * dualityCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) • p +
          (c₂ * dualityCharge q p * rotCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
            (rotCharge q p • p - dualityCharge q p • rot90 q))) (q, p) := by
  set s := dualityCharge q p; set j := rotCharge q p; set Δ := Real.sqrt (s ^ 2 - j ^ 2)
  have hΨ : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 * (c₁ - c₂ * (z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2))))
      (sjCLM ((c₁ - c₂ * s / Δ) + c₂ * s * j ^ 2 / Δ ^ 3) (-(c₂ * s ^ 2 * j / Δ ^ 3))) (s, j) := by
    have hf := (hasFDerivAt_const c₁ (s, j)).sub ((hasFDerivAt_sj_fst_div_sqrt hpos).const_mul c₂)
    exact ((hasFDerivAt_fst (𝕜 := ℝ)).mul hf).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp [div_eq_mul_inv]; ring)
  simpa only [mul_div_assoc] using (phaseGrad_of_sj hΨ).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ by
      simp [inner_add_left, inner_sub_left, inner_smul_left, s, j, Δ, div_eq_mul_inv]; ring)

private theorem phaseGrad_scaled_rot (c₁ c₂ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    HasFDerivAt (fun x : Vec2 × Vec2 ↦ rotCharge x.1 x.2 *
        (c₁ - c₂ * dualityCharge x.1 x.2 /
          Real.sqrt (dualityCharge x.1 x.2 ^ 2 - rotCharge x.1 x.2 ^ 2)))
      (phaseGradCLM
        (-((c₁ - c₂ * dualityCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) • rot90 p) +
          (c₂ * rotCharge q p ^ 2 /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
            (rotCharge q p • q + dualityCharge q p • rot90 p))
        ((c₁ - c₂ * dualityCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) • rot90 q +
          (c₂ * rotCharge q p ^ 2 /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
            (rotCharge q p • p - dualityCharge q p • rot90 q))) (q, p) := by
  set s := dualityCharge q p; set j := rotCharge q p; set Δ := Real.sqrt (s ^ 2 - j ^ 2)
  have hΨ : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 * (c₁ - c₂ * (z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2))))
      (sjCLM (c₂ * j ^ 3 / Δ ^ 3) ((c₁ - c₂ * s / Δ) - c₂ * s * j ^ 2 / Δ ^ 3)) (s, j) := by
    have hf := (hasFDerivAt_const c₁ (s, j)).sub ((hasFDerivAt_sj_fst_div_sqrt hpos).const_mul c₂)
    exact ((hasFDerivAt_snd (𝕜 := ℝ)).mul hf).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp [div_eq_mul_inv]; ring)
  simpa only [mul_div_assoc] using (phaseGrad_of_sj hΨ).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ by
      simp [inner_add_left, inner_sub_left, inner_smul_left, inner_neg_left, s, j, Δ,
        div_eq_mul_inv]; ring)

/-- Hamiltonian vector field of the $k$-th order deformed duality generator `dualityOrder k γ` in
explicit closed form and partial-derivative form $(\partial_p s_k, -\partial_q s_k)$. -/
theorem hamiltonianVectorField_dualityOrder (k : ℕ) (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (cotangentObs (dualityOrder k γ)) (toCotangent q p) =
      toCotangent
        ((evenHyperbolicTrunc k γ - oddHyperbolicTrunc k γ * dualityCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) • p +
          (oddHyperbolicTrunc k γ * dualityCharge q p * rotCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
            (rotCharge q p • p - dualityCharge q p • rot90 q))
        (-((evenHyperbolicTrunc k γ - oddHyperbolicTrunc k γ * dualityCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) • q +
          (oddHyperbolicTrunc k γ * dualityCharge q p * rotCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
            (rotCharge q p • q + dualityCharge q p • rot90 p))) := by
  have hrew : (fun x : Vec2 × Vec2 ↦ dualityOrder k γ x.1 x.2) = fun x ↦
      dualityCharge x.1 x.2 * (evenHyperbolicTrunc k γ -
        oddHyperbolicTrunc k γ * dualityCharge x.1 x.2 /
          Real.sqrt (dualityCharge x.1 x.2 ^ 2 - rotCharge x.1 x.2 ^ 2)) := by
    ext x; rw [dualityOrder_apply]
  exact hamiltonianVectorField_cotangentObs_of_phaseGrad (F := dualityOrder k γ)
    (hrew ▸ phaseGrad_scaled_duality (evenHyperbolicTrunc k γ) (oddHyperbolicTrunc k γ) hpos)

theorem hamiltonianVectorField_dualityOrder_eq_fderiv (k : ℕ) (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (cotangentObs (dualityOrder k γ)) (toCotangent q p) =
      toCotangent
        ((InnerProductSpace.toDual ℝ Vec2).symm (fderiv ℝ (fun u ↦ dualityOrder k γ q u) p))
        (-(InnerProductSpace.toDual ℝ Vec2).symm (fderiv ℝ (fun y ↦ dualityOrder k γ y p) q)) := by
  have hrew : (fun x : Vec2 × Vec2 ↦ dualityOrder k γ x.1 x.2) = fun x ↦
      dualityCharge x.1 x.2 * (evenHyperbolicTrunc k γ -
        oddHyperbolicTrunc k γ * dualityCharge x.1 x.2 /
          Real.sqrt (dualityCharge x.1 x.2 ^ 2 - rotCharge x.1 x.2 ^ 2)) := by
    ext x; rw [dualityOrder_apply]
  exact hamiltonianVectorField_cotangentObs_eq_fderiv (F := dualityOrder k γ)
    (hrew ▸ phaseGrad_scaled_duality (evenHyperbolicTrunc k γ) (oddHyperbolicTrunc k γ) hpos)

/-- Hamiltonian vector field of the $k$-th order deformed rotational generator `rotOrder k γ` in
explicit closed form and partial-derivative form $(\partial_p j_k, -\partial_q j_k)$. -/
theorem hamiltonianVectorField_rotOrder (k : ℕ) (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (cotangentObs (rotOrder k γ)) (toCotangent q p) =
      toCotangent
        ((evenHyperbolicTrunc k γ - oddHyperbolicTrunc k γ * dualityCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) • rot90 q +
          (oddHyperbolicTrunc k γ * rotCharge q p ^ 2 /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
            (rotCharge q p • p - dualityCharge q p • rot90 q))
        ((evenHyperbolicTrunc k γ - oddHyperbolicTrunc k γ * dualityCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2)) • rot90 p -
          (oddHyperbolicTrunc k γ * rotCharge q p ^ 2 /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
            (rotCharge q p • q + dualityCharge q p • rot90 p)) := by
  have hrew : (fun x : Vec2 × Vec2 ↦ rotOrder k γ x.1 x.2) = fun x ↦
      rotCharge x.1 x.2 * (evenHyperbolicTrunc k γ -
        oddHyperbolicTrunc k γ * dualityCharge x.1 x.2 /
          Real.sqrt (dualityCharge x.1 x.2 ^ 2 - rotCharge x.1 x.2 ^ 2)) := by
    ext x; rw [rotOrder_apply]
  rw [hamiltonianVectorField_cotangentObs_of_phaseGrad (F := rotOrder k γ)
    (hrew ▸ phaseGrad_scaled_rot (evenHyperbolicTrunc k γ) (oddHyperbolicTrunc k γ) hpos)]
  congr 1
  abel

theorem hamiltonianVectorField_rotOrder_eq_fderiv (k : ℕ) (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (cotangentObs (rotOrder k γ)) (toCotangent q p) =
      toCotangent ((InnerProductSpace.toDual ℝ Vec2).symm (fderiv ℝ (fun u ↦ rotOrder k γ q u) p))
        (-(InnerProductSpace.toDual ℝ Vec2).symm (fderiv ℝ (fun y ↦ rotOrder k γ y p) q)) := by
  have hrew : (fun x : Vec2 × Vec2 ↦ rotOrder k γ x.1 x.2) = fun x ↦
      rotCharge x.1 x.2 * (evenHyperbolicTrunc k γ -
        oddHyperbolicTrunc k γ * dualityCharge x.1 x.2 /
          Real.sqrt (dualityCharge x.1 x.2 ^ 2 - rotCharge x.1 x.2 ^ 2)) := by
    ext x; rw [rotOrder_apply]
  exact hamiltonianVectorField_cotangentObs_eq_fderiv (F := rotOrder k γ)
    (hrew ▸ phaseGrad_scaled_rot (evenHyperbolicTrunc k γ) (oddHyperbolicTrunc k γ) hpos)

/-- Hamiltonian vector field of the all-orders deformed duality generator `deformedDualityCharge`
in explicit closed form and partial-derivative form $(\partial_p s_\gamma,
-\partial_q s_\gamma)$. -/
theorem hamiltonianVectorField_deformedDualityCharge (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (cotangentObs (deformedDualityCharge γ)) (toCotangent q p) =
      toCotangent
        (freqA γ q p • p +
          (Real.sinh γ * dualityCharge q p * rotCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
            (rotCharge q p • p - dualityCharge q p • rot90 q))
        (-(freqA γ q p • q +
          (Real.sinh γ * dualityCharge q p * rotCharge q p /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
            (rotCharge q p • q + dualityCharge q p • rot90 p))) := by
  have hrew : (fun x : Vec2 × Vec2 ↦ deformedDualityCharge γ x.1 x.2) = fun x ↦
      dualityCharge x.1 x.2 * (Real.cosh γ - Real.sinh γ * dualityCharge x.1 x.2 /
        Real.sqrt (dualityCharge x.1 x.2 ^ 2 - rotCharge x.1 x.2 ^ 2)) := by
    ext x; rw [deformedDualityCharge_apply, mul_comm (dualityCharge x.1 x.2) (Real.sinh γ)]
  rw [hamiltonianVectorField_cotangentObs_of_phaseGrad (F := deformedDualityCharge γ)
    (hrew ▸ phaseGrad_scaled_duality (Real.cosh γ) (Real.sinh γ) hpos), freqA_apply,
    mul_comm (dualityCharge q p) (Real.sinh γ)]

theorem hamiltonianVectorField_deformedDualityCharge_eq_fderiv (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (cotangentObs (deformedDualityCharge γ)) (toCotangent q p) =
      toCotangent
        ((InnerProductSpace.toDual ℝ Vec2).symm (fderiv ℝ (fun u ↦ deformedDualityCharge γ q u) p))
        (-(InnerProductSpace.toDual ℝ Vec2).symm
          (fderiv ℝ (fun y ↦ deformedDualityCharge γ y p) q)) := by
  have hrew : (fun x : Vec2 × Vec2 ↦ deformedDualityCharge γ x.1 x.2) = fun x ↦
      dualityCharge x.1 x.2 * (Real.cosh γ - Real.sinh γ * dualityCharge x.1 x.2 /
        Real.sqrt (dualityCharge x.1 x.2 ^ 2 - rotCharge x.1 x.2 ^ 2)) := by
    ext x; rw [deformedDualityCharge_apply, mul_comm (dualityCharge x.1 x.2) (Real.sinh γ)]
  exact hamiltonianVectorField_cotangentObs_eq_fderiv (F := deformedDualityCharge γ)
    (hrew ▸ phaseGrad_scaled_duality (Real.cosh γ) (Real.sinh γ) hpos)

/-- Hamiltonian vector field of the all-orders deformed rotational generator `deformedRotCharge`
in explicit closed form and partial-derivative form $(\partial_p j_\gamma,
-\partial_q j_\gamma)$. -/
theorem hamiltonianVectorField_deformedRotCharge (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (cotangentObs (deformedRotCharge γ)) (toCotangent q p) =
      toCotangent
        (freqA γ q p • rot90 q +
          (Real.sinh γ * rotCharge q p ^ 2 /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
            (rotCharge q p • p - dualityCharge q p • rot90 q))
        (freqA γ q p • rot90 p -
          (Real.sinh γ * rotCharge q p ^ 2 /
            Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
            (rotCharge q p • q + dualityCharge q p • rot90 p)) := by
  have hrew : (fun x : Vec2 × Vec2 ↦ deformedRotCharge γ x.1 x.2) = fun x ↦
      rotCharge x.1 x.2 * (Real.cosh γ - Real.sinh γ * dualityCharge x.1 x.2 /
        Real.sqrt (dualityCharge x.1 x.2 ^ 2 - rotCharge x.1 x.2 ^ 2)) := by
    ext x; rw [deformedRotCharge_apply, mul_comm (dualityCharge x.1 x.2) (Real.sinh γ)]
  rw [hamiltonianVectorField_cotangentObs_of_phaseGrad (F := deformedRotCharge γ)
    (hrew ▸ phaseGrad_scaled_rot (Real.cosh γ) (Real.sinh γ) hpos), freqA_apply,
    mul_comm (dualityCharge q p) (Real.sinh γ)]
  congr 1
  abel

theorem hamiltonianVectorField_deformedRotCharge_eq_fderiv (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
      (cotangentObs (deformedRotCharge γ)) (toCotangent q p) =
      toCotangent
        ((InnerProductSpace.toDual ℝ Vec2).symm (fderiv ℝ (fun u ↦ deformedRotCharge γ q u) p))
        (-(InnerProductSpace.toDual ℝ Vec2).symm
          (fderiv ℝ (fun y ↦ deformedRotCharge γ y p) q)) := by
  have hrew : (fun x : Vec2 × Vec2 ↦ deformedRotCharge γ x.1 x.2) = fun x ↦
      rotCharge x.1 x.2 * (Real.cosh γ - Real.sinh γ * dualityCharge x.1 x.2 /
        Real.sqrt (dualityCharge x.1 x.2 ^ 2 - rotCharge x.1 x.2 ^ 2)) := by
    ext x; rw [deformedRotCharge_apply, mul_comm (dualityCharge x.1 x.2) (Real.sinh γ)]
  exact hamiltonianVectorField_cotangentObs_eq_fderiv (F := deformedRotCharge γ)
    (hrew ▸ phaseGrad_scaled_rot (Real.cosh γ) (Real.sinh γ) hpos)

/-! ### Homogeneity, gradient cancellation, Hamilton vector field, and involution -/

/-- Bivariate homogeneous Hamiltonian $H(\gamma, s, j) = s \cosh\gamma - \sqrt{s^2 - j^2}
\sinh\gamma$. -/
noncomputable def homogHamiltonian (γ s j : ℝ) : ℝ :=
  s * Real.cosh γ - Real.sqrt (s ^ 2 - j ^ 2) * Real.sinh γ

theorem homogHamiltonian_def :
    homogHamiltonian = fun γ s j ↦ s * Real.cosh γ - Real.sqrt (s ^ 2 - j ^ 2) * Real.sinh γ :=
  (rfl)

@[simp]
theorem homogHamiltonian_apply (γ s j : ℝ) :
    homogHamiltonian γ s j = s * Real.cosh γ - Real.sqrt (s ^ 2 - j ^ 2) * Real.sinh γ := (rfl)

theorem deformedHamiltonian_eq_homogHamiltonian (γ : ℝ) (q p : Vec2) :
    deformedHamiltonian γ q p = homogHamiltonian γ (dualityCharge q p) (rotCharge q p) := by simp

/-- Positive degree-$1$ homogeneity of `homogHamiltonian` in $(s, j)$ for $c \ge 0$. -/
theorem homogHamiltonian_smul (γ : ℝ) {c : ℝ} (hc : 0 ≤ c) (s j : ℝ) :
    homogHamiltonian γ (c * s) (c * j) = c * homogHamiltonian γ s j := by
  rw [homogHamiltonian_apply, homogHamiltonian_apply]
  have hfac : (c * s) ^ 2 - (c * j) ^ 2 = c ^ 2 * (s ^ 2 - j ^ 2) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  ring

/-- Partial derivative of `homogHamiltonian` with respect to $s$ on $s^2 - j^2 > 0$. -/
theorem hasDerivAt_homogHamiltonian_s (γ : ℝ) {s j : ℝ} (hpos : 0 < s ^ 2 - j ^ 2) :
    HasDerivAt (fun s' ↦ homogHamiltonian γ s' j)
      (Real.cosh γ - s * Real.sinh γ / Real.sqrt (s ^ 2 - j ^ 2)) s := by
  simp only [homogHamiltonian_def]
  have hsq : HasDerivAt (fun s' ↦ s' ^ 2 - j ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).sub_const (j ^ 2)
  have h2 := ((Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp s hsq).mul_const (Real.sinh γ)
  refine (((hasDerivAt_id s).mul_const (Real.cosh γ)).sub h2).congr_deriv ?_
  have hΔ : Real.sqrt (s ^ 2 - j ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  field_simp [hΔ]

/-- Partial derivative of `homogHamiltonian` with respect to $j$ on $s^2 - j^2 > 0$. -/
theorem hasDerivAt_homogHamiltonian_j (γ : ℝ) {s j : ℝ} (hpos : 0 < s ^ 2 - j ^ 2) :
    HasDerivAt (fun j' ↦ homogHamiltonian γ s j')
      (j * Real.sinh γ / Real.sqrt (s ^ 2 - j ^ 2)) j := by
  simp only [homogHamiltonian_def]
  have hsq : HasDerivAt (fun j' ↦ s ^ 2 - j' ^ 2) (0 - 2 * j ^ 1) j :=
    (hasDerivAt_const j (s ^ 2)).sub (hasDerivAt_pow 2 j)
  have h2 := ((Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp j hsq).mul_const (Real.sinh γ)
  refine ((hasDerivAt_const j (s * Real.cosh γ)).sub h2).congr_deriv ?_
  have hΔ : Real.sqrt (s ^ 2 - j ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  field_simp [hΔ]
  ring

/-- Euler's homogeneous function theorem for `homogHamiltonian` on $s^2 - j^2 > 0$. -/
theorem euler_homogHamiltonian (γ : ℝ) {s j : ℝ} (hpos : 0 < s ^ 2 - j ^ 2) :
    deriv (fun s' ↦ homogHamiltonian γ s' j) s * s +
      deriv (fun j' ↦ homogHamiltonian γ s j') j * j = homogHamiltonian γ s j := by
  rw [(hasDerivAt_homogHamiltonian_s γ hpos).deriv, (hasDerivAt_homogHamiltonian_j γ hpos).deriv,
    homogHamiltonian_apply]
  set Δ := Real.sqrt (s ^ 2 - j ^ 2)
  have hΔ_ne : Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hΔ_sq : Δ ^ 2 = s ^ 2 - j ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  field_simp [hΔ_ne]
  linear_combination Real.sinh γ * hΔ_sq

/-- Frequency $A = \partial \bar{H} / \partial s$ (`2209.06296v2.tex:944`). -/
theorem deriv_homogHamiltonian_s_eq_freqA (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    deriv (fun s' ↦ homogHamiltonian γ s' (rotCharge q p)) (dualityCharge q p) = freqA γ q p := by
  rw [(hasDerivAt_homogHamiltonian_s γ hpos).deriv, freqA_apply]

/-- Frequency $B = \partial \bar{H} / \partial j$ (`2209.06296v2.tex:944`). -/
theorem deriv_homogHamiltonian_j_eq_freqB (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    deriv (fun j' ↦ homogHamiltonian γ (dualityCharge q p) j') (rotCharge q p) = freqB γ q p := by
  rw [(hasDerivAt_homogHamiltonian_j γ hpos).deriv, freqB_apply]

/-- Position and momentum Riesz gradients of `freqA` and `freqB`. -/
noncomputable def gradQFreqA (γ : ℝ) (q p : Vec2) : Vec2 :=
  (rotCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
    (rotCharge q p • q + dualityCharge q p • rot90 p)

@[simp]
theorem gradQFreqA_apply (γ : ℝ) (q p : Vec2) :
    gradQFreqA γ q p =
      (rotCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
        (rotCharge q p • q + dualityCharge q p • rot90 p) := (rfl)

/-- Momentum Riesz gradient of `freqA`. -/
noncomputable def gradPFreqA (γ : ℝ) (q p : Vec2) : Vec2 :=
  (rotCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
    (rotCharge q p • p - dualityCharge q p • rot90 q)

@[simp]
theorem gradPFreqA_apply (γ : ℝ) (q p : Vec2) :
    gradPFreqA γ q p =
      (rotCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
        (rotCharge q p • p - dualityCharge q p • rot90 q) := (rfl)

/-- Position Riesz gradient of `freqB`. -/
noncomputable def gradQFreqB (γ : ℝ) (q p : Vec2) : Vec2 :=
  -(dualityCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
    (rotCharge q p • q + dualityCharge q p • rot90 p)

@[simp]
theorem gradQFreqB_apply (γ : ℝ) (q p : Vec2) :
    gradQFreqB γ q p =
      -(dualityCharge q p * Real.sinh γ /
          Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
        (rotCharge q p • q + dualityCharge q p • rot90 p) := (rfl)

/-- Momentum Riesz gradient of `freqB`. -/
noncomputable def gradPFreqB (γ : ℝ) (q p : Vec2) : Vec2 :=
  -(dualityCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
    (rotCharge q p • p - dualityCharge q p • rot90 q)

@[simp]
theorem gradPFreqB_apply (γ : ℝ) (q p : Vec2) :
    gradPFreqB γ q p =
      -(dualityCharge q p * Real.sinh γ /
          Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) •
        (rotCharge q p • p - dualityCharge q p • rot90 q) := (rfl)

theorem phaseGrad_freqA (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    HasFDerivAt (fun x : Vec2 × Vec2 ↦ freqA γ x.1 x.2)
      (phaseGradCLM (gradQFreqA γ q p) (gradPFreqA γ q p)) (q, p) := by
  set s := dualityCharge q p; set j := rotCharge q p; set Δ := Real.sqrt (s ^ 2 - j ^ 2)
  have hΨ : HasFDerivAt
      (fun z : ℝ × ℝ ↦ Real.cosh γ - Real.sinh γ * (z.1 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)))
      (sjCLM (Real.sinh γ * j ^ 2 / Δ ^ 3) (-(Real.sinh γ * s * j / Δ ^ 3))) (s, j) :=
    ((hasFDerivAt_const (Real.cosh γ) (s, j)).sub
      ((hasFDerivAt_sj_fst_div_sqrt hpos).const_mul (Real.sinh γ))).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp [div_eq_mul_inv]; ring)
  have hrew : (fun x : Vec2 × Vec2 ↦ freqA γ x.1 x.2) = fun x ↦ Real.cosh γ - Real.sinh γ *
      (dualityCharge x.1 x.2 / Real.sqrt (dualityCharge x.1 x.2 ^ 2 - rotCharge x.1 x.2 ^ 2)) := by
    ext x; rw [freqA_apply]; ring
  exact hrew ▸ (phaseGrad_of_sj hΨ).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
    simp [inner_add_left, inner_sub_left, inner_smul_left, s, j, Δ, div_eq_mul_inv]; ring)

theorem phaseGrad_freqB (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    HasFDerivAt (fun x : Vec2 × Vec2 ↦ freqB γ x.1 x.2)
      (phaseGradCLM (gradQFreqB γ q p) (gradPFreqB γ q p)) (q, p) := by
  set s := dualityCharge q p; set j := rotCharge q p; set Δ := Real.sqrt (s ^ 2 - j ^ 2)
  have hΨ : HasFDerivAt (fun z : ℝ × ℝ ↦ Real.sinh γ * (z.2 / Real.sqrt (z.1 ^ 2 - z.2 ^ 2)))
      (sjCLM (-(Real.sinh γ * s * j / Δ ^ 3)) (Real.sinh γ * s ^ 2 / Δ ^ 3)) (s, j) :=
    ((hasFDerivAt_sj_snd_div_sqrt hpos).const_mul (Real.sinh γ)).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp [div_eq_mul_inv]; ring)
  have hrew : (fun x : Vec2 × Vec2 ↦ freqB γ x.1 x.2) = fun x ↦ Real.sinh γ *
      (rotCharge x.1 x.2 / Real.sqrt (dualityCharge x.1 x.2 ^ 2 - rotCharge x.1 x.2 ^ 2)) := by
    ext x; rw [freqB_apply]; ring
  exact hrew ▸ (phaseGrad_of_sj hΨ).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
    simp [inner_add_left, inner_sub_left, inner_smul_left, s, j, Δ, div_eq_mul_inv]; ring)

theorem hasFDerivAt_freqA_q (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    HasFDerivAt (fun y ↦ freqA γ y p) (InnerProductSpace.toDual ℝ Vec2 (gradQFreqA γ q p)) q :=
  hasFDerivAt_slice_q_of_phaseGrad (phaseGrad_freqA γ hpos)

theorem hasFDerivAt_freqA_p (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    HasFDerivAt (fun u ↦ freqA γ q u) (InnerProductSpace.toDual ℝ Vec2 (gradPFreqA γ q p)) p :=
  hasFDerivAt_slice_p_of_phaseGrad (phaseGrad_freqA γ hpos)

theorem hasFDerivAt_freqB_q (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    HasFDerivAt (fun y ↦ freqB γ y p) (InnerProductSpace.toDual ℝ Vec2 (gradQFreqB γ q p)) q :=
  hasFDerivAt_slice_q_of_phaseGrad (phaseGrad_freqB γ hpos)

theorem hasFDerivAt_freqB_p (γ : ℝ) {q p : Vec2}
    (hpos : 0 < dualityCharge q p ^ 2 - rotCharge q p ^ 2) :
    HasFDerivAt (fun u ↦ freqB γ q u) (InnerProductSpace.toDual ℝ Vec2 (gradPFreqB γ q p)) p :=
  hasFDerivAt_slice_p_of_phaseGrad (phaseGrad_freqB γ hpos)

/-- Momentum-gradient cancellation $s \nabla_p A + j \nabla_p B = 0$. -/
theorem dualityCharge_smul_gradPFreqA_add_rotCharge_smul_gradPFreqB (γ : ℝ) (q p : Vec2) :
    dualityCharge q p • gradPFreqA γ q p + rotCharge q p • gradPFreqB γ q p = 0 := by
  rw [gradPFreqA_apply, gradPFreqB_apply, smul_smul, smul_smul, ← add_smul]
  have h0 : dualityCharge q p *
      (rotCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) +
      rotCharge q p * -(dualityCharge q p * Real.sinh γ /
        Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) = 0 := by ring
  rw [h0, zero_smul]

/-- Position-gradient cancellation $s \nabla_q A + j \nabla_q B = 0$. -/
theorem dualityCharge_smul_gradQFreqA_add_rotCharge_smul_gradQFreqB (γ : ℝ) (q p : Vec2) :
    dualityCharge q p • gradQFreqA γ q p + rotCharge q p • gradQFreqB γ q p = 0 := by
  rw [gradQFreqA_apply, gradQFreqB_apply, smul_smul, smul_smul, ← add_smul]
  have h0 : dualityCharge q p *
      (rotCharge q p * Real.sinh γ / Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) +
      rotCharge q p * -(dualityCharge q p * Real.sinh γ /
        Real.sqrt (dualityCharge q p ^ 2 - rotCharge q p ^ 2) ^ 3) = 0 := by ring
  rw [h0, zero_smul]


end Papers.arxiv_2209_06296
