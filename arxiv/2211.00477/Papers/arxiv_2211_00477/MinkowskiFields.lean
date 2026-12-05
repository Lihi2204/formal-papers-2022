module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Bittencourt, Elliton O. S. Brandão,
   Érico Goulart, "Light propagation in (2+1)-dimensional electrodynamics: the case of nonlinear
   constitutive laws", arXiv:2211.00477 (v1), https://arxiv.org/abs/2211.00477, DOI:
   https://doi.org/10.1088/1751-8121/acd48a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# (2+1)-Dimensional Minkowski Electrodynamics and Nonlinear Constitutive Tetrads

Formalizes Section II.A (`sec:level2`, Subsection "Field equations") of
Bittencourt, Brandão, and Goulart (`arXiv:2211.00477v1`).

## Main declarations

- `minkowskiMetric`, `minkowskiBilin`, `minkowskiQuad`: flat $(2+1)$-dimensional Minkowski metric
  $\eta_{ab} = \mathrm{diag}(-1, +1, +1)$ on `Fin 3 → ℝ`.
- `IsTimelikeObserver`, `stdObserver`, `spatialProj`, `IsSpatialVec`: normalized future-directed
  inertial observer $t^a$ and orthogonal spatial projector $h^a{}_b = \delta^a_b + t^a t_b$.
- `leviCivitaDown`, `leviCivitaUp`: completely skew-symmetric Levi-Civita tensors
  $\epsilon_{abc}$ ($\epsilon_{012} = +1$) and $\epsilon^{abc}$ ($\epsilon^{012} = -1$).
- `faradayTensor`, `dualFaraday`, `faraday_restFrame`, `faraday_mulVec_observer`,
  `dualFaraday_dot_observer`: covariant observer decomposition of $F_{ab}$ and $^*F^a$ and
  recovery of $E_a = F_{ab} t^b$ and $B = {}^*F_c t^c$.
- `polarizationTensor`, `constitutiveD`, `constitutiveH`: polarization tensor $P_{ab}$ and general
  nonlinear constitutive relations for $D^a$ and $H$.
- `tensorDiv`, `maxwell_2plus1_decomposition`: covariant field equations $P^{ab}{}_{,b} = J^a$,
  $^*F^a{}_{,a} = 0$ and their $(2+1)$ projection into Gauss, Ampère–Maxwell, and Faraday laws.
- `effectivePermittivity`, `effectiveMagPermittivity`, `effectiveElecPermeability`,
  `effectiveInvPermeability`, `constitutive_chain_rule`: effective constitutive tetrad
  $\{\tilde{\mathfrak{A}}^a{}_b, \tilde{\mathfrak{B}}^a, \tilde{\mathfrak{C}}_a,
  \tilde{\mathfrak{D}}\}$
  and chain-rule derivatives $D^a{}_{,b}$ and $H_{,a}$.

## Source correspondence

- `main.tex` (`arXiv:2211.00477v1`), Section II.A (`sec:level2`):
  equations `faraday_def`, `decomp_far_ten`, `decomp_dual_far_ten`, `decomp_pol_ten`,
  `const_relat1`, `const_relat2`, `max_eqs`, `eq:1`, `eq:2`, `eq:3`, `def_D;mu`, `def_H;mu`,
  `tildeA`, `tildeB`, `tildeC`, and `tildeD`.

## Formalization Notes

- In `main.tex` equation `eq:2` (line 155), the spatial projection
  of $P^{ab}{}_{,b} = J^a$ carries an opposite sign on the right-hand side relative to
  $h^a{}_d P^{db}{}_{,b} = -h^a{}_b \dot{D}^b + \epsilon^{ab}{}_c t^c H_{,b}$. Both forms agree
  identically in the source-free geometric optics limit $J^a = 0$ used throughout the paper.
-/

public section

namespace Papers.arxiv_2211_00477

open Matrix ContinuousLinearMap

/-- The flat $(2+1)$-dimensional Minkowski metric $\eta_{ab} = \mathrm{diag}(-1, +1, +1)$. -/
def minkowskiMetric : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-1, 1, 1]

theorem minkowskiMetric_def :
    minkowskiMetric = Matrix.diagonal ![-1, 1, 1] := by
  unfold minkowskiMetric
  rfl

@[simp]
theorem minkowskiMetric_apply (a b : Fin 3) :
    minkowskiMetric a b = if a = b then (![-1, 1, 1] : Fin 3 → ℝ) a else 0 := by
  simp [minkowskiMetric, Matrix.diagonal_apply]

@[simp]
theorem minkowskiMetric_isSymm : minkowskiMetric.IsSymm := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

@[simp]
theorem minkowskiMetric_mul_self : minkowskiMetric * minkowskiMetric = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

/-- The Minkowski bilinear form $\eta(u, v) = \eta_{ab} u^a v^b$ on $\mathbb{R}^{1,2}$. -/
noncomputable def minkowskiBilin : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  Matrix.toBilin' minkowskiMetric

@[simp]
theorem minkowskiBilin_apply (u v : Fin 3 → ℝ) :
    minkowskiBilin u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [minkowskiBilin, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_three]

/-- The Minkowski quadratic form $\eta(v, v) = -(v^0)^2 + (v^1)^2 + (v^2)^2$. -/
noncomputable def minkowskiQuad : QuadraticForm ℝ (Fin 3 → ℝ) :=
  Matrix.toQuadraticForm' minkowskiMetric

@[simp]
theorem minkowskiQuad_apply (v : Fin 3 → ℝ) :
    minkowskiQuad v = -(v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  simp [minkowskiQuad, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- Lowering an index with $\eta_{ab}$: $v_a = \eta_{ab} v^b$. -/
def lowerIndex (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  minkowskiMetric *ᵥ v

@[simp]
theorem lowerIndex_apply (v : Fin 3 → ℝ) (a : Fin 3) :
    lowerIndex v a = (![-1, 1, 1] : Fin 3 → ℝ) a * v a := by
  fin_cases a <;> simp [lowerIndex, Matrix.mulVec, dotProduct]

/-- Raising an index with $\eta^{ab}$: $w^a = \eta^{ab} w_b$. -/
def raiseIndex (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  minkowskiMetric *ᵥ w

@[simp]
theorem raiseIndex_apply (w : Fin 3 → ℝ) (a : Fin 3) :
    raiseIndex w a = (![-1, 1, 1] : Fin 3 → ℝ) a * w a := by
  fin_cases a <;> simp [raiseIndex, Matrix.mulVec, dotProduct]

@[simp]
theorem raise_lower (v : Fin 3 → ℝ) : raiseIndex (lowerIndex v) = v := by
  ext a
  fin_cases a <;> simp

@[simp]
theorem lower_raise (w : Fin 3 → ℝ) : lowerIndex (raiseIndex w) = w := by
  ext a
  fin_cases a <;> simp

theorem lowerIndex_dot (u v : Fin 3 → ℝ) :
    ∑ a : Fin 3, lowerIndex u a * v a = minkowskiBilin u v := by
  simp [Fin.sum_univ_three]

/-- Future-directed normalized timelike inertial observer $t^a$ ($\eta_{ab} t^a t^b = -1$,
$t^0 > 0$). -/
def IsTimelikeObserver (t : Fin 3 → ℝ) : Prop :=
  minkowskiBilin t t = -1 ∧ 0 < t 0

theorem isTimelikeObserver_iff (t : Fin 3 → ℝ) :
    IsTimelikeObserver t ↔ minkowskiBilin t t = -1 ∧ 0 < t 0 := by
  unfold IsTimelikeObserver
  rfl

/-- Canonical rest-frame inertial observer $t^a = (1, 0, 0)$. -/
def stdObserver : Fin 3 → ℝ := ![1, 0, 0]

@[simp]
theorem stdObserver_apply (a : Fin 3) :
    stdObserver a = (![1, 0, 0] : Fin 3 → ℝ) a := by
  unfold stdObserver
  rfl

theorem isTimelikeObserver_stdObserver : IsTimelikeObserver stdObserver := by
  simp [IsTimelikeObserver]

/-- Spatial projector $h^a{}_b = \delta^a_b + t^a t_b$ orthogonal to the observer $t^a$. -/
def spatialProj (t : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Matrix.vecMulVec t (lowerIndex t)

@[simp]
theorem spatialProj_apply (t : Fin 3 → ℝ) (a b : Fin 3) :
    spatialProj t a b = (if a = b then 1 else 0) + t a * lowerIndex t b := by
  simp [spatialProj, Matrix.one_apply, Matrix.vecMulVec_apply]

theorem spatialProj_mulVec_observer {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t) :
    spatialProj t *ᵥ t = 0 := by
  ext a
  have hnorm : -(t 0) ^ 2 + (t 1) ^ 2 + (t 2) ^ 2 = -1 := by
    have := ht.1
    simp at this
    linarith
  fin_cases a
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination t 0 * hnorm
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination t 1 * hnorm
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination t 2 * hnorm

theorem observer_vecMul_spatialProj {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t) :
    lowerIndex t ᵥ* spatialProj t = 0 := by
  ext b
  have hnorm : -(t 0) ^ 2 + (t 1) ^ 2 + (t 2) ^ 2 = -1 := by
    have := ht.1
    simp at this
    linarith
  fin_cases b
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]; linear_combination -(t 0) * hnorm
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]; linear_combination t 1 * hnorm
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]; linear_combination t 2 * hnorm

theorem spatialProj_mul_self {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t) :
    spatialProj t * spatialProj t = spatialProj t := by
  ext a b
  have hnorm : -(t 0) ^ 2 + (t 1) ^ 2 + (t 2) ^ 2 = -1 := by
    have := ht.1
    simp at this
    linarith
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination -((t 0) ^ 2) * hnorm
  · linear_combination (t 0 * t 1) * hnorm
  · linear_combination (t 0 * t 2) * hnorm
  · linear_combination -(t 1 * t 0) * hnorm
  · linear_combination (t 1) ^ 2 * hnorm
  · linear_combination (t 1 * t 2) * hnorm
  · linear_combination -(t 2 * t 0) * hnorm
  · linear_combination (t 2 * t 1) * hnorm
  · linear_combination (t 2) ^ 2 * hnorm

@[simp]
theorem spatialProj_stdObserver :
    spatialProj stdObserver = Matrix.diagonal ![0, 1, 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Predicate that a 3-vector $v^a$ lies in the observer's rest space ($t_a v^a = 0$). -/
def IsSpatialVec (t v : Fin 3 → ℝ) : Prop :=
  minkowskiBilin t v = 0

theorem isSpatialVec_iff (t v : Fin 3 → ℝ) :
    IsSpatialVec t v ↔ minkowskiBilin t v = 0 := by
  unfold IsSpatialVec
  rfl

theorem spatialProj_mulVec_of_isSpatial {t v : Fin 3 → ℝ} (hv : IsSpatialVec t v) :
    spatialProj t *ᵥ v = v := by
  ext a
  have horth : -t 0 * v 0 + t 1 * v 1 + t 2 * v 2 = 0 := by
    simpa [isSpatialVec_iff] using hv
  fin_cases a
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination t 0 * horth
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination t 1 * horth
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination t 2 * horth

theorem isSpatialVec_spatialProj_mulVec {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (v : Fin 3 → ℝ) :
    IsSpatialVec t (spatialProj t *ᵥ v) := by
  rw [isSpatialVec_iff, ← lowerIndex_dot, Fin.sum_univ_three]
  have h0 : (lowerIndex t ᵥ* spatialProj t) 0 = 0 := congrFun (observer_vecMul_spatialProj ht) 0
  have h1 : (lowerIndex t ᵥ* spatialProj t) 1 = 0 := congrFun (observer_vecMul_spatialProj ht) 1
  have h2 : (lowerIndex t ᵥ* spatialProj t) 2 = 0 := congrFun (observer_vecMul_spatialProj ht) 2
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 ⊢
  linear_combination v 0 * h0 + v 1 * h1 + v 2 * h2

/-- Completely skew-symmetric Levi-Civita tensor $\epsilon_{abc}$ with $\epsilon_{012} = +1$. -/
def leviCivitaDown (a b c : Fin 3) : ℝ :=
  if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) then 1
  else if (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) then -1
  else 0

@[simp]
theorem leviCivitaDown_012 : leviCivitaDown 0 1 2 = 1 := by
  simp [leviCivitaDown]

theorem leviCivitaDown_swap_bc (a b c : Fin 3) :
    leviCivitaDown a c b = -leviCivitaDown a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivitaDown]

theorem leviCivitaDown_swap_ab (a b c : Fin 3) :
    leviCivitaDown b a c = -leviCivitaDown a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivitaDown]

theorem leviCivitaDown_swap_ac (a b c : Fin 3) :
    leviCivitaDown c b a = -leviCivitaDown a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivitaDown]

/-- Raised Levi-Civita tensor $\epsilon^{abc} = \eta^{aa'}\eta^{bb'}\eta^{cc'}\epsilon_{a'b'c'}$,
satisfying $\epsilon^{012} = -1$. -/
def leviCivitaUp (a b c : Fin 3) : ℝ :=
  -leviCivitaDown a b c

@[simp]
theorem leviCivitaUp_012 : leviCivitaUp 0 1 2 = -1 := by
  simp [leviCivitaUp]

theorem leviCivitaUp_eq_raised (a b c : Fin 3) :
    leviCivitaUp a b c =
      ∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c' : Fin 3,
        minkowskiMetric a a' * minkowskiMetric b b' * minkowskiMetric c c' *
          leviCivitaDown a' b' c' := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [leviCivitaUp, leviCivitaDown, Fin.sum_univ_three]

theorem leviCivitaUp_swap_bc (a b c : Fin 3) :
    leviCivitaUp a c b = -leviCivitaUp a b c := by
  unfold leviCivitaUp
  rw [leviCivitaDown_swap_bc]

theorem leviCivitaUp_swap_ab (a b c : Fin 3) :
    leviCivitaUp b a c = -leviCivitaUp a b c := by
  unfold leviCivitaUp
  rw [leviCivitaDown_swap_ab]

/-- Irreducible observer decomposition of the Faraday 2-form
$F_{ab} = t_a E_b - t_b E_a + B \epsilon_{abc} t^c$ (`decomp_far_ten`). -/
def faradayTensor (t E : Fin 3 → ℝ) (B : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    lowerIndex t a * lowerIndex E b - lowerIndex t b * lowerIndex E a +
      B * ∑ c : Fin 3, leviCivitaDown a b c * t c

@[simp]
theorem faradayTensor_apply (t E : Fin 3 → ℝ) (B : ℝ) (a b : Fin 3) :
    faradayTensor t E B a b =
      lowerIndex t a * lowerIndex E b - lowerIndex t b * lowerIndex E a +
        B * ∑ c : Fin 3, leviCivitaDown a b c * t c := by
  unfold faradayTensor
  rfl

/-- Cartesian rest-frame matrix representation of $F_{ab}$ (`faraday_def`). -/
theorem faraday_restFrame (Ex Ey B : ℝ) :
    faradayTensor stdObserver ![0, Ex, Ey] B =
      Matrix.of fun a b ↦
        (![![0, -Ex, -Ey], ![Ex, 0, B], ![Ey, -B, 0]] : Fin 3 → Fin 3 → ℝ) a b := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [leviCivitaDown]

/-- Hodge dual vector of the Faraday 2-form:
$^*F^a = \epsilon^a{}_{bc} t^b E^c - B t^a$ (`decomp_dual_far_ten`). -/
def dualFaraday (t E : Fin 3 → ℝ) (B : ℝ) : Fin 3 → ℝ :=
  fun a ↦
    (∑ b : Fin 3, ∑ c : Fin 3,
      ∑ d : Fin 3, minkowskiMetric a d * leviCivitaDown d b c * t b * E c) - B * t a

@[simp]
theorem dualFaraday_apply (t E : Fin 3 → ℝ) (B : ℝ) (a : Fin 3) :
    dualFaraday t E B a =
      (∑ b : Fin 3, ∑ c : Fin 3,
        ∑ d : Fin 3, minkowskiMetric a d * leviCivitaDown d b c * t b * E c) - B * t a := by
  unfold dualFaraday
  rfl

/-- Equivalence of $^*F^a$ with the Hodge dual $\frac{1}{2}\epsilon^a{}_{bc} F^{bc}$
(`decomp_dual_far_ten`). -/
theorem dualFaraday_eq_half_hodge (t E : Fin 3 → ℝ) (B : ℝ) (a : Fin 3) :
    dualFaraday t E B a =
      (1 / 2 : ℝ) * ∑ b : Fin 3, ∑ c : Fin 3,
        (∑ d : Fin 3, minkowskiMetric a d * leviCivitaDown d b c) *
          (∑ b' : Fin 3, ∑ c' : Fin 3,
            minkowskiMetric b b' * minkowskiMetric c c' * faradayTensor t E B b' c') := by
  fin_cases a <;>
    simp [dualFaraday, faradayTensor, leviCivitaDown, Fin.sum_univ_three] <;>
    ring

/-- Recovery of electric field covector $E_a = F_{ab} t^b$ (Eq. 125). -/
theorem faraday_mulVec_observer {t E : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hE : IsSpatialVec t E) (B : ℝ) :
    faradayTensor t E B *ᵥ t = lowerIndex E := by
  ext a
  have hnorm : -(t 0) ^ 2 + (t 1) ^ 2 + (t 2) ^ 2 = -1 := by
    have := ht.1
    simp at this
    linarith
  have horth : -t 0 * E 0 + t 1 * E 1 + t 2 * E 2 = 0 := by
    simpa [isSpatialVec_iff] using hE
  fin_cases a
  · simp [Matrix.mulVec, dotProduct, leviCivitaDown, Fin.sum_univ_three]
    linear_combination E 0 * hnorm - t 0 * horth
  · simp [Matrix.mulVec, dotProduct, leviCivitaDown, Fin.sum_univ_three]
    linear_combination -(E 1 * hnorm) + t 1 * horth
  · simp [Matrix.mulVec, dotProduct, leviCivitaDown, Fin.sum_univ_three]
    linear_combination -(E 2 * hnorm) + t 2 * horth

/-- Recovery of magnetic induction $B = {}^*F_c t^c$ (Eq. 125). -/
theorem dualFaraday_dot_observer {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (E : Fin 3 → ℝ) (B : ℝ) :
    minkowskiBilin (dualFaraday t E B) t = B := by
  have hnorm : -(t 0) ^ 2 + (t 1) ^ 2 + (t 2) ^ 2 = -1 := by
    have := ht.1
    simp at this
    linarith
  simp [dualFaraday, leviCivitaDown, Fin.sum_univ_three]
  linear_combination -B * hnorm

/-- Squared spatial norm $\|E\|^2 = E^a E_a$ (Eq. 129). -/
noncomputable def electricNormSq (E : Fin 3 → ℝ) : ℝ :=
  minkowskiBilin E E

@[simp]
theorem electricNormSq_apply (E : Fin 3 → ℝ) :
    electricNormSq E = -(E 0) ^ 2 + (E 1) ^ 2 + (E 2) ^ 2 := by
  simp [electricNormSq]
  ring

/-- Polarization tensor $P_{ab} = t_a D_b - t_b D_a + H \epsilon_{abc} t^c$ (`decomp_pol_ten`). -/
def polarizationTensor (t D : Fin 3 → ℝ) (H : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  faradayTensor t D H

@[simp]
theorem polarizationTensor_apply (t D : Fin 3 → ℝ) (H : ℝ) (a b : Fin 3) :
    polarizationTensor t D H a b =
      lowerIndex t a * lowerIndex D b - lowerIndex t b * lowerIndex D a +
        H * ∑ c : Fin 3, leviCivitaDown a b c * t c := by
  unfold polarizationTensor
  rfl

/-- Nonlinear constitutive relation for electric displacement
$D^a = \mathfrak{A}^a{}_b E^b + \mathfrak{B}^a B$ (`const_relat1`). -/
def constitutiveD (A : Matrix (Fin 3) (Fin 3) ℝ) (Bvec E : Fin 3 → ℝ) (B : ℝ) : Fin 3 → ℝ :=
  A *ᵥ E + B • Bvec

@[simp]
theorem constitutiveD_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (Bvec E : Fin 3 → ℝ) (B : ℝ)
    (a : Fin 3) :
    constitutiveD A Bvec E B a = (∑ b : Fin 3, A a b * E b) + B * Bvec a := by
  simp [constitutiveD, Matrix.mulVec, dotProduct]

/-- Nonlinear constitutive relation for magnetic field excitation
$H = \mathfrak{C}_a E^a + \mathfrak{D} B$ (`const_relat2`). -/
def constitutiveH (Ccov E : Fin 3 → ℝ) (Dscal B : ℝ) : ℝ :=
  (∑ a : Fin 3, Ccov a * E a) + Dscal * B

@[simp]
theorem constitutiveH_apply (Ccov E : Fin 3 → ℝ) (Dscal B : ℝ) :
    constitutiveH Ccov E Dscal B = (∑ a : Fin 3, Ccov a * E a) + Dscal * B := by
  unfold constitutiveH
  rfl

/-- Divergence of a contravariant vector field $V^a{}_{,a}$ on $\mathbb{R}^{1,2}$. -/
noncomputable def vecDiv (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin 3, fderiv ℝ (fun y ↦ V y a) x (Pi.single a 1)

/-- Divergence $T^{ab}{}_{,b}$ of a contravariant rank-2 tensor field on $\mathbb{R}^{1,2}$. -/
noncomputable def tensorDiv (T : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  ∑ b : Fin 3, fderiv ℝ (fun y ↦ T y a b) x (Pi.single b 1)

/-- Directional derivative $\dot{X}^a = X^a{}_{,b} t^b$ along the observer $t^a$. -/
noncomputable def observerDotVec (t : Fin 3 → ℝ) (X : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (a : Fin 3) : ℝ :=
  fderiv ℝ (fun y ↦ X y a) x t

/-- Directional derivative $\dot{\psi} = \psi_{,b} t^b$ of a scalar field along $t^a$. -/
noncomputable def observerDotScalar (t : Fin 3 → ℝ) (ψ : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ ψ x t

/-- Contravariant polarization tensor $P^{ab} = t^a D^b - t^b D^a + H \epsilon^{ab}{}_c t^c$. -/
def polarizationTensorUp (t D : Fin 3 → ℝ) (H : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    t a * D b - t b * D a + H * ∑ c : Fin 3, leviCivitaUp a b c * lowerIndex t c

theorem vecDiv_def (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    vecDiv V x = ∑ a : Fin 3, fderiv ℝ (fun y ↦ V y a) x (Pi.single a 1) := by
  unfold vecDiv; rfl

theorem tensorDiv_def (T : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) (a : Fin 3) :
    tensorDiv T x a = ∑ b : Fin 3, fderiv ℝ (fun y ↦ T y a b) x (Pi.single b 1) := by
  unfold tensorDiv; rfl

theorem observerDotVec_def (t : Fin 3 → ℝ) (X : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (a : Fin 3) :
    observerDotVec t X x a = fderiv ℝ (fun y ↦ X y a) x t := by
  unfold observerDotVec; rfl

theorem observerDotScalar_def (t : Fin 3 → ℝ) (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    observerDotScalar t ψ x = fderiv ℝ ψ x t := by
  unfold observerDotScalar; rfl

theorem polarizationTensorUp_def (t D : Fin 3 → ℝ) (H : ℝ) :
    polarizationTensorUp t D H =
      Matrix.of fun a b ↦
        t a * D b - t b * D a + H * ∑ c : Fin 3, leviCivitaUp a b c * lowerIndex t c := by
  unfold polarizationTensorUp; rfl

theorem polarizationTensorUp_apply (t D : Fin 3 → ℝ) (H : ℝ) (a b : Fin 3) :
    polarizationTensorUp t D H a b =
      t a * D b - t b * D a + H * ∑ c : Fin 3, leviCivitaUp a b c * lowerIndex t c := by
  unfold polarizationTensorUp; rfl

private lemma maxwell_gauss_proj {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    {D : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {H : (Fin 3 → ℝ) → ℝ}
    (hD : Differentiable ℝ D) (hH : Differentiable ℝ H)
    (hD_spat : ∀ y, IsSpatialVec t (D y)) (x : Fin 3 → ℝ) :
    -(∑ a : Fin 3, lowerIndex t a *
      tensorDiv (fun y ↦ polarizationTensorUp t (D y) (H y)) x a) = vecDiv D x := by
  have hnorm : -(t 0) ^ 2 + (t 1) ^ 2 + (t 2) ^ 2 = -1 := by
    have := ht.1; simp at this; linarith
  have hD_comp : ∀ i : Fin 3, Differentiable ℝ (fun y ↦ D y i) :=
    fun i ↦ (differentiable_pi.mp hD) i
  have horthD : ∀ b : Fin 3,
      ∑ a : Fin 3, lowerIndex t a * fderiv ℝ (fun y ↦ D y a) x (Pi.single b 1) = 0 := by
    intro b
    have hzero : (fun y ↦ ∑ a : Fin 3, lowerIndex t a * D y a) = fun _ ↦ (0 : ℝ) := by
      ext y; rw [lowerIndex_dot, hD_spat y]
    have hderiv := congrArg (fun f ↦ fderiv ℝ f x (Pi.single b 1)) hzero
    rw [fderiv_const_apply] at hderiv
    simp only [zero_apply] at hderiv
    have hlin : fderiv ℝ (fun y ↦ ∑ a : Fin 3, lowerIndex t a * D y a) x (Pi.single b 1) =
        ∑ a : Fin 3, lowerIndex t a * fderiv ℝ (fun y ↦ D y a) x (Pi.single b 1) := by
      rw [fderiv_fun_sum (fun a _ ↦ (hD_comp a x).const_mul _)]
      simp only [sum_apply, fderiv_const_mul (hD_comp _ x), smul_apply, smul_eq_mul]
    rw [← hlin, hderiv]
  have hPdiv : ∀ a b : Fin 3,
      fderiv ℝ (fun y ↦ polarizationTensorUp t (D y) (H y) a b) x (Pi.single b 1) =
        t a * fderiv ℝ (fun y ↦ D y b) x (Pi.single b 1) -
          t b * fderiv ℝ (fun y ↦ D y a) x (Pi.single b 1) +
          (∑ c : Fin 3, leviCivitaUp a b c * lowerIndex t c) * fderiv ℝ H x (Pi.single b 1) := by
    intro a b
    have hfn : (fun y ↦ polarizationTensorUp t (D y) (H y) a b) =
        fun y ↦ (t a * D y b - t b * D y a) +
          (∑ c : Fin 3, leviCivitaUp a b c * lowerIndex t c) * H y := by
      ext y; simp [polarizationTensorUp]; ring
    rw [hfn]
    have hd1 := (hD_comp b x).const_mul (t a)
    have hd2 := (hD_comp a x).const_mul (t b)
    have hd3 := (hH x).const_mul (∑ c : Fin 3, leviCivitaUp a b c * lowerIndex t c)
    rw [fderiv_fun_add (f := fun y ↦ t a * D y b - t b * D y a) (hd1.sub hd2) hd3,
      fderiv_fun_sub hd1 hd2,
      fderiv_const_mul (hD_comp b x), fderiv_const_mul (hD_comp a x), fderiv_const_mul (hH x)]
    simp [smul_eq_mul]
  have ho0 := horthD 0
  have ho1 := horthD 1
  have ho2 := horthD 2
  simp only [tensorDiv, vecDiv, hPdiv, Fin.sum_univ_three, leviCivitaUp, leviCivitaDown,
    lowerIndex_apply] at ho0 ho1 ho2 ⊢
  norm_num at ho0 ho1 ho2 ⊢
  linear_combination
    -(fderiv ℝ (fun y ↦ D y 0) x (Pi.single 0 1) +
        fderiv ℝ (fun y ↦ D y 1) x (Pi.single 1 1) +
        fderiv ℝ (fun y ↦ D y 2) x (Pi.single 2 1)) * hnorm +
      t 0 * ho0 + t 1 * ho1 + t 2 * ho2

private lemma maxwell_ampere_proj_component {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    {D : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {H : (Fin 3 → ℝ) → ℝ}
    (hD : Differentiable ℝ D) (hH : Differentiable ℝ H)
    (hD_spat : ∀ y, IsSpatialVec t (D y)) (x : Fin 3 → ℝ) (a : Fin 3) :
    (∑ d : Fin 3, spatialProj t a d *
      tensorDiv (fun y ↦ polarizationTensorUp t (D y) (H y)) x d) =
    -(∑ b : Fin 3, spatialProj t a b * observerDotVec t D x b) +
      ∑ b : Fin 3, ∑ c : Fin 3,
        (∑ d : Fin 3, leviCivitaUp a b d * minkowskiMetric d c) * t c *
          fderiv ℝ H x (Pi.single b 1) := by
  have hnorm : -(t 0) ^ 2 + (t 1) ^ 2 + (t 2) ^ 2 = -1 := by
    have := ht.1; simp at this; linarith
  have hD_comp : ∀ i : Fin 3, Differentiable ℝ (fun y ↦ D y i) :=
    fun i ↦ (differentiable_pi.mp hD) i
  have hdotD : ∀ b : Fin 3,
      observerDotVec t D x b =
        ∑ c : Fin 3, t c * fderiv ℝ (fun y ↦ D y b) x (Pi.single c 1) := by
    intro b
    have ht_eq : t = ∑ c : Fin 3, t c • Pi.single c (1 : ℝ) := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three]
    conv_lhs => rw [observerDotVec, ht_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have horthD : ∀ b : Fin 3,
      ∑ i : Fin 3, lowerIndex t i * fderiv ℝ (fun y ↦ D y i) x (Pi.single b 1) = 0 := by
    intro b
    have hzero : (fun y ↦ ∑ i : Fin 3, lowerIndex t i * D y i) = fun _ ↦ (0 : ℝ) := by
      ext y; rw [lowerIndex_dot, hD_spat y]
    have hderiv := congrArg (fun f ↦ fderiv ℝ f x (Pi.single b 1)) hzero
    rw [fderiv_const_apply] at hderiv
    simp only [zero_apply] at hderiv
    have hlin : fderiv ℝ (fun y ↦ ∑ i : Fin 3, lowerIndex t i * D y i) x (Pi.single b 1) =
        ∑ i : Fin 3, lowerIndex t i * fderiv ℝ (fun y ↦ D y i) x (Pi.single b 1) := by
      rw [fderiv_fun_sum (fun i _ ↦ (hD_comp i x).const_mul _)]
      simp only [sum_apply, fderiv_const_mul (hD_comp _ x), smul_apply, smul_eq_mul]
    rw [← hlin, hderiv]
  have hPdiv : ∀ i b : Fin 3,
      fderiv ℝ (fun y ↦ polarizationTensorUp t (D y) (H y) i b) x (Pi.single b 1) =
        t i * fderiv ℝ (fun y ↦ D y b) x (Pi.single b 1) -
          t b * fderiv ℝ (fun y ↦ D y i) x (Pi.single b 1) +
          (∑ c : Fin 3, leviCivitaUp i b c * lowerIndex t c) * fderiv ℝ H x (Pi.single b 1) := by
    intro i b
    have hfn : (fun y ↦ polarizationTensorUp t (D y) (H y) i b) =
        fun y ↦ (t i * D y b - t b * D y i) +
          (∑ c : Fin 3, leviCivitaUp i b c * lowerIndex t c) * H y := by
      ext y; simp [polarizationTensorUp]; ring
    rw [hfn]
    have hd1 := (hD_comp b x).const_mul (t i)
    have hd2 := (hD_comp i x).const_mul (t b)
    have hd3 := (hH x).const_mul (∑ c : Fin 3, leviCivitaUp i b c * lowerIndex t c)
    rw [fderiv_fun_add (f := fun y ↦ t i * D y b - t b * D y i) (hd1.sub hd2) hd3,
      fderiv_fun_sub hd1 hd2,
      fderiv_const_mul (hD_comp b x), fderiv_const_mul (hD_comp i x), fderiv_const_mul (hH x)]
    simp [smul_eq_mul]
  have ho0 := horthD 0
  have ho1 := horthD 1
  have ho2 := horthD 2
  simp only [Fin.sum_univ_three, lowerIndex_apply] at ho0 ho1 ho2
  fin_cases a
  · simp only [tensorDiv, hPdiv, hdotD, Fin.sum_univ_three, leviCivitaUp, leviCivitaDown,
      spatialProj_apply, lowerIndex_apply, minkowskiMetric_apply]
    norm_num
    linear_combination (t 0 * fderiv ℝ (fun y ↦ D y 0) x (Pi.single 0 1) +
      t 0 * fderiv ℝ (fun y ↦ D y 1) x (Pi.single 1 1) +
      t 0 * fderiv ℝ (fun y ↦ D y 2) x (Pi.single 2 1)) * hnorm
  · simp only [tensorDiv, hPdiv, hdotD, Fin.sum_univ_three, leviCivitaUp, leviCivitaDown,
      spatialProj_apply, lowerIndex_apply, minkowskiMetric_apply]
    norm_num
    linear_combination (t 1 * fderiv ℝ (fun y ↦ D y 0) x (Pi.single 0 1) +
      t 1 * fderiv ℝ (fun y ↦ D y 1) x (Pi.single 1 1) +
      t 1 * fderiv ℝ (fun y ↦ D y 2) x (Pi.single 2 1)) * hnorm
  · simp only [tensorDiv, hPdiv, hdotD, Fin.sum_univ_three, leviCivitaUp, leviCivitaDown,
      spatialProj_apply, lowerIndex_apply, minkowskiMetric_apply]
    norm_num
    linear_combination (t 2 * fderiv ℝ (fun y ↦ D y 0) x (Pi.single 0 1) +
      t 2 * fderiv ℝ (fun y ↦ D y 1) x (Pi.single 1 1) +
      t 2 * fderiv ℝ (fun y ↦ D y 2) x (Pi.single 2 1)) * hnorm

private lemma maxwell_faraday_proj {t : Fin 3 → ℝ}
    {E : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {B : (Fin 3 → ℝ) → ℝ}
    (hE : Differentiable ℝ E) (hB : Differentiable ℝ B) (x : Fin 3 → ℝ) :
    vecDiv (fun y ↦ dualFaraday t (E y) (B y)) x =
      -(observerDotScalar t B x +
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (∑ d : Fin 3, minkowskiMetric a d * leviCivitaDown d b c) * t c *
            fderiv ℝ (fun y ↦ E y b) x (Pi.single a 1)) := by
  have hE_comp : ∀ i : Fin 3, Differentiable ℝ (fun y ↦ E y i) :=
    fun i ↦ (differentiable_pi.mp hE) i
  have hdotB :
      observerDotScalar t B x = ∑ c : Fin 3, t c * fderiv ℝ B x (Pi.single c 1) := by
    have ht_eq : t = ∑ c : Fin 3, t c • Pi.single c (1 : ℝ) := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three]
    conv_lhs => rw [observerDotScalar, ht_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hFdiv : ∀ a : Fin 3,
      fderiv ℝ (fun y ↦ dualFaraday t (E y) (B y) a) x (Pi.single a 1) =
        (∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          minkowskiMetric a d * leviCivitaDown d b c * t b *
            fderiv ℝ (fun y ↦ E y c) x (Pi.single a 1)) -
          t a * fderiv ℝ B x (Pi.single a 1) := by
    intro a
    have hfn : (fun y ↦ dualFaraday t (E y) (B y) a) =
        fun y ↦ (∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          minkowskiMetric a d * leviCivitaDown d b c * t b * E y c) - t a * B y := by
      ext y; simp [dualFaraday]; ring
    rw [hfn]
    have hd1 : DifferentiableAt ℝ (fun y ↦ ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        minkowskiMetric a d * leviCivitaDown d b c * t b * E y c) x :=
      DifferentiableAt.fun_sum fun b _ ↦ DifferentiableAt.fun_sum fun c _ ↦
        DifferentiableAt.fun_sum fun d _ ↦ (hE_comp c x).const_mul _
    rw [fderiv_fun_sub hd1 ((hB x).const_mul (t a)), fderiv_const_mul (hB x)]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    congr 1
    rw [fderiv_fun_sum fun b _ ↦ DifferentiableAt.fun_sum fun c _ ↦
      DifferentiableAt.fun_sum fun d _ ↦ (hE_comp c x).const_mul _]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [fderiv_fun_sum fun c _ ↦ DifferentiableAt.fun_sum fun d _ ↦
      (hE_comp c x).const_mul _]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [fderiv_fun_sum fun d _ ↦ (hE_comp c x).const_mul _]
    simp only [sum_apply, fderiv_const_mul (hE_comp c x), smul_apply, smul_eq_mul]
  have h1 : -(∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      (∑ d : Fin 3, minkowskiMetric a d * leviCivitaDown d b c) * t c *
        fderiv ℝ (fun y ↦ E y b) x (Pi.single a 1)) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        minkowskiMetric a d * leviCivitaDown d b c * t b *
          fderiv ℝ (fun y ↦ E y c) x (Pi.single a 1) := by
    simp only [Fin.sum_univ_three, leviCivitaDown, minkowskiMetric_apply]
    norm_num
    ring
  rw [vecDiv, neg_add_rev, h1, hdotB]
  simp only [hFdiv, Finset.sum_sub_distrib]
  ring

/-- $(2+1)$ orthogonal projection of $P^{ab}{}_{,b}$ and $^*F^a{}_{,a}$ for a constant inertial
observer $t^a$ (`eq:1`, `eq:2`, `eq:3`). -/
theorem maxwell_2plus1_decomposition {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    {D E : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {H B : (Fin 3 → ℝ) → ℝ}
    (hD : Differentiable ℝ D) (hE : Differentiable ℝ E)
    (hH : Differentiable ℝ H) (hB : Differentiable ℝ B)
    (hD_spat : ∀ y, IsSpatialVec t (D y)) (x : Fin 3 → ℝ) :
    (-(∑ a : Fin 3, lowerIndex t a *
        tensorDiv (fun y ↦ polarizationTensorUp t (D y) (H y)) x a) = vecDiv D x) ∧
    (∀ a : Fin 3,
      (∑ d : Fin 3, spatialProj t a d *
        tensorDiv (fun y ↦ polarizationTensorUp t (D y) (H y)) x d) =
      -(∑ b : Fin 3, spatialProj t a b * observerDotVec t D x b) +
        ∑ b : Fin 3, ∑ c : Fin 3,
          (∑ d : Fin 3, leviCivitaUp a b d * minkowskiMetric d c) * t c *
            fderiv ℝ H x (Pi.single b 1)) ∧
    (vecDiv (fun y ↦ dualFaraday t (E y) (B y)) x =
      -(observerDotScalar t B x +
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (∑ d : Fin 3, minkowskiMetric a d * leviCivitaDown d b c) * t c *
            fderiv ℝ (fun y ↦ E y b) x (Pi.single a 1))) :=
  ⟨maxwell_gauss_proj ht hD hH hD_spat x,
   maxwell_ampere_proj_component ht hD hH hD_spat x,
   maxwell_faraday_proj hE hB x⟩

/-- Effective permittivity tensor
$\tilde{\mathfrak{A}}^a{}_b = \mathfrak{A}^a{}_b +
\frac{\partial \mathfrak{A}^a{}_c}{\partial E^b} E^c +
\frac{\partial \mathfrak{B}^a}{\partial E^b} B$ (`tildeA`). -/
noncomputable def effectivePermittivity
    (A : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Bvec : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (E : Fin 3 → ℝ) (B : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    A E B a b +
      (∑ c : Fin 3, fderiv ℝ (fun E' ↦ A E' B a c) E (Pi.single b 1) * E c) +
      fderiv ℝ (fun E' ↦ Bvec E' B a) E (Pi.single b 1) * B

/-- Effective magnetic permittivity vector
$\tilde{\mathfrak{B}}^a = \mathfrak{B}^a +
\frac{\partial \mathfrak{A}^a{}_b}{\partial B} E^b +
\frac{\partial \mathfrak{B}^a}{\partial B} B$ (`tildeB`). -/
noncomputable def effectiveMagPermittivity
    (A : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Bvec : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (E : Fin 3 → ℝ) (B : ℝ) : Fin 3 → ℝ :=
  fun a ↦
    Bvec E B a +
      (∑ b : Fin 3, fderiv ℝ (fun B' ↦ A E B' a b) B 1 * E b) +
      fderiv ℝ (fun B' ↦ Bvec E B' a) B 1 * B

/-- Effective electric permeability covector
$\tilde{\mathfrak{C}}_a = \mathfrak{C}_a +
\frac{\partial \mathfrak{C}_b}{\partial E^a} E^b +
\frac{\partial \mathfrak{D}}{\partial E^a} B$ (`tildeC`). -/
noncomputable def effectiveElecPermeability
    (Ccov : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (Dscal : (Fin 3 → ℝ) → ℝ → ℝ)
    (E : Fin 3 → ℝ) (B : ℝ) : Fin 3 → ℝ :=
  fun a ↦
    Ccov E B a +
      (∑ b : Fin 3, fderiv ℝ (fun E' ↦ Ccov E' B b) E (Pi.single a 1) * E b) +
      fderiv ℝ (fun E' ↦ Dscal E' B) E (Pi.single a 1) * B

/-- Effective inverse magnetic permeability scalar
$\tilde{\mathfrak{D}} = \mathfrak{D} +
\frac{\partial \mathfrak{C}_a}{\partial B} E^a +
\frac{\partial \mathfrak{D}}{\partial B} B$ (`tildeD`). -/
noncomputable def effectiveInvPermeability
    (Ccov : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (Dscal : (Fin 3 → ℝ) → ℝ → ℝ)
    (E : Fin 3 → ℝ) (B : ℝ) : ℝ :=
  Dscal E B +
    (∑ a : Fin 3, fderiv ℝ (fun B' ↦ Ccov E B' a) B 1 * E a) +
    fderiv ℝ (fun B' ↦ Dscal E B') B 1 * B

theorem effectivePermittivity_def
    (A : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Bvec : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (E : Fin 3 → ℝ) (B : ℝ) :
    effectivePermittivity A Bvec E B =
      Matrix.of fun a b ↦
        A E B a b +
          (∑ c : Fin 3, fderiv ℝ (fun E' ↦ A E' B a c) E (Pi.single b 1) * E c) +
          fderiv ℝ (fun E' ↦ Bvec E' B a) E (Pi.single b 1) * B := by
  unfold effectivePermittivity; rfl

@[simp]
theorem effectivePermittivity_apply
    (A : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Bvec : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (E : Fin 3 → ℝ) (B : ℝ) (a b : Fin 3) :
    effectivePermittivity A Bvec E B a b =
      A E B a b +
        (∑ c : Fin 3, fderiv ℝ (fun E' ↦ A E' B a c) E (Pi.single b 1) * E c) +
        fderiv ℝ (fun E' ↦ Bvec E' B a) E (Pi.single b 1) * B := by
  unfold effectivePermittivity; rfl

theorem effectiveMagPermittivity_def
    (A : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Bvec : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (E : Fin 3 → ℝ) (B : ℝ) :
    effectiveMagPermittivity A Bvec E B =
      fun a ↦
        Bvec E B a +
          (∑ b : Fin 3, fderiv ℝ (fun B' ↦ A E B' a b) B 1 * E b) +
          fderiv ℝ (fun B' ↦ Bvec E B' a) B 1 * B := by
  unfold effectiveMagPermittivity; rfl

@[simp]
theorem effectiveMagPermittivity_apply
    (A : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Bvec : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (E : Fin 3 → ℝ) (B : ℝ) (a : Fin 3) :
    effectiveMagPermittivity A Bvec E B a =
      Bvec E B a +
        (∑ b : Fin 3, fderiv ℝ (fun B' ↦ A E B' a b) B 1 * E b) +
        fderiv ℝ (fun B' ↦ Bvec E B' a) B 1 * B := by
  unfold effectiveMagPermittivity; rfl

theorem effectiveElecPermeability_def
    (Ccov : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (Dscal : (Fin 3 → ℝ) → ℝ → ℝ)
    (E : Fin 3 → ℝ) (B : ℝ) :
    effectiveElecPermeability Ccov Dscal E B =
      fun a ↦
        Ccov E B a +
          (∑ b : Fin 3, fderiv ℝ (fun E' ↦ Ccov E' B b) E (Pi.single a 1) * E b) +
          fderiv ℝ (fun E' ↦ Dscal E' B) E (Pi.single a 1) * B := by
  unfold effectiveElecPermeability; rfl

@[simp]
theorem effectiveElecPermeability_apply
    (Ccov : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (Dscal : (Fin 3 → ℝ) → ℝ → ℝ)
    (E : Fin 3 → ℝ) (B : ℝ) (a : Fin 3) :
    effectiveElecPermeability Ccov Dscal E B a =
      Ccov E B a +
        (∑ b : Fin 3, fderiv ℝ (fun E' ↦ Ccov E' B b) E (Pi.single a 1) * E b) +
        fderiv ℝ (fun E' ↦ Dscal E' B) E (Pi.single a 1) * B := by
  unfold effectiveElecPermeability; rfl

theorem effectiveInvPermeability_def
    (Ccov : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (Dscal : (Fin 3 → ℝ) → ℝ → ℝ)
    (E : Fin 3 → ℝ) (B : ℝ) :
    effectiveInvPermeability Ccov Dscal E B =
      Dscal E B +
        (∑ a : Fin 3, fderiv ℝ (fun B' ↦ Ccov E B' a) B 1 * E a) +
        fderiv ℝ (fun B' ↦ Dscal E B') B 1 * B := by
  unfold effectiveInvPermeability; rfl

@[simp]
theorem effectiveInvPermeability_apply
    (Ccov : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (Dscal : (Fin 3 → ℝ) → ℝ → ℝ)
    (E : Fin 3 → ℝ) (B : ℝ) :
    effectiveInvPermeability Ccov Dscal E B =
      Dscal E B +
        (∑ a : Fin 3, fderiv ℝ (fun B' ↦ Ccov E B' a) B 1 * E a) +
        fderiv ℝ (fun B' ↦ Dscal E B') B 1 * B := by
  unfold effectiveInvPermeability; rfl

private lemma fderiv_comp_field_at {E : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {B : (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x)
    (m : Fin 3) (φ : (Fin 3 → ℝ) → ℝ → ℝ)
    (hφ : DifferentiableAt ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ φ p.1 p.2) (E x, B x)) :
    fderiv ℝ (fun y ↦ φ (E y) (B y)) x (Pi.single m 1) =
      (∑ b : Fin 3, fderiv ℝ (fun E' ↦ φ E' (B x)) (E x) (Pi.single b 1) *
        fderiv ℝ (fun y ↦ E y b) x (Pi.single m 1)) +
      fderiv ℝ (fun B' ↦ φ (E x) B') (B x) 1 * fderiv ℝ B x (Pi.single m 1) := by
  have hE_comp : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ E y i) x :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp
      x hE
  have hpair : DifferentiableAt ℝ (fun y ↦ (E y, B y)) x := hE.prodMk hB
  let ψ : (Fin 3 → ℝ) × ℝ → ℝ := fun p ↦ φ p.1 p.2
  have hcomp : (fun y ↦ φ (E y) (B y)) = ψ ∘ (fun y ↦ (E y, B y)) := rfl
  rw [hcomp, fderiv_comp x hφ hpair, ContinuousLinearMap.comp_apply]
  have hd_pair : fderiv ℝ (fun y ↦ (E y, B y)) x (Pi.single m 1) =
      (fderiv ℝ E x (Pi.single m 1), fderiv ℝ B x (Pi.single m 1)) := by
    rw [hE.fderiv_prodMk hB]; rfl
  rw [hd_pair]
  have hsplit : (fderiv ℝ E x (Pi.single m 1), fderiv ℝ B x (Pi.single m 1)) =
      (∑ b : Fin 3, fderiv ℝ (fun y ↦ E y b) x (Pi.single m 1) • (Pi.single b (1 : ℝ), (0 : ℝ))) +
        fderiv ℝ B x (Pi.single m 1) • ((0 : Fin 3 → ℝ), (1 : ℝ)) := by
    ext i
    · dsimp only
      have hi : fderiv ℝ E x (Pi.single m 1) i =
          fderiv ℝ (fun y ↦ E y i) x (Pi.single m 1) := by
        rw [fderiv_pi hE_comp]; rfl
      rw [hi]
      fin_cases i <;> simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]
  rw [hsplit, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 1
    have h1 : (fun E' ↦ φ E' (B x)) = ψ ∘ (fun E' ↦ (id E', (fun _ ↦ B x) E')) := rfl
    rw [h1, fderiv_comp (E x) hφ
        (differentiableAt_id.prodMk (differentiableAt_const (B x))),
      ContinuousLinearMap.comp_apply,
      differentiableAt_id.fderiv_prodMk (differentiableAt_const (B x))]
    simp
    rfl
  · rw [map_smul, smul_eq_mul, mul_comm]
    congr 1
    have h2 : (fun B' ↦ φ (E x) B') = ψ ∘ (fun B' ↦ (E x, B')) := rfl
    have hmk : (fderiv ℝ (fun B' ↦ (E x, B')) (B x)) 1 = ((0 : Fin 3 → ℝ), (1 : ℝ)) := by
      have h := (differentiableAt_const (E x)).fderiv_prodMk (differentiableAt_id :
        DifferentiableAt ℝ id (B x))
      have := DFunLike.congr_fun h 1
      simpa using this
    rw [h2, fderiv_comp (B x) hφ
        ((differentiableAt_const (E x)).prodMk differentiableAt_id),
      ContinuousLinearMap.comp_apply, hmk]

private lemma fderiv_sum_prod {f g : Fin 3 → (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : ∀ c, DifferentiableAt ℝ (f c) x) (hg : ∀ c, DifferentiableAt ℝ (g c) x)
    (v : Fin 3 → ℝ) :
    fderiv ℝ (fun y ↦ ∑ c : Fin 3, f c y * g c y) x v =
      ∑ c : Fin 3, (fderiv ℝ (f c) x v * g c x + f c x * fderiv ℝ (g c) x v) := by
  have hsum : (fun y ↦ ∑ c : Fin 3, f c y * g c y) = ∑ c : Fin 3, f c * g c := by
    ext y; simp
  rw [hsum, fderiv_sum fun c _ ↦ (hf c).mul (hg c)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [fderiv_mul (hf c) (hg c), add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Local chain-rule partial derivatives of homogeneous nonlinear constitutive relations
$D^a = \mathfrak{A}^a{}_b(E, B) E^b + \mathfrak{B}^a(E, B) B$ and
$H = \mathfrak{C}_a(E, B) E^a + \mathfrak{D}(E, B) B$ at a point `x` (`def_D;mu`, `def_H;mu`). -/
theorem constitutive_chain_rule_at
    {A : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {Bvec : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)}
    {Ccov : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)}
    {Dscal : (Fin 3 → ℝ) → ℝ → ℝ}
    {E : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {B : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hA : ∀ a c, DifferentiableAt ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ A p.1 p.2 a c) (E x, B x))
    (hBvec : ∀ a, DifferentiableAt ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ Bvec p.1 p.2 a) (E x, B x))
    (hCcov : ∀ a, DifferentiableAt ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ Ccov p.1 p.2 a) (E x, B x))
    (hDscal : DifferentiableAt ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ Dscal p.1 p.2) (E x, B x))
    (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x) (m : Fin 3) :
    (∀ a : Fin 3,
      fderiv ℝ (fun y ↦ constitutiveD (A (E y) (B y)) (Bvec (E y) (B y)) (E y) (B y) a) x
        (Pi.single m 1) =
      (∑ c : Fin 3, effectivePermittivity A Bvec (E x) (B x) a c *
        fderiv ℝ (fun y ↦ E y c) x (Pi.single m 1)) +
        effectiveMagPermittivity A Bvec (E x) (B x) a * fderiv ℝ B x (Pi.single m 1)) ∧
    (fderiv ℝ (fun y ↦ constitutiveH (Ccov (E y) (B y)) (E y) (Dscal (E y) (B y)) (B y)) x
        (Pi.single m 1) =
      (∑ c : Fin 3, effectiveElecPermeability Ccov Dscal (E x) (B x) c *
        fderiv ℝ (fun y ↦ E y c) x (Pi.single m 1)) +
        effectiveInvPermeability Ccov Dscal (E x) (B x) * fderiv ℝ B x (Pi.single m 1)) := by
  have hE_comp : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ E y i) x :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp
      x hE
  have hpair : DifferentiableAt ℝ (fun y ↦ (E y, B y)) x := hE.prodMk hB
  refine ⟨?_, ?_⟩
  · intro a
    have hfn : (fun y ↦ constitutiveD (A (E y) (B y)) (Bvec (E y) (B y)) (E y) (B y) a) =
        (fun y ↦ ∑ c : Fin 3, A (E y) (B y) a c * E y c) +
          (B * fun y ↦ Bvec (E y) (B y) a) := by
      ext y; simp
    rw [hfn]
    have hAc : ∀ c : Fin 3, DifferentiableAt ℝ (fun y ↦ A (E y) (B y) a c) x := by
      intro c
      let ψ : (Fin 3 → ℝ) × ℝ → ℝ := fun p ↦ A p.1 p.2 a c
      exact (hA a c : DifferentiableAt ℝ ψ (E x, B x)).comp x hpair
    have hBa : DifferentiableAt ℝ (fun y ↦ Bvec (E y) (B y) a) x := by
      let ψ : (Fin 3 → ℝ) × ℝ → ℝ := fun p ↦ Bvec p.1 p.2 a
      exact (hBvec a : DifferentiableAt ℝ ψ (E x, B x)).comp x hpair
    have hd1 : DifferentiableAt ℝ (fun y ↦ ∑ c : Fin 3, A (E y) (B y) a c * E y c) x :=
      DifferentiableAt.fun_sum fun c _ ↦ (hAc c).mul (hE_comp c)
    rw [fderiv_add hd1 (hB.mul hBa), add_apply,
      fderiv_sum_prod hAc hE_comp (Pi.single m 1),
      fderiv_mul hB hBa, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [fderiv_comp_field_at hE hB m (fun E' B' ↦ A E' B' a _) (hA a _),
      fderiv_comp_field_at hE hB m (fun E' B' ↦ Bvec E' B' a) (hBvec a),
      effectivePermittivity_apply, effectiveMagPermittivity_apply, Fin.sum_univ_three]
    ring
  · have hfn : (fun y ↦ constitutiveH (Ccov (E y) (B y)) (E y) (Dscal (E y) (B y)) (B y)) =
        (fun y ↦ ∑ c : Fin 3, Ccov (E y) (B y) c * E y c) +
          ((fun y ↦ Dscal (E y) (B y)) * B) := by
      ext y; simp
    rw [hfn]
    have hCc : ∀ c : Fin 3, DifferentiableAt ℝ (fun y ↦ Ccov (E y) (B y) c) x := by
      intro c
      let ψ : (Fin 3 → ℝ) × ℝ → ℝ := fun p ↦ Ccov p.1 p.2 c
      exact (hCcov c : DifferentiableAt ℝ ψ (E x, B x)).comp x hpair
    have hDs : DifferentiableAt ℝ (fun y ↦ Dscal (E y) (B y)) x := by
      let ψ : (Fin 3 → ℝ) × ℝ → ℝ := fun p ↦ Dscal p.1 p.2
      exact (hDscal : DifferentiableAt ℝ ψ (E x, B x)).comp x hpair
    have hd1 : DifferentiableAt ℝ (fun y ↦ ∑ c : Fin 3, Ccov (E y) (B y) c * E y c) x :=
      DifferentiableAt.fun_sum fun c _ ↦ (hCc c).mul (hE_comp c)
    rw [fderiv_add hd1 (hDs.mul hB), add_apply,
      fderiv_sum_prod hCc hE_comp (Pi.single m 1),
      fderiv_mul hDs hB, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [fderiv_comp_field_at hE hB m (fun E' B' ↦ Ccov E' B' _) (hCcov _),
      fderiv_comp_field_at hE hB m (fun E' B' ↦ Dscal E' B') hDscal,
      effectiveElecPermeability_apply, effectiveInvPermeability_apply, Fin.sum_univ_three]
    ring

/-- Chain-rule partial derivatives of homogeneous nonlinear constitutive relations
$D^a = \mathfrak{A}^a{}_b(E, B) E^b + \mathfrak{B}^a(E, B) B$ and
$H = \mathfrak{C}_a(E, B) E^a + \mathfrak{D}(E, B) B$ (`def_D;mu`, `def_H;mu`). -/
theorem constitutive_chain_rule
    {A : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {Bvec : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)}
    {Ccov : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)}
    {Dscal : (Fin 3 → ℝ) → ℝ → ℝ}
    {E : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {B : (Fin 3 → ℝ) → ℝ}
    (hA : ∀ a c, Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ A p.1 p.2 a c))
    (hBvec : ∀ a, Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ Bvec p.1 p.2 a))
    (hCcov : ∀ a, Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ Ccov p.1 p.2 a))
    (hDscal : Differentiable ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ Dscal p.1 p.2))
    (hE : Differentiable ℝ E) (hB : Differentiable ℝ B)
    (x : Fin 3 → ℝ) (m : Fin 3) :
    (∀ a : Fin 3,
      fderiv ℝ (fun y ↦ constitutiveD (A (E y) (B y)) (Bvec (E y) (B y)) (E y) (B y) a) x
        (Pi.single m 1) =
      (∑ c : Fin 3, effectivePermittivity A Bvec (E x) (B x) a c *
        fderiv ℝ (fun y ↦ E y c) x (Pi.single m 1)) +
        effectiveMagPermittivity A Bvec (E x) (B x) a * fderiv ℝ B x (Pi.single m 1)) ∧
    (fderiv ℝ (fun y ↦ constitutiveH (Ccov (E y) (B y)) (E y) (Dscal (E y) (B y)) (B y)) x
        (Pi.single m 1) =
      (∑ c : Fin 3, effectiveElecPermeability Ccov Dscal (E x) (B x) c *
        fderiv ℝ (fun y ↦ E y c) x (Pi.single m 1)) +
        effectiveInvPermeability Ccov Dscal (E x) (B x) * fderiv ℝ B x (Pi.single m 1)) :=
  constitutive_chain_rule_at (fun a c ↦ hA a c _) (fun a ↦ hBvec a _) (fun a ↦ hCcov a _)
    (hDscal _) (hE x) (hB x) m

end Papers.arxiv_2211_00477
