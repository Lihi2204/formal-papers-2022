module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Baker, Hedi Xia, Yiwei Wang, Elena
   Cherkaev, Akil Narayan, Long Chen, Jack Xin, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang,
   "Proximal Implicit ODE Solvers for Accelerating Learning Neural ODEs", arXiv:2204.08621v1,
   https://arxiv.org/abs/2204.08621. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta.DahlquistStability
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.UniformSpace.Matrix
public import Papers.arxiv_2204_08621.DormandPrince
public import Papers.arxiv_2204_08621.ProximalFormulations

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic

/-!
# Linear Stability Domains, $A$-Stability, and Multi-Dimensional Linear ODE Decay

Formalization of Section 3.1 (linear ODE test system, stiffness ratio, Table 1 linear stability
domains, scalar dynamical decay equivalences, $A$-stability of Backward Euler, Crank–Nicolson,
and $\mathrm{BDF}1$–$\mathrm{BDF}2$, non-$A$-stability of Forward Euler, DOPRI5,
$\mathrm{BDF}3$, and $\mathrm{BDF}4$, and multi-dimensional linear ODE decay) of Baker et al.
(`arXiv:2204.08621v1`). The 7-stage Dormand–Prince DOPRI5 method, stability polynomials
$F_1(z), F_2(z)$, stability domain $\mathcal{D}_{\mathrm{DP}}$, and Appendix A Butcher tableau
realizations are formalized in `Papers/arxiv_2204_08621/DormandPrince.lean` and re-exported here;
the normalized `bdf4` multistep tableau is re-exported from
`Papers/arxiv_2204_08621/ProximalFormulations.lean`.

## Main declarations

- `leftHalfPlane`, `IsAStableDomain`, `stiffnessRatio`, `one_le_stiffnessRatio`,
  `stiffnessRatio_eq_zero_of_zero_mem_spectrum`: open left half-plane $\mathbb{C}^-$, $A$-stability
  predicate for complex domains, matrix stiffness ratio $Q$, the lower bound $1 \le Q$ for Hurwitz
  matrices, and the totalized zero-eigenvalue guard.
- `stabilityDomainFE`, `stabilityDomainBE`, `stabilityDomainCN`, `stabilityDomainCN_iff_norm_lt`,
  `stabilityDomainCN_eq_tableau`, `closure_stabilityDomainCN_eq_dahlquist`:
  Table 1 linear stability domains for Forward Euler, Backward Euler, and Crank–Nicolson, and
  Runge–Kutta / Dahlquist bridges (with `dopri5Poly1`, `dopri5Poly2`, and `stabilityDomainDP`
  re-exported from `DormandPrince`).
- `forwardEuler_scalar_tendsto_zero_iff`, `backwardEuler_scalar_tendsto_zero_iff`,
  `crankNicolson_scalar_tendsto_zero_iff`: exact asymptotic decay equivalences on the scalar
  Dahlquist test equation $y' = \lambda y$.
- `isAStableDomain_stabilityDomainBE`, `isAStableDomain_stabilityDomainCN`,
  `isAStableDomain_stabilityDomainCN_of_tableau`, `isAStableAmplification_crankNicolson`,
  `isAStableAmplification_backwardEuler`, `not_isAStableDomain_stabilityDomainFE`,
  `not_isAStableDomain_stabilityDomainDP`, `bdf2_root_norm_lt_one_of_re_neg`,
  `bdf2_scalar_tendsto_zero_of_re_neg`, `not_isAStable_bdf3_witness`, `not_isMultistepAStable_bdf4`,
  `not_isAStable_bdf4_witness`: $A$-stability classification across single-step and multistep BDF
  methods.
- `linearOde_backwardEuler_tendsto_zero`, `linearOde_crankNicolson_tendsto_zero`,
  `linearOde_backwardEuler_tendsto_zero_real`, `linearOde_crankNicolson_tendsto_zero_real`,
  `linearOde_backwardEuler_vec_tendsto_zero`, `linearOde_crankNicolson_vec_tendsto_zero`:
  unconditional asymptotic stability for multi-dimensional Hurwitz linear systems
  $\mathbf{h}' = \mathbf{A}\mathbf{h}$.

## Source correspondence

- `main_arxiv.tex`:
  - Section 3.1 (`Eq. (13)`, `Table 1`, lines 275 and 911–958):
    `leftHalfPlane`, `IsAStableDomain`, `stiffnessRatio`, `one_le_stiffnessRatio`,
    `stiffnessRatio_eq_zero_of_zero_mem_spectrum`, `stabilityDomainFE`, `stabilityDomainBE`,
    `stabilityDomainCN`, `stabilityDomainCN_iff_norm_lt`, `stabilityDomainCN_eq_tableau`,
    `closure_stabilityDomainCN_eq_dahlquist`, `forwardEuler_scalar_tendsto_zero_iff`,
    `backwardEuler_scalar_tendsto_zero_iff`, `crankNicolson_scalar_tendsto_zero_iff`,
    `isAStableDomain_stabilityDomainBE`, `isAStableDomain_stabilityDomainCN`,
    `isAStableDomain_stabilityDomainCN_of_tableau`, `isAStableAmplification_crankNicolson`,
    `isAStableAmplification_backwardEuler`, `not_isAStableDomain_stabilityDomainFE`,
    `not_isAStableDomain_stabilityDomainDP`, `bdf2_root_norm_lt_one_of_re_neg`,
    `bdf2_scalar_tendsto_zero_of_re_neg`, `not_isAStable_bdf3_witness`,
    `not_isMultistepAStable_bdf4`, `not_isAStable_bdf4_witness`,
    `linearOde_backwardEuler_tendsto_zero`, `linearOde_crankNicolson_tendsto_zero`,
    `linearOde_backwardEuler_tendsto_zero_real`, `linearOde_crankNicolson_tendsto_zero_real`,
    `linearOde_backwardEuler_vec_tendsto_zero`, `linearOde_crankNicolson_vec_tendsto_zero`.
  - Appendix A (`main_arxiv.tex:1498–1530`): formalized in
    `Papers/arxiv_2204_08621/DormandPrince.lean`.
-/

public section

namespace Papers.arxiv_2204_08621

open scoped Topology NNReal ENNReal Matrix

/-! ### Left Half-Plane, $A$-Stability Predicate, and Stiffness Ratio -/

section StiffnessAndDomain

/-- The open left half-plane $\mathbb{C}^- = \{z \in \mathbb{C} \mid \mathrm{Re}(z) < 0\}$. -/
@[nolint defsWithUnderscore]
def leftHalfPlane : Set ℂ := {z : ℂ | z.re < 0}

/-- Definitional unfolding of `leftHalfPlane`. -/
lemma leftHalfPlane_def : leftHalfPlane = {z : ℂ | z.re < 0} := by rfl

/-- Membership characterization for `leftHalfPlane`. -/
@[simp, grind =]
lemma mem_leftHalfPlane_iff {z : ℂ} : z ∈ leftHalfPlane ↔ z.re < 0 := by exact Iff.rfl

/-- A complex stability domain $\mathcal{D} \subseteq \mathbb{C}$ is $A$-stable if
$\mathbb{C}^- \subseteq \mathcal{D}$. -/
@[nolint defsWithUnderscore]
def IsAStableDomain (D : Set ℂ) : Prop := leftHalfPlane ⊆ D

/-- Definitional unfolding of `IsAStableDomain`. -/
lemma isAStableDomain_def (D : Set ℂ) : IsAStableDomain D = (leftHalfPlane ⊆ D) := by rfl

/-- Characterization of `IsAStableDomain` via pointwise membership on $\mathrm{Re}(z) < 0$. -/
@[simp, grind =]
lemma isAStableDomain_iff {D : Set ℂ} :
    IsAStableDomain D ↔ ∀ z : ℂ, z.re < 0 → z ∈ D := by exact Iff.rfl

/-- The stiffness ratio $Q = \frac{\sup \{|\mathrm{Re}(\mu)| : \mu \in \sigma(\mathbf{A})\}}
{\inf \{|\mathrm{Re}(\mu)| : \mu \in \sigma(\mathbf{A})\}}$ of a real matrix
$\mathbf{A} \in \mathbb{R}^{d \times d}$. -/
@[nolint defsWithUnderscore]
noncomputable def stiffnessRatio {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup ((fun μ : ℂ ↦ |μ.re|) '' spectrum ℂ (A.map Complex.ofReal)) /
    sInf ((fun μ : ℂ ↦ |μ.re|) '' spectrum ℂ (A.map Complex.ofReal))

/-- Definitional unfolding of `stiffnessRatio`. -/
lemma stiffnessRatio_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    stiffnessRatio A =
      sSup ((fun μ : ℂ ↦ |μ.re|) '' spectrum ℂ (A.map Complex.ofReal)) /
        sInf ((fun μ : ℂ ↦ |μ.re|) '' spectrum ℂ (A.map Complex.ofReal)) := by rfl

/-- The stiffness ratio of any real square matrix is non-negative. -/
lemma stiffnessRatio_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ stiffnessRatio A := by
  dsimp [stiffnessRatio]
  refine div_nonneg (Real.sSup_nonneg fun x hx ↦ ?_) (Real.sInf_nonneg fun x hx ↦ ?_)
  · rcases hx with ⟨_, _, rfl⟩; exact abs_nonneg _
  · rcases hx with ⟨_, _, rfl⟩; exact abs_nonneg _

/-- For any nonempty square matrix $\mathbf{A} \in \mathbb{R}^{d \times d}$ ($d \ge 1$) whose
complex eigenvalues all lie in $\mathbb{C}^-$, the stiffness ratio satisfies
$1 \le Q(\mathbf{A})$. -/
theorem one_le_stiffnessRatio {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re < 0) :
    1 ≤ stiffnessRatio A := by
  let S : Set ℝ := (fun μ : ℂ ↦ |μ.re|) '' spectrum ℂ (A.map Complex.ofReal)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hchar_pos : 0 < (A.map Complex.ofReal).charpoly.degree := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    exact_mod_cast hd_pos
  obtain ⟨μ₀, hμ₀_root⟩ := IsAlgClosed.exists_root _ hchar_pos.ne'
  have hμ₀ : μ₀ ∈ spectrum ℂ (A.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ₀_root
  have hS_ne : S.Nonempty := ⟨|μ₀.re|, μ₀, hμ₀, rfl⟩
  have hS_fin : S.Finite := (Matrix.finite_spectrum (A.map Complex.ofReal)).image _
  obtain ⟨xmin, hxmin_mem, hxmin_le⟩ := hS_fin.isCompact.exists_isLeast hS_ne
  rcases hxmin_mem with ⟨μ_min, hμ_min, h_eq⟩
  have hsInf_eq : sInf S = xmin := IsLeast.csInf_eq ⟨⟨μ_min, hμ_min, h_eq⟩, hxmin_le⟩
  have hsInf_pos : 0 < sInf S := by
    rw [hsInf_eq, ← h_eq, abs_pos]
    exact (hA μ_min hμ_min).ne
  have hsInf_le : sInf S ≤ sSup S :=
    csInf_le_csSup hS_ne hS_fin.bddBelow hS_fin.bddAbove
  exact (one_le_div hsInf_pos).mpr hsInf_le

/-- Benchmark verification: for $\mathbf{A} = \mathrm{diag}(-1, -100)$, the stiffness ratio
equals $100$. -/
theorem stiffnessRatio_diagonal_two :
    stiffnessRatio (Matrix.diagonal (![-1, -100] : Fin 2 → ℝ)) = 100 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -100]
  have hmap : A.map Complex.ofReal = Matrix.diagonal (![-1, -100] : Fin 2 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hspec : spectrum ℂ (A.map Complex.ofReal) = {(-1 : ℂ), (-100 : ℂ)} := by
    rw [hmap, spectrum_diagonal]
    ext z
    simp
    tauto
  have himg : (fun μ : ℂ ↦ |μ.re|) '' spectrum ℂ (A.map Complex.ofReal) =
      {(1 : ℝ), (100 : ℝ)} := by
    rw [hspec]
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨μ, rfl | rfl, rfl⟩ <;> norm_num
    · rintro (rfl | rfl)
      · exact ⟨-1, Or.inl rfl, by norm_num⟩
      · exact ⟨-100, Or.inr rfl, by norm_num⟩
  rw [stiffnessRatio_def, himg]
  have hsup : sSup {(1 : ℝ), (100 : ℝ)} = 100 := by
    refine le_antisymm (csSup_le (by simp) fun x hx ↦ ?_)
      (le_csSup (Set.Finite.bddAbove (by simp)) (by simp))
    rcases hx with rfl | rfl <;> norm_num
  have hinf : sInf {(1 : ℝ), (100 : ℝ)} = 1 := by
    refine le_antisymm (csInf_le (Set.Finite.bddBelow (by simp)) (by simp))
      (le_csInf (by simp) fun x hx ↦ ?_)
    rcases hx with rfl | rfl <;> norm_num
  rw [hsup, hinf, div_one]

/-- Totalized zero-eigenvalue guard: whenever $0 \in \sigma(\mathbf{A})$ (so mathematically the
stiffness ratio $Q = \infty$), the real-valued totalization `stiffnessRatio A` evaluates to `0`
via division by `sInf = 0`. -/
theorem stiffnessRatio_eq_zero_of_zero_mem_spectrum {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (h0 : (0 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal)) :
    stiffnessRatio A = 0 := by
  let S : Set ℝ := (fun μ : ℂ ↦ |μ.re|) '' spectrum ℂ (A.map Complex.ofReal)
  have h0_mem : (0 : ℝ) ∈ S := ⟨0, h0, by simp⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _⟩
  have hsInf : sInf S = 0 :=
    le_antisymm (csInf_le hbdd h0_mem)
      (Real.sInf_nonneg fun x hx ↦ by rcases hx with ⟨_, _, rfl⟩; exact abs_nonneg _)
  rw [stiffnessRatio_def]
  change sSup S / sInf S = 0
  rw [hsInf, div_zero]

end StiffnessAndDomain

/-! ### Table 1 Linear Stability Domains and Scalar Decay Equivalences -/

section TableOneStability

/-- Linear stability domain of Forward Euler: $\mathcal{D}_{\mathrm{FE}} =
\{z \in \mathbb{C} \mid |1 + z| < 1\}$. -/
@[nolint defsWithUnderscore]
def stabilityDomainFE : Set ℂ := {z : ℂ | ‖1 + z‖ < 1}

/-- Definitional unfolding of `stabilityDomainFE`. -/
lemma stabilityDomainFE_def : stabilityDomainFE = {z : ℂ | ‖1 + z‖ < 1} := by rfl

/-- Membership characterization for `stabilityDomainFE`. -/
@[simp, grind =]
lemma mem_stabilityDomainFE_iff {z : ℂ} : z ∈ stabilityDomainFE ↔ ‖1 + z‖ < 1 := by exact Iff.rfl

/-- Linear stability domain of Backward Euler: $\mathcal{D}_{\mathrm{BE}} =
\{z \in \mathbb{C} \mid 1 < |1 - z|\}$. -/
@[nolint defsWithUnderscore]
def stabilityDomainBE : Set ℂ := {z : ℂ | 1 < ‖1 - z‖}

/-- Definitional unfolding of `stabilityDomainBE`. -/
lemma stabilityDomainBE_def : stabilityDomainBE = {z : ℂ | 1 < ‖1 - z‖} := by rfl

/-- Membership characterization for `stabilityDomainBE`. -/
@[simp, grind =]
lemma mem_stabilityDomainBE_iff {z : ℂ} : z ∈ stabilityDomainBE ↔ 1 < ‖1 - z‖ := by exact Iff.rfl

/-- Linear stability domain of Crank–Nicolson: $\mathcal{D}_{\mathrm{CN}} =
\{z \in \mathbb{C} \mid z \neq 2 \land |\frac{1 + z / 2}{1 - z / 2}| < 1\}$. -/
@[nolint defsWithUnderscore]
def stabilityDomainCN : Set ℂ := {z : ℂ | z ≠ 2 ∧ ‖(1 + z / 2) / (1 - z / 2)‖ < 1}

/-- Definitional unfolding of `stabilityDomainCN`. -/
lemma stabilityDomainCN_def :
    stabilityDomainCN = {z : ℂ | z ≠ 2 ∧ ‖(1 + z / 2) / (1 - z / 2)‖ < 1} := by rfl

/-- Membership characterization for `stabilityDomainCN`. -/
@[simp, grind =]
lemma mem_stabilityDomainCN_iff {z : ℂ} :
    z ∈ stabilityDomainCN ↔ z ≠ 2 ∧ ‖(1 + z / 2) / (1 - z / 2)‖ < 1 := by exact Iff.rfl

/-- Denominator-free norm characterization of Crank–Nicolson stability:
$z \in \mathcal{D}_{\mathrm{CN}} \iff |1 + z / 2| < |1 - z / 2|$. -/
theorem stabilityDomainCN_iff_norm_lt {z : ℂ} :
    z ∈ stabilityDomainCN ↔ ‖1 + z / 2‖ < ‖1 - z / 2‖ := by
  rw [mem_stabilityDomainCN_iff]
  constructor
  · rintro ⟨hz2, hdiv⟩
    have hden_ne : 1 - z / 2 ≠ 0 := fun h ↦ hz2 (by linear_combination -2 * h)
    have hden_pos : 0 < ‖1 - z / 2‖ := norm_pos_iff.mpr hden_ne
    rw [norm_div, div_lt_one hden_pos] at hdiv
    exact hdiv
  · intro hlt
    have hden_pos : 0 < ‖1 - z / 2‖ := lt_of_le_of_lt (norm_nonneg _) hlt
    have hz2 : z ≠ 2 := by
      rintro rfl
      simp at hden_pos
    refine ⟨hz2, ?_⟩
    rw [norm_div, div_lt_one hden_pos]
    exact hlt

private lemma tendsto_pow_mul_const_zero_iff {w y₀ : ℂ} (hy₀ : y₀ ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ w ^ k * y₀) Filter.atTop (𝓝 0) ↔ ‖w‖ < 1 := by
  constructor
  · intro ht
    have hnorm : Filter.Tendsto (fun k : ℕ ↦ ‖w‖ ^ k * ‖y₀‖) Filter.atTop (𝓝 0) := by
      simpa [norm_mul, norm_pow] using tendsto_zero_iff_norm_tendsto_zero.mp ht
    have hy_ne : ‖y₀‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀
    have hpow : Filter.Tendsto (fun k : ℕ ↦ ‖w‖ ^ k) Filter.atTop (𝓝 0) := by
      simpa [hy_ne] using hnorm.div_const ‖y₀‖
    by_contra! hge
    have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hpow
      (Filter.Eventually.of_forall fun k ↦ one_le_pow₀ hge)
    linarith
  · intro hw
    have hpow : Filter.Tendsto (fun k : ℕ ↦ ‖w‖ ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw
    have hnorm : Filter.Tendsto (fun k : ℕ ↦ ‖w ^ k * y₀‖) Filter.atTop (𝓝 0) := by
      simpa [norm_mul, norm_pow] using hpow.mul_const ‖y₀‖
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Scalar Forward Euler stability equivalence: for $y_0 \neq 0$, $(1 + z)^k y_0 \to 0$ as
$k \to \infty$ if and only if $z \in \mathcal{D}_{\mathrm{FE}}$. -/
theorem forwardEuler_scalar_tendsto_zero_iff {z y₀ : ℂ} (hy₀ : y₀ ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ (1 + z) ^ k * y₀) Filter.atTop (𝓝 0) ↔
      z ∈ stabilityDomainFE :=
  tendsto_pow_mul_const_zero_iff hy₀

/-- Scalar Backward Euler stability equivalence: for $z \neq 1$ and $y_0 \neq 0$,
$(1 - z)^{-k} y_0 \to 0$ as $k \to \infty$ if and only if $z \in \mathcal{D}_{\mathrm{BE}}$. -/
theorem backwardEuler_scalar_tendsto_zero_iff {z y₀ : ℂ} (hz : z ≠ 1) (hy₀ : y₀ ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ (1 - z)⁻¹ ^ k * y₀) Filter.atTop (𝓝 0) ↔
      z ∈ stabilityDomainBE := by
  rw [tendsto_pow_mul_const_zero_iff hy₀, norm_inv, mem_stabilityDomainBE_iff]
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  exact inv_lt_one_iff₀.trans (or_iff_right (by linarith))

/-- Scalar Crank–Nicolson stability equivalence: for $z \neq 2$ and $y_0 \neq 0$,
$\bigl(\frac{1 + z / 2}{1 - z / 2}\bigr)^k y_0 \to 0$ as $k \to \infty$ if and only if
$z \in \mathcal{D}_{\mathrm{CN}}$. -/
theorem crankNicolson_scalar_tendsto_zero_iff {z y₀ : ℂ} (hz : z ≠ 2) (hy₀ : y₀ ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ ((1 + z / 2) / (1 - z / 2)) ^ k * y₀) Filter.atTop (𝓝 0) ↔
      z ∈ stabilityDomainCN := by
  rw [tendsto_pow_mul_const_zero_iff hy₀, mem_stabilityDomainCN_iff]
  exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩

end TableOneStability

/-! ### $A$-Stability and Non-$A$-Stability Classification -/

section AStabilityClassification

/-- Backward Euler is $A$-stable ($\mathbb{C}^- \subseteq \mathcal{D}_{\mathrm{BE}}$). -/
theorem isAStableDomain_stabilityDomainBE : IsAStableDomain stabilityDomainBE := by
  intro z hz
  rw [mem_leftHalfPlane_iff] at hz
  rw [mem_stabilityDomainBE_iff]
  have hre : 1 < (1 - z).re := by simp; linarith
  exact lt_of_lt_of_le hre (Complex.re_le_norm (1 - z))

/-- Bridge from `LinearMultistep.isMultistepAStable_bdf1` to `IsAStableDomain stabilityDomainBE`. -/
theorem isAStableDomain_stabilityDomainBE_of_bdf1 : IsAStableDomain stabilityDomainBE := by
  intro z hz
  rw [mem_leftHalfPlane_iff] at hz
  obtain ⟨hne, hroots⟩ := LinearMultistep.isMultistepAStable_bdf1 z hz
  have hne' : ((1 : ℝ) : ℂ) - z * ((1 : ℝ) : ℂ) ≠ 0 := hne
  have h1mz : (1 : ℂ) - z ≠ 0 := by simpa using hne'
  have hroot : (LinearMultistep.bdf1.stabilityPoly z).eval ((1 - z)⁻¹) = 0 := by
    rw [LinearMultistep.eval_stabilityPoly, LinearMultistep.rhoPoly_def,
      LinearMultistep.sigmaPoly_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Complex.coe_algebraMap, Fin.val_zero, Fin.val_one]
    rw [show LinearMultistep.bdf1.alpha 0 = -1 from rfl,
      show LinearMultistep.bdf1.alpha 1 = 1 from rfl,
      show LinearMultistep.bdf1.beta 0 = 0 from rfl,
      show LinearMultistep.bdf1.beta 1 = 1 from rfl]
    push_cast
    linear_combination mul_inv_cancel₀ h1mz
  have hnorm : ‖(1 - z)⁻¹‖ < 1 := hroots ((1 - z)⁻¹) hroot
  rw [norm_inv, inv_lt_one_iff₀] at hnorm
  rw [mem_stabilityDomainBE_iff]
  rcases hnorm with hle0 | hgt1
  · linarith [norm_pos_iff.mpr h1mz]
  · exact hgt1

/-- Crank–Nicolson is $A$-stable ($\mathbb{C}^- \subseteq \mathcal{D}_{\mathrm{CN}}$). -/
theorem isAStableDomain_stabilityDomainCN : IsAStableDomain stabilityDomainCN := by
  intro z hz
  rw [mem_leftHalfPlane_iff] at hz
  rw [stabilityDomainCN_iff_norm_lt]
  have hsq : ‖1 + z / 2‖ ^ 2 < ‖1 - z / 2‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
      Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im, zero_add, zero_sub]
    nlinarith
  nlinarith [norm_nonneg (1 + z / 2), norm_nonneg (1 - z / 2)]

/-- Bridge from `stabilityDomainCN` to the canonical implicit trapezoidal (Crank–Nicolson)
Runge–Kutta stability function `NumericalAnalysis.RungeKutta.implicitTrapezoidTableau`. -/
theorem stabilityDomainCN_eq_tableau :
    stabilityDomainCN =
      {z : ℂ | z ≠ 2 ∧
        ‖NumericalAnalysis.RungeKutta.implicitTrapezoidTableau.stabilityFunction z‖ < 1} := by
  ext z
  change (z ≠ 2 ∧ ‖(1 + z / 2) / (1 - z / 2)‖ < 1) ↔
    (z ≠ 2 ∧ ‖NumericalAnalysis.RungeKutta.implicitTrapezoidTableau.stabilityFunction z‖ < 1)
  exact and_congr_right fun hz ↦ by
    rw [NumericalAnalysis.RungeKutta.implicitTrapezoidTableau_stabilityFunction hz]

/-- Bridge deriving `IsAStableDomain stabilityDomainCN` from the canonical Runge–Kutta $A$-stability
theorem `NumericalAnalysis.RungeKutta.implicitTrapezoidTableau_isAStable`. -/
theorem isAStableDomain_stabilityDomainCN_of_tableau : IsAStableDomain stabilityDomainCN := by
  intro z hz
  rw [mem_leftHalfPlane_iff] at hz
  obtain ⟨hdet, hle⟩ :=
    ButcherTableau.isAStable_iff.mp
      NumericalAnalysis.RungeKutta.implicitTrapezoidTableau_isAStable z hz.le
  rw [NumericalAnalysis.RungeKutta.det_implicitTrapezoidTableau_stabilityPencil] at hdet
  have hz2 : z ≠ 2 := by
    rintro rfl
    norm_num at hdet
  rw [NumericalAnalysis.RungeKutta.implicitTrapezoidTableau_stabilityFunction hz2] at hle
  rw [mem_stabilityDomainCN_iff]
  refine ⟨hz2, lt_of_le_of_ne hle fun heq ↦ ?_⟩
  rw [norm_div, div_eq_iff (norm_ne_zero_iff.mpr hdet), one_mul] at heq
  have hsq : ‖1 + z / 2‖ ^ 2 = ‖1 - z / 2‖ ^ 2 := by rw [heq]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.add_im, Complex.sub_im, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    zero_add, zero_sub] at hsq
  linarith

/-- Closed-disk Dahlquist stability region characterization of Crank–Nicolson on `ℂ \ {2}`. -/
theorem closure_stabilityDomainCN_eq_dahlquist :
    {z : ℂ | z ≠ 2} ∩
        Dahlquist.stabilityRegion
          NumericalAnalysis.RungeKutta.implicitTrapezoidTableau.stabilityFunction =
      {z : ℂ | z ≠ 2 ∧ ‖(1 + z / 2) / (1 - z / 2)‖ ≤ 1} := by
  ext z
  change (z ≠ 2 ∧
      ‖NumericalAnalysis.RungeKutta.implicitTrapezoidTableau.stabilityFunction z‖ ≤ 1) ↔
    (z ≠ 2 ∧ ‖(1 + z / 2) / (1 - z / 2)‖ ≤ 1)
  exact and_congr_right fun hz ↦ by
    rw [NumericalAnalysis.RungeKutta.implicitTrapezoidTableau_stabilityFunction hz]

/-- Crank–Nicolson's rational amplification function is $A$-stable in the sense of
`Dahlquist.IsAStableAmplification`. -/
theorem isAStableAmplification_crankNicolson :
    Dahlquist.IsAStableAmplification (fun z : ℂ ↦ (1 + z / 2) / (1 - z / 2)) := by
  rw [Dahlquist.isAStableAmplification_iff]
  intro z hz
  have hz2 : z ≠ 2 := by
    rintro rfl
    norm_num at hz
  rw [← NumericalAnalysis.RungeKutta.implicitTrapezoidTableau_stabilityFunction hz2]
  exact NumericalAnalysis.RungeKutta.implicitTrapezoidTableau_isAStable.isAStableAmplification z hz

/-- Backward Euler's rational amplification function is $A$-stable in the sense of
`Dahlquist.IsAStableAmplification`. -/
theorem isAStableAmplification_backwardEuler :
    Dahlquist.IsAStableAmplification (fun z : ℂ ↦ (1 - z)⁻¹) := by
  rw [Dahlquist.isAStableAmplification_iff]
  intro z hz
  have hz1 : z ≠ 1 := by
    rintro rfl
    norm_num at hz
  rw [← backwardEulerTableau_stabilityFunction hz1]
  exact backwardEulerTableau_isAStable.isAStableAmplification z hz

/-- Forward Euler is not $A$-stable
($\neg\, \mathrm{IsAStableDomain}\,\mathcal{D}_{\mathrm{FE}}$). -/
theorem not_isAStableDomain_stabilityDomainFE : ¬ IsAStableDomain stabilityDomainFE := by
  intro h
  have hmem : (-2 : ℂ) ∈ stabilityDomainFE := h (by simp [leftHalfPlane])
  rw [mem_stabilityDomainFE_iff] at hmem
  norm_num at hmem

/-- Dormand–Prince DOPRI5 is not $A$-stable
($\neg\, \mathrm{IsAStableDomain}\,\mathcal{D}_{\mathrm{DP}}$). -/
theorem not_isAStableDomain_stabilityDomainDP : ¬ IsAStableDomain stabilityDomainDP := by
  intro h
  have hmem : (-10 : ℂ) ∈ stabilityDomainDP := h (by simp [leftHalfPlane])
  rw [mem_stabilityDomainDP_iff] at hmem
  have h1 : dopri5Poly1 (-10 : ℂ) = ((3373 / 3 : ℝ) : ℂ) := by
    rw [dopri5Poly1_def]
    push_cast
    norm_num
  have hnorm : ‖dopri5Poly1 (-10 : ℂ)‖ = 3373 / 3 := by
    rw [h1, Complex.norm_real]
    norm_num
  linarith [hmem.1]

/-- Exact $\mathrm{BDF}2$ characteristic root modulus bound: if $\mathrm{Re}(z) < 0$ and
$(\frac{3}{2} - z) \zeta^2 - 2\zeta + \frac{1}{2} = 0$, then $|\zeta| < 1$. -/
theorem bdf2_root_norm_lt_one_of_re_neg {z ζ : ℂ} (hz : z.re < 0)
    (hζ : (3 / 2 - z) * ζ ^ 2 - 2 * ζ + 1 / 2 = 0) : ‖ζ‖ < 1 := by
  have hζ_ne : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have hz_eq : z = (1 - ζ⁻¹) + 1 / 2 * (1 - ζ⁻¹) ^ 2 := by
    have h1 : (3 / 2 - z) - 2 * ζ⁻¹ + 1 / 2 * ζ⁻¹ ^ 2 = 0 := by
      calc (3 / 2 - z) - 2 * ζ⁻¹ + 1 / 2 * ζ⁻¹ ^ 2
          = ((3 / 2 - z) * ζ ^ 2 - 2 * ζ + 1 / 2) * ζ⁻¹ ^ 2 := by
            field_simp [hζ_ne]
        _ = 0 := by rw [hζ, zero_mul]
    linear_combination -h1
  let w : ℂ := 1 - ζ⁻¹
  let u : ℝ := w.re
  let v : ℝ := w.im
  have hz_re : z.re = u + 1 / 2 * (u ^ 2 - v ^ 2) := by
    rw [hz_eq]
    change (w + 1 / 2 * w ^ 2).re = u + 1 / 2 * (u ^ 2 - v ^ 2)
    simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero, sq]
    ring
  have hinv_sq : ‖ζ‖⁻¹ ^ 2 = (1 - u) ^ 2 + v ^ 2 := by
    rw [← norm_inv, show ζ⁻¹ = 1 - w by simp [w], Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  have hident : z.re = u ^ 2 + (1 - ‖ζ‖⁻¹ ^ 2) / 2 := by
    rw [hz_re, hinv_sq]
    ring
  have hinv_gt : 1 < ‖ζ‖⁻¹ := by
    have hsq_gt : 1 < ‖ζ‖⁻¹ ^ 2 := by nlinarith [sq_nonneg u]
    nlinarith [norm_nonneg ζ, inv_nonneg.mpr (norm_nonneg ζ)]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hζ_ne)).mp hinv_gt

/-- Algebraic identity relating `(LinearMultistep.bdf2.stabilityPoly z).eval ζ` to
$(\frac{3}{2} - z)\zeta^2 - 2\zeta + \frac{1}{2}$. -/
theorem bdf2_stabilityPoly_eval (z ζ : ℂ) :
    (LinearMultistep.bdf2.stabilityPoly z).eval ζ =
      (2 / 3 : ℂ) * ((3 / 2 - z) * ζ ^ 2 - 2 * ζ + 1 / 2) := by
  rw [LinearMultistep.eval_stabilityPoly, LinearMultistep.rhoPoly_def,
    LinearMultistep.sigmaPoly_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Complex.coe_algebraMap, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show LinearMultistep.bdf2.alpha 0 = 1 / 3 from rfl,
    show LinearMultistep.bdf2.alpha 1 = -4 / 3 from rfl,
    show LinearMultistep.bdf2.alpha 2 = 1 from rfl,
    show LinearMultistep.bdf2.beta 0 = 0 from rfl,
    show LinearMultistep.bdf2.beta 1 = 0 from rfl,
    show LinearMultistep.bdf2.beta 2 = 2 / 3 from rfl]
  push_cast
  ring

/-- Direct proof of `LinearMultistep.bdf2.IsMultistepAStable` from
`bdf2_root_norm_lt_one_of_re_neg`, bridging to `LinearMultistep.isMultistepAStable_bdf2`. -/
theorem isMultistepAStable_bdf2_of_root_bound : LinearMultistep.bdf2.IsMultistepAStable := by
  intro q hq
  refine ⟨fun h0 ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have h0' : ((1 : ℝ) : ℂ) - q * ((2 / 3 : ℝ) : ℂ) = 0 := h0
    have hre := congr_arg Complex.re h0'
    simp at hre
    linarith
  · rw [bdf2_stabilityPoly_eval] at hζ
    have hroot : (3 / 2 - q) * ζ ^ 2 - 2 * ζ + 1 / 2 = 0 :=
      (mul_eq_zero.mp hζ).resolve_left (by norm_num)
    exact bdf2_root_norm_lt_one_of_re_neg hq hroot

/-- Scalar $\mathrm{BDF}1$ (Backward Euler) recurrence decay on $\mathbb{C}^-$: if
$\mathrm{Re}(z) < 0$ and $(1 - z) y_{k+1} - y_k = 0$ for all $k$, then $y_k \to 0$. -/
theorem bdf1_scalar_tendsto_zero_of_re_neg {z : ℂ} (hz : z.re < 0) {y : ℕ → ℂ}
    (hy : ∀ k : ℕ, (1 - z) * y (k + 1) - y k = 0) :
    Filter.Tendsto y Filter.atTop (𝓝 0) := by
  have h1mz : 1 - z ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
    linarith
  have hy_eq : ∀ k : ℕ, y k = (1 - z)⁻¹ ^ k * y 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := sub_eq_zero.mp (hy k)
      calc y (k + 1)
          = (1 - z)⁻¹ * ((1 - z) * y (k + 1)) := by
            rw [← mul_assoc, inv_mul_cancel₀ h1mz, one_mul]
        _ = (1 - z)⁻¹ * y k := by rw [hk]
        _ = (1 - z)⁻¹ ^ (k + 1) * y 0 := by rw [ih, pow_succ']; ring
  rw [show y = fun k ↦ (1 - z)⁻¹ ^ k * y 0 from funext hy_eq]
  rcases eq_or_ne (y 0) 0 with hy0 | hy0
  · simp [hy0]
  · have hz1 : z ≠ 1 := by
      intro h1
      rw [h1] at hz
      norm_num at hz
    exact (backwardEuler_scalar_tendsto_zero_iff hz1 hy0).mpr
      (isAStableDomain_stabilityDomainBE hz)

/-- Explicit witness in $\mathbb{C}^-$ showing $\mathrm{BDF}3$ fails $A$-stability: at
$z = -\frac{1}{12} + i\frac{3\sqrt{3}}{4}$, the oscillatory sequence
$y_k = \bigl(\frac{1}{2} + i\frac{\sqrt{3}}{2}\bigr)^k$ satisfies the $\mathrm{BDF}3$
recurrence and has $|y_k| = 1$ for all $k$. -/
theorem not_isAStable_bdf3_witness :
    ∃ z ∈ leftHalfPlane, ∃ y : ℕ → ℂ,
      (∀ k : ℕ, (11 / 6 - z) * y (k + 3) - 3 * y (k + 2) +
        (3 / 2) * y (k + 1) - (1 / 3) * y k = 0) ∧
      (∀ k : ℕ, ‖y k‖ = 1) ∧
      ¬ Filter.Tendsto y Filter.atTop (𝓝 0) := by
  let z : ℂ := -1 / 12 + Complex.I * (3 * Real.sqrt 3 / 4)
  let ζ : ℂ := 1 / 2 + Complex.I * (Real.sqrt 3 / 2)
  have hz : z ∈ leftHalfPlane := by
    rw [mem_leftHalfPlane_iff]
    simp [z]
    norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hζ2 : ζ ^ 2 = -1 / 2 + Complex.I * (Real.sqrt 3 / 2) := by
    apply Complex.ext <;> simp [ζ, pow_two] <;> linarith
  have hζ3 : ζ ^ 3 = -1 := by
    rw [pow_succ, hζ2]
    apply Complex.ext <;> simp [ζ] <;> linarith
  have hchar : (11 / 6 - z) * ζ ^ 3 - 3 * ζ ^ 2 + (3 / 2) * ζ - 1 / 3 = 0 := by
    rw [hζ3, hζ2]
    apply Complex.ext <;> simp [z, ζ] <;> ring
  have hζ_norm : ‖ζ‖ = 1 := by
    have hsq : ‖ζ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [ζ]
      linarith
    nlinarith [norm_nonneg ζ]
  refine ⟨z, hz, fun k ↦ ζ ^ k, fun k ↦ ?_, fun k ↦ by simp [hζ_norm], fun ht ↦ ?_⟩
  · calc (11 / 6 - z) * ζ ^ (k + 3) - 3 * ζ ^ (k + 2) + (3 / 2) * ζ ^ (k + 1) - (1 / 3) * ζ ^ k
        = ζ ^ k * ((11 / 6 - z) * ζ ^ 3 - 3 * ζ ^ 2 + (3 / 2) * ζ - 1 / 3) := by ring
      _ = 0 := by rw [hchar, mul_zero]
  · have hnorm_t : Filter.Tendsto (fun k : ℕ ↦ ‖ζ ^ k‖) Filter.atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp ht
    simp_rw [norm_pow, hζ_norm, one_pow] at hnorm_t
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm_t
    norm_num at h10

/-- Normalized $\mathrm{BDF}4$ fails multistep $A$-stability (witnessed at
$z = -\frac{2}{3} + i\frac{8}{3}$ and $\zeta = i$). -/
theorem not_isMultistepAStable_bdf4 : ¬ bdf4.IsMultistepAStable := by
  intro hast
  let q : ℂ := -2 / 3 + Complex.I * (8 / 3)
  have hq : q.re < 0 := by simp [q]; norm_num
  have hpi : (bdf4.stabilityPoly q).eval Complex.I = 0 := by
    rw [LinearMultistep.eval_stabilityPoly, LinearMultistep.rhoPoly_def,
      LinearMultistep.sigmaPoly_def, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [bdf4_def, Fin.isValue, Matrix.cons_val_zero, Fin.val_zero, pow_zero,
      Matrix.cons_val_one, Fin.val_one, pow_one, Matrix.cons_val_two, Fin.val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, mul_one]
    apply Complex.ext <;> simp [q] <;> norm_num
  have hlt := (hast q hq).2 Complex.I hpi
  simp at hlt

/-- Explicit witness in $\mathbb{C}^-$ showing $\mathrm{BDF}4$ fails $A$-stability: at
$z = -\frac{2}{3} + i\frac{8}{3}$, the periodic sequence $y_k = i^k$ satisfies the
$\mathrm{BDF}4$ recurrence and has $|y_k| = 1$ for all $k$. -/
theorem not_isAStable_bdf4_witness :
    ∃ z ∈ leftHalfPlane, ∃ y : ℕ → ℂ,
      (∀ k : ℕ, (25 / 12 - z) * y (k + 4) - 4 * y (k + 3) +
        3 * y (k + 2) - (4 / 3) * y (k + 1) + (1 / 4) * y k = 0) ∧
      (∀ k : ℕ, ‖y k‖ = 1) ∧
      ¬ Filter.Tendsto y Filter.atTop (𝓝 0) := by
  let z : ℂ := -2 / 3 + Complex.I * (8 / 3)
  have hz : z ∈ leftHalfPlane := by
    rw [mem_leftHalfPlane_iff]
    simp [z]
    norm_num
  have hchar : (25 / 12 - z) * Complex.I ^ 4 - 4 * Complex.I ^ 3 +
      3 * Complex.I ^ 2 - (4 / 3) * Complex.I + 1 / 4 = 0 := by
    apply Complex.ext <;> simp [z, pow_succ] <;> norm_num
  refine ⟨z, hz, fun k ↦ Complex.I ^ k, fun k ↦ ?_, fun k ↦ by simp, fun ht ↦ ?_⟩
  · calc (25 / 12 - z) * Complex.I ^ (k + 4) - 4 * Complex.I ^ (k + 3) +
          3 * Complex.I ^ (k + 2) - (4 / 3) * Complex.I ^ (k + 1) + (1 / 4) * Complex.I ^ k
        = Complex.I ^ k * ((25 / 12 - z) * Complex.I ^ 4 - 4 * Complex.I ^ 3 +
            3 * Complex.I ^ 2 - (4 / 3) * Complex.I + 1 / 4) := by ring
      _ = 0 := by rw [hchar, mul_zero]
  · have hnorm_t : Filter.Tendsto (fun k : ℕ ↦ ‖Complex.I ^ k‖) Filter.atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp ht
    simp only [norm_pow, Complex.norm_I, one_pow] at hnorm_t
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm_t
    norm_num at h10

end AStabilityClassification

/-! ### Matrix Power Decay, $\mathrm{BDF}2$ Recurrence Decay, and Linear ODE Stability -/

section LinearOdeStability

private lemma continuous_matrix_entry {d : ℕ} {α : Type*} [TopologicalSpace α]
    (i j : Fin d) : Continuous (fun N : Matrix (Fin d) (Fin d) α ↦ N i j) :=
  continuous_pi_iff.mp (continuous_pi_iff.mp continuous_id i) j

open scoped Matrix.Norms.L2Operator in
private lemma tendsto_pow_zero_of_spectrum_norm_lt_one {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ μ ∈ spectrum ℂ M, ‖μ‖ < 1) :
    Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (𝓝 0) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hzero : ∀ k : ℕ, M ^ k = 0 := fun k ↦ Subsingleton.elim (M ^ k) 0
    simp_rw [hzero]
    exact tendsto_const_nhds
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hnt : Nontrivial (Matrix (Fin d) (Fin d) ℂ) := ⟨⟨1, 0, fun h ↦ by
      have := congr_fun (congr_fun h ⟨0, hd_pos⟩) ⟨0, hd_pos⟩
      simp at this⟩⟩
    have hspec : spectralRadius ℂ M < ((1 : ℝ≥0) : ℝ≥0∞) := by
      refine spectrum.spectralRadius_lt_of_forall_lt M fun μ hμ ↦ ?_
      exact NNReal.coe_lt_coe.mp (by simpa using hM μ hμ)
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hspec
    have hgr_lt1 : gelfandRadius M < 1 := by
      by_contra! hge
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (gelfandRadius M) := by
        simpa using ENNReal.ofReal_le_ofReal hge
      exact not_lt_of_ge h1 (by simpa using hspec)
    let r : ℝ := (gelfandRadius M + 1) / 2
    have hgr_nonneg : 0 ≤ gelfandRadius M := gelfandRadius_nonneg M
    have hr_nonneg : 0 ≤ r := by dsimp [r]; linarith
    have hgr_lt_r : gelfandRadius M < r := by dsimp [r]; linarith
    have hr_lt1 : r < 1 := by dsimp [r]; linarith
    obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt M hgr_lt_r
    have hpow_r : Filter.Tendsto (fun k : ℕ ↦ r ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1
    have hC_tendsto : Filter.Tendsto (fun k : ℕ ↦ C * r ^ k) Filter.atTop (𝓝 0) := by
      simpa using hpow_r.const_mul C
    have hnorm_tendsto : Filter.Tendsto (fun k : ℕ ↦ ‖M ^ k‖) Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC_tendsto
        (fun _ ↦ norm_nonneg _) hC
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto

/-- Scalar $\mathrm{BDF}2$ recurrence decay on $\mathbb{C}^-$: for any $z \in \mathbb{C}$ with
$\mathrm{Re}(z) < 0$ and any sequence $y : \mathbb{N} \to \mathbb{C}$ satisfying
$(\frac{3}{2} - z) y_{k+2} - 2 y_{k+1} + \frac{1}{2} y_k = 0$ for all $k$,
$\lim_{k \to \infty} y_k = 0$. -/
theorem bdf2_scalar_tendsto_zero_of_re_neg {z : ℂ} (hz : z.re < 0) {y : ℕ → ℂ}
    (hy : ∀ k : ℕ, (3 / 2 - z) * y (k + 2) - 2 * y (k + 1) + (1 / 2) * y k = 0) :
    Filter.Tendsto y Filter.atTop (𝓝 0) := by
  have hden_ne : (3 / 2 : ℂ) - z ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
    linarith
  let a : ℂ := 2 / (3 / 2 - z)
  let b : ℂ := -(1 / 2) / (3 / 2 - z)
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; b, a]
  have hspec : ∀ ζ ∈ spectrum ℂ M, ‖ζ‖ < 1 := by
    intro ζ hζ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      Matrix.charpoly_fin_two] at hζ
    have htrace : M.trace = a := by simp [M, Matrix.trace]
    have hdet : M.det = -b := by simp [M, Matrix.det_fin_two]
    rw [htrace, hdet] at hζ
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C] at hζ
    have ha : (3 / 2 - z) * a = 2 := mul_div_cancel₀ _ hden_ne
    have hb : (3 / 2 - z) * b = -(1 / 2) := mul_div_cancel₀ _ hden_ne
    have hroot : (3 / 2 - z) * ζ ^ 2 - 2 * ζ + 1 / 2 = 0 := by
      calc (3 / 2 - z) * ζ ^ 2 - 2 * ζ + 1 / 2
          = (3 / 2 - z) * ζ ^ 2 - ((3 / 2 - z) * a) * ζ - ((3 / 2 - z) * b) := by
            rw [ha, hb]
            ring
        _ = (3 / 2 - z) * (ζ ^ 2 - a * ζ + -b) := by ring
        _ = 0 := by rw [hζ, mul_zero]
    exact bdf2_root_norm_lt_one_of_re_neg hz hroot
  have hM_tendsto : Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_zero_of_spectrum_norm_lt_one M hspec
  have hvec : ∀ k : ℕ, Matrix.mulVec (M ^ k) ![y 0, y 1] = ![y k, y (k + 1)] := by
    intro k
    induction k with
    | zero =>
      ext i
      fin_cases i <;> simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      ext i
      fin_cases i
      · simp [M, Matrix.mulVec, dotProduct]
      · dsimp
        have hrow1 : (Matrix.mulVec M ![y k, y (k + 1)]) 1 = b * y k + a * y (k + 1) := by
          simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hrow1]
        have hk := hy k
        have ha : (3 / 2 - z) * a = 2 := mul_div_cancel₀ _ hden_ne
        have hb : (3 / 2 - z) * b = -(1 / 2) := mul_div_cancel₀ _ hden_ne
        apply mul_left_cancel₀ hden_ne
        calc (3 / 2 - z) * (b * y k + a * y (k + 1))
            = ((3 / 2 - z) * b) * y k + ((3 / 2 - z) * a) * y (k + 1) := by ring
          _ = -(1 / 2) * y k + 2 * y (k + 1) := by rw [hb, ha]
          _ = (3 / 2 - z) * y (k + 2) := by linear_combination -hk
  have hy_eq : ∀ k : ℕ, y k = (M ^ k) 0 0 * y 0 + (M ^ k) 0 1 * y 1 := by
    intro k
    have h0 := congr_fun (hvec k) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
    exact h0.symm
  rw [show y = fun k ↦ (M ^ k) 0 0 * y 0 + (M ^ k) 0 1 * y 1 from funext hy_eq]
  have h00 : Filter.Tendsto (fun k : ℕ ↦ (M ^ k) 0 0) Filter.atTop (𝓝 0) :=
    (continuous_matrix_entry 0 0).tendsto 0 |>.comp hM_tendsto
  have h01 : Filter.Tendsto (fun k : ℕ ↦ (M ^ k) 0 1) Filter.atTop (𝓝 0) :=
    (continuous_matrix_entry 0 1).tendsto 0 |>.comp hM_tendsto
  simpa using (h00.mul_const (y 0)).add (h01.mul_const (y 1))

private lemma isUnit_one_sub_complex_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) {r : ℝ}
    (hr : 0 < r) (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) :
    IsUnit (1 - r • A) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hnot_mem : (r : ℂ)⁻¹ ∉ spectrum ℂ A := by
    intro hmem
    have hre := hA ((r : ℂ)⁻¹) hmem
    rw [← Complex.ofReal_inv, Complex.ofReal_re] at hre
    linarith [inv_pos.mpr hr]
  rw [spectrum.notMem_iff] at hnot_mem
  have heq : (1 - r • A : Matrix (Fin d) (Fin d) ℂ) =
      (r : ℂ) • (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) ((r : ℂ)⁻¹) - A) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Algebra.algebraMap_eq_smul_one, smul_eq_mul, Complex.real_smul]
    split_ifs
    · rw [mul_sub, mul_one, mul_inv_cancel₀ hr_ne]
    · simp
  rw [heq]
  exact IsUnit.smul (Units.mk0 (r : ℂ) hr_ne) hnot_mem

private lemma isUnit_one_sub_real_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {r : ℝ}
    (hr : 0 < r) (hA : ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re < 0) :
    IsUnit (1 - r • A) := by
  have hunitC : IsUnit (1 - r • (A.map Complex.ofReal)) :=
    isUnit_one_sub_complex_smul (A.map Complex.ofReal) hr hA
  have hmap : (1 - r • A).map Complex.ofReal = 1 - r • (A.map Complex.ofReal) := by
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hunitC ⊢
  intro hdet0
  apply hunitC
  have hdet : (1 - r • (A.map Complex.ofReal)).det = Complex.ofReal (1 - r • A).det := by
    rw [← hmap]
    exact (RingHom.map_det Complex.ofRealHom (1 - r • A)).symm
  rw [hdet, hdet0, Complex.ofReal_zero]

private lemma isUnit_of_mul_eq_smul {d : ℕ} {B X Y : Matrix (Fin d) (Fin d) ℂ}
    (hB : IsUnit B) {c : ℂ} (hc : c ≠ 0) (hid : B * X = c • Y) (hY : IsUnit Y) :
    IsUnit X := by
  have hdetB : B.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hdetY : Y.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Y).mp hY)
  have hdet : B.det * X.det = c ^ d * Y.det := by
    calc B.det * X.det
        = (B * X).det := (Matrix.det_mul B X).symm
      _ = (c • Y).det := by rw [hid]
      _ = c ^ d * Y.det := by simp
  have hdetX : X.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet
    exact mul_ne_zero (pow_ne_zero d hc) hdetY hdet.symm
  exact (Matrix.isUnit_iff_isUnit_det X).mpr (isUnit_iff_ne_zero.mpr hdetX)

private lemma mem_spectrum_inv_one_sub_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) {r : ℝ}
    (hr : 0 < r) (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (hu : IsUnit (1 - r • A)) {ν : ℂ}
    (hν : ν ∈ spectrum ℂ ((1 - r • A)⁻¹)) :
    ∃ μ ∈ spectrum ℂ A, ν = (1 - (r : ℂ) * μ)⁻¹ ∧ 1 < (1 - (r : ℂ) * μ).re := by
  have hBinv : (1 - r • A) * (1 - r • A)⁻¹ = 1 := by
    rw [← hu.unit_spec, ← Matrix.coe_units_inv]
    exact hu.unit.mul_inv
  have hinv_unit : IsUnit ((1 - r • A)⁻¹) := by
    rw [← hu.unit_spec, ← Matrix.coe_units_inv]
    exact hu.unit⁻¹.isUnit
  have hν_ne : ν ≠ 0 := by
    rintro rfl
    exact spectrum.zero_notMem ℂ hinv_unit hν
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let μ : ℂ := (1 - ν⁻¹) / (r : ℂ)
  have hμ_mem : μ ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff] at hν ⊢
    intro hunit_μ
    apply hν
    have hc_ne : ν * (r : ℂ) ≠ 0 := mul_ne_zero hν_ne hr_ne
    have hrA : (r : ℝ) • A = (r : ℂ) • A := by
      ext i j
      simp [Complex.real_smul]
    have h1 : (ν * (r : ℂ)) * μ = ν - 1 := by
      dsimp [μ]
      calc (ν * (r : ℂ)) * ((1 - ν⁻¹) / (r : ℂ))
          = ν * ((r : ℂ) * ((1 - ν⁻¹) / (r : ℂ))) := by ring
        _ = ν * (1 - ν⁻¹) := by rw [mul_div_cancel₀ _ hr_ne]
        _ = ν - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hν_ne]
    have hid : (1 - r • A) * (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) ν - (1 - r • A)⁻¹) =
        (ν * (r : ℂ)) • (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) μ - A) := by
      rw [Matrix.mul_sub, hBinv, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Matrix.mul_smul, Matrix.mul_one, hrA]
      simp only [smul_sub, sub_smul, one_smul, smul_smul, h1]
      module
    exact isUnit_of_mul_eq_smul hu hc_ne hid hunit_μ
  have hμ_eq : 1 - (r : ℂ) * μ = ν⁻¹ := by
    dsimp [μ]
    rw [mul_div_cancel₀ _ hr_ne]
    ring
  refine ⟨μ, hμ_mem, (inv_eq_iff_eq_inv.mpr hμ_eq).symm, ?_⟩
  have hμ_re : μ.re < 0 := hA μ hμ_mem
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith

/-- Unconditional asymptotic stability of Backward Euler for multi-dimensional Hurwitz linear
systems $\mathbf{h}' = \mathbf{A}\mathbf{h}$: for any $s > 0$ and $\mathbf{A} \in
\mathbb{C}^{d \times d}$ with $\sigma(\mathbf{A}) \subseteq \mathbb{C}^-$, $\mathbf{I} -
s\mathbf{A}$ is invertible and $(\mathbf{I} - s\mathbf{A})^{-k} \to \mathbf{0}$ as
$k \to \infty$. -/
theorem linearOde_backwardEuler_tendsto_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    {s : ℝ} (hs : 0 < s) (hA : ∀ lam ∈ spectrum ℂ A, lam.re < 0) :
    IsUnit (1 - s • A) ∧
      Filter.Tendsto (fun k : ℕ ↦ ((1 - s • A)⁻¹) ^ k) Filter.atTop (𝓝 0) := by
  have hu : IsUnit (1 - s • A) := isUnit_one_sub_complex_smul A hs hA
  refine ⟨hu, tendsto_pow_zero_of_spectrum_norm_lt_one ((1 - s • A)⁻¹) fun ν hν ↦ ?_⟩
  obtain ⟨μ, _, rfl, hre⟩ := mem_spectrum_inv_one_sub_smul A hs hA hu hν
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ (lt_of_lt_of_le hre (Complex.re_le_norm _))

/-- Unconditional asymptotic stability of Crank–Nicolson for multi-dimensional Hurwitz linear
systems $\mathbf{h}' = \mathbf{A}\mathbf{h}$: for any $s > 0$ and $\mathbf{A} \in
\mathbb{C}^{d \times d}$ with $\sigma(\mathbf{A}) \subseteq \mathbb{C}^-$, $\mathbf{I} -
\frac{s}{2}\mathbf{A}$ is invertible and $\bigl((\mathbf{I} - \frac{s}{2}\mathbf{A})^{-1}
(\mathbf{I} + \frac{s}{2}\mathbf{A})\bigr)^k \to \mathbf{0}$ as $k \to \infty$. -/
theorem linearOde_crankNicolson_tendsto_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    {s : ℝ} (hs : 0 < s) (hA : ∀ lam ∈ spectrum ℂ A, lam.re < 0) :
    IsUnit (1 - (s / 2) • A) ∧
      Filter.Tendsto (fun k : ℕ ↦ ((1 - (s / 2) • A)⁻¹ * (1 + (s / 2) • A)) ^ k)
        Filter.atTop (𝓝 0) := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hu : IsUnit (1 - (s / 2) • A) := isUnit_one_sub_complex_smul A hs2 hA
  refine ⟨hu, tendsto_pow_zero_of_spectrum_norm_lt_one
    ((1 - (s / 2) • A)⁻¹ * (1 + (s / 2) • A)) fun ν hν ↦ ?_⟩
  have hBinv : (1 - (s / 2) • A) * (1 - (s / 2) • A)⁻¹ = 1 := by
    rw [← hu.unit_spec, ← Matrix.coe_units_inv]
    exact hu.unit.mul_inv
  have hsA : (s / 2 : ℝ) • A = ((s / 2 : ℝ) : ℂ) • A := by
    ext i j
    simp [Complex.real_smul]
  have hν_ne_neg1 : ν + 1 ≠ 0 := by
    intro h0
    have h0' : ν = -1 := eq_neg_of_add_eq_zero_left h0
    rw [spectrum.mem_iff] at hν
    apply hν
    have hprod : (1 - (s / 2) • A) * (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) ν -
        (1 - (s / 2) • A)⁻¹ * (1 + (s / 2) • A)) =
        (-2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hBinv, Matrix.one_mul,
        Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, h0', hsA]
      module
    exact isUnit_of_mul_eq_smul hu (by norm_num) hprod isUnit_one
  have hs2_ne : ((s / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs2.ne'
  have hc_ne : (ν + 1) * ((s / 2 : ℝ) : ℂ) ≠ 0 := mul_ne_zero hν_ne_neg1 hs2_ne
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, (ν + 1) * (((s / 2 : ℝ) : ℂ) * μ) = ν - 1 :=
    ⟨(ν - 1) / ((ν + 1) * ((s / 2 : ℝ) : ℂ)), by
      rw [← mul_assoc, mul_div_cancel₀ _ hc_ne]⟩
  have hμ_mem : μ ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff] at hν ⊢
    intro hunit_μ
    apply hν
    have h1 : ((ν + 1) * ((s / 2 : ℝ) : ℂ)) * μ = ν - 1 := by
      linear_combination hμ
    have hprod : (1 - (s / 2) • A) * (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) ν -
        (1 - (s / 2) • A)⁻¹ * (1 + (s / 2) • A)) =
        ((ν + 1) * ((s / 2 : ℝ) : ℂ)) •
          (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) μ - A) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hBinv, Matrix.one_mul,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Matrix.mul_smul, Matrix.mul_one, hsA]
      simp only [smul_sub, sub_smul, one_smul, smul_smul, h1]
      module
    exact isUnit_of_mul_eq_smul hu hc_ne hprod hunit_μ
  have hden_ne : 1 - ((s / 2 : ℝ) : ℂ) * μ ≠ 0 := by
    have hμ_re : μ.re < 0 := hA μ hμ_mem
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
    nlinarith
  have hν_eq : ν = (1 + ((s : ℂ) * μ) / 2) / (1 - ((s : ℂ) * μ) / 2) := by
    have hdiv2 : ((s : ℂ) * μ) / 2 = ((s / 2 : ℝ) : ℂ) * μ := by
      push_cast
      ring
    rw [hdiv2]
    apply eq_div_of_mul_eq hden_ne
    linear_combination -hμ
  have hz_re : ((s : ℂ) * μ).re < 0 := by
    have hμ_re : μ.re < 0 := hA μ hμ_mem
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg hs hμ_re
  have hcn := (mem_stabilityDomainCN_iff.mp (isAStableDomain_stabilityDomainCN hz_re)).2
  rwa [hν_eq]

private lemma map_ofReal_matrix_mul {d : ℕ} (B C : Matrix (Fin d) (Fin d) ℝ) :
    B.map Complex.ofReal * C.map Complex.ofReal = (B * C).map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_matrix_pow {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    (B.map Complex.ofReal) ^ k = (B ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, ih, map_ofReal_matrix_mul, pow_succ]

private lemma map_ofReal_matrix_inv {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hu : IsUnit B) :
    (B.map Complex.ofReal)⁻¹ = (B⁻¹).map Complex.ofReal := by
  have hmul : (B⁻¹).map Complex.ofReal * (B.map Complex.ofReal) = 1 := by
    have hB : B⁻¹ * B = 1 := by
      rw [← hu.unit_spec, ← Matrix.coe_units_inv]
      exact hu.unit.inv_mul
    rw [map_ofReal_matrix_mul, hB]
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  exact Matrix.inv_eq_left_inv hmul

/-- Real-matrix specialization of `linearOde_backwardEuler_tendsto_zero` for real Hurwitz systems
$\mathbf{h}' = \mathbf{A}\mathbf{h}$ ($\mathbf{A} \in \mathbb{R}^{d \times d}$). -/
theorem linearOde_backwardEuler_tendsto_zero_real {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {s : ℝ} (hs : 0 < s) (hA : ∀ lam ∈ spectrum ℂ (A.map Complex.ofReal), lam.re < 0) :
    IsUnit (1 - s • A) ∧
      Filter.Tendsto (fun k : ℕ ↦ ((1 - s • A)⁻¹) ^ k) Filter.atTop (𝓝 0) := by
  have hu : IsUnit (1 - s • A) := isUnit_one_sub_real_smul A hs hA
  refine ⟨hu, ?_⟩
  have htC := (linearOde_backwardEuler_tendsto_zero (A.map Complex.ofReal) hs hA).2
  have hmap_eq : ∀ k : ℕ, ((1 - s • (A.map Complex.ofReal))⁻¹) ^ k =
      (((1 - s • A)⁻¹) ^ k).map Complex.ofReal := by
    intro k
    have hmap1 : 1 - s • (A.map Complex.ofReal) = (1 - s • A).map Complex.ofReal := by
      ext i j
      simp [Matrix.one_apply]
      split_ifs <;> simp
    rw [hmap1, map_ofReal_matrix_inv hu, map_ofReal_matrix_pow]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hij : Filter.Tendsto (fun k : ℕ ↦ Complex.ofReal ((((1 - s • A)⁻¹) ^ k) i j))
      Filter.atTop (𝓝 0) := by
    have hcomp := (continuous_matrix_entry i j).tendsto 0 |>.comp htC
    change Filter.Tendsto (fun k : ℕ ↦ (((1 - s • (A.map Complex.ofReal))⁻¹) ^ k) i j)
      Filter.atTop (𝓝 0) at hcomp
    simpa [hmap_eq] using hcomp
  exact (Complex.continuous_re.tendsto 0).comp hij

/-- Real-matrix specialization of `linearOde_crankNicolson_tendsto_zero` for real Hurwitz
systems $\mathbf{h}' = \mathbf{A}\mathbf{h}$ ($\mathbf{A} \in \mathbb{R}^{d \times d}$). -/
theorem linearOde_crankNicolson_tendsto_zero_real {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {s : ℝ} (hs : 0 < s) (hA : ∀ lam ∈ spectrum ℂ (A.map Complex.ofReal), lam.re < 0) :
    IsUnit (1 - (s / 2) • A) ∧
      Filter.Tendsto (fun k : ℕ ↦ ((1 - (s / 2) • A)⁻¹ * (1 + (s / 2) • A)) ^ k)
        Filter.atTop (𝓝 0) := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hu : IsUnit (1 - (s / 2) • A) := isUnit_one_sub_real_smul A hs2 hA
  refine ⟨hu, ?_⟩
  have htC := (linearOde_crankNicolson_tendsto_zero (A.map Complex.ofReal) hs hA).2
  have hmap_eq : ∀ k : ℕ,
      ((1 - (s / 2) • (A.map Complex.ofReal))⁻¹ * (1 + (s / 2) • (A.map Complex.ofReal))) ^ k =
        (((1 - (s / 2) • A)⁻¹ * (1 + (s / 2) • A)) ^ k).map Complex.ofReal := by
    intro k
    have h1 : 1 - (s / 2) • (A.map Complex.ofReal) = (1 - (s / 2) • A).map Complex.ofReal := by
      ext i j
      simp [Matrix.one_apply]
      split_ifs <;> simp
    have h2 : 1 + (s / 2) • (A.map Complex.ofReal) = (1 + (s / 2) • A).map Complex.ofReal := by
      ext i j
      simp [Matrix.one_apply]
      split_ifs <;> simp
    rw [h1, h2, map_ofReal_matrix_inv hu, map_ofReal_matrix_mul, map_ofReal_matrix_pow]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hij : Filter.Tendsto
      (fun k : ℕ ↦ Complex.ofReal ((((1 - (s / 2) • A)⁻¹ * (1 + (s / 2) • A)) ^ k) i j))
      Filter.atTop (𝓝 0) := by
    have hcomp := (continuous_matrix_entry i j).tendsto 0 |>.comp htC
    change Filter.Tendsto
      (fun k : ℕ ↦
        (((1 - (s / 2) • (A.map Complex.ofReal))⁻¹ *
          (1 + (s / 2) • (A.map Complex.ofReal))) ^ k) i j)
      Filter.atTop (𝓝 0) at hcomp
    simpa [hmap_eq] using hcomp
  exact (Complex.continuous_re.tendsto 0).comp hij

private lemma tendsto_mulVec_zero {d : ℕ} {M : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hM : Filter.Tendsto M Filter.atTop (𝓝 0)) (v₀ : Fin d → ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ M k *ᵥ v₀) Filter.atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hsum : ∀ s : Finset (Fin d),
      Filter.Tendsto (fun k : ℕ ↦ ∑ j ∈ s, M k i j * v₀ j) Filter.atTop (𝓝 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_t : Filter.Tendsto (fun k : ℕ ↦ M k i a * v₀ a) Filter.atTop (𝓝 0) := by
        simpa using ((continuous_matrix_entry i a).tendsto 0 |>.comp hM).mul_const (v₀ a)
      simpa using ha_t.add ih
  simpa [Matrix.mulVec, dotProduct] using hsum Finset.univ

/-- Vector-state asymptotic decay for Backward Euler on real Hurwitz linear systems
$\mathbf{h}' = \mathbf{A}\mathbf{h}$: if $(\mathbf{I} - s\mathbf{A})\mathbf{h}_{k+1} =
\mathbf{h}_k$ for all $k$ with $s > 0$ and $\sigma(\mathbf{A}) \subseteq \mathbb{C}^-$, then
$\lim_{k \to \infty} \mathbf{h}_k = \mathbf{0}$. -/
theorem linearOde_backwardEuler_vec_tendsto_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {s : ℝ} (hs : 0 < s) (hA : ∀ lam ∈ spectrum ℂ (A.map Complex.ofReal), lam.re < 0)
    (h : ℕ → Fin d → ℝ) (hstep : ∀ k : ℕ, (1 - s • A) *ᵥ h (k + 1) = h k) :
    Filter.Tendsto h Filter.atTop (𝓝 0) := by
  obtain ⟨hu, hpow⟩ := linearOde_backwardEuler_tendsto_zero_real A hs hA
  let B : Matrix (Fin d) (Fin d) ℝ := 1 - s • A
  have hBinv : B⁻¹ * B = 1 := by
    dsimp [B]
    rw [← hu.unit_spec, ← Matrix.coe_units_inv]
    exact hu.unit.inv_mul
  have hh_eq : ∀ k : ℕ, h k = ((B⁻¹) ^ k) *ᵥ h 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc h (k + 1)
          = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ h (k + 1) := (Matrix.one_mulVec _).symm
        _ = (B⁻¹ * B) *ᵥ h (k + 1) := by rw [hBinv]
        _ = B⁻¹ *ᵥ (B *ᵥ h (k + 1)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = B⁻¹ *ᵥ h k := by rw [hstep k]
        _ = B⁻¹ *ᵥ (((B⁻¹) ^ k) *ᵥ h 0) := by rw [ih]
        _ = (B⁻¹ * (B⁻¹) ^ k) *ᵥ h 0 := Matrix.mulVec_mulVec _ _ _
        _ = ((B⁻¹) ^ (k + 1)) *ᵥ h 0 := by rw [← pow_succ']
  rw [show h = fun k : ℕ ↦ ((B⁻¹) ^ k) *ᵥ h 0 from funext hh_eq]
  exact tendsto_mulVec_zero hpow (h 0)

/-- Vector-state asymptotic decay for Crank–Nicolson on real Hurwitz linear systems
$\mathbf{h}' = \mathbf{A}\mathbf{h}$: if $(\mathbf{I} - \frac{s}{2}\mathbf{A})\mathbf{h}_{k+1} =
(\mathbf{I} + \frac{s}{2}\mathbf{A})\mathbf{h}_k$ for all $k$ with $s > 0$ and
$\sigma(\mathbf{A}) \subseteq \mathbb{C}^-$, then $\lim_{k \to \infty} \mathbf{h}_k =
\mathbf{0}$. -/
theorem linearOde_crankNicolson_vec_tendsto_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {s : ℝ} (hs : 0 < s) (hA : ∀ lam ∈ spectrum ℂ (A.map Complex.ofReal), lam.re < 0)
    (h : ℕ → Fin d → ℝ)
    (hstep : ∀ k : ℕ, (1 - (s / 2) • A) *ᵥ h (k + 1) = (1 + (s / 2) • A) *ᵥ h k) :
    Filter.Tendsto h Filter.atTop (𝓝 0) := by
  obtain ⟨hu, hpow⟩ := linearOde_crankNicolson_tendsto_zero_real A hs hA
  let B : Matrix (Fin d) (Fin d) ℝ := 1 - (s / 2) • A
  let C : Matrix (Fin d) (Fin d) ℝ := 1 + (s / 2) • A
  have hBinv : B⁻¹ * B = 1 := by
    dsimp [B]
    rw [← hu.unit_spec, ← Matrix.coe_units_inv]
    exact hu.unit.inv_mul
  have hh_eq : ∀ k : ℕ, h k = ((B⁻¹ * C) ^ k) *ᵥ h 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc h (k + 1)
          = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ h (k + 1) := (Matrix.one_mulVec _).symm
        _ = (B⁻¹ * B) *ᵥ h (k + 1) := by rw [hBinv]
        _ = B⁻¹ *ᵥ (B *ᵥ h (k + 1)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = B⁻¹ *ᵥ (C *ᵥ h k) := by rw [hstep k]
        _ = (B⁻¹ * C) *ᵥ h k := Matrix.mulVec_mulVec _ _ _
        _ = (B⁻¹ * C) *ᵥ (((B⁻¹ * C) ^ k) *ᵥ h 0) := by rw [ih]
        _ = ((B⁻¹ * C) * (B⁻¹ * C) ^ k) *ᵥ h 0 := Matrix.mulVec_mulVec _ _ _
        _ = ((B⁻¹ * C) ^ (k + 1)) *ᵥ h 0 := by rw [← pow_succ']
  rw [show h = fun k : ℕ ↦ ((B⁻¹ * C) ^ k) *ᵥ h 0 from funext hh_eq]
  exact tendsto_mulVec_zero hpow (h 0)

end LinearOdeStability

end Papers.arxiv_2204_08621
