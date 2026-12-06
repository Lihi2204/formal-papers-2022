module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Doicu, Lei Zhao, Adrian Doicu, "A
   numerical analysis of planar central and balanced configurations in the (n+1)-body problem
   with a small mass", arXiv:2207.04413 (v1), https://arxiv.org/abs/2207.04413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.Balanced
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2207_04413.Calculus

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Planar Central and Balanced Configurations, Symmetries, and Minfinder Formulation

Formalization of planar $n$-body central and balanced configurations, $\mathrm{O}(2)$ equivariance
and diagonal reduction, normalized relative equilibrium equations, discrete and continuous
symmetries, coordinate box bounds, and the stochastic Minfinder algorithm for `arXiv:2207.04413v1`.

## Main declarations

- **Carriers and bridges**: `collisionSet`, `collisionFreeSet`, `isOpen_collisionFreeSet`,
  `isClosed_collisionSet`, `matInertiaOrigin_eq_dynamics`, `diagMat2_posDef_iff`,
  `newtonianPartialGrad`, `newtonianPartialGrad_eq_sum`.
- **Balanced and central configurations**: `IsBalancedConfig`, `isBalancedConfig_iff_dynamics`,
  `IsBalancedConfig.lam_eq_div_matInertia`, `IsBalancedConfig.lam_pos`, `IsCentralConfig`,
  `isCentralConfig_iff_isBalancedConfig_one`, `isCentralConfig_iff_dynamics`,
  `IsNormalizedBalancedConfig`, `isNormalizedBalancedConfig_iff_dynamics`.
- **$\mathrm{O}(2)$ equivariance**: `orthoConfig`, `isCollisionFree_orthoConfig_iff`,
  `isBalancedConfig_orthoConfig_iff`, `IsBalancedConfig.orthoConfig`,
  `isCentralConfig_orthoConfig_iff`, `IsCentralConfig.orthoConfig`,
  `isCentralConfig_eq_orthoConfig_iff`, `exists_ortho_diagMat2_isBalancedConfig`.
- **Normalized space and relative equilibrium equations**: `normalizedConfigSet`,
  `normalizeConfig`, `isNormalizedBalancedConfig_normalizeConfig_iff`, `relEqVec`, `relEqMap`,
  `relEqVec_eq_newtonianGrad_add`, `isNormalizedBalancedConfig_iff_relEqVec`, `relEqX`, `relEqY`,
  `relEqVec_diagMat2_zero`, `relEqVec_diagMat2_one`, `coordBoundX`, `coordBoundY`,
  `abs_coord_le_coordBound_of_matInertiaOrigin_le_one`.
- **Symmetries & Minfinder**: `permuteConfig`, `rotAngleIso`, `rotAngleConfig`, `rotPiConfig`,
  `reflectXVec`, `reflectYVec`, `reflectXConfig`, `reflectYConfig`, `boxRegion`,
  `leastSquaresObj`, `planarConfigFlatEquiv`, `bcLeastSquaresObj`,
  `isNormalizedBalancedConfig_diagMat2_iff_bcLeastSquaresObj`, `unorderedDistances`,
  `sortedDistances`, `distinctByDistances`, `AlgMinFinderState`, `algMinFinderStep`,
  `algMinFinderRun`, `algMinFinderRun_kStar_termination`,
  `algMinFinderRun_normalizedBalanced_sound`.

## Source correspondence

From `AlgorithmNmasZeroFinal.tex` (Section 2):
- Eqs. (2.1)–(2.3): `collisionSet`, `collisionFreeSet`,
  `newtonianPartialGrad`, `newtonianPartialGrad_eq_sum`.
- Definition 1, Eq. (2.4), Lemma 2, Eqs. (2.5)–(2.6):
  `IsBalancedConfig`, `IsCentralConfig`, `isCentralConfig_iff_isBalancedConfig_one`,
  `orthoConfig`, `isBalancedConfig_orthoConfig_iff`, `isCentralConfig_orthoConfig_iff`,
  `exists_ortho_diagMat2_isBalancedConfig`.
- Eqs. (2.7)–(2.11), `\mathcal{N}(\mathbf{m}, S)`, Eqs. (2.14)–(2.18):
  `IsBalancedConfig.lam_eq_div_matInertia`, `normalizedConfigSet`, `normalizeConfig`, `relEqVec`,
  `isNormalizedBalancedConfig_iff_relEqVec`, `relEqX`, `relEqY`, `coordBoundX`, `coordBoundY`.
- Symmetries, Eq. (2.12), and `Algorithm 1`: `permuteConfig`,
  `rotAngleConfig`, `rotPiConfig`, `reflectXConfig`, `reflectYConfig`, `boxRegion`,
  `leastSquaresObj`, `bcLeastSquaresObj`, `unorderedDistances`, `distinctByDistances`,
  `AlgMinFinderState`, `algMinFinderStep`, `algMinFinderRun`.

## Formalization Notes

Section 2 multiplier/normalization theorems make explicit the implicit `2 ≤ n` guard needed
for $U_n, I_S > 0$ (see `ErrataCounterexamples.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2207_04413

open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### Carriers, collision locus, and bridges -/

section CarriersAndBridges

/-- Collision locus $\Delta \subset (\mathbb{R}^2)^n$ where at least two bodies coincide. -/
def collisionSet (n : ℕ) : Set (PlanarConfig n) := {q | ¬ Dynamics.IsCollisionFree q}
lemma collisionSet_def (n : ℕ) : collisionSet n = {q | ¬ Dynamics.IsCollisionFree q} := by rfl
lemma mem_collisionSet_iff {n : ℕ} {q : PlanarConfig n} :
    q ∈ collisionSet n ↔ ¬ Dynamics.IsCollisionFree q := Iff.rfl
lemma mem_collisionSet_iff_exists {n : ℕ} {q : PlanarConfig n} :
    q ∈ collisionSet n ↔ ∃ i j : Fin n, i ≠ j ∧ q i = q j := by
  simp only [mem_collisionSet_iff, Dynamics.isCollisionFree_iff]; push Not; rfl

/-- Collision-free configuration space $(\mathbb{R}^2)^n \setminus \Delta$. -/
def collisionFreeSet (n : ℕ) : Set (PlanarConfig n) := {q | Dynamics.IsCollisionFree q}
lemma collisionFreeSet_def (n : ℕ) : collisionFreeSet n = {q | Dynamics.IsCollisionFree q} := by rfl
lemma mem_collisionFreeSet_iff {n : ℕ} {q : PlanarConfig n} :
    q ∈ collisionFreeSet n ↔ Dynamics.IsCollisionFree q := Iff.rfl
theorem isOpen_collisionFreeSet (n : ℕ) : IsOpen (collisionFreeSet n) := isOpen_isCollisionFree
theorem isClosed_collisionSet (n : ℕ) : IsClosed (collisionSet n) :=
  (isOpen_collisionFreeSet n).isClosed_compl

/-- Bridge identifying local `matInertiaOrigin` with `Dynamics.matInertiaOrigin`. -/
lemma matInertiaOrigin_eq_dynamics {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : matInertiaOrigin S m q = Dynamics.matInertiaOrigin S m q := by
  rw [matInertiaOrigin_def, Dynamics.matInertiaOrigin_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Dynamics.matNormSq_def, Dynamics.matInner_def]

lemma matInertiaOrigin_diagMat2 {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    matInertiaOrigin (diagMat2 σx σy) m q = ∑ i, m i * (σx * q i 0 ^ 2 + σy * q i 1 ^ 2) := by
  rw [matInertiaOrigin_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_diagMat2_toEuclideanLin]; ring

/-- `diagMat2 σx σy` is positive definite if and only if `0 < σx ∧ 0 < σy`. -/
theorem diagMat2_posDef_iff (σx σy : ℝ) : (diagMat2 σx σy).PosDef ↔ 0 < σx ∧ 0 < σy := by
  constructor
  · intro hS
    have h0 := hS.dotProduct_mulVec_pos (x := ![1, 0]) (fun h ↦ by simpa using congr_fun h 0)
    have h1 := hS.dotProduct_mulVec_pos (x := ![0, 1]) (fun h ↦ by simpa using congr_fun h 1)
    simp only [diagMat2_def, star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨hσx, hσy⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by simp [Matrix.isHermitian_iff_isSymm])
      fun x hx ↦ ?_
    simp only [diagMat2_def, star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hx0 : 0 ≤ x 0 * (σx * x 0) := mul_left_comm (x 0) σx (x 0) ▸
      mul_nonneg hσx.le (mul_self_nonneg (x 0))
    have hx1 : 0 ≤ x 1 * (σy * x 1) := mul_left_comm (x 1) σy (x 1) ▸
      mul_nonneg hσy.le (mul_self_nonneg (x 1))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx; fin_cases i <;> dsimp only at hi
    · linarith [mul_left_comm (x 0) σx (x 0) ▸ mul_pos hσx (mul_self_pos.mpr hi)]
    · linarith [mul_left_comm (x 1) σy (x 1) ▸ mul_pos hσy (mul_self_pos.mpr hi)]

lemma diagMat2_eq_matrix_diagonal (σ : Fin 2 → ℝ) :
    diagMat2 (σ 0) (σ 1) = Matrix.diagonal σ := by
  rw [diagMat2_def]; congr 1; ext i; fin_cases i <;> rfl

/-- Partial gradient $\nabla_i U_n(m, q) = m_i (\nabla_M U_n(m, q))_i$ with respect to body $i$. -/
noncomputable def newtonianPartialGrad {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n)
    (i : Fin n) : PlanarVec := m i • Dynamics.newtonianGrad m q i
lemma newtonianPartialGrad_def {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n) (i : Fin n) :
    newtonianPartialGrad m q i = m i • Dynamics.newtonianGrad m q i := by rfl
lemma newtonianPartialGrad_apply {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n) (i : Fin n)
    (k : Fin 2) : newtonianPartialGrad m q i k = m i * Dynamics.newtonianGrad m q i k := by rfl
theorem newtonianPartialGrad_eq_sum {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n) (i : Fin n) :
    newtonianPartialGrad m q i =
      ∑ j ∈ Finset.univ.erase i, (m i * m j / ‖q j - q i‖ ^ 3) • (q j - q i) := by
  rw [newtonianPartialGrad_def, Dynamics.newtonianGrad_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, norm_sub_rev (q i) (q j), mul_div_assoc]
theorem sum_newtonianPartialGrad {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n) :
    ∑ i, newtonianPartialGrad m q i = 0 := Dynamics.sum_smul_newtonianGrad m q

end CarriersAndBridges

/-! ### Balanced and central configurations -/

section BalancedAndCentral

/-- A planar configuration `q` is $S$-balanced ($\mathrm{BC}(S)$) for masses `m` if it is
collision-free and there exists $\lambda \ne 0$ with
$\nabla_i U_n(m, q) + m_i \lambda S (q_i - c(m, q)) = 0$ for all $i$. -/
def IsBalancedConfig {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : Prop :=
  Dynamics.IsCollisionFree q ∧ ∃ lam ≠ 0, ∀ i,
    newtonianPartialGrad m q i +
      (m i * lam) • S.toEuclideanLin (q i - Dynamics.barycenter m q) = 0
lemma isBalancedConfig_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : IsBalancedConfig S m q = (Dynamics.IsCollisionFree q ∧ ∃ lam ≠ 0, ∀ i,
      newtonianPartialGrad m q i +
        (m i * lam) • S.toEuclideanLin (q i - Dynamics.barycenter m q) = 0) := by rfl
lemma isBalancedConfig_iff {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    {q : PlanarConfig n} : IsBalancedConfig S m q ↔ Dynamics.IsCollisionFree q ∧ ∃ lam ≠ 0, ∀ i,
      newtonianPartialGrad m q i +
        (m i * lam) • S.toEuclideanLin (q i - Dynamics.barycenter m q) = 0 := Iff.rfl
lemma IsBalancedConfig.isCollisionFree {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    {q : PlanarConfig n} (hq : IsBalancedConfig S m q) : Dynamics.IsCollisionFree q := hq.1

private lemma force_eq_zero_iff_grad_eq_zero {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {m : Fin n → ℝ} (hm : ∀ i, m i ≠ 0) {q : PlanarConfig n} {lam : ℝ} :
    (∀ i, newtonianPartialGrad m q i +
        (m i * lam) • S.toEuclideanLin (q i - Dynamics.barycenter m q) = 0) ↔
      (∀ i, Dynamics.newtonianGrad m q i +
        lam • S.toEuclideanLin (q i - Dynamics.barycenter m q) = 0) := by
  refine forall_congr' fun i ↦ ?_
  rw [show newtonianPartialGrad m q i + (m i * lam) • S.toEuclideanLin
      (q i - Dynamics.barycenter m q) = m i • (Dynamics.newtonianGrad m q i +
      lam • S.toEuclideanLin (q i - Dynamics.barycenter m q)) by
    rw [newtonianPartialGrad_def, smul_add, smul_smul], smul_eq_zero]
  exact or_iff_right (hm i)

theorem isBalancedConfig_iff_dynamics {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    (hm : ∀ i, m i ≠ 0) (q : PlanarConfig n) :
    IsBalancedConfig S m q ↔ Dynamics.IsBalancedConfig S m q := by
  rw [isBalancedConfig_iff, Dynamics.isBalancedConfig_iff]
  exact ⟨fun ⟨hcf, l, hl, h⟩ ↦ ⟨l, hl, Dynamics.isBalancedConfigWith_iff.mpr
      ⟨hcf, (force_eq_zero_iff_grad_eq_zero hm).mp h⟩⟩,
    fun ⟨l, hl, hw⟩ ↦ let ⟨hcf, h⟩ := Dynamics.isBalancedConfigWith_iff.mp hw
      ⟨hcf, l, hl, (force_eq_zero_iff_grad_eq_zero hm).mpr h⟩⟩

/-- Explicit multiplier formula $\lambda = U_n(m, q) / I_S(m, q)$. -/
theorem IsBalancedConfig.lam_eq_div_matInertia {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 2 ≤ n) {q : PlanarConfig n}
    (hq : IsBalancedConfig S m q) {lam : ℝ}
    (hlam : ∀ i, newtonianPartialGrad m q i +
      (m i * lam) • S.toEuclideanLin (q i - Dynamics.barycenter m q) = 0) :
    lam = Dynamics.newtonianPotential m q / Dynamics.matInertia S m q :=
  Dynamics.IsBalancedConfigWith.lam_eq_div_matInertia hS hm hn
    (Dynamics.isBalancedConfigWith_iff.mpr
      ⟨hq.isCollisionFree, (force_eq_zero_iff_grad_eq_zero (fun i ↦ (hm i).ne')).mp hlam⟩)

/-- Strict positivity $\lambda > 0$ of the balanced-configuration multiplier. -/
theorem IsBalancedConfig.lam_pos {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 2 ≤ n) {q : PlanarConfig n}
    (hq : IsBalancedConfig S m q) {lam : ℝ}
    (hlam : ∀ i, newtonianPartialGrad m q i +
      (m i * lam) • S.toEuclideanLin (q i - Dynamics.barycenter m q) = 0) : 0 < lam :=
  Dynamics.IsBalancedConfigWith.lam_pos hS hm hn (Dynamics.isBalancedConfigWith_iff.mpr
    ⟨hq.isCollisionFree, (force_eq_zero_iff_grad_eq_zero (fun i ↦ (hm i).ne')).mp hlam⟩)

theorem IsBalancedConfig.exists_pos_lam {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 2 ≤ n) {q : PlanarConfig n}
    (hq : IsBalancedConfig S m q) : ∃ lam > 0, ∀ i, newtonianPartialGrad m q i +
      (m i * lam) • S.toEuclideanLin (q i - Dynamics.barycenter m q) = 0 := by
  obtain ⟨hcf, lam, hne, hlam⟩ := hq
  exact ⟨lam, IsBalancedConfig.lam_pos hS hm hn ⟨hcf, lam, hne, hlam⟩ hlam, hlam⟩

/-- A planar configuration `q` is a central configuration ($\mathrm{CC}$) if it is
$(\sigma I_2)$-balanced for some real $\sigma > 0$. -/
def IsCentralConfig {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n) : Prop :=
  ∃ (σ : ℝ), 0 < σ ∧ IsBalancedConfig (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) m q
lemma isCentralConfig_def {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsCentralConfig m q =
      ∃ (σ : ℝ), 0 < σ ∧ IsBalancedConfig (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) m q := by rfl
lemma isCentralConfig_iff {n : ℕ} {m : Fin n → ℝ} {q : PlanarConfig n} :
    IsCentralConfig m q ↔
      ∃ (σ : ℝ), 0 < σ ∧ IsBalancedConfig (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) m q := Iff.rfl
lemma IsCentralConfig.isCollisionFree {n : ℕ} {m : Fin n → ℝ} {q : PlanarConfig n}
    (hq : IsCentralConfig m q) : Dynamics.IsCollisionFree q := hq.choose_spec.2.isCollisionFree

private lemma smul_one_toEuclideanLin (σ : ℝ) (v : PlanarVec) :
    (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v = σ • v := by simp

lemma isBalancedConfig_smul_one_iff {n : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (m : Fin n → ℝ)
    (q : PlanarConfig n) :
    IsBalancedConfig (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) m q ↔
      IsBalancedConfig (1 : Matrix (Fin 2) (Fin 2) ℝ) m q := by
  rw [isBalancedConfig_iff, isBalancedConfig_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨lam, hlam, h⟩ ↦ ⟨σ * lam, mul_ne_zero hσ hlam, fun i ↦ ?_⟩,
      fun ⟨mu, hmu, h⟩ ↦ ⟨σ⁻¹ * mu, mul_ne_zero (inv_ne_zero hσ) hmu, fun i ↦ ?_⟩⟩
  · have hi := h i; rw [smul_one_toEuclideanLin, smul_smul] at hi
    rw [Matrix.toLpLin_one, LinearMap.id_apply]; rwa [show m i * (σ * lam) = m i * lam * σ by ring]
  · have hi := h i; rw [Matrix.toLpLin_one, LinearMap.id_apply] at hi
    rw [smul_one_toEuclideanLin, smul_smul, show m i * (σ⁻¹ * mu) * σ = m i * mu by
      field_simp [hσ]]
    exact hi

/-- Central configurations coincide with $I_2$-balanced configurations. -/
theorem isCentralConfig_iff_isBalancedConfig_one {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsCentralConfig m q ↔ IsBalancedConfig (1 : Matrix (Fin 2) (Fin 2) ℝ) m q := by
  constructor
  · rintro ⟨σ, hσ, hq⟩; exact (isBalancedConfig_smul_one_iff hσ.ne' m q).mp hq
  · intro hq; refine ⟨1, zero_lt_one, ?_⟩
    exact (isBalancedConfig_smul_one_iff (one_ne_zero : (1 : ℝ) ≠ 0) m q).mpr hq

theorem isCentralConfig_iff_dynamics {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 2 ≤ n)
    (q : PlanarConfig n) : IsCentralConfig m q ↔ Dynamics.IsCentralConfig m q := by
  rw [isCentralConfig_iff_isBalancedConfig_one,
    isBalancedConfig_iff_dynamics (fun i ↦ (hm i).ne'), Dynamics.isBalancedConfig_one_iff hm hn q]

/-- Normalized $S$-balanced configurations: $S$-balanced with $c(m, q) = 0$ and $I_S(m, q) = 1$. -/
def IsNormalizedBalancedConfig {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : Prop :=
  IsBalancedConfig S m q ∧ Dynamics.barycenter m q = 0 ∧ matInertiaOrigin S m q = 1
lemma isNormalizedBalancedConfig_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : IsNormalizedBalancedConfig S m q =
      (IsBalancedConfig S m q ∧ Dynamics.barycenter m q = 0 ∧ matInertiaOrigin S m q = 1) := by rfl
lemma isNormalizedBalancedConfig_iff {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ}
    {q : PlanarConfig n} : IsNormalizedBalancedConfig S m q ↔
      IsBalancedConfig S m q ∧ Dynamics.barycenter m q = 0 ∧ matInertiaOrigin S m q = 1 := Iff.rfl
lemma IsNormalizedBalancedConfig.isBalancedConfig {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {m : Fin n → ℝ} {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig S m q) :
    IsBalancedConfig S m q := hq.1
lemma IsNormalizedBalancedConfig.barycenter_eq_zero {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {m : Fin n → ℝ} {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig S m q) :
    Dynamics.barycenter m q = 0 := hq.2.1
lemma IsNormalizedBalancedConfig.matInertiaOrigin_eq_one {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {m : Fin n → ℝ} {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig S m q) :
    matInertiaOrigin S m q = 1 := hq.2.2
lemma IsNormalizedBalancedConfig.isCollisionFree {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {m : Fin n → ℝ} {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig S m q) :
    Dynamics.IsCollisionFree q := hq.isBalancedConfig.isCollisionFree

theorem isNormalizedBalancedConfig_iff_dynamics {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {m : Fin n → ℝ} (hm : ∀ i, m i ≠ 0) (q : PlanarConfig n) :
    IsNormalizedBalancedConfig S m q ↔ Dynamics.IsNormalizedBalancedConfig S m q := by
  rw [isNormalizedBalancedConfig_iff, Dynamics.isNormalizedBalancedConfig_iff_unfold,
    isBalancedConfig_iff_dynamics hm, matInertiaOrigin_eq_dynamics]

end BalancedAndCentral

/-! ### Orthogonal group action and Consequences 1–2 -/

section OrthogonalEquivariance

private lemma orthogonalGroup_transpose_mul_self (O : Matrix.orthogonalGroup (Fin 2) ℝ) :
    O.1ᵀ * O.1 = 1 := by have h := O.2; rwa [Matrix.mem_orthogonalGroup_iff'] at h
private lemma orthogonalGroup_mul_transpose_self (O : Matrix.orthogonalGroup (Fin 2) ℝ) :
    O.1 * O.1ᵀ = 1 := by have h := O.2; rwa [Matrix.mem_orthogonalGroup_iff] at h

/-- Diagonal action of $\mathrm{O}(2)$ on planar $n$-body configurations. -/
noncomputable def orthoConfig {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (q : PlanarConfig n) : PlanarConfig n := Dynamics.orthogonalLinearIsometryEquiv O ∘ q
lemma orthoConfig_def {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ) (q : PlanarConfig n) :
    orthoConfig O q = Dynamics.orthogonalLinearIsometryEquiv O ∘ q := by rfl
@[simp, grind =] lemma orthoConfig_apply {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (q : PlanarConfig n) (i : Fin n) : orthoConfig O q i = O.1.toEuclideanLin (q i) := by rfl
@[simp, grind =] lemma orthoConfig_one {n : ℕ} (q : PlanarConfig n) :
    orthoConfig (1 : Matrix.orthogonalGroup (Fin 2) ℝ) q = q := by ext i j; simp
@[simp, grind =] lemma orthoConfig_mul {n : ℕ} (O₁ O₂ : Matrix.orthogonalGroup (Fin 2) ℝ)
    (q : PlanarConfig n) : orthoConfig (O₁ * O₂) q = orthoConfig O₁ (orthoConfig O₂ q) := by
  ext i j; simp [Matrix.toLpLin_mul_same]

@[grind =] lemma isCollisionFree_orthoConfig_iff {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    {q : PlanarConfig n} :
    Dynamics.IsCollisionFree (orthoConfig O q) ↔ Dynamics.IsCollisionFree q :=
  Dynamics.isCollisionFree_comp_linearIsometry_iff
    (Dynamics.orthogonalLinearIsometryEquiv O).toLinearIsometry
@[simp, grind =] lemma barycenter_orthoConfig {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) : Dynamics.barycenter m (orthoConfig O q) =
      Dynamics.orthogonalLinearIsometryEquiv O (Dynamics.barycenter m q) :=
  Dynamics.barycenter_comp_linearIsometry
    (Dynamics.orthogonalLinearIsometryEquiv O).toLinearIsometry m q
@[simp, grind =] lemma newtonianPotential_orthoConfig {n : ℕ}
    (O : Matrix.orthogonalGroup (Fin 2) ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    Dynamics.newtonianPotential m (orthoConfig O q) = Dynamics.newtonianPotential m q :=
  Dynamics.newtonianPotential_comp_linearIsometry
    (Dynamics.orthogonalLinearIsometryEquiv O).toLinearIsometry m q
@[simp, grind =] lemma newtonianPartialGrad_orthoConfig {n : ℕ}
    (O : Matrix.orthogonalGroup (Fin 2) ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) (i : Fin n) :
    newtonianPartialGrad m (orthoConfig O q) i =
      Dynamics.orthogonalLinearIsometryEquiv O (newtonianPartialGrad m q i) := by
  let e := (Dynamics.orthogonalLinearIsometryEquiv O).toLinearIsometry
  have hg : Dynamics.newtonianGrad m (e ∘ q) i = e (Dynamics.newtonianGrad m q i) :=
    congr_fun (Dynamics.newtonianGrad_comp_linearIsometry e m q) i
  change m i • Dynamics.newtonianGrad m (e ∘ q) i = e (m i • Dynamics.newtonianGrad m q i)
  rw [hg, map_smul]
lemma matInertiaOrigin_orthoConfig {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    matInertiaOrigin (O.1 * S * O.1ᵀ) m (orthoConfig O q) = matInertiaOrigin S m q := by
  rw [matInertiaOrigin_eq_dynamics, matInertiaOrigin_eq_dynamics, orthoConfig_def,
    Dynamics.matInertiaOrigin_comp_orthogonal]

private lemma orthoConfig_conj_lin (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (v : PlanarVec) :
    (O.1 * S * O.1ᵀ).toEuclideanLin (Dynamics.orthogonalLinearIsometryEquiv O v) =
      Dynamics.orthogonalLinearIsometryEquiv O (S.toEuclideanLin v) := by
  change ((O.1 * S * O.1ᵀ).toEuclideanLin ∘ₗ O.1.toEuclideanLin) v =
    (O.1.toEuclideanLin ∘ₗ S.toEuclideanLin) v
  rw [← Matrix.toLpLin_mul_same, Matrix.mul_assoc, Matrix.mul_assoc,
    orthogonalGroup_transpose_mul_self, Matrix.mul_one, Matrix.toLpLin_mul_same]

/-- Multiplier-preserving $\mathrm{O}(2)$-equivariance of the balanced-configuration system. -/
theorem isBalancedConfig_eq_orthoConfig_iff {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) (lam : ℝ) :
    (Dynamics.IsCollisionFree (orthoConfig O q) ∧
      ∀ i, newtonianPartialGrad m (orthoConfig O q) i +
        (m i * lam) • (O.1 * S * O.1ᵀ).toEuclideanLin
          (orthoConfig O q i - Dynamics.barycenter m (orthoConfig O q)) = 0) ↔
    (Dynamics.IsCollisionFree q ∧
      ∀ i, newtonianPartialGrad m q i +
        (m i * lam) • S.toEuclideanLin (q i - Dynamics.barycenter m q) = 0) := by
  let e := Dynamics.orthogonalLinearIsometryEquiv O
  rw [isCollisionFree_orthoConfig_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hlin : (O.1 * S * O.1ᵀ).toEuclideanLin
        (orthoConfig O q i - Dynamics.barycenter m (orthoConfig O q)) =
      e (S.toEuclideanLin (q i - Dynamics.barycenter m q)) := by
    rw [barycenter_orthoConfig, show orthoConfig O q i = e (q i) from rfl, ← map_sub]
    exact orthoConfig_conj_lin O S (q i - Dynamics.barycenter m q)
  rw [newtonianPartialGrad_orthoConfig, hlin, ← map_smul, ← map_add]
  exact map_eq_zero_iff e e.injective

/-- A configuration $q$ is $\mathrm{BC}(S)$ if and only if $O q$ is $\mathrm{BC}(O S O^T)$. -/
theorem isBalancedConfig_orthoConfig_iff {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsBalancedConfig (O.1 * S * O.1ᵀ) m (orthoConfig O q) ↔ IsBalancedConfig S m q := by
  simp only [isBalancedConfig_iff]
  exact ⟨fun ⟨hcf, l, hl, h⟩ ↦ ⟨(isCollisionFree_orthoConfig_iff O).mp hcf, l, hl,
    ((isBalancedConfig_eq_orthoConfig_iff O S m q l).mp ⟨hcf, h⟩).2⟩,
    fun ⟨hcf, l, hl, h⟩ ↦ ⟨(isCollisionFree_orthoConfig_iff O).mpr hcf, l, hl,
      ((isBalancedConfig_eq_orthoConfig_iff O S m q l).mpr ⟨hcf, h⟩).2⟩⟩

theorem IsBalancedConfig.orthoConfig {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    {S : Matrix (Fin 2) (Fin 2) ℝ} {m : Fin n → ℝ} {q : PlanarConfig n}
    (hq : IsBalancedConfig S m q) : IsBalancedConfig (O.1 * S * O.1ᵀ) m (orthoConfig O q) :=
  (isBalancedConfig_orthoConfig_iff O S m q).mpr hq

theorem isNormalizedBalancedConfig_orthoConfig_iff {n : ℕ}
    (O : Matrix.orthogonalGroup (Fin 2) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : IsNormalizedBalancedConfig (O.1 * S * O.1ᵀ) m (orthoConfig O q) ↔
      IsNormalizedBalancedConfig S m q := by
  let e := Dynamics.orthogonalLinearIsometryEquiv O
  have hb : Dynamics.barycenter m (orthoConfig O q) = 0 ↔ Dynamics.barycenter m q = 0 := by
    rw [barycenter_orthoConfig]; exact map_eq_zero_iff e e.injective
  simp only [isNormalizedBalancedConfig_iff, isBalancedConfig_orthoConfig_iff, hb,
    matInertiaOrigin_orthoConfig]

/-- Multiplier-preserving $\mathrm{O}(2)$-invariance of the central-configuration equation. -/
theorem isCentralConfig_eq_orthoConfig_iff {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) (σ lam : ℝ) :
    (Dynamics.IsCollisionFree (orthoConfig O q) ∧
      ∀ i, newtonianPartialGrad m (orthoConfig O q) i +
        (m i * lam) • (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
          (orthoConfig O q i - Dynamics.barycenter m (orthoConfig O q)) = 0) ↔
    (Dynamics.IsCollisionFree q ∧
      ∀ i, newtonianPartialGrad m q i +
        (m i * lam) • (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
          (q i - Dynamics.barycenter m q) = 0) := by
  have hS : O.1 * (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * O.1ᵀ = σ • 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, orthogonalGroup_mul_transpose_self]
  have h := isBalancedConfig_eq_orthoConfig_iff O (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) m q lam
  rwa [hS] at h

/-- $\mathrm{O}(2)$-invariance of central configurations. -/
theorem isCentralConfig_orthoConfig_iff {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsCentralConfig m (orthoConfig O q) ↔ IsCentralConfig m q := by
  rw [isCentralConfig_iff_isBalancedConfig_one, isCentralConfig_iff_isBalancedConfig_one]
  have h1 : O.1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * O.1ᵀ = 1 := by
    rw [Matrix.mul_one, orthogonalGroup_mul_transpose_self]
  nth_rw 1 [← h1]; exact isBalancedConfig_orthoConfig_iff O 1 m q

theorem IsCentralConfig.orthoConfig {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    {m : Fin n → ℝ} {q : PlanarConfig n} (hq : IsCentralConfig m q) :
    IsCentralConfig m (orthoConfig O q) := (isCentralConfig_orthoConfig_iff O m q).mpr hq

theorem exists_ortho_diagMat2_of_posDef {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    ∃ (O : Matrix.orthogonalGroup (Fin 2) ℝ) (σx σy : ℝ),
      0 < σx ∧ 0 < σy ∧ O.1 * S * O.1ᵀ = diagMat2 σx σy := by
  obtain ⟨O, σ, hσ, hdiag⟩ := Dynamics.exists_orthogonal_diagonal_of_posDef hS
  exact ⟨O, σ 0, σ 1, hσ 0, hσ 1, by rw [hdiag, diagMat2_eq_matrix_diagonal]⟩

/-- Every $S$-balanced configuration with $S \succ 0$ transforms orthogonally to a balanced
configuration for a positive diagonal matrix $\mathrm{diag}(\sigma_x, \sigma_y)$. -/
theorem exists_ortho_diagMat2_isBalancedConfig {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {m : Fin n → ℝ} {q : PlanarConfig n} (hq : IsBalancedConfig S m q) :
    ∃ (O : Matrix.orthogonalGroup (Fin 2) ℝ) (σx σy : ℝ),
      0 < σx ∧ 0 < σy ∧ O.1 * S * O.1ᵀ = diagMat2 σx σy ∧
        IsBalancedConfig (diagMat2 σx σy) m (orthoConfig O q) := by
  obtain ⟨O, σx, σy, hσx, hσy, hdiag⟩ := exists_ortho_diagMat2_of_posDef hS
  exact ⟨O, σx, σy, hσx, hσy, hdiag, hdiag ▸ hq.orthoConfig O⟩

end OrthogonalEquivariance

/-! ### Normalized configuration space and relative equilibrium equations -/

section NormalizedAndRelativeEquilibrium

/-- The $S$-normalized configuration space $\mathcal{N}(m, S)$. -/
def normalizedConfigSet {n : ℕ} (m : Fin n → ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    Set (PlanarConfig n) :=
  {q | Dynamics.IsCollisionFree q ∧ Dynamics.barycenter m q = 0 ∧ matInertiaOrigin S m q = 1}
lemma normalizedConfigSet_def {n : ℕ} (m : Fin n → ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    normalizedConfigSet m S = {q | Dynamics.IsCollisionFree q ∧ Dynamics.barycenter m q = 0 ∧
      matInertiaOrigin S m q = 1} := by rfl
lemma mem_normalizedConfigSet_iff {n : ℕ} {m : Fin n → ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {q : PlanarConfig n} : q ∈ normalizedConfigSet m S ↔
      Dynamics.IsCollisionFree q ∧ Dynamics.barycenter m q = 0 ∧ matInertiaOrigin S m q = 1 :=
  Iff.rfl
lemma IsNormalizedBalancedConfig.mem_normalizedConfigSet {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {m : Fin n → ℝ} {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig S m q) :
    q ∈ normalizedConfigSet m S :=
  ⟨hq.isCollisionFree, hq.barycenter_eq_zero, hq.matInertiaOrigin_eq_one⟩

/-- Normalization map $q \mapsto I_S(m, q)^{-1/2}(q - c(m, q))$ into $\mathcal{N}(m, S)$. -/
noncomputable def normalizeConfig {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : PlanarConfig n :=
  (Real.sqrt (Dynamics.matInertia S m q))⁻¹ • (fun i ↦ q i - Dynamics.barycenter m q)
lemma normalizeConfig_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : normalizeConfig S m q =
      (Real.sqrt (Dynamics.matInertia S m q))⁻¹ • (fun i ↦ q i - Dynamics.barycenter m q) := by rfl

lemma barycenter_normalizeConfig {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) {m : Fin n → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) (q : PlanarConfig n) :
    Dynamics.barycenter m (normalizeConfig S m q) = 0 := by
  rw [normalizeConfig_def, Dynamics.barycenter_smul, Dynamics.barycenter_sub_barycenter hm,
    smul_zero]

lemma matInertiaOrigin_normalizeConfig {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 2 ≤ n) {q : PlanarConfig n}
    (hq : Dynamics.IsCollisionFree q) :
    matInertiaOrigin S m (normalizeConfig S m q) = 1 := by
  have hI : 0 < Dynamics.matInertia S m q := Dynamics.matInertia_pos hS hm hn hq
  rw [matInertiaOrigin_eq_dynamics, normalizeConfig_def, Dynamics.matInertiaOrigin_smul,
    Dynamics.matInertiaOrigin_def, ← Dynamics.matInertia_def, inv_pow, Real.sq_sqrt hI.le,
    inv_mul_cancel₀ hI.ne']

theorem normalizeConfig_mem_normalizedConfigSet {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 2 ≤ n) {q : PlanarConfig n}
    (hq : Dynamics.IsCollisionFree q) : normalizeConfig S m q ∈ normalizedConfigSet m S := by
  have hI : 0 < Dynamics.matInertia S m q := Dynamics.matInertia_pos hS hm hn hq
  have hM : Dynamics.totalMass m ≠ 0 := Dynamics.totalMass_ne_zero (by omega) hm
  refine ⟨?_, barycenter_normalizeConfig S hM q, matInertiaOrigin_normalizeConfig hS hm hn hq⟩
  have hinv : (Real.sqrt (Dynamics.matInertia S m q))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr hI).ne'
  rw [normalizeConfig_def, Dynamics.isCollisionFree_smul_iff hinv, Dynamics.isCollisionFree_iff]
  intro a b hab h; exact hq.ne hab (sub_left_inj.mp h)

/-- Bidirectional normalization bridge: `normalizeConfig S m q` is normalized $S$-balanced iff
`q` is $S$-balanced. -/
theorem isNormalizedBalancedConfig_normalizeConfig_iff {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 2 ≤ n) (q : PlanarConfig n) :
    IsNormalizedBalancedConfig S m (normalizeConfig S m q) ↔ IsBalancedConfig S m q := by
  have hmnz : ∀ i, m i ≠ 0 := fun i ↦ (hm i).ne'
  rw [isNormalizedBalancedConfig_iff_dynamics hmnz, isBalancedConfig_iff_dynamics hmnz,
    normalizeConfig_def]
  exact Dynamics.isNormalizedBalancedConfig_recenter_normalize_iff hS hm hn

theorem IsNormalizedBalancedConfig.lam_eq_newtonianPotential {n : ℕ}
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : PlanarConfig n} (hq : IsNormalizedBalancedConfig S m q) {lam : ℝ}
    (hlam : ∀ i, newtonianPartialGrad m q i +
      (m i * lam) • S.toEuclideanLin (q i - Dynamics.barycenter m q) = 0) :
    lam = Dynamics.newtonianPotential m q := by
  have hn : 2 ≤ n := by
    by_contra hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n ≤ 1) with rfl | rfl
    · have hI := hq.matInertiaOrigin_eq_one; simp [matInertiaOrigin_def] at hI
    · have hsum := (Dynamics.barycenter_eq_zero_iff
        (Dynamics.totalMass_ne_zero zero_lt_one hm)).mp hq.barycenter_eq_zero
      rw [Fin.sum_univ_one, smul_eq_zero] at hsum
      have hq0 : q = 0 := funext fun i ↦ by fin_cases i; exact hsum.resolve_left (hm 0).ne'
      have hI := hq.matInertiaOrigin_eq_one
      rw [hq0, matInertiaOrigin_eq_dynamics, Dynamics.matInertiaOrigin_zero] at hI
      exact zero_ne_one hI
  have hI : Dynamics.matInertia S m q = 1 := by
    rw [← Dynamics.matInertiaOrigin_eq_matInertia_of_barycenter_eq_zero S hq.barycenter_eq_zero,
      ← matInertiaOrigin_eq_dynamics, hq.matInertiaOrigin_eq_one]
  rw [hq.isBalancedConfig.lam_eq_div_matInertia hS hm hn hlam, hI, div_one]

/-- Relative equilibrium vector function $f_i^{(n)}(m, q)$ for normalized configurations. -/
noncomputable def relEqVec {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (i : Fin n) : PlanarVec :=
  (∑ j ∈ Finset.univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)) +
    Dynamics.newtonianPotential m q • S.toEuclideanLin (q i)
lemma relEqVec_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ) (q : PlanarConfig n)
    (i : Fin n) : relEqVec S m q i = (∑ j ∈ Finset.univ.erase i,
      (m j / ‖q j - q i‖ ^ 3) • (q j - q i)) +
      Dynamics.newtonianPotential m q • S.toEuclideanLin (q i) := by rfl

/-- Bundled relative equilibrium map $q \mapsto (f_1^{(n)}(m, q), \dots, f_n^{(n)}(m, q))$. -/
noncomputable def relEqMap {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : PlanarConfig n := relEqVec S m q
lemma relEqMap_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    relEqMap S m q = relEqVec S m q := by rfl
@[simp, grind =] lemma relEqMap_apply {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (i : Fin n) : relEqMap S m q i = relEqVec S m q i := by rfl

lemma relEqVec_eq_newtonianGrad_add {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (i : Fin n) : relEqVec S m q i =
      Dynamics.newtonianGrad m q i + Dynamics.newtonianPotential m q • S.toEuclideanLin (q i) := by
  rw [relEqVec_def, Dynamics.newtonianGrad_apply]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev (q j) (q i)]

theorem relEqVec_eq_zero_imp_matInertiaOrigin_eq_one {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 2 ≤ n) {q : PlanarConfig n}
    (hq : Dynamics.IsCollisionFree q) (hrel : ∀ i, relEqVec S m q i = 0) :
    matInertiaOrigin S m q = 1 := by
  have hsum : ∑ i, m i * ⟪q i, relEqVec S m q i⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hrel i, inner_zero_right, mul_zero]
  have hexp : ∑ i, m i * ⟪q i, relEqVec S m q i⟫_ℝ =
      Dynamics.massInner m (Dynamics.newtonianGrad m q) q +
        Dynamics.newtonianPotential m q * matInertiaOrigin S m q := by
    simp only [relEqVec_eq_newtonianGrad_add, inner_add_right, real_inner_smul_right, mul_add,
      Finset.sum_add_distrib, Dynamics.massInner_def, matInertiaOrigin_def, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp, Dynamics.massInner_newtonianGrad_self m hq] at hsum
  have hU : Dynamics.newtonianPotential m q ≠ 0 := (Dynamics.newtonianPotential_pos hm hn hq).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    Dynamics.newtonianPotential m q * (matInertiaOrigin S m q - 1) = 0)).resolve_left hU)

/-- Characterization of normalized $S$-balanced configurations via `relEqVec`. -/
theorem isNormalizedBalancedConfig_iff_relEqVec {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 2 ≤ n) (q : PlanarConfig n) :
    IsNormalizedBalancedConfig S m q ↔
      Dynamics.IsCollisionFree q ∧ matInertiaOrigin S m q = 1 ∧ ∀ i, relEqVec S m q i = 0 := by
  rw [isNormalizedBalancedConfig_iff_dynamics (fun i ↦ (hm i).ne'),
    Dynamics.isNormalizedBalancedConfig_iff hS hm hn, matInertiaOrigin_eq_dynamics]
  simp only [relEqVec_eq_newtonianGrad_add]

theorem isNormalizedBalancedConfig_iff_relEqVec_of_isCollisionFree {n : ℕ}
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hn : 2 ≤ n) {q : PlanarConfig n} (hq : Dynamics.IsCollisionFree q) :
    IsNormalizedBalancedConfig S m q ↔ ∀ i, relEqVec S m q i = 0 := by
  rw [isNormalizedBalancedConfig_iff_relEqVec hS hm hn]
  exact ⟨fun ⟨_, _, hrel⟩ ↦ hrel,
    fun hrel ↦ ⟨hq, relEqVec_eq_zero_imp_matInertiaOrigin_eq_one S hm hn hq hrel, hrel⟩⟩

/-- First Cartesian component $f_{2i-1}^{(n)}(m, q)$ of `relEqVec (diagMat2 σx σy) m q i`. -/
noncomputable def relEqX {n : ℕ} (σx : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, m j * ((q j 0 - q i 0) / ‖q j - q i‖ ^ 3)) +
    Dynamics.newtonianPotential m q * σx * q i 0
/-- Second Cartesian component $f_{2i}^{(n)}(m, q)$ of `relEqVec (diagMat2 σx σy) m q i`. -/
noncomputable def relEqY {n : ℕ} (σy : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, m j * ((q j 1 - q i 1) / ‖q j - q i‖ ^ 3)) +
    Dynamics.newtonianPotential m q * σy * q i 1

private lemma planarVec_finset_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → PlanarVec) (k : Fin 2) : (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, PiLp.add_apply, ih, Finset.sum_cons]

@[simp, grind =] lemma relEqVec_diagMat2_zero {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (i : Fin n) : relEqVec (diagMat2 σx σy) m q i 0 = relEqX σx m q i := by
  rw [relEqVec_def, relEqX]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMat2_toEuclideanLin_zero]
  rw [planarVec_finset_sum_apply, mul_assoc]; congr 1
  exact Finset.sum_congr rfl (fun j _ ↦ by
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

@[simp, grind =] lemma relEqVec_diagMat2_one {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (i : Fin n) : relEqVec (diagMat2 σx σy) m q i 1 = relEqY σy m q i := by
  rw [relEqVec_def, relEqY]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMat2_toEuclideanLin_one]
  rw [planarVec_finset_sum_apply, mul_assoc]; congr 1
  exact Finset.sum_congr rfl (fun j _ ↦ by
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

lemma relEqVec_diagMat2_eq_zero_iff {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n)
    (i : Fin n) :
    relEqVec (diagMat2 σx σy) m q i = 0 ↔ relEqX σx m q i = 0 ∧ relEqY σy m q i = 0 := by
  rw [← relEqVec_diagMat2_zero σx σy, ← relEqVec_diagMat2_one σx σy]
  refine ⟨fun h ↦ ⟨by simp [h], by simp [h]⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext k; fin_cases k <;> simp [h0, h1]

/-- Box half-width $l_{x,i} = 1 / \sqrt{m_i \sigma_x}$ for body $i$. -/
noncomputable def coordBoundX {n : ℕ} (m : Fin n → ℝ) (σx : ℝ) (i : Fin n) : ℝ :=
  (Real.sqrt (m i * σx))⁻¹
lemma coordBoundX_def {n : ℕ} (m : Fin n → ℝ) (σx : ℝ) (i : Fin n) :
    coordBoundX m σx i = (Real.sqrt (m i * σx))⁻¹ := by rfl
/-- Box half-width $l_{y,i} = 1 / \sqrt{m_i \sigma_y}$ for body $i$. -/
noncomputable def coordBoundY {n : ℕ} (m : Fin n → ℝ) (σy : ℝ) (i : Fin n) : ℝ :=
  (Real.sqrt (m i * σy))⁻¹
lemma coordBoundY_def {n : ℕ} (m : Fin n → ℝ) (σy : ℝ) (i : Fin n) :
    coordBoundY m σy i = (Real.sqrt (m i * σy))⁻¹ := by rfl

/-- Coordinate box bounds $|x_i| \le l_{x,i}$ and $|y_i| \le l_{y,i}$ implied by
$I_{\mathrm{diag}(\sigma_x, \sigma_y)}(m, q) \le 1$. -/
theorem abs_coord_le_coordBound_of_matInertiaOrigin_le_one {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx)
    (hσy : 0 < σy) {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) {q : PlanarConfig n}
    (hI : matInertiaOrigin (diagMat2 σx σy) m q ≤ 1) (i : Fin n) :
    |q i 0| ≤ coordBoundX m σx i ∧ |q i 1| ≤ coordBoundY m σy i := by
  rw [matInertiaOrigin_diagMat2] at hI
  have hterm : m i * (σx * q i 0 ^ 2 + σy * q i 1 ^ 2) ≤ 1 :=
    le_trans (Finset.single_le_sum (f := fun j ↦ m j * (σx * q j 0 ^ 2 + σy * q j 1 ^ 2))
      (fun j _ ↦ mul_nonneg (hm j).le (add_nonneg (mul_nonneg hσx.le (sq_nonneg _))
        (mul_nonneg hσy.le (sq_nonneg _)))) (Finset.mem_univ i)) hI
  have hmx : 0 < m i * σx := mul_pos (hm i) hσx; have hmy : 0 < m i * σy := mul_pos (hm i) hσy
  have hx_mul : m i * σx * q i 0 ^ 2 ≤ 1 := by linarith [mul_nonneg hmy.le (sq_nonneg (q i 1))]
  have hy_mul : m i * σy * q i 1 ^ 2 ≤ 1 := by linarith [mul_nonneg hmx.le (sq_nonneg (q i 0))]
  have hx_sq : q i 0 ^ 2 ≤ coordBoundX m σx i ^ 2 := by
    rw [coordBoundX, inv_pow, Real.sq_sqrt hmx.le, inv_eq_one_div, le_div_iff₀' hmx]; exact hx_mul
  have hy_sq : q i 1 ^ 2 ≤ coordBoundY m σy i ^ 2 := by
    rw [coordBoundY, inv_pow, Real.sq_sqrt hmy.le, inv_eq_one_div, le_div_iff₀' hmy]; exact hy_mul
  exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' hx_sq (inv_nonneg.mpr (Real.sqrt_nonneg _))),
    abs_le.mpr (abs_le_of_sq_le_sq' hy_sq (inv_nonneg.mpr (Real.sqrt_nonneg _)))⟩

theorem mem_Icc_coordBound_of_matInertiaOrigin_le_one {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx)
    (hσy : 0 < σy) {m : Fin n → ℝ} (hm : ∀ j, 0 < m j) {q : PlanarConfig n}
    (hI : matInertiaOrigin (diagMat2 σx σy) m q ≤ 1) (i : Fin n) :
    -coordBoundX m σx i ≤ q i 0 ∧ q i 0 ≤ coordBoundX m σx i ∧
      -coordBoundY m σy i ≤ q i 1 ∧ q i 1 ≤ coordBoundY m σy i := by
  obtain ⟨hx, hy⟩ := abs_coord_le_coordBound_of_matInertiaOrigin_le_one hσx hσy hm hI i
  rw [abs_le] at hx hy; exact ⟨hx.1, hx.2, hy.1, hy.2⟩

end NormalizedAndRelativeEquilibrium

/-! ### Symmetries of the relative equilibrium equations -/

section Symmetries

private lemma multiset_map_filter_lt_perm {n : ℕ} (σ : Fin n ≃ Fin n)
    (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g j i = g i j) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).val.map
        (fun p ↦ g (σ p.1) (σ p.2)) =
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).val.map
        (fun p ↦ g p.1 p.2) := by
  classical
  let s := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let φ : Fin n × Fin n → Fin n × Fin n := fun p ↦
    if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  have hmem : ∀ p ∈ s, φ p ∈ s := fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hp ⊢; dsimp only [φ]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne hp.ne).symm
  have hinj : ∀ p₁ ∈ s, ∀ p₂ ∈ s, φ p₁ = φ p₂ → p₁ = p₂ := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hp₁ hp₂
    dsimp only [φ] at heq; split_ifs at heq with h1 h2
    · exact Prod.ext (σ.injective (congr_arg Prod.fst heq))
        (σ.injective (congr_arg Prod.snd heq))
    · have := σ.injective (congr_arg Prod.fst heq)
      have := σ.injective (congr_arg Prod.snd heq); omega
    · have := σ.injective (congr_arg Prod.fst heq)
      have := σ.injective (congr_arg Prod.snd heq); omega
    · exact Prod.ext (σ.injective (congr_arg Prod.snd heq))
        (σ.injective (congr_arg Prod.fst heq))
  have hsurj : ∀ p' ∈ s, ∃ p ∈ s, φ p = p' := fun p' hp' ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hp'
    by_cases h : σ.symm p'.1 < σ.symm p'.2
    · exact ⟨(σ.symm p'.1, σ.symm p'.2), by simpa [s] using h,
        by simp only [φ, Equiv.apply_symm_apply, hp', ↓reduceIte]⟩
    · exact ⟨(σ.symm p'.2, σ.symm p'.1),
        by simpa [s] using lt_of_le_of_ne (not_lt.mp h) (σ.symm.injective.ne hp'.ne).symm,
        by simp only [φ, Equiv.apply_symm_apply, hp'.not_gt, ↓reduceIte]⟩
  have himage : s.image φ = s := by
    ext p'; exact ⟨fun h ↦ let ⟨p, hp, hEq⟩ := Finset.mem_image.mp h; hEq ▸ hmem p hp,
      fun hp' ↦ Finset.mem_image.mpr (hsurj p' hp')⟩
  have hval : (s.image φ).val = s.val.map φ := by
    rw [Finset.image_val, Multiset.dedup_eq_self.mpr (Multiset.Nodup.map_on hinj s.nodup)]
  change s.val.map (fun p ↦ g (σ p.1) (σ p.2)) = s.val.map (fun p ↦ g p.1 p.2)
  have hrhs : s.val.map (fun p ↦ g p.1 p.2) = (s.image φ).val.map (fun p ↦ g p.1 p.2) := by
    rw [himage]
  rw [hrhs, hval, Multiset.map_map]; refine Multiset.map_congr rfl fun p _ ↦ ?_
  dsimp only [Function.comp_apply, φ]; split_ifs
  · rfl
  · exact (hg (σ p.1) (σ p.2)).symm

/-- Permutation operator $\mathcal{P}_\sigma q = q \circ \sigma$ on planar configurations. -/
def permuteConfig {n : ℕ} (σ : Fin n ≃ Fin n) (q : PlanarConfig n) : PlanarConfig n := q ∘ σ
lemma permuteConfig_def {n : ℕ} (σ : Fin n ≃ Fin n) (q : PlanarConfig n) :
    permuteConfig σ q = q ∘ σ := by rfl
@[simp, grind =] lemma permuteConfig_apply {n : ℕ} (σ : Fin n ≃ Fin n) (q : PlanarConfig n)
    (i : Fin n) : permuteConfig σ q i = q (σ i) := by rfl
@[grind =] lemma isCollisionFree_permuteConfig_iff {n : ℕ} (σ : Fin n ≃ Fin n)
    {q : PlanarConfig n} :
    Dynamics.IsCollisionFree (permuteConfig σ q) ↔ Dynamics.IsCollisionFree q :=
  Dynamics.isCollisionFree_comp_equiv_iff σ

@[simp, grind =] lemma newtonianPotential_permuteConfig {n : ℕ} (σ : Fin n ≃ Fin n)
    (m : Fin n → ℝ) (q : PlanarConfig n) :
    Dynamics.newtonianPotential (m ∘ σ) (permuteConfig σ q) = Dynamics.newtonianPotential m q := by
  simp only [Dynamics.newtonianPotential_def, Finset.sum_eq_multiset_sum]
  exact congr_arg Multiset.sum <| multiset_map_filter_lt_perm σ
    (fun i j ↦ m i * m j / ‖q i - q j‖) fun i j ↦ by rw [mul_comm, norm_sub_rev]

theorem relEqVec_permuteConfig {n : ℕ} (σ : Fin n ≃ Fin n) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) (i : Fin n) :
    relEqVec S (m ∘ σ) (permuteConfig σ q) i = relEqVec S m q (σ i) := by
  rw [relEqVec_eq_newtonianGrad_add, relEqVec_eq_newtonianGrad_add,
    newtonianPotential_permuteConfig, permuteConfig_def, Dynamics.newtonianGrad_comp_equiv]; rfl
theorem relEqMap_permuteConfig {n : ℕ} (σ : Fin n ≃ Fin n) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) :
    relEqMap S (m ∘ σ) (permuteConfig σ q) = permuteConfig σ (relEqMap S m q) :=
  funext fun i ↦ relEqVec_permuteConfig σ S m q i
theorem relEqVec_permuteConfig_of_mass_eq {n : ℕ} (σ : Fin n ≃ Fin n)
    (S : Matrix (Fin 2) (Fin 2) ℝ) {m : Fin n → ℝ} (hσ : ∀ i, m (σ i) = m i)
    (q : PlanarConfig n) (i : Fin n) :
    relEqVec S m (permuteConfig σ q) i = relEqVec S m q (σ i) := by
  simpa [show m ∘ σ = m from funext hσ] using relEqVec_permuteConfig σ S m q i
theorem relEqMap_permuteConfig_of_mass_eq {n : ℕ} (σ : Fin n ≃ Fin n)
    (S : Matrix (Fin 2) (Fin 2) ℝ) {m : Fin n → ℝ} (hσ : ∀ i, m (σ i) = m i)
    (q : PlanarConfig n) : relEqMap S m (permuteConfig σ q) = permuteConfig σ (relEqMap S m q) :=
  funext fun i ↦ relEqVec_permuteConfig_of_mass_eq σ S hσ q i

theorem isBalancedConfig_permuteConfig_iff {n : ℕ} (σ : Fin n ≃ Fin n)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsBalancedConfig S (m ∘ σ) (permuteConfig σ q) ↔ IsBalancedConfig S m q := by
  rw [isBalancedConfig_iff, isBalancedConfig_iff, isCollisionFree_permuteConfig_iff]
  refine and_congr_right fun _ ↦ exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  have hterm : ∀ i, newtonianPartialGrad (m ∘ σ) (permuteConfig σ q) i +
        ((m ∘ σ) i * lam) • S.toEuclideanLin
          (permuteConfig σ q i - Dynamics.barycenter (m ∘ σ) (permuteConfig σ q)) =
      newtonianPartialGrad m q (σ i) +
        (m (σ i) * lam) • S.toEuclideanLin (q (σ i) - Dynamics.barycenter m q) := fun i ↦ by
    rw [newtonianPartialGrad_def, newtonianPartialGrad_def, permuteConfig_def,
      Dynamics.newtonianGrad_comp_equiv, Dynamics.barycenter_comp_equiv]; rfl
  simp_rw [hterm]; exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩

theorem isNormalizedBalancedConfig_permuteConfig_iff {n : ℕ} (σ : Fin n ≃ Fin n)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsNormalizedBalancedConfig S (m ∘ σ) (permuteConfig σ q) ↔
      IsNormalizedBalancedConfig S m q := by
  rw [isNormalizedBalancedConfig_iff, isNormalizedBalancedConfig_iff,
    isBalancedConfig_permuteConfig_iff, permuteConfig_def, Dynamics.barycenter_comp_equiv,
    matInertiaOrigin_eq_dynamics, matInertiaOrigin_eq_dynamics,
    Dynamics.matInertiaOrigin_comp_equiv]
theorem isCentralConfig_permuteConfig_iff {n : ℕ} (σ : Fin n ≃ Fin n) (m : Fin n → ℝ)
    (q : PlanarConfig n) : IsCentralConfig (m ∘ σ) (permuteConfig σ q) ↔ IsCentralConfig m q := by
  simp only [isCentralConfig_iff, isBalancedConfig_permuteConfig_iff]
theorem isBalancedConfig_permuteConfig_iff_of_mass_eq {n : ℕ} (σ : Fin n ≃ Fin n)
    (S : Matrix (Fin 2) (Fin 2) ℝ) {m : Fin n → ℝ} (hσ : ∀ i, m (σ i) = m i)
    (q : PlanarConfig n) : IsBalancedConfig S m (permuteConfig σ q) ↔ IsBalancedConfig S m q := by
  simpa [show m ∘ σ = m from funext hσ] using isBalancedConfig_permuteConfig_iff σ S m q
theorem isNormalizedBalancedConfig_permuteConfig_iff_of_mass_eq {n : ℕ} (σ : Fin n ≃ Fin n)
    (S : Matrix (Fin 2) (Fin 2) ℝ) {m : Fin n → ℝ} (hσ : ∀ i, m (σ i) = m i)
    (q : PlanarConfig n) :
    IsNormalizedBalancedConfig S m (permuteConfig σ q) ↔ IsNormalizedBalancedConfig S m q := by
  simpa [show m ∘ σ = m from funext hσ] using
    isNormalizedBalancedConfig_permuteConfig_iff σ S m q
theorem isCentralConfig_permuteConfig_iff_of_mass_eq {n : ℕ} (σ : Fin n ≃ Fin n)
    {m : Fin n → ℝ} (hσ : ∀ i, m (σ i) = m i) (q : PlanarConfig n) :
    IsCentralConfig m (permuteConfig σ q) ↔ IsCentralConfig m q := by
  simpa [show m ∘ σ = m from funext hσ] using isCentralConfig_permuteConfig_iff σ m q

theorem relEqVec_orthoConfig {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) (i : Fin n) :
    relEqVec (O.1 * S * O.1ᵀ) m (orthoConfig O q) i =
      Dynamics.orthogonalLinearIsometryEquiv O (relEqVec S m q i) := by
  let e := Dynamics.orthogonalLinearIsometryEquiv O
  rw [relEqVec_eq_newtonianGrad_add, relEqVec_eq_newtonianGrad_add, orthoConfig_def]
  have hgrad : Dynamics.newtonianGrad m (e.toLinearIsometry ∘ q) i =
      e (Dynamics.newtonianGrad m q i) :=
    congr_fun (Dynamics.newtonianGrad_comp_linearIsometry e.toLinearIsometry m q) i
  have hpot : Dynamics.newtonianPotential m (e.toLinearIsometry ∘ q) =
      Dynamics.newtonianPotential m q :=
    Dynamics.newtonianPotential_comp_linearIsometry e.toLinearIsometry m q
  change Dynamics.newtonianGrad m (e.toLinearIsometry ∘ q) i +
      Dynamics.newtonianPotential m (e.toLinearIsometry ∘ q) •
        (O.1 * S * O.1ᵀ).toEuclideanLin (e (q i)) =
    e (Dynamics.newtonianGrad m q i + Dynamics.newtonianPotential m q • S.toEuclideanLin (q i))
  rw [hgrad, hpot, orthoConfig_conj_lin O S (q i), map_add, map_smul]

theorem relEqMap_orthoConfig {n : ℕ} (O : Matrix.orthogonalGroup (Fin 2) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    relEqMap (O.1 * S * O.1ᵀ) m (orthoConfig O q) = orthoConfig O (relEqMap S m q) :=
  funext fun i ↦ relEqVec_orthoConfig O S m q i

private noncomputable def rotAngleMat (α : ℝ) : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos α, -Real.sin α; Real.sin α, Real.cos α], by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> linarith⟩
private noncomputable def negOneOrth : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨-1, by simp [Matrix.mem_orthogonalGroup_iff]⟩
private noncomputable def reflectXMat : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨diagMat2 1 (-1), by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagMat2_def, Matrix.mul_apply]⟩
private noncomputable def reflectYMat : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨diagMat2 (-1) 1, by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagMat2_def, Matrix.mul_apply]⟩

/-- Planar rotation by angle $\alpha$ as a linear isometry of `PlanarVec`. -/
noncomputable def rotAngleIso (α : ℝ) : PlanarVec →ₗᵢ[ℝ] PlanarVec where
  toLinearMap :=
    { toFun := fun v ↦ WithLp.toLp 2 ![Real.cos α * v 0 - Real.sin α * v 1,
        Real.sin α * v 0 + Real.cos α * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]

@[simp, grind =] lemma rotAngleIso_apply_zero (α : ℝ) (v : PlanarVec) :
    rotAngleIso α v 0 = Real.cos α * v 0 - Real.sin α * v 1 := by rfl
@[simp, grind =] lemma rotAngleIso_apply_one (α : ℝ) (v : PlanarVec) :
    rotAngleIso α v 1 = Real.sin α * v 0 + Real.cos α * v 1 := by rfl
@[simp, grind =] lemma rotAngleIso_pi (v : PlanarVec) : rotAngleIso Real.pi v = -v := by
  ext i; fin_cases i <;> simp
private lemma rotAngleIso_eq_orthogonal (α : ℝ) (v : PlanarVec) :
    rotAngleIso α v = Dynamics.orthogonalLinearIsometryEquiv (rotAngleMat α) v := by
  ext i; fin_cases i <;> simp [Dynamics.orthogonalLinearIsometryEquiv_apply, rotAngleMat,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- Planar rotation $\mathcal{R}_\alpha$ acting diagonally on `PlanarConfig n`. -/
noncomputable def rotAngleConfig {n : ℕ} (α : ℝ) (q : PlanarConfig n) : PlanarConfig n :=
  rotAngleIso α ∘ q
lemma rotAngleConfig_def {n : ℕ} (α : ℝ) (q : PlanarConfig n) :
    rotAngleConfig α q = rotAngleIso α ∘ q := by rfl
@[simp, grind =] lemma rotAngleConfig_apply {n : ℕ} (α : ℝ) (q : PlanarConfig n) (i : Fin n) :
    rotAngleConfig α q i = rotAngleIso α (q i) := by rfl
private lemma rotAngleConfig_eq_orthoConfig {n : ℕ} (α : ℝ) (q : PlanarConfig n) :
    rotAngleConfig α q = orthoConfig (rotAngleMat α) q := by
  ext i j; simp [rotAngleIso_eq_orthogonal]

/-- Half-turn rotation $\mathcal{R}_\pi(q) = -q$ on planar configurations. -/
def rotPiConfig {n : ℕ} (q : PlanarConfig n) : PlanarConfig n := -q
lemma rotPiConfig_def {n : ℕ} (q : PlanarConfig n) : rotPiConfig q = -q := by rfl
@[simp, grind =] lemma rotPiConfig_apply {n : ℕ} (q : PlanarConfig n) (i : Fin n) :
    rotPiConfig q i = -q i := by rfl
@[simp, grind =] lemma rotAngleConfig_pi {n : ℕ} (q : PlanarConfig n) :
    rotAngleConfig Real.pi q = rotPiConfig q := by ext i j; simp
private lemma rotPiConfig_eq_orthoConfig {n : ℕ} (q : PlanarConfig n) :
    rotPiConfig q = orthoConfig negOneOrth q := by
  ext i j; simp [negOneOrth, Matrix.toEuclideanLin]

/-- Reflection $\mathcal{C}_x : (x, y) \mapsto (x, -y)$ across the $x$-axis. -/
noncomputable def reflectXVec : PlanarVec →ₗᵢ[ℝ] PlanarVec where
  toLinearMap :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, -v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; simp

/-- Reflection $\mathcal{C}_y : (x, y) \mapsto (-x, y)$ across the $y$-axis. -/
noncomputable def reflectYVec : PlanarVec →ₗᵢ[ℝ] PlanarVec where
  toLinearMap :=
    { toFun := fun v ↦ WithLp.toLp 2 ![-v 0, v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; simp

@[simp, grind =] lemma reflectXVec_apply_zero (v : PlanarVec) : reflectXVec v 0 = v 0 := by rfl
@[simp, grind =] lemma reflectXVec_apply_one (v : PlanarVec) : reflectXVec v 1 = -v 1 := by rfl
@[simp, grind =] lemma reflectYVec_apply_zero (v : PlanarVec) : reflectYVec v 0 = -v 0 := by rfl
@[simp, grind =] lemma reflectYVec_apply_one (v : PlanarVec) : reflectYVec v 1 = v 1 := by rfl
private lemma reflectXVec_eq_orthogonal (v : PlanarVec) :
    reflectXVec v = Dynamics.orthogonalLinearIsometryEquiv reflectXMat v := by
  ext i; fin_cases i <;> simp [reflectXMat]
private lemma reflectYVec_eq_orthogonal (v : PlanarVec) :
    reflectYVec v = Dynamics.orthogonalLinearIsometryEquiv reflectYMat v := by
  ext i; fin_cases i <;> simp [reflectYMat]

/-- Diagonal $x$-axis reflection $\mathcal{C}_x$ on `PlanarConfig n`. -/
noncomputable def reflectXConfig {n : ℕ} (q : PlanarConfig n) : PlanarConfig n := reflectXVec ∘ q
lemma reflectXConfig_def {n : ℕ} (q : PlanarConfig n) : reflectXConfig q = reflectXVec ∘ q := by rfl
@[simp, grind =] lemma reflectXConfig_apply {n : ℕ} (q : PlanarConfig n) (i : Fin n) :
    reflectXConfig q i = reflectXVec (q i) := by rfl

/-- Diagonal $y$-axis reflection $\mathcal{C}_y$ on `PlanarConfig n`. -/
noncomputable def reflectYConfig {n : ℕ} (q : PlanarConfig n) : PlanarConfig n := reflectYVec ∘ q
lemma reflectYConfig_def {n : ℕ} (q : PlanarConfig n) : reflectYConfig q = reflectYVec ∘ q := by rfl
@[simp, grind =] lemma reflectYConfig_apply {n : ℕ} (q : PlanarConfig n) (i : Fin n) :
    reflectYConfig q i = reflectYVec (q i) := by rfl

private lemma reflectXConfig_eq_orthoConfig {n : ℕ} (q : PlanarConfig n) :
    reflectXConfig q = orthoConfig reflectXMat q := by ext i j; simp [reflectXVec_eq_orthogonal]
private lemma reflectYConfig_eq_orthoConfig {n : ℕ} (q : PlanarConfig n) :
    reflectYConfig q = orthoConfig reflectYMat q := by ext i j; simp [reflectYVec_eq_orthogonal]
private lemma reflectXMat_conj_diagMat2 (σx σy : ℝ) :
    reflectXMat.1 * diagMat2 σx σy * reflectXMat.1ᵀ = diagMat2 σx σy := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflectXMat, diagMat2_def, Matrix.mul_apply]
private lemma reflectYMat_conj_diagMat2 (σx σy : ℝ) :
    reflectYMat.1 * diagMat2 σx σy * reflectYMat.1ᵀ = diagMat2 σx σy := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflectYMat, diagMat2_def, Matrix.mul_apply]
private lemma negOneOrth_conj (S : Matrix (Fin 2) (Fin 2) ℝ) :
    negOneOrth.1 * S * negOneOrth.1ᵀ = S := by simp [negOneOrth]
private lemma rotAngleMat_conj_smul_one (α σ : ℝ) :
    (rotAngleMat α).1 * (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (rotAngleMat α).1ᵀ = σ • 1 := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, orthogonalGroup_mul_transpose_self]

private lemma isBalancedConfig_ortho_conj {n : ℕ} {O : Matrix.orthogonalGroup (Fin 2) ℝ}
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hconj : O.1 * S * O.1ᵀ = S) (m : Fin n → ℝ)
    (q : PlanarConfig n) : IsBalancedConfig S m (orthoConfig O q) ↔ IsBalancedConfig S m q := by
  nth_rw 1 [← hconj]; exact isBalancedConfig_orthoConfig_iff O S m q
private lemma isNormalizedBalancedConfig_ortho_conj {n : ℕ}
    {O : Matrix.orthogonalGroup (Fin 2) ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hconj : O.1 * S * O.1ᵀ = S) (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsNormalizedBalancedConfig S m (orthoConfig O q) ↔ IsNormalizedBalancedConfig S m q := by
  nth_rw 1 [← hconj]; exact isNormalizedBalancedConfig_orthoConfig_iff O S m q

theorem relEqVec_smul_one_rotAngleConfig {n : ℕ} (α σ : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n)
    (i : Fin n) : relEqVec (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) m (rotAngleConfig α q) i =
      rotAngleIso α (relEqVec (σ • 1) m q i) := by
  rw [rotAngleConfig_eq_orthoConfig]; nth_rw 1 [← rotAngleMat_conj_smul_one α σ]
  rw [relEqVec_orthoConfig, rotAngleIso_eq_orthogonal]
theorem relEqMap_smul_one_rotAngleConfig {n : ℕ} (α σ : ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : relEqMap (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) m (rotAngleConfig α q) =
      rotAngleConfig α (relEqMap (σ • 1) m q) :=
  funext fun i ↦ relEqVec_smul_one_rotAngleConfig α σ m q i
theorem isBalancedConfig_smul_one_rotAngleConfig_iff {n : ℕ} (α σ : ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : IsBalancedConfig (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) m
      (rotAngleConfig α q) ↔ IsBalancedConfig (σ • 1) m q :=
  rotAngleConfig_eq_orthoConfig α q ▸
    isBalancedConfig_ortho_conj (rotAngleMat_conj_smul_one α σ) m q
theorem isNormalizedBalancedConfig_smul_one_rotAngleConfig_iff {n : ℕ} (α σ : ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsNormalizedBalancedConfig (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) m (rotAngleConfig α q) ↔
      IsNormalizedBalancedConfig (σ • 1) m q :=
  rotAngleConfig_eq_orthoConfig α q ▸
    isNormalizedBalancedConfig_ortho_conj (rotAngleMat_conj_smul_one α σ) m q
theorem isCentralConfig_rotAngleConfig_iff {n : ℕ} (α : ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : IsCentralConfig m (rotAngleConfig α q) ↔ IsCentralConfig m q :=
  rotAngleConfig_eq_orthoConfig α q ▸ isCentralConfig_orthoConfig_iff (rotAngleMat α) m q

theorem relEqVec_rotPiConfig {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (i : Fin n) :
    relEqVec S m (rotPiConfig q) i = -(relEqVec S m q i) := by
  rw [rotPiConfig_eq_orthoConfig]; nth_rw 1 [← negOneOrth_conj S]; rw [relEqVec_orthoConfig]
  ext k; fin_cases k <;> simp [negOneOrth]
theorem relEqMap_rotPiConfig {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : relEqMap S m (rotPiConfig q) = -(relEqMap S m q) :=
  funext fun i ↦ relEqVec_rotPiConfig S m q i
theorem isBalancedConfig_rotPiConfig_iff {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : IsBalancedConfig S m (rotPiConfig q) ↔ IsBalancedConfig S m q :=
  rotPiConfig_eq_orthoConfig q ▸ isBalancedConfig_ortho_conj (negOneOrth_conj S) m q
theorem isNormalizedBalancedConfig_rotPiConfig_iff {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsNormalizedBalancedConfig S m (rotPiConfig q) ↔ IsNormalizedBalancedConfig S m q :=
  rotPiConfig_eq_orthoConfig q ▸ isNormalizedBalancedConfig_ortho_conj (negOneOrth_conj S) m q
theorem isCentralConfig_rotPiConfig_iff {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsCentralConfig m (rotPiConfig q) ↔ IsCentralConfig m q :=
  rotPiConfig_eq_orthoConfig q ▸ isCentralConfig_orthoConfig_iff negOneOrth m q

theorem relEqVec_diagMat2_reflectXConfig {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (i : Fin n) : relEqVec (diagMat2 σx σy) m (reflectXConfig q) i =
      reflectXVec (relEqVec (diagMat2 σx σy) m q i) := by
  rw [reflectXConfig_eq_orthoConfig]; nth_rw 1 [← reflectXMat_conj_diagMat2 σx σy]
  rw [relEqVec_orthoConfig, reflectXVec_eq_orthogonal]
theorem relEqMap_diagMat2_reflectXConfig {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : relEqMap (diagMat2 σx σy) m (reflectXConfig q) =
      reflectXConfig (relEqMap (diagMat2 σx σy) m q) :=
  funext fun i ↦ relEqVec_diagMat2_reflectXConfig σx σy m q i
theorem isBalancedConfig_diagMat2_reflectXConfig_iff {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : IsBalancedConfig (diagMat2 σx σy) m (reflectXConfig q) ↔
      IsBalancedConfig (diagMat2 σx σy) m q :=
  reflectXConfig_eq_orthoConfig q ▸
    isBalancedConfig_ortho_conj (reflectXMat_conj_diagMat2 σx σy) m q
theorem isNormalizedBalancedConfig_diagMat2_reflectXConfig_iff {n : ℕ} (σx σy : ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsNormalizedBalancedConfig (diagMat2 σx σy) m (reflectXConfig q) ↔
      IsNormalizedBalancedConfig (diagMat2 σx σy) m q :=
  reflectXConfig_eq_orthoConfig q ▸
    isNormalizedBalancedConfig_ortho_conj (reflectXMat_conj_diagMat2 σx σy) m q
theorem isCentralConfig_reflectXConfig_iff {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsCentralConfig m (reflectXConfig q) ↔ IsCentralConfig m q :=
  reflectXConfig_eq_orthoConfig q ▸ isCentralConfig_orthoConfig_iff reflectXMat m q

theorem relEqVec_diagMat2_reflectYConfig {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (i : Fin n) : relEqVec (diagMat2 σx σy) m (reflectYConfig q) i =
      reflectYVec (relEqVec (diagMat2 σx σy) m q i) := by
  rw [reflectYConfig_eq_orthoConfig]; nth_rw 1 [← reflectYMat_conj_diagMat2 σx σy]
  rw [relEqVec_orthoConfig, reflectYVec_eq_orthogonal]
theorem relEqMap_diagMat2_reflectYConfig {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : relEqMap (diagMat2 σx σy) m (reflectYConfig q) =
      reflectYConfig (relEqMap (diagMat2 σx σy) m q) :=
  funext fun i ↦ relEqVec_diagMat2_reflectYConfig σx σy m q i
theorem isBalancedConfig_diagMat2_reflectYConfig_iff {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : IsBalancedConfig (diagMat2 σx σy) m (reflectYConfig q) ↔
      IsBalancedConfig (diagMat2 σx σy) m q :=
  reflectYConfig_eq_orthoConfig q ▸
    isBalancedConfig_ortho_conj (reflectYMat_conj_diagMat2 σx σy) m q
theorem isNormalizedBalancedConfig_diagMat2_reflectYConfig_iff {n : ℕ} (σx σy : ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsNormalizedBalancedConfig (diagMat2 σx σy) m (reflectYConfig q) ↔
      IsNormalizedBalancedConfig (diagMat2 σx σy) m q :=
  reflectYConfig_eq_orthoConfig q ▸
    isNormalizedBalancedConfig_ortho_conj (reflectYMat_conj_diagMat2 σx σy) m q
theorem isCentralConfig_reflectYConfig_iff {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n) :
    IsCentralConfig m (reflectYConfig q) ↔ IsCentralConfig m q :=
  reflectYConfig_eq_orthoConfig q ▸ isCentralConfig_orthoConfig_iff reflectYMat m q

end Symmetries

/-! ### Least-squares optimization, mutual distances, and Minfinder algorithm -/

section MinfinderFramework

/-- Coordinate box $B = \prod_{i=1}^N [a_i, b_i] \subset \mathbb{R}^N$. -/
def boxRegion {N : ℕ} (a b : Fin N → ℝ) : Set (Fin N → ℝ) := {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}
lemma boxRegion_def {N : ℕ} (a b : Fin N → ℝ) :
    boxRegion a b = {x | ∀ i, a i ≤ x i ∧ x i ≤ b i} := by rfl
lemma mem_boxRegion_iff {N : ℕ} {a b x : Fin N → ℝ} :
    x ∈ boxRegion a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := Iff.rfl

theorem isCompact_boxRegion {N : ℕ} (a b : Fin N → ℝ) : IsCompact (boxRegion a b) := by
  have heq : boxRegion a b = Set.univ.pi fun i ↦ Set.Icc (a i) (b i) := by
    ext x; simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left, mem_boxRegion_iff]
  rw [heq]; exact isCompact_univ_pi fun i ↦ isCompact_Icc

/-- Least-squares objective function $F(x) = \frac{1}{2} \sum_{i=1}^M f_i(x)^2$. -/
noncomputable def leastSquaresObj {N M : ℕ} (f : (Fin N → ℝ) → (Fin M → ℝ))
    (x : Fin N → ℝ) : ℝ := (1 / 2) * ∑ i, (f x i) ^ 2
lemma leastSquaresObj_def {N M : ℕ} (f : (Fin N → ℝ) → (Fin M → ℝ)) (x : Fin N → ℝ) :
    leastSquaresObj f x = (1 / 2) * ∑ i, (f x i) ^ 2 := by rfl
lemma leastSquaresObj_nonneg {N M : ℕ} (f : (Fin N → ℝ) → (Fin M → ℝ)) (x : Fin N → ℝ) :
    0 ≤ leastSquaresObj f x := by rw [leastSquaresObj_def]; positivity

theorem leastSquaresObj_eq_zero_iff {N M : ℕ} (f : (Fin N → ℝ) → (Fin M → ℝ)) (x : Fin N → ℝ) :
    leastSquaresObj f x = 0 ↔ f x = 0 := by
  rw [leastSquaresObj_def, mul_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Finset.sum_eq_zero fun i _ ↦ by simp [h])⟩
  rcases h with hhalf | hsum
  · norm_num at hhalf
  · ext i; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sq_nonneg (f x j)).mp hsum i (Finset.mem_univ i))

theorem leastSquaresObj_isMinOn_of_eq_zero {N M : ℕ} {f : (Fin N → ℝ) → (Fin M → ℝ)}
    {x : Fin N → ℝ} (hf : f x = 0) (s : Set (Fin N → ℝ)) :
    IsMinOn (leastSquaresObj f) s x :=
  Filter.Eventually.of_forall fun y ↦
    ((leastSquaresObj_eq_zero_iff f x).mpr hf).symm ▸ leastSquaresObj_nonneg f y

/-- Continuous linear equivalence flattening `PlanarConfig n` to $\mathbb{R}^{2n}$. -/
noncomputable def planarConfigFlatEquiv (n : ℕ) : PlanarConfig n ≃L[ℝ] (Fin (2 * n) → ℝ) where
  toFun q k := q ⟨k.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨k.val % 2, Nat.mod_lt _ (by omega)⟩
  invFun x i := WithLp.toLp 2 ![x ⟨2 * i.val, by omega⟩, x ⟨2 * i.val + 1, by omega⟩]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv q := by ext i j; fin_cases j <;> simp [show (2 * i.val) / 2 = i.val by omega,
    show (2 * i.val) % 2 = 0 by omega, show (2 * i.val + 1) / 2 = i.val by omega,
    show (2 * i.val + 1) % 2 = 1 by omega]
  right_inv x := by
    ext k; rcases Nat.mod_two_eq_zero_or_one k.val with hk | hk
    · simp [hk, show (⟨2 * (k.val / 2), by omega⟩ : Fin (2 * n)) = k from
        Fin.ext (show 2 * (k.val / 2) = k.val by omega)]
    · simp [hk, show (⟨2 * (k.val / 2) + 1, by omega⟩ : Fin (2 * n)) = k from
        Fin.ext (show 2 * (k.val / 2) + 1 = k.val by omega)]
  continuous_toFun := continuous_pi fun k ↦
    ((EuclideanSpace.proj (⟨k.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)).continuous.comp
      (continuous_apply _))
  continuous_invFun := continuous_pi fun _ ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <|
      continuous_pi fun j ↦ by fin_cases j <;> exact continuous_apply _

lemma planarConfigFlatEquiv_apply {n : ℕ} (q : PlanarConfig n) (k : Fin (2 * n)) :
    planarConfigFlatEquiv n q k =
      q ⟨k.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ ⟨k.val % 2, Nat.mod_lt _ (by omega)⟩ := by rfl
@[simp] lemma planarConfigFlatEquiv_apply_even {n : ℕ} (q : PlanarConfig n) (i : Fin n) :
    planarConfigFlatEquiv n q ⟨2 * i.val, by omega⟩ = q i 0 := by
  simp [planarConfigFlatEquiv_apply, show (2 * i.val) / 2 = i.val by omega,
    show (2 * i.val) % 2 = 0 by omega]
@[simp] lemma planarConfigFlatEquiv_apply_odd {n : ℕ} (q : PlanarConfig n) (i : Fin n) :
    planarConfigFlatEquiv n q ⟨2 * i.val + 1, by omega⟩ = q i 1 := by
  simp [planarConfigFlatEquiv_apply, show (2 * i.val + 1) / 2 = i.val by omega,
    show (2 * i.val + 1) % 2 = 1 by omega]

/-- Flattened coordinate box half-widths $(l_{x,1}, l_{y,1}, \dots, l_{x,n}, l_{y,n})$. -/
noncomputable def bcBoxBound {n : ℕ} (m : Fin n → ℝ) (σx σy : ℝ) : Fin (2 * n) → ℝ := fun k ↦
  if k.val % 2 = 0 then coordBoundX m σx ⟨k.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  else coordBoundY m σy ⟨k.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩

theorem mem_boxRegion_bcBoxBound_iff {n : ℕ} (m : Fin n → ℝ) (σx σy : ℝ) (q : PlanarConfig n) :
    planarConfigFlatEquiv n q ∈ boxRegion (-bcBoxBound m σx σy) (bcBoxBound m σx σy) ↔
      ∀ i, |q i 0| ≤ coordBoundX m σx i ∧ |q i 1| ≤ coordBoundY m σy i := by
  simp only [mem_boxRegion_iff, Pi.neg_apply, ← abs_le]
  refine ⟨fun h i ↦ ?_, fun h k ↦ ?_⟩
  · have he := h ⟨2 * i.val, by omega⟩; have ho := h ⟨2 * i.val + 1, by omega⟩
    simp only [bcBoxBound, show (2 * i.val) % 2 = 0 by omega, ↓reduceIte,
      show (2 * i.val + 1) % 2 = 1 by omega, one_ne_zero, planarConfigFlatEquiv_apply_even,
      planarConfigFlatEquiv_apply_odd] at he ho
    exact ⟨by simpa [show (2 * i.val) / 2 = i.val by omega] using he,
      by simpa [show (2 * i.val + 1) / 2 = i.val by omega] using ho⟩
  · let i : Fin n := ⟨k.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    rcases Nat.mod_two_eq_zero_or_one k.val with hk | hk
    · have hq : planarConfigFlatEquiv n q k = q i 0 := by
        rw [planarConfigFlatEquiv_apply, show (⟨k.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 0
          from Fin.ext hk]
      simpa [bcBoxBound, hk, i, hq] using (h i).1
    · have hq : planarConfigFlatEquiv n q k = q i 1 := by
        rw [planarConfigFlatEquiv_apply, show (⟨k.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 1
          from Fin.ext hk]
      simpa [bcBoxBound, hk, i, hq] using (h i).2

/-- Flattened residual vector `(f₁, ..., f_{2n})` for `diagMat2 σx σy`. -/
noncomputable def bcResidualFlat {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ)
    (x : Fin (2 * n) → ℝ) : Fin (2 * n) → ℝ :=
  let q := (planarConfigFlatEquiv n).symm x
  fun k ↦ if k.val % 2 = 0 then relEqX σx m q ⟨k.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    else relEqY σy m q ⟨k.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩

lemma bcResidualFlat_planarConfigFlatEquiv {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : bcResidualFlat σx σy m (planarConfigFlatEquiv n q) =
      planarConfigFlatEquiv n (relEqMap (diagMat2 σx σy) m q) := by
  ext k; simp only [bcResidualFlat, ContinuousLinearEquiv.symm_apply_apply]
  rw [planarConfigFlatEquiv_apply]; rcases Nat.mod_two_eq_zero_or_one k.val with hk | hk
  · rw [show (⟨k.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 0 from Fin.ext hk]
    simp [hk, relEqVec_diagMat2_zero]
  · rw [show (⟨k.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 1 from Fin.ext hk]
    simp [hk, relEqVec_diagMat2_one]

/-- Least-squares objective specialized to `(relEqX σx m, relEqY σy m)`. -/
noncomputable def bcLeastSquaresObj {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ)
    (x : Fin (2 * n) → ℝ) : ℝ := leastSquaresObj (bcResidualFlat σx σy m) x

theorem bcLeastSquaresObj_planarConfigFlatEquiv {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : bcLeastSquaresObj σx σy m (planarConfigFlatEquiv n q) =
      (1 / 2) * ∑ i : Fin n, (relEqX σx m q i ^ 2 + relEqY σy m q i ^ 2) := by
  rw [bcLeastSquaresObj, leastSquaresObj_def, bcResidualFlat_planarConfigFlatEquiv]; congr 1
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun k ↦ (⟨k.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩,
        ⟨k.val % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun p ↦ by ext <;> dsimp <;> omega
      right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two, show e (i, 0) = ⟨2 * i.val, by omega⟩ from Fin.ext (by simp [e]),
    show e (i, 1) = ⟨2 * i.val + 1, by omega⟩ from Fin.ext (by simp [e]),
    planarConfigFlatEquiv_apply_even, planarConfigFlatEquiv_apply_odd]
  simp [relEqVec_diagMat2_zero, relEqVec_diagMat2_one]

theorem bcLeastSquaresObj_eq_zero_iff {n : ℕ} (σx σy : ℝ) (m : Fin n → ℝ) (q : PlanarConfig n) :
    bcLeastSquaresObj σx σy m (planarConfigFlatEquiv n q) = 0 ↔
      ∀ i, relEqX σx m q i = 0 ∧ relEqY σy m q i = 0 := by
  rw [bcLeastSquaresObj, leastSquaresObj_eq_zero_iff, bcResidualFlat_planarConfigFlatEquiv]
  constructor
  · intro h i; have hi := congr_arg ((planarConfigFlatEquiv n).symm) h
    simp only [ContinuousLinearEquiv.symm_apply_apply, map_zero] at hi
    exact (relEqVec_diagMat2_eq_zero_iff σx σy m q i).mp (congr_fun hi i)
  · intro h
    have hmap : relEqMap (diagMat2 σx σy) m q = 0 :=
      funext fun i ↦ (relEqVec_diagMat2_eq_zero_iff σx σy m q i).mpr (h i)
    rw [hmap, map_zero]

/-- On collision-free configurations, `IsNormalizedBalancedConfig (diagMat2 σx σy) m q`
coincides with `bcLeastSquaresObj` vanishing inside the coordinate box. -/
theorem isNormalizedBalancedConfig_diagMat2_iff_bcLeastSquaresObj {n : ℕ} {σx σy : ℝ}
    (hσx : 0 < σx) (hσy : 0 < σy) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 2 ≤ n)
    {q : PlanarConfig n} (hq : Dynamics.IsCollisionFree q) :
    IsNormalizedBalancedConfig (diagMat2 σx σy) m q ↔
      planarConfigFlatEquiv n q ∈ boxRegion (-bcBoxBound m σx σy) (bcBoxBound m σx σy) ∧
        bcLeastSquaresObj σx σy m (planarConfigFlatEquiv n q) = 0 := by
  have hS : (diagMat2 σx σy).PosDef := (diagMat2_posDef_iff σx σy).mpr ⟨hσx, hσy⟩
  rw [isNormalizedBalancedConfig_iff_relEqVec_of_isCollisionFree hS hm hn hq,
    mem_boxRegion_bcBoxBound_iff, bcLeastSquaresObj_eq_zero_iff]
  refine ⟨fun hrel ↦ ⟨abs_coord_le_coordBound_of_matInertiaOrigin_le_one hσx hσy hm
      (relEqVec_eq_zero_imp_matInertiaOrigin_eq_one (diagMat2 σx σy) hm hn hq hrel).le,
      fun i ↦ (relEqVec_diagMat2_eq_zero_iff σx σy m q i).mp (hrel i)⟩,
    fun ⟨_, hxy⟩ i ↦ (relEqVec_diagMat2_eq_zero_iff σx σy m q i).mpr (hxy i)⟩

theorem isNormalizedBalancedConfig_diagMat2_iff_mem_box_and_bcLeastSquaresObj {n : ℕ}
    {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hn : 2 ≤ n) (q : PlanarConfig n) :
    IsNormalizedBalancedConfig (diagMat2 σx σy) m q ↔
      Dynamics.IsCollisionFree q ∧
        planarConfigFlatEquiv n q ∈ boxRegion (-bcBoxBound m σx σy) (bcBoxBound m σx σy) ∧
        bcLeastSquaresObj σx σy m (planarConfigFlatEquiv n q) = 0 :=
  ⟨fun h ↦ ⟨h.isCollisionFree, (isNormalizedBalancedConfig_diagMat2_iff_bcLeastSquaresObj
      hσx hσy hm hn h.isCollisionFree).mp h⟩,
    fun ⟨hq, h⟩ ↦ (isNormalizedBalancedConfig_diagMat2_iff_bcLeastSquaresObj
      hσx hσy hm hn hq).mpr h⟩

/-- Unordered multiset of pairwise mutual distances $\{\|q_j - q_i\| \mid i < j\}$. -/
noncomputable def unorderedDistances {n : ℕ} (q : PlanarConfig n) : Multiset ℝ :=
  (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).val.map fun p ↦ ‖q p.1 - q p.2‖
/-- Ascending sorted list of pairwise mutual distances for configuration `q`. -/
noncomputable def sortedDistances {n : ℕ} (q : PlanarConfig n) : List ℝ :=
  (unorderedDistances q).sort (· ≤ ·)

theorem sortedDistances_eq_iff_unorderedDistances_eq {n : ℕ} (q₁ q₂ : PlanarConfig n) :
    sortedDistances q₁ = sortedDistances q₂ ↔ unorderedDistances q₁ = unorderedDistances q₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [sortedDistances, h]⟩
  have hcoe := congr_arg (fun l : List ℝ ↦ (l : Multiset ℝ)) h
  simpa [sortedDistances, Multiset.coe_sort] using hcoe

/-- Predicate that `q` has a distinct mutual-distance profile from every element of `Q`. -/
def distinctByDistances {n : ℕ} (Q : Set (PlanarConfig n)) (q : PlanarConfig n) : Prop :=
  ∀ q' ∈ Q, unorderedDistances q ≠ unorderedDistances q'
lemma distinctByDistances_def {n : ℕ} (Q : Set (PlanarConfig n)) (q : PlanarConfig n) :
    distinctByDistances Q q = ∀ q' ∈ Q, unorderedDistances q ≠ unorderedDistances q' := by rfl

@[simp, grind =] theorem unorderedDistances_orthoConfig {n : ℕ}
    (O : Matrix.orthogonalGroup (Fin 2) ℝ) (q : PlanarConfig n) :
    unorderedDistances (orthoConfig O q) = unorderedDistances q := by
  simp only [unorderedDistances]; congr 1; ext p
  simp only [orthoConfig_def, Function.comp_apply, ← map_sub,
    (Dynamics.orthogonalLinearIsometryEquiv O).norm_map]
@[simp, grind =] theorem sortedDistances_orthoConfig {n : ℕ}
    (O : Matrix.orthogonalGroup (Fin 2) ℝ) (q : PlanarConfig n) :
    sortedDistances (orthoConfig O q) = sortedDistances q := by
  rw [sortedDistances_eq_iff_unorderedDistances_eq, unorderedDistances_orthoConfig]
@[simp, grind =] theorem unorderedDistances_permuteConfig {n : ℕ} (σ : Fin n ≃ Fin n)
    (q : PlanarConfig n) : unorderedDistances (permuteConfig σ q) = unorderedDistances q :=
  multiset_map_filter_lt_perm σ (fun i j ↦ ‖q i - q j‖) fun i j ↦ (norm_sub_rev (q i) (q j)).symm
@[simp, grind =] theorem sortedDistances_permuteConfig {n : ℕ} (σ : Fin n ≃ Fin n)
    (q : PlanarConfig n) : sortedDistances (permuteConfig σ q) = sortedDistances q := by
  rw [sortedDistances_eq_iff_unorderedDistances_eq, unorderedDistances_permuteConfig]
theorem distinctByDistances_orthoConfig_iff {n : ℕ} (Q : Set (PlanarConfig n))
    (O : Matrix.orthogonalGroup (Fin 2) ℝ) (q : PlanarConfig n) :
    distinctByDistances Q (orthoConfig O q) ↔ distinctByDistances Q q := by
  simp [distinctByDistances]
theorem distinctByDistances_permuteConfig_iff {n : ℕ} (Q : Set (PlanarConfig n))
    (σ : Fin n ≃ Fin n) (q : PlanarConfig n) :
    distinctByDistances Q (permuteConfig σ q) ↔ distinctByDistances Q q := by
  simp [distinctByDistances]

/-- Deterministic state of the Minfinder stochastic optimization loop. -/
structure AlgMinFinderState (X : Type*) where
  /-- Accumulated distinct accepted solutions. -/
  solutions : List X
  /-- Total sample iterations processed so far. -/
  step : ℕ
  /-- Consecutive iterations without discovering a new distinct solution. -/
  stagnantSteps : ℕ
  /-- Early-exit termination flag triggered once `stagnantSteps` reaches `kStar`. -/
  stopped : Bool
/-- Initial empty state for the Minfinder loop. -/
def algMinFinderInit (X : Type*) : AlgMinFinderState X := ⟨[], 0, 0, false⟩

/-- Single iteration of the Minfinder loop on sample point `s`. -/
def algMinFinderStep {X : Type*} (isStart : List X → X → Bool) (localSearch : X → X)
    (isValid : X → Bool) (isDistinct : X → X → Bool) (kStar : ℕ)
    (st : AlgMinFinderState X) (s : X) : AlgMinFinderState X :=
  if st.stopped then st else
    let q := localSearch s
    if isStart st.solutions s && isValid q && st.solutions.all (isDistinct q) then
      ⟨q :: st.solutions, st.step + 1, 0, false⟩
    else ⟨st.solutions, st.step + 1, st.stagnantSteps + 1, decide (kStar ≤ st.stagnantSteps + 1)⟩
/-- Execution of the Minfinder loop over a sample list `samples`. -/
def algMinFinderRun {X : Type*} (isStart : List X → X → Bool) (localSearch : X → X)
    (isValid : X → Bool) (isDistinct : X → X → Bool) (kStar : ℕ)
    (st : AlgMinFinderState X) (samples : List X) : AlgMinFinderState X :=
  samples.foldl (algMinFinderStep isStart localSearch isValid isDistinct kStar) st

section AlgMinFinderLemmas
variable {X : Type*} (isStart : List X → X → Bool) (localSearch : X → X)
  (isValid : X → Bool) (isDistinct : X → X → Bool) (kStar : ℕ)
private lemma algMinFinderRun_cons (st : AlgMinFinderState X) (s : X) (rest : List X) :
    algMinFinderRun isStart localSearch isValid isDistinct kStar st (s :: rest) =
      algMinFinderRun isStart localSearch isValid isDistinct kStar
        (algMinFinderStep isStart localSearch isValid isDistinct kStar st s) rest := by rfl
lemma algMinFinderStep_stopped {st : AlgMinFinderState X} (hst : st.stopped = true) (s : X) :
    algMinFinderStep isStart localSearch isValid isDistinct kStar st s = st := by
  simp [algMinFinderStep, hst]
lemma algMinFinderRun_stopped {st : AlgMinFinderState X} (hst : st.stopped = true)
    (samples : List X) : algMinFinderRun isStart localSearch isValid isDistinct kStar st samples =
      st := by
  induction samples with
  | nil => rfl
  | cons s rest ih => rw [algMinFinderRun_cons, algMinFinderStep_stopped _ _ _ _ _ hst, ih]
lemma algMinFinderRun_append (st : AlgMinFinderState X) (s₁ s₂ : List X) :
    algMinFinderRun isStart localSearch isValid isDistinct kStar st (s₁ ++ s₂) =
      algMinFinderRun isStart localSearch isValid isDistinct kStar
        (algMinFinderRun isStart localSearch isValid isDistinct kStar st s₁) s₂ := by
  simp [algMinFinderRun, List.foldl_append]
theorem algMinFinderStep_subset (st : AlgMinFinderState X) (s : X) : st.solutions ⊆
    (algMinFinderStep isStart localSearch isValid isDistinct kStar st s).solutions := by
  unfold algMinFinderStep; cases st; dsimp only; split_ifs <;> simp
theorem algMinFinderRun_subset (st : AlgMinFinderState X) (samples : List X) : st.solutions ⊆
    (algMinFinderRun isStart localSearch isValid isDistinct kStar st samples).solutions := by
  induction samples generalizing st with
  | nil => exact List.Subset.refl _
  | cons s rest ih =>
      rw [algMinFinderRun_cons]
      exact List.Subset.trans (algMinFinderStep_subset _ _ _ _ _ st s) (ih _)
theorem algMinFinderStep_length_mono (st : AlgMinFinderState X) (s : X) : st.solutions.length ≤
    (algMinFinderStep isStart localSearch isValid isDistinct kStar st s).solutions.length := by
  unfold algMinFinderStep; cases st; dsimp only; split_ifs <;> simp
theorem algMinFinderRun_length_mono (st : AlgMinFinderState X) (samples : List X) :
    st.solutions.length ≤ (algMinFinderRun isStart localSearch isValid isDistinct
      kStar st samples).solutions.length := by
  induction samples generalizing st with
  | nil => exact le_rfl
  | cons s rest ih =>
      rw [algMinFinderRun_cons]
      exact le_trans (algMinFinderStep_length_mono _ _ _ _ _ st s) (ih _)
theorem algMinFinderRun_step_le (st : AlgMinFinderState X) (samples : List X) :
    (algMinFinderRun isStart localSearch isValid isDistinct kStar st samples).step ≤
      st.step + samples.length := by
  induction samples generalizing st with
  | nil => simp [algMinFinderRun]
  | cons s rest ih =>
      rw [algMinFinderRun_cons, List.length_cons]
      have hstep : (algMinFinderStep isStart localSearch isValid isDistinct kStar st s).step ≤
          st.step + 1 := by unfold algMinFinderStep; dsimp only; split_ifs <;> simp
      exact le_trans (ih _) (by omega)

private lemma algMinFinderRun_stagnant_of_no_growth (st : AlgMinFinderState X) (s₁ : List X)
    (hs1 : 0 < s₁.length) (hk : kStar ≤ st.stagnantSteps + s₁.length)
    (hno : (algMinFinderRun isStart localSearch isValid isDistinct kStar st s₁).solutions.length =
      st.solutions.length) :
    (algMinFinderRun isStart localSearch isValid isDistinct kStar st s₁).stopped = true := by
  induction s₁ generalizing st with
  | nil => simp at hs1
  | cons s rest ih =>
      rw [algMinFinderRun_cons] at hno ⊢
      by_cases hst0 : st.stopped = true
      · rw [algMinFinderStep_stopped _ _ _ _ _ hst0, algMinFinderRun_stopped _ _ _ _ _ hst0]
        exact hst0
      · have hstf : st.stopped = false := Bool.eq_false_of_not_eq_true hst0
        set st1 := algMinFinderStep isStart localSearch isValid isDistinct kStar st s
        have h1 : st.solutions.length ≤ st1.solutions.length :=
          algMinFinderStep_length_mono isStart localSearch isValid isDistinct kStar st s
        have h2 := algMinFinderRun_length_mono isStart localSearch isValid isDistinct kStar st1 rest
        have hfail : (isStart st.solutions s && isValid (localSearch s) &&
            st.solutions.all (isDistinct (localSearch s))) = false := by
          by_contra hc; have hc' := Bool.eq_true_of_not_eq_false hc
          have hinc : st1.solutions.length = st.solutions.length + 1 := by
            simp [st1, algMinFinderStep, hstf, hc']
          omega
        have hst1_def : st1 = ⟨st.solutions, st.step + 1, st.stagnantSteps + 1,
            decide (kStar ≤ st.stagnantSteps + 1)⟩ := by simp [st1, algMinFinderStep, hstf, hfail]
        cases rest with
        | nil =>
            simp only [List.length_singleton] at hk
            change st1.stopped = true; rw [hst1_def]; exact decide_eq_true hk
        | cons s' rest' =>
            by_cases hst1 : st1.stopped = true
            · rw [algMinFinderRun_stopped _ _ _ _ _ hst1]; exact hst1
            · refine ih st1 (by simp) ?_ (by omega)
              rw [hst1_def]; dsimp; simp only [List.length_cons] at hk; omega

/-- **$k^\star$ early-exit termination invariant**. -/
theorem algMinFinderRun_kStar_termination (st : AlgMinFinderState X) (s₁ s₂ : List X)
    (hs1 : 0 < s₁.length) (hk : kStar ≤ st.stagnantSteps + s₁.length)
    (hno : (algMinFinderRun isStart localSearch isValid isDistinct kStar st s₁).solutions.length =
      st.solutions.length) :
    (algMinFinderRun isStart localSearch isValid isDistinct kStar st (s₁ ++ s₂)).stopped = true ∧
      (algMinFinderRun isStart localSearch isValid isDistinct kStar st (s₁ ++ s₂)).step ≤
        st.step + s₁.length := by
  have hstop1 := algMinFinderRun_stagnant_of_no_growth isStart localSearch isValid isDistinct kStar
    st s₁ hs1 hk hno
  rw [algMinFinderRun_append, algMinFinderRun_stopped _ _ _ _ _ hstop1]
  exact ⟨hstop1, algMinFinderRun_step_le _ _ _ _ _ st s₁⟩

theorem algMinFinderStep_pairwise {st : AlgMinFinderState X}
    (hpw : st.solutions.Pairwise (fun a b ↦ isDistinct a b = true)) (s : X) :
    (algMinFinderStep isStart localSearch isValid isDistinct kStar st s).solutions.Pairwise
      (fun a b ↦ isDistinct a b = true) := by
  unfold algMinFinderStep; dsimp only; split_ifs with h1 h2
  · exact hpw
  · simp only [Bool.and_eq_true, List.all_eq_true] at h2; exact List.Pairwise.cons h2.2 hpw
  · exact hpw

theorem algMinFinderRun_pairwise {st : AlgMinFinderState X}
    (hpw : st.solutions.Pairwise (fun a b ↦ isDistinct a b = true)) (samples : List X) :
    (algMinFinderRun isStart localSearch isValid isDistinct kStar st samples).solutions.Pairwise
      (fun a b ↦ isDistinct a b = true) := by
  induction samples generalizing st with
  | nil => exact hpw
  | cons s rest ih =>
      rw [algMinFinderRun_cons]; exact ih (algMinFinderStep_pairwise _ _ _ _ _ hpw s)

theorem algMinFinderStep_sound (st : AlgMinFinderState X) (s : X) :
    ∀ q ∈ (algMinFinderStep isStart localSearch isValid isDistinct kStar st s).solutions,
      q ∈ st.solutions ∨ (q = localSearch s ∧ isValid q = true) := by
  unfold algMinFinderStep; intro q hq; dsimp only at hq
  split_ifs at hq with h1 h2 <;> try exact Or.inl hq
  exact (List.mem_cons.mp hq).elim (fun h ↦ Or.inr ⟨h, by simp_all⟩) Or.inl

theorem algMinFinderRun_sound (samples : List X) :
    ∀ q ∈ (algMinFinderRun isStart localSearch isValid isDistinct kStar
        (algMinFinderInit X) samples).solutions,
      isValid q = true ∧ ∃ s ∈ samples, q = localSearch s := by
  have hgen : ∀ (st : AlgMinFinderState X) (l : List X),
      (∀ q ∈ st.solutions, isValid q = true) →
      ∀ q ∈ (algMinFinderRun isStart localSearch isValid isDistinct kStar st l).solutions,
        isValid q = true ∧ (q ∈ st.solutions ∨ ∃ s ∈ l, q = localSearch s) := by
    intro st l hst q hq; induction l generalizing st with
    | nil => exact ⟨hst q hq, Or.inl hq⟩
    | cons s rest ih =>
        rw [algMinFinderRun_cons] at hq
        have hst1 : ∀ q' ∈ (algMinFinderStep isStart localSearch isValid isDistinct
            kStar st s).solutions, isValid q' = true := fun q' hq' ↦
          (algMinFinderStep_sound _ _ _ _ _ st s q' hq').elim (hst q') (·.2)
        obtain ⟨hv, hmem⟩ := ih _ hst1 hq
        refine ⟨hv, hmem.elim (fun h1 ↦ (algMinFinderStep_sound _ _ _ _ _ st s q h1).elim
          Or.inl (fun ⟨hq, _⟩ ↦ Or.inr ⟨s, List.mem_cons_self, hq⟩))
          (fun ⟨s', hs', hq⟩ ↦ Or.inr ⟨s', List.mem_cons_of_mem _ hs', hq⟩)⟩
  intro q hq; obtain ⟨hv, hmem⟩ := hgen (algMinFinderInit X) samples
    (fun _ h ↦ by simp [algMinFinderInit] at h) q hq
  exact ⟨hv, hmem.resolve_left (by simp [algMinFinderInit])⟩

end AlgMinFinderLemmas

/-- End-to-end Minfinder soundness for normalized $\mathrm{diag}(\sigma_x, \sigma_y)$-balanced
configurations. -/
theorem algMinFinderRun_normalizedBalanced_sound {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx)
    (hσy : 0 < σy) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 2 ≤ n)
    (isStart : List (PlanarConfig n) → PlanarConfig n → Bool)
    (localSearch : PlanarConfig n → PlanarConfig n) (isValid : PlanarConfig n → Bool)
    (hvalid : ∀ q, isValid q = true → Dynamics.IsCollisionFree q ∧
      bcLeastSquaresObj σx σy m (planarConfigFlatEquiv n q) = 0)
    (isDistinct : PlanarConfig n → PlanarConfig n → Bool)
    (hdist : ∀ q₁ q₂, isDistinct q₁ q₂ = true → unorderedDistances q₁ ≠ unorderedDistances q₂)
    (kStar : ℕ) (samples : List (PlanarConfig n)) :
    let final := algMinFinderRun isStart localSearch isValid isDistinct kStar
      (algMinFinderInit (PlanarConfig n)) samples
    (∀ q ∈ final.solutions, IsNormalizedBalancedConfig (diagMat2 σx σy) m q ∧
      planarConfigFlatEquiv n q ∈ boxRegion (-bcBoxBound m σx σy) (bcBoxBound m σx σy)) ∧
      final.solutions.Pairwise (fun q₁ q₂ ↦ unorderedDistances q₁ ≠ unorderedDistances q₂) := by
  refine ⟨fun q hq ↦ ?_, (algMinFinderRun_pairwise isStart localSearch isValid isDistinct kStar
    List.Pairwise.nil samples).imp fun {a b} h ↦ hdist a b h⟩
  obtain ⟨hv, _⟩ := algMinFinderRun_sound isStart localSearch isValid isDistinct kStar samples q hq
  obtain ⟨hqcf, hobj⟩ := hvalid q hv
  have hbal := (isNormalizedBalancedConfig_iff_relEqVec_of_isCollisionFree
    ((diagMat2_posDef_iff σx σy).mpr ⟨hσx, hσy⟩) hm hn hqcf).mpr fun i ↦
      (relEqVec_diagMat2_eq_zero_iff σx σy m q i).mpr
        ((bcLeastSquaresObj_eq_zero_iff σx σy m q).mp hobj i)
  exact ⟨hbal,
    ((isNormalizedBalancedConfig_diagMat2_iff_bcLeastSquaresObj hσx hσy hm hn hqcf).mp hbal).1⟩

end MinfinderFramework
end Papers.arxiv_2207_04413
