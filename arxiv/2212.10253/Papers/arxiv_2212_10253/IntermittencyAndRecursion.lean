module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Material surfaces in stochastic flows: integrals of motion and intermittency",
   arXiv:2212.10253 (v1), https://arxiv.org/abs/2212.10253, DOI:
   https://doi.org/10.1103/PhysRevE.107.L023101. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.AsymptoticCumulant
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2212_10253.CartanEvolution

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Intermittency Thresholds, Dimensional Recursion, 3D Invariants, and Moment Ratios

Formalizes Section II.A ("Note on intermittency") and Section VI ("Discussion") of Il'yn, Kopyev,
Sirota, and Zybin (`arXiv:2212.10253v1`).

## Main declarations

- `Papers.arxiv_2212_10253.surfaceDensity`,
  `Papers.arxiv_2212_10253.surfaceDensity_pow_mul_cartanFormNorm`,
  `Papers.arxiv_2212_10253.surfaceDensity_integral_eq`:
  hypersurface density $\sigma_k = s_k^{-1}$ and the equivalence between Lagrangian integrals
  of $\sigma_k^d = s_k^{-d}$ and Eulerian hypersurface integrals of $\sigma_k^{d+1}$.
- `Papers.arxiv_2212_10253.shiftVec`,
  `Papers.arxiv_2212_10253.gleFromDiagCgf`,
  `Papers.arxiv_2212_10253.cartanMomentGrowthRate`,
  `Papers.arxiv_2212_10253.cartanMomentGrowthRate_neg_dim`,
  `Papers.arxiv_2212_10253.intermittency_exponent_sign`:
  single-Cartan-norm growth rate for $\langle s_k^a \rangle$, vanishing at the critical thresholds
  $a = 0$ and $a = -d$, and strict-convexity sign transitions on $(-d, 0)$, $(-\infty, -d)$,
  and $(0, \infty)$.
- `Papers.arxiv_2212_10253.liftPerm`,
  `Papers.arxiv_2212_10253.cyclicInsertPerm`,
  `Papers.arxiv_2212_10253.fullPermExp`,
  `Papers.arxiv_2212_10253.recurrent_beta_lt`,
  `Papers.arxiv_2212_10253.recurrent_beta_at`,
  `Papers.arxiv_2212_10253.recurrent_beta_gt`,
  `Papers.arxiv_2212_10253.sum_weighted_fullPermExp`,
  `Papers.arxiv_2212_10253.cyclicInsertPerm_bijective`:
  recurrent $(d \to d+1)$ generation of universal invariants via cyclic insertion, the
  conservation law $\sum_{k=1}^d k\alpha_k = 0$, and completeness of the recursion.
- `Papers.arxiv_2212_10253.threeDim_invariants_classification`:
  complete classification of the $3! = 6$ universal invariants in dimension $d = 3$.
- `Papers.arxiv_2212_10253.momentRatioShift`,
  `Papers.arxiv_2212_10253.gleFromDiagCgf_momentRatioShift_eq`,
  `Papers.arxiv_2212_10253.asymptotic_moment_ratio_invariant`:
  general invariant moment ratios under the affine permutation shift
  $m'_i = m_{\pi(i)} + i - \pi(i)$.

## Source correspondence

- `PRE2022-ArXiV.tex` (`arXiv:2212.10253v1`):
  - Eq. (8) (lines 232–237 & 452–467): `surfaceDensity`,
    `surfaceDensity_pow_mul_cartanFormNorm`, `surfaceDensity_integral_eq`.
  - Section II.A "Note on intermittency" (lines 240–250) and Figure 1 (`W-d.eps`):
    `shiftVec`, `gleFromDiagCgf`, `cartanMomentGrowthRate`, `cartanMomentGrowthRate_zero`,
    `cartanMomentGrowthRate_neg_dim`, `intermittency_exponent_sign`.
  - Section VI recurrent $(d \to d+1)$ procedure (lines 479–526):
    `liftPerm`, `cyclicInsertPerm`, `fullPermExp`, `recurrent_beta_lt`, `recurrent_beta_at`,
    `recurrent_beta_gt`, `sum_weighted_fullPermExp`, `cyclicInsertPerm_bijective`.
  - Section VI 3D classification (lines 527–539) and Figure 2 (`IntBurn.eps`):
    `threeDimCartanExps`, `threeDim_invariants_classification`, `threeDim_perm_exhaustive`,
    `threeDim_cyclicInsert_tree`.
  - Section VI general moment-ratio invariants (lines 542–554):
    `momentRatioShift`, `gleFromDiagCgf_momentRatioShift_eq`, `asymptotic_moment_ratio_invariant`.
-/

public section

namespace Papers.arxiv_2212_10253

open scoped BigOperators

/-! ### 1. Hypersurface Density Formulation -/

/-- The $k$-dimensional hypersurface density $\sigma_k = s_k^{-1}$ associated with the
deformation matrix $\mathbf{Q}$. -/
@[expose]
noncomputable def surfaceDensity {d k : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hk : k ≤ d) : ℝ :=
  (cartanFormNorm Q hk)⁻¹

/-- Unapplied definitional equation for `surfaceDensity`. -/
theorem surfaceDensity_def {d k : ℕ} (hk : k ≤ d) :
    (fun Q : Matrix (Fin d) (Fin d) ℝ ↦ surfaceDensity Q hk) =
      fun Q ↦ (cartanFormNorm Q hk)⁻¹ :=
  rfl

/-- Applied definitional equation for `surfaceDensity`. -/
@[simp]
theorem surfaceDensity_apply {d k : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hk : k ≤ d) :
    surfaceDensity Q hk = (cartanFormNorm Q hk)⁻¹ :=
  rfl

/-- The hypersurface density $\sigma_k = s_k^{-1}$ is always nonnegative. -/
theorem surfaceDensity_nonneg {d k : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hk : k ≤ d) :
    0 ≤ surfaceDensity Q hk :=
  inv_nonneg.mpr (cartanFormNorm_nonneg Q hk)

/-- The $d$-th power of the hypersurface density equals $s_k^{-d}$. -/
theorem surfaceDensity_pow_eq_zpow {d k : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hk : k ≤ d) :
    (surfaceDensity Q hk) ^ d = (cartanFormNorm Q hk) ^ (-(d : ℤ)) := by
  rw [surfaceDensity_apply, inv_pow, ← zpow_natCast, zpow_neg]

/-- Multiplying $\sigma_k^{d+1}$ by the Jacobian stretch factor $s_k$ recovers
$\sigma_k^d = s_k^{-d}$ whenever $s_k > 0$. -/
theorem surfaceDensity_pow_mul_cartanFormNorm {d k : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    {hk : k ≤ d} (hpos : 0 < cartanFormNorm Q hk) :
    (surfaceDensity Q hk) ^ (d + 1) * cartanFormNorm Q hk =
      (cartanFormNorm Q hk) ^ (-(d : ℤ)) := by
  rw [surfaceDensity_apply, pow_succ, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, inv_pow,
    ← zpow_natCast, zpow_neg]

/-- Equivalent form $\sigma_k^{d+1} s_k = \sigma_k^d$ for $s_k > 0$. -/
theorem surfaceDensity_pow_mul_cartanFormNorm_eq_pow {d k : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    {hk : k ≤ d} (hpos : 0 < cartanFormNorm Q hk) :
    (surfaceDensity Q hk) ^ (d + 1) * cartanFormNorm Q hk = (surfaceDensity Q hk) ^ d := by
  rw [surfaceDensity_pow_mul_cartanFormNorm hpos, surfaceDensity_pow_eq_zpow]

/-- Passing from Lagrangian coordinate integration to the moving hypersurface area element
$dS = s_k\,dx_1\cdots dx_k$ identifies $\int \sigma_k^{d+1}\,dS$ with $\int s_k^{-d}\,d\mathbf{x}$.
-/
theorem surfaceDensity_integral_eq {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {d k : ℕ} (hk : k ≤ d) (Q : α → Matrix (Fin d) (Fin d) ℝ)
    (hpos : ∀ x, 0 < cartanFormNorm (Q x) hk) :
    ∫ x, (surfaceDensity (Q x) hk) ^ (d + 1) * cartanFormNorm (Q x) hk ∂μ =
      ∫ x, (cartanFormNorm (Q x) hk) ^ (-(d : ℤ)) ∂μ := by
  congr 1
  ext x
  exact surfaceDensity_pow_mul_cartanFormNorm (hpos x)

/-- Normalized hypersurface density average $S_0^{-1}\int \sigma_k^{d+1}\,dS$ matching the
ensemble moment $S_0^{-1}\int s_k^{-d}\,d\mathbf{x}$. -/
theorem surfaceDensity_normalized_integral_eq {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) {d k : ℕ} (hk : k ≤ d)
    (Q : α → Matrix (Fin d) (Fin d) ℝ) (S₀ : ℝ)
    (hpos : ∀ x, 0 < cartanFormNorm (Q x) hk) :
    S₀⁻¹ * ∫ x, (surfaceDensity (Q x) hk) ^ (d + 1) * cartanFormNorm (Q x) hk ∂μ =
      S₀⁻¹ * ∫ x, (cartanFormNorm (Q x) hk) ^ (-(d : ℤ)) ∂μ := by
  rw [surfaceDensity_integral_eq μ hk Q hpos]

/-! ### 2. Intermittency Exponent Threshold -/

/-- The isotropic shift vector $\eta_k = \frac{d + 1}{2} - k$ in 0-indexed coordinates
`k : Fin d`. -/
@[expose]
noncomputable def shiftVec (d : ℕ) (k : Fin d) : ℝ :=
  ((d : ℝ) + 1) / 2 - ((k : ℝ) + 1)

/-- Unapplied definitional equation for `shiftVec`. -/
theorem shiftVec_def (d : ℕ) :
    shiftVec d = fun k : Fin d ↦ ((d : ℝ) + 1) / 2 - ((k : ℝ) + 1) :=
  rfl

/-- Applied definitional equation for `shiftVec`. -/
@[simp]
theorem shiftVec_apply (d : ℕ) (k : Fin d) :
    shiftVec d k = ((d : ℝ) + 1) / 2 - ((k : ℝ) + 1) :=
  rfl

/-- Generalized Lyapunov exponent $w_\xi(m) = w_A(m + \eta) - w_A(\eta)$ induced by the
cumulant-generating function $w_A$ of the diagonal velocity gradients in an isotropic flow. -/
@[expose]
noncomputable def gleFromDiagCgf {d : ℕ} (wA : (Fin d → ℝ) → ℝ) (m : Fin d → ℝ) : ℝ :=
  wA (m + shiftVec d) - wA (shiftVec d)

/-- Unapplied definitional equation for `gleFromDiagCgf`. -/
theorem gleFromDiagCgf_def {d : ℕ} (wA : (Fin d → ℝ) → ℝ) :
    gleFromDiagCgf wA = fun m ↦ wA (m + shiftVec d) - wA (shiftVec d) :=
  rfl

/-- Applied definitional equation for `gleFromDiagCgf`. -/
@[simp]
theorem gleFromDiagCgf_apply {d : ℕ} (wA : (Fin d → ℝ) → ℝ) (m : Fin d → ℝ) :
    gleFromDiagCgf wA m = wA (m + shiftVec d) - wA (shiftVec d) :=
  rfl

/-- At $m = 0$, the generalized Lyapunov exponent $w_\xi(0)$ vanishes. -/
theorem gleFromDiagCgf_zero {d : ℕ} (wA : (Fin d → ℝ) → ℝ) :
    gleFromDiagCgf wA 0 = 0 := by
  simp [gleFromDiagCgf]

/-- Exponential growth rate $w_\xi(a, \dots, a, 0, \dots, 0)$ of the single Cartan moment
$\langle s_k^a \rangle = \langle (D_1 \cdots D_k)^a \rangle$. -/
@[expose]
noncomputable def cartanMomentGrowthRate {d : ℕ} (wA : (Fin d → ℝ) → ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  gleFromDiagCgf wA (fun i : Fin d ↦ if i.val < k then a else 0)

/-- Unapplied definitional equation for `cartanMomentGrowthRate`. -/
theorem cartanMomentGrowthRate_def {d : ℕ} (wA : (Fin d → ℝ) → ℝ) (k : ℕ) :
    cartanMomentGrowthRate wA k =
      fun a ↦ gleFromDiagCgf wA (fun i : Fin d ↦ if i.val < k then a else 0) :=
  rfl

/-- Applied definitional equation for `cartanMomentGrowthRate`. -/
@[simp]
theorem cartanMomentGrowthRate_apply {d : ℕ} (wA : (Fin d → ℝ) → ℝ) (k : ℕ) (a : ℝ) :
    cartanMomentGrowthRate wA k a =
      gleFromDiagCgf wA (fun i : Fin d ↦ if i.val < k then a else 0) :=
  rfl

/-- At $a = 0$, the Cartan moment growth rate vanishes. -/
theorem cartanMomentGrowthRate_zero {d : ℕ} (wA : (Fin d → ℝ) → ℝ) (k : ℕ) :
    cartanMomentGrowthRate wA k 0 = 0 := by
  have hzero : (fun i : Fin d ↦ if i.val < k then (0 : ℝ) else 0) = 0 := by
    ext i
    simp
  rw [cartanMomentGrowthRate_apply, hzero, gleFromDiagCgf_zero]

/-- The cyclic block permutation on `Fin d` mapping $\{0, \dots, k-1\}$ to $\{d-k, \dots, d-1\}$
and $\{k, \dots, d-1\}$ to $\{0, \dots, d-k-1\}$. -/
@[expose]
def cyclicBlockSwap {d k : ℕ} (hk : k ≤ d) : Equiv.Perm (Fin d) where
  toFun i :=
    if h : i.val < k then ⟨i.val + d - k, by omega⟩ else ⟨i.val - k, by omega⟩
  invFun j :=
    if h : j.val < d - k then ⟨j.val + k, by omega⟩ else ⟨j.val + k - d, by omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h1 : i.val < k
    · simp only [h1, ↓reduceDIte]
      have h2 : ¬ (i.val + d - k < d - k) := by omega
      simp only [h2, ↓reduceDIte]
      omega
    · simp only [h1, ↓reduceDIte]
      have h2 : i.val - k < d - k := by omega
      simp only [h2, ↓reduceDIte]
      omega
  right_inv j := by
    ext
    dsimp only
    by_cases h1 : j.val < d - k
    · simp only [h1, ↓reduceDIte]
      have h2 : ¬ (j.val + k < k) := by omega
      simp only [h2, ↓reduceDIte]
      omega
    · simp only [h1, ↓reduceDIte]
      have h2 : j.val + k - d < k := by omega
      simp only [h2, ↓reduceDIte]
      omega

/-- At the negative critical exponent $a = -d$, the Cartan moment growth rate vanishes in any
statistically isotropic, incompressible flow ($1 \le k < d$). -/
theorem cartanMomentGrowthRate_neg_dim {d k : ℕ} {wA : (Fin d → ℝ) → ℝ}
    (_hk1 : 1 ≤ k) (hkd : k < d)
    (hwA_symm : ∀ (m : Fin d → ℝ) (π : Equiv.Perm (Fin d)), wA (m ∘ π) = wA m)
    (hwA_incomp : ∀ (m : Fin d → ℝ) (c : ℝ), wA (m + fun _ ↦ c) = wA m) :
    cartanMomentGrowthRate wA k (-(d : ℝ)) = 0 := by
  rw [cartanMomentGrowthRate_apply, gleFromDiagCgf_apply]
  have hshift :
      (fun i : Fin d ↦ if i.val < k then -(d : ℝ) else 0) + shiftVec d + (fun _ ↦ (k : ℝ)) =
        shiftVec d ∘ cyclicBlockSwap hkd.le := by
    ext i
    simp only [Pi.add_apply, shiftVec_apply, Function.comp_apply, cyclicBlockSwap,
      Equiv.coe_fn_mk]
    split_ifs with hi
    · have hsub : ((i.val + d - k : ℕ) : ℝ) = (i.val : ℝ) + (d : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      rw [hsub]
      ring
    · have hsub : ((i.val - k : ℕ) : ℝ) = (i.val : ℝ) - (k : ℝ) :=
        Nat.cast_sub (by omega)
      rw [hsub]
      ring
  calc
    wA ((fun i : Fin d ↦ if i.val < k then -(d : ℝ) else 0) + shiftVec d) - wA (shiftVec d)
        = wA (((fun i : Fin d ↦ if i.val < k then -(d : ℝ) else 0) + shiftVec d) +
            fun _ ↦ (k : ℝ)) - wA (shiftVec d) := by
          rw [hwA_incomp _ (k : ℝ)]
    _ = wA (shiftVec d ∘ cyclicBlockSwap hkd.le) - wA (shiftVec d) := by
          rw [hshift]
    _ = wA (shiftVec d) - wA (shiftVec d) := by
          rw [hwA_symm]
    _ = 0 := sub_self _

/-- Strict convexity of the single-Cartan-norm growth rate
$a \mapsto w_\xi(a, \dots, a, 0, \dots, 0)$ for $1 \le k < d$ when $w_A$ is
translation-invariant along $\mathbf{1}$ (incompressibility) and strictly convex on the
zero-trace hyperplane $\{m \mid \sum_i m_i = 0\}$. -/
theorem strictConvexOn_cartanMomentGrowthRate {d k : ℕ} {wA : (Fin d → ℝ) → ℝ}
    (hk1 : 1 ≤ k) (hkd : k < d)
    (hwA_incomp : ∀ (m : Fin d → ℝ) (c : ℝ), wA (m + fun _ ↦ c) = wA m)
    (hwA_sconv : StrictConvexOn ℝ {m : Fin d → ℝ | ∑ i, m i = 0} wA) :
    StrictConvexOn ℝ Set.univ (fun a ↦ cartanMomentGrowthRate wA k a) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let proj : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun v i ↦ v i - (∑ j : Fin d, v j) / (d : ℝ)
  have hproj_mem : ∀ v : Fin d → ℝ, proj v ∈ {m : Fin d → ℝ | ∑ i, m i = 0} := by
    intro v
    simp only [Set.mem_ofPred_eq, proj, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hd_pos.ne', sub_self]
  have hwA_proj : ∀ v : Fin d → ℝ, wA v = wA (proj v) := by
    intro v
    have hv : v = proj v + fun _ ↦ (∑ j : Fin d, v j) / (d : ℝ) := by
      ext i
      simp [proj]
    calc
      wA v = wA (proj v + fun _ ↦ (∑ j : Fin d, v j) / (d : ℝ)) := by rw [← hv]
      _ = wA (proj v) := hwA_incomp _ _
  let γ : ℝ → (Fin d → ℝ) :=
    fun a ↦ proj ((fun i : Fin d ↦ if i.val < k then a else 0) + shiftVec d)
  have hγ_aff : ∀ {a b t₁ t₂ : ℝ}, t₁ + t₂ = 1 →
      γ (t₁ * a + t₂ * b) = t₁ • γ a + t₂ • γ b := by
    intro a b t₁ t₂ ht
    have ht₂ : t₂ = 1 - t₁ := by linarith
    subst ht₂
    ext i
    simp only [γ, proj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    have hsum_ite :
        (∑ j : Fin d, if j.val < k then t₁ * a + (1 - t₁) * b else (0 : ℝ)) =
          t₁ * (∑ j : Fin d, if j.val < k then a else (0 : ℝ)) +
          (1 - t₁) * (∑ j : Fin d, if j.val < k then b else (0 : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hsum_ite]
    split_ifs <;> ring
  have hγ_inj : Function.Injective γ := by
    intro a b hab
    have h0 := congr_fun hab ⟨0, by omega⟩
    have hk := congr_fun hab ⟨k, hkd⟩
    simp only [γ, proj, Pi.add_apply, Nat.zero_lt_of_ne_zero (by omega : k ≠ 0), ↓reduceIte,
      lt_irrefl] at h0 hk
    linarith
  refine ⟨convex_univ, fun a _ b _ hab t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  have hlt := hwA_sconv.2 (hproj_mem _) (hproj_mem _) (hγ_inj.ne hab) ht₁ ht₂ ht
  rw [← hγ_aff ht, smul_eq_mul, smul_eq_mul] at hlt
  simp only [cartanMomentGrowthRate_apply, gleFromDiagCgf_apply, smul_eq_mul]
  rw [hwA_proj ((fun i : Fin d ↦ if i.val < k then t₁ * a + t₂ * b else 0) + shiftVec d),
    hwA_proj ((fun i : Fin d ↦ if i.val < k then a else 0) + shiftVec d),
    hwA_proj ((fun i : Fin d ↦ if i.val < k then b else 0) + shiftVec d)]
  have hconst : wA (shiftVec d) = t₁ * wA (shiftVec d) + t₂ * wA (shiftVec d) := by
    calc
      wA (shiftVec d) = (t₁ + t₂) * wA (shiftVec d) := by rw [ht, one_mul]
      _ = t₁ * wA (shiftVec d) + t₂ * wA (shiftVec d) := add_mul _ _ _
  linarith

/-- Intermittency exponent threshold theorem (Section II.A and Fig. 1): for $1 \le k < d$,
the Cartan moment $\langle s_k^a \rangle$ decays exponentially for $a \in (-d, 0)$ and grows
exponentially for $a < -d$ and for $a > 0$. -/
theorem intermittency_exponent_sign {d k : ℕ} {wA : (Fin d → ℝ) → ℝ}
    (hk1 : 1 ≤ k) (hkd : k < d)
    (hwA_symm : ∀ (m : Fin d → ℝ) (π : Equiv.Perm (Fin d)), wA (m ∘ π) = wA m)
    (hwA_incomp : ∀ (m : Fin d → ℝ) (c : ℝ), wA (m + fun _ ↦ c) = wA m)
    (hwA_sconv : StrictConvexOn ℝ {m : Fin d → ℝ | ∑ i, m i = 0} wA) :
    (∀ a ∈ Set.Ioo (-(d : ℝ)) 0, cartanMomentGrowthRate wA k a < 0) ∧
    (∀ a < -(d : ℝ), 0 < cartanMomentGrowthRate wA k a) ∧
    (∀ a > 0, 0 < cartanMomentGrowthRate wA k a) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (strictConvexOn_cartanMomentGrowthRate hk1 hkd hwA_incomp hwA_sconv).pos_of_zero_of_neg_root
    hd_pos (cartanMomentGrowthRate_zero wA k)
    (cartanMomentGrowthRate_neg_dim hk1 hkd hwA_symm hwA_incomp)

/-! ### 3. Recurrent $(d \to d+1)$ Procedure -/

/-- Embedding of a permutation $\pi \in S_d$ into $S_{d+1}$ fixing the last element
`Fin.last d` ($\pi(d+1) = d+1$). -/
@[expose]
def liftPerm {d : ℕ} (π : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.lastCases (Fin.last d) (fun i ↦ (π i).castSucc)
  invFun := Fin.lastCases (Fin.last d) (fun i ↦ (π.symm i).castSucc)
  left_inv x := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp
  right_inv x := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp

/-- `liftPerm π` fixes `Fin.last d`. -/
@[simp]
theorem liftPerm_last {d : ℕ} (π : Equiv.Perm (Fin d)) :
    liftPerm π (Fin.last d) = Fin.last d := by
  simp [liftPerm]

/-- On `i.castSucc`, `liftPerm π` acts by `(π i).castSucc`. -/
@[simp]
theorem liftPerm_castSucc {d : ℕ} (π : Equiv.Perm (Fin d)) (i : Fin d) :
    liftPerm π i.castSucc = (π i).castSucc := by
  simp [liftPerm]

/-- Cyclic right-shift permutation on `Fin (d + 1)` moving `i` to `Fin.last d`. -/
@[expose]
def cyclicShiftRight (d : ℕ) (i : Fin (d + 1)) : Equiv.Perm (Fin (d + 1)) where
  toFun k :=
    if h1 : k.val < i.val then ⟨k.val + d - i.val, by omega⟩
    else if h2 : k.val = i.val then Fin.last d
    else ⟨k.val - i.val - 1, by omega⟩
  invFun k :=
    if h : k.val + i.val + 1 < d + 1 then ⟨k.val + i.val + 1, h⟩
    else ⟨k.val + i.val - d, by omega⟩
  left_inv k := by
    ext
    dsimp only
    by_cases h1 : k.val < i.val
    · simp only [h1, ↓reduceDIte]
      have h2 : ¬ ((k.val + d - i.val) + i.val + 1 < d + 1) := by omega
      simp only [h2, ↓reduceDIte]
      omega
    · by_cases h2 : k.val = i.val
      · simp only [h2, lt_irrefl, ↓reduceDIte, Fin.val_last]
        have h3 : ¬ (d + i.val + 1 < d + 1) := by omega
        simp only [h3, ↓reduceDIte]
        omega
      · simp only [h1, h2, ↓reduceDIte]
        have h3 : (k.val - i.val - 1) + i.val + 1 < d + 1 := by omega
        simp only [h3, ↓reduceDIte]
        omega
  right_inv k := by
    ext
    dsimp only
    by_cases h1 : k.val + i.val + 1 < d + 1
    · simp only [h1, ↓reduceDIte]
      have h2 : ¬ (k.val + i.val + 1 < i.val) := by omega
      have h3 : k.val + i.val + 1 ≠ i.val := by omega
      simp only [h2, h3, ↓reduceDIte]
      omega
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : k.val + i.val - d < i.val
      · simp only [h2, ↓reduceDIte]
        omega
      · have h3 : k.val + i.val - d = i.val := by omega
        simp only [h3, lt_irrefl, ↓reduceDIte, Fin.val_last]
        omega

/-- Cyclic insertion of `Fin.last d` at position `i : Fin (d + 1)` in `liftPerm π`, matching the
shifted permutation $\tilde{\pi}$ in Section VI. -/
@[expose]
def cyclicInsertPerm {d : ℕ} (π : Equiv.Perm (Fin d)) (i : Fin (d + 1)) :
    Equiv.Perm (Fin (d + 1)) :=
  (cyclicShiftRight d i).trans (liftPerm π)

/-- Definitional equation for `cyclicInsertPerm`. -/
theorem cyclicInsertPerm_def {d : ℕ} (π : Equiv.Perm (Fin d)) (i : Fin (d + 1)) :
    cyclicInsertPerm π i = (cyclicShiftRight d i).trans (liftPerm π) :=
  rfl

/-- At the insertion position `i`, `cyclicInsertPerm π i` takes the value `Fin.last d`. -/
@[simp]
theorem cyclicInsertPerm_self {d : ℕ} (π : Equiv.Perm (Fin d)) (i : Fin (d + 1)) :
    cyclicInsertPerm π i i = Fin.last d := by
  simp [cyclicInsertPerm, cyclicShiftRight]

/-- For `k.val < i.val`, `cyclicInsertPerm π i k = (π ⟨k.val + d - i.val, _⟩).castSucc`. -/
theorem cyclicInsertPerm_of_lt {d : ℕ} (π : Equiv.Perm (Fin d)) {i k : Fin (d + 1)}
    (hk : k.val < i.val) :
    cyclicInsertPerm π i k = (π ⟨k.val + d - i.val, by omega⟩).castSucc := by
  have h1 : cyclicShiftRight d i k = (⟨k.val + d - i.val, by omega⟩ : Fin d).castSucc := by
    simp only [cyclicShiftRight, Equiv.coe_fn_mk, hk, ↓reduceDIte]
    rfl
  rw [cyclicInsertPerm_def, Equiv.trans_apply, h1, liftPerm_castSucc]

/-- For `i.val < k.val`, `cyclicInsertPerm π i k = (π ⟨k.val - i.val - 1, _⟩).castSucc`. -/
theorem cyclicInsertPerm_of_gt {d : ℕ} (π : Equiv.Perm (Fin d)) {i k : Fin (d + 1)}
    (hk : i.val < k.val) :
    cyclicInsertPerm π i k = (π ⟨k.val - i.val - 1, by omega⟩).castSucc := by
  have h1 : cyclicShiftRight d i k = (⟨k.val - i.val - 1, by omega⟩ : Fin d).castSucc := by
    simp only [cyclicShiftRight, Equiv.coe_fn_mk]
    rw [dite_eq_right (fun hlt ↦ absurd hlt (by omega)),
      dite_eq_right (fun heq ↦ absurd heq (by omega))]
    rfl
  rw [cyclicInsertPerm_def, Equiv.trans_apply, h1, liftPerm_castSucc]

/-- The full Cartan exponent tuple $(\alpha_1, \dots, \alpha_d)$ including the top volume exponent
$\alpha_d = d - \pi(d)$ in 1-indexed notation. -/
@[expose]
def fullPermExp {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d) : ℤ :=
  if h : k.val + 1 < d then (π ⟨k.val + 1, h⟩ : ℤ) - (π k : ℤ) - 1
  else (d : ℤ) - 1 - (π k : ℤ)

/-- Definitional equation for `fullPermExp`. -/
theorem fullPermExp_def {d : ℕ} (π : Equiv.Perm (Fin d)) :
    fullPermExp π = fun k : Fin d ↦
      if h : k.val + 1 < d then (π ⟨k.val + 1, h⟩ : ℤ) - (π k : ℤ) - 1
      else (d : ℤ) - 1 - (π k : ℤ) :=
  rfl

/-- Interior case (`k.val + 1 < d`) of `fullPermExp`. -/
theorem fullPermExp_of_lt {d : ℕ} (π : Equiv.Perm (Fin d)) {k : Fin d} (h : k.val + 1 < d) :
    fullPermExp π k = (π ⟨k.val + 1, h⟩ : ℤ) - (π k : ℤ) - 1 := by
  simp only [fullPermExp, h, ↓reduceDIte]

/-- Boundary case (`k.val + 1 = d`) of `fullPermExp`. -/
theorem fullPermExp_last {d : ℕ} (π : Equiv.Perm (Fin d)) {k : Fin d} (h : k.val + 1 = d) :
    fullPermExp π k = (d : ℤ) - 1 - (π k : ℤ) :=
  dite_eq_right fun hlt ↦ absurd h (by omega)

/-- Uniform expression for `fullPermExp` via `liftPerm`. -/
theorem fullPermExp_eq_liftPerm {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d) :
    fullPermExp π k =
      (liftPerm π ⟨k.val + 1, by omega⟩ : ℤ) - (liftPerm π k.castSucc : ℤ) - 1 := by
  rw [fullPermExp]
  split_ifs with h
  · have hsucc : (⟨k.val + 1, by omega⟩ : Fin (d + 1)) = (⟨k.val + 1, h⟩ : Fin d).castSucc :=
      rfl
    rw [hsucc, liftPerm_castSucc, liftPerm_castSucc]
    rfl
  · have hlast : (⟨k.val + 1, by omega⟩ : Fin (d + 1)) = Fin.last d := by
      ext
      simp only [Fin.val_last]
      omega
    rw [hlast, liftPerm_last, liftPerm_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    ring

/-- Recurrence relation for $\beta_k$ when $k < i$ (Section VI, Eq. on line 510). -/
theorem recurrent_beta_lt {d : ℕ} (π : Equiv.Perm (Fin d)) (i : Fin (d + 1)) (k : Fin d)
    (hk : k.val < i.val) :
    fullPermExp (cyclicInsertPerm π i) k.castSucc =
      fullPermExp π ⟨k.val + d - i.val, by omega⟩ := by
  have hk1 : k.castSucc.val + 1 < d + 1 := by simp only [Fin.val_castSucc]; omega
  have hk' : k.castSucc.val < i.val := by simpa using hk
  rw [fullPermExp_of_lt _ hk1, cyclicInsertPerm_of_lt π hk']
  have hcast : (⟨k.castSucc.val + 1, hk1⟩ : Fin (d + 1)) = ⟨k.val + 1, by omega⟩ := rfl
  rw [hcast]
  by_cases hstep : k.val + 1 < i.val
  · have hstep' : (⟨k.val + 1, by omega⟩ : Fin (d + 1)).val < i.val := hstep
    rw [cyclicInsertPerm_of_lt π hstep',
      fullPermExp_of_lt π (by omega : k.val + d - i.val + 1 < d)]
    have hidx :
        (⟨k.val + d - i.val + 1, by omega⟩ : Fin d) = ⟨k.val + 1 + d - i.val, by omega⟩ := by
      ext
      dsimp only
      omega
    rw [hidx]
    rfl
  · have heq : (⟨k.val + 1, by omega⟩ : Fin (d + 1)) = i := by
      ext
      dsimp only
      omega
    rw [heq, cyclicInsertPerm_self, fullPermExp_last π (by omega : k.val + d - i.val + 1 = d)]
    simp only [Fin.val_last, Fin.val_castSucc]
    ring

/-- Telescoping sum of the full exponent tuple: $\sum_{j=1}^d \alpha_j = -\pi(0)$ (in 0-indexed
notation). -/
theorem sum_fullPermExp {d : ℕ} [NeZero d] (π : Equiv.Perm (Fin d)) :
    ∑ j : Fin d, fullPermExp π j = - (π ⟨0, NeZero.pos d⟩ : ℤ) := by
  have haux : ∀ m : ℕ, (hm : m ≤ d) →
      ∑ j : Fin m, fullPermExp π ⟨j.val, by omega⟩ =
        (liftPerm π ⟨m, by omega⟩ : ℤ) - (liftPerm π ⟨0, by omega⟩ : ℤ) - (m : ℤ) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have hcast :
          (∑ i : Fin m, fullPermExp π ⟨i.castSucc.val, by omega⟩) =
            ∑ i : Fin m, fullPermExp π ⟨i.val, by omega⟩ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rfl
      rw [hcast, ih (by omega), fullPermExp_eq_liftPerm]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      have hstep : (⟨m, by omega⟩ : Fin d).castSucc = ⟨m, by omega⟩ := rfl
      rw [hstep]
      push_cast
      ring
  have hfinal := haux d (le_refl d)
  have hsum : (∑ j : Fin d, fullPermExp π ⟨j.val, by omega⟩) = ∑ j : Fin d, fullPermExp π j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rfl
  rw [hsum] at hfinal
  have hlast : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d := rfl
  have hzero : (⟨0, by omega⟩ : Fin (d + 1)) = (⟨0, NeZero.pos d⟩ : Fin d).castSucc := rfl
  rw [hlast, liftPerm_last, hzero, liftPerm_castSucc] at hfinal
  simp only [Fin.val_last, Fin.val_castSucc] at hfinal
  linarith

/-- Recurrence relation at the insertion index $k = i$:
$\beta_i = \pi(1) - (d + 1) - 1 = -\sum_{j=1}^d \alpha_j - (d + 1)$ (line 514). -/
theorem recurrent_beta_at {d : ℕ} (π : Equiv.Perm (Fin d)) (i : Fin d) :
    fullPermExp (cyclicInsertPerm π i.castSucc) i.castSucc =
      (π ⟨0, i.pos⟩ : ℤ) - ((d : ℤ) + 1) ∧
    fullPermExp (cyclicInsertPerm π i.castSucc) i.castSucc =
      - (∑ j : Fin d, fullPermExp π j) - ((d : ℤ) + 1) := by
  have hd_pos : 0 < d := i.pos
  have hne : NeZero d := ⟨hd_pos.ne'⟩
  have hk1 : i.castSucc.val + 1 < d + 1 := by simp only [Fin.val_castSucc]; omega
  have hmain :
      fullPermExp (cyclicInsertPerm π i.castSucc) i.castSucc =
        (π ⟨0, hd_pos⟩ : ℤ) - ((d : ℤ) + 1) := by
    rw [fullPermExp_of_lt _ hk1, cyclicInsertPerm_self]
    have hgt : i.castSucc.val < (⟨i.castSucc.val + 1, hk1⟩ : Fin (d + 1)).val := by
      simp only [Fin.val_castSucc]; omega
    rw [cyclicInsertPerm_of_gt π hgt]
    have hidx : (⟨(⟨i.castSucc.val + 1, hk1⟩ : Fin (d + 1)).val - i.castSucc.val - 1,
        by omega⟩ : Fin d) = ⟨0, hd_pos⟩ := by
      ext
      simp only [Fin.val_castSucc]; omega
    rw [hidx]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring
  refine ⟨hmain, ?_⟩
  rw [hmain, sum_fullPermExp π]
  ring

/-- Recurrence relation for $\beta_k$ when $i < k \le d$ (line 510). -/
theorem recurrent_beta_gt {d : ℕ} (π : Equiv.Perm (Fin d)) (i : Fin (d + 1)) (k : Fin d)
    (hik : i.val < k.val) :
    fullPermExp (cyclicInsertPerm π i) k.castSucc =
      fullPermExp π ⟨k.val - i.val - 1, by omega⟩ := by
  have hk1 : k.castSucc.val + 1 < d + 1 := by simp only [Fin.val_castSucc]; omega
  rw [fullPermExp_of_lt _ hk1]
  have hik' : i.val < k.castSucc.val := by simpa using hik
  have hgt : i.val < (⟨k.castSucc.val + 1, hk1⟩ : Fin (d + 1)).val := by simp; omega
  rw [cyclicInsertPerm_of_gt π hik', cyclicInsertPerm_of_gt π hgt,
    fullPermExp_of_lt π (by omega : k.val - i.val - 1 + 1 < d)]
  have hidx1 : (⟨k.castSucc.val - i.val - 1, by omega⟩ : Fin d) = ⟨k.val - i.val - 1, by omega⟩ :=
    rfl
  have hidx2 :
      (⟨(⟨k.castSucc.val + 1, hk1⟩ : Fin (d + 1)).val - i.val - 1, by omega⟩ : Fin d) =
        ⟨k.val - i.val - 1 + 1, by omega⟩ := by
    ext
    dsimp only [Fin.val_castSucc]
    omega
  rw [hidx1, hidx2]
  rfl

/-- Linear conservation law $\sum_{k=1}^d k\alpha_k = 0$ for every permutation $\pi \in S_d$
(line 524). -/
theorem sum_weighted_fullPermExp {d : ℕ} (π : Equiv.Perm (Fin d)) :
    ∑ k : Fin d, ((k : ℤ) + 1) * fullPermExp π k = 0 := by
  have haux : ∀ m : ℕ, (hm : m ≤ d) →
      (∑ k : Fin m, ((k : ℤ) + 1) * fullPermExp π ⟨k.val, by omega⟩) +
        (∑ k : Fin m, (liftPerm π ⟨k.val, by omega⟩ : ℤ)) =
      (m : ℤ) * (liftPerm π ⟨m, by omega⟩ : ℤ) -
        ∑ k : Fin m, ((k : ℤ) + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        fullPermExp_eq_liftPerm]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      have hstep : (⟨m, by omega⟩ : Fin d).castSucc = ⟨m, by omega⟩ := rfl
      rw [hstep]
      have hih := ih (by omega)
      push_cast at hih ⊢
      linarith
  have hfinal := haux d (le_refl d)
  have hsum1 :
      (∑ k : Fin d, ((k : ℤ) + 1) * fullPermExp π ⟨k.val, by omega⟩) =
        ∑ k : Fin d, ((k : ℤ) + 1) * fullPermExp π k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rfl
  have hsum2 :
      (∑ k : Fin d, (liftPerm π ⟨k.val, by omega⟩ : ℤ)) = ∑ k : Fin d, (π k : ℤ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (⟨k.val, by omega⟩ : Fin (d + 1)) = k.castSucc := rfl
    rw [hk, liftPerm_castSucc, Fin.val_castSucc]
  have hperm_sum : ∑ k : Fin d, (π k : ℤ) = ∑ k : Fin d, (k : ℤ) :=
    Equiv.sum_comp π (fun k : Fin d ↦ (k : ℤ))
  have hlast : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d := rfl
  rw [hsum1, hsum2, hperm_sum, hlast, liftPerm_last, Fin.val_last] at hfinal
  have hdiff : ∀ n : ℕ,
      (∑ k : Fin n, (k : ℤ)) + (∑ k : Fin n, ((k : ℤ) + 1)) = (n : ℤ) * (n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      push_cast
      have hsq : ((n : ℤ) + 1) * ((n : ℤ) + 1) = (n : ℤ) * (n : ℤ) + 2 * (n : ℤ) + 1 := by ring
      linarith
  linarith [hdiff d]

/-- Completeness and uniqueness of the dimensional recursion: every permutation in $S_{d+1}$
arises uniquely as `cyclicInsertPerm π i` for a pair `(π, i) : Perm (Fin d) × Fin (d + 1)`. -/
theorem cyclicInsertPerm_bijective (d : ℕ) :
    Function.Bijective (fun p : Equiv.Perm (Fin d) × Fin (d + 1) ↦ cyclicInsertPerm p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨π₁, i₁⟩ ⟨π₂, i₂⟩ h
    dsimp only at h
    have hi : i₁ = i₂ := by
      have heval := DFunLike.congr_fun h i₁
      rw [cyclicInsertPerm_self, cyclicInsertPerm_def, Equiv.trans_apply] at heval
      have hshift : cyclicShiftRight d i₂ i₁ = Fin.last d := by
        apply (liftPerm π₂).injective
        rw [liftPerm_last]
        exact heval.symm
      apply (cyclicShiftRight d i₂).injective
      rw [hshift]
      simp [cyclicShiftRight]
    subst hi
    have hlift : liftPerm π₁ = liftPerm π₂ := by
      ext x
      have heval := DFunLike.congr_fun h ((cyclicShiftRight d i₁).symm x)
      simp only [cyclicInsertPerm_def, Equiv.trans_apply, Equiv.apply_symm_apply] at heval
      exact congrArg Fin.val heval
    have hπ : π₁ = π₂ := by
      ext j
      have hj := DFunLike.congr_fun hlift j.castSucc
      simp only [liftPerm_castSucc] at hj
      exact congrArg Fin.val (Fin.castSucc_inj.mp hj)
    exact Prod.ext hπ rfl
  · simp [Fintype.card_perm, Nat.factorial_succ, mul_comm]

/-! ### 4. Explicit Classification in Three Dimensions -/

/-- The pair $(\alpha_1, \alpha_2)$ of Cartan exponents for $s_1 = l$ and $s_2 = S$ in $d = 3$. -/
@[expose]
def threeDimCartanExps (π : Equiv.Perm (Fin 3)) : ℤ × ℤ :=
  (fullPermExp π 0, fullPermExp π 1)

/-- Explicit 3D classification of all $3! = 6$ permutations and their $(l, S)$ Cartan invariants
(Section VI, lines 527–539, and Figure 2 `IntBurn.eps`). -/
theorem threeDim_invariants_classification :
    threeDimCartanExps (1 : Equiv.Perm (Fin 3)) = (0, 0) ∧
    threeDimCartanExps (c[0, 1, 2] : Equiv.Perm (Fin 3)) = (0, -3) ∧
    threeDimCartanExps (c[0, 2, 1] : Equiv.Perm (Fin 3)) = (-3, 0) ∧
    threeDimCartanExps (Equiv.swap (0 : Fin 3) 1) = (-2, 1) ∧
    threeDimCartanExps (Equiv.swap (0 : Fin 3) 2) = (-2, -2) ∧
    threeDimCartanExps (Equiv.swap (1 : Fin 3) 2) = (1, -2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Exhaustiveness of the 6 listed permutations in $S_3$. -/
theorem threeDim_perm_exhaustive (π : Equiv.Perm (Fin 3)) :
    π = 1 ∨ π = c[0, 1, 2] ∨ π = c[0, 2, 1] ∨
    π = Equiv.swap 0 1 ∨ π = Equiv.swap 0 2 ∨ π = Equiv.swap 1 2 := by
  revert π
  decide

/-- Explicit cyclic-insertion derivation tree from $d = 2$ to $d = 3$ (Figure 2 `IntBurn.eps`). -/
theorem threeDim_cyclicInsert_tree :
    cyclicInsertPerm (1 : Equiv.Perm (Fin 2)) 2 = (1 : Equiv.Perm (Fin 3)) ∧
    cyclicInsertPerm (1 : Equiv.Perm (Fin 2)) 1 = (c[0, 1, 2] : Equiv.Perm (Fin 3)) ∧
    cyclicInsertPerm (1 : Equiv.Perm (Fin 2)) 0 = (c[0, 2, 1] : Equiv.Perm (Fin 3)) ∧
    cyclicInsertPerm (Equiv.swap (0 : Fin 2) 1) 2 = Equiv.swap (0 : Fin 3) 1 ∧
    cyclicInsertPerm (Equiv.swap (0 : Fin 2) 1) 0 = Equiv.swap (0 : Fin 3) 2 ∧
    cyclicInsertPerm (Equiv.swap (0 : Fin 2) 1) 1 = Equiv.swap (1 : Fin 3) 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### 5. General Moment-Ratio Invariants -/

/-- The affine permutation shift $m'_i = m_{\pi(i)} + i - \pi(i)$ generating invariants formed by
ratios of two moments (Section VI, Eq. on line 553). -/
@[expose]
def momentRatioShift {d : ℕ} (π : Equiv.Perm (Fin d)) (m : Fin d → ℝ) (i : Fin d) : ℝ :=
  m (π i) + (i : ℝ) - (π i : ℝ)

/-- Unapplied definitional equation for `momentRatioShift`. -/
theorem momentRatioShift_def {d : ℕ} (π : Equiv.Perm (Fin d)) (m : Fin d → ℝ) :
    momentRatioShift π m = fun i : Fin d ↦ m (π i) + (i : ℝ) - (π i : ℝ) :=
  rfl

/-- Applied definitional equation for `momentRatioShift`. -/
@[simp]
theorem momentRatioShift_apply {d : ℕ} (π : Equiv.Perm (Fin d)) (m : Fin d → ℝ) (i : Fin d) :
    momentRatioShift π m i = m (π i) + (i : ℝ) - (π i : ℝ) :=
  rfl

/-- Adding the isotropic shift vector $\eta$ turns `momentRatioShift π m` into the permuted sum
$(m + \eta) \circ \pi$. -/
theorem momentRatioShift_add_shiftVec {d : ℕ} (π : Equiv.Perm (Fin d)) (m : Fin d → ℝ) :
    momentRatioShift π m + shiftVec d = (m + shiftVec d) ∘ π := by
  ext i
  simp only [Pi.add_apply, momentRatioShift_apply, shiftVec_apply, Function.comp_apply]
  ring

/-- Invariance of the generalized Lyapunov exponent $w_\xi(m') = w_\xi(m)$ under
$m'_i = m_{\pi(i)} + i - \pi(i)$ for any permutation $\pi \in S_d$ (line 546). -/
theorem gleFromDiagCgf_momentRatioShift_eq {d : ℕ} {wA : (Fin d → ℝ) → ℝ}
    (hwA_symm : ∀ (v : Fin d → ℝ) (σ : Equiv.Perm (Fin d)), wA (v ∘ σ) = wA v)
    (π : Equiv.Perm (Fin d)) (m : Fin d → ℝ) :
    gleFromDiagCgf wA (momentRatioShift π m) = gleFromDiagCgf wA m := by
  simp only [gleFromDiagCgf_apply]
  rw [momentRatioShift_add_shiftVec π m, hwA_symm (m + shiftVec d) π]

/-- Asymptotic moment-ratio invariance (lines 547–554): if $M_1(t)$ and $M_2(t)$ grow with
generalized Lyapunov exponents $w_\xi(m')$ and $w_\xi(m)$ where $m'_i = m_{\pi(i)} + i - \pi(i)$,
then $t^{-1}\ln(M_1(t)/M_2(t)) \to 0$ as $t \to \infty$. -/
theorem asymptotic_moment_ratio_invariant {d : ℕ} {wA : (Fin d → ℝ) → ℝ}
    (hwA_symm : ∀ (v : Fin d → ℝ) (σ : Equiv.Perm (Fin d)), wA (v ∘ σ) = wA v)
    (π : Equiv.Perm (Fin d)) (m : Fin d → ℝ) (M1 M2 : ℝ → ℝ)
    (hM1 : Filter.Tendsto (fun t ↦ t⁻¹ * Real.log (M1 t)) Filter.atTop
      (nhds (gleFromDiagCgf wA (momentRatioShift π m))))
    (hM2 : Filter.Tendsto (fun t ↦ t⁻¹ * Real.log (M2 t)) Filter.atTop
      (nhds (gleFromDiagCgf wA m)))
    (hM1_pos : ∀ᶠ t in Filter.atTop, 0 < M1 t)
    (hM2_pos : ∀ᶠ t in Filter.atTop, 0 < M2 t) :
    Filter.Tendsto (fun t ↦ t⁻¹ * Real.log (M1 t / M2 t)) Filter.atTop (nhds 0) := by
  rw [gleFromDiagCgf_momentRatioShift_eq hwA_symm π m] at hM1
  have hsub := hM1.sub hM2
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [hM1_pos, hM2_pos] with t ht1 ht2
  rw [Real.log_div ht1.ne' ht2.ne', mul_sub]

/-- Decomposition of the Cartan exponent difference $m'_k - m'_{k+1}$ for
$m'_i = m_{\pi(i)} + i - \pi(i)$ into the permuted exponent difference plus the universal
permutation exponent $\pi(k+1) - \pi(k) - 1$ (line 551). -/
theorem momentRatioShift_sub_succ {d : ℕ} (π : Equiv.Perm (Fin d)) (m : Fin d → ℝ)
    {k : Fin d} (hk : k.val + 1 < d) :
    momentRatioShift π m k - momentRatioShift π m ⟨k.val + 1, hk⟩ =
      (m (π k) - m (π ⟨k.val + 1, hk⟩)) +
        ((π ⟨k.val + 1, hk⟩ : ℝ) - (π k : ℝ) - 1) := by
  simp only [momentRatioShift_apply]
  push_cast
  ring

end Papers.arxiv_2212_10253
