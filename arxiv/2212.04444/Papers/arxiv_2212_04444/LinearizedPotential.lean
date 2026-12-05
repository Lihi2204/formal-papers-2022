module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radel Ben Av, Xuemei Chen, Assaf
   Goldberger, Shujie Kang, Kasso A. Okoudjou, "Phase transitions for the minimizers of the
   $p^{th}$ frame potentials in $\mathbb{R}^2$", arXiv:2212.04444v1,
   https://arxiv.org/abs/2212.04444. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Image
public import Papers.arxiv_2212_04444.TrigBasic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linearized Potential, Grid Shifting, and Case I Bounds

Formalization of $W_p(\theta) = |\cos\theta|^p$, the linearized kernel $V(\theta)$, the
potential $F_V(\Theta)$, Proposition 2.1 (`prop:54`) and Remark 2.2 via $(\pi / 2)$-coset
shifting, the crossing angle $\theta_p$ (`fig:VW`), and the Case I bounds from Section 2
(`sec2`) of `arXiv:2212.04444v1` (compiled source `pfptential221117.tex`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04444.modPi`, `Papers.arxiv_2212_04444.Wp`,
  `Papers.arxiv_2212_04444.Vkern`: canonical modulo-$\pi$ representative in $[0, \pi)$, the
  angular $p$-frame kernel $W_p(\theta) = |\cos\theta|^p$, and the $\pi$-periodic linearized
  kernel $V(\theta)$.
* `Papers.arxiv_2212_04444.FV`, `Papers.arxiv_2212_04444.thetaPerp`,
  `Papers.arxiv_2212_04444.prop_54_FV_ge`, `Papers.arxiv_2212_04444.prop_54_isMin`,
  `Papers.arxiv_2212_04444.thetaPerpPerturb`, `Papers.arxiv_2212_04444.remark_FV_nonunique`:
  the linearized potential $F_V$, global optimality of $\Theta_N^\perp$ for odd $N$, and
  non-uniqueness along the one-parameter perturbation family.
* `Papers.arxiv_2212_04444.thetaP`, `Papers.arxiv_2212_04444.Vkern_lt_Wp_pCrit`,
  `Papers.arxiv_2212_04444.Vkern_le_Wp_pCrit`, `Papers.arxiv_2212_04444.Wp_pCrit_lt_Vkern`,
  `Papers.arxiv_2212_04444.thetaP_pCrit`, `Papers.arxiv_2212_04444.pi_div_three_lt_thetaP`:
  comparison of $V$ and $W_p$ and evaluation of the crossing angle $\theta_p$.
* `Papers.arxiv_2212_04444.IsCaseOneAngles`, `Papers.arxiv_2212_04444.caseOne_sum_Wp_ge`,
  `Papers.arxiv_2212_04444.caseOne_sum_Wp_gt_of_lt_pCrit`,
  `Papers.arxiv_2212_04444.caseOne_sum_Wp_pCrit_gt_of_ge_five`,
  `Papers.arxiv_2212_04444.caseOne_sum_Wp_gt_of_ge_five`,
  `Papers.arxiv_2212_04444.caseOne_sum_Wp_eq_iff_N3`: Case I lower bound, strictness for
  $p < p_{\mathrm{crit}}$ or odd $N \ge 5$, and $(N, p) = (3, p_{\mathrm{crit}})$ equality
  characterization.

## Source correspondence

* Section 2 Equations `\label{equ:W}` and `\label{equ:V}`: `modPi`, `Wp`,
  `Vkern`, `FV`.
* Figure `\label{fig:VW}` and preceding convexity comparison: `thetaP`, `Vkern_lt_Wp_pCrit`,
  `Vkern_le_Wp_pCrit`, `Wp_pCrit_lt_Vkern`, `thetaP_pCrit`, `pi_div_three_lt_thetaP`.
* Proposition `\label{prop:54}` and subsequent Remark: `thetaPerp`, `FV_thetaPerp_odd`,
  `FV_thetaPerp_even`, `prop_54_FV_ge`, `prop_54_isMin`, `thetaPerpPerturb`,
  `remark_FV_nonunique`.
* Case I in the proof of Theorem `\label{thm:main}`: `IsCaseOneAngles`, `caseOne_sum_Wp_ge`,
  `caseOne_sum_Wp_gt_of_lt_pCrit`, `caseOne_sum_Wp_pCrit_gt_of_ge_five`,
  `caseOne_sum_Wp_gt_of_ge_five`, `caseOne_sum_Wp_eq_iff_N3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_04444

/-! ### Modulo-$\pi$ reduction and angular kernels `Wp` and `Vkern` -/

private lemma modPeriod_mem_Ico {T : ℝ} (hT : 0 < T) (x : ℝ) :
    x - T * (⌊x / T⌋ : ℝ) ∈ Set.Ico 0 T :=
  ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (x / T))],
   by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T))]⟩

private lemma modPeriod_eq_self {T x : ℝ} (hT : 0 < T) (hx : x ∈ Set.Ico 0 T) :
    x - T * (⌊x / T⌋ : ℝ) = x := by
  have hfl : ⌊x / T⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by simpa using div_nonneg hx.1 hT.le, by simpa using (div_lt_one hT).mpr hx.2⟩
  simp [hfl]

private lemma modPeriod_add_int_mul {T : ℝ} (hT : T ≠ 0) (x : ℝ) (k : ℤ) :
    (x + k * T) - T * (⌊(x + k * T) / T⌋ : ℝ) = x - T * (⌊x / T⌋ : ℝ) := by
  rw [show (x + (k : ℝ) * T) / T = x / T + k by field_simp, Int.floor_add_intCast]; push_cast
  ring

/-- Canonical representative of $\theta \bmod \pi$ in $[0, \pi)$. -/
noncomputable def modPi (θ : ℝ) : ℝ := θ - Real.pi * (⌊θ / Real.pi⌋ : ℝ)
/-- Definitional expansion of `modPi`. -/
theorem modPi_def (θ : ℝ) : modPi θ = θ - Real.pi * (⌊θ / Real.pi⌋ : ℝ) := by rfl
/-- For every $\theta \in \mathbb{R}$, `modPi θ` lies in $[0, \pi)$. -/
theorem modPi_mem_Ico (θ : ℝ) : modPi θ ∈ Set.Ico 0 Real.pi := modPeriod_mem_Ico Real.pi_pos θ
/-- On $[0, \pi)$, `modPi` is the identity. -/
theorem modPi_eq_self {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi) : modPi θ = θ :=
  modPeriod_eq_self Real.pi_pos hθ
/-- Invariance of `modPi` under integer multiples of $\pi$. -/
theorem modPi_add_int_mul_pi (θ : ℝ) (k : ℤ) : modPi (θ + k * Real.pi) = modPi θ :=
  modPeriod_add_int_mul Real.pi_ne_zero θ k
/-- Periodicity of `modPi` with period $\pi$. -/
theorem modPi_periodic_pi (θ : ℝ) : modPi (θ + Real.pi) = modPi θ := by
  simpa using modPi_add_int_mul_pi θ 1
/-- Value of `modPi` at $0$. -/
@[simp] theorem modPi_zero : modPi 0 = 0 := modPi_eq_self ⟨le_rfl, Real.pi_pos⟩
/-- Value of `modPi` at $\pi$. -/
@[simp] theorem modPi_pi : modPi Real.pi = 0 := by simpa using modPi_periodic_pi 0
/-- Idempotence of `modPi`. -/
@[simp] theorem modPi_modPi (θ : ℝ) : modPi (modPi θ) = modPi θ := modPi_eq_self (modPi_mem_Ico θ)
/-- Decomposition $\theta = \mathrm{modPi}(\theta) + \lfloor \theta / \pi \rfloor \pi$. -/
theorem eq_modPi_add_floor_mul_pi (θ : ℝ) : θ = modPi θ + (⌊θ / Real.pi⌋ : ℝ) * Real.pi := by
  rw [modPi_def]; ring

/-- The angular $p$-frame kernel $W_p(\theta) = |\cos\theta|^p$. -/
noncomputable def Wp (p θ : ℝ) : ℝ := |Real.cos θ| ^ p
/-- Definitional expansion of `Wp`. -/
theorem Wp_def (p θ : ℝ) : Wp p θ = |Real.cos θ| ^ p := by rfl
/-- Nonnegativity of `Wp`. -/
theorem Wp_nonneg (p θ : ℝ) : 0 ≤ Wp p θ := Real.rpow_nonneg (abs_nonneg _) p
/-- Value of `Wp` at $\theta = 0$. -/
@[simp] theorem Wp_zero (p : ℝ) : Wp p 0 = 1 := by simp [Wp_def]
/-- Value of `Wp` at $\theta = \pi / 2$ for $p > 0$. -/
theorem Wp_pi_div_two {p : ℝ} (hp : 0 < p) : Wp p (Real.pi / 2) = 0 := by
  rw [Wp_def, Real.cos_pi_div_two, abs_zero, Real.zero_rpow hp.ne']
/-- Value of `Wp` at $\theta = \pi$. -/
@[simp] theorem Wp_pi (p : ℝ) : Wp p Real.pi = 1 := by simp [Wp_def]
/-- Periodicity of `Wp` with period $\pi$. -/
theorem Wp_periodic_pi (p θ : ℝ) : Wp p (θ + Real.pi) = Wp p θ := by simp [Wp_def]
/-- Invariance of `Wp` under integer multiples of $\pi$. -/
theorem Wp_int_mul_pi (p θ : ℝ) (k : ℤ) : Wp p (θ + k * Real.pi) = Wp p θ := by
  simp [Wp_def, Real.cos_add_int_mul_pi, abs_mul]
/-- Invariance of `Wp` under `modPi`. -/
@[simp] theorem Wp_modPi (p θ : ℝ) : Wp p (modPi θ) = Wp p θ := by
  conv_rhs => rw [eq_modPi_add_floor_mul_pi θ]
  exact (Wp_int_mul_pi p (modPi θ) _).symm
/-- Evenness of `Wp`. -/
theorem Wp_neg (p θ : ℝ) : Wp p (-θ) = Wp p θ := by rw [Wp_def, Wp_def, Real.cos_neg]
/-- Reflection symmetry $W_p(\pi - \theta) = W_p(\theta)$. -/
theorem Wp_pi_sub (p θ : ℝ) : Wp p (Real.pi - θ) = Wp p θ := by simp [Wp_def]
/-- Antitonicity of $W_p(\theta)$ in the exponent $p > 0$. -/
theorem Wp_anti_exp {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (θ : ℝ) : Wp q θ ≤ Wp p θ := by
  rw [Wp_def, Wp_def]; rcases eq_or_lt_of_le (abs_nonneg (Real.cos θ)) with h0 | hpos
  · rw [← h0, Real.zero_rpow (lt_of_lt_of_le hp hpq).ne', Real.zero_rpow hp.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos (Real.abs_cos_le_one θ) hpq
/-- Continuity of `Wp p` for $p > 0$. -/
theorem continuous_Wp {p : ℝ} (hp : 0 < p) : Continuous (Wp p) :=
  Real.continuous_cos.abs.rpow_const fun _ ↦ Or.inr hp.le

/-- The $\pi$-periodic linearized kernel
$V(\theta) = \frac{2}{\pi}|\theta \bmod \pi - \pi / 2|$. -/
noncomputable def Vkern (θ : ℝ) : ℝ := |(2 / Real.pi) * (θ - Real.pi * (⌊θ / Real.pi⌋ : ℝ)) - 1|
/-- Definitional expansion of `Vkern`. -/
theorem Vkern_def (θ : ℝ) :
    Vkern θ = |(2 / Real.pi) * (θ - Real.pi * (⌊θ / Real.pi⌋ : ℝ)) - 1| := by rfl
/-- Representation of `Vkern` in terms of `modPi`. -/
theorem Vkern_eq_modPi (θ : ℝ) : Vkern θ = (2 / Real.pi) * |modPi θ - Real.pi / 2| := by
  rw [Vkern_def, ← modPi_def, show (2 / Real.pi) * modPi θ - 1 =
      (2 / Real.pi) * (modPi θ - Real.pi / 2) by field_simp [Real.pi_ne_zero],
    abs_mul, abs_of_pos (div_pos zero_lt_two Real.pi_pos)]
/-- Nonnegativity of `Vkern`. -/
theorem Vkern_nonneg (θ : ℝ) : 0 ≤ Vkern θ := abs_nonneg _
/-- Invariance of `Vkern` under integer multiples of $\pi$. -/
theorem Vkern_int_mul_pi (θ : ℝ) (k : ℤ) : Vkern (θ + k * Real.pi) = Vkern θ := by
  simp [Vkern_eq_modPi, modPi_add_int_mul_pi]
/-- Periodicity of `Vkern` with period $\pi$. -/
theorem Vkern_periodic_pi (θ : ℝ) : Vkern (θ + Real.pi) = Vkern θ := by
  simpa using Vkern_int_mul_pi θ 1
/-- Invariance of `Vkern` under `modPi`. -/
@[simp] theorem Vkern_modPi (θ : ℝ) : Vkern (modPi θ) = Vkern θ := by simp [Vkern_eq_modPi]
/-- Formula $V(\theta) = (2 / \pi)|\theta - \pi / 2|$ on $[0, \pi]$. -/
theorem Vkern_eq_on_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    Vkern θ = (2 / Real.pi) * |θ - Real.pi / 2| := by
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · rw [Vkern_eq_modPi, modPi_pi, zero_sub, abs_neg, show Real.pi - Real.pi / 2 = Real.pi / 2 by
      ring]
  · rw [Vkern_eq_modPi, modPi_eq_self ⟨hθ.1, hlt⟩]
/-- Reflection symmetry $V(\pi - \theta) = V(\theta)$. -/
theorem Vkern_pi_sub (θ : ℝ) : Vkern (Real.pi - θ) = Vkern θ := by
  have hm := modPi_mem_Ico θ
  rw [show Real.pi - θ = (Real.pi - modPi θ) + (-⌊θ / Real.pi⌋ : ℤ) * Real.pi by
      push_cast; linarith [eq_modPi_add_floor_mul_pi θ], Vkern_int_mul_pi, ← Vkern_modPi θ,
    Vkern_eq_on_Icc ⟨by linarith [hm.2], by linarith [hm.1]⟩, Vkern_eq_on_Icc ⟨hm.1, hm.2.le⟩,
    show Real.pi - modPi θ - Real.pi / 2 = -(modPi θ - Real.pi / 2) by ring, abs_neg]
/-- Evenness of `Vkern`. -/
theorem Vkern_neg (θ : ℝ) : Vkern (-θ) = Vkern θ := by
  rw [show -θ = (Real.pi - θ) + (-1 : ℤ) * Real.pi by push_cast; ring,
    Vkern_int_mul_pi, Vkern_pi_sub]
/-- Value of `Vkern` at $\theta = 0$. -/
@[simp] theorem Vkern_zero : Vkern 0 = 1 := by
  rw [Vkern_eq_on_Icc ⟨le_rfl, Real.pi_pos.le⟩, zero_sub, abs_neg,
    abs_of_pos (half_pos Real.pi_pos)]; field_simp [Real.pi_ne_zero]
/-- Value of `Vkern` at $\theta = \pi / 2$. -/
theorem Vkern_pi_div_two : Vkern (Real.pi / 2) = 0 := by
  rw [Vkern_eq_on_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩, sub_self, abs_zero, mul_zero]
/-- Value of `Vkern` at $\theta = \pi$. -/
@[simp] theorem Vkern_pi : Vkern Real.pi = 1 := by simpa using Vkern_periodic_pi 0
/-- Value of `Vkern` at $\theta = \pi / 3$. -/
theorem Vkern_pi_div_three : Vkern (Real.pi / 3) = 1 / 3 := by
  rw [Vkern_eq_on_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩,
    show Real.pi / 3 - Real.pi / 2 = -(Real.pi / 6) by ring, abs_neg, abs_of_pos (by positivity)]
  field_simp [Real.pi_ne_zero]; norm_num
/-- Value of `Vkern` at $\theta = 2\pi / 3$. -/
theorem Vkern_two_pi_div_three : Vkern (2 * Real.pi / 3) = 1 / 3 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Vkern_pi_sub, Vkern_pi_div_three]
/-- Continuity of the periodic linearized kernel `Vkern` on $\mathbb{R}$. -/
theorem continuous_Vkern : Continuous Vkern := by
  have hid : Vkern = fun θ ↦ (2 / Real.pi) * |Real.arccos (Real.cos θ) - Real.pi / 2| := by
    ext θ; have hm := modPi_mem_Ico θ; rw [← Vkern_modPi θ, Vkern_eq_on_Icc ⟨hm.1, hm.2.le⟩]
    conv_rhs => rw [eq_modPi_add_floor_mul_pi θ, Real.cos_add_int_mul_pi]
    rcases Int.even_or_odd ⌊θ / Real.pi⌋ with h | h
    · simp only [h.neg_one_zpow, one_mul, Real.arccos_cos hm.1 hm.2.le]
    · simp only [h.neg_one_zpow, neg_one_mul, Real.arccos_neg, Real.arccos_cos hm.1 hm.2.le,
        show Real.pi - modPi θ - Real.pi / 2 = -(modPi θ - Real.pi / 2) by ring, abs_neg]
  rw [hid]; exact continuous_const.mul
    ((Real.continuous_arccos.comp Real.continuous_cos).sub continuous_const).abs

/-! ### Linearized potential `FV` and global minimization via $(\pi / 2)$-coset shifting -/

/-- Off-diagonal linearized potential
$F_V(\theta) = \sum_{k} \sum_{l \neq k} V(\theta_k - \theta_l)$. -/
noncomputable def FV {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Vkern (θ k - θ l)
/-- Definitional expansion of `FV`. -/
theorem FV_def {N : ℕ} (θ : Fin N → ℝ) :
    FV θ = ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Vkern (θ k - θ l) := by rfl

private lemma FV_eq_full_sum_sub {N : ℕ} (θ : Fin N → ℝ) :
    FV θ = (∑ k : Fin N, ∑ l : Fin N, Vkern (θ k - θ l)) - (N : ℝ) := by
  have hrow : ∀ k : Fin N, ∑ l ∈ Finset.univ.erase k, Vkern (θ k - θ l) =
      (∑ l : Fin N, Vkern (θ k - θ l)) - 1 := fun k ↦ by
    have h := Finset.add_sum_erase Finset.univ (fun l ↦ Vkern (θ k - θ l)) (Finset.mem_univ k)
    rw [sub_self, Vkern_zero] at h; linarith
  simp_rw [FV_def, hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Orthogonal angular configuration $\Theta_N^\perp$ with $\lfloor (N + 1) / 2 \rfloor$ zeros
and $N - \lfloor (N + 1) / 2 \rfloor$ angles equal to $\pi / 2$. -/
noncomputable def thetaPerp (N : ℕ) (i : Fin N) : ℝ :=
  if (i : ℕ) < (N + 1) / 2 then 0 else Real.pi / 2
/-- Definitional expansion of `thetaPerp`. -/
theorem thetaPerp_def (N : ℕ) :
    thetaPerp N = fun i : Fin N ↦ if (i : ℕ) < (N + 1) / 2 then 0 else Real.pi / 2 := by rfl
/-- Pointwise evaluation of `thetaPerp`. -/
@[simp] theorem thetaPerp_apply (N : ℕ) (i : Fin N) :
    thetaPerp N i = if (i : ℕ) < (N + 1) / 2 then 0 else Real.pi / 2 := by rfl

private lemma exists_single_coset_FV_le {N : ℕ} (θ : Fin N → ℝ) :
    ∃ φ : Fin N → ℝ, FV φ ≤ FV θ ∧ ∀ i j : Fin N,
      φ i - (Real.pi / 2) * (⌊φ i / (Real.pi / 2)⌋ : ℝ) =
        φ j - (Real.pi / 2) * (⌊φ j / (Real.pi / 2)⌋ : ℝ) := by
  classical
  let mp : ℝ → ℝ := fun x ↦ x - (Real.pi / 2) * (⌊x / (Real.pi / 2)⌋ : ℝ)
  let cosets : (Fin N → ℝ) → Finset ℝ := fun ψ ↦ Finset.univ.image (fun i ↦ mp (ψ i))
  have haffV : ∀ m : ℤ, ∃ a b : ℝ, ∀ x ∈ Set.Icc (-Real.pi / 2) 0,
      Vkern (x + m * (Real.pi / 2)) = a + b * x := fun m ↦ by
    rcases Int.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · refine ⟨1, 2 / Real.pi, fun x hx ↦ ?_⟩
      rw [show x + ((q + q : ℤ) : ℝ) * (Real.pi / 2) = x + (q : ℝ) * Real.pi by push_cast; ring,
        Vkern_int_mul_pi, ← Vkern_neg x, Vkern_eq_on_Icc ⟨by linarith [hx.2],
        by linarith [hx.1, Real.pi_pos]⟩, abs_of_nonpos (by linarith [hx.1])]
      field_simp [Real.pi_ne_zero]; ring
    · refine ⟨0, -(2 / Real.pi), fun x hx ↦ ?_⟩
      rw [show x + ((2 * q + 1 : ℤ) : ℝ) * (Real.pi / 2) =
          (x + Real.pi / 2) + (q : ℝ) * Real.pi by push_cast; ring, Vkern_int_mul_pi,
        Vkern_eq_on_Icc ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩,
        add_sub_cancel_right, abs_of_nonpos hx.2]; ring
  have hstep : ∀ ψ : Fin N → ℝ, 2 ≤ (cosets ψ).card →
      ∃ φ : Fin N → ℝ, FV φ ≤ FV ψ ∧ (cosets φ).card < (cosets ψ).card := fun ψ hcard ↦ by
    have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
    set S := cosets ψ; have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    set uMin := S.min' hS; set S' := S.erase uMin; have huMin : uMin ∈ S := S.min'_mem hS
    have hS' : S'.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huMin]; omega)
    set uNext := S'.min' hS'; set uMax := S'.max' hS'
    set tLo := uMax - Real.pi / 2 - uMin; set tHi := uNext - uMin
    have hIco : ∀ u ∈ S, u ∈ Set.Ico 0 (Real.pi / 2) := fun u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact modPeriod_mem_Ico hpi2 (ψ i)
    have htNeg : tLo < 0 := by
      dsimp only [tLo]
      linarith [(hIco uMax (Finset.mem_of_mem_erase (S'.max'_mem hS'))).2, (hIco uMin huMin).1]
    have htPos : 0 < tHi := sub_pos.mpr <| lt_of_le_of_ne
      (S.min'_le uNext (Finset.mem_of_mem_erase (S'.min'_mem hS')))
      (Finset.ne_of_mem_erase (S'.min'_mem hS')).symm
    set A := Finset.univ.filter (fun i : Fin N ↦ mp (ψ i) = uMin)
    set shift : ℝ → Fin N → ℝ := fun t i ↦ if i ∈ A then ψ i + t else ψ i
    have hpair : ∀ k l : Fin N, ∃ a b : ℝ,
        ∀ t ∈ Set.Icc tLo tHi, Vkern (shift t k - shift t l) = a + b * t := by
      have hAB : ∀ i ∈ A, ∀ j ∉ A, ∃ a b : ℝ,
          ∀ t ∈ Set.Icc tLo tHi, Vkern (ψ i - ψ j + t) = a + b * t := fun i hi j hj ↦ by
        have huj : mp (ψ j) ∈ S' := Finset.mem_erase.mpr
          ⟨fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩),
            Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
        obtain ⟨a₀, b₀, hab₀⟩ := haffV (⌊ψ i / (Real.pi / 2)⌋ - ⌊ψ j / (Real.pi / 2)⌋)
        refine ⟨a₀ + b₀ * (uMin - mp (ψ j)), b₀, fun t ht ↦ ?_⟩
        rw [show ψ i - ψ j + t = (t + uMin - mp (ψ j)) +
            ((⌊ψ i / (Real.pi / 2)⌋ - ⌊ψ j / (Real.pi / 2)⌋ : ℤ) : ℝ) * (Real.pi / 2) by
            have := (Finset.mem_filter.mp hi).2; dsimp only [mp] at *; push_cast; linarith,
          hab₀ _ ⟨by dsimp only [tLo] at ht; linarith [ht.1, S'.le_max' _ huj],
            by dsimp only [tHi] at ht; linarith [ht.2, S'.min'_le _ huj]⟩]; ring
      intro k l; by_cases hk : k ∈ A <;> by_cases hl : l ∈ A
      · exact ⟨Vkern (ψ k - ψ l), 0, fun _ _ ↦ by simp [shift, hk, hl]⟩
      · obtain ⟨a, b, hab⟩ := hAB k hk l hl
        exact ⟨a, b, fun t ht ↦ by simpa [shift, hk, hl, add_sub_right_comm] using hab t ht⟩
      · obtain ⟨a, b, hab⟩ := hAB l hl k hk
        exact ⟨a, b, fun t ht ↦ by
          simpa [shift, hk, hl, ← Vkern_neg (ψ k - (ψ l + t)), add_sub_right_comm] using hab t ht⟩
      · exact ⟨Vkern (ψ k - ψ l), 0, fun _ _ ↦ by simp [shift, hk, hl]⟩
    choose aC bC habC using hpair
    set C₀ := (∑ k : Fin N, ∑ l : Fin N, aC k l) - (N : ℝ)
    set C₁ := ∑ k : Fin N, ∑ l : Fin N, bC k l
    have haff : ∀ t ∈ Set.Icc tLo tHi, FV (shift t) = C₀ + C₁ * t := fun t ht ↦ by
      rw [FV_eq_full_sum_sub]; simp_rw [habC _ _ t ht, Finset.sum_add_distrib, ← Finset.sum_mul]
      dsimp only [C₀, C₁]; ring
    have hFV0 : FV ψ = C₀ := by
      simpa [show shift 0 = ψ by ext i; simp [shift]] using haff 0 ⟨htNeg.le, htPos.le⟩
    set tEnd := if 0 ≤ C₁ then tLo else tHi
    refine ⟨shift tEnd, ?_, lt_of_le_of_lt (Finset.card_le_card fun y hy ↦ ?_)
        (by rw [Finset.card_erase_of_mem huMin]; omega)⟩
    · rw [haff _ (by dsimp only [tEnd]; split_ifs <;> exact ⟨by linarith, by linarith⟩), hFV0]
      dsimp only [tEnd]; split_ifs <;> nlinarith
    · rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; by_cases hi : i ∈ A
      · simp only [shift, hi, ↓reduceIte]
        have hfl : ψ i = uMin + (⌊ψ i / (Real.pi / 2)⌋ : ℝ) * (Real.pi / 2) := by
          rw [← (Finset.mem_filter.mp hi).2]; dsimp only [mp]; ring
        have hmod : ∀ u ∈ Set.Ico 0 (Real.pi / 2), ∀ k : ℤ, ∀ x : ℝ,
            x = u + (k : ℝ) * (Real.pi / 2) → mp x = u := fun u hu k x hx ↦ by
          rw [hx]; dsimp only [mp]; rw [modPeriod_add_int_mul hpi2.ne', modPeriod_eq_self hpi2 hu]
        dsimp only [tEnd]; split_ifs
        · rw [hmod _ (hIco uMax (Finset.mem_of_mem_erase (S'.max'_mem hS')))
            (⌊ψ i / (Real.pi / 2)⌋ - 1) _ (by dsimp only [tLo]; push_cast; linarith)]
          exact S'.max'_mem hS'
        · rw [hmod _ (hIco uNext (Finset.mem_of_mem_erase (S'.min'_mem hS')))
            ⌊ψ i / (Real.pi / 2)⌋ _ (by dsimp only [tHi]; linarith)]
          exact S'.min'_mem hS'
      · simp only [shift, hi, ↓reduceIte]
        exact Finset.mem_erase.mpr ⟨fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩),
          Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have htriv : ∀ ψ : Fin N → ℝ, (cosets ψ).card ≤ 1 → ∀ i j : Fin N, mp (ψ i) = mp (ψ j) :=
    fun ψ h i j ↦ Finset.card_le_one.mp h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  suffices ∀ n : ℕ, ∀ ψ : Fin N → ℝ, (cosets ψ).card ≤ n →
      ∃ φ : Fin N → ℝ, FV φ ≤ FV ψ ∧ ∀ i j : Fin N, mp (φ i) = mp (φ j) from this _ θ le_rfl
  intro n; induction n with
  | zero => exact fun ψ h0 ↦ ⟨ψ, le_rfl, htriv ψ (by omega)⟩
  | succ n ih =>
    intro ψ hn; by_cases hle1 : (cosets ψ).card ≤ 1
    · exact ⟨ψ, le_rfl, htriv ψ hle1⟩
    · obtain ⟨ψ', hFV', hlt⟩ := hstep ψ (by omega)
      exact (ih ψ' (Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hn))).imp fun φ h ↦
        ⟨h.1.trans hFV', h.2⟩

private lemma FV_eq_of_binary_partition {N : ℕ} {θ : Fin N → ℝ} (A : Finset (Fin N))
    (hV : ∀ k l : Fin N, Vkern (θ k - θ l) = if (k ∈ A ↔ l ∈ A) then 1 else 0) :
    FV θ = (A.card : ℝ) * ((A.card : ℝ) - 1) +
      ((N : ℝ) - (A.card : ℝ)) * ((N : ℝ) - (A.card : ℝ) - 1) := by
  classical
  have hc : (Aᶜ.card : ℝ) = (N : ℝ) - (A.card : ℝ) := by
    have h' : (A.card : ℝ) + (Aᶜ.card : ℝ) = N := by
      exact_mod_cast (Finset.card_add_card_compl A).trans (Fintype.card_fin N)
    linarith
  have hcomp : (Finset.univ.filter fun x ↦ x ∉ A) = Aᶜ := by ext x; simp
  have hrow : ∀ k : Fin N, ∑ l : Fin N, Vkern (θ k - θ l) =
      if k ∈ A then (A.card : ℝ) else (Aᶜ.card : ℝ) := fun k ↦ by
    simp_rw [hV]; by_cases hk : k ∈ A <;> simp [hk, Finset.sum_ite, hcomp]
  rw [FV_eq_full_sum_sub]; simp_rw [hrow, Finset.sum_ite, Finset.sum_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, hcomp, nsmul_eq_mul, hc]; ring

private lemma FV_thetaPerp_formula (N : ℕ) :
    FV (thetaPerp N) = (((N + 1) / 2 : ℕ) : ℝ) * ((((N + 1) / 2 : ℕ) : ℝ) - 1) +
      ((N : ℝ) - (((N + 1) / 2 : ℕ) : ℝ)) * ((N : ℝ) - (((N + 1) / 2 : ℕ) : ℝ) - 1) := by
  set A := Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < (N + 1) / 2)
  have hV : ∀ k l : Fin N, Vkern (thetaPerp N k - thetaPerp N l) =
      if (k ∈ A ↔ l ∈ A) then 1 else 0 := fun k l ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, thetaPerp_apply]
    by_cases hk : (k : ℕ) < (N + 1) / 2 <;> by_cases hl : (l : ℕ) < (N + 1) / 2 <;>
      simp [hk, hl, Vkern_neg, Vkern_pi_div_two]
  have hcard : A.card = (N + 1) / 2 := by
    have hA : A = Finset.univ.map (Fin.castLEEmb (by omega : (N + 1) / 2 ≤ N)) := by
      ext ⟨i, hi⟩; refine ⟨fun h ↦ Finset.mem_map.mpr
        ⟨⟨i, (Finset.mem_filter.mp h).2⟩, Finset.mem_univ _, rfl⟩, fun h ↦ ?_⟩
      rcases Finset.mem_map.mp h with ⟨⟨j, hj⟩, _, hjeq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Fin.val hjeq) ▸ hj⟩
    rw [hA, Finset.card_map, Finset.card_fin]
  rw [FV_eq_of_binary_partition A hV, hcard]

/-- Exact value $F_V(\Theta_N^\perp) = (N - 1)^2 / 2$ for odd $N$. -/
theorem FV_thetaPerp_odd {N : ℕ} (hN : Odd N) : FV (thetaPerp N) = ((N : ℝ) - 1) ^ 2 / 2 := by
  rcases hN with ⟨m, rfl⟩
  rw [FV_thetaPerp_formula, show (2 * m + 1 + 1) / 2 = m + 1 by omega]; push_cast; ring

/-- Exact value $F_V(\Theta_N^\perp) = (N^2 - 2N) / 2$ for even $N$. -/
theorem FV_thetaPerp_even {N : ℕ} (hN : Even N) :
    FV (thetaPerp N) = ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / 2 := by
  rcases hN with ⟨m, rfl⟩
  rw [FV_thetaPerp_formula, show (m + m + 1) / 2 = m by omega]; push_cast; ring

/-- Global lower bound $F_V(\theta) \ge (N - 1)^2 / 2$ for odd $N$ and all
$\theta : \mathrm{Fin}\, N \to \mathbb{R}$. -/
theorem prop_54_FV_ge {N : ℕ} (hN : Odd N) (θ : Fin N → ℝ) : ((N : ℝ) - 1) ^ 2 / 2 ≤ FV θ := by
  obtain ⟨φ, hFVφ, hcoset⟩ := exists_single_coset_FV_le θ; rcases hN with ⟨m, rfl⟩
  let kIdx : Fin (2 * m + 1) → ℤ :=
    fun i ↦ ⌊φ i / (Real.pi / 2)⌋ - ⌊φ ⟨0, by omega⟩ / (Real.pi / 2)⌋
  set A := Finset.univ.filter (fun i ↦ Even (kIdx i))
  have hV : ∀ k l : Fin (2 * m + 1),
      Vkern (φ k - φ l) = if (k ∈ A ↔ l ∈ A) then 1 else 0 := fun k l ↦ by
    have hdiff : φ k - φ l = ((kIdx k - kIdx l : ℤ) : ℝ) * (Real.pi / 2) := by
      have hk := hcoset k ⟨0, by omega⟩; have hl := hcoset l ⟨0, by omega⟩
      dsimp only [kIdx]; push_cast; linarith
    have hiff : (k ∈ A ↔ l ∈ A) ↔ Even (kIdx k - kIdx l) := by simp [A, Int.even_sub]
    rw [hdiff]; rcases Int.even_or_odd (kIdx k - kIdx l) with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr ⟨q, hq⟩) h, hq,
        show ((q + q : ℤ) : ℝ) * (Real.pi / 2) = 0 + (q : ℝ) * Real.pi by push_cast; ring,
        Vkern_int_mul_pi, Vkern_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) (Int.not_even_iff_odd.mpr ⟨q, hq⟩),
        hq, show ((2 * q + 1 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + (q : ℝ) * Real.pi by
          push_cast; ring, Vkern_int_mul_pi, Vkern_pi_div_two]
  have hFV_eq := FV_eq_of_binary_partition A hV; set r := A.card
  have h2m : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  rcases le_or_gt r m with h | h
  · have hr : (r : ℝ) ≤ m := by exact_mod_cast h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show (r : ℝ) - m ≤ 0 by linarith)
      (show (r : ℝ) - (m + 1) ≤ 0 by linarith)]
  · have hr : (m : ℝ) + 1 ≤ r := by exact_mod_cast h
    nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) - m by linarith)
      (show 0 ≤ (r : ℝ) - (m + 1) by linarith)]

/-- Global optimality $F_V(\Theta_N^\perp) \le F_V(\theta)$ for odd $N$. -/
theorem prop_54_isMin {N : ℕ} (hN : Odd N) (θ : Fin N → ℝ) : FV (thetaPerp N) ≤ FV θ := by
  rw [FV_thetaPerp_odd hN]; exact prop_54_FV_ge hN θ

/-- One-parameter family with $(N - 1) / 2$ zeros, one angle $\alpha$, and $(N - 1) / 2$ angles
equal to $\pi / 2$. -/
noncomputable def thetaPerpPerturb (N : ℕ) (α : ℝ) (i : Fin N) : ℝ :=
  if (i : ℕ) < (N - 1) / 2 then 0 else if (i : ℕ) = (N - 1) / 2 then α else Real.pi / 2
/-- Definitional expansion of `thetaPerpPerturb`. -/
theorem thetaPerpPerturb_def (N : ℕ) (α : ℝ) :
    thetaPerpPerturb N α = fun i : Fin N ↦
      if (i : ℕ) < (N - 1) / 2 then 0 else if (i : ℕ) = (N - 1) / 2 then α
      else Real.pi / 2 := by rfl
/-- Pointwise evaluation of `thetaPerpPerturb`. -/
@[simp] theorem thetaPerpPerturb_apply (N : ℕ) (α : ℝ) (i : Fin N) :
    thetaPerpPerturb N α i =
      if (i : ℕ) < (N - 1) / 2 then 0 else if (i : ℕ) = (N - 1) / 2 then α
      else Real.pi / 2 := by rfl

/-- Non-uniqueness of the global minimizer of `FV` for odd $N$: for every
$\alpha \in [0, \pi / 2]$, `thetaPerpPerturb N α` attains the minimum $(N - 1)^2 / 2$. -/
theorem remark_FV_nonunique {N : ℕ} (hN : Odd N) {α : ℝ} (hα : α ∈ Set.Icc 0 (Real.pi / 2)) :
    FV (thetaPerpPerturb N α) = ((N : ℝ) - 1) ^ 2 / 2 := by
  rcases hN with ⟨m, rfl⟩; set f := thetaPerpPerturb (2 * m + 1) α
  have hVα : Vkern α = 1 - (2 / Real.pi) * α := by
    rw [Vkern_eq_on_Icc ⟨hα.1, by linarith [hα.2, Real.pi_pos]⟩,
      abs_of_nonpos (by linarith [hα.2])]; field_simp [Real.pi_ne_zero]; ring
  have hVα' : Vkern (Real.pi / 2 - α) = (2 / Real.pi) * α := by
    rw [Vkern_eq_on_Icc ⟨by linarith [hα.2], by linarith [hα.1, Real.pi_pos]⟩,
      show Real.pi / 2 - α - Real.pi / 2 = -α by ring, abs_neg, abs_of_nonneg hα.1]
  have hsplit : ∀ g : Fin (2 * m + 1) → ℝ, (∑ i, g i) =
      (∑ i : Fin m, g ⟨i, by omega⟩) + g ⟨m, by omega⟩ +
      (∑ i : Fin m, g ⟨m + 1 + i, by omega⟩) := fun g ↦ by
    rw [Fintype.sum_equiv (finCongr (by omega : 2 * m + 1 = (m + 1) + m)) g
        (fun i ↦ g ((finCongr (by omega : 2 * m + 1 = (m + 1) + m)).symm i)) (fun _ ↦ by simp),
      Fin.sum_univ_add, Fin.sum_univ_castSucc]; rfl
  have hf0 : ∀ i : Fin m, f ⟨i, by omega⟩ = 0 := fun i ↦ by
    simp only [f, thetaPerpPerturb_apply]; exact ite_eq_left_iff.mpr (by omega)
  have hf1 : ∀ i : Fin m, f ⟨m + 1 + i, by omega⟩ = Real.pi / 2 := fun i ↦ by
    simp only [f, thetaPerpPerturb_apply]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  have hrow : ∀ x : ℝ, (∑ l : Fin (2 * m + 1), Vkern (x - f l)) =
      (m : ℝ) * Vkern x + Vkern (x - α) + (m : ℝ) * Vkern (Real.pi / 2 - x) := fun x ↦ by
    rw [hsplit]; simp_rw [hf0, show f ⟨m, by omega⟩ = α by simp [f], hf1, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Vkern_neg (x - Real.pi / 2), neg_sub]
  rw [FV_eq_full_sum_sub, hsplit (fun k ↦ ∑ l, Vkern (f k - f l))]
  simp_rw [hrow, hf0, show f ⟨m, by omega⟩ = α by simp [f], hf1, sub_zero, sub_self, Vkern_zero,
    zero_sub, Vkern_neg, Vkern_pi_div_two, hVα, hVα', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-! ### Comparison of `Vkern` and `Wp` and crossing angle `thetaP` -/

/-- Crossing angle $\theta_p = \sup\{\theta_0 \in [0, \pi / 2] \mid
\forall \theta \in [0, \theta_0], V(\theta) \le W_p(\theta)\}$. -/
noncomputable def thetaP (p : ℝ) : ℝ :=
  sSup {θ₀ ∈ Set.Icc 0 (Real.pi / 2) | ∀ θ ∈ Set.Icc 0 θ₀, Vkern θ ≤ Wp p θ}
/-- Definitional expansion of `thetaP`. -/
theorem thetaP_def (p : ℝ) :
    thetaP p = sSup {θ₀ ∈ Set.Icc 0 (Real.pi / 2) | ∀ θ ∈ Set.Icc 0 θ₀, Vkern θ ≤ Wp p θ} := by
  rfl

private noncomputable def diffVW (θ : ℝ) : ℝ := (Real.cos θ) ^ pCrit - (1 - (2 / Real.pi) * θ)

private lemma diffVW_eq_sub {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    diffVW θ = Wp pCrit θ - Vkern θ := by
  have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  rw [diffVW, Wp_def, abs_of_nonneg hcos, Vkern_eq_on_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩,
    abs_of_nonpos (by linarith [hθ.2])]; congr 1; field_simp [Real.pi_ne_zero]; ring

private lemma diffVW_slope {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ Real.pi / 2) (huv : u < v) :
    ∃ c ∈ Set.Ioo u v,
      (diffVW v - diffVW u) / (v - u) = -pCrit * funcG pCrit c + 2 / Real.pi := by
  have hcont : Continuous diffVW :=
    (Real.continuous_cos.rpow_const fun _ ↦ Or.inr pCrit_pos.le).sub
      (continuous_const.sub (continuous_const.mul continuous_id))
  refine (exists_hasDerivAt_eq_slope diffVW (fun t ↦ -pCrit * funcG pCrit t + 2 / Real.pi)
      huv hcont.continuousOn fun t ht ↦ ?_).imp fun c h ↦ ⟨h.1, h.2.symm⟩
  have ht' : t ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht'.1, Real.pi_pos], ht'.2⟩
  have hd1 : HasDerivAt (fun x ↦ (Real.cos x) ^ pCrit) (-pCrit * funcG pCrit t) t :=
    ((Real.hasDerivAt_rpow_const (p := pCrit) (Or.inl hcos.ne')).comp t
      (Real.hasDerivAt_cos t)).congr_deriv (by rw [funcG_def]; ring)
  have hd2 : HasDerivAt (fun x ↦ 1 - (2 / Real.pi) * x) (-(2 / Real.pi)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 / Real.pi)).const_sub 1
  exact (hd1.sub hd2).congr_deriv (by ring)

private lemma diffVW_convex_slope {a b c : ℝ} (ha : thetaC pCrit ≤ a) (hc : c ≤ Real.pi / 2)
    (hab : a < b) (hbc : b < c) :
    (diffVW b - diffVW a) / (b - a) < (diffVW c - diffVW b) / (c - b) := by
  have ha0 : 0 ≤ a :=
    le_trans (by linarith [(thetaC_mem_Icc one_le_pCrit pCrit_lt_two.le).1, Real.pi_pos]) ha
  obtain ⟨c₁, hc₁, hs₁⟩ := diffVW_slope ha0 (hbc.le.trans hc) hab
  obtain ⟨c₂, hc₂, hs₂⟩ := diffVW_slope (ha0.trans hab.le) hc hbc
  have hG := (lem_GG_a_mono one_le_pCrit pCrit_lt_two.le).2
    ⟨ha.trans hc₁.1.le, hc₁.2.le.trans (hbc.le.trans hc)⟩
    ⟨ha.trans (hab.le.trans hc₂.1.le), hc₂.2.le.trans hc⟩ (hc₁.2.trans hc₂.1)
  linarith [mul_lt_mul_of_pos_left hG pCrit_pos]

private lemma diffVW_endpoints : diffVW (Real.pi / 3) = 0 ∧ diffVW (Real.pi / 2) = 0 :=
  ⟨by rw [diffVW_eq_sub ⟨by positivity, by linarith [Real.pi_pos]⟩, Wp_def, Real.cos_pi_div_three,
      abs_of_pos (by norm_num), half_rpow_pCrit, Vkern_pi_div_three, sub_self],
   by rw [diffVW_eq_sub ⟨by positivity, le_rfl⟩, Wp_pi_div_two pCrit_pos,
      Vkern_pi_div_two, sub_self]⟩

/-- Strict inequality $V(\theta) < W_{p_{\mathrm{crit}}}(\theta)$ on $(0, \pi / 3)$. -/
theorem Vkern_lt_Wp_pCrit {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 3)) : Vkern θ < Wp pCrit θ := by
  have hθc := thetaC_mem_Icc one_le_pCrit pCrit_lt_two.le
  have hge_pos : ∀ t, thetaC pCrit ≤ t → t < Real.pi / 3 → 0 < diffVW t := fun t ht1 ht2 ↦ by
    have hs := diffVW_convex_slope ht1 (by linarith [Real.pi_pos]) ht2
      (by linarith [Real.pi_pos] : Real.pi / 3 < Real.pi / 2)
    rw [diffVW_endpoints.1, diffVW_endpoints.2, sub_self, zero_div, zero_sub] at hs
    by_contra hle; push Not at hle
    linarith [div_nonneg (show 0 ≤ -diffVW t by linarith) (show 0 ≤ Real.pi / 3 - t by linarith)]
  suffices 0 < diffVW θ by
    rw [diffVW_eq_sub ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩] at this; linarith
  rcases le_or_gt (thetaC pCrit) θ with hge | hlt
  · exact hge_pos θ hge hθ.2
  · have hθc_pos := hge_pos (thetaC pCrit) le_rfl (thetaC_lt_pi_div_three four_thirds_lt_pCrit)
    have hdiff0 : diffVW 0 = 0 := by
      rw [diffVW_eq_sub ⟨le_rfl, by positivity⟩, Wp_zero, Vkern_zero, sub_self]
    by_contra hle; push Not at hle
    obtain ⟨c₁, hc₁, hs₁⟩ := diffVW_slope le_rfl (hlt.le.trans hθc.2) hθ.1
    obtain ⟨c₂, hc₂, hs₂⟩ := diffVW_slope hθ.1.le hθc.2 hlt
    have h1 : -pCrit * funcG pCrit c₁ + 2 / Real.pi ≤ 0 := by
      rw [← hs₁, hdiff0, sub_zero, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg hle hθ.1.le
    have h2 : 0 < -pCrit * funcG pCrit c₂ + 2 / Real.pi := by
      rw [← hs₂]; exact div_pos (by linarith) (by linarith)
    have hG := (lem_GG_a_mono one_le_pCrit pCrit_lt_two.le).1
      ⟨hc₁.1.le, hc₁.2.le.trans hlt.le⟩ ⟨hθ.1.le.trans hc₂.1.le, hc₂.2.le⟩ (hc₁.2.trans hc₂.1)
    linarith [mul_lt_mul_of_pos_left hG pCrit_pos]

/-- Non-strict inequality $V(\theta) \le W_{p_{\mathrm{crit}}}(\theta)$ on $[0, \pi / 3]$. -/
theorem Vkern_le_Wp_pCrit {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 3)) : Vkern θ ≤ Wp pCrit θ := by
  rcases eq_or_lt_of_le hθ.1 with rfl | h1
  · simp
  · rcases eq_or_lt_of_le hθ.2 with rfl | h2
    · rw [Vkern_pi_div_three, Wp_def, Real.cos_pi_div_three, abs_of_pos (by norm_num),
        half_rpow_pCrit]
    · exact (Vkern_lt_Wp_pCrit ⟨h1, h2⟩).le

/-- Strict reverse inequality $W_{p_{\mathrm{crit}}}(\theta) < V(\theta)$ on
$(\pi / 3, \pi / 2)$. -/
theorem Wp_pCrit_lt_Vkern {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)) :
    Wp pCrit θ < Vkern θ := by
  have hs := diffVW_convex_slope
    (thetaC_lt_pi_div_three four_thirds_lt_pCrit).le le_rfl hθ.1 hθ.2
  rw [diffVW_endpoints.1, diffVW_endpoints.2, sub_zero, zero_sub] at hs
  have hneg : diffVW θ < 0 := by
    by_contra hge; push Not at hge
    linarith [div_nonneg hge (by linarith [hθ.1] : 0 ≤ θ - Real.pi / 3),
      div_nonpos_of_nonpos_of_nonneg (by linarith : -diffVW θ ≤ 0)
        (by linarith [hθ.2] : 0 ≤ Real.pi / 2 - θ)]
  rw [diffVW_eq_sub ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩] at hneg; linarith

/-- At $p = p_{\mathrm{crit}} = \log 3 / \log 2$, the crossing angle equals $\pi / 3$. -/
theorem thetaP_pCrit : thetaP pCrit = Real.pi / 3 := by
  rw [thetaP_def]
  have hmem : Real.pi / 3 ∈ {θ₀ ∈ Set.Icc 0 (Real.pi / 2) |
      ∀ θ ∈ Set.Icc 0 θ₀, Vkern θ ≤ Wp pCrit θ} :=
    ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, fun _ hθ ↦ Vkern_le_Wp_pCrit hθ⟩
  refine le_antisymm (csSup_le ⟨Real.pi / 3, hmem⟩ fun θ₀ hθ₀ ↦ ?_)
    (le_csSup ⟨Real.pi / 2, fun _ h ↦ h.1.2⟩ hmem)
  by_contra hgt; push Not at hgt; set θm := (Real.pi / 3 + θ₀) / 2
  have hle := hθ₀.2 θm ⟨by dsimp only [θm]; linarith [Real.pi_pos], by dsimp only [θm]; linarith⟩
  have hlt := Wp_pCrit_lt_Vkern (θ := θm)
    ⟨by dsimp only [θm]; linarith, by dsimp only [θm]; linarith [hθ₀.1.2]⟩
  linarith

/-- For $0 < p < p_{\mathrm{crit}}$, the crossing angle strictly exceeds $\pi / 3$. -/
theorem pi_div_three_lt_thetaP {p : ℝ} (hp₀ : 0 < p) (hp : p < pCrit) :
    Real.pi / 3 < thetaP p := by
  rw [thetaP_def]
  have hgap : 0 < Wp p (Real.pi / 3) - Vkern (Real.pi / 3) := by
    rw [Vkern_pi_div_three, ← half_rpow_pCrit, Wp_def, Real.cos_pi_div_three,
      abs_of_pos (by norm_num), sub_pos]
    exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hp
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (((continuous_Wp hp₀).sub continuous_Vkern).continuousAt (x := Real.pi / 3))
    ((Wp p (Real.pi / 3) - Vkern (Real.pi / 3)) / 2) (half_pos hgap)
  refine (lt_min (by linarith [Real.pi_pos])
      (by linarith : Real.pi / 3 < Real.pi / 3 + δ / 2)).trans_le
    (le_csSup ⟨Real.pi / 2, fun _ h ↦ h.1.2⟩
      ⟨⟨le_min (by positivity) (by positivity), min_le_left _ _⟩, fun θ hθ ↦ ?_⟩)
  rcases le_or_gt θ (Real.pi / 3) with hle | hgt
  · exact (Vkern_le_Wp_pCrit ⟨hθ.1, hle⟩).trans (Wp_anti_exp hp₀ hp.le θ)
  · have hd := hball (show dist θ (Real.pi / 3) < δ by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hθ.2.trans (min_le_right _ _)])
    rw [Real.dist_eq, Pi.sub_apply, Pi.sub_apply] at hd; linarith [(abs_lt.mp hd).1]

/-! ### Case I lower bound, strictness, and $N = 3$ equality characterization -/

/-- Case I angular separation condition: every distinct pair of angles is at distance at least
$\pi / 6$ from $\pi / 2$ modulo $\pi$. -/
def IsCaseOneAngles {N : ℕ} (θ : Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → Real.pi / 6 ≤ |modPi (θ i - θ j) - Real.pi / 2|
/-- Definitional expansion of `IsCaseOneAngles`. -/
theorem isCaseOneAngles_def {N : ℕ} (θ : Fin N → ℝ) :
    IsCaseOneAngles θ =
      (∀ i j : Fin N, i ≠ j → Real.pi / 6 ≤ |modPi (θ i - θ j) - Real.pi / 2|) := by rfl
/-- Pointwise characterization of `IsCaseOneAngles`. -/
@[simp] theorem isCaseOneAngles_iff {N : ℕ} {θ : Fin N → ℝ} :
    IsCaseOneAngles θ ↔
      ∀ i j : Fin N, i ≠ j → Real.pi / 6 ≤ |modPi (θ i - θ j) - Real.pi / 2| := Iff.rfl

private lemma sep_fold_Icc {α : ℝ} (hsep : Real.pi / 6 ≤ |modPi α - Real.pi / 2|) :
    (modPi α ∈ Set.Icc 0 (Real.pi / 3)) ∨
      (Real.pi - modPi α ∈ Set.Icc 0 (Real.pi / 3) ∧ modPi α ≠ 0) := by
  have hm := modPi_mem_Ico α; rcases le_or_gt (modPi α) (Real.pi / 2) with h | h
  · rw [abs_of_nonpos (by linarith)] at hsep; exact Or.inl ⟨hm.1, by linarith⟩
  · rw [abs_of_pos (by linarith)] at hsep
    exact Or.inr ⟨⟨by linarith [hm.2], by linarith⟩, by linarith [Real.pi_pos]⟩

private lemma Vkern_le_Wp_of_sep {p α : ℝ} (hp₀ : 0 < p) (hp : p ≤ pCrit)
    (hsep : Real.pi / 6 ≤ |modPi α - Real.pi / 2|) : Vkern α ≤ Wp p α := by
  rw [← Vkern_modPi α, ← Wp_modPi p α]
  rcases sep_fold_Icc hsep with h | ⟨h, _⟩
  · exact (Vkern_le_Wp_pCrit h).trans (Wp_anti_exp hp₀ hp _)
  · rw [← Vkern_pi_sub, ← Wp_pi_sub]; exact (Vkern_le_Wp_pCrit h).trans (Wp_anti_exp hp₀ hp _)

private lemma caseOne_eq_imp_pair_eq {p : ℝ} {N : ℕ} {θ : Fin N → ℝ} (hp₀ : 0 < p)
    (hp : p ≤ pCrit) (hN : Odd N) (hθ : IsCaseOneAngles θ)
    (heq : ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Wp p (θ k - θ l) = ((N : ℝ) - 1) ^ 2 / 2) :
    FV θ = ((N : ℝ) - 1) ^ 2 / 2 ∧
      ∀ k l : Fin N, k ≠ l → Vkern (θ k - θ l) = Wp p (θ k - θ l) := by
  have hle : ∀ k l : Fin N, k ≠ l → Vkern (θ k - θ l) ≤ Wp p (θ k - θ l) := fun k l hkl ↦
    Vkern_le_Wp_of_sep hp₀ hp (hθ k l hkl)
  have hFV_eq : FV θ = ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Wp p (θ k - θ l) :=
    le_antisymm (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l hl ↦
      hle k l (Finset.ne_of_mem_erase hl).symm) (by linarith [prop_54_FV_ge hN θ])
  refine ⟨by linarith, fun k l hkl ↦ ?_⟩; rw [FV_def] at hFV_eq
  have hrow := (Finset.sum_eq_sum_iff_of_le fun a _ ↦ Finset.sum_le_sum fun b hb ↦
    hle a b (Finset.ne_of_mem_erase hb).symm).mp hFV_eq
  exact (Finset.sum_eq_sum_iff_of_le fun j hj ↦ hle k j (Finset.ne_of_mem_erase hj).symm).mp
    (hrow k (Finset.mem_univ k)) l (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩)

private lemma modPi_eq_ternary_of_Vkern_eq_Wp {p α : ℝ} (hp₀ : 0 < p) (hp : p ≤ pCrit)
    (hsep : Real.pi / 6 ≤ |modPi α - Real.pi / 2|) (heq : Vkern α = Wp p α) :
    modPi α = 0 ∨ (Vkern (Real.pi / 3) = Wp p (Real.pi / 3) ∧
      (modPi α = Real.pi / 3 ∨ modPi α = 2 * Real.pi / 3)) := by
  rw [← Vkern_modPi α, ← Wp_modPi p α] at heq
  have chk : ∀ β ∈ Set.Icc 0 (Real.pi / 3), Vkern β = Wp p β →
      β = 0 ∨ (Vkern (Real.pi / 3) = Wp p (Real.pi / 3) ∧ β = Real.pi / 3) := fun β hβ hV ↦ by
    rcases eq_or_lt_of_le hβ.1 with rfl | hpos
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hβ.2 with rfl | hlt
      · exact Or.inr ⟨hV, rfl⟩
      · exact absurd hV ((Vkern_lt_Wp_pCrit ⟨hpos, hlt⟩).trans_le (Wp_anti_exp hp₀ hp _)).ne
  rcases sep_fold_Icc hsep with h | ⟨h, hne⟩
  · exact (chk _ h heq).imp id fun ⟨h3, hβ⟩ ↦ ⟨h3, Or.inl hβ⟩
  · rw [← Vkern_pi_sub, ← Wp_pi_sub] at heq
    rcases chk _ h heq with h0 | ⟨h3, hβ⟩
    · exact absurd (by linarith [(modPi_mem_Ico α).2]) hne
    · exact Or.inr ⟨h3, Or.inr (by linarith)⟩

/-- Case I lower bound: for $0 < p \le p_{\mathrm{crit}}$, odd $N$, and `IsCaseOneAngles θ`,
the angular $p$-frame potential is at least $(N - 1)^2 / 2$. -/
theorem caseOne_sum_Wp_ge {p : ℝ} {N : ℕ} {θ : Fin N → ℝ} (hp₀ : 0 < p) (hp : p ≤ pCrit)
    (hN : Odd N) (hθ : IsCaseOneAngles θ) :
    ((N : ℝ) - 1) ^ 2 / 2 ≤ ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Wp p (θ k - θ l) :=
  (prop_54_FV_ge hN θ).trans <| Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l hl ↦
    Vkern_le_Wp_of_sep hp₀ hp (hθ k l (Finset.ne_of_mem_erase hl).symm)

/-- Strict Case I inequality for $0 < p < p_{\mathrm{crit}}$, odd $N \ge 3$, and
`IsCaseOneAngles θ`. -/
theorem caseOne_sum_Wp_gt_of_lt_pCrit {p : ℝ} {N : ℕ} {θ : Fin N → ℝ} (hp₀ : 0 < p)
    (hp : p < pCrit) (hN : Odd N) (hN3 : 3 ≤ N) (hθ : IsCaseOneAngles θ) :
    ((N : ℝ) - 1) ^ 2 / 2 < ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Wp p (θ k - θ l) := by
  refine lt_of_le_of_ne (caseOne_sum_Wp_ge hp₀ hp.le hN hθ) fun heq ↦ ?_
  obtain ⟨hFV_eq, hpair⟩ := caseOne_eq_imp_pair_eq hp₀ hp.le hN hθ heq.symm
  have hpi3_ne : Vkern (Real.pi / 3) ≠ Wp p (Real.pi / 3) := by
    rw [Vkern_pi_div_three, ← half_rpow_pCrit, Wp_def, Real.cos_pi_div_three,
      abs_of_pos (by norm_num)]
    exact (Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hp).ne
  have hall_one : ∀ k l : Fin N, Vkern (θ k - θ l) = 1 := fun k l ↦ by
    by_cases hkl : k = l
    · subst hkl; simp
    · rcases modPi_eq_ternary_of_Vkern_eq_Wp hp₀ hp.le (hθ k l hkl) (hpair k l hkl) with
        h0 | ⟨h3, _⟩
      · rw [← Vkern_modPi, h0, Vkern_zero]
      · exact absurd h3 hpi3_ne
  have hFV_val : FV θ = (N : ℝ) ^ 2 - (N : ℝ) := by
    rw [FV_eq_full_sum_sub]; simp_rw [hall_one]; simp [sq]
  have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  nlinarith

private lemma ternary_diff_third {f : ℝ → ℝ} (hf_per : ∀ x (k : ℤ), f (x + k * Real.pi) = f x)
    (hf_neg : ∀ x, f (-x) = f x) (hf3 : f (Real.pi / 3) = 1 / 3)
    (hf23 : f (2 * Real.pi / 3) = 1 / 3) {α β : ℝ}
    (hα : modPi α = 0 ∨ modPi α = Real.pi / 3 ∨ modPi α = 2 * Real.pi / 3)
    (hβ : modPi β = 0 ∨ modPi β = Real.pi / 3 ∨ modPi β = 2 * Real.pi / 3)
    (hne : modPi α ≠ modPi β) : f (α - β) = 1 / 3 := by
  have hd : α - β = (modPi α - modPi β) +
      ((⌊α / Real.pi⌋ - ⌊β / Real.pi⌋ : ℤ) : ℝ) * Real.pi := by
    have := eq_modPi_add_floor_mul_pi α; have := eq_modPi_add_floor_mul_pi β; push_cast; linarith
  rw [hd, hf_per]
  rcases hα with h1 | h1 | h1 <;> rcases hβ with h2 | h2 | h2 <;> simp only [h1, h2] at hne ⊢
  · exact absurd rfl hne
  · rw [zero_sub, hf_neg, hf3]
  · rw [zero_sub, hf_neg, hf23]
  · rw [sub_zero, hf3]
  · exact absurd rfl hne
  · rw [show Real.pi / 3 - 2 * Real.pi / 3 = -(Real.pi / 3) by ring, hf_neg, hf3]
  · rw [sub_zero, hf23]
  · rw [show 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 by ring, hf3]
  · exact absurd rfl hne

private lemma caseOne_eq_imp_ternary {N : ℕ} {θ : Fin N → ℝ} (hN : Odd N) (hθ : IsCaseOneAngles θ)
    (i₀ : Fin N)
    (heq : ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Wp pCrit (θ k - θ l) = ((N : ℝ) - 1) ^ 2 / 2) :
    let a := (Finset.univ.filter (fun i ↦ modPi (θ i - θ i₀) = 0)).card
    let b := (Finset.univ.filter (fun i ↦ modPi (θ i - θ i₀) = Real.pi / 3)).card
    let c := (Finset.univ.filter (fun i ↦ modPi (θ i - θ i₀) = 2 * Real.pi / 3)).card
    (∀ i : Fin N, modPi (θ i - θ i₀) = 0 ∨ modPi (θ i - θ i₀) = Real.pi / 3 ∨
      modPi (θ i - θ i₀) = 2 * Real.pi / 3) ∧
      a + b + c = N ∧ ((N : ℝ) - 1) ^ 2 / 2 = (5 / 9) * (N : ℝ) ^ 2 - (N : ℝ) +
        (2 / 9) * (((a : ℝ) - b) ^ 2 + ((a : ℝ) - c) ^ 2 + ((b : ℝ) - c) ^ 2) := by
  classical
  obtain ⟨hFV_eq, hpair⟩ := caseOne_eq_imp_pair_eq pCrit_pos le_rfl hN hθ heq
  let u : Fin N → ℝ := fun i ↦ modPi (θ i - θ i₀)
  let cnt : ℝ → ℕ := fun v ↦ (Finset.univ.filter (fun i ↦ u i = v)).card
  have htri : ∀ i : Fin N, u i = 0 ∨ u i = Real.pi / 3 ∨ u i = 2 * Real.pi / 3 := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; left; simp [u]
    · rcases modPi_eq_ternary_of_Vkern_eq_Wp pCrit_pos le_rfl (hθ i i₀ hi) (hpair i i₀ hi) with
        h0 | ⟨_, h⟩
      · exact Or.inl h0
      · exact Or.inr h
  have h03 : (0 : ℝ) ≠ Real.pi / 3 := by positivity
  have h023 : (0 : ℝ) ≠ 2 * Real.pi / 3 := by positivity
  have h323 : Real.pi / 3 ≠ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have htri_sum : ∀ f : ℝ → ℝ, (∑ i : Fin N, f (u i)) =
      (cnt 0 : ℝ) * f 0 + (cnt (Real.pi / 3) : ℝ) * f (Real.pi / 3) +
        (cnt (2 * Real.pi / 3) : ℝ) * f (2 * Real.pi / 3) := fun f ↦ by
    have hpt : ∀ i : Fin N, f (u i) = (if u i = 0 then f 0 else 0) +
        (if u i = Real.pi / 3 then f (Real.pi / 3) else 0) +
        (if u i = 2 * Real.pi / 3 then f (2 * Real.pi / 3) else 0) := fun i ↦ by
      rcases htri i with h | h | h <;>
        simp [u, h, h03, h023, h323, h03.symm, h023.symm, h323.symm]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  have habc : cnt 0 + cnt (Real.pi / 3) + cnt (2 * Real.pi / 3) = N := by
    have hs := htri_sum (fun _ ↦ 1); simp at hs; exact_mod_cast hs.symm
  have hVpair : ∀ k l : Fin N,
      Vkern (θ k - θ l) = (1 / 3 : ℝ) + if u k = u l then (2 / 3 : ℝ) else 0 := fun k l ↦ by
    by_cases heq' : u k = u l
    · have hd : θ k - θ l = (u k - u l) +
          ((⌊(θ k - θ i₀) / Real.pi⌋ - ⌊(θ l - θ i₀) / Real.pi⌋ : ℤ) : ℝ) * Real.pi := by
        have := eq_modPi_add_floor_mul_pi (θ k - θ i₀)
        have := eq_modPi_add_floor_mul_pi (θ l - θ i₀); dsimp only [u]; push_cast; linarith
      rw [hd, Vkern_int_mul_pi, heq', sub_self, Vkern_zero, ite_eq_left_iff.mpr fun h ↦
        absurd rfl h]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq', add_zero,
        show θ k - θ l = (θ k - θ i₀) - (θ l - θ i₀) by ring]
      exact ternary_diff_third Vkern_int_mul_pi Vkern_neg Vkern_pi_div_three
        Vkern_two_pi_div_three (htri k) (htri l) heq'
  have hrow : ∀ k : Fin N, (∑ l : Fin N, if u k = u l then (2 / 3 : ℝ) else 0) =
      (2 / 3 : ℝ) * (cnt (u k) : ℝ) := fun k ↦ by
    rw [← Finset.sum_filter, show (Finset.univ.filter fun l ↦ u k = u l) =
      Finset.univ.filter fun l ↦ u l = u k from by ext l; simp [eq_comm],
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨htri, habc, ?_⟩; rw [← hFV_eq, FV_eq_full_sum_sub]
  simp_rw [hVpair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hrow, ← Finset.mul_sum, htri_sum (fun v ↦ (cnt v : ℝ))]
  have hNr : (N : ℝ) = (cnt 0 : ℝ) + (cnt (Real.pi / 3) : ℝ) + (cnt (2 * Real.pi / 3) : ℝ) := by
    exact_mod_cast habc.symm
  rw [hNr]; dsimp only [cnt, u]; ring

/-- Strict Case I inequality at $p = p_{\mathrm{crit}}$ for odd $N \ge 5$ and
`IsCaseOneAngles θ`. -/
theorem caseOne_sum_Wp_pCrit_gt_of_ge_five {N : ℕ} {θ : Fin N → ℝ} (hN : Odd N) (hN5 : 5 ≤ N)
    (hθ : IsCaseOneAngles θ) :
    ((N : ℝ) - 1) ^ 2 / 2 < ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Wp pCrit (θ k - θ l) := by
  refine lt_of_le_of_ne (caseOne_sum_Wp_ge pCrit_pos le_rfl hN hθ) fun heq ↦ ?_
  let i₀ : Fin N := ⟨0, by omega⟩
  obtain ⟨_, _, hFV_tri⟩ := caseOne_eq_imp_ternary hN hθ i₀ heq.symm
  have hN_real : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
  nlinarith [hFV_tri, sq_nonneg ((Finset.univ.filter (fun i ↦ modPi (θ i - θ i₀) = 0)).card -
      ((Finset.univ.filter (fun i ↦ modPi (θ i - θ i₀) = Real.pi / 3)).card : ℝ)),
    sq_nonneg ((Finset.univ.filter (fun i ↦ modPi (θ i - θ i₀) = 0)).card -
      ((Finset.univ.filter (fun i ↦ modPi (θ i - θ i₀) = 2 * Real.pi / 3)).card : ℝ)),
    sq_nonneg ((Finset.univ.filter (fun i ↦ modPi (θ i - θ i₀) = Real.pi / 3)).card -
      ((Finset.univ.filter (fun i ↦ modPi (θ i - θ i₀) = 2 * Real.pi / 3)).card : ℝ))]

/-- Strict Case I inequality for all $0 < p \le p_{\mathrm{crit}}$, odd $N \ge 5$, and
`IsCaseOneAngles θ`. -/
theorem caseOne_sum_Wp_gt_of_ge_five {p : ℝ} {N : ℕ} {θ : Fin N → ℝ} (hp₀ : 0 < p)
    (hp : p ≤ pCrit) (hN : Odd N) (hN5 : 5 ≤ N) (hθ : IsCaseOneAngles θ) :
    ((N : ℝ) - 1) ^ 2 / 2 < ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Wp p (θ k - θ l) :=
  (caseOne_sum_Wp_pCrit_gt_of_ge_five hN hN5 hθ).trans_le
    (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ Wp_anti_exp hp₀ hp (θ k - θ l))

/-- At $(N, p) = (3, p_{\mathrm{crit}})$ under `IsCaseOneAngles θ`, the angular potential attains
its minimum $2$ if and only if the shifted modulo-$\pi$ angles equal
$\{0, \pi / 3, 2\pi / 3\}$. -/
theorem caseOne_sum_Wp_eq_iff_N3 {θ : Fin 3 → ℝ} (hθ : IsCaseOneAngles θ) :
    (∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, Wp pCrit (θ k - θ l)) = 2 ↔
      Finset.image (fun i : Fin 3 ↦ modPi (θ i - θ 0)) Finset.univ =
        {0, Real.pi / 3, 2 * Real.pi / 3} := by
  set u : Fin 3 → ℝ := fun i ↦ modPi (θ i - θ 0)
  constructor
  · intro heq; classical
    obtain ⟨htri, habc, hFV_tri⟩ := caseOne_eq_imp_ternary (N := 3) ⟨1, rfl⟩ hθ 0
      (by rw [heq]; norm_num)
    set a := (Finset.univ.filter (fun i : Fin 3 ↦ modPi (θ i - θ 0) = 0)).card
    set b := (Finset.univ.filter (fun i : Fin 3 ↦ modPi (θ i - θ 0) = Real.pi / 3)).card
    set c := (Finset.univ.filter (fun i : Fin 3 ↦ modPi (θ i - θ 0) = 2 * Real.pi / 3)).card
    have hsq : ((a : ℝ) - b) ^ 2 + ((a : ℝ) - c) ^ 2 + ((b : ℝ) - c) ^ 2 = 0 := by
      norm_num at hFV_tri; exact hFV_tri
    have hxy : ∀ x y z : ℝ, (x - y) ^ 2 + (x - z) ^ 2 + (y - z) ^ 2 = 0 → x = y ∧ x = z :=
      fun x y z h ↦ ⟨eq_of_sub_eq_zero <| sq_eq_zero_iff.mp <|
          le_antisymm (by nlinarith [sq_nonneg (x - z), sq_nonneg (y - z)]) (sq_nonneg _),
        eq_of_sub_eq_zero <| sq_eq_zero_iff.mp <|
          le_antisymm (by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z)]) (sq_nonneg _)⟩
    obtain ⟨hab, hac⟩ := hxy a b c hsq
    have hab' : a = b := Nat.cast_injective hab; have hac' : a = c := Nat.cast_injective hac
    have hpos : 0 < a ∧ 0 < b ∧ 0 < c := by omega
    refine Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; simpa using htri i
    · have hit : ∀ {v : ℝ}, 0 < (Finset.univ.filter (fun i : Fin 3 ↦ u i = v)).card →
          v ∈ Finset.image u Finset.univ := fun {v} hv ↦ by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hv
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
      rcases (by simpa using hx : x = 0 ∨ x = Real.pi / 3 ∨ x = 2 * Real.pi / 3) with
        rfl | rfl | rfl
      · exact hit hpos.1
      · exact hit hpos.2.1
      · exact hit hpos.2.2
  · intro himg
    have hcard : ({0, Real.pi / 3, 2 * Real.pi / 3} : Finset ℝ).card = 3 := by
      simp [Finset.card_insert_of_notMem, (by positivity : (0 : ℝ) ≠ Real.pi / 3),
        (by positivity : (0 : ℝ) ≠ 2 * Real.pi / 3),
        (by linarith [Real.pi_pos] : Real.pi / 3 ≠ 2 * Real.pi / 3)]
    have hinj : Function.Injective u := fun i j hij ↦
      (Finset.card_image_iff.mp (by rw [himg, hcard, Finset.card_univ, Fintype.card_fin]))
        (Finset.mem_univ i) (Finset.mem_univ j) hij
    have htri : ∀ i : Fin 3, u i = 0 ∨ u i = Real.pi / 3 ∨ u i = 2 * Real.pi / 3 := fun i ↦ by
      simpa [himg] using Finset.mem_image_of_mem u (Finset.mem_univ i)
    have hWp3 : Wp pCrit (Real.pi / 3) = 1 / 3 := by
      rw [Wp_def, Real.cos_pi_div_three, abs_of_pos (by norm_num), half_rpow_pCrit]
    have hWp23 : Wp pCrit (2 * Real.pi / 3) = 1 / 3 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Wp_pi_sub, hWp3]
    have hrow : ∀ k : Fin 3, ∑ l ∈ Finset.univ.erase k, Wp pCrit (θ k - θ l) = 2 / 3 := fun k ↦ by
      have hconst : ∀ l ∈ Finset.univ.erase k, Wp pCrit (θ k - θ l) = 1 / 3 := fun l hl ↦ by
        rw [show θ k - θ l = (θ k - θ 0) - (θ l - θ 0) by ring]
        exact ternary_diff_third (Wp_int_mul_pi pCrit) (Wp_neg pCrit) hWp3 hWp23 (htri k) (htri l)
          (hinj.ne (Finset.ne_of_mem_erase hl).symm)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      norm_num
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num

end Papers.arxiv_2212_04444

end
