module

public import PaperLib.Analysis.UnboundedOperator.RobertsonSchrodinger
public import Papers.arxiv_2202_05006.ComplexityAlgebraInf
public import Papers.arxiv_2202_05006.DispersionBound
public import Papers.arxiv_2202_05006.Equivalence
public import Papers.arxiv_2202_05006.KrylovDefs
public import Papers.arxiv_2202_05006.KrylovInfDefs
public import Papers.arxiv_2202_05006.ModelsInf

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hörnedal, Nicoletta Carabba,
   Apollonas S. Matsoukas-Roubeas, Adolfo del Campo, "Ultimate Speed Limits to the Growth of
   Operator Complexity", arXiv:2202.05006 (v2), https://arxiv.org/abs/2202.05006, DOI:
   https://doi.org/10.1038/s42005-022-00985-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Infinite-Dimensional Equivalence of Saturation and Complexity Algebra Closure

Infinite-dimensional (`D = \infty`) counterpart of `Equivalence.lean` on `KrylovSpaceInf` and
`krylovCoreInf` (`KCbound.tex:361, 370, 818–939`): Lemma 2 (`adKCoreInf`), trajectory
uniqueness and forward deviation, necessity (`prop_nec_inf`, `prop1_inf`), sufficiency with norm,
TFAE equivalences, and Remark 1.
-/

noncomputable section

open Filter QuantumInformation
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2202_05006

public section

/-! ### 1. Infinite-Dimensional Lemma 2 on `krylovCoreInf` (`KCbound.tex:896`) -/

/-- Iterated Liouvillian adjoint $\mathrm{ad}_{\mathcal{L}}^k(\mathcal{K})$ on `krylovCoreInf`. -/
def adKCoreInf (b : ℕ → ℝ) (k : ℕ) : krylovCoreInf →ₗ[ℂ] krylovCoreInf :=
  adPow (liouvillianCoreInf b) k complexityCoreInf

lemma adKCoreInf_def (b : ℕ → ℝ) (k : ℕ) :
    adKCoreInf b k = adPow (liouvillianCoreInf b) k complexityCoreInf := by unfold adKCoreInf; rfl

@[simp] lemma adKCoreInf_zero (b : ℕ → ℝ) : adKCoreInf b 0 = complexityCoreInf := by
  rw [adKCoreInf_def, adPow_zero]

lemma adKCoreInf_succ (b : ℕ → ℝ) (k : ℕ) :
    adKCoreInf b (k + 1) = commutatorOp (liouvillianCoreInf b) (adKCoreInf b k) := by
  rw [adKCoreInf_def, adKCoreInf_def, adPow_succ, commutatorOp_def]; rfl

/-- $\mathbb{L}^1(\mathcal{K}) = -\mathcal{B}$ on `krylovCoreInf`. -/
theorem adKCoreInf_one_eq_neg_conjugateCoreInf (b : ℕ → ℝ) :
    adKCoreInf b 1 = -conjugateCoreInf b := by
  rw [adKCoreInf_succ, adKCoreInf_zero, commutatorOp_skew,
    commutatorOp_complexityCoreInf_liouvillianCoreInf]

private lemma comm_liouvillianCoreInf_conjugateCoreInf' {b : ℕ → ℝ} (hb0 : b 0 = 0) :
    commutatorOp (liouvillianCoreInf b) (conjugateCoreInf b) = tildeKCoreInf b := by
  rw [liouvillianCoreInf_def, conjugateCoreInf_def, commutatorOp_add_left, commutatorOp_sub_right,
    commutatorOp_sub_right, commutatorOp_self, commutatorOp_self, commutatorOp_skew
    (raisingCoreInf b), tildeKCoreInf_eq_two_comm_lowering_raising hb0, two_smul]; abel

/-- $\mathbb{L}^2(\mathcal{K}) = -\tilde{\mathcal{K}}$ on `krylovCoreInf` when `b 0 = 0`. -/
theorem adKCoreInf_two_eq_neg_tildeKCoreInf {b : ℕ → ℝ} (hb0 : b 0 = 0) :
    adKCoreInf b 2 = -tildeKCoreInf b := by
  rw [adKCoreInf_succ, adKCoreInf_one_eq_neg_conjugateCoreInf, commutatorOp_neg_right,
    comm_liouvillianCoreInf_conjugateCoreInf' hb0]

private lemma lemma_2_pair_inf {b : ℕ → ℝ} {α γ : ℝ} (hb0 : b 0 = 0)
    (hclosed : IsComplexityAlgebraClosedInf b α γ) (n : ℕ) :
    (1 ≤ n → adKCoreInf b (2 * n) = (((-1 : ℝ) ^ n * α ^ (n - 1) : ℝ) : ℂ) • tildeKCoreInf b) ∧
    adKCoreInf b (2 * n + 1) = (((-1 : ℝ) ^ (n + 1) * α ^ n : ℝ) : ℂ) • conjugateCoreInf b := by
  induction n with
  | zero => exact ⟨fun h ↦ absurd h (by decide), by
      rw [Nat.mul_zero, zero_add, adKCoreInf_one_eq_neg_conjugateCoreInf]; simp [neg_one_smul ℂ]⟩
  | succ k ih =>
    have hcl := algebra_closure_inf hb0 hclosed
    have hev : adKCoreInf b (2 * (k + 1)) =
        (((-1 : ℝ) ^ (k + 1) * α ^ k : ℝ) : ℂ) • tildeKCoreInf b := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, adKCoreInf_succ, ih.2,
        commutatorOp_smul_right, hcl.1]
    refine ⟨fun _ ↦ hev, ?_⟩
    rw [adKCoreInf_succ, hev, commutatorOp_smul_right, commutatorOp_skew, hcl.2.1,
      ← neg_one_smul ℂ ((α : ℂ) • conjugateCoreInf b), smul_smul, smul_smul]
    congr 1; push_cast; rw [pow_succ (-1 : ℂ), pow_succ (α : ℂ)]; ring

/-- Infinite-dimensional Lemma 2 (`KCbound.tex:896`, even powers, repaired for $n \ge 1$). -/
theorem lemma_2_even_inf {b : ℕ → ℝ} {α γ : ℝ} (hb0 : b 0 = 0)
    (hclosed : IsComplexityAlgebraClosedInf b α γ) {n : ℕ} (hn : 1 ≤ n) :
    adKCoreInf b (2 * n) = (((-1 : ℝ) ^ n * α ^ (n - 1) : ℝ) : ℂ) • tildeKCoreInf b :=
  (lemma_2_pair_inf hb0 hclosed n).1 hn

/-- Infinite-dimensional Lemma 2 (`KCbound.tex:896`, odd powers). -/
theorem lemma_2_odd_inf {b : ℕ → ℝ} {α γ : ℝ} (hb0 : b 0 = 0)
    (hclosed : IsComplexityAlgebraClosedInf b α γ) (n : ℕ) :
    adKCoreInf b (2 * n + 1) = (((-1 : ℝ) ^ (n + 1) * α ^ n : ℝ) : ℂ) • conjugateCoreInf b :=
  (lemma_2_pair_inf hb0 hclosed n).2

/-- Infinite-dimensional Lemma 2 (`KCbound.tex:896`, $\alpha = 0$ specialization). -/
theorem lemma_2_alpha_zero_inf {b : ℕ → ℝ} {γ : ℝ} (hb0 : b 0 = 0)
    (hclosed : IsComplexityAlgebraClosedInf b 0 γ) : adKCoreInf b 1 = -conjugateCoreInf b ∧
    adKCoreInf b 2 = -((γ : ℂ) • LinearMap.id) ∧ ∀ n : ℕ, 3 ≤ n → adKCoreInf b n = 0 := by
  have h2 : adKCoreInf b 2 = -((γ : ℂ) • LinearMap.id) := by
    rw [adKCoreInf_two_eq_neg_tildeKCoreInf hb0,
      (isComplexityAlgebraClosedInf_iff_core b 0 γ).mp hclosed]; simp
  refine ⟨adKCoreInf_one_eq_neg_conjugateCoreInf b, h2, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; induction m with
  | zero => rw [zero_add, adKCoreInf_succ, h2, commutatorOp_neg_right, commutatorOp_smul_right,
      commutatorOp_id_right]; simp
  | succ k ih => rw [show k + 1 + 3 = (k + 3) + 1 by omega, adKCoreInf_succ, ih (by omega),
      commutatorOp_zero_right]

/-- Nontrivial infinite-dimensional $\alpha = 0, \gamma = 2$ witness for `hwLanczos 1`. -/
theorem lemma_2_alpha_zero_hwLanczos_one_witness :
    adKCoreInf (hwLanczos 1) 2 = (-2 : ℂ) • LinearMap.id ∧ adKCoreInf (hwLanczos 1) 2 ≠ 0 := by
  have heq : adKCoreInf (hwLanczos 1) 2 = (-2 : ℂ) • LinearMap.id := by
    rw [(lemma_2_alpha_zero_inf (hwLanczos_zero 1) hwLanczos_one_core_witness.2.1).2.1]
    ext; simp
  refine ⟨heq, fun h0 ↦ ?_⟩
  have hk := congrArg (fun T : krylovCoreInf →ₗ[ℂ] krylovCoreInf ↦
    ((T ⟨ketInf 0, ketInf_mem_krylovCoreInf 0⟩ : krylovCoreInf) : KrylovSpaceInf) 0) h0
  simp only [heq, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, ketInf_apply, ↓reduceIte, mul_one, LinearMap.zero_apply,
    Submodule.coe_zero, lp.coeFn_zero, Pi.zero_apply] at hk; norm_num at hk

/-! ### 2. Trajectory Uniqueness and Forward Deviation (`KCbound.tex:905–930`) -/

/-- Uniqueness of infinite-dimensional Krylov trajectories under linear Lanczos growth. -/
theorem isKrylovTrajectoryInf_unique {b : ℕ → ℝ} {φ₁ φ₂ : ℕ → ℝ → ℝ}
    (hgrow : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, |b n| ≤ A * ((n : ℝ) + 1))
    (h1 : IsKrylovTrajectoryInf b φ₁) (h2 : IsKrylovTrajectoryInf b φ₂) : φ₁ = φ₂ := by
  obtain ⟨A, hA, hAb⟩ := hgrow
  let u : ℕ → ℝ → ℝ := fun n s ↦ φ₁ n s - φ₂ n s
  let E : ℕ → ℝ → ℝ := fun N s ↦ ∑ n ∈ Finset.range (N + 1), u n s ^ 2
  have hu_d (n : ℕ) (s : ℝ) : HasDerivAt (u n)
      ((if 0 < n then b n * u (n - 1) s else 0) - b (n + 1) * u (n + 1) s) s :=
    ((h1.hasDerivAt_amp n s).sub (h2.hasDerivAt_amp n s)).congr_deriv
      (by split_ifs <;> simp only [u] <;> ring)
  have hE_d (N : ℕ) (s : ℝ) : HasDerivAt (E N) (-2 * b (N + 1) * u N s * u (N + 1) s) s := by
    induction N with
    | zero => rw [show E 0 = fun t ↦ u 0 t ^ 2 from by ext; simp [E]]
              exact ((hu_d 0 s).pow 2).congr_deriv (by simp; ring)
    | succ k ih =>
      rw [show E (k + 1) = fun t ↦ E k t + u (k + 1) t ^ 2 from by
        ext; simp [E, Finset.sum_range_succ]]
      exact (ih.add ((hu_d _ s).pow 2)).congr_deriv (by simp; ring)
  have hle (s : ℝ) (n : ℕ) : u n s ^ 2 ≤ 2 * φ₁ n s ^ 2 + 2 * φ₂ n s ^ 2 := by
    dsimp only [u]; nlinarith [sq_nonneg (φ₁ n s + φ₂ n s)]
  have hmaj (s : ℝ) := ((h1.summable_sq s).mul_left 2).add ((h2.summable_sq s).mul_left 2)
  have hsum (s : ℝ) := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (hle s) (hmaj s)
  have hts (s : ℝ) : ∑' n, u n s ^ 2 ≤ 4 := by
    have h' := (hsum s).tsum_le_tsum (hle s) (hmaj s)
    rw [Summable.tsum_add ((h1.summable_sq s).mul_left 2) ((h2.summable_sq s).mul_left 2),
      tsum_mul_left, tsum_mul_left, (h1.hasSum_sq_one s).tsum_eq,
      (h2.hasSum_sq_one s).tsum_eq] at h'; linarith
  have hE0 (M : ℕ) (t : ℝ) : E M t = 0 := by
    by_contra hne
    have hEM : 0 < E M t := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hne)
    let w : ℕ → ℝ := fun N ↦ (A * ((N : ℝ) + 2))⁻¹
    have hw (N : ℕ) : 0 ≤ w N := by dsimp [w]; positivity
    have hbd (K : ℕ) : (∑ N ∈ Finset.Ico M K, w N) * E M t ≤ 8 * |t| := by
      let S : ℝ → ℝ := fun s ↦ ∑ N ∈ Finset.Ico M K, w N * E N s
      have hSd (s : ℝ) : HasDerivAt S
          (∑ N ∈ Finset.Ico M K, w N * (-2 * b (N + 1) * u N s * u (N + 1) s)) s :=
        HasDerivAt.fun_sum fun N _ ↦ (hE_d N s).const_mul (w N)
      have hSn (s : ℝ) : ‖deriv S s‖ ≤ 8 := by
        rw [(hSd s).deriv, Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun N ↦
            u N s ^ 2 + u (N + 1) s ^ 2) fun N _ ↦ ?_).trans ?_
        · rw [show |w N * (-2 * b (N + 1) * u N s * u (N + 1) s)| = (w N * |b (N + 1)|) *
            (2 * |u N s| * |u (N + 1) s|) by
              simp only [abs_mul, abs_neg, abs_two, abs_of_nonneg (hw N)]; ring]
          have hwb : w N * |b (N + 1)| ≤ 1 := by
            have hle' : |b (N + 1)| ≤ A * ((N : ℝ) + 2) := by
              simpa [add_assoc, one_add_one_eq_two] using hAb (N + 1)
            exact (mul_le_mul_of_nonneg_left hle' (hw N)).trans_eq (inv_mul_cancel₀ (by positivity))
          refine (mul_le_mul hwb ?_ (by positivity) zero_le_one).trans_eq (one_mul _)
          nlinarith [sq_nonneg (|u N s| - |u (N + 1) s|), sq_abs (u N s), sq_abs (u (N + 1) s)]
        · rw [Finset.sum_add_distrib]
          have hs2 := (hsum s).sum_le_tsum ((Finset.Ico M K).image Nat.succ) fun _ _ ↦ sq_nonneg _
          rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.succ.inj h] at hs2
          linarith [(hsum s).sum_le_tsum (Finset.Ico M K) fun _ _ ↦ sq_nonneg _, hs2, hts s]
      have hS0 : S 0 = 0 := Finset.sum_eq_zero fun N _ ↦ mul_eq_zero_of_right _ <|
        Finset.sum_eq_zero fun n _ ↦ by rcases n with _ | _ <;>
          simp [u, h1.init_zero, h2.init_zero, h1.init_succ, h2.init_succ]
      have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦
        (hSd s).differentiableAt) (fun s _ ↦ hSn s) (Set.mem_univ 0) (Set.mem_univ t)
      rw [hS0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hw _) (Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _))] at hmv
      refine le_trans ?_ hmv; rw [Finset.sum_mul]; exact Finset.sum_le_sum fun N hN ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
          (Nat.add_le_add_right (Finset.mem_Ico.mp hN).1 1)) fun _ _ _ ↦ sq_nonneg _) (hw N)
    have hws : Summable w := summable_of_sum_range_le hw
      (c := (∑ n ∈ Finset.range M, w n) + 8 * |t| / E M t) fun K ↦ by
        by_cases hKM : K ≤ M
        · linarith [Finset.sum_le_sum_of_subset_of_nonneg (f := w) (Finset.range_mono hKM)
            fun _ _ _ ↦ hw _, show 0 ≤ 8 * |t| / E M t by positivity]
        · rw [← Finset.sum_range_add_sum_Ico w (by omega : M ≤ K)]
          linarith [(le_div_iff₀ hEM).mpr (hbd K)]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp <| (hws.mul_left A).congr
      fun n ↦ by dsimp [w]; field_simp [hA.ne']; push_cast; ring)
  ext n t; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ((Finset.single_le_sum (f := fun k ↦
    u k t ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans_eq
      (hE0 n t)) (sq_nonneg _)))

private lemma b_eq_hwLanczos_of_alpha_zero {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b) {γ : ℝ}
    (hq : IsQuadraticLanczos ⊤ b 0 γ) :
    0 < Real.sqrt (γ / 2) ∧ b = hwLanczos (Real.sqrt (γ / 2)) := by
  have _ := gamma_pos_of_isStrictLanczosSeq (by norm_num) hb hq
  refine ⟨Real.sqrt_pos.mpr (by positivity), funext fun n ↦ ?_⟩
  rw [b_eq_sqrt_of_isQuadraticLanczos hb.toIsLanczosSeq hq le_top, hwLanczos_apply,
    ← Real.sqrt_mul (by positivity : 0 ≤ γ / 2)]; congr 1; ring

private lemma b_eq_sykLanczos_of_pos {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b) {α γ : ℝ}
    (hα : 0 < α) (hq : IsQuadraticLanczos ⊤ b α γ) :
    0 < 2 * γ / α ∧ 0 < Real.sqrt α / 2 ∧ b = sykLanczos (2 * γ / α) (Real.sqrt α / 2) := by
  have _ := gamma_pos_of_isStrictLanczosSeq (by norm_num) hb hq
  refine ⟨by positivity, by positivity, funext fun n ↦ ?_⟩; rcases n with _ | m
  · rw [hb.toIsLanczosSeq.b_zero, sykLanczos_zero]
  · rw [b_eq_sqrt_of_isQuadraticLanczos hb.toIsLanczosSeq hq le_top, sykLanczos_succ,
      show Real.sqrt α / 2 = Real.sqrt (α / 4) from by rw [Real.sqrt_div hα.le,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by positivity : 0 ≤ α / 4)]; congr 1; push_cast; field_simp [hα.ne']; ring

private lemma linear_growth_of_isQuadraticLanczos_top {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b)
    {α γ : ℝ} (hq : IsQuadraticLanczos ⊤ b α γ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, |b n| ≤ A * ((n : ℝ) + 1) := by
  rcases eq_or_lt_of_le (alpha_nonneg_of_isQuadraticLanczos_top hb.toIsLanczosSeq hq) with rfl | hα
  · obtain ⟨hν, hb_eq⟩ := b_eq_hwLanczos_of_alpha_zero hb hq; refine ⟨Real.sqrt (γ / 2), hν, ?_⟩
    intro n; rw [hb_eq, hwLanczos_apply, abs_of_nonneg (mul_nonneg hν.le (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩) hν.le
  · obtain ⟨hη, hν, hb_eq⟩ := b_eq_sykLanczos_of_pos hb hα hq
    refine ⟨Real.sqrt α / 2 * (1 + 2 * γ / α), by positivity, fun n ↦ ?_⟩; rcases n with _ | m
    · rw [hb_eq, sykLanczos_zero, abs_zero]; positivity
    · rw [hb_eq, sykLanczos_succ, abs_of_nonneg (by positivity), mul_assoc, Nat.cast_add,
        Nat.cast_one, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity,
        (mul_le_mul (by nlinarith [hη.le, Nat.cast_nonneg (α := ℝ) m] : (m : ℝ) + 1 ≤ _)
          (by nlinarith [hη.le, Nat.cast_nonneg (α := ℝ) m] : (m : ℝ) + 2 * γ / α ≤ _)
          (by positivity) (by positivity)).trans_eq (sq _).symm⟩) hν.le

/-- When `α = 0`, any infinite-dimensional trajectory for `b` equals `hwAmp √(γ/2)`. -/
theorem isKrylovTrajectoryInf_eq_hwAmp_of_alpha_zero {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b)
    {γ : ℝ} (hq : IsQuadraticLanczos ⊤ b 0 γ) {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ) : φ = hwAmp (Real.sqrt (γ / 2)) :=
  isKrylovTrajectoryInf_unique (linear_growth_of_isQuadraticLanczos_top hb hq) h
    ((b_eq_hwLanczos_of_alpha_zero hb hq).2.symm ▸ hw_isKrylovTrajectoryInf (Real.sqrt (γ / 2)))

/-- When `0 < α`, any infinite-dimensional trajectory for `b` equals `sykAmp (2γ/α) (√α/2)`. -/
theorem isKrylovTrajectoryInf_eq_sykAmp_of_pos {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b)
    {α γ : ℝ} (hα : 0 < α) (hq : IsQuadraticLanczos ⊤ b α γ) {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ) : φ = sykAmp (2 * γ / α) (Real.sqrt α / 2) :=
  let ⟨hη, _, hb_eq⟩ := b_eq_sykLanczos_of_pos hb hα hq
  isKrylovTrajectoryInf_unique (linear_growth_of_isQuadraticLanczos_top hb hq) h
    (hb_eq.symm ▸ syk_isKrylovTrajectoryInf (2 * γ / α) (Real.sqrt α / 2) hη)

private lemma complex_I_mul_liouvillianInf_stateOfAmpInf_apply {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) (n : ℕ) :
    Complex.I * (liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf) n =
      Complex.I ^ n * ((deriv (φ n) t : ℝ) : ℂ) := by
  rw [liouvillianInf_apply, (h.hasDerivAt_amp n t).deriv]; rcases n with _ | m
  · simp only [↓reduceIte, stateOfAmpInf_apply, zero_add, pow_one, pow_zero, lt_self_iff_false,
      zero_sub, Complex.ofReal_neg, Complex.ofReal_mul, one_mul]
    rw [mul_left_comm Complex.I (b 1 : ℂ), ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]; ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, stateOfAmpInf_apply,
      Nat.add_sub_cancel, Nat.zero_lt_succ, Complex.ofReal_sub, Complex.ofReal_mul]
    rw [show Complex.I ^ (m + 2) = -(Complex.I ^ m) by
      rw [pow_succ, pow_succ, mul_assoc, Complex.I_mul_I]; ring, pow_succ]; ring

private lemma hwAmp_ode_step (ν : ℝ) (n : ℕ) (t : ℝ) :
    ((n : ℝ) - (ν * t) ^ 2) * hwAmp ν n t = t * deriv (hwAmp ν n) t := by
  rw [(hw_hasDerivAt_amp ν n t).deriv]; rcases n with _ | m
  · simp [hwLanczos_apply, hwAmp_apply]; ring
  · simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, hwLanczos_apply, hwAmp_apply,
      Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), pow_succ']
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < ((m + 1 : ℕ) : ℝ))).ne',
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))).ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg (m + 1))]; push_cast; ring

private lemma sykAmp_ode_step {η ν : ℝ} (hη : 0 < η) (hν : ν ≠ 0) (n : ℕ) (t : ℝ) :
    ((n : ℝ) - η * Real.sinh (ν * t) ^ 2) * sykAmp η ν n t =
      (Real.sinh (ν * t) * Real.cosh (ν * t) / ν) * deriv (sykAmp η ν n) t := by
  rw [(syk_hasDerivAt_amp η ν hη n t).deriv]
  have hc : Real.cosh (ν * t) ≠ 0 := (Real.cosh_pos _).ne'
  have hcs' : Real.cosh (ν * t) ^ 2 = 1 + Real.sinh (ν * t) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (ν * t)]
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_sub, lt_self_iff_false, ↓reduceIte, zero_add, sykLanczos_succ,
      one_mul, sykAmp_apply, sykPoch_zero, sykPoch_succ, add_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, div_one, Real.sqrt_one, pow_zero, pow_one,
      Real.tanh_eq_sinh_div_cosh]; field_simp [hν, hc]; rw [Real.sq_sqrt hη.le]; ring
  · have hs (k : ℕ) : Real.sqrt (sykPoch η (k + 1) / ((k + 1).factorial : ℝ)) = Real.sqrt
        ((k : ℝ) + η) / Real.sqrt ((k : ℝ) + 1) * Real.sqrt (sykPoch η k / (k.factorial : ℝ)) := by
      rw [sykPoch_succ, Nat.factorial_succ, Nat.cast_mul, show sykPoch η k * (η + k) /
        (((k + 1 : ℕ) : ℝ) * k.factorial) = ((k : ℝ) + η) / (k + 1) *
          (sykPoch η k / k.factorial) by push_cast; field_simp; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
    have hpos := fun (x : ℝ) (hx : 0 < x) ↦ (Real.sqrt_pos.mpr hx).ne'
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, sykLanczos_succ, sykAmp_apply,
      Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring, Real.sqrt_mul
      (by positivity : 0 ≤ (m : ℝ) + 1), Real.sqrt_mul (by positivity : 0 ≤ (m : ℝ) + 2), hs m,
      hs (m + 1), pow_succ _ (m + 1), pow_succ _ m, Real.tanh_eq_sinh_div_cosh]
    field_simp [hν, hc, hpos _ (by positivity : 0 < (m : ℝ) + 1), hpos _ (by positivity :
      0 < (m : ℝ) + η), hpos _ (by positivity : 0 < (m : ℝ) + 1 + η),
      hpos _ (by positivity : 0 < (m : ℝ) + 2)]
    rw [Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ) + 1),
      Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ) + 1 + η), hcs']; ring

/-- Infinite-dimensional forward deviation identity (`KCbound.tex:921, 928`). -/
theorem deviation_eq_closedKernelScalar_inf {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b)
    {α γ : ℝ} (hclosed : IsComplexityAlgebraClosedInf b α γ) (φ : ℕ → ℝ → ℝ)
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    (complexityOpInf ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_complexityOpInf t⟩ : KrylovSpaceInf) -
      (krylovComplexityInf φ t : ℂ) • stateOfAmpInf φ t (h.summable_sq t) =
    (Complex.I * (closedKernelScalar α t : ℂ)) •
      (liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
        h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf) := by
  have hq := (isComplexityAlgebraClosedInf_iff_isQuadraticLanczos b α γ).mp hclosed; ext n
  rw [lp.coeFn_sub, Pi.sub_apply, complexityOpInf_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, stateOfAmpInf_apply,
    mul_assoc Complex.I, mul_left_comm Complex.I,
    complex_I_mul_liouvillianInf_stateOfAmpInf_apply h t n]
  have hreal : ((n : ℝ) - krylovComplexityInf φ t) * φ n t =
      closedKernelScalar α t * deriv (φ n) t := by
    rcases eq_or_lt_of_le (alpha_nonneg_of_isQuadraticLanczos_top hb.toIsLanczosSeq hq) with
        rfl | hα
    · rw [isKrylovTrajectoryInf_eq_hwAmp_of_alpha_zero hb hq h, hw_complexity_eq,
        show closedKernelScalar 0 t = t by simp [closedKernelScalar_def]]
      exact hwAmp_ode_step (Real.sqrt (γ / 2)) n t
    · obtain ⟨hη, hν, _⟩ := b_eq_sykLanczos_of_pos hb hα hq
      rw [isKrylovTrajectoryInf_eq_sykAmp_of_pos hb hα hq h, syk_complexity_eq _ _ hη,
        closedKernelScalar_def, ite_eq_right (not_lt.mpr hα.le), ite_eq_left hα,
        show Real.sqrt α * t = 2 * (Real.sqrt α / 2 * t) by ring, Real.sinh_two_mul,
        show 2 * Real.sinh (Real.sqrt α / 2 * t) * Real.cosh (Real.sqrt α / 2 * t) /
          Real.sqrt α = Real.sinh (Real.sqrt α / 2 * t) * Real.cosh (Real.sqrt α / 2 * t) /
          (Real.sqrt α / 2) by field_simp [hν.ne']]
      exact sykAmp_ode_step hη hν.ne' n t
  rw [show (n : ℂ) * (Complex.I ^ n * (φ n t : ℂ)) - (krylovComplexityInf φ t : ℂ) *
      (Complex.I ^ n * (φ n t : ℂ)) = Complex.I ^ n * ((((n : ℝ) - krylovComplexityInf φ t) *
        φ n t : ℝ) : ℂ) by push_cast; ring, hreal]; push_cast; ring

/-! ### 3. Infinite-Dimensional Necessity (`prop_nec_inf`, `prop1_inf`) -/

private lemma contDiff_amp {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} (h : IsKrylovTrajectoryInf b φ) :
    ∀ (k n : ℕ), ContDiff ℝ k (φ n) := by
  intro k; induction k with
  | zero => exact fun n ↦ contDiff_zero.mpr <|
      continuous_iff_continuousAt.mpr fun t ↦ (h.hasDerivAt_amp n t).continuousAt
  | succ k ih =>
    intro n; rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (h.hasDerivAt_amp n t).differentiableAt, fun ht ↦ absurd ht (by simp), ?_⟩
    rw [show deriv (φ n) = fun t ↦ (if 0 < n then b n * φ (n - 1) t else 0) -
        b (n + 1) * φ (n + 1) t from funext fun t ↦ (h.hasDerivAt_amp n t).deriv]
    rcases n with _ | m
    · simpa [lt_self_iff_false] using (contDiff_const.mul (ih 1)).neg
    · simpa [Nat.zero_lt_succ] using (contDiff_const.mul (ih m)).sub (contDiff_const.mul (ih _))

private lemma contDiff_deriv_amp {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} (h : IsKrylovTrajectoryInf b φ)
    (k m : ℕ) : ContDiff ℝ k (deriv (φ m)) :=
  (contDiff_succ_iff_deriv.mp (contDiff_amp h (k + 1) m : ContDiff ℝ _ (φ m))).2.2

private lemma iteratedDeriv_amp_step {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ) (k n : ℕ) : iteratedDeriv (k + 1) (φ n) 0 =
      (if 0 < n then b n * iteratedDeriv k (φ (n - 1)) 0 else 0) -
        b (n + 1) * iteratedDeriv k (φ (n + 1)) 0 := by
  have h1 : ContDiffAt ℝ k (fun t ↦ if 0 < n then b n * φ (n - 1) t else 0) 0 := by
    by_cases hn : 0 < n <;> simp only [hn, ↓reduceIte]
    exacts [contDiffAt_const.mul (contDiff_amp h k (n - 1)).contDiffAt, contDiffAt_const]
  rw [iteratedDeriv_succ', show deriv (φ n) = (fun t ↦ if 0 < n then b n * φ (n - 1) t else 0) -
      fun t ↦ b (n + 1) * φ (n + 1) t from funext fun t ↦ (h.hasDerivAt_amp n t).deriv,
    iteratedDeriv_sub h1 (contDiffAt_const.mul (contDiff_amp h k (n + 1)).contDiffAt),
    iteratedDeriv_const_mul_field]; split_ifs <;> simp [iteratedDeriv_const_mul_field]

private lemma iteratedDeriv_amp_lt_or_odd {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ) :
    ∀ (k n : ℕ), k < n ∨ Odd (k + n) → iteratedDeriv k (φ n) 0 = 0 := by
  intro k; induction k with
  | zero => rintro (_ | m) (hk | hk)
            exacts [absurd hk (by omega), absurd hk (by decide), by simpa using h.init_succ m,
              by simpa [iteratedDeriv_zero] using h.init_succ m]
  | succ k ih =>
    intro n hk; rw [iteratedDeriv_amp_step h k n]; rcases n with _ | m
    · simp only [lt_self_iff_false, ↓reduceIte, zero_add]
      rcases hk with _ | ho
      · omega
      · rw [ih 1 (Or.inr (by simpa [add_comm, add_assoc] using ho))]; ring
    · simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
      rcases hk with _ | ⟨r, hr⟩
      · rw [ih m (Or.inl (by omega)), ih (m + 2) (Or.inl (by omega))]; ring
      · rw [ih m (Or.inr ⟨r - 1, by omega⟩), ih (m + 2) (Or.inr ⟨r, by omega⟩)]; ring

private lemma iteratedDeriv_amp_eq {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} (h : IsKrylovTrajectoryInf b φ)
    (n : ℕ) : iteratedDeriv n (φ n) 0 = ∏ j ∈ Finset.Icc 1 n, b j := by
  induction n with
  | zero => simp [iteratedDeriv_zero, h.init_zero]
  | succ m ih =>
    rw [iteratedDeriv_amp_step h m (m + 1)]; simp only [Nat.zero_lt_succ, ↓reduceIte,
      Nat.add_sub_cancel]; rw [ih, iteratedDeriv_amp_lt_or_odd h m (m + 2) (Or.inl (by omega)),
      mul_zero, sub_zero, Finset.prod_Icc_succ_top (b := m) (by omega), mul_comm]

private lemma iteratedDeriv_amp_add_two {b : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ) (n : ℕ) : iteratedDeriv (n + 2) (φ n) 0 =
      -(∏ j ∈ Finset.Icc 1 n, b j) * ∑ j ∈ Finset.Icc 1 (n + 1), b j ^ 2 := by
  induction n with
  | zero => rw [iteratedDeriv_amp_step h 1 0, iteratedDeriv_amp_eq h 1]; simp [Finset.Icc_self, sq]
  | succ m ih =>
    rw [iteratedDeriv_amp_step h (m + 2) (m + 1)]; simp only [Nat.zero_lt_succ, ↓reduceIte,
      Nat.add_sub_cancel]; rw [ih, iteratedDeriv_amp_eq h (m + 2), Finset.prod_Icc_succ_top
      (b := m + 1) (by omega), Finset.prod_Icc_succ_top (b := m) (by omega),
      Finset.sum_Icc_succ_top (b := m + 1) (by omega)]; ring

private lemma opExpectation_complexityOpInf_stateOfAmpInf' (φ : ℕ → ℝ → ℝ) (t : ℝ)
    (hφ : Summable (fun n : ℕ ↦ φ n t ^ 2)) (hK : stateOfAmpInf φ t hφ ∈ complexityOpInf.domain) :
    LinearPMap.opExpectation complexityOpInf (stateOfAmpInf φ t hφ) hK =
      krylovComplexityInf φ t := by
  have hsum1 : Summable (fun n : ℕ ↦ (n : ℝ) * φ n t ^ 2) := (by
    simpa [mem_complexityOpInf_domain_iff, stateOfAmpInf_apply, Complex.norm_mul, Complex.norm_pow,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using hK :
    Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * φ n t ^ 2).of_nonneg_of_le (fun _ ↦ by positivity)
    fun n ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n)
      (sq_nonneg _)
  rw [LinearPMap.opExpectation_def, krylovComplexityInf_def, lp.inner_eq_tsum]
  have hterm (n : ℕ) : ⟪stateOfAmpInf φ t hφ n, (complexityOpInf ⟨stateOfAmpInf φ t hφ, hK⟩ :
      KrylovSpaceInf) n⟫_ℂ = (((n : ℝ) * φ n t ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.inner_apply, complexityOpInf_apply, stateOfAmpInf_apply]
    simp only [map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
    rw [show (n : ℂ) * (Complex.I ^ n * (φ n t : ℂ)) * ((-Complex.I) ^ n * (φ n t : ℂ)) =
      (Complex.I * (-Complex.I)) ^ n * ((n : ℂ) * (φ n t : ℂ) ^ 2) by rw [mul_pow]; ring]
    simp [Complex.I_mul_I]
  simp_rw [hterm]; simpa only [Complex.reCLM_apply, Complex.ofRealCLM_apply,
    Complex.ofReal_re] using Complex.reCLM.map_tsum (Complex.ofRealCLM.summable hsum1)

private lemma cauchy_schwarz_eq_exists_smul' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : H} (hv : v ≠ 0) (heq : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖) :
    u = (⟪v, u⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)) • v := by
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let c : ℂ := ⟪v, u⟫_ℂ / ((‖v‖ ^ 2 : ℝ) : ℂ)
  have hcv : c * ⟪v, v⟫_ℂ = ⟪v, u⟫_ℂ := by
    dsimp [c]; rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hv0))
  have hcu : c * ⟪u, v⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [c]; rw [div_mul_eq_mul_div, ← inner_conj_symm v u, mul_comm (starRingEnd ℂ _),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, heq, mul_pow, Complex.ofReal_mul]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hv0))
  have hin : ⟪u - c • v, u - c • v⟫_ℂ = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, mul_sub, hcu, ← mul_assoc,
      mul_comm c (starRingEnd ℂ c), mul_assoc, hcv]; exact sub_self _
  have hre := congrArg RCLike.re hin
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re, map_zero] at hre
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hre))

private lemma amplitude_ode_of_saturated_inf {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b)
    {φ : ℕ → ℝ → ℝ} (h : IsKrylovTrajectoryInf b φ)
    (hnorm : ∀ t : ℝ, ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1)
    (hsat : ∀ t : ℝ, |deriv (krylovComplexityInf φ) t| = 2 * b 1 * LinearPMap.opStd complexityOpInf
      (stateOfAmpInf φ t (h.summable_sq t)) (h.stateOfAmpInf_mem_complexityOpInf t)) :
    ∀ (m : ℕ) (t : ℝ), 2 * b 1 ^ 2 * ((m : ℝ) - krylovComplexityInf φ t) * φ m t =
      deriv (krylovComplexityInf φ) t * deriv (φ m) t := by
  intro m t; let ψ := stateOfAmpInf φ t (h.summable_sq t)
  let hK := h.stateOfAmpInf_mem_complexityOpInf t; have hb1 : 0 < b 1 := hb.b_pos le_rfl (by simp)
  let u := (complexityOpInf ⟨ψ, hK⟩ : KrylovSpaceInf) - (krylovComplexityInf φ t : ℂ) • ψ
  let v := (liouvillianInf b ⟨ψ, h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)
  have huv : ⟪u, v⟫_ℂ = -(Complex.I / 2) * ((deriv (krylovComplexityInf φ) t : ℝ) : ℂ) := by
    rw [inner_sub_left, inner_smul_left, inner_stateOfAmpInf_liouvillianInf_eq_zero b φ h t,
      mul_zero, sub_zero, isFormalAdjoint_complexityOpInf ⟨ψ, hK⟩
        ⟨v, h.liouvillianInf_stateOfAmpInf_mem_complexityOpInf t⟩]
    exact inner_complexity_liouvillian_inf_eq b φ h t
  have hnorm_eq : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ := by
    rw [huv, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, hsat t, LinearPMap.opStd_def, LinearPMap.opCenteredApply_def,
      opExpectation_complexityOpInf_stateOfAmpInf', hnorm t]; ring
  have hvu : ⟪v, u⟫_ℂ = (Complex.I / 2) * ((deriv (krylovComplexityInf φ) t : ℝ) : ℂ) := by
    rw [← inner_conj_symm, huv, map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofNat,
      Complex.conj_ofReal]; ring
  have hcoord := congrArg (fun ξ : KrylovSpaceInf ↦ ξ m) (cauchy_schwarz_eq_exists_smul'
    (norm_ne_zero_iff.mp (by rw [hnorm t]; exact hb1.ne')) hnorm_eq)
  rw [lp.coeFn_sub, Pi.sub_apply, complexityOpInf_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, stateOfAmpInf_apply, hvu, hnorm t,
    show Complex.I / 2 * ((deriv (krylovComplexityInf φ) t : ℝ) : ℂ) / ((b 1 ^ 2 : ℝ) : ℂ) * v m =
      ((deriv (krylovComplexityInf φ) t : ℝ) : ℂ) / (2 * ((b 1 ^ 2 : ℝ) : ℂ)) *
        (Complex.I ^ m * ((deriv (φ m) t : ℝ) : ℂ)) by
      rw [← complex_I_mul_liouvillianInf_stateOfAmpInf_apply h t m]; ring,
    Complex.ofReal_pow] at hcoord
  have hre : ((m : ℝ) - krylovComplexityInf φ t) * φ m t =
      deriv (krylovComplexityInf φ) t / (2 * b 1 ^ 2) * deriv (φ m) t :=
    Complex.ofReal_inj.mp (mul_left_cancel₀ (pow_ne_zero m Complex.I_ne_zero)
      (by push_cast; linear_combination hcoord))
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)] at hre; linarith

private lemma complexity_smooth_and_derivs_zero {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b)
    {φ : ℕ → ℝ → ℝ} (h : IsKrylovTrajectoryInf b φ)
    (hode : ∀ (m : ℕ) (t : ℝ), 2 * b 1 ^ 2 * ((m : ℝ) - krylovComplexityInf φ t) * φ m t =
      deriv (krylovComplexityInf φ) t * deriv (φ m) t) :
    (∀ k : ℕ, ContDiffAt ℝ k (krylovComplexityInf φ) 0) ∧
    (∀ k : ℕ, ContDiffAt ℝ k (deriv (krylovComplexityInf φ)) 0) ∧
    krylovComplexityInf φ 0 = 0 ∧ deriv (krylovComplexityInf φ) 0 = 0 ∧
    iteratedDeriv 1 (deriv (krylovComplexityInf φ)) 0 = 2 * b 1 ^ 2 ∧
    iteratedDeriv 2 (deriv (krylovComplexityInf φ)) 0 = 0 ∧
    iteratedDeriv 3 (deriv (krylovComplexityInf φ)) 0 = 4 * b 1 ^ 2 * (b 2 ^ 2 - 2 * b 1 ^ 2) := by
  let K := krylovComplexityInf φ
  let W : ℝ → ℝ := fun t ↦ φ 0 t * deriv (φ 1) t - φ 1 t * deriv (φ 0) t
  have hW_rel (t : ℝ) : 2 * b 1 ^ 2 * φ 0 t * φ 1 t = deriv K t * W t := by
    have h0 := hode 0 t; have h1 := hode 1 t; simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
    dsimp [W, K]; linear_combination φ 0 t * h1 - φ 1 t * h0
  have hW_cd (k : ℕ) : ContDiff ℝ k W := ((contDiff_amp h k 0).mul (contDiff_deriv_amp h k 1)).sub
    ((contDiff_amp h k 1).mul (contDiff_deriv_amp h k 0))
  have hb1 : b 1 ≠ 0 := hb.b_ne_zero le_rfl (WithTop.coe_lt_top 1)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hW_cd 0).continuous.continuousAt.eventually_ne
    (y := 0) (by dsimp [W]; rw [h.init_zero, h.init_succ 0, (h.hasDerivAt_amp 1 0).deriv]
                 simp only [Nat.zero_lt_succ, ↓reduceIte, h.init_zero, mul_one, h.init_succ 1,
                   mul_zero, sub_zero, one_mul, zero_mul]; exact hb1))
  have hK'_on (k : ℕ) : ContDiffOn ℝ k (deriv K) (Metric.ball 0 ε) :=
    (((((contDiff_const (c := 2 * b 1 ^ 2)).mul (contDiff_amp h k 0)).mul
        (contDiff_amp h k 1)).contDiffOn.div (hW_cd k).contDiffOn
          fun _ ht ↦ hball ht).congr fun t ht ↦
      (eq_div_iff (hball ht)).mpr (hW_rel t).symm)
  have hK'_cd (k : ℕ) :=
    (hK'_on k).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hK0 : K 0 = 0 := by
    dsimp [K]; rw [krylovComplexityInf_def]
    simp only [show ∀ n : ℕ, (n : ℝ) * φ n 0 ^ 2 = 0 from fun n ↦ by
      rcases n with _ | _ <;> simp [h.init_succ], tsum_zero]
  have hK'0 : iteratedDeriv 0 (deriv K) 0 = 0 := by
    rw [iteratedDeriv_zero]; have h1 := hode 1 0
    rw [show krylovComplexityInf φ 0 = 0 from hK0, h.init_succ 0,
      (h.hasDerivAt_amp 1 0).deriv] at h1
    simp only [Nat.cast_one, sub_zero, mul_zero, Nat.zero_lt_succ, ↓reduceIte, h.init_zero,
      mul_one, h.init_succ 1] at h1; exact (mul_eq_zero.mp h1.symm).resolve_right hb1
  have hd0 : iteratedDeriv 0 (φ 0) 0 = 1 ∧ iteratedDeriv 1 (φ 0) 0 = 0 ∧
      iteratedDeriv 2 (φ 0) 0 = -(b 1 ^ 2) ∧ iteratedDeriv 3 (φ 0) 0 = 0 :=
    ⟨(by simpa using iteratedDeriv_amp_eq h 0),
      iteratedDeriv_amp_lt_or_odd h 1 0 (Or.inr (by decide)),
      (by simpa [Finset.Icc_self] using iteratedDeriv_amp_add_two h 0),
      iteratedDeriv_amp_lt_or_odd h 3 0 (Or.inr (by decide))⟩
  have hd1 : iteratedDeriv 0 (φ 1) 0 = 0 ∧ iteratedDeriv 1 (φ 1) 0 = b 1 ∧
      iteratedDeriv 2 (φ 1) 0 = 0 ∧ iteratedDeriv 3 (φ 1) 0 = -b 1 * (b 1 ^ 2 + b 2 ^ 2) :=
    ⟨iteratedDeriv_amp_lt_or_odd h 0 1 (Or.inl (by omega)),
      (by simpa [Finset.Icc_self] using iteratedDeriv_amp_eq h 1),
      iteratedDeriv_amp_lt_or_odd h 2 1 (Or.inr (by decide)),
      (by
        have h3 := iteratedDeriv_amp_add_two h 1
        rw [Finset.Icc_self, Finset.prod_singleton, Finset.sum_Icc_succ_top (b := 1) (by omega),
          Finset.Icc_self, Finset.sum_singleton] at h3
        linarith)⟩
  have hW_d (k : ℕ) : iteratedDeriv k W 0 = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      (iteratedDeriv i (φ 0) 0 * iteratedDeriv (k - i + 1) (φ 1) 0 -
        iteratedDeriv i (φ 1) 0 * iteratedDeriv (k - i + 1) (φ 0) 0) := by
    have h01 : ContDiffAt ℝ k (φ 0 * deriv (φ 1)) 0 :=
      (contDiff_amp h k 0).contDiffAt.mul (contDiff_deriv_amp h k 1).contDiffAt
    have h10 : ContDiffAt ℝ k (φ 1 * deriv (φ 0)) 0 :=
      (contDiff_amp h k 1).contDiffAt.mul (contDiff_deriv_amp h k 0).contDiffAt
    rw [show W = φ 0 * deriv (φ 1) - φ 1 * deriv (φ 0) from rfl, iteratedDeriv_sub h01 h10,
      iteratedDeriv_mul (contDiff_amp h k 0).contDiffAt (contDiff_deriv_amp h k 1).contDiffAt,
      iteratedDeriv_mul (contDiff_amp h k 1).contDiffAt (contDiff_deriv_amp h k 0).contDiffAt,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [← iteratedDeriv_succ']; ring
  have hdW :
      iteratedDeriv 0 W 0 = b 1 ∧ iteratedDeriv 1 W 0 = 0 ∧ iteratedDeriv 2 W 0 = -b 1 * b 2 ^ 2 :=
    ⟨by simp [hW_d 0, hd0.1, hd1.1, hd1.2.1], by simp [hW_d 1, Finset.sum_range_succ, hd0, hd1],
     by simp [hW_d 2, Finset.sum_range_succ, hd0, hd1]; ring⟩
  have hstep (k : ℕ) : 2 * b 1 ^ 2 * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      iteratedDeriv i (φ 0) 0 * iteratedDeriv (k - i) (φ 1) 0 = ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * iteratedDeriv i (deriv K) 0 * iteratedDeriv (k - i) W 0 := by
    have hk := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv k f 0) (funext fun t ↦ by
      simpa [mul_assoc] using hW_rel t : (fun t : ℝ ↦ 2 * b 1 ^ 2 * (φ 0 * φ 1) t) = deriv K * W)
    rwa [iteratedDeriv_const_mul_field (2 * b 1 ^ 2) (φ 0 * φ 1),
      iteratedDeriv_mul (contDiff_amp h k 0).contDiffAt (contDiff_amp h k 1).contDiffAt,
      iteratedDeriv_mul (hK'_cd k) (hW_cd k).contDiffAt] at hk
  have hK'1 : iteratedDeriv 1 (deriv K) 0 = 2 * b 1 ^ 2 := by
    have h1 := hstep 1; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, hd0, hd1, hK'0, hdW] at h1
    exact mul_right_cancel₀ hb1 (by linarith)
  have hK'2 : iteratedDeriv 2 (deriv K) 0 = 0 := by
    have h2 := hstep 2; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.choose_zero_right, Nat.choose_self, show Nat.choose 2 1 = 2 by decide,
      Nat.cast_one, Nat.cast_ofNat, hd0, hd1, hK'0, hK'1, hdW] at h2
    exact mul_right_cancel₀ hb1 (by linarith)
  have hK'3 : iteratedDeriv 3 (deriv K) 0 = 4 * b 1 ^ 2 * (b 2 ^ 2 - 2 * b 1 ^ 2) := by
    have h3 := hstep 3; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.choose_zero_right, Nat.choose_self, show Nat.choose 3 1 = 3 by decide,
      show Nat.choose 3 2 = 3 by decide, Nat.cast_one, Nat.cast_ofNat, hd0, hd1, hK'0, hK'1,
      hK'2, hdW] at h3; exact mul_right_cancel₀ hb1 (by linarith)
  refine ⟨fun k ↦ (((contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball).mpr
    ⟨fun t _ ↦ (h.hasDerivAt_K t).differentiableAt.differentiableWithinAt, fun ht ↦ absurd ht
      (by simp), hK'_on k⟩).of_le (by exact_mod_cast Nat.le_succ k)).contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)), hK'_cd, hK0,
    (by rwa [iteratedDeriv_zero] at hK'0), hK'1, hK'2, hK'3⟩

private lemma sum_sq_lanczos_eq_choose_of_ode {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b)
    {φ : ℕ → ℝ → ℝ} (h : IsKrylovTrajectoryInf b φ)
    (hode : ∀ (m : ℕ) (t : ℝ), 2 * b 1 ^ 2 * ((m : ℝ) - krylovComplexityInf φ t) * φ m t =
      deriv (krylovComplexityInf φ) t * deriv (φ m) t) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 (m + 1), b i ^ 2 = (Nat.choose (m + 2) 2 : ℝ) * b 1 ^ 2 +
      (Nat.choose (m + 2) 3 : ℝ) * (b 2 ^ 2 - 2 * b 1 ^ 2) := by
  rcases m with _ | k
  · simp
  · let K := krylovComplexityInf φ
    obtain ⟨hK_cd, hK'_cd, hK0, hK'0, hK'1, hK'2, hK'3⟩ :=
      complexity_smooth_and_derivs_zero hb h hode
    let P : ℝ := ∏ j ∈ Finset.Icc 1 (k + 1), b j
    let S : ℝ := ∑ j ∈ Finset.Icc 1 (k + 2), b j ^ 2
    have hP : 0 < P :=
      Finset.prod_pos fun j hj ↦ hb.b_pos (Finset.mem_Icc.mp hj).1 (WithTop.coe_lt_top j)
    have hb1 : 0 < b 1 := hb.b_pos le_rfl (WithTop.coe_lt_top 1)
    have hid := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv (k + 3) f 0) (funext fun t ↦ by
      simpa [mul_assoc] using hode (k + 1) t : (fun t : ℝ ↦ 2 * b 1 ^ 2 *
      (((fun s : ℝ ↦ ((k + 1 : ℕ) : ℝ) - K s) * φ (k + 1)) t)) = deriv K * deriv (φ (k + 1)))
    rw [iteratedDeriv_const_mul_field (2 * b 1 ^ 2) _,
      iteratedDeriv_mul (contDiffAt_const.sub (hK_cd (k + 3)))
        (contDiff_amp h (k + 3) _).contDiffAt,
      iteratedDeriv_mul (hK'_cd (k + 3)) (contDiff_deriv_amp h (k + 3) _).contDiffAt] at hid
    have hsub0 : iteratedDeriv 0 (fun s : ℝ ↦ ((k + 1 : ℕ) : ℝ) - K s) 0 = (k + 1 : ℝ) := by
      dsimp [K]; rw [iteratedDeriv_zero, hK0, sub_zero]; push_cast; rfl
    have hsub2 : iteratedDeriv 2 (fun s : ℝ ↦ ((k + 1 : ℕ) : ℝ) - K s) 0 = -(2 * b 1 ^ 2) := by
      rw [show (fun s : ℝ ↦ ((k + 1 : ℕ) : ℝ) - K s) = (fun _ ↦ ((k + 1 : ℕ) : ℝ)) - K from rfl,
        iteratedDeriv_sub contDiffAt_const (hK_cd 2), iteratedDeriv_const, ite_eq_right
        (by decide : 2 ≠ 0), zero_sub, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', hK'1]
    have hLHS : ∑ i ∈ Finset.range (k + 4), ((k + 3).choose i : ℝ) * iteratedDeriv i (fun s : ℝ ↦
        ((k + 1 : ℕ) : ℝ) - K s) 0 * iteratedDeriv (k + 3 - i) (φ (k + 1)) 0 =
        (k + 1 : ℝ) * (-P * S) + ((k + 3).choose 2 : ℝ) * (-(2 * b 1 ^ 2)) * P := by
      rw [← Finset.sum_subset (s₁ := {0, 2}) (by simp only [Finset.insert_subset_iff,
          Finset.singleton_subset_iff, Finset.mem_range]; omega) (fun i hi hni ↦ by
        have := Finset.mem_range.mp hi; rcases i with _ | _ | _ | i
        · exact absurd (by simp) hni
        · rw [iteratedDeriv_amp_lt_or_odd h _ (k + 1) (Or.inr ⟨k + 1, by omega⟩), mul_zero]
        · exact absurd (by simp) hni
        · rw [iteratedDeriv_amp_lt_or_odd h _ (k + 1) (Or.inl (by omega)), mul_zero])]
      rw [Finset.sum_pair (by decide), hsub0, hsub2, Nat.sub_zero, show k + 3 - 2 = k + 1 by omega,
        iteratedDeriv_amp_add_two h (k + 1), iteratedDeriv_amp_eq h (k + 1)]; simp [P, S]
    have hRHS : ∑ i ∈ Finset.range (k + 4), ((k + 3).choose i : ℝ) * iteratedDeriv i (deriv K) 0 *
        iteratedDeriv (k + 3 - i) (deriv (φ (k + 1))) 0 = (k + 3 : ℝ) * (2 * b 1 ^ 2) * (-P * S) +
          ((k + 3).choose 3 : ℝ) * (4 * b 1 ^ 2 * (b 2 ^ 2 - 2 * b 1 ^ 2)) * P := by
      simp_rw [fun i : ℕ ↦ (iteratedDeriv_succ' (n := k + 3 - i) (f := φ (k + 1))).symm]
      rw [← Finset.sum_subset (s₁ := {1, 3}) (by simp only [Finset.insert_subset_iff,
          Finset.singleton_subset_iff, Finset.mem_range]; omega) (fun i hi hni ↦ by
        have := Finset.mem_range.mp hi; rcases i with _ | _ | _ | _ | i
        · rw [iteratedDeriv_zero, hK'0, mul_zero, zero_mul]
        · exact absurd (by simp) hni
        · rw [hK'2, mul_zero, zero_mul]
        · exact absurd (by simp) hni
        · rw [iteratedDeriv_amp_lt_or_odd h _ (k + 1) (Or.inl (by omega)), mul_zero])]
      rw [Finset.sum_pair (by decide), hK'1, hK'3, show k + 3 - 1 + 1 = (k + 1) + 2 by omega,
        iteratedDeriv_amp_add_two h (k + 1), show k + 3 - 3 + 1 = k + 1 by omega,
        iteratedDeriv_amp_eq h (k + 1)]; simp [P, S]
    rw [hLHS, hRHS] at hid
    exact mul_left_cancel₀ (by positivity : 4 * b 1 ^ 2 * P ≠ 0) (by linear_combination hid)

/-- **Infinite-Dimensional Necessity** (`KCbound.tex:871`, `prop nec`). -/
theorem prop_nec_inf {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b) {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ)
    (hnorm : ∀ t : ℝ, ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1)
    (hsat : ∀ t : ℝ, |deriv (krylovComplexityInf φ) t| =
      2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
        (h.stateOfAmpInf_mem_complexityOpInf t)) :
    ∃ α γ : ℝ, IsComplexityAlgebraClosedInf b α γ ∧ IsQuadraticLanczos ⊤ b α γ := by
  have hode := amplitude_ode_of_saturated_inf hb h hnorm hsat
  let α : ℝ := 2 * (b 2 ^ 2 - 2 * b 1 ^ 2); let γ : ℝ := 2 * b 1 ^ 2
  have hc (m k : ℕ) : ((m + 3).choose (k + 1) : ℝ) = ((m + 2).choose (k + 1) : ℝ) +
      ((m + 2).choose k : ℝ) := by
    exact_mod_cast (Nat.choose_succ_succ (m + 2) k).trans (add_comm _ _)
  have hb2 (m : ℕ) :
      b (m + 2) ^ 2 = (m + 2 : ℝ) * b 1 ^ 2 + ((m + 2).choose 2 : ℝ) * (α / 2) := by
    have h1 := sum_sq_lanczos_eq_choose_of_ode hb h hode (m + 1)
    have h0 := sum_sq_lanczos_eq_choose_of_ode hb h hode m
    rw [Finset.sum_Icc_succ_top (b := m + 1) (by omega), hc m 1, hc m 2,
      Nat.choose_one_right] at h1; dsimp [α]; push_cast at h1 ⊢; linarith
  have hq : IsQuadraticLanczos ⊤ b α γ := by
    rw [isQuadraticLanczos_iff]; intro n _; rcases n with _ | _ | m
    · simp [hb.toIsLanczosSeq.b_zero, γ]
    · simp only [α, γ]; ring
    · have h1 := hb2 m; have h2 := hb2 (m + 1)
      rw [hc m 1, Nat.choose_one_right] at h2; push_cast at h2 ⊢; linarith
  exact ⟨α, γ, (isComplexityAlgebraClosedInf_iff_isQuadraticLanczos b α γ).mpr hq, hq⟩

/-- Infinite-dimensional necessity assuming `ℓ²`-differentiability of `L|O(s)⟩`. -/
theorem prop_nec_inf_of_hasDerivAt {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b) {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ)
    (hLL : ∀ s : ℝ, (liouvillianInf b ⟨stateOfAmpInf φ s (h.summable_sq s),
      h.stateOfAmpInf_mem_liouvillianInf s⟩ : KrylovSpaceInf) ∈ (liouvillianInf b).domain)
    (hDerivL : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (liouvillianInf b
      ⟨stateOfAmpInf φ u (h.summable_sq u), h.stateOfAmpInf_mem_liouvillianInf u⟩ :
        KrylovSpaceInf)) (Complex.I • (liouvillianInf b ⟨_, hLL s⟩ : KrylovSpaceInf)) s)
    (hsat : ∀ t : ℝ, |deriv (krylovComplexityInf φ) t| =
      2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
        (h.stateOfAmpInf_mem_complexityOpInf t)) :
    ∃ α γ : ℝ, IsComplexityAlgebraClosedInf b α γ ∧ IsQuadraticLanczos ⊤ b α γ :=
  prop_nec_inf hb h (norm_liouvillianInf_eq_of_hasDerivAt b φ hb.toIsLanczosSeq h hLL hDerivL) hsat

/-- Infinite-dimensional Proposition 1 (`KCbound.tex:818`): saturation implies `LRec b n 0 = 0`. -/
theorem prop1_inf {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b) {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ)
    (hnorm : ∀ t : ℝ, ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1)
    (hsat : ∀ t : ℝ, |deriv (krylovComplexityInf φ) t| =
      2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
        (h.stateOfAmpInf_mem_complexityOpInf t)) (n : ℕ) : LRec b n 0 = 0 := by
  obtain ⟨α, γ, _, hq⟩ := prop_nec_inf hb h hnorm hsat
  have hc := (exists_isQuadraticLanczos_iff_lanczosSecondDiff_eq ⊤ b α).mp ⟨γ, hq⟩
  rw [LRec_zero_cor, Finset.sum_eq_zero fun k _ ↦ by rw [gSeq_apply, hc k (WithTop.coe_lt_top _),
    hc (k + 1) (WithTop.coe_lt_top _), sub_self, mul_zero], mul_zero]

/-- Infinite-dimensional Proposition 1 assuming `ℓ²`-differentiability of `L|O(s)⟩`. -/
theorem prop1_inf_of_hasDerivAt {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b) {φ : ℕ → ℝ → ℝ}
    (h : IsKrylovTrajectoryInf b φ)
    (hLL : ∀ s : ℝ, (liouvillianInf b ⟨stateOfAmpInf φ s (h.summable_sq s),
      h.stateOfAmpInf_mem_liouvillianInf s⟩ : KrylovSpaceInf) ∈ (liouvillianInf b).domain)
    (hDerivL : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (liouvillianInf b
      ⟨stateOfAmpInf φ u (h.summable_sq u), h.stateOfAmpInf_mem_liouvillianInf u⟩ :
        KrylovSpaceInf)) (Complex.I • (liouvillianInf b ⟨_, hLL s⟩ : KrylovSpaceInf)) s)
    (hsat : ∀ t : ℝ, |deriv (krylovComplexityInf φ) t| =
      2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
        (h.stateOfAmpInf_mem_complexityOpInf t)) (n : ℕ) : LRec b n 0 = 0 :=
  prop1_inf hb h (norm_liouvillianInf_eq_of_hasDerivAt b φ hb.toIsLanczosSeq h hLL hDerivL) hsat n

/-! ### 4. Infinite-Dimensional Equivalence and Remark 1 (`KCbound.tex:361, 370, 933–938`) -/

/-- Infinite-dimensional sufficiency (`KCbound.tex:905`) with `‖L|O(t)⟩‖ = b₁` and closed form. -/
theorem prop_suff_inf_with_norm {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b) {α γ : ℝ}
    (hq : IsQuadraticLanczos ⊤ b α γ) :
    ∃ φ : ℕ → ℝ → ℝ, ∃ h : IsKrylovTrajectoryInf b φ,
      (∀ t : ℝ, ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
        h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1) ∧
      (∀ t : ℝ, |deriv (krylovComplexityInf φ) t| =
        2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
          (h.stateOfAmpInf_mem_complexityOpInf t)) ∧
      (∀ t : ℝ, krylovComplexityInf φ t =
        if α = 0 then γ / 2 * t ^ 2
        else 2 * γ / α * Real.sinh (Real.sqrt α * t / 2) ^ 2) := by
  have hγpos := gamma_pos_of_isStrictLanczosSeq (by norm_num) hb hq
  rcases eq_or_lt_of_le (alpha_nonneg_of_isQuadraticLanczos_top hb.toIsLanczosSeq hq) with rfl | hα
  · obtain ⟨hν, hb_eq⟩ := b_eq_hwLanczos_of_alpha_zero hb hq
    let ν := Real.sqrt (γ / 2); subst hb_eq
    exact ⟨hwAmp ν, hw_isKrylovTrajectoryInf ν, hw_norm_liouvillianInf_eq ν hν.le,
      hw_saturates_dispersion_bound ν hν.le, fun t ↦ by
        rw [ite_eq_left rfl, hw_complexity_eq, mul_pow, Real.sq_sqrt (by positivity)]⟩
  · obtain ⟨hη, hν, hb_eq⟩ := b_eq_sykLanczos_of_pos hb hα hq
    let η := 2 * γ / α; let ν := Real.sqrt α / 2; subst hb_eq
    exact ⟨sykAmp η ν, syk_isKrylovTrajectoryInf η ν hη,
      syk_norm_liouvillianInf_eq η ν hη hν.le, syk_saturates_dispersion_bound η ν hη hν.le,
      fun t ↦ by rw [ite_eq_right hα.ne', syk_complexity_eq η ν hη t]; dsimp [η, ν]; ring⟩

/-- Infinite-dimensional sufficiency for *any* trajectory realizing `(b, α, γ)`. -/
theorem prop_suff_inf_forall {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b) {α γ : ℝ}
    (hq : IsQuadraticLanczos ⊤ b α γ) {φ : ℕ → ℝ → ℝ} (h : IsKrylovTrajectoryInf b φ) :
    (∀ t : ℝ, ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1) ∧
    (∀ t : ℝ, |deriv (krylovComplexityInf φ) t| =
      2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
        (h.stateOfAmpInf_mem_complexityOpInf t)) ∧
    (∀ t : ℝ, krylovComplexityInf φ t =
      if α = 0 then γ / 2 * t ^ 2
      else 2 * γ / α * Real.sinh (Real.sqrt α * t / 2) ^ 2) := by
  obtain ⟨φ', h', hnorm', hsat', hK'⟩ := prop_suff_inf_with_norm hb hq
  obtain rfl : φ = φ' :=
    isKrylovTrajectoryInf_unique (linear_growth_of_isQuadraticLanczos_top hb hq) h h'
  exact ⟨hnorm', hsat', hK'⟩

/-- Equivalence between saturation with `‖L|O(t)⟩‖ = b₁` and complexity algebra closure. -/
theorem saturation_iff_exists_isComplexityAlgebraClosedInf {b : ℕ → ℝ}
    (hb : IsStrictLanczosSeq ⊤ b) :
    (∃ (φ : ℕ → ℝ → ℝ) (h : IsKrylovTrajectoryInf b φ),
      (∀ t : ℝ, ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
        h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1) ∧
      (∀ t : ℝ, |deriv (krylovComplexityInf φ) t| =
        2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
          (h.stateOfAmpInf_mem_complexityOpInf t))) ↔
      ∃ α γ : ℝ, IsComplexityAlgebraClosedInf b α γ :=
  ⟨fun ⟨_, h, hnorm, hsat⟩ ↦ let ⟨α, γ, hcl, _⟩ := prop_nec_inf hb h hnorm hsat; ⟨α, γ, hcl⟩,
   fun ⟨α, γ, hcl⟩ ↦
     let ⟨φ, h, hnorm, hsat, _⟩ := prop_suff_inf_with_norm hb
       ((isComplexityAlgebraClosedInf_iff_isQuadraticLanczos b α γ).mp hcl)
     ⟨φ, h, hnorm, hsat⟩⟩

/-- Equivalence between saturation with `‖L|O(t)⟩‖ = b₁` and quadratic Lanczos growth. -/
theorem saturation_iff_exists_isQuadraticLanczos_inf {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b) :
    (∃ (φ : ℕ → ℝ → ℝ) (h : IsKrylovTrajectoryInf b φ),
      (∀ t : ℝ, ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
        h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1) ∧
      (∀ t : ℝ, |deriv (krylovComplexityInf φ) t| =
        2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
          (h.stateOfAmpInf_mem_complexityOpInf t))) ↔
      ∃ α γ : ℝ, IsQuadraticLanczos ⊤ b α γ := by
  rw [saturation_iff_exists_isComplexityAlgebraClosedInf hb]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦
    isComplexityAlgebraClosedInf_iff_isQuadraticLanczos ..

/-- **Infinite-Dimensional Equivalence Theorem** (`KCbound.tex:933`): three-way TFAE. -/
theorem equivalence_theorem_inf {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b) :
    List.TFAE
      [∃ (φ : ℕ → ℝ → ℝ) (h : IsKrylovTrajectoryInf b φ),
        (∀ t : ℝ, ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
          h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1) ∧
        (∀ t : ℝ, |deriv (krylovComplexityInf φ) t| =
          2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
            (h.stateOfAmpInf_mem_complexityOpInf t)),
       ∃ α γ : ℝ, IsComplexityAlgebraClosedInf b α γ,
       ∃ α γ : ℝ, IsQuadraticLanczos ⊤ b α γ] := by
  tfae_have 1 ↔ 2 := saturation_iff_exists_isComplexityAlgebraClosedInf hb
  tfae_have 1 ↔ 3 := saturation_iff_exists_isQuadraticLanczos_inf hb; tfae_finish

/-- Four-way infinite-dimensional equivalence including two-bracket Lie-span closure. -/
theorem equivalence_theorem_inf_with_span {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b) :
    List.TFAE
      [∃ (φ : ℕ → ℝ → ℝ) (h : IsKrylovTrajectoryInf b φ),
        (∀ t : ℝ, ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
          h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1) ∧
        (∀ t : ℝ, |deriv (krylovComplexityInf φ) t| =
          2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
            (h.stateOfAmpInf_mem_complexityOpInf t)),
       ∃ α γ : ℝ, IsComplexityAlgebraClosedInf b α γ,
       ∃ α γ : ℝ, IsQuadraticLanczos ⊤ b α γ,
       commutatorOp (tildeKCoreInf b) (liouvillianCoreInf b) ∈
           Submodule.span ℂ {liouvillianCoreInf b, conjugateCoreInf b, tildeKCoreInf b} ∧
         commutatorOp (tildeKCoreInf b) (conjugateCoreInf b) ∈
           Submodule.span ℂ {liouvillianCoreInf b, conjugateCoreInf b, tildeKCoreInf b}] := by
  tfae_have 1 ↔ 2 := saturation_iff_exists_isComplexityAlgebraClosedInf hb
  tfae_have 1 ↔ 3 := saturation_iff_exists_isQuadraticLanczos_inf hb
  tfae_have 4 ↔ 2 := commutator_tildeKCoreInf_mem_span_iff hb; tfae_finish

/-- Three-way infinite-dimensional equivalence for a fixed trajectory `(φ, h)`. -/
theorem equivalence_theorem_inf_of_trajectory {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b)
    {φ : ℕ → ℝ → ℝ} (h : IsKrylovTrajectoryInf b φ)
    (hnorm : ∀ t : ℝ, ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1) :
    List.TFAE
      [∀ t : ℝ, |deriv (krylovComplexityInf φ) t| =
        2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
          (h.stateOfAmpInf_mem_complexityOpInf t),
       ∃ α γ : ℝ, IsComplexityAlgebraClosedInf b α γ,
       ∃ α γ : ℝ, IsQuadraticLanczos ⊤ b α γ] := by
  tfae_have 1 → 2 := fun hsat ↦ let ⟨α, γ, hcl, _⟩ := prop_nec_inf hb h hnorm hsat; ⟨α, γ, hcl⟩
  tfae_have 2 ↔ 3 := exists_congr fun _ ↦ exists_congr fun _ ↦
    isComplexityAlgebraClosedInf_iff_isQuadraticLanczos ..
  tfae_have 3 → 1 := fun ⟨_, _, hq⟩ ↦ (prop_suff_inf_forall hb hq h).2.1; tfae_finish

/-- Infinite-dimensional Remark 1 (`KCbound.tex:361, 370, 935`). -/
theorem remark1_complexity_of_saturated_inf {b : ℕ → ℝ} (hb : IsStrictLanczosSeq ⊤ b)
    {φ : ℕ → ℝ → ℝ} (h : IsKrylovTrajectoryInf b φ)
    (hnorm : ∀ t : ℝ, ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1)
    (hsat : ∀ t : ℝ, |deriv (krylovComplexityInf φ) t| =
      2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
        (h.stateOfAmpInf_mem_complexityOpInf t)) :
    let α : ℝ := 2 * (b 2 ^ 2 - 2 * b 1 ^ 2)
    let γ : ℝ := 2 * b 1 ^ 2
    0 ≤ α ∧ 0 < γ ∧
      (∀ t : ℝ, krylovComplexityInf φ t =
        if α = 0 then γ / 2 * t ^ 2
        else 2 * γ / α * Real.sinh (Real.sqrt α * t / 2) ^ 2) ∧
      (∀ n : ℕ, b n =
        Real.sqrt ((1 / 4 : ℝ) * α * (n : ℝ) * ((n : ℝ) - 1) + (1 / 2 : ℝ) * γ * (n : ℝ))) := by
  obtain ⟨α', γ', _, hq⟩ := prop_nec_inf hb h hnorm hsat
  obtain rfl : γ' = 2 * b 1 ^ 2 :=
    gamma_eq_two_mul_b_one_sq (by norm_num) hb.toIsLanczosSeq.b_zero hq
  have h1 := (isQuadraticLanczos_iff ⊤ b α' (2 * b 1 ^ 2)).mp hq 1 (WithTop.coe_lt_top 1)
  obtain rfl : α' = 2 * (b 2 ^ 2 - 2 * b 1 ^ 2) := by simp only [Nat.cast_one] at h1; linarith
  exact ⟨alpha_nonneg_of_isQuadraticLanczos_top hb.toIsLanczosSeq hq,
    gamma_pos_of_isStrictLanczosSeq (by norm_num) hb hq, (prop_suff_inf_forall hb hq h).2.2,
    fun n ↦ b_eq_sqrt_of_isQuadraticLanczos hb.toIsLanczosSeq hq le_top⟩

/-- Joint non-vacuity witness for infinite-dimensional saturation (`hwLanczos 1` and
`sykLanczos 1 1`). -/
theorem inf_saturation_witnesses :
    (IsStrictLanczosSeq ⊤ (hwLanczos 1) ∧
      (∀ t : ℝ, ‖(liouvillianInf (hwLanczos 1) ⟨stateOfAmpInf (hwAmp 1) t
        ((hw_isKrylovTrajectoryInf 1).summable_sq t),
        (hw_isKrylovTrajectoryInf 1).stateOfAmpInf_mem_liouvillianInf t⟩ :
          KrylovSpaceInf)‖ = hwLanczos 1 1) ∧
      (∀ t : ℝ, |deriv (krylovComplexityInf (hwAmp 1)) t| = 2 * hwLanczos 1 1 *
        LinearPMap.opStd complexityOpInf (stateOfAmpInf (hwAmp 1) t
          ((hw_isKrylovTrajectoryInf 1).summable_sq t))
          ((hw_isKrylovTrajectoryInf 1).stateOfAmpInf_mem_complexityOpInf t))) ∧
    (IsStrictLanczosSeq ⊤ (sykLanczos 1 1) ∧
      (∀ t : ℝ, ‖(liouvillianInf (sykLanczos 1 1) ⟨stateOfAmpInf (sykAmp 1 1) t
        ((syk_isKrylovTrajectoryInf 1 1 one_pos).summable_sq t),
        (syk_isKrylovTrajectoryInf 1 1 one_pos).stateOfAmpInf_mem_liouvillianInf t⟩ :
          KrylovSpaceInf)‖ = sykLanczos 1 1 1) ∧
      (∀ t : ℝ, |deriv (krylovComplexityInf (sykAmp 1 1)) t| = 2 * sykLanczos 1 1 1 *
        LinearPMap.opStd complexityOpInf (stateOfAmpInf (sykAmp 1 1) t
          ((syk_isKrylovTrajectoryInf 1 1 one_pos).summable_sq t))
          ((syk_isKrylovTrajectoryInf 1 1 one_pos).stateOfAmpInf_mem_complexityOpInf t))) :=
  ⟨⟨isStrictLanczosSeq_hwLanczos 1 one_pos, hw_norm_liouvillianInf_eq 1 zero_le_one,
      hw_saturates_dispersion_bound 1 zero_le_one⟩,
   ⟨isStrictLanczosSeq_sykLanczos 1 1 one_pos one_pos,
      syk_norm_liouvillianInf_eq 1 1 one_pos zero_le_one,
      syk_saturates_dispersion_bound 1 1 one_pos zero_le_one⟩⟩

end

end Papers.arxiv_2202_05006
