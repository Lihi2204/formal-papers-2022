module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vu-Duc Ngo, Thien Van Luong, Nguyen Cong Luong, Minh-Tuan Le, Thi Thanh Huyen Le, and
Xuan-Nam Tran, "Generalized BER of MCIK-OFDM with Imperfect CSI: Selection combining GD versus
ML receivers", arXiv:2207.14459 (v1, 2022), https://arxiv.org/abs/2207.14459.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_14459.BerFramework
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Asymptotic BER Analysis under Fixed CSI Uncertainty

This module formalizes the high-SNR error floors, antenna-count and CSI-variance monotonicity
properties, Theorem 2, and fixed-CSI benchmark for post-combining maximum-likelihood (ML) and
greedy detector (GD) receivers in MCIK-OFDM-SC under fixed channel estimation error variance
$\epsilon^2 > 0$, from Section IV-B and Section V of `arXiv:2207.14459v1`, using standard Lean
axioms.

## Main declarations

- Error floors and high-SNR limits: `mlIndexErrorFloorA1`, `berGdFixedFloor`, `berMlFixedFloor`,
  `tendsto_berMl_fixed_atTop`, `tendsto_berGd_fixed_atTop`.
- Monotonicity in $L$ and $\epsilon^2$: `berGdFixedFloor_succ_lt`, `berMlFixedFloor_succ_lt`,
  `berGdFixedFloor_strictMonoOn_epsSq`, `berMlFixedFloor_strictMonoOn_epsSq`.
- Theorem 2 and fixed-CSI benchmark: `mlIndexErrorFloorA1_pos`,
  `theorem2_fixed_csi_error_floor_gt`, `theorem2_eventually_berGd_lt_berMl_fixed`,
  `benchmark_N4_K2_M2_L4_fixed`.

## Source correspondence

- Section IV-B (`MCIK_SC.tex`, lines 619–657): Eqs. (24)–(25), error-floor monotonicity in $L$ and
  $\epsilon^2$ (`MCIK_SC.tex`, lines 636–638), and Theorem 2.
- Section V (`MCIK_SC.tex`, lines 851–873): fixed-CSI benchmark configuration
  $(N, K, M, L) = (4, 2, 2, 4)$ (`benchmark_N4_K2_M2_L4_fixed`).
-/

public section

namespace Papers.arxiv_2207_14459

/-! ### Subsection IV-B: High-SNR Error Floors under Fixed CSI Uncertainty ($\epsilon^2 > 0$) -/

/-- High-SNR ML index error floor term $A_1$ under fixed CSI error variance $\epsilon^2 > 0$. -/
noncomputable def mlIndexErrorFloorA1 (N K M L : ℕ) (epsSq : ℝ) : ℝ :=
  (psi1TildeParam N K M / (24 * (totalBits N K M : ℝ))) *
    (1 / (∏ l ∈ Finset.Icc 1 L, (1 + (1 - epsSq) / (2 * (l : ℝ) * epsSq)) ^ 2) +
      3 / (∏ l ∈ Finset.Icc 1 L, (1 + 2 * (1 - epsSq) / (3 * (l : ℝ) * epsSq)) ^ 2))

/-- High-SNR BER error floor of the GD receiver under fixed CSI error variance $\epsilon^2 > 0$. -/
noncomputable def berGdFixedFloor (N K M L : ℕ) (epsSq : ℝ) : ℝ :=
  ((K : ℝ) * xiParam M / (12 * (totalBits N K M : ℝ))) *
    (1 / (∏ l ∈ Finset.Icc 1 L, (1 + (1 - epsSq) * rhoParam M / ((l : ℝ) * epsSq))) +
      3 / (∏ l ∈ Finset.Icc 1 L, (1 + 4 * (1 - epsSq) * rhoParam M / (3 * (l : ℝ) * epsSq))))

/-- High-SNR BER error floor $A_1 + P_{b_2,\infty}$ of the ML receiver under fixed $\epsilon^2$. -/
noncomputable def berMlFixedFloor (N K M L : ℕ) (epsSq : ℝ) : ℝ :=
  mlIndexErrorFloorA1 N K M L epsSq + berGdFixedFloor N K M L epsSq

/-- Definitional expansion of `mlIndexErrorFloorA1`. -/
theorem mlIndexErrorFloorA1_def (N K M L : ℕ) (epsSq : ℝ) :
    mlIndexErrorFloorA1 N K M L epsSq = (psi1TildeParam N K M / (24 * (totalBits N K M : ℝ))) *
      (1 / (∏ l ∈ Finset.Icc 1 L, (1 + (1 - epsSq) / (2 * (l : ℝ) * epsSq)) ^ 2) +
        3 / (∏ l ∈ Finset.Icc 1 L, (1 + 2 * (1 - epsSq) / (3 * (l : ℝ) * epsSq)) ^ 2)) := by rfl

/-- Definitional expansion of `berGdFixedFloor`. -/
theorem berGdFixedFloor_def (N K M L : ℕ) (epsSq : ℝ) :
    berGdFixedFloor N K M L epsSq = ((K : ℝ) * xiParam M / (12 * (totalBits N K M : ℝ))) *
      (1 / (∏ l ∈ Finset.Icc 1 L, (1 + (1 - epsSq) * rhoParam M / ((l : ℝ) * epsSq))) +
        3 / (∏ l ∈ Finset.Icc 1 L,
          (1 + 4 * (1 - epsSq) * rhoParam M / (3 * (l : ℝ) * epsSq)))) := by rfl

/-- Definitional expansion of `berMlFixedFloor`. -/
theorem berMlFixedFloor_def (N K M L : ℕ) (epsSq : ℝ) :
    berMlFixedFloor N K M L epsSq =
      mlIndexErrorFloorA1 N K M L epsSq + berGdFixedFloor N K M L epsSq := by rfl

private lemma tendsto_finset_prod_real_fixed {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    simp_rw [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).mul
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma tendsto_finset_sum_real_fixed {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma tendsto_const_div_atTop_zero (c : ℝ) :
    Filter.Tendsto (fun g : ℝ ↦ c / g) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun g : ℝ ↦ g⁻¹) Filter.atTop (nhds (0 : ℝ)) := tendsto_inv_atTop_zero
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv

private lemma tendsto_generalBerApprox_fixed {α : Type*} {l : Filter α} (N K M : ℕ)
    {f g : α → ℝ} {a b : ℝ}
    (hf : Filter.Tendsto f l (nhds a)) (hg : Filter.Tendsto g l (nhds b)) :
    Filter.Tendsto (fun x ↦ generalBerApprox N K M (f x) (g x))
      l (nhds (generalBerApprox N K M a b)) := by
  simp only [generalBerApprox_def]
  exact (((tendsto_const_nhds.mul hf).div_const 2).add (tendsto_const_nhds.mul hg)).div_const _

private lemma prod_Icc_cast_eq_factorial (L : ℕ) :
    (∏ l ∈ Finset.Icc 1 L, (l : ℝ)) = (Nat.factorial L : ℝ) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ]; push_cast; ring

private lemma factorial_div_prod_add_eq (L : ℕ) (c : ℝ) :
    (Nat.factorial L : ℝ) / (∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + c)) =
      1 / (∏ l ∈ Finset.Icc 1 L, (1 + c / (l : ℝ))) := by
  have hprod : (∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + c)) =
      (Nat.factorial L : ℝ) * ∏ l ∈ Finset.Icc 1 L, (1 + c / (l : ℝ)) := by
    rw [← prod_Icc_cast_eq_factorial L, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun l hl ↦ ?_)
    have hl0 : (l : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      linarith
    field_simp [hl0]
  rw [hprod]
  have hfact : (Nat.factorial L : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero L
  field_simp [hfact]

private lemma factorial_sq_div_prod_add_sq_eq (L : ℕ) (c : ℝ) :
    ((Nat.factorial L : ℝ) ^ 2) / (∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + c) ^ 2) =
      1 / (∏ l ∈ Finset.Icc 1 L, (1 + c / (l : ℝ)) ^ 2) := by
  rw [Finset.prod_pow, ← div_pow, factorial_div_prod_add_eq, div_pow, one_pow, Finset.prod_pow]

private lemma tendsto_linear_frac_atTop {a b c : ℝ} (hc : c ≠ 0) :
    Filter.Tendsto (fun g : ℝ ↦ a * g / (b + c * g)) Filter.atTop (nhds (a / c)) := by
  have hden : Filter.Tendsto (fun g : ℝ ↦ b / g + c) Filter.atTop (nhds c) := by
    simpa using (tendsto_const_div_atTop_zero b).add tendsto_const_nhds
  have hdiv : Filter.Tendsto (fun g : ℝ ↦ a / (b / g + c)) Filter.atTop (nhds (a / c)) :=
    Filter.Tendsto.div tendsto_const_nhds hden hc
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with g hg
  have hg0 : g ≠ 0 := hg.ne'; field_simp [hg0]

private lemma prod_one_add_div_pos (L : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    0 < ∏ l ∈ Finset.Icc 1 L, (1 + c / (l : ℝ)) :=
  Finset.prod_pos (fun l hl ↦ by
    have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
    positivity)

private lemma prod_one_add_div_sq_pos (L : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    0 < ∏ l ∈ Finset.Icc 1 L, (1 + c / (l : ℝ)) ^ 2 := by
  rw [Finset.prod_pow]; exact pow_pos (prod_one_add_div_pos L hc) 2

private lemma tendsto_num_div_prod_one_add_atTop (L : ℕ) (num : ℝ) {A : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hA : Filter.Tendsto A Filter.atTop (nhds c)) :
    Filter.Tendsto
      (fun g : ℝ ↦ num * ((Nat.factorial L : ℝ) / ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + A g)))
      Filter.atTop (nhds (num / ∏ l ∈ Finset.Icc 1 L, (1 + c / (l : ℝ)))) := by
  have hprod : Filter.Tendsto (fun g : ℝ ↦ ∏ l ∈ Finset.Icc 1 L, (1 + A g / (l : ℝ)))
      Filter.atTop (nhds (∏ l ∈ Finset.Icc 1 L, (1 + c / (l : ℝ)))) :=
    tendsto_finset_prod_real_fixed (Finset.Icc 1 L) (fun l _ ↦
      tendsto_const_nhds.add (hA.div_const (l : ℝ)))
  have hdiv : Filter.Tendsto (fun g : ℝ ↦ num / ∏ l ∈ Finset.Icc 1 L, (1 + A g / (l : ℝ)))
      Filter.atTop (nhds (num / ∏ l ∈ Finset.Icc 1 L, (1 + c / (l : ℝ)))) :=
    Filter.Tendsto.div tendsto_const_nhds hprod (prod_one_add_div_pos L hc).ne'
  exact hdiv.congr (fun g ↦ by rw [factorial_div_prod_add_eq, mul_one_div])

private lemma tendsto_num_div_prod_one_add_sq_atTop (L : ℕ) (num : ℝ) {A : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hA : Filter.Tendsto A Filter.atTop (nhds c)) :
    Filter.Tendsto
      (fun g : ℝ ↦ num * (((Nat.factorial L : ℝ) ^ 2) / ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + A g) ^ 2))
      Filter.atTop (nhds (num / ∏ l ∈ Finset.Icc 1 L, (1 + c / (l : ℝ)) ^ 2)) := by
  have hprod : Filter.Tendsto (fun g : ℝ ↦ ∏ l ∈ Finset.Icc 1 L, (1 + A g / (l : ℝ)) ^ 2)
      Filter.atTop (nhds (∏ l ∈ Finset.Icc 1 L, (1 + c / (l : ℝ)) ^ 2)) :=
    tendsto_finset_prod_real_fixed (Finset.Icc 1 L) (fun l _ ↦
      (tendsto_const_nhds.add (hA.div_const (l : ℝ))).pow 2)
  have hdiv : Filter.Tendsto (fun g : ℝ ↦ num / ∏ l ∈ Finset.Icc 1 L, (1 + A g / (l : ℝ)) ^ 2)
      Filter.atTop (nhds (num / ∏ l ∈ Finset.Icc 1 L, (1 + c / (l : ℝ)) ^ 2)) :=
    Filter.Tendsto.div tendsto_const_nhds hprod (prod_one_add_div_sq_pos L hc).ne'
  exact hdiv.congr (fun g ↦ by rw [factorial_sq_div_prod_add_sq_eq, mul_one_div])

private lemma tendsto_avgSepMpsk_fixed_atTop (M L : ℕ) {epsSq : ℝ}
    (heps0 : 0 < epsSq) (heps1 : epsSq ≤ 1) :
    Filter.Tendsto (fun gammaBar : ℝ ↦ avgSepMpsk M L epsSq gammaBar) Filter.atTop
      (nhds ((xiParam M / 12) *
        (1 / (∏ l ∈ Finset.Icc 1 L, (1 + (1 - epsSq) * rhoParam M / ((l : ℝ) * epsSq))) +
          3 / (∏ l ∈ Finset.Icc 1 L,
            (1 + 4 * (1 - epsSq) * rhoParam M / (3 * (l : ℝ) * epsSq)))))) := by
  have h1m : 0 ≤ 1 - epsSq := sub_nonneg.mpr heps1
  have hrho_nonneg : 0 ≤ rhoParam M := by rw [rhoParam_def]; positivity
  have h3 : Filter.Tendsto
      (fun g : ℝ ↦ 1 * ((Nat.factorial L : ℝ) /
        ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + (1 - epsSq) * rhoParam M * g / (1 + epsSq * g))))
      Filter.atTop (nhds (1 / ∏ l ∈ Finset.Icc 1 L,
        (1 + (1 - epsSq) * rhoParam M / ((l : ℝ) * epsSq)))) := by
    convert tendsto_num_div_prod_one_add_atTop L 1 (by positivity)
      (tendsto_linear_frac_atTop (a := (1 - epsSq) * rhoParam M) (b := 1) heps0.ne') using 4 with l
    ring
  have h4 : Filter.Tendsto
      (fun g : ℝ ↦ 3 * ((Nat.factorial L : ℝ) /
        ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + 4 * (1 - epsSq) * rhoParam M * g / (3 * (1 + epsSq * g)))))
      Filter.atTop (nhds (3 / ∏ l ∈ Finset.Icc 1 L,
        (1 + 4 * (1 - epsSq) * rhoParam M / (3 * (l : ℝ) * epsSq)))) := by
    have hA : Filter.Tendsto
        (fun g : ℝ ↦ 4 * (1 - epsSq) * rhoParam M * g / (3 * (1 + epsSq * g)))
        Filter.atTop (nhds (4 * (1 - epsSq) * rhoParam M / (3 * epsSq))) :=
      (tendsto_linear_frac_atTop (a := 4 * (1 - epsSq) * rhoParam M) (b := 3)
        (c := 3 * epsSq) (by positivity)).congr (fun _ ↦ by ring)
    convert tendsto_num_div_prod_one_add_atTop L 3 (by positivity) hA using 4 with l; ring
  exact ((tendsto_const_nhds (x := xiParam M / 12)).mul (h3.add h4)).congr
    (fun g ↦ by rw [avgSepMpsk_def]; ring)

/-- Under fixed CSI error variance $0 < \epsilon^2 \le 1$, $P_{b_1}(\epsilon^2, \bar{\gamma})$
converges as $\bar{\gamma} \to \infty$ to `berMlFixedFloor`. -/
theorem tendsto_berMl_fixed_atTop (N K M L : ℕ) {epsSq : ℝ}
    (heps0 : 0 < epsSq) (heps1 : epsSq ≤ 1) :
    Filter.Tendsto (fun gammaBar : ℝ ↦ berMl N K M L epsSq gammaBar)
      Filter.atTop (nhds (berMlFixedFloor N K M L epsSq)) := by
  have h1m : 0 ≤ 1 - epsSq := sub_nonneg.mpr heps1
  have h1 : Filter.Tendsto
      (fun g : ℝ ↦ 1 * (((Nat.factorial L : ℝ) ^ 2) /
        ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + (1 - epsSq) * g / (4 + 2 * g * epsSq)) ^ 2))
      Filter.atTop
      (nhds (1 / ∏ l ∈ Finset.Icc 1 L, (1 + (1 - epsSq) / (2 * (l : ℝ) * epsSq)) ^ 2)) := by
    have hA : Filter.Tendsto (fun g : ℝ ↦ (1 - epsSq) * g / (4 + 2 * g * epsSq))
        Filter.atTop (nhds ((1 - epsSq) / (2 * epsSq))) :=
      (tendsto_linear_frac_atTop (a := 1 - epsSq) (b := 4) (c := 2 * epsSq)
        (by positivity)).congr (fun _ ↦ by ring)
    convert tendsto_num_div_prod_one_add_sq_atTop L 1 (by positivity) hA using 5 with l; ring
  have h2 : Filter.Tendsto
      (fun g : ℝ ↦ 3 * (((Nat.factorial L : ℝ) ^ 2) /
        ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) + 2 * (1 - epsSq) * g / (6 + 3 * g * epsSq)) ^ 2))
      Filter.atTop
      (nhds (3 / ∏ l ∈ Finset.Icc 1 L, (1 + 2 * (1 - epsSq) / (3 * (l : ℝ) * epsSq)) ^ 2)) := by
    have hA : Filter.Tendsto (fun g : ℝ ↦ 2 * (1 - epsSq) * g / (6 + 3 * g * epsSq))
        Filter.atTop (nhds (2 * (1 - epsSq) / (3 * epsSq))) :=
      (tendsto_linear_frac_atTop (a := 2 * (1 - epsSq)) (b := 6) (c := 3 * epsSq)
        (by positivity)).congr (fun _ ↦ by ring)
    convert tendsto_num_div_prod_one_add_sq_atTop L 3 (by positivity) hA using 5 with l; ring
  have hiep : Filter.Tendsto (fun g : ℝ ↦ avgIepMl N K L epsSq g) Filter.atTop
      (nhds ((psi1Param N K / 12) *
        (1 / ∏ l ∈ Finset.Icc 1 L, (1 + (1 - epsSq) / (2 * (l : ℝ) * epsSq)) ^ 2 +
          3 / ∏ l ∈ Finset.Icc 1 L, (1 + 2 * (1 - epsSq) / (3 * (l : ℝ) * epsSq)) ^ 2))) :=
    ((tendsto_const_nhds (x := psi1Param N K / 12)).mul (h1.add h2)).congr
      (fun g ↦ by rw [avgIepMl_def]; ring)
  have h := (tendsto_generalBerApprox_fixed N K M hiep
    (tendsto_avgSepMpsk_fixed_atTop M L heps0 heps1)).congr
    (fun g ↦ (berMl_eq_generalBerApprox N K M L epsSq g).symm)
  convert h using 2
  rw [berMlFixedFloor_def, mlIndexErrorFloorA1_def, berGdFixedFloor_def, generalBerApprox_def,
    psi1TildeParam_def]; ring

/-- Under fixed CSI error variance $0 < \epsilon^2 \le 1$, $P_{b_2}(\epsilon^2, \bar{\gamma})$
converges as $\bar{\gamma} \to \infty$ to `berGdFixedFloor`. -/
theorem tendsto_berGd_fixed_atTop (N K M L : ℕ) {epsSq : ℝ}
    (heps0 : 0 < epsSq) (heps1 : epsSq ≤ 1) :
    Filter.Tendsto (fun gammaBar : ℝ ↦ berGd N K M L epsSq gammaBar)
      Filter.atTop (nhds (berGdFixedFloor N K M L epsSq)) := by
  have h1m : 0 ≤ 1 - epsSq := sub_nonneg.mpr heps1
  have hiep_sum : ∀ i ∈ Finset.Icc 1 (N - K),
      Filter.Tendsto
        (fun g : ℝ ↦ ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) * (Nat.factorial L : ℝ)) /
          (((i : ℝ) + 1 + (i : ℝ) * epsSq * g) * ∏ l ∈ Finset.Icc 1 L,
            ((l : ℝ) + (1 - epsSq) * (i : ℝ) * g / ((i : ℝ) + 1 + (i : ℝ) * epsSq * g))))
        Filter.atTop (nhds 0) := by
    intro i hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hD_inv : Filter.Tendsto
        (fun g : ℝ ↦ 1 / ((i : ℝ) + 1 + (i : ℝ) * epsSq * g)) Filter.atTop (nhds 0) := by
      have hden : Filter.Tendsto (fun g : ℝ ↦ ((i : ℝ) + 1) / g + (i : ℝ) * epsSq)
          Filter.atTop (nhds ((i : ℝ) * epsSq)) := by
        simpa using (tendsto_const_div_atTop_zero ((i : ℝ) + 1)).add tendsto_const_nhds
      have hdiv : Filter.Tendsto (fun g : ℝ ↦ (1 / g) / (((i : ℝ) + 1) / g + (i : ℝ) * epsSq))
          Filter.atTop (nhds (0 / ((i : ℝ) * epsSq))) :=
        Filter.Tendsto.div (tendsto_const_div_atTop_zero 1) hden (by positivity)
      rw [zero_div] at hdiv; refine hdiv.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with g hg
      have hg0 : g ≠ 0 := hg.ne'; field_simp [hg0]
    have hprod := tendsto_num_div_prod_one_add_atTop L
      ((-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ)) (by positivity)
      (tendsto_linear_frac_atTop (a := (1 - epsSq) * (i : ℝ)) (b := (i : ℝ) + 1)
        (c := (i : ℝ) * epsSq) (by positivity))
    have hmul := hD_inv.mul hprod; rw [zero_mul] at hmul
    exact hmul.congr (fun g ↦ by simp_rw [div_mul_eq_div_div]; ring)
  have hiep : Filter.Tendsto (fun g : ℝ ↦ avgIepGd N K L epsSq g) Filter.atTop (nhds 0) := by
    have hs := (tendsto_const_nhds (x := (K : ℝ))).mul
      (tendsto_finset_sum_real_fixed (Finset.Icc 1 (N - K)) hiep_sum)
    rw [Finset.sum_const_zero, mul_zero] at hs
    exact hs.congr (fun g ↦ (avgIepGd_def N K L epsSq g).symm)
  have h := (tendsto_generalBerApprox_fixed N K M hiep
    (tendsto_avgSepMpsk_fixed_atTop M L heps0 heps1)).congr
    (fun g ↦ (berGd_eq_generalBerApprox N K M L epsSq g).symm)
  convert h using 2; rw [berGdFixedFloor_def, generalBerApprox_def]; ring

/-! ### Monotonicity of Error Floors in $L$ and $\epsilon^2$ -/

private lemma div_prod_succ_lt (L : ℕ) {num c : ℝ} (hnum : 0 < num) (hc : 0 < c) :
    num / (∏ l ∈ Finset.Icc 1 (L + 1), (1 + c / (l : ℝ))) <
      num / (∏ l ∈ Finset.Icc 1 L, (1 + c / (l : ℝ))) := by
  have hpos := prod_one_add_div_pos L hc.le; refine div_lt_div_of_pos_left hnum hpos ?_
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ L + 1)]
  have : 0 < c / ((L + 1 : ℕ) : ℝ) := by positivity
  exact lt_mul_of_one_lt_right hpos (by linarith)

private lemma div_prod_sq_succ_lt (L : ℕ) {num c : ℝ} (hnum : 0 < num) (hc : 0 < c) :
    num / (∏ l ∈ Finset.Icc 1 (L + 1), (1 + c / (l : ℝ)) ^ 2) <
      num / (∏ l ∈ Finset.Icc 1 L, (1 + c / (l : ℝ)) ^ 2) := by
  have hpos := prod_one_add_div_sq_pos L hc.le; refine div_lt_div_of_pos_left hnum hpos ?_
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ L + 1)]
  have : 0 < c / ((L + 1 : ℕ) : ℝ) := by positivity
  exact lt_mul_of_one_lt_right hpos (by nlinarith)

/-- For $K \ge 1$, $M \ge 2$, and $0 < \epsilon^2 < 1$, the GD error floor strictly decreases in
$L$. -/
theorem berGdFixedFloor_succ_lt {N K M : ℕ} (L : ℕ) {epsSq : ℝ}
    (hK : 1 ≤ K) (hM : 2 ≤ M) (heps0 : 0 < epsSq) (heps1 : epsSq < 1) :
    berGdFixedFloor N K M (L + 1) epsSq < berGdFixedFloor N K M L epsSq := by
  rw [berGdFixedFloor_def, berGdFixedFloor_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hxi_pos : 0 < xiParam M := xiParam_pos M
  have hp_pos : (0 : ℝ) < (totalBits N K M : ℝ) := by exact_mod_cast totalBits_pos hK hM
  have hrho_pos : 0 < rhoParam M := rhoParam_pos hM
  have h1m : 0 < 1 - epsSq := sub_pos.mpr heps1
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have h1 := div_prod_succ_lt L (num := 1) (c := (1 - epsSq) * rhoParam M / epsSq)
    zero_lt_one (by positivity)
  have h2 := div_prod_succ_lt L (num := 3) (c := 4 * (1 - epsSq) * rhoParam M / (3 * epsSq))
    (by norm_num) (by positivity)
  simp_rw [div_div] at h1 h2; convert add_lt_add h1 h2 using 4 <;> ring

/-- For $1 \le K < N$, $M \ge 2$, and $0 < \epsilon^2 < 1$, the ML error floor strictly decreases in
$L$. -/
theorem berMlFixedFloor_succ_lt {N K M : ℕ} (L : ℕ) {epsSq : ℝ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) (heps0 : 0 < epsSq) (heps1 : epsSq < 1) :
    berMlFixedFloor N K M (L + 1) epsSq < berMlFixedFloor N K M L epsSq := by
  rw [berMlFixedFloor_def, berMlFixedFloor_def]
  refine add_lt_add ?_ (berGdFixedFloor_succ_lt L hK hM heps0 heps1)
  rw [mlIndexErrorFloorA1_def, mlIndexErrorFloorA1_def]
  have hpsi_pos : 0 < psi1TildeParam N K M := psi1TildeParam_pos hK hKN hM
  have hp_pos : (0 : ℝ) < (totalBits N K M : ℝ) := by exact_mod_cast totalBits_pos hK hM
  have h1m : 0 < 1 - epsSq := sub_pos.mpr heps1
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have h1 := div_prod_sq_succ_lt L (num := 1) (c := (1 - epsSq) / (2 * epsSq))
    zero_lt_one (by positivity)
  have h2 := div_prod_sq_succ_lt L (num := 3) (c := 2 * (1 - epsSq) / (3 * epsSq))
    (by norm_num) (by positivity)
  simp_rw [div_div] at h1 h2; convert add_lt_add h1 h2 using 5 <;> ring

private lemma prod_one_add_div_lt {L : ℕ} (hL : 1 ≤ L) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∏ l ∈ Finset.Icc 1 L, (1 + a / (l : ℝ))) < ∏ l ∈ Finset.Icc 1 L, (1 + b / (l : ℝ)) := by
  induction L, hL using Nat.le_induction with
  | base => simp [hab]
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlt_k : 1 + a / ((k + 1 : ℕ) : ℝ) < 1 + b / ((k + 1 : ℕ) : ℝ) := by
      linarith [div_lt_div_of_pos_right hab hk_pos]
    exact mul_lt_mul'' ih hlt_k (prod_one_add_div_pos k ha.le).le (by positivity)

private lemma div_prod_lt_of_param_lt {L : ℕ} (hL : 1 ≤ L) {num a b : ℝ}
    (hnum : 0 < num) (ha : 0 < a) (hab : a < b) :
    num / (∏ l ∈ Finset.Icc 1 L, (1 + b / (l : ℝ))) <
      num / (∏ l ∈ Finset.Icc 1 L, (1 + a / (l : ℝ))) :=
  div_lt_div_of_pos_left hnum (prod_one_add_div_pos L ha.le) (prod_one_add_div_lt hL ha hab)

private lemma div_prod_sq_lt_of_param_lt {L : ℕ} (hL : 1 ≤ L) {num a b : ℝ}
    (hnum : 0 < num) (ha : 0 < a) (hab : a < b) :
    num / (∏ l ∈ Finset.Icc 1 L, (1 + b / (l : ℝ)) ^ 2) <
      num / (∏ l ∈ Finset.Icc 1 L, (1 + a / (l : ℝ)) ^ 2) := by
  have hlt : (∏ l ∈ Finset.Icc 1 L, (1 + a / (l : ℝ)) ^ 2) <
      ∏ l ∈ Finset.Icc 1 L, (1 + b / (l : ℝ)) ^ 2 := by
    rw [Finset.prod_pow, Finset.prod_pow]
    exact pow_lt_pow_left₀ (prod_one_add_div_lt hL ha hab)
      (prod_one_add_div_pos L ha.le).le (by decide)
  exact div_lt_div_of_pos_left hnum (prod_one_add_div_sq_pos L ha.le) hlt

private lemma one_sub_div_lt_of_lt {e1 e2 : ℝ} (he1 : 0 < e1) (he12 : e1 < e2) :
    (1 - e2) / e2 < (1 - e1) / e1 := by
  have he2 : 0 < e2 := lt_trans he1 he12
  rw [div_lt_div_iff₀ he2 he1]
  linarith

/-- For $K \ge 1$, $M \ge 2$, and $L \ge 1$, the GD fixed-CSI error floor is strictly increasing
in the CSI estimation error variance $\epsilon^2 \in (0, 1)$, so smaller $\epsilon^2$ yields a
strictly lower error floor. -/
theorem berGdFixedFloor_strictMonoOn_epsSq {N K M L : ℕ}
    (hK : 1 ≤ K) (hM : 2 ≤ M) (hL : 1 ≤ L) :
    StrictMonoOn (berGdFixedFloor N K M L) (Set.Ioo 0 1) := by
  intro e1 he1 e2 he2 hlt
  rw [berGdFixedFloor_def, berGdFixedFloor_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hxi_pos : 0 < xiParam M := xiParam_pos M
  have hp_pos : (0 : ℝ) < (totalBits N K M : ℝ) := by exact_mod_cast totalBits_pos hK hM
  have hrho_pos : 0 < rhoParam M := rhoParam_pos hM
  have he2_pos : 0 < e2 := he2.1
  have h1e2 : 0 < 1 - e2 := sub_pos.mpr he2.2
  have hratio : (1 - e2) / e2 < (1 - e1) / e1 := one_sub_div_lt_of_lt he1.1 hlt
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have h1 := div_prod_lt_of_param_lt hL (num := 1)
    (a := (1 - e2) / e2 * rhoParam M) (b := (1 - e1) / e1 * rhoParam M)
    zero_lt_one (by positivity) (mul_lt_mul_of_pos_right hratio hrho_pos)
  have h2 := div_prod_lt_of_param_lt hL (num := 3)
    (a := (4 / 3) * ((1 - e2) / e2 * rhoParam M))
    (b := (4 / 3) * ((1 - e1) / e1 * rhoParam M))
    (by norm_num) (by positivity)
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hratio hrho_pos) (by norm_num))
  convert add_lt_add h1 h2 using 4 <;> ring

/-- For $1 \le K < N$, $M \ge 2$, and $L \ge 1$, the ML fixed-CSI error floor is strictly increasing
in the CSI estimation error variance $\epsilon^2 \in (0, 1)$, so smaller $\epsilon^2$ yields a
strictly lower error floor. -/
theorem berMlFixedFloor_strictMonoOn_epsSq {N K M L : ℕ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) (hL : 1 ≤ L) :
    StrictMonoOn (berMlFixedFloor N K M L) (Set.Ioo 0 1) := by
  intro e1 he1 e2 he2 hlt
  rw [berMlFixedFloor_def, berMlFixedFloor_def]
  refine add_lt_add ?_ (berGdFixedFloor_strictMonoOn_epsSq hK hM hL he1 he2 hlt)
  rw [mlIndexErrorFloorA1_def, mlIndexErrorFloorA1_def]
  have hpsi_pos : 0 < psi1TildeParam N K M := psi1TildeParam_pos hK hKN hM
  have hp_pos : (0 : ℝ) < (totalBits N K M : ℝ) := by exact_mod_cast totalBits_pos hK hM
  have he2_pos : 0 < e2 := he2.1
  have h1e2 : 0 < 1 - e2 := sub_pos.mpr he2.2
  have hratio : (1 - e2) / e2 < (1 - e1) / e1 := one_sub_div_lt_of_lt he1.1 hlt
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have h1 := div_prod_sq_lt_of_param_lt hL (num := 1)
    (a := (1 / 2) * ((1 - e2) / e2)) (b := (1 / 2) * ((1 - e1) / e1))
    zero_lt_one (by positivity) (mul_lt_mul_of_pos_left hratio (by norm_num))
  have h2 := div_prod_sq_lt_of_param_lt hL (num := 3)
    (a := (2 / 3) * ((1 - e2) / e2)) (b := (2 / 3) * ((1 - e1) / e1))
    (by norm_num) (by positivity) (mul_lt_mul_of_pos_left hratio (by norm_num))
  convert add_lt_add h1 h2 using 5 <;> ring

/-! ### Theorem 2 and Fixed-CSI Benchmark -/

/-- When $1 \le K < N$, $M \ge 2$, and $0 < \epsilon^2 < 1$, the ML index error floor $A_1 > 0$. -/
theorem mlIndexErrorFloorA1_pos {N K M L : ℕ} {epsSq : ℝ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) (heps0 : 0 < epsSq) (heps1 : epsSq < 1) :
    0 < mlIndexErrorFloorA1 N K M L epsSq := by
  rw [mlIndexErrorFloorA1_def]
  have hpsi := psi1TildeParam_pos hK hKN hM
  have hp : (0 : ℝ) < (totalBits N K M : ℝ) := by exact_mod_cast totalBits_pos hK hM
  have h1m : 0 < 1 - epsSq := sub_pos.mpr heps1
  have hp1 : 0 < ∏ l ∈ Finset.Icc 1 L, (1 + (1 - epsSq) / (2 * (l : ℝ) * epsSq)) ^ 2 :=
    Finset.prod_pos (fun l hl ↦ by
      have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      positivity)
  have hp2 : 0 < ∏ l ∈ Finset.Icc 1 L, (1 + 2 * (1 - epsSq) / (3 * (l : ℝ) * epsSq)) ^ 2 :=
    Finset.prod_pos (fun l hl ↦ by
      have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).1
      positivity)
  positivity

/-- Under fixed CSI uncertainty ($0 < \epsilon^2 < 1$) with $1 \le K < N$ and $M \ge 2$, GD
achieves a strictly lower high-SNR BER error floor than ML. -/
theorem theorem2_fixed_csi_error_floor_gt {N K M L : ℕ} {epsSq : ℝ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) (heps0 : 0 < epsSq) (heps1 : epsSq < 1) :
    berGdFixedFloor N K M L epsSq < berMlFixedFloor N K M L epsSq := by
  rw [berMlFixedFloor_def]; linarith [mlIndexErrorFloorA1_pos (L := L) hK hKN hM heps0 heps1]

/-- Under fixed CSI uncertainty ($0 < \epsilon^2 < 1$) with $1 \le K < N$ and $M \ge 2$, the
finite-SNR GD BER is eventually strictly lower than the ML BER for all large $\bar{\gamma}$. -/
theorem theorem2_eventually_berGd_lt_berMl_fixed {N K M L : ℕ} {epsSq : ℝ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) (heps0 : 0 < epsSq) (heps1 : epsSq < 1) :
    ∀ᶠ gammaBar in Filter.atTop,
      berGd N K M L epsSq gammaBar < berMl N K M L epsSq gammaBar := by
  have hdiff := (tendsto_berMl_fixed_atTop N K M L heps0 heps1.le).sub
    (tendsto_berGd_fixed_atTop N K M L heps0 heps1.le)
  have hpos : 0 < berMlFixedFloor N K M L epsSq - berGdFixedFloor N K M L epsSq :=
    sub_pos.mpr (theorem2_fixed_csi_error_floor_gt hK hKN hM heps0 heps1)
  filter_upwards [hdiff.eventually (lt_mem_nhds hpos)] with gammaBar hlt; linarith

/-- Benchmark $(N, K, M, L) = (4, 2, 2, 4)$ (BPSK) with $\epsilon^2 = 1 / 5$: strict error floor
inequality and eventual high-SNR superiority of GD over ML. -/
theorem benchmark_N4_K2_M2_L4_fixed :
    berGdFixedFloor 4 2 2 4 (1 / 5) < berMlFixedFloor 4 2 2 4 (1 / 5) ∧
      ∀ᶠ gammaBar in Filter.atTop,
        berGd 4 2 2 4 (1 / 5) gammaBar < berMl 4 2 2 4 (1 / 5) gammaBar :=
  ⟨theorem2_fixed_csi_error_floor_gt (by decide) (by decide) (by decide) (by norm_num)
    (by norm_num),
   theorem2_eventually_berGd_lt_berMl_fixed (by decide) (by decide) (by decide) (by norm_num)
    (by norm_num)⟩

end Papers.arxiv_2207_14459

end
