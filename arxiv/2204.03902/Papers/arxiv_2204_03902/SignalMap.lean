module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjie Zhao, "Minimal subsystems of given
   mean dimension in Bernstein spaces", arXiv:2204.03902v1, https://arxiv.org/abs/2204.03902v1, DOI:
   https://doi.org/10.1007/s10884-022-10245-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03902.SkewShift
public import Papers.arxiv_2204_03902.SignalSeries

/-!
# Bernstein Skew-Shift `T` and Signal Map `F`

This module formalizes the intermediate skew-shift system $T$ on
$\mathcal{B}^{\mathbb{C}}([a + \varepsilon_0, b]) \times \mathbb{Z}_p$ and proves continuity,
injectivity, and equivariance of the signal map $F : (Y \times \mathbb{Z}_p, S) \to
(\mathcal{B}^{\mathbb{C}}([a + \varepsilon_0, b]) \times \mathbb{Z}_p, T)$ from §3 Part 2
(`main.tex:647-736`) of Jianjie Zhao, *Minimal subsystems of given mean dimension in Bernstein
spaces* (`arXiv:2204.03902`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_03902

open Filter Function Set Topology
open scoped BoundedContinuousFunction

/-! ### 1. Bernstein Skew-Shift `T` -/

/-- Skew-shift homeomorphism $T$ on
$\mathcal{B}^{\mathbb{C}}([a + \varepsilon_0, b]) \times \mathbb{Z}_p$ mapping $(g, i)$ to
$(\sigma g, i + 1)$. -/
def bernsteinSkewShift {a b s : ℝ} (P : SignalParams a b s) :
    (BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b) × ZMod P.p) ≃ₜ
      (BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b) × ZMod P.p) where
  toFun u := (BoundedContinuousFunction.bernsteinShift (Set.Icc (a + P.ε₀) b) u.1, u.2 + 1)
  invFun u :=
    ((BoundedContinuousFunction.bernsteinShift (Set.Icc (a + P.ε₀) b)).symm u.1, u.2 - 1)
  left_inv u :=
    Prod.ext ((BoundedContinuousFunction.bernsteinShift _).symm_apply_apply u.1)
      (add_sub_cancel_right u.2 1)
  right_inv u :=
    Prod.ext ((BoundedContinuousFunction.bernsteinShift _).apply_symm_apply u.1)
      (sub_add_cancel u.2 1)
  continuous_toFun :=
    ((BoundedContinuousFunction.bernsteinShift _).continuous.comp continuous_fst).prodMk
      ((continuous_of_discreteTopology (f := fun z : ZMod P.p ↦ z + 1)).comp continuous_snd)
  continuous_invFun :=
    ((BoundedContinuousFunction.bernsteinShift _).symm.continuous.comp continuous_fst).prodMk
      ((continuous_of_discreteTopology (f := fun z : ZMod P.p ↦ z - 1)).comp continuous_snd)

/-- Definitional equation for `bernsteinSkewShift`. -/
theorem bernsteinSkewShift_def {a b s : ℝ} (P : SignalParams a b s) :
    bernsteinSkewShift P =
      { toFun := fun u ↦
          (BoundedContinuousFunction.bernsteinShift (Set.Icc (a + P.ε₀) b) u.1, u.2 + 1)
        invFun := fun u ↦
          ((BoundedContinuousFunction.bernsteinShift (Set.Icc (a + P.ε₀) b)).symm u.1,
            u.2 - 1)
        left_inv := fun u ↦
          Prod.ext ((BoundedContinuousFunction.bernsteinShift _).symm_apply_apply u.1)
            (add_sub_cancel_right u.2 1)
        right_inv := fun u ↦
          Prod.ext ((BoundedContinuousFunction.bernsteinShift _).apply_symm_apply u.1)
            (sub_add_cancel u.2 1)
        continuous_toFun :=
          ((BoundedContinuousFunction.bernsteinShift _).continuous.comp continuous_fst).prodMk
            ((continuous_of_discreteTopology (f := fun z : ZMod P.p ↦ z + 1)).comp continuous_snd)
        continuous_invFun :=
          ((BoundedContinuousFunction.bernsteinShift _).symm.continuous.comp
            continuous_fst).prodMk
            ((continuous_of_discreteTopology (f := fun z : ZMod P.p ↦ z - 1)).comp
              continuous_snd) } := by
  rfl

/-- Pointwise evaluation of `bernsteinSkewShift`. -/
@[simp, grind =]
theorem bernsteinSkewShift_apply {a b s : ℝ} (P : SignalParams a b s)
    (u : BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b) × ZMod P.p) :
    bernsteinSkewShift P u =
      (BoundedContinuousFunction.bernsteinShift (Set.Icc (a + P.ε₀) b) u.1, u.2 + 1) := by
  rfl

/-- Pointwise inverse evaluation of `bernsteinSkewShift`. -/
@[simp, grind =]
theorem bernsteinSkewShift_symm_apply {a b s : ℝ} (P : SignalParams a b s)
    (u : BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b) × ZMod P.p) :
    (bernsteinSkewShift P).symm u =
      ((BoundedContinuousFunction.bernsteinShift (Set.Icc (a + P.ε₀) b)).symm u.1, u.2 - 1) := by
  rfl

/-- Evaluation of `bernsteinSkewShift` for $i < p - 1$. -/
theorem bernsteinSkewShift_apply_lt {a b s : ℝ} (P : SignalParams a b s)
    (g : BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b))
    {i : ZMod P.p} (_hi : i.val < P.p - 1) :
    bernsteinSkewShift P (g, i) =
      (BoundedContinuousFunction.bernsteinShift (Set.Icc (a + P.ε₀) b) g, i + 1) := by
  rfl

/-- Evaluation of `bernsteinSkewShift` at the cyclic wraparound coordinate $i = p - 1$. -/
theorem bernsteinSkewShift_apply_last {a b s : ℝ} (P : SignalParams a b s)
    (g : BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b))
    {i : ZMod P.p} (hi : i.val = P.p - 1) :
    bernsteinSkewShift P (g, i) =
      (BoundedContinuousFunction.bernsteinShift (Set.Icc (a + P.ε₀) b) g, 0) := by
  have : NeZero P.p := P.neZero_p
  have hp : 0 < P.p := P.p_pos
  have hi1 : i + 1 = 0 := by
    calc i + 1 = ((i.val : ℕ) : ZMod P.p) + 1 := by rw [ZMod.natCast_zmod_val]
      _ = ((i.val + 1 : ℕ) : ZMod P.p) := by push_cast; ring
      _ = ((P.p : ℕ) : ZMod P.p) := by rw [hi, Nat.sub_add_cancel hp]
      _ = 0 := ZMod.natCast_self P.p
  simp [hi1]

/-! ### 2. Signal Map `F`: Continuity, Injectivity, and Equivariance -/

/-- Signal embedding map $F : Y \times \mathbb{Z}_p \to
\mathcal{B}^{\mathbb{C}}([a + \varepsilon_0, b]) \times \mathbb{Z}_p$. -/
def signalMap {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P)
    (u : toeplitzSubshift P.q P.ratio × ZMod P.p) :
    BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b) × ZMod P.p :=
  (signalOfPoint P K u, u.2)

/-- Definitional equation for `signalMap`. -/
theorem signalMap_def {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P) :
    signalMap P K = fun u ↦ (signalOfPoint P K u, u.2) := by
  rfl

/-- Pointwise evaluation of `signalMap`. -/
@[simp, grind =]
theorem signalMap_apply {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P)
    (u : toeplitzSubshift P.q P.ratio × ZMod P.p) :
    signalMap P K u = (signalOfPoint P K u, u.2) := by
  rfl

private theorem bernsteinDist_le_add_tail_of_forall_dist_le
    {f g : ℝ →ᵇ ℂ} (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) (N : ℕ) {η : ℝ}
    (hlocal : ∀ x ∈ Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1), dist (f x) (g x) ≤ η) :
    BoundedContinuousFunction.bernsteinDist f g ≤ η + 2 / (2 : ℝ) ^ (N + 1) := by
  have hlocN : BoundedContinuousFunction.localSupDist N f g ≤ η := by
    rw [BoundedContinuousFunction.localSupDist_def]
    refine csSup_le ⟨dist (f 0) (g 0), Set.mem_image_of_mem _
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) N], by positivity⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hlocal x hx
  have hgeom_head : (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (2 : ℝ) ^ (n + 1)) ≤ 1 := by
    have hsum : HasSum (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (n + 1)) 1 := by
      refine (hasSum_geometric_two' (1 : ℝ)).congr_fun fun n ↦ ?_
      rw [pow_succ']; ring
    refine (hsum.summable.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ by positivity).trans_eq ?_
    exact hsum.tsum_eq
  have hη_nn : 0 ≤ η := dist_nonneg.trans (hlocal 0 ⟨by linarith [Nat.cast_nonneg (α := ℝ) N],
    by positivity⟩)
  have hhead :
      (∑ n ∈ Finset.range (N + 1),
        BoundedContinuousFunction.localSupDist n f g / (2 : ℝ) ^ (n + 1)) ≤ η := by
    calc ∑ n ∈ Finset.range (N + 1),
          BoundedContinuousFunction.localSupDist n f g / (2 : ℝ) ^ (n + 1)
        ≤ ∑ n ∈ Finset.range (N + 1), η * (1 / (2 : ℝ) ^ (n + 1)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hle := BoundedContinuousFunction.localSupDist_mono
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) f g
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hle.trans hlocN) (by positivity)
      _ = η * ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (2 : ℝ) ^ (n + 1) := by rw [← Finset.mul_sum]
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hgeom_head hη_nn
      _ = η := mul_one η
  have hgeom_tail :
      HasSum (fun n : ℕ ↦ (2 : ℝ) / (2 : ℝ) ^ (n + (N + 1) + 1)) (2 / (2 : ℝ) ^ (N + 1)) := by
    have hsum := hasSum_geometric_two' (2 / (2 : ℝ) ^ (N + 1))
    refine hsum.congr_fun fun n ↦ ?_
    rw [show n + (N + 1) + 1 = (N + 1) + 1 + n by omega, pow_add, pow_add, pow_one]
    ring
  have hbd : ∀ n : ℕ, BoundedContinuousFunction.localSupDist n f g ≤ 2 := fun n ↦
    (BoundedContinuousFunction.localSupDist_le_dist n f g).trans
      ((dist_le_norm_add_norm f g).trans (by linarith))
  have htail :
      (∑' n : ℤ, 0) + ∑' n : ℕ, BoundedContinuousFunction.localSupDist (n + (N + 1)) f g /
        (2 : ℝ) ^ (n + (N + 1) + 1) ≤ 2 / (2 : ℝ) ^ (N + 1) := by
    rw [tsum_zero, zero_add, ← hgeom_tail.tsum_eq]
    refine ((summable_nat_add_iff (N + 1)).mpr
      (BoundedContinuousFunction.bernsteinDist_summable f g)).tsum_le_tsum (fun n ↦ ?_)
      hgeom_tail.summable
    exact div_le_div_of_nonneg_right (hbd (n + (N + 1))) (by positivity)
  rw [tsum_zero, zero_add] at htail
  rw [BoundedContinuousFunction.bernsteinDist_def,
    ← (BoundedContinuousFunction.bernsteinDist_summable f g).sum_add_tsum_nat_add (N + 1)]
  linarith

/-- Continuity of `signalOfPoint P K`. -/
theorem continuous_signalOfPoint {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) :
    Continuous (signalOfPoint P K) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rcases u₀ with ⟨y₀, i₀⟩
  rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have htail2 : 2 / (2 : ℝ) ^ (N + 1) < ε / 2 := by
    have hpow : (1 / 2 : ℝ) ^ N = ((2 : ℝ) ^ N)⁻¹ := by simp [one_div]
    rw [hpow] at hN
    calc 2 / (2 : ℝ) ^ (N + 1) = 2 * ((2 : ℝ) ^ N)⁻¹ / 2 := by rw [pow_succ]; ring
      _ = ((2 : ℝ) ^ N)⁻¹ := by ring
      _ < ε / 4 := hN
      _ < ε / 2 := by linarith
  have hC : 0 < signalNormConst P K := signalNormConst_pos P K
  obtain ⟨L, hL⟩ := exists_uniform_kernel_tail P K ((N : ℝ) + 1) (by positivity)
    (show 0 < ε * signalNormConst P K / 32 by positivity)
  let I : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let U₀ : Set (toeplitzSubshift P.q P.ratio) :=
    ⋂ n ∈ I, {y : toeplitzSubshift P.q P.ratio | dist (y.1 n) (y₀.1 n) < ε / 8}
  have hU₀_open : IsOpen U₀ :=
    isOpen_biInter_finset fun n _ ↦
      (isOpen_lt ((continuous_apply n).comp continuous_subtype_val |>.dist continuous_const)
        continuous_const)
  have hy₀_mem : y₀ ∈ U₀ := by simp [U₀, hε]
  rw [nhds_prod_eq]
  refine Filter.mem_of_superset
    (Filter.prod_mem_prod (hU₀_open.mem_nhds hy₀_mem) ((isOpen_discrete {i₀}).mem_nhds rfl)) ?_
  rintro ⟨y, i⟩ ⟨hy, hi⟩
  rw [Set.mem_singleton_iff] at hi
  subst hi
  simp only [Set.mem_ofPred_eq, Metric.mem_ball]
  change BoundedContinuousFunction.bernsteinDist (signalOfPoint P K (y, i)).1
    (signalOfPoint P K (y₀, i)).1 < ε
  have hlocal : ∀ x ∈ Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1),
      dist ((signalOfPoint P K (y, i)).1 x) ((signalOfPoint P K (y₀, i)).1 x) ≤ ε / 4 := by
    intro x hx
    rw [Complex.dist_eq, signalOfPoint_coe_apply, signalOfPoint_coe_apply,
      ← mul_sub, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC.le]
    let dterm : ℤ → ℂ := fun n ↦ ∑ j : Fin P.q,
      (cubeCoeff (y.1 n j) - cubeCoeff (y₀.1 n j)) * K.fn (x + signalShift P n j i)
    have hd_eq :
        (∑' n : ℤ, ∑ j : Fin P.q,
          (((y.1 n j).1.1 : ℂ) + ((y.1 n j).2.1 : ℂ) * Complex.I) *
            K.fn (x - ((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)) +
              (i.val : ℝ))) -
        (∑' n : ℤ, ∑ j : Fin P.q,
          (((y₀.1 n j).1.1 : ℂ) + ((y₀.1 n j).2.1 : ℂ) * Complex.I) *
            K.fn (x - ((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)) +
              (i.val : ℝ))) =
          ∑' n : ℤ, dterm n := by
      have hs₁ : Summable (fun n : ℤ ↦ ∑ j : Fin P.q,
          cubeCoeff (y.1 n j) * K.fn (x + signalShift P n j i)) := by
        refine ((summable_kernel_row P K x i).mul_left 2).of_norm_bounded fun n ↦ ?_
        calc ‖∑ j : Fin P.q, cubeCoeff (y.1 n j) * K.fn (x + signalShift P n j i)‖
            ≤ ∑ j : Fin P.q, 2 * ‖K.fn (x + signalShift P n j i)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (norm_cubeCoeff_le_two _) (norm_nonneg _))
          _ = 2 * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ := (Finset.mul_sum _ _ _).symm
      have hs₂ : Summable (fun n : ℤ ↦ ∑ j : Fin P.q,
          cubeCoeff (y₀.1 n j) * K.fn (x + signalShift P n j i)) := by
        refine ((summable_kernel_row P K x i).mul_left 2).of_norm_bounded fun n ↦ ?_
        calc ‖∑ j : Fin P.q, cubeCoeff (y₀.1 n j) * K.fn (x + signalShift P n j i)‖
            ≤ ∑ j : Fin P.q, 2 * ‖K.fn (x + signalShift P n j i)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (norm_cubeCoeff_le_two _) (norm_nonneg _))
          _ = 2 * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ := (Finset.mul_sum _ _ _).symm
      have heq1 : (fun n : ℤ ↦ ∑ j : Fin P.q,
          (((y.1 n j).1.1 : ℂ) + ((y.1 n j).2.1 : ℂ) * Complex.I) *
            K.fn (x - ((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)) +
              (i.val : ℝ))) =
          fun n ↦ ∑ j : Fin P.q, cubeCoeff (y.1 n j) * K.fn (x + signalShift P n j i) := by
        ext n; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [cubeCoeff_def, signalShift_add_eq]
        have hq : (P.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.hq_pos; omega)
        congr 2; field_simp; ring
      have heq2 : (fun n : ℤ ↦ ∑ j : Fin P.q,
          (((y₀.1 n j).1.1 : ℂ) + ((y₀.1 n j).2.1 : ℂ) * Complex.I) *
            K.fn (x - ((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)) +
              (i.val : ℝ))) =
          fun n ↦ ∑ j : Fin P.q, cubeCoeff (y₀.1 n j) * K.fn (x + signalShift P n j i) := by
        ext n; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [cubeCoeff_def, signalShift_add_eq]
        have hq : (P.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.hq_pos; omega)
        congr 2; field_simp; ring
      rw [heq1, heq2, ← hs₁.tsum_sub hs₂]
      congr 1 with n
      simp only [dterm, ← Finset.sum_sub_distrib, sub_mul]
    rw [hd_eq]
    let M : ℤ → ℝ := fun n ↦ if L < n.natAbs then
        4 * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖
      else
        (ε / 4) * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖
    have hM_sum : Summable M := by
      have hbd : Summable (fun n : ℤ ↦ max 4 (ε / 4) *
          ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖) :=
        (summable_kernel_row P K x i).mul_left _
      refine hbd.of_nonneg_of_le (fun n ↦ by
        dsimp [M]; split_ifs <;> positivity) fun n ↦ by
        dsimp [M]; split_ifs
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hd_sum : Summable dterm := by
      refine hM_sum.of_norm_bounded fun n ↦ ?_
      dsimp [dterm, M]
      by_cases hn : L < n.natAbs
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
        refine (norm_sum_le _ _).trans (by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (norm_cubeCoeff_sub_le (y.1 n) (y₀.1 n) j).trans
            (by nlinarith [dist_cubeAlphabet_le_one (y.1 n) (y₀.1 n)]))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
        have hnI : n ∈ I := by dsimp [I]; rw [Finset.mem_Icc]; omega
        have hdist : dist (y.1 n) (y₀.1 n) < ε / 8 := Set.mem_iInter₂.mp hy n hnI
        refine (norm_sum_le _ _).trans (by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (norm_cubeCoeff_sub_le (y.1 n) (y₀.1 n) j).trans (by linarith))
    have hts_le : ‖∑' n : ℤ, dterm n‖ ≤ ∑' n : ℤ, M n := by
      refine (norm_tsum_le_tsum_norm hd_sum.norm).trans ?_
      exact hd_sum.norm.tsum_le_tsum (fun n ↦ by
        dsimp [dterm, M]
        by_cases hn : L < n.natAbs
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
          refine (norm_sum_le _ _).trans (by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact (norm_cubeCoeff_sub_le (y.1 n) (y₀.1 n) j).trans
              (by nlinarith [dist_cubeAlphabet_le_one (y.1 n) (y₀.1 n)]))
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
          have hnI : n ∈ I := by dsimp [I]; rw [Finset.mem_Icc]; omega
          have hdist : dist (y.1 n) (y₀.1 n) < ε / 8 := Set.mem_iInter₂.mp hy n hnI
          refine (norm_sum_le _ _).trans (by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact (norm_cubeCoeff_sub_le (y.1 n) (y₀.1 n) j).trans (by linarith))) hM_sum
    have hM_split : M = fun n ↦
        (if L < n.natAbs then 4 * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ else 0) +
        (if L < n.natAbs then 0 else
          (ε / 4) * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖) := by
      ext n; dsimp [M]; split_ifs <;> ring
    have hs_tail : Summable (fun n : ℤ ↦
        if L < n.natAbs then 4 * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ else 0) :=
      ((summable_kernel_row P K x i).mul_left 4).of_nonneg_of_le
        (fun n ↦ by split_ifs <;> positivity)
        (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
    have hs_head : Summable (fun n : ℤ ↦
        if L < n.natAbs then 0 else
          (ε / 4) * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖) :=
      ((summable_kernel_row P K x i).mul_left (ε / 4)).of_nonneg_of_le
        (fun n ↦ by split_ifs <;> positivity)
        (fun n ↦ by split_ifs <;> [positivity; exact le_rfl])
    have htail_val : (∑' n : ℤ, if L < n.natAbs then
        4 * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ else 0) <
        4 * (ε * signalNormConst P K / 32) := by
      have heq : (fun n : ℤ ↦ if L < n.natAbs then
          4 * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ else 0) =
          fun n ↦ 4 * (if L < n.natAbs then
            ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ else 0) := by
        ext n; split_ifs <;> ring
      rw [heq, tsum_mul_left]
      exact mul_lt_mul_of_pos_left (hL x hx i L le_rfl) (by norm_num)
    have hhead_val : (∑' n : ℤ, if L < n.natAbs then 0 else
        (ε / 4) * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖) ≤
        (ε / 4) * (signalNormConst P K / 2) := by
      have hle : (∑' n : ℤ, if L < n.natAbs then 0 else
          (ε / 4) * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖) ≤
          ∑' n : ℤ, (ε / 4) * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ :=
        hs_head.tsum_le_tsum (fun n ↦ by split_ifs <;> [positivity; exact le_rfl])
          ((summable_kernel_row P K x i).mul_left _)
      rw [tsum_mul_left] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (tsum_kernel_row_le P K x i) (by positivity))
    have hts_M : ∑' n : ℤ, M n =
        (∑' n : ℤ, if L < n.natAbs then
          4 * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖ else 0) +
        (∑' n : ℤ, if L < n.natAbs then 0 else
          (ε / 4) * ∑ j : Fin P.q, ‖K.fn (x + signalShift P n j i)‖) := by
      conv_lhs => rw [hM_split]
      exact hs_tail.tsum_add hs_head
    calc (signalNormConst P K)⁻¹ * ‖∑' n : ℤ, dterm n‖
        ≤ (signalNormConst P K)⁻¹ * ∑' n : ℤ, M n :=
          mul_le_mul_of_nonneg_left hts_le (inv_nonneg.mpr hC.le)
      _ ≤ (signalNormConst P K)⁻¹ * (4 * (ε * signalNormConst P K / 32) +
            (ε / 4) * (signalNormConst P K / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hC.le)
          rw [hts_M]; linarith
      _ = ε / 4 := by field_simp [hC.ne']; ring
  have hdist_le := bernsteinDist_le_add_tail_of_forall_dist_le
    (signalOfPoint P K (y, i)).norm_le_one (signalOfPoint P K (y₀, i)).norm_le_one N hlocal
  linarith

/-- Continuity of `signalMap P K`. -/
theorem continuous_signalMap {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P) :
    Continuous (signalMap P K) :=
  (continuous_signalOfPoint P K).prodMk continuous_snd

/-- Injectivity of `signalMap P K`. -/
theorem injective_signalMap {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P) :
    Function.Injective (signalMap P K) := by
  rintro ⟨y₁, i₁⟩ ⟨y₂, i₂⟩ h
  have hi : i₁ = i₂ := congrArg Prod.snd h
  subst hi
  have hg : signalOfPoint P K (y₁, i₁) = signalOfPoint P K (y₂, i₁) := congrArg Prod.fst h
  have hC_ne : (signalNormConst P K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (signalNormConst_pos P K).ne'
  have hq_pos : 0 < P.q := by have := P.hq_pos; omega
  have hq_ne : (P.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  suffices hy : y₁.1 = y₂.1 from Prod.ext (Subtype.ext hy) rfl
  funext m j₀
  let x : ℝ := ((P.p : ℝ) / (P.q : ℝ)) * ((m : ℝ) * (P.q : ℝ) + (j₀ : ℝ)) - (i₁.val : ℝ)
  have hval := congrArg (fun g : BoundedContinuousFunction.BernsteinSpace _ ↦ g.1 x) hg
  rw [signalOfPoint_coe_apply, signalOfPoint_coe_apply] at hval
  have hts : (∑' n : ℤ, ∑ j : Fin P.q,
      (((y₁.1 n j).1.1 : ℂ) + ((y₁.1 n j).2.1 : ℂ) * Complex.I) *
        K.fn (x - ((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)) + (i₁.val : ℝ))) =
      ∑' n : ℤ, ∑ j : Fin P.q,
      (((y₂.1 n j).1.1 : ℂ) + ((y₂.1 n j).2.1 : ℂ) * Complex.I) *
        K.fn (x - ((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)) + (i₁.val : ℝ)) :=
    mul_left_cancel₀ (one_div_ne_zero hC_ne) hval
  have harg : ∀ (n : ℤ) (j : Fin P.q),
      x - ((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)) + (i₁.val : ℝ) =
        ((P.p : ℝ) / (P.q : ℝ)) *
          ((((m - n) * (P.q : ℤ) + ((j₀ : ℤ) - (j : ℤ)) : ℤ) : ℝ)) := fun n j ↦ by
    dsimp [x]; push_cast; ring
  have hk_zero : ∀ (n : ℤ) (j : Fin P.q),
      (m - n) * (P.q : ℤ) + ((j₀ : ℤ) - (j : ℤ)) = 0 ↔ n = m ∧ j = j₀ := fun n j ↦ by
    constructor
    · intro hk
      have hn : n = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (1 : ℤ) ≤ m - n := by omega
          have h2 : (P.q : ℤ) ≤ (m - n) * (P.q : ℤ) := by nlinarith
          have hj0 : (0 : ℤ) ≤ (j₀ : ℤ) := Nat.cast_nonneg _
          have hj : (j : ℤ) < (P.q : ℤ) := Nat.cast_lt.mpr j.2
          omega
        · have h1 : m - n ≤ -1 := by omega
          have h2 : (m - n) * (P.q : ℤ) ≤ -(P.q : ℤ) := by nlinarith
          have hj : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
          have hj0 : (j₀ : ℤ) < (P.q : ℤ) := Nat.cast_lt.mpr j₀.2
          omega
      subst hn
      refine ⟨rfl, Fin.ext ?_⟩
      omega
    · rintro ⟨rfl, rfl⟩; ring
  have hK_collapse : ∀ (y : toeplitzSubshift P.q P.ratio),
      (∑' n : ℤ, ∑ j : Fin P.q,
        (((y.1 n j).1.1 : ℂ) + ((y.1 n j).2.1 : ℂ) * Complex.I) *
          K.fn (x - ((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)) +
            (i₁.val : ℝ))) =
        ((y.1 m j₀).1.1 : ℂ) + ((y.1 m j₀).2.1 : ℂ) * Complex.I := fun y ↦ by
    have hinner : ∀ n : ℤ,
        (∑ j : Fin P.q,
          (((y.1 n j).1.1 : ℂ) + ((y.1 n j).2.1 : ℂ) * Complex.I) *
            K.fn (x - ((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)) +
              (i₁.val : ℝ))) =
        if n = m then
          ((y.1 m j₀).1.1 : ℂ) + ((y.1 m j₀).2.1 : ℂ) * Complex.I
        else 0 := fun n ↦ by
      split_ifs with hn
      · rw [hn, Finset.sum_eq_single j₀]
        · rw [harg m j₀]
          have h0 : ((m - m) * (P.q : ℤ) + ((j₀ : ℤ) - (j₀ : ℤ)) : ℤ) = 0 := by ring
          rw [h0, Int.cast_zero, mul_zero, K.hzero, mul_one]
        · intro j _ hne
          rw [harg m j]
          have hne' : (m - m) * (P.q : ℤ) + ((j₀ : ℤ) - (j : ℤ)) ≠ 0 := by
            intro h0; exact hne ((hk_zero m j).mp h0).2
          rw [K.hlattice _ hne', mul_zero]
        · intro hj0; exact False.elim (hj0 (Finset.mem_univ j₀))
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [harg n j]
        have hne' : (m - n) * (P.q : ℤ) + ((j₀ : ℤ) - (j : ℤ)) ≠ 0 := by
          intro h0; exact hn ((hk_zero n j).mp h0).1
        rw [K.hlattice _ hne', mul_zero]
    simp_rw [hinner]
    exact tsum_ite_eq m _
  rw [hK_collapse y₁, hK_collapse y₂] at hts
  have hre : (y₁.1 m j₀).1.1 = (y₂.1 m j₀).1.1 := by
    have := congrArg Complex.re hts; simpa using this
  have him : (y₁.1 m j₀).2.1 = (y₂.1 m j₀).2.1 := by
    have := congrArg Complex.im hts; simpa using this
  exact Prod.ext (Subtype.ext hre) (Subtype.ext him)

/-- Shift equivariance $F \circ S = T \circ F$ of `signalMap`. -/
theorem semiconj_signalMap {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P) :
    Function.Semiconj (signalMap P K)
      (@skewShiftHomeomorph P.q P.p P.neZero_p (toeplitzSubshift P.q P.ratio)
        (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).1
        (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).2)
      (bernsteinSkewShift P) := by
  have : NeZero P.p := P.neZero_p
  have hp : 0 < P.p := P.p_pos
  have hq_pos : 0 < P.q := by have := P.hq_pos; omega
  have hq_ne : (P.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  rintro ⟨y, i⟩
  simp only [skewShiftHomeomorph_apply, signalMap_apply, bernsteinSkewShift_apply]
  split_ifs with hi
  · refine Prod.ext ?_ rfl
    apply BoundedContinuousFunction.BernsteinSpace.ext
    ext x
    rw [signalOfPoint_coe_apply, BoundedContinuousFunction.bernsteinShift_coe_apply,
      signalOfPoint_coe_apply]
    have hval : ((i + 1 : ZMod P.p).val : ℝ) = (i.val : ℝ) + 1 := by
      have hcast : i + 1 = ((i.val + 1 : ℕ) : ZMod P.p) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
      push_cast; ring
    simp_rw [hval]
    congr 1; congr 1 with n; congr 1 with j; congr 2; ring
  · have hi_last : i.val = P.p - 1 := by have := ZMod.val_lt i; omega
    have hi1 : i + 1 = 0 := by
      calc i + 1 = ((i.val : ℕ) : ZMod P.p) + 1 := by rw [ZMod.natCast_zmod_val]
        _ = ((i.val + 1 : ℕ) : ZMod P.p) := by push_cast; ring
        _ = ((P.p : ℕ) : ZMod P.p) := by rw [hi_last, Nat.sub_add_cancel hp]
        _ = 0 := ZMod.natCast_self P.p
    refine Prod.ext ?_ hi1.symm
    apply BoundedContinuousFunction.BernsteinSpace.ext
    ext x
    rw [signalOfPoint_coe_apply, BoundedContinuousFunction.bernsteinShift_coe_apply,
      signalOfPoint_coe_apply]
    simp_rw [ZMod.val_zero, Nat.cast_zero, add_zero]
    congr 1
    let g : ℤ → ℂ := fun n ↦ ∑ j : Fin P.q,
      (((y.1 n j).1.1 : ℂ) + ((y.1 n j).2.1 : ℂ) * Complex.I) *
        K.fn ((x + 1) - ((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)) +
          (i.val : ℝ))
    have hshift : (fun n : ℤ ↦ ∑ j : Fin P.q,
        ((((subshiftHomeomorph (toeplitzSubshift P.q P.ratio)
            (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).1
            (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).2 y).1 n j).1.1 : ℂ) +
          (((subshiftHomeomorph (toeplitzSubshift P.q P.ratio)
            (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).1
            (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).2 y).1 n j).2.1 : ℂ) *
            Complex.I) *
          K.fn (x - ((P.p : ℝ) / (P.q : ℝ)) * ((n : ℝ) * (P.q : ℝ) + (j : ℝ)))) =
        fun n ↦ g (n + 1) := by
      ext n
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [subshiftHomeomorph_coe_apply, Dynamics.twoSidedShift_apply]
      congr 2
      have hip : (i.val : ℝ) = (P.p : ℝ) - 1 := by
        rw [hi_last, Nat.cast_sub hp, Nat.cast_one]
      rw [hip]
      push_cast; field_simp; ring
    rw [hshift]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq g

end Papers.arxiv_2204_03902
