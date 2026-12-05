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

public import Papers.arxiv_2204_03902.SignalMap
public import PaperLib.Dynamics.Topological.Embedding
public import PaperLib.Topology.Homeomorph.Conjugacy

/-!
# Carrier Wave `H`, Spectral Separation `G`, and Conjugacy onto `(X, σ)`

This module formalizes the carrier separation embedding $G$ and resulting subsystem
$X = (G \circ F)(Y \times \mathbb{Z}_p) \subseteq \mathcal{B}^{\mathbb{C}}([a, b])$ from §3 Part 2
(`main.tex:663-670` and `739-742`) of Jianjie Zhao, *Minimal subsystems of given mean dimension in
Bernstein spaces* (`arXiv:2204.03902`):

1. Carrier wave `carrierWave`
   $H : \mathbb{Z}_p \to \mathcal{B}^{\mathbb{C}}([a, a + \varepsilon_0 / 2])$ with frequency
   $+c \in (a, a + \varepsilon_0 / 2)$ (repairing the sign $-2\pi i c$ written
   in `main.tex:666, 740`).
2. Spectral-separation embedding `embedToBernstein` $G$ into $\mathcal{B}^{\mathbb{C}}([a, b])$.
3. Combined embedding `signalEmbedding` $G \circ F$, compact invariant subsystem
   `signalSystem` $X$, and topological conjugacy `signalSystemConjugacy` onto $(X, \sigma)$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_03902

open Filter Function Set Topology
open scoped BoundedContinuousFunction NNReal

/-! ### 1. Carrier Wave `H` and Spectral Separation Embedding `G` -/

/-- Carrier wave $H(i)(x) = e^{2\pi i c (x + i)}$ in
$\mathcal{B}^{\mathbb{C}}([a, a + \varepsilon_0 / 2])$, having positive spectral frequency
$c \in (a, a + \varepsilon_0 / 2)$. -/
def carrierWave {a b s : ℝ} (P : SignalParams a b s) (i : ZMod P.p) :
    BoundedContinuousFunction.BernsteinSpace (Set.Icc a (a + P.ε₀ / 2)) :=
  ⟨BoundedContinuousFunction.expModulate P.c (i.val : ℝ),
    BoundedContinuousFunction.norm_expModulate_le_one P.c (i.val : ℝ),
    BoundedContinuousFunction.isBandLimitedOn_expModulate
      (⟨P.hc_gt.le, P.hc_lt.le⟩ : P.c ∈ Set.Icc a (a + P.ε₀ / 2)) (i.val : ℝ)⟩

/-- Definitional equation for `carrierWave`. -/
theorem carrierWave_def {a b s : ℝ} (P : SignalParams a b s) (i : ZMod P.p) :
    carrierWave P i =
      ⟨BoundedContinuousFunction.expModulate P.c (i.val : ℝ),
        BoundedContinuousFunction.norm_expModulate_le_one P.c (i.val : ℝ),
        BoundedContinuousFunction.isBandLimitedOn_expModulate
          (⟨P.hc_gt.le, P.hc_lt.le⟩ : P.c ∈ Set.Icc a (a + P.ε₀ / 2)) (i.val : ℝ)⟩ := by
  rfl

/-- Pointwise evaluation of `carrierWave`. -/
@[simp, grind =]
theorem carrierWave_coe_apply {a b s : ℝ} (P : SignalParams a b s) (i : ZMod P.p) (x : ℝ) :
    (carrierWave P i).1 x =
      Complex.exp (2 * Real.pi * Complex.I * P.c * (x + (i.val : ℝ))) := by
  change BoundedContinuousFunction.expModulate P.c (i.val : ℝ) x = _
  rw [BoundedContinuousFunction.expModulate_apply]

/-- Continuity of `carrierWave P`. -/
theorem continuous_carrierWave {a b s : ℝ} (P : SignalParams a b s) :
    Continuous (carrierWave P) :=
  continuous_of_discreteTopology

/-- Cyclic shift identity $H(i + 1)(x) = H(i)(x + 1)$ for `carrierWave`. -/
theorem carrierWave_succ_coe_apply {a b s : ℝ} (P : SignalParams a b s) (i : ZMod P.p)
    (x : ℝ) : (carrierWave P (i + 1)).1 x = (carrierWave P i).1 (x + 1) := by
  have : NeZero P.p := P.neZero_p
  have hp : 0 < P.p := P.p_pos
  have hp_ne : (P.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [carrierWave_coe_apply, carrierWave_coe_apply]
  by_cases hlt : i.val + 1 < P.p
  · have hcast : i + 1 = ((i.val + 1 : ℕ) : ZMod P.p) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast_of_lt hlt]
    congr 1; push_cast; ring
  · have hi_last : i.val = P.p - 1 := by have := ZMod.val_lt i; omega
    have hi1 : i + 1 = 0 := by
      calc i + 1 = ((i.val : ℕ) : ZMod P.p) + 1 := by rw [ZMod.natCast_zmod_val]
        _ = ((i.val + 1 : ℕ) : ZMod P.p) := by push_cast; ring
        _ = ((P.p : ℕ) : ZMod P.p) := by rw [hi_last, Nat.sub_add_cancel hp]
        _ = 0 := ZMod.natCast_self P.p
    simp only [hi1, ZMod.val_zero, Nat.cast_zero, Complex.ofReal_zero, add_zero]
    have hpC : (P.p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (P.c : ℂ) *
        ((x : ℂ) + 1 + (i.val : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (P.c : ℂ) * (x : ℂ) +
          (P.m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [P.hc_eq]
      have hip : (i.val : ℝ) + 1 = (P.p : ℝ) := by
        rw [hi_last, Nat.cast_sub hp, Nat.cast_one]; ring
      have h1 : (x : ℂ) + 1 + (i.val : ℂ) = (x : ℂ) + (P.p : ℂ) := by
        have hipC : (i.val : ℂ) + 1 = (P.p : ℂ) := by exact_mod_cast hip
        linear_combination hipC
      rw [h1]
      push_cast
      field_simp [hpC]
    push_cast
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Injectivity of `carrierWave P` on `ZMod P.p` from $p \nmid m$. -/
theorem carrierWave_injective {a b s : ℝ} (P : SignalParams a b s) :
    Function.Injective (carrierWave P) := by
  have : NeZero P.p := P.neZero_p
  intro i₁ i₂ h
  have h0 := congrArg (fun g : BoundedContinuousFunction.BernsteinSpace _ ↦ g.1 0) h
  rw [carrierWave_coe_apply, carrierWave_coe_apply] at h0
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h0
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hkC : (P.c : ℂ) * ((i₁.val : ℂ) - (i₂.val : ℂ)) = (k : ℂ) := by
    apply mul_left_cancel₀ h2pi_ne
    linear_combination hk
  have hkR : P.c * ((i₁.val : ℝ) - (i₂.val : ℝ)) = (k : ℝ) := by
    have hre := congrArg Complex.re hkC
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.natCast_re, Complex.natCast_im, Complex.intCast_re,
      zero_mul, sub_zero] using hre
  rw [P.hc_eq] at hkR
  have hp_ne : (P.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.p_pos.ne'
  have hmulR : (P.m : ℝ) * ((i₁.val : ℝ) - (i₂.val : ℝ)) = (k : ℝ) * (P.p : ℝ) := by
    field_simp [hp_ne] at hkR ⊢; linarith
  have hmulZ : P.m * ((i₁.val : ℤ) - (i₂.val : ℤ)) = k * (P.p : ℤ) := by exact_mod_cast hmulR
  have hdvd_nat : P.p ∣ (P.m.natAbs * ((i₁.val : ℤ) - (i₂.val : ℤ)).natAbs) := by
    rw [← Int.natAbs_mul]
    refine Int.natCast_dvd.mp ?_
    rw [hmulZ]
    exact dvd_mul_left (P.p : ℤ) k
  have hm_ndvd_nat : ¬ (P.p ∣ P.m.natAbs) := fun h ↦ P.hm_ndvd (Int.natCast_dvd.mpr h)
  have hdvd_diff : P.p ∣ ((i₁.val : ℤ) - (i₂.val : ℤ)).natAbs :=
    (P.hp_prime.dvd_mul.mp hdvd_nat).resolve_left hm_ndvd_nat
  have h1 := ZMod.val_lt i₁
  have h2 := ZMod.val_lt i₂
  have hval : i₁.val = i₂.val := by
    by_contra hne
    have hpos : 0 < ((i₁.val : ℤ) - (i₂.val : ℤ)).natAbs := by omega
    have hlt : ((i₁.val : ℤ) - (i₂.val : ℤ)).natAbs < P.p := by omega
    have hle : P.p ≤ ((i₁.val : ℤ) - (i₂.val : ℤ)).natAbs := Nat.le_of_dvd hpos hdvd_diff
    omega
  rw [← ZMod.natCast_zmod_val i₁, ← ZMod.natCast_zmod_val i₂, hval]

private theorem embedToBernstein_norm {a b s : ℝ} (P : SignalParams a b s)
    (u : BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b) × ZMod P.p) :
    ‖(1 / 2 : ℂ) • (u.1.1 + (carrierWave P u.2).1)‖ ≤ 1 := by
  rw [norm_smul, norm_div, norm_one, Complex.norm_ofNat]
  have hadd : ‖u.1.1 + (carrierWave P u.2).1‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith [u.1.norm_le_one, (carrierWave P u.2).norm_le_one])
  linarith

private theorem embedToBernstein_bl {a b s : ℝ} (P : SignalParams a b s)
    (u : BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b) × ZMod P.p) :
    ((1 / 2 : ℂ) • (u.1.1 + (carrierWave P u.2).1)).IsBandLimitedOn (Set.Icc a b) := by
  have hsub1 : Set.Icc (a + P.ε₀) b ⊆ Set.Icc a b := fun ξ hξ ↦
    ⟨by linarith [hξ.1, P.hε₀_pos], hξ.2⟩
  have hsub2 : Set.Icc a (a + P.ε₀ / 2) ⊆ Set.Icc a b := fun ξ hξ ↦
    ⟨hξ.1, by linarith [hξ.2, P.hε₀_pos, P.hε₀_lt]⟩
  exact ((u.1.isBandLimitedOn.mono hsub1).add
    ((carrierWave P u.2).isBandLimitedOn.mono hsub2)).smul (1 / 2 : ℂ)

/-- Spectral-separation embedding $G :
\mathcal{B}^{\mathbb{C}}([a + \varepsilon_0, b]) \times \mathbb{Z}_p \to
\mathcal{B}^{\mathbb{C}}([a, b])$ sending $(g, i)$ to $\frac{1}{2}(g + H(i))$. -/
def embedToBernstein {a b s : ℝ} (P : SignalParams a b s)
    (u : BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b) × ZMod P.p) :
    BoundedContinuousFunction.BernsteinSpace (Set.Icc a b) :=
  ⟨(1 / 2 : ℂ) • (u.1.1 + (carrierWave P u.2).1),
    embedToBernstein_norm P u, embedToBernstein_bl P u⟩

/-- Pointwise evaluation of `embedToBernstein`. -/
@[simp, grind =]
theorem embedToBernstein_coe_apply {a b s : ℝ} (P : SignalParams a b s)
    (u : BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b) × ZMod P.p) (x : ℝ) :
    (embedToBernstein P u).1 x = (1 / 2 : ℂ) * (u.1.1 x + (carrierWave P u.2).1 x) := by
  rfl

/-- Continuity of `embedToBernstein P`. -/
theorem continuous_embedToBernstein {a b s : ℝ} (P : SignalParams a b s) :
    Continuous (embedToBernstein P) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, i₀⟩
  have hslice : Continuous (fun g :
      BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b) ↦
        embedToBernstein P (g, i₀)) := by
    suffices hlip : LipschitzWith (1 / 2 : ℝ≥0) (fun g :
        BoundedContinuousFunction.BernsteinSpace (Set.Icc (a + P.ε₀) b) ↦
          embedToBernstein P (g, i₀)) from hlip.continuous
    refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
    change BoundedContinuousFunction.bernsteinDist (embedToBernstein P (g₁, i₀)).1
        (embedToBernstein P (g₂, i₀)).1 ≤
      (1 / 2 : ℝ) * BoundedContinuousFunction.bernsteinDist g₁.1 g₂.1
    rw [BoundedContinuousFunction.bernsteinDist_def, BoundedContinuousFunction.bernsteinDist_def,
      ← tsum_mul_left]
    refine (BoundedContinuousFunction.bernsteinDist_summable _ _).tsum_le_tsum (fun n ↦ ?_)
      ((BoundedContinuousFunction.bernsteinDist_summable _ _).mul_left (1 / 2))
    have hloc : BoundedContinuousFunction.localSupDist n (embedToBernstein P (g₁, i₀)).1
        (embedToBernstein P (g₂, i₀)).1 ≤
        (1 / 2 : ℝ) * BoundedContinuousFunction.localSupDist n g₁.1 g₂.1 := by
      rw [BoundedContinuousFunction.localSupDist_def]
      refine csSup_le ⟨dist ((embedToBernstein P (g₁, i₀)).1 0)
          ((embedToBernstein P (g₂, i₀)).1 0),
        Set.mem_image_of_mem _ ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by positivity⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hdiff : dist ((embedToBernstein P (g₁, i₀)).1 x)
          ((embedToBernstein P (g₂, i₀)).1 x) = (1 / 2 : ℝ) * dist (g₁.1 x) (g₂.1 x) := by
        rw [Complex.dist_eq, Complex.dist_eq, embedToBernstein_coe_apply,
          embedToBernstein_coe_apply]
        have hrew : (1 / 2 : ℂ) * (g₁.1 x + (carrierWave P i₀).1 x) -
            (1 / 2 : ℂ) * (g₂.1 x + (carrierWave P i₀).1 x) =
            ((1 / 2 : ℝ) : ℂ) * (g₁.1 x - g₂.1 x) := by
          push_cast; ring
        rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      rw [hdiff]
      exact mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_apply_le_localSupDist hx)
        (by norm_num)
    calc BoundedContinuousFunction.localSupDist n (embedToBernstein P (g₁, i₀)).1
            (embedToBernstein P (g₂, i₀)).1 / (2 : ℝ) ^ (n + 1)
        ≤ ((1 / 2 : ℝ) * BoundedContinuousFunction.localSupDist n g₁.1 g₂.1) /
            (2 : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right hloc (by positivity)
      _ = (1 / 2 : ℝ) * (BoundedContinuousFunction.localSupDist n g₁.1 g₂.1 /
            (2 : ℝ) ^ (n + 1)) := by ring
  refine ContinuousAt.congr ((hslice.continuousAt).comp continuousAt_fst) ?_
  rw [Filter.EventuallyEq, nhds_prod_eq]
  exact Filter.mem_of_superset
    (Filter.prod_mem_prod Filter.univ_mem ((isOpen_discrete {i₀}).mem_nhds rfl))
    fun ⟨g, i⟩ ⟨_, hi⟩ ↦ by rw [Set.mem_singleton_iff] at hi; simp [hi.symm]

/-- Injectivity of `embedToBernstein P` by disjoint spectral supports $[a, a + \varepsilon_0/2]$
and $[a + \varepsilon_0, b]$. -/
theorem embedToBernstein_injective {a b s : ℝ} (P : SignalParams a b s) :
    Function.Injective (embedToBernstein P) := by
  rintro ⟨g₁, i₁⟩ ⟨g₂, i₂⟩ h
  have hcoe : (embedToBernstein P (g₁, i₁)).1 = (embedToBernstein P (g₂, i₂)).1 :=
    congrArg Subtype.val h
  have hdiff : g₁.1 - g₂.1 = (carrierWave P i₂).1 - (carrierWave P i₁).1 := by
    ext x
    have hx := congrArg (fun f : ℝ →ᵇ ℂ ↦ f x) hcoe
    simp only [embedToBernstein_coe_apply] at hx
    have h2 : g₁.1 x + (carrierWave P i₁).1 x = g₂.1 x + (carrierWave P i₂).1 x :=
      mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) hx
    change g₁.1 x - g₂.1 x = (carrierWave P i₂).1 x - (carrierWave P i₁).1 x
    linear_combination h2
  have hbl1 : (g₁.1 - g₂.1).IsBandLimitedOn (Set.Icc (a + P.ε₀) b) :=
    g₁.isBandLimitedOn.sub g₂.isBandLimitedOn
  have hbl2 : (g₁.1 - g₂.1).IsBandLimitedOn (Set.Icc a (a + P.ε₀ / 2)) := by
    rw [hdiff]
    exact (carrierWave P i₂).isBandLimitedOn.sub (carrierWave P i₁).isBandLimitedOn
  have hdj : Disjoint (Set.Icc (a + P.ε₀) b) (Set.Icc a (a + P.ε₀ / 2)) :=
    Set.disjoint_left.mpr fun ξ h1 h2 ↦ by linarith [h1.1, h2.2, P.hε₀_pos]
  have hzero : g₁.1 - g₂.1 = 0 := hbl1.eq_zero_of_disjoint isCompact_Icc isClosed_Icc hdj hbl2
  have hg : g₁ = g₂ := BoundedContinuousFunction.BernsteinSpace.ext (sub_eq_zero.mp hzero)
  have hcw : carrierWave P i₁ = carrierWave P i₂ := by
    apply BoundedContinuousFunction.BernsteinSpace.ext
    rw [hzero] at hdiff
    exact (sub_eq_zero.mp hdiff.symm).symm
  exact Prod.ext hg (carrierWave_injective P hcw)

/-- Shift equivariance $G \circ T = \sigma \circ G$ of `embedToBernstein`. -/
theorem semiconj_embedToBernstein {a b s : ℝ} (P : SignalParams a b s) :
    Function.Semiconj (embedToBernstein P) (bernsteinSkewShift P)
      (BoundedContinuousFunction.bernsteinShift (Set.Icc a b)) := by
  rintro ⟨g, i⟩
  apply BoundedContinuousFunction.BernsteinSpace.ext
  ext x
  simp only [bernsteinSkewShift_apply, embedToBernstein_coe_apply,
    BoundedContinuousFunction.bernsteinShift_coe_apply, carrierWave_succ_coe_apply]

/-! ### 2. Combined Signal Embedding `G ∘ F` and Subsystem `(X, σ)` -/

/-- Combined topological dynamical embedding $G \circ F : Y \times \mathbb{Z}_p \to
\mathcal{B}^{\mathbb{C}}([a, b])$. -/
def signalEmbedding {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P)
    (u : toeplitzSubshift P.q P.ratio × ZMod P.p) :
    BoundedContinuousFunction.BernsteinSpace (Set.Icc a b) :=
  embedToBernstein P (signalMap P K u)

/-- Definitional equation for `signalEmbedding`. -/
theorem signalEmbedding_def {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P) :
    signalEmbedding P K = embedToBernstein P ∘ signalMap P K := by
  rfl

/-- Pointwise evaluation of `signalEmbedding`. -/
@[simp, grind =]
theorem signalEmbedding_apply {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P)
    (u : toeplitzSubshift P.q P.ratio × ZMod P.p) :
    signalEmbedding P K u = embedToBernstein P (signalMap P K u) := by
  rfl

/-- Continuity of `signalEmbedding P K`. -/
theorem continuous_signalEmbedding {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) :
    Continuous (signalEmbedding P K) :=
  (continuous_embedToBernstein P).comp (continuous_signalMap P K)

/-- Injectivity of `signalEmbedding P K`. -/
theorem injective_signalEmbedding {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) :
    Function.Injective (signalEmbedding P K) :=
  (embedToBernstein_injective P).comp (injective_signalMap P K)

/-- Shift equivariance $(G \circ F) \circ S = \sigma \circ (G \circ F)$ of `signalEmbedding`. -/
theorem semiconj_signalEmbedding {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) :
    Function.Semiconj (signalEmbedding P K)
      (@skewShiftHomeomorph P.q P.p P.neZero_p (toeplitzSubshift P.q P.ratio)
        (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).1
        (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).2)
      (BoundedContinuousFunction.bernsteinShift (Set.Icc a b)) :=
  (semiconj_embedToBernstein P).comp_left (semiconj_signalMap P K)

/-- The image subsystem $X = (G \circ F)(Y \times \mathbb{Z}_p) \subseteq
\mathcal{B}^{\mathbb{C}}([a, b])$. -/
def signalSystem {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P) :
    Set (BoundedContinuousFunction.BernsteinSpace (Set.Icc a b)) :=
  Set.range (signalEmbedding P K)

/-- Definitional equation for `signalSystem`. -/
theorem signalSystem_def {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P) :
    signalSystem P K = Set.range (signalEmbedding P K) := by
  rfl

/-- Membership characterization for `signalSystem`. -/
@[simp, grind =]
theorem mem_signalSystem_iff {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P)
    {g : BoundedContinuousFunction.BernsteinSpace (Set.Icc a b)} :
    g ∈ signalSystem P K ↔ ∃ u, signalEmbedding P K u = g := by
  rfl

/-- `signalSystem P K` is nonempty. -/
theorem nonempty_signalSystem {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P) :
    (signalSystem P K).Nonempty := by
  obtain ⟨y, hy⟩ := nonempty_toeplitzSubshift P.q P.ratio
  exact ⟨signalEmbedding P K (⟨y, hy⟩, 0), Set.mem_range_self _⟩

/-- `signalSystem P K` is a closed forward-invariant subsystem of
$(\mathcal{B}^{\mathbb{C}}([a, b]), \sigma)$. -/
theorem isClosedInvariant_signalSystem {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) :
    Dynamics.IsClosedInvariant (BoundedContinuousFunction.bernsteinShift (Set.Icc a b))
      (signalSystem P K) := by
  have : CompactSpace (toeplitzSubshift P.q P.ratio) :=
    isCompact_iff_compactSpace.mp (isCompact_toeplitzSubshift P.q P.ratio)
  have : NeZero P.p := P.neZero_p
  exact Dynamics.isClosedInvariant_range_of_equivariant (continuous_signalEmbedding P K)
    (semiconj_signalEmbedding P K)

/-- Canonical homeomorphism $(Y \times \mathbb{Z}_p) \simeq_t X$ induced by `signalEmbedding`. -/
def signalSystemHomeomorph {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P) :
    (toeplitzSubshift P.q P.ratio × ZMod P.p) ≃ₜ signalSystem P K :=
  have : CompactSpace (toeplitzSubshift P.q P.ratio) :=
    isCompact_iff_compactSpace.mp (isCompact_toeplitzSubshift P.q P.ratio)
  have : NeZero P.p := P.neZero_p
  Dynamics.homeomorphRangeOfInjectiveEquivariant (continuous_signalEmbedding P K)
    (injective_signalEmbedding P K)

/-- Forward evaluation of `signalSystemHomeomorph`. -/
@[simp]
theorem signalSystemHomeomorph_apply {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) (u : toeplitzSubshift P.q P.ratio × ZMod P.p) :
    signalSystemHomeomorph P K u =
      ⟨signalEmbedding P K u, (mem_signalSystem_iff P K).mpr ⟨u, rfl⟩⟩ := by
  rfl

/-- Inverse evaluation of `signalSystemHomeomorph` on `⟨signalEmbedding P K u, _⟩`. -/
theorem signalSystemHomeomorph_symm_apply {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) (u : toeplitzSubshift P.q P.ratio × ZMod P.p) :
    (signalSystemHomeomorph P K).symm
        ⟨signalEmbedding P K u, (mem_signalSystem_iff P K).mpr ⟨u, rfl⟩⟩ = u :=
  (signalSystemHomeomorph P K).injective (by simp)

/-- Topological conjugacy from $(Y \times \mathbb{Z}_p, S)$ to $(X, \sigma|_X)$ via
`signalSystemHomeomorph`. -/
theorem signalSystemConjugacy {a b s : ℝ} (P : SignalParams a b s) (K : InterpolationKernel P) :
    (signalSystemHomeomorph P K).IsTopologicalConjugacy
      (@skewShiftHomeomorph P.q P.p P.neZero_p (toeplitzSubshift P.q P.ratio)
        (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).1
        (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).2).toFun
      (isClosedInvariant_signalSystem P K).restrict := by
  have : CompactSpace (toeplitzSubshift P.q P.ratio) :=
    isCompact_iff_compactSpace.mp (isCompact_toeplitzSubshift P.q P.ratio)
  have : NeZero P.p := P.neZero_p
  exact Dynamics.isTopologicalConjugacy_range_of_injective_equivariant
    (continuous_signalEmbedding P K) (injective_signalEmbedding P K)
    (semiconj_signalEmbedding P K)

/-- $(Y \times \mathbb{Z}_p, S)$ and $(X, \sigma|_X)$ are topologically conjugate. -/
theorem isTopologicallyConjugate_signalSystem {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) :
    Dynamics.IsTopologicallyConjugate
      (@skewShiftHomeomorph P.q P.p P.neZero_p (toeplitzSubshift P.q P.ratio)
        (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).1
        (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).2).toFun
      (isClosedInvariant_signalSystem P K).restrict :=
  ⟨signalSystemHomeomorph P K, signalSystemConjugacy P K⟩

/-- $(Y \times \mathbb{Z}_p, S)$ embeds dynamically into
$(\mathcal{B}^{\mathbb{C}}([a, b]), \sigma)$. -/
theorem dynamicalEmbedsIn_signalSystem {a b s : ℝ} (P : SignalParams a b s)
    (K : InterpolationKernel P) :
    Dynamics.DynamicalEmbedsIn
      (@skewShiftHomeomorph P.q P.p P.neZero_p (toeplitzSubshift P.q P.ratio)
        (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).1
        (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).2).toFun
      (BoundedContinuousFunction.bernsteinShift (Set.Icc a b)) :=
  ⟨signalSystem P K, isClosedInvariant_signalSystem P K,
    isTopologicallyConjugate_signalSystem P K⟩

end Papers.arxiv_2204_03902
