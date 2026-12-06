module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Holroyd, Nalini Joshi, "On the
   Perturbed Second Painlev\'{e} Equation", arXiv:2209.01523, https://arxiv.org/abs/2209.01523,
   DOI: https://doi.org/10.1088/1751-8121/acb115. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2209_01523.EvenMuBlowUp
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbed Second Painlevé Equation: Existence of Odd-Exponent Hastings–McLeod Solutions

Shooting sets $S_1$ and $S_2$, openness and non-emptiness lemmas (Lemmas 4.6–4.9,
`main.tex:359-399`, including $\mu = 1$ via Sturm oscillation and Grönwall transfer),
connectedness shooting existence of a global positive decaying solution $y_{k^*}$, and strict
global monotonicity $y_{k^*}' < 0$, for Holroyd and Joshi (`arXiv:2209.01523v1`), under standard
Lean axioms.
-/

public section
open Filter MeasureTheory Set
open scoped Topology
namespace Papers.arxiv_2209_01523

/-! ### Private ODE Clamping, Gluing, and Derivative Sign Helpers -/

private def clampR (R u : ℝ) : ℝ := max (-R) (min R u)

private lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : |clampR R u| ≤ R :=
  abs_le.mpr ⟨le_max_of_le_left le_rfl, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_of_abs_le {R u : ℝ} (hu : |u| ≤ R) : clampR R u = u := by
  rw [clampR, min_eq_right (abs_le.mp hu).2, max_eq_right (abs_le.mp hu).1]

private lemma abs_clampR_sub_le (R u v : ℝ) : |clampR R u - clampR R v| ≤ |u - v| := by
  have hmin : ∀ x y : ℝ, min R x - min R y ≤ |x - y| := fun x y ↦ by
    have hx : x - |x - y| ≤ y := by linarith [le_abs_self (x - y)]
    linarith [le_min ((sub_le_self (min R x) (abs_nonneg (x - y))).trans (min_le_left R x))
      ((sub_le_sub_right (min_le_right R x) _).trans hx)]
  have hmax : ∀ x y : ℝ, max (-R) x - max (-R) y ≤ |x - y| := fun x y ↦ by
    have hxy : x ≤ y + |x - y| := by linarith [le_abs_self (x - y)]
    linarith [max_le ((le_max_left (-R) y).trans (le_add_of_nonneg_right (abs_nonneg (x - y))))
      (hxy.trans (add_le_add (le_max_right (-R) y) le_rfl))]
  have hmin_abs : |min R u - min R v| ≤ |u - v| :=
    abs_sub_le_iff.mpr ⟨hmin u v, by simpa [abs_sub_comm] using hmin v u⟩
  exact abs_sub_le_iff.mpr ⟨(hmax (min R u) (min R v)).trans hmin_abs,
    (hmax (min R v) (min R u)).trans (by simpa [abs_sub_comm (min R u) (min R v)] using hmin_abs)⟩

private def p2ClampedField (μ : ℕ) (R t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, 2 * clampR R p.1 ^ 3 + t ^ μ * clampR R p.1)

private lemma continuous_uncurry_p2ClampedField (μ : ℕ) (R : ℝ) :
    Continuous (Function.uncurry (p2ClampedField μ R)) := by
  have hc : Continuous fun q : ℝ × (ℝ × ℝ) ↦ clampR R q.2.1 :=
    continuous_const.max (continuous_const.min (continuous_fst.comp continuous_snd))
  exact (continuous_snd.comp continuous_snd).prodMk
    ((continuous_const.mul (hc.pow 3)).add ((continuous_fst.pow μ).mul hc))

private lemma lipschitz_p2ClampedField (μ : ℕ) {a b R : ℝ} (hR : 0 ≤ R) :
    ∀ t ∈ Set.Icc a b, ∀ p q : ℝ × ℝ,
      ‖p2ClampedField μ R t p - p2ClampedField μ R t q‖ ≤
        (1 + 6 * R ^ 2 + max |a| |b| ^ μ) * ‖p - q‖ := by
  set T := max |a| |b|
  set K := 1 + 6 * R ^ 2 + T ^ μ
  have hT_nn : 0 ≤ T := le_trans (abs_nonneg a) (le_max_left _ _)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  intro t ht p q
  have ht_abs : |t| ≤ T := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
  have ht_pow : |t ^ μ| ≤ T ^ μ := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs μ
  set u := clampR R p.1; set v := clampR R q.1
  have hu : |u| ≤ R := abs_clampR_le hR p.1
  have hv : |v| ≤ R := abs_clampR_le hR q.1
  have huv : |u - v| ≤ ‖p - q‖ := (abs_clampR_sub_le R p.1 q.1).trans (le_max_left _ _)
  have hpoly : |2 * (u ^ 2 + u * v + v ^ 2) + t ^ μ| ≤ 6 * R ^ 2 + T ^ μ := by
    have h1 : |u| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
    have h2 : |v| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
    have h3 : |u| * |v| ≤ R * R := mul_le_mul hu hv (abs_nonneg v) hR
    have htri : |u ^ 2 + u * v + v ^ 2| ≤ |u ^ 2| + |u * v| + |v ^ 2| := by
      linarith [abs_add_le (u ^ 2 + u * v) (v ^ 2), abs_add_le (u ^ 2) (u * v)]
    simp only [abs_mul, abs_pow] at htri
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg zero_le_two]; nlinarith)
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1K : (1 : ℝ) ≤ K := by dsimp [K]; linarith [sq_nonneg R, pow_nonneg hT_nn μ]
  refine max_le ((le_max_right |p.1 - q.1| |p.2 - q.2|).trans
    (le_mul_of_one_le_left ((abs_nonneg _).trans (le_max_right _ _)) h1K)) ?_
  dsimp only [p2ClampedField]
  rw [show (2 * u ^ 3 + t ^ μ * u) - (2 * v ^ 3 + t ^ μ * v) =
    (2 * (u ^ 2 + u * v + v ^ 2) + t ^ μ) * (u - v) by ring, abs_mul]
  exact (mul_le_mul hpoly huv (abs_nonneg _) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _))

private lemma eqOn_of_isRealPainleveIIMuOn_eq_at {μ : ℕ} {J : Set ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsRealPainleveIIMuOn μ y₁ J) (hy₂ : IsRealPainleveIIMuOn μ y₂ J)
    {u v t₀ : ℝ} (huv : Set.Icc u v ⊆ J) (ht₀ : t₀ ∈ Set.Icc u v)
    (hval : y₁ t₀ = y₂ t₀) (hder : deriv y₁ t₀ = deriv y₂ t₀) :
    Set.EqOn y₁ y₂ (Set.Icc u v) := by
  rw [isRealPainleveIIMuOn_iff] at hy₁ hy₂
  have hcd_dy₁ := hy₁.2.1.deriv_of_isOpen hy₁.1 (m := 1) (by norm_num)
  have hcd_dy₂ := hy₂.2.1.deriv_of_isOpen hy₂.1 (m := 1) (by norm_num)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy₁.2.1.continuousOn.mono huv)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy₂.2.1.continuousOn.mono huv)
  set R := max M₁ (max M₂ 0) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let F := p2ClampedField μ R
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc u v ×ˢ Set.univ) :=
    (continuous_uncurry_p2ClampedField μ R).continuousOn
  have hF_lip := lipschitz_p2ClampedField μ (a := u) (b := v) hR_pos.le
  let p₀ : ℝ × ℝ := (y₁ t₀, deriv y₁ t₀)
  have hflow₁ : Set.EqOn (fun s ↦ (y₁ s, deriv y₁ s))
      (ODE.nonautFlow F u v t₀ p₀) (Set.Icc u v) := by
    refine ODE.eq_nonautFlow_of_hasDerivAt ht₀ hF_cont hF_lip
      ((hy₁.2.1.continuousOn.mono huv).prodMk (hcd_dy₁.continuousOn.mono huv)) rfl fun s hs ↦ ?_
    have hsJ : s ∈ J := huv (Set.Ioo_subset_Icc_self hs)
    have hd1 := ((hy₁.2.1.contDiffAt (hy₁.1.mem_nhds hsJ)).differentiableAt
      (by decide)).hasDerivAt
    have hd2 := ((hcd_dy₁.contDiffAt (hy₁.1.mem_nhds hsJ)).differentiableAt
      (by decide)).hasDerivAt
    have hclamp : clampR R (y₁ s) = y₁ s := by
      apply clampR_eq_of_abs_le
      have h1 := hM₁ s (Set.Ioo_subset_Icc_self hs)
      rw [Real.norm_eq_abs] at h1
      dsimp [R]; linarith [le_max_left M₁ (max M₂ 0)]
    refine hd1.prodMk (hd2.congr_deriv ?_)
    rw [hy₁.2.2 s hsJ]; dsimp [F, p2ClampedField]; rw [hclamp]
  have hflow₂ : Set.EqOn (fun s ↦ (y₂ s, deriv y₂ s))
      (ODE.nonautFlow F u v t₀ p₀) (Set.Icc u v) := by
    refine ODE.eq_nonautFlow_of_hasDerivAt ht₀ hF_cont hF_lip
      ((hy₂.2.1.continuousOn.mono huv).prodMk (hcd_dy₂.continuousOn.mono huv))
      (Prod.ext hval.symm hder.symm) fun s hs ↦ ?_
    have hsJ : s ∈ J := huv (Set.Ioo_subset_Icc_self hs)
    have hd1 := ((hy₂.2.1.contDiffAt (hy₂.1.mem_nhds hsJ)).differentiableAt
      (by decide)).hasDerivAt
    have hd2 := ((hcd_dy₂.contDiffAt (hy₂.1.mem_nhds hsJ)).differentiableAt
      (by decide)).hasDerivAt
    have hclamp : clampR R (y₂ s) = y₂ s := by
      apply clampR_eq_of_abs_le
      have h2 := hM₂ s (Set.Ioo_subset_Icc_self hs)
      rw [Real.norm_eq_abs] at h2
      dsimp [R]; linarith [le_max_right M₁ (max M₂ 0), le_max_left M₂ 0]
    refine hd1.prodMk (hd2.congr_deriv ?_)
    rw [hy₂.2.2 s hsJ]; dsimp [F, p2ClampedField]; rw [hclamp]
  intro t ht
  exact congrArg Prod.fst ((hflow₁ ht).trans (hflow₂ ht).symm)

private lemma glue_painleve_two_open {μ : ℕ} {a c d : ℝ} (hcd : c < d) (_hac : a ≤ c)
    {y₁ y₂ : ℝ → ℝ} (h₁ : IsRealPainleveIIMuOn μ y₁ (Set.Ioo a d))
    (h₂ : IsRealPainleveIIMuOn μ y₂ (Set.Ioi c))
    (heq : ∀ t ∈ Set.Ioo c d, y₁ t = y₂ t) :
    ∃ z : ℝ → ℝ, IsRealPainleveIIMuOn μ z (Set.Ioi a) ∧
      (∀ t ∈ Set.Ioo a d, z t = y₁ t) ∧ (∀ t > c, z t = y₂ t) := by
  set m := (c + d) / 2
  have hcm : c < m := by dsimp [m]; linarith
  have hmd : m < d := by dsimp [m]; linarith
  let z : ℝ → ℝ := fun t ↦ if t ≤ m then y₁ t else y₂ t
  have hz₁ : ∀ t ∈ Set.Ioo a d, z t = y₁ t := fun t ht ↦ by
    dsimp [z]; split_ifs with htm
    · rfl
    · exact (heq t ⟨lt_trans hcm (not_le.mp htm), ht.2⟩).symm
  have hz₂ : ∀ t > c, z t = y₂ t := fun t ht ↦ by
    dsimp [z]; split_ifs with htm
    · exact heq t ⟨ht, lt_of_le_of_lt htm hmd⟩
    · rfl
  rw [isRealPainleveIIMuOn_iff] at h₁ h₂
  refine ⟨z, ?_, hz₁, hz₂⟩
  rw [isRealPainleveIIMuOn_iff]
  refine ⟨isOpen_Ioi, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases lt_or_ge x d with hxd | hdx
    · exact (h₁.2.1.contDiffAt (isOpen_Ioo.mem_nhds ⟨hx, hxd⟩) |>.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx, hxd⟩) hz₁)).contDiffWithinAt
    · exact (h₂.2.1.contDiffAt (isOpen_Ioi.mem_nhds (lt_of_lt_of_le hcd hdx))
        |>.congr_of_eventuallyEq (Filter.eventually_of_mem
          (isOpen_Ioi.mem_nhds (lt_of_lt_of_le hcd hdx)) hz₂)).contDiffWithinAt
  · rcases lt_or_ge x d with hxd | hdx
    · have hev : z =ᶠ[𝓝 x] y₁ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx, hxd⟩) hz₁
      rw [hev.deriv.deriv_eq, h₁.2.2 x ⟨hx, hxd⟩, hz₁ x ⟨hx, hxd⟩]
    · have hcx : c < x := lt_of_lt_of_le hcd hdx
      have hev : z =ᶠ[𝓝 x] y₂ := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hcx) hz₂
      rw [hev.deriv.deriv_eq, h₂.2.2 x hcx, hz₂ x hcx]

private lemma deriv_nonpos_of_le_right {f : ℝ → ℝ} {x y f' : ℝ} (hxy : x < y)
    (hf : HasDerivAt f f' x) (hle : ∀ t ∈ Set.Ioo x y, f t ≤ f x) : f' ≤ 0 := by
  have htend : Tendsto (slope f x) (𝓝[Set.Ioo x y] x) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono x fun t ht ↦ ne_of_gt ht.1)
  have hnb : (𝓝[Set.Ioo x y] x).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hxy.ne]
    exact ⟨le_rfl, hxy.le⟩
  refine le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle t ht)) (sub_pos.mpr ht.1).le

private lemma eventually_pos_right_of_hasDerivAt_pos {f : ℝ → ℝ} {x f' : ℝ}
    (hf : HasDerivAt f f' x) (hx0 : 0 ≤ f x) (hf' : 0 < f') :
    ∀ᶠ t in 𝓝[>] x, 0 < f t := by
  have htend : Tendsto (slope f x) (𝓝[>] x) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono x fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  filter_upwards [self_mem_nhdsWithin, htend.eventually (Ioi_mem_nhds hf')] with t ht hslope
  have hnum : 0 < f t - f x := by
    rw [slope_def_field] at hslope
    exact ((div_pos_iff.mp hslope).resolve_right (fun h ↦ by linarith [Set.mem_Ioi.mp ht, h.2])).1
  linarith

private lemma eventually_neg_left_of_hasDerivAt_pos {f : ℝ → ℝ} {x f' : ℝ}
    (hf : HasDerivAt f f' x) (hx0 : f x ≤ 0) (hf' : 0 < f') :
    ∀ᶠ t in 𝓝[<] x, f t < 0 := by
  have htend : Tendsto (slope f x) (𝓝[<] x) (𝓝 f') :=
    (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono x fun _ ht ↦ ne_of_lt (Set.mem_Iio.mp ht))
  filter_upwards [self_mem_nhdsWithin, htend.eventually (Ioi_mem_nhds hf')] with t ht hslope
  have hden : t - x < 0 := sub_neg.mpr (Set.mem_Iio.mp ht)
  have hnum : f t - f x < 0 := by
    rw [slope_def_field] at hslope
    exact ((div_pos_iff.mp hslope).resolve_left (fun h ↦ by linarith [h.2])).1
  linarith

private lemma eventually_neg_right_of_hasDerivAt_neg {f : ℝ → ℝ} {x f' : ℝ}
    (hf : HasDerivAt f f' x) (hx0 : f x ≤ 0) (hf' : f' < 0) :
    ∀ᶠ t in 𝓝[>] x, f t < 0 := by
  have h := eventually_pos_right_of_hasDerivAt_pos hf.neg (neg_nonneg.mpr hx0) (neg_pos.mpr hf')
  filter_upwards [h] with t ht
  dsimp only [Pi.neg_apply] at ht
  linarith

/-! ### 1. Shooting Sets `S₁` and `S₂` & Disjointness -/

/-- The shooting set $S_1 \subset (0, \infty)$ of parameters $k > 0$ for which `decayingSol μ k`
remains strictly positive on `decayingDomain μ k` and blows up at a finite singularity point. -/
@[nolint defsWithUnderscore]
def hmBlowUpSet (μ : ℕ) : Set ℝ :=
  {k : ℝ | 0 < k ∧ (∃ x_sing : ℝ, decayingSingPoint μ k = (x_sing : EReal)) ∧
    ∀ x ∈ decayingDomain μ k, 0 < decayingSol μ k x}

theorem hmBlowUpSet_def :
    hmBlowUpSet = fun (μ : ℕ) ↦
      {k : ℝ | 0 < k ∧ (∃ x_sing : ℝ, decayingSingPoint μ k = (x_sing : EReal)) ∧
        ∀ x ∈ decayingDomain μ k, 0 < decayingSol μ k x} := by rfl

@[simp]
theorem mem_hmBlowUpSet_iff (μ : ℕ) (k : ℝ) :
    k ∈ hmBlowUpSet μ ↔ 0 < k ∧ (∃ x_sing : ℝ, decayingSingPoint μ k = (x_sing : EReal)) ∧
      ∀ x ∈ decayingDomain μ k, 0 < decayingSol μ k x := by rfl

/-- The shooting set $S_2 \subset (0, \infty)$ of parameters $k > 0$ for which `decayingSol μ k`
becomes strictly negative at some point of `decayingDomain μ k`. -/
@[nolint defsWithUnderscore]
def hmNegSet (μ : ℕ) : Set ℝ :=
  {k : ℝ | 0 < k ∧ ∃ x ∈ decayingDomain μ k, decayingSol μ k x < 0}

theorem hmNegSet_def :
    hmNegSet = fun (μ : ℕ) ↦
      {k : ℝ | 0 < k ∧ ∃ x ∈ decayingDomain μ k, decayingSol μ k x < 0} := by rfl

@[simp]
theorem mem_hmNegSet_iff (μ : ℕ) (k : ℝ) :
    k ∈ hmNegSet μ ↔ 0 < k ∧ ∃ x ∈ decayingDomain μ k, decayingSol μ k x < 0 := by rfl

/-- The shooting sets $S_1$ and $S_2$ are disjoint. -/
theorem disjoint_hmBlowUpSet_hmNegSet (μ : ℕ) : Disjoint (hmBlowUpSet μ) (hmNegSet μ) :=
  Set.disjoint_left.mpr fun _ hk1 hk2 ↦ by
    obtain ⟨_, _, hpos⟩ := (mem_hmBlowUpSet_iff μ _).mp hk1
    obtain ⟨_, x, hx, hneg⟩ := (mem_hmNegSet_iff μ _).mp hk2
    linarith [hpos x hx]

/-! ### 2. Lemmas 4.6, 4.7, 4.8: Openness and Non-emptiness of $S_1$, Openness of $S_2$ -/

/-- **Lemma 4.6**: $S_1$ is open in $\mathbb{R}$ (proved
uniformly for all $\mu \in \mathbb{N}$, hence in particular for all odd $\mu$). -/
theorem isOpen_hmBlowUpSet (μ : ℕ) : IsOpen (hmBlowUpSet μ) := by
  rw [Metric.isOpen_iff]
  intro k₀ hk₀
  obtain ⟨hk₀_pos, ⟨x₀, hsing⟩, hpos₀⟩ := (mem_hmBlowUpSet_iff μ k₀).mp hk₀
  set x₂ : ℝ := x₀ + 1 / 4
  have hx₂_dom : x₂ ∈ decayingDomain μ k₀ :=
    mem_decayingDomain_iff.mpr (hsing ▸ EReal.coe_lt_coe_iff.mpr (by dsimp [x₂]; linarith))
  set M : ℝ := max (decayingSol μ k₀ x₂) (max ((|x₀| + 2) ^ ((μ : ℝ) / 2)) 8) + 1
  have hM_gt_x₂ : decayingSol μ k₀ x₂ < M := by
    dsimp [M]; linarith [le_max_left (decayingSol μ k₀ x₂) (max ((|x₀| + 2) ^ ((μ : ℝ) / 2)) 8)]
  have hM_gt_pow : (|x₀| + 2) ^ ((μ : ℝ) / 2) < M := by
    dsimp [M]
    linarith [le_max_right (decayingSol μ k₀ x₂) (max ((|x₀| + 2) ^ ((μ : ℝ) / 2)) 8),
      le_max_left ((|x₀| + 2) ^ ((μ : ℝ) / 2)) 8]
  have hM_gt8 : 8 < M := by
    dsimp [M]
    linarith [le_max_right (decayingSol μ k₀ x₂) (max ((|x₀| + 2) ^ ((μ : ℝ) / 2)) 8),
      le_max_right ((|x₀| + 2) ^ ((μ : ℝ) / 2)) 8]
  obtain ⟨x₃, hx₃, hx₃_abs⟩ :=
    unbounded_decayingSol_of_decayingSingPoint_eq_coe hsing M (by norm_num : (0 : ℝ) < 1 / 4)
  have hx₃_dom : x₃ ∈ decayingDomain μ k₀ :=
    mem_decayingDomain_iff.mpr (hsing ▸ EReal.coe_lt_coe_iff.mpr hx₃.1)
  have hx₃_gt_M : M < decayingSol μ k₀ x₃ := by
    rwa [abs_of_pos (hpos₀ x₃ hx₃_dom)] at hx₃_abs
  have hx₃_lt_x₂ : x₃ < x₂ := hx₃.2
  have hy_sol := isRealPainleveIIMuOn_decayingSol μ k₀
  rw [isRealPainleveIIMuOn_iff] at hy_sol
  have hcd_dy := hy_sol.2.1.deriv_of_isOpen hy_sol.1 (m := 1) (by norm_num)
  let S : Set ℝ := {t ∈ Set.Icc x₃ x₂ | M ≤ decayingSol μ k₀ t}
  have hS_ne : S.Nonempty := ⟨x₃, ⟨le_rfl, hx₃_lt_x₂.le⟩, hx₃_gt_M.le⟩
  have hS_bdd : BddAbove S := ⟨x₂, fun _ ht ↦ ht.1.2⟩
  have hIcc_dom : Set.Icc x₃ x₂ ⊆ decayingDomain μ k₀ :=
    fun t ht ↦ mem_decayingDomain_of_ge hx₃_dom ht.1
  have hS_closed : IsClosed S := by
    have heq : S = Set.Icc x₃ x₂ ∩ decayingSol μ k₀ ⁻¹' Set.Ici M := by ext t; simp [S]
    rw [heq]
    exact (hy_sol.2.1.continuousOn.mono hIcc_dom).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  set x₁ : ℝ := sSup S
  have hx₁_mem : x₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hx₁_lt_x₂ : x₁ < x₂ := lt_of_le_of_ne hx₁_mem.1.2 fun heq ↦ by
    have hM := hx₁_mem.2; rw [heq] at hM; linarith
  have hx₁_dom : x₁ ∈ decayingDomain μ k₀ := hIcc_dom hx₁_mem.1
  have hlt_right : ∀ t ∈ Set.Ioc x₁ x₂, decayingSol μ k₀ t < M := fun t ht ↦ by
    by_contra! hle
    have htS : t ∈ S := ⟨⟨hx₁_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩
    exact absurd (le_csSup hS_bdd htS) (not_le.mpr ht.1)
  have hx₁_eq_M : decayingSol μ k₀ x₁ = M := by
    refine le_antisymm ?_ hx₁_mem.2
    have hnb : (𝓝[Set.Ioo x₁ x₂] x₁).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hx₁_lt_x₂.ne]
      exact ⟨le_rfl, hx₁_lt_x₂.le⟩
    have hc := (hy_sol.2.1.continuousOn.continuousAt (hy_sol.1.mem_nhds hx₁_dom)).tendsto
    exact le_of_tendsto (hc.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (hlt_right t (Set.Ioo_subset_Ioc_self ht)).le)
  have hax₁_lt : |x₁| + 1 < |x₀| + 2 := by
    have h1 : x₀ < x₁ := lt_of_lt_of_le hx₃.1 hx₁_mem.1.1
    have h2 : x₁ < x₀ + 1 / 4 := hx₁_lt_x₂
    have habs : |x₁| < |x₀| + 1 := abs_lt.mpr
      ⟨by linarith [neg_abs_le x₀], by linarith [le_abs_self x₀]⟩
    linarith
  have hpow_lt : (|x₁| + 1) ^ ((μ : ℝ) / 2) < M := by
    have hle : (|x₁| + 1) ^ ((μ : ℝ) / 2) ≤ (|x₀| + 2) ^ ((μ : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hax₁_lt.le (by positivity)
    exact lt_of_le_of_lt hle hM_gt_pow
  have hdd_pos : 0 < deriv (deriv (decayingSol μ k₀)) x₁ := by
    rw [hy_sol.2.2 x₁ hx₁_dom, hx₁_eq_M]
    have hM_sq : (|x₁| + 1) ^ μ < M ^ 2 := by
      have hnn : 0 ≤ (|x₁| + 1) ^ ((μ : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
      calc (|x₁| + 1) ^ μ = ((|x₁| + 1) ^ ((μ : ℝ) / 2)) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
        _ < M ^ 2 := pow_lt_pow_left₀ hpow_lt hnn (by norm_num)
    have hx₁_abs : |x₁| < |x₁| + 1 := by linarith
    have hx₁_pow : |x₁ ^ μ| < M ^ 2 := by
      rw [abs_pow]
      exact lt_of_le_of_lt (pow_le_pow_left₀ (abs_nonneg _) hx₁_abs.le μ) hM_sq
    have hneg_pow : -(M ^ 2) < x₁ ^ μ := by linarith [(abs_lt.mp hx₁_pow).1]
    have h3 : -(M ^ 3) < x₁ ^ μ * M := by
      calc -(M ^ 3) = -(M ^ 2) * M := by ring
        _ < x₁ ^ μ * M := mul_lt_mul_of_pos_right hneg_pow (by linarith)
    have hcube : 0 < M ^ 3 := pow_pos (by linarith) 3
    linarith
  have hdx₁_nonpos : deriv (decayingSol μ k₀) x₁ ≤ 0 :=
    deriv_nonpos_of_le_right hx₁_lt_x₂
      ((hy_sol.2.1.contDiffAt (hy_sol.1.mem_nhds hx₁_dom)).differentiableAt
        (by decide)).hasDerivAt
      fun t ht ↦ hx₁_eq_M ▸ (hlt_right t (Set.Ioo_subset_Ioc_self ht)).le
  have hdx₁_neg : deriv (decayingSol μ k₀) x₁ < 0 := by
    refine lt_of_le_of_ne hdx₁_nonpos fun heq ↦ ?_
    have hddy := ((hcd_dy.contDiffAt (hy_sol.1.mem_nhds hx₁_dom)).differentiableAt
      (by decide)).hasDerivAt
    have hev_all : ∀ᶠ t in 𝓝[>] x₁, 0 < deriv (decayingSol μ k₀) t :=
      eventually_pos_right_of_hasDerivAt_pos hddy (by rw [heq]) hdd_pos
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp hev_all
    set c₁ : ℝ := x₁ + min (δ₁ / 2) ((x₂ - x₁) / 2)
    have hx₁c₁ : x₁ < c₁ := by
      dsimp [c₁]; linarith [lt_min (half_pos hδ₁_pos) (half_pos (sub_pos.mpr hx₁_lt_x₂))]
    have hc₁x₂ : c₁ < x₂ := by dsimp [c₁]; linarith [min_le_right (δ₁ / 2) ((x₂ - x₁) / 2)]
    have hsub_c₁ : Set.Icc x₁ c₁ ⊆ decayingDomain μ k₀ :=
      fun t ht ↦ hIcc_dom ⟨hx₁_mem.1.1.trans ht.1, ht.2.trans hc₁x₂.le⟩
    obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (decayingSol μ k₀) hx₁c₁
      (hy_sol.2.1.continuousOn.mono hsub_c₁) fun t ht ↦
      ((hy_sol.2.1.contDiffAt (hy_sol.1.mem_nhds
        (hsub_c₁ (Set.Ioo_subset_Icc_self ht)))).differentiableAt
          (by decide)).differentiableWithinAt
    have hξ_mem : ξ ∈ Metric.ball x₁ δ₁ ∩ Set.Ioi x₁ := ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
      have hc_le : c₁ - x₁ ≤ δ₁ / 2 := by
        dsimp [c₁]; linarith [min_le_left (δ₁ / 2) ((x₂ - x₁) / 2)]
      linarith [hξ.2], hξ.1⟩
    have hdξ : 0 < deriv (decayingSol μ k₀) ξ := hδ₁ hξ_mem
    rw [hmvt] at hdξ
    have hlt_c₁ : decayingSol μ k₀ c₁ < M := hlt_right c₁ ⟨hx₁c₁, hc₁x₂.le⟩
    have hnum : 0 < decayingSol μ k₀ c₁ - decayingSol μ k₀ x₁ :=
      ((div_pos_iff.mp hdξ).resolve_right (fun h ↦ by linarith [h.2])).1
    linarith [hx₁_eq_M]
  set X₁ : ℝ := max x₁ 1
  have hx₁X₁ : x₁ ≤ X₁ := le_max_left x₁ 1
  have h1X₁ : 1 ≤ X₁ := le_max_right x₁ 1
  have hsub_X₁ : Set.Icc x₁ X₁ ⊆ decayingDomain μ k₀ :=
    fun t ht ↦ mem_decayingDomain_of_ge hx₁_dom ht.1
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨x₁, le_rfl, hx₁X₁⟩ (hy_sol.2.1.continuousOn.mono hsub_X₁)
  set m : ℝ := decayingSol μ k₀ t_min
  have hm_pos : 0 < m := hpos₀ t_min (hsub_X₁ ht_min_mem)
  set A : ℝ := max ((|x₁| + 1) ^ ((μ : ℝ) / 2)) 8
  have hA_lt : A < M := max_lt hpow_lt hM_gt8
  set ε : ℝ := min m (min (M - A) (-deriv (decayingSol μ k₀) x₁))
  have hε_pos : 0 < ε := lt_min hm_pos (lt_min (sub_pos.mpr hA_lt) (neg_pos.mpr hdx₁_neg))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    exists_Icc_subset_decayingDomain_and_uniform_close μ k₀ hx₁X₁ hsub_X₁ hε_pos
  refine ⟨min δ₀ k₀, lt_min hδ₀_pos hk₀_pos, fun {k} hk ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hk
  have hk_pos : 0 < k := by linarith [(abs_lt.mp (lt_of_lt_of_le hk (min_le_right _ _))).1]
  obtain ⟨hk_dom, hk_close⟩ := hδ₀ k (lt_of_lt_of_le hk (min_le_left _ _))
  have hx₁_dom_k : x₁ ∈ decayingDomain μ k := hk_dom ⟨le_rfl, hx₁X₁⟩
  obtain ⟨hyk_x₁, hdyk_x₁⟩ := hk_close x₁ ⟨le_rfl, hx₁X₁⟩
  have hyk_big : A < decayingSol μ k x₁ := by
    have := (abs_lt.mp hyk_x₁).1
    linarith [min_le_right m (min (M - A) (-deriv (decayingSol μ k₀) x₁)),
      min_le_left (M - A) (-deriv (decayingSol μ k₀) x₁), hx₁_eq_M]
  have hdyk_neg : deriv (decayingSol μ k) x₁ < 0 := by
    have := (abs_lt.mp hdyk_x₁).2
    linarith [min_le_right m (min (M - A) (-deriv (decayingSol μ k₀) x₁)),
      min_le_right (M - A) (-deriv (decayingSol μ k₀) x₁)]
  obtain ⟨hsing_gt, hleft⟩ := blowup_in_unit_interval_of_large hx₁_dom_k hyk_big hdyk_neg.le
  have hsing_coe : ∃ x_sing : ℝ, decayingSingPoint μ k = (x_sing : EReal) := by
    have hlt_top := decayingSingPoint_lt_top μ k
    induction h : decayingSingPoint μ k using EReal.rec with
    | bot => rw [h] at hsing_gt; exact absurd hsing_gt (not_lt_of_ge bot_le)
    | coe x_sing => exact ⟨x_sing, rfl⟩
    | top => rw [h] at hlt_top; exact absurd hlt_top (lt_irrefl _)
  refine (mem_hmBlowUpSet_iff μ k).mpr ⟨hk_pos, hsing_coe, fun x hx ↦ ?_⟩
  rcases le_or_gt x x₁ with hxx₁ | hx₁x
  · have hyk_x₁_pos : 0 < decayingSol μ k x₁ :=
      lt_of_le_of_lt (le_max_right _ (8 : ℝ) |>.trans' (by norm_num)) hyk_big
    exact lt_of_lt_of_le hyk_x₁_pos (hleft x hx hxx₁).1
  · rcases le_or_gt x X₁ with hxX₁ | hX₁x
    · have hyk0 := (hk_close x ⟨hx₁x.le, hxX₁⟩).1
      have hmin : m ≤ decayingSol μ k₀ x := ht_min ⟨hx₁x.le, hxX₁⟩
      linarith [(abs_lt.mp hyk0).1, min_le_left m (min (M - A) (-deriv (decayingSol μ k₀) x₁))]
    · exact decayingSol_pos_of_pos μ hk_pos hx (lt_of_le_of_lt (by linarith) hX₁x)

/-- **Lemma 4.7**: $S_2$ is open in $\mathbb{R}$. -/
theorem isOpen_hmNegSet (μ : ℕ) : IsOpen (hmNegSet μ) := by
  rw [Metric.isOpen_iff]
  intro k₀ hk₀
  obtain ⟨hk₀_pos, x₀, hx₀_dom, hx₀_neg⟩ := (mem_hmNegSet_iff μ k₀).mp hk₀
  have hsub : Set.Icc x₀ x₀ ⊆ decayingDomain μ k₀ := fun t ht ↦ by
    rw [Set.Icc_self, Set.mem_singleton_iff] at ht; rwa [ht]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_Icc_subset_decayingDomain_and_uniform_close μ k₀ le_rfl hsub
    (neg_pos.mpr hx₀_neg)
  refine ⟨min δ₀ k₀, lt_min hδ₀_pos hk₀_pos, fun {k} hk ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hk
  have hk_pos : 0 < k := by linarith [(abs_lt.mp (lt_of_lt_of_le hk (min_le_right _ _))).1]
  obtain ⟨hk_dom, hk_close⟩ := hδ₀ k (lt_of_lt_of_le hk (min_le_left _ _))
  have hx₀_close := (abs_lt.mp (hk_close x₀ ⟨le_rfl, le_rfl⟩).1).2
  exact (mem_hmNegSet_iff μ k).mpr ⟨hk_pos, x₀, hk_dom ⟨le_rfl, le_rfl⟩, by linarith⟩

/-- **Lemma 4.8**: $S_1$ is non-empty for every $\mu \in \mathbb{N}$. -/
theorem nonempty_hmBlowUpSet (μ : ℕ) : (hmBlowUpSet μ).Nonempty := by
  have hf1_pos : 0 < genAiryF μ 1 := genAiryF_pos μ zero_lt_one
  set A : ℝ := max ((|(1 : ℝ)| + 1) ^ ((μ : ℝ) / 2)) 8
  set k : ℝ := max 1 ((A + 1) / genAiryF μ 1)
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk_ge : (A + 1) / genAiryF μ 1 ≤ k := le_max_right _ _
  have hA_lt_kf : A < k * genAiryF μ 1 := by
    have : A + 1 ≤ k * genAiryF μ 1 := (div_le_iff₀ hf1_pos).mp hk_ge
    linarith
  refine ⟨k, (mem_hmBlowUpSet_iff μ k).mpr ?_⟩
  rcases lt_or_ge (decayingSingPoint μ k) (1 : EReal) with hlt | hge
  · have h1_dom : (1 : ℝ) ∈ decayingDomain μ k := mem_decayingDomain_iff.mpr hlt
    obtain ⟨hyk_gt, hdyk_lt⟩ :=
      genAiryF_mul_lt_decayingSol_and_deriv_lt μ hk_pos h1_dom zero_lt_one
    have hdyk_neg : deriv (decayingSol μ k) 1 < 0 :=
      lt_trans hdyk_lt (mul_neg_of_pos_of_neg hk_pos (deriv_genAiryF_neg μ zero_lt_one))
    obtain ⟨hsing_gt, hleft⟩ := blowup_in_unit_interval_of_large h1_dom
      (lt_trans hA_lt_kf hyk_gt) hdyk_neg.le
    have hsing_coe : ∃ x_sing : ℝ, decayingSingPoint μ k = (x_sing : EReal) := by
      have hlt_top := decayingSingPoint_lt_top μ k
      induction h : decayingSingPoint μ k using EReal.rec with
      | bot => rw [h] at hsing_gt; exact absurd hsing_gt (not_lt_of_ge bot_le)
      | coe x_sing => exact ⟨x_sing, rfl⟩
      | top => rw [h] at hlt_top; exact absurd hlt_top (lt_irrefl _)
    refine ⟨hk_pos, hsing_coe, fun x hx ↦ ?_⟩
    rcases le_or_gt x 1 with hx1 | h1x
    · have h1_pos : 0 < decayingSol μ k 1 :=
        lt_trans (lt_of_le_of_lt (le_max_right _ (8 : ℝ) |>.trans' (by norm_num)) hA_lt_kf) hyk_gt
      exact lt_of_lt_of_le h1_pos (hleft x hx hx1).1
    · exact decayingSol_pos_of_pos μ hk_pos hx (lt_trans zero_lt_one h1x)
  · have hsing_coe : ∃ x_sing : ℝ, decayingSingPoint μ k = (x_sing : EReal) := by
      have hlt_top := decayingSingPoint_lt_top μ k
      induction h : decayingSingPoint μ k using EReal.rec with
      | bot => rw [h] at hge; exact absurd hge (not_le_of_gt (EReal.bot_lt_coe 1))
      | coe x_sing => exact ⟨x_sing, rfl⟩
      | top => rw [h] at hlt_top; exact absurd hlt_top (lt_irrefl _)
    obtain ⟨x_sing, hx_sing⟩ := hsing_coe
    have h1_le_xsing : 1 ≤ x_sing := by
      rw [hx_sing, ← EReal.coe_one, EReal.coe_le_coe_iff] at hge; exact hge
    refine ⟨hk_pos, ⟨x_sing, hx_sing⟩, fun x hx ↦ ?_⟩
    have hx_gt : x_sing < x := by
      rw [mem_decayingDomain_iff, hx_sing, EReal.coe_lt_coe_iff] at hx; exact hx
    exact decayingSol_pos_of_pos μ hk_pos hx
      (lt_of_lt_of_le zero_lt_one (h1_le_xsing.trans hx_gt.le))

/-! ### 3. Lemma 4.9: Non-emptiness of $S_2$ for All Odd $\mu$ -/

private lemma genAiryG_mul_genAiryF_cube_le (μ : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    genAiryG μ t * genAiryF μ t ^ 3 ≤ 2 * (genAiryF μ t ^ 1 * (-deriv (genAiryF μ) t)) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hf := genAiryF_pos μ ht0
  have hg := genAiryG_pos μ ht0
  have hdf := genAiryF_le_neg_deriv_genAiryF μ ht
  have hw : -deriv (genAiryF μ) t * genAiryG μ t < 2 := by
    have h1 := wronskian_genAiryF_genAiryG μ ht0
    have h2 : 0 < genAiryF μ t * deriv (genAiryG μ) t :=
      mul_pos hf (deriv_genAiryG_pos μ ht0)
    linarith
  calc genAiryG μ t * genAiryF μ t ^ 3
      = (genAiryF μ t * genAiryG μ t) * genAiryF μ t ^ 2 := by ring
    _ ≤ (-deriv (genAiryF μ) t * genAiryG μ t) * genAiryF μ t ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdf hg.le) (sq_nonneg _)
    _ ≤ 2 * (genAiryF μ t * genAiryF μ t) := by
        have := mul_le_mul_of_nonneg_right hw.le (sq_nonneg (genAiryF μ t))
        linarith
    _ ≤ 2 * (genAiryF μ t * (-deriv (genAiryF μ) t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdf hf.le) (by norm_num)
    _ = 2 * (genAiryF μ t ^ 1 * (-deriv (genAiryF μ) t)) := by ring

private lemma integrableOn_genAiryG_mul_genAiryF_cube (μ : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t ↦ genAiryG μ t * genAiryF μ t ^ 3) (Set.Ioi a) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hdom := (integrableOn_pow_genAiryF_mul_neg_deriv μ 1 ha0).const_mul 2
  have hcont : ContinuousOn (fun t ↦ genAiryG μ t * genAiryF μ t ^ 3) (Set.Ioi a) :=
    ((contDiffOn_genAiryG μ).continuousOn.mul ((contDiffOn_genAiryF μ).continuousOn.pow 3)).mono
      (Set.Ioi_subset_Ioi ha0.le)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := ha.trans (Set.mem_Ioi.mp ht).le
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  rw [Real.norm_of_nonneg
    (mul_nonneg (genAiryG_pos μ ht0).le (pow_nonneg (genAiryF_pos μ ht0).le 3))]
  exact genAiryG_mul_genAiryF_cube_le μ ht1

private lemma integral_genAiryG_mul_genAiryF_cube_le (μ : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    ∫ t in Set.Ioi a, genAiryG μ t * genAiryF μ t ^ 3 ≤ genAiryF μ a ^ 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hdom := (integrableOn_pow_genAiryF_mul_neg_deriv μ 1 ha0).const_mul 2
  calc ∫ t in Set.Ioi a, genAiryG μ t * genAiryF μ t ^ 3
      ≤ ∫ t in Set.Ioi a, 2 * (genAiryF μ t ^ 1 * (-deriv (genAiryF μ) t)) :=
        setIntegral_mono_on (integrableOn_genAiryG_mul_genAiryF_cube μ ha) hdom measurableSet_Ioi
          fun t ht ↦ genAiryG_mul_genAiryF_cube_le μ (ha.trans (Set.mem_Ioi.mp ht).le)
    _ = 2 * ∫ t in Set.Ioi a, genAiryF μ t ^ 1 * (-deriv (genAiryF μ) t) := integral_const_mul _ _
    _ = genAiryF μ a ^ 2 := by rw [integral_pow_genAiryF_mul_neg_deriv μ 1 ha0]; push_cast; ring

private lemma cube_le_eight_mul_cube {y k f : ℝ} (hy_pos : 0 < y) (hy_lt : y < 2 * k * f) :
    y ^ 3 ≤ 8 * k ^ 3 * f ^ 3 := by
  have := pow_le_pow_left₀ hy_pos.le hy_lt.le 3; linarith

private lemma integral_volterraKernel_mul_cube_le {μ : ℕ} {a k : ℝ} {y : ℝ → ℝ}
    (ha : 1 ≤ a) (hk : 0 ≤ k)
    (hint : IntegrableOn (fun t ↦ (genAiryF μ a * genAiryG μ t -
      genAiryF μ t * genAiryG μ a) * y t ^ 3) (Set.Ioi a))
    (hy : ∀ t > a, 0 < y t ∧ y t < 2 * k * genAiryF μ t) :
    ∫ t in Set.Ioi a, (genAiryF μ a * genAiryG μ t - genAiryF μ t * genAiryG μ a) * y t ^ 3 ≤
      8 * k ^ 3 * genAiryF μ a ^ 3 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hdom := (integrableOn_genAiryG_mul_genAiryF_cube μ ha).const_mul
    (8 * k ^ 3 * genAiryF μ a)
  calc ∫ t in Set.Ioi a,
        (genAiryF μ a * genAiryG μ t - genAiryF μ t * genAiryG μ a) * y t ^ 3
      ≤ ∫ t in Set.Ioi a, (8 * k ^ 3 * genAiryF μ a) * (genAiryG μ t * genAiryF μ t ^ 3) := by
        refine setIntegral_mono_on hint hdom measurableSet_Ioi fun t ht ↦ ?_
        have ht_gt : a < t := Set.mem_Ioi.mp ht
        obtain ⟨hy_pos, hy_lt⟩ := hy t ht_gt
        calc (genAiryF μ a * genAiryG μ t - genAiryF μ t * genAiryG μ a) * y t ^ 3
            ≤ (genAiryF μ a * genAiryG μ t) * (8 * k ^ 3 * genAiryF μ t ^ 3) :=
              mul_le_mul (volterraKernel_bounds μ ha0 ht_gt.le).2
                (cube_le_eight_mul_cube hy_pos hy_lt) (pow_nonneg hy_pos.le 3)
                (mul_nonneg (genAiryF_pos μ ha0).le
                  (genAiryG_pos μ (lt_trans ha0 ht_gt)).le)
          _ = (8 * k ^ 3 * genAiryF μ a) * (genAiryG μ t * genAiryF μ t ^ 3) := by ring
    _ = (8 * k ^ 3 * genAiryF μ a) * ∫ t in Set.Ioi a, genAiryG μ t * genAiryF μ t ^ 3 :=
        integral_const_mul _ _
    _ ≤ (8 * k ^ 3 * genAiryF μ a) * genAiryF μ a ^ 2 :=
        mul_le_mul_of_nonneg_left (integral_genAiryG_mul_genAiryF_cube_le μ ha)
          (mul_nonneg (by positivity) (genAiryF_pos μ ha0).le)
    _ = 8 * k ^ 3 * genAiryF μ a ^ 3 := by ring

private lemma integrableOn_and_integral_mul_cube_le {μ : ℕ} {a k : ℝ} {K y : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Set.Ioi a))
    (hK_nn : ∀ t > a, 0 ≤ K t) (hy_cont : ContinuousOn y (Set.Ioi a))
    (hy : ∀ t > a, 0 < y t ∧ y t < 2 * k * genAiryF μ t)
    (hK0_int : IntegrableOn (fun t ↦ K t * genAiryF μ t ^ 3) (Set.Ioi a)) :
    0 ≤ ∫ t in Set.Ioi a, K t * y t ^ 3 ∧
      ∫ t in Set.Ioi a, K t * y t ^ 3 ≤
        8 * k ^ 3 * ∫ t in Set.Ioi a, K t * genAiryF μ t ^ 3 := by
  have hpw : ∀ t ∈ Set.Ioi a, K t * y t ^ 3 ≤ 8 * k ^ 3 * (K t * genAiryF μ t ^ 3) := by
    intro t ht
    have ht_gt : a < t := Set.mem_Ioi.mp ht
    obtain ⟨hy_pos, hy_lt⟩ := hy t ht_gt
    calc K t * y t ^ 3
        ≤ K t * (8 * k ^ 3 * genAiryF μ t ^ 3) :=
          mul_le_mul_of_nonneg_left (cube_le_eight_mul_cube hy_pos hy_lt) (hK_nn t ht_gt)
      _ = 8 * k ^ 3 * (K t * genAiryF μ t ^ 3) := by ring
  have hdom := hK0_int.const_mul (8 * k ^ 3)
  have hint : IntegrableOn (fun t ↦ K t * y t ^ 3) (Set.Ioi a) := by
    refine hdom.mono' ((hK_cont.mul (hy_cont.pow 3)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_gt : a < t := Set.mem_Ioi.mp ht
    rw [Real.norm_of_nonneg
      (mul_nonneg (hK_nn t ht_gt) (pow_nonneg (hy t ht_gt).1.le 3))]
    exact hpw t ht
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (hK_nn t (Set.mem_Ioi.mp ht)) (pow_nonneg (hy t (Set.mem_Ioi.mp ht)).1.le 3), ?_⟩
  calc ∫ t in Set.Ioi a, K t * y t ^ 3
      ≤ ∫ t in Set.Ioi a, 8 * k ^ 3 * (K t * genAiryF μ t ^ 3) :=
        setIntegral_mono_on hint hdom measurableSet_Ioi hpw
    _ = 8 * k ^ 3 * ∫ t in Set.Ioi a, K t * genAiryF μ t ^ 3 := integral_const_mul _ _

private def linearAiryField (μ : ℕ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2, t ^ μ * p.1)

private def rescaledClampedField (μ : ℕ) (B k t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, t ^ μ * p.1 + 2 * k ^ 2 * clampR B p.1 ^ 3)

private lemma continuous_uncurry_rescaledClampedField (μ : ℕ) (B k : ℝ) :
    Continuous (Function.uncurry (rescaledClampedField μ B k)) := by
  have hc : Continuous fun q : ℝ × (ℝ × ℝ) ↦ clampR B q.2.1 :=
    continuous_const.max (continuous_const.min (continuous_fst.comp continuous_snd))
  exact (continuous_snd.comp continuous_snd).prodMk
    (((continuous_fst.pow μ).mul (continuous_fst.comp continuous_snd)).add
      (continuous_const.mul (hc.pow 3)))

private lemma continuous_uncurry_linearAiryField (μ : ℕ) :
    Continuous (Function.uncurry (linearAiryField μ)) :=
  (continuous_snd.comp continuous_snd).prodMk
    ((continuous_fst.pow μ).mul (continuous_fst.comp continuous_snd))

private lemma lipschitz_rescaledClampedField (μ : ℕ) {a b B k : ℝ} (hB : 0 ≤ B)
    (hk : |k| ≤ 1) :
    ∀ t ∈ Set.Icc a b, ∀ p q : ℝ × ℝ,
      ‖rescaledClampedField μ B k t p - rescaledClampedField μ B k t q‖ ≤
        (1 + max |a| |b| ^ μ + 6 * B ^ 2) * ‖p - q‖ := by
  set T := max |a| |b|
  set K := 1 + T ^ μ + 6 * B ^ 2
  have hT_nn : 0 ≤ T := le_trans (abs_nonneg a) (le_max_left _ _)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  intro t ht p q
  have ht_abs : |t| ≤ T := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
  have ht_pow : |t ^ μ| ≤ T ^ μ := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs μ
  have hk2 : 2 * k ^ 2 ≤ 2 := by
    have : k ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg k) hk 2
    linarith
  set u := clampR B p.1; set v := clampR B q.1
  have hu : |u| ≤ B := abs_clampR_le hB p.1
  have hv : |v| ≤ B := abs_clampR_le hB q.1
  have huv : |u - v| ≤ ‖p - q‖ := (abs_clampR_sub_le B p.1 q.1).trans (le_max_left _ _)
  have hpoly : |u ^ 2 + u * v + v ^ 2| ≤ 3 * B ^ 2 := by
    have h1 : |u| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
    have h2 : |v| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
    have h3 : |u| * |v| ≤ B * B := mul_le_mul hu hv (abs_nonneg v) hB
    have htri : |u ^ 2 + u * v + v ^ 2| ≤ |u ^ 2| + |u * v| + |v ^ 2| := by
      linarith [abs_add_le (u ^ 2 + u * v) (v ^ 2), abs_add_le (u ^ 2) (u * v)]
    simp only [abs_mul, abs_pow] at htri; linarith
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1K : (1 : ℝ) ≤ K := by dsimp [K]; linarith [sq_nonneg B, pow_nonneg hT_nn μ]
  refine max_le ((le_max_right |p.1 - q.1| |p.2 - q.2|).trans
    (le_mul_of_one_le_left ((abs_nonneg _).trans (le_max_right _ _)) h1K)) ?_
  dsimp only [rescaledClampedField]
  rw [show (t ^ μ * p.1 + 2 * k ^ 2 * u ^ 3) - (t ^ μ * q.1 + 2 * k ^ 2 * v ^ 3) =
    t ^ μ * (p.1 - q.1) + 2 * k ^ 2 * ((u ^ 2 + u * v + v ^ 2) * (u - v)) by ring]
  have hp1 : |p.1 - q.1| ≤ ‖p - q‖ := le_max_left _ _
  calc |t ^ μ * (p.1 - q.1) + 2 * k ^ 2 * ((u ^ 2 + u * v + v ^ 2) * (u - v))|
      ≤ |t ^ μ * (p.1 - q.1)| + |2 * k ^ 2 * ((u ^ 2 + u * v + v ^ 2) * (u - v))| :=
        abs_add_le _ _
    _ = |t ^ μ| * |p.1 - q.1| + (2 * k ^ 2) * (|u ^ 2 + u * v + v ^ 2| * |u - v|) := by
        simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ k ^ 2), abs_two]
    _ ≤ T ^ μ * ‖p - q‖ + 2 * (3 * B ^ 2 * ‖p - q‖) :=
        add_le_add (mul_le_mul ht_pow hp1 (abs_nonneg _) (pow_nonneg hT_nn μ))
          (mul_le_mul hk2 (mul_le_mul hpoly huv (abs_nonneg _) (by positivity))
            (by positivity) zero_le_two)
    _ ≤ K * ‖p - q‖ := by
        have : (T ^ μ + 6 * B ^ 2) * ‖p - q‖ ≤ K * ‖p - q‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
        linarith

private lemma lipschitz_linearAiryField (μ : ℕ) (a b : ℝ) :
    ∀ t ∈ Set.Icc a b, ∀ p q : ℝ × ℝ,
      ‖linearAiryField μ t p - linearAiryField μ t q‖ ≤ (1 + max |a| |b| ^ μ) * ‖p - q‖ := by
  intro t ht p q
  have h := lipschitz_rescaledClampedField μ (a := a) (b := b) (B := 0) (k := 0)
    le_rfl (by norm_num) t ht p q
  simpa [linearAiryField, rescaledClampedField] using h

private lemma linearAiry_sturm_oscillation {μ : ℕ} (hμ : Odd μ) {X₁ : ℝ} (hX₁ : 2 ≤ X₁) :
    let a := -1 - 2 * Real.pi
    let b := X₁ + 1
    let φ := ODE.nonautFlow (linearAiryField μ) a b X₁ (genAiryF μ X₁, deriv (genAiryF μ) X₁)
    ∃ t_neg ∈ Set.Icc (-1 - Real.pi) (-1 : ℝ), (φ t_neg).1 < 0 := by
  intro a b φ
  have hpi := Real.pi_pos
  have hX₁_mem : X₁ ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hF_cont : ContinuousOn (Function.uncurry (linearAiryField μ)) (Set.Icc a b ×ˢ Set.univ) :=
    (continuous_uncurry_linearAiryField μ).continuousOn
  have hF_lip := lipschitz_linearAiryField μ a b
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    ODE.continuousOn_nonautFlow hX₁_mem hF_cont hF_lip (genAiryF μ X₁, deriv (genAiryF μ) X₁)
  have hφ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt φ (linearAiryField μ t (φ t)) t :=
    fun t ht ↦ ODE.hasDerivAt_nonautFlow hX₁_mem hF_cont hF_lip
      (genAiryF μ X₁, deriv (genAiryF μ) X₁) ht
  set t₀ : ℝ := -1 - Real.pi
  have ht₀_gt_a : a < t₀ := by dsimp [a, t₀]; linarith
  have ht₀pi_lt_b : t₀ + Real.pi < b := by dsimp [b, t₀]; linarith
  have hsub_oo : Set.Icc t₀ (t₀ + Real.pi) ⊆ Set.Ioo a b :=
    fun t ht ↦ ⟨lt_of_lt_of_le ht₀_gt_a ht.1, lt_of_le_of_lt ht.2 ht₀pi_lt_b⟩
  have hsub_cc : Set.Icc t₀ (t₀ + Real.pi) ⊆ Set.Icc a b :=
    hsub_oo.trans Set.Ioo_subset_Icc_self
  by_contra! hnonneg
  have hnonneg' : ∀ t ∈ Set.Icc t₀ (t₀ + Real.pi), 0 ≤ (φ t).1 := fun t ht ↦
    hnonneg t ⟨ht.1, by dsimp [t₀] at ht; linarith [ht.2]⟩
  have hex_pos : ∃ t₁ ∈ Set.Ioo t₀ (t₀ + Real.pi), 0 < (φ t₁).1 := by
    by_contra! hle0
    have hzero_oo : ∀ t ∈ Set.Ioo t₀ (t₀ + Real.pi), (φ t).1 = 0 := fun t ht ↦
      le_antisymm (hle0 t ht) (hnonneg' t (Set.Ioo_subset_Icc_self ht))
    set tm : ℝ := t₀ + Real.pi / 2
    have htm_oo : tm ∈ Set.Ioo t₀ (t₀ + Real.pi) :=
      ⟨by dsimp [tm]; linarith, by dsimp [tm]; linarith⟩
    have htm_mem : tm ∈ Set.Icc a b := hsub_cc (Set.Ioo_subset_Icc_self htm_oo)
    have hev0 : (fun t ↦ (φ t).1) =ᶠ[𝓝 tm] 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htm_oo) hzero_oo
    have hd1 : HasDerivAt (fun t ↦ (φ t).1) (φ tm).2 tm :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt tm
        (hφ_deriv tm (hsub_oo (Set.Ioo_subset_Icc_self htm_oo)))
    have htm_d0 : (φ tm).2 = 0 := by
      have h := hd1.deriv
      rw [hev0.deriv_eq] at h
      simpa using h.symm
    have htm_0 : φ tm = 0 := Prod.ext (hzero_oo tm htm_oo) htm_d0
    have hflow0 : Set.EqOn φ (ODE.nonautFlow (linearAiryField μ) a b tm 0) (Set.Icc a b) :=
      ODE.eq_nonautFlow_of_hasDerivAt htm_mem hF_cont hF_lip hφ_cont htm_0 hφ_deriv
    have hconst0 : Set.EqOn (fun _ ↦ (0 : ℝ × ℝ))
        (ODE.nonautFlow (linearAiryField μ) a b tm 0) (Set.Icc a b) :=
      ODE.eq_nonautFlow_of_hasDerivAt htm_mem hF_cont hF_lip continuousOn_const rfl
        fun t _ ↦ (hasDerivAt_const t (0 : ℝ × ℝ)).congr_deriv
          (Prod.ext rfl (by simp [linearAiryField]))
    have hX₁_zero : φ X₁ = 0 := (hflow0 hX₁_mem).trans (hconst0 hX₁_mem).symm
    have hfX₁_pos : 0 < genAiryF μ X₁ := genAiryF_pos μ (by linarith)
    have hinit := congrArg Prod.fst
      (ODE.nonautFlow_init (linearAiryField μ) hX₁_mem (genAiryF μ X₁, deriv (genAiryF μ) X₁))
    change (φ X₁).1 = genAiryF μ X₁ at hinit
    rw [hX₁_zero] at hinit
    simp only [Prod.fst_zero] at hinit
    linarith
  obtain ⟨t₁, ht₁_oo, ht₁_pos⟩ := hex_pos
  let s : ℝ → ℝ := fun t ↦ Real.sin (t - t₀)
  let c : ℝ → ℝ := fun t ↦ Real.cos (t - t₀)
  let w : ℝ → ℝ := fun t ↦ (φ t).2 * s t - (φ t).1 * c t
  let dw : ℝ → ℝ := fun t ↦ (t ^ μ + 1) * (φ t).1 * s t
  have hdw_at : ∀ t ∈ Set.Icc t₀ (t₀ + Real.pi), HasDerivAt w (dw t) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun r ↦ (φ r).1) (φ t).2 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hφ_deriv t (hsub_oo ht))
    have hd2 : HasDerivAt (fun r ↦ (φ r).2) (t ^ μ * (φ t).1) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hφ_deriv t (hsub_oo ht))
    have hlin : HasDerivAt (fun r ↦ r - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have hs : HasDerivAt s (c t) t := by
      simpa [s, c, Function.comp_def] using (Real.hasDerivAt_sin (t - t₀)).comp t hlin
    have hc : HasDerivAt c (-s t) t := by
      simpa [s, c, Function.comp_def] using (Real.hasDerivAt_cos (t - t₀)).comp t hlin
    refine ((hd2.mul hs).sub (hd1.mul hc)).congr_deriv ?_
    dsimp [dw]; ring
  have hdw_cont : ContinuousOn dw (Set.Icc t₀ (t₀ + Real.pi)) := by
    have hc1 : ContinuousOn (fun t ↦ (φ t).1) (Set.Icc t₀ (t₀ + Real.pi)) :=
      continuous_fst.comp_continuousOn (hφ_cont.mono hsub_cc)
    have hcs : ContinuousOn s (Set.Icc t₀ (t₀ + Real.pi)) := by
      dsimp [s]; fun_prop
    exact (((continuousOn_id.pow μ).add continuousOn_const).mul hc1).mul hcs
  have hftc : ∫ t in t₀..(t₀ + Real.pi), dw t =
      (φ (t₀ + Real.pi)).1 + (φ t₀).1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hdw_at t (by rwa [Set.uIcc_of_le (by linarith)] at ht))
      (hdw_cont.intervalIntegrable_of_Icc (by linarith))]
    dsimp [w, s, c]
    simp [Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi]
  have hdw_nonpos : ∀ t ∈ Set.Icc t₀ (t₀ + Real.pi), dw t ≤ 0 := fun t ht ↦ by
    have hs_nn : 0 ≤ s t :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
    have ht_le : t ≤ -1 := by dsimp [t₀] at ht; linarith [ht.2]
    have hpow_le : t ^ μ ≤ -1 := by
      rw [← neg_neg t, hμ.neg_pow, neg_le_neg_iff]
      exact one_le_pow₀ (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hnonneg' t ht)) hs_nn
  have hdw_t₁_neg : dw t₁ < 0 := by
    have hs_pos : 0 < s t₁ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht₁_oo.1]) (by linarith [ht₁_oo.2])
    have ht₁_lt : t₁ < -1 := by dsimp [t₀] at ht₁_oo; linarith [ht₁_oo.2]
    have hpow_lt : t₁ ^ μ < -1 := by
      rw [← neg_neg t₁, hμ.neg_pow, neg_lt_neg_iff]
      exact one_lt_pow₀ (by linarith) hμ.pos.ne'
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) ht₁_pos) hs_pos
  have hneg_cont_at : ContinuousAt (fun t ↦ -dw t) t₁ :=
    (hdw_cont.continuousAt (Icc_mem_nhds ht₁_oo.1 ht₁_oo.2)).neg
  obtain ⟨r₀, hr₀_pos, hr₀⟩ :=
    Metric.continuousAt_iff.mp hneg_cont_at (-dw t₁) (neg_pos.mpr hdw_t₁_neg)
  set r : ℝ := min (r₀ / 2) (min ((t₁ - t₀) / 2) ((t₀ + Real.pi - t₁) / 2))
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos)
    (lt_min (half_pos (sub_pos.mpr ht₁_oo.1)) (half_pos (sub_pos.mpr ht₁_oo.2)))
  have ht₀_le : t₀ ≤ t₁ - r := by
    have hr1 : r ≤ (t₁ - t₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have htr_le : t₁ + r ≤ t₀ + Real.pi := by
    have hr2 : r ≤ (t₀ + Real.pi - t₁) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hint_neg : ContinuousOn (fun t ↦ -dw t) (Set.Icc t₀ (t₀ + Real.pi)) := hdw_cont.neg
  have hI1 : 0 ≤ ∫ t in t₀..(t₁ - r), -dw t :=
    intervalIntegral.integral_nonneg ht₀_le fun t ht ↦
      neg_nonneg.mpr (hdw_nonpos t ⟨ht.1, ht.2.trans (by linarith)⟩)
  have hI3 : 0 ≤ ∫ t in (t₁ + r)..(t₀ + Real.pi), -dw t :=
    intervalIntegral.integral_nonneg htr_le fun t ht ↦
      neg_nonneg.mpr (hdw_nonpos t ⟨(by linarith : t₀ ≤ t₁ + r).trans ht.1, ht.2⟩)
  have hI2 : 0 < ∫ t in (t₁ - r)..(t₁ + r), -dw t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hint_neg.mono (Set.Icc_subset_Icc ht₀_le htr_le)).intervalIntegrable_of_Icc (by linarith))
      (fun t ht ↦ ?_) (by linarith)
    have hdist : dist t t₁ < r₀ := by
      rw [Real.dist_eq, abs_lt]
      have hrr₀ : r ≤ r₀ / 2 := min_le_left _ _
      constructor <;> linarith [ht.1, ht.2]
    have hd := hr₀ hdist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hI_all : 0 < ∫ t in t₀..(t₀ + Real.pi), -dw t := by
    have hA : (∫ t in t₀..(t₁ - r), -dw t) + (∫ t in (t₁ - r)..(t₁ + r), -dw t) =
        ∫ t in t₀..(t₁ + r), -dw t :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hint_neg.mono (Set.Icc_subset_Icc le_rfl
          (by linarith : t₁ - r ≤ t₀ + Real.pi))).intervalIntegrable_of_Icc ht₀_le)
        ((hint_neg.mono (Set.Icc_subset_Icc ht₀_le htr_le)).intervalIntegrable_of_Icc
          (by linarith))
    have hB : (∫ t in t₀..(t₁ + r), -dw t) + (∫ t in (t₁ + r)..(t₀ + Real.pi), -dw t) =
        ∫ t in t₀..(t₀ + Real.pi), -dw t :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hint_neg.mono (Set.Icc_subset_Icc le_rfl htr_le)).intervalIntegrable_of_Icc
          (by linarith))
        ((hint_neg.mono (Set.Icc_subset_Icc (by linarith : t₀ ≤ t₁ + r)
          le_rfl)).intervalIntegrable_of_Icc htr_le)
    linarith
  rw [intervalIntegral.integral_neg, hftc] at hI_all
  have h01 := hnonneg' t₀ ⟨le_rfl, by linarith⟩
  have h02 := hnonneg' (t₀ + Real.pi) ⟨by linarith, le_rfl⟩
  linarith

/-- **Lemma 4.9**: $S_2$ is non-empty for every odd $\mu \in \mathbb{N}$ (including $\mu = 1$). -/
theorem nonempty_hmNegSet_of_odd {μ : ℕ} (hμ : Odd μ) : (hmNegSet μ).Nonempty := by
  obtain ⟨X₀, yFam, hX₀_ge2, hpFam, _⟩ := exists_uniform_volterra_family μ zero_le_one
  obtain ⟨X₁, hX₁_ge, hX₁_small⟩ :=
    ((eventually_ge_atTop (X₀ + 1)).and
      ((tendsto_const_mul_genAiryF_sq μ 8).eventually
        (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  have hX₀X₁ : X₀ < X₁ := by linarith
  have hX₁_ge2 : 2 ≤ X₁ := by linarith
  have hX₁_ge1 : 1 ≤ X₁ := by linarith
  have hX₁_pos : 0 < X₁ := by linarith
  have htail : ∀ k ∈ Set.Ioc (0 : ℝ) 1, ∀ x ≥ X₁,
      0 < decayingSol μ k x ∧ decayingSol μ k x < 2 * k * genAiryF μ x := by
    intro k hk x hx
    have hk_pos : 0 < k := hk.1
    have hk_abs : |k| ≤ 1 := abs_le.mpr ⟨by linarith, hk.2⟩
    obtain ⟨hyFam_sol, hyFam_tend, _, hyFam_int⟩ := hpFam k hk_abs
    obtain ⟨_, hsub_dom, heq_sol⟩ := eq_decayingSol_of_isRealPainleveIIMuOn hyFam_sol hyFam_tend
    have hdom_ge : ∀ t ≥ X₁, t ∈ decayingDomain μ k ∧ 0 < decayingSol μ k t := fun t ht ↦ by
      have htd : t ∈ decayingDomain μ k := hsub_dom (lt_of_lt_of_le hX₀X₁ ht)
      exact ⟨htd, decayingSol_pos_of_pos μ hk_pos htd (by linarith)⟩
    refine ⟨(hdom_ge x hx).2, ?_⟩
    by_contra! hge
    have hev_T : ∀ᶠ t in atTop, X₁ + 1 ≤ t ∧
        decayingSol μ k t / genAiryF μ t < 2 * k :=
      (eventually_ge_atTop (X₁ + 1)).and
        ((tendsto_decayingSol_div_genAiryF μ k).eventually (Iio_mem_nhds (by linarith)))
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev_T
    have hX₁_lt_T : X₁ < T := by linarith [(hT T le_rfl).1]
    have hT_all : ∀ t ≥ T, decayingSol μ k t < 2 * k * genAiryF μ t := fun t ht ↦ by
      have ht0 : 0 < t := by linarith [(hT t ht).1]
      exact (div_lt_iff₀ (genAiryF_pos μ ht0)).mp (hT t ht).2
    have hx_lt_T : x < T := lt_of_not_ge fun hxT ↦ by linarith [hT_all x hxT]
    let B : Set ℝ := {t ∈ Set.Icc X₁ T | 2 * k * genAiryF μ t ≤ decayingSol μ k t}
    have hB_ne : B.Nonempty := ⟨x, ⟨hx, hx_lt_T.le⟩, hge⟩
    have hB_bdd : BddAbove B := ⟨T, fun _ ht ↦ ht.1.2⟩
    have hIcc_dom : Set.Icc X₁ T ⊆ decayingDomain μ k := fun t ht ↦ (hdom_ge t ht.1).1
    have hIcc_pos : Set.Icc X₁ T ⊆ Set.Ioi 0 := fun t ht ↦ Set.mem_Ioi.mpr (by linarith [ht.1])
    have hy_sol := isRealPainleveIIMuOn_decayingSol μ k
    rw [isRealPainleveIIMuOn_iff] at hy_sol
    have hB_closed : IsClosed B := by
      have hc : ContinuousOn (fun t ↦ decayingSol μ k t - 2 * k * genAiryF μ t) (Set.Icc X₁ T) :=
        (hy_sol.2.1.continuousOn.mono hIcc_dom).sub
          (continuousOn_const.mul ((contDiffOn_genAiryF μ).continuousOn.mono hIcc_pos))
      have heqB : B = Set.Icc X₁ T ∩
          (fun t ↦ decayingSol μ k t - 2 * k * genAiryF μ t) ⁻¹' Set.Ici 0 := by
        ext t; simp [B, sub_nonneg]
      rw [heqB]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set x_last : ℝ := sSup B
    have hx_last_mem : x_last ∈ B := hB_closed.csSup_mem hB_ne hB_bdd
    have hx_last_lt : x_last < T := lt_of_le_of_ne hx_last_mem.1.2 fun heq ↦ by
      have h1 := hx_last_mem.2; rw [heq] at h1; linarith [hT_all T le_rfl]
    have hgt_last : ∀ t > x_last, decayingSol μ k t < 2 * k * genAiryF μ t := fun t ht ↦ by
      rcases lt_or_ge t T with htT | hTt
      · by_contra! hle
        have htB : t ∈ B := ⟨⟨hx_last_mem.1.1.trans ht.le, htT.le⟩, hle⟩
        exact absurd (le_csSup hB_bdd htB) (not_le.mpr ht)
      · exact hT_all t hTt
    have hx_last_gt_X0 : X₀ < x_last := lt_of_lt_of_le hX₀X₁ hx_last_mem.1.1
    have hx_last_ge1 : 1 ≤ x_last := hX₁_ge1.trans hx_last_mem.1.1
    have hx_last_pos : 0 < x_last := lt_of_lt_of_le hX₁_pos hx_last_mem.1.1
    obtain ⟨hint_k, hyFam_eq, _⟩ := hyFam_int x_last hx_last_gt_X0
    have hI_le : ∫ t in Set.Ioi x_last,
        (genAiryF μ x_last * genAiryG μ t - genAiryF μ t * genAiryG μ x_last) *
          yFam k t ^ 3 ≤
        8 * k ^ 3 * genAiryF μ x_last ^ 3 :=
      integral_volterraKernel_mul_cube_le hx_last_ge1 hk_pos.le hint_k fun t ht ↦ by
        have hy_eq_t : yFam k t = decayingSol μ k t :=
          (heq_sol t (lt_trans hx_last_gt_X0 ht)).symm
        exact ⟨hy_eq_t ▸ (hdom_ge t (hx_last_mem.1.1.trans ht.le)).2,
          hy_eq_t ▸ hgt_last t ht⟩
    have hk3 : k ^ 3 ≤ k := by
      have h1 : k ^ 2 ≤ 1 := by nlinarith [hk.2]
      nlinarith
    have hf_le : genAiryF μ x_last ^ 2 ≤ genAiryF μ X₁ ^ 2 :=
      pow_le_pow_left₀ (genAiryF_pos μ hx_last_pos).le
        ((strictAntiOn_genAiryF μ).antitoneOn hX₁_pos hx_last_pos hx_last_mem.1.1) 2
    have hsmall_last : 8 * k ^ 3 * genAiryF μ x_last ^ 3 ≤
        (1 / 2) * k * genAiryF μ x_last := by
      have hf_pos := genAiryF_pos μ hx_last_pos
      calc 8 * k ^ 3 * genAiryF μ x_last ^ 3
          = k ^ 3 * genAiryF μ x_last * (8 * genAiryF μ x_last ^ 2) := by ring
        _ ≤ k * genAiryF μ x_last * (8 * genAiryF μ X₁ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hk3 hf_pos.le)
              (mul_le_mul_of_nonneg_left hf_le (by norm_num)) (by positivity) (by positivity)
        _ ≤ k * genAiryF μ x_last * (1 / 2) :=
            mul_le_mul_of_nonneg_left hX₁_small (mul_nonneg hk_pos.le hf_pos.le)
        _ = (1 / 2) * k * genAiryF μ x_last := by ring
    have hsol_eq : decayingSol μ k x_last = yFam k x_last :=
      heq_sol x_last hx_last_gt_X0
    have hfk_pos : 0 < k * genAiryF μ x_last := mul_pos hk_pos (genAiryF_pos μ hx_last_pos)
    linarith [hx_last_mem.2]
  have hlim_val : Tendsto (fun k ↦ decayingSol μ k X₁ / k) (𝓝[>] 0) (𝓝 (genAiryF μ X₁)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun k : ℝ ↦ 8 * genAiryF μ X₁ ^ 3 * k ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun k : ℝ ↦ 8 * genAiryF μ X₁ ^ 3 * k ^ 2 := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with k hk
    have hk_pos : 0 < k := hk.1
    have hk_abs : |k| ≤ 1 := abs_le.mpr ⟨by linarith, hk.2⟩
    obtain ⟨hyFam_sol, hyFam_tend, _, hyFam_int⟩ := hpFam k hk_abs
    obtain ⟨_, _, heq_sol⟩ := eq_decayingSol_of_isRealPainleveIIMuOn hyFam_sol hyFam_tend
    obtain ⟨hint_k, hyFam_eq, _⟩ := hyFam_int X₁ hX₀X₁
    have hI_nonneg : 0 ≤ ∫ t in Set.Ioi X₁,
        (genAiryF μ X₁ * genAiryG μ t - genAiryF μ t * genAiryG μ X₁) * yFam k t ^ 3 := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
      have ht_gt : X₁ < t := Set.mem_Ioi.mp ht
      have hy_pos_t : 0 < yFam k t :=
        (heq_sol t (lt_trans hX₀X₁ ht_gt)) ▸ (htail k hk t ht_gt.le).1
      exact mul_nonneg (volterraKernel_bounds μ hX₁_pos ht_gt.le).1 (pow_nonneg hy_pos_t.le 3)
    have hI_le := integral_volterraKernel_mul_cube_le hX₁_ge1 hk_pos.le hint_k fun t ht ↦ by
      have hy_eq_t : yFam k t = decayingSol μ k t := (heq_sol t (lt_trans hX₀X₁ ht)).symm
      exact ⟨hy_eq_t ▸ (htail k hk t ht.le).1, hy_eq_t ▸ (htail k hk t ht.le).2⟩
    have heq_X₁ : decayingSol μ k X₁ = yFam k X₁ := heq_sol X₁ hX₀X₁
    set I := ∫ t in Set.Ioi X₁,
      (genAiryF μ X₁ * genAiryG μ t - genAiryF μ t * genAiryG μ X₁) * yFam k t ^ 3
    have hdiv : (k * genAiryF μ X₁ + I) / k - genAiryF μ X₁ = I / k := by
      rw [add_div, mul_div_cancel_left₀ _ hk_pos.ne', add_sub_cancel_left]
    rw [heq_X₁, hyFam_eq, Real.norm_eq_abs, hdiv, abs_of_nonneg (div_nonneg hI_nonneg hk_pos.le)]
    calc I / k
        ≤ (8 * k ^ 3 * genAiryF μ X₁ ^ 3) / k := div_le_div_of_nonneg_right hI_le hk_pos.le
      _ = 8 * genAiryF μ X₁ ^ 3 * k ^ 2 := by field_simp [hk_pos.ne']
  set Cder : ℝ := |deriv (genAiryF μ) X₁| * (8 * genAiryF μ X₁ ^ 2) +
    deriv (genAiryG μ) X₁ * (2 * genAiryF μ X₁ ^ 4)
  have hlim_der : Tendsto (fun k ↦ deriv (decayingSol μ k) X₁ / k) (𝓝[>] 0)
      (𝓝 (deriv (genAiryF μ) X₁)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun k : ℝ ↦ Cder * k ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun k : ℝ ↦ Cder * k ^ 2 := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with k hk
    have hk_pos : 0 < k := hk.1
    have hk_abs : |k| ≤ 1 := abs_le.mpr ⟨by linarith, hk.2⟩
    obtain ⟨hyFam_sol, hyFam_tend, _, hyFam_int⟩ := hpFam k hk_abs
    obtain ⟨_, _, heq_sol⟩ := eq_decayingSol_of_isRealPainleveIIMuOn hyFam_sol hyFam_tend
    obtain ⟨_, _, hdyFam_eq⟩ := hyFam_int X₁ hX₀X₁
    have hev_X₁ : decayingSol μ k =ᶠ[𝓝 X₁] yFam k :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hX₀X₁) fun t ht ↦ heq_sol t ht
    rw [hev_X₁.deriv_eq, hdyFam_eq, Real.norm_eq_abs,
      show (k * deriv (genAiryF μ) X₁ +
          deriv (genAiryF μ) X₁ * (∫ t in Set.Ioi X₁, genAiryG μ t * yFam k t ^ 3) -
          deriv (genAiryG μ) X₁ * (∫ t in Set.Ioi X₁, genAiryF μ t * yFam k t ^ 3)) / k -
          deriv (genAiryF μ) X₁ =
        (deriv (genAiryF μ) X₁ * (∫ t in Set.Ioi X₁, genAiryG μ t * yFam k t ^ 3) -
          deriv (genAiryG μ) X₁ * (∫ t in Set.Ioi X₁, genAiryF μ t * yFam k t ^ 3)) / k by
          field_simp [hk_pos.ne']; ring]
    rw [isRealPainleveIIMuOn_iff] at hyFam_sol
    have hcont_y : ContinuousOn (yFam k) (Set.Ioi X₁) :=
      hyFam_sol.2.1.continuousOn.mono (Set.Ioi_subset_Ioi hX₀X₁.le)
    have hbound : ∀ t > X₁, 0 < yFam k t ∧ yFam k t < 2 * k * genAiryF μ t := fun t ht ↦ by
      have hy_eq_t : yFam k t = decayingSol μ k t := (heq_sol t (lt_trans hX₀X₁ ht)).symm
      exact ⟨hy_eq_t ▸ (htail k hk t ht.le).1, hy_eq_t ▸ (htail k hk t ht.le).2⟩
    obtain ⟨hI1_nn, hI1_le0⟩ := integrableOn_and_integral_mul_cube_le
      ((contDiffOn_genAiryG μ).continuousOn.mono (Set.Ioi_subset_Ioi hX₁_pos.le))
      (fun t ht ↦ (genAiryG_pos μ (lt_trans hX₁_pos ht)).le) hcont_y hbound
      (integrableOn_genAiryG_mul_genAiryF_cube μ hX₁_ge1)
    have hI1_le : ∫ t in Set.Ioi X₁, genAiryG μ t * yFam k t ^ 3 ≤
        8 * k ^ 3 * genAiryF μ X₁ ^ 2 :=
      hI1_le0.trans (mul_le_mul_of_nonneg_left
        (integral_genAiryG_mul_genAiryF_cube_le μ hX₁_ge1) (by positivity))
    have hF4_int : IntegrableOn (fun t ↦ genAiryF μ t * genAiryF μ t ^ 3) (Set.Ioi X₁) := by
      simpa only [show ∀ t : ℝ, genAiryF μ t * genAiryF μ t ^ 3 = genAiryF μ t ^ 4 from
        fun t ↦ by ring] using integrableOn_genAiryF_pow_four μ hX₁_ge1
    obtain ⟨hI2_nn, hI2_le0⟩ := integrableOn_and_integral_mul_cube_le
      ((contDiffOn_genAiryF μ).continuousOn.mono (Set.Ioi_subset_Ioi hX₁_pos.le))
      (fun t ht ↦ (genAiryF_pos μ (lt_trans hX₁_pos ht)).le) hcont_y hbound hF4_int
    have hI2_le : ∫ t in Set.Ioi X₁, genAiryF μ t * yFam k t ^ 3 ≤
        2 * k ^ 3 * genAiryF μ X₁ ^ 4 := by
      have h4 : ∫ t in Set.Ioi X₁, genAiryF μ t * genAiryF μ t ^ 3 ≤
          genAiryF μ X₁ ^ 4 / 4 := by
        simpa only [show ∀ t : ℝ, genAiryF μ t * genAiryF μ t ^ 3 = genAiryF μ t ^ 4 from
          fun t ↦ by ring] using integral_genAiryF_pow_four_le μ hX₁_ge1
      calc ∫ t in Set.Ioi X₁, genAiryF μ t * yFam k t ^ 3
          ≤ 8 * k ^ 3 * ∫ t in Set.Ioi X₁, genAiryF μ t * genAiryF μ t ^ 3 := hI2_le0
        _ ≤ 8 * k ^ 3 * (genAiryF μ X₁ ^ 4 / 4) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 2 * k ^ 3 * genAiryF μ X₁ ^ 4 := by ring
    set I₁ := ∫ t in Set.Ioi X₁, genAiryG μ t * yFam k t ^ 3
    set I₂ := ∫ t in Set.Ioi X₁, genAiryF μ t * yFam k t ^ 3
    have hdg_pos := deriv_genAiryG_pos μ hX₁_pos
    calc |(deriv (genAiryF μ) X₁ * I₁ - deriv (genAiryG μ) X₁ * I₂) / k|
        = |deriv (genAiryF μ) X₁ * I₁ - deriv (genAiryG μ) X₁ * I₂| / k := by
          rw [abs_div, abs_of_pos hk_pos]
      _ ≤ (|deriv (genAiryF μ) X₁| * I₁ + deriv (genAiryG μ) X₁ * I₂) / k := by
          refine div_le_div_of_nonneg_right ?_ hk_pos.le
          calc |deriv (genAiryF μ) X₁ * I₁ - deriv (genAiryG μ) X₁ * I₂|
              ≤ |deriv (genAiryF μ) X₁ * I₁| + |deriv (genAiryG μ) X₁ * I₂| := abs_sub _ _
            _ = |deriv (genAiryF μ) X₁| * I₁ + deriv (genAiryG μ) X₁ * I₂ := by
                rw [abs_mul, abs_mul, abs_of_nonneg hI1_nn, abs_of_pos hdg_pos,
                  abs_of_nonneg hI2_nn]
      _ ≤ (|deriv (genAiryF μ) X₁| * (8 * k ^ 3 * genAiryF μ X₁ ^ 2) +
            deriv (genAiryG μ) X₁ * (2 * k ^ 3 * genAiryF μ X₁ ^ 4)) / k :=
          div_le_div_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_left hI1_le (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hI2_le hdg_pos.le)) hk_pos.le
      _ = Cder * k ^ 2 := by dsimp [Cder]; field_simp [hk_pos.ne']
  set a : ℝ := -1 - 2 * Real.pi
  set b : ℝ := X₁ + 1
  let p₀_lin : ℝ × ℝ := (genAiryF μ X₁, deriv (genAiryF μ) X₁)
  let φ : ℝ → ℝ × ℝ := ODE.nonautFlow (linearAiryField μ) a b X₁ p₀_lin
  obtain ⟨t_neg, ht_neg_cc, ht_neg_lt⟩ := linearAiry_sturm_oscillation hμ hX₁_ge2
  have hpi := Real.pi_pos
  have ha_lt_b : a < b := by dsimp [a, b]; linarith
  have hX₁_mem : X₁ ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hF_cont : ContinuousOn (Function.uncurry (linearAiryField μ)) (Set.Icc a b ×ˢ Set.univ) :=
    (continuous_uncurry_linearAiryField μ).continuousOn
  have hF_lip := lipschitz_linearAiryField μ a b
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    ODE.continuousOn_nonautFlow hX₁_mem hF_cont hF_lip p₀_lin
  obtain ⟨M_φ, hM_φ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_fst.comp_continuousOn hφ_cont)
  set B : ℝ := max M_φ 0 + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  set K_L : ℝ := 1 + max |a| |b| ^ μ
  have hKL_pos : 0 < K_L := by
    dsimp [K_L]; have := le_trans (abs_nonneg a) (le_max_left |a| |b|); positivity
  set η : ℝ := min (1 / 2) (|(φ t_neg).1| / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos (abs_pos.mpr ht_neg_lt.ne))
  let q₀ : ℝ → ℝ × ℝ := fun k ↦ (decayingSol μ k X₁ / k, deriv (decayingSol μ k) X₁ / k)
  have hq₀_tend : Tendsto (fun k ↦ dist p₀_lin (q₀ k)) (𝓝[>] 0) (𝓝 0) := by
    have hq : Tendsto q₀ (𝓝[>] 0) (𝓝 p₀_lin) := hlim_val.prodMk_nhds hlim_der
    simpa [dist_self] using (tendsto_const_nhds (x := p₀_lin)).dist hq
  have hgr_tend : Tendsto (fun k ↦ (dist p₀_lin (q₀ k) + 2 * k ^ 2 * B ^ 3 / K_L) *
      Real.exp (K_L * (b - a))) (𝓝[>] 0) (𝓝 0) := by
    have heps : Tendsto (fun k : ℝ ↦ 2 * k ^ 2 * B ^ 3 / K_L) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun k : ℝ ↦ 2 * k ^ 2 * B ^ 3 / K_L := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using (hq₀_tend.add heps).mul_const (Real.exp (K_L * (b - a)))
  obtain ⟨k, hk_bnd, hk_ioc⟩ := ((hgr_tend.eventually (gt_mem_nhds hη_pos)).and
    (Ioc_mem_nhdsGT zero_lt_one)).exists
  have hk_pos : 0 < k := hk_ioc.1
  have hk_le1 : k ≤ 1 := hk_ioc.2
  have hk_abs : |k| ≤ 1 := abs_le.mpr ⟨by linarith, hk_le1⟩
  let Fk := rescaledClampedField μ B k
  have hFk_cont : ContinuousOn (Function.uncurry Fk) (Set.Icc a b ×ˢ Set.univ) :=
    (continuous_uncurry_rescaledClampedField μ B k).continuousOn
  have hFk_lip := lipschitz_rescaledClampedField μ (a := a) (b := b) hB_pos.le hk_abs
  let γ : ℝ → ℝ × ℝ := ODE.nonautFlow Fk a b X₁ (q₀ k)
  have hpert : ∀ τ ∈ Set.Icc a b, ∀ p : ℝ × ℝ,
      ‖linearAiryField μ τ p - Fk τ p‖ ≤ 2 * k ^ 2 * B ^ 3 := fun τ _ p ↦ by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [linearAiryField, Fk, rescaledClampedField]
    rw [sub_self, abs_zero, show τ ^ μ * p.1 - (τ ^ μ * p.1 + 2 * k ^ 2 * clampR B p.1 ^ 3) =
      -(2 * k ^ 2 * clampR B p.1 ^ 3) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * k ^ 2), abs_pow]
    refine max_le (by positivity) ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_clampR_le hB_pos.le p.1) 3) (by positivity)
  have hclose : ∀ t ∈ Set.Icc a b, dist (φ t) (γ t) < η := fun t ht ↦ by
    have hgr := ODE.dist_nonautFlow_le hX₁_mem ht hF_cont hF_lip hFk_cont hFk_lip hpert
      p₀_lin (q₀ k)
    have hle_exp : gronwallBound (dist p₀_lin (q₀ k)) K_L (2 * k ^ 2 * B ^ 3) |t - X₁| ≤
        (dist p₀_lin (q₀ k) + 2 * k ^ 2 * B ^ 3 / K_L) * Real.exp (K_L * (b - a)) := by
      have habs : |t - X₁| ≤ b - a :=
        abs_le.mpr ⟨by linarith [ht.1, hX₁_mem.2], by linarith [ht.2, hX₁_mem.1]⟩
      have hexp : Real.exp (K_L * |t - X₁|) ≤ Real.exp (K_L * (b - a)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hKL_pos.le)
      have hexp1 : 1 ≤ Real.exp (K_L * |t - X₁|) :=
        Real.one_le_exp (mul_nonneg hKL_pos.le (abs_nonneg _))
      rw [gronwallBound_of_K_ne_0 hKL_pos.ne']
      dsimp only
      calc dist p₀_lin (q₀ k) * Real.exp (K_L * |t - X₁|) +
            2 * k ^ 2 * B ^ 3 / K_L * (Real.exp (K_L * |t - X₁|) - 1)
          ≤ dist p₀_lin (q₀ k) * Real.exp (K_L * |t - X₁|) +
              2 * k ^ 2 * B ^ 3 / K_L * Real.exp (K_L * |t - X₁|) := by
            gcongr; linarith
        _ = (dist p₀_lin (q₀ k) + 2 * k ^ 2 * B ^ 3 / K_L) * Real.exp (K_L * |t - X₁|) := by ring
        _ ≤ (dist p₀_lin (q₀ k) + 2 * k ^ 2 * B ^ 3 / K_L) * Real.exp (K_L * (b - a)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    exact lt_of_le_of_lt (hgr.trans hle_exp) hk_bnd
  have hγ_le_B : ∀ t ∈ Set.Icc a b, |(γ t).1| ≤ B := fun t ht ↦ by
    have hd1 : |(φ t).1 - (γ t).1| ≤ dist (φ t) (γ t) := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hM := hM_φ t ht
    rw [Real.norm_eq_abs] at hM
    dsimp only [Function.comp_apply] at hM
    have hc := lt_of_le_of_lt hd1 (hclose t ht)
    have hη_le : η ≤ 1 / 2 := min_le_left _ _
    have h1 : |(γ t).1| - |(φ t).1| ≤ |(φ t).1 - (γ t).1| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (γ t).1 (φ t).1
    dsimp [B]; linarith [le_max_left M_φ 0]
  let y₁ : ℝ → ℝ := fun t ↦ k * (γ t).1
  have hy₁_sol : IsRealPainleveIIMuOn μ y₁ (Set.Ioo a b) := by
    refine isRealPainleveIIMuOn_of_hasDerivAt (y' := fun t ↦ k * (γ t).2) isOpen_Ioo
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hd := ODE.hasDerivAt_nonautFlow hX₁_mem hFk_cont hFk_lip (q₀ k) ht
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).const_mul k
    · have hd := ODE.hasDerivAt_nonautFlow hX₁_mem hFk_cont hFk_lip (q₀ k) ht
      refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).const_mul
        k).congr_deriv ?_
      change k * (t ^ μ * (γ t).1 + 2 * k ^ 2 * clampR B (γ t).1 ^ 3) =
        2 * (k * (γ t).1) ^ 3 + t ^ μ * (k * (γ t).1)
      rw [clampR_eq_of_abs_le (hγ_le_B t (Set.Ioo_subset_Icc_self ht))]
      ring
  obtain ⟨hyFam_sol, hyFam_tend, _, _⟩ := hpFam k hk_abs
  obtain ⟨_, _, heq_sol⟩ := eq_decayingSol_of_isRealPainleveIIMuOn hyFam_sol hyFam_tend
  have hX₁_oo : X₁ ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hX₁_oo0 : X₁ ∈ Set.Ioo X₀ b := ⟨hX₀X₁, by dsimp [b]; linarith⟩
  have heq_overlap : ∀ t ∈ Set.Ioo X₀ b, y₁ t = yFam k t := fun t ht ↦ by
    set u := min t X₁
    set v := max t X₁
    have hy₁_sub : IsRealPainleveIIMuOn μ y₁ (Set.Ioo X₀ b) := by
      rw [isRealPainleveIIMuOn_iff] at hy₁_sol ⊢
      exact ⟨isOpen_Ioo, hy₁_sol.2.1.mono fun s hs ↦ ⟨by dsimp [a]; linarith [hs.1], hs.2⟩,
        fun s hs ↦ hy₁_sol.2.2 s ⟨by dsimp [a]; linarith [hs.1], hs.2⟩⟩
    have hyFam_sub : IsRealPainleveIIMuOn μ (yFam k) (Set.Ioo X₀ b) := by
      rw [isRealPainleveIIMuOn_iff] at hyFam_sol ⊢
      exact ⟨isOpen_Ioo, hyFam_sol.2.1.mono fun s hs ↦ hs.1,
        fun s hs ↦ hyFam_sol.2.2 s hs.1⟩
    have hsub_oo : Set.Icc u v ⊆ Set.Ioo X₀ b := fun s hs ↦
      ⟨lt_of_lt_of_le (lt_min ht.1 hX₀X₁) hs.1, lt_of_le_of_lt hs.2 (max_lt ht.2 hX₁_oo0.2)⟩
    have hval : y₁ X₁ = yFam k X₁ := by
      dsimp [y₁]
      rw [show γ X₁ = q₀ k from ODE.nonautFlow_init Fk hX₁_mem (q₀ k)]
      dsimp [q₀]
      rw [mul_div_cancel₀ _ hk_pos.ne', heq_sol X₁ hX₀X₁]
    have hder : deriv y₁ X₁ = deriv (yFam k) X₁ := by
      have hd_γ := ODE.hasDerivAt_nonautFlow hX₁_mem hFk_cont hFk_lip (q₀ k) hX₁_oo
      have hd_y₁ : deriv y₁ X₁ = k * (γ X₁).2 :=
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt X₁ hd_γ).const_mul k).deriv
      have hev_X₁ : decayingSol μ k =ᶠ[𝓝 X₁] yFam k :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hX₀X₁) fun s hs ↦ heq_sol s hs
      rw [hd_y₁, show γ X₁ = q₀ k from ODE.nonautFlow_init Fk hX₁_mem (q₀ k)]
      dsimp [q₀]
      rw [mul_div_cancel₀ _ hk_pos.ne', hev_X₁.deriv_eq]
    exact eqOn_of_isRealPainleveIIMuOn_eq_at hy₁_sub hyFam_sub hsub_oo
      ⟨min_le_right t X₁, le_max_right t X₁⟩ hval hder ⟨min_le_left t X₁, le_max_left t X₁⟩
  obtain ⟨z, hz_sol, hz_left, hz_right⟩ :=
    glue_painleve_two_open (by dsimp [b]; linarith : X₀ < b) (by dsimp [a]; linarith)
      hy₁_sol hyFam_sol heq_overlap
  have hz_tend : Tendsto (fun t ↦ z t / genAiryF μ t) atTop (𝓝 k) := by
    refine hyFam_tend.congr' ?_
    filter_upwards [eventually_gt_atTop X₀] with t ht
    rw [hz_right t ht]
  obtain ⟨_, hz_dom, hz_eq⟩ := eq_decayingSol_of_isRealPainleveIIMuOn hz_sol hz_tend
  have ht_neg_oo : t_neg ∈ Set.Ioo a b :=
    ⟨by dsimp [a]; linarith [ht_neg_cc.1], by dsimp [b]; linarith [ht_neg_cc.2]⟩
  have ht_neg_dom : t_neg ∈ decayingDomain μ k := hz_dom ht_neg_oo.1
  have hγ_neg : (γ t_neg).1 < 0 := by
    have hd1 : |(φ t_neg).1 - (γ t_neg).1| ≤ dist (φ t_neg) (γ t_neg) := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hc := lt_of_le_of_lt hd1 (hclose t_neg (Set.Ioo_subset_Icc_self ht_neg_oo))
    have hη_le : η ≤ |(φ t_neg).1| / 2 := min_le_right _ _
    rw [abs_of_neg ht_neg_lt] at hη_le
    linarith [(abs_lt.mp hc).1]
  have hy_neg : decayingSol μ k t_neg < 0 := by
    rw [hz_eq t_neg ht_neg_oo.1, hz_left t_neg ht_neg_oo]
    exact mul_neg_of_pos_of_neg hk_pos hγ_neg
  exact ⟨k, (mem_hmNegSet_iff μ k).mpr ⟨hk_pos, t_neg, ht_neg_dom, hy_neg⟩⟩

/-! ### 4. Connectedness Shooting Existence & Global Monotonicity -/

/-- **Existence of a global positive decaying solution for odd $\mu$**: by connectedness of
$(0, \infty)$ and openness, disjointness, and non-emptiness of $S_1$ and $S_2$, there exists
$k^* > 0$ outside $S_1 \cup S_2$; its solution $y_{k^*}$ exists globally on $\mathbb{R}$ and
is everywhere strictly positive. -/
theorem exists_global_pos_decayingSol_of_odd {μ : ℕ} (hμ : Odd μ) :
    ∃ k > 0, k ∉ hmBlowUpSet μ ∧ k ∉ hmNegSet μ ∧ decayingSingPoint μ k = ⊥ ∧
      IsRealPainleveIIMu μ (decayingSol μ k) ∧ ∀ x : ℝ, 0 < decayingSol μ k x := by
  have hsub1 : hmBlowUpSet μ ⊆ Set.Ioi 0 := fun _ hk ↦ ((mem_hmBlowUpSet_iff μ _).mp hk).1
  have hsub2 : hmNegSet μ ⊆ Set.Ioi 0 := fun _ hk ↦ ((mem_hmNegSet_iff μ _).mp hk).1
  obtain ⟨k₁, hk₁⟩ := nonempty_hmBlowUpSet μ
  obtain ⟨k₂, hk₂⟩ := nonempty_hmNegSet_of_odd hμ
  have hnot_cov : ¬ Set.Ioi (0 : ℝ) ⊆ hmBlowUpSet μ ∪ hmNegSet μ := by
    intro hcov
    rcases isPreconnected_Ioi.subset_or_subset (isOpen_hmBlowUpSet μ) (isOpen_hmNegSet μ)
        (disjoint_hmBlowUpSet_hmNegSet μ) hcov with h1 | h2
    · exact (disjoint_hmBlowUpSet_hmNegSet μ).notMem_of_mem_left (h1 (hsub2 hk₂)) hk₂
    · exact (disjoint_hmBlowUpSet_hmNegSet μ).notMem_of_mem_right (h2 (hsub1 hk₁)) hk₁
  rw [Set.not_subset] at hnot_cov
  obtain ⟨k, hk_pos, hk_not⟩ := hnot_cov
  rw [Set.mem_union, not_or] at hk_not
  rcases hk_not with ⟨hk_not1, hk_not2⟩
  have hnonneg : ∀ x ∈ decayingDomain μ k, 0 ≤ decayingSol μ k x := fun x hx ↦ by
    by_contra! hlt
    exact hk_not2 ((mem_hmNegSet_iff μ k).mpr ⟨hk_pos, x, hx, hlt⟩)
  have hpos_dom : ∀ x ∈ decayingDomain μ k, 0 < decayingSol μ k x := fun x hx ↦ by
    refine lt_of_le_of_ne (hnonneg x hx) (Ne.symm fun hzero ↦ ?_)
    have hy_sol := isRealPainleveIIMuOn_decayingSol μ k
    have hmin : IsLocalMin (decayingSol μ k) x := by
      filter_upwards [(isOpen_decayingDomain μ k).mem_nhds hx] with t ht
      simpa [hzero] using hnonneg t ht
    have hder0 : deriv (decayingSol μ k) x = 0 := hmin.deriv_eq_zero
    set x₁ : ℝ := max x 1 + 1
    have hx_le_x₁ : x ≤ x₁ := by dsimp [x₁]; linarith [le_max_left x 1]
    have hx₁_pos : 0 < x₁ := by dsimp [x₁]; positivity
    have hsub : Set.Icc x x₁ ⊆ decayingDomain μ k :=
      fun t ht ↦ mem_decayingDomain_of_ge hx ht.1
    have heq0 := eqOn_of_isRealPainleveIIMuOn_eq_at hy_sol
      (isRealPainleveIIMuOn_zero μ (isOpen_decayingDomain μ k)) hsub ⟨le_rfl, hx_le_x₁⟩
      hzero (by rw [hder0]; simp)
    have hval0 : decayingSol μ k x₁ = 0 := heq0 ⟨hx_le_x₁, le_rfl⟩
    have hpos1 := decayingSol_pos_of_pos μ hk_pos (hsub ⟨hx_le_x₁, le_rfl⟩) hx₁_pos
    linarith
  have hbot : decayingSingPoint μ k = ⊥ := by
    have hlt_top := decayingSingPoint_lt_top μ k
    induction h : decayingSingPoint μ k using EReal.rec with
    | bot => rfl
    | coe x_sing =>
      exfalso
      exact hk_not1 ((mem_hmBlowUpSet_iff μ k).mpr ⟨hk_pos, ⟨x_sing, h⟩, hpos_dom⟩)
    | top => rw [h] at hlt_top; exact absurd hlt_top (lt_irrefl _)
  have huniv : decayingDomain μ k = Set.univ := decayingDomain_eq_univ_iff.mpr hbot
  exact ⟨k, hk_pos, hk_not1, hk_not2, hbot,
    isRealPainleveIIMu_decayingSol_of_eq_bot μ hbot,
    fun x ↦ hpos_dom x (huniv ▸ Set.mem_univ x)⟩

/-- **Strict global monotonicity of $y_{k^*}$** (`y_{k*}' < 0` on $\mathbb{R}$): for odd $\mu$,
any global strictly positive decaying solution $y_k$ has strictly negative derivative everywhere
on $\mathbb{R}$. -/
theorem strictAnti_decayingSol_of_nonneg_global {μ : ℕ} (hμ : Odd μ) {k : ℝ} (hk : 0 < k)
    (hbot : decayingSingPoint μ k = ⊥) (hpos : ∀ x : ℝ, 0 < decayingSol μ k x) :
    ∀ x : ℝ, deriv (decayingSol μ k) x < 0 := by
  let y := decayingSol μ k
  have hy_sol := isRealPainleveIIMu_decayingSol_of_eq_bot μ hbot
  rw [isRealPainleveIIMu_iff] at hy_sol
  have hcd_dy := (contDiffOn_univ.mpr hy_sol.1).deriv_of_isOpen isOpen_univ (m := 1) (by norm_num)
  have hdy_cont : Continuous (deriv y) := contDiffOn_univ.mp hcd_dy |>.continuous
  have hy_cont : Continuous y := hy_sol.1.continuous
  have hd1 : ∀ t : ℝ, HasDerivAt y (deriv y t) t := fun t ↦
    (hy_sol.1.differentiable (by decide) t).hasDerivAt
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv y) (2 * y t ^ 3 + t ^ μ * y t) t := fun t ↦
    (hy_sol.2 t ▸ ((contDiffOn_univ.mp hcd_dy).differentiable (by decide) t).hasDerivAt)
  have huniv : decayingDomain μ k = Set.univ := decayingDomain_eq_univ_iff.mpr hbot
  have hpos_right : ∀ t > (0 : ℝ), deriv y t < 0 := fun t ht ↦
    deriv_decayingSol_neg_of_pos μ hk (huniv ▸ Set.mem_univ t) ht
  let W : ℝ → ℝ := fun t ↦ 2 * y t ^ 2 + t ^ μ
  intro x
  by_contra! hx_nn
  let Z : Set ℝ := {t : ℝ | 0 ≤ deriv y t}
  have hZ_ne : Z.Nonempty := ⟨x, hx_nn⟩
  have hZ_bdd : BddAbove Z := ⟨0, fun t ht ↦ le_of_not_gt fun ht0 ↦
    absurd (hpos_right t ht0) (not_lt.mpr ht)⟩
  have hZ_closed : IsClosed Z := isClosed_Ici.preimage hdy_cont
  set x₀ : ℝ := sSup Z
  have hx₀_mem : x₀ ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
  have hx₀_le0 : x₀ ≤ 0 := csSup_le hZ_ne fun t ht ↦ le_of_not_gt fun ht0 ↦
    absurd (hpos_right t ht0) (not_lt.mpr ht)
  have hneg_right : ∀ t > x₀, deriv y t < 0 := fun t ht ↦
    lt_of_not_ge fun hnn ↦ absurd (le_csSup hZ_bdd hnn) (not_le.mpr ht)
  have hdx₀_eq0 : deriv y x₀ = 0 := by
    refine le_antisymm ?_ hx₀_mem
    exact le_of_tendsto ((hdy_cont.tendsto x₀).mono_left (nhdsWithin_le_nhds (s := Set.Ioi x₀)))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hneg_right t ht).le)
  have hddx₀_nonpos : deriv (deriv y) x₀ ≤ 0 := by
    rw [(hd2 x₀).deriv]
    exact deriv_nonpos_of_le_right (lt_add_one x₀) (hd2 x₀)
      fun t ht ↦ hdx₀_eq0 ▸ (hneg_right t ht.1).le
  have hWx₀_nonpos : W x₀ ≤ 0 := by
    have h1 : deriv (deriv y) x₀ = W x₀ * y x₀ := by
      rw [(hd2 x₀).deriv]; dsimp [W]; ring
    rw [h1] at hddx₀_nonpos
    exact nonpos_of_mul_nonpos_left hddx₀_nonpos (hpos x₀)
  have hx₀_lt0 : x₀ < 0 := by
    refine lt_of_le_of_ne hx₀_le0 fun heq ↦ ?_
    have hW0 : 0 < W 0 := by
      dsimp [W]; rw [zero_pow hμ.pos.ne', add_zero]
      exact mul_pos zero_lt_two (pow_pos (hpos 0) 2)
    rw [heq] at hWx₀_nonpos; linarith
  have hW_deriv : HasDerivAt W ((μ : ℝ) * x₀ ^ (μ - 1)) x₀ := by
    have hsq : HasDerivAt (fun t ↦ y t ^ 2) (2 * y x₀ * deriv y x₀) x₀ := by
      change HasDerivAt ((fun z : ℝ ↦ z ^ 2) ∘ y) (2 * y x₀ * deriv y x₀) x₀
      exact ((hasDerivAt_pow 2 (y x₀)).comp x₀ (hd1 x₀)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t ↦ 2 * y t ^ 2) (4 * y x₀ * deriv y x₀) x₀ :=
      (hsq.const_mul 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ μ) ((μ : ℝ) * x₀ ^ (μ - 1)) x₀ := hasDerivAt_pow μ x₀
    refine (h1.add h2).congr_deriv ?_
    rw [hdx₀_eq0]; ring
  have hW_deriv_pos : 0 < (μ : ℝ) * x₀ ^ (μ - 1) := by
    obtain ⟨m, rfl⟩ := hμ
    rw [Nat.add_sub_cancel]
    have hpow_pos : 0 < x₀ ^ (2 * m) := by
      rw [pow_mul]
      exact pow_pos (sq_pos_of_ne_zero hx₀_lt0.ne) m
    have hcast_pos : (0 : ℝ) < (2 * m + 1 : ℕ) := by positivity
    exact mul_pos hcast_pos hpow_pos
  have hev_W_neg : ∀ᶠ t in 𝓝[<] x₀, W t < 0 :=
    eventually_neg_left_of_hasDerivAt_pos hW_deriv hWx₀_nonpos hW_deriv_pos
  obtain ⟨δ, hδ_pos, hδ_W⟩ := Metric.mem_nhdsWithin_iff.mp hev_W_neg
  set c : ℝ := x₀ - δ / 2
  have hc_lt : c < x₀ := by dsimp [c]; linarith
  have hdd_on_c : ∀ t ∈ Set.Ico c x₀, deriv (deriv y) t < 0 := fun t ht ↦ by
    have hW_t : W t < 0 := hδ_W ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      dsimp [c] at ht; linarith [ht.1], ht.2⟩
    rw [(hd2 t).deriv, show 2 * y t ^ 3 + t ^ μ * y t = W t * y t by dsimp [W]; ring]
    exact mul_neg_of_neg_of_pos hW_t (hpos t)
  have hdy_anti_c : StrictAntiOn (deriv y) (Set.Icc c x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc c x₀) hdy_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact hdd_on_c t (Set.Ioo_subset_Ico_self ht)
  have hdy_pos_c : ∀ t ∈ Set.Ico c x₀, 0 < deriv y t := fun t ht ↦ by
    have := hdy_anti_c ⟨ht.1, ht.2.le⟩ ⟨hc_lt.le, le_rfl⟩ ht.2
    linarith [hdx₀_eq0]
  have hdy_pos_all : ∀ t < x₀, 0 < deriv y t := fun t ht ↦ by
    by_contra! hle
    have htc : t < c := lt_of_not_ge fun hct ↦ absurd (hdy_pos_c t ⟨hct, ht⟩) (not_lt.mpr hle)
    let S_bad : Set ℝ := {s ∈ Set.Icc t c | deriv y s ≤ 0}
    have hS_ne : S_bad.Nonempty := ⟨t, ⟨le_rfl, htc.le⟩, hle⟩
    have hS_bdd : BddAbove S_bad := ⟨c, fun _ hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S_bad :=
      isClosed_Icc.inter (isClosed_Iic.preimage hdy_cont)
    set t₁ : ℝ := sSup S_bad
    have ht₁_mem : t₁ ∈ S_bad := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₁_lt_c : t₁ < c := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by
      have h1 := ht₁_mem.2; rw [heq] at h1
      linarith [hdy_pos_c c ⟨le_rfl, hc_lt⟩]
    have hpos_Ioc : ∀ s ∈ Set.Ioc t₁ c, 0 < deriv y s := fun s hs ↦ by
      by_contra! hsle
      exact absurd (le_csSup hS_bdd ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, hsle⟩) (not_le.mpr hs.1)
    have hpos_t₁_x₀ : ∀ s ∈ Set.Ioo t₁ x₀, 0 < deriv y s := fun s hs ↦ by
      rcases le_or_gt s c with hsc | hcs
      · exact hpos_Ioc s ⟨hs.1, hsc⟩
      · exact hdy_pos_c s ⟨hcs.le, hs.2⟩
    have hy_mono : StrictMonoOn y (Set.Icc t₁ x₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc t₁ x₀) hy_cont.continuousOn fun s hs ↦ ?_
      rw [interior_Icc] at hs
      exact hpos_t₁_x₀ s hs
    have hy_lt : y t₁ < y x₀ :=
      hy_mono ⟨le_rfl, (ht₁_lt_c.trans hc_lt).le⟩ ⟨(ht₁_lt_c.trans hc_lt).le, le_rfl⟩
        (ht₁_lt_c.trans hc_lt)
    have hpow_lt : t₁ ^ μ < x₀ ^ μ := hμ.strictMono_pow (ht₁_lt_c.trans hc_lt)
    have hW_t₁ : W t₁ < 0 := by
      have hsq : y t₁ ^ 2 < y x₀ ^ 2 :=
        pow_lt_pow_left₀ hy_lt (hpos t₁).le (by norm_num)
      dsimp [W] at hWx₀_nonpos ⊢; linarith
    have hdd_t₁_neg : 2 * y t₁ ^ 3 + t₁ ^ μ * y t₁ < 0 := by
      rw [show 2 * y t₁ ^ 3 + t₁ ^ μ * y t₁ = W t₁ * y t₁ by dsimp [W]; ring]
      exact mul_neg_of_neg_of_pos hW_t₁ (hpos t₁)
    have hev_neg := eventually_neg_right_of_hasDerivAt_neg (hd2 t₁) ht₁_mem.2 hdd_t₁_neg
    obtain ⟨s, ⟨hs_neg, hs_lt_c⟩, hs_gt⟩ :=
      ((hev_neg.and (nhdsWithin_le_nhds
        (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr ht₁_lt_c)))).and
        self_mem_nhdsWithin).exists
    exact absurd (hpos_Ioc s ⟨hs_gt, hs_lt_c.le⟩) (not_lt.mpr hs_neg.le)
  have hy_mono_all : StrictMonoOn y (Set.Iic x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic x₀) hy_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Iic] at ht
    exact hdy_pos_all t ht
  have hdd_all : ∀ t < x₀, deriv (deriv y) t < 0 := fun t ht ↦ by
    have hy_lt : y t < y x₀ := hy_mono_all ht.le le_rfl ht
    have hsq : y t ^ 2 < y x₀ ^ 2 := pow_lt_pow_left₀ hy_lt (hpos t).le (by norm_num)
    have hpow_lt : t ^ μ < x₀ ^ μ := hμ.strictMono_pow ht
    have hW_t : W t < 0 := by dsimp [W] at hWx₀_nonpos ⊢; linarith
    rw [(hd2 t).deriv, show 2 * y t ^ 3 + t ^ μ * y t = W t * y t by dsimp [W]; ring]
    exact mul_neg_of_neg_of_pos hW_t (hpos t)
  have hdy_anti_all : AntitoneOn (deriv y) (Set.Iic c) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic c) hdy_cont.continuousOn
      (fun t _ ↦ (hd2 t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Iic] at ht
    exact (hdd_all t (lt_trans ht hc_lt)).le
  have hdc_pos : 0 < deriv y c := hdy_pos_c c ⟨le_rfl, hc_lt⟩
  set t_blow : ℝ := c - (y c + 1) / deriv y c
  have ht_blow_lt : t_blow < c := by
    dsimp [t_blow]
    linarith [div_pos (by linarith [hpos c] : 0 < y c + 1) hdc_pos]
  obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope y ht_blow_lt hy_cont.continuousOn
    fun t _ ↦ (hd1 t).differentiableAt.differentiableWithinAt
  have hslope_ge : deriv y c ≤ (y c - y t_blow) / (c - t_blow) := by
    rw [← hmvt]
    exact hdy_anti_all hξ.2.le le_rfl hξ.2.le
  have hdiff : deriv y c * (c - t_blow) ≤ y c - y t_blow :=
    (le_div_iff₀ (sub_pos.mpr ht_blow_lt)).mp hslope_ge
  have hval : deriv y c * (c - t_blow) = y c + 1 := by
    dsimp [t_blow]; field_simp [hdc_pos.ne']; ring
  linarith [hpos t_blow]

/-- Global strict antitone monotonicity of $y_{k^*}$ on $\mathbb{R}$. -/
theorem strictAnti_decayingSol_of_pos_global {μ : ℕ} (hμ : Odd μ) {k : ℝ} (hk : 0 < k)
    (hbot : decayingSingPoint μ k = ⊥) (hpos : ∀ x : ℝ, 0 < decayingSol μ k x) :
    StrictAnti (decayingSol μ k) :=
  strictAnti_of_deriv_neg (strictAnti_decayingSol_of_nonneg_global hμ hk hbot hpos)

end Papers.arxiv_2209_01523
