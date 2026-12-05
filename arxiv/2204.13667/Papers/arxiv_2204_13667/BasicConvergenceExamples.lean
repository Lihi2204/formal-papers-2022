module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, "On weak convergence of
   quasi-infinitely divisible laws", arXiv:2204.13667 (v1), https://arxiv.org/abs/2204.13667,
   DOI: https://doi.org/10.2140/pjm.2023.322.341. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_13667.StieltjesIntegral

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Basic Convergence Equivalences and Section 2 Counterexamples

Equivalence between weak convergence $F_n \xrightarrow{w} F$ and basic convergence
$F_n \Rightarrow F$ for cumulative distribution functions and monotone functions in $\mathbf{V}$,
together with Examples 1–4 of Section 2 in `arXiv:2204.13667v1`.

## Main declarations

* `Papers.arxiv_2204_13667.tendsto_iSup_tail_of_increment_tendsto`,
  `Papers.arxiv_2204_13667.weaklyConvergesBV_iff_convergesBasically_of_isCdf`.
* `Papers.arxiv_2204_13667.example1G`, `Papers.arxiv_2204_13667.example2G`,
  `Papers.arxiv_2204_13667.example3G`, `Papers.arxiv_2204_13667.example4GLiteral`,
  `Papers.arxiv_2204_13667.example4G`.

## Source correspondence

* `arXiv:2204.13667v1`, Section 2 (`\label{conc_Fnk}`, `main.tex` lines
  158–219): `tendsto_iSup_tail_of_increment_tendsto`,
  `weaklyConvergesBV_iff_convergesBasically_of_isCdf`,
  `weaklyConvergesBV_iff_convergesBasically_and_tendsto_limAtTop_of_monotone`, `example1G`,
  `example2G`, `example2TestFun`, `not_tendsto_vague_example2G`, `example3G`, `example4GLiteral`,
  `example4G`, `fourierStieltjes_example4G_of_ne_zero`, `ae_tendsto_fourierStieltjes_example4G`.

## Formalization Notes

* `arXiv:2204.13667v1`, Section 2, Example 4 (`main.tex` line 208): writing $G_n(x) = 1$ for $x > n$
  (`example4GLiteral`) drops from $2$ at $x = n$ to $1$ (`limAtTop = 1`, `totalVariationReal = 3`);
  setting $G_n(x) = 2$ for $x > n$ (`example4G`) restores monotonicity, continuity, and `= 2`.
-/

public section

namespace Papers.arxiv_2204_13667

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Equivalence of weak and basic convergence for CDFs and monotone functions in $\mathbf{V}$ -/

section BasicVsWeak

private lemma exists_gt_avoidSymm {D : Set ℝ} (hD : D.Countable) (R : ℝ) :
    ∃ r : ℝ, R < r ∧ r ∉ D ∧ -r ∉ D := by
  obtain ⟨r, hrI, hrD⟩ := (Countable.dense_compl ℝ (hD.union (hD.image Neg.neg)))
    |>.inter_open_nonempty (Ioi R) isOpen_Ioi ⟨R + 1, mem_Ioi.mpr (by linarith)⟩
  exact ⟨r, hrI, fun h ↦ hrD (Or.inl h), fun h ↦ hrD (Or.inr ⟨-r, h, neg_neg r⟩)⟩
private lemma tendsto_cdf_tail_zero {F : ℝ → ℝ} (hF : IsCdf F) :
    Tendsto (fun r ↦ 1 - F r + F (-r)) atTop (nhds 0) := by
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hF.tendsto_atTop).add
    (hF.tendsto_atBot.comp tendsto_neg_atTop_atBot)
private lemma bddAbove_tail {F_seq : ℕ → ℝ → ℝ} (hFn : ∀ k, IsCdf (F_seq k)) (r : ℝ) :
    BddAbove (range fun k ↦ 1 - F_seq k r + F_seq k (-r)) :=
  ⟨2, by rintro _ ⟨k, rfl⟩; linarith [(hFn k).nonneg r, (hFn k).le_one (-r)]⟩

/-- Uniform tail decay `\sup_k (1 - F_k(r) + F_k(-r)) → 0` as `r → +∞`. -/
theorem tendsto_iSup_tail_of_increment_tendsto {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {D : Set ℝ}
    (hFn : ∀ k, IsCdf (F_seq k)) (hF : IsCdf F) (hD : D.Countable) (hinc : ∀ x₁ ∉ D, ∀ x₂ ∉ D,
      Filter.Tendsto (fun k ↦ F_seq k x₂ - F_seq k x₁) Filter.atTop (nhds (F x₂ - F x₁))) :
    Filter.Tendsto (fun r ↦ ⨆ k : ℕ, (1 - F_seq k r + F_seq k (-r))) Filter.atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun r ↦ hb.trans_le (le_ciSup_of_le
    (bddAbove_tail hFn r) 0 (by linarith [(hFn 0).le_one r, (hFn 0).nonneg (-r)])), fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((tendsto_cdf_tail_zero hF).eventually (Iio_mem_nhds hε2))
  obtain ⟨r₁, hr₁R₀, hr₁D, hnr₁D⟩ := exists_gt_avoidSymm hD R₀
  obtain ⟨K, hK⟩ := eventually_atTop.mp (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (hinc (-r₁) hnr₁D r₁ hr₁D)).eventually
    (Iio_mem_nhds (by linarith [mem_Iio.mp (hR₀ r₁ hr₁R₀.le)] : 1 - (F r₁ - F (-r₁)) < ε / 2)))
  filter_upwards [eventually_ge_atTop r₁, (Filter.eventually_all_finset (Finset.range K)).mpr
    fun k _ ↦ (tendsto_cdf_tail_zero (hFn k)).eventually (Iio_mem_nhds hε2)] with r hr₁ hrfin
  refine (ciSup_le fun k ↦ ?_).trans_lt (half_lt_self hε)
  by_cases hk : k < K
  · exact (hrfin k (Finset.mem_range.mpr hk)).le
  · linarith [mem_Iio.mp (hK k (Nat.le_of_not_lt hk)), (hFn k).monotone hr₁,
      (hFn k).monotone (neg_le_neg hr₁)]

/-- Equivalence of weak and basic convergence for CDFs. -/
theorem weaklyConvergesBV_iff_convergesBasically_of_isCdf {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hFn : ∀ n, IsCdf (F_seq n)) (hF : IsCdf F) :
    WeaklyConvergesBV F_seq F ↔ ConvergesBasically F_seq F := by
  refine ⟨fun hw ↦ ?_, fun hb ↦ weaklyConvergesBV_of_subseq_of_subseq hFn hF fun φ hφ ↦ ?_⟩
  · have hpt := (weaklyConvergesBV_iff_forall_continuousAt_tendsto hFn hF).mp hw
    exact (convergesBasically_def F_seq F).mpr ⟨fun n ↦ isRightContBVZeroAtBot_of_isCdf (hFn n),
      isRightContBVZeroAtBot_of_isCdf hF, fun φ hφ ↦ ⟨id, strictMono_id, {x | ¬ ContinuousAt F x},
        hF.monotone.countable_not_continuousAt, fun x₁ hx₁ x₂ hx₂ ↦
          ((hpt x₂ (not_not.mp hx₂)).sub (hpt x₁ (not_not.mp hx₁))).comp hφ.tendsto_atTop⟩⟩
  · obtain ⟨ψ, hψ, D, hD, hinc⟩ := ((convergesBasically_def F_seq F).mp hb).2.2 φ hφ
    refine ⟨ψ, hψ, weaklyConvergesBV_of_tendsto_on_dense (fun k ↦ hFn (φ (ψ k))) hF
      (Countable.dense_compl ℝ hD) fun x hx ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((tendsto_iSup_tail_of_increment_tendsto
      (fun k ↦ hFn (φ (ψ k))) hF hD hinc).eventually (Iio_mem_nhds hε3))
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
      ((hF.tendsto_atBot.comp tendsto_neg_atTop_atBot).eventually (Iio_mem_nhds hε3))
    obtain ⟨r, hrR, _, hnrD⟩ := exists_gt_avoidSymm hD (max R₁ R₂)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hinc (-r) hnrD x hx) (ε / 3) hε3
    refine ⟨K, fun k hk ↦ ?_⟩
    have hinc_k := hK k hk; rw [Real.dist_eq, abs_lt] at hinc_k ⊢
    have hFk : F_seq (φ (ψ k)) (-r) < ε / 3 := (le_ciSup_of_le (bddAbove_tail
      (fun j ↦ hFn (φ (ψ j))) r) k (by linarith [(hFn (φ (ψ k))).le_one r])).trans_lt
      (hR₁ r ((le_max_left R₁ R₂).trans hrR.le))
    have hFr : F (-r) < ε / 3 := hR₂ r ((le_max_right R₁ R₂).trans hrR.le)
    constructor <;> linarith [(hFn (φ (ψ k))).nonneg (-r), hF.nonneg (-r)]

private lemma isCdf_normMonotone {G : ℝ → ℝ} (hG : IsRightContBVZeroAtBot G) (hmono : Monotone G) :
    IsCdf (fun x ↦ (limAtTop G + 1)⁻¹ * G x + (limAtTop G + 1)⁻¹ * stepCdf 0 x) := by
  have hc : 0 < limAtTop G + 1 := by linarith [limAtTop_nonneg_of_monotone hG hmono]
  have hs := isCdf_stepCdf 0
  rw [show (fun x ↦ (limAtTop G + 1)⁻¹ * G x + (limAtTop G + 1)⁻¹ * stepCdf 0 x) =
    fun x ↦ (limAtTop G + 1)⁻¹ * (G x + stepCdf 0 x) from funext fun _ ↦ by ring]
  exact isCdf_iff.mpr ⟨fun _ _ hxy ↦ mul_le_mul_of_nonneg_left
    (add_le_add (hmono hxy) (hs.monotone hxy)) (inv_nonneg.mpr hc.le), fun x ↦
    continuousWithinAt_const.mul ((hG.right_continuous x).add (hs.continuousWithinAt_Ici x)),
    by simpa using (hG.tendsto_atBot.add hs.tendsto_atBot).const_mul (limAtTop G + 1)⁻¹,
    by simpa [inv_mul_cancel₀ hc.ne'] using
      (hG.tendsto_limAtTop.add hs.tendsto_atTop).const_mul (limAtTop G + 1)⁻¹⟩
private lemma weaklyConvergesBV_affine {A_seq : ℕ → ℝ → ℝ} {A : ℝ → ℝ} {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (hw : WeaklyConvergesBV A_seq A) (ha : Tendsto a atTop (nhds a₀))
    (hb : Tendsto b atTop (nhds b₀)) : WeaklyConvergesBV
      (fun n x ↦ a n * A_seq n x + b n * stepCdf 0 x) (fun x ↦ a₀ * A x + b₀ * stepCdf 0 x) := by
  have hs := isRightContBVZeroAtBot_stepCdf 0
  obtain ⟨hAn, hA, hw'⟩ := (weaklyConvergesBV_def A_seq A).mp hw
  refine (weaklyConvergesBV_def _ _).mpr ⟨fun n ↦ ((hAn n).const_mul _).add (hs.const_mul _),
    (hA.const_mul _).add (hs.const_mul _), fun h hhc hhb ↦ ?_⟩
  have hi (W : ℝ → ℝ) := integrable_signedStieltjesMeasure_of_continuous_bounded W hhc hhb
  have hid {W : ℝ → ℝ} (hW : IsRightContBVZeroAtBot W) (u v : ℝ) :
      stieltjesIntegralReal (fun x ↦ u * W x + v * stepCdf 0 x) h =
        u * stieltjesIntegralReal W h + v * stieltjesIntegralReal (stepCdf 0) h := by
    change stieltjesIntegralReal ((fun x ↦ u * W x) + fun x ↦ v * stepCdf 0 x) h = _
    rw [stieltjesIntegralReal_add_left (hW.const_mul u) (hs.const_mul v) (hi _) (hi _),
      stieltjesIntegralReal_const_mul_left hW u (hi _),
      stieltjesIntegralReal_const_mul_left hs v (hi _)]
  simp only [hid (hAn _), hid hA]; exact (ha.mul (hw' h hhc hhb)).add (hb.mul tendsto_const_nhds)
private lemma convergesBasically_affine {A_seq : ℕ → ℝ → ℝ} {A : ℝ → ℝ} {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (hc : ConvergesBasically A_seq A) (ha : Tendsto a atTop (nhds a₀))
    (hb : Tendsto b atTop (nhds b₀)) : ConvergesBasically
      (fun n x ↦ a n * A_seq n x + b n * stepCdf 0 x) (fun x ↦ a₀ * A x + b₀ * stepCdf 0 x) := by
  have hs := isRightContBVZeroAtBot_stepCdf 0
  obtain ⟨hAn, hA, hc'⟩ := (convergesBasically_def A_seq A).mp hc
  refine (convergesBasically_def _ _).mpr ⟨fun n ↦ ((hAn n).const_mul _).add (hs.const_mul _),
    (hA.const_mul _).add (hs.const_mul _), fun φ hφ ↦ ?_⟩
  obtain ⟨ψ, hψ, D, hD, hinc⟩ := hc' φ hφ; refine ⟨ψ, hψ, D, hD, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have h := ((ha.comp (hφ.comp hψ).tendsto_atTop).mul (hinc x₁ hx₁ x₂ hx₂)).add
    ((hb.comp (hφ.comp hψ).tendsto_atTop).mul
      (tendsto_const_nhds (x := stepCdf 0 x₂ - stepCdf 0 x₁)))
  rw [show a₀ * (A x₂ - A x₁) + b₀ * (stepCdf 0 x₂ - stepCdf 0 x₁) =
    (a₀ * A x₂ + b₀ * stepCdf 0 x₂) - (a₀ * A x₁ + b₀ * stepCdf 0 x₁) by ring] at h
  exact h.congr fun _ ↦ by dsimp only [Function.comp_def]; ring

/-- Equivalence of weak convergence and basic plus `limAtTop` convergence for monotone functions
in $\mathbf{V}$. -/
theorem weaklyConvergesBV_iff_convergesBasically_and_tendsto_limAtTop_of_monotone
    {F_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hFn : ∀ n, IsRightContBVZeroAtBot (F_seq n))
    (hFn_mono : ∀ n, Monotone (F_seq n)) (hF : IsRightContBVZeroAtBot F) (hF_mono : Monotone F) :
    WeaklyConvergesBV F_seq F ↔ ConvergesBasically F_seq F ∧
      Filter.Tendsto (fun n ↦ limAtTop (F_seq n)) Filter.atTop (nhds (limAtTop F)) := by
  let c : ℕ → ℝ := fun n ↦ limAtTop (F_seq n) + 1; let c₀ : ℝ := limAtTop F + 1
  have hc_pos (n : ℕ) : 0 < c n := by linarith [limAtTop_nonneg_of_monotone (hFn n) (hFn_mono n)]
  have hc₀_pos : 0 < c₀ := by linarith [limAtTop_nonneg_of_monotone hF hF_mono]
  let H_seq : ℕ → ℝ → ℝ := fun n x ↦ (c n)⁻¹ * F_seq n x + (c n)⁻¹ * stepCdf 0 x
  let H : ℝ → ℝ := fun x ↦ c₀⁻¹ * F x + c₀⁻¹ * stepCdf 0 x
  have hiff := weaklyConvergesBV_iff_convergesBasically_of_isCdf (F_seq := H_seq) (F := H)
    (fun n ↦ isCdf_normMonotone (hFn n) (hFn_mono n)) (isCdf_normMonotone hF hF_mono)
  have hF_eq : F_seq = fun n x ↦ c n * H_seq n x + (-1 : ℝ) * stepCdf 0 x := funext fun n ↦
    funext fun _ ↦ by dsimp only [H_seq]; field_simp [(hc_pos n).ne']; ring
  have hF₀_eq : F = fun x ↦ c₀ * H x + (-1 : ℝ) * stepCdf 0 x :=
    funext fun _ ↦ by dsimp only [H]; field_simp [hc₀_pos.ne']; ring
  refine ⟨fun hw ↦ ?_, fun ⟨hb, hlim⟩ ↦ ?_⟩
  · have hlim := hw.tendsto_limAtTop; have hc_inv := (hlim.add tendsto_const_nhds).inv₀ hc₀_pos.ne'
    refine ⟨?_, hlim⟩; rw [hF_eq, hF₀_eq]
    exact convergesBasically_affine (hiff.mp (weaklyConvergesBV_affine hw hc_inv hc_inv))
      (hlim.add tendsto_const_nhds) tendsto_const_nhds
  · have hc_inv := (hlim.add tendsto_const_nhds).inv₀ hc₀_pos.ne'
    rw [hF_eq, hF₀_eq]
    exact weaklyConvergesBV_affine (hiff.mpr (convergesBasically_affine hb hc_inv hc_inv))
      (hlim.add tendsto_const_nhds) tendsto_const_nhds

end BasicVsWeak

/-! ### Shared helpers for Section 2 counterexamples -/

private lemma tendsto_natCast_add_one_atTop : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
private lemma isBounded_range_of_norm_le {h : ℝ → ℝ} (C : ℝ) (hC : ∀ x, ‖h x‖ ≤ C) :
    Bornology.IsBounded (range h) :=
  Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mpr ⟨C, by
    rintro _ ⟨x, rfl⟩; simpa using hC x⟩
private lemma convergesBasically_of_tendsto_compl {G_seq : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {D : Set ℝ}
    (hGn : ∀ n, IsRightContBVZeroAtBot (G_seq n)) (hG : IsRightContBVZeroAtBot G) (hD : D.Countable)
    (hlim : ∀ x₁ ∉ D, ∀ x₂ ∉ D, Tendsto (fun n ↦ G_seq n x₂ - G_seq n x₁) atTop
      (nhds (G x₂ - G x₁))) : ConvergesBasically G_seq G :=
  (convergesBasically_def G_seq G).mpr ⟨hGn, hG, fun _ hφ ↦ ⟨id, strictMono_id, D, hD,
    fun x₁ hx₁ x₂ hx₂ ↦ (hlim x₁ hx₁ x₂ hx₂).comp hφ.tendsto_atTop⟩⟩
private lemma stieltjesIntegralReal_const_mul_stepCdf_sub {a b c : ℝ} {h : ℝ → ℝ}
    (hhc : Continuous h) (hhb : Bornology.IsBounded (range h)) :
    stieltjesIntegralReal (fun x ↦ c * stepCdf a x - c * stepCdf b x) h = c * h a - c * h b := by
  have hi (W : ℝ → ℝ) := integrable_signedStieltjesMeasure_of_continuous_bounded W hhc hhb
  change stieltjesIntegralReal ((fun x ↦ c * stepCdf a x) - (fun x ↦ c * stepCdf b x)) h = _
  rw [stieltjesIntegralReal_sub_left ((isRightContBVZeroAtBot_stepCdf a).const_mul c)
      ((isRightContBVZeroAtBot_stepCdf b).const_mul c) (hi _) (hi _),
    stieltjesIntegralReal_const_mul_left (isRightContBVZeroAtBot_stepCdf a) c (hi _),
    stieltjesIntegralReal_const_mul_left (isRightContBVZeroAtBot_stepCdf b) c (hi _),
    stieltjesIntegralReal_stepCdf hhc.measurable, stieltjesIntegralReal_stepCdf hhc.measurable]
private lemma eVariationOn_univ_le_of_monotone {g : ℝ → ℝ} (hg : Monotone g) {a b : ℝ}
    (ha : ∀ x, a ≤ g x) (hb : ∀ x, g x ≤ b) : eVariationOn g univ ≤ ENNReal.ofReal (b - a) := by
  refine iSup_le fun ⟨m, u, hu, _⟩ ↦ ?_
  have hterm (i : ℕ) : edist (g (u (i + 1))) (g (u i)) =
      ENNReal.ofReal (g (u (i + 1)) - g (u i)) := by
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hg (hu (Nat.le_succ i))))]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    sub_nonneg.mpr (hg (hu (Nat.le_succ i))), Finset.sum_range_sub (fun i ↦ g (u i))]
  exact ENNReal.ofReal_le_ofReal (by linarith [ha (u 0), hb (u m)])
private lemma totalVariationReal_eq_of_monotone_sub {f g₁ g₂ : ℝ → ℝ} {b₁ b₂ : ℝ}
    (hf : f = g₁ - g₂) (hg₁ : Monotone g₁) (h0₁ : ∀ x, 0 ≤ g₁ x) (hb₁ : ∀ x, g₁ x ≤ b₁)
    (hg₂ : Monotone g₂) (h0₂ : ∀ x, 0 ≤ g₂ x) (hb₂ : ∀ x, g₂ x ≤ b₂)
    {x₀ x₁ x₂ : ℝ} (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂)
    (hsum : |f x₁ - f x₀| + |f x₂ - f x₁| = b₁ + b₂) : totalVariationReal f = b₁ + b₂ := by
  have hb₁0 : 0 ≤ b₁ := (h0₁ 0).trans (hb₁ 0); have hb₂0 : 0 ≤ b₂ := (h0₂ 0).trans (hb₂ 0)
  have hup : eVariationOn f univ ≤ ENNReal.ofReal (b₁ + b₂) := by
    rw [hf]; refine eVariationOn.sub_le.trans ((add_le_add
      (eVariationOn_univ_le_of_monotone hg₁ h0₁ hb₁)
      (eVariationOn_univ_le_of_monotone hg₂ h0₂ hb₂)).trans_eq ?_)
    rw [sub_zero, sub_zero, ENNReal.ofReal_add hb₁0 hb₂0]
  let u : ℕ → ℝ := fun i ↦ if i = 0 then x₀ else if i = 1 then x₁ else x₂
  have hu : Monotone u := fun i j hij ↦ by dsimp only [u]; split_ifs <;> first | omega | linarith
  have hlo : ENNReal.ofReal (b₁ + b₂) ≤ eVariationOn f univ := by
    refine (?_ : ENNReal.ofReal (b₁ + b₂) ≤
        ∑ i ∈ Finset.range 2, edist (f (u (i + 1))) (f (u i))).trans
      (eVariationOn.sum_le (f := f) (s := univ) (n := 2) hu fun _ ↦ mem_univ _)
    rw [Finset.sum_range_succ, Finset.sum_range_one, ← hsum]
    change ENNReal.ofReal _ ≤ edist (f x₁) (f x₀) + edist (f x₂) (f x₁)
    rw [edist_dist, Real.dist_eq, edist_dist, Real.dist_eq,
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  rw [totalVariationReal_def, le_antisymm hup hlo, ENNReal.toReal_ofReal (add_nonneg hb₁0 hb₂0)]
private lemma totalVariationReal_const_mul_stepCdf_sub {a b c : ℝ} (hab : a < b) (hc : 0 ≤ c) :
    totalVariationReal (fun x ↦ c * stepCdf a x - c * stepCdf b x) = 2 * c := by
  rw [two_mul]; refine totalVariationReal_eq_of_monotone_sub rfl
    (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left ((isCdf_stepCdf a).monotone hxy) hc)
    (fun x ↦ mul_nonneg hc ((isCdf_stepCdf a).nonneg x))
    (fun x ↦ mul_le_of_le_one_right hc ((isCdf_stepCdf a).le_one x))
    (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left ((isCdf_stepCdf b).monotone hxy) hc)
    (fun x ↦ mul_nonneg hc ((isCdf_stepCdf b).nonneg x))
    (fun x ↦ mul_le_of_le_one_right hc ((isCdf_stepCdf b).le_one x))
    (x₀ := a - 1) (x₁ := a) (x₂ := b) (by linarith) hab.le (by
      simp [stepCdf_of_lt (by linarith : a - 1 < b), stepCdf_of_lt hab, stepCdf_of_le hab.le,
        abs_of_nonneg hc])
private lemma not_exists_tendsto_of_freq {u : ℕ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (ha : ∃ᶠ n in atTop, u n = a) (hb : ∃ᶠ n in atTop, u n = b) :
    ¬ ∃ L : ℝ, Tendsto u atTop (nhds L) := fun ⟨_, hL⟩ ↦
  hab ((tendsto_nhds_unique_of_frequently_eq hL tendsto_const_nhds ha).symm.trans
    (tendsto_nhds_unique_of_frequently_eq hL tendsto_const_nhds hb))

/-! ### Example 1: Escaping dipole sequence (`main.tex` lines 170–175) -/

/-- Sequence `G_n(x) = 1_{n+1}(x) - 1_{n+2}(x)`. -/
noncomputable def example1G (n : ℕ) (x : ℝ) : ℝ := stepCdf (n + 1 : ℝ) x - stepCdf (n + 2 : ℝ) x
/-- Membership of `example1G n` in `IsRightContBVZeroAtBot`. -/
theorem isRightContBVZeroAtBot_example1G (n : ℕ) : IsRightContBVZeroAtBot (example1G n) :=
  (isRightContBVZeroAtBot_stepCdf _).sub (isRightContBVZeroAtBot_stepCdf _)
/-- Pointwise convergence `example1G n x → 0` for every `x : ℝ`. -/
theorem tendsto_example1G_pointwise (x : ℝ) :
    Filter.Tendsto (fun n ↦ example1G n x) Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop x] with n hn
  dsimp only [example1G]; rw [stepCdf_of_lt (by linarith), stepCdf_of_lt (by linarith), sub_self]
/-- Basic convergence `example1G ⇒ 0`. -/
theorem convergesBasically_example1G : ConvergesBasically example1G 0 :=
  convergesBasically_of_tendsto_compl isRightContBVZeroAtBot_example1G .zero countable_empty
    fun x₁ _ x₂ _ ↦ by
      simpa using (tendsto_example1G_pointwise x₂).sub (tendsto_example1G_pointwise x₁)
/-- Asymptotic limit `limAtTop (example1G n) = 0`. -/
theorem limAtTop_example1G (n : ℕ) : limAtTop (example1G n) = 0 := by
  change limAtTop (stepCdf (n + 1 : ℝ) - stepCdf (n + 2 : ℝ)) = 0
  rw [limAtTop_sub (isRightContBVZeroAtBot_stepCdf _).1 (isRightContBVZeroAtBot_stepCdf _).1,
    limAtTop_stepCdf, limAtTop_stepCdf, sub_self]
/-- Constant total variation `‖example1G n‖ = 2`. -/
theorem totalVariationReal_example1G (n : ℕ) : totalVariationReal (example1G n) = 2 := by
  unfold example1G; simpa only [one_mul, mul_one] using totalVariationReal_const_mul_stepCdf_sub
    (a := (n + 1 : ℝ)) (b := (n + 2 : ℝ)) (c := 1) (by linarith) zero_le_one
private lemma isBounded_cos_pi : Bornology.IsBounded (range fun x : ℝ ↦ Real.cos (Real.pi * x)) :=
  isBounded_range_of_norm_le 1 fun x ↦ by simpa using Real.abs_cos_le_one (Real.pi * x)
/-- Alternating integral `∫ cos(π x) d(example1G n)(x) = 2 * (-1)^(n+1)`. -/
theorem stieltjesIntegralReal_example1G_cos_pi (n : ℕ) :
    stieltjesIntegralReal (example1G n) (fun x ↦ Real.cos (Real.pi * x)) =
      2 * (-1 : ℝ) ^ (n + 1) := by
  have h := stieltjesIntegralReal_const_mul_stepCdf_sub (a := (n + 1 : ℝ)) (b := (n + 2 : ℝ))
    (c := 1) (h := fun x ↦ Real.cos (Real.pi * x)) (by fun_prop) isBounded_cos_pi
  unfold example1G; simp only [one_mul] at h; rw [h,
    show Real.pi * (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    show Real.pi * (n + 2 : ℝ) = ((n + 2 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_nat_mul_pi, Real.cos_nat_mul_pi, pow_succ]; ring
/-- Failure of weak convergence `¬ WeaklyConvergesBV example1G 0`. -/
theorem not_weaklyConvergesBV_example1G : ¬ WeaklyConvergesBV example1G 0 := fun hw ↦ by
  have ht := (((weaklyConvergesBV_def example1G 0).mp hw).2.2 _ (by fun_prop) isBounded_cos_pi).abs
  simp only [stieltjesIntegralReal_example1G_cos_pi, stieltjesIntegralReal_zero_left,
    abs_zero] at ht
  rw [show (fun n : ℕ ↦ |2 * (-1 : ℝ) ^ (n + 1)|) = fun _ ↦ (2 : ℝ) from funext fun _ ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]; norm_num] at ht
  linarith [tendsto_nhds_unique ht tendsto_const_nhds]

/-! ### Example 2: Unbounded total variation and failure of vague convergence -/

/-- Sequence `G_n(x) = (n+1) 1_0(x) - (n+1) 1_{1/(n+1)^2}(x)`. -/
noncomputable def example2G (n : ℕ) (x : ℝ) : ℝ :=
  (n + 1 : ℝ) * stepCdf 0 x - (n + 1 : ℝ) * stepCdf (1 / (n + 1 : ℝ) ^ 2) x
/-- Compactly supported continuous test function. -/
noncomputable def example2TestFun (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ 1 then Real.sqrt x else if x ≤ 2 then Real.sqrt (2 - x) else 0
/-- Membership of `example2G n` in `IsRightContBVZeroAtBot`. -/
theorem isRightContBVZeroAtBot_example2G (n : ℕ) : IsRightContBVZeroAtBot (example2G n) :=
  ((isRightContBVZeroAtBot_stepCdf 0).const_mul _).sub
    ((isRightContBVZeroAtBot_stepCdf _).const_mul _)
/-- Pointwise convergence `example2G n x → 0` for all `x ≠ 0`. -/
theorem tendsto_example2G_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Filter.Tendsto (fun n ↦ example2G n x) Filter.atTop (nhds 0) := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ ?_)
    dsimp only [example2G]; rw [stepCdf_of_lt hlt, stepCdf_of_lt (hlt.trans (by positivity))]; ring
  · have hinv : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_add_one_atTop)
    refine tendsto_const_nhds.congr' ?_; filter_upwards [hinv.eventually (Iio_mem_nhds hgt)] with
      n hn; dsimp only [example2G]; rw [stepCdf_of_le hgt.le, stepCdf_of_le (mem_Iio.mp hn).le]
    ring
/-- Basic convergence `example2G ⇒ 0` with exceptional set `{0}`. -/
theorem convergesBasically_example2G : ConvergesBasically example2G 0 :=
  convergesBasically_of_tendsto_compl isRightContBVZeroAtBot_example2G .zero (countable_singleton 0)
    fun x₁ hx₁ x₂ hx₂ ↦ by
      simpa using (tendsto_example2G_of_ne_zero (mem_singleton_iff.not.mp hx₂)).sub
        (tendsto_example2G_of_ne_zero (mem_singleton_iff.not.mp hx₁))
/-- Total variation `‖example2G n‖ = 2 * (n + 1)`. -/
theorem totalVariationReal_example2G (n : ℕ) :
    totalVariationReal (example2G n) = 2 * (n + 1 : ℝ) :=
  totalVariationReal_const_mul_stepCdf_sub (by positivity) (by positivity)
/-- Divergence `‖example2G n‖ → +∞` as `n → ∞`. -/
theorem tendsto_totalVariationReal_example2G_atTop :
    Filter.Tendsto (fun n ↦ totalVariationReal (example2G n)) Filter.atTop Filter.atTop := by
  simpa only [totalVariationReal_example2G] using
    Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_add_one_atTop
private lemma example2TestFun_eq_sqrt (x : ℝ) :
    example2TestFun x = Real.sqrt (max 0 (min x (2 - x))) := by
  dsimp only [example2TestFun]; split_ifs with h1 h2 h3
  · rw [min_eq_left (by linarith), max_eq_left h1.le, Real.sqrt_zero]
  · rw [min_eq_left (by linarith), max_eq_right (not_lt.mp h1)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), Real.sqrt_zero]
/-- Continuity of `example2TestFun` on `ℝ`. -/
theorem continuous_example2TestFun : Continuous example2TestFun := by
  rw [funext example2TestFun_eq_sqrt]; fun_prop
/-- Compact support of `example2TestFun`. -/
theorem hasCompactSupport_example2TestFun : HasCompactSupport example2TestFun := by
  refine HasCompactSupport.intro (K := Icc (0 : ℝ) 2) isCompact_Icc fun x hx ↦ ?_
  dsimp only [example2TestFun]; split_ifs with h1 <;>
    first | rfl | exact absurd ⟨not_lt.mp h1, by linarith⟩ hx
/-- Constant Stieltjes integral `∫ example2TestFun d(example2G n) = -1`. -/
theorem stieltjesIntegralReal_example2G_testFun (n : ℕ) :
    stieltjesIntegralReal (example2G n) example2TestFun = -1 := by
  obtain ⟨C, hC⟩ := hasCompactSupport_example2TestFun.exists_bound_of_continuous
    continuous_example2TestFun
  let a : ℝ := 1 / (n + 1 : ℝ) ^ 2
  rw [show example2G n = fun x ↦ (n + 1 : ℝ) * stepCdf 0 x - (n + 1 : ℝ) * stepCdf a x from rfl,
    stieltjesIntegralReal_const_mul_stepCdf_sub continuous_example2TestFun
      (isBounded_range_of_norm_le C hC)]
  have ha_val : example2TestFun a = 1 / (n + 1 : ℝ) := by
    dsimp only [example2TestFun]; rw [ite_eq_right (not_lt.mpr (by positivity)),
      ite_eq_left (div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))]
    dsimp only [a]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
  rw [show example2TestFun 0 = 0 by simp [example2TestFun], ha_val, mul_zero, zero_sub,
    mul_one_div_cancel (by positivity)]
/-- Refutation of vague convergence on compactly supported continuous functions for `example2G`. -/
theorem not_tendsto_vague_example2G : ¬ ∀ h : ℝ → ℝ, Continuous h → HasCompactSupport h →
    Filter.Tendsto (fun n ↦ stieltjesIntegralReal (example2G n) h) Filter.atTop
      (nhds (stieltjesIntegralReal 0 h)) := fun hv ↦ by
  have ht := hv example2TestFun continuous_example2TestFun hasCompactSupport_example2TestFun
  simp only [stieltjesIntegralReal_example2G_testFun, stieltjesIntegralReal_zero_left] at ht
  linarith [tendsto_nhds_unique ht tendsto_const_nhds]
/-- Failure of weak convergence `¬ WeaklyConvergesBV example2G 0`. -/
theorem not_weaklyConvergesBV_example2G : ¬ WeaklyConvergesBV example2G 0 := fun hw ↦
  not_tendsto_vague_example2G fun h hh_cont hh_supp ↦ by
    obtain ⟨C, hC⟩ := hh_supp.exists_bound_of_continuous hh_cont
    exact ((weaklyConvergesBV_def example2G 0).mp hw).2.2 h hh_cont
      (isBounded_range_of_norm_le C hC)
/-- Pointwise convergence `fourierStieltjes (example2G n) t → 0`. -/
theorem tendsto_fourierStieltjes_example2G (t : ℝ) :
    Filter.Tendsto (fun n ↦ fourierStieltjes (example2G n) t) Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm (a := fun n : ℕ ↦ |t| / (n + 1 : ℝ)) (fun n ↦ ?_)
    (tendsto_const_nhds.div_atTop tendsto_natCast_add_one_atTop)
  let a : ℝ := 1 / (n + 1 : ℝ) ^ 2
  have hfs : fourierStieltjes (example2G n) t =
      ((n + 1 : ℝ) : ℂ) * (1 - Complex.exp (Complex.I * ↑(t * a))) := by
    change fourierStieltjes ((fun x ↦ (n + 1 : ℝ) * stepCdf 0 x) -
      fun x ↦ (n + 1 : ℝ) * stepCdf a x) t = _
    rw [fourierStieltjes_sub ((isRightContBVZeroAtBot_stepCdf 0).const_mul _)
        ((isRightContBVZeroAtBot_stepCdf a).const_mul _),
      fourierStieltjes_const_mul (isRightContBVZeroAtBot_stepCdf 0),
      fourierStieltjes_const_mul (isRightContBVZeroAtBot_stepCdf a),
      fourierStieltjes_stepCdf, fourierStieltjes_stepCdf]; simp [Complex.ofReal_mul]; ring_nf
  have hsin : ‖(1 : ℂ) - Complex.exp (Complex.I * ↑(t * a))‖ ≤ |t * a| := by
    rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos zero_lt_two]
    linarith [Real.abs_sin_le_abs (x := t * a / 2),
      show |t * a / 2| = |t * a| / 2 from (abs_div _ _).trans (by simp)]
  rw [hfs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left hsin (by positivity)).trans_eq ?_; dsimp only [a]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (n + 1 : ℝ) ^ 2)]
  field_simp [show (n + 1 : ℝ) ≠ 0 by positivity]

/-! ### Example 3: Shifting dyadic dipole sequence (`main.tex` lines 195–204) -/

/-- Dyadic level `k_n = ⌊log_2 (n + 1)⌋`. -/
def example3Level (n : ℕ) : ℕ := Nat.log 2 (n + 1)
/-- Left endpoint `a_n = ((n + 1) - 2^{k_n}) / 2^{k_n}`. -/
noncomputable def example3Left (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) - (2 : ℝ) ^ example3Level n) / (2 : ℝ) ^ example3Level n
/-- Right endpoint `b_n = ((n + 2) - 2^{k_n}) / 2^{k_n}`. -/
noncomputable def example3Right (n : ℕ) : ℝ :=
  ((n + 2 : ℝ) - (2 : ℝ) ^ example3Level n) / (2 : ℝ) ^ example3Level n
/-- Shifting dyadic dipole `G_n(x) = 1_{a_n}(x) - 1_{b_n}(x)`. -/
noncomputable def example3G (n : ℕ) (x : ℝ) : ℝ :=
  stepCdf (example3Left n) x - stepCdf (example3Right n) x
/-- Defining dyadic bounds `2^{k_n} ≤ n + 1 < 2^{k_n + 1}`. -/
theorem pow_example3Level_bounds (n : ℕ) :
    2 ^ example3Level n ≤ n + 1 ∧ n + 1 < 2 ^ (example3Level n + 1) :=
  ⟨Nat.pow_log_le_self 2 (Nat.succ_ne_zero n), Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 1)⟩
/-- Membership of `example3G n` in `IsRightContBVZeroAtBot`. -/
theorem isRightContBVZeroAtBot_example3G (n : ℕ) : IsRightContBVZeroAtBot (example3G n) :=
  (isRightContBVZeroAtBot_stepCdf _).sub (isRightContBVZeroAtBot_stepCdf _)
private lemma example3_endpoints_props (n : ℕ) :
    example3Left n ∈ Icc (0 : ℝ) 1 ∧ example3Right n ∈ Icc (0 : ℝ) 1 ∧
      example3Right n - example3Left n = (1 / 2 : ℝ) ^ example3Level n := by
  obtain ⟨hlo, hhi⟩ := pow_example3Level_bounds n
  have hloR : (2 : ℝ) ^ example3Level n ≤ (n + 1 : ℝ) := by exact_mod_cast hlo
  have hhiR : (n + 2 : ℝ) ≤ 2 * (2 : ℝ) ^ example3Level n := by
    exact_mod_cast (show n + 2 ≤ 2 * 2 ^ example3Level n by rw [← pow_succ']; omega)
  have hp : 0 < (2 : ℝ) ^ example3Level n := by positivity
  dsimp only [example3Left, example3Right]
  refine ⟨⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩,
    ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩, ?_⟩
  rw [one_div_pow]; field_simp [hp.ne']; ring
private lemma tendsto_example3_gap :
    Tendsto (fun n ↦ example3Right n - example3Left n) atTop (nhds 0) :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).comp
    (tendsto_atTop_atTop.mpr fun K ↦
      ⟨2 ^ K, fun _ hn ↦ Nat.le_log_of_pow_le Nat.one_lt_two (by omega)⟩)).congr
    fun n ↦ ((example3_endpoints_props n).2.2).symm
/-- Weak convergence `example3G xrightarrow{w} 0`. -/
theorem weaklyConvergesBV_example3G : WeaklyConvergesBV example3G 0 := by
  refine (weaklyConvergesBV_def example3G 0).mpr
    ⟨isRightContBVZeroAtBot_example3G, .zero, fun h hh_cont hh_bdd ↦ ?_⟩
  have hint (n : ℕ) : stieltjesIntegralReal (example3G n) h =
      h (example3Left n) - h (example3Right n) := by
    unfold example3G; simpa only [one_mul] using stieltjesIntegralReal_const_mul_stepCdf_sub
      (a := example3Left n) (b := example3Right n) (c := 1) hh_cont hh_bdd
  simp only [hint, stieltjesIntegralReal_zero_left, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hh_cont.continuousOn) ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_example3_gap δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨ha, hb, _⟩ := example3_endpoints_props n
  simpa [Real.dist_eq] using huc (example3Left n) ha (example3Right n) hb
    (by simpa [Real.dist_eq, abs_sub_comm] using hN n hn)
/-- Basic convergence `example3G ⇒ 0` checked directly by definition. -/
theorem convergesBasically_example3G : ConvergesBasically example3G 0 := by
  refine (convergesBasically_def example3G 0).mpr
    ⟨isRightContBVZeroAtBot_example3G, .zero, fun φ hφ ↦ ?_⟩
  obtain ⟨x₀, _, ψ, hψ, hx₀⟩ := isCompact_Icc.tendsto_subseq
    fun k ↦ (example3_endpoints_props (φ k)).1
  have hright : Tendsto (fun k ↦ example3Right (φ (ψ k))) atTop (nhds x₀) := by
    simpa using hx₀.add (tendsto_example3_gap.comp (hφ.comp hψ).tendsto_atTop)
  have hpt (x : ℝ) (hx : x ≠ x₀) : Tendsto (fun k ↦ example3G (φ (ψ k)) x) atTop (nhds 0) := by
    have hab (k : ℕ) : example3Left (φ (ψ k)) ≤ example3Right (φ (ψ k)) := by
      linarith [(example3_endpoints_props (φ (ψ k))).2.2,
        show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ example3Level (φ (ψ k)) by positivity]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx₀.eventually (Ioi_mem_nhds hlt)] with k (hk : x < example3Left (φ (ψ k)))
      dsimp only [example3G]; rw [stepCdf_of_lt hk, stepCdf_of_lt (hk.trans_le (hab k)), sub_self]
    · refine tendsto_const_nhds.congr' ?_; filter_upwards [hright.eventually (Iio_mem_nhds hgt)]
        with k (hk : example3Right (φ (ψ k)) < x); dsimp only [example3G]
      rw [stepCdf_of_le ((hab k).trans hk.le), stepCdf_of_le hk.le, sub_self]
  exact ⟨ψ, hψ, {x₀}, countable_singleton x₀, fun x₁ hx₁ x₂ hx₂ ↦ by
    simpa using (hpt x₂ (mem_singleton_iff.not.mp hx₂)).sub
      (hpt x₁ (mem_singleton_iff.not.mp hx₁))⟩
/-- Pointwise convergence `fourierStieltjes (example3G n) t → 0`. -/
theorem tendsto_fourierStieltjes_example3G (t : ℝ) :
    Filter.Tendsto (fun n ↦ fourierStieltjes (example3G n) t) Filter.atTop (nhds 0) := by
  simpa using weaklyConvergesBV_example3G.tendsto_fourierStieltjes t
private lemma example3_dyadic_eval {k j : ℕ} (hj : j < 2 ^ k) (x : ℝ) :
    example3G (2 ^ k + j - 1) x =
      if (j : ℝ) ≤ x * (2 : ℝ) ^ k ∧ x * (2 : ℝ) ^ k < (j : ℝ) + 1 then 1 else 0 := by
  have hsucc : 2 ^ k + j - 1 + 1 = 2 ^ k + j :=
    Nat.sub_add_cancel ((Nat.one_le_pow k 2 (by decide)).trans (Nat.le_add_right _ _))
  have hlev : example3Level (2 ^ k + j - 1) = k := by
    dsimp only [example3Level]; rw [hsucc]
    exact (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr
      ⟨Nat.le_add_right _ _, by rw [pow_succ]; omega⟩
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have hL : example3Left (2 ^ k + j - 1) = (j : ℝ) / (2 : ℝ) ^ k := by
    dsimp only [example3Left]; rw [hlev, show ((2 ^ k + j - 1 : ℕ) : ℝ) + 1 =
      ((2 ^ k + j : ℕ) : ℝ) by exact_mod_cast hsucc]; push_cast; ring
  have hR : example3Right (2 ^ k + j - 1) = ((j : ℝ) + 1) / (2 : ℝ) ^ k := by
    dsimp only [example3Right]; rw [hlev, show ((2 ^ k + j - 1 : ℕ) : ℝ) + 2 =
      ((2 ^ k + j + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : (2 ^ k + j - 1) + 2 = 2 ^ k + j + 1)]
    push_cast; ring
  dsimp only [example3G]; rw [hL, hR, stepCdf_apply_eq_ite, stepCdf_apply_eq_ite]
  simp only [div_le_iff₀ hp]; split_ifs <;> simp_all <;> linarith
private lemma exists_ge_example3G_eq_one_zero {y z : ℝ} (hy : y ∈ Ico (0 : ℝ) 1)
    (hyz : y ≠ z) (N : ℕ) : ∃ n ≥ N, example3G n y = 1 ∧ example3G n z = 0 := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by positivity) (by norm_num)).eventually (Iio_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hyz))))
  let k := max (N + 1) K₀; have hp : 0 < (2 : ℝ) ^ k := by positivity
  have hy_prod : 0 ≤ y * (2 : ℝ) ^ k := mul_nonneg hy.1 hp.le
  let jy := ⌊y * (2 : ℝ) ^ k⌋₊
  have hjy_lt : jy < 2 ^ k := (Nat.floor_lt hy_prod).mpr
    (by simpa [Nat.cast_pow] using mul_lt_mul_of_pos_right hy.2 hp)
  refine ⟨2 ^ k + jy - 1, ?_, ?_, ?_⟩
  · have h1 := Nat.lt_pow_self Nat.one_lt_two (n := k); have h2 := le_max_left (N + 1) K₀; omega
  · rw [example3_dyadic_eval hjy_lt y, ite_eq_left ⟨Nat.floor_le hy_prod, Nat.lt_floor_add_one _⟩]
  · rw [example3_dyadic_eval hjy_lt z, ite_eq_right]; rintro ⟨hz1, hz2⟩
    have hmul : |y - z| * (2 : ℝ) ^ k < 1 := by
      rw [← abs_of_pos hp, ← abs_mul, sub_mul, abs_lt]
      constructor <;> linarith [Nat.floor_le hy_prod, Nat.lt_floor_add_one (y * (2 : ℝ) ^ k)]
    have h1 : 1 < |y - z| * (2 : ℝ) ^ k := by
      simpa [one_div_pow, inv_mul_cancel₀ hp.ne'] using
        mul_lt_mul_of_pos_right (mem_Iio.mp (hK₀ k (le_max_right _ _))) hp
    linarith
/-- Non-existence of `lim_{n → ∞} example3G n x₀` for `x₀ ∈ [0, 1)`. -/
theorem not_exists_tendsto_example3G_of_mem_Ico : ∀ x₀ ∈ Set.Ico (0 : ℝ) 1,
    ¬ ∃ L : ℝ, Filter.Tendsto (fun n ↦ example3G n x₀) Filter.atTop (nhds L) := by
  intro x₀ hx₀; let z₀ : ℝ := if x₀ < 1 / 2 then x₀ + 1 / 2 else x₀ - 1 / 2
  have hz₀ : z₀ ∈ Ico (0 : ℝ) 1 := by
    dsimp only [z₀]; split_ifs <;> refine ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  have hne : x₀ ≠ z₀ := by dsimp only [z₀]; split_ifs <;> linarith
  exact not_exists_tendsto_of_freq one_ne_zero
    (frequently_atTop.mpr fun N ↦ by
      obtain ⟨n, hn, h1, _⟩ := exists_ge_example3G_eq_one_zero hx₀ hne N; exact ⟨n, hn, h1⟩)
    (frequently_atTop.mpr fun N ↦ by
      obtain ⟨n, hn, _, h0⟩ := exists_ge_example3G_eq_one_zero hz₀ hne.symm N; exact ⟨n, hn, h0⟩)
/-- Non-existence of increment limit for distinct `x₁, x₂ ∈ [0, 1)`. -/
theorem not_exists_tendsto_example3G_sub_of_mem_Ico :
    ∀ x₁ ∈ Set.Ico (0 : ℝ) 1, ∀ x₂ ∈ Set.Ico (0 : ℝ) 1, x₁ ≠ x₂ → ¬ ∃ L : ℝ,
      Filter.Tendsto (fun n ↦ example3G n x₂ - example3G n x₁) Filter.atTop (nhds L) :=
  fun _ hx₁ _ hx₂ hne ↦ not_exists_tendsto_of_freq (by norm_num : (1 : ℝ) ≠ -1)
    (frequently_atTop.mpr fun N ↦ by
      obtain ⟨n, hn, h2, h1⟩ := exists_ge_example3G_eq_one_zero hx₂ hne.symm N
      exact ⟨n, hn, by rw [h2, h1, sub_zero]⟩)
    (frequently_atTop.mpr fun N ↦ by
      obtain ⟨n, hn, h1, h2⟩ := exists_ge_example3G_eq_one_zero hx₁ hne N
      exact ⟨n, hn, by rw [h2, h1, zero_sub]⟩)

/-! ### Example 4: Literal line-208 disproof and repaired ramp (`main.tex` lines 208–219) -/

/-- Piecewise linear ramp with upper branch equal to `1` for `x > n + 1` (producing a downward
jump from `2` to `1` at `x = n + 1`). -/
noncomputable def example4GLiteral (n : ℕ) (x : ℝ) : ℝ :=
  if x < -(n + 1 : ℝ) then 0 else if x ≤ (n + 1 : ℝ) then 1 + x / (n + 1 : ℝ) else 1
/-- Repaired continuous non-decreasing ramp `G_n`. -/
noncomputable def example4G (n : ℕ) (x : ℝ) : ℝ :=
  if x < -(n + 1 : ℝ) then 0 else if x ≤ (n + 1 : ℝ) then 1 + x / (n + 1 : ℝ) else 2
private lemma example4GLiteral_right (n : ℕ) : example4GLiteral n (n + 1 : ℝ) = 2 := by
  dsimp only [example4GLiteral]
  rw [ite_eq_right (by linarith), ite_eq_left le_rfl, div_self (by positivity)]; norm_num
private lemma example4GLiteral_of_gt {n : ℕ} {x : ℝ} (hx : (n + 1 : ℝ) < x) :
    example4GLiteral n x = 1 := by
  dsimp only [example4GLiteral]; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
/-- The literal line-208 function `example4GLiteral n` is not monotone. -/
theorem not_monotone_example4GLiteral (n : ℕ) : ¬ Monotone (example4GLiteral n) := fun hm ↦ by
  linarith [hm (by linarith : (n + 1 : ℝ) ≤ (n + 2 : ℝ)), example4GLiteral_right n,
    example4GLiteral_of_gt (n := n) (by linarith : (n + 1 : ℝ) < (n + 2 : ℝ))]
/-- The literal line-208 function `example4GLiteral n` is not continuous on `ℝ`. -/
theorem not_continuous_example4GLiteral (n : ℕ) : ¬ Continuous (example4GLiteral n) := fun hc ↦ by
  have hx : Tendsto (fun k : ℕ ↦ (n + 1 : ℝ) + 1 / (k + 1 : ℝ)) atTop (nhds (n + 1 : ℝ)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_add_one_atTop)
  have h1 : Tendsto (fun k : ℕ ↦ example4GLiteral n ((n + 1 : ℝ) + 1 / (k + 1 : ℝ))) atTop
      (nhds 1) := tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦
    (example4GLiteral_of_gt (by linarith [show 0 < 1 / (k + 1 : ℝ) by positivity])).symm)
  have h2 := hc.continuousAt.tendsto.comp hx
  rw [example4GLiteral_right] at h2; linarith [tendsto_nhds_unique h1 h2]
/-- The literal line-208 function satisfies `limAtTop (example4GLiteral n) = 1`. -/
theorem limAtTop_example4GLiteral (n : ℕ) : limAtTop (example4GLiteral n) = 1 := by
  rw [limAtTop_def]; refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [eventually_gt_atTop (n + 1 : ℝ)] with x hx; exact (example4GLiteral_of_gt hx).symm
private lemma example4G_eq_max_min (n : ℕ) (x : ℝ) :
    example4G n x = max 0 (min 2 (1 + x / (n + 1 : ℝ))) := by
  have hp : 0 < (n + 1 : ℝ) := by positivity
  dsimp only [example4G]; split_ifs with h1 h2
  · rw [min_eq_right (by linarith [(div_lt_iff₀ hp).mpr (by linarith : x < (-1) * (n + 1 : ℝ))]),
      max_eq_left (by linarith [(div_lt_iff₀ hp).mpr (by linarith : x < (-1) * (n + 1 : ℝ))])]
  · rw [min_eq_right (by linarith [(div_le_iff₀ hp).mpr (by linarith : x ≤ 1 * (n + 1 : ℝ))]),
      max_eq_right (by linarith [(le_div_iff₀ hp).mpr (by linarith : (-1) * (n + 1 : ℝ) ≤ x)])]
  · rw [min_eq_left (by linarith [(lt_div_iff₀ hp).mpr (by linarith : 1 * (n + 1 : ℝ) < x)]),
      max_eq_right (by norm_num)]
/-- Monotonicity of the repaired function `example4G n`. -/
theorem monotone_example4G (n : ℕ) : Monotone (example4G n) := fun _ _ hxy ↦ by
  rw [example4G_eq_max_min, example4G_eq_max_min]
  exact max_le_max le_rfl (min_le_min le_rfl
    (add_le_add le_rfl (div_le_div_of_nonneg_right hxy (by positivity))))
/-- Continuity of the repaired function `example4G n` on `ℝ`. -/
theorem continuous_example4G (n : ℕ) : Continuous (example4G n) := by
  rw [funext (example4G_eq_max_min n)]; fun_prop
/-- Membership of `example4G n` in `IsRightContBVZeroAtBot`. -/
theorem isRightContBVZeroAtBot_example4G (n : ℕ) : IsRightContBVZeroAtBot (example4G n) := by
  have hb (x : ℝ) : |example4G n x| ≤ 2 := by
    rw [example4G_eq_max_min, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (min_le_left _ _)
  refine ⟨((monotone_example4G n).monotoneOn univ).boundedVariationOn fun x _ ↦ hb x,
    fun _ ↦ (continuous_example4G n).continuousWithinAt, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_lt_atBot (-(n + 1 : ℝ))] with x hx
  dsimp only [example4G]; rw [ite_eq_left hx]
/-- Asymptotic limit `limAtTop (example4G n) = 2`. -/
theorem limAtTop_example4G (n : ℕ) : limAtTop (example4G n) = 2 := by
  rw [limAtTop_def]; refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [eventually_gt_atTop (n + 1 : ℝ)] with x hx
  dsimp only [example4G]; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
/-- Total variation `‖example4G n‖ = 2`. -/
theorem totalVariationReal_example4G (n : ℕ) : totalVariationReal (example4G n) = 2 := by
  rw [totalVariationReal_eq_limAtTop_of_monotone (isRightContBVZeroAtBot_example4G n)
    (monotone_example4G n), limAtTop_example4G]
/-- The literal line-208 function has total variation `‖example4GLiteral n‖ = 3`. -/
theorem totalVariationReal_example4GLiteral (n : ℕ) :
    totalVariationReal (example4GLiteral n) = 3 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num]
  refine totalVariationReal_eq_of_monotone_sub (g₁ := example4G n)
    (g₂ := (Ioi (n + 1 : ℝ)).indicator fun _ ↦ 1) (funext fun x ↦ by
      simp only [Pi.sub_apply, example4GLiteral, example4G, indicator_apply, mem_Ioi]
      split_ifs <;> linarith)
    (monotone_example4G n) (fun _ ↦ by rw [example4G_eq_max_min]; exact le_max_left _ _)
    (fun _ ↦ by rw [example4G_eq_max_min]; exact max_le (by norm_num) (min_le_left _ _))
    (fun _ _ hxy ↦ by simp only [indicator_apply, mem_Ioi]; split_ifs <;> linarith)
    (fun _ ↦ by simp only [indicator_apply]; split_ifs <;> norm_num)
    (fun _ ↦ by simp only [indicator_apply]; split_ifs <;> norm_num)
    (x₀ := -(n + 1 : ℝ)) (x₁ := (n + 1 : ℝ)) (x₂ := (n + 2 : ℝ)) (by linarith) (by linarith) ?_
  have hv0 : example4GLiteral n (-(n + 1 : ℝ)) = 0 := by
    dsimp only [example4GLiteral]; rw [ite_eq_right (by linarith), ite_eq_left (by linarith),
      neg_div, div_self (by positivity)]; ring
  rw [hv0, example4GLiteral_right, example4GLiteral_of_gt (by linarith)]; norm_num
/-- Pointwise convergence `example4G n x → 1` for every `x : ℝ`. -/
theorem tendsto_example4G_pointwise (x : ℝ) :
    Filter.Tendsto (fun n ↦ example4G n x) Filter.atTop (nhds 1) := by
  refine (show Tendsto (fun n : ℕ ↦ 1 + x / (n + 1 : ℝ)) atTop (nhds 1) by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_add_one_atTop)).congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop |x|] with n hn
  rw [abs_lt] at hn; dsimp only [example4G]
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
/-- The constant function `1` does not belong to `IsRightContBVZeroAtBot`. -/
theorem not_isRightContBVZeroAtBot_const_one : ¬ IsRightContBVZeroAtBot (fun _ : ℝ ↦ (1 : ℝ)) :=
  fun h ↦ by linarith [tendsto_nhds_unique h.tendsto_atBot tendsto_const_nhds]
/-- Basic convergence `example4G ⇒ 0` in $\mathbf{V}$. -/
theorem convergesBasically_example4G : ConvergesBasically example4G 0 :=
  convergesBasically_of_tendsto_compl isRightContBVZeroAtBot_example4G .zero countable_empty
    fun x₁ _ x₂ _ ↦ by
      simpa using (tendsto_example4G_pointwise x₂).sub (tendsto_example4G_pointwise x₁)
/-- Failure of weak convergence `¬ WeaklyConvergesBV example4G 0`. -/
theorem not_weaklyConvergesBV_example4G : ¬ WeaklyConvergesBV example4G 0 := fun hw ↦ by
  have ht := hw.tendsto_limAtTop; simp only [limAtTop_example4G, limAtTop_zero] at ht
  linarith [tendsto_nhds_unique ht tendsto_const_nhds]
/-- Evaluation `fourierStieltjes (example4G n) 0 = 2`. -/
theorem fourierStieltjes_example4G_zero (n : ℕ) : fourierStieltjes (example4G n) 0 = 2 := by
  rw [fourierStieltjes_zero (isRightContBVZeroAtBot_example4G n), limAtTop_example4G]; norm_num
private lemma measure_example4G_eq_smul_restrict (n : ℕ) :
    ((isRightContBVZeroAtBot_example4G n).toStieltjesFunction (monotone_example4G n)).measure =
      ENNReal.ofReal (1 / (n + 1 : ℝ)) • volume.restrict (Ioc (-(n + 1 : ℝ)) (n + 1 : ℝ)) := by
  have hL : 0 < (n + 1 : ℝ) := by positivity
  let S := (isRightContBVZeroAtBot_example4G n).toStieltjesFunction (monotone_example4G n)
  have hbot : Tendsto S atBot (nhds 0) :=
    (IsRightContBVZeroAtBot.coe_toStieltjesFunction _ _).symm ▸
      (isRightContBVZeroAtBot_example4G n).tendsto_atBot
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [S.measure_Iic hbot x, IsRightContBVZeroAtBot.coe_toStieltjesFunction, sub_zero, smul_apply,
    smul_eq_mul, Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
    Real.volume_Ioc]
  dsimp only [example4G]; split_ifs with h1 h2
  · rw [ENNReal.ofReal_zero, min_eq_right (by linarith),
      ENNReal.ofReal_of_nonpos (show x - -(n + 1 : ℝ) ≤ 0 by linarith), mul_zero]
  · rw [min_eq_right h2, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hL.ne']; ring
  · rw [min_eq_left (not_le.mp h2).le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hL.ne']; ring
/-- Closed-form Fourier–Stieltjes transform of `example4G n` for `t ≠ 0`. -/
theorem fourierStieltjes_example4G_of_ne_zero (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    fourierStieltjes (example4G n) t =
      (Complex.exp ((t : ℂ) * (n + 1 : ℂ) * Complex.I) -
        Complex.exp (-((t : ℂ) * (n + 1 : ℂ) * Complex.I))) /
        (Complex.I * (t : ℂ) * (n + 1 : ℂ)) := by
  let L : ℝ := (n + 1 : ℝ); have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hIt : Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero htC
  rw [fourierStieltjes_def, stieltjesIntegral_eq_integral_of_monotone
      (isRightContBVZeroAtBot_example4G n) (monotone_example4G n),
    measure_example4G_eq_smul_restrict, integral_smul_measure, Complex.real_smul,
    ENNReal.toReal_ofReal (by positivity),
    ← intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n] : -(n + 1 : ℝ) ≤ _)]
  have hderiv : ∀ x ∈ uIcc (-L) L, HasDerivAt
      (fun y : ℝ ↦ Complex.exp (↑t * ↑y * Complex.I) / (Complex.I * ↑t))
      (Complex.exp (↑t * ↑x * Complex.I)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (t : ℂ) * (y : ℂ) * Complex.I) (↑t * Complex.I) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (t : ℂ)).mul_const Complex.I
    exact (h1.cexp.div_const (Complex.I * (t : ℂ))).congr_deriv (by field_simp [hIt])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]; dsimp only [L]; push_cast
  field_simp [hIt, (by exact_mod_cast Nat.succ_ne_zero n : ((n : ℂ) + 1) ≠ 0)]
/-- Almost-everywhere convergence `fourierStieltjes (example4G n) t → 0` on `ℝ`. -/
theorem ae_tendsto_fourierStieltjes_example4G :
    ∀ᵐ t ∂MeasureTheory.volume,
      Filter.Tendsto (fun n ↦ fourierStieltjes (example4G n) t) Filter.atTop (nhds 0) := by
  refine eventually_of_mem (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))) fun t ht ↦ ?_
  have ht0 : t ≠ 0 := mem_singleton_iff.not.mp ht
  simp only [fourierStieltjes_example4G_of_ne_zero _ ht0]
  refine squeeze_zero_norm (a := fun n : ℕ ↦ 2 / (|t| * (n + 1 : ℝ))) (fun n ↦ ?_)
    (tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (abs_pos.mpr ht0) tendsto_natCast_add_one_atTop))
  have hnp : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hnp]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq ?_)
    (mul_nonneg (abs_nonneg t) hnp.le)
  have h1 := Complex.norm_exp_ofReal_mul_I (t * ((n : ℝ) + 1))
  have h2 := Complex.norm_exp_ofReal_mul_I (-(t * ((n : ℝ) + 1)))
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, neg_mul] at h1 h2; rw [h1, h2]; norm_num

end Papers.arxiv_2204_13667
