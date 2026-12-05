module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Hiroki Takahasi, "Hausdorff
   dimension of sets with restricted, slowly growing partial quotients in semi-regular continued
   fractions", arXiv:2209.08318, https://arxiv.org/abs/2209.08318. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2209_08318.Distortion
public import Papers.arxiv_2209_08318.SemiRegularCF

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Upper Bound on Hausdorff Dimension for SRCF Restricted Sets

Formalizes Section 3.2 (Proposition `upper`) of Nakajima and Takahasi (`arXiv:2209.08318`),
bounding the Hausdorff dimension of the restricted SRCF set $E_\sigma(B)$ above by $\tau(B) / 2$
via tail-restricted coverings $E_{\sigma, L}(B)$, the bounded distortion property, and countable
covering by $C^1$ cylinder images. All declarations live in `namespace Papers.arxiv_2209_08318`
under the standard Lean axioms.
-/

namespace Papers.arxiv_2209_08318
open Filter Topology
open scoped MeasureTheory ENNReal
public section

/-! ### Tail-Restricted Sets `E_{σ, L}(B)` and Finite Word Extensions -/

/-- The tail-restricted set `E_{σ, L}(B) = {x ∈ E_σ(B) | ∀ n, L ≤ a_{σ, n}(x)}`. -/
noncomputable def srcfTailRestrictedSet (σ : ℕ → ℤ) (B : Set ℕ) (L : ℕ) : Set ℝ :=
  {x ∈ srcfRestrictedSet σ B | ∀ n : ℕ, L ≤ srcfDigit σ x n}

theorem srcfTailRestrictedSet_def : srcfTailRestrictedSet = fun σ B L ↦
    {x ∈ srcfRestrictedSet σ B | ∀ n : ℕ, L ≤ srcfDigit σ x n} := by rfl

@[simp] theorem mem_srcfTailRestrictedSet_iff (σ : ℕ → ℤ) (B : Set ℕ) (L : ℕ) (x : ℝ) :
    x ∈ srcfTailRestrictedSet σ B L ↔
      x ∈ srcfRestrictedSet σ B ∧ ∀ n : ℕ, L ≤ srcfDigit σ x n := by rfl

/-- Extension of a finite word `a : Fin n → ℕ` to an infinite sequence, padded by `d`. -/
def srcfWordExtend {n : ℕ} (a : Fin n → ℕ) (d : ℕ) (k : ℕ) : ℕ :=
  if h : k < n then a ⟨k, h⟩ else d

theorem srcfWordExtend_def (n : ℕ) :
    (srcfWordExtend (n := n)) = fun (a : Fin n → ℕ) (d k : ℕ) ↦
      if h : k < n then a ⟨k, h⟩ else d := by rfl

@[simp] theorem srcfWordExtend_apply {n : ℕ} (a : Fin n → ℕ) (d k : ℕ) :
    srcfWordExtend a d k = if h : k < n then a ⟨k, h⟩ else d := by rfl

theorem srcfWordExtend_of_lt {n : ℕ} (a : Fin n → ℕ) (d : ℕ) {k : ℕ} (hk : k < n) :
    srcfWordExtend a d k = a ⟨k, hk⟩ := by
  rw [srcfWordExtend_apply]; split_ifs; rfl

private lemma srcfWordMap_congr_lt {σ : ℕ → ℤ} {a b : ℕ → ℕ} {n : ℕ}
    (hab : ∀ k < n, a k = b k) : srcfWordMap σ a n = srcfWordMap σ b n := by
  induction n with
  | zero => ext x; rw [srcfWordMap_zero, srcfWordMap_zero]
  | succ n ih =>
    ext x
    rw [srcfWordMap_succ, srcfWordMap_succ, hab n (Nat.lt_succ_self n)]
    exact congrFun (ih fun k hk ↦ hab k (Nat.lt_succ_of_lt hk)) _

private lemma admissibleStep_of_three_le {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1) (hi : 3 ≤ i) :
    IsAdmissibleStep s i := by
  rcases hs with rfl | rfl
  · exact (isAdmissibleStep_one_iff i).2 (by omega)
  · exact (isAdmissibleStep_neg_one_iff i).2 (by omega)

/-! ### Differentiability and Diameter Decay on Fundamental Intervals -/

private lemma srcfBranch_denom_pos_Icc {s : ℤ} {i : ℕ} {x : ℝ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) (hx : x ∈ Set.Icc 0 1) : 0 < (i : ℝ) + (s : ℝ) * x := by
  rcases hs with rfl | rfl
  · have : (1 : ℝ) ≤ i := mod_cast (isAdmissibleStep_one_iff i).1 hi
    simp; linarith [hx.1]
  · have : (2 : ℝ) ≤ i := mod_cast (isAdmissibleStep_neg_one_iff i).1 hi
    simp; linarith [hx.2]

private lemma srcfBranch_differentiableAt_Icc {s : ℤ} {i : ℕ} {x : ℝ} (hs : s = 1 ∨ s = -1)
    (hi : IsAdmissibleStep s i) (hx : x ∈ Set.Icc 0 1) :
    DifferentiableAt ℝ (srcfBranch s i) x := by
  have hd : (i : ℝ) + (s : ℝ) * x ≠ 0 := (srcfBranch_denom_pos_Icc hs hi hx).ne'
  have h := (hasDerivAt_const x (1 : ℝ)).fun_div
    ((hasDerivAt_const x (i : ℝ)).fun_add ((hasDerivAt_id' x).const_mul (s : ℝ))) hd
  exact (h.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ srcfBranch_eq_one_div s i y)).differentiableAt

private lemma srcfWordMap_differentiableAt_Icc {σ : ℕ → ℤ} (hσ : IsSignSeq σ)
    {a : ℕ → ℕ} {n : ℕ} (ha : ∀ k < n, IsAdmissibleStep (σ k) (a k))
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    DifferentiableAt ℝ (srcfWordMap σ a n) x := by
  induction n generalizing x with
  | zero =>
    rw [show srcfWordMap σ a 0 = id from funext (srcfWordMap_zero σ a)]
    exact differentiableAt_id
  | succ n ih =>
    have hn : IsAdmissibleStep (σ n) (a n) := ha n (Nat.lt_succ_self n)
    have hsn : σ n = 1 ∨ σ n = -1 := (isSignSeq_iff σ).1 hσ n
    have hcomp : srcfWordMap σ a (n + 1) = srcfWordMap σ a n ∘ srcfBranch (σ n) (a n) :=
      funext (srcfWordMap_succ σ a n)
    rw [hcomp]
    exact (ih (fun k hk ↦ ha k (Nat.lt_succ_of_lt hk))
      (srcfBranch_mapsTo_Icc hsn hn hx)).comp x (srcfBranch_differentiableAt_Icc hsn hn hx)

/-- Any admissible finite word map `srcfWordMap σ a n` is differentiable on `(0, 1)`. -/
theorem srcfWordMap_differentiableOn_Ioo {σ : ℕ → ℤ} (hσ : IsSignSeq σ)
    {a : ℕ → ℕ} {n : ℕ} (ha : ∀ k < n, IsAdmissibleStep (σ k) (a k)) :
    DifferentiableOn ℝ (srcfWordMap σ a n) (Set.Ioo 0 1) := fun _ hx ↦
  (srcfWordMap_differentiableAt_Icc hσ ha ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt

private lemma srcfBranch_image_Icc_bounds {s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1) (hi : 3 ≤ i) :
    ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 / (i : ℝ) ^ 2 ∧
      srcfBranch s i '' Set.Icc 0 1 = Set.Icc a b := by
  have hiR : (3 : ℝ) ≤ i := mod_cast hi
  rcases hs with rfl | rfl
  · refine ⟨1 / (1 + (i : ℝ)), 1 / (i : ℝ), ?_, ?_, srcfBranch_one_image_Icc (by omega)⟩
    · exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · have hid : 1 / (i : ℝ) - 1 / (1 + (i : ℝ)) = 1 / ((i : ℝ) * (1 + (i : ℝ))) := by
        have h1 : (i : ℝ) ≠ 0 := by linarith
        have h2 : 1 + (i : ℝ) ≠ 0 := by linarith
        field_simp [h1, h2]; ring
      rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  · refine ⟨1 / (i : ℝ), 1 / ((i : ℝ) - 1), ?_, ?_, srcfBranch_neg_one_image_Icc (by omega)⟩
    · exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · have hid : 1 / ((i : ℝ) - 1) - 1 / (i : ℝ) = 1 / ((i : ℝ) * ((i : ℝ) - 1)) := by
        have h1 : (i : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (i : ℝ) ≠ 0 := by linarith
        field_simp [h1, h2]; ring
      rw [hid, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
      nlinarith

/-- One-step diameter shrinkage for fundamental intervals with partial quotients `≥ 3`. -/
theorem diam_fundamentalInterval_snoc_le {σ : ℕ → ℤ} (hσ : IsSignSeq σ)
    {u : ℕ → ℕ} {n : ℕ} (hu : ∀ j ≤ n, 3 ≤ u j) :
    Metric.diam (fundamentalInterval σ u (n + 1)) ≤
      (2 * bdpConst / (u n : ℝ) ^ 2) * Metric.diam (fundamentalInterval σ u n) := by
  let u' : ℕ → ℕ := fun k ↦ if k ≤ n then u k else 3
  have hu'3 : ∀ k : ℕ, 3 ≤ u' k := fun k ↦ by
    dsimp only [u']; split_ifs with h
    · exact hu k h
    · exact le_rfl
  have hu'_adm : IsAdmissibleSeq σ u' := (isAdmissibleSeq_iff σ u').2 fun k ↦
    admissibleStep_of_three_le ((isSignSeq_iff σ).1 hσ k) (hu'3 k)
  let g : ℝ → ℝ := srcfWordMap σ u' n
  have hgn : srcfWordMap σ u n = g :=
    srcfWordMap_congr_lt fun j hj ↦ (ite_eq_left_iff.mpr fun hc ↦ absurd hj.le hc).symm
  have hun : u' n = u n := ite_eq_left_iff.mpr fun hc ↦ absurd le_rfl hc
  have hcomp : srcfWordMap σ u (n + 1) = g ∘ srcfBranch (σ n) (u n) := by
    ext x; rw [srcfWordMap_succ, Function.comp_apply, hgn]
  have hg_diff : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g x := fun x hx ↦
    srcfWordMap_differentiableAt_Icc hσ
      (fun k _ ↦ (isAdmissibleSeq_iff σ u').1 hu'_adm k) hx
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun x hx ↦
    (hg_diff x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g (deriv g) zero_lt_one hg_cont
    fun x hx ↦ (hg_diff x ⟨hx.1.le, hx.2.le⟩).hasDerivAt
  have hξ_ext : ξ ∈ extDomain := Icc_subset_extDomain ⟨hξ.1.le, hξ.2.le⟩
  have hbd_n : Bornology.IsBounded (fundamentalInterval σ u n) :=
    (Metric.isBounded_Icc (0 : ℝ) 1).subset (by
      rw [fundamentalInterval_apply, hgn]
      exact (srcfWordMap_mapsTo_Icc hσ hu'_adm n).image_subset)
  have hξ_bound : |deriv g ξ| ≤ Metric.diam (fundamentalInterval σ u n) := by
    rw [hξeq, sub_zero, div_one]
    refine le_trans (le_of_eq (Real.dist_eq (g 1) (g 0)).symm)
      (Metric.dist_le_diam_of_mem hbd_n ?_ ?_)
    · rw [fundamentalInterval_apply, hgn]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · rw [fundamentalInterval_apply, hgn]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hderiv_bound : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv g z‖ ≤ bdpConst * Metric.diam (fundamentalInterval σ u n) := fun z hz ↦ by
    rw [Real.norm_eq_abs]
    exact (bdp_ge_three hσ hu'3 n (Icc_subset_extDomain hz) hξ_ext).trans
      (mul_le_mul_of_nonneg_left hξ_bound (zero_le_one.trans one_le_bdpConst))
  have hsn := (isSignSeq_iff σ).1 hσ n
  have hun3 : 3 ≤ u n := hu n le_rfl
  obtain ⟨a, b, _, hba, hJ⟩ := srcfBranch_image_Icc_bounds hsn hun3
  have hJ_sub : Set.Icc a b ⊆ Set.Icc 0 1 := by
    rw [← hJ]
    exact (srcfBranch_mapsTo_Icc hsn (admissibleStep_of_three_le hsn hun3)).image_subset
  have hC_nonneg : 0 ≤ (2 * bdpConst / (u n : ℝ) ^ 2) * Metric.diam (fundamentalInterval σ u n) :=
    mul_nonneg (div_nonneg (mul_nonneg two_pos.le (zero_le_one.trans one_le_bdpConst))
      (sq_nonneg _)) Metric.diam_nonneg
  refine Metric.diam_le_of_forall_dist_le hC_nonneg fun p hp q hq ↦ ?_
  rw [fundamentalInterval_apply, hcomp, Set.image_comp, hJ] at hp hq
  rcases hp with ⟨x, hx, rfl⟩
  rcases hq with ⟨y, hy, rfl⟩
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (hg_diff z (hJ_sub hz)).hasDerivAt.hasDerivWithinAt)
    (fun z hz ↦ hderiv_bound z (hJ_sub hz)) hy hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.dist_eq] at hmvt
  have hxy : |x - y| ≤ 2 / (u n : ℝ) ^ 2 := by
    have : |x - y| ≤ b - a := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    exact this.trans hba
  have hbd_nonneg : 0 ≤ bdpConst * Metric.diam (fundamentalInterval σ u n) :=
    mul_nonneg (zero_le_one.trans one_le_bdpConst) Metric.diam_nonneg
  calc
    dist (g x) (g y) ≤ (bdpConst * Metric.diam (fundamentalInterval σ u n)) * |x - y| := hmvt
    _ ≤ (bdpConst * Metric.diam (fundamentalInterval σ u n)) * (2 / (u n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hxy hbd_nonneg
    _ = (2 * bdpConst / (u n : ℝ) ^ 2) * Metric.diam (fundamentalInterval σ u n) := by ring

/-! ### Tail Summability and Dimension Bound on `E_{σ, L}(B)` -/

private lemma tsum_tail_eq_nat_add (B : Set ℕ) (L : ℕ) (s : ℝ) :
    ∑' k : {k : ℕ // k ∈ B ∧ L ≤ k}, (k.1 : ℝ) ^ (-s) =
      ∑' m : ℕ, (B.indicator fun k : ℕ ↦ (k : ℝ) ^ (-s)) (m + L) := by
  let S : Set ℕ := {m : ℕ | m + L ∈ B}
  let e : {k : ℕ // k ∈ B ∧ L ≤ k} ≃ S :=
    { toFun := fun k ↦ ⟨k.1 - L, by simpa [S, Nat.sub_add_cancel k.2.2] using k.2.1⟩
      invFun := fun m ↦ ⟨m.1 + L, m.2, Nat.le_add_left L m.1⟩
      left_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2.2)
      right_inv := fun m ↦ Subtype.ext (Nat.add_sub_cancel m.1 L) }
  have h1 : (∑' k : {k : ℕ // k ∈ B ∧ L ≤ k}, (k.1 : ℝ) ^ (-s)) =
      ∑' m : S, ((m.1 + L : ℕ) : ℝ) ^ (-s) :=
    (e.symm.tsum_eq (fun k : {k : ℕ // k ∈ B ∧ L ≤ k} ↦ (k.1 : ℝ) ^ (-s))).symm
  rw [h1, tsum_subtype S (fun m : ℕ ↦ ((m + L : ℕ) : ℝ) ^ (-s))]
  rfl

private lemma summable_tail_rpow (B : Set ℕ) (L : ℕ) {s : ℝ}
    (hs : exponentOfConvergence B < s) :
    Summable (fun k : {k : ℕ // k ∈ B ∧ L ≤ k} ↦ (k.1 : ℝ) ^ (-s)) := by
  have hsum := summable_rpow_of_gt_exponentOfConvergence hs
  exact hsum.comp_injective (i := fun k : {k : ℕ // k ∈ B ∧ L ≤ k} ↦ (⟨k.1, k.2.1⟩ : B))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : B → ℕ) h)

/-- For every `ε > 0`, there exists `L ≥ 3` making the weighted tail `s`-sum at most `1`. -/
theorem exists_tail_rpow_sum_le (B : Set ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L ≥ 3, (2 * bdpConst) ^ ((exponentOfConvergence B + ε) / 2) *
      ∑' k : {k : ℕ // k ∈ B ∧ L ≤ k}, (k.1 : ℝ) ^ (-(exponentOfConvergence B + ε)) ≤ 1 := by
  set s : ℝ := exponentOfConvergence B + ε
  let f : ℕ → ℝ := B.indicator fun k : ℕ ↦ (k : ℝ) ^ (-s)
  have hs_gt : exponentOfConvergence B < s := by dsimp only [s]; linarith
  have hsumB := summable_rpow_of_gt_exponentOfConvergence hs_gt
  have hsum : Summable f := summable_subtype_iff_indicator.1 hsumB
  have htend : Tendsto (fun L : ℕ ↦ ∑' m : ℕ, f (m + L)) atTop (𝓝 0) := by
    have hpart := hsum.hasSum.tendsto_sum_nat
    have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, f k)).sub hpart
    simp only [sub_self] at hsub
    refine hsub.congr fun L ↦ ?_
    exact (eq_sub_of_add_eq' (Summable.sum_add_tsum_nat_add L hsum)).symm
  have hmul : Tendsto (fun L : ℕ ↦ (2 * bdpConst) ^ (s / 2) * ∑' m : ℕ, f (m + L))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul htend
  have hev : ∀ᶠ L : ℕ in atTop,
      3 ≤ L ∧ (2 * bdpConst) ^ (s / 2) * ∑' m : ℕ, f (m + L) ≤ 1 :=
    (eventually_ge_atTop 3).and (hmul.eventually (Iic_mem_nhds zero_lt_one))
  obtain ⟨L, hL3, hLsum⟩ := hev.exists
  exact ⟨L, hL3, by simpa [tsum_tail_eq_nat_add B L s] using hLsum⟩

private lemma fundamentalInterval_diam_le_inv_succ {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) (n : ℕ) :
    Metric.diam (fundamentalInterval σ a n) ≤ 1 / (n + 1 : ℝ) := by
  have hle := le_srcfDen_mul_auxDen hσ ha n
  have hpos1 : (0 : ℝ) < n + 1 := by positivity
  have hpos2 : (0 : ℝ) < (srcfDen σ a n : ℝ) * (srcfAuxDen σ a n : ℝ) := by
    have h1 : (1 : ℝ) ≤ srcfDen σ a n := mod_cast one_le_srcfDen ha n
    have h2 : (1 : ℝ) ≤ srcfAuxDen σ a n := mod_cast one_le_srcfAuxDen ha n
    positivity
  refine (Metric.diam_le_of_forall_dist_le
    (abs_nonneg (srcfWordMap σ a n 1 - srcfWordMap σ a n 0)) fun x hx y hy ↦ ?_).trans ?_
  · rw [fundamentalInterval_eq_uIcc hσ ha n] at hx hy
    rw [Real.dist_eq]
    rcases le_total (srcfWordMap σ a n 0) (srcfWordMap σ a n 1) with h | h <;>
      [rw [Set.uIcc_of_le h] at hx hy; rw [Set.uIcc_of_ge h] at hx hy] <;>
      rw [abs_le] <;>
      constructor <;>
      linarith [hx.1, hx.2, hy.1, hy.2, le_abs_self (srcfWordMap σ a n 1 - srcfWordMap σ a n 0),
        neg_le_abs (srcfWordMap σ a n 1 - srcfWordMap σ a n 0)]
  · rw [abs_srcfWordMap_one_sub_zero hσ ha n]
    exact one_div_le_one_div_of_le hpos1 (by exact_mod_cast hle)

private lemma ediam_fundamentalInterval_eq_ofReal_diam {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) (n : ℕ) :
    Metric.ediam (fundamentalInterval σ a n) =
      ENNReal.ofReal (Metric.diam (fundamentalInterval σ a n)) := by
  have hbd : Bornology.IsBounded (fundamentalInterval σ a n) :=
    (Metric.isBounded_Icc (0 : ℝ) 1).subset (by
      rw [fundamentalInterval_apply]
      exact (srcfWordMap_mapsTo_Icc hσ ha n).image_subset)
  rw [Metric.diam, ENNReal.ofReal_toReal hbd.ediam_ne_top]

private def splitTailWord {B : Set ℕ} {L n : ℕ}
    (a : {w : Fin (n + 1) → ℕ // ∀ j : Fin (n + 1), w j ∈ B ∧ L ≤ w j}) :
    {w : Fin n → ℕ // ∀ j : Fin n, w j ∈ B ∧ L ≤ w j} × {k : ℕ // k ∈ B ∧ L ≤ k} :=
  (⟨fun j ↦ a.1 j.castSucc, fun j ↦ a.2 j.castSucc⟩, ⟨a.1 (Fin.last n), a.2 (Fin.last n)⟩)

private def snocTailWord {B : Set ℕ} {L n : ℕ}
    (p : {w : Fin n → ℕ // ∀ j : Fin n, w j ∈ B ∧ L ≤ w j} × {k : ℕ // k ∈ B ∧ L ≤ k}) :
    {w : Fin (n + 1) → ℕ // ∀ j : Fin (n + 1), w j ∈ B ∧ L ≤ w j} :=
  ⟨fun j ↦ if h : j.1 < n then p.1.1 ⟨j.1, h⟩ else p.2.1, fun j ↦ by
    dsimp; split_ifs with h
    · exact p.1.2 ⟨j.1, h⟩
    · exact p.2.2⟩

private lemma tailWordEquiv_left {B : Set ℕ} {L n : ℕ}
    (a : {w : Fin (n + 1) → ℕ // ∀ j : Fin (n + 1), w j ∈ B ∧ L ≤ w j}) :
    snocTailWord (splitTailWord a) = a := by
  ext j
  dsimp [snocTailWord, splitTailWord]
  split_ifs with h
  · rfl
  · exact congrArg a.1 (Fin.ext (by simp only [Fin.val_last]; have := j.2; omega))

private lemma tailWordEquiv_right {B : Set ℕ} {L n : ℕ}
    (p : {w : Fin n → ℕ // ∀ j : Fin n, w j ∈ B ∧ L ≤ w j} × {k : ℕ // k ∈ B ∧ L ≤ k}) :
    splitTailWord (snocTailWord p) = p := by
  ext j
  · dsimp [snocTailWord, splitTailWord]
    split_ifs with h
    · rfl
    · exact absurd j.2 h
  · dsimp [snocTailWord, splitTailWord]
    split_ifs with h
    · exact absurd h (lt_irrefl n)
    · rfl

private lemma tsum_ediam_cov_le_one {σ : ℕ → ℤ} (hσ : IsSignSeq σ) (B : Set ℕ)
    {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 3 ≤ L)
    (hsum : (2 * bdpConst) ^ ((exponentOfConvergence B + ε) / 2) *
      ∑' k : {k : ℕ // k ∈ B ∧ L ≤ k}, (k.1 : ℝ) ^ (-(exponentOfConvergence B + ε)) ≤ 1)
    (n : ℕ) :
    ∑' i : {w : Fin n → ℕ // ∀ j : Fin n, w j ∈ B ∧ L ≤ w j},
      Metric.ediam (fundamentalInterval σ (srcfWordExtend i.1 L) n) ^
        ((exponentOfConvergence B + ε) / 2) ≤ 1 := by
  set s : ℝ := exponentOfConvergence B + ε
  set t : ℝ := s / 2
  have ht_nonneg : 0 ≤ t := by
    have := exponentOfConvergence_nonneg B; dsimp only [t, s]; linarith [hε]
  induction n with
  | zero =>
    let i0 : {w : Fin 0 → ℕ // ∀ j : Fin 0, w j ∈ B ∧ L ≤ w j} :=
      ⟨Fin.elim0, fun j ↦ Fin.elim0 j⟩
    have huniq : ∀ i : {w : Fin 0 → ℕ // ∀ j : Fin 0, w j ∈ B ∧ L ≤ w j}, i = i0 := fun i ↦
      Subtype.ext (funext fun j ↦ Fin.elim0 j)
    have htsum : (∑' i : {w : Fin 0 → ℕ // ∀ j : Fin 0, w j ∈ B ∧ L ≤ w j},
        Metric.ediam (fundamentalInterval σ (srcfWordExtend i.1 L) 0) ^ t) =
        Metric.ediam (fundamentalInterval σ (srcfWordExtend i0.1 L) 0) ^ t :=
      tsum_eq_single i0 fun i hi ↦ absurd (huniq i) hi
    rw [htsum, fundamentalInterval_zero]
    have hed : Metric.ediam (Set.Icc (0 : ℝ) 1) ≤ 1 := by simp
    calc
      Metric.ediam (Set.Icc (0 : ℝ) 1) ^ t ≤ (1 : ℝ≥0∞) ^ t :=
        ENNReal.rpow_le_rpow hed ht_nonneg
      _ = 1 := ENNReal.one_rpow t
  | succ n ih =>
    let eqv :
        {w : Fin (n + 1) → ℕ // ∀ j : Fin (n + 1), w j ∈ B ∧ L ≤ w j} ≃
          {w : Fin n → ℕ // ∀ j : Fin n, w j ∈ B ∧ L ≤ w j} × {k : ℕ // k ∈ B ∧ L ≤ k} :=
      ⟨splitTailWord, snocTailWord, tailWordEquiv_left, tailWordEquiv_right⟩
    rw [← eqv.symm.tsum_eq]
    have hterm : ∀ p : {w : Fin n → ℕ // ∀ j : Fin n, w j ∈ B ∧ L ≤ w j} ×
        {k : ℕ // k ∈ B ∧ L ≤ k},
        Metric.ediam (fundamentalInterval σ (srcfWordExtend (snocTailWord p).1 L) (n + 1)) ^ t ≤
          ENNReal.ofReal ((2 * bdpConst) ^ t * (p.2.1 : ℝ) ^ (-s)) *
            Metric.ediam (fundamentalInterval σ (srcfWordExtend p.1.1 L) n) ^ t := by
      rintro ⟨i, k⟩
      let u := srcfWordExtend (snocTailWord (i, k)).1 L
      have hu3 : ∀ j : ℕ, 3 ≤ u j := fun j ↦ by
        dsimp only [u]; rw [srcfWordExtend_apply]; split_ifs with h
        · exact hL.trans ((snocTailWord (i, k)).2 ⟨j, h⟩).2
        · exact hL
      have hu_adm : IsAdmissibleSeq σ u := (isAdmissibleSeq_iff σ u).2 fun j ↦
        admissibleStep_of_three_le ((isSignSeq_iff σ).1 hσ j) (hu3 j)
      have hi_adm : IsAdmissibleSeq σ (srcfWordExtend i.1 L) :=
        (isAdmissibleSeq_iff σ _).2 fun j ↦ by
          refine admissibleStep_of_three_le ((isSignSeq_iff σ).1 hσ j) ?_
          rw [srcfWordExtend_apply]; split_ifs with hj
          · exact hL.trans (i.2 ⟨j, hj⟩).2
          · exact hL
      have hcov_eq : fundamentalInterval σ u n =
          fundamentalInterval σ (srcfWordExtend i.1 L) n := by
        rw [fundamentalInterval_apply, fundamentalInterval_apply]
        congr 1; apply srcfWordMap_congr_lt; intro j hj
        have hj1 : j < n + 1 := Nat.lt_succ_of_lt hj
        rw [show u j = (snocTailWord (i, k)).1 ⟨j, hj1⟩ from
          srcfWordExtend_of_lt _ L hj1, srcfWordExtend_of_lt _ L hj]
        dsimp [snocTailWord]; simp [hj]
      have hun : u n = k.1 := by
        rw [show u n = (snocTailWord (i, k)).1 ⟨n, Nat.lt_succ_self n⟩ from
          srcfWordExtend_of_lt _ L (Nat.lt_succ_self n)]
        dsimp [snocTailWord]; simp
      have hdiam := diam_fundamentalInterval_snoc_le hσ (u := u) (n := n) fun j _ ↦ hu3 j
      rw [hcov_eq, hun] at hdiam
      have hk_pos : (0 : ℝ) < k.1 := by exact_mod_cast (by have := k.2.2; omega : 0 < k.1)
      have hpow_k : (2 * bdpConst / (k.1 : ℝ) ^ 2) ^ t =
          (2 * bdpConst) ^ t * (k.1 : ℝ) ^ (-s) := by
        have hc0 : 0 ≤ 2 * bdpConst := mul_nonneg two_pos.le (zero_le_one.trans one_le_bdpConst)
        rw [div_eq_mul_inv, Real.mul_rpow hc0 (inv_nonneg.2 (sq_nonneg _)),
          ← Real.rpow_natCast (k.1 : ℝ) 2, ← Real.rpow_neg hk_pos.le,
          ← Real.rpow_mul hk_pos.le]
        congr 2; dsimp only [t]; ring
      have hdiam_pow : Metric.diam (fundamentalInterval σ u (n + 1)) ^ t ≤
          ((2 * bdpConst) ^ t * (k.1 : ℝ) ^ (-s)) *
            Metric.diam (fundamentalInterval σ (srcfWordExtend i.1 L) n) ^ t := by
        calc
          Metric.diam (fundamentalInterval σ u (n + 1)) ^ t ≤
              ((2 * bdpConst / (k.1 : ℝ) ^ 2) *
                Metric.diam (fundamentalInterval σ (srcfWordExtend i.1 L) n)) ^ t :=
            Real.rpow_le_rpow Metric.diam_nonneg hdiam ht_nonneg
          _ = (2 * bdpConst / (k.1 : ℝ) ^ 2) ^ t *
                Metric.diam (fundamentalInterval σ (srcfWordExtend i.1 L) n) ^ t :=
            Real.mul_rpow (div_nonneg (mul_nonneg two_pos.le (zero_le_one.trans one_le_bdpConst))
              (sq_nonneg _)) Metric.diam_nonneg
          _ = ((2 * bdpConst) ^ t * (k.1 : ℝ) ^ (-s)) *
                Metric.diam (fundamentalInterval σ (srcfWordExtend i.1 L) n) ^ t := by rw [hpow_k]
      dsimp only
      rw [ediam_fundamentalInterval_eq_ofReal_diam hσ hu_adm (n + 1),
        ediam_fundamentalInterval_eq_ofReal_diam hσ hi_adm n,
        ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg ht_nonneg,
        ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg ht_nonneg,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg
          (mul_nonneg two_pos.le (zero_le_one.trans one_le_bdpConst)) _)
          (Real.rpow_nonneg hk_pos.le _))]
      exact ENNReal.ofReal_le_ofReal hdiam_pow
    have hweight_sum : ∑' k : {k : ℕ // k ∈ B ∧ L ≤ k},
        ENNReal.ofReal ((2 * bdpConst) ^ t * (k.1 : ℝ) ^ (-s)) ≤ 1 := by
      have hs_gt : exponentOfConvergence B < s := by dsimp only [s]; linarith
      have hsumm : Summable fun k : {k : ℕ // k ∈ B ∧ L ≤ k} ↦
          (2 * bdpConst) ^ t * (k.1 : ℝ) ^ (-s) :=
        (summable_tail_rpow B L hs_gt).mul_left _
      have hnn : ∀ k : {k : ℕ // k ∈ B ∧ L ≤ k}, 0 ≤ (2 * bdpConst) ^ t * (k.1 : ℝ) ^ (-s) :=
        fun k ↦ mul_nonneg (Real.rpow_nonneg
          (mul_nonneg two_pos.le (zero_le_one.trans one_le_bdpConst)) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, tsum_mul_left]
      exact ENNReal.ofReal_le_one.2 hsum
    calc
      ∑' p : {w : Fin n → ℕ // ∀ j : Fin n, w j ∈ B ∧ L ≤ w j} × {k : ℕ // k ∈ B ∧ L ≤ k},
          Metric.ediam (fundamentalInterval σ (srcfWordExtend (snocTailWord p).1 L) (n + 1)) ^ t ≤
        ∑' p : {w : Fin n → ℕ // ∀ j : Fin n, w j ∈ B ∧ L ≤ w j} × {k : ℕ // k ∈ B ∧ L ≤ k},
          ENNReal.ofReal ((2 * bdpConst) ^ t * (p.2.1 : ℝ) ^ (-s)) *
            Metric.ediam (fundamentalInterval σ (srcfWordExtend p.1.1 L) n) ^ t :=
        tsum_le_tsum hterm
      _ = ∑' i : {w : Fin n → ℕ // ∀ j : Fin n, w j ∈ B ∧ L ≤ w j},
          ∑' k : {k : ℕ // k ∈ B ∧ L ≤ k},
            ENNReal.ofReal ((2 * bdpConst) ^ t * (k.1 : ℝ) ^ (-s)) *
              Metric.ediam (fundamentalInterval σ (srcfWordExtend i.1 L) n) ^ t := tsum_prod'
      _ = (∑' k : {k : ℕ // k ∈ B ∧ L ≤ k},
            ENNReal.ofReal ((2 * bdpConst) ^ t * (k.1 : ℝ) ^ (-s))) *
          (∑' i : {w : Fin n → ℕ // ∀ j : Fin n, w j ∈ B ∧ L ≤ w j},
            Metric.ediam (fundamentalInterval σ (srcfWordExtend i.1 L) n) ^ t) := by
        simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      _ ≤ 1 * 1 := mul_le_mul' hweight_sum ih
      _ = 1 := one_mul 1

/-- Hausdorff dimension upper bound on the tail-restricted set `E_{σ, L}(B)`. -/
theorem dimH_srcfTailRestrictedSet_le {σ : ℕ → ℤ} (hσ : IsSignSeq σ) (B : Set ℕ)
    {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 3 ≤ L)
    (hsum : (2 * bdpConst) ^ ((exponentOfConvergence B + ε) / 2) *
      ∑' k : {k : ℕ // k ∈ B ∧ L ≤ k}, (k.1 : ℝ) ^ (-(exponentOfConvergence B + ε)) ≤ 1) :
    dimH (srcfTailRestrictedSet σ B L) ≤ ENNReal.ofReal ((exponentOfConvergence B + ε) / 2) := by
  set t : ℝ := (exponentOfConvergence B + ε) / 2
  have ht_nonneg : 0 ≤ t := by
    have := exponentOfConvergence_nonneg B; dsimp only [t]; linarith
  let d := Real.toNNReal t
  have hd_coe : (d : ℝ) = t := Real.coe_toNNReal t ht_nonneg
  have hd_enn : (d : ℝ≥0∞) = ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_coe_nnreal, hd_coe]
  rw [← hd_enn]
  refine dimH_le_of_hausdorffMeasure_ne_top ?_
  rw [hd_coe]
  let ι : ℕ → Type := fun n ↦ {w : Fin n → ℕ // ∀ j : Fin n, w j ∈ B ∧ L ≤ w j}
  let cov : ∀ n : ℕ, ι n → Set ℝ := fun n i ↦ fundamentalInterval σ (srcfWordExtend i.1 L) n
  have hr : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht_diam : ∀ᶠ n : ℕ in atTop, ∀ i : ι n,
      Metric.ediam (cov n i) ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
    Eventually.of_forall fun n i ↦ by
      have hi_adm : IsAdmissibleSeq σ (srcfWordExtend i.1 L) :=
        (isAdmissibleSeq_iff σ _).2 fun k ↦ by
          refine admissibleStep_of_three_le ((isSignSeq_iff σ).1 hσ k) ?_
          rw [srcfWordExtend_apply]; split_ifs with hk
          · exact hL.trans (i.2 ⟨k, hk⟩).2
          · exact hL
      dsimp only [cov]
      rw [ediam_fundamentalInterval_eq_ofReal_diam hσ hi_adm n]
      exact ENNReal.ofReal_le_ofReal (fundamentalInterval_diam_le_inv_succ hσ hi_adm n)
  have hst : ∀ᶠ n : ℕ in atTop, srcfTailRestrictedSet σ B L ⊆ ⋃ i : ι n, cov n i :=
    Eventually.of_forall fun n x hx ↦ by
      rw [mem_srcfTailRestrictedSet_iff, mem_srcfRestrictedSet_iff] at hx
      let i : ι n := ⟨fun j ↦ srcfDigit σ x j.1, fun j ↦ ⟨hx.1.2.1 j.1, hx.2 j.1⟩⟩
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      have hmem := srcfDigit_mem_fundamentalInterval hσ hx.1.1 n
      have hcongr : srcfWordMap σ (srcfDigit σ x) n =
          srcfWordMap σ (srcfWordExtend i.1 L) n :=
        srcfWordMap_congr_lt fun k hk ↦ (srcfWordExtend_of_lt i.1 L hk).symm
      dsimp only [cov]
      rwa [fundamentalInterval_apply, ← hcongr, ← fundamentalInterval_apply]
  have hmeas : μH[t] (srcfTailRestrictedSet σ B L) ≤
      liminf (fun n : ℕ ↦ ∑' i : ι n, Metric.ediam (cov n i) ^ t) atTop :=
    MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum t (srcfTailRestrictedSet σ B L)
      (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1 : ℝ))) hr cov ht_diam hst
  have hlim : liminf (fun n : ℕ ↦ ∑' i : ι n, Metric.ediam (cov n i) ^ t) atTop ≤ 1 :=
    liminf_le_of_frequently_le
      (Eventually.of_forall (tsum_ediam_cov_le_one hσ B hε hL hsum)).frequently
  exact (hmeas.trans hlim |>.trans_lt ENNReal.one_lt_top).ne

/-! ### Covering `E_σ(B)` by Tail Images and Main Upper Bound -/

private lemma mem_irrationalUnit_of_srcfWordMap_mem {σ : ℕ → ℤ} {a : ℕ → ℕ}
    (hσ : IsSignSeq σ) (ha : IsAdmissibleSeq σ a) :
    ∀ (j : ℕ) {y : ℝ}, y ∈ Set.Icc 0 1 → srcfWordMap σ a j y ∈ irrationalUnit →
      y ∈ irrationalUnit
  | 0, _, _, hy => by simpa using hy
  | j + 1, y, hyI, hmap => by
    rw [srcfWordMap_succ] at hmap
    have hbr := mem_irrationalUnit_of_srcfWordMap_mem hσ ha j
      (srcfBranch_mapsTo_Icc ((isSignSeq_iff σ).1 hσ j) ((isAdmissibleSeq_iff σ a).1 ha j) hyI)
      hmap
    exact (srcfBranch_mem_irrationalUnit_iff ((isSignSeq_iff σ).1 hσ j)
      ((isAdmissibleSeq_iff σ a).1 ha j) hyI).1 hbr

/-- `E_σ(B)` is covered by a countable union of cylinder images of `E_{σ', L}(B)`. -/
theorem srcfRestrictedSet_subset_biUnion_tail {σ : ℕ → ℤ} (hσ : IsSignSeq σ)
    (B : Set ℕ) (L : ℕ) :
    srcfRestrictedSet σ B ⊆
      ⋃ (j : ℕ) (a : {a : Fin j → ℕ // ∀ k : Fin j, IsAdmissibleStep (σ k.1) (a k)}),
        srcfWordMap σ (srcfWordExtend a.1 0) j ''
          srcfTailRestrictedSet (fun k ↦ σ (k + j)) B L := by
  intro x hx
  rw [mem_srcfRestrictedSet_iff] at hx
  rcases hx with ⟨hx_irr, hx_B, hx_tend⟩
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.1 ((tendsto_atTop.1 hx_tend) L)
  have hx_adm : IsAdmissibleSeq σ (srcfDigit σ x) := srcfDigit_admissible hσ hx_irr
  let σ' : ℕ → ℤ := fun k ↦ σ (k + j)
  let b : ℕ → ℕ := fun k ↦ srcfDigit σ x (k + j)
  have hσ' : IsSignSeq σ' := hσ.drop j
  have hb_adm : IsAdmissibleSeq σ' b := hx_adm.drop j
  obtain ⟨y, hy_iInter, -⟩ := existsUnique_mem_iInter_fundamentalInterval hσ' hb_adm
  have hy_Icc : y ∈ Set.Icc 0 1 := by
    simpa [fundamentalInterval_zero] using Set.mem_iInter.1 hy_iInter 0
  have hmap_iInter : srcfWordMap σ (srcfDigit σ x) j y ∈
      ⋂ m : ℕ, fundamentalInterval σ (srcfDigit σ x) m := by
    refine Set.mem_iInter.2 fun m ↦ ?_
    have hy_m := Set.mem_iInter.1 hy_iInter m
    rw [fundamentalInterval_apply] at hy_m
    obtain ⟨z, hz, hzy⟩ := hy_m
    refine fundamentalInterval_antitone hσ hx_adm (Nat.le_add_left m j) ?_
    rw [fundamentalInterval_apply]
    exact ⟨z, hz, by rw [srcfWordMap_add, hzy]⟩
  have hmap_eq : srcfWordMap σ (srcfDigit σ x) j y = x := by
    obtain ⟨_, _, huniq⟩ := existsUnique_mem_iInter_fundamentalInterval hσ hx_adm
    rw [huniq (srcfWordMap σ (srcfDigit σ x) j y) hmap_iInter,
      huniq x (Set.mem_iInter.2 (srcfDigit_mem_fundamentalInterval hσ hx_irr))]
  have hy_irr : y ∈ irrationalUnit :=
    mem_irrationalUnit_of_srcfWordMap_mem hσ hx_adm j hy_Icc (hmap_eq.symm ▸ hx_irr)
  have hy_digit : srcfDigit σ' y = b := srcfDigit_eq_of_mem_iInter hσ' hy_irr hb_adm hy_iInter
  have hy_tail : y ∈ srcfTailRestrictedSet σ' B L := by
    rw [mem_srcfTailRestrictedSet_iff, mem_srcfRestrictedSet_iff]
    refine ⟨⟨hy_irr, fun n ↦ by rw [hy_digit]; exact hx_B (n + j), ?_⟩,
      fun n ↦ by rw [hy_digit]; exact hj (n + j) (Nat.le_add_left j n)⟩
    rw [hy_digit]
    exact hx_tend.comp (tendsto_add_atTop_nat j)
  let a : {a : Fin j → ℕ // ∀ k : Fin j, IsAdmissibleStep (σ k.1) (a k)} :=
    ⟨fun k ↦ srcfDigit σ x k.1, fun k ↦ (isAdmissibleSeq_iff σ _).1 hx_adm k.1⟩
  refine Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨a, ⟨y, hy_tail, ?_⟩⟩⟩
  rw [← srcfWordMap_congr_lt (a := srcfWordExtend a.1 0) (b := srcfDigit σ x)
    fun k hk ↦ srcfWordExtend_of_lt a.1 0 hk] at hmap_eq
  exact hmap_eq

/-- Proposition `\ref{upper}` of Nakajima–Takahasi: for any sign sequence `σ` and any subset
`B ⊆ ℕ`, `dimH E_σ(B) ≤ τ(B) / 2`. -/
theorem dimH_srcfRestrictedSet_le {σ : ℕ → ℤ} (hσ : IsSignSeq σ) (B : Set ℕ) :
    dimH (srcfRestrictedSet σ B) ≤ ENNReal.ofReal (exponentOfConvergence B / 2) := by
  have heps : ∀ ε : ℝ, 0 < ε →
      dimH (srcfRestrictedSet σ B) ≤ ENNReal.ofReal ((exponentOfConvergence B + ε) / 2) := by
    intro ε hε
    obtain ⟨L, hL3, hLsum⟩ := exists_tail_rpow_sum_le B hε
    calc
      dimH (srcfRestrictedSet σ B) ≤
          dimH (⋃ (j : ℕ) (a : {a : Fin j → ℕ // ∀ k : Fin j, IsAdmissibleStep (σ k.1) (a k)}),
            srcfWordMap σ (srcfWordExtend a.1 0) j ''
              srcfTailRestrictedSet (fun k ↦ σ (k + j)) B L) :=
        dimH_mono (srcfRestrictedSet_subset_biUnion_tail hσ B L)
      _ = ⨆ j : ℕ, ⨆ a : {a : Fin j → ℕ // ∀ k : Fin j, IsAdmissibleStep (σ k.1) (a k)},
            dimH (srcfWordMap σ (srcfWordExtend a.1 0) j ''
              srcfTailRestrictedSet (fun k ↦ σ (k + j)) B L) := by
        rw [dimH_iUnion]; congr 1; ext j; exact dimH_iUnion _
      _ ≤ ENNReal.ofReal ((exponentOfConvergence B + ε) / 2) := by
        refine iSup₂_le fun j a ↦ ?_
        have hdiff : DifferentiableOn ℝ (srcfWordMap σ (srcfWordExtend a.1 0) j)
            (srcfTailRestrictedSet (fun k ↦ σ (k + j)) B L) :=
          (srcfWordMap_differentiableOn_Ioo hσ fun k hk ↦ by
            rw [srcfWordExtend_of_lt a.1 0 hk]; exact a.2 ⟨k, hk⟩).mono
            (fun _ hx ↦ irrationalUnit_subset_Ioo
              ((mem_srcfRestrictedSet_iff _ _ _).1
                ((mem_srcfTailRestrictedSet_iff _ _ _ _).1 hx).1).1)
        exact hdiff.dimH_image_le.trans
          (dimH_srcfTailRestrictedSet_le (hσ.drop j) B hε hL3 hLsum)
  have htend :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((exponentOfConvergence B + 1 / ((n : ℝ) + 1)) / 2))
        atTop (𝓝 (ENNReal.ofReal (exponentOfConvergence B / 2))) := by
    have hreal : Tendsto (fun n : ℕ ↦ (exponentOfConvergence B + 1 / ((n : ℝ) + 1)) / 2)
        atTop (𝓝 (exponentOfConvergence B / 2)) := by
      simpa using ((tendsto_const_nhds (x := exponentOfConvergence B)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).div_const 2
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact ge_of_tendsto' htend fun n ↦ heps (1 / ((n : ℝ) + 1)) (by positivity)

end
end Papers.arxiv_2209_08318
